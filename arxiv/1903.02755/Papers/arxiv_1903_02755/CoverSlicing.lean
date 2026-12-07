module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Ankita Sarkar, Nupur Kumari,
   Akash Rupela, Piyush Gupta, Balaji Krishnamurthy, "Multimapper: Data Density Sensitive
   Topological Visualization", arXiv:1903.02755 (v2), https://arxiv.org/abs/1903.02755v2, DOI:
   https://doi.org/10.1109/ICDMW.2018.00153. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1903_02755.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps
public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction

import Mathlib.Tactic.Linarith

/-!
# Local Refinement via Cover Slicing

This module formalizes the first selective magnification scheme (Section 3.1 of
`arXiv:1903.02755v2`, `main.tex` lines 296–323) on canonical `Mathlib` and `TauCeti` carriers
under standard Lean axioms:

- `AxisBox`, `AxisBox.sliceBox`: axis-aligned half-open cuboidal boxes and uniform `m`-fold axis
  slicing, preserving total union (`iUnion_sliceBox_eq`) and pairwise disjointness
  (`pairwiseDisjoint_sliceBox`).
- `magnifiedSubset`, `magnifiedImage`, `intersectingPieces`, `RefinedPartitionIdx`,
  `refinedPartition`: local refinement of only the partition boxes intersecting
  `Ztilde = f(Xtilde)`, with canonical parent cover maps (`refinedBoxCoverMap`,
  `refinedGrownBoxCoverMap`).
- `originalMapper`, `slicedMapper`, `slicedMapperMap`, `slicedMapper_unrefined_faceOrderIso`:
  construction of the locally sliced Mapper `M̃`, its simplicial map to `M`, and the canonical
  face-poset order isomorphism identifying unrefined regions of `M̃` and `M`.
- `twiceRefinedGrownBoxCoverOn`, `twiceSlicedMapper`, `twiceSlicedMapperMap_eq_comp`: repeated
  two-step cover slicing and functorial composition of the induced simplicial refinement maps.

## Source correspondence

Formalizes Section `sec:multimapper`, Subsection `multi app 1` ("Local Refinement via Cover
Slicing") and Figure 2 (`pix/refinedcover.png`, ) of `main.tex`
(`arXiv:1903.02755v2`).
-/

public section

namespace Papers.arxiv_1903_02755

universe u v w

/-! ### Local refinement via cover slicing -/

section CoverSlicing

/-- An axis-aligned `d`-dimensional half-open box `∏ j, [lo j, hi j)` in `Fin d → ℝ`. -/
@[ext]
structure AxisBox (d : ℕ) where
  /-- Lower endpoint along each coordinate axis. -/
  lo : Fin d → ℝ
  /-- Upper endpoint along each coordinate axis. -/
  hi : Fin d → ℝ
  /-- Strict positivity of width along every coordinate axis. -/
  lo_lt_hi : ∀ j : Fin d, lo j < hi j

/-- Underlying subset `∏ j, [lo j, hi j)` of an axis-aligned box in `Fin d → ℝ`. -/
def AxisBox.toSet {d : ℕ} (B : AxisBox d) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun j ↦ Set.Ico (B.lo j) (B.hi j)

theorem AxisBox.toSet_def {d : ℕ} (B : AxisBox d) :
    B.toSet = Set.pi Set.univ fun j ↦ Set.Ico (B.lo j) (B.hi j) := by rfl

@[simp] theorem AxisBox.mem_toSet_iff {d : ℕ} {B : AxisBox d} {x : Fin d → ℝ} :
    x ∈ B.toSet ↔ ∀ j : Fin d, B.lo j ≤ x j ∧ x j < B.hi j := by
  simp [AxisBox.toSet_def]

theorem AxisBox.toSet_nonempty {d : ℕ} (B : AxisBox d) : B.toSet.Nonempty :=
  ⟨B.lo, AxisBox.mem_toSet_iff.mpr fun j ↦ ⟨le_rfl, B.lo_lt_hi j⟩⟩

/-- Open cuboidal bin obtained by expanding `B : AxisBox d` along each axis by proportional
overlap margin `g`. -/
def AxisBox.openBin {d : ℕ} (B : AxisBox d) (g : ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun j ↦
    Set.Ioo (B.lo j - g * (B.hi j - B.lo j)) (B.hi j + g * (B.hi j - B.lo j))

theorem AxisBox.openBin_def {d : ℕ} (B : AxisBox d) (g : ℝ) :
    B.openBin g = Set.pi Set.univ fun j ↦
      Set.Ioo (B.lo j - g * (B.hi j - B.lo j)) (B.hi j + g * (B.hi j - B.lo j)) := by rfl

@[simp] theorem AxisBox.mem_openBin_iff {d : ℕ} {B : AxisBox d} {g : ℝ} {x : Fin d → ℝ} :
    x ∈ B.openBin g ↔ ∀ j : Fin d,
      B.lo j - g * (B.hi j - B.lo j) < x j ∧ x j < B.hi j + g * (B.hi j - B.lo j) := by
  simp [AxisBox.openBin_def]

theorem AxisBox.isOpen_openBin {d : ℕ} (B : AxisBox d) (g : ℝ) : IsOpen (B.openBin g) := by
  rw [AxisBox.openBin_def]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

theorem AxisBox.toSet_subset_openBin {d : ℕ} (B : AxisBox d) {g : ℝ} (hg : 0 < g) :
    B.toSet ⊆ B.openBin g := by
  intro x hx
  rw [AxisBox.mem_toSet_iff] at hx
  rw [AxisBox.mem_openBin_iff]
  intro j
  have hpos : 0 < g * (B.hi j - B.lo j) := mul_pos hg (sub_pos.mpr (B.lo_lt_hi j))
  exact ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩

theorem AxisBox.openBin_mono {d : ℕ} {B₁ B₂ : AxisBox d} {g : ℝ} (hg : 0 ≤ g)
    (hlo : ∀ j, B₂.lo j ≤ B₁.lo j) (hhi : ∀ j, B₁.hi j ≤ B₂.hi j) :
    B₁.openBin g ⊆ B₂.openBin g := by
  intro x hx
  rw [AxisBox.mem_openBin_iff] at hx ⊢
  intro j
  have hmul : g * (B₁.hi j - B₁.lo j) ≤ g * (B₂.hi j - B₂.lo j) :=
    mul_le_mul_of_nonneg_left (by linarith [hlo j, hhi j]) hg
  exact ⟨by linarith [(hx j).1, hlo j], by linarith [(hx j).2, hhi j]⟩

/-- Sub-box indexed by `k : Fin d → Fin m` obtained by slicing `B : AxisBox d` into `m` equal
intervals along each coordinate axis. -/
noncomputable def AxisBox.sliceBox {d : ℕ} (B : AxisBox d) (m : ℕ) (hm : 0 < m)
    (k : Fin d → Fin m) : AxisBox d where
  lo j := B.lo j + ((k j : ℕ) : ℝ) / (m : ℝ) * (B.hi j - B.lo j)
  hi j := B.lo j + (((k j : ℕ) : ℝ) + 1) / (m : ℝ) * (B.hi j - B.lo j)
  lo_lt_hi j := by
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hlt : ((k j : ℕ) : ℝ) / m < (((k j : ℕ) : ℝ) + 1) / m :=
      div_lt_div_of_pos_right (by linarith) hmR
    have hdiff : 0 < B.hi j - B.lo j := sub_pos.mpr (B.lo_lt_hi j)
    linarith [mul_lt_mul_of_pos_right hlt hdiff]

@[simp] theorem AxisBox.sliceBox_lo {d : ℕ} (B : AxisBox d) (m : ℕ) (hm : 0 < m)
    (k : Fin d → Fin m) (j : Fin d) :
    (B.sliceBox m hm k).lo j = B.lo j + ((k j : ℕ) : ℝ) / (m : ℝ) * (B.hi j - B.lo j) := by
  rfl

@[simp] theorem AxisBox.sliceBox_hi {d : ℕ} (B : AxisBox d) (m : ℕ) (hm : 0 < m)
    (k : Fin d → Fin m) (j : Fin d) :
    (B.sliceBox m hm k).hi j =
      B.lo j + (((k j : ℕ) : ℝ) + 1) / (m : ℝ) * (B.hi j - B.lo j) := by
  rfl

/-- Every sliced sub-box has coordinate width `(B.hi j - B.lo j) / m`. -/
theorem AxisBox.sliceBox_width {d : ℕ} (B : AxisBox d) (m : ℕ) (hm : 0 < m)
    (k : Fin d → Fin m) (j : Fin d) :
    (B.sliceBox m hm k).hi j - (B.sliceBox m hm k).lo j = (B.hi j - B.lo j) / (m : ℝ) := by
  rw [AxisBox.sliceBox_hi, AxisBox.sliceBox_lo]
  ring

theorem AxisBox.lo_le_sliceBox_lo {d : ℕ} (B : AxisBox d) (m : ℕ) (hm : 0 < m)
    (k : Fin d → Fin m) (j : Fin d) :
    B.lo j ≤ (B.sliceBox m hm k).lo j := by
  rw [AxisBox.sliceBox_lo]
  have hnonneg : 0 ≤ ((k j : ℕ) : ℝ) / (m : ℝ) * (B.hi j - B.lo j) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (sub_pos.mpr (B.lo_lt_hi j)).le
  linarith

theorem AxisBox.sliceBox_hi_le_hi {d : ℕ} (B : AxisBox d) (m : ℕ) (hm : 0 < m)
    (k : Fin d → Fin m) (j : Fin d) :
    (B.sliceBox m hm k).hi j ≤ B.hi j := by
  rw [AxisBox.sliceBox_hi]
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk1 : ((k j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (k j).isLt
  have hdiv : (((k j : ℕ) : ℝ) + 1) / (m : ℝ) ≤ 1 := (div_le_one hmR).mpr hk1
  have hdiff : 0 ≤ B.hi j - B.lo j := (sub_pos.mpr (B.lo_lt_hi j)).le
  calc
    B.lo j + (((k j : ℕ) : ℝ) + 1) / (m : ℝ) * (B.hi j - B.lo j)
      ≤ B.lo j + 1 * (B.hi j - B.lo j) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hdiv hdiff) (B.lo j)
    _ = B.hi j := by ring

/-- Every `m`-sliced sub-box is contained in its parent box. -/
theorem sliceBox_subset {d : ℕ} (B : AxisBox d) (m : ℕ) (hm : 0 < m) (k : Fin d → Fin m) :
    (B.sliceBox m hm k).toSet ⊆ B.toSet := by
  intro x hx
  rw [AxisBox.mem_toSet_iff] at hx ⊢
  exact fun j ↦ ⟨(B.lo_le_sliceBox_lo m hm k j).trans (hx j).1,
    (hx j).2.trans_le (B.sliceBox_hi_le_hi m hm k j)⟩

/-- Uniformly growing a sliced sub-box with overlap `g ≥ 0` stays inside the grown parent bin. -/
theorem sliceBox_openBin_subset {d : ℕ} (B : AxisBox d) (m : ℕ) (hm : 0 < m)
    (k : Fin d → Fin m) {g : ℝ} (hg : 0 ≤ g) :
    (B.sliceBox m hm k).openBin g ⊆ B.openBin g :=
  AxisBox.openBin_mono hg (B.lo_le_sliceBox_lo m hm k) (B.sliceBox_hi_le_hi m hm k)

/-- The `m ^ d` sliced sub-boxes cover `B.toSet` exactly. -/
theorem iUnion_sliceBox_eq {d : ℕ} (B : AxisBox d) (m : ℕ) (hm : 0 < m) :
    (⋃ k : Fin d → Fin m, (B.sliceBox m hm k).toSet) = B.toSet := by
  refine Set.Subset.antisymm (Set.iUnion_subset (sliceBox_subset B m hm)) fun x hx ↦ ?_
  rw [AxisBox.mem_toSet_iff] at hx
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let t : Fin d → ℝ := fun j ↦ (x j - B.lo j) / (B.hi j - B.lo j) * (m : ℝ)
  have ht0 : ∀ j, 0 ≤ t j := fun j ↦
    mul_nonneg (div_nonneg (sub_nonneg.mpr (hx j).1) (sub_pos.mpr (B.lo_lt_hi j)).le) hmR.le
  have htm : ∀ j, t j < m := fun j ↦ by
    have hdiff : 0 < B.hi j - B.lo j := sub_pos.mpr (B.lo_lt_hi j)
    have hdiv1 : (x j - B.lo j) / (B.hi j - B.lo j) < 1 :=
      (div_lt_one hdiff).mpr (sub_lt_sub_right (hx j).2 (B.lo j))
    simpa [t] using mul_lt_mul_of_pos_right hdiv1 hmR
  let k : Fin d → Fin m := fun j ↦ ⟨⌊t j⌋₊, (Nat.floor_lt (ht0 j)).mpr (htm j)⟩
  refine Set.mem_iUnion.mpr ⟨k, AxisBox.mem_toSet_iff.mpr fun j ↦ ?_⟩
  have hdiff : 0 < B.hi j - B.lo j := sub_pos.mpr (B.lo_lt_hi j)
  rw [AxisBox.sliceBox_lo, AxisBox.sliceBox_hi]
  have hle : ((k j : ℕ) : ℝ) / (m : ℝ) * (B.hi j - B.lo j) ≤ x j - B.lo j := by
    have hfl : ((k j : ℕ) : ℝ) ≤ t j := Nat.floor_le (ht0 j)
    exact (le_div_iff₀ hdiff).mp ((div_le_iff₀ hmR).mpr hfl)
  have hlt : x j - B.lo j < (((k j : ℕ) : ℝ) + 1) / (m : ℝ) * (B.hi j - B.lo j) := by
    have hfl : t j < ((k j : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one (t j)
    exact (div_lt_iff₀ hdiff).mp ((lt_div_iff₀ hmR).mpr hfl)
  exact ⟨by linarith, by linarith⟩

/-- Distinct `m`-sliced sub-boxes of `B` are pairwise disjoint. -/
theorem pairwiseDisjoint_sliceBox {d : ℕ} (B : AxisBox d) (m : ℕ) (hm : 0 < m) :
    Pairwise (Function.onFun Disjoint fun k : Fin d → Fin m ↦ (B.sliceBox m hm k).toSet) := by
  intro k₁ k₂ hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rw [AxisBox.mem_toSet_iff] at hx₁ hx₂
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdiff : 0 < B.hi j - B.lo j := sub_pos.mpr (B.lo_lt_hi j)
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · have hk : (((k₁ j : ℕ) : ℝ) + 1) ≤ ((k₂ j : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    have hmul : (((k₁ j : ℕ) : ℝ) + 1) / (m : ℝ) * (B.hi j - B.lo j) ≤
        ((k₂ j : ℕ) : ℝ) / (m : ℝ) * (B.hi j - B.lo j) :=
      mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hmR).mpr hk) hdiff.le
    have h1 := (hx₁ j).2
    have h2 := (hx₂ j).1
    rw [AxisBox.sliceBox_hi] at h1
    rw [AxisBox.sliceBox_lo] at h2
    linarith
  · have hk : (((k₂ j : ℕ) : ℝ) + 1) ≤ ((k₁ j : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hgt
    have hmul : (((k₂ j : ℕ) : ℝ) + 1) / (m : ℝ) * (B.hi j - B.lo j) ≤
        ((k₁ j : ℕ) : ℝ) / (m : ℝ) * (B.hi j - B.lo j) :=
      mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hmR).mpr hk) hdiff.le
    have h1 := (hx₁ j).1
    have h2 := (hx₂ j).2
    rw [AxisBox.sliceBox_lo] at h1
    rw [AxisBox.sliceBox_hi] at h2
    linarith

/-- Data subset `X̃ = ⋃ w ∈ S, C w` spanned by clusters of the nodes `S` selected for
magnification. -/
def magnifiedSubset {X V : Type*} (C : V → Set X) (S : Set V) : Set X :=
  ⋃ w ∈ S, C w

theorem magnifiedSubset_def {X V : Type*} (C : V → Set X) (S : Set V) :
    magnifiedSubset C S = ⋃ w ∈ S, C w := by rfl

@[simp] theorem mem_magnifiedSubset_iff {X V : Type*} {C : V → Set X} {S : Set V} {x : X} :
    x ∈ magnifiedSubset C S ↔ ∃ w ∈ S, x ∈ C w := by
  simp [magnifiedSubset_def]

/-- Lens image `Z̃ = f(X̃)` of the selected data subset `magnifiedSubset C S`. -/
def magnifiedImage {X V Z : Type*} (f : X → Z) (C : V → Set X) (S : Set V) : Set Z :=
  f '' magnifiedSubset C S

theorem magnifiedImage_def {X V Z : Type*} (f : X → Z) (C : V → Set X) (S : Set V) :
    magnifiedImage f C S = f '' magnifiedSubset C S := by rfl

@[simp] theorem mem_magnifiedImage_iff {X V Z : Type*} {f : X → Z} {C : V → Set X} {S : Set V}
    {z : Z} : z ∈ magnifiedImage f C S ↔ ∃ x ∈ magnifiedSubset C S, f x = z := by rfl

/-- Subset `P'` of partition indices whose boxes intersect `Ztilde`. -/
def intersectingPieces {ι : Type*} {d : ℕ} (P : ι → AxisBox d) (Ztilde : Set (Fin d → ℝ)) :
    Set ι :=
  {i : ι | ((P i).toSet ∩ Ztilde).Nonempty}

theorem intersectingPieces_def {ι : Type*} {d : ℕ} (P : ι → AxisBox d)
    (Ztilde : Set (Fin d → ℝ)) :
    intersectingPieces P Ztilde = {i : ι | ((P i).toSet ∩ Ztilde).Nonempty} := by rfl

@[simp] theorem mem_intersectingPieces_iff {ι : Type*} {d : ℕ} {P : ι → AxisBox d}
    {Ztilde : Set (Fin d → ℝ)} {i : ι} :
    i ∈ intersectingPieces P Ztilde ↔ ((P i).toSet ∩ Ztilde).Nonempty := by rfl

/-- Index type `(P \ P') ⊔ (P' × (Fin d → Fin m))` of the locally `m`-refined box partition. -/
abbrev RefinedPartitionIdx {ι : Type*} {d : ℕ} (P : ι → AxisBox d)
    (Ztilde : Set (Fin d → ℝ)) (m : ℕ) : Type _ :=
  {i : ι // i ∉ intersectingPieces P Ztilde} ⊕
    ({i : ι // i ∈ intersectingPieces P Ztilde} × (Fin d → Fin m))

/-- Locally refined partition `P̃ = (P \ P') ∪ P''` keeping non-intersecting boxes untouched and
slicing intersecting boxes into `m` equal pieces along each axis. -/
noncomputable def refinedPartition {ι : Type*} {d : ℕ} (P : ι → AxisBox d)
    (Ztilde : Set (Fin d → ℝ)) (m : ℕ) (hm : 0 < m) :
    RefinedPartitionIdx P Ztilde m → AxisBox d
  | Sum.inl i => P i.1
  | Sum.inr (i, k) => (P i.1).sliceBox m hm k

theorem refinedPartition_def {ι : Type*} {d : ℕ} (P : ι → AxisBox d)
    (Ztilde : Set (Fin d → ℝ)) (m : ℕ) (hm : 0 < m) :
    refinedPartition P Ztilde m hm = fun idx ↦ match idx with
      | Sum.inl i => P i.1
      | Sum.inr (i, k) => (P i.1).sliceBox m hm k := by rfl

@[simp] theorem refinedPartition_inl {ι : Type*} {d : ℕ} (P : ι → AxisBox d)
    (Ztilde : Set (Fin d → ℝ)) (m : ℕ) (hm : 0 < m)
    (i : {i : ι // i ∉ intersectingPieces P Ztilde}) :
    refinedPartition P Ztilde m hm (Sum.inl i) = P i.1 := by rfl

@[simp] theorem refinedPartition_inr {ι : Type*} {d : ℕ} (P : ι → AxisBox d)
    (Ztilde : Set (Fin d → ℝ)) (m : ℕ) (hm : 0 < m)
    (i : {i : ι // i ∈ intersectingPieces P Ztilde}) (k : Fin d → Fin m) :
    refinedPartition P Ztilde m hm (Sum.inr (i, k)) = (P i.1).sliceBox m hm k := by rfl

/-- Local box slicing preserves the total union of the partition. -/
theorem iUnion_refinedPartition_eq {ι : Type*} {d : ℕ} (P : ι → AxisBox d)
    (Ztilde : Set (Fin d → ℝ)) (m : ℕ) (hm : 0 < m) :
    (⋃ idx : RefinedPartitionIdx P Ztilde m, (refinedPartition P Ztilde m hm idx).toSet) =
      ⋃ i : ι, (P i).toSet := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i | ⟨i, k⟩, hx⟩
    · exact ⟨i.1, hx⟩
    · exact ⟨i.1, sliceBox_subset (P i.1) m hm k hx⟩
  · rintro ⟨i, hx⟩
    by_cases hi : i ∈ intersectingPieces P Ztilde
    · rw [← iUnion_sliceBox_eq (P i) m hm, Set.mem_iUnion] at hx
      obtain ⟨k, hk⟩ := hx
      exact ⟨Sum.inr (⟨i, hi⟩, k), hk⟩
    · exact ⟨Sum.inl ⟨i, hi⟩, hx⟩

/-- Local box slicing preserves pairwise disjointness of a box partition. -/
theorem pairwiseDisjoint_refinedPartition {ι : Type*} {d : ℕ} {P : ι → AxisBox d}
    (hP : Pairwise (Function.onFun Disjoint fun i : ι ↦ (P i).toSet)) (Ztilde : Set (Fin d → ℝ))
    (m : ℕ) (hm : 0 < m) :
    Pairwise (Function.onFun Disjoint fun idx : RefinedPartitionIdx P Ztilde m ↦
      (refinedPartition P Ztilde m hm idx).toSet) := by
  intro idx₁ idx₂ hne
  rcases idx₁ with i₁ | ⟨i₁, k₁⟩ <;> rcases idx₂ with i₂ | ⟨i₂, k₂⟩
  · exact hP (fun h ↦ hne (congrArg Sum.inl (Subtype.ext h)))
  · have hij : i₁.1 ≠ i₂.1 := fun h ↦ i₁.2 (h ▸ i₂.2)
    exact (hP hij).mono_right (sliceBox_subset (P i₂.1) m hm k₂)
  · have hij : i₁.1 ≠ i₂.1 := fun h ↦ i₂.2 (h ▸ i₁.2)
    exact (hP hij).mono_left (sliceBox_subset (P i₁.1) m hm k₁)
  · by_cases hi : i₁ = i₂
    · subst hi
      have hk : k₁ ≠ k₂ := fun h ↦ hne (by rw [h])
      exact pairwiseDisjoint_sliceBox (P i₁.1) m hm hk
    · exact (hP fun h ↦ hi (Subtype.ext h)).mono
        (sliceBox_subset (P i₁.1) m hm k₁) (sliceBox_subset (P i₂.1) m hm k₂)

/-- Canonical parent-box projection from the locally refined index set to the original index set. -/
def refinedPartitionParent {ι : Type*} {d : ℕ} {P : ι → AxisBox d}
    {Ztilde : Set (Fin d → ℝ)} {m : ℕ} : RefinedPartitionIdx P Ztilde m → ι
  | Sum.inl i => i.1
  | Sum.inr (i, _) => i.1

@[simp] theorem refinedPartitionParent_inl {ι : Type*} {d : ℕ} {P : ι → AxisBox d}
    {Ztilde : Set (Fin d → ℝ)} {m : ℕ} (i : {i : ι // i ∉ intersectingPieces P Ztilde}) :
    refinedPartitionParent (Sum.inl i : RefinedPartitionIdx P Ztilde m) = i.1 := by rfl

@[simp] theorem refinedPartitionParent_inr {ι : Type*} {d : ℕ} {P : ι → AxisBox d}
    {Ztilde : Set (Fin d → ℝ)} {m : ℕ} (i : {i : ι // i ∈ intersectingPieces P Ztilde})
    (k : Fin d → Fin m) :
    refinedPartitionParent (Sum.inr (i, k) : RefinedPartitionIdx P Ztilde m) = i.1 := by rfl

/-- Every piece of `refinedPartition` is contained in its parent box in `P`. -/
theorem refinedPartition_refines {ι : Type*} {d : ℕ} (P : ι → AxisBox d)
    (Ztilde : Set (Fin d → ℝ)) (m : ℕ) (hm : 0 < m)
    (idx : RefinedPartitionIdx P Ztilde m) :
    (refinedPartition P Ztilde m hm idx).toSet ⊆ (P (refinedPartitionParent idx)).toSet := by
  rcases idx with i | ⟨i, k⟩
  · exact Set.Subset.rfl
  · exact sliceBox_subset (P i.1) m hm k

/-- Every uniformly overlap-grown bin of `refinedPartition` is contained in its grown parent bin. -/
theorem refinedPartition_openBin_subset_parent {ι : Type*} {d : ℕ} (P : ι → AxisBox d)
    (Ztilde : Set (Fin d → ℝ)) (m : ℕ) (hm : 0 < m) {g : ℝ} (hg : 0 ≤ g)
    (idx : RefinedPartitionIdx P Ztilde m) :
    (refinedPartition P Ztilde m hm idx).openBin g ⊆
      (P (refinedPartitionParent idx)).openBin g := by
  rcases idx with i | ⟨i, k⟩
  · exact Set.Subset.rfl
  · exact sliceBox_openBin_subset (P i.1) m hm k hg

/-- Cover of `A : Set (Fin d → ℝ)` given directly by an indexed box family `P`. -/
@[expose] def boxCoverOn {ι : Type*} {d : ℕ} (P : ι → AxisBox d) (A : Set (Fin d → ℝ))
    (hcov : A ⊆ ⋃ i, (P i).toSet) : CoverOn A :=
  ⟨ι, fun i ↦ (P i).toSet, hcov⟩

theorem boxCoverOn_def {ι : Type*} {d : ℕ} (P : ι → AxisBox d) (A : Set (Fin d → ℝ))
    (hcov : A ⊆ ⋃ i, (P i).toSet) :
    boxCoverOn P A hcov = ⟨ι, fun i ↦ (P i).toSet, hcov⟩ := by rfl

/-- Cover of `A` given by the locally refined partition `refinedPartition P Ztilde m hm`. -/
@[expose] noncomputable def refinedBoxCoverOn {ι : Type*} {d : ℕ} (P : ι → AxisBox d)
    (Ztilde : Set (Fin d → ℝ)) (m : ℕ) (hm : 0 < m) (A : Set (Fin d → ℝ))
    (hcov : A ⊆ ⋃ i, (P i).toSet) : CoverOn A :=
  ⟨RefinedPartitionIdx P Ztilde m, fun idx ↦ (refinedPartition P Ztilde m hm idx).toSet,
    (iUnion_refinedPartition_eq P Ztilde m hm).symm ▸ hcov⟩

theorem refinedBoxCoverOn_def {ι : Type*} {d : ℕ} (P : ι → AxisBox d)
    (Ztilde : Set (Fin d → ℝ)) (m : ℕ) (hm : 0 < m) (A : Set (Fin d → ℝ))
    (hcov : A ⊆ ⋃ i, (P i).toSet) :
    refinedBoxCoverOn P Ztilde m hm A hcov =
      ⟨RefinedPartitionIdx P Ztilde m, fun idx ↦ (refinedPartition P Ztilde m hm idx).toSet,
        (iUnion_refinedPartition_eq P Ztilde m hm).symm ▸ hcov⟩ := by rfl

/-- Canonical map of covers from the locally refined box cover back to the original box cover. -/
def refinedBoxCoverMap {ι : Type*} {d : ℕ} (P : ι → AxisBox d) (Ztilde : Set (Fin d → ℝ))
    (m : ℕ) (hm : 0 < m) (A : Set (Fin d → ℝ)) (hcov : A ⊆ ⋃ i, (P i).toSet) :
    CoverMap (refinedBoxCoverOn P Ztilde m hm A hcov) (boxCoverOn P A hcov) :=
  ⟨refinedPartitionParent, refinedPartition_refines P Ztilde m hm⟩

theorem refinedBoxCoverMap_def {ι : Type*} {d : ℕ} (P : ι → AxisBox d) (Ztilde : Set (Fin d → ℝ))
    (m : ℕ) (hm : 0 < m) (A : Set (Fin d → ℝ)) (hcov : A ⊆ ⋃ i, (P i).toSet) :
    refinedBoxCoverMap P Ztilde m hm A hcov =
      ⟨refinedPartitionParent, refinedPartition_refines P Ztilde m hm⟩ := by rfl

@[simp] theorem refinedBoxCoverMap_apply {ι : Type*} {d : ℕ} (P : ι → AxisBox d)
    (Ztilde : Set (Fin d → ℝ)) (m : ℕ) (hm : 0 < m) (A : Set (Fin d → ℝ))
    (hcov : A ⊆ ⋃ i, (P i).toSet) (idx : RefinedPartitionIdx P Ztilde m) :
    refinedBoxCoverMap P Ztilde m hm A hcov idx = refinedPartitionParent idx := by rfl

/-- Open cover of `A` obtained by growing each box of `P` with proportional overlap `g > 0`. -/
@[expose] def grownBoxCoverOn {ι : Type*} {d : ℕ} (P : ι → AxisBox d) {g : ℝ} (hg : 0 < g)
    (A : Set (Fin d → ℝ)) (hcov : A ⊆ ⋃ i, (P i).toSet) : CoverOn A :=
  ⟨ι, fun i ↦ (P i).openBin g,
    hcov.trans (Set.iUnion_mono fun i ↦ (P i).toSet_subset_openBin hg)⟩

/-- Open cover of `A` obtained by growing each box of `refinedPartition` with overlap `g > 0`. -/
@[expose] noncomputable def refinedGrownBoxCoverOn {ι : Type*} {d : ℕ} (P : ι → AxisBox d)
    (Ztilde : Set (Fin d → ℝ)) (m : ℕ) (hm : 0 < m) {g : ℝ} (hg : 0 < g)
    (A : Set (Fin d → ℝ)) (hcov : A ⊆ ⋃ i, (P i).toSet) : CoverOn A :=
  ⟨RefinedPartitionIdx P Ztilde m, fun idx ↦ (refinedPartition P Ztilde m hm idx).openBin g,
    ((iUnion_refinedPartition_eq P Ztilde m hm).symm ▸ hcov).trans
      (Set.iUnion_mono fun idx ↦ (refinedPartition P Ztilde m hm idx).toSet_subset_openBin hg)⟩

/-- Canonical map of covers from the locally refined overlap-grown cover back to the original
overlap-grown cover, inducing a simplicial refinement map between their Mappers. -/
def refinedGrownBoxCoverMap {ι : Type*} {d : ℕ} (P : ι → AxisBox d)
    (Ztilde : Set (Fin d → ℝ)) (m : ℕ) (hm : 0 < m) {g : ℝ} (hg : 0 < g)
    (A : Set (Fin d → ℝ)) (hcov : A ⊆ ⋃ i, (P i).toSet) :
    CoverMap (refinedGrownBoxCoverOn P Ztilde m hm hg A hcov) (grownBoxCoverOn P hg A hcov) :=
  ⟨refinedPartitionParent, refinedPartition_openBin_subset_parent P Ztilde m hm hg.le⟩

theorem refinedGrownBoxCoverMap_def {ι : Type*} {d : ℕ} (P : ι → AxisBox d)
    (Ztilde : Set (Fin d → ℝ)) (m : ℕ) (hm : 0 < m) {g : ℝ} (hg : 0 < g)
    (A : Set (Fin d → ℝ)) (hcov : A ⊆ ⋃ i, (P i).toSet) :
    refinedGrownBoxCoverMap P Ztilde m hm hg A hcov =
      ⟨refinedPartitionParent, refinedPartition_openBin_subset_parent P Ztilde m hm hg.le⟩ := by
  rfl

@[simp] theorem refinedGrownBoxCoverMap_apply {ι : Type*} {d : ℕ} (P : ι → AxisBox d)
    (Ztilde : Set (Fin d → ℝ)) (m : ℕ) (hm : 0 < m) {g : ℝ} (hg : 0 < g)
    (A : Set (Fin d → ℝ)) (hcov : A ⊆ ⋃ i, (P i).toSet)
    (idx : RefinedPartitionIdx P Ztilde m) :
    refinedGrownBoxCoverMap P Ztilde m hm hg A hcov idx = refinedPartitionParent idx := by rfl

section Step5Slicing

variable {X V V₁ V₂ ι : Type*} {d : ℕ}

private def mapperMapOfCoverMap {Z : Type*} [TopologicalSpace X] (f : X → Z)
    {U V : CoverOn (Set.range f)} [DecidableEq (PullbackIdx f V.sets)] (ξ : CoverMap U V) :
    PreAbstractSimplicialComplex.SimplicialMap
      (mapper f U.sets).toPreAbstractSimplicialComplex
      (mapper f V.sets).toPreAbstractSimplicialComplex where
  toFun := let _ : DecidableEq (pullbackCoverOn f V).Idx := ‹_›
    absNerveMap (pullbackCoverOn_nonempty f U) (pullbackCoverOn_nonempty f V)
      (pullbackCoverMap f ξ)
  map_face' σ hσ := by
    let _ : DecidableEq (pullbackCoverOn f V).Idx := ‹_›
    have hmem : ∀ {W : CoverOn (Set.range f)} {τ : Finset (PullbackIdx f W.sets)},
        τ ∈ (mapper f W.sets).toPreAbstractSimplicialComplex ↔
          τ ∈ (coverNerve (pullbackCoverOn f W).sets
            (pullbackCoverOn_nonempty f W)).toPreAbstractSimplicialComplex := fun {_ _} ↦
      (AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.trans mem_mapper_iff).trans
        (AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.trans
          mem_coverNerve_iff).symm
    exact hmem.mpr ((absNerveMap (pullbackCoverOn_nonempty f U) (pullbackCoverOn_nonempty f V)
      (pullbackCoverMap f ξ)).map_face (hmem.mp hσ))

section OneStep

variable (f : X → Fin d → ℝ) (C : V → Set X) (S : Set V) (P : ι → AxisBox d)
  (m : ℕ) (hm : 0 < m) {g : ℝ} (hg : 0 < g) (hcov : Set.range f ⊆ ⋃ i, (P i).toSet)

/-- Original overlap-grown box cover on `Set.range f` before Step 5 slicing. -/
@[expose] def originalGrownBoxCoverOn : CoverOn (Set.range f) :=
  grownBoxCoverOn P hg (Set.range f) hcov

@[simp] theorem originalGrownBoxCoverOn_sets (i : ι) :
    (originalGrownBoxCoverOn f P hg hcov).sets i = (P i).openBin g := rfl

/-- Step 5 overlap-grown box cover on `Set.range f` sliced along `magnifiedImage f C S`. -/
@[expose] noncomputable def slicedGrownBoxCoverOn : CoverOn (Set.range f) :=
  refinedGrownBoxCoverOn P (magnifiedImage f C S) m hm hg (Set.range f) hcov

@[simp] theorem slicedGrownBoxCoverOn_sets
    (idx : RefinedPartitionIdx P (magnifiedImage f C S) m) :
    (slicedGrownBoxCoverOn f C S P m hm hg hcov).sets idx =
      (refinedPartition P (magnifiedImage f C S) m hm idx).openBin g := rfl

/-- Original Mapper `M` built from `originalGrownBoxCoverOn f P hg hcov`. -/
@[expose] def originalMapper [TopologicalSpace X] :
    AbstractSimplicialComplex (PullbackIdx f (originalGrownBoxCoverOn f P hg hcov).sets) :=
  mapper f (originalGrownBoxCoverOn f P hg hcov).sets

@[simp] theorem mem_originalMapper_iff [TopologicalSpace X]
    (σ : Finset (PullbackIdx f (originalGrownBoxCoverOn f P hg hcov).sets)) :
    σ ∈ originalMapper f P hg hcov ↔ σ.Nonempty ∧
      (⋂ idx ∈ σ, pullbackCover f (originalGrownBoxCoverOn f P hg hcov).sets idx).Nonempty :=
  mem_mapper_iff

/-- Step 5 sliced Mapper `M̃` built from `slicedGrownBoxCoverOn f C S P m hm hg hcov`. -/
@[expose] noncomputable def slicedMapper [TopologicalSpace X] :
    AbstractSimplicialComplex
      (PullbackIdx f (slicedGrownBoxCoverOn f C S P m hm hg hcov).sets) :=
  mapper f (slicedGrownBoxCoverOn f C S P m hm hg hcov).sets

@[simp] theorem mem_slicedMapper_iff [TopologicalSpace X]
    (σ : Finset (PullbackIdx f (slicedGrownBoxCoverOn f C S P m hm hg hcov).sets)) :
    σ ∈ slicedMapper f C S P m hm hg hcov ↔ σ.Nonempty ∧ (⋂ idx ∈ σ,
      pullbackCover f (slicedGrownBoxCoverOn f C S P m hm hg hcov).sets idx).Nonempty :=
  mem_mapper_iff

/-- Induced simplicial refinement map from `slicedMapper` back to `originalMapper`. -/
noncomputable def slicedMapperMap [TopologicalSpace X]
    [hdec : DecidableEq (PullbackIdx f (originalGrownBoxCoverOn f P hg hcov).sets)] :
    PreAbstractSimplicialComplex.SimplicialMap
      (slicedMapper f C S P m hm hg hcov).toPreAbstractSimplicialComplex
      (originalMapper f P hg hcov).toPreAbstractSimplicialComplex :=
  mapperMapOfCoverMap f
    (refinedGrownBoxCoverMap P (magnifiedImage f C S) m hm hg (Set.range f) hcov)

@[simp] theorem slicedMapperMap_apply [TopologicalSpace X]
    [DecidableEq (PullbackIdx f (originalGrownBoxCoverOn f P hg hcov).sets)]
    (idx : PullbackIdx f (slicedGrownBoxCoverOn f C S P m hm hg hcov).sets) :
    slicedMapperMap f C S P m hm hg hcov idx = pullbackCoverMap f
      (refinedGrownBoxCoverMap P (magnifiedImage f C S) m hm hg (Set.range f) hcov) idx := by
  let _ : DecidableEq (pullbackCoverOn f (originalGrownBoxCoverOn f P hg hcov)).Idx := ‹_›
  exact absNerveMap_apply (pullbackCoverOn_nonempty f _) (pullbackCoverOn_nonempty f _)
    (pullbackCoverMap f _) idx

/-- Unrefined bins (`Sum.inl i`) in `slicedGrownBoxCoverOn` equal the original grown bins. -/
theorem slicedGrownBoxCoverOn_sets_inl
    (i : {i : ι // i ∉ intersectingPieces P (magnifiedImage f C S)}) :
    (slicedGrownBoxCoverOn f C S P m hm hg hcov).sets (Sum.inl i) =
      (originalGrownBoxCoverOn f P hg hcov).sets i.1 := by
  rw [slicedGrownBoxCoverOn_sets, refinedPartition_inl, originalGrownBoxCoverOn_sets]

/-- Unrefined partition boxes are disjoint from `magnifiedImage f C S`. -/
theorem slicedGrownBoxCoverOn_unrefined_disjoint
    (i : {i : ι // i ∉ intersectingPieces P (magnifiedImage f C S)}) :
    Disjoint (P i.1).toSet (magnifiedImage f C S) :=
  Set.disjoint_left.mpr fun z hzP hzM ↦ i.2 (mem_intersectingPieces_iff.mpr ⟨z, hzP, hzM⟩)

/-- Refined bins (`Sum.inr (i, k)`) in `slicedGrownBoxCoverOn` are grown `m`-sliced sub-boxes. -/
theorem slicedGrownBoxCoverOn_sets_inr
    (i : {i : ι // i ∈ intersectingPieces P (magnifiedImage f C S)}) (k : Fin d → Fin m) :
    (slicedGrownBoxCoverOn f C S P m hm hg hcov).sets (Sum.inr (i, k)) =
      ((P i.1).sliceBox m hm k).openBin g := by
  rw [slicedGrownBoxCoverOn_sets, refinedPartition_inr]

/-- Every refined box `Sum.inr (i, k)` has coordinate width reduced by factor `m`. -/
theorem refinedPartition_inr_width (Ztilde : Set (Fin d → ℝ))
    (i : {i : ι // i ∈ intersectingPieces P Ztilde}) (k : Fin d → Fin m) (j : Fin d) :
    (refinedPartition P Ztilde m hm (Sum.inr (i, k))).hi j -
        (refinedPartition P Ztilde m hm (Sum.inr (i, k))).lo j =
      ((P i.1).hi j - (P i.1).lo j) / (m : ℝ) := by
  rw [refinedPartition_inr, AxisBox.sliceBox_width]

private theorem pullbackCoverMap_fst {X Z : Type*} [TopologicalSpace X] (f : X → Z)
    {U V : CoverOn (Set.range f)} (ξ : CoverMap U V) (idx : PullbackIdx f U.sets) :
    (pullbackCoverMap f ξ idx).1 = ξ idx.1 := by
  rcases idx with ⟨a, c⟩
  rw [pullbackCoverMap_apply]

private theorem pullbackCoverMap_snd_eq_mk {X Z : Type*} [TopologicalSpace X] (f : X → Z)
    {U V : CoverOn (Set.range f)} (ξ : CoverMap U V) (a : U.Idx)
    {c : PathComponentIdx (f ⁻¹' U.sets a)} {x : ↥(f ⁻¹' U.sets a)}
    (hc : c = pathComponentMk x) :
    (pullbackCoverMap f ξ ⟨a, c⟩).2 ≍
      pathComponentMk (V := f ⁻¹' V.sets (ξ a)) ⟨x.1, ξ.subset a x.2⟩ := by
  subst hc
  rw [pullbackCoverMap_apply, pathComponentMap_mk]

private theorem pathComponentMk_heq {X : Type*} [TopologicalSpace X] {U V : Set X}
    (h : U = V) (x : X) (hxU : x ∈ U) (hxV : x ∈ V) :
    pathComponentMk ⟨x, hxU⟩ ≍ pathComponentMk ⟨x, hxV⟩ := by
  subst h
  rfl

private theorem pathComponentMap_heq_of_mk {X : Type*} [TopologicalSpace X]
    {U V W : Set X} (hUV : U ⊆ V) (hWU : W = U) {p : PathComponentIdx U} {x : ↥W}
    (hp : p ≍ pathComponentMk (V := W) x) :
    pathComponentMap hUV p ≍ pathComponentMk (V := V) ⟨x.1, hUV (hWU ▸ x.2)⟩ := by
  subst hWU
  obtain rfl := eq_of_heq hp
  rw [pathComponentMap_mk]

private theorem pullbackCover_sigma_eq {X Z ι : Type*} [TopologicalSpace X] (f : X → Z)
    {U : ι → Set Z} {i j : ι} (hij : i = j) {c : PathComponentIdx (f ⁻¹' U i)}
    {d : PathComponentIdx (f ⁻¹' U j)} (hcd : c ≍ d) :
    pullbackCover f U ⟨i, c⟩ = pullbackCover f U ⟨j, d⟩ := by
  subst hij
  obtain rfl := eq_of_heq hcd
  rfl

/-- Vertex bijection between unrefined vertices of `slicedMapper` and `originalMapper`. -/
noncomputable def slicedUnrefinedVertexEquiv [TopologicalSpace X] :
    ↥{idx : PullbackIdx f (slicedGrownBoxCoverOn f C S P m hm hg hcov).sets |
        ∃ i, idx.1 = Sum.inl i} ≃
      ↥{idx : PullbackIdx f (originalGrownBoxCoverOn f P hg hcov).sets |
        idx.1 ∉ intersectingPieces P (magnifiedImage f C S)} where
  toFun u :=
    let ξ : CoverMap (slicedGrownBoxCoverOn f C S P m hm hg hcov)
        (originalGrownBoxCoverOn f P hg hcov) :=
      refinedGrownBoxCoverMap P (magnifiedImage f C S) m hm hg (Set.range f) hcov
    ⟨pullbackCoverMap f ξ u.1, by
      obtain ⟨i, hi⟩ := u.2
      have ha : (u.1.1 : RefinedPartitionIdx P (magnifiedImage f C S) m) = Sum.inl i := hi
      have hfst : ((pullbackCoverMap f ξ u.1).1 : ι) = i.1 :=
        (pullbackCoverMap_fst f ξ u.1).trans (congrArg refinedPartitionParent ha)
      exact show ((pullbackCoverMap f ξ u.1).1 : ι) ∉
          intersectingPieces P (magnifiedImage f C S) from hfst.symm ▸ i.2⟩
  invFun v :=
    ⟨⟨Sum.inl ⟨v.1.1, v.2⟩, pathComponentMap (Set.preimage_mono
      (slicedGrownBoxCoverOn_sets_inl f C S P m hm hg hcov ⟨v.1.1, v.2⟩).ge) v.1.2⟩,
      ⟨⟨v.1.1, v.2⟩, rfl⟩⟩
  left_inv u := by
    rcases u with ⟨⟨a, c⟩, i, hi⟩
    obtain ⟨x, rfl⟩ := pathComponentMk_surjective _ c
    let ξ : CoverMap (slicedGrownBoxCoverOn f C S P m hm hg hcov)
        (originalGrownBoxCoverOn f P hg hcov) :=
      refinedGrownBoxCoverMap P (magnifiedImage f C S) m hm hg (Set.range f) hcov
    have hξ1 : (pullbackCoverMap f ξ ⟨a, pathComponentMk x⟩).1 = ξ a :=
      pullbackCoverMap_fst f ξ ⟨a, pathComponentMk x⟩
    have ha : (a : RefinedPartitionIdx P (magnifiedImage f C S) m) = Sum.inl i := hi
    have hξi : ((pullbackCoverMap f ξ ⟨a, pathComponentMk x⟩).1 : ι) = i.1 :=
      (pullbackCoverMap_fst f ξ ⟨a, pathComponentMk x⟩).trans (congrArg refinedPartitionParent ha)
    have hnot : (pullbackCoverMap f ξ ⟨a, pathComponentMk x⟩).1 ∉
        intersectingPieces P (magnifiedImage f C S) :=
      show ((pullbackCoverMap f ξ ⟨a, pathComponentMk x⟩).1 : ι) ∉
        intersectingPieces P (magnifiedImage f C S) from hξi.symm ▸ i.2
    have hfst :
        (Sum.inl ⟨(pullbackCoverMap f ξ ⟨a, pathComponentMk x⟩).1, hnot⟩ :
          (slicedGrownBoxCoverOn f C S P m hm hg hcov).Idx) = a :=
      Eq.trans
        (congrArg (Sum.inl : {i // i ∉ intersectingPieces P (magnifiedImage f C S)} →
          RefinedPartitionIdx P (magnifiedImage f C S) m) (Subtype.ext hξi))
        ha.symm
    refine Subtype.ext (Sigma.ext hfst ?_)
    have hp : (pullbackCoverMap f ξ ⟨a, pathComponentMk x⟩).2 ≍
        pathComponentMk (V := f ⁻¹' (originalGrownBoxCoverOn f P hg hcov).sets (ξ a))
          ⟨x.1, ξ.subset a x.2⟩ :=
      pullbackCoverMap_snd_eq_mk f ξ a rfl
    have hW : f ⁻¹' (originalGrownBoxCoverOn f P hg hcov).sets (ξ a) =
        f ⁻¹' (originalGrownBoxCoverOn f P hg hcov).sets
          (pullbackCoverMap f ξ ⟨a, pathComponentMk x⟩).1 :=
      congrArg (fun k ↦ f ⁻¹' (originalGrownBoxCoverOn f P hg hcov).sets k) hξ1.symm
    have hmap := pathComponentMap_heq_of_mk
      (Set.preimage_mono (slicedGrownBoxCoverOn_sets_inl f C S P m hm hg hcov
        ⟨(pullbackCoverMap f ξ ⟨a, pathComponentMk x⟩).1, hnot⟩).ge)
      hW hp
    exact hmap.trans (pathComponentMk_heq (by rw [hfst]) x.1 _ x.2)
  right_inv v := by
    rcases v with ⟨⟨j, c⟩, hj⟩
    obtain ⟨x, rfl⟩ := pathComponentMk_surjective _ c
    let ξ := refinedGrownBoxCoverMap P (magnifiedImage f C S) m hm hg (Set.range f) hcov
    let a0 : (slicedGrownBoxCoverOn f C S P m hm hg hcov).Idx := Sum.inl ⟨j, hj⟩
    let c0 : PathComponentIdx (f ⁻¹' (slicedGrownBoxCoverOn f C S P m hm hg hcov).sets a0) :=
      pathComponentMap (Set.preimage_mono
        (slicedGrownBoxCoverOn_sets_inl f C S P m hm hg hcov ⟨j, hj⟩).ge) (pathComponentMk x)
    change (⟨pullbackCoverMap f ξ ⟨a0, c0⟩, _⟩ :
      ↥{idx : PullbackIdx f (originalGrownBoxCoverOn f P hg hcov).sets |
        idx.1 ∉ intersectingPieces P (magnifiedImage f C S)}) = ⟨⟨j, pathComponentMk x⟩, hj⟩
    have ha0 : ξ a0 = j := by
      change refinedGrownBoxCoverMap P (magnifiedImage f C S) m hm hg (Set.range f) hcov
        (Sum.inl ⟨j, hj⟩) = j
      rw [refinedGrownBoxCoverMap_apply, refinedPartitionParent_inl]
    have hfst : (pullbackCoverMap f ξ ⟨a0, c0⟩).1 = j := by
      rw [pullbackCoverMap_fst, ha0]
    refine Subtype.ext (Sigma.ext hfst ?_)
    have hc0 : c0 = pathComponentMk ⟨x.1, (slicedGrownBoxCoverOn_sets_inl f C S P m hm hg hcov
        ⟨j, hj⟩).ge x.2⟩ :=
      pathComponentMap_mk _ x
    have hp := pullbackCoverMap_snd_eq_mk f ξ a0 hc0
    exact hp.trans (pathComponentMk_heq (congrArg (fun k ↦
      f ⁻¹' (originalGrownBoxCoverOn f P hg hcov).sets k) ha0) x.1 _ x.2)

theorem slicedUnrefinedVertexEquiv_compat [TopologicalSpace X]
    [DecidableEq (PullbackIdx f (originalGrownBoxCoverOn f P hg hcov).sets)]
    (u : ↥{idx : PullbackIdx f (slicedGrownBoxCoverOn f C S P m hm hg hcov).sets |
      ∃ i, idx.1 = Sum.inl i}) :
    (slicedUnrefinedVertexEquiv f C S P m hm hg hcov u).1 =
      slicedMapperMap f C S P m hm hg hcov u.1 :=
  (slicedMapperMap_apply f C S P m hm hg hcov u.1).symm

private theorem slicedUnrefined_pullbackCover_eq [TopologicalSpace X]
    (u : ↥{idx : PullbackIdx f (slicedGrownBoxCoverOn f C S P m hm hg hcov).sets |
      ∃ i, idx.1 = Sum.inl i}) :
    pullbackCover f (slicedGrownBoxCoverOn f C S P m hm hg hcov).sets u.1 =
      pullbackCover f (originalGrownBoxCoverOn f P hg hcov).sets
        (slicedUnrefinedVertexEquiv f C S P m hm hg hcov u).1 := by
  rcases u with ⟨⟨a, c⟩, i, hi⟩
  obtain ⟨x, rfl⟩ := pathComponentMk_surjective _ c
  let ξ : CoverMap (slicedGrownBoxCoverOn f C S P m hm hg hcov)
      (originalGrownBoxCoverOn f P hg hcov) :=
    refinedGrownBoxCoverMap P (magnifiedImage f C S) m hm hg (Set.range f) hcov
  have hξ1 : (pullbackCoverMap f ξ ⟨a, pathComponentMk x⟩).1 = ξ a :=
    pullbackCoverMap_fst f ξ ⟨a, pathComponentMk x⟩
  have hp := pullbackCoverMap_snd_eq_mk f ξ a (x := x) rfl
  have hrhs :
      pullbackCover f (originalGrownBoxCoverOn f P hg hcov).sets
          (slicedUnrefinedVertexEquiv f C S P m hm hg hcov
            ⟨⟨a, pathComponentMk x⟩, i, hi⟩).1 =
        pullbackCover f (originalGrownBoxCoverOn f P hg hcov).sets
          ⟨ξ a, pathComponentMk ⟨x.1, ξ.subset a x.2⟩⟩ := by
    change pullbackCover f (originalGrownBoxCoverOn f P hg hcov).sets
      ⟨(pullbackCoverMap f ξ ⟨a, pathComponentMk x⟩).1,
        (pullbackCoverMap f ξ ⟨a, pathComponentMk x⟩).2⟩ = _
    exact pullbackCover_sigma_eq f hξ1 hp
  rw [hrhs, pullbackCover_apply, pullbackCover_apply,
    pathComponentSet_eq_pathComponentIn, pathComponentSet_eq_pathComponentIn]
  have hset : f ⁻¹' (slicedGrownBoxCoverOn f C S P m hm hg hcov).sets a =
      f ⁻¹' (originalGrownBoxCoverOn f P hg hcov).sets (ξ a) := by
    have ha : (a : RefinedPartitionIdx P (magnifiedImage f C S) m) = Sum.inl i := hi
    exact congrArg (f ⁻¹' ·) <|
      (congrArg (fun k : RefinedPartitionIdx P (magnifiedImage f C S) m ↦
          (slicedGrownBoxCoverOn f C S P m hm hg hcov).sets k) ha).trans <|
        (slicedGrownBoxCoverOn_sets_inl f C S P m hm hg hcov i).trans
          (congrArg (fun j : ι ↦ (originalGrownBoxCoverOn f P hg hcov).sets j)
            (congrArg refinedPartitionParent ha).symm)
  exact congrArg (fun S ↦ pathComponentIn S x.1) hset

/-- Canonical face-poset order isomorphism identifying `slicedMapper` restricted to unrefined
vertices `{idx | ∃ i, idx.1 = Sum.inl i}` with `originalMapper` restricted to
`{idx | idx.1 ∉ intersectingPieces P (magnifiedImage f C S)}`. -/
noncomputable def slicedMapper_unrefined_faceOrderIso [TopologicalSpace X] :
    TauCeti.SetLike.Face ((slicedMapper f C S P m hm hg hcov).restrict
        {idx | ∃ i, idx.1 = Sum.inl i}) ≃o
      TauCeti.SetLike.Face ((originalMapper f P hg hcov).restrict
        {idx | idx.1 ∉ intersectingPieces P (magnifiedImage f C S)}) :=
  let e := slicedUnrefinedVertexEquiv f C S P m hm hg hcov
  have hmem : ∀ τ : Finset _,
      τ ∈ (slicedMapper f C S P m hm hg hcov).restrict {idx | ∃ i, idx.1 = Sum.inl i} ↔
      τ.map e.toEmbedding ∈ (originalMapper f P hg hcov).restrict
        {idx | idx.1 ∉ intersectingPieces P (magnifiedImage f C S)} := fun τ ↦ by
    rw [AbstractSimplicialComplex.mem_restrict_iff, AbstractSimplicialComplex.mem_restrict_iff]
    simp only [← Function.Embedding.coe_subtype,
      ← @Finset.map_eq_image _ _ (Classical.decEq _) (Function.Embedding.subtype _)]
    rw [mem_slicedMapper_iff, mem_originalMapper_iff, Finset.map_nonempty,
      Finset.map_nonempty, Finset.map_nonempty]
    refine and_congr_right fun _ ↦ ?_
    have hinter : (⋂ idx ∈ τ.map (Function.Embedding.subtype _),
          pullbackCover f (slicedGrownBoxCoverOn f C S P m hm hg hcov).sets idx) =
        ⋂ idx ∈ (τ.map e.toEmbedding).map (Function.Embedding.subtype _),
          pullbackCover f (originalGrownBoxCoverOn f P hg hcov).sets idx := by
      ext x
      simp only [Set.mem_iInter, Finset.mem_map, Function.Embedding.coe_subtype,
        Equiv.coe_toEmbedding]
      refine ⟨?_, ?_⟩
      · rintro h _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        rw [← slicedUnrefined_pullbackCover_eq f C S P m hm hg hcov u]
        exact h u.1 ⟨u, hu, rfl⟩
      · rintro h _ ⟨u, hu, rfl⟩
        rw [slicedUnrefined_pullbackCover_eq f C S P m hm hg hcov u]
        exact h (e u).1 ⟨e u, ⟨u, hu, rfl⟩, rfl⟩
    rw [hinter]
  { toFun := fun τ ↦ ⟨τ.1.map e.toEmbedding, (hmem τ.1).mp τ.2⟩
    invFun := fun σ ↦ ⟨σ.1.map e.symm.toEmbedding,
      (hmem _).mpr (by simp [Finset.map_map, σ.2])⟩
    left_inv := fun τ ↦ Subtype.ext (by ext x; simp)
    right_inv := fun σ ↦ Subtype.ext (by ext y; simp)
    map_rel_iff' := fun {_ _} ↦
      (TauCeti.SetLike.face_le_iff.trans Finset.map_subset_map).trans
        TauCeti.SetLike.face_le_iff.symm }

theorem slicedMapper_unrefined_faceOrderIso_compat [TopologicalSpace X]
    [DecidableEq (PullbackIdx f (slicedGrownBoxCoverOn f C S P m hm hg hcov).sets)]
    [DecidableEq (PullbackIdx f (originalGrownBoxCoverOn f P hg hcov).sets)]
    (τ : TauCeti.SetLike.Face ((slicedMapper f C S P m hm hg hcov).restrict
      {idx | ∃ i, idx.1 = Sum.inl i})) :
    (slicedMapper_unrefined_faceOrderIso f C S P m hm hg hcov τ).1.image Subtype.val =
      (τ.1.image Subtype.val).image (slicedMapperMap f C S P m hm hg hcov) := by
  ext v
  simp only [Finset.mem_image, slicedMapper_unrefined_faceOrderIso, RelIso.coe_fn_mk]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, hw, rfl⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
    exact ⟨u.1, ⟨u, hu, rfl⟩, (slicedUnrefinedVertexEquiv_compat f C S P m hm hg hcov u).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨slicedUnrefinedVertexEquiv f C S P m hm hg hcov u, Finset.mem_map.mpr ⟨u, hu, rfl⟩,
      slicedUnrefinedVertexEquiv_compat f C S P m hm hg hcov u⟩

end OneStep

/-- Two-step iterated overlap-grown cover slicing along `Z₁` (factor `m₁`) then `Z₂` (`m₂`). -/
@[expose] noncomputable def twiceRefinedGrownBoxCoverOn (P : ι → AxisBox d)
    (Z₁ Z₂ : Set (Fin d → ℝ)) (m₁ : ℕ) (hm₁ : 0 < m₁) (m₂ : ℕ) (hm₂ : 0 < m₂)
    {g : ℝ} (hg : 0 < g) (A : Set (Fin d → ℝ)) (hcov : A ⊆ ⋃ i, (P i).toSet) : CoverOn A :=
  refinedGrownBoxCoverOn (refinedPartition P Z₁ m₁ hm₁) Z₂ m₂ hm₂ hg A
    ((iUnion_refinedPartition_eq P Z₁ m₁ hm₁).symm ▸ hcov)

@[simp] theorem twiceRefinedGrownBoxCoverOn_sets (P : ι → AxisBox d) (Z₁ Z₂ : Set (Fin d → ℝ))
    (m₁ : ℕ) (hm₁ : 0 < m₁) (m₂ : ℕ) (hm₂ : 0 < m₂) {g : ℝ} (hg : 0 < g) (A : Set (Fin d → ℝ))
    (hcov : A ⊆ ⋃ i, (P i).toSet)
    (idx : RefinedPartitionIdx (refinedPartition P Z₁ m₁ hm₁) Z₂ m₂) :
    (twiceRefinedGrownBoxCoverOn P Z₁ Z₂ m₁ hm₁ m₂ hm₂ hg A hcov).sets idx =
      (refinedPartition (refinedPartition P Z₁ m₁ hm₁) Z₂ m₂ hm₂ idx).openBin g := rfl

/-- Composite cover map from a twice-sliced grown cover back to the original grown cover. -/
noncomputable def twiceRefinedGrownBoxCoverMap (P : ι → AxisBox d) (Z₁ Z₂ : Set (Fin d → ℝ))
    (m₁ : ℕ) (hm₁ : 0 < m₁) (m₂ : ℕ) (hm₂ : 0 < m₂) {g : ℝ} (hg : 0 < g)
    (A : Set (Fin d → ℝ)) (hcov : A ⊆ ⋃ i, (P i).toSet) :
    CoverMap (twiceRefinedGrownBoxCoverOn P Z₁ Z₂ m₁ hm₁ m₂ hm₂ hg A hcov)
      (grownBoxCoverOn P hg A hcov) :=
  (refinedGrownBoxCoverMap P Z₁ m₁ hm₁ hg A hcov).comp
    (refinedGrownBoxCoverMap (refinedPartition P Z₁ m₁ hm₁) Z₂ m₂ hm₂ hg A
      ((iUnion_refinedPartition_eq P Z₁ m₁ hm₁).symm ▸ hcov))

theorem twiceRefinedGrownBoxCoverMap_def (P : ι → AxisBox d) (Z₁ Z₂ : Set (Fin d → ℝ))
    (m₁ : ℕ) (hm₁ : 0 < m₁) (m₂ : ℕ) (hm₂ : 0 < m₂) {g : ℝ} (hg : 0 < g)
    (A : Set (Fin d → ℝ)) (hcov : A ⊆ ⋃ i, (P i).toSet) :
    twiceRefinedGrownBoxCoverMap P Z₁ Z₂ m₁ hm₁ m₂ hm₂ hg A hcov =
      (refinedGrownBoxCoverMap P Z₁ m₁ hm₁ hg A hcov).comp
        (refinedGrownBoxCoverMap (refinedPartition P Z₁ m₁ hm₁) Z₂ m₂ hm₂ hg A
          ((iUnion_refinedPartition_eq P Z₁ m₁ hm₁).symm ▸ hcov)) := by
  rfl

@[simp] theorem twiceRefinedGrownBoxCoverMap_apply (P : ι → AxisBox d) (Z₁ Z₂ : Set (Fin d → ℝ))
    (m₁ : ℕ) (hm₁ : 0 < m₁) (m₂ : ℕ) (hm₂ : 0 < m₂) {g : ℝ} (hg : 0 < g)
    (A : Set (Fin d → ℝ)) (hcov : A ⊆ ⋃ i, (P i).toSet)
    (idx : RefinedPartitionIdx (refinedPartition P Z₁ m₁ hm₁) Z₂ m₂) :
    twiceRefinedGrownBoxCoverMap P Z₁ Z₂ m₁ hm₁ m₂ hm₂ hg A hcov idx =
      refinedPartitionParent (refinedPartitionParent idx) :=
  (CoverMap.comp_apply
    (refinedGrownBoxCoverMap P Z₁ m₁ hm₁ hg A hcov)
    (refinedGrownBoxCoverMap (refinedPartition P Z₁ m₁ hm₁) Z₂ m₂ hm₂ hg A
      ((iUnion_refinedPartition_eq P Z₁ m₁ hm₁).symm ▸ hcov)) idx).trans <|
    (refinedGrownBoxCoverMap_apply P Z₁ m₁ hm₁ hg A hcov _).trans
      (congrArg refinedPartitionParent
        (refinedGrownBoxCoverMap_apply (refinedPartition P Z₁ m₁ hm₁) Z₂ m₂ hm₂ hg A
          ((iUnion_refinedPartition_eq P Z₁ m₁ hm₁).symm ▸ hcov) idx))

section TwoStep

variable [TopologicalSpace X] (f : X → Fin d → ℝ) (C₁ : V₁ → Set X) (S₁ : Set V₁)
  (C₂ : V₂ → Set X) (S₂ : Set V₂) (P : ι → AxisBox d) (m₁ : ℕ) (hm₁ : 0 < m₁) (m₂ : ℕ)
  (hm₂ : 0 < m₂) {g : ℝ} (hg : 0 < g) (hcov : Set.range f ⊆ ⋃ i, (P i).toSet)

/-- Twice-sliced Mapper obtained by repeating Step 5 cover slicing on `C₁, S₁` and `C₂, S₂`. -/
@[expose] noncomputable def twiceSlicedMapper : AbstractSimplicialComplex
    (PullbackIdx f (twiceRefinedGrownBoxCoverOn P (magnifiedImage f C₁ S₁)
      (magnifiedImage f C₂ S₂) m₁ hm₁ m₂ hm₂ hg (Set.range f) hcov).sets) :=
  mapper f (twiceRefinedGrownBoxCoverOn P (magnifiedImage f C₁ S₁)
    (magnifiedImage f C₂ S₂) m₁ hm₁ m₂ hm₂ hg (Set.range f) hcov).sets

@[simp] theorem mem_twiceSlicedMapper_iff
    (σ : Finset (PullbackIdx f (twiceRefinedGrownBoxCoverOn P (magnifiedImage f C₁ S₁)
      (magnifiedImage f C₂ S₂) m₁ hm₁ m₂ hm₂ hg (Set.range f) hcov).sets)) :
    σ ∈ twiceSlicedMapper f C₁ S₁ C₂ S₂ P m₁ hm₁ m₂ hm₂ hg hcov ↔
      σ.Nonempty ∧ (⋂ idx ∈ σ, pullbackCover f (twiceRefinedGrownBoxCoverOn P
        (magnifiedImage f C₁ S₁) (magnifiedImage f C₂ S₂)
        m₁ hm₁ m₂ hm₂ hg (Set.range f) hcov).sets idx).Nonempty :=
  mem_mapper_iff

/-- Induced simplicial refinement map from `twiceSlicedMapper` back to `originalMapper`. -/
noncomputable def twiceSlicedMapperMap
    [DecidableEq (PullbackIdx f (originalGrownBoxCoverOn f P hg hcov).sets)] :
    PreAbstractSimplicialComplex.SimplicialMap
      (twiceSlicedMapper f C₁ S₁ C₂ S₂ P m₁ hm₁ m₂ hm₂ hg hcov).toPreAbstractSimplicialComplex
      (originalMapper f P hg hcov).toPreAbstractSimplicialComplex :=
  mapperMapOfCoverMap f (twiceRefinedGrownBoxCoverMap P (magnifiedImage f C₁ S₁)
    (magnifiedImage f C₂ S₂) m₁ hm₁ m₂ hm₂ hg (Set.range f) hcov)

theorem twiceSlicedMapperMap_eq_comp
    [instMid : DecidableEq (PullbackIdx f (slicedGrownBoxCoverOn f C₁ S₁ P m₁ hm₁ hg hcov).sets)]
    [DecidableEq (PullbackIdx f (originalGrownBoxCoverOn f P hg hcov).sets)] :
    twiceSlicedMapperMap f C₁ S₁ C₂ S₂ P m₁ hm₁ m₂ hm₂ hg hcov =
      (slicedMapperMap f C₁ S₁ P m₁ hm₁ hg hcov).comp (slicedMapperMap (hdec := instMid) f C₂ S₂
        (refinedPartition P (magnifiedImage f C₁ S₁) m₁ hm₁) m₂ hm₂ hg
        ((iUnion_refinedPartition_eq P (magnifiedImage f C₁ S₁) m₁ hm₁).symm ▸ hcov)) := by
  refine DFunLike.ext _ _ fun ⟨a, c⟩ ↦ ?_
  have h1 : twiceSlicedMapperMap f C₁ S₁ C₂ S₂ P m₁ hm₁ m₂ hm₂ hg hcov ⟨a, c⟩ =
      pullbackCoverMap f (twiceRefinedGrownBoxCoverMap P (magnifiedImage f C₁ S₁)
        (magnifiedImage f C₂ S₂) m₁ hm₁ m₂ hm₂ hg (Set.range f) hcov) ⟨a, c⟩ := by
    let _ : DecidableEq (pullbackCoverOn f (originalGrownBoxCoverOn f P hg hcov)).Idx := ‹_›
    exact absNerveMap_apply (pullbackCoverOn_nonempty f _) (pullbackCoverOn_nonempty f _)
      (pullbackCoverMap f _) ⟨a, c⟩
  let hcov' : Set.range f ⊆
      ⋃ idx, (refinedPartition P (magnifiedImage f C₁ S₁) m₁ hm₁ idx).toSet :=
    (iUnion_refinedPartition_eq P (magnifiedImage f C₁ S₁) m₁ hm₁).symm ▸ hcov
  let _ : DecidableEq (PullbackIdx f (originalGrownBoxCoverOn f
      (refinedPartition P (magnifiedImage f C₁ S₁) m₁ hm₁) hg hcov').sets) := instMid
  let g₁ := slicedMapperMap f C₁ S₁ P m₁ hm₁ hg hcov
  let f₁ := slicedMapperMap (hdec := instMid) f C₂ S₂
    (refinedPartition P (magnifiedImage f C₁ S₁) m₁ hm₁) m₂ hm₂ hg hcov'
  have hcomp : (g₁.comp f₁) ⟨a, c⟩ = g₁ (f₁ ⟨a, c⟩) :=
    PreAbstractSimplicialComplex.SimplicialMap.comp_apply g₁ f₁ ⟨a, c⟩
  have hs1 : g₁ (f₁ ⟨a, c⟩) =
      pullbackCoverMap f (refinedGrownBoxCoverMap P (magnifiedImage f C₁ S₁) m₁ hm₁ hg
        (Set.range f) hcov)
        (pullbackCoverMap f (refinedGrownBoxCoverMap
          (refinedPartition P (magnifiedImage f C₁ S₁) m₁ hm₁) (magnifiedImage f C₂ S₂) m₂ hm₂ hg
          (Set.range f) hcov') ⟨a, c⟩) :=
    (slicedMapperMap_apply f C₁ S₁ P m₁ hm₁ hg hcov (f₁ ⟨a, c⟩)).trans <|
      congrArg (pullbackCoverMap f
        (refinedGrownBoxCoverMap P (magnifiedImage f C₁ S₁) m₁ hm₁ hg (Set.range f) hcov))
        (slicedMapperMap_apply f C₂ S₂
          (refinedPartition P (magnifiedImage f C₁ S₁) m₁ hm₁) m₂ hm₂ hg hcov' ⟨a, c⟩)
  have hs2 : pullbackCoverMap f (twiceRefinedGrownBoxCoverMap P (magnifiedImage f C₁ S₁)
      (magnifiedImage f C₂ S₂) m₁ hm₁ m₂ hm₂ hg (Set.range f) hcov) ⟨a, c⟩ =
      pullbackCoverMap f (refinedGrownBoxCoverMap P (magnifiedImage f C₁ S₁) m₁ hm₁ hg
        (Set.range f) hcov)
        (pullbackCoverMap f (refinedGrownBoxCoverMap
          (refinedPartition P (magnifiedImage f C₁ S₁) m₁ hm₁) (magnifiedImage f C₂ S₂) m₂ hm₂ hg
          (Set.range f) hcov') ⟨a, c⟩) := by
    dsimp only [twiceRefinedGrownBoxCoverMap]
    exact (DFunLike.congr_fun (pullbackCoverMap_comp f _ _) ⟨a, c⟩).trans
      (CoverMap.comp_apply _ _ _)
  exact h1.trans (hs2.trans (hcomp.trans hs1).symm)

end TwoStep

/-- Twice-sliced sub-boxes have coordinate width reduced by `m₁ * m₂`. -/
theorem twiceRefined_inr_inr_width (P : ι → AxisBox d) (Z₁ Z₂ : Set (Fin d → ℝ)) (m₁ : ℕ)
    (hm₁ : 0 < m₁) (m₂ : ℕ) (hm₂ : 0 < m₂) (i : {i : ι // i ∈ intersectingPieces P Z₁})
    (k₁ : Fin d → Fin m₁)
    (hi₁ : Sum.inr (i, k₁) ∈ intersectingPieces (refinedPartition P Z₁ m₁ hm₁) Z₂)
    (k₂ : Fin d → Fin m₂) (j : Fin d) :
    (refinedPartition (refinedPartition P Z₁ m₁ hm₁) Z₂ m₂ hm₂
        (Sum.inr (⟨Sum.inr (i, k₁), hi₁⟩, k₂))).hi j -
      (refinedPartition (refinedPartition P Z₁ m₁ hm₁) Z₂ m₂ hm₂
        (Sum.inr (⟨Sum.inr (i, k₁), hi₁⟩, k₂))).lo j =
      ((P i.1).hi j - (P i.1).lo j) / ((m₁ : ℝ) * (m₂ : ℝ)) := by
  rw [refinedPartition_inr_width, refinedPartition_inr_width, div_div]

end Step5Slicing

/-! ### Non-degenerate 2D witness (`d = 2, m = 2`) -/

section CoverSlicingWitness2D

/-- `2 × 2` grid of unit squares covering `[0, 2) × [0, 2)` in `Fin 2 → ℝ` (Figure 2 of
`arXiv:1903.02755v2`). -/
def unitSquare2D (idx : Fin 2 × Fin 2) : AxisBox 2 where
  lo j := if j = 0 then ((idx.1 : ℕ) : ℝ) else ((idx.2 : ℕ) : ℝ)
  hi j := (if j = 0 then ((idx.1 : ℕ) : ℝ) else ((idx.2 : ℕ) : ℝ)) + 1
  lo_lt_hi j := by simp

@[simp] theorem unitSquare2D_lo (idx : Fin 2 × Fin 2) (j : Fin 2) :
    (unitSquare2D idx).lo j = if j = 0 then ((idx.1 : ℕ) : ℝ) else ((idx.2 : ℕ) : ℝ) := by rfl

@[simp] theorem unitSquare2D_hi (idx : Fin 2 × Fin 2) (j : Fin 2) :
    (unitSquare2D idx).hi j = (if j = 0 then ((idx.1 : ℕ) : ℝ) else ((idx.2 : ℕ) : ℝ)) + 1 := by
  rfl

/-- Half-open 2D grid domain `[0, 2) × [0, 2)` in `Fin 2 → ℝ`. -/
def unitGridDomain2D : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 2

theorem unitGridDomain2D_def :
    unitGridDomain2D = Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 2 := by rfl

@[simp] theorem mem_unitGridDomain2D_iff {x : Fin 2 → ℝ} :
    x ∈ unitGridDomain2D ↔ ∀ j : Fin 2, 0 ≤ x j ∧ x j < 2 := by
  simp [unitGridDomain2D_def]

/-- Canonical inclusion lens `f : [0, 2) × [0, 2) → ℝ²`. -/
def unitGridLens2D : ↥unitGridDomain2D → (Fin 2 → ℝ) := Subtype.val

theorem unitGridLens2D_def :
    unitGridLens2D = (Subtype.val : ↥unitGridDomain2D → (Fin 2 → ℝ)) := by rfl

@[simp] theorem unitGridLens2D_apply (x : ↥unitGridDomain2D) :
    unitGridLens2D x = x.1 := by rfl

/-- The `2 × 2` grid `unitSquare2D` covers `Set.range unitGridLens2D = [0, 2) × [0, 2)`. -/
theorem unitSquare2D_covers :
    Set.range unitGridLens2D ⊆ ⋃ idx : Fin 2 × Fin 2, (unitSquare2D idx).toSet := by
  rintro _ ⟨x, rfl⟩
  have hx := mem_unitGridDomain2D_iff.mp x.2
  have h0 := hx 0
  have h1 := hx 1
  rcases lt_or_ge (x.1 0) 1 with hx0 | hx0 <;> rcases lt_or_ge (x.1 1) 1 with hx1 | hx1
  · refine Set.mem_iUnion.mpr ⟨(0, 0), AxisBox.mem_toSet_iff.mpr fun j ↦ ?_⟩
    fin_cases j
    · simp only [unitGridLens2D_apply, unitSquare2D_lo, unitSquare2D_hi, Fin.zero_eta,
        ↓reduceIte, Fin.val_zero, Nat.cast_zero, zero_add]
      exact ⟨h0.1, hx0⟩
    · simp only [unitGridLens2D_apply, unitSquare2D_lo, unitSquare2D_hi, Fin.mk_one,
        one_ne_zero, ↓reduceIte, Fin.val_zero, Nat.cast_zero, zero_add]
      exact ⟨h1.1, hx1⟩
  · refine Set.mem_iUnion.mpr ⟨(0, 1), AxisBox.mem_toSet_iff.mpr fun j ↦ ?_⟩
    fin_cases j
    · simp only [unitGridLens2D_apply, unitSquare2D_lo, unitSquare2D_hi, Fin.zero_eta,
        ↓reduceIte, Fin.val_zero, Nat.cast_zero, zero_add]
      exact ⟨h0.1, hx0⟩
    · simp only [unitGridLens2D_apply, unitSquare2D_lo, unitSquare2D_hi, Fin.mk_one,
        one_ne_zero, ↓reduceIte, Fin.val_one, Nat.cast_one]
      exact ⟨hx1, by linarith⟩
  · refine Set.mem_iUnion.mpr ⟨(1, 0), AxisBox.mem_toSet_iff.mpr fun j ↦ ?_⟩
    fin_cases j
    · simp only [unitGridLens2D_apply, unitSquare2D_lo, unitSquare2D_hi, Fin.zero_eta,
        ↓reduceIte, Fin.val_one, Nat.cast_one]
      exact ⟨hx0, by linarith⟩
    · simp only [unitGridLens2D_apply, unitSquare2D_lo, unitSquare2D_hi, Fin.mk_one,
        one_ne_zero, ↓reduceIte, Fin.val_zero, Nat.cast_zero, zero_add]
      exact ⟨h1.1, hx1⟩
  · refine Set.mem_iUnion.mpr ⟨(1, 1), AxisBox.mem_toSet_iff.mpr fun j ↦ ?_⟩
    fin_cases j
    · simp only [unitGridLens2D_apply, unitSquare2D_lo, unitSquare2D_hi, Fin.zero_eta,
        ↓reduceIte, Fin.val_one, Nat.cast_one]
      exact ⟨hx0, by linarith⟩
    · simp only [unitGridLens2D_apply, unitSquare2D_lo, unitSquare2D_hi, Fin.mk_one,
        one_ne_zero, ↓reduceIte, Fin.val_one, Nat.cast_one]
      exact ⟨hx1, by linarith⟩

/-- Point in `[0, 2) × [0, 2)` at `(1 / 2, 1 / 2)`. -/
noncomputable def unitGridMidPoint2D : ↥unitGridDomain2D :=
  ⟨fun _ ↦ (1 / 2 : ℝ), mem_unitGridDomain2D_iff.mpr fun _ ↦ by norm_num⟩

/-- Point in `[0, 2) × [0, 2)` at `(1 / 4, 1 / 4)`. -/
noncomputable def unitGridQuarterPoint2D : ↥unitGridDomain2D :=
  ⟨fun _ ↦ (1 / 4 : ℝ), mem_unitGridDomain2D_iff.mpr fun _ ↦ by norm_num⟩

/-- Point in `[0, 2) × [0, 2)` at `(1 / 8, 1 / 8)` inside the twice-refined bottom-left sub-box. -/
noncomputable def unitGridEighthPoint2D : ↥unitGridDomain2D :=
  ⟨fun _ ↦ (1 / 8 : ℝ), mem_unitGridDomain2D_iff.mpr fun _ ↦ by norm_num⟩

/-- Point in `[0, 2) × [0, 2)` at `(3 / 2, 3 / 2)` inside the unrefined box `(1, 1)`. -/
noncomputable def unitGridUpperPoint2D : ↥unitGridDomain2D :=
  ⟨fun _ ↦ (3 / 2 : ℝ), mem_unitGridDomain2D_iff.mpr fun _ ↦ by norm_num⟩

/-- First-step selected cluster family `C : Unit → Set ↥unitGridDomain2D` concentrated at
`(1 / 2, 1 / 2)`. -/
noncomputable def unitCluster2D : Unit → Set ↥unitGridDomain2D :=
  fun _ ↦ {unitGridMidPoint2D}

/-- Second-step selected cluster family `C₂ : Unit → Set ↥unitGridDomain2D` concentrated at
`(1 / 4, 1 / 4)`. -/
noncomputable def unitCluster2D₂ : Unit → Set ↥unitGridDomain2D :=
  fun _ ↦ {unitGridQuarterPoint2D}

@[simp] theorem magnifiedImage_unitCluster2D :
    magnifiedImage unitGridLens2D unitCluster2D Set.univ = {fun _ ↦ (1 / 2 : ℝ)} := by
  ext z
  simp [magnifiedImage_def, magnifiedSubset_def, unitCluster2D, unitGridMidPoint2D]

@[simp] theorem magnifiedImage_unitCluster2D₂ :
    magnifiedImage unitGridLens2D unitCluster2D₂ Set.univ = {fun _ ↦ (1 / 4 : ℝ)} := by
  ext z
  simp [magnifiedImage_def, magnifiedSubset_def, unitCluster2D₂, unitGridQuarterPoint2D]

theorem witness_zero_zero_mem_intersectingPieces :
    (0, 0) ∈ intersectingPieces unitSquare2D
      (magnifiedImage unitGridLens2D unitCluster2D Set.univ) := by
  rw [mem_intersectingPieces_iff, magnifiedImage_unitCluster2D]
  refine ⟨fun _ ↦ (1 / 2 : ℝ), AxisBox.mem_toSet_iff.mpr fun j ↦ ?_, Set.mem_singleton _⟩
  fin_cases j <;>
    simp only [unitSquare2D_lo, unitSquare2D_hi, Fin.isValue, Fin.val_zero, Nat.cast_zero] <;>
    norm_num

theorem witness_one_one_notMem_intersectingPieces :
    (1, 1) ∉ intersectingPieces unitSquare2D
      (magnifiedImage unitGridLens2D unitCluster2D Set.univ) := by
  rw [mem_intersectingPieces_iff, magnifiedImage_unitCluster2D]
  rintro ⟨z, hzBox, hzEq⟩
  rw [Set.mem_singleton_iff] at hzEq
  subst hzEq
  have h0 := (AxisBox.mem_toSet_iff.mp hzBox 0).1
  simp only [unitSquare2D_lo, ↓reduceIte, Fin.val_one, Nat.cast_one] at h0
  norm_num at h0

theorem witness_subbox_zero_mem_intersectingPieces₂ :
    Sum.inr (⟨(0, 0), witness_zero_zero_mem_intersectingPieces⟩, (fun _ ↦ (0 : Fin 2))) ∈
      intersectingPieces
        (refinedPartition unitSquare2D
          (magnifiedImage unitGridLens2D unitCluster2D Set.univ) 2 (by decide))
        (magnifiedImage unitGridLens2D unitCluster2D₂ Set.univ) := by
  rw [mem_intersectingPieces_iff, magnifiedImage_unitCluster2D₂]
  refine ⟨fun _ ↦ (1 / 4 : ℝ), AxisBox.mem_toSet_iff.mpr fun j ↦ ?_, Set.mem_singleton _⟩
  fin_cases j <;>
    simp only [refinedPartition_inr, AxisBox.sliceBox_lo, AxisBox.sliceBox_hi,
      unitSquare2D_lo, unitSquare2D_hi, Fin.isValue, Fin.val_zero, Nat.cast_zero, zero_add] <;>
    norm_num

private theorem unitGridUpperPoint2D_mem_unrefinedBin :
    unitGridUpperPoint2D ∈ unitGridLens2D ⁻¹'
      (slicedGrownBoxCoverOn unitGridLens2D unitCluster2D Set.univ unitSquare2D 2 (by decide)
        (g := 1 / 4) (by norm_num) unitSquare2D_covers).sets
        (Sum.inl ⟨(1, 1), witness_one_one_notMem_intersectingPieces⟩) := by
  rw [Set.mem_preimage, slicedGrownBoxCoverOn_sets_inl, originalGrownBoxCoverOn_sets]
  refine (unitSquare2D (1, 1)).toSet_subset_openBin (by norm_num : (0 : ℝ) < 1 / 4) ?_
  rw [AxisBox.mem_toSet_iff]
  intro j
  fin_cases j <;>
    simp only [unitGridLens2D_apply, unitGridUpperPoint2D, unitSquare2D_lo, unitSquare2D_hi,
      Fin.isValue, Fin.val_one, Nat.cast_one] <;>
    norm_num

/-- Unrefined vertex in `slicedMapper` over the untouched top-right box `(1, 1)`. -/
noncomputable def witnessUnrefinedVertex2D :
    PullbackIdx unitGridLens2D
      (slicedGrownBoxCoverOn unitGridLens2D unitCluster2D Set.univ unitSquare2D 2 (by decide)
        (g := 1 / 4) (by norm_num) unitSquare2D_covers).sets :=
  ⟨Sum.inl ⟨(1, 1), witness_one_one_notMem_intersectingPieces⟩,
    pathComponentMk ⟨unitGridUpperPoint2D, unitGridUpperPoint2D_mem_unrefinedBin⟩⟩

theorem witnessUnrefinedVertex2D_mem_slicedMapper :
    ({witnessUnrefinedVertex2D} : Finset _) ∈
      slicedMapper unitGridLens2D unitCluster2D Set.univ unitSquare2D 2 (by decide)
        (g := 1 / 4) (by norm_num) unitSquare2D_covers := by
  rw [mem_slicedMapper_iff]
  refine ⟨Finset.singleton_nonempty _, ⟨unitGridUpperPoint2D, ?_⟩⟩
  simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left]
  rw [pullbackCover_def]
  change unitGridUpperPoint2D ∈ pathComponentSet _
    (pathComponentMk ⟨unitGridUpperPoint2D, unitGridUpperPoint2D_mem_unrefinedBin⟩)
  rw [pathComponentSet_eq_pathComponentIn]
  exact mem_pathComponentIn_self unitGridUpperPoint2D_mem_unrefinedBin

/-- `witnessUnrefinedVertex2D` packaged in the unrefined vertex subtype of `slicedMapper`. -/
noncomputable def witnessUnrefinedSubVertex2D :
    ↥{idx : PullbackIdx unitGridLens2D
        (slicedGrownBoxCoverOn unitGridLens2D unitCluster2D Set.univ unitSquare2D 2 (by decide)
          (g := 1 / 4) (by norm_num) unitSquare2D_covers).sets |
      ∃ i, idx.1 = Sum.inl i} :=
  ⟨witnessUnrefinedVertex2D, ⟨⟨(1, 1), witness_one_one_notMem_intersectingPieces⟩, rfl⟩⟩

/-- Singleton face `{witnessUnrefinedSubVertex2D}` in the unrefined restriction of
`slicedMapper`. -/
noncomputable def witnessUnrefinedFace2D :
    TauCeti.SetLike.Face ((slicedMapper unitGridLens2D unitCluster2D Set.univ unitSquare2D 2
        (by decide) (g := 1 / 4) (by norm_num) unitSquare2D_covers).restrict
      {idx | ∃ i, idx.1 = Sum.inl i}) :=
  ⟨{witnessUnrefinedSubVertex2D}, by
    rw [AbstractSimplicialComplex.mem_restrict_iff]
    simpa [witnessUnrefinedSubVertex2D] using witnessUnrefinedVertex2D_mem_slicedMapper⟩

private theorem unitGridEighthPoint2D_mem_twiceRefinedBin :
    unitGridEighthPoint2D ∈ unitGridLens2D ⁻¹'
      (twiceRefinedGrownBoxCoverOn unitSquare2D
        (magnifiedImage unitGridLens2D unitCluster2D Set.univ)
        (magnifiedImage unitGridLens2D unitCluster2D₂ Set.univ) 2 (by decide) 2 (by decide)
        (g := 1 / 4) (by norm_num) (Set.range unitGridLens2D) unitSquare2D_covers).sets
        (Sum.inr (⟨Sum.inr (⟨(0, 0), witness_zero_zero_mem_intersectingPieces⟩,
              fun _ ↦ (0 : Fin 2)), witness_subbox_zero_mem_intersectingPieces₂⟩,
            fun _ ↦ (0 : Fin 2))) := by
  rw [Set.mem_preimage, twiceRefinedGrownBoxCoverOn_sets]
  refine (refinedPartition _ _ 2 (by decide) _).toSet_subset_openBin
    (by norm_num : (0 : ℝ) < 1 / 4) ?_
  rw [AxisBox.mem_toSet_iff]
  intro j
  fin_cases j <;>
    simp only [unitGridLens2D_apply, unitGridEighthPoint2D, refinedPartition_inr,
      AxisBox.sliceBox_lo, AxisBox.sliceBox_hi, unitSquare2D_lo, unitSquare2D_hi, Fin.isValue,
      Fin.val_zero, Nat.cast_zero, zero_add] <;>
    norm_num

/-- Twice-refined vertex in `twiceSlicedMapper` over `(0, 0) ↦ (0, 0) ↦ (0, 0)`. -/
noncomputable def witnessTwiceRefinedVertex2D :
    PullbackIdx unitGridLens2D
      (twiceRefinedGrownBoxCoverOn unitSquare2D
        (magnifiedImage unitGridLens2D unitCluster2D Set.univ)
        (magnifiedImage unitGridLens2D unitCluster2D₂ Set.univ) 2 (by decide) 2 (by decide)
        (g := 1 / 4) (by norm_num) (Set.range unitGridLens2D) unitSquare2D_covers).sets :=
  ⟨Sum.inr (⟨Sum.inr (⟨(0, 0), witness_zero_zero_mem_intersectingPieces⟩,
        fun _ ↦ (0 : Fin 2)), witness_subbox_zero_mem_intersectingPieces₂⟩,
      fun _ ↦ (0 : Fin 2)),
    pathComponentMk ⟨unitGridEighthPoint2D, unitGridEighthPoint2D_mem_twiceRefinedBin⟩⟩

theorem witnessTwiceRefinedVertex2D_mem_twiceSlicedMapper :
    ({witnessTwiceRefinedVertex2D} : Finset _) ∈
      twiceSlicedMapper unitGridLens2D unitCluster2D Set.univ unitCluster2D₂ Set.univ
        unitSquare2D 2 (by decide) 2 (by decide)
        (g := 1 / 4) (by norm_num) unitSquare2D_covers := by
  rw [mem_twiceSlicedMapper_iff]
  refine ⟨Finset.singleton_nonempty _, ⟨unitGridEighthPoint2D, ?_⟩⟩
  simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left]
  rw [pullbackCover_def]
  change unitGridEighthPoint2D ∈ pathComponentSet _
    (pathComponentMk ⟨unitGridEighthPoint2D, unitGridEighthPoint2D_mem_twiceRefinedBin⟩)
  rw [pathComponentSet_eq_pathComponentIn]
  exact mem_pathComponentIn_self unitGridEighthPoint2D_mem_twiceRefinedBin

/-- Non-degenerate 2D (`d = 2, m = 2`) witness instantiating `slicedMapper` and
`twiceSlicedMapper` on `[0, 2) × [0, 2)` (Figure 2 of `arXiv:1903.02755v2`, `main.tex` line 314):
1. `(0, 0)` intersects `magnifiedImage unitGridLens2D unitCluster2D Set.univ = {(1/2, 1/2)}` while
   `(1, 1)` does not.
2. Every first-step `2 × 2` sub-box of `(0, 0)` has width `1 / 2` along each coordinate axis.
3. Selecting sub-box `k₁ = fun _ ↦ 0` at `(0, 0)` and slicing a second time with `m = 2` around
   `magnifiedImage unitGridLens2D unitCluster2D₂ Set.univ = {(1/4, 1/4)}` yields sub-boxes of
   width `1 / 4`, with a realized simplex in `twiceSlicedMapper`.
4. The unrefined box `(1, 1)` yields a simplex `{witnessUnrefinedVertex2D}` in `slicedMapper`
   whose image under `slicedUnrefinedVertexEquiv` and `slicedMapper_unrefined_faceOrderIso` has
   first coordinate `(1, 1)`. -/
theorem witnessCoverSlicing2D_nondegenerate :
    ((0, 0) ∈ intersectingPieces unitSquare2D
        (magnifiedImage unitGridLens2D unitCluster2D Set.univ) ∧
      (1, 1) ∉ intersectingPieces unitSquare2D
        (magnifiedImage unitGridLens2D unitCluster2D Set.univ)) ∧
    (∀ (k₁ : Fin 2 → Fin 2) (j : Fin 2),
      (refinedPartition unitSquare2D
          (magnifiedImage unitGridLens2D unitCluster2D Set.univ) 2 (by decide)
          (Sum.inr (⟨(0, 0), witness_zero_zero_mem_intersectingPieces⟩, k₁))).hi j -
        (refinedPartition unitSquare2D
          (magnifiedImage unitGridLens2D unitCluster2D Set.univ) 2 (by decide)
          (Sum.inr (⟨(0, 0), witness_zero_zero_mem_intersectingPieces⟩, k₁))).lo j = 1 / 2) ∧
    (∀ (k₂ : Fin 2 → Fin 2) (j : Fin 2),
      (refinedPartition
          (refinedPartition unitSquare2D
            (magnifiedImage unitGridLens2D unitCluster2D Set.univ) 2 (by decide))
          (magnifiedImage unitGridLens2D unitCluster2D₂ Set.univ) 2 (by decide)
          (Sum.inr (⟨Sum.inr (⟨(0, 0), witness_zero_zero_mem_intersectingPieces⟩,
            fun _ ↦ (0 : Fin 2)), witness_subbox_zero_mem_intersectingPieces₂⟩, k₂))).hi j -
        (refinedPartition
          (refinedPartition unitSquare2D
            (magnifiedImage unitGridLens2D unitCluster2D Set.univ) 2 (by decide))
          (magnifiedImage unitGridLens2D unitCluster2D₂ Set.univ) 2 (by decide)
          (Sum.inr (⟨Sum.inr (⟨(0, 0), witness_zero_zero_mem_intersectingPieces⟩,
            fun _ ↦ (0 : Fin 2)), witness_subbox_zero_mem_intersectingPieces₂⟩, k₂))).lo j =
          1 / 4) ∧
    (({witnessTwiceRefinedVertex2D} : Finset _) ∈
        twiceSlicedMapper unitGridLens2D unitCluster2D Set.univ unitCluster2D₂ Set.univ
          unitSquare2D 2 (by decide) 2 (by decide)
          (g := 1 / 4) (by norm_num) unitSquare2D_covers ∧
      ({witnessUnrefinedVertex2D} : Finset _) ∈
        slicedMapper unitGridLens2D unitCluster2D Set.univ unitSquare2D 2 (by decide)
          (g := 1 / 4) (by norm_num) unitSquare2D_covers ∧
      ((slicedUnrefinedVertexEquiv unitGridLens2D unitCluster2D Set.univ unitSquare2D 2
          (by decide) (g := 1 / 4) (by norm_num) unitSquare2D_covers
          witnessUnrefinedSubVertex2D).1).1 = ((1, 1) : Fin 2 × Fin 2) ∧
      ((slicedMapper_unrefined_faceOrderIso unitGridLens2D unitCluster2D Set.univ unitSquare2D 2
          (by decide) (g := 1 / 4) (by norm_num) unitSquare2D_covers
          witnessUnrefinedFace2D).1.image fun w ↦ (w.1.1 : Fin 2 × Fin 2)) =
        {((1, 1) : Fin 2 × Fin 2)}) := by
  have hunref :
      ((slicedUnrefinedVertexEquiv unitGridLens2D unitCluster2D Set.univ unitSquare2D 2
          (by decide) (g := 1 / 4) (by norm_num) unitSquare2D_covers
          witnessUnrefinedSubVertex2D).1).1 = ((1, 1) : Fin 2 × Fin 2) :=
    (pullbackCoverMap_fst unitGridLens2D
      (refinedGrownBoxCoverMap unitSquare2D (magnifiedImage unitGridLens2D unitCluster2D Set.univ)
        2 (by decide) (g := 1 / 4) (by norm_num) (Set.range unitGridLens2D) unitSquare2D_covers)
      witnessUnrefinedVertex2D).trans
      (refinedGrownBoxCoverMap_apply unitSquare2D
        (magnifiedImage unitGridLens2D unitCluster2D Set.univ)
        2 (by decide) (g := 1 / 4) (by norm_num) (Set.range unitGridLens2D) unitSquare2D_covers
        witnessUnrefinedVertex2D.1)
  refine ⟨⟨witness_zero_zero_mem_intersectingPieces, witness_one_one_notMem_intersectingPieces⟩,
    fun k₁ j ↦ ?_, fun k₂ j ↦ ?_,
    witnessTwiceRefinedVertex2D_mem_twiceSlicedMapper,
    witnessUnrefinedVertex2D_mem_slicedMapper, hunref, ?_⟩
  · rw [refinedPartition_inr_width]
    fin_cases j <;>
      simp only [unitSquare2D_hi, unitSquare2D_lo, Fin.isValue, Fin.val_zero, Nat.cast_zero] <;>
      norm_num
  · rw [twiceRefined_inr_inr_width]
    fin_cases j <;>
      simp only [unitSquare2D_hi, unitSquare2D_lo, Fin.isValue, Fin.val_zero, Nat.cast_zero] <;>
      norm_num
  · change (witnessUnrefinedFace2D.1.map
        (slicedUnrefinedVertexEquiv unitGridLens2D unitCluster2D Set.univ unitSquare2D 2
          (by decide) (g := 1 / 4) (by norm_num) unitSquare2D_covers).toEmbedding).image
        (fun w ↦ (w.1.1 : Fin 2 × Fin 2)) = {((1, 1) : Fin 2 × Fin 2)}
    simp only [witnessUnrefinedFace2D, Finset.map_singleton, Equiv.coe_toEmbedding]
    exact (Finset.image_singleton _ _).trans
      (congrArg (fun p : Fin 2 × Fin 2 ↦ ({p} : Finset (Fin 2 × Fin 2))) hunref)

end CoverSlicingWitness2D

end CoverSlicing

end Papers.arxiv_1903_02755
