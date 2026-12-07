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

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_1903_02755.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension

import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Section 5: Standard Cuboidal Covers and the Brick Cover

This module formalizes Section 5 of Deb et al., *Multimapper: Data Density Sensitive Topological
Visualization* (`arXiv:1903.02755v2`), on canonical `Mathlib` and `TauCeti` carriers under
standard Lean axioms.

## Main declarations

- `HasMultiplicityAtMost`, `card_le_of_mem_coverNerve`, `dimension_coverNerve_le`,
  `card_le_of_mem_mapper`, `dimension_mapper_le`: transfer of a cover multiplicity bound `m` to
  the cover nerve and to the Mapper simplicial complex `mapper f U` for any lens `f : X → Z`.
- `openIntervalBin`, `nCuboidBin`, `isOpenCover_nCuboidBin`, `hasMultiplicityAtMost_nCuboidBin`,
  `exists_nCuboid_inter_card_eq`, `dimension_coverNerve_nCuboidBin`,
  `dimension_coverNerve_nCuboidBin_lt_two_pow`: standard `n`-cuboidal open cover of `Fin n → ℝ`,
  exact multiplicity `2 ^ n`, exact nerve dimension `2 ^ n - 1`, and the off-by-one erratum
  witness against `2 ^ n`.
- `rowShift`, `offsetRectOpenBin`, `offsetRectTopRightClosedBin`,
  `hasMultiplicityAtMost_three_offsetRectOpenBin_iff`,
  `hasMultiplicityAtMost_three_offsetRectTopRightClosedBin_iff`: exact `≤ 3` multiplicity
  characterizations for open (`g ≤ min p (1 - p)`) and top-right closed (`g < min p (1 - p)`)
  2D offset rectangular covers.
- `brickCover`, `hasMultiplicityAtMost_three_brickCover`, `exists_brickCover_triple_inter`,
  `dimension_coverNerve_brickCover`, `dimension_mapper_brickCover_le_two`: the 2D Brick Cover
  (`p = 1 / 2`), its exact nerve dimension `2`, and the Mapper dimension bound `≤ 2`.
- `brickColumn3DCover`, `hasMultiplicityAtMost_six_brickColumn3DCover`,
  `dimension_coverNerve_brickColumn3DCover`, `dimension_mapper_brickColumn3DCover_le_five`,
  `dimension_coverNerve_brickColumn3DCover_lt_cuboid3D`: 3D brick-column cover of multiplicity
  `6` and nerve dimension `5` compared with the 3D cuboidal cover (`8` and `7`).
- `ClosedRect`, `IsVertexOf`, `IsEdgeInteriorOf`, `IsInteriorOf`, `quadSign`, `coversQuadrant`,
  `incidentAngle`, `meshPoint_angle_sum`, `meshPoint_angle_sum_and_min_three`, `unitBrick`,
  `unitBrick_tJunction_witness`, `not_hasMultiplicityAtMost_two_of_meshPoint`,
  `unitBrick_grown_not_hasMultiplicityAtMost_two`: geometric mesh-point angle-sum lower bound
  `2 * π = π + π/2 + π/2` forcing at least 3 rectangles around any mesh vertex, its bridge to
  grown-bin cover multiplicity `¬ HasMultiplicityAtMost U 2`, and its instantiation on `unitBrick`.
- `min_offset_le_half`, `min_offset_eq_half_iff`, `min_offset_symm`,
  `unique_optimal_brick_offset`, `unique_optimal_brick_offset_closed`,
  `dimension_mapper_id_brickCover_quarter`: unique optimality of the `50%` row offset `p = 1 / 2`
  and a non-degenerate `2`-dimensional Mapper witness on `ℝ × ℝ`.

## Source correspondence

Corresponds to `main.tex`, Section 5 (,
lines 434–470) and Figure 4 (`pix/brick_cover.png`, ).

## Formalization Notes

At `main.tex` line 442 (`arXiv:1903.02755v2`), the paper writes
that when `2 ^ n` bins of the standard `n`-cuboidal cover intersect, simplices in the nerve can
have dimension up to `2 ^ n`. Since a simplex on `k` vertices has dimension `k - 1`, a maximal
`2 ^ n`-fold intersection yields a `(2 ^ n - 1)`-simplex, so the nerve dimension is strictly
`2 ^ n - 1 < 2 ^ n` (`dimension_coverNerve_nCuboidBin`,
`dimension_coverNerve_nCuboidBin_lt_two_pow`, `not_exists_nCuboid_simplex_card_two_pow_add_one`).
-/

public section

namespace Papers.arxiv_1903_02755

/-! ### 1. Cover Multiplicity and Nerve / Mapper Dimension Transfer -/

section MultiplicityTransfer

variable {X Z ι : Type*}

/-- A family `U : ι → Set X` has multiplicity at most `m` when every point of `X` belongs to at
most `m` members of `U`. -/
def HasMultiplicityAtMost (U : ι → Set X) (m : ℕ) : Prop :=
  ∀ x : X, ∀ s : Finset ι, (∀ i ∈ s, x ∈ U i) → s.card ≤ m

theorem hasMultiplicityAtMost_def (U : ι → Set X) (m : ℕ) :
    HasMultiplicityAtMost U m =
      (∀ x : X, ∀ s : Finset ι, (∀ i ∈ s, x ∈ U i) → s.card ≤ m) := by rfl

@[simp] theorem hasMultiplicityAtMost_iff {U : ι → Set X} {m : ℕ} :
    HasMultiplicityAtMost U m ↔
      ∀ x : X, ∀ s : Finset ι, (∀ i ∈ s, x ∈ U i) → s.card ≤ m := by rfl

/-- If `U` has multiplicity at most `m`, every simplex of `coverNerve U hU` has `≤ m` vertices. -/
theorem card_le_of_mem_coverNerve {U : ι → Set X} {hU : ∀ i, (U i).Nonempty} {m : ℕ}
    (hm : HasMultiplicityAtMost U m) {σ : Finset ι} (hσ : σ ∈ coverNerve U hU) :
    σ.card ≤ m := by
  obtain ⟨_, x, hx⟩ := mem_coverNerve_iff.mp hσ
  exact hm x σ fun i hi ↦ Set.mem_iInter₂.mp hx i hi

/-- If `U` has multiplicity at most `m`, `coverNerve U hU` has dimension at most `m - 1`. -/
theorem dimension_coverNerve_le {U : ι → Set X} {hU : ∀ i, (U i).Nonempty} {m : ℕ}
    (hm : HasMultiplicityAtMost U m) :
    (coverNerve U hU).dimension ≤ ((m - 1 : ℕ) : WithBot ℕ∞) :=
  AbstractSimplicialComplex.dimension_le_iff.mpr fun _ hσ ↦
    WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (Nat.sub_le_sub_right
      (card_le_of_mem_coverNerve hm hσ) 1))

/-- If `U` has multiplicity at most `m` and admits an `m`-fold intersection, its nerve has
exact dimension `m - 1`. -/
theorem dimension_coverNerve_eq {U : ι → Set X} {hU : ∀ i, (U i).Nonempty} {m : ℕ}
    (hm : HasMultiplicityAtMost U m) (hex : ∃ σ ∈ coverNerve U hU, σ.card = m) :
    (coverNerve U hU).dimension = ((m - 1 : ℕ) : WithBot ℕ∞) := by
  refine le_antisymm (dimension_coverNerve_le hm) ?_
  obtain ⟨σ, hσ, hcard⟩ := hex
  simpa [hcard] using AbstractSimplicialComplex.le_dimension hσ

/-- For any topological space `X`, any lens `f : X → Z`, and any cover `U` of multiplicity at most
`m`, every simplex of `mapper f U` has at most `m` vertices. -/
theorem card_le_of_mem_mapper [TopologicalSpace X] {f : X → Z} {U : ι → Set Z} {m : ℕ}
    (hm : HasMultiplicityAtMost U m) {σ : Finset (PullbackIdx f U)} (hσ : σ ∈ mapper f U) :
    σ.card ≤ m := by
  classical
  obtain ⟨_, x, hx⟩ := mem_mapper_iff.mp hσ
  have hinj : Set.InjOn Sigma.fst (σ : Set (PullbackIdx f U)) := by
    rintro ⟨i, ca⟩ ha ⟨j, cb⟩ hb hab
    have hxa : x ∈ pullbackCover f U ⟨i, ca⟩ := Set.mem_iInter₂.mp hx ⟨i, ca⟩ ha
    have hxb : x ∈ pullbackCover f U ⟨j, cb⟩ := Set.mem_iInter₂.mp hx ⟨j, cb⟩ hb
    dsimp only at hab; subst hab
    rw [pullbackCover_apply] at hxa hxb
    have hceq : ca = cb := by
      by_contra hne
      exact Set.disjoint_left.mp (pathComponentSet_disjoint hne) hxa hxb
    subst hceq; rfl
  calc σ.card = (σ.image Sigma.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ m := hm (f x) (σ.image Sigma.fst) fun i hi ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
        exact pullbackCover_subset_preimage f U a (Set.mem_iInter₂.mp hx a ha)

/-- For any topological space `X`, any lens `f : X → Z`, and any cover `U` of multiplicity at most
`m`, `mapper f U` has dimension at most `m - 1`. -/
theorem dimension_mapper_le [TopologicalSpace X] {f : X → Z} {U : ι → Set Z} {m : ℕ}
    (hm : HasMultiplicityAtMost U m) :
    (mapper f U).dimension ≤ ((m - 1 : ℕ) : WithBot ℕ∞) :=
  AbstractSimplicialComplex.dimension_le_iff.mpr fun _ hσ ↦
    WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (Nat.sub_le_sub_right
      (card_le_of_mem_mapper hm hσ) 1))

/-- Product of two families of multiplicity at most `m₁` and `m₂` has multiplicity `≤ m₁ * m₂`. -/
theorem hasMultiplicityAtMost_prod {Y κ : Type*} {U : ι → Set X} {V : κ → Set Y} {m₁ m₂ : ℕ}
    (hU : HasMultiplicityAtMost U m₁) (hV : HasMultiplicityAtMost V m₂) :
    HasMultiplicityAtMost (fun p : ι × κ ↦ U p.1 ×ˢ V p.2) (m₁ * m₂) := by
  classical
  intro xy s hs
  have hsub : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd := fun p hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  have h1 : (s.image Prod.fst).card ≤ m₁ := hU xy.1 _ fun i hi ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi; exact (hs p hp).1
  have h2 : (s.image Prod.snd).card ≤ m₂ := hV xy.2 _ fun j hj ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj; exact (hs p hp).2
  calc s.card ≤ (s.image Prod.fst ×ˢ s.image Prod.snd).card := Finset.card_le_card hsub
    _ = (s.image Prod.fst).card * (s.image Prod.snd).card := Finset.card_product _ _
    _ ≤ m₁ * m₂ := Nat.mul_le_mul h1 h2

end MultiplicityTransfer

/-! ### 2. 1D Open Interval Bins and Standard `n`-Cuboidal Open Cover -/

section NCuboidCover

/-- One-dimensional open interval bin `(k - g / 2, k + 1 + g / 2)` of width `1 + g`. -/
noncomputable def openIntervalBin (g : ℝ) (k : ℤ) : Set ℝ :=
  Set.Ioo ((k : ℝ) - g / 2) ((k : ℝ) + 1 + g / 2)

theorem openIntervalBin_def (g : ℝ) (k : ℤ) :
    openIntervalBin g k = Set.Ioo ((k : ℝ) - g / 2) ((k : ℝ) + 1 + g / 2) := by rfl

@[simp] theorem mem_openIntervalBin_iff {g : ℝ} {k : ℤ} {t : ℝ} :
    t ∈ openIntervalBin g k ↔ (k : ℝ) - g / 2 < t ∧ t < (k : ℝ) + 1 + g / 2 := by rfl

private theorem openIntervalBin_nonempty {g : ℝ} (hg₀ : 0 < g) (k : ℤ) :
    (openIntervalBin g k).Nonempty :=
  ⟨(k : ℝ) + 1 / 2, by rw [mem_openIntervalBin_iff]; constructor <;> linarith⟩

private theorem mem_openIntervalBin_floor {g : ℝ} (hg₀ : 0 < g) (t : ℝ) :
    t ∈ openIntervalBin g ⌊t⌋ := by
  rw [mem_openIntervalBin_iff]
  exact ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩

private theorem openIntervalBin_index_mem_pair {g : ℝ} (hg₁ : g < 1) {t : ℝ} {k : ℤ}
    (hk : t ∈ openIntervalBin g k) :
    k ∈ ({⌊t - g / 2⌋, ⌊t - g / 2⌋ + 1} : Finset ℤ) := by
  rw [mem_openIntervalBin_iff] at hk
  have hlow : (⌊t - g / 2⌋ : ℝ) < (k : ℝ) + 1 := by linarith [Int.floor_le (t - g / 2)]
  have hhi : (k : ℝ) < (⌊t - g / 2⌋ : ℝ) + 2 := by linarith [Int.lt_floor_add_one (t - g / 2)]
  have hlowZ : ⌊t - g / 2⌋ < k + 1 := by exact_mod_cast hlow
  have hhiZ : k < ⌊t - g / 2⌋ + 2 := by exact_mod_cast hhi
  rw [Finset.mem_insert, Finset.mem_singleton]; omega

/-- The 1D open interval cover has multiplicity at most `2` whenever `g < 1`. -/
theorem hasMultiplicityAtMost_two_openIntervalBin {g : ℝ} (hg₁ : g < 1) :
    HasMultiplicityAtMost (openIntervalBin g) 2 := fun _ _ hs ↦
  (Finset.card_le_card fun k hk ↦ openIntervalBin_index_mem_pair hg₁ (hs k hk)).trans
    Finset.card_le_two

/-- Standard `n`-cuboidal open bin centered on the unit cube `∏ k, [z k, z k + 1]` grown by
`g / 2` on each side. -/
noncomputable def nCuboidBin (n : ℕ) (g : ℝ) (z : Fin n → ℤ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun k ↦ Set.Ioo ((z k : ℝ) - g / 2) ((z k : ℝ) + 1 + g / 2)

theorem nCuboidBin_def (n : ℕ) (g : ℝ) (z : Fin n → ℤ) :
    nCuboidBin n g z =
      Set.pi Set.univ fun k ↦ Set.Ioo ((z k : ℝ) - g / 2) ((z k : ℝ) + 1 + g / 2) := by rfl

@[simp] theorem mem_nCuboidBin_iff {n : ℕ} {g : ℝ} {z : Fin n → ℤ} {x : Fin n → ℝ} :
    x ∈ nCuboidBin n g z ↔
      ∀ k : Fin n, (z k : ℝ) - g / 2 < x k ∧ x k < (z k : ℝ) + 1 + g / 2 := by
  rw [nCuboidBin_def, Set.mem_univ_pi]; rfl

theorem nCuboidBin_nonempty (n : ℕ) {g : ℝ} (hg₀ : 0 < g) (z : Fin n → ℤ) :
    (nCuboidBin n g z).Nonempty :=
  ⟨fun k ↦ (z k : ℝ) + 1 / 2, mem_nCuboidBin_iff.mpr fun _ ↦ ⟨by linarith, by linarith⟩⟩

theorem nCuboidBin_convex (n : ℕ) (g : ℝ) (z : Fin n → ℤ) : Convex ℝ (nCuboidBin n g z) := by
  rw [nCuboidBin_def]; exact convex_pi fun _ _ ↦ convex_Ioo _ _

/-- For `0 < g`, the standard `n`-cuboidal bins form an open cover of `Fin n → ℝ`. -/
theorem isOpenCover_nCuboidBin (n : ℕ) {g : ℝ} (hg₀ : 0 < g) : IsOpenCover (nCuboidBin n g) :=
  isOpenCover_iff.mpr ⟨fun _ ↦ (by
      rw [nCuboidBin_def]; exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo),
    Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨fun k ↦ ⌊x k⌋,
      mem_nCuboidBin_iff.mpr fun k ↦ mem_openIntervalBin_floor hg₀ (x k)⟩⟩

/-- For `g < 1`, at most `2 ^ n` standard `n`-cuboidal bins meet at any point of `Fin n → ℝ`. -/
theorem hasMultiplicityAtMost_nCuboidBin (n : ℕ) {g : ℝ} (hg₁ : g < 1) :
    HasMultiplicityAtMost (nCuboidBin n g) (2 ^ n) := by
  intro x s hs
  let S : Fin n → Finset ℤ := fun k ↦ {⌊x k - g / 2⌋, ⌊x k - g / 2⌋ + 1}
  have hsub : s ⊆ Fintype.piFinset S := fun z hz ↦
    Fintype.mem_piFinset.mpr fun k ↦
      openIntervalBin_index_mem_pair hg₁ (mem_nCuboidBin_iff.mp (hs z hz) k)
  calc s.card ≤ (Fintype.piFinset S).card := Finset.card_le_card hsub
    _ = ∏ k : Fin n, (S k).card := Fintype.card_piFinset S
    _ ≤ ∏ _k : Fin n, 2 := Finset.prod_le_prod fun _ _ ↦ Finset.card_le_two
    _ = 2 ^ n := by simp

/-- For `0 < g`, `2 ^ n` standard `n`-cuboidal bins meet simultaneously at the origin `0`. -/
theorem exists_nCuboid_inter_card_eq (n : ℕ) {g : ℝ} (hg₀ : 0 < g) :
    ∃ σ ∈ coverNerve (nCuboidBin n g) (nCuboidBin_nonempty n hg₀), σ.card = 2 ^ n := by
  let σ : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ ({-1, 0} : Finset ℤ)
  have hcard : σ.card = 2 ^ n := by
    rw [Fintype.card_piFinset_const]; have h2 : ({-1, 0} : Finset ℤ).card = 2 := by decide
    rw [h2]
  refine ⟨σ, mem_coverNerve_iff.mpr ⟨Finset.card_pos.mp (by rw [hcard]; positivity), 0, ?_⟩, hcard⟩
  refine Set.mem_iInter₂.mpr fun z hz ↦ mem_nCuboidBin_iff.mpr fun k ↦ ?_
  rcases Finset.mem_insert.mp (Fintype.mem_piFinset.mp hz k) with h | h
  · rw [h]; norm_num; constructor <;> linarith
  · rw [Finset.mem_singleton.mp h]; norm_num; constructor <;> linarith

/-- The nerve of the standard `n`-cuboidal open cover (`0 < g < 1`) has exact dimension
`2 ^ n - 1`. -/
theorem dimension_coverNerve_nCuboidBin (n : ℕ) {g : ℝ} (hg₀ : 0 < g) (hg₁ : g < 1) :
    (coverNerve (nCuboidBin n g) (nCuboidBin_nonempty n hg₀)).dimension =
      ((2 ^ n - 1 : ℕ) : WithBot ℕ∞) :=
  dimension_coverNerve_eq (hasMultiplicityAtMost_nCuboidBin n hg₁)
    (exists_nCuboid_inter_card_eq n hg₀)

/-- Erratum witness for `main.tex` line 442 (`arXiv:1903.02755v2`): the nerve of the standard
`n`-cuboidal cover has dimension strictly less than `2 ^ n` (it equals `2 ^ n - 1`). -/
theorem dimension_coverNerve_nCuboidBin_lt_two_pow (n : ℕ) {g : ℝ} (hg₀ : 0 < g) (hg₁ : g < 1) :
    (coverNerve (nCuboidBin n g) (nCuboidBin_nonempty n hg₀)).dimension <
      ((2 ^ n : ℕ) : WithBot ℕ∞) := by
  rw [dimension_coverNerve_nCuboidBin n hg₀ hg₁]
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  exact WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (by omega))

/-- Erratum witness for `main.tex` line 442: no `(2 ^ n)`-simplex (`2 ^ n + 1` vertices) exists
in the nerve of the standard `n`-cuboidal cover. -/
theorem not_exists_nCuboid_simplex_card_two_pow_add_one (n : ℕ) {g : ℝ} (hg₀ : 0 < g)
    (hg₁ : g < 1) :
    ¬ ∃ σ ∈ coverNerve (nCuboidBin n g) (nCuboidBin_nonempty n hg₀), σ.card = 2 ^ n + 1 := by
  rintro ⟨σ, hσ, hcard⟩
  have hle := card_le_of_mem_coverNerve (hasMultiplicityAtMost_nCuboidBin n hg₁) hσ
  omega

end NCuboidCover

/-! ### 3. 2D Offset Rectangular Covers and the Brick Cover -/

section OffsetRectAndBrickCover

/-- Row horizontal shift: `0` on even rows and `p` on odd rows. -/
def rowShift (p : ℝ) (j : ℤ) : ℝ := if Even j then 0 else p

theorem rowShift_def (p : ℝ) (j : ℤ) : rowShift p j = if Even j then 0 else p := by rfl

@[simp] theorem rowShift_of_even (p : ℝ) {j : ℤ} (hj : Even j) : rowShift p j = 0 := by
  simp [rowShift_def, hj]

@[simp] theorem rowShift_of_odd (p : ℝ) {j : ℤ} (hj : ¬ Even j) : rowShift p j = p := by
  simp [rowShift_def, hj]

/-- Open 2D offset rectangular bin centered on `[i + rowShift p j, i + rowShift p j + 1] ×
[j, j + 1]` and grown by `g / 2` on each side. -/
noncomputable def offsetRectOpenBin (p g : ℝ) (idx : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Set.Ioo ((idx.1 : ℝ) + rowShift p idx.2 - g / 2)
    ((idx.1 : ℝ) + rowShift p idx.2 + 1 + g / 2) ×ˢ
  Set.Ioo ((idx.2 : ℝ) - g / 2) ((idx.2 : ℝ) + 1 + g / 2)

theorem offsetRectOpenBin_def (p g : ℝ) (idx : ℤ × ℤ) :
    offsetRectOpenBin p g idx =
      Set.Ioo ((idx.1 : ℝ) + rowShift p idx.2 - g / 2)
        ((idx.1 : ℝ) + rowShift p idx.2 + 1 + g / 2) ×ˢ
      Set.Ioo ((idx.2 : ℝ) - g / 2) ((idx.2 : ℝ) + 1 + g / 2) := by rfl

@[simp] theorem mem_offsetRectOpenBin_iff {p g : ℝ} {idx : ℤ × ℤ} {q : ℝ × ℝ} :
    q ∈ offsetRectOpenBin p g idx ↔
      ((idx.1 : ℝ) + rowShift p idx.2 - g / 2 < q.1 ∧
        q.1 < (idx.1 : ℝ) + rowShift p idx.2 + 1 + g / 2) ∧
      ((idx.2 : ℝ) - g / 2 < q.2 ∧ q.2 < (idx.2 : ℝ) + 1 + g / 2) := by rfl

theorem offsetRectOpenBin_nonempty (p : ℝ) {g : ℝ} (hg₀ : 0 < g) (idx : ℤ × ℤ) :
    (offsetRectOpenBin p g idx).Nonempty :=
  ⟨((idx.1 : ℝ) + rowShift p idx.2 + 1 / 2, (idx.2 : ℝ) + 1 / 2),
    mem_offsetRectOpenBin_iff.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

theorem offsetRectOpenBin_convex (p g : ℝ) (idx : ℤ × ℤ) :
    Convex ℝ (offsetRectOpenBin p g idx) := by
  rw [offsetRectOpenBin_def]; exact (convex_Ioo _ _).prod (convex_Ioo _ _)

/-- Every finite intersection of open offset rectangular bins is convex. -/
theorem offsetRectOpenBin_biInter_convex (p g : ℝ) (s : Finset (ℤ × ℤ)) :
    Convex ℝ (⋂ idx ∈ s, offsetRectOpenBin p g idx) :=
  convex_iInter fun _ ↦ convex_iInter fun _ ↦ offsetRectOpenBin_convex p g _

/-- For `0 < g`, `offsetRectOpenBin p g` is an open cover of `ℝ × ℝ`. -/
theorem isOpenCover_offsetRectOpenBin (p : ℝ) {g : ℝ} (hg₀ : 0 < g) :
    IsOpenCover (offsetRectOpenBin p g) := by
  refine isOpenCover_iff.mpr ⟨fun _ ↦ isOpen_Ioo.prod isOpen_Ioo, Set.eq_univ_iff_forall.mpr ?_⟩
  rintro ⟨x, y⟩
  refine Set.mem_iUnion.mpr ⟨(⌊x - rowShift p ⌊y⌋⌋, ⌊y⌋), mem_offsetRectOpenBin_iff.mpr ⟨?_, ?_⟩⟩
  · have h := mem_openIntervalBin_iff.mp (mem_openIntervalBin_floor hg₀ (x - rowShift p ⌊y⌋))
    exact ⟨by linarith, by linarith⟩
  · exact mem_openIntervalBin_floor hg₀ y

/-- Top-right closed 2D offset rectangular bin `[i + rowShift p j, i + rowShift p j + 1 + g] ×
[j, j + 1 + g]`, matching `pix/brick_cover.png` and `main.tex` line 464. -/
def offsetRectTopRightClosedBin (p g : ℝ) (idx : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Set.Icc ((idx.1 : ℝ) + rowShift p idx.2) ((idx.1 : ℝ) + rowShift p idx.2 + 1 + g) ×ˢ
  Set.Icc (idx.2 : ℝ) ((idx.2 : ℝ) + 1 + g)

theorem offsetRectTopRightClosedBin_def (p g : ℝ) (idx : ℤ × ℤ) :
    offsetRectTopRightClosedBin p g idx =
      Set.Icc ((idx.1 : ℝ) + rowShift p idx.2) ((idx.1 : ℝ) + rowShift p idx.2 + 1 + g) ×ˢ
      Set.Icc (idx.2 : ℝ) ((idx.2 : ℝ) + 1 + g) := by rfl

@[simp] theorem mem_offsetRectTopRightClosedBin_iff {p g : ℝ} {idx : ℤ × ℤ} {q : ℝ × ℝ} :
    q ∈ offsetRectTopRightClosedBin p g idx ↔
      ((idx.1 : ℝ) + rowShift p idx.2 ≤ q.1 ∧ q.1 ≤ (idx.1 : ℝ) + rowShift p idx.2 + 1 + g) ∧
      ((idx.2 : ℝ) ≤ q.2 ∧ q.2 ≤ (idx.2 : ℝ) + 1 + g) := by rfl

private theorem no_int_in_unit_open (a b : ℤ) (hlo : (0 : ℝ) < (a - b : ℤ))
    (hhi : ((a - b : ℤ) : ℝ) < 1) : False := by
  have h1 : (0 : ℤ) < a - b := by exact_mod_cast hlo
  have h2 : a - b < 1 := by exact_mod_cast hhi
  omega

private theorem row_open_card_and_center {p g : ℝ} (hg₁ : g < 1) (x : ℝ) (j : ℤ)
    {s : Finset (ℤ × ℤ)} (hs : ∀ idx ∈ s, idx.2 = j ∧ x - rowShift p j ∈ openIntervalBin g idx.1) :
    s.card ≤ 2 ∧
    (2 ≤ s.card → ∃ u : ℤ,
      (u : ℝ) + rowShift p j - g / 2 < x ∧ x < (u : ℝ) + rowShift p j + g / 2) := by
  have hinj : Set.InjOn Prod.fst (s : Set (ℤ × ℤ)) := fun a ha b hb hab ↦
    Prod.ext hab ((hs a ha).1.trans (hs b hb).1.symm)
  refine ⟨?_, fun h2 ↦ ?_⟩
  · calc s.card = (s.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ 2 := hasMultiplicityAtMost_two_openIntervalBin hg₁ (x - rowShift p j) _ fun i hi ↦ by
          obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hi; exact (hs idx hidx).2
  · obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    have hfst : a.1 ≠ b.1 := fun h ↦ hne (Prod.ext h ((hs a ha).1.trans (hs b hb).1.symm))
    have h₁ := mem_openIntervalBin_iff.mp (hs a ha).2
    have h₂ := mem_openIntervalBin_iff.mp (hs b hb).2
    have h12Z : a.1 < b.1 + 2 := by exact_mod_cast (by linarith : (a.1 : ℝ) < (b.1 : ℝ) + 2)
    have h21Z : b.1 < a.1 + 2 := by exact_mod_cast (by linarith : (b.1 : ℝ) < (a.1 : ℝ) + 2)
    rcases (by omega : b.1 = a.1 + 1 ∨ a.1 = b.1 + 1) with hba | hab
    · rw [hba] at h₂; push_cast at h₂
      exact ⟨a.1 + 1, by push_cast; linarith, by push_cast; linarith⟩
    · rw [hab] at h₁; push_cast at h₁
      exact ⟨b.1 + 1, by push_cast; linarith, by push_cast; linarith⟩

/-- Exact characterization of multiplicity `≤ 3` for the open 2D offset rectangular cover:
`HasMultiplicityAtMost (offsetRectOpenBin p g) 3 ↔ g ≤ min p (1 - p)`. -/
theorem hasMultiplicityAtMost_three_offsetRectOpenBin_iff {p g : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hg₀ : 0 < g) (hg₁ : g < 1) :
    HasMultiplicityAtMost (offsetRectOpenBin p g) 3 ↔ g ≤ min p (1 - p) := by
  constructor
  · intro hmult
    by_contra hnot
    have hlt : min p (1 - p) < g := lt_of_not_ge hnot
    have hev0 : Even (0 : ℤ) := ⟨0, rfl⟩
    have hodd1 : ¬ Even (-1 : ℤ) := by decide
    rcases lt_or_ge p (1 - p) with hple | hple
    · have hpg : p < g := by rwa [min_eq_left hple.le] at hlt
      let s : Finset (ℤ × ℤ) := {(-1, 0), (0, 0), (-1, -1), (0, -1)}
      have hcard : s.card = 4 := by decide
      have hle := hmult (p / 2, 0) s fun idx hidx ↦ by
        simp only [s, Finset.mem_insert, Finset.mem_singleton] at hidx
        rcases hidx with rfl | rfl | rfl | rfl <;>
          simp only [mem_offsetRectOpenBin_iff, rowShift_of_even p hev0,
            rowShift_of_odd p hodd1, Int.cast_neg, Int.cast_one, Int.cast_zero] <;>
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      omega
    · have h1pg : 1 - p < g := by rwa [min_eq_right hple] at hlt
      let s : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (-1, -1), (0, -1)}
      have hcard : s.card = 4 := by decide
      have hle := hmult ((1 + p) / 2, 0) s fun idx hidx ↦ by
        simp only [s, Finset.mem_insert, Finset.mem_singleton] at hidx
        rcases hidx with rfl | rfl | rfl | rfl <;>
          simp only [mem_offsetRectOpenBin_iff, rowShift_of_even p hev0,
            rowShift_of_odd p hodd1, Int.cast_neg, Int.cast_one, Int.cast_zero] <;>
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      omega
  · intro hgmin q s hs
    have hgp : g ≤ p := le_trans hgmin (min_le_left _ _)
    have hg1p : g ≤ 1 - p := le_trans hgmin (min_le_right _ _)
    let m : ℤ := ⌊q.2 - g / 2⌋
    let s₀ : Finset (ℤ × ℤ) := s.filter fun idx ↦ idx.2 = m
    let s₁ : Finset (ℤ × ℤ) := s.filter fun idx ↦ idx.2 = m + 1
    have hdisj : Disjoint s₀ s₁ := Finset.disjoint_left.mpr fun _ h0 h1 ↦ by
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    have hunion : s = s₀ ∪ s₁ := by
      ext idx; simp only [s₀, s₁, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      rcases Finset.mem_insert.mp (openIntervalBin_index_mem_pair hg₁
        (mem_offsetRectOpenBin_iff.mp (hs idx h)).2) with h2 | h2
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h, Finset.mem_singleton.mp h2⟩
    have hrow : ∀ j, ∀ idx ∈ s.filter (fun idx ↦ idx.2 = j),
        idx.2 = j ∧ q.1 - rowShift p j ∈ openIntervalBin g idx.1 := fun j idx hidx ↦ by
      obtain ⟨hmem, hj⟩ := Finset.mem_filter.mp hidx
      have hq := (mem_offsetRectOpenBin_iff.mp (hs idx hmem)).1; rw [hj] at hq
      exact ⟨hj, mem_openIntervalBin_iff.mpr ⟨by linarith, by linarith⟩⟩
    obtain ⟨hc0, hex0⟩ := row_open_card_and_center (s := s₀) hg₁ q.1 m (hrow m)
    obtain ⟨hc1, hex1⟩ := row_open_card_and_center (s := s₁) hg₁ q.1 (m + 1) (hrow (m + 1))
    have htot : s.card = s₀.card + s₁.card := by rw [hunion, Finset.card_union_of_disjoint hdisj]
    by_contra hgt
    obtain ⟨u₀, hu₀₁, hu₀₂⟩ := hex0 (by omega)
    obtain ⟨u₁, hu₁₁, hu₁₂⟩ := hex1 (by omega)
    by_cases hm : Even m
    · have hm1 : ¬ Even (m + 1) := Int.even_add_one.not.mpr (not_not.mpr hm)
      rw [rowShift_of_even p hm] at hu₀₁ hu₀₂; rw [rowShift_of_odd p hm1] at hu₁₁ hu₁₂
      exact no_int_in_unit_open u₀ u₁ (by push_cast; linarith) (by push_cast; linarith)
    · have hm1 : Even (m + 1) := Int.even_add_one.mpr hm
      rw [rowShift_of_odd p hm] at hu₀₁ hu₀₂; rw [rowShift_of_even p hm1] at hu₁₁ hu₁₂
      exact no_int_in_unit_open u₁ u₀ (by push_cast; linarith) (by push_cast; linarith)

private theorem closedInterval_index_mem_pair {g : ℝ} (hg₁ : g < 1) {t : ℝ} {k : ℤ}
    (hk : (k : ℝ) ≤ t ∧ t ≤ (k : ℝ) + 1 + g) :
    k ∈ ({⌊t⌋ - 1, ⌊t⌋} : Finset ℤ) := by
  have hhiZ : k < ⌊t⌋ + 1 := by
    exact_mod_cast (by linarith [Int.lt_floor_add_one t] : (k : ℝ) < (⌊t⌋ : ℝ) + 1)
  have hloZ : ⌊t⌋ < k + 2 := by
    exact_mod_cast (by linarith [Int.floor_le t] : (⌊t⌋ : ℝ) < (k : ℝ) + 2)
  rw [Finset.mem_insert, Finset.mem_singleton]; omega

private theorem row_closed_card_and_corner {p g : ℝ} (hg₁ : g < 1) (x : ℝ) (j : ℤ)
    {s : Finset (ℤ × ℤ)}
    (hs : ∀ idx ∈ s, idx.2 = j ∧
      (idx.1 : ℝ) ≤ x - rowShift p j ∧ x - rowShift p j ≤ (idx.1 : ℝ) + 1 + g) :
    s.card ≤ 2 ∧
    (2 ≤ s.card → ∃ u : ℤ, (u : ℝ) + rowShift p j ≤ x ∧ x ≤ (u : ℝ) + rowShift p j + g) := by
  have hinj : Set.InjOn Prod.fst (s : Set (ℤ × ℤ)) := fun a ha b hb hab ↦
    Prod.ext hab ((hs a ha).1.trans (hs b hb).1.symm)
  refine ⟨?_, fun h2 ↦ ?_⟩
  · have hsub : s.image Prod.fst ⊆ ({⌊x - rowShift p j⌋ - 1, ⌊x - rowShift p j⌋} : Finset ℤ) :=
      fun i hi ↦ by obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hi
                    exact closedInterval_index_mem_pair hg₁ (hs idx hidx).2
    calc s.card = (s.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    have hfst : a.1 ≠ b.1 := fun h ↦ hne (Prod.ext h ((hs a ha).1.trans (hs b hb).1.symm))
    have h₁ := (hs a ha).2; have h₂ := (hs b hb).2
    have h12Z : a.1 < b.1 + 2 := by exact_mod_cast (by linarith : (a.1 : ℝ) < (b.1 : ℝ) + 2)
    have h21Z : b.1 < a.1 + 2 := by exact_mod_cast (by linarith : (b.1 : ℝ) < (a.1 : ℝ) + 2)
    rcases (by omega : b.1 = a.1 + 1 ∨ a.1 = b.1 + 1) with hba | hab
    · rw [hba] at h₂; push_cast at h₂
      exact ⟨a.1 + 1, by push_cast; linarith, by push_cast; linarith⟩
    · rw [hab] at h₁; push_cast at h₁
      exact ⟨b.1 + 1, by push_cast; linarith, by push_cast; linarith⟩

/-- Exact characterization of multiplicity `≤ 3` for the top-right closed 2D offset rectangular
cover: `HasMultiplicityAtMost (offsetRectTopRightClosedBin p g) 3 ↔ g < min p (1 - p)`. -/
theorem hasMultiplicityAtMost_three_offsetRectTopRightClosedBin_iff {p g : ℝ} (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) (hg₀ : 0 < g) (hg₁ : g < 1) :
    HasMultiplicityAtMost (offsetRectTopRightClosedBin p g) 3 ↔ g < min p (1 - p) := by
  constructor
  · intro hmult
    by_contra hnot
    have hle : min p (1 - p) ≤ g := le_of_not_gt hnot
    have hev0 : Even (0 : ℤ) := ⟨0, rfl⟩
    have hodd1 : ¬ Even (1 : ℤ) := by decide
    rcases le_total p (1 - p) with hple | hple
    · have hpg : p ≤ g := by rwa [min_eq_left hple] at hle
      let s : Finset (ℤ × ℤ) := {(-1, 0), (0, 0), (-1, 1), (0, 1)}
      have hcard : s.card = 4 := by decide
      have h4 := hmult (p, 1) s fun idx hidx ↦ by
        simp only [s, Finset.mem_insert, Finset.mem_singleton] at hidx
        rcases hidx with rfl | rfl | rfl | rfl <;>
          simp only [mem_offsetRectTopRightClosedBin_iff, rowShift_of_even p hev0,
            rowShift_of_odd p hodd1, Int.cast_neg, Int.cast_one, Int.cast_zero] <;>
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      omega
    · have h1pg : 1 - p ≤ g := by rwa [min_eq_right hple] at hle
      let s : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (-1, 1), (0, 1)}
      have hcard : s.card = 4 := by decide
      have h4 := hmult (1, 1) s fun idx hidx ↦ by
        simp only [s, Finset.mem_insert, Finset.mem_singleton] at hidx
        rcases hidx with rfl | rfl | rfl | rfl <;>
          simp only [mem_offsetRectTopRightClosedBin_iff, rowShift_of_even p hev0,
            rowShift_of_odd p hodd1, Int.cast_neg, Int.cast_one, Int.cast_zero] <;>
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      omega
  · intro hgmin q s hs
    have hgp : g < p := lt_of_lt_of_le hgmin (min_le_left _ _)
    have hg1p : g < 1 - p := lt_of_lt_of_le hgmin (min_le_right _ _)
    let m : ℤ := ⌊q.2⌋
    let s₀ : Finset (ℤ × ℤ) := s.filter fun idx ↦ idx.2 = m - 1
    let s₁ : Finset (ℤ × ℤ) := s.filter fun idx ↦ idx.2 = m
    have hdisj : Disjoint s₀ s₁ := Finset.disjoint_left.mpr fun _ h0 h1 ↦ by
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    have hunion : s = s₀ ∪ s₁ := by
      ext idx; simp only [s₀, s₁, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      rcases Finset.mem_insert.mp (closedInterval_index_mem_pair hg₁
        (mem_offsetRectTopRightClosedBin_iff.mp (hs idx h)).2) with h2 | h2
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h, Finset.mem_singleton.mp h2⟩
    have hrow : ∀ j, ∀ idx ∈ s.filter (fun idx ↦ idx.2 = j), idx.2 = j ∧
        (idx.1 : ℝ) ≤ q.1 - rowShift p j ∧ q.1 - rowShift p j ≤ (idx.1 : ℝ) + 1 + g :=
      fun j idx hidx ↦ by
        obtain ⟨hmem, hj⟩ := Finset.mem_filter.mp hidx
        have hq := (mem_offsetRectTopRightClosedBin_iff.mp (hs idx hmem)).1; rw [hj] at hq
        exact ⟨hj, by linarith, by linarith⟩
    obtain ⟨hc0, hex0⟩ := row_closed_card_and_corner (s := s₀) hg₁ q.1 (m - 1) (hrow (m - 1))
    obtain ⟨hc1, hex1⟩ := row_closed_card_and_corner (s := s₁) hg₁ q.1 m (hrow m)
    have htot : s.card = s₀.card + s₁.card := by rw [hunion, Finset.card_union_of_disjoint hdisj]
    by_contra hgt
    obtain ⟨u₀, hu₀₁, hu₀₂⟩ := hex0 (by omega)
    obtain ⟨u₁, hu₁₁, hu₁₂⟩ := hex1 (by omega)
    have hpar : Even m ↔ ¬ Even (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq]
      exact Int.even_add_one
    by_cases hm : Even m
    · have hm0 : ¬ Even (m - 1) := hpar.mp hm
      rw [rowShift_of_odd p hm0] at hu₀₁ hu₀₂; rw [rowShift_of_even p hm] at hu₁₁ hu₁₂
      exact no_int_in_unit_open u₁ u₀ (by push_cast; linarith) (by push_cast; linarith)
    · have hm0 : Even (m - 1) := not_not.mp (hpar.not.mp hm)
      rw [rowShift_of_even p hm0] at hu₀₁ hu₀₂; rw [rowShift_of_odd p hm] at hu₁₁ hu₁₂
      exact no_int_in_unit_open u₀ u₁ (by push_cast; linarith) (by push_cast; linarith)

/-- The 2D Brick Cover with `50%` row offset (`p = 1 / 2`) and overlap `g`. -/
noncomputable def brickCover (g : ℝ) : ℤ × ℤ → Set (ℝ × ℝ) := offsetRectOpenBin (1 / 2) g

theorem brickCover_def (g : ℝ) : brickCover g = offsetRectOpenBin (1 / 2) g := by rfl

@[simp] theorem brickCover_apply (g : ℝ) (idx : ℤ × ℤ) :
    brickCover g idx = offsetRectOpenBin (1 / 2) g idx := by rfl

theorem brickCover_nonempty {g : ℝ} (hg₀ : 0 < g) (idx : ℤ × ℤ) :
    (brickCover g idx).Nonempty := offsetRectOpenBin_nonempty (1 / 2) hg₀ idx

theorem brickCover_convex (g : ℝ) (idx : ℤ × ℤ) : Convex ℝ (brickCover g idx) :=
  offsetRectOpenBin_convex (1 / 2) g idx

theorem isOpenCover_brickCover {g : ℝ} (hg₀ : 0 < g) : IsOpenCover (brickCover g) :=
  isOpenCover_offsetRectOpenBin (1 / 2) hg₀

/-- For `0 < g ≤ 1 / 2`, the Brick Cover has multiplicity at most `3`. -/
theorem hasMultiplicityAtMost_three_brickCover {g : ℝ} (hg₀ : 0 < g) (hg_half : g ≤ 1 / 2) :
    HasMultiplicityAtMost (brickCover g) 3 := by
  rw [brickCover_def, hasMultiplicityAtMost_three_offsetRectOpenBin_iff (by norm_num)
    (by norm_num) hg₀ (by linarith)]
  norm_num; exact hg_half

/-- For any `0 < g`, three distinct bins of `brickCover g` intersect at `(0, 0)`. -/
theorem exists_brickCover_triple_inter {g : ℝ} (hg₀ : 0 < g) :
    ∃ σ ∈ coverNerve (brickCover g) (brickCover_nonempty hg₀), σ.card = 3 := by
  let σ : Finset (ℤ × ℤ) := {(-1, 0), (0, 0), (-1, -1)}
  have hcard : σ.card = 3 := by decide
  have hev0 : Even (0 : ℤ) := ⟨0, rfl⟩
  have hodd1 : ¬ Even (-1 : ℤ) := by decide
  refine ⟨σ, mem_coverNerve_iff.mpr ⟨by simp [σ], (0, 0), Set.mem_iInter₂.mpr fun idx hidx ↦ ?_⟩,
    hcard⟩
  simp only [σ, Finset.mem_insert, Finset.mem_singleton] at hidx
  rcases hidx with rfl | rfl | rfl <;>
    simp only [brickCover_apply, mem_offsetRectOpenBin_iff, rowShift_of_even (1 / 2) hev0,
      rowShift_of_odd (1 / 2) hodd1, Int.cast_neg, Int.cast_one, Int.cast_zero] <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- For `0 < g ≤ 1 / 2`, the nerve of `brickCover g` has exact dimension `2`. -/
theorem dimension_coverNerve_brickCover {g : ℝ} (hg₀ : 0 < g) (hg_half : g ≤ 1 / 2) :
    (coverNerve (brickCover g) (brickCover_nonempty hg₀)).dimension = (2 : WithBot ℕ∞) :=
  dimension_coverNerve_eq (hasMultiplicityAtMost_three_brickCover hg₀ hg_half)
    (exists_brickCover_triple_inter hg₀)

/-- For any topological space `X`, any 2D lens `f : X → ℝ × ℝ`, and any `0 < g ≤ 1 / 2`, the
Mapper simplicial complex using `brickCover g` has dimension at most `2` (at most 2-simplices). -/
theorem dimension_mapper_brickCover_le_two {X : Type*} [TopologicalSpace X] (f : X → ℝ × ℝ)
    {g : ℝ} (hg₀ : 0 < g) (hg_half : g ≤ 1 / 2) :
    (mapper f (brickCover g)).dimension ≤ (2 : WithBot ℕ∞) :=
  dimension_mapper_le (hasMultiplicityAtMost_three_brickCover hg₀ hg_half)

end OffsetRectAndBrickCover

/-! ### 4. 3D Comparison: Cuboidal (`8`) vs Brick-Column (`6`) -/

section BrickColumn3D

/-- 3D brick-column (hexagonal-prism-type) open cover formed as the product of the 2D Brick Cover
and 1D open interval bins. -/
noncomputable def brickColumn3DCover (g : ℝ) (idx : (ℤ × ℤ) × ℤ) : Set ((ℝ × ℝ) × ℝ) :=
  brickCover g idx.1 ×ˢ openIntervalBin g idx.2

theorem brickColumn3DCover_def (g : ℝ) (idx : (ℤ × ℤ) × ℤ) :
    brickColumn3DCover g idx = brickCover g idx.1 ×ˢ openIntervalBin g idx.2 := by rfl

@[simp] theorem mem_brickColumn3DCover_iff {g : ℝ} {idx : (ℤ × ℤ) × ℤ} {q : (ℝ × ℝ) × ℝ} :
    q ∈ brickColumn3DCover g idx ↔ q.1 ∈ brickCover g idx.1 ∧ q.2 ∈ openIntervalBin g idx.2 := by
  rfl

theorem brickColumn3DCover_nonempty {g : ℝ} (hg₀ : 0 < g) (idx : (ℤ × ℤ) × ℤ) :
    (brickColumn3DCover g idx).Nonempty :=
  (brickCover_nonempty hg₀ idx.1).prod (openIntervalBin_nonempty hg₀ idx.2)

theorem brickColumn3DCover_convex (g : ℝ) (idx : (ℤ × ℤ) × ℤ) :
    Convex ℝ (brickColumn3DCover g idx) :=
  (brickCover_convex g idx.1).prod (convex_Ioo _ _)

/-- For `0 < g`, `brickColumn3DCover g` is an open cover of `(ℝ × ℝ) × ℝ`. -/
theorem isOpenCover_brickColumn3DCover {g : ℝ} (hg₀ : 0 < g) :
    IsOpenCover (brickColumn3DCover g) :=
  isOpenCover_iff.mpr ⟨fun idx ↦ ((isOpenCover_brickCover hg₀).isOpen idx.1).prod isOpen_Ioo,
    Set.eq_univ_iff_forall.mpr fun ⟨xy, z⟩ ↦ by
      obtain ⟨ij, hij⟩ := (isOpenCover_brickCover hg₀).exists_mem xy
      exact Set.mem_iUnion.mpr ⟨(ij, ⌊z⌋), hij, mem_openIntervalBin_floor hg₀ z⟩⟩

/-- For `0 < g ≤ 1 / 2`, the 3D brick-column cover has multiplicity at most `6`. -/
theorem hasMultiplicityAtMost_six_brickColumn3DCover {g : ℝ} (hg₀ : 0 < g) (hg_half : g ≤ 1 / 2) :
    HasMultiplicityAtMost (brickColumn3DCover g) 6 :=
  hasMultiplicityAtMost_prod (hasMultiplicityAtMost_three_brickCover hg₀ hg_half)
    (hasMultiplicityAtMost_two_openIntervalBin (by linarith))

/-- For `0 < g`, six distinct bins of `brickColumn3DCover g` intersect at `((0, 0), 0)`. -/
theorem exists_brickColumn3DCover_six_inter {g : ℝ} (hg₀ : 0 < g) :
    ∃ σ ∈ coverNerve (brickColumn3DCover g) (brickColumn3DCover_nonempty hg₀), σ.card = 6 := by
  let s2 : Finset (ℤ × ℤ) := {(-1, 0), (0, 0), (-1, -1)}
  let s1 : Finset ℤ := {-1, 0}
  let σ : Finset ((ℤ × ℤ) × ℤ) := s2 ×ˢ s1
  have hcard : σ.card = 6 := by decide
  have hev0 : Even (0 : ℤ) := ⟨0, rfl⟩
  have hodd1 : ¬ Even (-1 : ℤ) := by decide
  refine ⟨σ, mem_coverNerve_iff.mpr ⟨Finset.card_pos.mp (by rw [hcard]; norm_num),
    ((0, 0), 0), Set.mem_iInter₂.mpr fun idx hidx ↦ ?_⟩, hcard⟩
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hidx
  refine mem_brickColumn3DCover_iff.mpr ⟨?_, ?_⟩
  · simp only [s2, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h | h | h <;> rw [h] <;>
      simp only [brickCover_apply, mem_offsetRectOpenBin_iff, rowShift_of_even (1 / 2) hev0,
        rowShift_of_odd (1 / 2) hodd1, Int.cast_neg, Int.cast_one, Int.cast_zero] <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · simp only [s1, Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with h | h <;> rw [h] <;>
      simp only [mem_openIntervalBin_iff, Int.cast_neg, Int.cast_one, Int.cast_zero] <;>
      exact ⟨by linarith, by linarith⟩

/-- For `0 < g ≤ 1 / 2`, the nerve of `brickColumn3DCover g` has exact dimension `5`. -/
theorem dimension_coverNerve_brickColumn3DCover {g : ℝ} (hg₀ : 0 < g) (hg_half : g ≤ 1 / 2) :
    (coverNerve (brickColumn3DCover g) (brickColumn3DCover_nonempty hg₀)).dimension =
      (5 : WithBot ℕ∞) :=
  dimension_coverNerve_eq (hasMultiplicityAtMost_six_brickColumn3DCover hg₀ hg_half)
    (exists_brickColumn3DCover_six_inter hg₀)

/-- For any topological space `X`, any 3D lens `f : X → (ℝ × ℝ) × ℝ`, and any `0 < g ≤ 1 / 2`,
the Mapper complex using `brickColumn3DCover g` has dimension at most `5`. -/
theorem dimension_mapper_brickColumn3DCover_le_five {X : Type*} [TopologicalSpace X]
    (f : X → (ℝ × ℝ) × ℝ) {g : ℝ} (hg₀ : 0 < g) (hg_half : g ≤ 1 / 2) :
    (mapper f (brickColumn3DCover g)).dimension ≤ (5 : WithBot ℕ∞) :=
  dimension_mapper_le (hasMultiplicityAtMost_six_brickColumn3DCover hg₀ hg_half)

/-- Comparison in 3D (`main.tex` line 449): the standard 3D cuboidal cover has multiplicity `8`
and nerve dimension `7`, strictly exceeding the 3D brick-column cover's `6` and `5`. -/
theorem dimension_coverNerve_brickColumn3DCover_lt_cuboid3D {g : ℝ} (hg₀ : 0 < g)
    (hg_half : g ≤ 1 / 2) :
    (coverNerve (brickColumn3DCover g) (brickColumn3DCover_nonempty hg₀)).dimension <
      (coverNerve (nCuboidBin 3 g) (nCuboidBin_nonempty 3 hg₀)).dimension := by
  rw [dimension_coverNerve_brickColumn3DCover hg₀ hg_half,
    dimension_coverNerve_nCuboidBin 3 hg₀ (by linarith)]
  norm_num

end BrickColumn3D

/-! ### 5. Geometric Mesh-Point Angle-Sum Lower Bound -/

section MeshPointGeometry

/-- A non-degenerate closed axis-aligned rectangle `[xlo, xhi] × [ylo, yhi]` in `ℝ × ℝ`. -/
@[ext]
structure ClosedRect where
  /-- Left x-coordinate. -/
  xlo : ℝ
  /-- Right x-coordinate. -/
  xhi : ℝ
  /-- Bottom y-coordinate. -/
  ylo : ℝ
  /-- Top y-coordinate. -/
  yhi : ℝ
  /-- Strict horizontal positivity. -/
  xlo_lt_xhi : xlo < xhi
  /-- Strict vertical positivity. -/
  ylo_lt_yhi : ylo < yhi

/-- The underlying closed subset `[R.xlo, R.xhi] × [R.ylo, R.yhi]` of `ℝ × ℝ`. -/
def ClosedRect.toSet (R : ClosedRect) : Set (ℝ × ℝ) :=
  Set.Icc R.xlo R.xhi ×ˢ Set.Icc R.ylo R.yhi

theorem ClosedRect.toSet_def (R : ClosedRect) :
    R.toSet = Set.Icc R.xlo R.xhi ×ˢ Set.Icc R.ylo R.yhi := by rfl

@[simp] theorem ClosedRect.mem_toSet_iff {R : ClosedRect} {q : ℝ × ℝ} :
    q ∈ R.toSet ↔ (R.xlo ≤ q.1 ∧ q.1 ≤ R.xhi) ∧ (R.ylo ≤ q.2 ∧ q.2 ≤ R.yhi) := by rfl

/-- The open interior `(R.xlo, R.xhi) × (R.ylo, R.yhi)` of a closed axis-aligned rectangle. -/
def ClosedRect.interiorSet (R : ClosedRect) : Set (ℝ × ℝ) :=
  Set.Ioo R.xlo R.xhi ×ˢ Set.Ioo R.ylo R.yhi

theorem ClosedRect.interiorSet_def (R : ClosedRect) :
    R.interiorSet = Set.Ioo R.xlo R.xhi ×ˢ Set.Ioo R.ylo R.yhi := by rfl

@[simp] theorem ClosedRect.mem_interiorSet_iff {R : ClosedRect} {q : ℝ × ℝ} :
    q ∈ R.interiorSet ↔ (R.xlo < q.1 ∧ q.1 < R.xhi) ∧ (R.ylo < q.2 ∧ q.2 < R.yhi) := by rfl

/-- `q` is one of the four corners (vertices) of `R`. -/
def IsVertexOf (q : ℝ × ℝ) (R : ClosedRect) : Prop :=
  (q.1 = R.xlo ∨ q.1 = R.xhi) ∧ (q.2 = R.ylo ∨ q.2 = R.yhi)

theorem isVertexOf_def (q : ℝ × ℝ) (R : ClosedRect) :
    IsVertexOf q R = ((q.1 = R.xlo ∨ q.1 = R.xhi) ∧ (q.2 = R.ylo ∨ q.2 = R.yhi)) := by rfl

@[simp] theorem isVertexOf_iff {q : ℝ × ℝ} {R : ClosedRect} :
    IsVertexOf q R ↔ (q.1 = R.xlo ∨ q.1 = R.xhi) ∧ (q.2 = R.ylo ∨ q.2 = R.yhi) := by rfl

/-- `q` lies in the relative interior of one of the four edges of `R`. -/
def IsEdgeInteriorOf (q : ℝ × ℝ) (R : ClosedRect) : Prop :=
  ((q.1 = R.xlo ∨ q.1 = R.xhi) ∧ R.ylo < q.2 ∧ q.2 < R.yhi) ∨
    ((q.2 = R.ylo ∨ q.2 = R.yhi) ∧ R.xlo < q.1 ∧ q.1 < R.xhi)

theorem isEdgeInteriorOf_def (q : ℝ × ℝ) (R : ClosedRect) :
    IsEdgeInteriorOf q R =
      (((q.1 = R.xlo ∨ q.1 = R.xhi) ∧ R.ylo < q.2 ∧ q.2 < R.yhi) ∨
        ((q.2 = R.ylo ∨ q.2 = R.yhi) ∧ R.xlo < q.1 ∧ q.1 < R.xhi)) := by rfl

@[simp] theorem isEdgeInteriorOf_iff {q : ℝ × ℝ} {R : ClosedRect} :
    IsEdgeInteriorOf q R ↔
      ((q.1 = R.xlo ∨ q.1 = R.xhi) ∧ R.ylo < q.2 ∧ q.2 < R.yhi) ∨
        ((q.2 = R.ylo ∨ q.2 = R.yhi) ∧ R.xlo < q.1 ∧ q.1 < R.xhi) := by rfl

/-- `q` lies in the open interior of `R`. -/
def IsInteriorOf (q : ℝ × ℝ) (R : ClosedRect) : Prop :=
  R.xlo < q.1 ∧ q.1 < R.xhi ∧ R.ylo < q.2 ∧ q.2 < R.yhi

theorem isInteriorOf_def (q : ℝ × ℝ) (R : ClosedRect) :
    IsInteriorOf q R = (R.xlo < q.1 ∧ q.1 < R.xhi ∧ R.ylo < q.2 ∧ q.2 < R.yhi) := by rfl

@[simp] theorem isInteriorOf_iff {q : ℝ × ℝ} {R : ClosedRect} :
    IsInteriorOf q R ↔ R.xlo < q.1 ∧ q.1 < R.xhi ∧ R.ylo < q.2 ∧ q.2 < R.yhi := by rfl

/-- Coordinate sign `+1` (`true`) or `-1` (`false`) indexing the four quadrants around a point. -/
def quadSign (b : Bool) : ℝ := if b then 1 else -1

theorem quadSign_def (b : Bool) : quadSign b = if b then 1 else -1 := by rfl

@[simp] theorem quadSign_true : quadSign true = 1 := by rfl

@[simp] theorem quadSign_false : quadSign false = -1 := by rfl

/-- `R` covers the open quadrant `d : Bool × Bool` around `q` when the diagonal ray in quadrant
`d` enters `R.interiorSet` for all sufficiently small `r > 0`. -/
def coversQuadrant (R : ClosedRect) (q : ℝ × ℝ) (d : Bool × Bool) : Prop :=
  ∃ δ > 0, ∀ r, 0 < r → r < δ →
    (q.1 + r * quadSign d.1, q.2 + r * quadSign d.2) ∈ R.interiorSet

theorem coversQuadrant_def (R : ClosedRect) (q : ℝ × ℝ) (d : Bool × Bool) :
    coversQuadrant R q d =
      (∃ δ > 0, ∀ r, 0 < r → r < δ →
        (q.1 + r * quadSign d.1, q.2 + r * quadSign d.2) ∈ R.interiorSet) := by rfl

/-- The angle contributed by an axis-aligned rectangle `R` at a point `q`, measured as `π / 2`
times the number of open quadrants around `q` covered by `R`. -/
noncomputable def incidentAngle (R : ClosedRect) (q : ℝ × ℝ) : ℝ :=
  let _ : DecidablePred (coversQuadrant R q) := Classical.decPred _
  ((Finset.univ.filter (coversQuadrant R q)).card : ℝ) * (Real.pi / 2)

theorem incidentAngle_eq_card_mul (R : ClosedRect) (q : ℝ × ℝ)
    [DecidablePred (coversQuadrant R q)] :
    incidentAngle R q =
      ((Finset.univ.filter (coversQuadrant R q)).card : ℝ) * (Real.pi / 2) := by
  rw [incidentAngle]
  have h : @Finset.filter (Bool × Bool) (coversQuadrant R q) (Classical.decPred _) Finset.univ =
      Finset.univ.filter (coversQuadrant R q) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h]

private def coversDir1D (a b t : ℝ) (s : Bool) : Prop :=
  if s then a ≤ t ∧ t < b else a < t ∧ t ≤ b

private theorem coversDir1D_iff_ray {a b t : ℝ} {s : Bool} :
    coversDir1D a b t s ↔
      ∃ δ > 0, ∀ r, 0 < r → r < δ → a < t + r * quadSign s ∧ t + r * quadSign s < b := by
  cases s
  · simp only [coversDir1D, quadSign, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one]
    constructor
    · rintro ⟨ha, hb⟩; exact ⟨t - a, by linarith, fun _ _ _ ↦ ⟨by linarith, by linarith⟩⟩
    · rintro ⟨δ, hδ, hray⟩
      have hh := hray (δ / 2) (by linarith) (by linarith)
      refine ⟨by linarith, ?_⟩
      by_contra hlt; push Not at hlt
      set r : ℝ := min (δ / 2) ((t - b) / 2)
      have hrr := (hray r (lt_min (by linarith) (by linarith))
        (lt_of_le_of_lt (min_le_left _ _) (by linarith))).2
      linarith [min_le_right (δ / 2) ((t - b) / 2)]
  · simp only [coversDir1D, quadSign, ↓reduceIte, mul_one]
    constructor
    · rintro ⟨ha, hb⟩; exact ⟨b - t, by linarith, fun _ _ _ ↦ ⟨by linarith, by linarith⟩⟩
    · rintro ⟨δ, hδ, hray⟩
      have hh := hray (δ / 2) (by linarith) (by linarith)
      refine ⟨?_, by linarith⟩
      by_contra hlt; push Not at hlt
      set r : ℝ := min (δ / 2) ((a - t) / 2)
      have hrr := (hray r (lt_min (by linarith) (by linarith))
        (lt_of_le_of_lt (min_le_left _ _) (by linarith))).1
      linarith [min_le_right (δ / 2) ((a - t) / 2)]

private theorem coversQuadrant_iff (R : ClosedRect) (q : ℝ × ℝ) (d : Bool × Bool) :
    coversQuadrant R q d ↔
      coversDir1D R.xlo R.xhi q.1 d.1 ∧ coversDir1D R.ylo R.yhi q.2 d.2 := by
  rw [coversQuadrant_def, coversDir1D_iff_ray, coversDir1D_iff_ray]
  constructor
  · rintro ⟨δ, hδ, hray⟩
    exact ⟨⟨δ, hδ, fun r hr0 hrd ↦ (hray r hr0 hrd).1⟩,
      ⟨δ, hδ, fun r hr0 hrd ↦ (hray r hr0 hrd).2⟩⟩
  · rintro ⟨⟨δ₁, hδ₁, hx⟩, ⟨δ₂, hδ₂, hy⟩⟩
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr0 hrd ↦
      ⟨hx r hr0 (lt_of_lt_of_le hrd (min_le_left _ _)),
        hy r hr0 (lt_of_lt_of_le hrd (min_le_right _ _))⟩⟩

private noncomputable def quadCard (R : ClosedRect) (q : ℝ × ℝ) : ℕ :=
  let _ : DecidablePred (coversQuadrant R q) := Classical.decPred _
  (Finset.univ.filter (coversQuadrant R q)).card

private theorem quadCard_eq (R : ClosedRect) (q : ℝ × ℝ) [DecidablePred (coversQuadrant R q)] :
    quadCard R q = (Finset.univ.filter (coversQuadrant R q)).card := by
  rw [quadCard]
  have h : @Finset.filter (Bool × Bool) (coversQuadrant R q) (Classical.decPred _) Finset.univ =
      Finset.univ.filter (coversQuadrant R q) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h]

private theorem quadCard_eq_mul (R : ClosedRect) (q : ℝ × ℝ)
    [DecidablePred (coversDir1D R.xlo R.xhi q.1)] [DecidablePred (coversDir1D R.ylo R.yhi q.2)] :
    quadCard R q =
      (Finset.univ.filter (coversDir1D R.xlo R.xhi q.1)).card *
      (Finset.univ.filter (coversDir1D R.ylo R.yhi q.2)).card := by
  classical
  rw [quadCard_eq, ← Finset.card_product]
  congr 1
  ext ⟨dx, dy⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, coversQuadrant_iff]

private theorem card_filter_coversDir1D_eq_one {a b t : ℝ} (hab : a < b) (ht : t = a ∨ t = b)
    [DecidablePred (coversDir1D a b t)] :
    (Finset.univ.filter (coversDir1D a b t)).card = 1 := by
  rcases ht with rfl | rfl
  · have h : Finset.univ.filter (coversDir1D t b t) = {true} := by
      ext s; cases s <;> simp [coversDir1D, hab]
    rw [h]; rfl
  · have h : Finset.univ.filter (coversDir1D a t t) = {false} := by
      ext s; cases s <;> simp [coversDir1D, hab]
    rw [h]; rfl

private theorem card_filter_coversDir1D_eq_two {a b t : ℝ} (ha : a < t) (hb : t < b)
    [DecidablePred (coversDir1D a b t)] :
    (Finset.univ.filter (coversDir1D a b t)).card = 2 := by
  have h : Finset.univ.filter (coversDir1D a b t) = Finset.univ := by
    ext s; cases s <;> simp [coversDir1D, ha, hb, ha.le, hb.le]
  rw [h]; decide

private theorem quadCard_eq_one_of_isVertexOf {q : ℝ × ℝ} {R : ClosedRect}
    (hv : IsVertexOf q R) : quadCard R q = 1 := by
  classical
  rw [quadCard_eq_mul, card_filter_coversDir1D_eq_one R.xlo_lt_xhi hv.1,
    card_filter_coversDir1D_eq_one R.ylo_lt_yhi hv.2]

private theorem quadCard_eq_two_of_isEdgeInteriorOf {q : ℝ × ℝ} {R : ClosedRect}
    (he : IsEdgeInteriorOf q R) : quadCard R q = 2 := by
  classical
  rw [quadCard_eq_mul]
  rcases he with ⟨h1, hy1, hy2⟩ | ⟨h2, hx1, hx2⟩
  · rw [card_filter_coversDir1D_eq_one R.xlo_lt_xhi h1, card_filter_coversDir1D_eq_two hy1 hy2]
  · rw [card_filter_coversDir1D_eq_two hx1 hx2, card_filter_coversDir1D_eq_one R.ylo_lt_yhi h2]

private theorem quadCard_eq_four_of_isInteriorOf {q : ℝ × ℝ} {R : ClosedRect}
    (hi : IsInteriorOf q R) : quadCard R q = 4 := by
  classical
  rw [quadCard_eq_mul, card_filter_coversDir1D_eq_two hi.1 hi.2.1,
    card_filter_coversDir1D_eq_two hi.2.2.1 hi.2.2.2]

/-- A rectangle having `q` as a vertex contributes angle `π / 2`. -/
theorem incidentAngle_eq_pi_div_two_of_isVertexOf {q : ℝ × ℝ} {R : ClosedRect}
    (hv : IsVertexOf q R) : incidentAngle R q = Real.pi / 2 := by
  classical
  rw [incidentAngle_eq_card_mul, ← quadCard_eq, quadCard_eq_one_of_isVertexOf hv]; ring

/-- A rectangle having `q` in the interior of one of its edges contributes angle `π`. -/
theorem incidentAngle_eq_pi_of_isEdgeInteriorOf {q : ℝ × ℝ} {R : ClosedRect}
    (he : IsEdgeInteriorOf q R) : incidentAngle R q = Real.pi := by
  classical
  rw [incidentAngle_eq_card_mul, ← quadCard_eq, quadCard_eq_two_of_isEdgeInteriorOf he]; ring

/-- A rectangle having `q` in its interior contributes angle `2 * π`. -/
theorem incidentAngle_eq_two_pi_of_isInteriorOf {q : ℝ × ℝ} {R : ClosedRect}
    (hi : IsInteriorOf q R) : incidentAngle R q = 2 * Real.pi := by
  classical
  rw [incidentAngle_eq_card_mul, ← quadCard_eq, quadCard_eq_four_of_isInteriorOf hi]; ring

private theorem mem_toSet_trichotomy {q : ℝ × ℝ} {R : ClosedRect} (hq : q ∈ R.toSet) :
    IsVertexOf q R ∨ IsEdgeInteriorOf q R ∨ IsInteriorOf q R := by
  rcases hq with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  rcases lt_or_eq_of_le hx1 with hx1 | hx1
  · rcases lt_or_eq_of_le hx2 with hx2 | hx2
    · rcases lt_or_eq_of_le hy1 with hy1 | hy1
      · rcases lt_or_eq_of_le hy2 with hy2 | hy2
        · exact Or.inr (Or.inr ⟨hx1, hx2, hy1, hy2⟩)
        · exact Or.inr (Or.inl (Or.inr ⟨Or.inr hy2, hx1, hx2⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨Or.inl hy1.symm, hx1, hx2⟩))
    · rcases lt_or_eq_of_le hy1 with hy1 | hy1
      · rcases lt_or_eq_of_le hy2 with hy2 | hy2
        · exact Or.inr (Or.inl (Or.inl ⟨Or.inr hx2, hy1, hy2⟩))
        · exact Or.inl ⟨Or.inr hx2, Or.inr hy2⟩
      · exact Or.inl ⟨Or.inr hx2, Or.inl hy1.symm⟩
  · rcases lt_or_eq_of_le hy1 with hy1 | hy1
    · rcases lt_or_eq_of_le hy2 with hy2 | hy2
      · exact Or.inr (Or.inl (Or.inl ⟨Or.inl hx1.symm, hy1, hy2⟩))
      · exact Or.inl ⟨Or.inl hx1.symm, Or.inr hy2⟩
    · exact Or.inl ⟨Or.inl hx1.symm, Or.inl hy1.symm⟩

private theorem sum_quadCard_eq_four {ι : Type*} (I : Finset ι) (R : ι → ClosedRect) (q : ℝ × ℝ)
    (hmem : ∀ i ∈ I, q ∈ (R i).toSet)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (R i).interiorSet (R j).interiorSet)
    (hcov : ∃ δ > 0, Metric.ball q δ ⊆ ⋃ i ∈ I, (R i).toSet) :
    ∑ i ∈ I, quadCard (R i) q = 4 := by
  classical
  let Q : ι → Finset (Bool × Bool) := fun i ↦ Finset.univ.filter (coversQuadrant (R i) q)
  have hpair : Set.PairwiseDisjoint (I : Set ι) Q := fun i hi j hj hne ↦
    Finset.disjoint_left.mpr fun _ hdi hdj ↦ by
      obtain ⟨δ₁, hδ₁, hray₁⟩ := (Finset.mem_filter.mp hdi).2
      obtain ⟨δ₂, hδ₂, hray₂⟩ := (Finset.mem_filter.mp hdj).2
      set r : ℝ := min δ₁ δ₂ / 2
      have hr0 : 0 < r := by positivity
      have hr1 : r < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
      have hr2 : r < δ₂ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
      exact Set.disjoint_left.mp (hdisj i hi j hj hne) (hray₁ r hr0 hr1) (hray₂ r hr0 hr2)
  have hbiUnion : I.biUnion Q = Finset.univ := by
    ext ⟨dx, dy⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    obtain ⟨δ, hδ, hball⟩ := hcov
    set r : ℝ := δ / 2 with hr_def
    have hr0 : 0 < r := by linarith
    set p : ℝ × ℝ := (q.1 + r * quadSign dx, q.2 + r * quadSign dy)
    have hpball : p ∈ Metric.ball q δ := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : |p.1 - q.1| = r := by cases dx <;> simp [p, quadSign, abs_of_pos hr0]
      have h2 : |p.2 - q.2| = r := by cases dy <;> simp [p, quadSign, abs_of_pos hr0]
      rw [h1, h2, max_self]; linarith
    obtain ⟨i, hi, hpi⟩ := Set.mem_iUnion₂.mp (hball hpball)
    refine ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [coversQuadrant_iff]
    have hqi := ClosedRect.mem_toSet_iff.mp (hmem i hi)
    have hpi' := ClosedRect.mem_toSet_iff.mp hpi
    constructor
    · cases dx <;> simp only [coversDir1D, p, quadSign, Bool.false_eq_true, ↓reduceIte,
        mul_neg, mul_one] at hpi' ⊢ <;> exact ⟨by linarith, by linarith⟩
    · cases dy <;> simp only [coversDir1D, p, quadSign, Bool.false_eq_true, ↓reduceIte,
        mul_neg, mul_one] at hpi' ⊢ <;> exact ⟨by linarith, by linarith⟩
  calc ∑ i ∈ I, quadCard (R i) q = ∑ i ∈ I, (Q i).card :=
        Finset.sum_congr rfl fun i _ ↦ quadCard_eq (R i) q
    _ = (I.biUnion Q).card := (Finset.card_biUnion hpair).symm
    _ = (Finset.univ : Finset (Bool × Bool)).card := by rw [hbiUnion]
    _ = 4 := by decide

/-- At any point `q` locally covered by interior-disjoint closed axis-aligned rectangles all
containing `q`, the incident angles sum to `2 * π`. -/
theorem meshPoint_angle_sum {ι : Type*} (I : Finset ι) (R : ι → ClosedRect) (q : ℝ × ℝ)
    (hmem : ∀ i ∈ I, q ∈ (R i).toSet)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (R i).interiorSet (R j).interiorSet)
    (hcov : ∃ δ > 0, Metric.ball q δ ⊆ ⋃ i ∈ I, (R i).toSet) :
    ∑ i ∈ I, incidentAngle (R i) q = 2 * Real.pi := by
  classical
  have hsum := sum_quadCard_eq_four I R q hmem hdisj hcov
  have hangle : ∀ i ∈ I, incidentAngle (R i) q = (quadCard (R i) q : ℝ) * (Real.pi / 2) :=
    fun i _ ↦ by rw [incidentAngle_eq_card_mul, quadCard_eq]
  rw [Finset.sum_congr rfl hangle, ← Finset.sum_mul, ← Nat.cast_sum, hsum]
  push_cast; ring

/-- Main geometric mesh-point lower bound (`main.tex` lines 458–463): at any mesh point `q`
locally covered by interior-disjoint closed axis-aligned rectangles where at least one rectangle
has `q` as a vertex, the incident angles sum to `2 * π`, at least `3` rectangles meet at `q`, and
if exactly `3` meet then their angles split as `π + π / 2 + π / 2`. -/
theorem meshPoint_angle_sum_and_min_three {ι : Type*} (I : Finset ι) (R : ι → ClosedRect)
    (q : ℝ × ℝ) (hmem : ∀ i ∈ I, q ∈ (R i).toSet)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (R i).interiorSet (R j).interiorSet)
    (hcov : ∃ δ > 0, Metric.ball q δ ⊆ ⋃ i ∈ I, (R i).toSet)
    (hvert : ∃ i₀ ∈ I, IsVertexOf q (R i₀)) :
    (∑ i ∈ I, incidentAngle (R i) q = 2 * Real.pi) ∧
    3 ≤ I.card ∧
    (I.card = 3 → ∃ a ∈ I, ∃ b ∈ I, ∃ c ∈ I,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      IsEdgeInteriorOf q (R a) ∧ incidentAngle (R a) q = Real.pi ∧
      IsVertexOf q (R b) ∧ incidentAngle (R b) q = Real.pi / 2 ∧
      IsVertexOf q (R c) ∧ incidentAngle (R c) q = Real.pi / 2) := by
  classical
  have hsum4 := sum_quadCard_eq_four I R q hmem hdisj hcov
  obtain ⟨i₀, hi₀, hv₀⟩ := hvert
  have hc₀ : quadCard (R i₀) q = 1 := quadCard_eq_one_of_isVertexOf hv₀
  have hclass : ∀ i ∈ I, IsVertexOf q (R i) ∨ IsEdgeInteriorOf q (R i) := fun i hi ↦ by
    rcases mem_toSet_trichotomy (hmem i hi) with hv | he | hint
    · exact Or.inl hv
    · exact Or.inr he
    · exfalso
      have hc4 : quadCard (R i) q = 4 := quadCard_eq_four_of_isInteriorOf hint
      have hne : i ≠ i₀ := fun h ↦ by rw [h, hc₀] at hc4; omega
      have hsub : ({i, i₀} : Finset ι) ⊆ I :=
        Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hi₀)
      have hge := Finset.sum_le_sum_of_subset (f := fun j ↦ quadCard (R j) q) hsub
      rw [Finset.sum_pair hne, hc4, hc₀, hsum4] at hge; omega
  have hle2 : ∀ i ∈ I, quadCard (R i) q ≤ 2 := fun i hi ↦ by
    rcases hclass i hi with hv | he
    · rw [quadCard_eq_one_of_isVertexOf hv]; omega
    · rw [quadCard_eq_two_of_isEdgeInteriorOf he]
  have herase_sum : ∑ i ∈ I.erase i₀, quadCard (R i) q = 3 := by
    have := Finset.add_sum_erase I (fun j ↦ quadCard (R j) q) hi₀; omega
  have herase_bound : 3 ≤ 2 * (I.erase i₀).card := by
    calc 3 = ∑ i ∈ I.erase i₀, quadCard (R i) q := herase_sum.symm
      _ ≤ ∑ _i ∈ I.erase i₀, 2 :=
          Finset.sum_le_sum fun i hi ↦ hle2 i (Finset.mem_of_mem_erase hi)
      _ = 2 * (I.erase i₀).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_erase : (I.erase i₀).card = I.card - 1 := Finset.card_erase_of_mem hi₀
  refine ⟨meshPoint_angle_sum I R q hmem hdisj hcov, by omega, fun hEq3 ↦ ?_⟩
  obtain ⟨j₁, j₂, hjne, herase_eq⟩ := Finset.card_eq_two.mp (by omega : (I.erase i₀).card = 2)
  have hj₁_er : j₁ ∈ I.erase i₀ := by rw [herase_eq]; simp
  have hj₂_er : j₂ ∈ I.erase i₀ := by rw [herase_eq]; simp
  have hj₁ : j₁ ∈ I := Finset.mem_of_mem_erase hj₁_er
  have hj₂ : j₂ ∈ I := Finset.mem_of_mem_erase hj₂_er
  have hj₁_ne : j₁ ≠ i₀ := (Finset.mem_erase.mp hj₁_er).1
  have hj₂_ne : j₂ ≠ i₀ := (Finset.mem_erase.mp hj₂_er).1
  have hsum_pair : quadCard (R j₁) q + quadCard (R j₂) q = 3 := by
    rw [herase_eq, Finset.sum_pair hjne] at herase_sum; exact herase_sum
  rcases hclass j₁ hj₁ with hv₁ | he₁ <;> rcases hclass j₂ hj₂ with hv₂ | he₂
  · rw [quadCard_eq_one_of_isVertexOf hv₁, quadCard_eq_one_of_isVertexOf hv₂] at hsum_pair; omega
  · exact ⟨j₂, hj₂, j₁, hj₁, i₀, hi₀, hjne.symm, hj₂_ne, hj₁_ne,
      he₂, incidentAngle_eq_pi_of_isEdgeInteriorOf he₂,
      hv₁, incidentAngle_eq_pi_div_two_of_isVertexOf hv₁,
      hv₀, incidentAngle_eq_pi_div_two_of_isVertexOf hv₀⟩
  · exact ⟨j₁, hj₁, j₂, hj₂, i₀, hi₀, hjne, hj₁_ne, hj₂_ne,
      he₁, incidentAngle_eq_pi_of_isEdgeInteriorOf he₁,
      hv₂, incidentAngle_eq_pi_div_two_of_isVertexOf hv₂,
      hv₀, incidentAngle_eq_pi_div_two_of_isVertexOf hv₀⟩
  · rw [quadCard_eq_two_of_isEdgeInteriorOf he₁,
      quadCard_eq_two_of_isEdgeInteriorOf he₂] at hsum_pair; omega

/-- The unit brick wall tiling of `ℝ × ℝ` underlying the Brick Cover (`50%` row offset). -/
noncomputable def unitBrick (idx : ℤ × ℤ) : ClosedRect where
  xlo := (idx.1 : ℝ) + rowShift (1 / 2) idx.2
  xhi := (idx.1 : ℝ) + rowShift (1 / 2) idx.2 + 1
  ylo := (idx.2 : ℝ)
  yhi := (idx.2 : ℝ) + 1
  xlo_lt_xhi := by linarith
  ylo_lt_yhi := by linarith

theorem unitBrick_def (idx : ℤ × ℤ) :
    unitBrick idx = ⟨(idx.1 : ℝ) + rowShift (1 / 2) idx.2,
      (idx.1 : ℝ) + rowShift (1 / 2) idx.2 + 1, (idx.2 : ℝ), (idx.2 : ℝ) + 1,
      by linarith, by linarith⟩ := by rfl

/-- Distinct bricks of the unit brick wall have disjoint open interiors. -/
theorem unitBrick_interior_disjoint {idx₁ idx₂ : ℤ × ℤ} (hne : idx₁ ≠ idx₂) :
    Disjoint (unitBrick idx₁).interiorSet (unitBrick idx₂).interiorSet := by
  refine Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
  rw [ClosedRect.mem_interiorSet_iff] at hp₁ hp₂; simp only [unitBrick] at hp₁ hp₂
  have hy12Z : idx₁.2 < idx₂.2 + 1 := by
    exact_mod_cast (by linarith : (idx₁.2 : ℝ) < (idx₂.2 : ℝ) + 1)
  have hy21Z : idx₂.2 < idx₁.2 + 1 := by
    exact_mod_cast (by linarith : (idx₂.2 : ℝ) < (idx₁.2 : ℝ) + 1)
  have hyEq : idx₁.2 = idx₂.2 := by omega
  rw [hyEq] at hp₁
  have hx12Z : idx₁.1 < idx₂.1 + 1 := by
    exact_mod_cast (by linarith : (idx₁.1 : ℝ) < (idx₂.1 : ℝ) + 1)
  have hx21Z : idx₂.1 < idx₁.1 + 1 := by
    exact_mod_cast (by linarith : (idx₂.1 : ℝ) < (idx₁.1 : ℝ) + 1)
  exact Prod.ext (by omega) hyEq

private theorem unitBrick_tJunction_data :
    let I : Finset (ℤ × ℤ) := {(-1, 1), (-1, 0), (0, 0)}
    (∀ idx ∈ I, ((0 : ℝ), (1 : ℝ)) ∈ (unitBrick idx).toSet) ∧
    (∃ δ > 0, Metric.ball ((0 : ℝ), (1 : ℝ)) δ ⊆ ⋃ idx ∈ I, (unitBrick idx).toSet) ∧
    IsEdgeInteriorOf (0, 1) (unitBrick (-1, 1)) ∧
    IsVertexOf (0, 1) (unitBrick (-1, 0)) ∧
    IsVertexOf (0, 1) (unitBrick (0, 0)) := by
  have hev0 : Even (0 : ℤ) := ⟨0, rfl⟩
  have hodd1 : ¬ Even (1 : ℤ) := by decide
  refine ⟨fun idx hidx ↦ ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
    rcases hidx with rfl | rfl | rfl <;>
      simp only [ClosedRect.mem_toSet_iff, unitBrick, rowShift_of_even (1 / 2) hev0,
        rowShift_of_odd (1 / 2) hodd1, Int.cast_neg, Int.cast_one, Int.cast_zero] <;> norm_num
  · refine ⟨1 / 2, by norm_num, fun p hp ↦ ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hp
    have hx := abs_lt.mp hp.1; have hy := abs_lt.mp hp.2
    by_cases h1 : 1 ≤ p.2
    · refine Set.mem_iUnion₂.mpr ⟨(-1, 1), by simp, ?_⟩
      simp only [ClosedRect.mem_toSet_iff, unitBrick, rowShift_of_odd (1 / 2) hodd1,
        Int.cast_neg, Int.cast_one]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · by_cases hx0 : p.1 ≤ 0
      · refine Set.mem_iUnion₂.mpr ⟨(-1, 0), by simp, ?_⟩
        simp only [ClosedRect.mem_toSet_iff, unitBrick, rowShift_of_even (1 / 2) hev0,
          Int.cast_neg, Int.cast_one, Int.cast_zero]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · refine Set.mem_iUnion₂.mpr ⟨(0, 0), by simp, ?_⟩
        simp only [ClosedRect.mem_toSet_iff, unitBrick, rowShift_of_even (1 / 2) hev0,
          Int.cast_zero]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · simp only [isEdgeInteriorOf_iff, unitBrick, rowShift_of_odd (1 / 2) hodd1, Int.cast_neg,
      Int.cast_one]; norm_num
  · simp only [isVertexOf_iff, unitBrick, rowShift_of_even (1 / 2) hev0, Int.cast_neg,
      Int.cast_one, Int.cast_zero]; norm_num
  · simp only [isVertexOf_iff, unitBrick, rowShift_of_even (1 / 2) hev0, Int.cast_zero]; norm_num

/-- Non-vacuity instantiation of `meshPoint_angle_sum_and_min_three` on the 3-brick T-junction
vertex `(0, 1)` of the unit brick wall, realizing `2 * π = π + π / 2 + π / 2`. -/
theorem unitBrick_tJunction_witness :
    let I : Finset (ℤ × ℤ) := {(-1, 1), (-1, 0), (0, 0)}
    (∑ idx ∈ I, incidentAngle (unitBrick idx) (0, 1) = 2 * Real.pi) ∧
    I.card = 3 ∧
    IsEdgeInteriorOf (0, 1) (unitBrick (-1, 1)) ∧
    incidentAngle (unitBrick (-1, 1)) (0, 1) = Real.pi ∧
    IsVertexOf (0, 1) (unitBrick (-1, 0)) ∧
    incidentAngle (unitBrick (-1, 0)) (0, 1) = Real.pi / 2 ∧
    IsVertexOf (0, 1) (unitBrick (0, 0)) ∧
    incidentAngle (unitBrick (0, 0)) (0, 1) = Real.pi / 2 := by
  let I : Finset (ℤ × ℤ) := {(-1, 1), (-1, 0), (0, 0)}
  obtain ⟨hmem, hcov, he_m11, hv_m10, hv_00⟩ := unitBrick_tJunction_data
  have hmain := meshPoint_angle_sum_and_min_three I unitBrick (0, 1) hmem
    (fun _ _ _ _ hne ↦ unitBrick_interior_disjoint hne) hcov ⟨(-1, 0), by simp [I], hv_m10⟩
  exact ⟨hmain.1, by decide, he_m11, incidentAngle_eq_pi_of_isEdgeInteriorOf he_m11,
    hv_m10, incidentAngle_eq_pi_div_two_of_isVertexOf hv_m10,
    hv_00, incidentAngle_eq_pi_div_two_of_isVertexOf hv_00⟩

/-- Any cover `U` obtained by growing a locally covering family of interior-disjoint closed
axis-aligned rectangles around a mesh vertex `q` cannot have multiplicity at most `2`
(`main.tex` lines 456–463). -/
theorem not_hasMultiplicityAtMost_two_of_meshPoint {ι : Type*} (I : Finset ι) (R : ι → ClosedRect)
    (U : ι → Set (ℝ × ℝ)) (q : ℝ × ℝ) (hmem : ∀ i ∈ I, q ∈ (R i).toSet)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (R i).interiorSet (R j).interiorSet)
    (hcov : ∃ δ > 0, Metric.ball q δ ⊆ ⋃ i ∈ I, (R i).toSet)
    (hvert : ∃ i₀ ∈ I, IsVertexOf q (R i₀))
    (hgrow : ∀ i ∈ I, (R i).toSet ⊆ U i) :
    ¬ HasMultiplicityAtMost U 2 := by
  intro hm
  have hmin := (meshPoint_angle_sum_and_min_three I R q hmem hdisj hcov hvert).2.1
  have hle := hm q I fun i hi ↦ hgrow i hi (hmem i hi)
  omega

/-- Instantiation of `not_hasMultiplicityAtMost_two_of_meshPoint` on the unit brick wall
(`main.tex` lines 456–463): any cover `U` obtained by growing the unit bricks `unitBrick idx`
cannot have multiplicity at most `2` (so at least `3` bins must overlap at `(0, 1)`). -/
theorem unitBrick_grown_not_hasMultiplicityAtMost_two (U : ℤ × ℤ → Set (ℝ × ℝ))
    (hgrow : ∀ idx, (unitBrick idx).toSet ⊆ U idx) :
    ¬ HasMultiplicityAtMost U 2 := by
  let I : Finset (ℤ × ℤ) := {(-1, 1), (-1, 0), (0, 0)}
  obtain ⟨hmem, hcov, _, hv_m10, _⟩ := unitBrick_tJunction_data
  exact not_hasMultiplicityAtMost_two_of_meshPoint I unitBrick U (0, 1) hmem
    (fun _ _ _ _ hne ↦ unitBrick_interior_disjoint hne) hcov ⟨(-1, 0), by simp [I], hv_m10⟩
    fun idx _ ↦ hgrow idx

end MeshPointGeometry

/-! ### 6. Unique Optimality of the `50%` Offset and Non-Degenerate Mapper Witness -/

section OptimalOffsetAndWitness

/-- The safe overlap threshold `min p (1 - p)` is always at most `1 / 2`. -/
theorem min_offset_le_half (p : ℝ) : min p (1 - p) ≤ 1 / 2 := by
  linarith [min_le_left p (1 - p), min_le_right p (1 - p)]

/-- The safe overlap threshold `min p (1 - p)` attains `1 / 2` if and only if `p = 1 / 2`. -/
theorem min_offset_eq_half_iff (p : ℝ) : min p (1 - p) = 1 / 2 ↔ p = 1 / 2 :=
  ⟨fun h ↦ by linarith [min_le_left p (1 - p), min_le_right p (1 - p)],
    fun h ↦ by subst h; norm_num⟩

/-- Left-shift vs right-shift symmetry of the safe overlap threshold (`main.tex` line 467). -/
theorem min_offset_symm (p : ℝ) : min (1 - p) (1 - (1 - p)) = min p (1 - p) := by
  rw [sub_sub_cancel, min_comm]

/-- Unique optimality of `p = 1 / 2` (`main.tex` lines 464–469): among `p ∈ [0, 1]`, the `50%`
offset `p = 1 / 2` is the unique offset maintaining multiplicity `≤ 3` at overlap `g = 1 / 2`. -/
theorem unique_optimal_brick_offset {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    HasMultiplicityAtMost (offsetRectOpenBin p (1 / 2)) 3 ↔ p = 1 / 2 := by
  rw [hasMultiplicityAtMost_three_offsetRectOpenBin_iff hp₀ hp₁ (by norm_num) (by norm_num)]
  exact ⟨fun h ↦ (min_offset_eq_half_iff p).mp (le_antisymm (min_offset_le_half p) h),
    fun h ↦ by subst h; norm_num⟩

/-- Unique optimality of `p = 1 / 2` for the top-right closed offset cover: `p = 1 / 2` is the
unique offset in `[0, 1]` maintaining multiplicity `≤ 3` for all overlaps `0 < g < 1 / 2`. -/
theorem unique_optimal_brick_offset_closed {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (∀ g : ℝ, 0 < g → g < 1 / 2 → HasMultiplicityAtMost (offsetRectTopRightClosedBin p g) 3) ↔
      p = 1 / 2 := by
  constructor
  · intro hall
    by_contra hne
    have hlt : min p (1 - p) < 1 / 2 :=
      lt_of_le_of_ne (min_offset_le_half p) ((min_offset_eq_half_iff p).not.mpr hne)
    have hmin0 : 0 ≤ min p (1 - p) := le_min hp₀ (by linarith)
    set g : ℝ := (min p (1 - p) + 1 / 2) / 2 with hg_def
    have hmult := hall g (by linarith) (by linarith)
    rw [hasMultiplicityAtMost_three_offsetRectTopRightClosedBin_iff hp₀ hp₁ (by linarith)
      (by linarith)] at hmult
    linarith
  · rintro rfl g hg0 hghalf
    rw [hasMultiplicityAtMost_three_offsetRectTopRightClosedBin_iff (by norm_num) (by norm_num)
      hg0 (by linarith)]
    norm_num; exact hghalf

/-- Non-degenerate Mapper witness on `ℝ × ℝ` with the identity lens and `brickCover (1 / 4)`:
the Mapper complex has exact dimension `2`, containing an explicit `2`-simplex and zero
`3`-simplices. -/
theorem dimension_mapper_id_brickCover_quarter :
    (mapper (id : ℝ × ℝ → ℝ × ℝ) (brickCover (1 / 4))).dimension = (2 : WithBot ℕ∞) ∧
    (∃ σ ∈ mapper (id : ℝ × ℝ → ℝ × ℝ) (brickCover (1 / 4)), σ.card = 3) ∧
    (¬ ∃ σ ∈ mapper (id : ℝ × ℝ → ℝ × ℝ) (brickCover (1 / 4)), σ.card = 4) := by
  classical
  have hg₀ : (0 : ℝ) < 1 / 4 := by norm_num
  have hg_half : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
  have hev0 : Even (0 : ℤ) := ⟨0, rfl⟩
  have hodd1 : ¬ Even (-1 : ℤ) := by decide
  have h1 : ((0 : ℝ), (0 : ℝ)) ∈ (id : ℝ × ℝ → ℝ × ℝ) ⁻¹' brickCover (1 / 4) (-1, 0) := by
    simp only [Set.mem_preimage, id_eq, brickCover_apply, mem_offsetRectOpenBin_iff,
      rowShift_of_even (1 / 2) hev0, Int.cast_neg, Int.cast_one, Int.cast_zero]; norm_num
  have h2 : ((0 : ℝ), (0 : ℝ)) ∈ (id : ℝ × ℝ → ℝ × ℝ) ⁻¹' brickCover (1 / 4) (0, 0) := by
    simp only [Set.mem_preimage, id_eq, brickCover_apply, mem_offsetRectOpenBin_iff,
      rowShift_of_even (1 / 2) hev0, Int.cast_zero]; norm_num
  have h3 : ((0 : ℝ), (0 : ℝ)) ∈ (id : ℝ × ℝ → ℝ × ℝ) ⁻¹' brickCover (1 / 4) (-1, -1) := by
    simp only [Set.mem_preimage, id_eq, brickCover_apply, mem_offsetRectOpenBin_iff,
      rowShift_of_odd (1 / 2) hodd1, Int.cast_neg, Int.cast_one]; norm_num
  let v₁ : PullbackIdx (id : ℝ × ℝ → ℝ × ℝ) (brickCover (1 / 4)) :=
    ⟨(-1, 0), pathComponentMk ⟨(0, 0), h1⟩⟩
  let v₂ : PullbackIdx (id : ℝ × ℝ → ℝ × ℝ) (brickCover (1 / 4)) :=
    ⟨(0, 0), pathComponentMk ⟨(0, 0), h2⟩⟩
  let v₃ : PullbackIdx (id : ℝ × ℝ → ℝ × ℝ) (brickCover (1 / 4)) :=
    ⟨(-1, -1), pathComponentMk ⟨(0, 0), h3⟩⟩
  have hne12 : v₁ ≠ v₂ := fun h ↦ by have := congrArg Sigma.fst h; simp [v₁, v₂] at this
  have hne13 : v₁ ≠ v₃ := fun h ↦ by have := congrArg Sigma.fst h; simp [v₁, v₃] at this
  have hne23 : v₂ ≠ v₃ := fun h ↦ by have := congrArg Sigma.fst h; simp [v₂, v₃] at this
  let σ : Finset (PullbackIdx (id : ℝ × ℝ → ℝ × ℝ) (brickCover (1 / 4))) := {v₁, v₂, v₃}
  have hcard : σ.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr hne23
    · simp [hne12, hne13]
  have hσmem : σ ∈ mapper (id : ℝ × ℝ → ℝ × ℝ) (brickCover (1 / 4)) := by
    refine mem_mapper_iff.mpr ⟨by simp [σ], (0, 0), Set.mem_iInter₂.mpr fun v hv ↦ ?_⟩
    simp only [σ, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · rw [pullbackCover_apply]; exact mem_pathComponentSet_iff.mpr ⟨h1, rfl⟩
    · rw [pullbackCover_apply]; exact mem_pathComponentSet_iff.mpr ⟨h2, rfl⟩
    · rw [pullbackCover_apply]; exact mem_pathComponentSet_iff.mpr ⟨h3, rfl⟩
  have hle := dimension_mapper_brickCover_le_two (id : ℝ × ℝ → ℝ × ℝ) hg₀ hg_half
  have hge : (2 : WithBot ℕ∞) ≤ (mapper (id : ℝ × ℝ → ℝ × ℝ) (brickCover (1 / 4))).dimension := by
    simpa [hcard] using AbstractSimplicialComplex.le_dimension hσmem
  have hno4 : ¬ ∃ τ ∈ mapper (id : ℝ × ℝ → ℝ × ℝ) (brickCover (1 / 4)), τ.card = 4 := by
    rintro ⟨τ, hτ, hτ4⟩
    have := card_le_of_mem_mapper (hasMultiplicityAtMost_three_brickCover hg₀ hg_half) hτ; omega
  exact ⟨le_antisymm hle hge, ⟨σ, hσmem, hcard⟩, hno4⟩

end OptimalOffsetAndWitness

end Papers.arxiv_1903_02755
