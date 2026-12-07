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

public import Papers.arxiv_1903_02755.ViolationDetection

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Refinement Scale Windows, Two-Scale Towers, and Circle Violation Witness

This module formalizes the finite refinement scale window `{ε ∈ ℕ | 0.5 * ε₀ ≤ ε ≤ ε₀}`, a
formal counterexample and sharp repairs for the literal integer-grid cover tower in Section 4.2,
and a concrete Mapper violation witness on the unit circle `S¹ ⊆ ℝ²`, under standard Lean axioms.

## Main declarations

- `refinementScaleWindow`, `uniformGridOpenBin`, `uniformGridCover1D`: discrete dyadic refinement
  scale window and overlapping 1D uniform-grid open covers.
- `not_exists_coverMap_uniformGridCover1D_three_four`, `not_subset_uniformGridOpenBin_four_Icc`:
  formal counterexample showing that non-divisible integer scales (`ε = 3, ε₀ = 4`) admit no
  `CoverMap` into scale `ε₀`.
- `uniformGridCoverMap_of_dvd`, `twoScaleRefinementTower`: sharp repairs for exact integer
  subdivisions `m * ε = ε'` and two-scale cover towers `{U_{ε₀/2}, U_{ε₀}}`.
- `circleSpace`, `circleLens`, `circleCover`, `circleEdge_mem_mapperGraph`,
  `nontrivial_connectedComponents_circleOverlap`, `circleEdge_not_contractible`,
  `circleEdge_reebSpace_not_homotopyEquiv`: non-degenerate Mapper violation witness on `S¹`.
- `circleOverlapSet`, `circleOverlapLens`, `circleOverlapCoarseCover`, `circleOverlapFineCover`,
  `circleOverlapCoverMap`, `circleOverlapTwoScaleTower`, `ε_half`, `ε_one`,
  `multiscaleMapperBetti_circleOverlapTwoScaleTower_eq_two`,
  `circleOverlap_isPersistentMultiscaleBetti_two`, `circleOverlap_edge_violation`: end-to-end
  Section 4.2 persistent `β₀ > 1` violation witness on `S¹`.

## Source correspondence

Formalizes eq. `(19)` (`\Tower' = \{\Cover_\eps\}_{\eps \in \N, 0.5\eps_0 \le \eps \le \eps_0}`)
and the edge-violation example in Section `sec:det bad` of
`main.tex` (`arXiv:1903.02755v2`).

## Source statement notes

At `main.tex` line 428 (`arXiv:1903.02755v2`), eq. `(19)` claims
that uniform-grid covers indexed by all integers `0.5 ε₀ ≤ ε ≤ ε₀` form a cover tower. For
`ε₀ = 4`, `ε = 3`, and overlap `0 < g < 1`, bin `1` at scale `3` is not contained in any bin at
scale `4` (`not_exists_coverMap_uniformGridCover1D_three_four`); restricting to exact divisors
`m * ε = ε'` (`uniformGridCoverMap_of_dvd`) or the two-scale refinement `{ε₀ / 2, ε₀}`
(`twoScaleRefinementTower`) repairs the tower structure.
-/

public section

namespace Papers.arxiv_1903_02755

open scoped ContinuousMap

universe u v w

/-! ### Refinement scale window, literal integer-grid erratum, and two-scale cover towers -/

section RefinementGridAndTwoScaleTower

/-- Discrete refinement scale window `{ε ∈ ℕ | 0.5 * ε₀ ≤ ε ≤ ε₀}` used when refining a pullback
cover by up to a factor of `2`. -/
def refinementScaleWindow (ε₀ : ℕ) : Finset ℕ := Finset.Icc ((ε₀ + 1) / 2) ε₀

theorem refinementScaleWindow_def (ε₀ : ℕ) :
    refinementScaleWindow ε₀ = Finset.Icc ((ε₀ + 1) / 2) ε₀ := by rfl

@[simp] theorem mem_refinementScaleWindow_iff {ε₀ ε : ℕ} :
    ε ∈ refinementScaleWindow ε₀ ↔ (ε₀ : ℝ) / 2 ≤ (ε : ℝ) ∧ ε ≤ ε₀ := by
  rw [refinementScaleWindow_def, Finset.mem_Icc]
  refine and_congr_left' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hreal : (ε₀ : ℝ) ≤ 2 * (ε : ℝ) := by exact_mod_cast (show ε₀ ≤ 2 * ε by omega)
    linarith
  · have hnat : ε₀ ≤ 2 * ε := by exact_mod_cast (show (ε₀ : ℝ) ≤ 2 * (ε : ℝ) by linarith)
    omega

theorem self_mem_refinementScaleWindow (ε₀ : ℕ) : ε₀ ∈ refinementScaleWindow ε₀ := by
  rw [refinementScaleWindow_def, Finset.mem_Icc]; omega

theorem refinementScaleWindow_nonempty (ε₀ : ℕ) : (refinementScaleWindow ε₀).Nonempty :=
  ⟨ε₀, self_mem_refinementScaleWindow ε₀⟩

theorem three_mem_refinementScaleWindow_four : 3 ∈ refinementScaleWindow 4 := by
  rw [refinementScaleWindow_def, Finset.mem_Icc]; omega

/-- Overlapping 1D uniform-grid open bin `(k * ε - g * ε, (k + 1) * ε + g * ε)`. -/
def uniformGridOpenBin (k : ℤ) (ε g : ℝ) : Set ℝ :=
  Set.Ioo ((k : ℝ) * ε - g * ε) (((k : ℝ) + 1) * ε + g * ε)

theorem uniformGridOpenBin_def (k : ℤ) (ε g : ℝ) :
    uniformGridOpenBin k ε g =
      Set.Ioo ((k : ℝ) * ε - g * ε) (((k : ℝ) + 1) * ε + g * ε) := by rfl

@[simp] theorem mem_uniformGridOpenBin_iff {k : ℤ} {ε g x : ℝ} :
    x ∈ uniformGridOpenBin k ε g ↔
      (k : ℝ) * ε - g * ε < x ∧ x < ((k : ℝ) + 1) * ε + g * ε := by rfl

theorem isOpen_uniformGridOpenBin (k : ℤ) (ε g : ℝ) : IsOpen (uniformGridOpenBin k ε g) := by
  rw [uniformGridOpenBin_def]
  exact isOpen_Ioo

/-- Standard 1D overlapping uniform-grid cover of `S ⊆ ℝ` with bin size `ε` and overlap `g`. -/
@[expose, reducible] noncomputable def uniformGridCover1D (S : Set ℝ) (ε g : ℝ) (hε : 0 < ε)
    (hg : 0 < g) : CoverOn.{0, 0} S where
  Idx := ℤ
  sets k := uniformGridOpenBin k ε g
  cover := fun x _ ↦ Set.mem_iUnion.mpr ⟨⌊x / ε⌋, by
    rw [mem_uniformGridOpenBin_iff]
    have hfl : (⌊x / ε⌋ : ℝ) ≤ x / ε := Int.floor_le (x / ε)
    have hlt : x / ε < (⌊x / ε⌋ : ℝ) + 1 := Int.lt_floor_add_one (x / ε)
    have h1 : (⌊x / ε⌋ : ℝ) * ε ≤ x := (le_div_iff₀ hε).mp hfl
    have h2 : x < ((⌊x / ε⌋ : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hlt
    have hge : 0 < g * ε := mul_pos hg hε
    exact ⟨by linarith, by linarith⟩⟩

@[simp] theorem uniformGridCover1D_sets (S : Set ℝ) (ε g : ℝ) (hε : 0 < ε) (hg : 0 < g)
    (k : ℤ) : (uniformGridCover1D S ε g hε hg).sets k = uniformGridOpenBin k ε g := by rfl

theorem uniformGridOpenBin_one_three_subset_Icc {g : ℝ} (hg1 : g < 1) :
    uniformGridOpenBin 1 3 g ⊆ Set.Icc (0 : ℝ) 9 := by
  intro x hx
  rw [mem_uniformGridOpenBin_iff] at hx
  norm_num at hx
  exact ⟨by linarith, by linarith⟩

/-- Counterexample to the literal integer-grid tower claim (`main.tex` eq. `(19)`, `ε₀ = 4`,
`ε = 3 ∈ refinementScaleWindow 4`): for any overlap `0 < g < 1`, bin `1` at scale `3` lies
inside `[0, 9]`, yet is not contained in any bin at scale `4`, so no `CoverMap` exists from `3`
to `4`. -/
theorem not_exists_coverMap_uniformGridCover1D_three_four {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    (S : Set ℝ) :
    IsEmpty (CoverMap (uniformGridCover1D S 3 g (by norm_num) hg0)
      (uniformGridCover1D S 4 g (by norm_num) hg0)) := by
  refine ⟨fun ξ ↦ ?_⟩
  let j : ℤ := ξ 1
  have hsub : uniformGridOpenBin 1 3 g ⊆ uniformGridOpenBin j 4 g := ξ.subset 1
  by_cases hj : j ≤ 0
  · let x : ℝ := 5 + 7 / 2 * g
    have hx_in : x ∈ uniformGridOpenBin 1 3 g := by
      rw [mem_uniformGridOpenBin_iff]
      norm_num [x]
      exact ⟨by linarith, by linarith⟩
    have hx_out := mem_uniformGridOpenBin_iff.mp (hsub hx_in)
    have hjR : (j : ℝ) ≤ 0 := by exact_mod_cast hj
    dsimp only [x] at hx_out
    linarith [hx_out.2, hjR]
  · have hj1 : 1 ≤ j := by omega
    let x : ℝ := 7 / 2 - 7 / 2 * g
    have hx_in : x ∈ uniformGridOpenBin 1 3 g := by
      rw [mem_uniformGridOpenBin_iff]
      norm_num [x]
      exact ⟨by linarith, by linarith⟩
    have hx_out := mem_uniformGridOpenBin_iff.mp (hsub hx_in)
    have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    dsimp only [x] at hx_out
    linarith [hx_out.1, hjR]

/-- Even after restricting bins to `[0, 9]`, bin `1` at scale `3` fails to embed in any scale-`4`
bin for `0 < g < 1`. -/
theorem not_subset_uniformGridOpenBin_four_Icc {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (j : ℤ) :
    ¬ (Set.Icc (0 : ℝ) 9 ∩ uniformGridOpenBin 1 3 g ⊆
      Set.Icc (0 : ℝ) 9 ∩ uniformGridOpenBin j 4 g) := by
  intro hsub
  by_cases hj : j ≤ 0
  · let x : ℝ := 5 + 7 / 2 * g
    have hx3 : x ∈ uniformGridOpenBin 1 3 g := by
      rw [mem_uniformGridOpenBin_iff]; norm_num [x]; exact ⟨by linarith, by linarith⟩
    have hx4 := (mem_uniformGridOpenBin_iff.mp
      (hsub ⟨uniformGridOpenBin_one_three_subset_Icc hg1 hx3, hx3⟩).2).2
    have hjR : (j : ℝ) ≤ 0 := by exact_mod_cast hj
    dsimp only [x] at hx4
    linarith
  · have hj1 : 1 ≤ j := by omega
    let x : ℝ := 7 / 2 - 7 / 2 * g
    have hx3 : x ∈ uniformGridOpenBin 1 3 g := by
      rw [mem_uniformGridOpenBin_iff]; norm_num [x]; exact ⟨by linarith, by linarith⟩
    have hx4 := (mem_uniformGridOpenBin_iff.mp
      (hsub ⟨uniformGridOpenBin_one_three_subset_Icc hg1 hx3, hx3⟩).2).1
    have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    dsimp only [x] at hx4
    linarith

/-- Sharp repair (a): exact integer subdivisions `m * ε = ε'` (`m ≥ 1`, e.g. `ε₀ / 2` into `ε₀`)
induce canonical maps of 1D uniform-grid covers via `k ↦ ⌊k / m⌋`. -/
noncomputable def uniformGridCoverMap_of_dvd {S : Set ℝ} {m : ℕ} (hm : 1 ≤ m) {ε ε' g : ℝ}
    (hε : 0 < ε) (hε' : 0 < ε') (hg : 0 < g) (hm_eq : (m : ℝ) * ε = ε') :
    CoverMap (uniformGridCover1D S ε g hε hg) (uniformGridCover1D S ε' g hε' hg) where
  toFun k := k / (m : ℤ)
  subset k x hx := by
    let kZ : ℤ := k
    simp only [mem_uniformGridOpenBin_iff] at hx ⊢
    have hm_posZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    have hm_neZ : (m : ℤ) ≠ 0 := ne_of_gt hm_posZ
    have hdiv : (m : ℤ) * (kZ / (m : ℤ)) + kZ % (m : ℤ) = kZ := Int.mul_ediv_add_emod kZ (m : ℤ)
    have hr0 : (0 : ℝ) ≤ ((kZ % (m : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.emod_nonneg kZ hm_neZ
    have hr1 : ((kZ % (m : ℤ) : ℤ) : ℝ) + 1 ≤ (m : ℝ) := by
      have : kZ % (m : ℤ) + 1 ≤ (m : ℤ) := Int.emod_lt_of_pos kZ hm_posZ
      exact_mod_cast this
    have hk_eq : (kZ : ℝ) = (m : ℝ) * ((kZ / (m : ℤ) : ℤ) : ℝ) + ((kZ % (m : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hdiv.symm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hge_diff : 0 ≤ ((m : ℝ) - 1) * (g * ε) :=
      mul_nonneg (sub_nonneg.mpr hm1) (mul_pos hg hε).le
    have hr0ε : 0 ≤ ((kZ % (m : ℤ) : ℤ) : ℝ) * ε := mul_nonneg hr0 hε.le
    have hr1ε : (((kZ % (m : ℤ) : ℤ) : ℝ) + 1) * ε ≤ (m : ℝ) * ε :=
      mul_le_mul_of_nonneg_right hr1 hε.le
    rw [← hm_eq]
    have hL : ((k / (m : ℤ) : ℤ) : ℝ) * ((m : ℝ) * ε) - g * ((m : ℝ) * ε) ≤
        (k : ℝ) * ε - g * ε := by
      rw [hk_eq, add_mul]
      have h1 : ((k / (m : ℤ) : ℤ) : ℝ) * ((m : ℝ) * ε) - g * ((m : ℝ) * ε) =
          (m : ℝ) * ((k / (m : ℤ) : ℤ) : ℝ) * ε - g * ε - ((m : ℝ) - 1) * (g * ε) := by ring
      linarith
    have hR : ((k : ℝ) + 1) * ε + g * ε ≤
        (((k / (m : ℤ) : ℤ) : ℝ) + 1) * ((m : ℝ) * ε) + g * ((m : ℝ) * ε) := by
      rw [hk_eq]
      have h1 : (((k / (m : ℤ) : ℤ) : ℝ) + 1) * ((m : ℝ) * ε) + g * ((m : ℝ) * ε) =
          (m : ℝ) * ((k / (m : ℤ) : ℤ) : ℝ) * ε + (m : ℝ) * ε + g * ε +
            ((m : ℝ) - 1) * (g * ε) := by ring
      have h2 : ((m : ℝ) * ((k / (m : ℤ) : ℤ) : ℝ) + (k % (m : ℤ) : ℝ) + 1) * ε + g * ε =
          (m : ℝ) * ((k / (m : ℤ) : ℤ) : ℝ) * ε + ((k % (m : ℤ) : ℝ) + 1) * ε + g * ε := by
        ring
      linarith
    exact ⟨lt_of_le_of_lt hL hx.1, lt_of_lt_of_le hx.2 hR⟩

private def twoScaleObj {X : Type u} {S : Set X} (U_half U₀ : CoverOn.{u, v} S) :
    Bool → CoverOn.{u, v} S
  | false => U_half
  | true => U₀

private def twoScaleMap {X : Type u} {S : Set X} (U_half U₀ : CoverOn.{u, v} S)
    (ξ : CoverMap U_half U₀) :
    ∀ {b₁ b₂ : Bool}, b₁ ≤ b₂ → CoverMap (twoScaleObj U_half U₀ b₁) (twoScaleObj U_half U₀ b₂)
  | false, false, _ => CoverMap.id U_half
  | false, true, _ => ξ
  | true, true, _ => CoverMap.id U₀
  | true, false, h => absurd h (by decide)

private theorem twoScaleMap_id {X : Type u} {S : Set X} (U_half U₀ : CoverOn.{u, v} S)
    (ξ : CoverMap U_half U₀) (b : Bool) :
    twoScaleMap U_half U₀ ξ (le_refl b) = CoverMap.id (twoScaleObj U_half U₀ b) := by
  cases b <;> rfl

private theorem twoScaleMap_comp {X : Type u} {S : Set X} (U_half U₀ : CoverOn.{u, v} S)
    (ξ : CoverMap U_half U₀) {b₁ b₂ b₃ : Bool} (h₁₂ : b₁ ≤ b₂) (h₂₃ : b₂ ≤ b₃) :
    (twoScaleMap U_half U₀ ξ h₂₃).comp (twoScaleMap U_half U₀ ξ h₁₂) =
      twoScaleMap U_half U₀ ξ (h₁₂.trans h₂₃) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;>
    first | exact CoverMap.comp_id _ | exact CoverMap.id_comp _ |
      exact absurd h₁₂ (by decide) | exact absurd h₂₃ (by decide)

/-- Sharp repair (b): any coarse cover `U₀`, factor-2 refined cover `U_half`, and `CoverMap`
`ξ : CoverMap U_half U₀` assemble into a genuine `CoverTower S (ε₀ / 2)`. -/
noncomputable def twoScaleRefinementTower {X : Type u} {S : Set X} (ε₀ : ℝ)
    (U_half U₀ : CoverOn.{u, v} S) (ξ : CoverMap U_half U₀) : CoverTower.{u, v} S (ε₀ / 2) where
  obj ε := by
    classical
    exact twoScaleObj U_half U₀ (decide (ε₀ ≤ ε.1))
  map {ε ε'} h := by
    classical
    exact twoScaleMap U_half U₀ ξ (by
      cases hb₁ : decide (ε₀ ≤ ε.1) <;> cases hb₂ : decide (ε₀ ≤ ε'.1)
      · decide
      · decide
      · simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hb₁ hb₂
        exact absurd (hb₁.trans h) hb₂
      · decide)
  map_id ε := by
    classical
    exact twoScaleMap_id U_half U₀ ξ _
  map_comp {ε₁ ε₂ ε₃} h₁ h₂ := by
    classical
    exact twoScaleMap_comp U_half U₀ ξ _ _

theorem twoScaleRefinementTower_obj_of_lt {X : Type u} {S : Set X} {ε₀ : ℝ}
    (U_half U₀ : CoverOn.{u, v} S) (ξ : CoverMap U_half U₀)
    {ε : {ε : ℝ // ε₀ / 2 ≤ ε}} (h : ε.1 < ε₀) :
    (twoScaleRefinementTower ε₀ U_half U₀ ξ).obj ε = U_half := by
  classical
  change twoScaleObj U_half U₀ (decide (ε₀ ≤ ε.1)) = U_half
  have hf : decide (ε₀ ≤ ε.1) = false := decide_eq_false (not_le_of_gt h)
  rw [hf]
  rfl

theorem twoScaleRefinementTower_obj_of_le {X : Type u} {S : Set X} {ε₀ : ℝ}
    (U_half U₀ : CoverOn.{u, v} S) (ξ : CoverMap U_half U₀)
    {ε : {ε : ℝ // ε₀ / 2 ≤ ε}} (h : ε₀ ≤ ε.1) :
    (twoScaleRefinementTower ε₀ U_half U₀ ξ).obj ε = U₀ := by
  classical
  change twoScaleObj U_half U₀ (decide (ε₀ ≤ ε.1)) = U₀
  have ht : decide (ε₀ ≤ ε.1) = true := decide_eq_true h
  rw [ht]
  rfl

theorem pullbackTower_twoScaleRefinementTower_obj_of_lt {X : Type u} {Z : Type w}
    [TopologicalSpace X] {f : X → Z} (ε₀ : ℝ)
    (U_half U₀ : CoverOn.{w, v} (Set.range f)) (ξ : CoverMap U_half U₀)
    {ε : {ε : ℝ // ε₀ / 2 ≤ ε}} (h : ε.1 < ε₀) :
    (pullbackTower f (twoScaleRefinementTower ε₀ U_half U₀ ξ)).obj ε =
      pullbackCoverOn f U_half := by
  rw [pullbackTower_obj, twoScaleRefinementTower_obj_of_lt U_half U₀ ξ h]

theorem pullbackTower_twoScaleRefinementTower_obj_of_le {X : Type u} {Z : Type w}
    [TopologicalSpace X] {f : X → Z} (ε₀ : ℝ)
    (U_half U₀ : CoverOn.{w, v} (Set.range f)) (ξ : CoverMap U_half U₀)
    {ε : {ε : ℝ // ε₀ / 2 ≤ ε}} (h : ε₀ ≤ ε.1) :
    (pullbackTower f (twoScaleRefinementTower ε₀ U_half U₀ ξ)).obj ε =
      pullbackCoverOn f U₀ := by
  rw [pullbackTower_obj, twoScaleRefinementTower_obj_of_le U_half U₀ ξ h]

end RefinementGridAndTwoScaleTower

/-! ### Non-degenerate Mapper violation witness on the unit circle `S¹` -/

section CircleViolationWitness

/-- The unit circle `S¹ = {(x, y) ∈ ℝ² | x² + y² = 1}`. -/
def circleSpace : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1}

theorem circleSpace_def : circleSpace = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} := by rfl

@[simp] theorem mem_circleSpace_iff {p : ℝ × ℝ} :
    p ∈ circleSpace ↔ p.1 ^ 2 + p.2 ^ 2 = 1 := by rfl

/-- North pole `(0, 1)` on `S¹`. -/
def circleNorth : ↥circleSpace := ⟨(0, 1), by simp⟩

/-- South pole `(0, -1)` on `S¹`. -/
def circleSouth : ↥circleSpace := ⟨(0, -1), by simp⟩

/-- First-coordinate height lens `f(x, y) = x` on `S¹`. -/
def circleLens : ↥circleSpace → ℝ := fun p ↦ p.1.1

theorem circleLens_def : circleLens = fun p : ↥circleSpace ↦ p.1.1 := by rfl

@[simp] theorem circleLens_apply (p : ↥circleSpace) : circleLens p = p.1.1 := by rfl

theorem continuous_circleLens : Continuous circleLens := by
  rw [circleLens_def]
  exact continuous_fst.comp continuous_subtype_val

/-- Overlapping two-bin open cover of `ℝ` by `(-∞, 1/2)` and `(-1/2, ∞)`. -/
noncomputable def circleCover : Bool → Set ℝ :=
  fun b ↦ cond b (Set.Ioi (-1 / 2 : ℝ)) (Set.Iio (1 / 2 : ℝ))

theorem circleCover_def :
    circleCover = fun b ↦ cond b (Set.Ioi (-1 / 2 : ℝ)) (Set.Iio (1 / 2 : ℝ)) := by rfl

@[simp] theorem circleCover_false : circleCover false = Set.Iio (1 / 2 : ℝ) := by rfl

@[simp] theorem circleCover_true : circleCover true = Set.Ioi (-1 / 2 : ℝ) := by rfl

theorem isOpenCover_circleCover : IsOpenCover circleCover := by
  rw [isOpenCover_iff]
  refine ⟨fun b ↦ by cases b <;> simp [isOpen_Iio, isOpen_Ioi], ?_⟩
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  rcases lt_or_ge x (1 / 2 : ℝ) with hx | hx
  · exact ⟨false, by simpa only [circleCover_false, Set.mem_Iio] using hx⟩
  · exact ⟨true, by simp only [circleCover_true, Set.mem_Ioi]; linarith⟩

/-- Left-semicircle path in `S¹` from `circleNorth` to `circleSouth` inside `x < 1 / 2`. -/
private theorem joinedIn_leftBin_north_south :
    JoinedIn (circleLens ⁻¹' circleCover false) circleNorth circleSouth := by
  let γ : Path circleNorth circleSouth :=
    { toFun := fun t ↦ ⟨(-Real.sin (Real.pi * (t : ℝ)), Real.cos (Real.pi * (t : ℝ))), by
        rw [mem_circleSpace_iff]; dsimp; linarith [Real.sin_sq_add_cos_sq (Real.pi * (t : ℝ))]⟩
      continuous_toFun := by fun_prop
      source' := by apply Subtype.ext; simp [circleNorth]
      target' := by apply Subtype.ext; simp [circleSouth] }
  refine ⟨γ, fun t ↦ ?_⟩
  simp only [Set.mem_preimage, circleLens_apply, circleCover_false, Set.mem_Iio]
  change -Real.sin (Real.pi * (t : ℝ)) < 1 / 2
  have hsin : 0 ≤ Real.sin (Real.pi * (t : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
      (mul_le_of_le_one_right Real.pi_pos.le t.2.2)
  linarith

/-- Right-semicircle path in `S¹` from `circleNorth` to `circleSouth` inside `x > -1 / 2`. -/
private theorem joinedIn_rightBin_north_south :
    JoinedIn (circleLens ⁻¹' circleCover true) circleNorth circleSouth := by
  let γ : Path circleNorth circleSouth :=
    { toFun := fun t ↦ ⟨(Real.sin (Real.pi * (t : ℝ)), Real.cos (Real.pi * (t : ℝ))), by
        rw [mem_circleSpace_iff]; dsimp; linarith [Real.sin_sq_add_cos_sq (Real.pi * (t : ℝ))]⟩
      continuous_toFun := by fun_prop
      source' := by apply Subtype.ext; simp [circleNorth]
      target' := by apply Subtype.ext; simp [circleSouth] }
  refine ⟨γ, fun t ↦ ?_⟩
  simp only [Set.mem_preimage, circleLens_apply, circleCover_true, Set.mem_Ioi]
  change -1 / 2 < Real.sin (Real.pi * (t : ℝ))
  have hsin : 0 ≤ Real.sin (Real.pi * (t : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
      (mul_le_of_le_one_right Real.pi_pos.le t.2.2)
  linarith

/-- Left pullback cluster `C_u` in `mapper circleLens circleCover`. -/
noncomputable def circleClusterLeft : PullbackIdx circleLens circleCover :=
  ⟨false, pathComponentMk ⟨circleNorth, by simp [circleNorth]⟩⟩

/-- Right pullback cluster `C_v` in `mapper circleLens circleCover`. -/
noncomputable def circleClusterRight : PullbackIdx circleLens circleCover :=
  ⟨true, pathComponentMk ⟨circleNorth, by simp [circleNorth]; norm_num⟩⟩

@[simp] theorem circleClusterLeft_fst : circleClusterLeft.1 = false := by rfl

@[simp] theorem circleClusterRight_fst : circleClusterRight.1 = true := by rfl

theorem circleClusterLeft_ne_circleClusterRight : circleClusterLeft ≠ circleClusterRight := by
  intro h
  exact Bool.false_ne_true (by simpa using congrArg Sigma.fst h)

theorem circleNorth_mem_inter_clusters :
    circleNorth ∈ pullbackCover circleLens circleCover circleClusterLeft ∩
      pullbackCover circleLens circleCover circleClusterRight := by
  refine ⟨?_, ?_⟩
  · rw [circleClusterLeft, pullbackCover_apply, pathComponentSet_eq_pathComponentIn]
    exact mem_pathComponentIn_self (by simp [circleNorth])
  · rw [circleClusterRight, pullbackCover_apply, pathComponentSet_eq_pathComponentIn]
    exact mem_pathComponentIn_self (by simp [circleNorth]; norm_num)

theorem circleSouth_mem_inter_clusters :
    circleSouth ∈ pullbackCover circleLens circleCover circleClusterLeft ∩
      pullbackCover circleLens circleCover circleClusterRight := by
  refine ⟨?_, ?_⟩
  · rw [circleClusterLeft, pullbackCover_apply, pathComponentSet_eq_pathComponentIn]
    exact joinedIn_leftBin_north_south
  · rw [circleClusterRight, pullbackCover_apply, pathComponentSet_eq_pathComponentIn]
    exact joinedIn_rightBin_north_south

/-- `{circleClusterLeft, circleClusterRight}` is a genuine edge of the Mapper graph on `S¹`. -/
theorem circleEdge_mem_mapperGraph :
    Finset.cons circleClusterLeft {circleClusterRight}
        (Finset.notMem_singleton.mpr circleClusterLeft_ne_circleClusterRight) ∈
      mapperGraph circleLens circleCover := by
  rw [mem_mapperGraph_iff]
  refine ⟨⟨Finset.cons_nonempty _, ⟨circleNorth, Set.mem_iInter₂.mpr fun idx hidx ↦ ?_⟩⟩, ?_⟩
  · rcases Finset.mem_cons.mp hidx with rfl | hidx
    · exact circleNorth_mem_inter_clusters.1
    · rw [Finset.mem_singleton.mp hidx]; exact circleNorth_mem_inter_clusters.2
  · rw [Finset.card_cons, Finset.card_singleton]

/-- The overlap `C_u ∩ C_v` on `S¹` splits into at least two distinct connected components
(containing the north and south poles, separated by `y > 0` vs `y < 0`). -/
theorem nontrivial_connectedComponents_circleOverlap :
    Nontrivial (ConnectedComponents
      ↥(pullbackCover circleLens circleCover circleClusterLeft ∩
        pullbackCover circleLens circleCover circleClusterRight)) := by
  let S := pullbackCover circleLens circleCover circleClusterLeft ∩
    pullbackCover circleLens circleCover circleClusterRight
  let pN : ↥S := ⟨circleNorth, circleNorth_mem_inter_clusters⟩
  let pS : ↥S := ⟨circleSouth, circleSouth_mem_inter_clusters⟩
  refine ⟨(pN : ConnectedComponents ↥S), (pS : ConnectedComponents ↥S), fun heq ↦ ?_⟩
  have hmem : pS ∈ connectedComponent pN :=
    connectedComponent_eq_iff_mem.mp (ConnectedComponents.coe_eq_coe.mp heq).symm
  let U : Set ↥S := {q : ↥S | 0 < q.1.1.2}
  have hy_ne : ∀ q : ↥S, q.1.1.2 ≠ 0 := fun q h0 ↦ by
    have hL := pullbackCover_subset_preimage circleLens circleCover circleClusterLeft q.2.1
    have hR := pullbackCover_subset_preimage circleLens circleCover circleClusterRight q.2.2
    simp only [Set.mem_preimage, circleLens_apply, circleClusterLeft_fst, circleCover_false,
      Set.mem_Iio, circleClusterRight_fst, circleCover_true, Set.mem_Ioi] at hL hR
    have hcirc : q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = 1 := q.1.2
    nlinarith
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (continuous_snd.comp (continuous_subtype_val.comp
      continuous_subtype_val))
  have hU_compl : Uᶜ = {q : ↥S | q.1.1.2 < 0} := by
    ext q
    simp only [Set.mem_compl_iff, U]
    change ¬ 0 < q.1.1.2 ↔ q.1.1.2 < 0
    rw [not_lt]
    exact ⟨fun hle ↦ lt_of_le_of_ne hle (hy_ne q), le_of_lt⟩
  have hU_clopen : IsClopen U := by
    refine ⟨isOpen_compl_iff.mp ?_, hU_open⟩
    rw [hU_compl]
    exact isOpen_lt (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
      continuous_const
  have hsub : connectedComponent pN ⊆ U :=
    hU_clopen.connectedComponent_subset (by simp [U, pN, circleNorth])
  have hpS_in_U : (0 : ℝ) < pS.1.1.2 := hsub hmem
  norm_num [pS, circleSouth] at hpS_in_U

/-- The circle Mapper overlap triggers the bad-Mapper contractibility violation (`β₀ > 1`). -/
theorem circleEdge_not_contractible :
    Finset.cons circleClusterLeft {circleClusterRight}
        (Finset.notMem_singleton.mpr circleClusterLeft_ne_circleClusterRight) ∈
      mapper circleLens circleCover ∧
    ¬ ContractibleSpace
      ↥(⋂ idx ∈ Finset.cons circleClusterLeft {circleClusterRight}
          (Finset.notMem_singleton.mpr circleClusterLeft_ne_circleClusterRight),
        pullbackCover circleLens circleCover idx) := by
  refine ⟨mapperGraph_le_mapper circleLens circleCover circleEdge_mem_mapperGraph, ?_⟩
  have heq : (⋂ idx ∈ Finset.cons circleClusterLeft {circleClusterRight}
      (Finset.notMem_singleton.mpr circleClusterLeft_ne_circleClusterRight),
      pullbackCover circleLens circleCover idx) =
      pullbackCover circleLens circleCover circleClusterLeft ∩
        pullbackCover circleLens circleCover circleClusterRight := by
    ext x
    simp [Finset.mem_cons]
  rw [heq]
  exact not_contractibleSpace_of_nontrivial_connectedComponents
    nontrivial_connectedComponents_circleOverlap

/-- The Reeb space of the circle Mapper overlap `C_u ∩ C_v` is not homotopy equivalent to the
single Mapper edge `mapperEdgeComplex`. -/
theorem circleEdge_reebSpace_not_homotopyEquiv :
    IsEmpty (ReebSpace (circleLens ∘ (Subtype.val :
      ↥(pullbackCover circleLens circleCover circleClusterLeft ∩
        pullbackCover circleLens circleCover circleClusterRight) → ↥circleSpace)) ≃ₕ
      mapperEdgeComplex.Realization) :=
  not_homotopyEquiv_edge_of_disconnected_intersection circleLens
    nontrivial_connectedComponents_circleOverlap

end CircleViolationWitness

/-! ### End-to-end multiscale persistent `β₀ > 1` violation witness on `S¹` -/

section CircleMultiscaleViolationWitness

/-- Overlap `C_u ∩ C_v ⊆ S¹` of the left and right circle Mapper clusters. -/
@[expose, reducible] noncomputable def circleOverlapSet : Set ↥circleSpace :=
  pullbackCover circleLens circleCover circleClusterLeft ∩
    pullbackCover circleLens circleCover circleClusterRight

theorem circleOverlapSet_def :
    circleOverlapSet =
      pullbackCover circleLens circleCover circleClusterLeft ∩
        pullbackCover circleLens circleCover circleClusterRight := by rfl

/-- Restricted height lens `f|_{C_u ∩ C_v} : C_u ∩ C_v → ℝ`. -/
@[expose, reducible] noncomputable def circleOverlapLens : ↥circleOverlapSet → ℝ :=
  circleLens ∘ Subtype.val

theorem circleOverlapLens_def :
    circleOverlapLens = circleLens ∘ (Subtype.val : ↥circleOverlapSet → ↥circleSpace) := by rfl

theorem circleOverlapLens_apply (q : ↥circleOverlapSet) :
    circleOverlapLens q = q.1.1.1 := by rfl

theorem continuous_circleOverlapLens : Continuous circleOverlapLens :=
  continuous_circleLens.comp continuous_subtype_val

/-- Coarse two-bin open cover `{(-∞, 1/2), (-1/2, ∞)}` on `Set.range circleOverlapLens`
(scale `1`). -/
@[expose, reducible] noncomputable def circleOverlapCoarseCover :
    CoverOn.{0, 0} (Set.range circleOverlapLens) where
  Idx := Bool
  sets b := cond b (Set.Ioi (-1 / 2 : ℝ)) (Set.Iio (1 / 2 : ℝ))
  cover x _ := by
    simp only [Set.mem_iUnion]
    rcases lt_or_ge x (1 / 2 : ℝ) with hx | hx
    · exact ⟨false, hx⟩
    · exact ⟨true, by simp only [Bool.cond_true, Set.mem_Ioi]; linarith⟩

theorem circleOverlapCoarseCover_sets (b : Bool) :
    circleOverlapCoarseCover.sets b = cond b (Set.Ioi (-1 / 2 : ℝ)) (Set.Iio (1 / 2 : ℝ)) := by rfl

/-- Refined three-bin open cover `{(-∞, 0), (-1/4, 1/4), (0, ∞)}` on `Set.range circleOverlapLens`
(scale `1 / 2`). -/
@[expose, reducible] noncomputable def circleOverlapFineCover :
    CoverOn.{0, 0} (Set.range circleOverlapLens) where
  Idx := Fin 3
  sets := ![Set.Iio (0 : ℝ), Set.Ioo (-1 / 4 : ℝ) (1 / 4 : ℝ), Set.Ioi (0 : ℝ)]
  cover x _ := by
    simp only [Set.mem_iUnion]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact ⟨0, by simp [hx]⟩
    · exact ⟨1, by simp; norm_num⟩
    · exact ⟨2, by simp [hx]⟩

theorem circleOverlapFineCover_sets_zero :
    circleOverlapFineCover.sets 0 = Set.Iio (0 : ℝ) := by rfl

theorem circleOverlapFineCover_sets_one :
    circleOverlapFineCover.sets 1 = Set.Ioo (-1 / 4 : ℝ) (1 / 4 : ℝ) := by rfl

theorem circleOverlapFineCover_sets_two :
    circleOverlapFineCover.sets 2 = Set.Ioi (0 : ℝ) := by rfl

/-- Canonical refinement map from `circleOverlapFineCover` (`0, 1 ↦ false`, `2 ↦ true`) to
`circleOverlapCoarseCover`. -/
noncomputable def circleOverlapCoverMap :
    CoverMap circleOverlapFineCover circleOverlapCoarseCover where
  toFun := ![false, false, true]
  subset a x hx := by
    fin_cases a <;> simp at hx ⊢ <;> linarith

@[simp] theorem circleOverlapCoverMap_zero : circleOverlapCoverMap 0 = false := by rfl

@[simp] theorem circleOverlapCoverMap_one : circleOverlapCoverMap 1 = false := by rfl

@[simp] theorem circleOverlapCoverMap_two : circleOverlapCoverMap 2 = true := by rfl

/-- Two-scale refinement tower `{U_{1/2}, U_1}` over `Set.range circleOverlapLens`. -/
noncomputable def circleOverlapTwoScaleTower :
    CoverTower.{0, 0} (Set.range circleOverlapLens) (1 / 2) :=
  twoScaleRefinementTower 1 circleOverlapFineCover circleOverlapCoarseCover circleOverlapCoverMap

theorem circleOverlapTwoScaleTower_def :
    circleOverlapTwoScaleTower =
      twoScaleRefinementTower 1 circleOverlapFineCover circleOverlapCoarseCover
        circleOverlapCoverMap := by rfl

/-- Fine scale `ε = 1 / 2` in `circleOverlapTwoScaleTower`. -/
noncomputable def ε_half : {ε : ℝ // 1 / 2 ≤ ε} := ⟨1 / 2, le_rfl⟩

/-- Coarse scale `ε = 1` in `circleOverlapTwoScaleTower`. -/
noncomputable def ε_one : {ε : ℝ // 1 / 2 ≤ ε} := ⟨1, by norm_num⟩

private theorem ε_half_def : ε_half = ⟨1 / 2, le_rfl⟩ := by rfl

private theorem ε_one_def : ε_one = ⟨1, by norm_num⟩ := by rfl

@[simp] theorem circleOverlapTwoScaleTower_obj_half :
    circleOverlapTwoScaleTower.obj ε_half = circleOverlapFineCover :=
  twoScaleRefinementTower_obj_of_lt circleOverlapFineCover circleOverlapCoarseCover
    circleOverlapCoverMap (by norm_num [ε_half_def])

@[simp] theorem circleOverlapTwoScaleTower_obj_one :
    circleOverlapTwoScaleTower.obj ε_one = circleOverlapCoarseCover :=
  twoScaleRefinementTower_obj_of_le circleOverlapFineCover circleOverlapCoarseCover
    circleOverlapCoverMap (by norm_num [ε_one_def])

private theorem isOpen_twoScaleCircleOverlap (b : Bool)
    (i : (twoScaleObj circleOverlapFineCover circleOverlapCoarseCover b).Idx) :
    IsOpen ((twoScaleObj circleOverlapFineCover circleOverlapCoarseCover b).sets i) := by
  cases b
  · dsimp only [twoScaleObj] at i ⊢
    fin_cases i
    · exact isOpen_Iio
    · exact isOpen_Ioo
    · exact isOpen_Ioi
  · dsimp only [twoScaleObj] at i ⊢
    cases i <;> simp [isOpen_Iio, isOpen_Ioi]

private theorem isOpen_circleOverlapTwoScaleTower (ε : {ε : ℝ // 1 / 2 ≤ ε})
    (i : (circleOverlapTwoScaleTower.obj ε).Idx) :
    IsOpen ((circleOverlapTwoScaleTower.obj ε).sets i) := by
  classical
  exact isOpen_twoScaleCircleOverlap (decide (1 ≤ ε.1)) i

private theorem scale_mem_Ioo_half {x : ℝ} (hx_gt : -1 / 2 < x) (hx_lt : x < 1 / 2)
    (t : unitInterval) : -1 / 2 < (t : ℝ) * x ∧ (t : ℝ) * x < 1 / 2 := by
  rcases le_or_gt 0 x with hx0 | hx0
  · refine ⟨?_, ?_⟩
    · have : 0 ≤ (t : ℝ) * x := mul_nonneg t.2.1 hx0
      linarith
    · have : (t : ℝ) * x ≤ x := mul_le_of_le_one_left hx0 t.2.2
      linarith
  · refine ⟨?_, ?_⟩
    · have : x ≤ (t : ℝ) * x := by
        simpa using mul_le_mul_of_nonpos_right t.2.2 hx0.le
      linarith
    · have : (t : ℝ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos t.2.1 hx0.le
      linarith

private theorem mem_circleOverlapSet_iff {p : ↥circleSpace} :
    p ∈ circleOverlapSet ↔ -1 / 2 < p.1.1 ∧ p.1.1 < 1 / 2 := by
  constructor
  · rintro ⟨hL, hR⟩
    have hL' := pullbackCover_subset_preimage circleLens circleCover circleClusterLeft hL
    have hR' := pullbackCover_subset_preimage circleLens circleCover circleClusterRight hR
    simp only [Set.mem_preimage, circleLens_apply, circleClusterLeft_fst, circleCover_false,
      Set.mem_Iio, circleClusterRight_fst, circleCover_true, Set.mem_Ioi] at hL' hR'
    exact ⟨hR', hL'⟩
  · rintro ⟨hx_gt, hx_lt⟩
    have hcirc : p.1.1 ^ 2 + p.1.2 ^ 2 = 1 := p.2
    have hx_sq : p.1.1 ^ 2 < 1 / 4 := by nlinarith
    have hy_ne : p.1.2 ≠ 0 := fun h0 ↦ by nlinarith
    rcases lt_or_gt_of_ne hy_ne with hy_neg | hy_pos
    · let γ : Path circleSouth p :=
        { toFun := fun t ↦
            ⟨((t : ℝ) * p.1.1, -Real.sqrt (1 - ((t : ℝ) * p.1.1) ^ 2)), by
              rw [mem_circleSpace_iff]; dsimp
              have ht := scale_mem_Ioo_half hx_gt hx_lt t
              have hsq : 0 ≤ 1 - ((t : ℝ) * p.1.1) ^ 2 := by nlinarith [ht.1, ht.2]
              rw [neg_sq, Real.sq_sqrt hsq]
              ring⟩
          continuous_toFun := by
            refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
            · exact continuous_subtype_val.mul continuous_const
            · exact Continuous.neg (Real.continuous_sqrt.comp (by fun_prop))
          source' := by
            apply Subtype.ext; ext <;> simp [circleSouth]
          target' := by
            apply Subtype.ext; ext
            · simp
            · simp only [Set.Icc.coe_one, one_mul]
              have h1 : 1 - p.1.1 ^ 2 = p.1.2 ^ 2 := by linarith
              rw [h1, Real.sqrt_sq_eq_abs, abs_of_nonpos hy_neg.le, neg_neg] }
      have hjoined : ∀ b : Bool, JoinedIn (circleLens ⁻¹' circleCover b) circleSouth p :=
        fun b ↦ ⟨γ, fun t ↦ by
          have ht := scale_mem_Ioo_half hx_gt hx_lt t
          simp only [Set.mem_preimage, circleLens_apply, γ]
          cases b
          · simp only [circleCover_false, Set.mem_Iio]; exact ht.2
          · simp only [circleCover_true, Set.mem_Ioi]; exact ht.1⟩
      refine ⟨?_, ?_⟩
      · rw [circleClusterLeft, pullbackCover_apply, pathComponentSet_eq_pathComponentIn]
        exact joinedIn_leftBin_north_south.trans (hjoined false)
      · rw [circleClusterRight, pullbackCover_apply, pathComponentSet_eq_pathComponentIn]
        exact joinedIn_rightBin_north_south.trans (hjoined true)
    · let γ : Path circleNorth p :=
        { toFun := fun t ↦
            ⟨((t : ℝ) * p.1.1, Real.sqrt (1 - ((t : ℝ) * p.1.1) ^ 2)), by
              rw [mem_circleSpace_iff]; dsimp
              have ht := scale_mem_Ioo_half hx_gt hx_lt t
              have hsq : 0 ≤ 1 - ((t : ℝ) * p.1.1) ^ 2 := by nlinarith [ht.1, ht.2]
              rw [Real.sq_sqrt hsq]
              ring⟩
          continuous_toFun := by
            refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
            · exact continuous_subtype_val.mul continuous_const
            · exact Real.continuous_sqrt.comp (by fun_prop)
          source' := by
            apply Subtype.ext; ext <;> simp [circleNorth]
          target' := by
            apply Subtype.ext; ext
            · simp
            · simp only [Set.Icc.coe_one, one_mul]
              have h1 : 1 - p.1.1 ^ 2 = p.1.2 ^ 2 := by linarith
              rw [h1, Real.sqrt_sq hy_pos.le] }
      have hjoined : ∀ b : Bool, JoinedIn (circleLens ⁻¹' circleCover b) circleNorth p :=
        fun b ↦ ⟨γ, fun t ↦ by
          have ht := scale_mem_Ioo_half hx_gt hx_lt t
          simp only [Set.mem_preimage, circleLens_apply, γ]
          cases b
          · simp only [circleCover_false, Set.mem_Iio]; exact ht.2
          · simp only [circleCover_true, Set.mem_Ioi]; exact ht.1⟩
      refine ⟨?_, ?_⟩
      · rw [circleClusterLeft, pullbackCover_apply, pathComponentSet_eq_pathComponentIn]
        exact hjoined false
      · rw [circleClusterRight, pullbackCover_apply, pathComponentSet_eq_pathComponentIn]
        exact hjoined true

private noncomputable def circleOverlapUpper : Set ↥circleOverlapSet :=
  {q : ↥circleOverlapSet | 0 < q.1.1.2}

private noncomputable def circleOverlapLower : Set ↥circleOverlapSet :=
  {q : ↥circleOverlapSet | q.1.1.2 < 0}

private theorem isOpen_circleOverlapUpper : IsOpen circleOverlapUpper :=
  isOpen_lt continuous_const
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))

private theorem isOpen_circleOverlapLower : IsOpen circleOverlapLower :=
  isOpen_lt
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const

private theorem disjoint_circleOverlapUpper_lower :
    Disjoint circleOverlapUpper circleOverlapLower :=
  Set.disjoint_left.mpr fun q h0 h1 ↦ by
    change 0 < q.1.1.2 at h0
    change q.1.1.2 < 0 at h1
    linarith

private theorem union_circleOverlapUpper_lower :
    circleOverlapUpper ∪ circleOverlapLower = Set.univ := by
  ext q
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  change 0 < q.1.1.2 ∨ q.1.1.2 < 0
  obtain ⟨hx_gt, hx_lt⟩ := mem_circleOverlapSet_iff.mp q.2
  have hcirc : q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = 1 := q.1.2
  have hy_ne : q.1.1.2 ≠ 0 := fun h0 ↦ by nlinarith
  exact (lt_or_gt_of_ne hy_ne).symm

private theorem isPathConnected_circleOverlapUpper : IsPathConnected circleOverlapUpper := by
  refine ⟨⟨circleNorth, circleNorth_mem_inter_clusters⟩, by simp [circleOverlapUpper, circleNorth],
    fun q hq ↦ ?_⟩
  have hx := mem_circleOverlapSet_iff.mp q.2
  let x : unitInterval → ℝ := fun t ↦ (t : ℝ) * q.1.1.1
  let y : unitInterval → ℝ := fun t ↦ Real.sqrt (1 - (x t) ^ 2)
  have hx_mem : ∀ t : unitInterval, -1 / 2 < x t ∧ x t < 1 / 2 :=
    fun t ↦ scale_mem_Ioo_half hx.1 hx.2 t
  have hy_pos : ∀ t : unitInterval, 0 < y t := fun t ↦ by
    have ht := hx_mem t
    exact Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
  let γ : Path ⟨circleNorth, circleNorth_mem_inter_clusters⟩ q :=
    { toFun := fun t ↦
        ⟨⟨(x t, y t), by
          rw [mem_circleSpace_iff]; dsimp [y]
          have ht := hx_mem t
          rw [Real.sq_sqrt (by nlinarith [ht.1, ht.2])]
          ring⟩, mem_circleOverlapSet_iff.mpr (hx_mem t)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
        · exact continuous_subtype_val.mul continuous_const
        · exact Real.continuous_sqrt.comp (by fun_prop)
      source' := by
        apply Subtype.ext; apply Subtype.ext; ext <;> simp [x, y, circleNorth]
      target' := by
        apply Subtype.ext; apply Subtype.ext; ext
        · simp [x]
        · simp only [Set.Icc.coe_one, one_mul, x, y]
          have h1 : 1 - q.1.1.1 ^ 2 = q.1.1.2 ^ 2 := by
            have := mem_circleSpace_iff.mp q.1.2; linarith
          rw [h1, Real.sqrt_sq (le_of_lt hq)] }
  exact ⟨γ, fun t ↦ hy_pos t⟩

private theorem isPathConnected_circleOverlapLower : IsPathConnected circleOverlapLower := by
  refine ⟨⟨circleSouth, circleSouth_mem_inter_clusters⟩, by simp [circleOverlapLower, circleSouth],
    fun q hq ↦ ?_⟩
  have hx := mem_circleOverlapSet_iff.mp q.2
  let x : unitInterval → ℝ := fun t ↦ (t : ℝ) * q.1.1.1
  let y : unitInterval → ℝ := fun t ↦ -Real.sqrt (1 - (x t) ^ 2)
  have hx_mem : ∀ t : unitInterval, -1 / 2 < x t ∧ x t < 1 / 2 :=
    fun t ↦ scale_mem_Ioo_half hx.1 hx.2 t
  have hy_neg : ∀ t : unitInterval, y t < 0 := fun t ↦ by
    have ht := hx_mem t
    have hpos : 0 < Real.sqrt (1 - (x t) ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
    dsimp [y]; linarith
  let γ : Path ⟨circleSouth, circleSouth_mem_inter_clusters⟩ q :=
    { toFun := fun t ↦
        ⟨⟨(x t, y t), by
          rw [mem_circleSpace_iff]; dsimp [y]
          have ht := hx_mem t
          rw [neg_sq, Real.sq_sqrt (by nlinarith [ht.1, ht.2])]
          ring⟩, mem_circleOverlapSet_iff.mpr (hx_mem t)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
        · exact continuous_subtype_val.mul continuous_const
        · exact Continuous.neg (Real.continuous_sqrt.comp (by fun_prop))
      source' := by
        apply Subtype.ext; apply Subtype.ext; ext <;> simp [x, y, circleSouth]
      target' := by
        apply Subtype.ext; apply Subtype.ext; ext
        · simp [x]
        · simp only [Set.Icc.coe_one, one_mul, x, y]
          have h1 : 1 - q.1.1.1 ^ 2 = q.1.1.2 ^ 2 := by
            have := mem_circleSpace_iff.mp q.1.2; linarith
          rw [h1, Real.sqrt_sq_eq_abs, abs_of_nonpos (le_of_lt hq), neg_neg] }
  exact ⟨γ, fun t ↦ hy_neg t⟩

local instance instLocallyPathConnectedSpaceCircleOverlapSet :
    LocallyPathConnectedSpace ↥circleOverlapSet := by
  refine LocallyPathConnectedSpace.mk fun q ↦ Filter.hasBasis_self.mpr fun U hU ↦ ?_
  have hq_mem : q ∈ circleOverlapUpper ∪ circleOverlapLower := by
    rw [union_circleOverlapUpper_lower]; trivial
  have hIoo_lpc : LocallyPathConnectedSpace ↥(Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
    isOpen_Ioo.locallyPathConnectedSpace
  rcases hq_mem with hq0 | hq1
  · let φ : ↥(Set.Ioo (-1 / 2 : ℝ) (1 / 2)) → ↥circleOverlapSet := fun t ↦
      ⟨⟨(t.1, Real.sqrt (1 - t.1 ^ 2)), by
        rw [mem_circleSpace_iff]; dsimp
        rw [Real.sq_sqrt (by nlinarith [t.2.1, t.2.2])]; ring⟩,
        mem_circleOverlapSet_iff.mpr t.2⟩
    have hφ_cont : Continuous φ := by
      refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
      · exact continuous_subtype_val
      · exact Real.continuous_sqrt.comp (by fun_prop)
    let t₀ : ↥(Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
      ⟨q.1.1.1, mem_circleOverlapSet_iff.mp q.2⟩
    have hφ_t₀ : φ t₀ = q := by
      apply Subtype.ext; apply Subtype.ext; ext
      · rfl
      · dsimp [φ, t₀]
        have h1 : 1 - q.1.1.1 ^ 2 = q.1.1.2 ^ 2 := by
          have := mem_circleSpace_iff.mp q.1.2; linarith
        rw [h1, Real.sqrt_sq (le_of_lt hq0)]
    have hpre : φ ⁻¹' (U ∩ circleOverlapUpper) ∈ nhds t₀ :=
      hφ_cont.continuousAt.preimage_mem_nhds
        (hφ_t₀.symm ▸ Filter.inter_mem hU (isOpen_circleOverlapUpper.mem_nhds hq0))
    obtain ⟨W, ⟨hW_open, hW_mem, hW_conn⟩, hW_sub⟩ :=
      (isOpen_isPathConnected_basis t₀).mem_iff.mp hpre
    refine ⟨φ '' W, ?_, hW_conn.image hφ_cont, ?_⟩
    · have hW_nhds_R : Subtype.val '' W ∈ nhds q.1.1.1 :=
        (isOpen_Ioo.isOpenMap_subtype_val W hW_open).mem_nhds ⟨t₀, hW_mem, rfl⟩
      refine Filter.mem_of_superset
        (Filter.inter_mem (isOpen_circleOverlapUpper.mem_nhds hq0)
          (continuous_circleOverlapLens.continuousAt.preimage_mem_nhds hW_nhds_R)) ?_
      rintro z ⟨hz0, ⟨t, htW, htx⟩⟩
      rw [circleOverlapLens_apply] at htx
      refine ⟨t, htW, ?_⟩
      apply Subtype.ext; apply Subtype.ext; ext
      · exact htx
      · dsimp [φ]
        have h1 : 1 - t.1 ^ 2 = z.1.1.2 ^ 2 := by
          have := mem_circleSpace_iff.mp z.1.2; rw [← htx] at this; linarith
        rw [h1, Real.sqrt_sq (le_of_lt hz0)]
    · rintro _ ⟨t, ht, rfl⟩
      exact (hW_sub ht).1
  · let φ : ↥(Set.Ioo (-1 / 2 : ℝ) (1 / 2)) → ↥circleOverlapSet := fun t ↦
      ⟨⟨(t.1, -Real.sqrt (1 - t.1 ^ 2)), by
        rw [mem_circleSpace_iff]; dsimp
        rw [neg_sq, Real.sq_sqrt (by nlinarith [t.2.1, t.2.2])]; ring⟩,
        mem_circleOverlapSet_iff.mpr t.2⟩
    have hφ_cont : Continuous φ := by
      refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
      · exact continuous_subtype_val
      · exact Continuous.neg (Real.continuous_sqrt.comp (by fun_prop))
    let t₀ : ↥(Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
      ⟨q.1.1.1, mem_circleOverlapSet_iff.mp q.2⟩
    have hφ_t₀ : φ t₀ = q := by
      apply Subtype.ext; apply Subtype.ext; ext
      · rfl
      · dsimp [φ, t₀]
        have h1 : 1 - q.1.1.1 ^ 2 = q.1.1.2 ^ 2 := by
          have := mem_circleSpace_iff.mp q.1.2; linarith
        rw [h1, Real.sqrt_sq_eq_abs, abs_of_nonpos (le_of_lt hq1), neg_neg]
    have hpre : φ ⁻¹' (U ∩ circleOverlapLower) ∈ nhds t₀ :=
      hφ_cont.continuousAt.preimage_mem_nhds
        (hφ_t₀.symm ▸ Filter.inter_mem hU (isOpen_circleOverlapLower.mem_nhds hq1))
    obtain ⟨W, ⟨hW_open, hW_mem, hW_conn⟩, hW_sub⟩ :=
      (isOpen_isPathConnected_basis t₀).mem_iff.mp hpre
    refine ⟨φ '' W, ?_, hW_conn.image hφ_cont, ?_⟩
    · have hW_nhds_R : Subtype.val '' W ∈ nhds q.1.1.1 :=
        (isOpen_Ioo.isOpenMap_subtype_val W hW_open).mem_nhds ⟨t₀, hW_mem, rfl⟩
      refine Filter.mem_of_superset
        (Filter.inter_mem (isOpen_circleOverlapLower.mem_nhds hq1)
          (continuous_circleOverlapLens.continuousAt.preimage_mem_nhds hW_nhds_R)) ?_
      rintro z ⟨hz1, ⟨t, htW, htx⟩⟩
      rw [circleOverlapLens_apply] at htx
      refine ⟨t, htW, ?_⟩
      apply Subtype.ext; apply Subtype.ext; ext
      · exact htx
      · dsimp [φ]
        have h1 : 1 - t.1 ^ 2 = z.1.1.2 ^ 2 := by
          have := mem_circleSpace_iff.mp z.1.2; rw [← htx] at this; linarith
        rw [h1, Real.sqrt_sq_eq_abs, abs_of_nonpos (le_of_lt hz1), neg_neg]
    · rintro _ ⟨t, ht, rfl⟩
      exact (hW_sub ht).1

/-- At every scale `ε ≥ 1 / 2` in `circleOverlapTwoScaleTower`, `β₀ = 2`. -/
theorem multiscaleMapperBetti_circleOverlapTwoScaleTower_eq_two (ε : {ε : ℝ // 1 / 2 ≤ ε}) :
    multiscaleMapperBetti circleOverlapLens circleOverlapTwoScaleTower 0 ε = 2 := by
  rw [multiscaleMapperBetti_eq_simplicialBetti_mapper, mapper_def, ← coverNerve_def]
  exact simplicialBetti_zero_eq_two_of_two_connected_components
    isOpen_circleOverlapUpper isOpen_circleOverlapLower
    disjoint_circleOverlapUpper_lower union_circleOverlapUpper_lower
    isPathConnected_circleOverlapUpper.isConnected
    isPathConnected_circleOverlapLower.isConnected
    (pullbackCover circleOverlapLens (circleOverlapTwoScaleTower.obj ε).sets)
    (isOpenCover_pullbackCover continuous_circleOverlapLens
      (isOpen_circleOverlapTwoScaleTower ε) (circleOverlapTwoScaleTower.obj ε).isCoverOf)
    (pullbackCover_nonempty circleOverlapLens (circleOverlapTwoScaleTower.obj ε).sets)
    (fun idx ↦ by
      rw [pullbackCover_apply]
      exact (isPathConnected_pathComponentSet _ _).isConnected)

/-- On the two-scale grid `{1 / 2, 1}`, the persistent `0`-th Betti mode of `C_u ∩ C_v` is `2`. -/
theorem circleOverlap_isPersistentMultiscaleBetti_two :
    IsPersistentMultiscaleBetti circleOverlapLens circleOverlapTwoScaleTower {ε_half, ε_one} 0 2 :=
  (persistentMultiscaleBetti_eq_of_const circleOverlapLens circleOverlapTwoScaleTower
    (Finset.insert_nonempty ε_half {ε_one})
    (fun ε _ ↦ multiscaleMapperBetti_circleOverlapTwoScaleTower_eq_two ε) 2).mpr rfl

/-- End-to-end Section 4.2 persistent `β₀ > 1` violation witness on the unit circle `S¹`:
persistent `β₀ = 2` across `{1 / 2, 1}` certifies via
`edge_violation_of_one_lt_persistentMultiscaleBetti` that `C_u ∩ C_v` is non-contractible and its
Reeb space is not homotopy equivalent to the single Mapper edge `mapperEdgeComplex`. -/
theorem circleOverlap_edge_violation :
    ¬ ContractibleSpace ↥circleOverlapSet ∧
      IsEmpty (ReebSpace circleOverlapLens ≃ₕ mapperEdgeComplex.Realization) :=
  edge_violation_of_one_lt_persistentMultiscaleBetti circleLens continuous_circleOverlapLens
    circleOverlapTwoScaleTower isOpen_circleOverlapTwoScaleTower (by norm_num : 1 < 2)
    circleOverlap_isPersistentMultiscaleBetti_two

end CircleMultiscaleViolationWitness

end Papers.arxiv_1903_02755
