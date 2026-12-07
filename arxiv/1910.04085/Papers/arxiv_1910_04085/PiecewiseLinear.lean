module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guillaume Staerman, Pavlo Mozharovskyi, and Stephan Clémençon, "The Area of the Convex Hull of
Sampled Curves: a Robust Functional Statistical Depth Measure", arXiv:1910.04085 (v1, 2019),
https://arxiv.org/abs/1910.04085v2. Original paper copyright (c) 2019 Guillaume Staerman, Pavlo
Mozharovskyi, and Stephan Clémençon, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/


public import Papers.arxiv_1910_04085.Properties

import Mathlib.Topology.ContinuousMap.Compact

/-!
# Piecewise-Linear Curve Reconstruction and Uniform Approximation on Compact Sets

This module develops the piecewise-linear hat-basis reconstruction operator
`piecewiseLinearInterp` on `Curve = C([0, 1], ℝ)` from Staerman, Mozharovskyi, and Clémençon
(`arXiv:1910.04085v2`, Section 3.2):

- `dist_piecewiseLinearInterp_le`: `1`-Lipschitz stability of `piecewiseLinearInterp g` in the
  supremum norm on `Curve`.
- `tendsto_piecewiseLinearInterp`: uniform convergence `piecewiseLinearInterp (g i) x → x` as the
  grid mesh tends to `0`.
- `exists_forall_mem_dist_piecewiseLinearInterp_lt` and
  `exists_mesh_lt_dist_piecewiseLinearInterp_lt`: uniform approximation over arbitrary compact sets
  `K : Set Curve`.
- `piecewiseLinearInterp_eq_self_of_volumeReal_hull_eq_zero`: exact reproduction of collinear
  curves (`volume.real (hullGraphBody 1 ![x]) = 0`) by piecewise-linear interpolation on any
  `TimeGrid`.

## Source correspondence

Source: `Robust_FSD_arxiv.tex` (`arXiv:1910.04085v2`).

- Section 3.2, Appendix A.4: piecewise-linear
  reconstruction stability, compact uniform approximation, and exact affine reproduction.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1910_04085

/-! ### Piecewise-Linear Interpolation Stability and Uniform Approximation -/

private lemma exists_grid_interval (g : TimeGrid) (t : Set.Icc (0 : ℝ) 1) :
    ∃ m : Fin g.steps, g.pts m.castSucc ≤ (t : ℝ) ∧ (t : ℝ) ≤ g.pts m.succ := by
  let S : Finset (Fin g.steps) :=
    Finset.univ.filter (fun m : Fin g.steps ↦ g.pts m.castSucc ≤ (t : ℝ))
  let m₀ : Fin g.steps := ⟨0, g.hsteps⟩
  have hm₀ : m₀ ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ m₀, ?_⟩
    have h0 : g.pts m₀.castSucc = 0 := g.left_eq
    rw [h0]
    exact t.2.1
  have hS : S.Nonempty := ⟨m₀, hm₀⟩
  let m : Fin g.steps := S.max' hS
  have hm_mem : m ∈ S := Finset.max'_mem S hS
  have hm_le : g.pts m.castSucc ≤ (t : ℝ) := (Finset.mem_filter.mp hm_mem).2
  refine ⟨m, hm_le, ?_⟩
  by_cases hlast : m.1 + 1 = g.steps
  · have hsucc : m.succ = ⟨g.steps, Nat.lt_succ_self g.steps⟩ := Fin.ext hlast
    rw [hsucc, g.right_eq]
    exact t.2.2
  · have hlt_steps : m.1 + 1 < g.steps := by
      have hm_lt : m.1 < g.steps := m.isLt
      omega
    let m' : Fin g.steps := ⟨m.1 + 1, hlt_steps⟩
    have hm'_not : m' ∉ S := by
      intro hmem
      have hle := Finset.le_max' S m' hmem
      change m'.1 ≤ m.1 at hle
      simp only [m'] at hle
      omega
    have hgt : (t : ℝ) < g.pts m'.castSucc := by
      by_contra hle
      push Not at hle
      exact hm'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ m', hle⟩)
    have hcast : m'.castSucc = m.succ := rfl
    rw [← hcast]
    exact hgt.le

private lemma hatBasis_eq_zero_of_lt {g : TimeGrid} {m : Fin g.steps} {t : ℝ}
    (ht : g.pts m.castSucc ≤ t) {k : Fin (g.steps + 1)} (hk : k.1 < m.1) :
    g.hatBasis k t = 0 := by
  have hm_lt : m.1 < g.steps := m.isLt
  have hk_ne_last : k.1 ≠ g.steps := by omega
  rw [TimeGrid.hatBasis_def, dite_eq_right hk_ne_last]
  split_ifs with hk0
  · have h1_le : (⟨1, Nat.succ_le_succ g.hsteps⟩ : Fin (g.steps + 1)) ≤ m.castSucc :=
      Fin.mk_le_mk.mpr (by omega)
    have hpts : g.pts ⟨1, Nat.succ_le_succ g.hsteps⟩ ≤ t :=
      (g.strictMono.monotone h1_le).trans ht
    have hden : 0 < g.pts ⟨1, Nat.succ_le_succ g.hsteps⟩ - g.pts 0 :=
      sub_pos.mpr (g.strictMono (Fin.mk_lt_mk.mpr zero_lt_one))
    have hdiv : (g.pts ⟨1, Nat.succ_le_succ g.hsteps⟩ - t) /
        (g.pts ⟨1, Nat.succ_le_succ g.hsteps⟩ - g.pts 0) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpts) hden.le
    exact max_eq_left hdiv
  · have hk1_le : (⟨k.1 + 1, by omega⟩ : Fin (g.steps + 1)) ≤ m.castSucc :=
      Fin.mk_le_mk.mpr (by omega)
    have hpts : g.pts ⟨k.1 + 1, by omega⟩ ≤ t :=
      (g.strictMono.monotone hk1_le).trans ht
    have hden : 0 < g.pts ⟨k.1 + 1, by omega⟩ - g.pts k :=
      sub_pos.mpr (g.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1)))
    have hdiv : (g.pts ⟨k.1 + 1, by omega⟩ - t) /
        (g.pts ⟨k.1 + 1, by omega⟩ - g.pts k) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpts) hden.le
    exact max_eq_left ((min_le_right _ _).trans hdiv)

private lemma hatBasis_eq_zero_of_gt {g : TimeGrid} {m : Fin g.steps} {t : ℝ}
    (ht : t ≤ g.pts m.succ) {k : Fin (g.steps + 1)} (hk : m.1 + 1 < k.1) :
    g.hatBasis k t = 0 := by
  have hk_lt : k.1 < g.steps + 1 := k.isLt
  have hk0 : k.1 ≠ 0 := by omega
  rw [TimeGrid.hatBasis_def, dite_eq_right hk0]
  split_ifs with hklast
  · have hm_le : m.succ ≤ ⟨g.steps - 1, Nat.lt_succ_of_le (Nat.sub_le g.steps 1)⟩ :=
      Fin.mk_le_mk.mpr (by omega)
    have hpts : t ≤ g.pts ⟨g.steps - 1, Nat.lt_succ_of_le (Nat.sub_le g.steps 1)⟩ :=
      ht.trans (g.strictMono.monotone hm_le)
    have hden : 0 < g.pts ⟨g.steps, Nat.lt_succ_self g.steps⟩ -
        g.pts ⟨g.steps - 1, Nat.lt_succ_of_le (Nat.sub_le g.steps 1)⟩ :=
      sub_pos.mpr (g.strictMono (Fin.mk_lt_mk.mpr (by omega)))
    have hdiv : (t - g.pts ⟨g.steps - 1, Nat.lt_succ_of_le (Nat.sub_le g.steps 1)⟩) /
        (g.pts ⟨g.steps, Nat.lt_succ_self g.steps⟩ -
          g.pts ⟨g.steps - 1, Nat.lt_succ_of_le (Nat.sub_le g.steps 1)⟩) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpts) hden.le
    exact max_eq_left hdiv
  · have hm_le : m.succ ≤ ⟨k.1 - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
    have hpts : t ≤ g.pts ⟨k.1 - 1, by omega⟩ := ht.trans (g.strictMono.monotone hm_le)
    have hden : 0 < g.pts k - g.pts ⟨k.1 - 1, by omega⟩ :=
      sub_pos.mpr (g.strictMono (Fin.mk_lt_mk.mpr (by omega)))
    have hdiv : (t - g.pts ⟨k.1 - 1, by omega⟩) /
        (g.pts k - g.pts ⟨k.1 - 1, by omega⟩) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpts) hden.le
    exact max_eq_left ((min_le_left _ _).trans hdiv)

private lemma hatBasis_castSucc {g : TimeGrid} (m : Fin g.steps) {t : ℝ}
    (ht1 : g.pts m.castSucc ≤ t) (ht2 : t ≤ g.pts m.succ) :
    g.hatBasis m.castSucc t = (g.pts m.succ - t) / (g.pts m.succ - g.pts m.castSucc) := by
  have hm_lt : m.1 < g.steps := m.isLt
  have hm_cast : (m.castSucc : Fin (g.steps + 1)).1 = m.1 := rfl
  have hm_succ : (m.succ : Fin (g.steps + 1)).1 = m.1 + 1 := rfl
  have hm_ne_last : (m.castSucc : Fin (g.steps + 1)).1 ≠ g.steps := by omega
  rw [TimeGrid.hatBasis_def, dite_eq_right hm_ne_last]
  have hden_pos : 0 < g.pts m.succ - g.pts m.castSucc :=
    sub_pos.mpr (g.strictMono Fin.castSucc_lt_succ)
  have hq_nonneg : 0 ≤ (g.pts m.succ - t) / (g.pts m.succ - g.pts m.castSucc) :=
    div_nonneg (sub_nonneg.mpr ht2) hden_pos.le
  have hq_le_one : (g.pts m.succ - t) / (g.pts m.succ - g.pts m.castSucc) ≤ 1 :=
    (div_le_one hden_pos).mpr (by linarith)
  split_ifs with hm0
  · have hsucc_eq : (⟨1, Nat.succ_le_succ g.hsteps⟩ : Fin (g.steps + 1)) = m.succ :=
      Fin.ext (by dsimp; omega)
    have hcast_eq : (0 : Fin (g.steps + 1)) = m.castSucc :=
      Fin.ext (by change 0 = (m.castSucc : Fin (g.steps + 1)).1; omega)
    rw [hsucc_eq, hcast_eq]
    exact max_eq_right hq_nonneg
  · have hsucc_eq : (⟨(m.castSucc : Fin (g.steps + 1)).1 + 1, by omega⟩ : Fin (g.steps + 1)) =
        m.succ := Fin.ext rfl
    have hprev_lt : (⟨(m.castSucc : Fin (g.steps + 1)).1 - 1, by omega⟩ : Fin (g.steps + 1)) <
        m.castSucc := Fin.mk_lt_mk.mpr (by omega)
    have hden_prev : 0 < g.pts m.castSucc -
        g.pts ⟨(m.castSucc : Fin (g.steps + 1)).1 - 1, by omega⟩ :=
      sub_pos.mpr (g.strictMono hprev_lt)
    have hge_one : 1 ≤ (t - g.pts ⟨(m.castSucc : Fin (g.steps + 1)).1 - 1, by omega⟩) /
        (g.pts m.castSucc - g.pts ⟨(m.castSucc : Fin (g.steps + 1)).1 - 1, by omega⟩) :=
      (one_le_div hden_prev).mpr (by linarith)
    rw [hsucc_eq, min_eq_right (hq_le_one.trans hge_one)]
    exact max_eq_right hq_nonneg

private lemma hatBasis_succ {g : TimeGrid} (m : Fin g.steps) {t : ℝ}
    (ht1 : g.pts m.castSucc ≤ t) (ht2 : t ≤ g.pts m.succ) :
    g.hatBasis m.succ t = (t - g.pts m.castSucc) / (g.pts m.succ - g.pts m.castSucc) := by
  have hm_lt : m.1 < g.steps := m.isLt
  have hm_cast : (m.castSucc : Fin (g.steps + 1)).1 = m.1 := rfl
  have hm_succ : (m.succ : Fin (g.steps + 1)).1 = m.1 + 1 := rfl
  have hm_ne_zero : (m.succ : Fin (g.steps + 1)).1 ≠ 0 := by omega
  rw [TimeGrid.hatBasis_def, dite_eq_right hm_ne_zero]
  have hden_pos : 0 < g.pts m.succ - g.pts m.castSucc :=
    sub_pos.mpr (g.strictMono Fin.castSucc_lt_succ)
  have hq_nonneg : 0 ≤ (t - g.pts m.castSucc) / (g.pts m.succ - g.pts m.castSucc) :=
    div_nonneg (sub_nonneg.mpr ht1) hden_pos.le
  have hq_le_one : (t - g.pts m.castSucc) / (g.pts m.succ - g.pts m.castSucc) ≤ 1 :=
    (div_le_one hden_pos).mpr (by linarith)
  split_ifs with hmlast
  · have hsucc_eq : (⟨g.steps, Nat.lt_succ_self g.steps⟩ : Fin (g.steps + 1)) = m.succ :=
      Fin.ext (by dsimp; omega)
    have hcast_eq : (⟨g.steps - 1, Nat.lt_succ_of_le (Nat.sub_le g.steps 1)⟩ :
        Fin (g.steps + 1)) = m.castSucc :=
      Fin.ext (by dsimp; omega)
    rw [hsucc_eq, hcast_eq]
    exact max_eq_right hq_nonneg
  · have hprev_eq : (⟨(m.succ : Fin (g.steps + 1)).1 - 1, by omega⟩ : Fin (g.steps + 1)) =
        m.castSucc := Fin.ext rfl
    have hsucc_lt : m.succ < ⟨(m.succ : Fin (g.steps + 1)).1 + 1, by omega⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    have hden_next : 0 < g.pts ⟨(m.succ : Fin (g.steps + 1)).1 + 1, by omega⟩ - g.pts m.succ :=
      sub_pos.mpr (g.strictMono hsucc_lt)
    have hge_one : 1 ≤ (g.pts ⟨(m.succ : Fin (g.steps + 1)).1 + 1, by omega⟩ - t) /
        (g.pts ⟨(m.succ : Fin (g.steps + 1)).1 + 1, by omega⟩ - g.pts m.succ) :=
      (one_le_div hden_next).mpr (by linarith)
    rw [hprev_eq, min_eq_left (hq_le_one.trans hge_one)]
    exact max_eq_right hq_nonneg

private lemma piecewiseLinearInterp_eq_on_interval (g : TimeGrid) (x : Curve)
    {t : Set.Icc (0 : ℝ) 1} {m : Fin g.steps}
    (ht1 : g.pts m.castSucc ≤ (t : ℝ)) (ht2 : (t : ℝ) ≤ g.pts m.succ) :
    piecewiseLinearInterp g x t =
      ((g.pts m.succ - (t : ℝ)) / (g.pts m.succ - g.pts m.castSucc)) *
          x ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩ +
        (((t : ℝ) - g.pts m.castSucc) / (g.pts m.succ - g.pts m.castSucc)) *
          x ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩ := by
  rw [piecewiseLinearInterp_apply]
  have hne : m.castSucc ≠ m.succ := by
    intro h
    have hv := congrArg Fin.val h
    change m.1 = m.1 + 1 at hv
    omega
  have hsum_split : ∑ k : Fin (g.steps + 1),
      x ⟨g.pts k, g.pts_mem_Icc k⟩ * g.hatBasis k (t : ℝ) =
      x ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩ * g.hatBasis m.castSucc (t : ℝ) +
        x ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩ * g.hatBasis m.succ (t : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m.castSucc),
      ← Finset.add_sum_erase (Finset.univ.erase m.castSucc) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m.succ⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase m.castSucc).erase m.succ,
        x ⟨g.pts k, g.pts_mem_Icc k⟩ * g.hatBasis k (t : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_succ : k ≠ m.succ := (Finset.mem_erase.mp hk).1
      have hk_cast : k ≠ m.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hlt_or_gt : k.1 < m.1 ∨ m.1 + 1 < k.1 := by
        have h1 : k.1 ≠ m.1 := fun h ↦ hk_cast (Fin.ext h)
        have h2 : k.1 ≠ m.1 + 1 := fun h ↦ hk_succ (Fin.ext h)
        omega
      rcases hlt_or_gt with hlt | hgt
      · rw [hatBasis_eq_zero_of_lt ht1 hlt, mul_zero]
      · rw [hatBasis_eq_zero_of_gt ht2 hgt, mul_zero]
    rw [hrest, add_zero]
  rw [hsum_split, hatBasis_castSucc m ht1 ht2, hatBasis_succ m ht1 ht2]
  ring

private lemma piecewiseLinearInterp_eq_convex_comb (g : TimeGrid) (x : Curve)
    (t : Set.Icc (0 : ℝ) 1) :
    ∃ (m : Fin g.steps) (w₀ w₁ : ℝ),
      g.pts m.castSucc ≤ (t : ℝ) ∧ (t : ℝ) ≤ g.pts m.succ ∧
      0 ≤ w₀ ∧ 0 ≤ w₁ ∧ w₀ + w₁ = 1 ∧
      piecewiseLinearInterp g x t =
        w₀ * x ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩ +
          w₁ * x ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩ := by
  obtain ⟨m, ht1, ht2⟩ := exists_grid_interval g t
  let den : ℝ := g.pts m.succ - g.pts m.castSucc
  have hden_pos : 0 < den := sub_pos.mpr (g.strictMono Fin.castSucc_lt_succ)
  let w₀ : ℝ := (g.pts m.succ - (t : ℝ)) / den
  let w₁ : ℝ := ((t : ℝ) - g.pts m.castSucc) / den
  have hw₀ : 0 ≤ w₀ := div_nonneg (sub_nonneg.mpr ht2) hden_pos.le
  have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr ht1) hden_pos.le
  have hw_sum : w₀ + w₁ = 1 := by
    dsimp [w₀, w₁, den]
    rw [← add_div, sub_add_sub_cancel, div_self hden_pos.ne']
  exact ⟨m, w₀, w₁, ht1, ht2, hw₀, hw₁, hw_sum, piecewiseLinearInterp_eq_on_interval g x ht1 ht2⟩

/-- Piecewise-linear interpolation `piecewiseLinearInterp g` is `1`-Lipschitz on `Curve`. -/
theorem dist_piecewiseLinearInterp_le (g : TimeGrid) (u v : Curve) :
    dist (piecewiseLinearInterp g u) (piecewiseLinearInterp g v) ≤ dist u v := by
  rw [ContinuousMap.dist_le dist_nonneg]
  intro t
  obtain ⟨m, ht1, ht2⟩ := exists_grid_interval g t
  let den : ℝ := g.pts m.succ - g.pts m.castSucc
  have hden_pos : 0 < den := sub_pos.mpr (g.strictMono Fin.castSucc_lt_succ)
  let w₀ : ℝ := (g.pts m.succ - (t : ℝ)) / den
  let w₁ : ℝ := ((t : ℝ) - g.pts m.castSucc) / den
  have hw₀ : 0 ≤ w₀ := div_nonneg (sub_nonneg.mpr ht2) hden_pos.le
  have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr ht1) hden_pos.le
  have hw_sum : w₀ + w₁ = 1 := by
    dsimp [w₀, w₁, den]
    rw [← add_div, sub_add_sub_cancel, div_self hden_pos.ne']
  have hu_eq := piecewiseLinearInterp_eq_on_interval g u ht1 ht2
  have hv_eq := piecewiseLinearInterp_eq_on_interval g v ht1 ht2
  rw [piecewiseLinearInterp_apply] at hu_eq hv_eq
  rw [Real.dist_eq, piecewiseLinearInterp_apply, piecewiseLinearInterp_apply, hu_eq, hv_eq]
  have h1 : |u ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩ -
      v ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩| ≤ dist u v := by
    rw [dist_eq_norm, ← ContinuousMap.sub_apply]
    exact ContinuousMap.norm_coe_le_norm (u - v) ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩
  have h2 : |u ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩ -
      v ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩| ≤ dist u v := by
    rw [dist_eq_norm, ← ContinuousMap.sub_apply]
    exact ContinuousMap.norm_coe_le_norm (u - v) ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩
  calc |(w₀ * u ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩ +
          w₁ * u ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩) -
        (w₀ * v ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩ +
          w₁ * v ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩)|
      = |w₀ * (u ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩ -
            v ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩) +
          w₁ * (u ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩ -
            v ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩)| := by ring_nf
    _ ≤ |w₀ * (u ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩ -
            v ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩)| +
          |w₁ * (u ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩ -
            v ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩)| := abs_add_le _ _
    _ = w₀ * |u ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩ -
            v ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩| +
          w₁ * |u ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩ -
            v ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw₀, abs_of_nonneg hw₁]
    _ ≤ w₀ * dist u v + w₁ * dist u v := by gcongr
    _ = (w₀ + w₁) * dist u v := by ring
    _ = dist u v := by rw [hw_sum, one_mul]

/-- For every curve `x : Curve`, `piecewiseLinearInterp (g i) x → x` in `Curve` whenever
`(g i).mesh → 0`. -/
theorem tendsto_piecewiseLinearInterp (x : Curve) {g : ℕ → TimeGrid}
    (hg : Tendsto (fun i : ℕ ↦ (g i).mesh) atTop (𝓝 0)) :
    Tendsto (fun i : ℕ ↦ piecewiseLinearInterp (g i) x) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuous x := CompactSpace.uniformContinuous_of_continuous x.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg δ hδ_pos
  refine ⟨N, fun i hi ↦ ?_⟩
  have hmesh : (g i).mesh < δ := by
    have h := hN i hi
    rw [Real.dist_eq, sub_zero, abs_of_pos (g i).mesh_pos] at h
    exact h
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [ContinuousMap.dist_le (half_pos hε).le]
  intro t
  obtain ⟨m, w₀, w₁, ht1, ht2, hw₀, hw₁, hw_sum, hx_eq⟩ :=
    piecewiseLinearInterp_eq_convex_comb (g i) x t
  have hdist1 : dist (⟨(g i).pts m.castSucc, (g i).pts_mem_Icc m.castSucc⟩ : Set.Icc (0 : ℝ) 1) t <
      δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht1), neg_sub]
    calc (t : ℝ) - (g i).pts m.castSucc
        ≤ (g i).pts m.succ - (g i).pts m.castSucc := by linarith
      _ ≤ (g i).mesh := (g i).sub_le_mesh m
      _ < δ := hmesh
  have hdist2 : dist (⟨(g i).pts m.succ, (g i).pts_mem_Icc m.succ⟩ : Set.Icc (0 : ℝ) 1) t <
      δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht2)]
    calc (g i).pts m.succ - (t : ℝ)
        ≤ (g i).pts m.succ - (g i).pts m.castSucc := by linarith
      _ ≤ (g i).mesh := (g i).sub_le_mesh m
      _ < δ := hmesh
  have h1 : |x ⟨(g i).pts m.castSucc, (g i).pts_mem_Icc m.castSucc⟩ - x t| < ε / 2 := by
    simpa [Real.dist_eq] using hδ hdist1
  have h2 : |x ⟨(g i).pts m.succ, (g i).pts_mem_Icc m.succ⟩ - x t| < ε / 2 := by
    simpa [Real.dist_eq] using hδ hdist2
  rw [Real.dist_eq, hx_eq]
  have hrew : (w₀ * x ⟨(g i).pts m.castSucc, (g i).pts_mem_Icc m.castSucc⟩ +
      w₁ * x ⟨(g i).pts m.succ, (g i).pts_mem_Icc m.succ⟩) - x t =
      w₀ * (x ⟨(g i).pts m.castSucc, (g i).pts_mem_Icc m.castSucc⟩ - x t) +
      w₁ * (x ⟨(g i).pts m.succ, (g i).pts_mem_Icc m.succ⟩ - x t) := by
    calc (w₀ * x ⟨(g i).pts m.castSucc, (g i).pts_mem_Icc m.castSucc⟩ +
          w₁ * x ⟨(g i).pts m.succ, (g i).pts_mem_Icc m.succ⟩) - x t
        = (w₀ * x ⟨(g i).pts m.castSucc, (g i).pts_mem_Icc m.castSucc⟩ +
            w₁ * x ⟨(g i).pts m.succ, (g i).pts_mem_Icc m.succ⟩) - (w₀ + w₁) * x t := by
          rw [hw_sum, one_mul]
      _ = w₀ * (x ⟨(g i).pts m.castSucc, (g i).pts_mem_Icc m.castSucc⟩ - x t) +
          w₁ * (x ⟨(g i).pts m.succ, (g i).pts_mem_Icc m.succ⟩ - x t) := by ring
  rw [hrew]
  calc |w₀ * (x ⟨(g i).pts m.castSucc, (g i).pts_mem_Icc m.castSucc⟩ - x t) +
          w₁ * (x ⟨(g i).pts m.succ, (g i).pts_mem_Icc m.succ⟩ - x t)|
      ≤ |w₀ * (x ⟨(g i).pts m.castSucc, (g i).pts_mem_Icc m.castSucc⟩ - x t)| +
          |w₁ * (x ⟨(g i).pts m.succ, (g i).pts_mem_Icc m.succ⟩ - x t)| := abs_add_le _ _
    _ = w₀ * |x ⟨(g i).pts m.castSucc, (g i).pts_mem_Icc m.castSucc⟩ - x t| +
          w₁ * |x ⟨(g i).pts m.succ, (g i).pts_mem_Icc m.succ⟩ - x t| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw₀, abs_of_nonneg hw₁]
    _ ≤ w₀ * (ε / 2) + w₁ * (ε / 2) := by gcongr
    _ = ε / 2 := by rw [← add_mul, hw_sum, one_mul]

/-- Uniform convergence of `piecewiseLinearInterp (g i)` on any compact set `K : Set Curve`
whenever `(g i).mesh → 0`. -/
theorem exists_forall_mem_dist_piecewiseLinearInterp_lt {K : Set Curve} (hK : IsCompact K)
    {g : ℕ → TimeGrid} (hg : Tendsto (fun i : ℕ ↦ (g i).mesh) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ u ∈ K, dist (piecewiseLinearInterp (g i) u) u < δ := by
  classical
  obtain ⟨T_set, hT_fin, hT_cov⟩ :=
    Metric.totallyBounded_iff.mp hK.totallyBounded (δ / 3) (by positivity)
  let T : Finset Curve := hT_fin.toFinset
  have hN_each : ∀ y ∈ T, ∃ N : ℕ, ∀ i ≥ N, dist (piecewiseLinearInterp (g i) y) y < δ / 3 :=
    fun y _ ↦ Metric.tendsto_atTop.mp (tendsto_piecewiseLinearInterp y hg) (δ / 3) (by positivity)
  choose N hN using hN_each
  let N₀ : ℕ := T.attach.sup fun y ↦ N y.1 y.2
  refine ⟨N₀, fun i hi u hu ↦ ?_⟩
  have hu_union := hT_cov hu
  simp only [Set.mem_iUnion, exists_prop] at hu_union
  obtain ⟨y, hyT_set, huy⟩ := hu_union
  have hyT : y ∈ T := hT_fin.mem_toFinset.mpr hyT_set
  have hi_y : N y hyT ≤ i := (Finset.le_sup (f := fun z : T ↦ N z.1 z.2)
    (Finset.mem_attach T ⟨y, hyT⟩)).trans hi
  calc dist (piecewiseLinearInterp (g i) u) u
      ≤ dist (piecewiseLinearInterp (g i) u) (piecewiseLinearInterp (g i) y) +
          dist (piecewiseLinearInterp (g i) y) y + dist y u := dist_triangle4 _ _ _ _
    _ ≤ dist u y + dist (piecewiseLinearInterp (g i) y) y + dist u y := by
        rw [dist_comm y u]
        gcongr
        exact dist_piecewiseLinearInterp_le (g i) u y
    _ < δ / 3 + δ / 3 + δ / 3 := by
        have huy' : dist u y < δ / 3 := huy
        exact add_lt_add (add_lt_add huy' (hN y hyT i hi_y)) huy'
    _ = δ := by ring


/-- Uniform convergence of `piecewiseLinearInterp g` on any compact set `K : Set Curve` in terms of
`g.mesh`. -/
theorem exists_mesh_lt_dist_piecewiseLinearInterp_lt {K : Set Curve} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, ∀ g : TimeGrid, g.mesh < ρ → ∀ u ∈ K, dist (piecewiseLinearInterp g u) u < δ := by
  classical
  obtain ⟨T_set, hT_fin, hT_cov⟩ :=
    Metric.totallyBounded_iff.mp hK.totallyBounded (δ / 3) (by positivity)
  let T : Finset Curve := hT_fin.toFinset
  have huc : ∀ y : Curve, ∃ ρ > 0, ∀ t₁ t₂ : Set.Icc (0 : ℝ) 1,
      dist t₁ t₂ < ρ → |y t₁ - y t₂| < δ / 3 := fun y ↦ by
    simpa only [Real.dist_eq] using Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous y.continuous) (δ / 3) (by positivity)
  choose ρ hρ_pos hρ using huc
  let ρ₀ : ℝ := if hT : T.Nonempty then T.inf' hT ρ else 1
  have hρ₀_pos : 0 < ρ₀ := by
    dsimp [ρ₀]
    split_ifs with hT
    · exact (Finset.lt_inf'_iff hT).mpr fun y _ ↦ hρ_pos y
    · exact zero_lt_one
  refine ⟨ρ₀, hρ₀_pos, fun g hg u hu ↦ ?_⟩
  have hu_cov := hT_cov hu
  simp only [Set.mem_iUnion, exists_prop] at hu_cov
  rcases hu_cov with ⟨y, hyT_set, huy⟩
  have hyT : y ∈ T := hT_fin.mem_toFinset.mpr hyT_set
  have hT_ne : T.Nonempty := ⟨y, hyT⟩
  have hρ_le : ρ₀ ≤ ρ y := by
    dsimp [ρ₀]
    rw [dite_eq_left hT_ne]
    exact Finset.inf'_le ρ hyT
  have hg_y : g.mesh < ρ y := hg.trans_le hρ_le
  have hgy : dist (piecewiseLinearInterp g y) y ≤ δ / 3 := by
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    obtain ⟨m, w₀, w₁, ht1, ht2, hw₀, hw₁, hw_sum, hy_eq⟩ :=
      piecewiseLinearInterp_eq_convex_comb g y t
    have hdist1 : dist (⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩ : Set.Icc (0 : ℝ) 1) t <
        ρ y := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht1), neg_sub]
      calc (t : ℝ) - g.pts m.castSucc
          ≤ g.pts m.succ - g.pts m.castSucc := by linarith
        _ ≤ g.mesh := g.sub_le_mesh m
        _ < ρ y := hg_y
    have hdist2 : dist (⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩ : Set.Icc (0 : ℝ) 1) t < ρ y := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht2)]
      calc g.pts m.succ - (t : ℝ)
          ≤ g.pts m.succ - g.pts m.castSucc := by linarith
        _ ≤ g.mesh := g.sub_le_mesh m
        _ < ρ y := hg_y
    have h1 := (hρ y _ t hdist1).le
    have h2 := (hρ y _ t hdist2).le
    rw [Real.dist_eq, hy_eq]
    calc |(w₀ * y ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩ +
            w₁ * y ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩) - y t|
        = |w₀ * (y ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩ - y t) +
            w₁ * (y ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩ - y t)| := by
          congr 1
          calc (w₀ * y ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩ +
                  w₁ * y ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩) - y t
              = (w₀ * y ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩ +
                  w₁ * y ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩) - (w₀ + w₁) * y t := by
                rw [hw_sum, one_mul]
            _ = w₀ * (y ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩ - y t) +
                  w₁ * (y ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩ - y t) := by ring
      _ ≤ w₀ * |y ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩ - y t| +
            w₁ * |y ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩ - y t| := by
          calc |w₀ * (y ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩ - y t) +
                  w₁ * (y ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩ - y t)|
              ≤ |w₀ * (y ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩ - y t)| +
                  |w₁ * (y ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩ - y t)| := abs_add_le _ _
            _ = w₀ * |y ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩ - y t| +
                  w₁ * |y ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩ - y t| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hw₀, abs_of_nonneg hw₁]
      _ ≤ w₀ * (δ / 3) + w₁ * (δ / 3) := by gcongr
      _ = δ / 3 := by rw [← add_mul, hw_sum, one_mul]
  calc dist (piecewiseLinearInterp g u) u
      ≤ dist (piecewiseLinearInterp g u) (piecewiseLinearInterp g y) +
          dist (piecewiseLinearInterp g y) y + dist y u := dist_triangle4 _ _ _ _
    _ ≤ dist u y + dist (piecewiseLinearInterp g y) y + dist u y := by
        rw [dist_comm y u]
        gcongr
        exact dist_piecewiseLinearInterp_le g u y
    _ < δ / 3 + δ / 3 + δ / 3 := by
        have huy' : dist u y < δ / 3 := huy
        linarith
    _ = δ := by ring

private lemma eq_affine_of_volumeReal_hull_eq_zero (x : Curve)
    (hvol : volume.real (hullGraphBody (le_refl 1) (fun _ : Fin 1 ↦ x) :
      Set (EuclideanSpace ℝ (Fin 2))) = 0)
    (t : Set.Icc (0 : ℝ) 1) :
    x t = (1 - (t : ℝ)) * x ⟨0, left_mem_Icc.mpr zero_le_one⟩ +
      (t : ℝ) * x ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
  let tZero : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let tOne : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  let p₀ : EuclideanSpace ℝ (Fin 2) := planePt 0 (x tZero)
  let p₁ : EuclideanSpace ℝ (Fin 2) := planePt 1 (x tOne)
  let p₂ : EuclideanSpace ℝ (Fin 2) := planePt (t : ℝ) (x t)
  have hmem : ∀ q ∈ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))),
      q ∈ hullGraphSet (fun _ : Fin 1 ↦ x) := by
    rw [hullGraphSet_def]
    rintro q (rfl | rfl | rfl)
    · exact Set.mem_iUnion.mpr ⟨0, planePt_mem_curveGraph x tZero⟩
    · exact Set.mem_iUnion.mpr ⟨0, planePt_mem_curveGraph x tOne⟩
    · exact Set.mem_iUnion.mpr ⟨0, planePt_mem_curveGraph x t⟩
  have hsub : convexHull ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (hullGraphBody (le_refl 1) (fun _ : Fin 1 ↦ x) : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_hullGraphBody]
    exact convexHull_min (fun q hq ↦ subset_convexHull ℝ _ (hmem q hq)) (convex_convexHull _ _)
  have hvol_tri : volume.real (convexHull ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2)))) ≤ 0 :=
    (measureReal_mono hsub
      (hullGraphBody (le_refl 1) (fun _ : Fin 1 ↦ x)).isCompact.measure_ne_top).trans_eq hvol
  rw [EuclideanSpace.volumeReal_convexHull_triple] at hvol_tri
  have habs : |(p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₂ 0 - p₀ 0) * (p₁ 1 - p₀ 1)| = 0 :=
    le_antisymm (by linarith) (abs_nonneg _)
  have hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₂ 0 - p₀ 0) * (p₁ 1 - p₀ 1) = 0 :=
    abs_eq_zero.mp habs
  simp only [p₀, p₁, p₂, planePt_zero, planePt_one, sub_zero, one_mul] at hdet
  change x t - x tZero - (t : ℝ) * (x tOne - x tZero) = 0 at hdet
  linarith

/-- Piecewise-linear interpolation reproduces any curve whose single-curve hull has zero area. -/
theorem piecewiseLinearInterp_eq_self_of_volumeReal_hull_eq_zero (x : Curve)
    (hvol : volume.real (hullGraphBody (le_refl 1) (fun _ : Fin 1 ↦ x) :
      Set (EuclideanSpace ℝ (Fin 2))) = 0)
    (g : TimeGrid) :
    piecewiseLinearInterp g x = x := by
  ext t
  obtain ⟨m, ht1, ht2⟩ := exists_grid_interval g t
  rw [piecewiseLinearInterp_eq_on_interval g x ht1 ht2]
  have h1 := eq_affine_of_volumeReal_hull_eq_zero x hvol
    ⟨g.pts m.castSucc, g.pts_mem_Icc m.castSucc⟩
  have h2 := eq_affine_of_volumeReal_hull_eq_zero x hvol
    ⟨g.pts m.succ, g.pts_mem_Icc m.succ⟩
  have ht := eq_affine_of_volumeReal_hull_eq_zero x hvol t
  have hden : g.pts m.succ - g.pts m.castSucc ≠ 0 :=
    (sub_pos.mpr (g.strictMono Fin.castSucc_lt_succ)).ne'
  rw [h1, h2, ht]
  field_simp [hden]
  ring

/-- Uniform sampling grid on `[0, 1]` with `m + 1` equal subintervals (`1 ≤ m`), witnessing
non-vacuity of `TimeGrid` with `2 ≤ steps`. -/
noncomputable def uniformTimeGrid (m : ℕ) (hm : 1 ≤ m) : TimeGrid where
  steps := m + 1
  hsteps := Nat.le_add_left 1 m
  pts k := (k : ℝ) / ((m + 1 : ℕ) : ℝ)
  strictMono := fun _ _ hab ↦
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by positivity)
  left_eq := by simp
  right_eq := div_self (by positivity)

/-- Mesh size of `uniformTimeGrid m hm` equals `(m + 1)⁻¹`. -/
theorem uniformTimeGrid_mesh (m : ℕ) (hm : 1 ≤ m) :
    (uniformTimeGrid m hm).mesh = ((m + 1 : ℕ) : ℝ)⁻¹ := by
  have hsub : ∀ k : Fin (uniformTimeGrid m hm).steps,
      (uniformTimeGrid m hm).pts k.succ - (uniformTimeGrid m hm).pts k.castSucc =
        ((m + 1 : ℕ) : ℝ)⁻¹ := by
    intro k
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    change ((k.succ : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) -
        ((k.castSucc : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ)⁻¹
    rw [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    field_simp [hne]
    ring
  rw [TimeGrid.mesh_def]
  let k₀ : Fin (uniformTimeGrid m hm).steps := ⟨0, (uniformTimeGrid m hm).hsteps⟩
  exact le_antisymm
    (Finset.sup'_le _ _ fun k _ ↦ (hsub k).le)
    ((hsub k₀).symm.le.trans (Finset.le_sup'
      (fun k : Fin (uniformTimeGrid m hm).steps ↦
        (uniformTimeGrid m hm).pts k.succ - (uniformTimeGrid m hm).pts k.castSucc)
      (Finset.mem_univ k₀)))

/-- The uniform sampling grid sequence `m ↦ uniformTimeGrid (m + 1) (Nat.succ_pos m)` has mesh
converging to `0`. -/
theorem tendsto_uniformTimeGrid_mesh :
    Tendsto (fun m : ℕ ↦ (uniformTimeGrid (m + 1) (Nat.succ_pos m)).mesh) atTop (𝓝 0) := by
  have hfun : (fun m : ℕ ↦ (uniformTimeGrid (m + 1) (Nat.succ_pos m)).mesh) =
      fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ)⁻¹ := by
    ext m
    rw [uniformTimeGrid_mesh]
  rw [hfun]
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))

end Papers.arxiv_1910_04085

end
