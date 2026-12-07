module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Shmerkin, Han Yu, "On sets containing
   a unit distance in every direction", arXiv:1912.01523, https://arxiv.org/abs/1912.01523v3.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1912_01523.AssouadBound
public import PaperLib.Analysis.HarmonicAnalysis.PlanarKakeyaMaximal

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Planar Good-Direction Setup and Córdoba Maximal Bound

This module formalizes the direction discretization and the Case (i) ("many good directions")
occupied-box lower bound for planar dipole Kakeya sets $A \in \mathcal{DK}_2$ from Pablo Shmerkin
and Han Yu, *On sets containing a unit distance in every direction* (`arXiv:1912.01523`, Discrete
Analysis 2021:5, DOI `10.19086/da.22058`), Sections 3 and 3.1, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1912_01523.exists_symmetric_maximal_separated_sphere`: antipodally symmetric
  maximal $\delta$-separated direction sets $E_\delta \subseteq S^1$ with
  $\# E_\delta \ge 1 / (2\delta)$.
- `Papers.arxiv_1912_01523.boxDirections`, `Papers.arxiv_1912_01523.goodDirections`,
  `Papers.arxiv_1912_01523.badDirections`: $\delta$-box direction sets $\mathrm{dir}(C)$,
  $\gamma$-good directions $\mathrm{good}(\gamma)$, and $\gamma$-bad directions
  $\mathrm{bad}(\gamma)$.
- `Papers.arxiv_1912_01523.card_occupiedGridBoxes_ge_of_good`: Case (i) lower bound
  $\# \mathcal{C}_\delta \gtrsim \delta^{-2\gamma} / \log(2 / \delta)$ via rescaling and
  Córdoba's planar $L^2$ Kakeya maximal inequality.

## Source correspondence

- Section 3 (, `E_\delta`, `\mathrm{good}(\gamma)`, `\mathrm{bad}(\gamma)`):
  `exists_symmetric_maximal_separated_sphere`, `boxDirections`, `goodDirections`, `badDirections`.
- Section 3.1: `card_occupiedGridBoxes_ge_of_good`.

## Formalization Notes

None.
-/

public section

open Bornology Function MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_1912_01523

/-! ### 1. Antipodally Symmetric Maximal $\delta$-Separated Sphere Nets -/

section SymmetricSphereNet

private lemma circlePoint_add_pi (θ : ℝ) : circlePoint (θ + Real.pi) = -circlePoint θ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

private lemma circlePoint_two_pi : circlePoint (2 * Real.pi) = circlePoint 0 := by
  ext i
  fin_cases i <;> simp

private lemma circlePoint_eq_unitVec2 (θ : ℝ) : circlePoint θ = MeasureTheory.unitVec2 θ := by
  ext i
  fin_cases i <;> simp

private lemma dist_circlePoint_grid_gt {δ : ℝ} (hδ₀ : 0 < δ) {N : ℕ} (hN_pos : 0 < N)
    (hN_lt : (N : ℝ) < 2 / δ) {m₁ m₂ : ℕ} (hm₁ : m₁ < 2 * N) (hm₂ : m₂ < 2 * N)
    (hne : m₁ ≠ m₂) :
    δ < dist (circlePoint ((m₁ : ℝ) * Real.pi / (N : ℝ)))
      (circlePoint ((m₂ : ℝ) * Real.pi / (N : ℝ))) := by
  have hN_real : (0 : ℝ) < N := by exact_mod_cast hN_pos
  have hδ_lt : δ < 2 / (N : ℝ) := by
    rw [lt_div_iff₀ hN_real, mul_comm]
    exact (lt_div_iff₀ hδ₀).mp hN_lt
  let k : ℕ := if m₁ ≤ m₂ then m₂ - m₁ else m₁ - m₂
  have hk_pos : 1 ≤ k := by dsimp [k]; split_ifs <;> omega
  have hk_lt : k < 2 * N := by dsimp [k]; split_ifs <;> omega
  let k' : ℕ := min k (2 * N - k)
  have hk'_pos : 1 ≤ k' := le_min hk_pos (by omega)
  have hk'_le : k' ≤ N := by
    dsimp [k']
    rcases le_total k N with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by omega)
  have habs_diff : |((m₁ : ℝ) * Real.pi / (N : ℝ) - (m₂ : ℝ) * Real.pi / (N : ℝ)) / 2| =
      (k : ℝ) * Real.pi / (2 * (N : ℝ)) := by
    have hm_abs : |(m₁ : ℝ) - (m₂ : ℝ)| = (k : ℝ) := by
      dsimp [k]
      split_ifs with hle
      · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hle)), neg_sub, Nat.cast_sub hle]
      · push Not at hle
        rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle.le)), Nat.cast_sub hle.le]
    calc |((m₁ : ℝ) * Real.pi / (N : ℝ) - (m₂ : ℝ) * Real.pi / (N : ℝ)) / 2|
        = |(m₁ : ℝ) - (m₂ : ℝ)| * (Real.pi / (2 * (N : ℝ))) := by
            have hpos : 0 < Real.pi / (2 * (N : ℝ)) := div_pos Real.pi_pos (by positivity)
            rw [show ((m₁ : ℝ) * Real.pi / (N : ℝ) - (m₂ : ℝ) * Real.pi / (N : ℝ)) / 2 =
              ((m₁ : ℝ) - (m₂ : ℝ)) * (Real.pi / (2 * (N : ℝ))) by ring,
              abs_mul, abs_of_pos hpos]
      _ = (k : ℝ) * Real.pi / (2 * (N : ℝ)) := by rw [hm_abs]; ring
  have hsin_eq : |Real.sin (((m₁ : ℝ) * Real.pi / (N : ℝ) -
      (m₂ : ℝ) * Real.pi / (N : ℝ)) / 2)| =
      Real.sin ((k' : ℝ) * Real.pi / (2 * (N : ℝ))) := by
    have h1 : |Real.sin (((m₁ : ℝ) * Real.pi / (N : ℝ) -
        (m₂ : ℝ) * Real.pi / (N : ℝ)) / 2)| =
        |Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ)))| := by
      rw [← habs_diff]
      rcases le_total 0 (((m₁ : ℝ) * Real.pi / (N : ℝ) -
          (m₂ : ℝ) * Real.pi / (N : ℝ)) / 2) with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, Real.sin_neg, abs_neg]
    have hα0 : 0 ≤ (k' : ℝ) * Real.pi / (2 * (N : ℝ)) := by positivity
    have hα_pi2 : (k' : ℝ) * Real.pi / (2 * (N : ℝ)) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      have hk'N : (k' : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk'_le
      nlinarith [Real.pi_pos]
    have hsin_nonneg : 0 ≤ Real.sin ((k' : ℝ) * Real.pi / (2 * (N : ℝ))) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hα0 (hα_pi2.trans (by linarith [Real.pi_pos]))
    rw [h1]
    rcases le_total k (2 * N - k) with hmin | hmin
    · have hk' : k' = k := min_eq_left hmin
      rw [← hk', abs_of_nonneg hsin_nonneg]
    · have hk' : k' = 2 * N - k := min_eq_right hmin
      have hsub : (k : ℝ) * Real.pi / (2 * (N : ℝ)) =
          Real.pi - (k' : ℝ) * Real.pi / (2 * (N : ℝ)) := by
        rw [hk', Nat.cast_sub hk_lt.le, Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hN_real.ne']
        ring
      rw [hsub, Real.sin_pi_sub, abs_of_nonneg hsin_nonneg]
  rw [dist_circlePoint_eq, hsin_eq]
  have hα0 : 0 ≤ (k' : ℝ) * Real.pi / (2 * (N : ℝ)) := by positivity
  have hα_pi2 : (k' : ℝ) * Real.pi / (2 * (N : ℝ)) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    have hk'N : (k' : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk'_le
    nlinarith [Real.pi_pos]
  have hjord := Real.mul_le_sin hα0 hα_pi2
  have h2k : 2 / (N : ℝ) ≤ 2 * (2 / Real.pi * ((k' : ℝ) * Real.pi / (2 * (N : ℝ)))) := by
    have hk'1 : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'_pos
    have hsimp : 2 * (2 / Real.pi * ((k' : ℝ) * Real.pi / (2 * (N : ℝ)))) =
        2 * (k' : ℝ) / (N : ℝ) := by
      field_simp [Real.pi_pos.ne', hN_real.ne']
    rw [hsimp]
    exact div_le_div_of_nonneg_right (by linarith) hN_real.le
  linarith

/-- For $0 < \delta \le 1 / 100$, there exists a finite antipodally symmetric maximal
$\delta$-separated subset $E_\delta \subseteq S^1$ of cardinality at least $1 / (2\delta)$. -/
theorem exists_symmetric_maximal_separated_sphere {δ : ℝ} (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 100) :
    ∃ E : Finset (EuclideanSpace ℝ (Fin 2)),
      (E : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        (∀ e ∈ E, -e ∈ E) ∧
        Metric.IsSeparated (Real.toNNReal δ) (E : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ((E : Set (EuclideanSpace ℝ (Fin 2))).Pairwise fun u v ↦ δ ≤ dist u v) ∧
        (∀ s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ e ∈ E, dist s e ≤ δ) ∧
        1 / (2 * δ) ≤ (E.card : ℝ) := by
  classical
  have h200 : (200 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ₀]; linarith
  have hfl_ge : 200 ≤ ⌊2 / δ⌋₊ := Nat.le_floor (by exact_mod_cast h200)
  let N : ℕ := ⌊2 / δ⌋₊ - 1
  have hN_ge : 199 ≤ N := by dsimp [N]; omega
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < N := by exact_mod_cast hN_pos
  have hN_lt : (N : ℝ) < 2 / δ := by
    have hfl_le : (⌊2 / δ⌋₊ : ℝ) ≤ 2 / δ := Nat.floor_le (by positivity)
    have hsub : (N : ℝ) = (⌊2 / δ⌋₊ : ℝ) - 1 := by
      dsimp [N]; rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hN_gt : 198 / 100 / δ < (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one (2 / δ)
    have hsub : (⌊2 / δ⌋₊ : ℝ) = (N : ℝ) + 1 := by
      dsimp [N]; rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    have h2 : (2 : ℝ) ≤ (2 / 100) / δ := by rw [le_div_iff₀ hδ₀]; linarith
    have hsplit : 2 / δ - (2 / 100) / δ = 198 / 100 / δ := by ring
    linarith
  let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun m ↦ circlePoint ((m : ℝ) * Real.pi / (N : ℝ))
  let E : Finset (EuclideanSpace ℝ (Fin 2)) := (Finset.range (2 * N)).image g
  have hpair_strict : ∀ u ∈ E, ∀ v ∈ E, u ≠ v → δ < dist u v := by
    intro u hu v hv hne
    obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp hv
    exact dist_circlePoint_grid_gt hδ₀ hN_pos hN_lt (Finset.mem_range.mp hm₁)
      (Finset.mem_range.mp hm₂) (fun hm ↦ hne (congrArg g hm))
  refine ⟨E, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp he
    exact circlePoint_mem_sphere _
  · intro e he
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp he
    have hm_lt : m < 2 * N := Finset.mem_range.mp hm
    rcases lt_or_ge m N with hmN | hmN
    · refine Finset.mem_image.mpr ⟨m + N, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp [g]
      rw [Nat.cast_add, show ((m : ℝ) + (N : ℝ)) * Real.pi / (N : ℝ) =
        (m : ℝ) * Real.pi / (N : ℝ) + Real.pi by field_simp [hN_real.ne'], circlePoint_add_pi]
    · refine Finset.mem_image.mpr ⟨m - N, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp [g]
      have hcast : ((m : ℝ)) * Real.pi / (N : ℝ) =
          ((m - N : ℕ) : ℝ) * Real.pi / (N : ℝ) + Real.pi := by
        rw [Nat.cast_sub hmN]
        field_simp [hN_real.ne']
        ring
      have hneg := circlePoint_add_pi (((m - N : ℕ) : ℝ) * Real.pi / (N : ℝ))
      rw [← hcast] at hneg
      rw [hneg, neg_neg]
  · intro u hu v hv hne
    have hlt := hpair_strict u hu v hv hne
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal δ hδ₀.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hne)).mpr hlt
  · intro u hu v hv hne
    exact (hpair_strict u hu v hv hne).le
  · intro s hs
    rw [← unitCircleArc_zero_two_pi, mem_unitCircleArc_iff] at hs
    obtain ⟨θ, ⟨hθ₀, hθ_2pi⟩, rfl⟩ := hs
    rw [zero_add] at hθ_2pi
    let h : ℝ := Real.pi / (N : ℝ)
    have hh_pos : 0 < h := by positivity
    have hh_half : h / 2 ≤ δ := by
      have hpi := Real.pi_lt_d2
      have hdiv : Real.pi / (2 * (N : ℝ)) < (315 / 100) / (2 * (198 / 100 / δ)) := by
        have h1 : 2 * (198 / 100 / δ) ≤ 2 * (N : ℝ) := by linarith
        exact div_lt_div₀ (by linarith) h1 (by positivity) (by positivity)
      have heq : (315 / 100 : ℝ) / (2 * (198 / 100 / δ)) = (315 / 396) * δ := by
        field_simp [hδ₀.ne']; ring
      have hle : Real.pi / (2 * (N : ℝ)) ≤ δ := by linarith
      calc h / 2 = Real.pi / (2 * (N : ℝ)) := by dsimp [h]; ring
        _ ≤ δ := hle
    let q : ℕ := ⌊θ / h + 1 / 2⌋₊
    have hθh_le : θ / h ≤ 2 * (N : ℝ) := by
      rw [div_le_iff₀ hh_pos]
      simpa [h, mul_div_cancel₀ _ hN_real.ne'] using
        (show θ ≤ 2 * (N : ℝ) * (Real.pi / (N : ℝ)) by
          rw [mul_assoc, mul_div_cancel₀ _ hN_real.ne']; exact hθ_2pi)
    have hq_le_2N : q ≤ 2 * N := by
      have hlt : q < 2 * N + 1 := (Nat.floor_lt (by positivity)).mpr (by push_cast; linarith)
      omega
    have hq_lo : (q : ℝ) ≤ θ / h + 1 / 2 := Nat.floor_le (by positivity)
    have hq_hi : θ / h + 1 / 2 < (q : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdist_q : |θ - (q : ℝ) * h| ≤ h / 2 := by
      have h1 : -(h / 2) ≤ θ - (q : ℝ) * h := by
        have := mul_le_mul_of_nonneg_right (by linarith : (q : ℝ) - 1 / 2 ≤ θ / h) hh_pos.le
        rw [sub_mul, div_mul_cancel₀ _ hh_pos.ne'] at this
        linarith
      have h2 : θ - (q : ℝ) * h ≤ h / 2 := by
        have := mul_le_mul_of_nonneg_right (by linarith : θ / h ≤ (q : ℝ) + 1 / 2) hh_pos.le
        rw [add_mul, div_mul_cancel₀ _ hh_pos.ne'] at this
        linarith
      exact abs_le.mpr ⟨h1, h2⟩
    rcases lt_or_eq_of_le hq_le_2N with hq_lt | hq_eq
    · refine ⟨g q, Finset.mem_image_of_mem g (Finset.mem_range.mpr hq_lt), ?_⟩
      have hgh : g q = circlePoint ((q : ℝ) * h) := by dsimp [g, h]; rw [mul_div_assoc]
      rw [hgh]
      exact (dist_circlePoint_le θ ((q : ℝ) * h)).trans (hdist_q.trans hh_half)
    · refine ⟨g 0, Finset.mem_image_of_mem g (Finset.mem_range.mpr (by omega)), ?_⟩
      have hg0 : g 0 = circlePoint ((q : ℝ) * h) := by
        dsimp [g, h]
        rw [hq_eq, Nat.cast_zero, zero_mul, zero_div, Nat.cast_mul, Nat.cast_ofNat, mul_assoc,
          mul_div_cancel₀ _ hN_real.ne', circlePoint_two_pi]
      rw [hg0]
      exact (dist_circlePoint_le θ ((q : ℝ) * h)).trans (hdist_q.trans hh_half)
  · have hinj : Set.InjOn g (Finset.range (2 * N) : Set ℕ) := fun m₁ hm₁ m₂ hm₂ hgm ↦ by
      by_contra hne
      have hlt := dist_circlePoint_grid_gt hδ₀ hN_pos hN_lt (Finset.mem_range.mp hm₁)
        (Finset.mem_range.mp hm₂) hne
      dsimp [g] at hgm
      rw [hgm, dist_self] at hlt
      linarith
    have hcard : E.card = 2 * N := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    rw [hcard, Nat.cast_mul, Nat.cast_ofNat]
    linarith [show 1 / (2 * δ) ≤ 2 * (198 / 100 / δ) by
      have : (1 : ℝ) / 2 ≤ 396 / 100 := by norm_num
      calc 1 / (2 * δ) = (1 / 2) / δ := by ring
        _ ≤ (396 / 100) / δ := div_le_div_of_nonneg_right this hδ₀.le
        _ = 2 * (198 / 100 / δ) := by ring]

end SymmetricSphereNet

/-! ### 2. Box, Good, and Bad Direction Finsets -/

section DirectionSets

/-- For a grid index $k \in \mathbb{Z}^2$, `boxDirections δ Aδ E k` is the finite set
$\mathrm{dir}(C_k) \subseteq E$ of directions realized as $y - x = e$ with
$x \in A_\delta \cap \mathrm{gridBox}(2, \delta, k)$ and $y \in A_\delta$. -/
noncomputable def boxDirections (δ : ℝ) (Aδ : Set (EuclideanSpace ℝ (Fin 2)))
    (E : Finset (EuclideanSpace ℝ (Fin 2))) (k : Fin 2 → ℤ) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  @Finset.filter _ (fun e ↦ ∃ x ∈ Aδ ∩ gridBox 2 δ k, ∃ y ∈ Aδ, y - x = e)
    (Classical.decPred _) E

/-- Definitional unfolding of `boxDirections`. -/
theorem boxDirections_def (δ : ℝ) (Aδ : Set (EuclideanSpace ℝ (Fin 2)))
    (E : Finset (EuclideanSpace ℝ (Fin 2))) (k : Fin 2 → ℤ) :
    boxDirections δ Aδ E k =
      @Finset.filter _ (fun e ↦ ∃ x ∈ Aδ ∩ gridBox 2 δ k, ∃ y ∈ Aδ, y - x = e)
        (Classical.decPred _) E := by
  unfold boxDirections; rfl

/-- Membership characterization for `boxDirections`. -/
@[simp, grind =]
theorem mem_boxDirections_iff {δ : ℝ} {Aδ : Set (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (EuclideanSpace ℝ (Fin 2))} {k : Fin 2 → ℤ}
    {e : EuclideanSpace ℝ (Fin 2)} :
    e ∈ boxDirections δ Aδ E k ↔
      e ∈ E ∧ ∃ x ∈ Aδ ∩ gridBox 2 δ k, ∃ y ∈ Aδ, y - x = e := by
  unfold boxDirections
  exact @Finset.mem_filter _ (fun e ↦ ∃ x ∈ Aδ ∩ gridBox 2 δ k, ∃ y ∈ Aδ, y - x = e)
    (Classical.decPred _) E e

/-- The $\gamma$-good direction set $\mathrm{good}(\gamma) \subseteq E$: directions $e \in E$
for which some box $k \in \mathcal{C}_\delta$ satisfies
$\#(\mathrm{dir}(C_k) \cap \overline{B}(e, \sqrt{\delta})) \ge \delta^{-\gamma}$. -/
noncomputable def goodDirections (δ γ : ℝ) (Aδ : Set (EuclideanSpace ℝ (Fin 2)))
    (E : Finset (EuclideanSpace ℝ (Fin 2))) (Cδ : Finset (Fin 2 → ℤ)) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  E.filter fun e ↦ ∃ k ∈ Cδ,
    δ ^ (-γ) ≤ (((boxDirections δ Aδ E k).filter fun v ↦ dist v e ≤ Real.sqrt δ).card : ℝ)

/-- Definitional unfolding of `goodDirections`. -/
theorem goodDirections_def (δ γ : ℝ) (Aδ : Set (EuclideanSpace ℝ (Fin 2)))
    (E : Finset (EuclideanSpace ℝ (Fin 2))) (Cδ : Finset (Fin 2 → ℤ)) :
    goodDirections δ γ Aδ E Cδ =
      E.filter fun e ↦ ∃ k ∈ Cδ,
        δ ^ (-γ) ≤ (((boxDirections δ Aδ E k).filter fun v ↦ dist v e ≤ Real.sqrt δ).card : ℝ) := by
  unfold goodDirections; rfl

/-- Membership characterization for `goodDirections`. -/
@[simp, grind =]
theorem mem_goodDirections_iff {δ γ : ℝ} {Aδ : Set (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (EuclideanSpace ℝ (Fin 2))} {Cδ : Finset (Fin 2 → ℤ)}
    {e : EuclideanSpace ℝ (Fin 2)} :
    e ∈ goodDirections δ γ Aδ E Cδ ↔
      e ∈ E ∧ ∃ k ∈ Cδ,
        δ ^ (-γ) ≤ (((boxDirections δ Aδ E k).filter fun v ↦ dist v e ≤ Real.sqrt δ).card : ℝ) := by
  unfold goodDirections
  exact Finset.mem_filter

/-- The $\gamma$-bad direction set $\mathrm{bad}(\gamma) = E \setminus \mathrm{good}(\gamma)$. -/
noncomputable def badDirections (δ γ : ℝ) (Aδ : Set (EuclideanSpace ℝ (Fin 2)))
    (E : Finset (EuclideanSpace ℝ (Fin 2))) (Cδ : Finset (Fin 2 → ℤ)) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  @SDiff.sdiff _ (@Finset.instSDiff _ (Classical.decEq _)) E (goodDirections δ γ Aδ E Cδ)

/-- Definitional unfolding of `badDirections`. -/
theorem badDirections_def (δ γ : ℝ) (Aδ : Set (EuclideanSpace ℝ (Fin 2)))
    (E : Finset (EuclideanSpace ℝ (Fin 2))) (Cδ : Finset (Fin 2 → ℤ)) :
    badDirections δ γ Aδ E Cδ =
      @SDiff.sdiff _ (@Finset.instSDiff _ (Classical.decEq _)) E (goodDirections δ γ Aδ E Cδ) := by
  unfold badDirections; rfl

/-- Membership characterization for `badDirections`. -/
@[simp, grind =]
theorem mem_badDirections_iff {δ γ : ℝ} {Aδ : Set (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (EuclideanSpace ℝ (Fin 2))} {Cδ : Finset (Fin 2 → ℤ)}
    {e : EuclideanSpace ℝ (Fin 2)} :
    e ∈ badDirections δ γ Aδ E Cδ ↔ e ∈ E ∧ e ∉ goodDirections δ γ Aδ E Cδ := by
  unfold badDirections
  exact @Finset.mem_sdiff _ (Classical.decEq _) _ _ _

end DirectionSets

/-! ### 3. Case (i): Many Good Directions and Córdoba's Maximal Inequality -/

section GoodDirectionsBound

private lemma sqrt_two_le_71_div_50 : Real.sqrt 2 ≤ 71 / 50 := by
  have hsq : Real.sqrt 2 ^ 2 ≤ (71 / 50 : ℝ) ^ 2 := by rw [Real.sq_sqrt zero_le_two]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

private lemma card_directions_between_boxes_le_nine {δ : ℝ} (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 100)
    {E : Finset (EuclideanSpace ℝ (Fin 2))}
    (hE_sph : (E : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hE_sep : ((E : Set (EuclideanSpace ℝ (Fin 2))).Pairwise fun u v ↦ δ ≤ dist u v))
    (k₁ k₂ : Fin 2 → ℤ) {F : Finset (EuclideanSpace ℝ (Fin 2))} (hFE : F ⊆ E)
    (hF : ∀ v ∈ F, ∃ x ∈ gridBox 2 δ k₁, ∃ y ∈ gridBox 2 δ k₂, y - x = v) :
    F.card ≤ 9 := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp
  · obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hF u hu
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hE_sph (hFE hu)
    let r : ℝ := 2 * Real.sqrt 2 * δ
    have hr_half : r ≤ 1 / 2 := by dsimp [r]; nlinarith [sqrt_two_le_71_div_50]
    have hsub_cap : (F : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ Metric.closedBall u r := fun v hv ↦ by
      obtain ⟨x, hx, y, hy, hxy⟩ := hF v hv
      refine ⟨hE_sph (hFE hv), ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, ← hxy, ← hxy₀,
        show (y - x) - (y₀ - x₀) = (y - y₀) - (x - x₀) by abel]
      have hd1 : ‖x - x₀‖ ≤ Real.sqrt 2 * δ := by
        simpa [dist_eq_norm] using dist_le_of_mem_gridBox hx hx₀
      have hd2 : ‖y - y₀‖ ≤ Real.sqrt 2 * δ := by
        simpa [dist_eq_norm] using dist_le_of_mem_gridBox hy hy₀
      dsimp [r]
      linarith [norm_sub_le (y - y₀) (x - x₀)]
    have hpack := Metric.card_le_of_pairwise_le_dist_sphere_inter_closedBall hu_norm
      (by positivity) hr_half hδ₀ hsub_cap (hE_sep.mono (Finset.coe_subset.mpr hFE))
    rw [finrank_euclideanSpace_fin] at hpack
    have hval : (1 + 2 * Real.sqrt 2 * r / δ) ^ (2 - 1) = 9 := by
      dsimp [r]; field_simp [hδ₀.ne']; rw [Real.sq_sqrt zero_le_two]; ring
    exact_mod_cast hval ▸ hpack

private lemma measurableSet_gridBox_two (s : ℝ) (k : Fin 2 → ℤ) :
    MeasurableSet (gridBox 2 s k) := by
  let R : Set (Fin 2 → ℝ) := Set.univ.pi fun i ↦ Set.Ico ((k i : ℝ) * s) (((k i : ℝ) + 1) * s)
  have hR : MeasurableSet R := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' R = gridBox 2 s k := by
    ext x; simp [R, mem_gridBox_iff]
  rw [← hpre]
  exact hR.preimage (MeasurableEquiv.measurable _)

private lemma volume_gridBox_two_eq {s : ℝ} (hs : 0 < s) (k : Fin 2 → ℤ) :
    volume (gridBox 2 s k) = ENNReal.ofReal (s ^ 2) := by
  let R : Set (Fin 2 → ℝ) := Set.univ.pi fun i ↦ Set.Ico ((k i : ℝ) * s) (((k i : ℝ) + 1) * s)
  have hR : MeasurableSet R := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' R = gridBox 2 s k := by
    ext x; simp [R, mem_gridBox_iff]
  rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    hR.nullMeasurableSet, volume_pi, Measure.pi_pi, Fin.prod_univ_two]
  simp [Real.volume_Ico, show ∀ z : ℝ, (z + 1) * s - z * s = s from fun z ↦ by ring,
    ← ENNReal.ofReal_mul hs.le, sq]

private lemma norm_sq_eq_inner_perpVec2 {w e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) :
    ‖w‖ ^ 2 = ⟪w, e⟫_ℝ ^ 2 + ⟪w, MeasureTheory.perpVec2 e⟫_ℝ ^ 2 := by
  have he_sq : e.ofLp 0 ^ 2 + e.ofLp 1 ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) he
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two] at h1
    simpa [sq] using h1
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, MeasureTheory.perpVec2_ofLp_zero,
    MeasureTheory.perpVec2_ofLp_one]
  linear_combination -(w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2) * he_sq

private lemma gridBox_rescaled_subset_planarKakeyaTube {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ : δ ≤ 1 / 10000) {e v : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) (hv : ‖v‖ = 1)
    (hve : dist v e ≤ Real.sqrt δ) {k_e k : Fin 2 → ℤ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ gridBox 2 δ k_e) (hy : y ∈ gridBox 2 δ k) (hxy : y - x = v)
    {θ_e θ : ℝ} (hθ_e : MeasureTheory.unitVec2 θ_e = MeasureTheory.perpVec2 e)
    (hθ : |θ - θ_e| ≤ Real.sqrt δ / 10) :
    gridBox 2 (Real.sqrt δ / 6) k ⊆
      MeasureTheory.planarKakeyaTube (2 * Real.sqrt δ) (MeasureTheory.unitVec2 θ)
        ((1 / (6 * Real.sqrt δ)) • (gridCenter 2 δ k_e + e)) := by
  intro w hw
  have hsq_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ₀
  have hsq_le : Real.sqrt δ ≤ 1 / 100 := by
    have h1 : Real.sqrt δ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by rw [Real.sq_sqrt hδ₀.le]; linarith
    nlinarith [Real.sqrt_nonneg δ]
  let z : EuclideanSpace ℝ (Fin 2) := (6 * Real.sqrt δ) • w
  have hz : z ∈ gridBox 2 δ k := fun i ↦ by
    have hwi := hw i
    have h6 : (6 * Real.sqrt δ) * (Real.sqrt δ / 6) = δ := by
      calc (6 * Real.sqrt δ) * (Real.sqrt δ / 6) = Real.sqrt δ ^ 2 := by ring
        _ = δ := Real.sq_sqrt hδ₀.le
    change (k i : ℝ) * δ ≤ 6 * Real.sqrt δ * w.ofLp i ∧
      6 * Real.sqrt δ * w.ofLp i < ((k i : ℝ) + 1) * δ
    refine ⟨?_, ?_⟩
    · have hm := mul_le_mul_of_nonneg_left hwi.1 (by positivity : 0 ≤ 6 * Real.sqrt δ)
      have hl : 6 * Real.sqrt δ * ((k i : ℝ) * (Real.sqrt δ / 6)) = (k i : ℝ) * δ := by
        linear_combination (k i : ℝ) * h6
      linarith
    · have hm := mul_lt_mul_of_pos_left hwi.2 (by positivity : 0 < 6 * Real.sqrt δ)
      have hr : 6 * Real.sqrt δ * (((k i : ℝ) + 1) * (Real.sqrt δ / 6)) = ((k i : ℝ) + 1) * δ := by
        linear_combination ((k i : ℝ) + 1) * h6
      linarith
  let c_e : EuclideanSpace ℝ (Fin 2) := (1 / (6 * Real.sqrt δ)) • (gridCenter 2 δ k_e + e)
  have hw_sub : w - c_e = (1 / (6 * Real.sqrt δ)) • (z - (gridCenter 2 δ k_e + e)) := by
    have h1 : (1 / (6 * Real.sqrt δ)) * (6 * Real.sqrt δ) = 1 := by field_simp [hsq_pos.ne']
    dsimp [c_e, z]
    rw [smul_sub, smul_smul, h1, one_smul]
  let r_err : EuclideanSpace ℝ (Fin 2) := (z - y) + (x - gridCenter 2 δ k_e)
  have hz_decomp : z - (gridCenter 2 δ k_e + e) = r_err + (v - e) := by
    dsimp [r_err]; rw [← hxy]; abel
  have hr_err : ‖r_err‖ ≤ (5 / 2) * δ := by
    have hzy : ‖z - y‖ ≤ Real.sqrt 2 * δ := by
      simpa [dist_eq_norm] using dist_le_of_mem_gridBox hz hy
    have hxc : ‖x - gridCenter 2 δ k_e‖ ≤ Real.sqrt 2 * (δ / 2) := by
      simpa [dist_eq_norm] using dist_gridCenter_le hx
    linarith [norm_add_le (z - y) (x - gridCenter 2 δ k_e),
      mul_le_mul_of_nonneg_right sqrt_two_le_71_div_50 hδ₀.le]
  have hve_norm : ‖v - e‖ ≤ Real.sqrt δ := by simpa [dist_eq_norm] using hve
  have hve_e : |⟪v - e, e⟫_ℝ| ≤ δ / 2 := by
    have hns := norm_sub_sq_real v e
    rw [hv, he] at hns
    have hin : ⟪v - e, e⟫_ℝ = ⟪v, e⟫_ℝ - 1 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, he, one_pow]
    have heq : ⟪v - e, e⟫_ℝ = -(‖v - e‖ ^ 2 / 2) := by linarith
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
    have hsq2 : ‖v - e‖ ^ 2 ≤ δ := by
      nlinarith [norm_nonneg (v - e), hve_norm, Real.sq_sqrt hδ₀.le]
    linarith
  have hz_e : |⟪z - (gridCenter 2 δ k_e + e), e⟫_ℝ| ≤ 3 * δ := by
    rw [hz_decomp, inner_add_left]
    have h1 : |⟪r_err, e⟫_ℝ| ≤ (5 / 2) * δ :=
      (abs_real_inner_le_norm r_err e).trans (by rw [he, mul_one]; exact hr_err)
    linarith [abs_add_le ⟪r_err, e⟫_ℝ ⟪v - e, e⟫_ℝ]
  have hpe_norm : ‖MeasureTheory.perpVec2 e‖ = 1 := by rw [MeasureTheory.norm_perpVec2, he]
  have hz_pe : |⟪z - (gridCenter 2 δ k_e + e), MeasureTheory.perpVec2 e⟫_ℝ| ≤
      (3 / 2) * Real.sqrt δ := by
    rw [hz_decomp, inner_add_left]
    have h1 : |⟪r_err, MeasureTheory.perpVec2 e⟫_ℝ| ≤ (5 / 2) * δ :=
      (abs_real_inner_le_norm r_err _).trans (by rw [hpe_norm, mul_one]; exact hr_err)
    have h2 : |⟪v - e, MeasureTheory.perpVec2 e⟫_ℝ| ≤ Real.sqrt δ :=
      (abs_real_inner_le_norm (v - e) _).trans (by rw [hpe_norm, mul_one]; exact hve_norm)
    have hδ_le_sq : δ ≤ (1 / 100) * Real.sqrt δ := by
      calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ₀.le).symm
        _ ≤ (1 / 100) * Real.sqrt δ := mul_le_mul_of_nonneg_right hsq_le hsq_pos.le
    linarith [abs_add_le ⟪r_err, MeasureTheory.perpVec2 e⟫_ℝ
      ⟪v - e, MeasureTheory.perpVec2 e⟫_ℝ]
  have hw_e : |⟪w - c_e, e⟫_ℝ| ≤ Real.sqrt δ / 2 := by
    rw [hw_sub, real_inner_smul_left, abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left hz_e (by positivity)).trans_eq ?_
    calc 1 / (6 * Real.sqrt δ) * (3 * δ)
        = 1 / (6 * Real.sqrt δ) * (3 * (Real.sqrt δ * Real.sqrt δ)) := by
            conv_lhs => rhs; rw [← Real.mul_self_sqrt hδ₀.le]
      _ = Real.sqrt δ / 2 := by field_simp [hsq_pos.ne']; ring
  have hw_pe : |⟪w - c_e, MeasureTheory.perpVec2 e⟫_ℝ| ≤ 1 / 4 := by
    rw [hw_sub, real_inner_smul_left, abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left hz_pe (by positivity)).trans_eq
      (by field_simp [hsq_pos.ne']; ring)
  have hw_norm : ‖w - c_e‖ ≤ 1 / 2 := by
    have hsq := norm_sq_eq_inner_perpVec2 (w := w - c_e) he
    have h1 : ⟪w - c_e, e⟫_ℝ ^ 2 ≤ (Real.sqrt δ / 2) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ⟪w - c_e, e⟫_ℝ]
    have h2 : ⟪w - c_e, MeasureTheory.perpVec2 e⟫_ℝ ^ 2 ≤ (1 / 4) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ⟪w - c_e, MeasureTheory.perpVec2 e⟫_ℝ]
    have h3 : (Real.sqrt δ / 2) ^ 2 = δ / 4 := by
      calc (Real.sqrt δ / 2) ^ 2 = Real.sqrt δ ^ 2 / 4 := by ring
        _ = δ / 4 := by rw [Real.sq_sqrt hδ₀.le]
    have h4 : ‖w - c_e‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith
    nlinarith [norm_nonneg (w - c_e)]
  let u := MeasureTheory.unitVec2 θ
  let u₀ := MeasureTheory.unitVec2 θ_e
  have hu_diff : ‖u - u₀‖ ≤ Real.sqrt δ / 10 :=
    (MeasureTheory.norm_sub_unitVec2_le θ θ_e).trans hθ
  have hpu_diff : ‖MeasureTheory.perpVec2 u - MeasureTheory.perpVec2 u₀‖ ≤ Real.sqrt δ / 10 := by
    rw [← MeasureTheory.perpVec2_sub, MeasureTheory.norm_perpVec2]; exact hu_diff
  rw [MeasureTheory.mem_planarKakeyaTube_iff]
  refine ⟨?_, ?_⟩
  · have hsplit : ⟪w - c_e, u⟫_ℝ = ⟪w - c_e, u₀⟫_ℝ + ⟪w - c_e, u - u₀⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    have h1 : |⟪w - c_e, u₀⟫_ℝ| ≤ 1 / 4 := by simpa [u₀, hθ_e] using hw_pe
    have h2 : |⟪w - c_e, u - u₀⟫_ℝ| ≤ (1 / 2) * (Real.sqrt δ / 10) :=
      (abs_real_inner_le_norm (w - c_e) (u - u₀)).trans
        (mul_le_mul hw_norm hu_diff (norm_nonneg _) (by norm_num))
    rw [hsplit]
    linarith [abs_add_le ⟪w - c_e, u₀⟫_ℝ ⟪w - c_e, u - u₀⟫_ℝ]
  · have hpu₀ : MeasureTheory.perpVec2 u₀ = -e := by
      dsimp [u₀]; rw [hθ_e, MeasureTheory.perpVec2_perpVec2]
    have hsplit : ⟪w - c_e, MeasureTheory.perpVec2 u⟫_ℝ =
        ⟪w - c_e, MeasureTheory.perpVec2 u₀⟫_ℝ +
          ⟪w - c_e, MeasureTheory.perpVec2 u - MeasureTheory.perpVec2 u₀⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    have h1 : |⟪w - c_e, MeasureTheory.perpVec2 u₀⟫_ℝ| ≤ Real.sqrt δ / 2 := by
      rw [hpu₀, inner_neg_right, abs_neg]; exact hw_e
    have h2 : |⟪w - c_e, MeasureTheory.perpVec2 u - MeasureTheory.perpVec2 u₀⟫_ℝ| ≤
        (1 / 2) * (Real.sqrt δ / 10) :=
      (abs_real_inner_le_norm (w - c_e) _).trans
        (mul_le_mul hw_norm hpu_diff (norm_nonneg _) (by norm_num))
    rw [hsplit]
    linarith [abs_add_le ⟪w - c_e, MeasureTheory.perpVec2 u₀⟫_ℝ
      ⟪w - c_e, MeasureTheory.perpVec2 u - MeasureTheory.perpVec2 u₀⟫_ℝ]

/-- **Case (i): Many Good Directions.** If $0 < \delta \le 1 / 10000$,
$\gamma \in \mathbb{R}$, $E \subseteq S^1$ is $\delta$-separated, $\mathcal{C}_\delta$ contains all
$\delta$-grid boxes occupied by $A_\delta$, and $\#\mathrm{good}(\gamma) \ge 1 / (8\delta)$, then
Córdoba's planar $L^2$ Kakeya maximal inequality yields
$(1 / 31000000000) \, \delta^{-2\gamma} / \log(2 / \delta) \le \#\mathcal{C}_\delta$. -/
theorem card_occupiedGridBoxes_ge_of_good {δ γ : ℝ} (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 10000)
    {Aδ : Set (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (EuclideanSpace ℝ (Fin 2))}
    (hE_sph : (E : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hE_sep : ((E : Set (EuclideanSpace ℝ (Fin 2))).Pairwise fun u v ↦ δ ≤ dist u v))
    {Cδ : Finset (Fin 2 → ℤ)} (hocc : occupiedGridBoxes 2 δ Aδ ⊆ (Cδ : Set (Fin 2 → ℤ)))
    (hgood : 1 / (8 * δ) ≤ ((goodDirections δ γ Aδ E Cδ).card : ℝ)) :
    (1 / 31000000000 : ℝ) * δ ^ (-2 * γ) / Real.log (2 / δ) ≤ (Cδ.card : ℝ) := by
  classical
  have hδ100 : δ ≤ 1 / 100 := by linarith
  have hsq_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ₀
  have hsq_le : Real.sqrt δ ≤ 1 / 100 := by
    have h1 : Real.sqrt δ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by rw [Real.sq_sqrt hδ₀.le]; norm_num; linarith
    nlinarith [Real.sqrt_nonneg δ]
  let s : ℝ := Real.sqrt δ / 6
  have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = δ / 36 := by
    dsimp [s]; calc (Real.sqrt δ / 6) ^ 2 = Real.sqrt δ ^ 2 / 36 := by ring
      _ = δ / 36 := by rw [Real.sq_sqrt hδ₀.le]
  let U : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ k ∈ Cδ, gridBox 2 s k
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion Cδ fun k _ ↦
    measurableSet_gridBox_two s k
  have hU_vol : volume U = ENNReal.ofReal ((Cδ.card : ℝ) * (δ / 36)) := by
    rw [measure_biUnion_finset ((pairwiseDisjoint_gridBox hs_pos).set_pairwise _)
      (fun k _ ↦ measurableSet_gridBox_two s k)]
    simp_rw [volume_gridBox_two_eq hs_pos, hs_sq, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hU_ne_top : volume U ≠ ⊤ := hU_vol ▸ ENNReal.ofReal_ne_top
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := U.indicator fun _ ↦ 1
  have hf_memLp : MemLp f 2 volume :=
    memLp_indicator_const 2 hU_meas.nullMeasurableSet (1 : ℝ) (Or.inr hU_ne_top)
  have hf_int : Integrable f volume :=
    (integrable_indicator_iff hU_meas).mpr (integrableOn_const (hs := hU_ne_top))
  have hf_abs : (fun y ↦ |f y|) = f := by ext y; by_cases hy : y ∈ U <;> simp [f, hy]
  have hf_l2 : ∫ y, f y ^ 2 = (Cδ.card : ℝ) * (δ / 36) := by
    rw [show (fun y ↦ f y ^ 2) = f by ext y; by_cases hy : y ∈ U <;> simp [f, hy],
      integral_indicator hU_meas, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      hU_vol, ENNReal.toReal_ofReal (by positivity)]
  let δt : ℝ := 2 * Real.sqrt δ
  have hδt_pos : 0 < δt := by positivity
  have hδt_half : δt ≤ 1 / 2 := by dsimp [δt]; linarith
  have hbdd : ∀ θ : ℝ, BddAbove (Set.range fun x ↦
      δt⁻¹ * ∫ y in MeasureTheory.planarKakeyaTube δt (MeasureTheory.unitVec2 θ) x, |f y|) :=
    fun θ ↦ ⟨1, Set.forall_mem_range.mpr fun x ↦ by
      let T := MeasureTheory.planarKakeyaTube δt (MeasureTheory.unitVec2 θ) x
      have hTv : volume T ≠ ⊤ :=
        ((MeasureTheory.volume_planarKakeyaTube_le (MeasureTheory.norm_unitVec2 θ) δt x).trans_lt
          ENNReal.ofReal_lt_top).ne
      have hle : ∫ y in T, |f y| ≤ δt := by
        rw [hf_abs]
        exact (setIntegral_mono hf_int.integrableOn (integrableOn_const (C := (1 : ℝ)) (hs := hTv))
          fun y ↦ by by_cases hy : y ∈ U <;> simp [f, hy]).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, mul_one,
            MeasureTheory.volumeReal_planarKakeyaTube_eq (MeasureTheory.norm_unitVec2 θ)
              hδt_pos.le x])
      exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hδt_pos.le)).trans_eq
        (inv_mul_cancel₀ hδt_pos.ne')⟩
  let G := goodDirections δ γ Aδ E Cδ
  have hmax_good : ∀ e ∈ G, ∀ {θ_e θ : ℝ},
      MeasureTheory.unitVec2 θ_e = MeasureTheory.perpVec2 e →
      |θ - θ_e| ≤ Real.sqrt δ / 10 →
      (1 / 648) * δ ^ (1 / 2 - γ) ≤
        MeasureTheory.planarKakeyaMaximal δt f (MeasureTheory.unitVec2 θ) := by
    intro e heG θ_e θ hθ_e hθ
    obtain ⟨heE, k_e, hk_eC, hcard_De⟩ := mem_goodDirections_iff.mp heG
    have he_norm : ‖e‖ = 1 := by simpa [Metric.mem_sphere] using hE_sph heE
    let De := (boxDirections δ Aδ E k_e).filter fun v ↦ dist v e ≤ Real.sqrt δ
    have hDe_witness : ∀ v : De, ∃ k ∈ Cδ, ∃ x ∈ gridBox 2 δ k_e, ∃ y ∈ gridBox 2 δ k,
        y - x = v.1 := fun ⟨v, hv⟩ ↦ by
      obtain ⟨hv_box, _⟩ := Finset.mem_filter.mp hv
      obtain ⟨_, x, ⟨_, hxk⟩, y, hyA, hxy⟩ := mem_boxDirections_iff.mp hv_box
      obtain ⟨ky, hyk⟩ := mem_iUnion.mp ((iUnion_gridBox hδ₀).symm ▸ mem_univ y)
      exact ⟨ky, hocc ⟨y, hyA, hyk⟩, x, hxk, y, hyk, hxy⟩
    choose kw hkw_C hkw_xy using hDe_witness
    let Tboxes : Finset (Fin 2 → ℤ) := De.attach.image kw
    have hDe_sub_E : De ⊆ E := (Finset.filter_subset _ _).trans (fun v hv ↦
      (mem_boxDirections_iff.mp hv).1)
    have hDe_le : De.card ≤ 9 * Tboxes.card := by
      have hcov : De.attach ⊆ Tboxes.biUnion fun k ↦ De.attach.filter fun v ↦ kw v = k :=
        fun v hv ↦ Finset.mem_biUnion.mpr ⟨kw v, Finset.mem_image_of_mem kw hv,
          Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
      have hfib : ∀ k ∈ Tboxes, (De.attach.filter fun v ↦ kw v = k).card ≤ 9 := fun k _ ↦ by
        let Fk := (De.attach.filter fun v ↦ kw v = k).image Subtype.val
        have hFk_card : (De.attach.filter fun v ↦ kw v = k).card = Fk.card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
        rw [hFk_card]
        refine card_directions_between_boxes_le_nine hδ₀ hδ100 hE_sph hE_sep k_e k ?_ ?_
        · intro u hu
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
          exact hDe_sub_E v.2
        · intro u hu
          obtain ⟨v, hv_f, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hv_f
          exact hkw_xy v
      calc De.card = De.attach.card := Finset.card_attach.symm
        _ ≤ ∑ k ∈ Tboxes, (De.attach.filter fun v ↦ kw v = k).card :=
            (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ Tboxes, 9 := Finset.sum_le_sum hfib
        _ = 9 * Tboxes.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hT_card : δ ^ (-γ) / 9 ≤ (Tboxes.card : ℝ) := by
      have hnat : (De.card : ℝ) ≤ 9 * (Tboxes.card : ℝ) := by exact_mod_cast hDe_le
      linarith
    let c_e : EuclideanSpace ℝ (Fin 2) := (1 / (6 * Real.sqrt δ)) • (gridCenter 2 δ k_e + e)
    let Ve : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ k ∈ Tboxes, gridBox 2 s k
    let Tube := MeasureTheory.planarKakeyaTube δt (MeasureTheory.unitVec2 θ) c_e
    have hVe_sub : Ve ⊆ Tube ∩ U := by
      intro w hw
      obtain ⟨k, hkT, hwk⟩ := mem_iUnion₂.mp hw
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hkT
      obtain ⟨x, hxk, y, hyk, hxy⟩ := hkw_xy v
      have hv_dist : dist v.1 e ≤ Real.sqrt δ := (Finset.mem_filter.mp v.2).2
      have hv_norm : ‖v.1‖ = 1 := by simpa [Metric.mem_sphere] using hE_sph (hDe_sub_E v.2)
      exact ⟨gridBox_rescaled_subset_planarKakeyaTube hδ₀ hδ he_norm hv_norm hv_dist hxk hyk hxy
        hθ_e hθ hwk, mem_iUnion₂.mpr ⟨kw v, hkw_C v, hwk⟩⟩
    have hVe_vol : volume Ve = ENNReal.ofReal ((Tboxes.card : ℝ) * (δ / 36)) := by
      rw [measure_biUnion_finset ((pairwiseDisjoint_gridBox hs_pos).set_pairwise _)
        (fun k _ ↦ measurableSet_gridBox_two s k)]
      simp_rw [volume_gridBox_two_eq hs_pos, hs_sq, Finset.sum_const, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hTube_fin : volume (Tube ∩ U) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt
        ((MeasureTheory.volume_planarKakeyaTube_le (MeasureTheory.norm_unitVec2 θ) δt c_e).trans_lt
          ENNReal.ofReal_lt_top)).ne
    have hint_ge : (Tboxes.card : ℝ) * (δ / 36) ≤ ∫ y in Tube, |f y| := by
      rw [hf_abs, setIntegral_indicator hU_meas, setIntegral_const, smul_eq_mul, mul_one]
      have hm := ENNReal.toReal_mono hTube_fin (measure_mono hVe_sub)
      rwa [hVe_vol, ENNReal.toReal_ofReal (by positivity)] at hm
    have hrpow_eq : δt⁻¹ * ((δ ^ (-γ) / 9) * (δ / 36)) = (1 / 648) * δ ^ (1 / 2 - γ) := by
      have hsq_rpow : Real.sqrt δ = δ ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow δ
      have hdiv_sq : δ / Real.sqrt δ = Real.sqrt δ := by
        calc δ / Real.sqrt δ = (Real.sqrt δ * Real.sqrt δ) / Real.sqrt δ := by
              conv_lhs => lhs; rw [← Real.mul_self_sqrt hδ₀.le]
          _ = Real.sqrt δ := by field_simp [hsq_pos.ne']
      calc δt⁻¹ * ((δ ^ (-γ) / 9) * (δ / 36))
          = (1 / 648) * (δ / Real.sqrt δ) * δ ^ (-γ) := by dsimp [δt]; ring
        _ = (1 / 648) * (Real.sqrt δ * δ ^ (-γ)) := by rw [hdiv_sq]; ring
        _ = (1 / 648) * δ ^ (1 / 2 - γ) := by
            rw [hsq_rpow, ← Real.rpow_add hδ₀, ← sub_eq_add_neg]
    calc (1 / 648) * δ ^ (1 / 2 - γ)
        = δt⁻¹ * ((δ ^ (-γ) / 9) * (δ / 36)) := hrpow_eq.symm
      _ ≤ δt⁻¹ * ((Tboxes.card : ℝ) * (δ / 36)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hT_card (by positivity)) (by positivity)
      _ ≤ δt⁻¹ * ∫ y in Tube, |f y| :=
          mul_le_mul_of_nonneg_left hint_ge (by positivity)
      _ ≤ MeasureTheory.planarKakeyaMaximal δt f (MeasureTheory.unitVec2 θ) := by
          rw [MeasureTheory.planarKakeyaMaximal_def]
          exact le_ciSup (hbdd θ) c_e
  have hG_sub_E : G ⊆ E := fun e he ↦ (mem_goodDirections_iff.mp he).1
  obtain ⟨G', hG'_sub, _, hG'_pair, hG'_cov⟩ :=
    exists_maximal_separated_finset G.finite_toSet.isBounded hsq_pos
  have hG'_sub_G : G' ⊆ G := Finset.coe_subset.mp hG'_sub
  have hG_le : (G.card : ℝ) ≤ (4 / Real.sqrt δ) * (G'.card : ℝ) := by
    have hcov : G ⊆ G'.biUnion fun g ↦ G.filter fun e ↦ dist e g ≤ Real.sqrt δ := fun e he ↦ by
      obtain ⟨g, hg, hdist⟩ := hG'_cov e he
      exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_filter.mpr ⟨he, hdist⟩⟩
    have hball : ∀ g ∈ G', ((G.filter fun e ↦ dist e g ≤ Real.sqrt δ).card : ℝ) ≤
        4 / Real.sqrt δ := fun g hg ↦ by
      have hg_norm : ‖g‖ = 1 := by simpa [Metric.mem_sphere] using hE_sph (hG_sub_E (hG'_sub_G hg))
      let Bg := G.filter fun e ↦ dist e g ≤ Real.sqrt δ
      have hBg_sub : (Bg : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ Metric.closedBall g (Real.sqrt δ) :=
        fun e he ↦ by
          obtain ⟨heG, hdist⟩ := Finset.mem_filter.mp he
          exact ⟨hE_sph (hG_sub_E heG), Metric.mem_closedBall.mpr hdist⟩
      have hpack := Metric.card_le_of_pairwise_le_dist_sphere_inter_closedBall hg_norm
        hsq_pos.le (by linarith) hδ₀ hBg_sub
        (hE_sep.mono (Finset.coe_subset.mpr ((Finset.filter_subset _ G).trans hG_sub_E)))
      rw [finrank_euclideanSpace_fin] at hpack
      have hrhs : (1 + 2 * Real.sqrt 2 * Real.sqrt δ / δ) ^ (2 - 1) ≤ 4 / Real.sqrt δ := by
        have h1 : 1 ≤ 1 / Real.sqrt δ := (le_div_iff₀ hsq_pos).mpr (by linarith)
        have h2 : 2 * Real.sqrt 2 * Real.sqrt δ / δ ≤ 3 / Real.sqrt δ := by
          have hsimp : 2 * Real.sqrt 2 * Real.sqrt δ / δ = 2 * Real.sqrt 2 / Real.sqrt δ := by
            calc 2 * Real.sqrt 2 * Real.sqrt δ / δ
                = 2 * Real.sqrt 2 * Real.sqrt δ / (Real.sqrt δ * Real.sqrt δ) := by
                    conv_lhs => rhs; rw [← Real.mul_self_sqrt hδ₀.le]
              _ = 2 * Real.sqrt 2 / Real.sqrt δ := by field_simp [hsq_pos.ne']
          rw [hsimp]
          exact div_le_div_of_nonneg_right (by linarith [sqrt_two_le_71_div_50]) hsq_pos.le
        rw [show 2 - 1 = 1 by rfl, pow_one]
        exact (add_le_add h1 h2).trans_eq (by ring)
      exact hpack.trans hrhs
    have hnat : (G.card : ℝ) ≤ ∑ g ∈ G', ((G.filter fun e ↦ dist e g ≤ Real.sqrt δ).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    exact hnat.trans ((Finset.sum_le_sum hball).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]))
  have hG'_card : (G.card : ℝ) * Real.sqrt δ / 4 ≤ (G'.card : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have hm := mul_le_mul_of_nonneg_left hG_le hsq_pos.le
    calc (G.card : ℝ) * Real.sqrt δ = Real.sqrt δ * (G.card : ℝ) := mul_comm _ _
      _ ≤ Real.sqrt δ * (4 / Real.sqrt δ * (G'.card : ℝ)) := hm
      _ = (G'.card : ℝ) * 4 := by field_simp [hsq_pos.ne']
  have hθ_exists : ∀ g : G', ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      MeasureTheory.unitVec2 θ = MeasureTheory.perpVec2 g.1 := fun g ↦ by
    have hg_norm : ‖g.1‖ = 1 := by
      simpa [Metric.mem_sphere] using hE_sph (hG_sub_E (hG'_sub_G g.2))
    have hperp_mem : MeasureTheory.perpVec2 g.1 ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simp [MeasureTheory.norm_perpVec2, hg_norm]
    rw [← unitCircleArc_zero_two_pi, mem_unitCircleArc_iff, zero_add] at hperp_mem
    obtain ⟨θ, hθ_mem, hθ_eq⟩ := hperp_mem
    exact ⟨θ, hθ_mem, (circlePoint_eq_unitVec2 θ).symm.trans hθ_eq⟩
  choose θg hθg_mem hθg_eq using hθ_exists
  let Ig : G' → Set ℝ := fun g ↦
    if θg g ≤ Real.pi then Set.Ioo (θg g) (θg g + Real.sqrt δ / 10)
    else Set.Ioo (θg g - Real.sqrt δ / 10) (θg g)
  have hIg_meas : ∀ g : G', MeasurableSet (Ig g) := fun g ↦ by
    dsimp [Ig]; split_ifs <;> exact measurableSet_Ioo
  have hIg_sub : ∀ g : G', Ig g ⊆ Set.Ioo (0 : ℝ) (2 * Real.pi) := fun g θ hθ ↦ by
    have hpi3 := Real.pi_gt_three
    have hm := hθg_mem g
    dsimp [Ig] at hθ
    split_ifs at hθ with hle
    · exact ⟨by linarith [hm.1, hθ.1], by linarith [hθ.2]⟩
    · exact ⟨by linarith [hθ.1], by linarith [hm.2, hθ.2]⟩
  have hIg_dist : ∀ (g : G') {θ : ℝ}, θ ∈ Ig g → |θ - θg g| ≤ Real.sqrt δ / 10 := fun g θ hθ ↦ by
    dsimp [Ig] at hθ
    split_ifs at hθ
    · exact abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    · exact abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hIg_disj : Pairwise (Disjoint on Ig) := fun g₁ g₂ hne ↦ by
    refine Set.disjoint_left.mpr fun θ h₁ h₂ ↦ ?_
    have hd₁ := hIg_dist g₁ h₁
    have hd₂ := hIg_dist g₂ h₂
    have hθ_diff : |θg g₁ - θg g₂| ≤ Real.sqrt δ / 5 := by
      have htri := abs_sub_le (θg g₁) θ (θg g₂)
      rw [abs_sub_comm (θg g₁) θ] at htri
      linarith
    have hnorm_le : ‖g₁.1 - g₂.1‖ ≤ Real.sqrt δ / 5 := by
      calc ‖g₁.1 - g₂.1‖
          = ‖MeasureTheory.perpVec2 (g₁.1 - g₂.1)‖ := (MeasureTheory.norm_perpVec2 _).symm
        _ = ‖MeasureTheory.unitVec2 (θg g₁) - MeasureTheory.unitVec2 (θg g₂)‖ := by
            rw [MeasureTheory.perpVec2_sub, ← hθg_eq g₁, ← hθg_eq g₂]
        _ ≤ |θg g₁ - θg g₂| := MeasureTheory.norm_sub_unitVec2_le _ _
        _ ≤ Real.sqrt δ / 5 := hθ_diff
    have hsep : Real.sqrt δ ≤ dist g₁.1 g₂.1 :=
      hG'_pair g₁.2 g₂.2 (fun h ↦ hne (Subtype.ext h))
    rw [dist_eq_norm] at hsep
    linarith
  have hIg_vol : ∀ g : G', volume.real (Ig g) = Real.sqrt δ / 10 := fun g ↦ by
    dsimp [Ig]
    split_ifs <;> simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by positivity :
      0 ≤ Real.sqrt δ / 10)]
  let Fmax : ℝ → ℝ := fun θ ↦
    (MeasureTheory.planarKakeyaMaximal δt f (MeasureTheory.unitVec2 θ)) ^ 2
  have hF_int : IntegrableOn Fmax (Set.Ioo (0 : ℝ) (2 * Real.pi)) volume :=
    MeasureTheory.integrableOn_sq_planarKakeyaMaximal hδt_pos hf_memLp
  let M₀ : ℝ := (1 / 648) * δ ^ (1 / 2 - γ)
  have hIg_int_ge : ∀ g : G', (Real.sqrt δ / 10) * M₀ ^ 2 ≤ ∫ θ in Ig g, Fmax θ := fun g ↦ by
    have hIg_fin : volume (Ig g) ≠ ⊤ :=
      ((measure_mono (hIg_sub g)).trans_lt
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne
    refine (?_ : (Real.sqrt δ / 10) * M₀ ^ 2 = ∫ _ in Ig g, M₀ ^ 2).trans_le
      (setIntegral_mono_on (integrableOn_const (C := M₀ ^ 2) (hs := hIg_fin))
        (hF_int.mono_set (hIg_sub g)) (hIg_meas g) fun θ hθ ↦ ?_)
    · rw [setIntegral_const, smul_eq_mul, hIg_vol g]
    · have hm := hmax_good g.1 (hG'_sub_G g.2) (hθg_eq g) (hIg_dist g hθ)
      have hm0 : 0 ≤ M₀ := by dsimp [M₀]; positivity
      exact pow_le_pow_left₀ hm0 hm 2
  have hlhs_int : (G'.card : ℝ) * ((Real.sqrt δ / 10) * M₀ ^ 2) ≤
      ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), Fmax θ := by
    have hbiU_sub : (⋃ g ∈ (Finset.univ : Finset G'), Ig g) ⊆ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
      iUnion₂_subset fun g _ ↦ hIg_sub g
    calc (G'.card : ℝ) * ((Real.sqrt δ / 10) * M₀ ^ 2)
        = ∑ _g : G', (Real.sqrt δ / 10) * M₀ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ ∑ g : G', ∫ θ in Ig g, Fmax θ := Finset.sum_le_sum fun g _ ↦ hIg_int_ge g
      _ = ∫ θ in ⋃ g ∈ (Finset.univ : Finset G'), Ig g, Fmax θ :=
          (integral_biUnion_finset Finset.univ (fun g _ ↦ hIg_meas g)
            (hIg_disj.set_pairwise _) (fun g _ ↦ hF_int.mono_set (hIg_sub g))).symm
      _ ≤ ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), Fmax θ :=
          setIntegral_mono_set hF_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Filter.Eventually.of_forall hbiU_sub)
  have hcord := MeasureTheory.cordoba_kakeya_maximal_l2_le hδt_pos hδt_half hf_memLp
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ₀]; linarith)
  have hlog_le : Real.log (2 / δt) ≤ (1 / 2) * Real.log (2 / δ) := by
    have h2δt : 2 / δt = 1 / Real.sqrt δ := by dsimp [δt]; field_simp [hsq_pos.ne']
    have hsq_inv : (1 / Real.sqrt δ) ^ 2 = 1 / δ := by
      rw [div_pow, one_pow, Real.sq_sqrt hδ₀.le]
    have hlog1 : 2 * Real.log (1 / Real.sqrt δ) = Real.log (1 / δ) := by
      have := Real.log_pow (1 / Real.sqrt δ) 2
      rw [hsq_inv, Nat.cast_ofNat] at this
      exact this.symm
    have hlog2 : Real.log (1 / δ) ≤ Real.log (2 / δ) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hδ₀.le)
    rw [h2δt]; linarith
  have hrhs_bound : ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), Fmax θ ≤
      228 * δ * Real.log (2 / δ) * (Cδ.card : ℝ) := by
    rw [hf_l2] at hcord
    have h1 := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog_le (by norm_num : (0 : ℝ) ≤ 16384))
      (by positivity : 0 ≤ (Cδ.card : ℝ) * (δ / 36)))
    exact hcord.trans (h1.trans (by
      have : (16384 : ℝ) * (1 / 2) / 36 ≤ 228 := by norm_num
      nlinarith [mul_nonneg hδ₀.le (mul_nonneg hlog_pos.le (Nat.cast_nonneg Cδ.card))]))
  have hlhs_bound : (1 / 134369280) * δ * δ ^ (-2 * γ) ≤
      (G'.card : ℝ) * ((Real.sqrt δ / 10) * M₀ ^ 2) := by
    have hM0_sq : M₀ ^ 2 = (1 / 419904) * δ ^ (1 - 2 * γ) := by
      dsimp [M₀]
      rw [mul_pow, ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ₀.le]
      norm_num; ring_nf
    have hrpow_split : δ ^ (1 - 2 * γ) = δ * δ ^ (-2 * γ) := by
      rw [show (1 : ℝ) - 2 * γ = 1 + (-2 * γ) by ring, Real.rpow_add hδ₀, Real.rpow_one]
    have hG_δ : 1 / 8 ≤ (G.card : ℝ) * δ := (div_le_iff₀ hδ₀).mp
      (by simpa [div_mul_eq_div_div] using hgood)
    have hprod1 : (G.card : ℝ) * δ / 40 ≤ (G'.card : ℝ) * (Real.sqrt δ / 10) := by
      have hm := mul_le_mul_of_nonneg_right hG'_card (by positivity : 0 ≤ Real.sqrt δ / 10)
      calc (G.card : ℝ) * δ / 40
          = ((G.card : ℝ) * Real.sqrt δ / 4) * (Real.sqrt δ / 10) := by
              have hd_eq : δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ₀.le).symm
              conv_lhs => rw [hd_eq]
              ring
        _ ≤ (G'.card : ℝ) * (Real.sqrt δ / 10) := hm
    have h18 : (1 / 320 : ℝ) ≤ (G'.card : ℝ) * (Real.sqrt δ / 10) := by linarith
    calc (1 / 134369280) * δ * δ ^ (-2 * γ)
        = (1 / 320) * ((1 / 419904) * (δ * δ ^ (-2 * γ))) := by ring
      _ ≤ ((G'.card : ℝ) * (Real.sqrt δ / 10)) * ((1 / 419904) * (δ * δ ^ (-2 * γ))) :=
          mul_le_mul_of_nonneg_right h18 (by positivity)
      _ = (G'.card : ℝ) * ((Real.sqrt δ / 10) * M₀ ^ 2) := by
          rw [hM0_sq, hrpow_split]; ring
  have hcomb := hlhs_bound.trans (hlhs_int.trans hrhs_bound)
  rw [div_le_iff₀ hlog_pos]
  have hcancel : (1 / 134369280 : ℝ) * δ ^ (-2 * γ) ≤ 228 * Real.log (2 / δ) * (Cδ.card : ℝ) := by
    nlinarith [hcomb, hδ₀]
  have hconst : (1 / 31000000000 : ℝ) ≤ (1 / 134369280) / 228 := by norm_num
  have hdiv : (1 / 134369280 : ℝ) / 228 * δ ^ (-2 * γ) ≤ (Cδ.card : ℝ) * Real.log (2 / δ) := by
    linarith
  exact (mul_le_mul_of_nonneg_right hconst (by positivity)).trans hdiv

end GoodDirectionsBound

end Papers.arxiv_1912_01523

end
