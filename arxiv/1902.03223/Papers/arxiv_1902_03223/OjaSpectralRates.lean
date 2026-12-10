module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Minchan Jeong, Apurv
   Shukla, Se-Young Yun, "Robust Streaming PCA", arXiv:1902.03223 (v4),
   https://arxiv.org/abs/1902.03223. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Minchan Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_1902_03223.OjaTrajectory
public import Mathlib.Algebra.Ring.GeomSum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite spectral parameters for Oja's method

The true powered gap is bounded without replacing powers by exponentials. An
explicit finite block threshold realizes the source's strict asymptotic gap
condition `δ > log (29/17)`.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

/-- The powered noise eigenvalue is positive for every finite block size. -/
theorem ojaNoiseLevel_pos (B : ℕ) (σ : ℝ) : 0 < ojaNoiseLevel B σ := by
  rw [ojaNoiseLevel_def]
  exact pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sq_nonneg σ)
    (Nat.cast_nonneg B))) B

/-- The powered noise eigenvalue is bounded by its exponential limit. -/
theorem ojaNoiseLevel_le_exp {B : ℕ} (hB : 0 < B) (σ : ℝ) :
    ojaNoiseLevel B σ ≤ Real.exp (σ ^ 2) := by
  rw [ojaNoiseLevel_def]
  exact near_identity_growth_le_exp hB (sq_nonneg σ)

/-- Exact finite lower and upper bounds on the genuine powered signal/noise gap. -/
theorem ojaSpectralGap_bounds {B : ℕ} (hB : 0 < B) {δ σ : ℝ} (hδ : 0 ≤ δ) :
    δ ≤ ojaSpectralGap B δ σ ∧
      ojaSpectralGap B δ σ ≤ δ * Real.exp (δ + σ ^ 2) := by
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  let u : ℝ := 1 + (δ + σ ^ 2) / B
  let v : ℝ := 1 + σ ^ 2 / B
  have hu : 1 ≤ u := le_add_of_nonneg_right (div_nonneg (add_nonneg hδ (sq_nonneg σ)) hBR.le)
  have hv : 1 ≤ v := le_add_of_nonneg_right (div_nonneg (sq_nonneg σ) hBR.le)
  have hvu : v ≤ u := by
    dsimp only [u, v]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) hBR.le)
  have hdiff : u - v = δ / B := by dsimp only [u, v]; ring
  have hgeom := geom_sum₂_mul u v B
  rw [hdiff] at hgeom
  have hlow : (B : ℝ) ≤ ∑ i ∈ Finset.range B, u ^ i * v ^ (B - 1 - i) := by
    calc
      _ = ∑ _i ∈ Finset.range B, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
        have hui : (1 : ℝ) ≤ u ^ i := one_le_pow₀ hu
        have hvi : (1 : ℝ) ≤ v ^ (B - 1 - i) := one_le_pow₀ hv
        exact hui.trans (le_mul_of_one_le_right (zero_le_one.trans hui) hvi)
  have hupexp : u ^ B ≤ Real.exp (δ + σ ^ 2) :=
    near_identity_growth_le_exp hB (add_nonneg hδ (sq_nonneg σ))
  have hhigh : (∑ i ∈ Finset.range B, u ^ i * v ^ (B - 1 - i)) ≤
      (B : ℝ) * Real.exp (δ + σ ^ 2) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range B, Real.exp (δ + σ ^ 2) := by
        apply Finset.sum_le_sum
        intro i hi
        have hiB := Finset.mem_range.mp hi
        calc
          _ ≤ u ^ i * u ^ (B - 1 - i) := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (zero_le_one.trans hv) hvu _) (pow_nonneg (zero_le_one.trans hu) _)
          _ = u ^ (B - 1) := by rw [← pow_add]; congr 1; omega
          _ ≤ u ^ B := pow_le_pow_right₀ hu (by omega)
          _ ≤ _ := hupexp
      _ = _ := by simp
  rw [ojaSpectralGap_def, ojaNoiseLevel_def]
  -- Express the powered signal and noise eigenvalues through the local bases `u`, `v`.
  change δ ≤ u ^ B - v ^ B ∧ u ^ B - v ^ B ≤ δ * Real.exp (δ + σ ^ 2)
  constructor
  · calc
      _ = (B : ℝ) * (δ / B) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hlow (div_nonneg hδ hBR.le)
      _ = _ := hgeom
  · calc
      _ = (∑ i ∈ Finset.range B, u ^ i * v ^ (B - 1 - i)) * (δ / B) := hgeom.symm
      _ ≤ ((B : ℝ) * Real.exp (δ + σ ^ 2)) * (δ / B) :=
        mul_le_mul_of_nonneg_right hhigh (div_nonneg hδ hBR.le)
      _ = _ := by field_simp

/-- A positive signal gap stays positive at every nonempty finite block size. -/
theorem ojaSpectralGap_pos {B : ℕ} (hB : 0 < B) {δ σ : ℝ} (hδ : 0 < δ) :
    0 < ojaSpectralGap B δ σ := by
  obtain ⟨hlower, _⟩ := ojaSpectralGap_bounds hB hδ.le
  exact hδ.trans_le hlower

/-- An explicit finite threshold achieves any strictly smaller exponential signal/noise
ratio. This proves the needed finite-block statement rather than assuming its limit. -/
theorem ojaSpectralGap_noise_ratio {B : ℕ} (hB : 0 < B) {δ σ r : ℝ}
    (hr : 1 < r) (hδ : Real.log r < δ)
    (hsize : Real.log r * (δ + σ ^ 2) / (δ - Real.log r) ≤ (B : ℝ)) :
    (r - 1) * ojaNoiseLevel B σ ≤ ojaSpectralGap B δ σ := by
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hlog : 0 < Real.log r := Real.log_pos hr
  have hδ0 : 0 < δ := hlog.trans hδ
  have hden0 : 0 < (B : ℝ) + σ ^ 2 := add_pos_of_pos_of_nonneg hBR (sq_nonneg σ)
  have hden1 : 0 < (B : ℝ) + σ ^ 2 + δ := add_pos hden0 hδ0
  let q : ℝ := 1 + δ / ((B : ℝ) + σ ^ 2)
  have hq0 : 0 < q := add_pos zero_lt_one (div_pos hδ0 hden0)
  have hlogq : δ / ((B : ℝ) + σ ^ 2 + δ) ≤ Real.log q := by
    calc
      _ = 1 - q⁻¹ := by
        dsimp only [q]
        field_simp
        ring
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos hq0
  have hprod := (div_le_iff₀ (sub_pos.mpr hδ)).mp hsize
  have hlogratio : Real.log r ≤ (B : ℝ) * Real.log q := by
    calc
      _ ≤ (B : ℝ) * δ / ((B : ℝ) + σ ^ 2 + δ) :=
        (le_div_iff₀ hden1).mpr (by nlinarith [hprod])
      _ = (B : ℝ) * (δ / ((B : ℝ) + σ ^ 2 + δ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogq hBR.le
  have hratio : r ≤ q ^ B := by
    apply (Real.log_le_log_iff hr0 (pow_pos hq0 B)).mp
    simpa only [Real.log_pow] using hlogratio
  have hbase : 1 + (δ + σ ^ 2) / (B : ℝ) = q * (1 + σ ^ 2 / (B : ℝ)) := by
    dsimp only [q]
    field_simp
    ring
  have hn : 0 ≤ (1 + σ ^ 2 / (B : ℝ)) ^ B := by positivity
  have hmul := mul_le_mul_of_nonneg_right hratio hn
  rw [ojaSpectralGap_def, ojaNoiseLevel_def, hbase, mul_pow]
  nlinarith

/-- The paper's strict spectral condition has this explicit finite-block threshold. -/
theorem ojaSpectralGap_gap_noise {B : ℕ} (hB : 0 < B) {δ σ : ℝ}
    (hδ : Real.log (29 / 17 : ℝ) < δ)
    (hsize : Real.log (29 / 17 : ℝ) * (δ + σ ^ 2) /
      (δ - Real.log (29 / 17 : ℝ)) ≤ (B : ℝ)) :
    (12 / 17 : ℝ) * ojaNoiseLevel B σ ≤ ojaSpectralGap B δ σ := by
  have h := ojaSpectralGap_noise_ratio hB (by norm_num : (1 : ℝ) < 29 / 17) hδ hsize
  norm_num at h ⊢
  exact h

end

end

end Papers.arxiv_1902_03223
