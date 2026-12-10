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

public import Papers.arxiv_1902_03223.ProductContraction
public import PaperLib.Probability.RandomMatrix.GaussianMatrixGram
public import PaperLib.Probability.RandomMatrix.WishartSpectralTail
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian initialization for the drifting power method

Explicit initialization failure bounds for Theorem 20 of arXiv:1902.03223v4.
The canonical standard Gaussian matrix is the raw initialization of the source
algorithm. Its image after orthonormalization has the same column space.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix ENNReal

/-- Square Gaussian minimum-singular-value tail, with an explicit universal
constant. This is the zero-oversampling case of the Wishart spectral tail. -/
theorem gaussian_square_minSingularValue_tail {k : ℕ} (hk : 0 < k) {τ : ℝ}
    (hτ : 0 < τ) :
    (stdGaussianMatrix k k).real
      {G | G.singularValue (k - 1) < 1 / (τ * Real.exp 1 * Real.sqrt k)} ≤ τ⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let ρ : ℝ := 1 / (τ * Real.exp 1 * Real.sqrt (m + 1))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let S : Set (selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) :=
    {V | (V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).PosDef ∧
      wishartMinEigenvalue V < ρ ^ 2}
  have hS : MeasurableSet S :=
    (TauCeti.isOpen_posDefMatrix (m + 1)).measurableSet.inter
      (measurableSet_lt (measurable_wishartMinEigenvalue (m + 1)) measurable_const)
  have hmp : MeasurePreserving (gaussianGram (m := m + 1) (n := m + 1))
      (stdGaussianMatrix (m + 1) (m + 1))
      (nonsingularWishartMeasure (m + 1) (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) :=
    ⟨measurable_gaussianGram _ _, by
      simpa only [Nat.cast_add, Nat.cast_one] using
        map_gaussianGram_stdGaussianMatrix_eq_nonsingular (m := m + 1) (n := m + 1) le_rfl⟩
  have heq : (stdGaussianMatrix (m + 1) (m + 1)).real
      {G | G.singularValue m < ρ} =
      (stdGaussianMatrix (m + 1) (m + 1)).real (gaussianGram ⁻¹' S) := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [ProbabilityTheory.ae_posDef_mul_transpose_stdGaussianMatrix
      (m := m + 1) (n := m + 1) le_rfl] with G hG
    -- Unfold membership in the inverse image of the Wishart eigenvalue event `S`.
    change G.singularValue m < ρ ↔
      (gaussianGram G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).PosDef ∧
      wishartMinEigenvalue (gaussianGram G) < ρ ^ 2
    rw [gaussianGram_coe, ← singularValue_last_sq_eq_wishartMinEigenvalue]
    simp only [hG, true_and]
    exact (sq_lt_sq₀ (G.singularValue_nonneg m) hρ.le).symm
  have htail := measureReal_minEigenvalue_lt_nonsingularWishartMeasure
    (k := m + 1) (p := 0) (by omega) hτ
  simp only [Nat.cast_zero, add_zero, zero_add, Real.rpow_neg_one] at htail
  calc
    _ = (stdGaussianMatrix (m + 1) (m + 1)).real {G | G.singularValue m < ρ} := by
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, ρ]
    _ = (stdGaussianMatrix (m + 1) (m + 1)).real (gaussianGram ⁻¹' S) := heq
    _ = (nonsingularWishartMeasure (m + 1)
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)).real S := by
      rw [Measure.real_def, Measure.real_def, hmp.measure_preimage hS.nullMeasurableSet]
    _ ≤ τ⁻¹ := by simpa only [S, ρ, Nat.cast_add, Nat.cast_one] using htail

/-- Least-singular-value tails are unchanged by a fixed orthonormal signal frame. -/
theorem gaussian_signal_overlap_tail {p k : ℕ} (hk : 0 < k)
    {W : Matrix (Fin p) (Fin k) ℝ} (hW : W.IsOrthonormalCols) {τ : ℝ} (hτ : 0 < τ) :
    (stdGaussianMatrix p k).real
      {G | (Wᵀ * G).singularValue (k - 1) < 1 / (τ * Real.exp 1 * Real.sqrt k)} ≤ τ⁻¹ := by
  have hmp := measurePreserving_transpose_mul_stdGaussianMatrix
    (n := k) (Matrix.isOrthonormalCols_iff.mp hW)
  have hmeas : Measurable fun G : Matrix (Fin k) (Fin k) ℝ ↦
      G.singularValue (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    have hfn : (fun G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ ↦ G.singularValue m) =
        fun G ↦ Real.sqrt (wishartMinEigenvalue (gaussianGram G)) := by
      funext G
      rw [← singularValue_last_sq_eq_wishartMinEigenvalue,
        Real.sqrt_sq (G.singularValue_nonneg m)]
    simpa only [Nat.add_sub_cancel] using hfn.symm ▸
      ((measurable_wishartMinEigenvalue (m + 1)).comp
        (measurable_gaussianGram _ _)).sqrt
  have hS := measurableSet_lt hmeas
    (measurable_const (a := 1 / (τ * Real.exp 1 * Real.sqrt k)))
  calc
    _ = (stdGaussianMatrix k k).real
        {G | G.singularValue (k - 1) < 1 / (τ * Real.exp 1 * Real.sqrt k)} := by
      rw [Measure.real_def, Measure.real_def, ← hmp.measure_preimage hS.nullMeasurableSet]
      rfl
    _ ≤ τ⁻¹ := gaussian_square_minSingularValue_tail hk hτ

/-- The raw Gaussian initializer has norm at most `3 √p` except for an
exponentially small event whenever `k ≤ p`. -/
theorem gaussian_initial_norm_tail {p k : ℕ} (hkp : k ≤ p) :
    (stdGaussianMatrix p k).real {G | 3 * Real.sqrt p < Matrix.spectralNorm G} ≤
      Real.exp (-(p : ℝ) / 2) := by
  have hroots : Real.sqrt k ≤ Real.sqrt p :=
    Real.sqrt_le_sqrt (by exact_mod_cast hkp)
  have hsub : {G : Matrix (Fin p) (Fin k) ℝ | 3 * Real.sqrt p < Matrix.spectralNorm G} ⊆
      {G | Real.sqrt p + Real.sqrt k + Real.sqrt p ≤ Matrix.spectralNorm G} := by
    intro G hG
    -- Read source-event membership as the corresponding spectral-norm inequality.
    change 3 * Real.sqrt p < Matrix.spectralNorm G at hG
    -- Read comparison-event membership as its spectral-norm threshold.
    change Real.sqrt p + Real.sqrt k + Real.sqrt p ≤ Matrix.spectralNorm G
    linarith
  have htail := measureReal_spectralNorm_gt_stdGaussianMatrix_le p k (Real.sqrt_nonneg p)
  rw [Real.sq_sqrt (Nat.cast_nonneg p)] at htail
  exact (measureReal_mono hsub).trans htail

/-- On the two quantitative Gaussian events, the actual initialization ratio is
bounded by `3 e τ √(p k)`, and its denominator is strictly positive. -/
theorem initial_overlap_ratio_bound {p k : ℕ} (hk : 0 < k)
    {N : Matrix (Fin p) (Fin (p - k)) ℝ} (hN : N.IsOrthonormalCols)
    (W G : Matrix (Fin p) (Fin k) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hmin : 1 / (τ * Real.exp 1 * Real.sqrt k) ≤ (Wᵀ * G).singularValue (k - 1))
    (hnorm : Matrix.spectralNorm G ≤ 3 * Real.sqrt p) :
    0 < (Wᵀ * G).singularValue (k - 1) ∧
      Matrix.spectralNorm (Nᵀ * G) / (Wᵀ * G).singularValue (k - 1) ≤
        3 * Real.exp 1 * τ * Real.sqrt ((p : ℝ) * k) := by
  have hkreal : (0 : ℝ) < k := by exact_mod_cast hk
  have hρ : 0 < 1 / (τ * Real.exp 1 * Real.sqrt k) := by positivity
  have hpos := hρ.trans_le hmin
  refine ⟨hpos, ?_⟩
  have hNt : Matrix.spectralNorm Nᵀ ≤ 1 := by
    rw [Matrix.spectralNorm_transpose]
    exact hN.spectralNorm_le_one
  have hnum : Matrix.spectralNorm (Nᵀ * G) ≤ 3 * Real.sqrt p :=
    ((Matrix.spectralNorm_mul_le Nᵀ G).trans
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hNt (Matrix.spectralNorm_nonneg G))).trans hnorm
  calc
    _ ≤ (3 * Real.sqrt p) / (Wᵀ * G).singularValue (k - 1) :=
      div_le_div_of_nonneg_right hnum hpos.le
    _ ≤ (3 * Real.sqrt p) / (1 / (τ * Real.exp 1 * Real.sqrt k)) :=
      div_le_div_of_nonneg_left (by positivity) hρ hmin
    _ = _ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg p)]
      field_simp

/-- Explicit random-initialization error probability for the ratio in Theorem 20.
The frames are arbitrary fixed orthonormal matrices, independent of the raw draw. -/
theorem gaussian_initialization_ratio_failure {p k : ℕ} (hk : 0 < k) (hkp : k ≤ p)
    {N : Matrix (Fin p) (Fin (p - k)) ℝ} {W : Matrix (Fin p) (Fin k) ℝ}
    (hN : N.IsOrthonormalCols) (hW : W.IsOrthonormalCols) {τ : ℝ} (hτ : 0 < τ) :
    (stdGaussianMatrix p k).real
      {G | ¬(0 < (Wᵀ * G).singularValue (k - 1) ∧
        Matrix.spectralNorm (Nᵀ * G) / (Wᵀ * G).singularValue (k - 1) ≤
          3 * Real.exp 1 * τ * Real.sqrt ((p : ℝ) * k))} ≤
      τ⁻¹ + Real.exp (-(p : ℝ) / 2) := by
  have hsub : {G : Matrix (Fin p) (Fin k) ℝ |
      ¬(0 < (Wᵀ * G).singularValue (k - 1) ∧
        Matrix.spectralNorm (Nᵀ * G) / (Wᵀ * G).singularValue (k - 1) ≤
          3 * Real.exp 1 * τ * Real.sqrt ((p : ℝ) * k))} ⊆
      {G | (Wᵀ * G).singularValue (k - 1) < 1 / (τ * Real.exp 1 * Real.sqrt k)} ∪
      {G | 3 * Real.sqrt p < Matrix.spectralNorm G} := by
    intro G hbad
    by_cases hmin : (Wᵀ * G).singularValue (k - 1) < 1 / (τ * Real.exp 1 * Real.sqrt k)
    · exact Or.inl hmin
    by_cases hnorm : 3 * Real.sqrt p < Matrix.spectralNorm G
    · exact Or.inr hnorm
    exact False.elim (hbad (initial_overlap_ratio_bound hk hN W G hτ
      (not_lt.mp hmin) (not_lt.mp hnorm)))
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add (gaussian_signal_overlap_tail hk hW hτ) (gaussian_initial_norm_tail hkp)))

end

end

end Papers.arxiv_1902_03223
