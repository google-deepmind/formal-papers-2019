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

public import Papers.arxiv_1902_03223.FramePadding
public import Mathlib.Data.Fintype.EquivFin

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A finite packing varying one signal direction

An exponential one-column Stiefel packing is padded by fixed orthogonal
directions. Its separation is in projector operator norm, while its distance
to the anchor has a dimension-free Frobenius bound for the Gaussian KL budget.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

/-- One varying direction and `q` fixed orthogonal directions. -/
def oneDirectionFrame {m : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin 1) ℝ) :
    Matrix (Fin ((1 + m) + q)) (Fin (1 + q)) ℝ :=
  padFrame q (Matrix.stiefelChart M)

theorem oneDirectionFrame_def {m : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin 1) ℝ) :
    oneDirectionFrame q M = padFrame q (Matrix.stiefelChart M) := by rfl

/-- Every clipped chart coordinate stays inside the domain of the actual Stiefel chart. -/
theorem scaledChart_spectral_lt_one {m : ℕ} {M : Matrix (Fin m) (Fin 1) ℝ}
    {ε a : ℝ} (hM : ‖M‖ ≤ ε) (hε : ε ≤ 1 / 4) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    Matrix.spectralNorm (a • M) < 1 := by
  apply lt_of_le_of_lt (Matrix.spectralNorm_le_frobenius_norm _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  have h : a * ‖M‖ ≤ ‖M‖ := mul_le_of_le_one_left (norm_nonneg M) ha1
  linarith

/-- The padded chart consists of genuine orthonormal columns. -/
theorem oneDirectionFrame_scaled_orthonormal {m : ℕ} (q : ℕ)
    {M : Matrix (Fin m) (Fin 1) ℝ} {ε a : ℝ}
    (hM : ‖M‖ ≤ ε) (hε : ε ≤ 1 / 4) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (oneDirectionFrame q (a • M))ᵀ * oneDirectionFrame q (a • M) = 1 := by
  apply padFrame_transpose_mul
  exact Matrix.transpose_mul_stiefelChart_eq_one
    (scaledChart_spectral_lt_one hM hε ha ha1)

/-- The anchor is an orthonormal frame, including when there are no padded directions. -/
theorem oneDirectionFrame_zero_orthonormal (m q : ℕ) :
    (oneDirectionFrame q (0 : Matrix (Fin m) (Fin 1) ℝ))ᵀ *
      oneDirectionFrame (m := m) q 0 = 1 := by
  apply padFrame_transpose_mul
  apply Matrix.transpose_mul_stiefelChart_eq_one
  simp

/-- Every scaled packing frame is at squared Frobenius projector distance at most `2 ε²`. -/
theorem oneDirectionFrame_anchor_bound {m : ℕ} (q : ℕ)
    {M : Matrix (Fin m) (Fin 1) ℝ} {ε a : ℝ}
    (hM : ‖M‖ ≤ ε) (hε : ε ≤ 1 / 4) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ‖oneDirectionFrame q (a • M) * (oneDirectionFrame q (a • M))ᵀ -
      oneDirectionFrame (m := m) q 0 * (oneDirectionFrame (m := m) q 0)ᵀ‖ ^ 2 ≤
      2 * ε ^ 2 := by
  rw [oneDirectionFrame_def, oneDirectionFrame_def, padFrame_projector_frobenius,
    Matrix.frobenius_norm_sq_stiefelChart_sub_anchor
      (scaledChart_spectral_lt_one hM hε ha ha1)]
  have hnorm : ‖a • M‖ ≤ ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (norm_nonneg M) ha1).trans hM
  have hsq := pow_le_pow_left₀ (norm_nonneg (a • M)) hnorm 2
  linarith

/-- A concrete finite family of chart coordinates with exponentially many separated frames. -/
theorem exists_oneDirection_packing (m q : ℕ) (hm : 0 < m)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) :
    ∃ N : ℕ, 2 ^ m ≤ N ∧ ∃ M : Fin N → Matrix (Fin m) (Fin 1) ℝ,
      (∀ i, ‖M i‖ ≤ ε) ∧
      ∀ i j, i ≠ j → (3 / 16 : ℝ) * ε ≤
        Matrix.spectralNorm
          (oneDirectionFrame q (M i) * (oneDirectionFrame q (M i))ᵀ -
            oneDirectionFrame q (M j) * (oneDirectionFrame q (M j))ᵀ) := by
  obtain ⟨S, hcard, hnorm, hsep⟩ :=
    Matrix.exists_finset_stiefel_packing (m := m) (r := 1) hε0 hε hm (by decide)
  let M : Fin S.card → Matrix (Fin m) (Fin 1) ℝ := fun i ↦ (S.equivFin.symm i).val
  refine ⟨S.card, by simpa using hcard, M, ?_, ?_⟩
  · intro i
    exact (hnorm _ (S.equivFin.symm i).property).1
  · intro i j hij
    have hne : M i ≠ M j := by
      intro he
      apply hij
      apply S.equivFin.symm.injective
      exact Subtype.ext he
    have hs := hsep (M i) (S.equivFin.symm i).property
      (M j) (S.equivFin.symm j).property hne
    have hs' : (3 / 16 : ℝ) * ε ≤ Matrix.spectralNorm
        (Matrix.stiefelChart (M i) * (Matrix.stiefelChart (M i))ᵀ -
          Matrix.stiefelChart (M j) * (Matrix.stiefelChart (M j))ᵀ) := by
      simpa using hs
    exact hs'.trans (padFrame_projector_spectral_ge q _ _)

end

end

end Papers.arxiv_1902_03223
