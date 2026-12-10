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

public import Papers.arxiv_1902_03223.PackedFrames
public import Papers.arxiv_1902_03223.RankOnePath
public import Papers.arxiv_1902_03223.TerminalRamp
public import Papers.arxiv_1902_03223.GaussianGeometry

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Gaussian hard paths with an integer terminal window

The paths are built from the clipped ramp and an actual padded one-column
Stiefel chart. Their covariance drift, terminal projection, and full-path
information sum are proved for the statistical model.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius

/-- The explicit padded frame path at the observed integer times. -/
def terminalFramePath {m : ℕ} (q T : ℕ) (duration : ℝ)
    (M : Matrix (Fin m) (Fin 1) ℝ) :
    Fin T → SignalMatrix ((1 + m) + q) (1 + q) :=
  fun t ↦ oneDirectionFrame q (terminalRamp T duration t.val • M)

theorem terminalFramePath_def {m : ℕ} (q T : ℕ) (duration : ℝ)
    (M : Matrix (Fin m) (Fin 1) ℝ) (t : Fin T) :
    terminalFramePath q T duration M t =
      oneDirectionFrame q (terminalRamp T duration t.val • M) := by rfl

/-- The terminal frame has precisely the unscaled packing coordinate. -/
theorem terminalFramePath_terminal {m : ℕ} (q T : ℕ) (hT : 0 < T)
    (duration : ℝ) (M : Matrix (Fin m) (Fin 1) ℝ) :
    terminalFramePath q T duration M (terminalIndex T hT) = oneDirectionFrame q M := by
  rw [terminalFramePath_def, terminalIndex_val]
  rw [terminalRamp_terminal, one_smul]

/-- Every point of the path is a genuine orthonormal frame. -/
theorem terminalFramePath_orthonormal {m : ℕ} (q T : ℕ)
    {duration ε : ℝ} {M : Matrix (Fin m) (Fin 1) ℝ}
    (hd : 0 < duration) (hM : ‖M‖ ≤ ε) (hε : ε ≤ 1 / 4) (t : Fin T) :
    (terminalFramePath q T duration M t).IsOrthonormalCols := by
  apply Matrix.isOrthonormalCols_iff.mpr
  exact oneDirectionFrame_scaled_orthonormal q hM hε
    (terminalRamp_nonneg T duration t.val) (terminalRamp_le_one T hd t.val)

/-- The per-step covariance drift of the constructed signal meets the temporal budget. -/
theorem terminalFramePath_temporal {m : ℕ} (q T : ℕ)
    {duration ε δ Γ μ : ℝ} {M : Matrix (Fin m) (Fin 1) ℝ}
    (hd : 0 < duration) (hM : ‖M‖ ≤ ε) (hε : ε ≤ 1 / 4)
    (hδ : 0 ≤ δ) (hμ : 1 ≤ μ) (hbudget : δ * (6 * ε / duration) ≤ Γ) :
    InTemporalUncertainty δ Γ μ
      (fun t ↦ Real.sqrt δ • terminalFramePath q T duration M t) := by
  apply isotropic_inTemporalUncertainty
    (terminalFramePath_orthonormal q T hd hM hε) (by omega) hδ hμ
  intro t u htu
  have hε0 := (norm_nonneg M).trans hM
  have hpath := rankOne_stiefelChart_projector_lipschitz hM hε
    (terminalRamp_nonneg T duration u.val) (terminalRamp_le_one T hd u.val)
    (terminalRamp_nonneg T duration t.val) (terminalRamp_le_one T hd t.val)
  have hstep := terminalRamp_step T hd u.isLt htu
  have hnorm : Matrix.spectralNorm
      (terminalFramePath q T duration M u * (terminalFramePath q T duration M u)ᵀ -
        terminalFramePath q T duration M t * (terminalFramePath q T duration M t)ᵀ) ≤
        6 * ε / duration := by
    apply (Matrix.spectralNorm_le_frobenius_norm _).trans
    rw [terminalFramePath_def, terminalFramePath_def, oneDirectionFrame_def,
      oneDirectionFrame_def, padFrame_projector_frobenius]
    exact hpath.trans (by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 6 * ε))
  exact (mul_le_mul_of_nonneg_left hnorm hδ).trans hbudget

/-- The constant anchor signal also belongs to the full temporal uncertainty set. -/
theorem anchorFrame_temporal (m q T : ℕ) {δ Γ μ : ℝ}
    (hδ : 0 ≤ δ) (hΓ : 0 ≤ Γ) (hμ : 1 ≤ μ) :
    InTemporalUncertainty δ Γ μ
      (fun _ : Fin T ↦ Real.sqrt δ • oneDirectionFrame q
        (0 : Matrix (Fin m) (Fin 1) ℝ)) := by
  apply isotropic_inTemporalUncertainty
    (fun _ ↦ Matrix.isOrthonormalCols_iff.mpr (oneDirectionFrame_zero_orthonormal m q))
    (by omega) hδ hμ
  intro t u htu
  simpa using hΓ

/-- The actual full-path projector information sum retains the ceiling correction. -/
theorem terminalFramePath_anchor_sum_le {m : ℕ} (q T : ℕ)
    {duration ε : ℝ} {M : Matrix (Fin m) (Fin 1) ℝ}
    (hd : 0 < duration) (hM : ‖M‖ ≤ ε) (hε : ε ≤ 1 / 4) :
    (∑ t : Fin T,
      ‖terminalFramePath q T duration M t * (terminalFramePath q T duration M t)ᵀ -
        oneDirectionFrame q (0 : Matrix (Fin m) (Fin 1) ℝ) *
          (oneDirectionFrame q (0 : Matrix (Fin m) (Fin 1) ℝ))ᵀ‖ ^ 2) ≤
      min (T : ℝ) (duration + 1) * (2 * ε ^ 2) := by
  let f : ℕ → ℝ := fun t ↦
    ‖oneDirectionFrame q (terminalRamp T duration t • M) *
        (oneDirectionFrame q (terminalRamp T duration t • M))ᵀ -
      oneDirectionFrame q (0 : Matrix (Fin m) (Fin 1) ℝ) *
        (oneDirectionFrame q (0 : Matrix (Fin m) (Fin 1) ℝ))ᵀ‖ ^ 2
  -- Express each scalar summand as `f` evaluated at the natural value of its Fin index.
  change (∑ t : Fin T, f t.val) ≤ _
  rw [Fin.sum_univ_eq_sum_range]
  apply fullPath_sum_le T hd.le (by positivity) f
  · intro t ht
    simp [f, terminalRamp_eq_zero T hd ht]
  · intro t ht
    exact oneDirectionFrame_anchor_bound q hM hε
      (terminalRamp_nonneg T duration t) (terminalRamp_le_one T hd t)

/-- The signal projection distance is the actual matrix projector distance. -/
theorem isotropic_projection_distance {p k : ℕ} {U V : SignalMatrix p k}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) {δ : ℝ} (hδ : 0 < δ) :
    ‖signalProjection (Real.sqrt δ • U) - signalProjection (Real.sqrt δ • V)‖ =
      Matrix.spectralNorm (U * Uᵀ - V * Vᵀ) := by
  rw [signalProjection_sqrt_smul hU hδ, signalProjection_sqrt_smul hV hδ,
    ← map_sub, Matrix.spectralNorm_def]
  congr 1

end

end

end Papers.arxiv_1902_03223
