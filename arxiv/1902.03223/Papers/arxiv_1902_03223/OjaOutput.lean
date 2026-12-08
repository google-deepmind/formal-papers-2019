module

/-
Copyright (c) 2026 Minchan Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Minchan Jeong, Apurv
   Shukla, Se-Young Yun, "Robust Streaming PCA", arXiv:1902.03223 (v4),
   https://arxiv.org/abs/1902.03223. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_03223.NPMOutput
public import Papers.arxiv_1902_03223.OjaGrouping
import TauCeti.Analysis.InnerProductSpace.Projection.Gap

/-!
# Oja's actual measurable subspace output

The per-observation QR iterate is interpreted in the same canonical rank-k
projection Grassmannian as the source's minimax problem. Its loss is exactly the
terminal operator-norm subspace error under the joint observation/init law.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory
open scoped Matrix

/-- The actual terminal Oja output as a point of the canonical Grassmannian. -/
def ojaOutput {p k T : ℕ} (hkp : k ≤ p) (B : ℕ) (hT : 0 < T)
    (z : ObservationPath p T × SignalMatrix p k) : PrincipalSubspace p k :=
  ⟨Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
    (ojaIterate hkp (B : ℝ)⁻¹ z.1 z.2 T * (ojaIterate hkp (B : ℝ)⁻¹ z.1 z.2 T)ᵀ),
    frameProjection_mem (ojaIterate_isOrthonormalCols_of_pos hkp _ z.1 z.2 hT)⟩

theorem ojaOutput_val {p k T : ℕ} (hkp : k ≤ p) (B : ℕ) (hT : 0 < T)
    (z : ObservationPath p T × SignalMatrix p k) :
    (ojaOutput hkp B hT z).val = Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
      (ojaIterate hkp (B : ℝ)⁻¹ z.1 z.2 T *
        (ojaIterate hkp (B : ℝ)⁻¹ z.1 z.2 T)ᵀ) := by rfl

/-- Joint measurability of the implemented subspace-valued Oja estimator. -/
theorem measurable_ojaOutput {p k T : ℕ} (hkp : k ≤ p) (B : ℕ) (hT : 0 < T) :
    Measurable (ojaOutput hkp B hT) := by
  have hQ := measurable_ojaIterate (T := T) hkp (B : ℝ)⁻¹ T
  have htranspose : Measurable (fun U : SignalMatrix p k ↦ Uᵀ) :=
    (show Continuous (fun U : SignalMatrix p k ↦ Uᵀ) from
      continuous_matrix fun i j ↦ continuous_apply_apply j i).measurable
  exact (Matrix.continuous_toEuclideanCLM.measurable.comp
    (TauCeti.measurable_matrix_mul.comp (hQ.prodMk (htranspose.comp hQ)))).subtype_mk

/-- Actual Oja subspace error against the terminal full-model signal. -/
def ojaLoss {p k T : ℕ} {δ Γ μ κ : ℝ} (hkp : k ≤ p) (B : ℕ)
    (hδ : 0 < δ) (hT : 0 < T) (θ : PCAParameter p k T δ Γ μ κ)
    (z : ObservationPath p T × SignalMatrix p k) : ℝ :=
  dist (θ.target hδ hT) (ojaOutput hkp B hT z)

theorem ojaLoss_eq_norm {p k T : ℕ} {δ Γ μ κ : ℝ} (hkp : k ≤ p)
    (B : ℕ) (hδ : 0 < δ) (hT : 0 < T) (θ : PCAParameter p k T δ Γ μ κ)
    (z : ObservationPath p T × SignalMatrix p k) :
    ojaLoss hkp B hδ hT θ z =
      ‖signalProjection (θ.signal (terminalIndex T hT)) -
        Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
          (ojaIterate hkp (B : ℝ)⁻¹ z.1 z.2 T *
            (ojaIterate hkp (B : ℝ)⁻¹ z.1 z.2 T)ᵀ)‖ := by
  rw [ojaLoss, Subtype.dist_eq, dist_eq_norm, PCAParameter.target_val, ojaOutput_val]

theorem measurable_ojaLoss {p k T : ℕ} {δ Γ μ κ : ℝ} (hkp : k ≤ p)
    (B : ℕ) (hδ : 0 < δ) (hT : 0 < T) (θ : PCAParameter p k T δ Γ μ κ) :
    Measurable (ojaLoss hkp B hδ hT θ) :=
  measurable_const.dist (measurable_ojaOutput hkp B hT)

/-- This is exactly the terminal loss defining the statistical estimation problem. -/
theorem ojaLoss_eq_terminalLoss_toReal {p k T : ℕ} {δ Γ μ κ : ℝ} (hkp : k ≤ p)
    (B : ℕ) (hδ : 0 < δ) (hT : 0 < T) (θ : PCAParameter p k T δ Γ μ κ)
    (z : ObservationPath p T × SignalMatrix p k) :
    ojaLoss hkp B hδ hT θ z = (terminalLoss hT θ (ojaOutput hkp B hT z)).toReal := by
  rw [ojaLoss_eq_norm, terminalLoss_def, ojaOutput_val,
    ENNReal.toReal_ofReal (norm_nonneg _)]

/-- The canonical subspace loss is nonnegative. -/
theorem ojaLoss_nonneg {p k T : ℕ} {δ Γ μ κ : ℝ} (hkp : k ≤ p)
    (B : ℕ) (hδ : 0 < δ) (hT : 0 < T) (θ : PCAParameter p k T δ Γ μ κ)
    (z : ObservationPath p T × SignalMatrix p k) : 0 ≤ ojaLoss hkp B hδ hT θ z := by
  rw [ojaLoss_eq_norm]
  exact norm_nonneg _

/-- Every execution reports a subspace, so the source's operator-norm error is
at most one, including the probability-zero singular initialization branch. -/
theorem ojaLoss_le_one {p k T : ℕ} {δ Γ μ κ : ℝ} (hkp : k ≤ p)
    (B : ℕ) (hδ : 0 < δ) (hT : 0 < T) (θ : PCAParameter p k T δ Γ μ κ)
    (z : ObservationPath p T × SignalMatrix p k) : ojaLoss hkp B hδ hT θ z ≤ 1 := by
  have hQ := ojaIterate_isOrthonormalCols_of_pos hkp (B : ℝ)⁻¹ z.1 z.2 hT
  rw [ojaLoss_eq_norm, ← signalProjection_eq_frameProjection hQ,
    signalProjection_def, signalProjection_def, ← Submodule.projectionGap_def]
  exact Submodule.projectionGap_le_one _ _

end

end

end Papers.arxiv_1902_03223
