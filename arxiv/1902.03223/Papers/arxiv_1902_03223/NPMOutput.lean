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

public import Papers.arxiv_1902_03223.AlgorithmInitialization
public import Papers.arxiv_1902_03223.IsotropicSignal

import Mathlib.Tactic.FunProp

/-!
# The actual NPM estimator as a measurable Grassmannian-valued random output

The observation history and raw Gaussian matrix are the inputs. The estimator reports the
actual orthogonal projection of the iterative QR algorithm, in the same carrier as minimax risk.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator

theorem npmIterate_isOrthonormalCols_of_pos {p k T : ℕ} (hkp : k ≤ p) (B : ℕ)
    (x : ObservationPath p T) (G : SignalMatrix p k) {L : ℕ} (hL : 0 < L) :
    (npmIterate hkp B x G L).IsOrthonormalCols := by
  cases L with
  | zero => omega
  | succ n => exact npmIterate_succ_isOrthonormalCols hkp B x G n

/-- The orthogonal projection of an actual orthonormal frame is its Gram projector. -/
theorem signalProjection_eq_frameProjection {p k : ℕ} {U : SignalMatrix p k}
    (hU : U.IsOrthonormalCols) :
    signalProjection U = Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (U * Uᵀ) := by
  simpa only [Real.sqrt_one, one_smul] using signalProjection_sqrt_smul hU (by norm_num :
    (0 : ℝ) < 1)

/-- An orthonormal frame gives a genuine rank-`k` orthogonal projector. -/
theorem frameProjection_mem {p k : ℕ} {U : SignalMatrix p k} (hU : U.IsOrthonormalCols) :
    Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (U * Uᵀ) ∈
      projectionGrassmannian (Observation p) k := by
  rw [← signalProjection_eq_frameProjection hU, signalProjection_def]
  apply starProjection_mem_projectionGrassmannian_iff.mpr
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hU.rank_eq_card, Fintype.card_fin]

/-- The actual NPM output, interpreted in the canonical projection Grassmannian. -/
def npmOutput {p k T : ℕ} (hkp : k ≤ p) (B : ℕ) (hL : 0 < T / B)
    (z : ObservationPath p T × SignalMatrix p k) : PrincipalSubspace p k :=
  ⟨Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
    (npmIterate hkp B z.1 z.2 (T / B) * (npmIterate hkp B z.1 z.2 (T / B))ᵀ),
    frameProjection_mem (npmIterate_isOrthonormalCols_of_pos hkp B z.1 z.2 hL)⟩

theorem npmOutput_val {p k T : ℕ} (hkp : k ≤ p) (B : ℕ) (hL : 0 < T / B)
    (z : ObservationPath p T × SignalMatrix p k) :
    (npmOutput hkp B hL z).val = Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
      (npmIterate hkp B z.1 z.2 (T / B) * (npmIterate hkp B z.1 z.2 (T / B))ᵀ) := by rfl

/-- The reported subspace is measurable jointly in the history and its independent initializer. -/
theorem measurable_npmOutput {p k T : ℕ} (hkp : k ≤ p) (B : ℕ) (hL : 0 < T / B) :
    Measurable (npmOutput hkp B hL) := by
  have hQ := measurable_npmIterate (T := T) hkp B (T / B)
  have htranspose : Measurable (fun U : SignalMatrix p k ↦ Uᵀ) :=
    (show Continuous (fun U : SignalMatrix p k ↦ Uᵀ) from
      continuous_matrix fun i j ↦ continuous_apply_apply j i).measurable
  exact (Matrix.continuous_toEuclideanCLM.measurable.comp
    (TauCeti.measurable_matrix_mul.comp (hQ.prodMk (htranspose.comp hQ)))).subtype_mk

/-- The paper's actual subspace error for the NPM estimator. -/
def npmLoss {p k T : ℕ} {δ Γ μ κ : ℝ} (hkp : k ≤ p) (B : ℕ) (hL : 0 < T / B)
    (hδ : 0 < δ) (hT : 0 < T) (θ : PCAParameter p k T δ Γ μ κ)
    (z : ObservationPath p T × SignalMatrix p k) : ℝ :=
  dist (θ.target hδ hT) (npmOutput hkp B hL z)

theorem npmLoss_eq_norm {p k T : ℕ} {δ Γ μ κ : ℝ} (hkp : k ≤ p)
    (B : ℕ) (hL : 0 < T / B) (hδ : 0 < δ) (hT : 0 < T)
    (θ : PCAParameter p k T δ Γ μ κ) (z : ObservationPath p T × SignalMatrix p k) :
    npmLoss hkp B hL hδ hT θ z =
      ‖signalProjection (θ.signal (terminalIndex T hT)) -
        Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
          (npmIterate hkp B z.1 z.2 (T / B) * (npmIterate hkp B z.1 z.2 (T / B))ᵀ)‖ := by
  rw [npmLoss, Subtype.dist_eq, dist_eq_norm, PCAParameter.target_val, npmOutput_val]

theorem measurable_npmLoss {p k T : ℕ} {δ Γ μ κ : ℝ} (hkp : k ≤ p)
    (B : ℕ) (hL : 0 < T / B) (hδ : 0 < δ) (hT : 0 < T)
    (θ : PCAParameter p k T δ Γ μ κ) : Measurable (npmLoss hkp B hL hδ hT θ) :=
  measurable_const.dist (measurable_npmOutput hkp B hL)

/-- The estimator loss is the exact terminal loss used to define the source minimax risk. -/
theorem npmLoss_eq_terminalLoss_toReal {p k T : ℕ} {δ Γ μ κ : ℝ} (hkp : k ≤ p)
    (B : ℕ) (hL : 0 < T / B) (hδ : 0 < δ) (hT : 0 < T)
    (θ : PCAParameter p k T δ Γ μ κ) (z : ObservationPath p T × SignalMatrix p k) :
    npmLoss hkp B hL hδ hT θ z =
      (terminalLoss hT θ (npmOutput hkp B hL z)).toReal := by
  rw [npmLoss_eq_norm, terminalLoss_def, npmOutput_val, ENNReal.toReal_ofReal (norm_nonneg _)]

end

end

end Papers.arxiv_1902_03223
