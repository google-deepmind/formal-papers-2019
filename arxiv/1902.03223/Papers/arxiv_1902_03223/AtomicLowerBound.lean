/-
Copyright (c) 2026 Minchan Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1902_03223.AtomicObservation
public import Papers.arxiv_1902_03223.CoordinateRotation
public import Papers.arxiv_1902_03223.IsotropicSignal
public import Papers.arxiv_1902_03223.LowerBoundRates

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Minchan Jeong, Apurv
   Shukla, Se-Young Yun, "Robust Streaming PCA", arXiv:1902.03223 (v4),
   https://arxiv.org/abs/1902.03223. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# The short-window lower bound with atomic standardized noise

This module instantiates the two-point risk inequality with genuine admissible PCA paths and
their covariance-square-root sampling laws. Only the last signal changes, by a rotation in one
coordinate plane. The i.i.d. three-point noise vanishes on that plane with probability `1/4`,
so even randomized estimators have worst-case expected projector error at least `g / 8`.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory Statistics.MinimaxBounds
open scoped ENNReal Matrix Matrix.Norms.L2Operator

/-- The exact covariance-square-root observation maps agree on the common two-coordinate
zero event, for the two explicitly constructed frames. -/
theorem coordinateFrame_observationMap_eq {p k : ℕ} (e : Fin k ↪ Fin p)
    (a : Fin k) (b : Fin p) (houtside : ∀ j, e j ≠ b) (c g : ℝ)
    (hunit : c ^ 2 + g ^ 2 = 1) {δ : ℝ} (hδ : 0 ≤ δ) (σ : ℝ)
    (z : Observation p) (ha : z (e a) = 0) (hb : z b = 0) :
    observationMap (Real.sqrt δ • coordinateFrame e) σ z =
      observationMap (Real.sqrt δ • rotatedCoordinateFrame e a b c g) σ z := by
  rw [observationMap_def, observationMap_def,
    isotropic_observationCovariance_sqrt (coordinateFrame_isOrthonormalCols e) hδ,
    isotropic_observationCovariance_sqrt
      (rotatedCoordinateFrame_isOrthonormalCols e a b houtside c g hunit) hδ]
  simp only [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [coordinateFrame_projector_mulVec_eq e a b houtside c g hunit z.ofLp ha hb]

/-- Two actual i.i.d.-noise PCA parameters whose terminal projectors are separated by `g`
and whose full observation laws contain a common submeasure of mass one quarter. -/
theorem exists_atomic_pca_pair {p k T : ℕ} (hk : 0 < k) (hkp : k < p) (hT : 0 < T)
    {δ Γ μ κ g : ℝ} (hδ : 0 < δ) (hμ : 1 ≤ μ)
    (hκ : 0 < κ) (hκsq : 2 ≤ κ ^ 2) (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hdrift : δ * g ≤ Γ) (σ : ℝ) :
    ∃ θ₀ θ₁ : IidPCAParameter p k T δ Γ μ κ,
      ∃ ν : Measure (ObservationPath p T),
        ν ≤ θ₀.1.law σ ∧ ν ≤ θ₁.1.law σ ∧ ν Set.univ = (1 / 4 : ℝ≥0∞) ∧
        edist (θ₀.1.target hδ hT) (θ₁.1.target hδ hT) = ENNReal.ofReal g := by
  let e : Fin k ↪ Fin p := Fin.castLEEmb hkp.le
  let a : Fin k := ⟨0, hk⟩
  let b : Fin p := ⟨k, hkp⟩
  have houtside (j : Fin k) : e j ≠ b := by
    intro hj
    have hval := congrArg Fin.val hj
    change j.val = k at hval
    exact (Nat.ne_of_lt j.isLt) hval
  let c : ℝ := Real.sqrt (1 - g ^ 2)
  have hunit : c ^ 2 + g ^ 2 = 1 := by
    have hsq : 0 ≤ 1 - g ^ 2 := by nlinarith
    rw [show c ^ 2 = 1 - g ^ 2 from Real.sq_sqrt hsq]
    linarith
  let U₀ := coordinateFrame e
  let U₁ := rotatedCoordinateFrame e a b c g
  have hU₀ : U₀.IsOrthonormalCols := coordinateFrame_isOrthonormalCols e
  have hU₁ : U₁.IsOrthonormalCols :=
    rotatedCoordinateFrame_isOrthonormalCols e a b houtside c g hunit
  have hdist : Matrix.spectralNorm (U₀ * U₀ᵀ - U₁ * U₁ᵀ) = g :=
    coordinateFrame_projector_distance e a b houtside c g hunit hg
  have hdist' : Matrix.spectralNorm (U₁ * U₁ᵀ - U₀ * U₀ᵀ) = g := by
    rw [← neg_sub (U₀ * U₀ᵀ) (U₁ * U₁ᵀ), Matrix.spectralNorm_neg, hdist]
  have hΓ : 0 ≤ Γ := (mul_nonneg hδ.le hg).trans hdrift
  let τ := terminalIndex T hT
  let F₀ : Fin T → SignalMatrix p k := fun _ ↦ U₀
  let F₁ : Fin T → SignalMatrix p k := fun t ↦ if t = τ then U₁ else U₀
  have hF₀ : InTemporalUncertainty δ Γ μ (fun t ↦ Real.sqrt δ • F₀ t) := by
    apply isotropic_inTemporalUncertainty (fun _ ↦ hU₀) hk hδ.le hμ
    intro t u _
    simpa [F₀, Matrix.spectralNorm_eq_l2OpNorm] using hΓ
  have hF₁ : InTemporalUncertainty δ Γ μ (fun t ↦ Real.sqrt δ • F₁ t) := by
    apply isotropic_inTemporalUncertainty
      (fun t ↦ by
        by_cases ht : t = τ
        · simpa only [F₁, ite_eq_left ht] using hU₁
        · simpa only [F₁, ite_eq_right ht] using hU₀) hk hδ.le hμ
    intro t u _
    by_cases ht : t = τ <;> by_cases hu : u = τ
    · simpa [F₁, ht, hu, Matrix.spectralNorm_eq_l2OpNorm] using hΓ
    · simpa [F₁, ht, hu, hdist] using hdrift
    · simpa [F₁, ht, hu, hdist'] using hdrift
    · simpa [F₁, ht, hu, Matrix.spectralNorm_eq_l2OpNorm] using hΓ
  let θ₀ : PCAParameter p k T δ Γ μ κ :=
    ⟨fun t ↦ Real.sqrt δ • F₀ t, hF₀, fun _ _ ↦ atomicCoordinateNoise κ hκ hκsq⟩
  let θ₁ : PCAParameter p k T δ Γ μ κ :=
    ⟨fun t ↦ Real.sqrt δ • F₁ t, hF₁, fun _ _ ↦ atomicCoordinateNoise κ hκ hκsq⟩
  have hnoise₀ : HasCommonCoordinateLaw θ₀ := by
    rw [hasCommonCoordinateLaw_iff]
    exact ⟨atomicCoordinateNoise κ hκ hκsq, fun _ _ ↦ rfl⟩
  have hnoise₁ : HasCommonCoordinateLaw θ₁ := by
    rw [hasCommonCoordinateLaw_iff]
    exact ⟨atomicCoordinateNoise κ hκ hκsq, fun _ _ ↦ rfl⟩
  obtain ⟨ν, hν₀, hν₁, hmass⟩ := atomic_path_common_submeasure hκ hκsq
    θ₀.signal θ₁.signal σ τ (e a) b (houtside a)
    (by intro u hu; simp [θ₀, θ₁, F₀, F₁, hu])
    (by
      intro z hza hzb
      simpa [θ₀, θ₁, F₀, F₁, U₀, U₁] using
        coordinateFrame_observationMap_eq e a b houtside c g hunit hδ.le σ z hza hzb)
  refine ⟨⟨θ₀, hnoise₀⟩, ⟨θ₁, hnoise₁⟩, ν, ?_, ?_, hmass, ?_⟩
  · simpa only [PCAParameter.law_def, θ₀] using hν₀
  · simpa only [PCAParameter.law_def, θ₁] using hν₁
  · rw [edist_dist, Subtype.dist_eq, dist_eq_norm, PCAParameter.target_val,
      PCAParameter.target_val]
    simp only [θ₀, θ₁, F₀, F₁, τ, ite_true]
    rw [signalProjection_sqrt_smul hU₀ hδ, signalProjection_sqrt_smul hU₁ hδ,
      ← map_sub, Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.spectralNorm_eq_l2OpNorm, hdist]

/-- A common quarter of two i.i.d. observation laws forces a lower bound for the actual
randomized PCA minimax risk, measured in the canonical projection Grassmannian. -/
theorem eighth_edist_le_iidPcaMinimaxRisk_of_common_quarter {p k T : ℕ}
    {δ Γ μ κ σ : ℝ} (hδ : 0 < δ) (hT : 0 < T)
    (θ₀ θ₁ : IidPCAParameter p k T δ Γ μ κ) (ν : Measure (ObservationPath p T))
    (hν₀ : ν ≤ θ₀.1.law σ) (hν₁ : ν ≤ θ₁.1.law σ)
    (hmass : ν Set.univ = (1 / 4 : ℝ≥0∞)) :
    (1 / 8 : ℝ≥0∞) * edist (θ₀.1.target hδ hT) (θ₁.1.target hδ hT) ≤
      iidPcaMinimaxRisk p k T δ Γ μ κ σ hT := by
  rw [iidPcaMinimaxRisk_def, randomizedMinimaxRisk_def]
  refine le_iInf₂ fun K hK ↦ ?_
  let : IsMarkovKernel K := hK
  have hrisk (θ : IidPCAParameter p k T δ Γ μ κ) :
      (∫⁻ x, ∫⁻ Q, edist (θ.1.target hδ hT) Q ∂K x ∂θ.1.law σ) =
        randomizedRisk (fun η : IidPCAParameter p k T δ Γ μ κ ↦ η.1.law σ)
          (fun η ↦ terminalLoss hT η.1) K θ := by
    symm
    rw [randomizedRisk_def,
      Measure.lintegral_bind K.aemeasurable (measurable_terminalLoss hT θ.1).aemeasurable]
    simp_rw [terminalLoss_eq_edist hT hδ θ.1]
  have hbound := eighth_edist_le_max_risk_of_common_quarter
    (θ₀.1.law σ) (θ₁.1.law σ) ν hν₀ hν₁ hmass K
    (θ₀.1.target hδ hT) (θ₁.1.target hδ hT)
  rw [hrisk θ₀, hrisk θ₁] at hbound
  exact hbound.trans (max_le (le_iSup _ θ₀) (le_iSup _ θ₁))

/-- The atomic two-path experiment proves a universal `g / 8` lower bound with no noise-floor
assumption, already over the source's i.i.d. standardized-noise subclass. -/
theorem atomic_iidPcaMinimaxRisk_lower_bound {p k T : ℕ}
    (hk : 0 < k) (hkp : k < p) (hT : 0 < T) {δ Γ μ κ g : ℝ}
    (hδ : 0 < δ) (hμ : 1 ≤ μ) (hκ : 0 < κ) (hκsq : 2 ≤ κ ^ 2)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hdrift : δ * g ≤ Γ) (σ : ℝ) :
    ENNReal.ofReal (g / 8) ≤ iidPcaMinimaxRisk p k T δ Γ μ κ σ hT := by
  obtain ⟨θ₀, θ₁, ν, hν₀, hν₁, hmass, hsep⟩ :=
    exists_atomic_pca_pair hk hkp hT hδ hμ hκ hκsq hg hg1 hdrift σ
  have hbound := eighth_edist_le_iidPcaMinimaxRisk_of_common_quarter
    hδ hT θ₀ θ₁ ν hν₀ hν₁ hmass
  rw [hsep] at hbound
  have hconstant : ENNReal.ofReal (g / 8) = (1 / 8 : ℝ≥0∞) * ENNReal.ofReal g := by
    rw [div_eq_mul_inv, mul_comm, ENNReal.ofReal_mul (by norm_num)]
    congr 1
    apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
    norm_num [ENNReal.toReal_inv]
  rw [hconstant]
  exact hbound

/-- The same concrete two-path lower bound also holds for the broader independently
standardized-noise class. -/
theorem atomic_pcaMinimaxRisk_lower_bound {p k T : ℕ}
    (hk : 0 < k) (hkp : k < p) (hT : 0 < T) {δ Γ μ κ g : ℝ}
    (hδ : 0 < δ) (hμ : 1 ≤ μ) (hκ : 0 < κ) (hκsq : 2 ≤ κ ^ 2)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hdrift : δ * g ≤ Γ) (σ : ℝ) :
    ENNReal.ofReal (g / 8) ≤ pcaMinimaxRisk p k T δ Γ μ κ σ hT :=
  (atomic_iidPcaMinimaxRisk_lower_bound hk hkp hT hδ hμ hκ hκsq hg hg1 hdrift σ).trans
    (iidPcaMinimaxRisk_le p k T δ Γ μ κ σ hT)

/-- The short-window regime `b ≤ g²` supplies the full saturated rate, with the explicit
universal constant `1/16`, by the actual atomic statistical lower bound. -/
theorem atomic_shortWindow_iid_rate {p k T : ℕ}
    (hk : 0 < k) (hkp : k < p) (hT : 0 < T) {δ Γ μ κ g b : ℝ}
    (hδ : 0 < δ) (hμ : 1 ≤ μ) (hκ : 0 < κ) (hκsq : 2 ≤ κ ^ 2)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hdrift : δ * g ≤ Γ)
    (hb : 0 ≤ b) (hregime : b ≤ g ^ 2) (σ : ℝ) :
    ENNReal.ofReal (lowerBoundRate T g b / 16) ≤
      iidPcaMinimaxRisk p k T δ Γ μ κ σ hT :=
  (ENNReal.ofReal_le_ofReal (shortWindow_rate_comparison T hT hg hb hregime)).trans
    (atomic_iidPcaMinimaxRisk_lower_bound hk hkp hT hδ hμ hκ hκsq hg hg1 hdrift σ)

/-- The source-parameter form of the complete short-window branch of Theorem 1. The noise
budget is the paper's `p σ² (σ² + δ) / δ²`, and the drift ratio is `Γ / δ`. -/
theorem theoremOne_shortWindow_iid {p k T : ℕ}
    (hk : 0 < k) (hkp : k < p) (hT : 0 < T) {δ Γ μ κ σ : ℝ}
    (hδ : 0 < δ) (hΓ : 0 ≤ Γ) (hΓδ : Γ ≤ δ) (hμ : 1 ≤ μ)
    (hκ : 0 < κ) (hκsq : 2 ≤ κ ^ 2)
    (hregime : (p : ℝ) * σ ^ 2 * (σ ^ 2 + δ) / δ ^ 2 ≤ (Γ / δ) ^ 2) :
    ENNReal.ofReal
      (lowerBoundRate T (Γ / δ) ((p : ℝ) * σ ^ 2 * (σ ^ 2 + δ) / δ ^ 2) / 16) ≤
        iidPcaMinimaxRisk p k T δ Γ μ κ σ hT := by
  have hg : 0 ≤ Γ / δ := div_nonneg hΓ hδ.le
  have hg1 : Γ / δ ≤ 1 := (div_le_one hδ).mpr hΓδ
  have hdrift : δ * (Γ / δ) ≤ Γ := by
    rw [mul_comm δ, div_mul_cancel₀ Γ hδ.ne']
  have hb : 0 ≤ (p : ℝ) * σ ^ 2 * (σ ^ 2 + δ) / δ ^ 2 :=
    div_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg σ))
        (add_nonneg (sq_nonneg σ) hδ.le)) (sq_nonneg δ)
  exact atomic_shortWindow_iid_rate hk hkp hT hδ hμ hκ hκsq hg hg1 hdrift hb hregime σ

/-- The complete short-window rate remains valid when the adversary is allowed all
independent standardized-coordinate laws from the stated sub-Gaussian class. -/
theorem theoremOne_shortWindow {p k T : ℕ}
    (hk : 0 < k) (hkp : k < p) (hT : 0 < T) {δ Γ μ κ σ : ℝ}
    (hδ : 0 < δ) (hΓ : 0 ≤ Γ) (hΓδ : Γ ≤ δ) (hμ : 1 ≤ μ)
    (hκ : 0 < κ) (hκsq : 2 ≤ κ ^ 2)
    (hregime : (p : ℝ) * σ ^ 2 * (σ ^ 2 + δ) / δ ^ 2 ≤ (Γ / δ) ^ 2) :
    ENNReal.ofReal
      (lowerBoundRate T (Γ / δ) ((p : ℝ) * σ ^ 2 * (σ ^ 2 + δ) / δ ^ 2) / 16) ≤
        pcaMinimaxRisk p k T δ Γ μ κ σ hT :=
  (theoremOne_shortWindow_iid hk hkp hT hδ hΓ hΓδ hμ hκ hκsq hregime).trans
    (iidPcaMinimaxRisk_le p k T δ Γ μ κ σ hT)

end

end

end Papers.arxiv_1902_03223
