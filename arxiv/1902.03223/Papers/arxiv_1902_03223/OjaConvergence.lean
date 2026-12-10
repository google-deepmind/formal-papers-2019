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

public import Papers.arxiv_1902_03223.OjaContinuation
public import Papers.arxiv_1902_03223.OjaTrajectory
public import Papers.arxiv_1902_03223.DriftingPowerMethod
public import Papers.arxiv_1902_03223.OjaPopulation
public import Papers.arxiv_1902_03223.AlgorithmProbability
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Convergence of the implemented Oja algorithm

The deterministic power-method estimate is transported through exact grouping
of the genuine per-observation updates. Observation concentration and independent
Gaussian initialization are combined under their actual product measure.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory TauCeti.Probability
open scoped Matrix Matrix.Norms.L2Operator ENNReal

/-- Combining the data and independent Gaussian-initialization budgets under
 their actual product law gives the same finite failure bound for both horizons. -/
theorem oja_joint_failure_le {p k T : ℕ} {δ Γ μ κ : ℝ}
    (hT : 0 < T) (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ)
    {good : Set (ObservationPath p T)}
    {bad : Set (ObservationPath p T × SignalMatrix p k)}
    (hgood : MeasurableSet good) (hbad : MeasurableSet bad)
    (hdata : (θ.law σ).real goodᶜ ≤ 2 / (T : ℝ))
    (hinit : ∀ x ∈ good, (stdGaussianMatrix p k).real {G | (x, G) ∈ bad} ≤
      (T : ℝ)⁻¹ + Real.exp (-(p : ℝ) / 2)) :
    (initializedObservationLaw θ σ).real bad ≤
      3 / (T : ℝ) + Real.exp (-(p : ℝ) / 2) := by
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hjoint := product_failure_real_le (θ.law σ) (stdGaussianMatrix p k)
    hgood hbad (by positivity : 0 ≤ 2 / (T : ℝ))
    (by positivity : 0 ≤ (T : ℝ)⁻¹ + Real.exp (-(p : ℝ) / 2)) hdata hinit
  rw [initializedObservationLaw_def]
  exact hjoint.trans_eq (by ring)

/-- A uniform actual-block bound supplies each deterministic perturbation hypothesis. -/
theorem oja_block_error_of_uniform_bound {p k T B n : ℕ} {δ Γ μ κ r Λ : ℝ}
    (hB : 0 < B) (hblocks : T / B = n + 1)
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (x : ObservationPath p T)
    (hgood : ∀ ℓ : Fin (T / B), ‖ojaBlockError θ σ hB ℓ x‖ ≤ r) (hbudget : r ≤ Λ)
    {i : ℕ} (hi : i ≤ n) :
    Matrix.spectralNorm
      (Matrix.reverseProd (fun j ↦ ojaMultiplier (B : ℝ)⁻¹ (streamAt x (i * B + j))) B -
        ojaBlockPopulation θ σ hB (completeBlockAt hblocks i)) ≤ Λ := by
  have h := (hgood (completeBlockAt hblocks i)).trans hbudget
  simpa only [ojaBlockError_def, ojaBlock_def,
    completeBlockAt_val_of_le hblocks hi, Matrix.spectralNorm_eq_l2OpNorm] using h

/-- Theorem 20 applied to one fixed observed data path. This is the deterministic
interface used below after deriving the full-model uniform block event. The
output is the implemented Oja iterate, with QR normalization at every sample. -/
theorem oja_fixed_data_failure_bound {p k T B : ℕ}
    (hk : 0 < k) (hkp : k < p) (hB : 0 < B) (x : ObservationPath p T)
    (M Q : ℕ → Matrix (Fin p) (Fin p) ℝ) (d : ℕ → Fin p → ℝ)
    {δ noise Λ ε η : ℝ} (hreg : AmplificationRegime δ noise Λ ε η) (n : ℕ)
    (hQ : ∀ i ≤ n, Matrix.IsAbsSortedEigendecomp (M i) (Q i) (d i))
    (hgap : ∀ i ≤ n, δ + noise ≤ (M i).singularValue (k - 1))
    (htail : ∀ i ≤ n, (M i).singularValue k = noise)
    (herror : ∀ i ≤ n, Matrix.spectralNorm
      (Matrix.reverseProd (fun j ↦ ojaMultiplier (B : ℝ)⁻¹ (streamAt x (i * B + j))) B -
        M i) ≤ Λ)
    (hdrift : ∀ i, i + 1 ≤ n → Matrix.spectralNorm
      ((Matrix.complCols k hkp.le (Q (i + 1)))ᵀ * Matrix.topCols k hkp.le (Q i)) ≤ η)
    {τ : ℝ} (hτ : 0 < τ) :
    (stdGaussianMatrix p k).real {G |
      ε + 6 * Real.exp 1 * (amplificationGain δ noise Λ ε η)⁻¹ ^ (n + 1) * τ *
          Real.sqrt ((p : ℝ) * k) <
        Matrix.spectralNorm
          (Matrix.topCols k hkp.le (Q n) * (Matrix.topCols k hkp.le (Q n))ᵀ -
            ojaIterate hkp.le (B : ℝ)⁻¹ x G ((n + 1) * B) *
              (ojaIterate hkp.le (B : ℝ)⁻¹ x G ((n + 1) * B))ᵀ)} ≤
      τ⁻¹ + Real.exp (-(p : ℝ) / 2) := by
  let F : ℕ → Matrix (Fin p) (Fin p) ℝ := fun i ↦
    Matrix.reverseProd (fun j ↦ ojaMultiplier (B : ℝ)⁻¹ (streamAt x (i * B + j))) B
  let E := fun i ↦ F i - M i
  have hFE : (fun i ↦ M i + E i) = F := by
    funext i
    dsimp [E]
    abel
  have hprob := drifting_power_method hk hkp M Q E d hreg n hQ hgap htail herror hdrift hτ
  rw [hFE] at hprob
  have hsub : ∀ᵐ G : SignalMatrix p k ∂stdGaussianMatrix p k,
      (ε + 6 * Real.exp 1 * (amplificationGain δ noise Λ ε η)⁻¹ ^ (n + 1) * τ *
        Real.sqrt ((p : ℝ) * k) < Matrix.spectralNorm
          (Matrix.topCols k hkp.le (Q n) * (Matrix.topCols k hkp.le (Q n))ᵀ -
            ojaIterate hkp.le (B : ℝ)⁻¹ x G ((n + 1) * B) *
              (ojaIterate hkp.le (B : ℝ)⁻¹ x G ((n + 1) * B))ᵀ)) →
      (ε + 6 * Real.exp 1 * (amplificationGain δ noise Λ ε η)⁻¹ ^ (n + 1) * τ *
        Real.sqrt ((p : ℝ) * k) < Matrix.spectralNorm
          (Matrix.topCols k hkp.le (Q n) * (Matrix.topCols k hkp.le (Q n))ᵀ -
            normalizeFrame hkp.le (Matrix.reverseProd F (n + 1) * G) *
              (normalizeFrame hkp.le (Matrix.reverseProd F (n + 1) * G))ᵀ)) := by
    filter_upwards [ae_fullRank_stdGaussianMatrix hkp.le] with G hG
    intro hbad
    rw [ojaIterate_projector_eq_grouped_product hkp.le hB (by omega) x hG] at hbad
    exact hbad
  have hmeasure := measure_mono_ae (μ := stdGaussianMatrix p k)
    (s := {G | ε + 6 * Real.exp 1 * (amplificationGain δ noise Λ ε η)⁻¹ ^ (n + 1) * τ *
      Real.sqrt ((p : ℝ) * k) < Matrix.spectralNorm
        (Matrix.topCols k hkp.le (Q n) * (Matrix.topCols k hkp.le (Q n))ᵀ -
          ojaIterate hkp.le (B : ℝ)⁻¹ x G ((n + 1) * B) *
            (ojaIterate hkp.le (B : ℝ)⁻¹ x G ((n + 1) * B))ᵀ)})
    (t := {G : SignalMatrix p k | ε +
      6 * Real.exp 1 * (amplificationGain δ noise Λ ε η)⁻¹ ^ (n + 1) * τ *
      Real.sqrt ((p : ℝ) * k) < Matrix.spectralNorm
        (Matrix.topCols k hkp.le (Q n) * (Matrix.topCols k hkp.le (Q n))ᵀ -
          normalizeFrame hkp.le (Matrix.reverseProd F (n + 1) * G) *
            (normalizeFrame hkp.le (Matrix.reverseProd F (n + 1) * G))ᵀ)}) (by
      filter_upwards [hsub] with G hG
      exact hG)
  exact (ENNReal.toReal_mono (measure_ne_top _ _) hmeasure).trans hprob

/-- Genuine finite-horizon convergence when the horizon consists of complete
blocks. Every stochastic block hypothesis is supplied by the full coordinate
noise law; only explicit scalar parameter conditions remain. The incomplete
suffix case is handled separately before the unrestricted algorithm theorem. -/
theorem exists_oja_complete_blocks_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {p k T B n : ℕ} {δ Γ μ κ : ℝ},
      3 ≤ p → ∀ (hkp : k < p) (hT : 2 ≤ T), 0 < κ → ∀ (hB : 0 < B),
      ∀ (hδ : 0 < δ), 1 ≤ μ → 0 ≤ Γ → T = (n + 1) * B →
      (B : ℝ) * Γ ≤ δ / 4 → ∀ (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ),
      2 * ojaCenteredNormScale p k T K κ δ μ σ ^ 2 *
        Real.log ((p : ℝ) * (T : ℝ) ^ 2) ≤ (B : ℝ) →
      ∀ {Λ ε η : ℝ}, ojaBlockErrorRadius p k T B K κ δ Γ μ σ ≤ Λ →
      AmplificationRegime (ojaSpectralGap B δ σ) (ojaNoiseLevel B σ) Λ ε η →
      2 * ((B : ℝ) * Γ) / δ ≤ η →
      (initializedObservationLaw θ σ).real {z |
        ε + 6 * Real.exp 1 *
          (amplificationGain (ojaSpectralGap B δ σ) (ojaNoiseLevel B σ) Λ ε η)⁻¹ ^
            (n + 1) * T * Real.sqrt ((p : ℝ) * k) <
          ojaLoss hkp.le B hδ (by omega) θ z} ≤
        3 / (T : ℝ) + Real.exp (-(p : ℝ) / 2) := by
  obtain ⟨K, hK, hblocksFailure⟩ := exists_pca_oja_block_bound
  refine ⟨K, hK, ?_⟩
  intro p k T B n δ Γ μ κ hp hkp hT hκ hB hδ hμ hΓ horizon hsmall θ σ hsize
    Λ ε η hbudget hreg hη
  have hTpos : 0 < T := by omega
  have hTR : (0 : ℝ) < T := by exact_mod_cast hTpos
  have hblocks : T / B = n + 1 := by rw [horizon, Nat.mul_div_cancel _ hB]
  obtain ⟨Q, d, hQ, hgap, htail, hdrift, hprojection⟩ :=
    exists_oja_population_trajectory hkp hB hδ hTpos horizon hblocks θ σ hsmall
  let M := fun i ↦ ojaBlockPopulation θ σ hB (completeBlockAt hblocks i)
  let r := ojaBlockErrorRadius p k T B K κ δ Γ μ σ
  let c := ε + 6 * Real.exp 1 *
    (amplificationGain (ojaSpectralGap B δ σ) (ojaNoiseLevel B σ) Λ ε η)⁻¹ ^
      (n + 1) * T * Real.sqrt ((p : ℝ) * k)
  let good : Set (ObservationPath p T) := {x | ∀ ℓ : Fin (T / B),
    ‖ojaBlockError θ σ hB ℓ x‖ ≤ r}
  let bad : Set (ObservationPath p T × SignalMatrix p k) :=
    {z | c < ojaLoss hkp.le B hδ hTpos θ z}
  have hgood : MeasurableSet good := measurableSet_ojaBlocks_bound θ σ hB r
  have hbad : MeasurableSet bad :=
    measurableSet_lt measurable_const (measurable_ojaLoss hkp.le B hδ hTpos θ)
  have hdata : (θ.law σ).real goodᶜ ≤ 2 / (T : ℝ) := by
    simpa only [good, r, Set.compl_ofPred, not_forall, not_le] using
      hblocksFailure hp hT hκ hB hδ hμ hΓ θ σ hsize
  have hloss (x : ObservationPath p T) (G : SignalMatrix p k) :
      ojaLoss hkp.le B hδ hTpos θ (x, G) = Matrix.spectralNorm
        (Matrix.topCols k hkp.le (Q n) * (Matrix.topCols k hkp.le (Q n))ᵀ -
          ojaIterate hkp.le (B : ℝ)⁻¹ x G ((n + 1) * B) *
            (ojaIterate hkp.le (B : ℝ)⁻¹ x G ((n + 1) * B))ᵀ) := by
    have hiterate := congrArg (ojaIterate hkp.le (B : ℝ)⁻¹ x G) horizon
    rw [ojaLoss_eq_norm, ← hprojection, norm_toEuclideanCLM_sub_eq_spectralNorm, hiterate]
  have hinit (x : ObservationPath p T) (hx : x ∈ good) :
      (stdGaussianMatrix p k).real {G | (x, G) ∈ bad} ≤
        (T : ℝ)⁻¹ + Real.exp (-(p : ℝ) / 2) := by
    have herror (i : ℕ) (hi : i ≤ n) : Matrix.spectralNorm
        (Matrix.reverseProd
            (fun j ↦ ojaMultiplier (B : ℝ)⁻¹ (streamAt x (i * B + j))) B - M i) ≤ Λ := by
      exact oja_block_error_of_uniform_bound hB hblocks θ σ x hx hbudget hi
    have hprob := oja_fixed_data_failure_bound θ.temporal.rank_pos hkp hB x M Q d hreg n
      (fun i _ ↦ hQ i) (fun i _ ↦ hgap i) (fun i _ ↦ htail i) herror
      (fun i hi ↦ (hdrift i hi).trans hη) hTR
    simpa only [bad, Set.mem_ofPred_eq, hloss, c] using hprob
  exact oja_joint_failure_le hTpos θ σ hgood hbad hdata hinit

/-- For fixed data with both complete-block and final-suffix bounds, Gaussian
initialization controls the implemented output after all `T` observations. -/
theorem oja_fixed_data_terminal_failure {p k T B n : ℕ} {δ Γ μ κ Λ ε η : ℝ}
    (hkp : k < p) (hB : 0 < B) (hδ : 0 < δ) (hT : 0 < T) (hΓ : 0 ≤ Γ)
    (hblocks : T / B = n + 1) (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ)
    (hsmall : (B : ℝ) * Γ ≤ δ / 4) (x : ObservationPath p T)
    (M Q : ℕ → Matrix (Fin p) (Fin p) ℝ) (d : ℕ → Fin p → ℝ)
    (hreg : AmplificationRegime (ojaSpectralGap B δ σ) (ojaNoiseLevel B σ) Λ ε η)
    (hQ : ∀ i ≤ n, Matrix.IsAbsSortedEigendecomp (M i) (Q i) (d i))
    (hgap : ∀ i ≤ n, ojaSpectralGap B δ σ + ojaNoiseLevel B σ ≤
      (M i).singularValue (k - 1))
    (htail : ∀ i ≤ n, (M i).singularValue k = ojaNoiseLevel B σ)
    (herror : ∀ i ≤ n, Matrix.spectralNorm
      (Matrix.reverseProd (fun j ↦ ojaMultiplier (B : ℝ)⁻¹ (streamAt x (i * B + j))) B -
        M i) ≤ Λ)
    (hdrift : ∀ i, i + 1 ≤ n → Matrix.spectralNorm
      ((Matrix.complCols k hkp.le (Q (i + 1)))ᵀ * Matrix.topCols k hkp.le (Q i)) ≤ η)
    (hprojection : Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
      (Matrix.topCols k hkp.le (Q n) * (Matrix.topCols k hkp.le (Q n))ᵀ) =
        signalProjection (θ.signal (completeBlockLast hB (completeBlockAt hblocks n))))
    (hsuffix : ‖ojaSuffixError θ σ hB hT x‖ ≤ Λ) {τ : ℝ} (hτ : 0 < τ) :
    (stdGaussianMatrix p k).real {G |
      4 * (Real.exp (μ * δ + σ ^ 2) *
        (ε + 2 * ((B : ℝ) * Γ) / δ + 6 * Real.exp 1 *
          (amplificationGain (ojaSpectralGap B δ σ) (ojaNoiseLevel B σ) Λ ε η)⁻¹ ^
            (n + 1) * τ * Real.sqrt ((p : ℝ) * k)) + Λ) <
        ojaLoss hkp.le B hδ hT θ (x, G)} ≤ τ⁻¹ + Real.exp (-(p : ℝ) / 2) := by
  have hk := θ.temporal.rank_pos
  let c := ε + 6 * Real.exp 1 *
    (amplificationGain (ojaSpectralGap B δ σ) (ojaNoiseLevel B σ) Λ ε η)⁻¹ ^
      (n + 1) * τ * Real.sqrt ((p : ℝ) * k)
  let b := 4 * (Real.exp (μ * δ + σ ^ 2) * (c + 2 * ((B : ℝ) * Γ) / δ) + Λ)
  let bad : Set (SignalMatrix p k) := {G | b < ojaLoss hkp.le B hδ hT θ (x, G)}
  let badPrefix : Set (SignalMatrix p k) := {G | c < Matrix.spectralNorm
    (Matrix.topCols k hkp.le (Q n) * (Matrix.topCols k hkp.le (Q n))ᵀ -
      ojaIterate hkp.le (B : ℝ)⁻¹ x G ((n + 1) * B) *
        (ojaIterate hkp.le (B : ℝ)⁻¹ x G ((n + 1) * B))ᵀ)}
  have hprob : (stdGaussianMatrix p k).real badPrefix ≤
      τ⁻¹ + Real.exp (-(p : ℝ) / 2) :=
    oja_fixed_data_failure_bound hk hkp hB x M Q d hreg n hQ hgap htail herror hdrift hτ
  have hsub : ∀ᵐ G : SignalMatrix p k ∂stdGaussianMatrix p k,
      G ∈ bad → G ∈ badPrefix := by
    filter_upwards [ae_fullRank_stdGaussianMatrix hkp.le] with G hG
    intro hbad
    -- Membership in the terminal bad event is its defining loss inequality.
    change b < ojaLoss hkp.le B hδ hT θ (x, G) at hbad
    -- Membership in the prefix bad event is its defining spectral inequality.
    change c < _
    by_contra hn
    have hprior := le_of_not_gt hn
    have hcont := oja_suffix_loss_le hkp hB hδ hT hΓ hblocks θ σ hsmall x hG hsuffix
    rw [← hprojection, norm_toEuclideanCLM_sub_eq_spectralNorm, hblocks] at hcont
    have hmul := mul_le_mul_of_nonneg_left hprior (Real.exp_pos (μ * δ + σ ^ 2)).le
    dsimp only [b] at hbad
    nlinarith
  have hmeasure : (stdGaussianMatrix p k) bad ≤ (stdGaussianMatrix p k) badPrefix :=
    measure_mono_ae (by
      filter_upwards [hsub] with G hG
      exact hG)
  have hbound := (ENNReal.toReal_mono (measure_ne_top _ _) hmeasure).trans hprob
  have hb : b = 4 * (Real.exp (μ * δ + σ ^ 2) *
      (ε + 2 * ((B : ℝ) * Γ) / δ + 6 * Real.exp 1 *
        (amplificationGain (ojaSpectralGap B δ σ) (ojaNoiseLevel B σ) Λ ε η)⁻¹ ^
          (n + 1) * τ * Real.sqrt ((p : ℝ) * k)) + Λ) := by dsimp [b, c]; ring
  simpa only [Measure.real_def, bad, hb] using hbound

/-- Actual Oja convergence for every horizon with at least one complete block.
The final incomplete block is included at the original learning rate. Universal
concentration constants are chosen before the dimensions and the full noise law. -/
theorem exists_oja_full_horizon_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {p k T B : ℕ} {δ Γ μ κ : ℝ},
      3 ≤ p → ∀ (hkp : k < p) (hT : 2 ≤ T), 0 < κ → ∀ (hB : 0 < B),
      ∀ (hδ : 0 < δ), 1 ≤ μ → 0 ≤ Γ → 0 < T / B →
      (B : ℝ) * Γ ≤ δ / 4 → ∀ (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ),
      2 * ojaCenteredNormScale p k T K κ δ μ σ ^ 2 *
        Real.log ((p : ℝ) * (T : ℝ) ^ 2) ≤ (B : ℝ) →
      ∀ {Λ ε η : ℝ}, ojaBlockErrorRadius p k T B K κ δ Γ μ σ ≤ Λ →
      AmplificationRegime (ojaSpectralGap B δ σ) (ojaNoiseLevel B σ) Λ ε η →
      2 * ((B : ℝ) * Γ) / δ ≤ η →
      (initializedObservationLaw θ σ).real {z |
        4 * (Real.exp (μ * δ + σ ^ 2) *
          (ε + 2 * ((B : ℝ) * Γ) / δ + 6 * Real.exp 1 *
            (amplificationGain (ojaSpectralGap B δ σ) (ojaNoiseLevel B σ) Λ ε η)⁻¹ ^
              (T / B) * T * Real.sqrt ((p : ℝ) * k)) + Λ) <
          ojaLoss hkp.le B hδ (by omega) θ z} ≤
        3 / (T : ℝ) + Real.exp (-(p : ℝ) / 2) := by
  obtain ⟨K, hK, hsegments⟩ := exists_pca_oja_all_segments_bound
  refine ⟨K, hK, ?_⟩
  intro p k T B δ Γ μ κ hp hkp hT hκ hB hδ hμ hΓ hL hsmall θ σ hsize
    Λ ε η hbudget hreg hη
  have hTpos : 0 < T := by omega
  have hTR : (0 : ℝ) < T := by exact_mod_cast hTpos
  obtain ⟨n, hblocks⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  -- Natural-number successor and addition by one are definitionally equal.
  change T / B = n + 1 at hblocks
  obtain ⟨Q, d, hQ, hgap, htail, hdrift, hprojection⟩ :=
    exists_oja_population_trajectory_at_last_block hkp hB hδ hblocks θ σ hsmall
  let M := fun i ↦ ojaBlockPopulation θ σ hB (completeBlockAt hblocks i)
  let r := ojaBlockErrorRadius p k T B K κ δ Γ μ σ
  let c := 4 * (Real.exp (μ * δ + σ ^ 2) *
    (ε + 2 * ((B : ℝ) * Γ) / δ + 6 * Real.exp 1 *
      (amplificationGain (ojaSpectralGap B δ σ) (ojaNoiseLevel B σ) Λ ε η)⁻¹ ^
        (T / B) * T * Real.sqrt ((p : ℝ) * k)) + Λ)
  let good : Set (ObservationPath p T) := {x |
    (∀ ℓ : Fin (T / B), ‖ojaBlockError θ σ hB ℓ x‖ ≤ r) ∧
      ‖ojaSuffixError θ σ hB hTpos x‖ ≤ r}
  let bad : Set (ObservationPath p T × SignalMatrix p k) :=
    {z | c < ojaLoss hkp.le B hδ hTpos θ z}
  have hgood : MeasurableSet good := by
    simp only [good, Set.ofPred_and]
    exact (measurableSet_ojaBlocks_bound θ σ hB r).inter
      (measurableSet_le (continuous_ojaSuffixError θ σ hB hTpos).norm.measurable measurable_const)
  have hbad : MeasurableSet bad :=
    measurableSet_lt measurable_const (measurable_ojaLoss hkp.le B hδ hTpos θ)
  have hdata : (θ.law σ).real goodᶜ ≤ 2 / (T : ℝ) := by
    simpa only [good, r, Set.compl_ofPred, not_and_or, not_forall, not_le] using
      hsegments hp hT hκ hB hδ hμ hΓ θ σ hsize
  have hinit (x : ObservationPath p T) (hx : x ∈ good) :
      (stdGaussianMatrix p k).real {G | (x, G) ∈ bad} ≤
        (T : ℝ)⁻¹ + Real.exp (-(p : ℝ) / 2) := by
    obtain ⟨hblocksGood, hsuffixGood⟩ := hx
    have herror (i : ℕ) (hi : i ≤ n) : Matrix.spectralNorm
        (Matrix.reverseProd
          (fun j ↦ ojaMultiplier (B : ℝ)⁻¹ (streamAt x (i * B + j))) B - M i) ≤ Λ := by
      exact oja_block_error_of_uniform_bound hB hblocks θ σ x hblocksGood hbudget hi
    have hprob := oja_fixed_data_terminal_failure hkp hB hδ hTpos hΓ hblocks θ σ hsmall x
      M Q d hreg (fun i _ ↦ hQ i) (fun i _ ↦ hgap i) (fun i _ ↦ htail i) herror
      (fun i hi ↦ (hdrift i hi).trans hη) hprojection (hsuffixGood.trans hbudget) hTR
    simpa only [bad, Set.mem_ofPred_eq, c, hblocks] using hprob
  exact oja_joint_failure_le hTpos θ σ hgood hbad hdata hinit

end

end

end Papers.arxiv_1902_03223
