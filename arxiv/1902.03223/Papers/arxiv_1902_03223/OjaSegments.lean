/-
Copyright (c) 2026 Minchan Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1902_03223.OjaBlockBound

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
# The incomplete final Oja block

The algorithm processes all `T` observations. Its final `T % B` updates keep the
original step `1/B`. Rescaling the matrices in the product inequality proves the
same finite bound for this shorter segment, without changing the algorithm.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator

/-- A shorter product at the original step has at most the full-block fluctuation
radius. The random matrices and their actual expectation remain unchanged. -/
theorem short_near_identity_product_failure {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {p B q : ℕ}
    (hp : 3 ≤ p) (hq : 0 < q) (hqB : q ≤ B)
    (Z : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ)
    (hind : iIndepFun (fun i : Fin q ↦ Z i) ν)
    (hint : ∀ i < q, Integrable (Z i) ν) {a M π₀ : ℝ}
    (ha : 0 ≤ a) (hM : 0 < M)
    (hmean : ∀ i < q, ‖∫ ω, Z i ω ∂ν‖ ≤ a)
    (hdev : ∀ i < q, ∀ᵐ ω ∂ν, ‖Z i ω - ∫ ω', Z i ω' ∂ν‖ ≤ M)
    (hlog : 0 ≤ Real.log ((p : ℝ) / π₀))
    (hπ : (p : ℝ) * Real.exp (-(B : ℝ) / (2 * M ^ 2)) ≤ π₀) :
    ν.real {ω | Real.exp a *
        Real.sqrt ((2 * Real.exp 1 ^ 2 * M ^ 2 / B) * Real.log ((p : ℝ) / π₀)) <
      ‖Matrix.reverseProd (fun i ↦ 1 + (B : ℝ)⁻¹ • Z i ω) q -
        ∫ ω', Matrix.reverseProd (fun i ↦ 1 + (B : ℝ)⁻¹ • Z i ω') q ∂ν‖} ≤ π₀ := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqBR : (q : ℝ) ≤ B := by exact_mod_cast hqB
  have hBR : (0 : ℝ) < B := hqR.trans_le hqBR
  let c : ℝ := (q : ℝ) / B
  have hc : 0 < c := div_pos hqR hBR
  have hc1 : c ≤ 1 := (div_le_one hBR).mpr hqBR
  let Y (i : ℕ) (ω : Ω) := c • Z i ω
  have hYind : iIndepFun (fun i : Fin q ↦ Y i) ν :=
    hind.comp (fun _ A ↦ c • A) (fun _ ↦ by fun_prop)
  have hYint : ∀ i < q, Integrable (Y i) ν :=
    fun i hi ↦ (hint i hi).fun_smul_eNorm c
  have hYmean (i : ℕ) (hi : i < q) : ‖∫ ω, Y i ω ∂ν‖ ≤ c * a := by
    simp only [Y, integral_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (hmean i hi) hc.le
  have hYdev (i : ℕ) (hi : i < q) : ∀ᵐ ω ∂ν,
      ‖Y i ω - ∫ ω', Y i ω' ∂ν‖ ≤ c * M := by
    filter_upwards [hdev i hi] with ω hω
    simp only [Y, integral_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left hω hc.le
  have hexp : -(q : ℝ) / (2 * (c * M) ^ 2) ≤ -(B : ℝ) / (2 * M ^ 2) := by
    rw [neg_div, neg_div]
    apply neg_le_neg
    have hid : (q : ℝ) / (2 * (c * M) ^ 2) =
        ((B : ℝ) / q) * ((B : ℝ) / (2 * M ^ 2)) := by
      dsimp only [c]
      field_simp
    rw [hid]
    have hratio : 1 ≤ (B : ℝ) / q := (le_div_iff₀ hqR).mpr (by simpa)
    exact le_mul_of_one_le_left (by positivity) hratio
  have hπ' : (p : ℝ) * Real.exp (-(q : ℝ) / (2 * (c * M) ^ 2)) ≤ π₀ :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)).trans hπ
  have htail := near_identity_product_failure hp hq Y hYind hYint
    (mul_nonneg hc.le ha) (mul_nonneg hc.le hM.le) hYmean hYdev hπ'
  have hfac : (q : ℝ)⁻¹ * c = (B : ℝ)⁻¹ := by
    dsimp only [c]
    field_simp
  simp only [Y, smul_smul, hfac] at htail
  have hvar : 2 * Real.exp 1 ^ 2 * (c * M) ^ 2 / q =
      c * (2 * Real.exp 1 ^ 2 * M ^ 2 / B) := by
    dsimp only [c]
    field_simp
  have hvarle : (2 * Real.exp 1 ^ 2 * (c * M) ^ 2 / q) *
      Real.log ((p : ℝ) / π₀) ≤
        (2 * Real.exp 1 ^ 2 * M ^ 2 / B) * Real.log ((p : ℝ) / π₀) := by
    rw [hvar]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (by positivity) hc1) hlog
  have hthreshold : Real.exp (c * a) * Real.sqrt
      ((2 * Real.exp 1 ^ 2 * (c * M) ^ 2 / q) * Real.log ((p : ℝ) / π₀)) ≤
      Real.exp a * Real.sqrt
        ((2 * Real.exp 1 ^ 2 * M ^ 2 / B) * Real.log ((p : ℝ) / π₀)) :=
    mul_le_mul (Real.exp_le_exp.mpr (mul_le_of_le_one_left ha hc1))
      (Real.sqrt_le_sqrt hvarle) (Real.sqrt_nonneg _) (Real.exp_pos _).le
  apply (measureReal_mono (μ := ν) ?_).trans htail
  intro ω hω
  exact hthreshold.trans_lt hω

/-- The same rescaling controls the population error of a shorter actual segment. -/
theorem short_oja_population_perturbation {p B q : ℕ} (hq : 0 < q) (hqB : q ≤ B)
    (C S : ℕ → Matrix (Fin p) (Fin p) ℝ) (Send : Matrix (Fin p) (Fin p) ℝ)
    {a b Γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hΓ : 0 ≤ Γ)
    (hC : ∀ i < q, ‖C i - S i‖ ≤ b) (hS : ∀ i < q, ‖S i‖ ≤ a)
    (hdrift : ∀ i < q, ‖S i - Send‖ ≤ Γ * ((q - 1 - i : ℕ) : ℝ))
    (hEnd : ‖Send‖ ≤ a) :
    ‖Matrix.reverseProd (fun i ↦ 1 + (B : ℝ)⁻¹ • C i) q -
        (1 + (B : ℝ)⁻¹ • Send) ^ q‖ ≤
      Real.exp (a + b) * ((B : ℝ) * Γ / 2 + b) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqBR : (q : ℝ) ≤ B := by exact_mod_cast hqB
  have hBR : (0 : ℝ) < B := hqR.trans_le hqBR
  let c : ℝ := (q : ℝ) / B
  have hc : 0 < c := div_pos hqR hBR
  have hc1 : c ≤ 1 := (div_le_one hBR).mpr hqBR
  have h := oja_population_product_perturbation hq (fun i ↦ c • C i)
    (fun i ↦ c • S i) (c • Send) (mul_nonneg hc.le ha) (mul_nonneg hc.le hb)
    (mul_nonneg hc.le hΓ)
    (fun i hi ↦ by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left (hC i hi) hc.le)
    (fun i hi ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left (hS i hi) hc.le)
    (fun i hi ↦ by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hdrift i hi) hc.le)
    (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left hEnd hc.le)
  have hfac : (q : ℝ)⁻¹ * c = (B : ℝ)⁻¹ := by
    dsimp only [c]
    field_simp
  simp only [smul_smul, hfac] at h
  apply h.trans
  apply mul_le_mul
  · apply Real.exp_le_exp.mpr
    nlinarith [mul_le_of_le_one_left ha hc1, mul_le_of_le_one_left hb hc1]
  · have hqmul : (q : ℝ) * c ≤ B :=
      (mul_le_of_le_one_right hqR.le hc1).trans hqBR
    nlinarith [mul_le_mul_of_nonneg_right hqmul hΓ, mul_le_of_le_one_left hb hc1]
  · positivity
  · exact (Real.exp_pos _).le

/-- The actual final incomplete block, with the original learning rate. -/
def ojaSuffix {p T : ℕ} (B : ℕ) (x : ObservationPath p T) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.reverseProd
    (fun i ↦ ojaMultiplier (B : ℝ)⁻¹ (streamAt x ((T / B) * B + i))) (T % B)

theorem ojaSuffix_def {p T : ℕ} (B : ℕ) (x : ObservationPath p T) :
    ojaSuffix B x = Matrix.reverseProd
      (fun i ↦ ojaMultiplier (B : ℝ)⁻¹ (streamAt x ((T / B) * B + i))) (T % B) := by rfl

theorem continuous_ojaSuffix {p T : ℕ} (B : ℕ) :
    Continuous (ojaSuffix (p := p) (T := T) B) := by
  have h (n : ℕ) : Continuous (fun x : ObservationPath p T ↦ Matrix.reverseProd
      (fun i ↦ ojaMultiplier (B : ℝ)⁻¹ (streamAt x ((T / B) * B + i))) n) := by
    induction n with
    | zero => simpa only [Matrix.reverseProd_zero] using continuous_const
    | succ n ih =>
      simp only [Matrix.reverseProd_succ]
      exact ((continuous_ojaMultiplier _).comp (continuous_streamAt _)).mul ih
  exact h (T % B)

/-- The actual chronological observation indices of the incomplete suffix. -/
def ojaSuffixIndex (T B : ℕ) : Fin (T % B) ↪ Fin T where
  toFun i := ⟨(T / B) * B + i.val, by
    have hmod := Nat.mod_add_div T B
    rw [Nat.mul_comm B (T / B)] at hmod
    have hi := i.isLt
    omega⟩
  inj' := by
    intro i j hij
    apply Fin.ext
    have hval := congrArg Fin.val hij
    simp only at hval
    omega

theorem ojaSuffixIndex_val (T B : ℕ) (i : Fin (T % B)) :
    (ojaSuffixIndex T B i).val = (T / B) * B + i.val := by rfl

theorem ojaSuffix_eq_selected {p T : ℕ} (B : ℕ) (x : ObservationPath p T) :
    ojaSuffix B x = Matrix.reverseProd
      (fun i ↦ 1 + (B : ℝ)⁻¹ • selectedObservationOuter (ojaSuffixIndex T B) i x) (T % B) := by
  rw [ojaSuffix_def]
  apply reverseProd_congr_lt
  intro i hi
  rw [selectedObservationOuter_of_lt _ hi,
    ← ojaSuffixIndex_val T B ⟨i, hi⟩, streamAt_eq,
    ojaMultiplier_def, observationOuter_def]

/-- The suffix population comparison uses the true terminal covariance. -/
def ojaSuffixPopulation {p k T B : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (_hB : 0 < B) (hT : 0 < T) :
    Matrix (Fin p) (Fin p) ℝ :=
  (1 + (B : ℝ)⁻¹ • observationCovariance (θ.signal (terminalIndex T hT)) σ) ^ (T % B)

theorem ojaSuffixPopulation_def {p k T B : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (hB : 0 < B) (hT : 0 < T) :
    ojaSuffixPopulation θ σ hB hT =
      (1 + (B : ℝ)⁻¹ • observationCovariance (θ.signal (terminalIndex T hT)) σ) ^
        (T % B) := by rfl

/-- The error of the actual final incomplete block. -/
def ojaSuffixError {p k T B : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (hB : 0 < B) (hT : 0 < T)
    (x : ObservationPath p T) : Matrix (Fin p) (Fin p) ℝ :=
  ojaSuffix B x - ojaSuffixPopulation θ σ hB hT

theorem ojaSuffixError_def {p k T B : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (hB : 0 < B) (hT : 0 < T)
    (x : ObservationPath p T) :
    ojaSuffixError θ σ hB hT x = ojaSuffix B x - ojaSuffixPopulation θ σ hB hT := by rfl

theorem continuous_ojaSuffixError {p k T B : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (hB : 0 < B) (hT : 0 < T) :
    Continuous (ojaSuffixError θ σ hB hT) :=
  (continuous_ojaSuffix B).sub continuous_const

theorem ojaSuffixError_eq_zero {p k T B : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (hB : 0 < B) (hT : 0 < T)
    (hmod : T % B = 0) (x : ObservationPath p T) : ojaSuffixError θ σ hB hT x = 0 := by
  simp only [ojaSuffixError_def, ojaSuffix_def, ojaSuffixPopulation_def, hmod,
    Matrix.reverseProd_zero, pow_zero, sub_self]

/-- Conditional independence and integrability of the actual suffix matrices. -/
theorem conditional_ojaSuffix_independent_integrable {p k T B : ℕ} {κ : ℝ}
    (hp : 0 < p) (hT : 2 ≤ T) (hκ : 0 < κ)
    (A : Fin T → SignalMatrix p k) (σ : ℝ) (ν : Fin T → Fin p → CoordinateNoise κ) :
    iIndepFun (fun i : Fin (T % B) ↦ fun z ↦
      selectedObservationOuter (ojaSuffixIndex T B) i (samplingPathMap A σ z))
        (conditionalPathLaw ν (truncationRadius κ p T)) ∧
    ∀ i < T % B, Integrable
      (fun z ↦ selectedObservationOuter (ojaSuffixIndex T B) i (samplingPathMap A σ z))
        (conditionalPathLaw ν (truncationRadius κ p T)) := by
  have hbox := (pathCoordinateBox_pos hp hT hκ ν).ne'
  constructor
  · have h := iIndepFun.precomp (ojaSuffixIndex T B).injective
      (iIndepFun_conditional_observationOuter A σ ν hbox)
    simpa only [selectedObservationOuter_fin] using h
  · intro i hi
    simpa only [selectedObservationOuter_of_lt _ hi] using
      integrable_conditional_observationOuter A σ ν (ojaSuffixIndex T B ⟨i, hi⟩)

/-- Product expectation factorization at an arbitrary fixed learning rate. -/
theorem integral_affine_reverseProd {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {p q : ℕ}
    (Z : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ)
    (hind : iIndepFun (fun i : Fin q ↦ Z i) ν)
    (hint : ∀ i < q, Integrable (Z i) ν) (ζ : ℝ) :
    (∫ ω, Matrix.reverseProd (fun i ↦ 1 + ζ • Z i ω) q ∂ν) =
      Matrix.reverseProd (fun i ↦ 1 + ζ • ∫ ω, Z i ω ∂ν) q := by
  let Y (i : ℕ) (ω : Ω) := 1 + ζ • Z i ω
  have hYind : iIndepFun (fun i : Fin q ↦ Y i) ν :=
    hind.comp (fun _ A ↦ 1 + ζ • A) (fun _ ↦ by fun_prop)
  have hYint : ∀ i < q, Integrable (Y i) ν :=
    fun i hi ↦ (integrable_const _).add ((hint i hi).fun_smul_eNorm ζ)
  have hfactor := (integral_reverseProd_eq hYind hYint).2
  change (∫ ω, Matrix.reverseProd (fun i ↦ Y i ω) q ∂ν) = _
  rw [hfactor]
  apply reverseProd_congr_lt
  intro i hi
  dsimp only [Y]
  rw [integral_add (integrable_const _) ((hint i hi).fun_smul_eNorm ζ),
    integral_const, integral_smul, probReal_univ, one_smul]

/-- The actual suffix expectation is close to the true terminal population power. -/
theorem conditional_ojaSuffix_mean_sub_le {p k T B : ℕ} {δ Γ μ κ K : ℝ}
    (hp : 0 < p) (hT : 2 ≤ T) (hκ : 0 < κ) (hB : 0 < B) (hΓ : 0 ≤ Γ)
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ)
    (hsubg : ∀ t, IsSubgaussianCovVec (fun x : Observation p ↦ x)
      (singleObservationLaw (θ.signal t) σ (θ.noise t)) (K * κ)) (hq : 0 < T % B) :
    ‖(∫ z, ojaSuffix B (samplingPathMap θ.signal σ z)
        ∂conditionalPathLaw θ.noise (truncationRadius κ p T)) -
      ojaSuffixPopulation θ σ hB (by omega)‖ ≤
        Real.exp (μ * δ + σ ^ 2 + ojaBiasScale p k T K κ δ μ σ) *
          ((B : ℝ) * Γ / 2 + ojaBiasScale p k T K κ δ μ σ) := by
  have hT0 : 0 < T := by omega
  have hbox := (pathCoordinateBox_pos hp hT hκ θ.noise).ne'
  have := isProbabilityMeasure_conditionalPathLaw θ.noise hbox
  let index := ojaSuffixIndex T B
  let Z (i : ℕ) (z : Fin T → Fin p → ℝ) :=
    selectedObservationOuter index i (samplingPathMap θ.signal σ z)
  let C (i : ℕ) := ∫ z, Z i z ∂conditionalPathLaw θ.noise (truncationRadius κ p T)
  let S (i : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
    if hi : i < T % B then observationCovariance (θ.signal (index ⟨i, hi⟩)) σ else 0
  have hC (i : ℕ) (hi : i < T % B) : C i =
      conditionalObservationMean θ.signal σ θ.noise (truncationRadius κ p T)
        (index ⟨i, hi⟩) := by
    simp only [C, Z, selectedObservationOuter_of_lt index hi, conditionalObservationMean_def]
  have hS (i : ℕ) (hi : i < T % B) : S i =
      observationCovariance (θ.signal (index ⟨i, hi⟩)) σ := by
    simp only [S, dite_eq_left hi]
  have ha : 0 ≤ μ * δ + σ ^ 2 :=
    (Matrix.spectralNorm_nonneg _).trans
      (θ.temporal.observationCovariance_spectralNorm_le σ (terminalIndex T hT0))
  have hb : 0 ≤ ojaBiasScale p k T K κ δ μ σ := by
    rw [ojaBiasScale_def]
    exact ojaTruncationBias_nonneg ha p T
  have hnorm (t : Fin T) : ‖observationCovariance (θ.signal t) σ‖ ≤ μ * δ + σ ^ 2 := by
    rw [← Matrix.spectralNorm_eq_l2OpNorm]
    exact θ.temporal.observationCovariance_spectralNorm_le σ t
  have hmod := Nat.mod_add_div T B
  rw [Nat.mul_comm B (T / B)] at hmod
  have hdrift (i : ℕ) (hi : i < T % B) :
      ‖S i - observationCovariance (θ.signal (terminalIndex T hT0)) σ‖ ≤
        Γ * ((T % B - 1 - i : ℕ) : ℝ) := by
    rw [hS i hi, norm_sub_rev, ← Matrix.spectralNorm_eq_l2OpNorm]
    have hord : (index ⟨i, hi⟩).val ≤ (terminalIndex T hT0).val := by
      dsimp only [index]
      rw [ojaSuffixIndex_val, terminalIndex_val]
      change (T / B) * B + i ≤ T - 1
      omega
    have hlag : (terminalIndex T hT0).val - (index ⟨i, hi⟩).val = T % B - 1 - i := by
      dsimp only [index]
      rw [ojaSuffixIndex_val, terminalIndex_val]
      change T - 1 - ((T / B) * B + i) = T % B - 1 - i
      omega
    simpa only [hlag, mul_comm] using
      θ.temporal.observationCovariance_drift_le σ (index ⟨i, hi⟩)
        (terminalIndex T hT0) hord
  obtain ⟨hind, hint⟩ := conditional_ojaSuffix_independent_integrable (B := B)
    hp hT hκ θ.signal σ θ.noise
  have hmean := integral_affine_reverseProd Z hind hint (B : ℝ)⁻¹
  simp only [ojaSuffix_eq_selected]
  rw [hmean, ojaSuffixPopulation_def]
  apply short_oja_population_perturbation hq (Nat.mod_lt T hB).le C S _ ha hb hΓ
  · intro i hi
    rw [hC i hi, hS i hi]
    exact pca_conditionalObservationMean_sub_le hp hT hκ θ σ hsubg (index ⟨i, hi⟩)
  · intro i hi
    rw [hS i hi]
    exact hnorm _
  · exact hdrift
  · exact hnorm _

/-- Nonnegativity of the explicit radius, including its retained bias term. -/
theorem ojaBlockErrorRadius_nonneg {p k T B : ℕ} {K κ δ Γ μ σ : ℝ}
    (ha : 0 ≤ μ * δ + σ ^ 2) (hΓ : 0 ≤ Γ) :
    0 ≤ ojaBlockErrorRadius p k T B K κ δ Γ μ σ := by
  have hb : 0 ≤ ojaBiasScale p k T K κ δ μ σ := by
    rw [ojaBiasScale_def]
    exact ojaTruncationBias_nonneg ha p T
  rw [ojaBlockErrorRadius_def, ojaStochasticRadius_def]
  positivity

/-- The actual nonempty suffix has no larger stochastic fluctuation than a full block. -/
theorem conditional_ojaSuffix_product_failure {p k T B : ℕ} {δ Γ μ κ K : ℝ}
    (hp : 3 ≤ p) (hT : 2 ≤ T) (hκ : 0 < κ) (hB : 0 < B)
    (hδ : 0 < δ) (hμ : 1 ≤ μ)
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ)
    (hsubg : ∀ t, IsSubgaussianCovVec (fun x : Observation p ↦ x)
      (singleObservationLaw (θ.signal t) σ (θ.noise t)) (K * κ))
    (hπ : (p : ℝ) * Real.exp (-(B : ℝ) /
      (2 * ojaCenteredNormScale p k T K κ δ μ σ ^ 2)) ≤ 1 / (T : ℝ) ^ 2)
    (hq : 0 < T % B) :
    (conditionalPathLaw θ.noise (truncationRadius κ p T)).real {z |
      ojaStochasticRadius p k T B K κ δ μ σ (1 / (T : ℝ) ^ 2) <
        ‖ojaSuffix B (samplingPathMap θ.signal σ z) -
          ∫ z', ojaSuffix B (samplingPathMap θ.signal σ z')
            ∂conditionalPathLaw θ.noise (truncationRadius κ p T)‖} ≤ 1 / (T : ℝ) ^ 2 := by
  have hp0 : 0 < p := by omega
  have hbox := (pathCoordinateBox_pos hp0 hT hκ θ.noise).ne'
  have := isProbabilityMeasure_conditionalPathLaw θ.noise hbox
  let index := ojaSuffixIndex T B
  let Z (i : ℕ) (z : Fin T → Fin p → ℝ) :=
    selectedObservationOuter index i (samplingPathMap θ.signal σ z)
  obtain ⟨hind, hint⟩ := conditional_ojaSuffix_independent_integrable (B := B)
    hp0 hT hκ θ.signal σ θ.noise
  have hmean (i : ℕ) (hi : i < T % B) :
      (∫ z, Z i z ∂conditionalPathLaw θ.noise (truncationRadius κ p T)) =
        conditionalObservationMean θ.signal σ θ.noise (truncationRadius κ p T)
          (index ⟨i, hi⟩) := by
    simp only [Z, selectedObservationOuter_of_lt index hi, conditionalObservationMean_def]
  have ha : 0 ≤ μ * δ + σ ^ 2 :=
    add_nonneg (mul_nonneg (by linarith) hδ.le) (sq_nonneg σ)
  have hb : 0 ≤ ojaBiasScale p k T K κ δ μ σ := by
    rw [ojaBiasScale_def]
    exact ojaTruncationBias_nonneg ha p T
  have hlog : 0 ≤ Real.log ((p : ℝ) / (1 / (T : ℝ) ^ 2)) := by
    apply Real.log_nonneg
    simp only [one_div, div_inv_eq_mul]
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
    exact hp1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT1))
  have htail := short_near_identity_product_failure hp hq (Nat.mod_lt T hB).le
    Z hind hint (add_nonneg ha hb) (ojaCenteredNormScale_pos hδ hμ)
    (fun i hi ↦ by
      rw [hmean i hi]
      exact pca_conditionalObservationMean_norm_le hp0 hT hκ θ σ hsubg (index ⟨i, hi⟩))
    (fun i hi ↦ by
      rw [hmean i hi]
      simpa only [Z, selectedObservationOuter_of_lt index hi] using
        pca_ae_conditional_outer_deviation_le hp0 hT hκ θ σ hsubg (index ⟨i, hi⟩))
    hlog hπ
  simpa only [ojaStochasticRadius_def, ojaSuffix_eq_selected, Z, index] using htail

/-- The actual suffix obeys the same finite radius, including when its length is zero. -/
theorem conditional_ojaSuffixError_failure {p k T B : ℕ} {δ Γ μ κ K : ℝ}
    (hp : 3 ≤ p) (hT : 2 ≤ T) (hκ : 0 < κ) (hB : 0 < B)
    (hδ : 0 < δ) (hμ : 1 ≤ μ) (hΓ : 0 ≤ Γ)
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ)
    (hsubg : ∀ t, IsSubgaussianCovVec (fun x : Observation p ↦ x)
      (singleObservationLaw (θ.signal t) σ (θ.noise t)) (K * κ))
    (hπ : (p : ℝ) * Real.exp (-(B : ℝ) /
      (2 * ojaCenteredNormScale p k T K κ δ μ σ ^ 2)) ≤ 1 / (T : ℝ) ^ 2) :
    (conditionalPathLaw θ.noise (truncationRadius κ p T)).real {z |
      ojaBlockErrorRadius p k T B K κ δ Γ μ σ <
        ‖ojaSuffixError θ σ hB (by omega) (samplingPathMap θ.signal σ z)‖} ≤
          1 / (T : ℝ) ^ 2 := by
  have hT0 : 0 < T := by omega
  have ha : 0 ≤ μ * δ + σ ^ 2 :=
    add_nonneg (mul_nonneg (by linarith) hδ.le) (sq_nonneg σ)
  by_cases hzero : T % B = 0
  · have hΛ := ojaBlockErrorRadius_nonneg (B := B) (K := K) (κ := κ) (k := k) (T := T)
      (p := p) ha hΓ
    simp only [ojaSuffixError_eq_zero θ σ hB hT0 hzero, norm_zero, not_lt.mpr hΛ,
      Set.ofPred_false, measureReal_empty]
    positivity
  have hq : 0 < T % B := Nat.pos_of_ne_zero hzero
  have hbox := (pathCoordinateBox_pos (by omega) hT hκ θ.noise).ne'
  have := isProbabilityMeasure_conditionalPathLaw θ.noise hbox
  have htail := conditional_ojaSuffix_product_failure hp hT hκ hB hδ hμ θ σ hsubg hπ hq
  have hmean := conditional_ojaSuffix_mean_sub_le (by omega) hT hκ hB hΓ θ σ hsubg hq
  apply le_trans (measureReal_mono (μ := conditionalPathLaw θ.noise
    (truncationRadius κ p T)) ?_) htail
  intro z hz
  change ojaBlockErrorRadius p k T B K κ δ Γ μ σ <
    ‖ojaSuffixError θ σ hB hT0 (samplingPathMap θ.signal σ z)‖ at hz
  rw [ojaSuffixError_def, ojaBlockErrorRadius_def] at hz
  have htri := norm_add_le
    (ojaSuffix B (samplingPathMap θ.signal σ z) -
      ∫ z', ojaSuffix B (samplingPathMap θ.signal σ z')
        ∂conditionalPathLaw θ.noise (truncationRadius κ p T))
    ((∫ z', ojaSuffix B (samplingPathMap θ.signal σ z')
        ∂conditionalPathLaw θ.noise (truncationRadius κ p T)) -
      ojaSuffixPopulation θ σ hB hT0)
  rw [sub_add_sub_cancel] at htri
  change ojaStochasticRadius p k T B K κ δ μ σ (1 / (T : ℝ) ^ 2) < _
  linarith

/-- Counting the actual complete blocks before the union bound. -/
theorem conditional_ojaBlocks_failure_card {p k T B : ℕ} {δ Γ μ κ K : ℝ}
    (hp : 3 ≤ p) (hT : 2 ≤ T) (hκ : 0 < κ) (hB : 0 < B) (hΓ : 0 ≤ Γ)
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ)
    (hsubg : ∀ t, IsSubgaussianCovVec (fun x : Observation p ↦ x)
      (singleObservationLaw (θ.signal t) σ (θ.noise t)) (K * κ))
    (hπ : (p : ℝ) * Real.exp (-(B : ℝ) /
      (2 * ojaCenteredNormScale p k T K κ δ μ σ ^ 2)) ≤ 1 / (T : ℝ) ^ 2) :
    (conditionalPathLaw θ.noise (truncationRadius κ p T)).real {z |
      ∃ ℓ : Fin (T / B), ojaBlockErrorRadius p k T B K κ δ Γ μ σ <
        ‖ojaBlockError θ σ hB ℓ (samplingPathMap θ.signal σ z)‖} ≤
          ((T / B : ℕ) : ℝ) * (1 / (T : ℝ) ^ 2) := by
  have hbox := (pathCoordinateBox_pos (by omega) hT hκ θ.noise).ne'
  have := isProbabilityMeasure_conditionalPathLaw θ.noise hbox
  simp only [Set.ofPred_exists]
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ _ : Fin (T / B), 1 / (T : ℝ) ^ 2 := Finset.sum_le_sum fun ℓ _ ↦
      conditional_ojaBlockError_failure hp hT hκ hB hΓ θ σ hsubg hπ ℓ
    _ = _ := by simp

/-- Complete blocks and the possibly incomplete suffix together use at most `T`
nonempty segments, so their joint conditional failure budget is still `1/T`. -/
theorem conditional_ojaSegments_failure {p k T B : ℕ} {δ Γ μ κ K : ℝ}
    (hp : 3 ≤ p) (hT : 2 ≤ T) (hκ : 0 < κ) (hB : 0 < B)
    (hδ : 0 < δ) (hμ : 1 ≤ μ) (hΓ : 0 ≤ Γ)
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ)
    (hsubg : ∀ t, IsSubgaussianCovVec (fun x : Observation p ↦ x)
      (singleObservationLaw (θ.signal t) σ (θ.noise t)) (K * κ))
    (hπ : (p : ℝ) * Real.exp (-(B : ℝ) /
      (2 * ojaCenteredNormScale p k T K κ δ μ σ ^ 2)) ≤ 1 / (T : ℝ) ^ 2) :
    (conditionalPathLaw θ.noise (truncationRadius κ p T)).real {z |
      (∃ ℓ : Fin (T / B), ojaBlockErrorRadius p k T B K κ δ Γ μ σ <
        ‖ojaBlockError θ σ hB ℓ (samplingPathMap θ.signal σ z)‖) ∨
      ojaBlockErrorRadius p k T B K κ δ Γ μ σ <
        ‖ojaSuffixError θ σ hB (by omega) (samplingPathMap θ.signal σ z)‖} ≤
          1 / (T : ℝ) := by
  have hT0 : 0 < T := by omega
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT0
  have hbox := (pathCoordinateBox_pos (by omega) hT hκ θ.noise).ne'
  have := isProbabilityMeasure_conditionalPathLaw θ.noise hbox
  by_cases hzero : T % B = 0
  · have ha : 0 ≤ μ * δ + σ ^ 2 :=
      add_nonneg (mul_nonneg (by linarith) hδ.le) (sq_nonneg σ)
    have hΛ := ojaBlockErrorRadius_nonneg (B := B) (K := K) (κ := κ) (k := k) (T := T)
      (p := p) ha hΓ
    simp only [ojaSuffixError_eq_zero θ σ hB hT0 hzero, norm_zero, not_lt.mpr hΛ, or_false]
    exact conditional_ojaBlocks_failure hp hT hκ hB hΓ θ σ hsubg hπ
  have hB2 : 1 < B := by
    by_contra hn
    have hB1 : B = 1 := by omega
    simp only [hB1, Nat.mod_one] at hzero
    exact hzero trivial
  have hcount : ((T / B : ℕ) : ℝ) + 1 ≤ (T : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.div_lt_self hT0 hB2)
  have hblocks := conditional_ojaBlocks_failure_card hp hT hκ hB hΓ θ σ hsubg hπ
  have hsuffix := conditional_ojaSuffixError_failure hp hT hκ hB hδ hμ hΓ θ σ hsubg hπ
  rw [Set.ofPred_or]
  apply (measureReal_union_le _ _).trans
  apply (add_le_add hblocks hsuffix).trans
  calc
    _ = (((T / B : ℕ) : ℝ) + 1) * (1 / (T : ℝ) ^ 2) := by ring
    _ ≤ (T : ℝ) * (1 / (T : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = 1 / (T : ℝ) := by field_simp

/-- Measurability of the joint complete-block and actual-suffix failure event. -/
theorem measurableSet_ojaSegments_failure {p k T B : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (hB : 0 < B) (hT : 0 < T) (Λ : ℝ) :
    MeasurableSet {x | (∃ ℓ : Fin (T / B), Λ < ‖ojaBlockError θ σ hB ℓ x‖) ∨
      Λ < ‖ojaSuffixError θ σ hB hT x‖} := by
  rw [Set.ofPred_or]
  exact (measurableSet_ojaBlocks_failure θ σ hB Λ).union
    (measurableSet_lt measurable_const (continuous_ojaSuffixError θ σ hB hT).norm.measurable)

/-- Full finite-stream concentration for every Oja segment, including the true terminal
suffix at the original learning rate. Removing conditioning costs only the discarded mass. -/
theorem pca_ojaSegments_failure {p k T B : ℕ} {δ Γ μ κ K : ℝ}
    (hp : 3 ≤ p) (hT : 2 ≤ T) (hκ : 0 < κ) (hB : 0 < B)
    (hδ : 0 < δ) (hμ : 1 ≤ μ) (hΓ : 0 ≤ Γ)
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ)
    (hsubg : ∀ t, IsSubgaussianCovVec (fun x : Observation p ↦ x)
      (singleObservationLaw (θ.signal t) σ (θ.noise t)) (K * κ))
    (hπ : (p : ℝ) * Real.exp (-(B : ℝ) /
      (2 * ojaCenteredNormScale p k T K κ δ μ σ ^ 2)) ≤ 1 / (T : ℝ) ^ 2) :
    (θ.law σ).real {x |
      (∃ ℓ : Fin (T / B), ojaBlockErrorRadius p k T B K κ δ Γ μ σ <
        ‖ojaBlockError θ σ hB ℓ x‖) ∨
      ojaBlockErrorRadius p k T B K κ δ Γ μ σ < ‖ojaSuffixError θ σ hB (by omega) x‖} ≤
        2 / (T : ℝ) := by
  have hcond := conditional_ojaSegments_failure hp hT hκ hB hδ hμ hΓ θ σ hsubg hπ
  have hs := measurableSet_pathCoordinateBox p T (truncationRadius κ p T)
  have hgood : 1 - 1 / (T : ℝ) ≤ (standardizedPathLaw θ.noise).real
      (pathCoordinateBox p T (truncationRadius κ p T)) := by
    simpa only [pathCoordinateBox_def] using
      lemmaTwentyOne (by omega) (by omega) hκ θ.noise
  have hmass := measureReal_add_measureReal_compl (μ := standardizedPathLaw θ.noise) hs
  rw [probReal_univ] at hmass
  have hbad : (standardizedPathLaw θ.noise).real
      (pathCoordinateBox p T (truncationRadius κ p T))ᶜ ≤ 1 / (T : ℝ) := by linarith
  have htransfer := measureReal_le_cond_add_compl (standardizedPathLaw θ.noise) hs
    {z | (∃ ℓ : Fin (T / B), ojaBlockErrorRadius p k T B K κ δ Γ μ σ <
        ‖ojaBlockError θ σ hB ℓ (samplingPathMap θ.signal σ z)‖) ∨
      ojaBlockErrorRadius p k T B K κ δ Γ μ σ <
        ‖ojaSuffixError θ σ hB (by omega) (samplingPathMap θ.signal σ z)‖}
  rw [← conditionalPathLaw_def] at htransfer
  have hresult := htransfer.trans (add_le_add hcond hbad)
  rw [PCAParameter.law_def, observationPathLaw_eq_sampling_map, Measure.real,
    Measure.map_apply (measurable_samplingPathMap θ.signal σ)
      (measurableSet_ojaSegments_failure θ σ hB (by omega) _)]
  change (standardizedPathLaw θ.noise).real {z |
    (∃ ℓ : Fin (T / B), ojaBlockErrorRadius p k T B K κ δ Γ μ σ <
      ‖ojaBlockError θ σ hB ℓ (samplingPathMap θ.signal σ z)‖) ∨
    ojaBlockErrorRadius p k T B K κ δ Γ μ σ <
      ‖ojaSuffixError θ σ hB (by omega) (samplingPathMap θ.signal σ z)‖} ≤ 2 / (T : ℝ)
  exact hresult.trans_eq (by ring)

/-- A universal constant controls all actual segments simultaneously. This statement has
no divisibility assumption on the horizon and has no assumed data-error event. -/
theorem exists_pca_oja_all_segments_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {p k T B : ℕ} {δ Γ μ κ : ℝ},
      3 ≤ p → ∀ (hT : 2 ≤ T), 0 < κ → ∀ (hB : 0 < B), 0 < δ → 1 ≤ μ → 0 ≤ Γ →
      ∀ (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ),
        2 * ojaCenteredNormScale p k T K κ δ μ σ ^ 2 *
          Real.log ((p : ℝ) * (T : ℝ) ^ 2) ≤ (B : ℝ) →
        (θ.law σ).real {x |
          (∃ ℓ : Fin (T / B), ojaBlockErrorRadius p k T B K κ δ Γ μ σ <
            ‖ojaBlockError θ σ hB ℓ x‖) ∨
          ojaBlockErrorRadius p k T B K κ δ Γ μ σ <
            ‖ojaSuffixError θ σ hB (by omega) x‖} ≤ 2 / (T : ℝ) := by
  obtain ⟨K, hK, hsubg⟩ := exists_isSubgaussianCovVec_singleObservationLaw
  refine ⟨K, hK, ?_⟩
  intro p k T B δ Γ μ κ hp hT hκ hB hδ hμ hΓ θ σ hsize
  exact pca_ojaSegments_failure hp hT hκ hB hδ hμ hΓ θ σ
    (fun t ↦ hsubg hκ (θ.signal t) σ (θ.noise t))
    (oja_block_size_tail_condition (by omega) (by omega)
      (ojaCenteredNormScale_pos hδ hμ) hsize)

end

end

end Papers.arxiv_1902_03223
