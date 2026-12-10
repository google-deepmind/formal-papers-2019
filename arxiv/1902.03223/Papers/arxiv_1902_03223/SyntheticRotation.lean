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

public import Papers.arxiv_1902_03223.SyntheticRotationGeometry
public import Papers.arxiv_1902_03223.IsotropicSignal
public import Papers.arxiv_1902_03223.GaussianNoise
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The actual synthetic rotation model

For arbitrary independent parameters `0 < Γ < δ`, the infinite signal path rotates by the
same angle `arcsin (Γ / δ)` at every step. Every finite prefix has exact covariance drift `Γ`,
constant nonzero signal eigenvalues `δ`, and genuine independent Gaussian observations.
There is no relation between the observation horizon and the drift budget. The accumulated
angle is unbounded for each fixed positive budget, so the construction permits repeated turns.
The initial ambient orthogonal matrix is the identity; the first `k` columns form the initial
coordinate frame.

The experimental dimensions `p = 100`, `k = 5`, and signal strength `δ = 1` give a convenient
specialization. Observation noise remains a free argument of the resulting probability law.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator

/-- The same angular increment is used at every step, independently of the horizon. -/
def syntheticRotationAngle (δ Γ : ℝ) (t : ℕ) : ℝ :=
  (t : ℝ) * Real.arcsin (Γ / δ)

theorem syntheticRotationAngle_def (δ Γ : ℝ) (t : ℕ) :
    syntheticRotationAngle δ Γ t = (t : ℝ) * Real.arcsin (Γ / δ) := by rfl

/-- The signal path exists for every natural time; finite models take its prefixes. -/
def syntheticRotationSignal {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    (δ Γ : ℝ) (t : ℕ) : SignalMatrix p k :=
  Real.sqrt δ • syntheticRotationFrame hk hkp (syntheticRotationAngle δ Γ t)

theorem syntheticRotationSignal_def {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    (δ Γ : ℝ) (t : ℕ) :
    syntheticRotationSignal hk hkp δ Γ t =
      Real.sqrt δ • syntheticRotationFrame hk hkp (syntheticRotationAngle δ Γ t) := by rfl

/-- Every nonzero signal covariance eigenvalue is the same fixed positive spike size. -/
theorem syntheticRotationSignal_singularValue {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    {δ : ℝ} (hδ : 0 ≤ δ) (Γ : ℝ) (t i : ℕ) (hi : i < k) :
    (signalCovariance (syntheticRotationSignal hk hkp δ Γ t)).singularValue i = δ := by
  exact isotropic_signalCovariance_singularValue
    (syntheticRotationFrame_orthonormal hk hkp _) hδ hi

/-- Consecutive angles have the same increment through arbitrarily many complete turns. -/
theorem syntheticRotationAngle_step (δ Γ : ℝ) (t : ℕ) :
    syntheticRotationAngle δ Γ (t + 1) - syntheticRotationAngle δ Γ t =
      Real.arcsin (Γ / δ) := by
  simp only [syntheticRotationAngle_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Appendix I.1's one-plane construction saturates the covariance drift budget at every step. -/
theorem syntheticRotationSignal_drift {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    {δ Γ : ℝ} (hδ : 0 < δ) (hΓ : 0 < Γ) (hΓδ : Γ < δ) (t : ℕ) :
    Matrix.spectralNorm
      (signalCovariance (syntheticRotationSignal hk hkp δ Γ (t + 1)) -
        signalCovariance (syntheticRotationSignal hk hkp δ Γ t)) = Γ := by
  have hratio : 0 < Γ / δ := div_pos hΓ hδ
  have hratio_one : Γ / δ < 1 := (div_lt_one hδ).mpr hΓδ
  simp only [syntheticRotationSignal_def]
  rw [isotropic_covariance_drift _ _ hδ.le,
    syntheticRotationFrame_projector_distance hk hkp, syntheticRotationAngle_step,
    Real.sin_arcsin (by linarith) hratio_one.le, abs_of_pos hratio]
  field_simp [hδ.ne']

/-- No consecutive covariance matrices coincide when the drift budget is positive. -/
theorem syntheticRotationSignal_covariance_ne {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    {δ Γ : ℝ} (hδ : 0 < δ) (hΓ : 0 < Γ) (hΓδ : Γ < δ) (t : ℕ) :
    signalCovariance (syntheticRotationSignal hk hkp δ Γ (t + 1)) ≠
      signalCovariance (syntheticRotationSignal hk hkp δ Γ t) := by
  intro heq
  have hnorm := syntheticRotationSignal_drift hk hkp hδ hΓ hΓδ t
  rw [heq, sub_self, Matrix.spectralNorm_zero] at hnorm
  exact hΓ.ne' hnorm.symm

/-- Isotropic observation noise does not change the exact drift of the rotating covariance. -/
theorem syntheticRotationSignal_observation_drift {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    {δ Γ : ℝ} (hδ : 0 < δ) (hΓ : 0 < Γ) (hΓδ : Γ < δ) (σ : ℝ) (t : ℕ) :
    Matrix.spectralNorm
      (observationCovariance (syntheticRotationSignal hk hkp δ Γ (t + 1)) σ -
        observationCovariance (syntheticRotationSignal hk hkp δ Γ t) σ) = Γ := by
  simpa only [observationCovariance_def, add_sub_add_right_eq_sub] using
    syntheticRotationSignal_drift hk hkp hδ hΓ hΓδ t

/-- For each fixed positive budget, the accumulated angle exceeds every finite target. -/
theorem syntheticRotationAngle_unbounded {δ Γ : ℝ} (hδ : 0 < δ) (hΓ : 0 < Γ)
    (target : ℝ) : ∃ t : ℕ, target < syntheticRotationAngle δ Γ t := by
  have hangle : 0 < Real.arcsin (Γ / δ) := Real.arcsin_pos.mpr (div_pos hΓ hδ)
  obtain ⟨t, ht⟩ := exists_nat_gt (target / Real.arcsin (Γ / δ))
  exact ⟨t, (div_lt_iff₀ hangle).mp ht⟩

/-- Every finite prefix belongs to the full temporal uncertainty class, with `μ = 1`. -/
theorem syntheticRotationSignal_temporal {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    (T : ℕ) {δ Γ : ℝ} (hδ : 0 < δ) (hΓ : 0 < Γ) (hΓδ : Γ < δ) :
    InTemporalUncertainty δ Γ 1
      (fun t : Fin T ↦ syntheticRotationSignal hk hkp δ Γ t.val) := by
  apply isotropic_inTemporalUncertainty
    (fun t : Fin T ↦ syntheticRotationFrame_orthonormal hk hkp
      (syntheticRotationAngle δ Γ t.val)) hk hδ.le le_rfl
  intro t u htu
  have hd := syntheticRotationSignal_drift hk hkp hδ hΓ hΓδ t.val
  rw [htu] at hd
  simpa only [syntheticRotationSignal_def, isotropic_covariance_drift _ _ hδ.le] using hd.le

/-- The rotating experimental family with genuine i.i.d. standard Gaussian coordinates.
The constructor accepts the drift budget `Γ` and observation horizon `T` independently. -/
def syntheticRotationPCAParameter {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    (T : ℕ) (δ Γ : ℝ) (hδ : 0 < δ) (hΓ : 0 < Γ) (hΓδ : Γ < δ) :
    PCAParameter p k T δ Γ 1 2 :=
  gaussianPCAParameter (fun t : Fin T ↦ syntheticRotationSignal hk hkp δ Γ t.val)
    (syntheticRotationSignal_temporal hk hkp T hδ hΓ hΓδ)
    (by norm_num) (by norm_num)

theorem syntheticRotationPCAParameter_signal {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    (T : ℕ) (δ Γ : ℝ) (hδ : 0 < δ) (hΓ : 0 < Γ) (hΓδ : Γ < δ) (t : Fin T) :
    (syntheticRotationPCAParameter hk hkp T δ Γ hδ hΓ hΓδ).signal t =
      syntheticRotationSignal hk hkp δ Γ t.val := by
  exact congrFun (gaussianPCAParameter_signal _ _ _ _) t

/-- The full path law is exactly the product of its actual rotating Gaussian covariances. -/
theorem syntheticRotationPCAParameter_law {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    (T : ℕ) (δ Γ : ℝ) (hδ : 0 < δ) (hΓ : 0 < Γ) (hΓδ : Γ < δ) (σ : ℝ) :
    (syntheticRotationPCAParameter hk hkp T δ Γ hδ hΓ hΓδ).law σ =
      Measure.pi (fun t : Fin T ↦ multivariateGaussian 0
        (observationCovariance (syntheticRotationSignal hk hkp δ Γ t.val) σ)) := by
  exact gaussianPCAParameter_law _ _ _ _ σ

/-- All observation coordinates use the same genuine standard Gaussian base law. -/
theorem syntheticRotationPCAParameter_hasCommonCoordinateLaw {p k : ℕ} (hk : 0 < k)
    (hkp : k < p) (T : ℕ) (δ Γ : ℝ) (hδ : 0 < δ) (hΓ : 0 < Γ) (hΓδ : Γ < δ) :
    HasCommonCoordinateLaw (syntheticRotationPCAParameter hk hkp T δ Γ hδ hΓ hΓδ) := by
  exact gaussianPCAParameter_hasCommonCoordinateLaw _ _ _ _

/-- The synthetic experiments' dimensions and signal strength, at any independent drift/horizon. -/
def syntheticRotationParameter (T : ℕ) (Γ : ℝ) (hΓ : 0 < Γ) (hΓlt : Γ < 1) :
    PCAParameter 100 5 T 1 Γ 1 2 :=
  syntheticRotationPCAParameter (by decide) (by decide) T 1 Γ (by norm_num) hΓ hΓlt

theorem syntheticRotationParameter_hasCommonCoordinateLaw (T : ℕ) (Γ : ℝ)
    (hΓ : 0 < Γ) (hΓlt : Γ < 1) :
    HasCommonCoordinateLaw (syntheticRotationParameter T Γ hΓ hΓlt) := by
  exact syntheticRotationPCAParameter_hasCommonCoordinateLaw _ _ _ _ _ _ _ _

theorem syntheticRotationParameter_signal (T : ℕ) (Γ : ℝ) (hΓ : 0 < Γ) (hΓlt : Γ < 1)
    (t : Fin T) :
    (syntheticRotationParameter T Γ hΓ hΓlt).signal t =
      syntheticRotationFrame (by decide : 0 < 5) (by decide : 5 < 100)
        ((t.val : ℝ) * Real.arcsin Γ) := by
  simp only [syntheticRotationParameter, syntheticRotationPCAParameter_signal,
    syntheticRotationSignal_def, syntheticRotationAngle_def, Real.sqrt_one, one_smul, div_one]

/-- The experimental instance has genuine positive covariance drift at every adjacent pair. -/
theorem syntheticRotationParameter_drift (T : ℕ) (Γ : ℝ) (hΓ : 0 < Γ) (hΓlt : Γ < 1)
    (t u : Fin T) (htu : t.val + 1 = u.val) :
    Matrix.spectralNorm
      (signalCovariance ((syntheticRotationParameter T Γ hΓ hΓlt).signal u) -
        signalCovariance ((syntheticRotationParameter T Γ hΓ hΓlt).signal t)) = Γ := by
  have h := syntheticRotationSignal_drift (by decide : 0 < 5) (by decide : 5 < 100)
    (by norm_num : (0 : ℝ) < 1) hΓ hΓlt t.val
  rw [htu] at h
  simpa only [syntheticRotationParameter, syntheticRotationPCAParameter_signal] using h

end

end

end Papers.arxiv_1902_03223
