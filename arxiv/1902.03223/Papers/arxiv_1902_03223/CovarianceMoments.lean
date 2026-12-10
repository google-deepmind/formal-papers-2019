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

public import Papers.arxiv_1902_03223.SubGaussianModel
public import PaperLib.Analysis.Matrix.LinearPerturbation
public import PaperLib.Analysis.Matrix.Loewner.Integral

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-!
# Matrix moments for covariance estimation

The variance calculation retains the covariance trace and operator norm separately. Thus a
rank-`k` signal contributes `k`, rather than the ambient dimension, to its trace factor.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

/-- A single observation's actual uncentered sample covariance. -/
def observationOuter {p : ℕ} (x : Observation p) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.vecMulVec x.ofLp x.ofLp

theorem observationOuter_def {p : ℕ} (x : Observation p) :
    observationOuter x = Matrix.vecMulVec x.ofLp x.ofLp := by rfl

theorem continuous_observationOuter (p : ℕ) :
    Continuous (observationOuter : Observation p → Matrix (Fin p) (Fin p) ℝ) := by
  rw [show observationOuter = fun x : Observation p ↦ Matrix.vecMulVec x.ofLp x.ofLp by rfl]
  exact continuous_matrix fun i j ↦
    (PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j)

theorem observationOuter_posSemidef {p : ℕ} (x : Observation p) :
    (observationOuter x).PosSemidef := by
  simpa only [observationOuter_def, star_trivial] using
    Matrix.posSemidef_vecMulVec_self_star x.ofLp

theorem norm_observationOuter {p : ℕ} (x : Observation p) :
    ‖observationOuter x‖ = ‖x‖ ^ 2 := by
  rw [observationOuter_def, ← Matrix.l2_opNorm_toEuclideanCLM,
    Matrix.norm_toEuclideanCLM_vecMulVec]
  simp only [WithLp.toLp_ofLp, sq]

theorem observationOuter_toEuclideanLin {p : ℕ} (x u : Observation p) :
    (observationOuter x).toEuclideanLin u = ⟪x, u⟫ • x := by
  rw [← Matrix.toEuclideanCLM_apply, observationOuter_def,
    Matrix.toEuclideanCLM_vecMulVec]
  rfl

theorem inner_observationOuter_sq {p : ℕ} (x u : Observation p) :
    ⟪u, ((observationOuter x) ^ 2).toEuclideanLin u⟫ = ‖x‖ ^ 2 * ⟪x, u⟫ ^ 2 := by
  rw [sq, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  -- Express the composed Euclidean linear maps as two applications of the outer product.
  change ⟪u, (observationOuter x).toEuclideanLin ((observationOuter x).toEuclideanLin u)⟫ = _
  simp only [observationOuter_toEuclideanLin, inner_smul_right,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm u x]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Ω → Observation p} {K : ℝ}

/-- Products of the norm and a directional projection preserve the effective covariance trace.
This is the mixed fourth moment required by matrix Bernstein. -/
theorem integral_norm_sq_mul_inner_sq_le (hX : IsSubgaussianCovVec X μ K)
    (u : Observation p) :
    (∫ ω, ‖X ω‖ ^ 2 * ⟪X ω, u⟫ ^ 2 ∂μ) ≤
      2 * K ^ 4 * (TauCeti.covMatrix (μ.map X)).trace * (∫ ω, ⟪X ω, u⟫ ^ 2 ∂μ) := by
  have hproperties := hX
  obtain ⟨hK, hLp, hmean, hdirectional⟩ := hproperties
  obtain ⟨hinnerMem, hinnerBound⟩ := hdirectional u
  have hnm := hLp.aestronglyMeasurable.norm
  have him : AEStronglyMeasurable (fun ω ↦ ⟪X ω, u⟫) μ :=
    hLp.aestronglyMeasurable.inner aestronglyMeasurable_const
  have hm := memOrliczPsi_one_mul_of_memOrliczPsi_two hnm him
    hX.memOrliczPsi_two_norm hinnerMem
  have hmoment := integral_sq_le_of_memOrliczPsi_one (hnm.mul him) hm
  have hprod := psiOrliczNorm_one_mul_le_mul_psiOrliczNorm_two hnm him
    hX.memOrliczPsi_two_norm hinnerMem
  have hbound := hprod.trans (mul_le_mul hX.psiOrliczNorm_two_norm_le hinnerBound
    (psiOrliczNorm_nonneg 2 _ μ) (by positivity))
  have hsq := pow_le_pow_left₀ (psiOrliczNorm_nonneg 1 _ μ) hbound 2
  have htrace : 0 ≤ (TauCeti.covMatrix (μ.map X)).trace := by
    rw [← integral_norm_sq_eq_trace_covMatrix hLp hmean]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hsecond : 0 ≤ ∫ ω, ⟪X ω, u⟫ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  simp only [mul_pow, Real.sq_sqrt htrace, Real.sq_sqrt hsecond] at hsq
  -- Unfold the scalar product function in the Orlicz second-moment estimate.
  change (∫ ω, (‖X ω‖ * ⟪X ω, u⟫) ^ 2 ∂μ) ≤
    2 * psiOrliczNorm 1 (fun ω ↦ ‖X ω‖ * ⟪X ω, u⟫) μ ^ 2 at hmoment
  simp only [mul_pow] at hmoment
  nlinarith

omit [IsProbabilityMeasure μ] in
theorem integrable_observationOuter (hX : MemLp X 2 μ) :
    Integrable (fun ω ↦ observationOuter (X ω)) μ := by
  apply Matrix.integrable_iff_forall_integrable_apply.mpr
  intro i j
  exact (hX.eval_piLp i).integrable_mul (hX.eval_piLp j)

/-- The matrix expectation is the actual covariance, rather than an assumed proxy. -/
theorem integral_observationOuter (hX : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0) :
    (∫ ω, observationOuter (X ω) ∂μ) = TauCeti.covMatrix (μ.map X) := by
  ext i j
  rw [Matrix.integral_apply (integrable_observationOuter hX),
    covMatrix_map_apply_eq_integral_mul hX hmean]
  rfl

/-- Centering an outer product by its actual covariance gives zero matrix mean. -/
theorem integral_centered_observationOuter (hX : IsSubgaussianCovVec X μ K) :
    (∫ ω, observationOuter (X ω) - TauCeti.covMatrix (μ.map X) ∂μ) = 0 := by
  obtain ⟨_, hLp, hmean, _⟩ := hX
  rw [integral_sub (integrable_observationOuter hLp) (integrable_const _),
    integral_observationOuter hLp hmean, integral_const, probReal_univ, one_smul, sub_self]

theorem integrable_observationOuter_sq (hX : IsSubgaussianCovVec X μ K) :
    Integrable (fun ω ↦ (observationOuter (X ω)) ^ 2) μ := by
  have hproperties := hX
  obtain ⟨_, hLp, _, _⟩ := hproperties
  have hsq_m : AEStronglyMeasurable (fun ω ↦ ‖X ω‖ ^ 2) μ :=
    (continuous_pow 2).comp_aestronglyMeasurable hLp.aestronglyMeasurable.norm
  have hfour := (hX.memOrliczPsi_one_norm_sq.memLp zero_lt_one hsq_m 2).integrable_sq
  have houter := (continuous_observationOuter p).comp_aestronglyMeasurable
    hLp.aestronglyMeasurable
  exact hfour.mono' ((continuous_pow 2).comp_aestronglyMeasurable houter)
    (ae_of_all μ fun ω ↦ by
      simpa only [norm_observationOuter] using norm_pow_le' (observationOuter (X ω)) (by omega))

/-- Subtracting the true mean can only decrease a symmetric matrix's Loewner variance. -/
theorem integral_matrix_sq_sub_mean_le {Y : Ω → Matrix (Fin p) (Fin p) ℝ}
    (hY : Integrable Y μ) (hYsq : Integrable (fun ω ↦ (Y ω) ^ 2) μ)
    (hYsymm : ∀ᵐ ω ∂μ, (Y ω).IsSymm) :
    (∫ ω, (Y ω - ∫ ω', Y ω' ∂μ) ^ 2 ∂μ) ≤ ∫ ω, (Y ω) ^ 2 ∂μ := by
  set m : Matrix (Fin p) (Fin p) ℝ := ∫ ω', Y ω' ∂μ
  let Lmul : Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M * m
        map_add' := fun M N ↦ add_mul M N m
        map_smul' := fun c M ↦ smul_mul_assoc c M m }
  let Rmul : Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ m * M
        map_add' := fun M N ↦ mul_add m M N
        map_smul' := fun c M ↦ mul_smul_comm c m M }
  have h1 : Integrable (fun ω ↦ Y ω * m) μ := Lmul.integrable_comp hY
  have h2 : Integrable (fun ω ↦ m * Y ω) μ := Rmul.integrable_comp hY
  have hsub1 : Integrable (fun ω ↦ (Y ω) ^ 2 - Y ω * m) μ := hYsq.sub h1
  have hsub2 : Integrable (fun ω ↦ (Y ω) ^ 2 - Y ω * m - m * Y ω) μ := hsub1.sub h2
  have hexpand (ω : Ω) :
      (Y ω - m) ^ 2 = ((Y ω) ^ 2 - Y ω * m - m * Y ω) + m ^ 2 := by
    simp only [sq]
    noncomm_ring
  have hint_eq : (∫ ω, (Y ω - m) ^ 2 ∂μ) = (∫ ω, (Y ω) ^ 2 ∂μ) - m ^ 2 := by
    simp_rw [hexpand]
    rw [integral_add hsub2 (integrable_const _), integral_sub hsub1 h2,
      integral_sub hYsq h1, integral_const, probReal_univ, one_smul]
    have hL : (∫ ω, Y ω * m ∂μ) = m * m := Lmul.integral_comp_comm hY
    have hR : (∫ ω, m * Y ω ∂μ) = m * m := Rmul.integral_comp_comm hY
    rw [hL, hR, ← sq]
    abel
  rw [hint_eq, Matrix.le_iff]
  have hm : m.IsSymm := Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_integral
    (hYsymm.mono fun _ h ↦ Matrix.isHermitian_iff_isSymm.mpr h))
  simpa only [sub_sub_cancel, sq, Matrix.conjTranspose_eq_transpose_of_trivial, hm.eq] using
    Matrix.posSemidef_conjTranspose_mul_self m

omit [IsProbabilityMeasure μ] in
/-- Evaluation of a directional quadratic form commutes with matrix integration. -/
theorem inner_integral_matrix {Y : Ω → Matrix (Fin p) (Fin p) ℝ}
    (hY : Integrable Y μ) (u : Observation p) :
    ⟪u, (∫ ω, Y ω ∂μ).toEuclideanLin u⟫ = ∫ ω, ⟪u, (Y ω).toEuclideanLin u⟫ ∂μ := by
  let L : Matrix (Fin p) (Fin p) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ ⟪u, M.toEuclideanLin u⟫
      map_add' := fun M N ↦ by simp [map_add, inner_add_right]
      map_smul' := fun c M ↦ by simp [map_smul, inner_smul_right] }
  exact (L.integral_comp_comm hY).symm

/-- The uncentered outer-product square has an effective-trace Loewner moment bound. -/
theorem integral_observationOuter_sq_le (hX : IsSubgaussianCovVec X μ K) :
    (∫ ω, (observationOuter (X ω)) ^ 2 ∂μ) ≤
      (2 * K ^ 4 * (TauCeti.covMatrix (μ.map X)).trace) • TauCeti.covMatrix (μ.map X) := by
  have hproperties := hX
  obtain ⟨_, hLp, hmean, _⟩ := hproperties
  have htrace : 0 ≤ (TauCeti.covMatrix (μ.map X)).trace := by
    rw [← integral_norm_sq_eq_trace_covMatrix hLp hmean]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hcov : (TauCeti.covMatrix (μ.map X)).PosSemidef := by
    rw [← integral_observationOuter hLp hmean]
    exact Matrix.PosSemidef.integral (ae_of_all μ fun ω ↦ observationOuter_posSemidef (X ω))
  have hquad (u : Observation p) :
      ⟪u, (∫ ω, (observationOuter (X ω)) ^ 2 ∂μ).toEuclideanLin u⟫ ≤
        ⟪u, ((2 * K ^ 4 * (TauCeti.covMatrix (μ.map X)).trace) •
          TauCeti.covMatrix (μ.map X)).toEuclideanLin u⟫ := by
    rw [inner_integral_matrix (integrable_observationOuter_sq hX),
      show (fun ω ↦ ⟪u, ((observationOuter (X ω)) ^ 2).toEuclideanLin u⟫) =
        (fun ω ↦ ‖X ω‖ ^ 2 * ⟪X ω, u⟫ ^ 2) by
        funext ω; exact inner_observationOuter_sq (X ω) u,
      map_smul, LinearMap.smul_apply, inner_smul_right,
      ← integral_inner_sq_eq_quadForm_covMatrix hLp hmean u]
    exact integral_norm_sq_mul_inner_sq_le hX u
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(hcov.smul (by positivity)).isHermitian.sub
    (Matrix.isHermitian_integral (ae_of_all μ fun ω ↦
      (observationOuter_posSemidef (X ω)).isHermitian.pow 2)), fun u ↦ ?_⟩
  have h := hquad (WithLp.toLp 2 u)
  simp only [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM] at h
  simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] using sub_nonneg.mpr h

/-- The centered sample-covariance summand has the same effective-trace variance proxy. -/
theorem integral_centered_observationOuter_sq_le (hX : IsSubgaussianCovVec X μ K) :
    (∫ ω, (observationOuter (X ω) - TauCeti.covMatrix (μ.map X)) ^ 2 ∂μ) ≤
      (2 * K ^ 4 * (TauCeti.covMatrix (μ.map X)).trace) • TauCeti.covMatrix (μ.map X) := by
  have hproperties := hX
  obtain ⟨_, hLp, hmean, _⟩ := hproperties
  have hcenter := integral_matrix_sq_sub_mean_le (integrable_observationOuter hLp)
    (integrable_observationOuter_sq hX) (ae_of_all μ fun ω ↦
      Matrix.isHermitian_iff_isSymm.mp (observationOuter_posSemidef (X ω)).isHermitian)
  rw [integral_observationOuter hLp hmean] at hcenter
  exact hcenter.trans (integral_observationOuter_sq_le hX)

/-- The operator norm of the matrix variance has the trace-times-operator-norm scale. -/
theorem norm_integral_centered_observationOuter_sq_le (hX : IsSubgaussianCovVec X μ K) :
    ‖∫ ω, (observationOuter (X ω) - TauCeti.covMatrix (μ.map X)) ^ 2 ∂μ‖ ≤
      2 * K ^ 4 * (TauCeti.covMatrix (μ.map X)).trace * ‖TauCeti.covMatrix (μ.map X)‖ := by
  have hproperties := hX
  obtain ⟨_, hLp, hmean, _⟩ := hproperties
  have htrace : 0 ≤ (TauCeti.covMatrix (μ.map X)).trace := by
    rw [← integral_norm_sq_eq_trace_covMatrix hLp hmean]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hpsd : (∫ ω, (observationOuter (X ω) - TauCeti.covMatrix (μ.map X)) ^ 2 ∂μ).PosSemidef := by
    apply Matrix.PosSemidef.integral (ae_of_all μ fun ω ↦ ?_)
    have hsymm := Matrix.isHermitian_iff_isSymm.mp
      ((observationOuter_posSemidef (X ω)).isHermitian.sub
        (TauCeti.isHermitian_covMatrix (μ.map X)))
    simpa only [sq, Matrix.conjTranspose_eq_transpose_of_trivial, hsymm.eq] using
      Matrix.posSemidef_conjTranspose_mul_self
        (observationOuter (X ω) - TauCeti.covMatrix (μ.map X))
  have hle := integral_centered_observationOuter_sq_le hX
  have hright : ((2 * K ^ 4 * (TauCeti.covMatrix (μ.map X)).trace) •
      TauCeti.covMatrix (μ.map X)).PosSemidef := by
    simpa only [add_sub_cancel] using hpsd.add (Matrix.le_iff.mp hle)
  have h : ‖∫ ω, (observationOuter (X ω) - TauCeti.covMatrix (μ.map X)) ^ 2 ∂μ‖ ≤
      ‖(2 * K ^ 4 * (TauCeti.covMatrix (μ.map X)).trace) •
        TauCeti.covMatrix (μ.map X)‖ := by
    by_cases hp : 0 < p
    · let : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
      rw [hpsd.l2_opNorm_eq_eigenvalues₀_zero, hright.l2_opNorm_eq_eigenvalues₀_zero]
      exact hpsd.isHermitian.eigenvalues₀_le_eigenvalues₀ hright.isHermitian hle _
    · have hp0 : p = 0 := by omega
      subst p
      exact le_of_eq (congrArg norm (Subsingleton.elim _ _))
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ 2 * K ^ 4 * (TauCeti.covMatrix (μ.map X)).trace)] using h

/-- Centered outer products have sub-exponential operator norm, with the genuine covariance
trace controlling the scale. -/
theorem centered_observationOuter_orlicz_bound (hX : IsSubgaussianCovVec X μ K) :
    MemOrliczPsi 1 (fun ω ↦ ‖observationOuter (X ω) - TauCeti.covMatrix (μ.map X)‖) μ ∧
      psiOrliczNorm 1 (fun ω ↦ ‖observationOuter (X ω) - TauCeti.covMatrix (μ.map X)‖) μ ≤
        K ^ 2 * (TauCeti.covMatrix (μ.map X)).trace +
          ‖TauCeti.covMatrix (μ.map X)‖ / Real.log 2 := by
  have hproperties := hX
  obtain ⟨_, hLp, _, _⟩ := hproperties
  have hsq_m : AEStronglyMeasurable (fun ω ↦ ‖X ω‖ ^ 2) μ :=
    (continuous_pow 2).comp_aestronglyMeasurable hLp.aestronglyMeasurable.norm
  have hc : MemOrliczPsi 1 (fun _ : Ω ↦ ‖TauCeti.covMatrix (μ.map X)‖) μ := by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_const zero_lt_one]
    exact ENNReal.ofReal_ne_top
  have hsum : MemOrliczPsi 1 (fun ω ↦ ‖X ω‖ ^ 2 + ‖TauCeti.covMatrix (μ.map X)‖) μ :=
    memOrliczPsi_one_add hsq_m aestronglyMeasurable_const hX.memOrliczPsi_one_norm_sq hc
  have hpoint : ∀ᵐ ω ∂μ,
      |‖observationOuter (X ω) - TauCeti.covMatrix (μ.map X)‖| ≤
        |‖X ω‖ ^ 2 + ‖TauCeti.covMatrix (μ.map X)‖| := ae_of_all μ fun ω ↦ by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
    simpa only [norm_observationOuter] using
      norm_sub_le (observationOuter (X ω)) (TauCeti.covMatrix (μ.map X))
  refine ⟨ne_top_of_le_ne_top hsum (eOrliczPsiNorm_mono_ae zero_lt_one hpoint), ?_⟩
  have htriangle := psiOrliczNorm_one_add_le hsq_m aestronglyMeasurable_const
    hX.memOrliczPsi_one_norm_sq hc
  have hcval : psiOrliczNorm 1 (fun _ : Ω ↦ ‖TauCeti.covMatrix (μ.map X)‖) μ =
      ‖TauCeti.covMatrix (μ.map X)‖ / Real.log 2 := by
    rw [psiOrliczNorm_const zero_lt_one, abs_of_nonneg (norm_nonneg _), div_one,
      Real.rpow_one]
  exact (psiOrliczNorm_mono_ae zero_lt_one hsum hpoint).trans
    (htriangle.trans (add_le_add hX.psiOrliczNorm_one_norm_sq_le hcval.le))

/-- The maximum of finitely many sub-exponential norms costs only a logarithmic factor.
The constant is uniform over the probability space, dimension, and number of observations. -/
theorem exists_max_norm_orlicz_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Type*} [NormedAddCommGroup E]
      {B : ℕ} (Y : Fin B → Ω → E) {M : ℝ}, 0 < B → 0 ≤ M →
      (∀ i, AEStronglyMeasurable (Y i) μ) →
      (∀ i, MemOrliczPsi 1 (fun ω ↦ ‖Y i ω‖) μ) →
      (∀ i, psiOrliczNorm 1 (fun ω ↦ ‖Y i ω‖) μ ≤ M) →
      MemOrliczPsi 1 (fun ω ↦ ⨆ i : Fin B, ‖Y i ω‖) μ ∧
        psiOrliczNorm 1 (fun ω ↦ ⨆ i : Fin B, ‖Y i ω‖) μ ≤
          C * M * Real.log ((max B 2 : ℕ) : ℝ) := by
  obtain ⟨C, hC, hmax⟩ := exists_pisier_max_psiOrliczNorm_le_max_two zero_lt_one
  refine ⟨C, hC, fun {Ω} _ {μ} _ {E} _ {B} Y {M} hB hM hYm hmem hbound ↦ ?_⟩
  let : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  have hsum : MemOrliczPsi 1 (fun ω ↦ ∑ i : Fin B, ‖Y i ω‖) μ :=
    memOrliczPsi_one_sum Finset.univ (fun i _ ↦ (hYm i).norm) (fun i _ ↦ hmem i)
  have hpoint : ∀ᵐ ω ∂μ, |⨆ i : Fin B, ‖Y i ω‖| ≤ |∑ i : Fin B, ‖Y i ω‖| :=
    ae_of_all μ fun ω ↦ by
      rw [abs_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _),
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      exact Real.iSup_le (fun i ↦ Finset.single_le_sum (f := fun j ↦ ‖Y j ω‖)
        (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ i)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  refine ⟨ne_top_of_le_ne_top hsum (eOrliczPsiNorm_mono_ae zero_lt_one hpoint), ?_⟩
  have hp := hmax (by omega : 1 ≤ B) (fun i ω ↦ ‖Y i ω‖)
    (fun i ↦ (hYm i).norm) hmem
  simp only [abs_of_nonneg (norm_nonneg _), Finset.sup'_univ_eq_ciSup, div_one,
    Real.rpow_one] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.iSup_le hbound hM) hC.le)
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ max B 2 by omega))))

end

end

end Papers.arxiv_1902_03223
