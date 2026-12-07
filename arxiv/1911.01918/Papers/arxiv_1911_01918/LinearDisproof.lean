module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hu Qiang, Gao Feifei, Zhang Hao, Jin Shi,
   Li Geoffrey Ye, "Deep Learning for MIMO Channel Estimation: Interpretation, Performance, and
   Comparison", arXiv:1911.01918 (v3), https://arxiv.org/abs/1911.01918. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.PseudoDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_1911_01918.ActivationRegions
public import Papers.arxiv_1911_01918.Defs
public import Papers.arxiv_1911_01918.ParamBallAndAffine

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# OLS Estimator, ReLU Bump Construction, and Case-2 Refutation of Theorem 1

Formalizes Section 3.3.1 (`inference.tex:272-339`, `arXiv:1911.01918v3`) via standard Lean axioms:
OLS (`olsWeight`, `olsBias`, `olsBias_eq_avg_residual`, `olsEstimator`,
`olsCovX_posDef_of_affineIndependent`, `empiricalLoss_olsEstimator_le_affine`,
`eq_olsWeight_olsBias_of_eq_on_sample`), depth-2 size-`2d` ReLU bump (`twoLayerTemplate`,
`exists_twoLayer_dnn_copy_ols_plus_point`), and deterministic/a.s. Case-2 refutations of
`\ref{theorem1-1}`/`\eqref{theo2-1}` (`theorem1_1_explicit_form_disproof_deterministic`,
`theorem1_1_explicit_form_disproof`, `linearDisproof_hypotheses_nonvacuity`; false a.s. for all
`1 ≤ d`, `N ≥ d + 2` via an extra ReLU kink interpolating an extreme label).
-/

public section

open MeasureTheory ProbabilityTheory NeuralNetwork
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_1911_01918

section OLSEstimator

variable {d N : ℕ}

/-- Sample mean `\mathbf{x}_{\mathcal{Z}} = |\mathcal{Z}|^{-1} \sum_m \mathbf{x}_m`. -/
noncomputable def sampleMeanX (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ m : Fin N, (Z m).1

lemma sampleMeanX_def (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    sampleMeanX Z = (N : ℝ)⁻¹ • ∑ m : Fin N, (Z m).1 := by dsimp only [sampleMeanX]

/-- Sample mean `\mathbf{h}_{\mathcal{Z}} = |\mathcal{Z}|^{-1} \sum_m \mathbf{h}_m`. -/
noncomputable def sampleMeanH (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ m : Fin N, (Z m).2

lemma sampleMeanH_def (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    sampleMeanH Z = (N : ℝ)⁻¹ • ∑ m : Fin N, (Z m).2 := by dsimp only [sampleMeanH]

/-- Centered input scatter matrix `\sum_m \bar{\mathbf{x}}_m \bar{\mathbf{x}}_m^T`. -/
noncomputable def olsCovX (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ m : Fin N, Matrix.vecMulVec ((Z m).1 - sampleMeanX Z).ofLp ((Z m).1 - sampleMeanX Z).ofLp

lemma olsCovX_def (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    olsCovX Z = ∑ m : Fin N, Matrix.vecMulVec
      ((Z m).1 - sampleMeanX Z).ofLp ((Z m).1 - sampleMeanX Z).ofLp := by dsimp only [olsCovX]

/-- Centered target-input cross-scatter matrix
`\sum_m \bar{\mathbf{h}}_m \bar{\mathbf{x}}_m^T`. -/
noncomputable def olsCrossCov (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ m : Fin N, Matrix.vecMulVec ((Z m).2 - sampleMeanH Z).ofLp ((Z m).1 - sampleMeanX Z).ofLp

lemma olsCrossCov_def (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    olsCrossCov Z = ∑ m : Fin N,
      Matrix.vecMulVec ((Z m).2 - sampleMeanH Z).ofLp ((Z m).1 - sampleMeanX Z).ofLp := by
  dsimp only [olsCrossCov]

/-- Ordinary least-squares weight matrix `\mathbf{W}` (`\eqref{af-weight}`). -/
noncomputable def olsWeight (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  olsCrossCov Z * (olsCovX Z)⁻¹

lemma olsWeight_def (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    olsWeight Z = olsCrossCov Z * (olsCovX Z)⁻¹ := by dsimp only [olsWeight]

/-- OLS bias `\mathbf{b} = \mathbf{h}_{\mathcal{Z}} - \mathbf{W}\mathbf{x}_{\mathcal{Z}}`. -/
noncomputable def olsBias (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  sampleMeanH Z - (olsWeight Z).toEuclideanLin (sampleMeanX Z)

lemma olsBias_def (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    olsBias Z = sampleMeanH Z - (olsWeight Z).toEuclideanLin (sampleMeanX Z) := by
  dsimp only [olsBias]

/-- Average residual form `\eqref{af-bias}` for `olsBias Z`. -/
theorem olsBias_eq_avg_residual (_hN : 0 < N)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    olsBias Z =
      (N : ℝ)⁻¹ • ∑ m : Fin N, ((Z m).2 - (olsWeight Z).toEuclideanLin (Z m).1) := by
  rw [olsBias_def, Finset.sum_sub_distrib, smul_sub, ← sampleMeanH_def, ← map_sum,
    ← map_smul, ← sampleMeanX_def]

/-- Ordinary least-squares affine estimator (`\eqref{theo2-1}`). -/
noncomputable def olsEstimator (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (olsWeight Z).toEuclideanLin (x - sampleMeanX Z) + sampleMeanH Z

lemma olsEstimator_def (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    olsEstimator Z x = (olsWeight Z).toEuclideanLin (x - sampleMeanX Z) + sampleMeanH Z := by
  dsimp only [olsEstimator]

lemma olsEstimator_eq_add_olsBias
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    olsEstimator Z x = (olsWeight Z).toEuclideanLin x + olsBias Z := by
  rw [olsEstimator_def, olsBias_def, map_sub]; abel

private lemma sum_sub_avg_eq_zero (hN : 0 < N) (f : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ m : Fin N, (f m - (N : ℝ)⁻¹ • ∑ r : Fin N, f r) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ N, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'),
    one_smul, sub_self]

private lemma sum_centeredX_eq_zero (hN : 0 < N)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ∑ m : Fin N, ((Z m).1 - sampleMeanX Z) = 0 := sum_sub_avg_eq_zero hN fun m ↦ (Z m).1

private lemma dotProduct_olsCovX_mulVec
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (v : Fin d → ℝ) :
    v ⬝ᵥ (olsCovX Z *ᵥ v) = ∑ m : Fin N, ⟪WithLp.toLp 2 v, (Z m).1 - sampleMeanX Z⟫ ^ 2 := by
  rw [olsCovX_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  let u := (Z m).1 - sampleMeanX Z
  have hmul : Matrix.vecMulVec u.ofLp u.ofLp *ᵥ v = (u.ofLp ⬝ᵥ v) • u.ofLp := by
    ext i; simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hin : ⟪WithLp.toLp 2 v, u⟫ = u.ofLp ⬝ᵥ v := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hmul, dotProduct_smul, smul_eq_mul, hin, dotProduct_comm v u.ofLp, sq]

private lemma olsCovX_isHermitian
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (olsCovX Z).IsHermitian := by
  rw [olsCovX_def]; ext i j
  simp [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma not_affineIndependent_of_const_inner {d : ℕ}
    {S : Type*} [Fintype S] (hS : Fintype.card S = d + 1)
    {p : S → EuclideanSpace ℝ (Fin d)} (hi : AffineIndependent ℝ p)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) {c : ℝ}
    (hconst : ∀ s : S, ⟪v, p s⟫ = c) : False := by
  have hrank : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) = d := hi.finrank_vectorSpan hS
  let φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := (innerSL ℝ v).toLinearMap
  have hle : vectorSpan ℝ (Set.range p) ≤ LinearMap.ker φ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨s₁, rfl⟩, _, ⟨s₂, rfl⟩, rfl⟩
    change ⟪v, p s₁ - p s₂⟫ = 0; rw [inner_sub_right, hconst s₁, hconst s₂, sub_self]
  have hker_ne : LinearMap.ker φ ≠ ⊤ := fun htop ↦ by
    have hvmem : φ v = 0 := by rw [← LinearMap.mem_ker, htop]; trivial
    change ⟪v, v⟫ = 0 at hvmem
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hvmem; exact hv hvmem
  have hlt := Submodule.finrank_lt hker_ne
  have hdimE : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  have hfin_le := Submodule.finrank_mono hle; omega

/-- If some `(d + 1)`-subset of training inputs is affinely independent, then the sample
covariance matrix `olsCovX Z` is positive definite. -/
theorem olsCovX_posDef_of_affineIndependent
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    {S : Finset (Fin N)} (hcard : S.card = d + 1)
    (hi : AffineIndependent ℝ (fun s : S ↦ (Z s.1).1)) : (olsCovX Z).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨olsCovX_isHermitian Z, fun v hv ↦ ?_⟩
  rw [star_trivial, dotProduct_olsCovX_mulVec]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun hzero ↦ ?_
  have hzero' := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hzero.symm
  have hconst : ∀ s : S, ⟪WithLp.toLp 2 v, (Z s.1).1⟫ = ⟪WithLp.toLp 2 v, sampleMeanX Z⟫ :=
    fun s ↦ by
      have hs := sq_eq_zero_iff.mp (hzero' s.1 (Finset.mem_univ s.1))
      rwa [inner_sub_right, sub_eq_zero] at hs
  have hv_euc : WithLp.toLp 2 v ≠ 0 :=
    fun h0 ↦ hv (funext fun i ↦ congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) h0)
  exact not_affineIndependent_of_const_inner (by simpa using hcard) hi hv_euc hconst

private lemma vecMulVec_mulVec_left {m n k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin n → ℝ) (v : Fin k → ℝ) :
    Matrix.vecMulVec (M *ᵥ u) v = M * Matrix.vecMulVec u v := by
  ext i j; simp [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, mul_assoc]

private lemma ols_residual_orthog (hN : 0 < N)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (hC : (olsCovX Z).PosDef) (D : Matrix (Fin d) (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    ∑ m : Fin N, ⟪(Z m).2 - olsEstimator Z (Z m).1, D.toEuclideanLin (Z m).1 + c⟫ = 0 := by
  let r : Fin N → EuclideanSpace ℝ (Fin d) := fun m ↦ (Z m).2 - olsEstimator Z (Z m).1
  have hr_sum : ∑ m : Fin N, r m = 0 := by
    simp_rw [show ∀ m, r m = ((Z m).2 - sampleMeanH Z) -
      (olsWeight Z).toEuclideanLin ((Z m).1 - sampleMeanX Z) from
      fun m ↦ by simp only [r, olsEstimator_def]; abel]
    rw [Finset.sum_sub_distrib, ← map_sum, sum_centeredX_eq_zero hN Z, map_zero, sub_zero]
    exact sum_sub_avg_eq_zero hN fun m ↦ (Z m).2
  have hmat : ∑ m : Fin N, Matrix.vecMulVec (r m).ofLp ((Z m).1 - sampleMeanX Z).ofLp = 0 := by
    have hr_ofLp : ∀ m : Fin N, (r m).ofLp =
        ((Z m).2 - sampleMeanH Z).ofLp - (olsWeight Z) *ᵥ ((Z m).1 - sampleMeanX Z).ofLp :=
      fun m ↦ by ext i; simp [r, olsEstimator_def, Matrix.toLpLin_apply]; ring
    simp_rw [show ∀ m : Fin N, Matrix.vecMulVec (r m).ofLp ((Z m).1 - sampleMeanX Z).ofLp =
        Matrix.vecMulVec ((Z m).2 - sampleMeanH Z).ofLp ((Z m).1 - sampleMeanX Z).ofLp -
          (olsWeight Z) * Matrix.vecMulVec ((Z m).1 - sampleMeanX Z).ofLp
            ((Z m).1 - sampleMeanX Z).ofLp from fun m ↦ by
      rw [hr_ofLp, ← vecMulVec_mulVec_left]; ext i j; simp [Matrix.vecMulVec_apply, sub_mul],
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← olsCrossCov_def, ← olsCovX_def]
    rw [olsWeight_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hC.det_pos.ne'.isUnit,
      Matrix.mul_one, sub_self]
  let c' : EuclideanSpace ℝ (Fin d) := D.toEuclideanLin (sampleMeanX Z) + c
  have hconst : ∑ m : Fin N, ⟪r m, c'⟫ = 0 := by rw [← sum_inner, hr_sum, inner_zero_left]
  have hlin : ∑ m : Fin N, ⟪r m, D.toEuclideanLin ((Z m).1 - sampleMeanX Z)⟫ = 0 := by
    simp_rw [show ∀ m : Fin N, ⟪r m, D.toEuclideanLin ((Z m).1 - sampleMeanX Z)⟫ =
        ∑ i : Fin d, ∑ j : Fin d, D i j * ((r m).ofLp i * ((Z m).1 - sampleMeanX Z).ofLp j)
      from fun m ↦ by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          Matrix.toLpLin_apply, Matrix.mulVec]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.mul_sum]
    have hij := congrFun (congrFun hmat i) j
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.zero_apply] at hij
    rw [hij, mul_zero]
  simp_rw [show ∀ m : Fin N, D.toEuclideanLin (Z m).1 + c =
      D.toEuclideanLin ((Z m).1 - sampleMeanX Z) + c' from fun m ↦ by
        simp only [c', map_sub]; abel, inner_add_right, Finset.sum_add_distrib]
  rw [hlin, hconst, add_zero]

/-- Exact Pythagorean identity for empirical MSE loss relative to `olsEstimator Z`. -/
theorem empiricalLoss_affine_eq_olsEstimator_add (hN : 0 < N)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (hC : (olsCovX Z).PosDef) (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    empiricalLoss Z (fun x ↦ W.toEuclideanLin x + b) = empiricalLoss Z (olsEstimator Z) +
        (N : ℝ)⁻¹ * ∑ m : Fin N,
          ‖olsEstimator Z (Z m).1 - (W.toEuclideanLin (Z m).1 + b)‖ ^ 2 := by
  rw [empiricalLoss_def, empiricalLoss_def]
  have hpt : ∀ m : Fin N, ‖(W.toEuclideanLin (Z m).1 + b) - (Z m).2‖ ^ 2 =
      ‖olsEstimator Z (Z m).1 - (Z m).2‖ ^ 2 + 2 * ⟪(Z m).2 - olsEstimator Z (Z m).1,
        (olsWeight Z - W).toEuclideanLin (Z m).1 + (olsBias Z - b)⟫ +
        ‖olsEstimator Z (Z m).1 - (W.toEuclideanLin (Z m).1 + b)‖ ^ 2 := fun m ↦ by
    let r := (Z m).2 - olsEstimator Z (Z m).1
    let δ := olsEstimator Z (Z m).1 - (W.toEuclideanLin (Z m).1 + b)
    have hδ : δ = (olsWeight Z - W).toEuclideanLin (Z m).1 + (olsBias Z - b) := by
      ext i; simp only [δ, olsEstimator_eq_add_olsBias, PiLp.sub_apply, PiLp.add_apply,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply]
      simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
    calc ‖(W.toEuclideanLin (Z m).1 + b) - (Z m).2‖ ^ 2
        = ‖-(r + δ)‖ ^ 2 := by congr 2; simp only [r, δ]; abel
      _ = ‖r‖ ^ 2 + 2 * ⟪r, δ⟫ + ‖δ‖ ^ 2 := by rw [norm_neg, norm_add_sq_real]
      _ = _ := by rw [norm_sub_rev (olsEstimator Z (Z m).1) (Z m).2, ← hδ]
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
    ols_residual_orthog hN Z hC (olsWeight Z - W) (olsBias Z - b), mul_zero, add_zero, mul_add]

/-- **Optimality of OLS among all affine estimators**: whenever `0 < N` and `(olsCovX Z).PosDef`,
`olsEstimator Z` minimizes empirical MSE loss over all affine maps `x ↦ W x + b`. -/
theorem empiricalLoss_olsEstimator_le_affine (hN : 0 < N)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (hC : (olsCovX Z).PosDef) (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    empiricalLoss Z (olsEstimator Z) ≤ empiricalLoss Z (fun x ↦ W.toEuclideanLin x + b) := by
  rw [empiricalLoss_affine_eq_olsEstimator_add hN Z hC W b]
  exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Uniqueness of `(olsWeight Z, olsBias Z)` whenever an affine map matches `olsEstimator Z`
on all sample points `(Z m).1`. -/
theorem eq_olsWeight_olsBias_of_eq_on_sample (hN : 0 < N)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (hC : (olsCovX Z).PosDef) {W : Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d)}
    (heq : ∀ m : Fin N, W.toEuclideanLin (Z m).1 + b = olsEstimator Z (Z m).1) :
    W = olsWeight Z ∧ b = olsBias Z := by
  let D := W - olsWeight Z; let c := b - olsBias Z
  have hdiff : ∀ m : Fin N, D.toEuclideanLin (Z m).1 + c = 0 := fun m ↦ by
    have hmi := heq m; rw [olsEstimator_eq_add_olsBias] at hmi
    ext i; have hmi' := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hmi
    simp only [D, c, PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.sub_apply] at hmi' ⊢
    simp_rw [sub_mul, Finset.sum_sub_distrib]; linarith
  have havg : D.toEuclideanLin (sampleMeanX Z) + c = 0 := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ (N : ℝ)⁻¹ • v)
      (Finset.sum_eq_zero (s := Finset.univ) fun m _ ↦ hdiff m)
    rwa [Finset.sum_add_distrib, ← map_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_add, ← map_smul, ← sampleMeanX_def, ← Nat.cast_smul_eq_nsmul ℝ N, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_smul, smul_zero] at h1
  have hcent : ∀ m : Fin N, D.toEuclideanLin ((Z m).1 - sampleMeanX Z) = 0 := fun m ↦ by
    rw [map_sub, show D.toEuclideanLin (Z m).1 - D.toEuclideanLin (sampleMeanX Z) =
      (D.toEuclideanLin (Z m).1 + c) - (D.toEuclideanLin (sampleMeanX Z) + c) by abel,
      hdiff m, havg, sub_self]
  have hD : D = 0 := by
    ext i j; let v : Fin d → ℝ := fun k ↦ D i k
    have hin : ∀ m : Fin N, ⟪WithLp.toLp 2 v, (Z m).1 - sampleMeanX Z⟫ = 0 := fun m ↦ by
      have hm := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) (hcent m)
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.zero_apply] at hm
      simpa [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using hm
    have hv0 : v = 0 := by_contra fun hne ↦ by
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hC).2 (x := v) hne
      rw [star_trivial, dotProduct_olsCovX_mulVec] at hpos; simp [hin] at hpos
    exact congrFun hv0 j
  have hc : c = 0 := by simpa [hD] using havg
  exact ⟨sub_eq_zero.mp hD, sub_eq_zero.mp hc⟩

/-- Any affine map achieving empirical MSE loss at most `olsEstimator Z` has weight `olsWeight Z`
and bias `olsBias Z`. -/
theorem eq_olsWeight_olsBias_of_empiricalLoss_le (hN : 0 < N)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (hC : (olsCovX Z).PosDef) {W : Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d)}
    (hle : empiricalLoss Z (fun x ↦ W.toEuclideanLin x + b) ≤
      empiricalLoss Z (olsEstimator Z)) :
    W = olsWeight Z ∧ b = olsBias Z := by
  rw [empiricalLoss_affine_eq_olsEstimator_add hN Z hC W b] at hle
  have hsum0 : ∑ m : Fin N, ‖olsEstimator Z (Z m).1 - (W.toEuclideanLin (Z m).1 + b)‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith)
      (inv_pos.mpr (Nat.cast_pos.mpr hN))) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsum0
  refine eq_olsWeight_olsBias_of_eq_on_sample hN Z hC fun m ↦ ?_
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hsum0 m (Finset.mem_univ m))))).symm

end OLSEstimator

section TwoLayerBump

/-- Canonical 2-layer hidden-size-`2d` ReLU network template (`[d, 2 * d, d]`). -/
@[expose] noncomputable def twoLayerTemplate (d : ℕ) : ANN :=
  affineReluNet (0 : Matrix (Fin d) (Fin d) ℝ) 0

lemma twoLayerTemplate_def (d : ℕ) :
    twoLayerTemplate d = affineReluNet (0 : Matrix (Fin d) (Fin d) ℝ) 0 := rfl

lemma inDim_twoLayerTemplate (d : ℕ) : (twoLayerTemplate d).inDim = d := rfl
lemma outDim_twoLayerTemplate (d : ℕ) : (twoLayerTemplate d).outDim = d := rfl
lemma length_twoLayerTemplate (d : ℕ) : (twoLayerTemplate d).length = 2 := rfl
lemma dims_twoLayerTemplate (d : ℕ) : (twoLayerTemplate d).dims = [d, 2 * d, d] := rfl
lemma hiddenSize_twoLayerTemplate (d : ℕ) : hiddenSize (twoLayerTemplate d) = 2 * d :=
  hiddenSize_affineReluNet 0 0

/-- **2-layer size-`2d` ReLU bump beating OLS**: given `1 ≤ d`, `0 < N`, and unique 0th-coord
minimum `m₀`, some `θ` on `twoLayerTemplate d` matches `olsEstimator Z` at `m ≠ m₀` and
`(Z m₀).2` at `m₀`, lowering MSE by `(N : ℝ)⁻¹ * ‖(Z m₀).2 - olsEstimator Z (Z m₀).1‖ ^ 2`. -/
theorem exists_twoLayer_dnn_copy_ols_plus_point {d N : ℕ} (hd : 1 ≤ d) (_hN : 0 < N)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (m₀ : Fin N) (hm₀ : ∀ m ≠ m₀, (Z m₀).1 ⟨0, hd⟩ < (Z m).1 ⟨0, hd⟩) :
    ∃ θ : Fin (twoLayerTemplate d).chain.paramCount → ℝ,
      (∀ m : Fin N, m ≠ m₀ →
        dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ (Z m).1 = olsEstimator Z (Z m).1) ∧
      dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ (Z m₀).1 = (Z m₀).2 ∧
      empiricalLoss Z (dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ) =
        empiricalLoss Z (olsEstimator Z) -
          (N : ℝ)⁻¹ * ‖(Z m₀).2 - olsEstimator Z (Z m₀).1‖ ^ 2 := by
  classical
  let idx₀ : Fin d := ⟨0, hd⟩
  let W := olsWeight Z; let b := olsBias Z
  let M : ℝ := (∑ m : Fin N, ‖olsEstimator Z (Z m).1‖) + 1
  let S : Finset (Fin N) := Finset.univ.erase m₀
  let c₀ : ℝ := if hS : S.Nonempty then ((Z m₀).1 idx₀ + S.inf' hS fun m ↦ (Z m).1 idx₀) / 2
    else (Z m₀).1 idx₀ + 1
  have hinf_gt : ∀ hS : S.Nonempty, (Z m₀).1 idx₀ < S.inf' hS fun m ↦ (Z m).1 idx₀ :=
    fun hS ↦ by
      obtain ⟨m₁, hm₁S, hm₁eq⟩ := Finset.exists_mem_eq_inf' hS (fun m ↦ (Z m).1 idx₀)
      rw [hm₁eq]; exact hm₀ m₁ (Finset.mem_erase.mp hm₁S).1
  have hc₀_gt : (Z m₀).1 idx₀ < c₀ := by
    by_cases hS : S.Nonempty
    · simp only [c₀, hS, ↓reduceDIte]; linarith [hinf_gt hS]
    · simp only [c₀, hS, ↓reduceDIte]; linarith
  have hc₀_le : ∀ m ≠ m₀, c₀ ≤ (Z m).1 idx₀ := fun m hm ↦ by
    have hS : S.Nonempty := ⟨m, Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩⟩
    have hinf := Finset.inf'_le (s := S) (fun m' ↦ (Z m').1 idx₀)
      (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
    simp only [c₀, hS, ↓reduceDIte]; linarith [hinf_gt hS, hinf]
  let δ : Fin d → ℝ := fun i ↦ ((Z m₀).2 i - olsEstimator Z (Z m₀).1 i) / (c₀ - (Z m₀).1 idx₀)
  let L₁ : AffineLayer d (2 * d) :=
    { weight := Matrix.of fun k j ↦ if hk : k.val < d then W ⟨k.val, hk⟩ j
        else if k.val = d then (if j = idx₀ then -1 else 0) else 0
      bias := fun k ↦
        if hk : k.val < d then b ⟨k.val, hk⟩ + M else if k.val = d then c₀ else 0 }
  let L₂ : AffineLayer (2 * d) d :=
    { weight := Matrix.of fun i k ↦ if k.val = i.val then 1 else if k.val = d then δ i else 0
      bias := fun _ ↦ -M }
  let ch : ANNChain d d := (twoLayerTemplate d).chain
  obtain ⟨θ, hθ⟩ := ANNChain.exists_ofParams_eq_of_dims_eq ch
    (ANNChain.cons L₁ (ANNChain.single L₂)) (by rfl)
  have hreal_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ x =
        WithLp.toLp 2 (L₂.eval (multidimAct relu (L₁.eval x.ofLp))) := fun x ↦ PiLp.ext fun i ↦ by
    rw [show (dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ x).ofLp i =
      (ch.ofParams θ).realize relu x.ofLp i from rfl, hθ, ANNChain.realize_cons,
      ANNChain.realize_single, WithLp.ofLp_toLp]
  have hL₁_copy : ∀ (m : Fin N) (i : Fin d),
      L₁.eval (Z m).1.ofLp ⟨i.val, by omega⟩ = olsEstimator Z (Z m).1 i + M := fun m i ↦ by
    rw [AffineLayer.eval_def]
    simp only [L₁, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, i.isLt, ↓reduceDIte]
    rw [show olsEstimator Z (Z m).1 i = (∑ j : Fin d, W i j * (Z m).1.ofLp j) + b i from by
      rw [olsEstimator_eq_add_olsBias]
      simp [W, b, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
    ring
  have hL₁_bump : ∀ m : Fin N, L₁.eval (Z m).1.ofLp ⟨d, by omega⟩ = c₀ - (Z m).1 idx₀ :=
    fun m ↦ by
      rw [AffineLayer.eval_def]
      simp only [L₁, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        show ¬ d < d by omega, ↓reduceDIte, ↓reduceIte]
      simp_rw [show ∀ j : Fin d, (if j = idx₀ then (-1 : ℝ) else 0) * (Z m).1.ofLp j =
          if j = idx₀ then -(Z m).1.ofLp idx₀ else 0 from fun j ↦ by
        split_ifs with h <;> simp [h], Finset.sum_ite_eq']
      simp [Finset.mem_univ]; ring
  have hpos_copy : ∀ (m : Fin N) (i : Fin d), 0 ≤ olsEstimator Z (Z m).1 i + M := fun m i ↦ by
    have h1 : |olsEstimator Z (Z m).1 i| ≤ ‖olsEstimator Z (Z m).1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (olsEstimator Z (Z m).1) i
    have h2 : ‖olsEstimator Z (Z m).1‖ ≤ ∑ m' : Fin N, ‖olsEstimator Z (Z m').1‖ :=
      Finset.single_le_sum (f := fun m' ↦ ‖olsEstimator Z (Z m').1‖)
        (fun m' _ ↦ norm_nonneg _) (Finset.mem_univ m)
    linarith [(abs_le.mp (h1.trans h2)).1]
  have hL₂_eval : ∀ (u : Fin (2 * d) → ℝ) (i : Fin d),
      L₂.eval u i = u ⟨i.val, by omega⟩ + δ i * u ⟨d, by omega⟩ - M := fun u i ↦ by
    rw [AffineLayer.eval_def]
    simp only [L₂, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    simp_rw [show ∀ k : Fin (2 * d),
        (if k.val = i.val then (1 : ℝ) else if k.val = d then δ i else 0) * u k =
          (if k = ⟨i.val, by omega⟩ then u k else 0) +
            (if k = ⟨d, by omega⟩ then δ i * u k else 0) from fun k ↦ by
        split_ifs <;> simp only [Fin.ext_iff] at * <;> first | omega | ring,
      Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]; ring
  have hne_m₀ : ∀ m : Fin N, m ≠ m₀ →
      dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ (Z m).1 = olsEstimator Z (Z m).1 :=
    fun m hm ↦ PiLp.ext fun i ↦ by
      rw [congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) (hreal_eq (Z m).1),
        WithLp.ofLp_toLp, hL₂_eval, multidimAct_apply, multidimAct_apply, hL₁_copy m i,
        hL₁_bump m, relu_eq_self_of_nonneg (hpos_copy m i),
        relu_eq_zero_of_nonpos (sub_nonpos.mpr (hc₀_le m hm)), mul_zero, add_zero,
        add_sub_cancel_right]
  have heq_m₀ : dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ (Z m₀).1 = (Z m₀).2 :=
    PiLp.ext fun i ↦ by
      rw [congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) (hreal_eq (Z m₀).1),
        WithLp.ofLp_toLp, hL₂_eval, multidimAct_apply, multidimAct_apply, hL₁_copy m₀ i,
        hL₁_bump m₀, relu_eq_self_of_nonneg (hpos_copy m₀ i),
        relu_eq_self_of_nonneg (sub_nonneg.mpr hc₀_gt.le)]
      simp only [δ]; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hc₀_gt.ne')]; ring
  refine ⟨θ, hne_m₀, heq_m₀, ?_⟩
  rw [empiricalLoss_def, empiricalLoss_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀), heq_m₀, sub_self, norm_zero,
    zero_pow two_ne_zero, zero_add,
    ← Finset.add_sum_erase Finset.univ (fun m ↦ ‖olsEstimator Z (Z m).1 - (Z m).2‖ ^ 2)
      (Finset.mem_univ m₀), norm_sub_rev,
    Finset.sum_congr rfl fun m hm ↦ by rw [hne_m₀ m (Finset.mem_erase.mp hm).1],
    mul_add, add_sub_cancel_left]

/-- Deterministic link from a nonzero OLS residual at the unique 0th-coordinate minimum `m₀`
to non-existence of affine/OLS empirical-loss minimizers of `twoLayerTemplate d`, globally and on
large parameter balls. -/
theorem not_isMinOn_affine_of_olsCovX_posDef_of_ne {d N : ℕ} (hd : 1 ≤ d) (hN : 0 < N)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (hC : (olsCovX Z).PosDef) (m₀ : Fin N)
    (hm₀ : ∀ m ≠ m₀, (Z m₀).1 ⟨0, hd⟩ < (Z m).1 ⟨0, hd⟩)
    (hne : (Z m₀).2 ≠ olsEstimator Z (Z m₀).1) :
    (¬ ∃ (θ : Fin (twoLayerTemplate d).chain.paramCount → ℝ)
        (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)),
        (∀ m : Fin N, dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ (Z m).1 =
          W.toEuclideanLin (Z m).1 + b) ∧
        IsMinOn (fun θ' ↦ empiricalLoss Z (dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ'))
          Set.univ θ) ∧
      (¬ ∃ θ : Fin (twoLayerTemplate d).chain.paramCount → ℝ,
        (∀ x : EuclideanSpace ℝ (Fin d),
          dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ x = olsEstimator Z x) ∧
        IsMinOn (fun θ' ↦ empiricalLoss Z (dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ'))
          Set.univ θ) ∧
      ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B ≥ B₀, ¬ ∃ θ ∈ paramBall (twoLayerTemplate d) B,
        (∀ m : Fin N, dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ (Z m).1 =
          olsEstimator Z (Z m).1) ∧
        IsMinOn (fun θ' ↦ empiricalLoss Z (dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ'))
          (paramBall (twoLayerTemplate d) B) θ := by
  obtain ⟨θ_bump, _, _, hloss⟩ := exists_twoLayer_dnn_copy_ols_plus_point hd hN Z m₀ hm₀
  have hdrop : 0 < (N : ℝ)⁻¹ * ‖(Z m₀).2 - olsEstimator Z (Z m₀).1‖ ^ 2 :=
    mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hN))
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
  have hlt_ols : empiricalLoss Z (dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ_bump) <
      empiricalLoss Z (olsEstimator Z) := by linarith
  have hloss_eq : ∀ {θ : Fin (twoLayerTemplate d).chain.paramCount → ℝ}
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      (∀ m : Fin N, dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ (Z m).1 = g (Z m).1) →
      empiricalLoss Z (dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ) = empiricalLoss Z g := by
    intro θ g hmatch; rw [empiricalLoss_def, empiricalLoss_def]; congr 1
    exact Finset.sum_congr rfl fun m _ ↦ congrArg (fun v ↦ ‖v - (Z m).2‖ ^ 2) (hmatch m)
  have hnot_aff : ¬ ∃ (θ : Fin (twoLayerTemplate d).chain.paramCount → ℝ)
      (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)),
      (∀ m : Fin N, dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ (Z m).1 =
        W.toEuclideanLin (Z m).1 + b) ∧
      IsMinOn (fun θ' ↦ empiricalLoss Z (dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ'))
        Set.univ θ := by
    rintro ⟨θ, W, b, hmatch, hmin⟩
    have hle_ols := empiricalLoss_olsEstimator_le_affine hN Z hC W b
    have hle_bump : empiricalLoss Z (dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ) ≤
        empiricalLoss Z (dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ_bump) :=
      hmin (Set.mem_univ θ_bump)
    linarith [hloss_eq (fun x ↦ W.toEuclideanLin x + b) hmatch]
  refine ⟨hnot_aff, fun ⟨θ, hmatch, hmin⟩ ↦ hnot_aff ⟨θ, olsWeight Z, olsBias Z,
    fun m ↦ (hmatch (Z m).1).trans (olsEstimator_eq_add_olsBias Z _), hmin⟩,
    Real.sqrt (∑ p, θ_bump p ^ 2) + 1, by positivity, fun B hB ⟨θ, _, hmatch, hmin⟩ ↦ ?_⟩
  have hθ_mem : θ_bump ∈ paramBall (twoLayerTemplate d) B := by
    rw [mem_paramBall_iff, show ∑ p, θ_bump p ^ 2 = (Real.sqrt (∑ p, θ_bump p ^ 2)) ^ 2 from
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  have hle_bump : empiricalLoss Z (dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ) ≤
      empiricalLoss Z (dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ_bump) := hmin hθ_mem
  linarith [hloss_eq (olsEstimator Z) hmatch]

end TwoLayerBump

section DeterministicDisproof

/-- **Deterministic refutation of `\eqref{theo2-1}`** (`d = 1`, `N = 3`): on
`((0, 0), (1, 0), (2, 1))`, `olsEstimator Z` has MSE `1 / 18` while a depth-2 size-2 ReLU bump
gives `5 / 108 < 1 / 18`, refuting global and parameter-ball affine/OLS minimizers. -/
theorem theorem1_1_explicit_form_disproof_deterministic :
    let Z : Fin 3 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
      ![(WithLp.toLp 2 ![0], WithLp.toLp 2 ![0]),
        (WithLp.toLp 2 ![1], WithLp.toLp 2 ![0]),
        (WithLp.toLp 2 ![2], WithLp.toLp 2 ![1])]
    (olsCovX Z).PosDef ∧ empiricalLoss Z (olsEstimator Z) = 1 / 18 ∧
      (∃ θ_bump : Fin (twoLayerTemplate 1).chain.paramCount → ℝ,
        empiricalLoss Z (dnnFun (twoLayerTemplate 1) (d := 1) rfl rfl θ_bump) = 5 / 108 ∧
        empiricalLoss Z (dnnFun (twoLayerTemplate 1) (d := 1) rfl rfl θ_bump) <
          empiricalLoss Z (olsEstimator Z)) ∧
      (¬ ∃ (θ : Fin (twoLayerTemplate 1).chain.paramCount → ℝ)
          (W : Matrix (Fin 1) (Fin 1) ℝ) (b : EuclideanSpace ℝ (Fin 1)),
          (∀ m : Fin 3, dnnFun (twoLayerTemplate 1) (d := 1) rfl rfl θ (Z m).1 =
            W.toEuclideanLin (Z m).1 + b) ∧
          IsMinOn (fun θ' ↦ empiricalLoss Z (dnnFun (twoLayerTemplate 1) (d := 1) rfl rfl θ'))
            Set.univ θ) ∧
      (∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B ≥ B₀, ¬ ∃ θ ∈ paramBall (twoLayerTemplate 1) B,
          (∀ m : Fin 3, dnnFun (twoLayerTemplate 1) (d := 1) rfl rfl θ (Z m).1 =
            olsEstimator Z (Z m).1) ∧
          IsMinOn (fun θ' ↦ empiricalLoss Z (dnnFun (twoLayerTemplate 1) (d := 1) rfl rfl θ'))
            (paramBall (twoLayerTemplate 1) B) θ) := by
  intro Z
  have hxZ : sampleMeanX Z = WithLp.toLp 2 ![1] := by
    ext i; rw [Fin.eq_zero i, sampleMeanX_def]; simp [Z, Fin.sum_univ_three]; norm_num
  have hhZ : sampleMeanH Z = WithLp.toLp 2 ![1 / 3] := by
    ext i; rw [Fin.eq_zero i, sampleMeanH_def]; simp [Z, Fin.sum_univ_three]
  have hcov : olsCovX Z = Matrix.of ![![2]] := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, olsCovX_def, hxZ]
    simp [Z, Fin.sum_univ_three]; norm_num
  have hcross : olsCrossCov Z = Matrix.of ![![1]] := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, olsCrossCov_def, hxZ, hhZ]
    simp [Z, Fin.sum_univ_three]; norm_num
  have hC : (olsCovX Z).PosDef := by
    rw [hcov, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; rfl, fun v hv ↦ ?_⟩
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_fin_one]
    nlinarith [sq_pos_of_ne_zero hv0]
  have hcov_inv : (olsCovX Z)⁻¹ = Matrix.of ![![1 / 2]] := by
    rw [hcov]; apply Matrix.inv_eq_right_inv
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [Matrix.mul_apply]
  have hW : olsWeight Z = Matrix.of ![![1 / 2]] := by
    rw [olsWeight_def, hcross, hcov_inv]
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [Matrix.mul_apply]
  have hols_val : ∀ x : EuclideanSpace ℝ (Fin 1),
      olsEstimator Z x 0 = (1 / 2 : ℝ) * (x 0 - 1) + 1 / 3 := fun x ↦ by
    rw [olsEstimator_def, hW, hxZ, hhZ]; simp [Matrix.toLpLin_apply, Matrix.vecHead]; ring
  have hloss_ols : empiricalLoss Z (olsEstimator Z) = 1 / 18 := by
    rw [empiricalLoss_def, Fin.sum_univ_three]
    simp_rw [show ∀ m : Fin 3, ‖olsEstimator Z (Z m).1 - (Z m).2‖ ^ 2 =
        (olsEstimator Z (Z m).1 0 - (Z m).2 0) ^ 2 from fun m ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]; rfl, hols_val]
    simp only [Z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_toLp]
    norm_num
  have hm₀ : ∀ m : Fin 3, m ≠ 0 → (Z 0).1 ⟨0, zero_lt_one⟩ < (Z m).1 ⟨0, zero_lt_one⟩ :=
    fun m hm ↦ by fin_cases m <;> first | exact absurd rfl hm | norm_num [Z]
  obtain ⟨θ_bump, _, _, hloss_bump⟩ :=
    exists_twoLayer_dnn_copy_ols_plus_point (d := 1) (N := 3) le_rfl (by norm_num) Z 0 hm₀
  have hres0 : ‖(Z 0).2 - olsEstimator Z (Z 0).1‖ ^ 2 = 1 / 36 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    change ((Z 0).2 0 - olsEstimator Z (Z 0).1 0) ^ 2 = 1 / 36
    rw [hols_val]; simp only [Z, Matrix.cons_val_zero, WithLp.ofLp_toLp]; norm_num
  have hne0 : (Z 0).2 ≠ olsEstimator Z (Z 0).1 := fun h0 ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    rw [hols_val] at h; simp only [Z, Matrix.cons_val_zero, WithLp.ofLp_toLp] at h; norm_num at h
  obtain ⟨hnot_aff, _, B₀, hB₀, hball⟩ :=
    not_isMinOn_affine_of_olsCovX_posDef_of_ne (d := 1) (N := 3) le_rfl (by norm_num) Z
      hC 0 hm₀ hne0
  exact ⟨hC, hloss_ols, ⟨θ_bump, by rw [hloss_bump, hloss_ols, hres0]; norm_num,
    by linarith⟩, hnot_aff, ⟨B₀, hB₀, hball⟩⟩

end DeterministicDisproof

section ProbabilisticDisproof

private def hyperplaneSubspace {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := {x | ⟪a, x⟫ = c}
  smul_vsub_vadd_mem' r x₁ x₂ x₃ hx₁ hx₂ hx₃ := by
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, inner_add_right,
      inner_smul_right, inner_sub_right] at hx₁ hx₂ hx₃ ⊢
    rw [hx₁, hx₂, hx₃]; ring

private lemma hyperplaneSubspace_ne_top {d : ℕ} {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0)
    (c : ℝ) : hyperplaneSubspace a c ≠ ⊤ := fun htop ↦ by
  have hmem : ((c + 1) / ‖a‖ ^ 2) • a ∈ hyperplaneSubspace a c := by rw [htop]; trivial
  change ⟪a, ((c + 1) / ‖a‖ ^ 2) • a⟫ = c at hmem
  rw [inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))] at hmem
  linarith

private lemma single_zero_ne_zero {d : ℕ} (hd : 1 ≤ d) :
    (EuclideanSpace.single ⟨0, hd⟩ 1 : EuclideanSpace ℝ (Fin d)) ≠ 0 := fun h0 ↦ by
  have := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z ⟨0, hd⟩) h0; simp at this

private lemma multivariateGaussian_affineSubspace_eq_zero {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) (hs : s ≠ ⊤) :
    multivariateGaussian m S (s : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m]
  exact (MeasureTheory.withDensity_absolutelyContinuous volume _)
    (MeasureTheory.Measure.addHaar_affineSubspace volume s hs)

private lemma multivariateGaussian_singleton_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {m : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (w : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussian m S ({w} : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
  measure_mono_null (show ({w} : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (hyperplaneSubspace (EuclideanSpace.single ⟨0, hd⟩ 1)
        ⟪EuclideanSpace.single ⟨0, hd⟩ 1, w⟫ : Set (EuclideanSpace ℝ (Fin d))) from
      fun _ hz ↦ hz ▸ rfl)
    (multivariateGaussian_affineSubspace_eq_zero hS _
      (hyperplaneSubspace_ne_top (single_zero_ne_zero hd) _))

private lemma affineSpan_range_ne_top {d k : ℕ} (hd : 1 ≤ d) (hk : k ≤ d)
    (p : Fin k → EuclideanSpace ℝ (Fin d)) : affineSpan ℝ (Set.range p) ≠ ⊤ := fun htop ↦ by
  have hrank : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) = d := by
    rw [← direction_affineSpan, htop, AffineSubspace.direction_top]; simp
  cases k with
  | zero => rw [Set.range_eq_empty p, vectorSpan_empty, finrank_bot] at hrank; omega
  | succ r => have hle := finrank_vectorSpan_range_le ℝ p (n := r) (by simp); omega

private lemma linearIndependent_iff_gramDet_ne_zero {d r : ℕ}
    (v : Fin r → EuclideanSpace ℝ (Fin d)) :
    LinearIndependent ℝ v ↔ (Matrix.of fun i j : Fin r ↦ ⟪v i, v j⟫).det ≠ 0 := by
  let G : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j : Fin r ↦ ⟪v i, v j⟫
  have hquad : ∀ c : Fin r → ℝ, c ⬝ᵥ (G *ᵥ c) = ‖∑ i : Fin r, c i • v i‖ ^ 2 := fun c ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [dotProduct, Matrix.mulVec, G, Matrix.of_apply, inner_sum, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hmul : ∀ c : Fin r → ℝ, ∀ i : Fin r, (G *ᵥ c) i = ⟪v i, ∑ j : Fin r, c j • v j⟫ :=
    fun c i ↦ by simp [Matrix.mulVec, dotProduct, G, inner_sum, inner_smul_right, mul_comm]
  constructor
  · intro hli hdet
    obtain ⟨c, hc0, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hq := hquad c
    rw [hc_mul, dotProduct_zero, eq_comm, sq_eq_zero_iff, norm_eq_zero] at hq
    exact hc0 (funext fun i ↦ (linearIndependent_iff'.mp hli) Finset.univ c
      (by simpa using hq) i (Finset.mem_univ i))
  · intro hdet; rw [linearIndependent_iff']; intro s c hc i hi
    let c' : Fin r → ℝ := fun j ↦ if j ∈ s then c j else 0
    have hc' : ∑ j : Fin r, c' j • v j = 0 := by
      simp_rw [show ∀ j : Fin r, c' j • v j = if j ∈ s then c j • v j else 0 from fun j ↦ by
        dsimp [c']; split_ifs <;> simp, ← Finset.sum_filter]
      simpa [Finset.filter_mem_eq_inter] using hc
    have hG0 : G *ᵥ c' = 0 := by ext j; rw [hmul, hc', inner_zero_right, Pi.zero_apply]
    simpa [c', hi] using congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hG0) i

private lemma affineIndependent_succ_iff_vsub_succ {d r : ℕ}
    (p : Fin (r + 1) → EuclideanSpace ℝ (Fin d)) :
    AffineIndependent ℝ p ↔ LinearIndependent ℝ (fun i : Fin r ↦ p i.succ - p 0) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0, linearIndependent_iff',
    linearIndependent_iff']
  constructor
  · intro h s c hc i hi
    let s' : Finset {x : Fin (r + 1) // x ≠ 0} := s.image fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩
    let c' : {x : Fin (r + 1) // x ≠ 0} → ℝ :=
      fun x ↦ if hx : x.1 = 0 then 0 else c (x.1.pred hx)
    have hsum : ∑ x ∈ s', c' x • (p x.1 -ᵥ p 0) = 0 := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.succ_injective r (congrArg Subtype.val hab))]
      simpa [c', Fin.succ_ne_zero] using hc
    simpa [c', Fin.succ_ne_zero] using
      h s' c' hsum ⟨i.succ, Fin.succ_ne_zero i⟩ (Finset.mem_image_of_mem _ hi)
  · intro h s c hc x hx
    let s' : Finset (Fin r) := s.image fun y ↦ y.1.pred y.2
    let c' : Fin r → ℝ := fun j ↦ c ⟨j.succ, Fin.succ_ne_zero j⟩
    have hsum : ∑ j ∈ s', c' j • (p j.succ - p 0) = 0 := by
      rw [Finset.sum_image fun a _ b _ hab ↦
        Subtype.ext (by simpa [Fin.succ_pred] using congrArg Fin.succ hab)]
      simpa [c', Fin.succ_pred] using hc
    simpa [c', Fin.succ_pred] using h s' c' hsum (x.1.pred x.2) (Finset.mem_image_of_mem _ hx)

private lemma measurableSet_affineIndependent {d k : ℕ} :
    MeasurableSet {p : Fin k → EuclideanSpace ℝ (Fin d) | AffineIndependent ℝ p} := by
  cases k with
  | zero =>
    rw [show {p : Fin 0 → EuclideanSpace ℝ (Fin d) | AffineIndependent ℝ p} = Set.univ from by
      ext p; simp [affineIndependent_of_subsingleton]]
    exact MeasurableSet.univ
  | succ r =>
    let f : (Fin (r + 1) → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun p ↦ (Matrix.of fun i j : Fin r ↦ ⟪p i.succ - p 0, p j.succ - p 0⟫).det
    have hcont : Continuous f := Continuous.matrix_det (continuous_matrix fun i j ↦
      show Continuous fun p : Fin (r + 1) → EuclideanSpace ℝ (Fin d) ↦
          ⟪p i.succ - p 0, p j.succ - p 0⟫ from
        ((continuous_apply i.succ).sub (continuous_apply 0)).inner
          ((continuous_apply j.succ).sub (continuous_apply 0)))
    rw [show {p : Fin (r + 1) → EuclideanSpace ℝ (Fin d) | AffineIndependent ℝ p} =
        f ⁻¹' {0}ᶜ from Set.ext fun p ↦ by
      simp [f, affineIndependent_succ_iff_vsub_succ, linearIndependent_iff_gramDet_ne_zero]]
    exact hcont.measurable (MeasurableSet.singleton 0).compl

private lemma sigmaU_posDef {d : ℕ} {σnSq : ℝ} (hσ : 0 < σnSq)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosDef) :
    (σnSq • (R * (R + σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹)).PosDef := by
  let M : Matrix (Fin d) (Fin d) ℝ := R + σnSq • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hM_pd : M.PosDef := posDef_cov_add_noise hR.posSemidef hσ
  have h1_pd : (1 + σnSq • R⁻¹).PosDef :=
    (Matrix.PosDef.one (R := ℝ) (n := Fin d)).add_posSemidef (hR.inv.smul hσ).posSemidef
  have hprod : (1 + σnSq • R⁻¹) * (R * M⁻¹) = 1 := calc
    (1 + σnSq • R⁻¹) * (R * M⁻¹) = ((1 + σnSq • R⁻¹) * R) * M⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = (R + σnSq • (R⁻¹ * R)) * M⁻¹ := by rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    _ = M * M⁻¹ := by rw [Matrix.nonsing_inv_mul _ hR.det_pos.ne'.isUnit]
    _ = 1 := Matrix.mul_nonsing_inv _ hM_pd.det_pos.ne'.isUnit
  rw [← Matrix.inv_eq_right_inv hprod]; exact h1_pd.inv.smul hσ

private lemma hasLaw_err_and_X {Ω_s : Type*} [MeasurableSpace Ω_s] {μ : Measure Ω_s}
    [IsProbabilityMeasure μ] {d : ℕ} {τ σnSq : ℝ} (hτ : τ ^ 2 = 1) (hσ : 0 < σnSq)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosDef) {h n : Ω_s → EuclideanSpace ℝ (Fin d)}
    (hh_meas : Measurable h) (hn_meas : Measurable n)
    (hh_law : HasLaw h (multivariateGaussian 0 R) μ)
    (hn_law : HasLaw n (multivariateGaussian 0 (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))) μ)
    (hind : IndepFun h n μ) :
    let x : Ω_s → EuclideanSpace ℝ (Fin d) := fun ω ↦ τ • h ω + n ω
    let A : Matrix (Fin d) (Fin d) ℝ := lmmseMatrix τ σnSq R
    let e : Ω_s → EuclideanSpace ℝ (Fin d) := fun ω ↦ h ω - A.toEuclideanLin (x ω)
    let covX : Matrix (Fin d) (Fin d) ℝ := R + σnSq • (1 : Matrix (Fin d) (Fin d) ℝ)
    let covU : Matrix (Fin d) (Fin d) ℝ := σnSq • (R * covX⁻¹)
    IndepFun e x μ ∧ HasLaw e (multivariateGaussian 0 covU) μ ∧
      HasLaw x (multivariateGaussian 0 covX) μ := by
  classical
  dsimp only
  let x : Ω_s → EuclideanSpace ℝ (Fin d) := fun ω ↦ τ • h ω + n ω
  let A := lmmseMatrix τ σnSq R
  let e : Ω_s → EuclideanSpace ℝ (Fin d) := fun ω ↦ h ω - A.toEuclideanLin (x ω)
  let covX : Matrix (Fin d) (Fin d) ℝ := R + σnSq • 1
  let covU : Matrix (Fin d) (Fin d) ℝ := σnSq • (R * covX⁻¹)
  let B : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    Matrix.fromBlocks R 0 0 (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hS₂ : (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    ((Matrix.PosDef.one (R := ℝ) (n := Fin d)).smul hσ).posSemidef
  have hB_psd : B.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hR.posSemidef.isHermitian.fromBlocks (by simp) hS₂.isHermitian, fun v ↦ ?_⟩
    rw [show star v ⬝ᵥ B *ᵥ v = (star (fun i ↦ v (.inl i)) ⬝ᵥ R *ᵥ fun i ↦ v (.inl i)) +
        (star (fun i ↦ v (.inr i)) ⬝ᵥ (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
          fun i ↦ v (.inr i)) from by simp [B, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        mul_add]]
    exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hR.posSemidef).2 _)
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hS₂).2 _)
  have hB_prod : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) B).map
      EuclideanSpace.sumEquivProd = (multivariateGaussian 0 R).prod
        (multivariateGaussian 0 (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
    have hindB := (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff
      (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) hB_psd).mpr (by ext i j; simp [B])
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map
      (μ := multivariateGaussian 0 B) (by fun_prop) (by fun_prop)).mp hindB
    have hprojB : ∀ (s : Fin d → Fin d ⊕ Fin d) (S : Matrix (Fin d) (Fin d) ℝ),
        B.submatrix s s = S → (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) B).map
          (fun z ↦ WithLp.toLp 2 fun i : Fin d ↦ z (s i)) = multivariateGaussian 0 S :=
      fun s S hS ↦ by rw [TauCeti.Probability.map_comp_multivariateGaussian 0 hB_psd s, hS]; congr 1
    have h1 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) B).map
        (fun z ↦ (EuclideanSpace.sumEquivProd z).1) = multivariateGaussian 0 R :=
      hprojB Sum.inl R rfl
    have h2 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) B).map
        (fun z ↦ (EuclideanSpace.sumEquivProd z).2) =
        multivariateGaussian 0 (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
      hprojB Sum.inr (σnSq • 1) rfl
    rwa [h1, h2] at hmap
  have hhn_law : HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (h ω, n ω))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) B) μ := by
    refine ⟨(EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp
      (hh_meas.prodMk hn_meas)).aemeasurable, ?_⟩
    rw [show (fun ω ↦ EuclideanSpace.sumEquivProd.symm (h ω, n ω)) =
        EuclideanSpace.sumEquivProd.symm ∘ (fun ω ↦ (h ω, n ω)) from rfl,
      ← Measure.map_map EuclideanSpace.sumEquivProd.symm.continuous.measurable
        (hh_meas.prodMk hn_meas),
      ((indepFun_iff_hasLaw_prodMk_prod hh_law hn_law).mp hind).map_eq, ← hB_prod,
      Measure.map_map EuclideanSpace.sumEquivProd.symm.continuous.measurable
        EuclideanSpace.sumEquivProd.continuous.measurable]; simp
  let L : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    Matrix.fromBlocks ((1 : Matrix (Fin d) (Fin d) ℝ) - τ • A) (-A) (τ • 1) 1
  have hsymm_inl : ∀ (u v : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      (EuclideanSpace.sumEquivProd.symm (u, v)) (Sum.inl j) = u j := fun _ _ _ ↦ rfl
  have hsymm_inr : ∀ (u v : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      (EuclideanSpace.sumEquivProd.symm (u, v)) (Sum.inr j) = v j := fun _ _ _ ↦ rfl
  have hex_eq : (fun ω ↦ EuclideanSpace.sumEquivProd.symm (e ω, x ω)) =
      fun ω ↦ L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (h ω, n ω)) := by
    ext ω a; rcases a with i | i
    · have hAx : (A.toEuclideanLin (x ω)) i =
          ∑ j : Fin d, A i j * (τ * h ω j + n ω j) := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, x]
      have hL : L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (h ω, n ω)) (Sum.inl i) =
          h ω i - ∑ j : Fin d, A i j * (τ * h ω j + n ω j) := by
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, L,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, WithLp.ofLp_toLp,
          hsymm_inl, hsymm_inr]
        have h1 : ∀ j : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) - τ • A) i j * h ω j =
            (if i = j then h ω j else 0) - τ * A i j * h ω j := fun j ↦ by
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte, Matrix.neg_apply, neg_mul,
          Finset.sum_neg_distrib]
        rw [← sub_eq_add_neg, sub_sub, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      simpa [e, hAx, hsymm_inl] using hL.symm
    · have hL : L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (h ω, n ω)) (Sum.inr i) =
          τ * h ω i + n ω i := by
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, L,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, WithLp.ofLp_toLp,
          hsymm_inl, hsymm_inr]
      simpa [x, hsymm_inr] using hL.symm
  have hex_law : HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (e ω, x ω))
      (multivariateGaussian 0 (L * B * Lᵀ)) μ := by
    have hcompL : HasLaw (fun z ↦ L.toEuclideanLin z + 0)
        (multivariateGaussian 0 (L * B * Lᵀ)) (multivariateGaussian 0 B) :=
      ⟨by fun_prop, by
        simpa only [map_zero, add_zero] using
          TauCeti.Probability.map_affine_multivariateGaussian
            (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) hB_psd L 0⟩
    exact (hcompL.fun_comp hhn_law).congr
      (Filter.Eventually.of_forall fun ω ↦ (congrFun hex_eq ω).trans (add_zero _).symm)
  have hM_pd : covX.PosDef := posDef_cov_add_noise hR.posSemidef hσ
  have hM_unit : IsUnit covX.det := hM_pd.det_pos.ne'.isUnit
  have hLB : L * B = Matrix.fromBlocks (((1 : Matrix (Fin d) (Fin d) ℝ) - τ • A) * R)
      (-σnSq • A) ((τ • (1 : Matrix (Fin d) (Fin d) ℝ)) * R) (σnSq • 1) := by
    simp only [L, B, Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_smul, Matrix.mul_one, smul_neg, neg_smul]
  have hLT : Lᵀ = Matrix.fromBlocks ((1 - τ • A)ᵀ) ((τ • 1)ᵀ) (-A)ᵀ 1ᵀ :=
    Matrix.fromBlocks_transpose _ _ _ _
  have hA_mul : A * covX = τ • R := by
    simp only [A, lmmseMatrix_def, covX, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hM_unit, Matrix.mul_one]
  have hcross_zero : (L * B * Lᵀ).submatrix Sum.inl Sum.inr = 0 := by
    rw [hLB, hLT, Matrix.fromBlocks_multiply]
    have h12 : (((1 : Matrix (Fin d) (Fin d) ℝ) - τ • A) * R) *
          (τ • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ +
        (-σnSq • A) * (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ = 0 := by
      rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one,
        Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, smul_sub, Matrix.smul_mul, smul_smul,
        ← sq, hτ, one_smul, neg_smul, show τ • R - A * R + -(σnSq • A) = τ • R - A * covX by
          simp only [covX, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]; abel,
        hA_mul, sub_self]
    ext i j; exact congrFun (congrFun h12 i) j
  have hLBL_psd : (L * B * Lᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hB_psd.mul_mul_conjTranspose_same L
  have hind_ex_law := (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff
    (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) hLBL_psd).mpr hcross_zero
  have hx_meas : Measurable x := (hh_meas.const_smul τ).add hn_meas
  have he_meas : Measurable e :=
    hh_meas.sub ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.measurable.comp hx_meas)
  have hind_ex : IndepFun e x μ := by
    let φ := fun ω ↦ EuclideanSpace.sumEquivProd.symm (e ω, x ω)
    let π₁ := fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ (EuclideanSpace.sumEquivProd z).1
    let π₂ := fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ (EuclideanSpace.sumEquivProd z).2
    have hφ : Measurable φ :=
      EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp (he_meas.prodMk hx_meas)
    have hπ₁ : Measurable π₁ :=
      measurable_fst.comp EuclideanSpace.sumEquivProd.continuous.measurable
    have hπ₂ : Measurable π₂ :=
      measurable_snd.comp EuclideanSpace.sumEquivProd.continuous.measurable
    have hφ_map : ∀ {α : Type} [MeasurableSpace α] (g : EuclideanSpace ℝ (Fin d ⊕ Fin d) → α),
        Measurable g → μ.map (g ∘ φ) = (multivariateGaussian 0 (L * B * Lᵀ)).map g :=
      fun g hg ↦ by rw [← Measure.map_map hg hφ, hex_law.map_eq]
    rw [indepFun_iff_map_prod_eq_prod_map_map he_meas.aemeasurable hx_meas.aemeasurable,
      show (fun ω ↦ (e ω, x ω)) = (fun z ↦ (π₁ z, π₂ z)) ∘ φ from funext fun ω ↦
        (EuclideanSpace.sumEquivProd.apply_symm_apply (e ω, x ω)).symm,
      show e = π₁ ∘ φ from funext fun ω ↦
        congrArg Prod.fst (EuclideanSpace.sumEquivProd.apply_symm_apply (e ω, x ω)).symm,
      show x = π₂ ∘ φ from funext fun ω ↦
        congrArg Prod.snd (EuclideanSpace.sumEquivProd.apply_symm_apply (e ω, x ω)).symm,
      hφ_map (fun z ↦ (π₁ z, π₂ z)) (hπ₁.prodMk hπ₂), hφ_map π₁ hπ₁, hφ_map π₂ hπ₂]
    exact (indepFun_iff_map_prod_eq_prod_map_map hπ₁.aemeasurable hπ₂.aemeasurable).mp hind_ex_law
  have htop_block : (L * B * Lᵀ).submatrix Sum.inl Sum.inl = covU := by
    rw [hLB, hLT, Matrix.fromBlocks_multiply]
    have hcovX_t : covXᵀ = covX := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM_pd.isHermitian.eq
    have hR_t : Rᵀ = R := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
    have hMinv : (covX⁻¹)ᵀ = covX⁻¹ := by rw [Matrix.transpose_nonsing_inv, hcovX_t]
    have hRc : R * covX⁻¹ = covX⁻¹ * R := by
      have hMR : covX * R = R * covX := by simp [covX, add_mul, mul_add]
      calc R * covX⁻¹ = covX⁻¹ * (R * covX) * covX⁻¹ := by
            rw [← hMR, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM_unit, Matrix.one_mul]
        _ = covX⁻¹ * R := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM_unit,
              Matrix.mul_one]
    have h1m : (1 : Matrix (Fin d) (Fin d) ℝ) - τ • A = σnSq • covX⁻¹ := calc
      (1 : Matrix (Fin d) (Fin d) ℝ) - τ • A = covX * covX⁻¹ - R * covX⁻¹ := by
          simp only [A, covX, lmmseMatrix_def, smul_smul, ← sq, hτ, one_smul,
            Matrix.mul_nonsing_inv _ hM_unit]
      _ = σnSq • covX⁻¹ := by
          rw [← Matrix.sub_mul, show covX - R = σnSq • 1 from add_sub_cancel_left _ _,
            Matrix.smul_mul, Matrix.one_mul]
    have hAs : Aᵀ = τ • (covX⁻¹ * R) := by
      rw [show A = τ • (R * covX⁻¹) from lmmseMatrix_def _ _ _, Matrix.transpose_smul,
        Matrix.transpose_mul, hR_t, hMinv]
    have hmat : ((1 - τ • A) * R) * (1 - τ • A)ᵀ + (-σnSq • A) * (-A)ᵀ = covU := by
      rw [h1m, Matrix.transpose_smul, hMinv, Matrix.transpose_neg, hAs, neg_smul,
        Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      have ht1 : ((σnSq • covX⁻¹) * R) * (σnSq • covX⁻¹) =
          σnSq • (covX⁻¹ * R * (σnSq • covX⁻¹)) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have ht2 : (σnSq • A) * (τ • (covX⁻¹ * R)) = σnSq • (covX⁻¹ * R * (R * covX⁻¹)) := by
        simp only [A, lmmseMatrix_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [show τ * (σnSq * τ) = σnSq by nlinarith [hτ]]
        congr 1; change R * covX⁻¹ * (covX⁻¹ * R) = covX⁻¹ * R * (R * covX⁻¹)
        calc R * covX⁻¹ * (covX⁻¹ * R) = (covX⁻¹ * R) * (covX⁻¹ * R) := by rw [hRc]
          _ = covX⁻¹ * (R * (covX⁻¹ * R)) := by rw [Matrix.mul_assoc]
          _ = covX⁻¹ * (R * (R * covX⁻¹)) := by rw [← hRc]
          _ = covX⁻¹ * R * (R * covX⁻¹) := by rw [← Matrix.mul_assoc]
      rw [ht1, ht2, ← smul_add, ← Matrix.mul_add,
        show σnSq • covX⁻¹ + R * covX⁻¹ = 1 from by
          rw [show σnSq • covX⁻¹ + R * covX⁻¹ = (R + σnSq • 1) * covX⁻¹ by
            rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, add_comm]]
          exact Matrix.mul_nonsing_inv _ hM_unit, Matrix.mul_one, ← hRc]
    ext i j; exact congrFun (congrFun hmat i) j
  have hbot_block : (L * B * Lᵀ).submatrix Sum.inr Sum.inr = covX := by
    rw [hLB, hLT, Matrix.fromBlocks_multiply]
    have hmat : ((τ • (1 : Matrix (Fin d) (Fin d) ℝ)) * R) *
          (τ • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ +
        (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ = covX := by
      rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq, hτ, one_smul, Matrix.mul_one]
    ext i j; exact congrFun (congrFun hmat i) j
  have hproj_law : ∀ (s : Fin d → Fin d ⊕ Fin d) (S : Matrix (Fin d) (Fin d) ℝ),
      (L * B * Lᵀ).submatrix s s = S →
      HasLaw (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ WithLp.toLp 2 fun i : Fin d ↦ z (s i))
        (multivariateGaussian 0 S) (multivariateGaussian 0 (L * B * Lᵀ)) := fun s S hS ↦
    ⟨by fun_prop, by
      rw [TauCeti.Probability.map_comp_multivariateGaussian 0 hLBL_psd s, hS]; congr 1⟩
  exact ⟨hind_ex,
    ((hproj_law Sum.inl covU htop_block).fun_comp hex_law).congr
      (Filter.Eventually.of_forall fun _ ↦ PiLp.ext fun _ ↦ rfl),
    ((hproj_law Sum.inr covX hbot_block).fun_comp hex_law).congr
      (Filter.Eventually.of_forall fun _ ↦ PiLp.ext fun _ ↦ rfl)⟩

private lemma ae_distinct_coord0 {d N : ℕ} (hd : 1 ≤ d)
    {Ω_s : Type*} [MeasurableSpace Ω_s] {μ : Measure Ω_s} [IsProbabilityMeasure μ]
    {covX : Matrix (Fin d) (Fin d) ℝ} (hcovX : covX.PosDef)
    {X : Fin N → Ω_s → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ m, Measurable (X m))
    (hX_law : ∀ m, HasLaw (X m) (multivariateGaussian 0 covX) μ) (hX_ind : iIndepFun X μ) :
    ∀ᵐ ω ∂μ, ∀ i j : Fin N, i ≠ j → X i ω ⟨0, hd⟩ ≠ X j ω ⟨0, hd⟩ := by
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ hne ↦ absurd hij hne
  · let s : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      {q | q.1 ⟨0, hd⟩ = q.2 ⟨0, hd⟩}
    have hproj0 : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z ⟨0, hd⟩) :=
      (EuclideanSpace.proj (⟨0, hd⟩ : Fin d) :
        StrongDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.measurable
    have hs_meas : MeasurableSet s :=
      measurableSet_eq_fun (hproj0.comp measurable_fst) (hproj0.comp measurable_snd)
    let a : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have hnull : μ {ω | X i ω ⟨0, hd⟩ = X j ω ⟨0, hd⟩} = 0 := by
      rw [show {ω | X i ω ⟨0, hd⟩ = X j ω ⟨0, hd⟩} = (fun ω ↦ (X i ω, X j ω)) ⁻¹' s from rfl,
        ← Measure.map_apply ((hX_meas i).prodMk (hX_meas j)) hs_meas,
        (indepFun_iff_map_prod_eq_prod_map_map (hX_meas i).aemeasurable
          (hX_meas j).aemeasurable).mp (hX_ind.indepFun hij), Measure.prod_apply_symm hs_meas]
      simp_rw [show ∀ w : EuclideanSpace ℝ (Fin d), (μ.map (X i)) ((fun u ↦ (u, w)) ⁻¹' s) = 0
        from fun w ↦ by
          have hsub : ((fun u ↦ (u, w)) ⁻¹' s) ⊆
              (hyperplaneSubspace a (w ⟨0, hd⟩) : Set (EuclideanSpace ℝ (Fin d))) :=
            fun u hu ↦ by
              change ⟪a, u⟫ = w ⟨0, hd⟩; simpa [s, a, EuclideanSpace.inner_single_left] using hu
          rw [(hX_law i).map_eq]
          exact measure_mono_null hsub (multivariateGaussian_affineSubspace_eq_zero hcovX _
            (hyperplaneSubspace_ne_top (single_zero_ne_zero hd) _))]
      simp
    exact (ae_iff.mpr (by simpa only [ne_eq, not_not] using hnull)).mono fun _ hω _ ↦ hω

private lemma ae_affineIndependent_of_inj {d N : ℕ} (hd : 1 ≤ d)
    {Ω_s : Type*} [MeasurableSpace Ω_s] {μ : Measure Ω_s} [IsProbabilityMeasure μ]
    {covX : Matrix (Fin d) (Fin d) ℝ} (hcovX : covX.PosDef)
    {X : Fin N → Ω_s → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ m, Measurable (X m))
    (hX_law : ∀ m, HasLaw (X m) (multivariateGaussian 0 covX) μ) (hX_ind : iIndepFun X μ) :
    ∀ k : ℕ, k ≤ d + 1 → ∀ g : Fin k → Fin N, g.Injective →
      ∀ᵐ ω ∂μ, AffineIndependent ℝ (fun i : Fin k ↦ X (g i) ω)
  | 0, _, _, _ => Filter.Eventually.of_forall fun _ ↦ affineIndependent_of_subsingleton ℝ _
  | k + 1, hk, g, hg => by
    have hk' : k ≤ d := Nat.le_of_succ_le_succ hk
    let g' : Fin k → Fin N := fun i ↦ g i.castSucc
    have ih := ae_affineIndependent_of_inj hd hcovX hX_meas hX_law hX_ind k (by omega) g'
      (hg.comp (Fin.castSucc_injective k))
    have hind_set := (hX_ind.precomp hg).indepFun_finset {Fin.last k}
      (Finset.univ.erase (Fin.last k))
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)) (fun i ↦ hX_meas (g i))
    let φ : (({Fin.last k} : Finset (Fin (k + 1))) → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) := fun f ↦ f ⟨Fin.last k, Finset.mem_singleton_self _⟩
    let ψ : ((Finset.univ.erase (Fin.last k) : Finset (Fin (k + 1))) →
        EuclideanSpace ℝ (Fin d)) → Fin k → EuclideanSpace ℝ (Fin d) :=
      fun f j ↦ f ⟨j.castSucc, Finset.mem_erase.mpr
        ⟨Fin.castSucc_ne_last j, Finset.mem_univ _⟩⟩
    have hind_last : IndepFun (X (g (Fin.last k))) (fun ω (j : Fin k) ↦ X (g' j) ω) μ :=
      hind_set.comp (φ := φ) (ψ := ψ) (measurable_pi_apply _)
        (Measurable.of_eval fun j ↦ measurable_pi_apply _)
    let B : Set (EuclideanSpace ℝ (Fin d) × (Fin k → EuclideanSpace ℝ (Fin d))) :=
      {q | AffineIndependent ℝ q.2 ∧ ¬ AffineIndependent ℝ (Fin.snoc q.2 q.1)}
    have hsnoc_cont : Continuous (fun q : EuclideanSpace ℝ (Fin d) ×
        (Fin k → EuclideanSpace ℝ (Fin d)) ↦
        (@Fin.snoc k (fun _ ↦ EuclideanSpace ℝ (Fin d)) q.2 q.1)) := continuous_pi fun i ↦ by
      cases i using Fin.lastCases with
      | cast j => simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_snd
      | last => simp only [Fin.snoc_last]; exact continuous_fst
    have hB_meas : MeasurableSet B :=
      (measurableSet_affineIndependent.preimage measurable_snd).inter
        (measurableSet_affineIndependent.preimage hsnoc_cont.measurable).compl
    have hnull : μ {ω | (X (g (Fin.last k)) ω, fun j : Fin k ↦ X (g' j) ω) ∈ B} = 0 := by
      have hmeas_fst := hX_meas (g (Fin.last k))
      have hmeas_snd : Measurable fun ω (j : Fin k) ↦ X (g' j) ω :=
        Measurable.of_eval fun j ↦ hX_meas (g' j)
      rw [show {ω | (X (g (Fin.last k)) ω, fun j : Fin k ↦ X (g' j) ω) ∈ B} =
          (fun ω ↦ (X (g (Fin.last k)) ω, fun j : Fin k ↦ X (g' j) ω)) ⁻¹' B from rfl,
        ← Measure.map_apply (hmeas_fst.prodMk hmeas_snd) hB_meas,
        (indepFun_iff_map_prod_eq_prod_map_map hmeas_fst.aemeasurable
          hmeas_snd.aemeasurable).mp hind_last, Measure.prod_apply_symm hB_meas]
      have hzero : ∀ p : Fin k → EuclideanSpace ℝ (Fin d),
          (μ.map (X (g (Fin.last k)))) ((fun u ↦ (u, p)) ⁻¹' B) = 0 := fun p ↦ by
        by_cases hp : AffineIndependent ℝ p
        · have hsub : ((fun u ↦ (u, p)) ⁻¹' B) ⊆
              (affineSpan ℝ (Set.range p) : Set (EuclideanSpace ℝ (Fin d))) := fun u hu ↦ by
            by_contra hnot; refine hu.2 ?_
            let e : Fin k ≃ {y : Fin (k + 1) // y ≠ Fin.last k} :=
              ⟨fun j ↦ ⟨j.castSucc, Fin.castSucc_ne_last j⟩, fun y ↦ y.1.castPred y.2,
                fun _ ↦ Fin.castPred_castSucc,
                fun y ↦ Subtype.ext ((Fin.castPred_eq_iff_eq_castSucc y.1 y.2 _).mp rfl)⟩
            let snoc : Fin (k + 1) → EuclideanSpace ℝ (Fin d) := Fin.snoc p u
            have ha : AffineIndependent ℝ
                (fun y : {y : Fin (k + 1) // y ≠ Fin.last k} ↦ snoc y.1) := by
              rw [← affineIndependent_equiv e]
              simpa [Function.comp_def, e, snoc, Fin.snoc_castSucc] using hp
            have himg : snoc '' {y : Fin (k + 1) | y ≠ Fin.last k} = Set.range p := by
              ext z; constructor
              · rintro ⟨y, hy, rfl⟩; refine ⟨y.castPred hy, ?_⟩
                have hy_eq : y = (y.castPred hy).castSucc :=
                  (Fin.castPred_eq_iff_eq_castSucc y hy _).mp rfl
                conv_rhs => rw [hy_eq]
                simp only [snoc, Fin.snoc_castSucc]
              · rintro ⟨j, rfl⟩
                exact ⟨j.castSucc, Fin.castSucc_ne_last j, by simp only [snoc, Fin.snoc_castSucc]⟩
            refine ha.affineIndependent_of_notMem_span ?_
            simpa [snoc, Fin.snoc_last, himg] using hnot
          rw [(hX_law (g (Fin.last k))).map_eq]
          exact measure_mono_null hsub (multivariateGaussian_affineSubspace_eq_zero hcovX _
            (affineSpan_range_ne_top hd hk' p))
        · rw [show ((fun u ↦ (u, p)) ⁻¹' B) = ∅ from by ext u; simp [B, hp], measure_empty]
      simp only [hzero, lintegral_zero]
    have hae_notB : ∀ᵐ ω ∂μ, (X (g (Fin.last k)) ω, fun j : Fin k ↦ X (g' j) ω) ∉ B :=
      ae_iff.mpr (by simpa only [Set.mem_ofPred_eq, not_not] using hnull)
    filter_upwards [ih, hae_notB] with ω hω_ih hω_notB
    have hsnoc_aff : AffineIndependent ℝ
        (Fin.snoc (fun j : Fin k ↦ X (g' j) ω) (X (g (Fin.last k)) ω)) :=
      by_contra fun hbad ↦ hω_notB ⟨hω_ih, hbad⟩
    rwa [show Fin.snoc (fun j : Fin k ↦ X (g' j) ω) (X (g (Fin.last k)) ω) =
        fun i : Fin (k + 1) ↦ X (g i) ω from funext fun i ↦ by
      cases i using Fin.lastCases <;> simp [Fin.snoc_castSucc, Fin.snoc_last, g']] at hsnoc_aff

private lemma ae_affineIndependent_all_card {d N : ℕ} (hd : 1 ≤ d)
    {Ω_s : Type*} [MeasurableSpace Ω_s] {μ : Measure Ω_s} [IsProbabilityMeasure μ]
    {covX : Matrix (Fin d) (Fin d) ℝ} (hcovX : covX.PosDef)
    {X : Fin N → Ω_s → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ m, Measurable (X m))
    (hX_law : ∀ m, HasLaw (X m) (multivariateGaussian 0 covX) μ) (hX_ind : iIndepFun X μ) :
    ∀ᵐ ω ∂μ, ∀ S : Finset (Fin N), S.card = d + 1 →
      AffineIndependent ℝ (fun s : S ↦ X s.1 ω) := by
  rw [ae_all_iff]; intro S
  by_cases hS : S.card = d + 1
  · let e : Fin (d + 1) ≃ S := (S.equivFinOfCardEq hS).symm
    filter_upwards [ae_affineIndependent_of_inj hd hcovX hX_meas hX_law hX_ind (d + 1) le_rfl
      (fun i ↦ (e i).1) (Subtype.val_injective.comp e.injective)] with ω hω _
    exact (affineIndependent_equiv e).mp hω
  · exact Filter.Eventually.of_forall fun _ hbad ↦ absurd hbad hS

/-- OLS sample leverage / hat-matrix weight `p_{k,m}` so that
`\hat{\mathbf{h}}_{\mathrm{OLS}}(\mathbf{x}_k) = \sum_m p_{k,m} \mathbf{h}_m`. -/
noncomputable def leverageWeight {d N : ℕ}
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (k m : Fin N) : ℝ :=
  (N : ℝ)⁻¹ + ⟪(olsCovX Z)⁻¹.toEuclideanLin ((Z k).1 - sampleMeanX Z), (Z m).1 - sampleMeanX Z⟫

lemma leverageWeight_def {d N : ℕ}
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (k m : Fin N) :
    leverageWeight Z k m = (N : ℝ)⁻¹ +
      ⟪(olsCovX Z)⁻¹.toEuclideanLin ((Z k).1 - sampleMeanX Z), (Z m).1 - sampleMeanX Z⟫ := by
  dsimp only [leverageWeight]

private lemma leverageWeight_eq_of_fst_eq {d N : ℕ}
    {Z₁ Z₂ : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hfst : ∀ m, (Z₁ m).1 = (Z₂ m).1) (k m : Fin N) :
    leverageWeight Z₁ k m = leverageWeight Z₂ k m := by
  have hm : sampleMeanX Z₁ = sampleMeanX Z₂ := by simp only [sampleMeanX_def, hfst]
  have hc : olsCovX Z₁ = olsCovX Z₂ := by simp only [olsCovX_def, hfst, hm]
  rw [leverageWeight_def, leverageWeight_def, hm, hc, hfst k, hfst m]

lemma olsEstimator_at_sample_eq_sum_leverageWeight {d N : ℕ} (hN : 0 < N)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (k : Fin N) :
    olsEstimator Z (Z k).1 = ∑ m : Fin N, leverageWeight Z k m • (Z m).2 := by
  let v := (olsCovX Z)⁻¹.toEuclideanLin ((Z k).1 - sampleMeanX Z)
  have hmul : (olsWeight Z).toEuclideanLin ((Z k).1 - sampleMeanX Z) =
      (olsCrossCov Z).toEuclideanLin v := by
    rw [olsWeight_def]; ext i; simp [v, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hcross : (olsCrossCov Z).toEuclideanLin v =
      ∑ m : Fin N, ⟪v, (Z m).1 - sampleMeanX Z⟫ • ((Z m).2 - sampleMeanH Z) := by
    ext i; rw [olsCrossCov_def]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply,
      Matrix.vecMulVec_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_in : ∑ m : Fin N, ⟪v, (Z m).1 - sampleMeanX Z⟫ = 0 := by
    rw [← inner_sum, sum_centeredX_eq_zero hN Z, inner_zero_right]
  have hlin_part : (olsWeight Z).toEuclideanLin ((Z k).1 - sampleMeanX Z) =
      ∑ m : Fin N, ⟪v, (Z m).1 - sampleMeanX Z⟫ • (Z m).2 := by
    rw [hmul, hcross]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_in, zero_smul, sub_zero]
  rw [olsEstimator_def, hlin_part, sampleMeanH_def, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [leverageWeight_def, add_smul, add_comm]

lemma sum_leverageWeight_sq_eq {d N : ℕ} (hN : 0 < N)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (hC : (olsCovX Z).PosDef) (k : Fin N) :
    ∑ m : Fin N, leverageWeight Z k m ^ 2 = leverageWeight Z k k := by
  let v := (olsCovX Z)⁻¹.toEuclideanLin ((Z k).1 - sampleMeanX Z)
  have hquad : ∑ m : Fin N, ⟪v, (Z m).1 - sampleMeanX Z⟫ ^ 2 = ⟪v, (Z k).1 - sampleMeanX Z⟫ := by
    have hdot := dotProduct_olsCovX_mulVec Z v.ofLp
    rw [WithLp.toLp_ofLp 2 v] at hdot; rw [← hdot]
    have hCv : olsCovX Z *ᵥ v.ofLp = ((Z k).1 - sampleMeanX Z).ofLp := by
      have hv_mul : v.ofLp = (olsCovX Z)⁻¹ *ᵥ ((Z k).1 - sampleMeanX Z).ofLp := by
        ext i; simp [v, Matrix.toLpLin_apply]
      rw [hv_mul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hC.det_pos.ne'.isUnit,
        Matrix.one_mulVec]
    rw [hCv]; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hsum_in : ∑ m : Fin N, ⟪v, (Z m).1 - sampleMeanX Z⟫ = 0 := by
    rw [← inner_sum, sum_centeredX_eq_zero hN Z, inner_zero_right]
  have hsum_inv : ∑ _m : Fin N, ((N : ℝ)⁻¹ ^ 2 : ℝ) = (N : ℝ)⁻¹ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
  simp_rw [leverageWeight_def, add_sq, Finset.sum_add_distrib]
  change (∑ _m : Fin N, ((N : ℝ)⁻¹ ^ 2 : ℝ)) +
      (∑ m : Fin N, 2 * (N : ℝ)⁻¹ * ⟪v, (Z m).1 - sampleMeanX Z⟫) +
      (∑ m : Fin N, ⟪v, (Z m).1 - sampleMeanX Z⟫ ^ 2) = (N : ℝ)⁻¹ + ⟪v, (Z k).1 - sampleMeanX Z⟫
  rw [hsum_inv, ← Finset.mul_sum, hsum_in, mul_zero, hquad, add_zero]

lemma one_sub_leverageWeight_ne_zero {d N : ℕ} (hd : 1 ≤ d) (hN : d + 2 ≤ N)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (hC : (olsCovX Z).PosDef)
    (haff : ∀ S : Finset (Fin N), S.card = d + 1 → AffineIndependent ℝ (fun s : S ↦ (Z s.1).1))
    (k : Fin N) : 1 - leverageWeight Z k k ≠ 0 := fun hzero ↦ by
  have hpk : leverageWeight Z k k = 1 := (sub_eq_zero.mp hzero).symm
  have hsum := sum_leverageWeight_sq_eq (by omega) Z hC k
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), hpk, one_pow] at hsum
  have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    (show ∑ x ∈ Finset.univ.erase k, leverageWeight Z k x ^ 2 = 0 by linarith)
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq (show d + 1 ≤
    (Finset.univ.erase k).card by rw [Finset.card_erase_of_mem (by simp)]; simp; omega)
  let v := (olsCovX Z)⁻¹.toEuclideanLin ((Z k).1 - sampleMeanX Z)
  have hv0 : v ≠ 0 := fun h0 ↦ by
    have h1 : leverageWeight Z k k = (N : ℝ)⁻¹ := by
      rw [leverageWeight_def]; change (N : ℝ)⁻¹ + ⟪v, (Z k).1 - sampleMeanX Z⟫ = _; rw [h0]; simp
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
    have hmul := mul_inv_cancel₀ (show (N : ℝ) ≠ 0 by linarith)
    have hinv0 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
    nlinarith
  have hconst : ∀ s : S, ⟪v, (Z s.1).1⟫ = ⟪v, sampleMeanX Z⟫ - (N : ℝ)⁻¹ := fun s ↦ by
    have hpm : leverageWeight Z k s.1 = 0 := sq_eq_zero_iff.mp (hsum0 s.1 (hS_sub s.2))
    rw [leverageWeight_def] at hpm
    change (N : ℝ)⁻¹ + ⟪v, (Z s.1).1 - sampleMeanX Z⟫ = 0 at hpm
    rw [inner_sub_right] at hpm; linarith
  exact not_affineIndependent_of_const_inner (by simpa using hS_card) (haff S hS_card) hv0 hconst

private lemma indepFun_fst_pair_snd {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hAB : IndepFun A B μ) (hABC : IndepFun (fun ω ↦ (A ω, B ω)) C μ) :
    IndepFun A (fun ω ↦ (B ω, C ω)) μ := by
  have hBCm : Measurable fun ω ↦ (B ω, C ω) := hB.prodMk hC
  rw [indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hBCm.aemeasurable]
  have hmap_AB := (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).mp hAB
  have hmap_ABC := (indepFun_iff_map_prod_eq_prod_map_map
    (hA.prodMk hB).aemeasurable hC.aemeasurable).mp hABC
  refine Measure.ext_prod₃ fun {s t u} hs ht hu ↦ ?_
  have htri : Measurable (fun ω ↦ ((A ω, B ω), C ω)) := (hA.prodMk hB).prodMk hC
  have hLHS : (μ.map (fun ω ↦ (A ω, (B ω, C ω)))) (s ×ˢ (t ×ˢ u)) =
      (μ.map A) s * (μ.map B) t * (μ.map C) u := by
    rw [Measure.map_apply (hA.prodMk hBCm) (hs.prod (ht.prod hu)),
      show (fun ω ↦ (A ω, (B ω, C ω))) ⁻¹' (s ×ˢ (t ×ˢ u)) =
        (fun ω ↦ ((A ω, B ω), C ω)) ⁻¹' ((s ×ˢ t) ×ˢ u) from by ext ω; simp [and_assoc],
      ← Measure.map_apply htri ((hs.prod ht).prod hu), hmap_ABC, Measure.prod_prod, hmap_AB,
      Measure.prod_prod]
  have hBC : (μ.map (fun ω ↦ (B ω, C ω))) (t ×ˢ u) = (μ.map B) t * (μ.map C) u := by
    rw [Measure.map_apply hBCm (ht.prod hu), show (fun ω ↦ (B ω, C ω)) ⁻¹' (t ×ˢ u) =
        (fun ω ↦ ((A ω, B ω), C ω)) ⁻¹' ((Set.univ ×ˢ t) ×ˢ u) from by ext ω; simp,
      ← Measure.map_apply htri ((MeasurableSet.univ.prod ht).prod hu), hmap_ABC,
      Measure.prod_prod, hmap_AB, Measure.prod_prod, Measure.map_apply hA MeasurableSet.univ,
      Set.preimage_univ, measure_univ, one_mul]
  rw [hLHS, Measure.prod_prod, hBC, mul_assoc]

private lemma measurable_matrix_inv {n : ℕ} :
    Measurable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A⁻¹) := by
  rw [show (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A⁻¹) = fun A ↦ A.det⁻¹ • A.adjugate from
    funext fun A ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv]]
  exact (measurable_inv.comp continuous_id.matrix_det.measurable).smul
    continuous_id.matrix_adjugate.measurable

private lemma ae_ne_olsEstimator_at_sample {d N : ℕ} (hd : 1 ≤ d) (hN : d + 2 ≤ N)
    {τ σnSq : ℝ} (hτ : τ ^ 2 = 1) (hσ : 0 < σnSq)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosDef)
    {Ω_s : Type*} [MeasurableSpace Ω_s] {μ : Measure Ω_s} [IsProbabilityMeasure μ]
    {H N_noise : Fin N → Ω_s → EuclideanSpace ℝ (Fin d)}
    (hH_meas : ∀ m, Measurable (H m)) (hN_meas : ∀ m, Measurable (N_noise m))
    (hH_law : ∀ m, HasLaw (H m) (multivariateGaussian 0 R) μ)
    (hN_law : ∀ m, HasLaw (N_noise m) (multivariateGaussian 0 (σnSq • 1)) μ)
    (hHN_ind : ∀ m, IndepFun (H m) (N_noise m) μ)
    (hHN_iid : iIndepFun (fun m ω ↦ (H m ω, N_noise m ω)) μ) :
    let X : Fin N → Ω_s → EuclideanSpace ℝ (Fin d) := fun m ω ↦ τ • H m ω + N_noise m ω
    let Z : Ω_s → Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      fun ω m ↦ (X m ω, H m ω)
    ∀ᵐ ω ∂μ, ∀ k : Fin N, H k ω ≠ olsEstimator (Z ω) (X k ω) := by
  classical
  dsimp only
  let X : Fin N → Ω_s → EuclideanSpace ℝ (Fin d) := fun m ω ↦ τ • H m ω + N_noise m ω
  let Z : Ω_s → Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun ω m ↦ (X m ω, H m ω)
  let covX : Matrix (Fin d) (Fin d) ℝ := R + σnSq • (1 : Matrix (Fin d) (Fin d) ℝ)
  let covU : Matrix (Fin d) (Fin d) ℝ := σnSq • (R * covX⁻¹)
  have hcovX_pd : covX.PosDef := posDef_cov_add_noise hR.posSemidef hσ
  have hcovU_pd : covU.PosDef := sigmaU_posDef hσ hR
  have hX_meas : ∀ m, Measurable (X m) := fun m ↦ ((hH_meas m).const_smul τ).add (hN_meas m)
  have hX_law : ∀ m, HasLaw (X m) (multivariateGaussian 0 covX) μ := fun m ↦
    (hasLaw_err_and_X hτ hσ hR (hH_meas m) (hN_meas m) (hH_law m) (hN_law m) (hHN_ind m)).2.2
  have hae_aff := ae_affineIndependent_all_card hd hcovX_pd hX_meas hX_law
    (hHN_iid.comp (fun _ p ↦ τ • p.1 + p.2)
      fun _ ↦ (measurable_fst.const_smul τ).add measurable_snd)
  have hproj : ∀ i : Fin d, Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) := fun i ↦
    (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.measurable
  rw [ae_all_iff]; intro k
  let A := lmmseMatrix τ σnSq R
  let e_k : Ω_s → EuclideanSpace ℝ (Fin d) := fun ω ↦ H k ω - A.toEuclideanLin (X k ω)
  have hlaw_k := hasLaw_err_and_X hτ hσ hR (hH_meas k) (hN_meas k) (hH_law k) (hN_law k) (hHN_ind k)
  have hek_meas : Measurable e_k :=
    (hH_meas k).sub ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.measurable.comp (hX_meas k))
  let S₁ : Finset (Fin N) := {k}; let S₂ : Finset (Fin N) := Finset.univ.erase k
  let C_k : Ω_s → (S₂ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    fun ω m ↦ (X m.1 ω, H m.1 ω)
  have hCk_meas : Measurable C_k := Measurable.of_eval fun m ↦ (hX_meas m.1).prodMk (hH_meas m.1)
  have hind_tri : IndepFun (fun ω ↦ (e_k ω, X k ω)) C_k μ := by
    have hp : Measurable fun f : S₁ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f ⟨k, Finset.mem_singleton_self k⟩ := measurable_pi_apply _
    have hxk := ((measurable_fst.comp hp).const_smul τ).add (measurable_snd.comp hp)
    exact (hHN_iid.indepFun_finset S₁ S₂
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase k _))
      (fun m ↦ (hH_meas m).prodMk (hN_meas m))).comp
      (((measurable_fst.comp hp).sub
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.measurable.comp hxk)).prodMk hxk)
      (Measurable.of_eval fun m ↦ (((measurable_fst.comp (measurable_pi_apply m)).const_smul
        τ).add (measurable_snd.comp (measurable_pi_apply m))).prodMk
        (measurable_fst.comp (measurable_pi_apply m)))
  have hind_pair := indepFun_fst_pair_snd hek_meas (hX_meas k) hCk_meas hlaw_k.1 hind_tri
  let Z_X : (Fin N → EuclideanSpace ℝ (Fin d)) →
      Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := fun x m ↦ (x m, 0)
  let x_of : EuclideanSpace ℝ (Fin d) × (S₂ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      Fin N → EuclideanSpace ℝ (Fin d) := fun q m ↦
    if hm : m = k then q.1 else (q.2 ⟨m, Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩⟩).1
  have hxof_meas : Measurable x_of := Measurable.of_eval fun m ↦ by
    by_cases hm : m = k <;> simp only [x_of, hm, ↓reduceDIte]
    · exact measurable_fst
    · exact measurable_fst.comp ((measurable_pi_apply _).comp measurable_snd)
  have hmean_meas :
      Measurable (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ sampleMeanX (Z_X x)) := by
    simp_rw [sampleMeanX_def]
    exact (Finset.measurable_sum (Finset.univ : Finset (Fin N)) fun m _ ↦
      (measurable_pi_apply m :
        Measurable fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ x m)).const_smul (N : ℝ)⁻¹
  have hcov_meas : Measurable (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ olsCovX (Z_X x)) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ by
      rw [show (fun x ↦ olsCovX (Z_X x) i j) = fun x ↦
        ∑ m : Fin N, (x m i - sampleMeanX (Z_X x) i) * (x m j - sampleMeanX (Z_X x) j) from
        funext fun x ↦ by rw [olsCovX_def]; simp [Z_X, Matrix.sum_apply, Matrix.vecMulVec_apply]]
      exact Finset.measurable_sum Finset.univ fun m _ ↦
        (((hproj i).comp (measurable_pi_apply m)).sub ((hproj i).comp hmean_meas)).mul
          (((hproj j).comp (measurable_pi_apply m)).sub ((hproj j).comp hmean_meas))
  have hv_meas : Measurable (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦
      (olsCovX (Z_X x))⁻¹.toEuclideanLin (x k - sampleMeanX (Z_X x))) := by
    rw [show (fun x ↦ (olsCovX (Z_X x))⁻¹.toEuclideanLin (x k - sampleMeanX (Z_X x))) =
      fun x ↦ WithLp.toLp 2 fun i : Fin d ↦
        ∑ j : Fin d, (olsCovX (Z_X x))⁻¹ i j * (x k j - sampleMeanX (Z_X x) j) from
      funext fun _ ↦ PiLp.ext fun _ ↦ by simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
    exact (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ ((measurable_pi_apply j).comp
        ((measurable_pi_apply i).comp (measurable_matrix_inv.comp hcov_meas))).mul
          (((hproj j).comp (measurable_pi_apply k)).sub ((hproj j).comp hmean_meas)))
  have hp_meas : ∀ m : Fin N,
      Measurable (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ leverageWeight (Z_X x) k m) :=
    fun m ↦ by
      simp_rw [leverageWeight_def]
      exact measurable_const.add
        ((continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).measurable.comp
          (hv_meas.prodMk ((measurable_pi_apply m).sub hmean_meas)))
  let g_fn : EuclideanSpace ℝ (Fin d) ×
      (S₂ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) := fun q ↦
    (1 - leverageWeight (Z_X (x_of q)) k k)⁻¹ •
      ((∑ m : S₂, leverageWeight (Z_X (x_of q)) k m.1 • (q.2 m).2) -
        (1 - leverageWeight (Z_X (x_of q)) k k) • A.toEuclideanLin q.1)
  have hg_meas : Measurable g_fn := by
    have hp_k := (measurable_const (a := (1 : ℝ))).sub ((hp_meas k).comp hxof_meas)
    exact (measurable_inv.comp hp_k).smul ((Finset.measurable_sum Finset.univ fun m _ ↦
      ((hp_meas m.1).comp hxof_meas).smul
        (measurable_snd.comp ((measurable_pi_apply m).comp measurable_snd))).sub
      (hp_k.smul ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.measurable.comp measurable_fst)))
  let G : Ω_s → EuclideanSpace ℝ (Fin d) := fun ω ↦ g_fn (X k ω, C_k ω)
  have hG_meas : Measurable G := hg_meas.comp ((hX_meas k).prodMk hCk_meas)
  have hnull_eq : μ {ω | e_k ω = G ω} = 0 := by
    let Δ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := {p | p.1 = p.2}
    have hΔ_meas : MeasurableSet Δ := measurableSet_eq_fun measurable_fst measurable_snd
    rw [show {ω | e_k ω = G ω} = (fun ω ↦ (e_k ω, G ω)) ⁻¹' Δ from rfl,
      ← Measure.map_apply (hek_meas.prodMk hG_meas) hΔ_meas,
      (indepFun_iff_map_prod_eq_prod_map_map hek_meas.aemeasurable hG_meas.aemeasurable).mp
        (hind_pair.comp measurable_id hg_meas), Measure.prod_apply_symm hΔ_meas]
    simp_rw [show ∀ w : EuclideanSpace ℝ (Fin d), (μ.map e_k) ((fun u ↦ (u, w)) ⁻¹' Δ) = 0 from
      fun w ↦ by rw [hlaw_k.2.1.map_eq]; exact multivariateGaussian_singleton_eq_zero hd hcovU_pd w]
    simp
  have hae_neG : ∀ᵐ ω ∂μ, e_k ω ≠ G ω :=
    ae_iff.mpr (by simpa only [ne_eq, not_not] using hnull_eq)
  filter_upwards [hae_aff, hae_neG] with ω hω_aff hω_neG heq
  obtain ⟨S, -, hS_card⟩ := Finset.exists_subset_card_eq (show d + 1 ≤
    (Finset.univ : Finset (Fin N)).card by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have h1pk := one_sub_leverageWeight_ne_zero hd hN (Z ω)
    (olsCovX_posDef_of_affineIndependent (Z ω) hS_card (hω_aff S hS_card)) hω_aff k
  have hp_eq : ∀ m, leverageWeight (Z_X (x_of (X k ω, C_k ω))) k m = leverageWeight (Z ω) k m :=
    fun m ↦ leverageWeight_eq_of_fst_eq (fun r ↦ by
      by_cases hm : r = k
      · subst hm; simp [Z_X, x_of, Z]
      · simp [Z_X, x_of, C_k, Z, hm]) k m
  have h0 : H k ω = leverageWeight (Z ω) k k • H k ω +
      ∑ m : S₂, leverageWeight (Z ω) k m.1 • H m.1 ω := by
    conv_lhs => rw [heq]; change olsEstimator (Z ω) (Z ω k).1
    rw [olsEstimator_at_sample_eq_sum_leverageWeight (by omega) (Z ω) k,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    congr 1; exact (Finset.sum_coe_sort S₂ (fun m ↦ leverageWeight (Z ω) k m • H m ω)).symm
  have hscaled : (1 - leverageWeight (Z ω) k k) • (e_k ω + A.toEuclideanLin (X k ω)) =
      ∑ m : S₂, leverageWeight (Z ω) k m.1 • H m.1 ω := by
    rw [show e_k ω + A.toEuclideanLin (X k ω) = H k ω by simp [e_k], sub_smul, one_smul]
    exact sub_eq_iff_eq_add'.mpr h0
  rw [smul_add] at hscaled
  have h1 := congrArg (fun v ↦ (1 - leverageWeight (Z ω) k k)⁻¹ • v) (eq_sub_of_add_eq hscaled)
  rw [smul_smul, inv_mul_cancel₀ h1pk, one_smul] at h1
  exact hω_neG (by simpa only [G, g_fn, hp_eq, C_k] using h1)

/-- **Probability-1 Case-2 Refutation of Theorem 1** (`\ref{theorem1-1}`, `\eqref{theo2-1}`,
`inference.tex:276-292`): under all standing hypotheses, a.s. `(olsCovX (Z ω)).PosDef`, no
minimizer of `twoLayerTemplate d` matches any affine map (or `olsEstimator`) on the sample,
nor on `paramBall (twoLayerTemplate d) B` for large `B`. -/
theorem theorem1_1_explicit_form_disproof {d N : ℕ} (hd : 1 ≤ d) (hN : d + 2 ≤ N)
    {τ σnSq : ℝ} (hτ : τ ^ 2 = 1) (hσ : 0 < σnSq)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosDef)
    {Ω_s : Type*} [MeasurableSpace Ω_s] {μ : Measure Ω_s} [IsProbabilityMeasure μ]
    {H N_noise : Fin N → Ω_s → EuclideanSpace ℝ (Fin d)}
    (hH_meas : ∀ m : Fin N, Measurable (H m)) (hN_meas : ∀ m : Fin N, Measurable (N_noise m))
    (hH_law : ∀ m : Fin N, HasLaw (H m) (multivariateGaussian 0 R) μ)
    (hN_law : ∀ m : Fin N,
      HasLaw (N_noise m) (multivariateGaussian 0 (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))) μ)
    (hHN_ind : ∀ m : Fin N, IndepFun (H m) (N_noise m) μ)
    (hHN_iid : iIndepFun (fun m ω ↦ (H m ω, N_noise m ω)) μ) :
    let X : Fin N → Ω_s → EuclideanSpace ℝ (Fin d) := fun m ω ↦ τ • H m ω + N_noise m ω
    let Z : Ω_s → Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      fun ω m ↦ (X m ω, H m ω)
    ∀ᵐ ω ∂μ, (olsCovX (Z ω)).PosDef ∧
      (¬ ∃ (θ : Fin (twoLayerTemplate d).chain.paramCount → ℝ)
          (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)),
          (∀ m : Fin N, dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ (X m ω) =
            W.toEuclideanLin (X m ω) + b) ∧
          IsMinOn (fun θ' ↦ empiricalLoss (Z ω)
            (dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ')) Set.univ θ) ∧
      (¬ ∃ θ : Fin (twoLayerTemplate d).chain.paramCount → ℝ,
          (∀ x : EuclideanSpace ℝ (Fin d),
            dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ x = olsEstimator (Z ω) x) ∧
          IsMinOn (fun θ' ↦ empiricalLoss (Z ω)
            (dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ')) Set.univ θ) ∧
      (∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B ≥ B₀, ¬ ∃ θ ∈ paramBall (twoLayerTemplate d) B,
          (∀ m : Fin N, dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ (X m ω) =
            olsEstimator (Z ω) (X m ω)) ∧
          IsMinOn (fun θ' ↦ empiricalLoss (Z ω)
            (dnnFun (twoLayerTemplate d) (d := d) rfl rfl θ'))
            (paramBall (twoLayerTemplate d) B) θ) := by
  dsimp only
  let X : Fin N → Ω_s → EuclideanSpace ℝ (Fin d) := fun m ω ↦ τ • H m ω + N_noise m ω
  let Z : Ω_s → Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun ω m ↦ (X m ω, H m ω)
  let covX : Matrix (Fin d) (Fin d) ℝ := R + σnSq • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hcovX_pd : covX.PosDef := posDef_cov_add_noise hR.posSemidef hσ
  have hX_meas : ∀ m, Measurable (X m) := fun m ↦ ((hH_meas m).const_smul τ).add (hN_meas m)
  have hX_law : ∀ m, HasLaw (X m) (multivariateGaussian 0 covX) μ := fun m ↦
    (hasLaw_err_and_X hτ hσ hR (hH_meas m) (hN_meas m) (hH_law m) (hN_law m) (hHN_ind m)).2.2
  have hX_ind : iIndepFun X μ := hHN_iid.comp (fun _ p ↦ τ • p.1 + p.2)
    fun _ ↦ (measurable_fst.const_smul τ).add measurable_snd
  have hNpos : 0 < N := by omega
  filter_upwards [ae_distinct_coord0 hd hcovX_pd hX_meas hX_law hX_ind,
    ae_affineIndependent_all_card hd hcovX_pd hX_meas hX_law hX_ind,
    ae_ne_olsEstimator_at_sample hd hN hτ hσ hR hH_meas hN_meas hH_law hN_law hHN_ind hHN_iid]
    with ω hω_dist hω_aff hω_ne
  obtain ⟨S, -, hS_card⟩ := Finset.exists_subset_card_eq (show d + 1 ≤
    (Finset.univ : Finset (Fin N)).card by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hC_pd := olsCovX_posDef_of_affineIndependent (Z ω) hS_card (hω_aff S hS_card)
  obtain ⟨m₀, -, hm₀_le⟩ := Finset.exists_min_image Finset.univ (fun m ↦ X m ω ⟨0, hd⟩)
    ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
  have hm₀ : ∀ m ≠ m₀, (Z ω m₀).1 ⟨0, hd⟩ < (Z ω m).1 ⟨0, hd⟩ := fun m hm ↦
    lt_of_le_of_ne (hm₀_le m (Finset.mem_univ m)) (hω_dist m₀ m hm.symm)
  obtain ⟨hnot_aff, hnot_ols, hball⟩ :=
    not_isMinOn_affine_of_olsCovX_posDef_of_ne hd hNpos (Z ω) hC_pd m₀ hm₀ (hω_ne m₀)
  exact ⟨hC_pd, hnot_aff, hnot_ols, hball⟩

/-- Joint non-vacuity witness for `theorem1_1_explicit_form_disproof` (`d = 1, N = 3`). -/
theorem linearDisproof_hypotheses_nonvacuity :
    ∃ (Ω_s : Type) (_ : MeasurableSpace Ω_s) (μ : Measure Ω_s) (_ : IsProbabilityMeasure μ)
      (H N_noise : Fin 3 → Ω_s → EuclideanSpace ℝ (Fin 1)),
      (1 ≤ 1) ∧ (1 + 2 ≤ 3) ∧ ((1 : ℝ) ^ 2 = 1) ∧ (0 < (1 : ℝ)) ∧
      (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      (∀ m : Fin 3, Measurable (H m)) ∧ (∀ m : Fin 3, Measurable (N_noise m)) ∧
      (∀ m : Fin 3, HasLaw (H m) (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) μ) ∧
      (∀ m : Fin 3, HasLaw (N_noise m)
        (multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) μ) ∧
      (∀ m : Fin 3, IndepFun (H m) (N_noise m) μ) ∧
      iIndepFun (fun m ω ↦ (H m ω, N_noise m ω)) μ := by
  let ν : Measure (EuclideanSpace ℝ (Fin 1)) :=
    multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let π := ν.prod ν; let Ω_s := Fin 3 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  let μ : Measure Ω_s := Measure.pi fun _ : Fin 3 ↦ π
  let H : Fin 3 → Ω_s → EuclideanSpace ℝ (Fin 1) := fun m ω ↦ (ω m).1
  let N_noise : Fin 3 → Ω_s → EuclideanSpace ℝ (Fin 1) := fun m ω ↦ (ω m).2
  have hH_meas : ∀ m, Measurable (H m) := fun m ↦ measurable_fst.comp (measurable_pi_apply m)
  have hN_meas : ∀ m, Measurable (N_noise m) := fun m ↦ measurable_snd.comp (measurable_pi_apply m)
  have hpair : ∀ m : Fin 3, HasLaw (fun ω : Ω_s ↦ ω m) π μ := fun m ↦
    ⟨(measurable_pi_apply m).aemeasurable, (MeasureTheory.measurePreserving_eval _ m).map_eq⟩
  have hH_law : ∀ m, HasLaw (H m) ν μ := fun m ↦ ⟨(hH_meas m).aemeasurable, by
    rw [show H m = Prod.fst ∘ (fun ω : Ω_s ↦ ω m) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply m), (hpair m).map_eq,
      Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hN_law : ∀ m, HasLaw (N_noise m) ν μ := fun m ↦ ⟨(hN_meas m).aemeasurable, by
    rw [show N_noise m = Prod.snd ∘ (fun ω : Ω_s ↦ ω m) from rfl,
      ← Measure.map_map measurable_snd (measurable_pi_apply m), (hpair m).map_eq,
      Measure.map_snd_prod, measure_univ, one_smul]⟩
  refine ⟨Ω_s, inferInstance, μ, inferInstance, H, N_noise, le_rfl, le_rfl, one_pow 2,
    zero_lt_one, Matrix.PosDef.one, hH_meas, hN_meas, hH_law,
    fun m ↦ by simpa only [one_smul] using hN_law m,
    fun m ↦ (indepFun_iff_hasLaw_prodMk_prod (hH_law m) (hN_law m)).mpr (hpair m),
    by simpa only [H, N_noise, id_eq, Prod.mk.eta] using
      ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 3 ↦ π) (X := fun _ ↦ id)
        fun _ ↦ aemeasurable_id⟩

end ProbabilisticDisproof

end Papers.arxiv_1911_01918
