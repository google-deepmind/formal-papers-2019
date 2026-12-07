module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changqing Xu, Kaijie Xu, "Random Tensors and their Normal Distributions", arXiv:1908.01131 (v3),
https://arxiv.org/abs/1908.01131. Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1908_01131.GaussianMatrices
public import Papers.arxiv_1908_01131.MatrixDerivatives
public import Papers.arxiv_1908_01131.TensorMoments

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

/-!
# Gaussian Matrix Moments and Characteristic-Function Derivatives

Formalizes the second half of Section 3 of Changqing Xu and Kaijie Xu, *Random Tensors and their
Normal Distributions* (`arXiv:1908.01131v3`), covering Gaussian vector and matrix moments, 8-order
and $(p+q)$/cross tensor products, complex matrix calculus, all-order characteristic-function
derivatives, and centered Wick / Isserlis moments under standard Lean axioms.

## Main declarations

* `multivariateGaussian_vecMoment_one`, `multivariateGaussian_vecMoment_two`,
  `stdGaussian_vecMoment_two`: Gaussian vector moments $m_1 = \mu$ and $m_2 = \mu\mu^\top + \Sigma$.
* `matParenMoment`, `matBoxMoment`, `matSecondMomentTensor`,
  `IsSNDMatrix.matSecondMomentTensor_eq`, `IsMatrixGaussian.matSecondMomentTensor_eq`:
  $2k$-order matrix moments $m_k[X], M_k[X]$ and SND / Gaussian matrix first and second moments.
* `ModePair8`, `matFourFactorProd`, `matFourFactorInterleaved`, `genTensorProd`,
  `genCrossTensorProd`: 8-order 4-factor outer products and $(p+q)$- / $2p$-order tensor products.
* `gaussAuxMat`, `matComplexDeriv`, `tensor4ComplexDeriv`, `matKDiffScalar`:
  grouped-index complex derivatives of $A(T) = \mathrm{i}\mu - \Sigma_1 T \Sigma_2$ and $A^{(2)}$.
* `IsMatrixGaussian.matParenMoment_eq_matCharFun_kDiff_zero`,
  `matScalarDeriv_trace_mul_mul_transpose`, `IsMatrixGaussian.matKDiffScalar_one_eq`,
  `IsMatrixGaussian.matKDiffScalar_two_eq`, `IsMatrixGaussian.matKDiffScalar_three_eq`,
  `IsMatrixGaussian.matKDiffScalar_succ_succ`: moment bridge and derivatives of $\phi_X(T)$.
* `IsMatrixGaussian.matParenMoment_two_zero_mean`, `IsMatrixGaussian.matParenMoment_odd_zero_mean`,
  `IsMatrixGaussian.matParenMoment_four_zero_mean`: centered Gaussian matrix Wick moments.

## Source correspondence

* `main.tex`, Section 3 (lines 717–865):
  - Vector & matrix moments, Lemma 3.8, Eqs. (3.11)–(3.14) (lines 717–756) ->
    `multivariateGaussian_vecMoment_two`, `IsSNDMatrix.matSecondMomentTensor_eq`,
    `IsMatrixGaussian.matSecondMomentTensor_eq`
  - 8-order and general tensor products (lines 757–770) -> `ModePair8`, `matFourFactorProd`,
    `matFourFactorInterleaved`, `genTensorProd`, `genCrossTensorProd`
  - Lemma 3.9, Theorem 3.10, Corollary 3.11, Eqs. (3.15)–(3.17) (lines 772–865) ->
    `matComplexDeriv_gaussAuxMat`, `IsMatrixGaussian.matKDiffScalar_two_eq`,
    `IsMatrixGaussian.matKDiffScalar_three_eq`, `IsMatrixGaussian.matKDiffScalar_succ_succ`,
    `IsMatrixGaussian.matParenMoment_four_zero_mean`

## Formalization Notes

* Eq. (3.14) (`main.tex` lines 751–752): $\mathbb{E}[X_{i_1 j_1} X_{i_2 j_2}] =
  \mu_{i_1 j_1}\mu_{i_2 j_2} + \Sigma_1(i_1, i_2)\Sigma_2(j_1, j_2)$
  (`IsMatrixGaussian.matSecondMomentTensor_eq`,
  `matSecondMomentTensor_ne_covariance_counterexample`).
* Theorem 3.10(2)–(4) (`main.tex` lines 805–808): see
  `matKDiffScalar_two_misfactored_counterexample`, `matKDiffScalar_three_prod36_counterexample`,
  `matKDiffScalar_twoSum_counterexample_k1`, and `matKDiffScalar_twoSum_counterexample_k3`.
* Corollary 3.11(3) (`main.tex` line 841): see `matBoxMoment_four_printedSum_counterexample` and
  `IsMatrixGaussian.matBoxMoment_four_zero_mean_eq_matFourFactorProd`.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Matrix WithLp Complex
open scoped BigOperators InnerProductSpace Kronecker Matrix Matrix.Norms.Elementwise
namespace Papers.arxiv_1908_01131

/-! ### Part 1: First and second raw moments of multivariate Gaussian vectors -/

section GaussianVectorMoments

private theorem integral_eval_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (i : ι) :
    ∫ x, x i ∂multivariateGaussian μ Sigma = μ i := by
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (IsGaussian.integrable_id (μ := multivariateGaussian μ Sigma))
  simpa [EuclideanSpace.coe_proj, Function.comp_def, integral_id_multivariateGaussian] using hproj

private theorem integral_mul_eval_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef) (i j : ι) :
    ∫ x, x i * x j ∂multivariateGaussian μ Sigma = μ i * μ j + Sigma i j := by
  let ν := multivariateGaussian μ Sigma
  have hi : MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 ν :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' IsGaussian.memLp_two_id
  have hj : MemLp (fun x : EuclideanSpace ℝ ι ↦ x j) 2 ν :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' IsGaussian.memLp_two_id
  have hcov := covariance_eq_sub hi hj
  rw [covariance_eval_multivariateGaussian (μ := μ) hSigma i j,
    integral_eval_multivariateGaussian μ Sigma i,
    integral_eval_multivariateGaussian μ Sigma j] at hcov
  change Sigma i j = (∫ x, x i * x j ∂ν) - μ i * μ j at hcov; linarith

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
  {X : Ω → EuclideanSpace ℝ (Fin n)} {μ : EuclideanSpace ℝ (Fin n)}
  {Sigma : Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω}

/-- First raw moment $m_1[\mathbf{x}] = \mu$ of $\mathbf{x} \sim \mathcal{N}_n(\mu, \Sigma)$. -/
theorem multivariateGaussian_vecMoment_one
    (hX : HasLaw X (multivariateGaussian μ Sigma) P) (i : Fin n) :
    vecMoment 1 X P ![i] = μ i := by
  rw [vecMoment_one_apply, Matrix.cons_val_zero]
  have hmap : ∫ x, x i ∂(P.map X) = ∫ ω, X ω i ∂P := integral_map hX.aemeasurable (by fun_prop)
  rw [← hmap, hX.map_eq, integral_eval_multivariateGaussian]

/-- Second raw moment $m_2[\mathbf{x}]_{ij} = \mu_i \mu_j + \Sigma_{ij}$ of
$\mathbf{x} \sim \mathcal{N}_n(\mu, \Sigma)$ with positive semidefinite $\Sigma$. -/
theorem multivariateGaussian_vecMoment_two
    (hX : HasLaw X (multivariateGaussian μ Sigma) P) (hSigma : Sigma.PosSemidef) (i j : Fin n) :
    vecMoment 2 X P ![i, j] = μ i * μ j + Sigma i j := by
  rw [vecMoment_two_apply]
  have hmap : ∫ x, x i * x j ∂(P.map X) = ∫ ω, X ω i * X ω j ∂P :=
    integral_map hX.aemeasurable (by fun_prop)
  rw [← hmap, hX.map_eq, integral_mul_eval_multivariateGaussian μ hSigma i j]

/-- For $\mathbf{y} \sim \mathcal{N}_n(0, I_n)$, $m_2[\mathbf{y}]_{ij} = (I_n)_{ij}$. -/
theorem stdGaussian_vecMoment_two (hY : IsStdNormalVec X P) (i j : Fin n) :
    vecMoment 2 X P ![i, j] = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  rw [isStdNormalVec_iff, ← multivariateGaussian_zero_one] at hY
  simpa using multivariateGaussian_vecMoment_two hY Matrix.PosSemidef.one i j

end GaussianVectorMoments

/-! ### Part 2: Matrix $k$-moments, SND matrix moments, and Gaussian matrix mean and covariance -/

section MatrixMomentDefs
variable {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]

/-- Grouped $2k$-order matrix $k$-moment $m_k[X] = \mathbb{E}[X^{(k)}]$. -/
noncomputable def matParenMoment (k : ℕ) (X : Ω → Matrix ι₁ ι₂ ℝ) (P : Measure Ω) :
    (Fin k → ι₁) → (Fin k → ι₂) → ℝ := fun I J ↦ ∫ ω, matParenPow k (X ω) I J ∂P
theorem matParenMoment_def (k : ℕ) (X : Ω → Matrix ι₁ ι₂ ℝ) (P : Measure Ω) :
    matParenMoment k X P = fun I J ↦ ∫ ω, matParenPow k (X ω) I J ∂P := rfl
@[simp, grind =] theorem matParenMoment_apply (k : ℕ) (X : Ω → Matrix ι₁ ι₂ ℝ) (P : Measure Ω)
    (I : Fin k → ι₁) (J : Fin k → ι₂) :
    matParenMoment k X P I J = ∫ ω, matParenPow k (X ω) I J ∂P := rfl

/-- Interleaved $2k$-order matrix $k$-moment $M_k[X] = \mathbb{E}[X^{[k]}]$. -/
noncomputable def matBoxMoment (k : ℕ) (X : Ω → Matrix ι₁ ι₂ ℝ) (P : Measure Ω) :
    (Fin k → ι₁ × ι₂) → ℝ := fun IJ ↦ ∫ ω, matBoxPow k (X ω) IJ ∂P
theorem matBoxMoment_def (k : ℕ) (X : Ω → Matrix ι₁ ι₂ ℝ) (P : Measure Ω) :
    matBoxMoment k X P = fun IJ ↦ ∫ ω, matBoxPow k (X ω) IJ ∂P := rfl
@[simp, grind =] theorem matBoxMoment_apply (k : ℕ) (X : Ω → Matrix ι₁ ι₂ ℝ) (P : Measure Ω)
    (IJ : Fin k → ι₁ × ι₂) : matBoxMoment k X P IJ = ∫ ω, matBoxPow k (X ω) IJ ∂P := rfl

/-- Second-moment 4-order tensor $\mathbb{E}[X \times X]$ with entries $\mathbb{E}[X_{i_1 j_1}
X_{i_2 j_2}]$. -/
noncomputable def matSecondMomentTensor (X : Ω → Matrix ι₁ ι₂ ℝ) (P : Measure Ω) :
    Tensor4 ι₁ ι₂ ι₁ ι₂ ℝ := fun i₁ j₁ i₂ j₂ ↦ ∫ ω, X ω i₁ j₁ * X ω i₂ j₂ ∂P
theorem matSecondMomentTensor_def (X : Ω → Matrix ι₁ ι₂ ℝ) (P : Measure Ω) :
    matSecondMomentTensor X P = fun i₁ j₁ i₂ j₂ ↦ ∫ ω, X ω i₁ j₁ * X ω i₂ j₂ ∂P := rfl
@[simp, grind =] theorem matSecondMomentTensor_apply (X : Ω → Matrix ι₁ ι₂ ℝ) (P : Measure Ω)
    (i₁ : ι₁) (j₁ : ι₂) (i₂ : ι₁) (j₂ : ι₂) :
    matSecondMomentTensor X P i₁ j₁ i₂ j₂ = ∫ ω, X ω i₁ j₁ * X ω i₂ j₂ ∂P := rfl

/-- Entrywise equivalence between `matParenMoment` and `matBoxMoment`. -/
theorem matParenMoment_eq_matBoxMoment (k : ℕ) (X : Ω → Matrix ι₁ ι₂ ℝ) (P : Measure Ω)
    (I : Fin k → ι₁) (J : Fin k → ι₂) :
    matParenMoment k X P I J = matBoxMoment k X P (fun r ↦ (I r, J r)) := by
  simp_rw [matParenMoment_apply, matBoxMoment_apply, matParenPow_apply, matBoxPow_apply]
/-- Inverse reindexing from `matBoxMoment` to `matParenMoment`. -/
theorem matBoxMoment_eq_matParenMoment (k : ℕ) (X : Ω → Matrix ι₁ ι₂ ℝ) (P : Measure Ω)
    (IJ : Fin k → ι₁ × ι₂) :
    matBoxMoment k X P IJ = matParenMoment k X P (fun r ↦ (IJ r).1) (fun r ↦ (IJ r).2) := by
  simp_rw [matBoxMoment_apply, matParenMoment_apply, matBoxPow_apply, matParenPow_apply]
/-- Consistency of `matBoxMoment 2` with `matSecondMomentTensor`. -/
theorem matBoxMoment_two_eq_matSecondMomentTensor (X : Ω → Matrix ι₁ ι₂ ℝ) (P : Measure Ω)
    (i₁ : ι₁) (j₁ : ι₂) (i₂ : ι₁) (j₂ : ι₂) :
    matBoxMoment 2 X P ![(i₁, j₁), (i₂, j₂)] = matSecondMomentTensor X P i₁ j₁ i₂ j₂ := by
  simp_rw [matBoxMoment_apply, matBoxPow_two, matTensorSq_apply, matSecondMomentTensor_apply]
/-- Consistency of `matParenMoment 2` with `matSecondMomentTensor`. -/
theorem matParenMoment_two_eq_matSecondMomentTensor (X : Ω → Matrix ι₁ ι₂ ℝ) (P : Measure Ω)
    (i₁ i₂ : ι₁) (j₁ j₂ : ι₂) :
    matParenMoment 2 X P ![i₁, i₂] ![j₁, j₂] = matSecondMomentTensor X P i₁ j₁ i₂ j₂ := by
  simp_rw [matParenMoment_apply, matParenPow_two, matCrossSq_apply, matSecondMomentTensor_apply]
end MatrixMomentDefs

section GaussianMatrixMeanAndCov
variable {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [DecidableEq ι₁]
  [Fintype ι₂] [DecidableEq ι₂] {X : Ω → Matrix ι₁ ι₂ ℝ} {μ : Matrix ι₁ ι₂ ℝ}
  {Sigma₁ : Matrix ι₁ ι₁ ℝ} {Sigma₂ : Matrix ι₂ ι₂ ℝ} {P : Measure Ω}

/-- Every entry of $X \sim \mathcal{N}(\mu, \Sigma_1, \Sigma_2)$ has expectation $\mu_{ij}$. -/
theorem IsMatrixGaussian.integral_entry_eq (h : IsMatrixGaussian X μ Sigma₁ Sigma₂ P)
    (i : ι₁) (j : ι₂) : ∫ ω, X ω i j ∂P = μ i j := by
  have hmap : ∫ v : EuclideanSpace ℝ (ι₂ × ι₁), v (j, i) ∂(P.map (fun ω ↦ matVec (X ω))) =
      ∫ ω, X ω i j ∂P := by
    simpa [matVec_apply] using integral_map h.hasLaw_matVec.aemeasurable
      (f := fun v : EuclideanSpace ℝ (ι₂ × ι₁) ↦ v (j, i)) (by fun_prop)
  rw [← hmap, h.hasLaw_matVec.map_eq, integral_eval_multivariateGaussian, matVec_apply]
/-- First moment $m_1[X] = \mu$ of $X \sim \mathcal{N}(\mu, \Sigma_1, \Sigma_2)$. -/
theorem IsMatrixGaussian.matParenMoment_one (h : IsMatrixGaussian X μ Sigma₁ Sigma₂ P)
    (i : ι₁) (j : ι₂) : matParenMoment 1 X P ![i] ![j] = μ i j := by
  simpa [matParenMoment_apply, matParenPow_apply] using h.integral_entry_eq i j
/-- Entrywise covariance $\mathrm{Cov}(X_{i_1 j_1}, X_{i_2 j_2}) =
\Sigma_1(i_1, i_2)\Sigma_2(j_1, j_2)$ of $X \sim \mathcal{N}(\mu, \Sigma_1, \Sigma_2)$. -/
theorem IsMatrixGaussian.covariance_entry_eq (h : IsMatrixGaussian X μ Sigma₁ Sigma₂ P)
    (i₁ i₂ : ι₁) (j₁ j₂ : ι₂) :
    covariance (fun ω ↦ X ω i₁ j₁) (fun ω ↦ X ω i₂ j₂) P = Sigma₁ i₁ i₂ * Sigma₂ j₁ j₂ := by
  have hcov : covariance (fun v : EuclideanSpace ℝ (ι₂ × ι₁) ↦ v (j₁, i₁))
      (fun v : EuclideanSpace ℝ (ι₂ × ι₁) ↦ v (j₂, i₂)) (P.map (fun ω ↦ matVec (X ω))) =
      covariance (fun ω ↦ X ω i₁ j₁) (fun ω ↦ X ω i₂ j₂) P := by
    simpa [matVec_apply] using covariance_map_fun
      (X := fun v : EuclideanSpace ℝ (ι₂ × ι₁) ↦ v (j₁, i₁))
      (Y := fun v : EuclideanSpace ℝ (ι₂ × ι₁) ↦ v (j₂, i₂))
      (by fun_prop) (by fun_prop) h.hasLaw_matVec.aemeasurable
  rw [← hcov, h.hasLaw_matVec.map_eq,
    covariance_eval_multivariateGaussian (posSemidef_kronecker h.posSemidef_left h.posSemidef_right)
      (j₁, i₁) (j₂, i₂)]
  simp [Matrix.kroneckerMap_apply, mul_comm]
/-- Second-moment tensor $\mathbb{E}[X_{i_1 j_1} X_{i_2 j_2}] = \mu_{i_1 j_1}\mu_{i_2 j_2} +
\Sigma_1(i_1, i_2)\Sigma_2(j_1, j_2)$ of $X \sim \mathcal{N}(\mu, \Sigma_1, \Sigma_2)$. -/
theorem IsMatrixGaussian.matSecondMomentTensor_eq (h : IsMatrixGaussian X μ Sigma₁ Sigma₂ P)
    (i₁ : ι₁) (j₁ : ι₂) (i₂ : ι₁) (j₂ : ι₂) :
    matSecondMomentTensor X P i₁ j₁ i₂ j₂ =
      μ i₁ j₁ * μ i₂ j₂ + Sigma₁ i₁ i₂ * Sigma₂ j₁ j₂ := by
  rw [matSecondMomentTensor_apply]
  have hmap : ∫ v : EuclideanSpace ℝ (ι₂ × ι₁),
      v (j₁, i₁) * v (j₂, i₂) ∂(P.map (fun ω ↦ matVec (X ω))) =
      ∫ ω, X ω i₁ j₁ * X ω i₂ j₂ ∂P := by
    simpa [matVec_apply] using integral_map h.hasLaw_matVec.aemeasurable
      (f := fun v : EuclideanSpace ℝ (ι₂ × ι₁) ↦ v (j₁, i₁) * v (j₂, i₂)) (by fun_prop)
  rw [← hmap, h.hasLaw_matVec.map_eq,
    integral_mul_eval_multivariateGaussian (matVec μ)
      (posSemidef_kronecker h.posSemidef_left h.posSemidef_right) (j₁, i₁) (j₂, i₂)]
  simp [Matrix.kroneckerMap_apply, mul_comm]
/-- For centered $X \sim \mathcal{N}(0, \Sigma_1, \Sigma_2)$, $\mathbb{E}[X_{i_1 j_1} X_{i_2 j_2}]
= \mathrm{Cov}(X_{i_1 j_1}, X_{i_2 j_2})$. -/
theorem IsMatrixGaussian.matSecondMomentTensor_zero_mean_eq_covariance
    (h : IsMatrixGaussian X 0 Sigma₁ Sigma₂ P) (i₁ : ι₁) (j₁ : ι₂) (i₂ : ι₁) (j₂ : ι₂) :
    matSecondMomentTensor X P i₁ j₁ i₂ j₂ =
      covariance (fun ω ↦ X ω i₁ j₁) (fun ω ↦ X ω i₂ j₂) P := by
  rw [h.matSecondMomentTensor_eq, h.covariance_entry_eq]; simp
/-- Counterexample to $\mathbb{E}[X_{i_1 j_1} X_{i_2 j_2}] = \mathrm{Cov}(X_{i_1 j_1}, X_{i_2 j_2})$
when $\mu \ne 0$: for $2 \times 2$ nonsingular $A_i = I_2$, $\Sigma_i = I_2$, and $\mu = I_2$,
$X = I_2 + Z \sim \mathcal{N}(I_2, I_2, I_2)$ satisfies $\mathbb{E}[X_{00}^2] = 2 \ne 1$. -/
theorem matSecondMomentTensor_ne_covariance_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Matrix (Fin 2) (Fin 2) ℝ),
      let μ : Matrix (Fin 2) (Fin 2) ℝ := 1
      let Sigma₁ : Matrix (Fin 2) (Fin 2) ℝ := 1; let Sigma₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
      μ ≠ 0 ∧ Sigma₁.PosDef ∧ Sigma₂.PosDef ∧ IsMatrixGaussian X μ Sigma₁ Sigma₂ P ∧
        matSecondMomentTensor X P 0 0 0 0 = 2 ∧
        covariance (fun ω ↦ X ω 0 0) (fun ω ↦ X ω 0 0) P = 1 ∧
        matSecondMomentTensor X P 0 0 0 0 ≠ covariance (fun ω ↦ X ω 0 0) (fun ω ↦ X ω 0 0) P := by
  obtain ⟨Ω, mΩ, P, hP, Z, _, hZSND⟩ := exists_isSNDMatrix (Fin 2) (Fin 2)
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X : Ω → Matrix (Fin 2) (Fin 2) ℝ := fun ω ↦ I₂ * Z ω * I₂ᵀ + I₂
  have hX : IsMatrixGaussian X I₂ I₂ I₂ P := by
    simpa [X, I₂] using (isMatrixGaussian_zero_one_one_iff.mpr hZSND).affineTransform I₂ I₂ I₂
  have hm2 : matSecondMomentTensor X P 0 0 0 0 = 2 := by
    rw [hX.matSecondMomentTensor_eq]; simp [I₂]; norm_num
  have hcov : covariance (fun ω ↦ X ω 0 0) (fun ω ↦ X ω 0 0) P = 1 := by
    rw [hX.covariance_entry_eq]; simp [I₂]
  refine ⟨Ω, mΩ, P, hP, X, one_ne_zero, Matrix.PosDef.one, Matrix.PosDef.one, hX, hm2, hcov, ?_⟩
  rw [hm2, hcov]; norm_num
/-- Second-moment tensor identity $\mathbb{E}[Y \times Y] = I_m \times_c I_n$ for an SND matrix. -/
theorem IsSNDMatrix.matSecondMomentTensor_eq (h : IsSNDMatrix X P) :
    matSecondMomentTensor X P = matCrossProd (1 : Matrix ι₁ ι₁ ℝ) (1 : Matrix ι₂ ι₂ ℝ) := by
  ext i₁ j₁ i₂ j₂
  simpa [matCrossProd_apply] using
    (isMatrixGaussian_zero_one_one_iff.mpr h).matSecondMomentTensor_eq i₁ j₁ i₂ j₂
/-- Grouped second-moment identity $m_2[Y]_{i_1 i_2 j_1 j_2} = (I_m \times I_n)_{i_1 i_2 j_1 j_2}$
for an SND random matrix. -/
theorem IsSNDMatrix.matParenMoment_two (h : IsSNDMatrix X P) (i₁ i₂ : ι₁) (j₁ j₂ : ι₂) :
    matParenMoment 2 X P ![i₁, i₂] ![j₁, j₂] =
      matTensorProd (1 : Matrix ι₁ ι₁ ℝ) (1 : Matrix ι₂ ι₂ ℝ) i₁ i₂ j₁ j₂ := by
  rw [matParenMoment_two_eq_matSecondMomentTensor, h.matSecondMomentTensor_eq,
    matCrossProd_apply, matTensorProd_apply]
end GaussianMatrixMeanAndCov

section SNDFirstMoment
variable {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂]
  {Y : Ω → Matrix ι₁ ι₂ ℝ} {P : Measure Ω}
/-- Every entry of an SND random matrix has zero expectation. -/
theorem IsSNDMatrix.integral_entry_eq_zero (h : IsSNDMatrix Y P) (i : ι₁) (j : ι₂) :
    ∫ ω, Y ω i j ∂P = 0 := by
  classical simpa using (isMatrixGaussian_zero_one_one_iff.mpr h).integral_entry_eq i j
/-- First moment $m_1[Y] = 0$ of an SND random matrix. -/
theorem IsSNDMatrix.matParenMoment_one (h : IsSNDMatrix Y P) (i : ι₁) (j : ι₂) :
    matParenMoment 1 Y P ![i] ![j] = 0 := by
  classical simpa using (isMatrixGaussian_zero_one_one_iff.mpr h).matParenMoment_one i j
end SNDFirstMoment

/-! ### Part 3: 8-order 4-factor matrix outer products and $(p+q)$ / cross $2p$ tensor products -/
section EightOrderAndGeneralTensorProducts
/-- An ordered pair of mode indices `(s, t)` in `Fin 8` with `s < t`. -/
@[ext] structure ModePair8 where
  /-- First (smaller) mode index in `Fin 8`. -/
  s : Fin 8
  /-- Second (larger) mode index in `Fin 8`. -/
  t : Fin 8
  /-- Strict ordering `s < t`. -/
  hst : s < t
  deriving DecidableEq
/-- The 2-element `Finset (Fin 8)` associated with `θ : ModePair8`. -/
def ModePair8.toFinset (θ : ModePair8) : Finset (Fin 8) := {θ.s, θ.t}
/-- Every `ModePair8.toFinset` has cardinality 2. -/
theorem ModePair8.card_toFinset (θ : ModePair8) : θ.toFinset.card = 2 := Finset.card_pair θ.hst.ne
/-- Pairwise disjointness of three ordered mode pairs in `Fin 8`. -/
def ModePair8.DisjointTriple (θ₂ θ₃ θ₄ : ModePair8) : Prop :=
  Disjoint θ₂.toFinset θ₃.toFinset ∧ Disjoint θ₂.toFinset θ₄.toFinset ∧
    Disjoint θ₃.toFinset θ₄.toFinset
/-- Decidability of `ModePair8.DisjointTriple`. -/
instance ModePair8.instDecidableDisjointTriple (θ₂ θ₃ θ₄ : ModePair8) :
    Decidable (ModePair8.DisjointTriple θ₂ θ₃ θ₄) := by
  unfold ModePair8.DisjointTriple; infer_instance
/-- The complement of three pairwise-disjoint 2-element pairs in `Fin 8` has cardinality 2. -/
theorem ModePair8.card_compl_triple {θ₂ θ₃ θ₄ : ModePair8}
    (hdisj : ModePair8.DisjointTriple θ₂ θ₃ θ₄) :
    ((θ₂.toFinset ∪ θ₃.toFinset ∪ θ₄.toFinset)ᶜ : Finset (Fin 8)).card = 2 := by
  have h23 : (θ₂.toFinset ∪ θ₃.toFinset).card = 4 := by
    rw [Finset.card_union_of_disjoint hdisj.1, θ₂.card_toFinset, θ₃.card_toFinset]
  have h234 : (θ₂.toFinset ∪ θ₃.toFinset ∪ θ₄.toFinset).card = 6 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj.2.1, hdisj.2.2⟩),
      h23, θ₄.card_toFinset]
  rw [Finset.card_compl, Fintype.card_fin, h234]
/-- Complementary ordered mode pair `{s₁ < t₁} = ({s₂, t₂} ∪ {s₃, t₃} ∪ {s₄, t₄})ᶜ` in `Fin 8`. -/
def ModePair8.complTriple (θ₂ θ₃ θ₄ : ModePair8)
    (hdisj : ModePair8.DisjointTriple θ₂ θ₃ θ₄) : ModePair8 :=
  let S₁ : Finset (Fin 8) := (θ₂.toFinset ∪ θ₃.toFinset ∪ θ₄.toFinset)ᶜ
  have hcard : S₁.card = 2 := ModePair8.card_compl_triple hdisj
  have hne : S₁.Nonempty := Finset.card_pos.mp (by omega)
  { s := S₁.min' hne, t := S₁.max' hne
    hst := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card_iff_nontrivial.mp (by omega : 1 < S₁.card)
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact lt_of_le_of_lt (S₁.min'_le x hx) (lt_of_lt_of_le hlt (S₁.le_max' y hy))
      · exact absurd rfl hxy
      · exact lt_of_le_of_lt (S₁.min'_le y hy) (lt_of_lt_of_le hgt (S₁.le_max' x hx)) }
@[simp, grind =] theorem ModePair8.toFinset_complTriple (θ₂ θ₃ θ₄ : ModePair8)
    (hdisj : ModePair8.DisjointTriple θ₂ θ₃ θ₄) :
    (ModePair8.complTriple θ₂ θ₃ θ₄ hdisj).toFinset =
      (θ₂.toFinset ∪ θ₃.toFinset ∪ θ₄.toFinset)ᶜ := by
  let S₁ : Finset (Fin 8) := (θ₂.toFinset ∪ θ₃.toFinset ∪ θ₄.toFinset)ᶜ
  have hcard : S₁.card = 2 := ModePair8.card_compl_triple hdisj
  have hne : S₁.Nonempty := Finset.card_pos.mp (by omega)
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
    (by rw [hcard, (ModePair8.complTriple θ₂ θ₃ θ₄ hdisj).card_toFinset])
  simp only [ModePair8.toFinset, ModePair8.complTriple, Finset.mem_insert,
    Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> [exact S₁.min'_mem hne; exact S₁.max'_mem hne]
variable {p q : ℕ} {ι ι₁ ι₂ R : Type*} [Mul R]

/-- 8-order 4-factor outer product $A \times_{(s_2,t_2)} B \times_{(s_3,t_3)} C \times_{(s_4,t_4)}
D$ along pairwise-disjoint `ModePair8`s `θ₂, θ₃, θ₄`, placing `A` in `{s₁ < t₁}`. -/
def matFourFactorProd (θ₂ θ₃ θ₄ : ModePair8) (hdisj : ModePair8.DisjointTriple θ₂ θ₃ θ₄)
    (A B C D : Matrix ι ι R) : (Fin 8 → ι) → R :=
  let θ₁ := ModePair8.complTriple θ₂ θ₃ θ₄ hdisj
  fun I ↦ A (I θ₁.s) (I θ₁.t) * B (I θ₂.s) (I θ₂.t) * C (I θ₃.s) (I θ₃.t) * D (I θ₄.s) (I θ₄.t)
theorem matFourFactorProd_def (θ₂ θ₃ θ₄ : ModePair8)
    (hdisj : ModePair8.DisjointTriple θ₂ θ₃ θ₄) (A B C D : Matrix ι ι R) :
    matFourFactorProd θ₂ θ₃ θ₄ hdisj A B C D =
      let θ₁ := ModePair8.complTriple θ₂ θ₃ θ₄ hdisj
      fun I ↦ A (I θ₁.s) (I θ₁.t) * B (I θ₂.s) (I θ₂.t) *
        C (I θ₃.s) (I θ₃.t) * D (I θ₄.s) (I θ₄.t) := rfl
@[simp, grind =] theorem matFourFactorProd_apply (θ₂ θ₃ θ₄ : ModePair8)
    (hdisj : ModePair8.DisjointTriple θ₂ θ₃ θ₄) (A B C D : Matrix ι ι R) (I : Fin 8 → ι) :
    matFourFactorProd θ₂ θ₃ θ₄ hdisj A B C D I =
      A (I (ModePair8.complTriple θ₂ θ₃ θ₄ hdisj).s)
        (I (ModePair8.complTriple θ₂ θ₃ θ₄ hdisj).t) *
        B (I θ₂.s) (I θ₂.t) * C (I θ₃.s) (I θ₃.t) * D (I θ₄.s) (I θ₄.t) := rfl

/-- Rectangular interleaved 4-factor outer product on `Fin 4 → ι₁ × ι₂` pairing slots along `θ₁` and
`θ₂`. -/
def matFourFactorInterleaved (θ₁ θ₂ : ModePair4)
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₂ R) (C : Matrix ι₁ ι₁ R) (D : Matrix ι₂ ι₂ R) :
    (Fin 4 → ι₁ × ι₂) → R :=
  fun IJ ↦ A (IJ θ₁.s).1 (IJ θ₁.t).1 * B (IJ θ₁.s).2 (IJ θ₁.t).2 *
    C (IJ θ₂.s).1 (IJ θ₂.t).1 * D (IJ θ₂.s).2 (IJ θ₂.t).2
theorem matFourFactorInterleaved_def (θ₁ θ₂ : ModePair4)
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₂ R) (C : Matrix ι₁ ι₁ R) (D : Matrix ι₂ ι₂ R) :
    matFourFactorInterleaved θ₁ θ₂ A B C D = fun IJ ↦
      A (IJ θ₁.s).1 (IJ θ₁.t).1 * B (IJ θ₁.s).2 (IJ θ₁.t).2 *
        C (IJ θ₂.s).1 (IJ θ₂.t).1 * D (IJ θ₂.s).2 (IJ θ₂.t).2 := rfl
@[simp, grind =] theorem matFourFactorInterleaved_apply (θ₁ θ₂ : ModePair4)
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₂ R) (C : Matrix ι₁ ι₁ R) (D : Matrix ι₂ ι₂ R)
    (IJ : Fin 4 → ι₁ × ι₂) : matFourFactorInterleaved θ₁ θ₂ A B C D IJ =
      A (IJ θ₁.s).1 (IJ θ₁.t).1 * B (IJ θ₁.s).2 (IJ θ₁.t).2 *
        C (IJ θ₂.s).1 (IJ θ₂.t).1 * D (IJ θ₂.s).2 (IJ θ₂.t).2 := rfl

/-- General $(p + q)$-order tensor product $(\mathcal{A} \times \mathcal{B})_{i_1 \dots i_p j_1
\dots j_q} = \mathcal{A}_{i_1 \dots i_p} \mathcal{B}_{j_1 \dots j_q}$. -/
def genTensorProd (𝒜 : (Fin p → ι) → R) (ℬ : (Fin q → ι) → R) : (Fin (p + q) → ι) → R :=
  fun I ↦ 𝒜 (fun r ↦ I (Fin.castAdd q r)) * ℬ (fun s ↦ I (Fin.natAdd p s))
theorem genTensorProd_def (𝒜 : (Fin p → ι) → R) (ℬ : (Fin q → ι) → R) :
    genTensorProd 𝒜 ℬ = fun I ↦ 𝒜 (fun r ↦ I (Fin.castAdd q r)) * ℬ (fun s ↦ I (Fin.natAdd p s)) :=
  rfl
@[simp, grind =] theorem genTensorProd_apply (𝒜 : (Fin p → ι) → R) (ℬ : (Fin q → ι) → R)
    (I : Fin (p + q) → ι) :
    genTensorProd 𝒜 ℬ I = 𝒜 (fun r ↦ I (Fin.castAdd q r)) * ℬ (fun s ↦ I (Fin.natAdd p s)) := rfl

/-- General $2p$-order cross tensor product $(\mathcal{A} \times_c \mathcal{B})_{i_1 j_1 \dots i_p
j_p} = \mathcal{A}_{i_1 \dots i_p} \mathcal{B}_{j_1 \dots j_p}$. -/
def genCrossTensorProd (𝒜 ℬ : (Fin p → ι) → R) : (Fin (2 * p) → ι) → R :=
  fun I ↦ 𝒜 (fun r ↦ I ⟨2 * r.1, by omega⟩) * ℬ (fun r ↦ I ⟨2 * r.1 + 1, by omega⟩)
theorem genCrossTensorProd_def (𝒜 ℬ : (Fin p → ι) → R) : genCrossTensorProd 𝒜 ℬ =
    fun I ↦ 𝒜 (fun r ↦ I ⟨2 * r.1, by omega⟩) * ℬ (fun r ↦ I ⟨2 * r.1 + 1, by omega⟩) := rfl
@[simp, grind =] theorem genCrossTensorProd_apply (𝒜 ℬ : (Fin p → ι) → R) (I : Fin (2 * p) → ι) :
    genCrossTensorProd 𝒜 ℬ I =
      𝒜 (fun r ↦ I ⟨2 * r.1, by omega⟩) * ℬ (fun r ↦ I ⟨2 * r.1 + 1, by omega⟩) := rfl

/-- View a square matrix $A \in R^{\ι \times \ι}$ as an order-2 multiway array `(Fin 2 → ι) → R`. -/
def matAsTensor2 {ι R : Type*} (A : Matrix ι ι R) : (Fin 2 → ι) → R := fun I ↦ A (I 0) (I 1)
/-- At $p = q = 2$, `genTensorProd` specializes to the `(3, 4)` matrix product `matTensorProd`. -/
theorem genTensorProd_matAsTensor2 (A B : Matrix ι ι R) (i₁ i₂ i₃ i₄ : ι) :
    genTensorProd (matAsTensor2 A) (matAsTensor2 B) ![i₁, i₂, i₃, i₄] =
      matTensorProd A B i₁ i₂ i₃ i₄ := by simp [matAsTensor2, matTensorProd_apply]
/-- At $p = 2$, `genCrossTensorProd` specializes to the `(2, 4)` cross product `matCrossProd`. -/
theorem genCrossTensorProd_matAsTensor2 (A B : Matrix ι ι R) (i₁ j₁ i₂ j₂ : ι) :
    genCrossTensorProd (matAsTensor2 A) (matAsTensor2 B) ![i₁, j₁, i₂, j₂] =
      matCrossProd A B i₁ j₁ i₂ j₂ := by simp [matAsTensor2, matCrossProd_apply]
end EightOrderAndGeneralTensorProducts

/-! ### Part 4: Grouped-index complex derivatives, characteristic-function derivatives, and
moment–characteristic-function bridge -/
/-- A 6-order tensor with mode index types `α₁, α₂, α₃, β₁, β₂, β₃` and entries in `R`. -/
abbrev Tensor6 (α₁ α₂ α₃ β₁ β₂ β₃ R : Type*) : Type _ := α₁ → α₂ → α₃ → β₁ → β₂ → β₃ → R

section SixOrderProds
variable {ι₁ ι₂ R : Type*} [Mul R]
/-- 6-order outer product $\mathcal{B} \times_{(3,6)} A$ placing $A$ in modes $(3, 6)$. -/
def tensor4Prod36 (ℬ : Tensor4 ι₁ ι₁ ι₂ ι₂ R) (A : Matrix ι₁ ι₂ R) : Tensor6 ι₁ ι₁ ι₁ ι₂ ι₂ ι₂ R :=
  fun i₁ i₂ i₃ j₁ j₂ j₃ ↦ ℬ i₁ i₂ j₁ j₂ * A i₃ j₃
theorem tensor4Prod36_def (ℬ : Tensor4 ι₁ ι₁ ι₂ ι₂ R) (A : Matrix ι₁ ι₂ R) :
    tensor4Prod36 ℬ A = fun i₁ i₂ i₃ j₁ j₂ j₃ ↦ ℬ i₁ i₂ j₁ j₂ * A i₃ j₃ := rfl
@[simp, grind =] theorem tensor4Prod36_apply (ℬ : Tensor4 ι₁ ι₁ ι₂ ι₂ R) (A : Matrix ι₁ ι₂ R)
    (i₁ i₂ i₃ : ι₁) (j₁ j₂ j₃ : ι₂) :
    tensor4Prod36 ℬ A i₁ i₂ i₃ j₁ j₂ j₃ = ℬ i₁ i₂ j₁ j₂ * A i₃ j₃ := rfl
/-- 6-order outer product $\mathcal{B} \times_{(2,5)} A$ placing $A$ in modes $(2, 5)$. -/
def tensor4Prod25 (ℬ : Tensor4 ι₁ ι₁ ι₂ ι₂ R) (A : Matrix ι₁ ι₂ R) : Tensor6 ι₁ ι₁ ι₁ ι₂ ι₂ ι₂ R :=
  fun i₁ i₂ i₃ j₁ j₂ j₃ ↦ ℬ i₁ i₃ j₁ j₃ * A i₂ j₂
theorem tensor4Prod25_def (ℬ : Tensor4 ι₁ ι₁ ι₂ ι₂ R) (A : Matrix ι₁ ι₂ R) :
    tensor4Prod25 ℬ A = fun i₁ i₂ i₃ j₁ j₂ j₃ ↦ ℬ i₁ i₃ j₁ j₃ * A i₂ j₂ := rfl
@[simp, grind =] theorem tensor4Prod25_apply (ℬ : Tensor4 ι₁ ι₁ ι₂ ι₂ R) (A : Matrix ι₁ ι₂ R)
    (i₁ i₂ i₃ : ι₁) (j₁ j₂ j₃ : ι₂) :
    tensor4Prod25 ℬ A i₁ i₂ i₃ j₁ j₂ j₃ = ℬ i₁ i₃ j₁ j₃ * A i₂ j₂ := rfl
/-- 6-order outer product $\mathcal{B} \times_{(1,4)} A$ placing $A$ in modes $(1, 4)$. -/
def tensor4Prod14 (ℬ : Tensor4 ι₁ ι₁ ι₂ ι₂ R) (A : Matrix ι₁ ι₂ R) : Tensor6 ι₁ ι₁ ι₁ ι₂ ι₂ ι₂ R :=
  fun i₁ i₂ i₃ j₁ j₂ j₃ ↦ ℬ i₂ i₃ j₂ j₃ * A i₁ j₁
theorem tensor4Prod14_def (ℬ : Tensor4 ι₁ ι₁ ι₂ ι₂ R) (A : Matrix ι₁ ι₂ R) :
    tensor4Prod14 ℬ A = fun i₁ i₂ i₃ j₁ j₂ j₃ ↦ ℬ i₂ i₃ j₂ j₃ * A i₁ j₁ := rfl
@[simp, grind =] theorem tensor4Prod14_apply (ℬ : Tensor4 ι₁ ι₁ ι₂ ι₂ R) (A : Matrix ι₁ ι₂ R)
    (i₁ i₂ i₃ : ι₁) (j₁ j₂ j₃ : ι₂) :
    tensor4Prod14 ℬ A i₁ i₂ i₃ j₁ j₂ j₃ = ℬ i₂ i₃ j₂ j₃ * A i₁ j₁ := rfl
end SixOrderProds

section GaussAuxMatDefs
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
/-- Auxiliary complex affine matrix $A(T) = \mathrm{i}\mu - \Sigma_1 T \Sigma_2$. -/
noncomputable def gaussAuxMat (μ : Matrix ι₁ ι₂ ℝ) (Sigma₁ : Matrix ι₁ ι₁ ℝ)
    (Sigma₂ : Matrix ι₂ ι₂ ℝ) (T : Matrix ι₁ ι₂ ℝ) : Matrix ι₁ ι₂ ℂ :=
  Complex.I • μ.map Complex.ofReal - (Sigma₁ * T * Sigma₂).map Complex.ofReal
theorem gaussAuxMat_def (μ : Matrix ι₁ ι₂ ℝ) (Sigma₁ : Matrix ι₁ ι₁ ℝ) (Sigma₂ : Matrix ι₂ ι₂ ℝ)
    (T : Matrix ι₁ ι₂ ℝ) : gaussAuxMat μ Sigma₁ Sigma₂ T =
      Complex.I • μ.map Complex.ofReal - (Sigma₁ * T * Sigma₂).map Complex.ofReal := rfl
@[simp, grind =] theorem gaussAuxMat_apply (μ : Matrix ι₁ ι₂ ℝ) (Sigma₁ : Matrix ι₁ ι₁ ℝ)
    (Sigma₂ : Matrix ι₂ ι₂ ℝ) (T : Matrix ι₁ ι₂ ℝ) (i : ι₁) (j : ι₂) :
    gaussAuxMat μ Sigma₁ Sigma₂ T i j =
      Complex.I * ↑(μ i j) - ↑((Sigma₁ * T * Sigma₂) i j) := by simp [gaussAuxMat_def]
@[simp] theorem gaussAuxMat_zero_zero (Sigma₁ : Matrix ι₁ ι₁ ℝ) (Sigma₂ : Matrix ι₂ ι₂ ℝ) :
    gaussAuxMat (0 : Matrix ι₁ ι₂ ℝ) Sigma₁ Sigma₂ 0 = 0 := by ext i j; simp [gaussAuxMat_apply]
end GaussAuxMatDefs

section ComplexDerivDefs
variable {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
/-- Grouped-index 4-order complex derivative $B_{i_1 i_2 j_1 j_2} = \frac{\partial F_{i_2 j_2}}
{\partial T_{i_1 j_1}}$. -/
noncomputable def matComplexDeriv (F : Matrix ι₁ ι₂ ℝ → Matrix ι₁ ι₂ ℂ) (T : Matrix ι₁ ι₂ ℝ) :
    Tensor4 ι₁ ι₁ ι₂ ι₂ ℂ :=
  fun i₁ i₂ j₁ j₂ ↦ fderiv ℝ (fun S ↦ F S i₂ j₂) T (Matrix.single i₁ j₁ (1 : ℝ))
theorem matComplexDeriv_def (F : Matrix ι₁ ι₂ ℝ → Matrix ι₁ ι₂ ℂ) (T : Matrix ι₁ ι₂ ℝ) :
    matComplexDeriv F T =
      fun i₁ i₂ j₁ j₂ ↦ fderiv ℝ (fun S ↦ F S i₂ j₂) T (Matrix.single i₁ j₁ (1 : ℝ)) := rfl
@[simp, grind =] theorem matComplexDeriv_apply (F : Matrix ι₁ ι₂ ℝ → Matrix ι₁ ι₂ ℂ)
    (T : Matrix ι₁ ι₂ ℝ) (i₁ i₂ : ι₁) (j₁ j₂ : ι₂) : matComplexDeriv F T i₁ i₂ j₁ j₂ =
      fderiv ℝ (fun S ↦ F S i₂ j₂) T (Matrix.single i₁ j₁ (1 : ℝ)) := rfl
/-- Grouped-index 6-order complex derivative
$C_{i_1 i_2 i_3 j_1 j_2 j_3} = \frac{\partial G_{i_2 i_3 j_2 j_3}}{\partial T_{i_1 j_1}}$. -/
noncomputable def tensor4ComplexDeriv (G : Matrix ι₁ ι₂ ℝ → Tensor4 ι₁ ι₁ ι₂ ι₂ ℂ)
    (T : Matrix ι₁ ι₂ ℝ) : Tensor6 ι₁ ι₁ ι₁ ι₂ ι₂ ι₂ ℂ :=
  fun i₁ i₂ i₃ j₁ j₂ j₃ ↦ fderiv ℝ (fun S ↦ G S i₂ i₃ j₂ j₃) T (Matrix.single i₁ j₁ (1 : ℝ))
theorem tensor4ComplexDeriv_def (G : Matrix ι₁ ι₂ ℝ → Tensor4 ι₁ ι₁ ι₂ ι₂ ℂ) (T : Matrix ι₁ ι₂ ℝ) :
    tensor4ComplexDeriv G T = fun i₁ i₂ i₃ j₁ j₂ j₃ ↦
      fderiv ℝ (fun S ↦ G S i₂ i₃ j₂ j₃) T (Matrix.single i₁ j₁ (1 : ℝ)) := rfl
@[simp, grind =] theorem tensor4ComplexDeriv_apply (G : Matrix ι₁ ι₂ ℝ → Tensor4 ι₁ ι₁ ι₂ ι₂ ℂ)
    (T : Matrix ι₁ ι₂ ℝ) (i₁ i₂ i₃ : ι₁) (j₁ j₂ j₃ : ι₂) :
    tensor4ComplexDeriv G T i₁ i₂ i₃ j₁ j₂ j₃ =
      fderiv ℝ (fun S ↦ G S i₂ i₃ j₂ j₃) T (Matrix.single i₁ j₁ (1 : ℝ)) := rfl
end ComplexDerivDefs

section MatKDiffScalarDefs
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
/-- All-order grouped scalar derivative
$(\partial^k f / \partial T_{I_1 J_1} \cdots \partial T_{I_k J_k})(T)$ of a complex-valued matrix
function $f : \mathrm{Matrix}\,\iota_1\,\iota_2\,\mathbb{R} \to \mathbb{C}$. -/
noncomputable def matKDiffScalar (k : ℕ) (f : Matrix ι₁ ι₂ ℝ → ℂ) (T : Matrix ι₁ ι₂ ℝ) :
    (Fin k → ι₁) → (Fin k → ι₂) → ℂ :=
  fun I J ↦ iteratedFDeriv ℝ k f T (fun r ↦ Matrix.single (I r) (J r) (1 : ℝ))
theorem matKDiffScalar_def (k : ℕ) (f : Matrix ι₁ ι₂ ℝ → ℂ) (T : Matrix ι₁ ι₂ ℝ) :
    matKDiffScalar k f T =
      fun I J ↦ iteratedFDeriv ℝ k f T (fun r ↦ Matrix.single (I r) (J r) (1 : ℝ)) := rfl
@[simp, grind =] theorem matKDiffScalar_apply (k : ℕ) (f : Matrix ι₁ ι₂ ℝ → ℂ) (T : Matrix ι₁ ι₂ ℝ)
    (I : Fin k → ι₁) (J : Fin k → ι₂) : matKDiffScalar k f T I J =
      iteratedFDeriv ℝ k f T (fun r ↦ Matrix.single (I r) (J r) (1 : ℝ)) := rfl
@[simp] theorem matKDiffScalar_zero_apply (f : Matrix ι₁ ι₂ ℝ → ℂ) (T : Matrix ι₁ ι₂ ℝ)
    (I : Fin 0 → ι₁) (J : Fin 0 → ι₂) :
    matKDiffScalar 0 f T I J = f T := by simp [matKDiffScalar_apply]
theorem matKDiffScalar_one_apply (f : Matrix ι₁ ι₂ ℝ → ℂ) (T : Matrix ι₁ ι₂ ℝ) (i : ι₁) (j : ι₂) :
    matKDiffScalar 1 f T ![i] ![j] = fderiv ℝ f T (Matrix.single i j (1 : ℝ)) := by
  simp [matKDiffScalar_apply]; rfl
end MatKDiffScalarDefs

section SmoothHelpers
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

private noncomputable def entryCLM (i : ι₁) (j : ι₂) : Matrix ι₁ ι₂ ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun S ↦ S i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun S ↦ by change ‖S i j‖ ≤ 1 * ‖S‖; rw [one_mul]; exact Matrix.norm_apply_le_norm S)
@[simp] private theorem entryCLM_apply (i : ι₁) (j : ι₂) (S : Matrix ι₁ ι₂ ℝ) :
    entryCLM i j S = S i j := rfl

private noncomputable def mulEntryCLM (Sigma₁ : Matrix ι₁ ι₁ ℝ) (Sigma₂ : Matrix ι₂ ι₂ ℝ)
    (i : ι₁) (j : ι₂) : Matrix ι₁ ι₂ ℝ →L[ℝ] ℝ :=
  ∑ k : ι₁, ∑ l : ι₂, (Sigma₁ i k * Sigma₂ l j) • entryCLM k l
@[simp] private theorem mulEntryCLM_apply (Sigma₁ : Matrix ι₁ ι₁ ℝ) (Sigma₂ : Matrix ι₂ ι₂ ℝ)
    (i : ι₁) (j : ι₂) (S : Matrix ι₁ ι₂ ℝ) :
    mulEntryCLM Sigma₁ Sigma₂ i j S = (Sigma₁ * S * Sigma₂) i j := by
  simp only [mulEntryCLM, sum_apply, smul_apply, entryCLM_apply, smul_eq_mul, Matrix.mul_apply,
    Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private noncomputable def traceLeftCLM (μ : Matrix ι₁ ι₂ ℝ) : Matrix ι₁ ι₂ ℝ →L[ℝ] ℝ :=
  ∑ j : ι₂, ∑ i : ι₁, μ i j • entryCLM i j
@[simp] private theorem traceLeftCLM_apply (μ S : Matrix ι₁ ι₂ ℝ) :
    traceLeftCLM μ S = (Sᵀ * μ).trace := by
  simp only [traceLeftCLM, sum_apply, smul_apply, entryCLM_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private theorem contDiff_gaussAuxMat_entry {n : WithTop ℕ∞}
    (μ : Matrix ι₁ ι₂ ℝ) (Sigma₁ : Matrix ι₁ ι₁ ℝ) (Sigma₂ : Matrix ι₂ ι₂ ℝ) (i : ι₁) (j : ι₂) :
    ContDiff ℝ n (fun S : Matrix ι₁ ι₂ ℝ ↦ gaussAuxMat μ Sigma₁ Sigma₂ S i j) := by
  have hexp : (fun S : Matrix ι₁ ι₂ ℝ ↦ gaussAuxMat μ Sigma₁ Sigma₂ S i j) =
      fun S ↦ Complex.I * ↑(μ i j) - Complex.ofRealCLM (mulEntryCLM Sigma₁ Sigma₂ i j S) := by
    ext S; simp [gaussAuxMat_apply]
  rw [hexp]
  exact contDiff_const.sub
    (Complex.ofRealCLM.contDiff.comp (mulEntryCLM Sigma₁ Sigma₂ i j).contDiff)

private theorem contDiff_trace_mul_mul_transpose {n : WithTop ℕ∞}
    (Sigma₁ : Matrix ι₁ ι₁ ℝ) (Sigma₂ : Matrix ι₂ ι₂ ℝ) :
    ContDiff ℝ n (fun S : Matrix ι₁ ι₂ ℝ ↦ (Sigma₁ * S * Sigma₂ * Sᵀ).trace) := by
  have hexp : (fun S : Matrix ι₁ ι₂ ℝ ↦ (Sigma₁ * S * Sigma₂ * Sᵀ).trace) =
      fun S ↦ ∑ i : ι₁, ∑ j : ι₂, mulEntryCLM Sigma₁ Sigma₂ i j S * entryCLM i j S := by
    ext S; simp [Matrix.trace, Matrix.mul_apply]
  rw [hexp]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (mulEntryCLM Sigma₁ Sigma₂ i j).contDiff.mul (entryCLM i j).contDiff
end SmoothHelpers

section ComplexMatrixCalculus
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

private theorem mul_single_mul_apply {R : Type*} [Semiring R]
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₂ R) (i₁ i₂ : ι₁) (j₁ j₂ : ι₂) :
    (A * Matrix.single i₁ j₁ (1 : R) * B) i₂ j₂ = A i₂ i₁ * B j₁ j₂ := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_eq_single j₁]
  · rw [Finset.sum_eq_single i₁]
    · simp [Matrix.single]
    · intro k _ hki₁; simp [Matrix.single, Matrix.of_apply, hki₁.symm]
    · intro hi₁; exact absurd (Finset.mem_univ i₁) hi₁
  · intro l _ hlj₁; exact Finset.sum_eq_zero fun k _ ↦ by
      simp [Matrix.single, Matrix.of_apply, hlj₁.symm]
  · intro hj₁; exact absurd (Finset.mem_univ j₁) hj₁

private theorem trace_single_mul {α β R : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Semiring R] (u : α) (v : β) (M : Matrix β α R) :
    (Matrix.single u v (1 : R) * M).trace = M v u := by
  have h : Matrix.single u v (1 : R) * M = (1 : Matrix α α R) * Matrix.single u v (1 : R) * M := by
    rw [Matrix.one_mul]
  rw [h, Matrix.trace]; simp only [Matrix.diag_apply]
  rw [Finset.sum_eq_single u]
  · simp
  · intro i _ hiu; simp [hiu]
  · intro hu; exact absurd (Finset.mem_univ u) hu

/-- General derivative $\frac{dA}{dT} = -\Sigma_1^\top \times \Sigma_2$ of
$A(T) = \mathrm{i}\mu - \Sigma_1 T \Sigma_2$ without symmetry assumptions on $\Sigma_1$. -/
theorem matComplexDeriv_gaussAuxMat_eq_transpose (μ : Matrix ι₁ ι₂ ℝ)
    (Sigma₁ : Matrix ι₁ ι₁ ℝ) (Sigma₂ : Matrix ι₂ ι₂ ℝ) (T : Matrix ι₁ ι₂ ℝ) :
    matComplexDeriv (gaussAuxMat μ Sigma₁ Sigma₂) T =
      -matTensorProd (Sigma₁ᵀ.map Complex.ofReal) (Sigma₂.map Complex.ofReal) := by
  ext i₁ i₂ j₁ j₂
  let L : Matrix ι₁ ι₂ ℝ →L[ℝ] ℂ := -Complex.ofRealCLM.comp (mulEntryCLM Sigma₁ Sigma₂ i₂ j₂)
  have hfd : HasFDerivAt (fun S ↦ gaussAuxMat μ Sigma₁ Sigma₂ S i₂ j₂) L T := by
    have hexp : (fun S : Matrix ι₁ ι₂ ℝ ↦ gaussAuxMat μ Sigma₁ Sigma₂ S i₂ j₂) =
        fun S ↦ Complex.I * ↑(μ i₂ j₂) + L S := by
      ext S; simp [L, gaussAuxMat_apply, sub_eq_add_neg]
    rw [hexp]; exact L.hasFDerivAt.const_add _
  rw [matComplexDeriv_apply, hfd.fderiv]; simp [L, mul_single_mul_apply, matTensorProd_apply]

/-- When $\Sigma_1$ is symmetric, $\frac{dA}{dT} = -\Sigma_1 \times \Sigma_2$. -/
theorem matComplexDeriv_gaussAuxMat (μ : Matrix ι₁ ι₂ ℝ)
    {Sigma₁ : Matrix ι₁ ι₁ ℝ} (hSigma₁ : Sigma₁.IsSymm) (Sigma₂ : Matrix ι₂ ι₂ ℝ)
    (T : Matrix ι₁ ι₂ ℝ) :
    matComplexDeriv (gaussAuxMat μ Sigma₁ Sigma₂) T =
      -matTensorProd (Sigma₁.map Complex.ofReal) (Sigma₂.map Complex.ofReal) := by
  rw [matComplexDeriv_gaussAuxMat_eq_transpose, hSigma₁.eq]

/-- Product-rule identity $\frac{d(A \times_c A)}{dT} = \frac{dA}{dT} \times_{(3,6)} A +
\frac{dA}{dT} \times_{(2,5)} A$. -/
theorem tensor4ComplexDeriv_matCrossProd_gaussAuxMat (μ : Matrix ι₁ ι₂ ℝ)
    (Sigma₁ : Matrix ι₁ ι₁ ℝ) (Sigma₂ : Matrix ι₂ ι₂ ℝ) (T : Matrix ι₁ ι₂ ℝ) :
    tensor4ComplexDeriv
      (fun S ↦ matCrossProd (gaussAuxMat μ Sigma₁ Sigma₂ S) (gaussAuxMat μ Sigma₁ Sigma₂ S)) T =
      tensor4Prod36 (matComplexDeriv (gaussAuxMat μ Sigma₁ Sigma₂) T)
        (gaussAuxMat μ Sigma₁ Sigma₂ T) +
      tensor4Prod25 (matComplexDeriv (gaussAuxMat μ Sigma₁ Sigma₂) T)
        (gaussAuxMat μ Sigma₁ Sigma₂ T) := by
  ext i₁ i₂ i₃ j₁ j₂ j₃
  have hu : DifferentiableAt ℝ (fun S ↦ gaussAuxMat μ Sigma₁ Sigma₂ S i₂ j₂) T :=
    (contDiff_gaussAuxMat_entry (n := 1) μ Sigma₁ Sigma₂ i₂ j₂).differentiable one_ne_zero T
  have hv : DifferentiableAt ℝ (fun S ↦ gaussAuxMat μ Sigma₁ Sigma₂ S i₃ j₃) T :=
    (contDiff_gaussAuxMat_entry (n := 1) μ Sigma₁ Sigma₂ i₃ j₃).differentiable one_ne_zero T
  have hmul := DFunLike.congr_fun (hu.hasFDerivAt.fun_mul hv.hasFDerivAt).fderiv
    (Matrix.single i₁ j₁ (1 : ℝ))
  rw [tensor4ComplexDeriv_apply]; simp_rw [matCrossProd_apply]
  refine hmul.trans ?_
  change _ = tensor4Prod36 (R := ℂ) _ _ i₁ i₂ i₃ j₁ j₂ j₃ +
    tensor4Prod25 (R := ℂ) _ _ i₁ i₂ i₃ j₁ j₂ j₃
  rw [tensor4Prod36_apply, tensor4Prod25_apply, matComplexDeriv_apply, matComplexDeriv_apply]
  change gaussAuxMat μ Sigma₁ Sigma₂ T i₂ j₂ *
      fderiv ℝ (fun S ↦ gaussAuxMat μ Sigma₁ Sigma₂ S i₃ j₃) T (Matrix.single i₁ j₁ (1 : ℝ)) +
    gaussAuxMat μ Sigma₁ Sigma₂ T i₃ j₃ *
      fderiv ℝ (fun S ↦ gaussAuxMat μ Sigma₁ Sigma₂ S i₂ j₂) T (Matrix.single i₁ j₁ (1 : ℝ)) = _
  ring

/-- Recursive partial-derivative identity for $C^{k+1}$ complex-valued matrix maps. -/
theorem matKDiffScalar_succ_cons {k : ℕ} {f : Matrix ι₁ ι₂ ℝ → ℂ}
    (hf : ContDiff ℝ (k + 1 : ℕ) f) (T : Matrix ι₁ ι₂ ℝ)
    (i₀ : ι₁) (I : Fin k → ι₁) (j₀ : ι₂) (J : Fin k → ι₂) :
    matKDiffScalar (k + 1) f T (Fin.cons i₀ I) (Fin.cons j₀ J) =
      fderiv ℝ (fun S ↦ matKDiffScalar k f S I J) T (Matrix.single i₀ j₀ (1 : ℝ)) := by
  have hfk : ContDiff ℝ k f := hf.of_le (by exact_mod_cast Nat.le_succ k)
  let v₀ : Matrix ι₁ ι₂ ℝ := Matrix.single i₀ j₀ (1 : ℝ)
  let v : Fin k → Matrix ι₁ ι₂ ℝ := fun r ↦ Matrix.single (I r) (J r) (1 : ℝ)
  let vc : Fin (k + 1) → Matrix ι₁ ι₂ ℝ := Fin.cons v₀ v
  have hcons : (fun r : Fin (k + 1) ↦ Matrix.single
      ((Fin.cons i₀ I : Fin (k + 1) → ι₁) r) ((Fin.cons j₀ J : Fin (k + 1) → ι₂) r) (1 : ℝ)) =
      vc := by ext r a b; cases r using Fin.cases <;> rfl
  have hof : List.ofFn vc = v₀ :: List.ofFn v := by
    rw [List.ofFn_succ]
    exact congrArg (v₀ :: ·) (congrArg List.ofFn (funext fun r ↦ by simp [vc]))
  rw [matKDiffScalar_apply, hcons, ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hf vc T,
    hof, TauCeti.iteratedFDerivAlong_cons_apply]
  rw [funext fun S ↦ TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hfk v S]; rfl

/-- Symmetry of `matKDiffScalar` under simultaneous permutations $\sigma \in S_k$ of `(I, J)`. -/
theorem matKDiffScalar_comp_perm {k : ℕ} {f : Matrix ι₁ ι₂ ℝ → ℂ}
    (hf : ContDiff ℝ k f) (T : Matrix ι₁ ι₂ ℝ) (σ : Equiv.Perm (Fin k))
    (I : Fin k → ι₁) (J : Fin k → ι₂) :
    matKDiffScalar k f T (I ∘ σ) (J ∘ σ) = matKDiffScalar k f T I J := by
  let v : Fin k → Matrix ι₁ ι₂ ℝ := fun r ↦ Matrix.single (I r) (J r) (1 : ℝ)
  rw [matKDiffScalar_apply, matKDiffScalar_apply]
  change iteratedFDeriv ℝ k f T (v ∘ σ) = iteratedFDeriv ℝ k f T v
  rw [← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hf (v ∘ σ) T,
    ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hf v T]
  exact congrFun ((σ.ofFn_comp_perm v).iteratedFDerivAlong_eq hf (by simp)) T
end ComplexMatrixCalculus

/-! ### Matrix moment–characteristic-function bridge -/

section MomentCharFunBridge
variable {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  {X : Ω → Matrix ι₁ ι₂ ℝ} {μ : Matrix ι₁ ι₂ ℝ}
  {Sigma₁ : Matrix ι₁ ι₁ ℝ} {Sigma₂ : Matrix ι₂ ι₂ ℝ} {P : Measure Ω}

private noncomputable def matVecCLM : Matrix ι₁ ι₂ ℝ →L[ℝ] EuclideanSpace ℝ (ι₂ × ι₁) :=
  ∑ i : ι₁, ∑ j : ι₂, (entryCLM i j).smulRight (matVec (Matrix.single i j (1 : ℝ)))

private theorem matVecCLM_eq (S : Matrix ι₁ ι₂ ℝ) : matVecCLM S = matVec S := by
  ext ⟨j₀, i₀⟩
  change EuclideanSpace.proj (𝕜 := ℝ) (j₀, i₀) (matVecCLM S) = matVec S (j₀, i₀)
  simp only [matVecCLM, sum_apply, ContinuousLinearMap.smulRight_apply, entryCLM_apply, map_sum,
    map_smul, EuclideanSpace.coe_proj, matVec_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp [Matrix.single]
    · intro j _ hjj₀; simp [Matrix.single, Matrix.of_apply, hjj₀]
    · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
  · intro i _ hii₀
    exact Finset.sum_eq_zero fun j _ ↦ by simp [Matrix.single, Matrix.of_apply, hii₀]
  · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀

/-- Integral representation of `matKDiffScalar k (matCharFun X P) T` under finite $k$-th moment. -/
theorem matKDiffScalar_matCharFun {k : ℕ} [IsProbabilityMeasure P]
    (hX : MemLp (fun ω ↦ matVec (X ω)) k P)
    (T : Matrix ι₁ ι₂ ℝ) (I : Fin k → ι₁) (J : Fin k → ι₂) :
    matKDiffScalar k (matCharFun X P) T I J =
      Complex.I ^ k * ∫ ω, (∏ r : Fin k, (X ω (I r) (J r) : ℂ)) *
        Complex.exp (↑((Tᵀ * X ω).trace) * Complex.I) ∂P := by
  let ν := P.map (fun ω ↦ matVec (X ω))
  have hY_meas : AEMeasurable (fun ω ↦ matVec (X ω)) P := hX.aestronglyMeasurable.aemeasurable
  have hid : MemLp id k ν := (memLp_map_measure_iff aestronglyMeasurable_id hY_meas).mpr hX
  have hcf_smooth : ContDiff ℝ k (MeasureTheory.charFun ν) := MeasureTheory.contDiff_charFun hid
  let L : Matrix ι₁ ι₂ ℝ →L[ℝ] EuclideanSpace ℝ (ι₂ × ι₁) := matVecCLM
  let v : Fin k → Matrix ι₁ ι₂ ℝ := fun r ↦ Matrix.single (I r) (J r) (1 : ℝ)
  have hfun : matCharFun X P = MeasureTheory.charFun ν ∘ L := by
    ext S; simp [matCharFun_def, L, matVecCLM_eq]; rfl
  have hcomp : iteratedFDeriv ℝ k (matCharFun X P) T v =
      iteratedFDeriv ℝ k (MeasureTheory.charFun ν) (L T) (L ∘ v) := by
    rw [hfun]
    exact (TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
        (hcf_smooth.comp L.contDiff) v T).symm.trans
      ((TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt (fun _ ↦ L.hasFDerivAt) hcf_smooth
          (List.ofFn v) (by simp) T).trans
        (by rw [List.map_ofFn]
            exact TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hcf_smooth (L ∘ v) (L T)))
  rw [matKDiffScalar_apply, hcomp, MeasureTheory.iteratedFDeriv_charFun hid]; congr 1
  have hmeas_int : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (ι₂ × ι₁) ↦
      ((∏ r : Fin k, ⟪y, (L ∘ v) r⟫_ℝ : ℝ) : ℂ) * Complex.exp (↑⟪y, L T⟫_ℝ * Complex.I)) ν := by
    fun_prop
  rw [integral_map hY_meas hmeas_int]; refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  have hentry : ∀ r : Fin k,
      ⟪matVec (X ω), matVec (Matrix.single (I r) (J r) (1 : ℝ))⟫_ℝ = X ω (I r) (J r) := fun r ↦ by
    rw [real_inner_comm, inner_matVec, Matrix.transpose_single, trace_single_mul]
  have htr : ⟪matVec (X ω), matVec T⟫_ℝ = (Tᵀ * X ω).trace := by rw [real_inner_comm, inner_matVec]
  simp_rw [Function.comp_apply, L, matVecCLM_eq, v, hentry, htr, Complex.ofReal_prod]

/-- Matrix moment–characteristic-function bridge under finite $k$-th moment. -/
theorem matParenMoment_eq_matCharFun_kDiff_zero {k : ℕ} [IsProbabilityMeasure P]
    (hX : MemLp (fun ω ↦ matVec (X ω)) k P) (I : Fin k → ι₁) (J : Fin k → ι₂) :
    ((matParenMoment k X P I J : ℝ) : ℂ) =
      (1 / Complex.I ^ k) * matKDiffScalar k (matCharFun X P) 0 I J := by
  rw [matKDiffScalar_matCharFun hX 0 I J, ← mul_assoc,
    one_div_mul_cancel (pow_ne_zero k Complex.I_ne_zero), one_mul]
  simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_prod]
  rw [integral_complex_ofReal, matParenMoment_apply]; simp_rw [matParenPow_apply]

/-- Every Gaussian matrix $X \sim \mathcal{N}(\mu, \Sigma_1, \Sigma_2)$ has finite moments of all
orders $k \in \mathbb{N}$ via Fernique's theorem. -/
theorem IsMatrixGaussian.memLp_matVec (h : IsMatrixGaussian X μ Sigma₁ Sigma₂ P) (k : ℕ) :
    MemLp (fun ω ↦ matVec (X ω)) k P := by
  have hid : MemLp id k (multivariateGaussian (matVec μ) (Sigma₂ ⊗ₖ Sigma₁)) :=
    IsGaussian.memLp_id _ k (by simp)
  rw [← h.hasLaw_matVec.map_eq] at hid
  exact (memLp_map_measure_iff aestronglyMeasurable_id h.hasLaw_matVec.aemeasurable).mp hid
/-- Integral formula for `matKDiffScalar k (matCharFun X P) T` of a Gaussian matrix. -/
theorem IsMatrixGaussian.matKDiffScalar_matCharFun {k : ℕ}
    (h : IsMatrixGaussian X μ Sigma₁ Sigma₂ P) (T : Matrix ι₁ ι₂ ℝ)
    (I : Fin k → ι₁) (J : Fin k → ι₂) :
    matKDiffScalar k (matCharFun X P) T I J =
      Complex.I ^ k * ∫ ω, (∏ r : Fin k, (X ω (I r) (J r) : ℂ)) *
        Complex.exp (↑((Tᵀ * X ω).trace) * Complex.I) ∂P := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  exact Papers.arxiv_1908_01131.matKDiffScalar_matCharFun (h.memLp_matVec k) T I J
/-- Matrix moment–characteristic-function bridge for $X \sim \mathcal{N}(\mu, \Sigma_1,
\Sigma_2)$: $m_k[X]_{I, J} = \mathrm{i}^{-k} (\partial^k \phi_X / \partial T_{I, J})(0)$. -/
theorem IsMatrixGaussian.matParenMoment_eq_matCharFun_kDiff_zero {k : ℕ}
    (h : IsMatrixGaussian X μ Sigma₁ Sigma₂ P) (I : Fin k → ι₁) (J : Fin k → ι₂) :
    ((matParenMoment k X P I J : ℝ) : ℂ) =
      (1 / Complex.I ^ k) * matKDiffScalar k (matCharFun X P) 0 I J := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  exact Papers.arxiv_1908_01131.matParenMoment_eq_matCharFun_kDiff_zero (h.memLp_matVec k) I J
end MomentCharFunBridge

/-! ### High-order derivatives of the Gaussian matrix characteristic function and counterexamples -/

section CharFunDerivatives
variable {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  {X : Ω → Matrix ι₁ ι₂ ℝ} {μ : Matrix ι₁ ι₂ ℝ}
  {Sigma₁ : Matrix ι₁ ι₁ ℝ} {Sigma₂ : Matrix ι₂ ι₂ ℝ} {P : Measure Ω}

/-- General scalar matrix derivative $\frac{d}{dT}\mathrm{Tr}(\Sigma_1 T \Sigma_2 T^\top) =
\Sigma_1 T \Sigma_2 + \Sigma_1^\top T \Sigma_2^\top$. -/
theorem matScalarDeriv_trace_mul_mul_transpose_general
    (Sigma₁ : Matrix ι₁ ι₁ ℝ) (Sigma₂ : Matrix ι₂ ι₂ ℝ) (T : Matrix ι₁ ι₂ ℝ) :
    matScalarDeriv (fun S ↦ (Sigma₁ * S * Sigma₂ * Sᵀ).trace) T =
      Sigma₁ * T * Sigma₂ + Sigma₁ᵀ * T * Sigma₂ᵀ := by
  ext u v; let E : Matrix ι₁ ι₂ ℝ := Matrix.single u v (1 : ℝ)
  rw [matScalarDeriv_apply_eq_deriv
    ((contDiff_trace_mul_mul_transpose (n := 1) Sigma₁ Sigma₂).differentiable one_ne_zero T) u v]
  let c₀ : ℝ := (Sigma₁ * T * Sigma₂ * Tᵀ).trace
  let c₁ : ℝ := (Sigma₁ * E * Sigma₂ * Tᵀ).trace + (Sigma₁ * T * Sigma₂ * Eᵀ).trace
  let c₂ : ℝ := (Sigma₁ * E * Sigma₂ * Eᵀ).trace
  have hpoly : (fun t : ℝ ↦ (Sigma₁ * (T + t • E) * Sigma₂ * (T + t • E)ᵀ).trace) =
      fun t : ℝ ↦ (c₀ + t * c₁) + (t * t) * c₂ := by
    ext t; simp only [c₀, c₁, c₂, Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul]; ring
  have h1 : HasDerivAt (fun t : ℝ ↦ c₀ + t * c₁) c₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c₁).const_add c₀
  have h2 : HasDerivAt (fun t : ℝ ↦ (t * t) * c₂) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const c₂
  rw [hpoly, (show HasDerivAt (fun t : ℝ ↦ (c₀ + t * c₁) + (t * t) * c₂) c₁ 0 by
    simpa using h1.fun_add h2).deriv]; dsimp only [c₁]
  have hterm1 : (Sigma₁ * E * Sigma₂ * Tᵀ).trace = (Sigma₁ᵀ * T * Sigma₂ᵀ) u v := by
    calc (Sigma₁ * E * Sigma₂ * Tᵀ).trace
      _ = (E * (Sigma₂ * Tᵀ * Sigma₁)).trace := by
          rw [Matrix.mul_assoc (Sigma₁ * E) Sigma₂ Tᵀ, Matrix.mul_assoc Sigma₁ E (Sigma₂ * Tᵀ),
            Matrix.trace_mul_comm Sigma₁ (E * (Sigma₂ * Tᵀ))]; simp [Matrix.mul_assoc]
      _ = (Sigma₂ * Tᵀ * Sigma₁) v u := trace_single_mul u v (Sigma₂ * Tᵀ * Sigma₁)
      _ = (Sigma₁ᵀ * T * Sigma₂ᵀ) u v := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hterm2 : (Sigma₁ * T * Sigma₂ * Eᵀ).trace = (Sigma₁ * T * Sigma₂) u v := by
    rw [Matrix.trace_mul_comm (Sigma₁ * T * Sigma₂) Eᵀ]
    simpa [E, Matrix.transpose_single] using trace_single_mul v u (Sigma₁ * T * Sigma₂)
  rw [hterm1, hterm2, Matrix.add_apply, add_comm]

/-- For symmetric $\Sigma_1$ and $\Sigma_2$,
$\frac{d}{dT}\mathrm{Tr}(\Sigma_1 T \Sigma_2 T^\top) = 2\Sigma_1 T \Sigma_2$. -/
theorem matScalarDeriv_trace_mul_mul_transpose
    (h₁ : Sigma₁.IsSymm) (h₂ : Sigma₂.IsSymm) (T : Matrix ι₁ ι₂ ℝ) :
    matScalarDeriv (fun S ↦ (Sigma₁ * S * Sigma₂ * Sᵀ).trace) T =
      (2 : ℝ) • (Sigma₁ * T * Sigma₂) := by
  rw [matScalarDeriv_trace_mul_mul_transpose_general, h₁.eq, h₂.eq, two_smul]

private theorem matCharFun_eq_exp_clm (h : IsMatrixGaussian X μ Sigma₁ Sigma₂ P) :
    matCharFun X P = fun S : Matrix ι₁ ι₂ ℝ ↦
      Complex.exp (Complex.ofRealCLM (traceLeftCLM μ S) * Complex.I -
        Complex.ofRealCLM ((Sigma₁ * S * Sigma₂ * Sᵀ).trace) * (2 : ℂ)⁻¹) := by
  ext S; rw [h.matCharFun_eq S, traceLeftCLM_apply]
  have htr : (Sᵀ * Sigma₁ * S * Sigma₂).trace = (Sigma₁ * S * Sigma₂ * Sᵀ).trace := by
    rw [Matrix.mul_assoc Sᵀ Sigma₁ S, Matrix.mul_assoc Sᵀ (Sigma₁ * S) Sigma₂,
      Matrix.trace_mul_comm Sᵀ (Sigma₁ * S * Sigma₂)]
  rw [htr, div_eq_mul_inv]; rfl

/-- Smoothness $C^\infty$ of the Gaussian matrix characteristic function `matCharFun X P`. -/
theorem IsMatrixGaussian.contDiff_matCharFun {n : WithTop ℕ∞}
    (h : IsMatrixGaussian X μ Sigma₁ Sigma₂ P) : ContDiff ℝ n (matCharFun X P) := by
  rw [matCharFun_eq_exp_clm h]
  exact Complex.contDiff_exp.comp
    (((Complex.ofRealCLM.contDiff.comp (traceLeftCLM μ).contDiff).mul contDiff_const).sub
      ((Complex.ofRealCLM.contDiff.comp
        (contDiff_trace_mul_mul_transpose Sigma₁ Sigma₂)).mul contDiff_const))

/-- Coordinate partial derivative of `matCharFun X P` along `Matrix.single i j 1`. -/
theorem IsMatrixGaussian.fderiv_matCharFun_single
    (h : IsMatrixGaussian X μ Sigma₁ Sigma₂ P) (T : Matrix ι₁ ι₂ ℝ) (i : ι₁) (j : ι₂) :
    fderiv ℝ (matCharFun X P) T (Matrix.single i j (1 : ℝ)) =
      matCharFun X P T * gaussAuxMat μ Sigma₁ Sigma₂ T i j := by
  let g₂ : Matrix ι₁ ι₂ ℝ → ℝ := fun S ↦ (Sigma₁ * S * Sigma₂ * Sᵀ).trace
  have hg₂ : DifferentiableAt ℝ g₂ T :=
    (contDiff_trace_mul_mul_transpose (n := 1) Sigma₁ Sigma₂).differentiable one_ne_zero T
  have hfun := matCharFun_eq_exp_clm h
  have hd₁ := ((Complex.ofRealCLM.hasFDerivAt.comp T (traceLeftCLM μ).hasFDerivAt)).mul_const
    Complex.I
  have hd₂ := ((Complex.ofRealCLM.hasFDerivAt.comp T hg₂.hasFDerivAt)).mul_const (2 : ℂ)⁻¹
  have hfd : HasFDerivAt (matCharFun X P) _ T := hfun ▸ (hd₁.fun_sub hd₂).cexp
  rw [hfd.fderiv]
  have hSymm₁ : Sigma₁.IsSymm := by simpa using h.posSemidef_left.1
  have hSymm₂ : Sigma₂.IsSymm := by simpa using h.posSemidef_right.1
  have hg₂_ij : fderiv ℝ g₂ T (Matrix.single i j (1 : ℝ)) = 2 * (Sigma₁ * T * Sigma₂) i j := by
    have hsd := congr_fun (congr_fun (matScalarDeriv_trace_mul_mul_transpose hSymm₁ hSymm₂ T) i) j
    rwa [matScalarDeriv_apply, Matrix.smul_apply, smul_eq_mul] at hsd
  have hg₁_ij : traceLeftCLM μ (Matrix.single i j (1 : ℝ)) = μ i j := by
    rw [traceLeftCLM_apply, Matrix.transpose_single, trace_single_mul]
  have hbase : Complex.exp ((⇑Complex.ofRealCLM ∘ ⇑(traceLeftCLM μ)) T * Complex.I -
      (⇑Complex.ofRealCLM ∘ g₂) T * (2 : ℂ)⁻¹) = matCharFun X P T := (congr_fun hfun T).symm
  change Complex.exp ((⇑Complex.ofRealCLM ∘ ⇑(traceLeftCLM μ)) T * Complex.I -
      (⇑Complex.ofRealCLM ∘ g₂) T * (2 : ℂ)⁻¹) *
    (Complex.I * ↑(traceLeftCLM μ (Matrix.single i j (1 : ℝ))) -
      (2 : ℂ)⁻¹ * ↑(fderiv ℝ g₂ T (Matrix.single i j (1 : ℝ)))) = _
  rw [hbase, hg₁_ij, hg₂_ij, gaussAuxMat_apply]; push_cast; ring

/-- First-order derivative $\phi_X'(T) = \phi_X(T)(\mathrm{i}\mu - \Sigma_1 T \Sigma_2) =
\phi_X(T) A(T)$ of the characteristic function of $X \sim \mathcal{N}(\mu, \Sigma_1, \Sigma_2)$. -/
theorem IsMatrixGaussian.matKDiffScalar_one_eq
    (h : IsMatrixGaussian X μ Sigma₁ Sigma₂ P) (T : Matrix ι₁ ι₂ ℝ) (i : ι₁) (j : ι₂) :
    matKDiffScalar 1 (matCharFun X P) T ![i] ![j] =
      matCharFun X P T * gaussAuxMat μ Sigma₁ Sigma₂ T i j := by
  rw [matKDiffScalar_one_apply, h.fderiv_matCharFun_single]

private theorem iteratedFDerivAlong_affine_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℂ) (L : E →L[ℝ] ℂ) {φ : E → ℂ} (hφ : ContDiff ℝ (↑(⊤ : WithTop ℕ∞)) φ) :
    ∀ {m : ℕ} (v : Fin (m + 1) → E) (T : E),
      TauCeti.iteratedFDerivAlong ℝ (List.ofFn v) (fun S ↦ (c + L S) * φ S) T =
        (c + L T) * TauCeti.iteratedFDerivAlong ℝ (List.ofFn v) φ T +
          ∑ r : Fin (m + 1), L (v r) * TauCeti.iteratedFDerivAlong ℝ (List.ofFn (r.removeNth v)) φ T
  | 0, v, T => by
    rw [show List.ofFn v = [v 0] by simp [List.ofFn_succ], Fin.sum_univ_one,
      show List.ofFn ((0 : Fin 1).removeNth v) = [] by simp]
    simp_rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_nil]
    have hdiff : DifferentiableAt ℝ φ T := (hφ.of_le (by simp)).differentiable one_ne_zero T
    rw [((L.hasFDerivAt.const_add c).fun_mul hdiff.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  | m + 1, v, T => by
    let v₀ : E := v 0; let w : Fin (m + 1) → E := Fin.tail v
    let vw : Fin (m + 2) → E := Fin.cons v₀ w
    have hv_eq : v = vw := (Fin.cons_self_tail v).symm
    have hof : List.ofFn vw = v₀ :: List.ofFn w := by
      rw [List.ofFn_succ]
      exact congrArg (v₀ :: ·) (congrArg List.ofFn (funext fun r ↦ by simp [vw]))
    rw [hv_eq, hof, TauCeti.iteratedFDerivAlong_cons_apply,
      show TauCeti.iteratedFDerivAlong ℝ (List.ofFn w) (fun S ↦ (c + L S) * φ S) = _ from
        funext fun S ↦ iteratedFDerivAlong_affine_mul c L hφ w S]
    let Fw : E → ℂ := TauCeti.iteratedFDerivAlong ℝ (List.ofFn w) φ
    let Fr : Fin (m + 1) → E → ℂ :=
      fun r ↦ TauCeti.iteratedFDerivAlong ℝ (List.ofFn (r.removeNth w)) φ
    have hFw_diff : DifferentiableAt ℝ Fw T :=
      (hφ.iteratedFDerivAlong (m := 1) (List.ofFn w) (by simp)).differentiable one_ne_zero T
    have hFr_diff : ∀ r : Fin (m + 1), DifferentiableAt ℝ (Fr r) T := fun r ↦
      (hφ.iteratedFDerivAlong (m := 1) (List.ofFn (r.removeNth w))
        (by simp)).differentiable one_ne_zero T
    have hprod := (L.hasFDerivAt.const_add c).fun_mul hFw_diff.hasFDerivAt
    have hsum : HasFDerivAt (fun S ↦ ∑ r : Fin (m + 1), L (w r) * Fr r S)
        (∑ r : Fin (m + 1), L (w r) • fderiv ℝ (Fr r) T) T :=
      HasFDerivAt.fun_sum fun r _ ↦ by simpa using (hFr_diff r).hasFDerivAt.const_mul (L (w r))
    rw [(hprod.fun_add hsum).fderiv]
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, Fin.sum_univ_succ]
    have hvw0 : vw 0 = v₀ := rfl; have hvw_succ : ∀ r : Fin (m + 1), vw r.succ = w r := fun _ ↦ rfl
    have hrem0 : (0 : Fin (m + 2)).removeNth vw = w := by ext r; rfl
    have hsucc : ∀ r : Fin (m + 1), fderiv ℝ (Fr r) T v₀ =
        TauCeti.iteratedFDerivAlong ℝ (List.ofFn (r.succ.removeNth vw)) φ T := fun r ↦ by
      let rw_r : Fin (m + 1) → E := Fin.cons v₀ (r.removeNth w)
      have hrem : r.succ.removeNth vw = rw_r := by
        ext s; cases s using Fin.cases <;> simp [vw, rw_r, Fin.removeNth]
      have hofr : List.ofFn rw_r = v₀ :: List.ofFn (r.removeNth w) := by
        rw [List.ofFn_succ]
        exact congrArg (v₀ :: ·) (congrArg List.ofFn (funext fun s ↦ by simp [rw_r]))
      rw [hrem, hofr, TauCeti.iteratedFDerivAlong_cons_apply]
    simp_rw [hvw0, hvw_succ, hrem0, hsucc]
    dsimp only [Fw]; rw [← TauCeti.iteratedFDerivAlong_cons_apply]; ring

/-- Exact all-order Leibniz recursion for the derivatives of $\phi_X(T)$:
$\phi_X^{(k+2)}(T)_{(i_0, I), (j_0, J)} = A(T)_{i_0 j_0} \phi_X^{(k+1)}(T)_{I, J} -
\sum_{r=0}^k \Sigma_1(i_0, I_r)\Sigma_2(j_0, J_r) \phi_X^{(k)}(T)_{I_{-r}, J_{-r}}$. -/
theorem IsMatrixGaussian.matKDiffScalar_succ_succ
    (h : IsMatrixGaussian X μ Sigma₁ Sigma₂ P) (k : ℕ) (T : Matrix ι₁ ι₂ ℝ)
    (i₀ : ι₁) (I : Fin (k + 1) → ι₁) (j₀ : ι₂) (J : Fin (k + 1) → ι₂) :
    matKDiffScalar (k + 2) (matCharFun X P) T (Fin.cons i₀ I) (Fin.cons j₀ J) =
      gaussAuxMat μ Sigma₁ Sigma₂ T i₀ j₀ * matKDiffScalar (k + 1) (matCharFun X P) T I J -
        ∑ r : Fin (k + 1), (Sigma₁ i₀ (I r) : ℂ) * (Sigma₂ j₀ (J r) : ℂ) *
          matKDiffScalar k (matCharFun X P) T (r.removeNth I) (r.removeNth J) := by
  let φ : Matrix ι₁ ι₂ ℝ → ℂ := matCharFun X P
  have hφ : ContDiff ℝ (↑(⊤ : WithTop ℕ∞)) φ := h.contDiff_matCharFun
  let u₀ : Matrix ι₁ ι₂ ℝ := Matrix.single i₀ j₀ (1 : ℝ)
  let v : Fin (k + 1) → Matrix ι₁ ι₂ ℝ := fun r ↦ Matrix.single (I r) (J r) (1 : ℝ)
  let uc : Fin (k + 2) → Matrix ι₁ ι₂ ℝ := Fin.cons u₀ v
  have hcons : (fun r : Fin (k + 2) ↦ Matrix.single
      ((Fin.cons i₀ I : Fin (k + 2) → ι₁) r) ((Fin.cons j₀ J : Fin (k + 2) → ι₂) r) (1 : ℝ)) =
      uc := by ext r a b; cases r using Fin.cases <;> rfl
  have hof : List.ofFn uc = u₀ :: List.ofFn v := by
    rw [List.ofFn_succ]; exact congrArg (u₀ :: ·) (congrArg List.ofFn (funext fun r ↦ by simp [uc]))
  rw [matKDiffScalar_apply, hcons,
    ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv h.contDiff_matCharFun uc T, hof]
  have hperm := (List.perm_append_singleton u₀ (List.ofFn v)).symm
  rw [congrFun (hperm.iteratedFDerivAlong_eq hφ (by simp)) T, TauCeti.iteratedFDerivAlong_append]
  let L := -Complex.ofRealCLM.comp (mulEntryCLM Sigma₁ Sigma₂ i₀ j₀)
  let c : ℂ := Complex.I * ↑(μ i₀ j₀)
  have hinner : TauCeti.iteratedFDerivAlong ℝ [u₀] φ = fun S ↦ (c + L S) * φ S := by
    ext S; rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_nil]
    refine (h.fderiv_matCharFun_single S i₀ j₀).trans ?_
    dsimp only [φ]; rw [mul_comm, gaussAuxMat_apply]; simp [c, L, sub_eq_add_neg]
  rw [hinner]; refine (iteratedFDerivAlong_affine_mul c L hφ v T).trans ?_
  have hcLT : c + L T = gaussAuxMat μ Sigma₁ Sigma₂ T i₀ j₀ := by
    simp [c, L, gaussAuxMat_apply, sub_eq_add_neg]
  have hSymm₂ : Sigma₂ᵀ = Sigma₂ := by simpa using h.posSemidef_right.1.eq
  have hterm : ∀ r : Fin (k + 1),
      L (v r) * TauCeti.iteratedFDerivAlong ℝ (List.ofFn (r.removeNth v)) φ T =
        -((Sigma₁ i₀ (I r) : ℂ) * (Sigma₂ j₀ (J r) : ℂ) *
          matKDiffScalar k (matCharFun X P) T (r.removeNth I) (r.removeNth J)) := fun r ↦ by
    rw [show r.removeNth v = fun s : Fin k ↦ Matrix.single (r.removeNth I s) (r.removeNth J s) 1
        from rfl, TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv h.contDiff_matCharFun _ T,
      ← matKDiffScalar_apply]
    have hj : Sigma₂ (J r) j₀ = Sigma₂ j₀ (J r) := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hSymm₂ j₀) (J r)
    rw [show L (v r) = -((Sigma₁ i₀ (I r) : ℂ) * (Sigma₂ j₀ (J r) : ℂ)) by
      simp [L, v, mul_single_mul_apply, hj]]; ring
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· * ·) hcLT
      ((TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv h.contDiff_matCharFun v T).trans
        (matKDiffScalar_apply _ _ _ _ _).symm))
    (Finset.sum_congr rfl fun r _ ↦ hterm r)

/-- Exact second-order grouped derivative $\phi_X''(T)$ of the Gaussian matrix characteristic
function ($X \sim \mathcal{N}(\mu, \Sigma_1, \Sigma_2)$). -/
theorem IsMatrixGaussian.matKDiffScalar_two_eq
    (h : IsMatrixGaussian X μ Sigma₁ Sigma₂ P) (T : Matrix ι₁ ι₂ ℝ)
    (i₁ i₂ : ι₁) (j₁ j₂ : ι₂) :
    let μC := μ.map Complex.ofReal; let TC := T.map Complex.ofReal
    let S₁ := Sigma₁.map Complex.ofReal; let S₂ := Sigma₂.map Complex.ofReal
    let I₁ : Matrix ι₁ ι₁ ℂ := 1; let I₂ : Matrix ι₂ ι₂ ℂ := 1
    matKDiffScalar 2 (matCharFun X P) T ![i₁, i₂] ![j₁, j₂] =
      -matCharFun X P T *
        (matCrossSq μC i₁ i₂ j₁ j₂ + matTensorProd S₁ S₂ i₁ i₂ j₁ j₂ -
          tensor4Comp (matCrossSq S₁) (tensor4Comp (matCrossSq TC) (matCrossSq S₂)) i₁ i₂ j₁ j₂ +
          Complex.I *
            (tensor4Comp (matCrossProd I₁ S₁)
                (tensor4Comp (matCrossProd μC TC) (matCrossProd I₂ S₂)) i₁ i₂ j₁ j₂ +
              tensor4Comp (matCrossProd S₁ I₁)
                (tensor4Comp (matCrossProd TC μC) (matCrossProd S₂ I₂)) i₁ i₂ j₁ j₂)) := by
  dsimp only
  have h2 := h.matKDiffScalar_succ_succ 0 T i₁ ![i₂] j₁ ![j₂]
  rw [show Fin.cons i₁ ![i₂] = ![i₁, i₂] by ext r; fin_cases r <;> rfl,
    show Fin.cons j₁ ![j₂] = ![j₁, j₂] by ext r; fin_cases r <;> rfl,
    Fin.sum_univ_one, h.matKDiffScalar_one_eq T i₂ j₂, matKDiffScalar_zero_apply] at h2
  rw [h2]
  simp only [matCrossSq_def, tensor4Comp_matCrossProd, Matrix.one_mul, Matrix.mul_one,
    ← Matrix.mul_assoc, matCrossProd_apply, matTensorProd_apply, gaussAuxMat_apply,
    Matrix.cons_val_zero]
  have hmap : Sigma₁.map Complex.ofReal * T.map Complex.ofReal * Sigma₂.map Complex.ofReal =
      (Sigma₁ * T * Sigma₂).map Complex.ofReal := by
    ext a b; simp [Matrix.mul_apply, Finset.sum_mul]
  rw [hmap]; simp only [Matrix.map_apply]
  calc (Complex.I * ↑(μ i₁ j₁) - ↑((Sigma₁ * T * Sigma₂) i₁ j₁)) *
        (matCharFun X P T * (Complex.I * ↑(μ i₂ j₂) - ↑((Sigma₁ * T * Sigma₂) i₂ j₂))) -
        ↑(Sigma₁ i₁ i₂) * ↑(Sigma₂ j₁ j₂) * matCharFun X P T
    _ = matCharFun X P T * ((Complex.I * Complex.I) * (↑(μ i₁ j₁) * ↑(μ i₂ j₂)) -
          ↑(Sigma₁ i₁ i₂) * ↑(Sigma₂ j₁ j₂) +
          ↑((Sigma₁ * T * Sigma₂) i₁ j₁) * ↑((Sigma₁ * T * Sigma₂) i₂ j₂) -
          Complex.I * (↑(μ i₁ j₁) * ↑((Sigma₁ * T * Sigma₂) i₂ j₂) +
            ↑((Sigma₁ * T * Sigma₂) i₁ j₁) * ↑(μ i₂ j₂))) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

/-- Concrete $2 \times 2$ positive-definite Gaussian matrix counterexample ($\Sigma_1 =
\mathrm{diag}(1, 2)$, $\Sigma_2 = I_2$, $\mu = E_{00}$, $T = E_{11}$) showing that factoring both
cross summands of $\phi_X''(T)$ as $(I_2 \times_c \Sigma_1)(\mu \times_c T + T \times_c \mu)
(I_2 \times_c \Sigma_2)$ disagrees with `matKDiffScalar 2 (matCharFun X P) T` at $(1, 0, 1, 0)$. -/
theorem matKDiffScalar_two_misfactored_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Matrix (Fin 2) (Fin 2) ℝ),
      let Sigma₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
      let Sigma₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
      let μ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
      let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 1 1 1
      let μC := μ.map Complex.ofReal; let TC := T.map Complex.ofReal
      let S₁ := Sigma₁.map Complex.ofReal; let S₂ := Sigma₂.map Complex.ofReal
      let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
      Sigma₁.PosDef ∧ Sigma₂.PosDef ∧ IsMatrixGaussian X μ Sigma₁ Sigma₂ P ∧
        matKDiffScalar 2 (matCharFun X P) T ![1, 0] ![1, 0] ≠
          -matCharFun X P T *
            (matCrossSq μC 1 0 1 0 + matTensorProd S₁ S₂ 1 0 1 0 -
              tensor4Comp (matCrossSq S₁) (tensor4Comp (matCrossSq TC) (matCrossSq S₂)) 1 0 1 0 +
              Complex.I * tensor4Comp (matCrossProd I₂ S₁)
                (tensor4Comp (matCrossProd μC TC + matCrossProd TC μC)
                  (matCrossProd I₂ S₂)) 1 0 1 0) := by
  obtain ⟨Ω, mΩ, P, hP, Z, _, hZSND⟩ := exists_isSNDMatrix (Fin 2) (Fin 2)
  let Sigma₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, Real.sqrt 2]
  let μ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
  let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 1 1 1
  have hPD₁ : Sigma₁.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hB₁Sq : B₁ * B₁ᵀ = Sigma₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B₁, Sigma₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hX : IsMatrixGaussian (fun ω ↦ B₁ * Z ω * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ + μ) μ
      Sigma₁ 1 P := by
    simpa [hB₁Sq] using (isMatrixGaussian_zero_one_one_iff.mpr hZSND).affineTransform B₁ 1 μ
  refine ⟨Ω, mΩ, P, hP, fun ω ↦ B₁ * Z ω * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ + μ, ?_⟩
  dsimp only; refine ⟨hPD₁, Matrix.PosDef.one, hX, ?_⟩
  rw [hX.matKDiffScalar_two_eq T 1 0 1 0]; intro hEq
  have hcf_ne : matCharFun (fun ω ↦ B₁ * Z ω * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ + μ) P T ≠ 0 := by
    rw [hX.matCharFun_eq T]; exact Complex.exp_ne_zero _
  have hbracket := mul_left_cancel₀ (neg_ne_zero.mpr hcf_ne) hEq
  have hdist : ∀ (𝒜 ℬ₁ ℬ₂ 𝒞 : Tensor4 (Fin 2) (Fin 2) (Fin 2) (Fin 2) ℂ),
      tensor4Comp 𝒜 (tensor4Comp (ℬ₁ + ℬ₂) 𝒞) =
        tensor4Comp 𝒜 (tensor4Comp ℬ₁ 𝒞) + tensor4Comp 𝒜 (tensor4Comp ℬ₂ 𝒞) := fun 𝒜 ℬ₁ ℬ₂ 𝒞 ↦ by
    ext a₁ a₂ c₁ c₂
    simp only [tensor4Comp_apply, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  rw [hdist] at hbracket
  simp only [matCrossSq_def, tensor4Comp_matCrossProd, Matrix.one_mul, Matrix.mul_one,
    ← Matrix.mul_assoc, Pi.add_apply, matCrossProd_apply, matTensorProd_apply] at hbracket
  have hmap3 : ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
      Sigma₁.map Complex.ofReal * A.map Complex.ofReal * (1 : Matrix (Fin 2) (Fin 2) ℝ).map
        Complex.ofReal = (Sigma₁ * A).map Complex.ofReal := fun A ↦ by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]
  rw [hmap3 T, hmap3 μ] at hbracket
  simp only [Sigma₁, μ, T, Matrix.map_apply, Matrix.one_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.diagonal, Matrix.single, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hbracket
  norm_num at hbracket

/-- Exact third-order grouped derivative $\phi_X^{(3)}(T)$:
$\phi_X^{(3)}(T) = \phi_X''(T) \times_{(1,4)} A(T) + \phi_X(T) (A(T) \times_c A(T))'$. -/
theorem IsMatrixGaussian.matKDiffScalar_three_eq
    (h : IsMatrixGaussian X μ Sigma₁ Sigma₂ P) (T : Matrix ι₁ ι₂ ℝ)
    (i₁ i₂ i₃ : ι₁) (j₁ j₂ j₃ : ι₂) :
    let d2 : Tensor4 ι₁ ι₁ ι₂ ι₂ ℂ :=
      fun a₁ a₂ b₁ b₂ ↦ matKDiffScalar 2 (matCharFun X P) T ![a₁, a₂] ![b₁, b₂]
    matKDiffScalar 3 (matCharFun X P) T ![i₁, i₂, i₃] ![j₁, j₂, j₃] =
      tensor4Prod14 d2 (gaussAuxMat μ Sigma₁ Sigma₂ T) i₁ i₂ i₃ j₁ j₂ j₃ +
        matCharFun X P T * tensor4ComplexDeriv
          (fun S ↦ matCrossSq (gaussAuxMat μ Sigma₁ Sigma₂ S)) T i₁ i₂ i₃ j₁ j₂ j₃ := by
  dsimp only
  have h3 := h.matKDiffScalar_succ_succ 1 T i₁ ![i₂, i₃] j₁ ![j₂, j₃]
  rw [show Fin.cons i₁ ![i₂, i₃] = ![i₁, i₂, i₃] by ext r; fin_cases r <;> rfl,
    show Fin.cons j₁ ![j₂, j₃] = ![j₁, j₂, j₃] by ext r; fin_cases r <;> rfl, Fin.sum_univ_two,
    show (0 : Fin 2).removeNth ![i₂, i₃] = ![i₃] by ext r; fin_cases r; rfl,
    show (0 : Fin 2).removeNth ![j₂, j₃] = ![j₃] by ext r; fin_cases r; rfl,
    show (1 : Fin 2).removeNth ![i₂, i₃] = ![i₂] by ext r; fin_cases r; rfl,
    show (1 : Fin 2).removeNth ![j₂, j₃] = ![j₂] by ext r; fin_cases r; rfl,
    h.matKDiffScalar_one_eq T i₃ j₃, h.matKDiffScalar_one_eq T i₂ j₂] at h3
  simp_rw [matCrossSq_def]
  rw [h3, tensor4ComplexDeriv_matCrossProd_gaussAuxMat,
    matComplexDeriv_gaussAuxMat μ (by simpa using h.posSemidef_left.1) Sigma₂ T]
  simp only [tensor4Prod14_apply, Pi.add_apply, tensor4Prod36_apply, tensor4Prod25_apply,
    Pi.neg_apply, matTensorProd_apply, Matrix.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Concrete $2 \times 2$ positive-definite Gaussian matrix counterexample ($X \sim \mathcal{N}(0,
I_2, I_2)$, $T = E_{00}$) showing that placing $A(T)$ in modes $(3, 6)$ (`tensor4Prod36`) instead of
modes $(1, 4)$ (`tensor4Prod14`) in $\phi_X^{(3)}(T)$ fails at $(0, 1, 1, 0, 1, 1)$. -/
theorem matKDiffScalar_three_prod36_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Matrix (Fin 2) (Fin 2) ℝ),
      let Sigma₁ : Matrix (Fin 2) (Fin 2) ℝ := 1; let Sigma₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
      let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
      let d2 : Tensor4 (Fin 2) (Fin 2) (Fin 2) (Fin 2) ℂ :=
        fun a₁ a₂ b₁ b₂ ↦ matKDiffScalar 2 (matCharFun X P) T ![a₁, a₂] ![b₁, b₂]
      Sigma₁.PosDef ∧ Sigma₂.PosDef ∧ IsMatrixGaussian X 0 Sigma₁ Sigma₂ P ∧
        matKDiffScalar 3 (matCharFun X P) T ![0, 1, 1] ![0, 1, 1] ≠
          tensor4Prod36 d2 (gaussAuxMat 0 Sigma₁ Sigma₂ T) 0 1 1 0 1 1 + matCharFun X P T *
            tensor4ComplexDeriv (fun S ↦ matCrossSq (gaussAuxMat 0 Sigma₁ Sigma₂ S))
              T 0 1 1 0 1 1 := by
  obtain ⟨Ω, mΩ, P, hP, X, _, hXSND⟩ := exists_isSNDMatrix (Fin 2) (Fin 2)
  have hX : IsMatrixGaussian X 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 P :=
    isMatrixGaussian_zero_one_one_iff.mpr hXSND
  refine ⟨Ω, mΩ, P, hP, X, Matrix.PosDef.one, Matrix.PosDef.one, hX, ?_⟩
  let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
  rw [hX.matKDiffScalar_three_eq T 0 1 1 0 1 1]; intro hEq
  have hcancel := add_right_cancel hEq
  simp only [tensor4Prod14_apply, tensor4Prod36_apply] at hcancel
  have hA11 : gaussAuxMat (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 T 1 1 = 0 := by
    simp [T, gaussAuxMat_apply, Matrix.single]
  have hA00 : gaussAuxMat (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 T 0 0 = -1 := by
    simp [T, gaussAuxMat_apply, Matrix.single]
  have hd2_11 : matKDiffScalar 2 (matCharFun X P) T ![1, 1] ![1, 1] = -matCharFun X P T := by
    have h2 := hX.matKDiffScalar_succ_succ 0 T 1 ![1] 1 ![1]
    rw [show Fin.cons (1 : Fin 2) ![1] = ![1, 1] by ext r; fin_cases r <;> rfl, Fin.sum_univ_one,
      hX.matKDiffScalar_one_eq T 1 1, matKDiffScalar_zero_apply, hA11] at h2
    have h11 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (![1] 0) = 1 := rfl
    simpa [h11] using h2
  rw [hd2_11, hA00, hA11, mul_zero] at hcancel
  have hcf_ne : matCharFun X P T ≠ 0 := by rw [hX.matCharFun_eq T]; exact Complex.exp_ne_zero _
  exact hcf_ne (by simpa using hcancel)

/-- On `Fin 1 × Fin 1`, the $r$-th scalar derivative of $A(T) = -\Sigma_1 T \Sigma_2$ at $\mu = 0,
\Sigma_1 = 1, \Sigma_2 = 1$. -/
noncomputable def auxDerivEntry1x1 (r : ℕ) (T : Matrix (Fin 1) (Fin 1) ℝ) : ℂ :=
  matKDiffScalar r (fun S : Matrix (Fin 1) (Fin 1) ℝ ↦
    gaussAuxMat (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 S 0 0) T (fun _ ↦ 0) (fun _ ↦ 0)

private theorem auxDerivEntry1x1_eval (T : Matrix (Fin 1) (Fin 1) ℝ) :
    auxDerivEntry1x1 0 T = -(T 0 0 : ℂ) ∧ auxDerivEntry1x1 1 T = -1 ∧
      ∀ m : ℕ, auxDerivEntry1x1 (m + 2) T = 0 := by
  let g : Matrix (Fin 1) (Fin 1) ℝ → ℂ :=
    fun S ↦ gaussAuxMat (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 S 0 0
  refine ⟨by simp [auxDerivEntry1x1, gaussAuxMat_apply], ?_, ?_⟩
  · rw [auxDerivEntry1x1, show (fun _ : Fin 1 ↦ (0 : Fin 1)) = ![0] by ext r; fin_cases r; rfl,
      matKDiffScalar_one_apply, ← matComplexDeriv_apply,
      matComplexDeriv_gaussAuxMat 0 Matrix.isSymm_one 1 T]; simp [matTensorProd_apply]
  · intro m; induction m generalizing T with
    | zero =>
      have hf : ContDiff ℝ (2 : ℕ) g := contDiff_gaussAuxMat_entry 0 1 1 0 0
      rw [auxDerivEntry1x1,
        show (fun _ : Fin 2 ↦ (0 : Fin 1)) = Fin.cons 0 ![0] by ext r; fin_cases r <;> rfl,
        matKDiffScalar_succ_cons hf T 0 ![0] 0 ![0],
        show (fun S : Matrix (Fin 1) (Fin 1) ℝ ↦ matKDiffScalar 1 g S ![0] ![0]) = fun _ ↦ (-1 : ℂ)
          by ext S; rw [matKDiffScalar_one_apply, ← matComplexDeriv_apply,
            matComplexDeriv_gaussAuxMat 0 Matrix.isSymm_one 1 S]; simp [matTensorProd_apply]]
      simp
    | succ m ih =>
      have hf : ContDiff ℝ (m + 3 : ℕ) g := contDiff_gaussAuxMat_entry 0 1 1 0 0
      rw [auxDerivEntry1x1, show (fun _ : Fin (m + 3) ↦ (0 : Fin 1)) =
          Fin.cons 0 (fun _ : Fin (m + 2) ↦ 0) by ext r; cases r using Fin.cases <;> rfl,
        matKDiffScalar_succ_cons hf T 0 _ 0 _,
        show (fun S : Matrix (Fin 1) (Fin 1) ℝ ↦ matKDiffScalar (m + 2) g S (fun _ ↦ 0)
          (fun _ ↦ 0)) = fun _ ↦ (0 : ℂ) from funext ih]; simp

/-- Concrete $1 \times 1$ SND Gaussian matrix counterexample at $k = 1, T = 1$: $\phi_X''(1) = 0$,
whereas $\sum_{i+j=1} A^{(i)}\phi^{(j)} + \sum_{i+j=0} \phi^{(i)}A^{(j)} = -e^{-1/2} \neq 0$. -/
theorem matKDiffScalar_twoSum_counterexample_k1 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Matrix (Fin 1) (Fin 1) ℝ),
      let Sigma₁ : Matrix (Fin 1) (Fin 1) ℝ := 1; let Sigma₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
      let T : Matrix (Fin 1) (Fin 1) ℝ := 1
      let phiDeriv (j : ℕ) : ℂ := matKDiffScalar j (matCharFun X P) T (fun _ ↦ 0) (fun _ ↦ 0)
      let printedTwoSum : ℂ :=
        (∑ p ∈ Finset.antidiagonal 1, auxDerivEntry1x1 p.1 T * phiDeriv p.2) +
          (∑ p ∈ Finset.antidiagonal 0, phiDeriv p.1 * auxDerivEntry1x1 p.2 T)
      Sigma₁.PosDef ∧ Sigma₂.PosDef ∧ IsMatrixGaussian X 0 Sigma₁ Sigma₂ P ∧
        phiDeriv 2 = 0 ∧ printedTwoSum = -Complex.exp (-(1 : ℂ) / 2) ∧
          phiDeriv 2 ≠ printedTwoSum := by
  obtain ⟨Ω, mΩ, P, hP, X, _, hXSND⟩ := exists_isSNDMatrix (Fin 1) (Fin 1)
  have hX : IsMatrixGaussian X 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P :=
    isMatrixGaussian_zero_one_one_iff.mpr hXSND
  refine ⟨Ω, mΩ, P, hP, X, Matrix.PosDef.one, Matrix.PosDef.one, hX, ?_⟩
  let T : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hcf1 : matCharFun X P T = Complex.exp (-(1 : ℂ) / 2) := by
    rw [hX.matCharFun_eq T]; congr 1; simp [T, Matrix.trace]; ring
  have hphi0 : matKDiffScalar 0 (matCharFun X P) T (fun _ ↦ 0) (fun _ ↦ 0) =
      Complex.exp (-(1 : ℂ) / 2) := by rw [matKDiffScalar_zero_apply, hcf1]
  have hphi1 : matKDiffScalar 1 (matCharFun X P) T (fun _ ↦ 0) (fun _ ↦ 0) =
      -Complex.exp (-(1 : ℂ) / 2) := by
    rw [show (fun _ : Fin 1 ↦ (0 : Fin 1)) = ![0] by ext r; fin_cases r; rfl,
      hX.matKDiffScalar_one_eq T 0 0, hcf1]; simp [T, gaussAuxMat_apply]
  have hphi2 : matKDiffScalar 2 (matCharFun X P) T (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
    rw [show (fun _ : Fin 2 ↦ (0 : Fin 1)) = Fin.cons 0 (fun _ : Fin 1 ↦ 0) by
        ext r; fin_cases r <;> rfl, hX.matKDiffScalar_succ_succ 0 T 0 _ 0 _, Fin.sum_univ_one,
      show (0 : Fin 1).removeNth (fun _ : Fin 1 ↦ (0 : Fin 1)) = fun _ : Fin 0 ↦ 0 by
        ext r; exact Fin.elim0 r, hphi1, hphi0]; simp [T, gaussAuxMat_apply]
  obtain ⟨hA0, hA1, _⟩ := auxDerivEntry1x1_eval T
  have htwoSum : (∑ p ∈ Finset.antidiagonal 1,
      auxDerivEntry1x1 p.1 T * matKDiffScalar p.2 (matCharFun X P) T (fun _ ↦ 0) (fun _ ↦ 0)) +
      (∑ p ∈ Finset.antidiagonal 0,
        matKDiffScalar p.1 (matCharFun X P) T (fun _ ↦ 0) (fun _ ↦ 0) * auxDerivEntry1x1 p.2 T) =
      -Complex.exp (-(1 : ℂ) / 2) := by
    rw [show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
      show Finset.antidiagonal 0 = {(0, 0)} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton,
      hA0, hA1, hphi0, hphi1]; simp [T]
  refine ⟨hphi2, htwoSum, ?_⟩; dsimp only; change matKDiffScalar 2 (matCharFun X P) T _ _ ≠ _
  rw [hphi2, htwoSum]; exact (neg_ne_zero.mpr (Complex.exp_ne_zero _)).symm

/-- Concrete $1 \times 1$ SND Gaussian matrix counterexample at $k = 3, T = 0$: $\phi_X^{(4)}(0) =
3$, whereas $\sum_{i+j=3} A^{(i)}(0)\phi^{(j)}(0) + \sum_{i+j=2} \phi^{(i)}(0)A^{(j)}(0) = 1 \neq
3$. -/
theorem matKDiffScalar_twoSum_counterexample_k3 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Matrix (Fin 1) (Fin 1) ℝ),
      let Sigma₁ : Matrix (Fin 1) (Fin 1) ℝ := 1; let Sigma₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
      let T : Matrix (Fin 1) (Fin 1) ℝ := 0
      let phiDeriv (j : ℕ) : ℂ := matKDiffScalar j (matCharFun X P) T (fun _ ↦ 0) (fun _ ↦ 0)
      let printedTwoSum : ℂ :=
        (∑ p ∈ Finset.antidiagonal 3, auxDerivEntry1x1 p.1 T * phiDeriv p.2) +
          (∑ p ∈ Finset.antidiagonal 2, phiDeriv p.1 * auxDerivEntry1x1 p.2 T)
      Sigma₁.PosDef ∧ Sigma₂.PosDef ∧ IsMatrixGaussian X 0 Sigma₁ Sigma₂ P ∧
        phiDeriv 4 = 3 ∧ printedTwoSum = 1 ∧ phiDeriv 4 ≠ printedTwoSum := by
  obtain ⟨Ω, mΩ, P, hP, X, _, hXSND⟩ := exists_isSNDMatrix (Fin 1) (Fin 1)
  have hX : IsMatrixGaussian X 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 P :=
    isMatrixGaussian_zero_one_one_iff.mpr hXSND
  refine ⟨Ω, mΩ, P, hP, X, Matrix.PosDef.one, Matrix.PosDef.one, hX, ?_⟩
  let z : (m : ℕ) → Fin m → Fin 1 := fun _ _ ↦ 0
  have hcf0 : matCharFun X P 0 = 1 := by rw [hX.matCharFun_eq 0]; simp
  have hphi0 : matKDiffScalar 0 (matCharFun X P) 0 (z 0) (z 0) = 1 := by
    rw [matKDiffScalar_zero_apply, hcf0]
  have hphi1 : matKDiffScalar 1 (matCharFun X P) 0 (z 1) (z 1) = 0 := by
    rw [show z 1 = ![0] by ext r; fin_cases r; rfl, hX.matKDiffScalar_one_eq 0 0 0]
    simp [gaussAuxMat_apply]
  have hstep : ∀ k : ℕ, matKDiffScalar (k + 2) (matCharFun X P) 0 (z (k + 2)) (z (k + 2)) =
      -(k + 1 : ℂ) * matKDiffScalar k (matCharFun X P) 0 (z k) (z k) := fun k ↦ by
    rw [show z (k + 2) = Fin.cons 0 (z (k + 1)) by ext r; cases r using Fin.cases <;> rfl,
      hX.matKDiffScalar_succ_succ k 0 0 (z (k + 1)) 0 (z (k + 1))]
    simp_rw [show ∀ r : Fin (k + 1), r.removeNth (z (k + 1)) = z k from fun _ ↦ rfl]
    simp [z, gaussAuxMat_apply]; ring
  have hphi2 : matKDiffScalar 2 (matCharFun X P) 0 (z 2) (z 2) = -1 := by rw [hstep 0, hphi0]; ring
  have hphi3 : matKDiffScalar 3 (matCharFun X P) 0 (z 3) (z 3) = 0 := by rw [hstep 1, hphi1]; ring
  have hphi4 : matKDiffScalar 4 (matCharFun X P) 0 (z 4) (z 4) = 3 := by
    rw [hstep 2, hphi2]; norm_num
  obtain ⟨hA0, hA1, hAge2⟩ := auxDerivEntry1x1_eval 0
  have htwoSum : (∑ p ∈ Finset.antidiagonal 3,
      auxDerivEntry1x1 p.1 0 * matKDiffScalar p.2 (matCharFun X P) 0 (z p.2) (z p.2)) +
      (∑ p ∈ Finset.antidiagonal 2,
        matKDiffScalar p.1 (matCharFun X P) 0 (z p.1) (z p.1) * auxDerivEntry1x1 p.2 0) = 1 := by
    rw [show Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} by decide,
      show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hA0, hA1, hAge2 0, hAge2 1,
      hphi0, hphi1, hphi2, hphi3]; simp
  refine ⟨hphi4, htwoSum, ?_⟩; dsimp only
  change matKDiffScalar 4 (matCharFun X P) 0 (z 4) (z 4) ≠ _; rw [hphi4, htwoSum]; norm_num
end CharFunDerivatives

/-! ### Part 5: Centered Gaussian matrix moments of second, odd, and fourth orders -/

section CenteredMatrixMoments
variable {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  {X : Ω → Matrix ι₁ ι₂ ℝ} {Sigma₁ : Matrix ι₁ ι₁ ℝ} {Sigma₂ : Matrix ι₂ ι₂ ℝ} {P : Measure Ω}

/-- Second grouped moment $m_2[\mathbf{X}] = \Sigma_1 \times \Sigma_2$ of centered
$\mathbf{X} \sim \mathcal{N}(0, \Sigma_1, \Sigma_2)$. -/
theorem IsMatrixGaussian.matParenMoment_two_zero_mean
    (h : IsMatrixGaussian X 0 Sigma₁ Sigma₂ P) (i₁ i₂ : ι₁) (j₁ j₂ : ι₂) :
    matParenMoment 2 X P ![i₁, i₂] ![j₁, j₂] = matTensorProd Sigma₁ Sigma₂ i₁ i₂ j₁ j₂ := by
  rw [matParenMoment_two_eq_matSecondMomentTensor, h.matSecondMomentTensor_eq]
  simp [matTensorProd_apply]
/-- Second interleaved moment tensor $\mathbb{E}[\mathbf{X} \times \mathbf{X}] =
\Sigma_1 \times_c \Sigma_2$ of $\mathbf{X} \sim \mathcal{N}(0, \Sigma_1, \Sigma_2)$. -/
theorem IsMatrixGaussian.matSecondMomentTensor_zero_mean
    (h : IsMatrixGaussian X 0 Sigma₁ Sigma₂ P) :
    matSecondMomentTensor X P = matCrossProd Sigma₁ Sigma₂ := by
  ext i₁ j₁ i₂ j₂; rw [h.matSecondMomentTensor_eq]; simp [matCrossProd_apply]
/-- All odd-order characteristic-function derivatives at $T = 0$ vanish for centered
$\mathbf{X} \sim \mathcal{N}(0, \Sigma_1, \Sigma_2)$. -/
theorem IsMatrixGaussian.matKDiffScalar_odd_zero_mean
    (h : IsMatrixGaussian X 0 Sigma₁ Sigma₂ P) {k : ℕ} (hk : Odd k) :
    matKDiffScalar k (matCharFun X P) 0 = 0 := by
  obtain ⟨m, rfl⟩ := hk; induction m with
  | zero =>
    ext I J; change matKDiffScalar 1 (matCharFun X P) 0 I J = 0
    rw [show I = ![I 0] by ext r; fin_cases r; rfl,
      show J = ![J 0] by ext r; fin_cases r; rfl, h.matKDiffScalar_one_eq 0 (I 0) (J 0)]; simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring]; ext I J
    change matKDiffScalar ((2 * m + 1) + 2) (matCharFun X P) 0 I J = 0
    rw [(Fin.cons_self_tail I).symm, (Fin.cons_self_tail J).symm,
      h.matKDiffScalar_succ_succ (2 * m + 1) 0 (I 0) (Fin.tail I) (J 0) (Fin.tail J)]
    simp only [ih, Pi.zero_apply, mul_zero, Finset.sum_const_zero, gaussAuxMat_zero_zero,
      Matrix.zero_apply, zero_mul, sub_zero]
/-- Every odd-order grouped moment $m_k[\mathbf{X}]$ of a centered Gaussian matrix vanishes. -/
theorem IsMatrixGaussian.matParenMoment_odd_zero_mean
    (h : IsMatrixGaussian X 0 Sigma₁ Sigma₂ P) {k : ℕ} (hk : Odd k) :
    matParenMoment k X P = 0 := by
  ext I J; have hbridge := h.matParenMoment_eq_matCharFun_kDiff_zero I J
  rw [h.matKDiffScalar_odd_zero_mean hk] at hbridge
  exact Complex.ofReal_eq_zero.mp (by simpa using hbridge)
/-- Every odd-order interleaved moment $M_k[\mathbf{X}]$ of a centered Gaussian matrix vanishes. -/
theorem IsMatrixGaussian.matBoxMoment_odd_zero_mean
    (h : IsMatrixGaussian X 0 Sigma₁ Sigma₂ P) {k : ℕ} (hk : Odd k) :
    matBoxMoment k X P = 0 := by
  ext IJ; rw [matBoxMoment_eq_matParenMoment, h.matParenMoment_odd_zero_mean hk]; rfl

/-- Exact Wick / Isserlis fourth-moment theorem for a centered Gaussian matrix
$\mathbf{X} \sim \mathcal{N}(0, \Sigma_1, \Sigma_2)$. -/
theorem IsMatrixGaussian.matParenMoment_four_zero_mean
    (h : IsMatrixGaussian X 0 Sigma₁ Sigma₂ P) (i₁ i₂ i₃ i₄ : ι₁) (j₁ j₂ j₃ j₄ : ι₂) :
    matParenMoment 4 X P ![i₁, i₂, i₃, i₄] ![j₁, j₂, j₃, j₄] =
      Sigma₁ i₁ i₂ * Sigma₂ j₁ j₂ * Sigma₁ i₃ i₄ * Sigma₂ j₃ j₄ +
        Sigma₁ i₁ i₃ * Sigma₂ j₁ j₃ * Sigma₁ i₂ i₄ * Sigma₂ j₂ j₄ +
        Sigma₁ i₁ i₄ * Sigma₂ j₁ j₄ * Sigma₁ i₂ i₃ * Sigma₂ j₂ j₃ := by
  have hcf0 : matCharFun X P 0 = 1 := by rw [h.matCharFun_eq 0]; simp
  have hd2 : ∀ (a₁ a₂ : ι₁) (b₁ b₂ : ι₂),
      matKDiffScalar 2 (matCharFun X P) 0 ![a₁, a₂] ![b₁, b₂] =
        -((Sigma₁ a₁ a₂ : ℂ) * (Sigma₂ b₁ b₂ : ℂ)) := fun a₁ a₂ b₁ b₂ ↦ by
    have h2 := h.matKDiffScalar_succ_succ 0 0 a₁ ![a₂] b₁ ![b₂]
    rw [show Fin.cons a₁ ![a₂] = ![a₁, a₂] by ext r; fin_cases r <;> rfl,
      show Fin.cons b₁ ![b₂] = ![b₁, b₂] by ext r; fin_cases r <;> rfl, Fin.sum_univ_one] at h2
    simpa [hcf0] using h2
  have hd4 := h.matKDiffScalar_succ_succ 2 0 i₁ ![i₂, i₃, i₄] j₁ ![j₂, j₃, j₄]
  rw [show Fin.cons i₁ ![i₂, i₃, i₄] = ![i₁, i₂, i₃, i₄] by ext r; fin_cases r <;> rfl,
    show Fin.cons j₁ ![j₂, j₃, j₄] = ![j₁, j₂, j₃, j₄] by ext r; fin_cases r <;> rfl,
    Fin.sum_univ_three,
    show (0 : Fin 3).removeNth ![i₂, i₃, i₄] = ![i₃, i₄] by ext r; fin_cases r <;> rfl,
    show (0 : Fin 3).removeNth ![j₂, j₃, j₄] = ![j₃, j₄] by ext r; fin_cases r <;> rfl,
    show (1 : Fin 3).removeNth ![i₂, i₃, i₄] = ![i₂, i₄] by ext r; fin_cases r <;> rfl,
    show (1 : Fin 3).removeNth ![j₂, j₃, j₄] = ![j₂, j₄] by ext r; fin_cases r <;> rfl,
    show (2 : Fin 3).removeNth ![i₂, i₃, i₄] = ![i₂, i₃] by ext r; fin_cases r <;> rfl,
    show (2 : Fin 3).removeNth ![j₂, j₃, j₄] = ![j₂, j₃] by ext r; fin_cases r <;> rfl,
    hd2 i₃ i₄ j₃ j₄, hd2 i₂ i₄ j₂ j₄, hd2 i₂ i₃ j₂ j₃] at hd4
  have hbridge := h.matParenMoment_eq_matCharFun_kDiff_zero ![i₁, i₂, i₃, i₄] ![j₁, j₂, j₃, j₄]
  have hI4 : (1 : ℂ) / Complex.I ^ 4 = 1 := by
    have : Complex.I ^ 4 = (Complex.I * Complex.I) * (Complex.I * Complex.I) := by ring
    rw [this, Complex.I_mul_I]; norm_num
  rw [hI4, one_mul, hd4] at hbridge
  simp only [gaussAuxMat_zero_zero, Matrix.zero_apply, zero_mul, zero_sub, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hbridge
  apply Complex.ofReal_inj.mp; rw [hbridge]; push_cast; ring

/-- Entrywise interleaved fourth moment $M_4[\mathbf{X}]$ of centered
$\mathbf{X} \sim \mathcal{N}(0, \Sigma_1, \Sigma_2)$. -/
theorem IsMatrixGaussian.matBoxMoment_four_zero_mean
    (h : IsMatrixGaussian X 0 Sigma₁ Sigma₂ P)
    (i₁ : ι₁) (j₁ : ι₂) (i₂ : ι₁) (j₂ : ι₂) (i₃ : ι₁) (j₃ : ι₂) (i₄ : ι₁) (j₄ : ι₂) :
    matBoxMoment 4 X P ![(i₁, j₁), (i₂, j₂), (i₃, j₃), (i₄, j₄)] =
      Sigma₁ i₁ i₂ * Sigma₂ j₁ j₂ * Sigma₁ i₃ i₄ * Sigma₂ j₃ j₄ +
        Sigma₁ i₁ i₃ * Sigma₂ j₁ j₃ * Sigma₁ i₂ i₄ * Sigma₂ j₂ j₄ +
        Sigma₁ i₁ i₄ * Sigma₂ j₁ j₄ * Sigma₁ i₂ i₃ * Sigma₂ j₂ j₃ := by
  rw [matBoxMoment_eq_matParenMoment,
    show (fun r : Fin 4 ↦ (![(i₁, j₁), (i₂, j₂), (i₃, j₃), (i₄, j₄)] r).1) = ![i₁, i₂, i₃, i₄] by
      ext r; fin_cases r <;> rfl,
    show (fun r : Fin 4 ↦ (![(i₁, j₁), (i₂, j₂), (i₃, j₃), (i₄, j₄)] r).2) = ![j₁, j₂, j₃, j₄] by
      ext r; fin_cases r <;> rfl, h.matParenMoment_four_zero_mean]

/-- Tensor-level rectangular 8-order outer-product decomposition of `matBoxMoment 4 X P`. -/
theorem IsMatrixGaussian.matBoxMoment_four_zero_mean_eq_matFourFactorInterleaved
    (h : IsMatrixGaussian X 0 Sigma₁ Sigma₂ P) :
    matBoxMoment 4 X P =
      matFourFactorInterleaved ⟨0, 1, by decide⟩ ⟨2, 3, by decide⟩ Sigma₁ Sigma₂ Sigma₁ Sigma₂ +
        matFourFactorInterleaved ⟨0, 2, by decide⟩ ⟨1, 3, by decide⟩ Sigma₁ Sigma₂ Sigma₁ Sigma₂ +
        matFourFactorInterleaved ⟨0, 3, by decide⟩ ⟨1, 2, by decide⟩
          Sigma₁ Sigma₂ Sigma₁ Sigma₂ := by
  ext IJ; conv_lhs => rw [show IJ = ![((IJ 0).1, (IJ 0).2), ((IJ 1).1, (IJ 1).2),
      ((IJ 2).1, (IJ 2).2), ((IJ 3).1, (IJ 3).2)] by ext r <;> fin_cases r <;> rfl]
  rw [h.matBoxMoment_four_zero_mean]; simp only [Pi.add_apply, matFourFactorInterleaved_apply]

/-- Square-matrix ($n \times n$) 8-order `matFourFactorProd` form of $M_4[\mathbf{X}]$. -/
theorem IsMatrixGaussian.matBoxMoment_four_zero_mean_eq_matFourFactorProd
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Ω → Matrix ι ι ℝ} {Sigma₁ Sigma₂ : Matrix ι ι ℝ}
    (h : IsMatrixGaussian X 0 Sigma₁ Sigma₂ P) (i₁ j₁ i₂ j₂ i₃ j₃ i₄ j₄ : ι) :
    matBoxMoment 4 X P ![(i₁, j₁), (i₂, j₂), (i₃, j₃), (i₄, j₄)] =
      (matFourFactorProd ⟨1, 3, by decide⟩ ⟨4, 6, by decide⟩ ⟨5, 7, by decide⟩ (by decide)
          Sigma₁ Sigma₂ Sigma₁ Sigma₂ +
        matFourFactorProd ⟨1, 5, by decide⟩ ⟨2, 6, by decide⟩ ⟨3, 7, by decide⟩ (by decide)
          Sigma₁ Sigma₂ Sigma₁ Sigma₂ +
        matFourFactorProd ⟨1, 7, by decide⟩ ⟨2, 4, by decide⟩ ⟨3, 5, by decide⟩ (by decide)
          Sigma₁ Sigma₂ Sigma₁ Sigma₂) ![i₁, j₁, i₂, j₂, i₃, j₃, i₄, j₄] := by
  rw [h.matBoxMoment_four_zero_mean]; simp only [Pi.add_apply, matFourFactorProd_apply]
  rw [show ModePair8.complTriple ⟨1, 3, by decide⟩ ⟨4, 6, by decide⟩ ⟨5, 7, by decide⟩
        (by decide) = ⟨0, 2, by decide⟩ by decide,
    show ModePair8.complTriple ⟨1, 5, by decide⟩ ⟨2, 6, by decide⟩ ⟨3, 7, by decide⟩
        (by decide) = ⟨0, 4, by decide⟩ by decide,
    show ModePair8.complTriple ⟨1, 7, by decide⟩ ⟨2, 4, by decide⟩ ⟨3, 5, by decide⟩
        (by decide) = ⟨0, 6, by decide⟩ by decide]; rfl

/-- Square-matrix ($n \times n$) 8-order `matFourFactorProd` form of $m_4[\mathbf{X}]$. -/
theorem IsMatrixGaussian.matParenMoment_four_zero_mean_eq_matFourFactorProd
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Ω → Matrix ι ι ℝ} {Sigma₁ Sigma₂ : Matrix ι ι ℝ}
    (h : IsMatrixGaussian X 0 Sigma₁ Sigma₂ P) (i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : ι) :
    matParenMoment 4 X P ![i₁, i₂, i₃, i₄] ![j₁, j₂, j₃, j₄] =
      (matFourFactorProd ⟨4, 5, by decide⟩ ⟨2, 3, by decide⟩ ⟨6, 7, by decide⟩ (by decide)
          Sigma₁ Sigma₂ Sigma₁ Sigma₂ +
        matFourFactorProd ⟨4, 6, by decide⟩ ⟨1, 3, by decide⟩ ⟨5, 7, by decide⟩ (by decide)
          Sigma₁ Sigma₂ Sigma₁ Sigma₂ +
        matFourFactorProd ⟨4, 7, by decide⟩ ⟨1, 2, by decide⟩ ⟨5, 6, by decide⟩ (by decide)
          Sigma₁ Sigma₂ Sigma₁ Sigma₂) ![i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄] := by
  rw [h.matParenMoment_four_zero_mean]; simp only [Pi.add_apply, matFourFactorProd_apply]
  rw [show ModePair8.complTriple ⟨4, 5, by decide⟩ ⟨2, 3, by decide⟩ ⟨6, 7, by decide⟩
        (by decide) = ⟨0, 1, by decide⟩ by decide,
    show ModePair8.complTriple ⟨4, 6, by decide⟩ ⟨1, 3, by decide⟩ ⟨5, 7, by decide⟩
        (by decide) = ⟨0, 2, by decide⟩ by decide,
    show ModePair8.complTriple ⟨4, 7, by decide⟩ ⟨1, 2, by decide⟩ ⟨5, 6, by decide⟩
        (by decide) = ⟨0, 3, by decide⟩ by decide]; rfl

/-- Candidate 3-term 8-order 4-factor outer-product sum with uncoupled row and column pairings. -/
def printedFourFactorSum {ι R : Type*} [Mul R] [Add R] (S₁ S₂ : Matrix ι ι R) : (Fin 8 → ι) → R :=
  matFourFactorProd ⟨1, 3, by decide⟩ ⟨4, 6, by decide⟩ ⟨5, 7, by decide⟩ (by decide) S₁ S₂ S₁ S₂ +
    matFourFactorProd ⟨1, 3, by decide⟩ ⟨2, 6, by decide⟩ ⟨5, 7, by decide⟩ (by decide)
      S₁ S₂ S₁ S₂ +
    matFourFactorProd ⟨1, 5, by decide⟩ ⟨4, 6, by decide⟩ ⟨3, 7, by decide⟩ (by decide) S₁ S₂ S₁ S₂
private theorem eval_printedFourFactorSum_snd :
    printedFourFactorSum (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 ![0, 0, 1, 1, 0, 0, 1, 1] = 0 := by
  simp only [printedFourFactorSum, Pi.add_apply, matFourFactorProd_apply, Matrix.one_apply]
  rw [show ModePair8.complTriple ⟨1, 3, by decide⟩ ⟨4, 6, by decide⟩ ⟨5, 7, by decide⟩
        (by decide) = ⟨0, 2, by decide⟩ by decide,
    show ModePair8.complTriple ⟨1, 3, by decide⟩ ⟨2, 6, by decide⟩ ⟨5, 7, by decide⟩
        (by decide) = ⟨0, 4, by decide⟩ by decide,
    show ModePair8.complTriple ⟨1, 5, by decide⟩ ⟨4, 6, by decide⟩ ⟨3, 7, by decide⟩
        (by decide) = ⟨0, 2, by decide⟩ by decide]
  change (if (0 : Fin 2) = 1 then (1 : ℝ) else 0) * _ * _ * _ +
      (if (0 : Fin 2) = 0 then (1 : ℝ) else 0) * (if (0 : Fin 2) = 1 then (1 : ℝ) else 0) * _ * _ +
      (if (0 : Fin 2) = 1 then (1 : ℝ) else 0) * _ * _ * _ = 0; simp

/-- Universal form of the $2 \times 2$ SND fourth-moment discrepancy: for any
$X \sim \mathcal{N}(0, I_2, I_2)$, `printedFourFactorSum 1 1 ![0, 0, 1, 1, 0, 0, 1, 1] = 0 ≠ 1`. -/
theorem IsMatrixGaussian.printedFourFactorSum_ne_matBoxMoment_four
    {X : Ω → Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsMatrixGaussian X 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) P) :
    printedFourFactorSum (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 ![0, 0, 1, 1, 0, 0, 1, 1] ≠
      matBoxMoment 4 X P ![(0, 0), (1, 1), (0, 0), (1, 1)] := by
  rw [eval_printedFourFactorSum_snd, h.matBoxMoment_four_zero_mean]; simp
/-- Concrete inhabited $2 \times 2$ SND Gaussian matrix counterexample ($\Sigma_1 = I_2,
\Sigma_2 = I_2$, both positive definite) witnessing `printedFourFactorSum 1 1 ≠ M_4[X]`. -/
theorem matBoxMoment_four_printedSum_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Matrix (Fin 2) (Fin 2) ℝ),
      let Sigma₁ : Matrix (Fin 2) (Fin 2) ℝ := 1; let Sigma₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
      Sigma₁.PosDef ∧ Sigma₂.PosDef ∧ IsMatrixGaussian X 0 Sigma₁ Sigma₂ P ∧
        printedFourFactorSum Sigma₁ Sigma₂ ![0, 0, 1, 1, 0, 0, 1, 1] = 0 ∧
        matBoxMoment 4 X P ![(0, 0), (1, 1), (0, 0), (1, 1)] = 1 ∧
        printedFourFactorSum Sigma₁ Sigma₂ ![0, 0, 1, 1, 0, 0, 1, 1] ≠
          matBoxMoment 4 X P ![(0, 0), (1, 1), (0, 0), (1, 1)] := by
  obtain ⟨Ω, mΩ, P, hP, X, _, hXSND⟩ := exists_isSNDMatrix (Fin 2) (Fin 2)
  have hX : IsMatrixGaussian X 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 P :=
    isMatrixGaussian_zero_one_one_iff.mpr hXSND
  refine ⟨Ω, mΩ, P, hP, X, Matrix.PosDef.one, Matrix.PosDef.one, hX,
    eval_printedFourFactorSum_snd, ?_, hX.printedFourFactorSum_ne_matBoxMoment_four⟩
  rw [hX.matBoxMoment_four_zero_mean]; simp
end CenteredMatrixMoments

end Papers.arxiv_1908_01131
