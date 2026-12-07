module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changqing Xu, Kaijie Xu, "Random Tensors and their Normal Distributions", arXiv:1908.01131 (v3),
https://arxiv.org/abs/1908.01131. Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Gaussian Random Matrices

Formalizes the first part of Section 3 of Changqing Xu and Kaijie Xu, *Random Tensors and their
Normal Distributions* (`arXiv:1908.01131v3`), covering SND random vectors and matrices,
matrix-variate Gaussian distributions, affine transformations, Lebesgue probability densities,
characteristic functions, marginals, and submatrices in Lean under standard Lean axioms. Core
results are polymorphic over finite index types `ι₁`, `ι₂` (`Fin m × Fin n`, subsets `S₁ × S₂`,
and tensor mode matricizations).

## Main declarations

* `vecKron`, `norm_vecKron`, `vecKron_mem_sphere_one`, `matVec`, `matVecFin`, `inner_matVec`,
  `matVec_mul_mul_transpose`, `matCharFun`, `matCharFun_eq_expect`.
* `IsStdNormalVec`, `isStdNormalVec_iff_unit_inner`, `hasLaw_multivariateGaussian_iff_unit_inner`.
* `IsSNDMatrix`, `isSNDMatrix_iff_isStdNormalVec_matVec`, `isStdNormalVec_matVec_iff_iid_entries`,
  `IsSNDMatrix.hasLaw_bilinear_unit`, `isSNDMatrix_iff_frobenius_unit`, `matrixVolume`,
  `sndMatrixPDF`, `IsSNDMatrix.map_eq_withDensity`, `IsSNDMatrix.hasPDF`,
  `IsSNDMatrix.matCharFun_eq`.
* `IsMatrixGaussian`, `IsMatrixGaussian.affineTransform`, `IsMatrixGaussian.hasLaw_matRow`,
  `IsMatrixGaussian.hasLaw_matCol`, `IsMatrixGaussian.hasLaw_entry`,
  `isMatrixGaussian_iff_exists_snd`, `isMatrixGaussian_iff_forall_snd_map_eq`, `omegaQuad`,
  `gaussianMatrixPDF`, `IsMatrixGaussian.matCharFun_eq`, `IsMatrixGaussian.map_eq_withDensity`,
  `IsMatrixGaussian.hasPDF`, `IsMatrixGaussian.submatrixSet`, `IsMatrixGaussian.submatrixFin`.

## Source correspondence

* Section 3 intro (`main.tex` lines 576–593): `vecKron`, `matVec`, `matCharFun`, `IsSNDMatrix`.
* Lemma 3.1 (`main.tex` line 595): `isStdNormalVec_iff_unit_inner`,
  `hasLaw_multivariateGaussian_iff_unit_inner`.
* Lemma 3.2 (`main.tex` lines 601–630, Eq. (3.1)): `isSNDMatrix_iff_isStdNormalVec_matVec`,
  `isStdNormalVec_matVec_iff_iid_entries`, `IsSNDMatrix.hasLaw_bilinear_unit`,
  `isSNDMatrix_iff_frobenius_unit`, `brahmaguptaMatrix_not_isSNDMatrix`.
* Proposition 3.3 (`main.tex` lines 632–638): `sndMatrixPDF`, `IsSNDMatrix.map_eq_withDensity`,
  `IsSNDMatrix.hasPDF`, `IsSNDMatrix.matCharFun_eq`.
* Marginals & definition (Eqs. (3.2)–(3.4), `main.tex` lines 640–655, 698): `IsMatrixGaussian`,
  `posSemidef_kronecker`, `IsMatrixGaussian.hasLaw_matRow`, `IsMatrixGaussian.hasLaw_matCol`,
  `IsMatrixGaussian.hasLaw_entry`, `brahmaguptaMatrix_not_isMatrixGaussian`,
  `entry_variance_ne_sq_counterexample`.
* Lemma 3.4 (`main.tex` lines 659–662): `IsMatrixGaussian.affineTransform`.
* Lemma 3.5 (`main.tex` lines 664–671, Eq. (3.5)): `isMatrixGaussian_iff_exists_snd`,
  `IsMatrixGaussian.map_eq_snd_affine`, `isMatrixGaussian_iff_forall_snd_map_eq`,
  `isMatrixGaussian_iff_exists_snd_map_eq`.
* Corollary 3.6 (`main.tex` lines 672–692, Eqs. (3.6)–(3.9)): `omegaQuad`, `gaussianMatrixPDF`,
  `IsMatrixGaussian.matCharFun_eq`, `IsMatrixGaussian.map_eq_withDensity`,
  `IsMatrixGaussian.hasPDF`.
* Corollary 3.7 (`main.tex` lines 702–716, Eq. (3.10)): `submatrixSet`, `principalSubmatrixSet`,
  `IsMatrixGaussian.submatrixSet`, `submatrixFin`, `principalSubmatrixFin`,
  `IsMatrixGaussian.submatrixFin`.

## Formalization Notes

1. Lemma 3.2(4) (`main.tex` line 607, reading $\beta \in S^{n-1}$ as on line 623): rank-one unit
   bilinear normality $\alpha^\top X \beta \sim \mathcal{N}(0, 1)$ does not imply SND for
   $m, n \ge 2$ (`brahmaguptaMatrix_hasLaw_bilinear_unit`, `brahmaguptaMatrix_not_isSNDMatrix`);
   testing all $\mathrm{Tr}(A^\top A) = 1$ restores equivalence (`isSNDMatrix_iff_frobenius_unit`).
2. `main.tex` lines 640–655 & 698: row/column marginals (Eqs. (3.2)–(3.3)) do not imply joint
   vectorization Gaussianity (Eq. (3.4); `brahmaguptaMatrix_not_isMatrixGaussian`), so
   `IsMatrixGaussian` is defined via Eq. (3.4) (`[KR2005]`). Also $X_{ij}$ has variance
   $\sigma_{ii}^{(1)} \sigma_{jj}^{(2)}$ rather than $(\sigma_{ii}^{(1)} \sigma_{jj}^{(2)})^2$
   (`IsMatrixGaussian.hasLaw_entry`, `entry_variance_ne_sq_counterexample`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix WithLp Complex
open scoped ENNReal NNReal RealInnerProductSpace Kronecker MatrixOrder

namespace Papers.arxiv_1908_01131

/-! ### Kronecker product of vectors, column-stacking vectorization, and characteristic function -/

/-- Kronecker product of two Euclidean vectors, indexed by `ι₁ × ι₂`. -/
noncomputable def vecKron {ι₁ ι₂ : Type*} (α : EuclideanSpace ℝ ι₁)
    (β : EuclideanSpace ℝ ι₂) : EuclideanSpace ℝ (ι₁ × ι₂) :=
  toLp 2 (fun p ↦ α p.1 * β p.2)
theorem vecKron_def {ι₁ ι₂ : Type*} (α : EuclideanSpace ℝ ι₁) (β : EuclideanSpace ℝ ι₂) :
    vecKron α β = toLp 2 (fun p ↦ α p.1 * β p.2) := rfl

@[simp, grind =]
theorem vecKron_apply {ι₁ ι₂ : Type*} (α : EuclideanSpace ℝ ι₁) (β : EuclideanSpace ℝ ι₂)
    (p : ι₁ × ι₂) : vecKron α β p = α p.1 * β p.2 := rfl

/-- The Euclidean norm of the Kronecker product of two vectors equals the product of their norms. -/
@[simp] theorem norm_vecKron {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (α : EuclideanSpace ℝ ι₁) (β : EuclideanSpace ℝ ι₂) : ‖vecKron α β‖ = ‖α‖ * ‖β‖ := by
  have hsq : ‖vecKron α β‖ ^ 2 = (‖α‖ * ‖β‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- The Kronecker product of two Euclidean unit vectors lies on the unit sphere. -/
theorem vecKron_mem_sphere_one {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {α : EuclideanSpace ℝ ι₁} {β : EuclideanSpace ℝ ι₂}
    (hα : α ∈ Metric.sphere (0 : EuclideanSpace ℝ ι₁) 1)
    (hβ : β ∈ Metric.sphere (0 : EuclideanSpace ℝ ι₂) 1) :
    vecKron α β ∈ Metric.sphere (0 : EuclideanSpace ℝ (ι₁ × ι₂)) 1 := by
  rw [mem_sphere_zero_iff_norm] at hα hβ ⊢; rw [norm_vecKron, hα, hβ, mul_one]

/-- Inverse of column-stacking vectorization, reshaping `EuclideanSpace ℝ (ι₂ × ι₁)` into
`Matrix ι₁ ι₂ ℝ` via `fun i j ↦ v (j, i)`. -/
def matVecInv {ι₁ ι₂ : Type*} (v : EuclideanSpace ℝ (ι₂ × ι₁)) : Matrix ι₁ ι₂ ℝ :=
  Matrix.of (fun i j ↦ v (j, i))
theorem matVecInv_def {ι₁ ι₂ : Type*} (v : EuclideanSpace ℝ (ι₂ × ι₁)) :
    matVecInv v = Matrix.of (fun i j ↦ v (j, i)) := rfl

@[simp, grind =]
theorem matVecInv_apply {ι₁ ι₂ : Type*} (v : EuclideanSpace ℝ (ι₂ × ι₁)) (i : ι₁) (j : ι₂) :
    matVecInv v i j = v (j, i) := rfl
@[fun_prop] theorem measurable_matVecInv {ι₁ ι₂ : Type*} :
    Measurable (matVecInv (ι₁ := ι₁) (ι₂ := ι₂)) :=
  Matrix.measurable_iff.mpr fun i j ↦ by
    change Measurable (fun v : EuclideanSpace ℝ (ι₂ × ι₁) ↦ v (j, i)); fun_prop
private theorem aemeasurable_matrix_iff {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    [Countable ι₁] [Countable ι₂] {X : Ω → Matrix ι₁ ι₂ ℝ} {P : Measure Ω} :
    AEMeasurable X P ↔ ∀ i j, AEMeasurable (fun ω ↦ X ω i j) P :=
  ⟨fun h i j ↦ (Matrix.measurable_apply (i := i) (j := j)).comp_aemeasurable h, fun h ↦
    (Matrix.measurable_of ι₁ ι₂ ℝ).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ h i j)⟩

section MatVec

open scoped Matrix.Norms.Frobenius

/-- Column-stacking vectorization of a real `ι₁ × ι₂` matrix as a linear isometric equivalence
onto `EuclideanSpace ℝ (ι₂ × ι₁)` (equipped with the Frobenius norm on matrices). -/
noncomputable def matVec {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] :
    Matrix ι₁ ι₂ ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι₂ × ι₁) where
  toFun A := toLp 2 (fun p ↦ A p.2 p.1)
  invFun := matVecInv
  left_inv A := by ext i j; rfl
  right_inv v := by ext ⟨j, i⟩; rfl
  map_add' A B := by ext ⟨j, i⟩; simp
  map_smul' c A := by ext ⟨j, i⟩; simp
  norm_map' A := by
    have hsq : ‖(toLp 2 (fun p : ι₂ × ι₁ ↦ A p.2 p.1) : EuclideanSpace ℝ (ι₂ × ι₁))‖ ^ 2 =
        ‖A‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Matrix.frobenius_norm_def,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      rw [show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one,
        Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
@[simp, grind =] theorem matVec_symm_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (v : EuclideanSpace ℝ (ι₂ × ι₁)) (i : ι₁) (j : ι₂) : matVec.symm v i j = v (j, i) := rfl

/-- Flat column-stacking vectorization of an `m × n` real matrix into
`EuclideanSpace ℝ (Fin (m * n))`. -/
noncomputable def matVecFin {m n : ℕ} :
    Matrix (Fin m) (Fin n) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m * n)) :=
  matVec.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm n m))))

end MatVec

section BasicVec

variable {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂]
theorem matVec_def (A : Matrix ι₁ ι₂ ℝ) : matVec A = toLp 2 (fun p : ι₂ × ι₁ ↦ A p.2 p.1) := rfl

@[simp, grind =]
theorem matVec_apply (A : Matrix ι₁ ι₂ ℝ) (p : ι₂ × ι₁) : matVec A p = A p.2 p.1 := rfl
@[simp] theorem matVec_matVecInv (v : EuclideanSpace ℝ (ι₂ × ι₁)) : matVec (matVecInv v) = v := by
  ext ⟨j, i⟩; rfl
@[simp] theorem matVecInv_matVec (A : Matrix ι₁ ι₂ ℝ) : matVecInv (matVec A) = A := by
  ext i j; rfl
@[fun_prop] theorem measurable_matVec : Measurable (matVec (ι₁ := ι₁) (ι₂ := ι₂)) := by
  change Measurable ((toLp 2 : (ι₂ × ι₁ → ℝ) → EuclideanSpace ℝ (ι₂ × ι₁)) ∘
    fun A : Matrix ι₁ ι₂ ℝ ↦ fun p : ι₂ × ι₁ ↦ A p.2 p.1)
  exact (by fun_prop : Continuous (toLp 2 : (ι₂ × ι₁ → ℝ) → _)).measurable.comp
    (Measurable.of_eval fun _ ↦ Matrix.measurable_apply)

/-- Euclidean inner product of column-stacked matrices equals the Frobenius trace inner product. -/
theorem inner_matVec (T X : Matrix ι₁ ι₂ ℝ) : ⟪matVec T, matVec X⟫ = (Tᵀ * X).trace := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matVec_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Squared Euclidean norm of the vectorization of `T` equals `Tr(Tᵀ * T)`. -/
theorem norm_matVec_sq_eq_trace (T : Matrix ι₁ ι₂ ℝ) : ‖matVec T‖ ^ 2 = (Tᵀ * T).trace := by
  rw [← real_inner_self_eq_norm_sq, inner_matVec]

/-- Column-stacking identity `vec(B₁ * X * B₂ᵀ) = (B₂ ⊗ₖ B₁) vec(X)` for arbitrary rectangular
matrices. -/
theorem matVec_mul_mul_transpose {κ₁ κ₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    [Fintype κ₁] [Fintype κ₂] (B₁ : Matrix κ₁ ι₁ ℝ) (X : Matrix ι₁ ι₂ ℝ) (B₂ : Matrix κ₂ ι₂ ℝ) :
    matVec (B₁ * X * B₂ᵀ) = Matrix.toEuclideanLin (B₂ ⊗ₖ B₁) (matVec X) := by
  ext ⟨k₂, k₁⟩
  simp only [matVec_apply, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Square-matrix continuous linear map form of `matVec_mul_mul_transpose`. -/
theorem matVec_mul_mul_transpose_clm [DecidableEq ι₁] [DecidableEq ι₂]
    (B₁ : Matrix ι₁ ι₁ ℝ) (X : Matrix ι₁ ι₂ ℝ) (B₂ : Matrix ι₂ ι₂ ℝ) :
    matVec (B₁ * X * B₂ᵀ) = Matrix.toEuclideanCLM (𝕜 := ℝ) (B₂ ⊗ₖ B₁) (matVec X) :=
  matVec_mul_mul_transpose B₁ X B₂

/-- Inner product of `vecKron β α` with `matVec X` equals the bilinear form `αᵀ X β`. -/
theorem inner_vecKron_matVec (α : EuclideanSpace ℝ ι₁) (β : EuclideanSpace ℝ ι₂)
    (X : Matrix ι₁ ι₂ ℝ) : ⟪vecKron β α, matVec X⟫ = ∑ i : ι₁, ∑ j : ι₂, α i * X i j * β j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, vecKron_apply, matVec_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Characteristic function of a random matrix `X`, defined via its column-stacking
vectorization. -/
noncomputable def matCharFun (X : Ω → Matrix ι₁ ι₂ ℝ) (P : Measure Ω) (T : Matrix ι₁ ι₂ ℝ) : ℂ :=
  MeasureTheory.charFun (P.map (fun ω ↦ matVec (X ω))) (matVec T)
theorem matCharFun_def (X : Ω → Matrix ι₁ ι₂ ℝ) (P : Measure Ω) (T : Matrix ι₁ ι₂ ℝ) :
    matCharFun X P T = MeasureTheory.charFun (P.map (fun ω ↦ matVec (X ω))) (matVec T) := rfl

/-- Expectation formula `φ_X(T) = E[exp(i * Tr(Tᵀ * X))]` for the matrix characteristic
function. -/
theorem matCharFun_eq_expect {X : Ω → Matrix ι₁ ι₂ ℝ} {P : Measure Ω}
    (hX : AEMeasurable X P) (T : Matrix ι₁ ι₂ ℝ) :
    matCharFun X P T = ∫ ω, Complex.exp (↑((Tᵀ * X ω).trace) * Complex.I) ∂P := by
  have hm : AEMeasurable (fun ω ↦ matVec (X ω)) P := measurable_matVec.comp_aemeasurable hX
  rw [matCharFun_def, MeasureTheory.charFun_apply,
    integral_map hm (Measurable.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  dsimp only; rw [real_inner_comm, inner_matVec]

end BasicVec

/-! ### Standard normal random vectors and unit-sphere characterization -/

/-- A random vector in `EuclideanSpace ℝ ι` is standard normally distributed under `P` if its law
is `ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)`. -/
def IsStdNormalVec {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (X : Ω → EuclideanSpace ℝ ι) (P : Measure Ω) : Prop :=
  HasLaw X (stdGaussian (EuclideanSpace ℝ ι)) P
theorem isStdNormalVec_def {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (X : Ω → EuclideanSpace ℝ ι) (P : Measure Ω) :
    IsStdNormalVec X P = HasLaw X (stdGaussian (EuclideanSpace ℝ ι)) P := rfl
@[simp, grind =] theorem isStdNormalVec_iff {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (X : Ω → EuclideanSpace ℝ ι) (P : Measure Ω) :
    IsStdNormalVec X P ↔ HasLaw X (stdGaussian (EuclideanSpace ℝ ι)) P := Iff.rfl

/-- A random vector has multivariate Gaussian law `N(μ, S)` (for positive semidefinite `S`) if and
only if every unit-sphere projection `⟪α, X⟫` has univariate Gaussian law `N(⟪α, μ⟫, αᵀ S α)`. -/
theorem hasLaw_multivariateGaussian_iff_unit_inner {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : AEMeasurable X P)
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    HasLaw X (multivariateGaussian μ S) P ↔ ∀ α ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
        HasLaw (fun ω ↦ ⟪α, X ω⟫) (gaussianReal ⟪α, μ⟫ (α.ofLp ⬝ᵥ S *ᵥ α.ofLp).toNNReal) P := by
  constructor
  · intro hLaw α _hα
    let L : StrongDual ℝ (EuclideanSpace ℝ ι) := InnerProductSpace.toDual ℝ _ α
    have hmap : (multivariateGaussian μ S).map L =
        gaussianReal ⟪α, μ⟫ (α.ofLp ⬝ᵥ S *ᵥ α.ofLp).toNNReal := by
      apply Measure.ext_of_charFun
      ext u; rw [MeasureTheory.charFun_map_eq_charFunDual_smul, charFun_gaussianReal]
      have hchar := charFun_multivariateGaussian (μ := μ) hS (u • α)
      rw [charFun_eq_charFunDual_toDualMap] at hchar
      have hL : u • L = InnerProductSpace.toDualMap ℝ _ (u • α) := by
        ext x; simp [L, InnerProductSpace.toDualMap]
      rw [hL, hchar]
      have hnonneg : 0 ≤ α.ofLp ⬝ᵥ S *ᵥ α.ofLp := by
        simpa using hS.dotProduct_mulVec_nonneg α.ofLp
      simp only [real_inner_smul_left, Complex.ofReal_mul, Real.coe_toNNReal _ hnonneg]; congr 1
      have hquad : (u • α).ofLp ⬝ᵥ S *ᵥ (u • α).ofLp = (α.ofLp ⬝ᵥ S *ᵥ α.ofLp) * u ^ 2 := by
        change (u • α.ofLp) ⬝ᵥ S *ᵥ (u • α.ofLp) = _
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
      rw [hquad]; push_cast; ring
    exact (HasLaw.mk (aemeasurable := L.continuous.measurable.aemeasurable) hmap).fun_comp hLaw
  · intro hUnit
    refine ⟨hX, ?_⟩
    have hProb : IsProbabilityMeasure (P.map X) := (hasLaw_map hX).isProbabilityMeasure_iff.mp ‹_›
    apply Measure.ext_of_charFun (E := EuclideanSpace ℝ ι)
    ext t; rw [charFun_multivariateGaussian hS t]
    by_cases ht : t = 0
    · subst ht; simp
    · set r : ℝ := ‖t‖
      have hr : 0 < r := norm_pos_iff.mpr ht; have hr0 : r ≠ 0 := hr.ne'
      let α : EuclideanSpace ℝ ι := r⁻¹ • t
      have hα : α ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
          inv_mul_cancel₀ hr0]
      have hcf := congr_arg (fun m ↦ MeasureTheory.charFun m r) (hUnit α hα).map_eq
      dsimp only at hcf
      rw [MeasureTheory.charFun_apply_real,
        integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)),
        charFun_gaussianReal] at hcf
      have hlhs : MeasureTheory.charFun (P.map X) t =
          ∫ ω, Complex.exp (↑r * ↑⟪α, X ω⟫ * Complex.I) ∂P := by
        rw [MeasureTheory.charFun_apply,
          integral_map hX (Measurable.aestronglyMeasurable (by fun_prop))]
        refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
        dsimp only
        have hinner : r * ⟪α, X ω⟫ = ⟪X ω, t⟫ := by
          rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul, real_inner_comm]
        rw [← Complex.ofReal_mul, hinner]
      rw [hlhs, hcf]
      have hnonneg : 0 ≤ α.ofLp ⬝ᵥ S *ᵥ α.ofLp := by
        simpa using hS.dotProduct_mulVec_nonneg α.ofLp
      rw [Real.coe_toNNReal _ hnonneg]
      have hmean : r * ⟪α, μ⟫ = ⟪t, μ⟫ := by
        rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
      have hquad : (α.ofLp ⬝ᵥ S *ᵥ α.ofLp) * r ^ 2 = t.ofLp ⬝ᵥ S *ᵥ t.ofLp := by
        change ((r⁻¹ • t.ofLp) ⬝ᵥ S *ᵥ (r⁻¹ • t.ofLp)) * r ^ 2 = _
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        field_simp [hr0]
      rw [← Complex.ofReal_mul, hmean, ← Complex.ofReal_pow, ← Complex.ofReal_mul, hquad]

/-- A random vector in `EuclideanSpace ℝ ι` is standard normal if and only if its inner product
with every unit vector on `Metric.sphere 0 1` has law `N(0, 1)`. -/
theorem isStdNormalVec_iff_unit_inner {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι} (hX : AEMeasurable X P) :
    IsStdNormalVec X P ↔ ∀ α ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
        HasLaw (fun ω ↦ ⟪α, X ω⟫) (gaussianReal 0 1) P := by
  classical
  rw [isStdNormalVec_iff, ← multivariateGaussian_zero_one,
    hasLaw_multivariateGaussian_iff_unit_inner hX Matrix.PosSemidef.one]
  refine forall₂_congr fun α hα ↦ ?_
  rw [mem_sphere_zero_iff_norm] at hα
  have hdot : α.ofLp ⬝ᵥ α.ofLp = 1 := by
    have hsq : ‖α‖ ^ 2 = 1 := by rw [hα, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at hsq; simpa [dotProduct, sq] using hsq
  rw [Matrix.one_mulVec, hdot, inner_zero_right, Real.toNNReal_one]

/-! ### Standard normally distributed (SND) random matrices -/

/-- The `i`-th row of a matrix viewed in `EuclideanSpace ℝ ι₂`. -/
noncomputable def matRow {ι₁ ι₂ : Type*} (X : Matrix ι₁ ι₂ ℝ) (i : ι₁) : EuclideanSpace ℝ ι₂ :=
  toLp 2 (fun j ↦ X i j)
theorem matRow_def {ι₁ ι₂ : Type*} (X : Matrix ι₁ ι₂ ℝ) (i : ι₁) :
    matRow X i = toLp 2 (fun j ↦ X i j) := rfl
@[simp, grind =] theorem matRow_apply {ι₁ ι₂ : Type*} (X : Matrix ι₁ ι₂ ℝ) (i : ι₁) (j : ι₂) :
    matRow X i j = X i j := rfl

/-- The `j`-th column of a matrix viewed in `EuclideanSpace ℝ ι₁`. -/
noncomputable def matCol {ι₁ ι₂ : Type*} (X : Matrix ι₁ ι₂ ℝ) (j : ι₂) : EuclideanSpace ℝ ι₁ :=
  toLp 2 (fun i ↦ X i j)
theorem matCol_def {ι₁ ι₂ : Type*} (X : Matrix ι₁ ι₂ ℝ) (j : ι₂) :
    matCol X j = toLp 2 (fun i ↦ X i j) := rfl
@[simp, grind =] theorem matCol_apply {ι₁ ι₂ : Type*} (X : Matrix ι₁ ι₂ ℝ) (j : ι₂) (i : ι₁) :
    matCol X j i = X i j := rfl
@[fun_prop] theorem measurable_matRow {ι₁ ι₂ : Type*} [Countable ι₂] (i : ι₁) :
    Measurable (fun X : Matrix ι₁ ι₂ ℝ ↦ matRow X i) := by
  change Measurable ((toLp 2 : (ι₂ → ℝ) → EuclideanSpace ℝ ι₂) ∘
    fun X : Matrix ι₁ ι₂ ℝ ↦ fun j : ι₂ ↦ X i j)
  exact (by fun_prop : Continuous (toLp 2 : (ι₂ → ℝ) → _)).measurable.comp
    (Measurable.of_eval fun _ ↦ Matrix.measurable_apply)
@[fun_prop] theorem measurable_matCol {ι₁ ι₂ : Type*} [Countable ι₁] (j : ι₂) :
    Measurable (fun X : Matrix ι₁ ι₂ ℝ ↦ matCol X j) := by
  change Measurable ((toLp 2 : (ι₁ → ℝ) → EuclideanSpace ℝ ι₁) ∘
    fun X : Matrix ι₁ ι₂ ℝ ↦ fun i : ι₁ ↦ X i j)
  exact (by fun_prop : Continuous (toLp 2 : (ι₁ → ℝ) → _)).measurable.comp
    (Measurable.of_eval fun _ ↦ Matrix.measurable_apply)

section SNDMatrix

variable {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂]

/-- A random matrix `X` is standard normally distributed (SND) under `P` if its rows are
independent standard normal vectors and its columns are independent standard normal vectors. -/
def IsSNDMatrix (X : Ω → Matrix ι₁ ι₂ ℝ) (P : Measure Ω) : Prop :=
  (ProbabilityTheory.iIndepFun (fun i ω ↦ matRow (X ω) i) P ∧
    ∀ i : ι₁, IsStdNormalVec (fun ω ↦ matRow (X ω) i) P) ∧
  (ProbabilityTheory.iIndepFun (fun j ω ↦ matCol (X ω) j) P ∧
    ∀ j : ι₂, IsStdNormalVec (fun ω ↦ matCol (X ω) j) P)
theorem isSNDMatrix_def (X : Ω → Matrix ι₁ ι₂ ℝ) (P : Measure Ω) : IsSNDMatrix X P =
      ((ProbabilityTheory.iIndepFun (fun i ω ↦ matRow (X ω) i) P ∧
        ∀ i : ι₁, IsStdNormalVec (fun ω ↦ matRow (X ω) i) P) ∧
      (ProbabilityTheory.iIndepFun (fun j ω ↦ matCol (X ω) j) P ∧
        ∀ j : ι₂, IsStdNormalVec (fun ω ↦ matCol (X ω) j) P)) := rfl
@[simp, grind =] theorem isSNDMatrix_iff (X : Ω → Matrix ι₁ ι₂ ℝ) (P : Measure Ω) :
    IsSNDMatrix X P ↔ (ProbabilityTheory.iIndepFun (fun i ω ↦ matRow (X ω) i) P ∧
        ∀ i : ι₁, IsStdNormalVec (fun ω ↦ matRow (X ω) i) P) ∧
      (ProbabilityTheory.iIndepFun (fun j ω ↦ matCol (X ω) j) P ∧
        ∀ j : ι₂, IsStdNormalVec (fun ω ↦ matCol (X ω) j) P) := Iff.rfl
private theorem isProbabilityMeasure_of_iIndepFun {ι : Type*}
    {β : ι → Type*} {m : ∀ i, MeasurableSpace (β i)} {f : ∀ i, Ω → β i} {P : Measure Ω}
    (hf : ProbabilityTheory.iIndepFun f P) : IsProbabilityMeasure P :=
  ⟨by simpa using hf.meas_biInter (S := ∅) (s := fun _ ↦ Set.univ) (by simp)⟩
theorem IsSNDMatrix.isProbabilityMeasure {X : Ω → Matrix ι₁ ι₂ ℝ} {P : Measure Ω}
    (h : IsSNDMatrix X P) : IsProbabilityMeasure P :=
  isProbabilityMeasure_of_iIndepFun h.1.1
theorem IsSNDMatrix.aemeasurable {X : Ω → Matrix ι₁ ι₂ ℝ} {P : Measure Ω}
    (h : IsSNDMatrix X P) : AEMeasurable X P :=
  aemeasurable_matrix_iff.mpr fun i j ↦
    (by fun_prop : Measurable fun v : EuclideanSpace ℝ ι₂ ↦ v j).comp_aemeasurable
      (h.1.2 i).aemeasurable
private def curryPiEquiv (α β : Type*) : ((α × β) → ℝ) ≃ᵐ (α → β → ℝ) where
  toFun f i j := f (i, j)
  invFun g p := g p.1 p.2
  left_inv f := by ext ⟨i, j⟩; rfl
  right_inv g := by ext i j; rfl
  measurable_toFun := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    measurable_pi_apply (i, j)
  measurable_invFun := Measurable.of_eval fun p : α × β ↦
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
private def swapPiEquiv (α β : Type*) : ((α × β) → ℝ) ≃ᵐ ((β × α) → ℝ) where
  toFun f q := f (q.2, q.1)
  invFun g p := g (p.2, p.1)
  left_inv f := by ext ⟨i, j⟩; rfl
  right_inv g := by ext ⟨j, i⟩; rfl
  measurable_toFun := Measurable.of_eval fun q : β × α ↦ measurable_pi_apply (q.2, q.1)
  measurable_invFun := Measurable.of_eval fun p : α × β ↦ measurable_pi_apply (p.2, p.1)
private theorem measurePreserving_curryPiEquiv {α β : Type*} [Fintype α] [Fintype β]
    (ν : Measure ℝ) [SigmaFinite ν] : MeasurePreserving (curryPiEquiv α β)
      (Measure.pi fun _ : α × β ↦ ν) (Measure.pi fun _ : α ↦ Measure.pi fun _ : β ↦ ν) := by
  set e := (curryPiEquiv α β).symm
  refine MeasurePreserving.symm e ⟨e.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  rw [e.map_apply]; have hpre : e ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : α ↦ Set.univ.pi (fun j : β ↦ s (i, j))) := by
    ext g; simp [e, curryPiEquiv]
  rw [hpre, Measure.pi_pi]; simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : α × β ↦ ν (s p))).symm
private theorem measurePreserving_swapPiEquiv {α β : Type*} [Fintype α] [Fintype β]
    (ν : Measure ℝ) [SigmaFinite ν] : MeasurePreserving (swapPiEquiv α β)
      (Measure.pi fun _ : α × β ↦ ν) (Measure.pi fun _ : β × α ↦ ν) := by
  set e := (swapPiEquiv α β).symm
  refine MeasurePreserving.symm e ⟨e.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  rw [e.map_apply]
  have hpre : e ⁻¹' Set.univ.pi s = Set.univ.pi (fun q : β × α ↦ s (q.2, q.1)) := by
    ext g; simp only [Set.mem_preimage, Set.mem_univ_pi, e, swapPiEquiv, MeasurableEquiv.symm_mk,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk, Prod.forall]
    exact ⟨fun h b a ↦ h a b, fun h a b ↦ h b a⟩
  rw [hpre, Measure.pi_pi]; exact Fintype.prod_equiv (Equiv.prodComm β α) _ _ fun _ ↦ rfl
private theorem map_ofLp_stdGaussian (ι : Type*) [Fintype ι] :
    (stdGaussian (EuclideanSpace ℝ ι)).map (ofLp (p := 2)) =
      Measure.pi (fun _ : ι ↦ gaussianReal 0 1) := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]; exact Measure.map_id

/-- Vectorization of a random matrix `X` is a standard normal vector if and only if all entries
`X i j` are independent and identically distributed `N(0, 1)` random variables. -/
theorem isStdNormalVec_matVec_iff_iid_entries {X : Ω → Matrix ι₁ ι₂ ℝ} {P : Measure Ω} :
    IsStdNormalVec (fun ω ↦ matVec (X ω)) P ↔
      ProbabilityTheory.iIndepFun (fun (p : ι₁ × ι₂) ω ↦ X ω p.1 p.2) P ∧
        ∀ p : ι₁ × ι₂, HasLaw (fun ω ↦ X ω p.1 p.2) (gaussianReal 0 1) P := by
  have hmp_swap := measurePreserving_swapPiEquiv (α := ι₂) (β := ι₁) (gaussianReal 0 1)
  constructor
  · intro hVec
    have hProb : IsProbabilityMeasure P := hVec.isProbabilityMeasure
    have hOfLp : HasLaw (fun ω ↦ (matVec (X ω)).ofLp)
        (Measure.pi fun _ : ι₂ × ι₁ ↦ gaussianReal 0 1) P :=
      (HasLaw.mk (aemeasurable := (by fun_prop : Measurable (ofLp (p := 2)
        (V := ∀ _ : ι₂ × ι₁, ℝ))).aemeasurable) (map_ofLp_stdGaussian (ι₂ × ι₁))).fun_comp hVec
    have hPi : HasLaw (fun ω (p : ι₁ × ι₂) ↦ X ω p.1 p.2)
        (Measure.pi fun _ : ι₁ × ι₂ ↦ gaussianReal 0 1) P :=
      (hmp_swap.fun_comp_hasLaw hOfLp).congr (ae_of_all P fun _ ↦ rfl)
    have hMarg : ∀ p : ι₁ × ι₂, HasLaw (fun ω ↦ X ω p.1 p.2) (gaussianReal 0 1) P := fun p ↦
      (measurePreserving_eval (fun _ : ι₁ × ι₂ ↦ gaussianReal 0 1) p).fun_comp_hasLaw hPi
    exact ⟨(iIndepFun_iff_hasLaw_pi_pi hMarg).mpr hPi, hMarg⟩
  · rintro ⟨hInd, hMarg⟩
    have hProb : IsProbabilityMeasure P := isProbabilityMeasure_of_iIndepFun hInd
    have hPi : HasLaw (fun ω (p : ι₁ × ι₂) ↦ X ω p.1 p.2)
        (Measure.pi fun _ : ι₁ × ι₂ ↦ gaussianReal 0 1) P := hInd.hasLaw_pi hMarg
    have hSwap : HasLaw (fun ω (q : ι₂ × ι₁) ↦ X ω q.2 q.1)
        (Measure.pi fun _ : ι₂ × ι₁ ↦ gaussianReal 0 1) P :=
      ((measurePreserving_swapPiEquiv (α := ι₁) (β := ι₂) (gaussianReal 0 1)).fun_comp_hasLaw
        hPi).congr (ae_of_all P fun _ ↦ rfl)
    have hToLp : MeasurePreserving (toLp 2 : ((ι₂ × ι₁) → ℝ) → EuclideanSpace ℝ (ι₂ × ι₁))
        (Measure.pi fun _ : ι₂ × ι₁ ↦ gaussianReal 0 1)
        (stdGaussian (EuclideanSpace ℝ (ι₂ × ι₁))) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
    exact hToLp.fun_comp_hasLaw hSwap
private theorem iIndepFun_rows_iff_hasLaw_nestedPi {X : Ω → Matrix ι₁ ι₂ ℝ} {P : Measure Ω} :
    (ProbabilityTheory.iIndepFun (fun i ω ↦ matRow (X ω) i) P ∧
      ∀ i : ι₁, IsStdNormalVec (fun ω ↦ matRow (X ω) i) P) ↔
      HasLaw (fun ω (i : ι₁) (j : ι₂) ↦ X ω i j)
        (Measure.pi fun _ : ι₁ ↦ Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) P := by
  have hToLp : MeasurePreserving (toLp 2 : (ι₂ → ℝ) → EuclideanSpace ℝ ι₂)
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ ι₂)) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hOfLp : MeasurePreserving (ofLp (p := 2) : EuclideanSpace ℝ ι₂ → (ι₂ → ℝ))
      (stdGaussian (EuclideanSpace ℝ ι₂)) (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) :=
    ⟨by fun_prop, map_ofLp_stdGaussian ι₂⟩
  constructor
  · rintro ⟨hInd, hMarg⟩
    have hProb : IsProbabilityMeasure P := isProbabilityMeasure_of_iIndepFun hInd
    have hRowPi : ∀ i : ι₁,
        HasLaw (fun ω (j : ι₂) ↦ X ω i j) (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) P :=
      fun i ↦ hOfLp.fun_comp_hasLaw (hMarg i)
    have hIndPi : ProbabilityTheory.iIndepFun (fun i ω (j : ι₂) ↦ X ω i j) P :=
      hInd.comp (fun _ ↦ ofLp (p := 2)) (fun _ ↦ by fun_prop)
    exact hIndPi.hasLaw_pi hRowPi
  · intro hLaw
    have hProb : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
    have hRowPi : ∀ i : ι₁,
        HasLaw (fun ω (j : ι₂) ↦ X ω i j) (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) P :=
      fun i ↦ (measurePreserving_eval _ i).fun_comp_hasLaw hLaw
    have hIndPi : ProbabilityTheory.iIndepFun (fun i ω (j : ι₂) ↦ X ω i j) P :=
      (iIndepFun_iff_hasLaw_pi_pi hRowPi).mpr hLaw
    exact ⟨hIndPi.comp (fun _ ↦ toLp 2) (fun _ ↦ by fun_prop),
      fun i ↦ hToLp.fun_comp_hasLaw (hRowPi i)⟩

/-- A random matrix `X` is SND if and only if its column-stacking vectorization `matVec X` is a
standard normal random vector. -/
theorem isSNDMatrix_iff_isStdNormalVec_matVec {X : Ω → Matrix ι₁ ι₂ ℝ} {P : Measure Ω} :
    IsSNDMatrix X P ↔ IsStdNormalVec (fun ω ↦ matVec (X ω)) P := by
  rw [isStdNormalVec_matVec_iff_iid_entries]
  have hCurry := measurePreserving_curryPiEquiv (α := ι₁) (β := ι₂) (gaussianReal 0 1)
  have hCurryT := measurePreserving_curryPiEquiv (α := ι₂) (β := ι₁) (gaussianReal 0 1)
  have hSwap := measurePreserving_swapPiEquiv (α := ι₁) (β := ι₂) (gaussianReal 0 1)
  constructor
  · intro hSND
    have hProb : IsProbabilityMeasure P := hSND.isProbabilityMeasure
    have hLawX := iIndepFun_rows_iff_hasLaw_nestedPi.mp hSND.1
    have hPi : HasLaw (fun ω (p : ι₁ × ι₂) ↦ X ω p.1 p.2)
        (Measure.pi fun _ : ι₁ × ι₂ ↦ gaussianReal 0 1) P :=
      (hCurry.symm.fun_comp_hasLaw hLawX).congr (ae_of_all P fun _ ↦ rfl)
    have hMarg : ∀ p : ι₁ × ι₂, HasLaw (fun ω ↦ X ω p.1 p.2) (gaussianReal 0 1) P := fun p ↦
      (measurePreserving_eval (fun _ : ι₁ × ι₂ ↦ gaussianReal 0 1) p).fun_comp_hasLaw hPi
    exact ⟨(iIndepFun_iff_hasLaw_pi_pi hMarg).mpr hPi, hMarg⟩
  · rintro ⟨hInd, hMarg⟩
    have hProb : IsProbabilityMeasure P := isProbabilityMeasure_of_iIndepFun hInd
    have hPi : HasLaw (fun ω (p : ι₁ × ι₂) ↦ X ω p.1 p.2)
        (Measure.pi fun _ : ι₁ × ι₂ ↦ gaussianReal 0 1) P := hInd.hasLaw_pi hMarg
    have hLawX : HasLaw (fun ω (i : ι₁) (j : ι₂) ↦ X ω i j)
        (Measure.pi fun _ : ι₁ ↦ Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) P :=
      (hCurry.fun_comp_hasLaw hPi).congr (ae_of_all P fun _ ↦ rfl)
    have hLawXT : HasLaw (fun ω (j : ι₂) (i : ι₁) ↦ (X ω)ᵀ j i)
        (Measure.pi fun _ : ι₂ ↦ Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) P :=
      ((hCurryT.comp hSwap).fun_comp_hasLaw hPi).congr (ae_of_all P fun _ ↦ rfl)
    exact ⟨iIndepFun_rows_iff_hasLaw_nestedPi.mpr hLawX,
      iIndepFun_rows_iff_hasLaw_nestedPi (X := fun ω ↦ (X ω)ᵀ).mpr hLawXT⟩

/-- Canonical existence of a measurable SND random matrix on a probability space. -/
theorem exists_isSNDMatrix.{u, v} (α : Type u) (β : Type v) [Fintype α] [Fintype β] :
    ∃ (Ω' : Type (max v u)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (Z : Ω' → Matrix α β ℝ), Measurable Z ∧ IsSNDMatrix Z P' := by
  refine ⟨EuclideanSpace ℝ (β × α), inferInstance,
    stdGaussian (EuclideanSpace ℝ (β × α)), inferInstance,
    matVecInv, measurable_matVecInv, ?_⟩
  rw [isSNDMatrix_iff_isStdNormalVec_matVec]; exact HasLaw.id

/-- For an SND random matrix `X`, every unit bilinear form `αᵀ X β` with `α ∈ S^{m-1}` and
`β ∈ S^{n-1}` has law `N(0, 1)`. -/
theorem IsSNDMatrix.hasLaw_bilinear_unit {X : Ω → Matrix ι₁ ι₂ ℝ} {P : Measure Ω}
    (h : IsSNDMatrix X P)
    {α : EuclideanSpace ℝ ι₁} (hα : α ∈ Metric.sphere (0 : EuclideanSpace ℝ ι₁) 1)
    {β : EuclideanSpace ℝ ι₂} (hβ : β ∈ Metric.sphere (0 : EuclideanSpace ℝ ι₂) 1) :
    HasLaw (fun ω ↦ ∑ i : ι₁, ∑ j : ι₂, α i * X ω i j * β j) (gaussianReal 0 1) P := by
  have hProb : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hVec : IsStdNormalVec (fun ω ↦ matVec (X ω)) P := isSNDMatrix_iff_isStdNormalVec_matVec.mp h
  have hγ : vecKron β α ∈ Metric.sphere (0 : EuclideanSpace ℝ (ι₂ × ι₁)) 1 :=
    vecKron_mem_sphere_one hβ hα
  have hInner := (isStdNormalVec_iff_unit_inner
    (X := fun ω ↦ matVec (X ω)) hVec.aemeasurable).mp hVec (vecKron β α) hγ
  exact hInner.congr (ae_of_all P fun ω ↦ (inner_vecKron_matVec α β (X ω)).symm)

/-- Repaired linear-functional characterization of SND random matrices: `X` is SND if and only if
`Tr(Aᵀ X) ~ N(0, 1)` for every matrix `A` of unit Frobenius norm (`Tr(Aᵀ A) = 1`). -/
theorem isSNDMatrix_iff_frobenius_unit {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Matrix ι₁ ι₂ ℝ} (hX : AEMeasurable X P) : IsSNDMatrix X P ↔
      ∀ A : Matrix ι₁ ι₂ ℝ, (Aᵀ * A).trace = 1 →
        HasLaw (fun ω ↦ (Aᵀ * X ω).trace) (gaussianReal 0 1) P := by
  have hm : AEMeasurable (fun ω ↦ matVec (X ω)) P := measurable_matVec.comp_aemeasurable hX
  rw [isSNDMatrix_iff_isStdNormalVec_matVec, isStdNormalVec_iff_unit_inner hm]
  constructor
  · intro h A hA
    have hnorm : matVec A ∈ Metric.sphere (0 : EuclideanSpace ℝ (ι₂ × ι₁)) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖matVec A‖ ^ 2 = 1 ^ 2 := by rw [norm_matVec_sq_eq_trace, hA, one_pow]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    exact (h (matVec A) hnorm).congr (ae_of_all P fun ω ↦ (inner_matVec A (X ω)).symm)
  · intro h γ hγ
    let A : Matrix ι₁ ι₂ ℝ := matVecInv γ; have hγA : matVec A = γ := matVec_matVecInv γ
    have hA : (Aᵀ * A).trace = 1 := by
      rw [← norm_matVec_sq_eq_trace, hγA]; rw [mem_sphere_zero_iff_norm] at hγ
      rw [hγ, one_pow]
    exact (h A hA).congr (ae_of_all P fun ω ↦ by dsimp only; rw [← inner_matVec, hγA])

end SNDMatrix

/-- Flat `Fin (m * n)` vectorization equivalence for SND random matrices. -/
theorem isSNDMatrix_iff_isStdNormalVec_matVecFin {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {X : Ω → Matrix (Fin m) (Fin n) ℝ} {P : Measure Ω} :
    IsSNDMatrix X P ↔ IsStdNormalVec (fun ω ↦ matVecFin (X ω)) P := by
  rw [isSNDMatrix_iff_isStdNormalVec_matVec]
  let e : EuclideanSpace ℝ (Fin n × Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m * n)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm n m)))
  have he : MeasurePreserving e (stdGaussian (EuclideanSpace ℝ (Fin n × Fin m)))
      (stdGaussian (EuclideanSpace ℝ (Fin (m * n)))) :=
    ⟨e.continuous.measurable, stdGaussian_map e⟩
  have he_symm : MeasurePreserving e.symm (stdGaussian (EuclideanSpace ℝ (Fin (m * n))))
      (stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))) :=
    ⟨e.symm.continuous.measurable, stdGaussian_map e.symm⟩
  exact ⟨fun h ↦ he.fun_comp_hasLaw h, fun h ↦
    (he_symm.fun_comp_hasLaw h).congr (ae_of_all P fun ω ↦ (e.symm_apply_apply _).symm)⟩

/-! ### Lebesgue probability density and characteristic function of SND matrices -/

/-- Entrywise Lebesgue measure on `Matrix α β ℝ`, defined as the pushforward of the product
Lebesgue measure on `α → β → ℝ` along `Matrix.ofMeasurableEquiv`. -/
noncomputable def matrixVolume (α β : Type*) [Fintype α] [Fintype β] : Measure (Matrix α β ℝ) :=
  (volume : Measure (α → β → ℝ)).map (Matrix.ofMeasurableEquiv α β ℝ)
theorem matrixVolume_def (α β : Type*) [Fintype α] [Fintype β] :
    matrixVolume α β = (volume : Measure (α → β → ℝ)).map (Matrix.ofMeasurableEquiv α β ℝ) := rfl

section SNDDensity

variable {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂]

/-- Probability density function `(2π)^(-mn/2) exp(-Tr(Tᵀ T) / 2)` of an SND random matrix. -/
noncomputable def sndMatrixPDF (T : Matrix ι₁ ι₂ ℝ) : ℝ :=
  (2 * Real.pi) ^ (- ((Fintype.card ι₁ * Fintype.card ι₂ : ℕ) : ℝ) / 2) *
    Real.exp (- (Tᵀ * T).trace / 2)
theorem sndMatrixPDF_def (T : Matrix ι₁ ι₂ ℝ) : sndMatrixPDF T =
      (2 * Real.pi) ^ (- ((Fintype.card ι₁ * Fintype.card ι₂ : ℕ) : ℝ) / 2) *
        Real.exp (- (Tᵀ * T).trace / 2) := rfl
theorem sndMatrixPDF_nonneg (T : Matrix ι₁ ι₂ ℝ) : 0 ≤ sndMatrixPDF T := by
  rw [sndMatrixPDF_def]; positivity
@[fun_prop] theorem measurable_sndMatrixPDF : Measurable (sndMatrixPDF (ι₁ := ι₁) (ι₂ := ι₂)) := by
  unfold sndMatrixPDF
  have htr : Measurable (fun T : Matrix ι₁ ι₂ ℝ ↦ (Tᵀ * T).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun i _ ↦ ?_
    exact Matrix.measurable_apply.mul Matrix.measurable_apply
  fun_prop
private theorem prod_gaussianPDFReal_eq_sndMatrixPDF (T : Matrix ι₁ ι₂ ℝ) :
    (∏ p : ι₁ × ι₂, gaussianPDFReal 0 1 (T p.1 p.2)) = sndMatrixPDF T := by
  have h1 : ∀ p : ι₁ × ι₂, gaussianPDFReal 0 1 (T p.1 p.2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (- (T p.1 p.2) ^ 2 / 2) := fun _ ↦ by
    simp [gaussianPDFReal]
  simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
    ← Real.exp_sum]
  rw [sndMatrixPDF_def]; congr 1
  · have h2pi : 0 < 2 * Real.pi := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi.le, ← Real.rpow_natCast, ← Real.rpow_mul h2pi.le]
    congr 1; ring
  · congr 1
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]; simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div, sq]
private theorem pi_gaussianReal_eq_withDensity (ι : Type*) [Fintype ι] :
    Measure.pi (fun _ : ι ↦ gaussianReal 0 1) = (volume : Measure (ι → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (∏ i : ι, gaussianPDFReal 0 1 (x i))) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (.univ_pi hs)]
  have hInt : Integrable (fun x : ι → ℝ ↦ ∏ i : ι, gaussianPDFReal 0 1 (x i)) volume := by
    rw [volume_pi]; exact Integrable.fintype_prod (fun _ ↦ integrable_gaussianPDFReal 0 1)
  have hNonneg : 0 ≤ᶠ[ae (volume : Measure (ι → ℝ))]
      fun x : ι → ℝ ↦ ∏ i : ι, gaussianPDFReal 0 1 (x i) :=
    ae_of_all _ fun x ↦ Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg 0 1 (x i)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt.restrict (ae_restrict_of_ae hNonneg),
    ← integral_indicator (.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun x : ι → ℝ ↦ ∏ i : ι, gaussianPDFReal 0 1 (x i)) =
      fun x : ι → ℝ ↦ ∏ i : ι, (s i).indicator (gaussianPDFReal 0 1) (x i) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦
        (Set.indicator_of_mem (hx i (Set.mem_univ i)) (gaussianPDFReal 0 1)).symm
    · rw [Set.indicator_of_notMem hx]
      rw [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [hind, integral_fintype_prod_volume_eq_prod, ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [integral_indicator (hs i), ← gaussianReal_apply_eq_integral 0 one_ne_zero (s i)]
  · exact fun i _ ↦ integral_nonneg fun y ↦
      Set.indicator_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg 0 1 _) y

/-- Pushforward law of an SND random matrix equals `matrixVolume` weighted by `sndMatrixPDF`. -/
theorem IsSNDMatrix.map_eq_withDensity {X : Ω → Matrix ι₁ ι₂ ℝ} {P : Measure Ω}
    (h : IsSNDMatrix X P) :
    P.map X = (matrixVolume ι₁ ι₂).withDensity (fun T ↦ ENNReal.ofReal (sndMatrixPDF T)) := by
  let e : ((ι₁ × ι₂) → ℝ) ≃ᵐ Matrix ι₁ ι₂ ℝ :=
    (curryPiEquiv ι₁ ι₂).trans (Matrix.ofMeasurableEquiv ι₁ ι₂ ℝ)
  have hLawPi := iIndepFun_rows_iff_hasLaw_nestedPi.mp h.1
  have hLawMat : HasLaw X ((Measure.pi fun _ : ι₁ × ι₂ ↦ gaussianReal 0 1).map e) P := by
    have h1 := (measurePreserving_curryPiEquiv (α := ι₁) (β := ι₂) (gaussianReal 0 1)).map_eq
    have h2 : HasLaw X
        ((Measure.pi fun _ : ι₁ ↦ Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1).map
          (Matrix.ofMeasurableEquiv ι₁ ι₂ ℝ)) P :=
      (HasLaw.mk (aemeasurable := (Matrix.ofMeasurableEquiv ι₁ ι₂ ℝ).measurable.aemeasurable)
        rfl).fun_comp hLawPi
    rwa [← h1, Measure.map_map (Matrix.ofMeasurableEquiv ι₁ ι₂ ℝ).measurable
      (curryPiEquiv ι₁ ι₂).measurable] at h2
  have hVol : (volume : Measure ((ι₁ × ι₂) → ℝ)).map e = matrixVolume ι₁ ι₂ := by
    rw [matrixVolume_def]
    have hv1 : (volume : Measure ((ι₁ × ι₂) → ℝ)) = Measure.pi (fun _ : ι₁ × ι₂ ↦ volume) :=
      volume_pi
    have hv2 : (volume : Measure (ι₁ → ι₂ → ℝ)) =
        Measure.pi (fun _ : ι₁ ↦ Measure.pi fun _ : ι₂ ↦ volume) := by
      simp_rw [volume_pi]
    rw [hv1, hv2, ← (measurePreserving_curryPiEquiv (α := ι₁) (β := ι₂)
      (volume : Measure ℝ)).map_eq,
      Measure.map_map (Matrix.ofMeasurableEquiv ι₁ ι₂ ℝ).measurable
        (curryPiEquiv ι₁ ι₂).measurable]
    rfl
  rw [hLawMat.map_eq, pi_gaussianReal_eq_withDensity (ι₁ × ι₂)]; ext s hs
  rw [e.map_apply s, withDensity_apply _ (hs.preimage e.measurable),
    withDensity_apply _ hs, ← hVol,
    setLIntegral_map hs (Measurable.ennreal_ofReal measurable_sndMatrixPDF) e.measurable]
  exact setLIntegral_congr_fun (hs.preimage e.measurable) fun f _ ↦
    congr_arg ENNReal.ofReal (prod_gaussianPDFReal_eq_sndMatrixPDF (e f))

/-- Every SND random matrix has a Lebesgue probability density (`MeasureTheory.HasPDF`). -/
theorem IsSNDMatrix.hasPDF {X : Ω → Matrix ι₁ ι₂ ℝ} {P : Measure Ω} (h : IsSNDMatrix X P) :
    HasPDF X P (matrixVolume ι₁ ι₂) :=
  hasPDF_of_map_eq_withDensity h.aemeasurable _
    (Measurable.ennreal_ofReal measurable_sndMatrixPDF).aemeasurable h.map_eq_withDensity

/-- Characteristic function `φ_X(T) = exp(-Tr(Tᵀ T) / 2)` of an SND random matrix. -/
theorem IsSNDMatrix.matCharFun_eq {X : Ω → Matrix ι₁ ι₂ ℝ} {P : Measure Ω}
    (h : IsSNDMatrix X P) (T : Matrix ι₁ ι₂ ℝ) :
    matCharFun X P T = Complex.exp (- ↑((Tᵀ * T).trace) / 2) := by
  have hVec := isSNDMatrix_iff_isStdNormalVec_matVec.mp h
  rw [matCharFun_def, hVec.map_eq, charFun_stdGaussian, ← norm_matVec_sq_eq_trace]; push_cast; rfl

end SNDDensity

/-! ### Brahmagupta–Fibonacci counterexample to rank-one unit bilinear sufficiency -/

/-- The `2 × 2` random matrix `![![z 0, z 1], ![-z 1, z 0]]` on `EuclideanSpace ℝ (Fin 2)` driven
by a `2`-dimensional standard Gaussian vector `z`. -/
def brahmaguptaMatrix (z : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![z 0, z 1], ![-z 1, z 0]]
theorem brahmaguptaMatrix_def (z : EuclideanSpace ℝ (Fin 2)) :
    brahmaguptaMatrix z = Matrix.of ![![z 0, z 1], ![-z 1, z 0]] := rfl
@[fun_prop] theorem measurable_brahmaguptaMatrix : Measurable brahmaguptaMatrix :=
  Matrix.measurable_iff.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [brahmaguptaMatrix] <;> fun_prop

/-- Every rank-one unit bilinear form `αᵀ X(z) β` (`α, β ∈ S¹`) of `brahmaguptaMatrix` has
standard normal distribution `N(0, 1)` under `stdGaussian (EuclideanSpace ℝ (Fin 2))`. -/
theorem brahmaguptaMatrix_hasLaw_bilinear_unit
    {α : EuclideanSpace ℝ (Fin 2)} (hα : α ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {β : EuclideanSpace ℝ (Fin 2)} (hβ : β ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    HasLaw (fun z ↦ ∑ i : Fin 2, ∑ j : Fin 2, α i * brahmaguptaMatrix z i j * β j)
      (gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  rw [mem_sphere_zero_iff_norm] at hα hβ
  have hαsq : α 0 ^ 2 + α 1 ^ 2 = 1 := by
    have h : ‖α‖ ^ 2 = 1 ^ 2 := by rw [hα]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at h
  have hβsq : β 0 ^ 2 + β 1 ^ 2 = 1 := by
    have h : ‖β‖ ^ 2 = 1 ^ 2 := by rw [hβ]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at h
  let u : EuclideanSpace ℝ (Fin 2) := toLp 2 ![α 0 * β 0 + α 1 * β 1, α 0 * β 1 - α 1 * β 0]
  have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have husq : ‖u‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc (α 0 * β 0 + α 1 * β 1) ^ 2 + (α 0 * β 1 - α 1 * β 0) ^ 2
        _ = (α 0 ^ 2 + α 1 ^ 2) * (β 0 ^ 2 + β 1 ^ 2) := by ring
        _ = 1 ^ 2 := by rw [hαsq, hβsq]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp husq
  have hStd : IsStdNormalVec (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) := HasLaw.id
  have hInner := (isStdNormalVec_iff_unit_inner measurable_id.aemeasurable).mp hStd u hu
  refine hInner.congr (ae_of_all _ fun z ↦ ?_)
  simp only [id_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    u, brahmaguptaMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- `brahmaguptaMatrix` is not an SND random matrix under
`stdGaussian (EuclideanSpace ℝ (Fin 2))`. -/
theorem brahmaguptaMatrix_not_isSNDMatrix :
    ¬ IsSNDMatrix brahmaguptaMatrix (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  intro hSND; have hcf1 := hSND.matCharFun_eq (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have htr1 : ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1).trace = 2 := by simp [Matrix.trace]
  rw [htr1] at hcf1
  have hcf2 := matCharFun_eq_expect (P := stdGaussian (EuclideanSpace ℝ (Fin 2)))
    measurable_brahmaguptaMatrix.aemeasurable (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have htrX : ∀ z : EuclideanSpace ℝ (Fin 2),
      ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * brahmaguptaMatrix z).trace = 2 * z 0 := fun z ↦ by
    simp [brahmaguptaMatrix, Matrix.trace, Fin.sum_univ_two]; ring
  simp_rw [htrX] at hcf2
  have hZ0 : HasLaw (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
    rw [← multivariateGaussian_zero_one]
    simpa using (measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 2))) Matrix.PosSemidef.one (i := (0 : Fin 2))).hasLaw
  have hcfZ0 : ∫ z : EuclideanSpace ℝ (Fin 2), Complex.exp (↑(2 * z 0) * Complex.I)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) = Complex.exp (-2) := by
    have hmap := congr_arg (fun m ↦ MeasureTheory.charFun m (2 : ℝ)) hZ0.map_eq
    dsimp only at hmap
    rw [MeasureTheory.charFun_apply_real,
      integral_map hZ0.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
      charFun_gaussianReal] at hmap
    norm_num at hmap; simpa [Complex.ofReal_mul] using hmap
  rw [hcf2] at hcf1; have hre := congr_arg Complex.re (hcfZ0.symm.trans hcf1)
  rw [show (-2 : ℂ) = ↑(-2 : ℝ) by norm_num, show (-↑(2 : ℝ) / (2 : ℂ)) = ↑(-1 : ℝ) by norm_num,
    Complex.exp_ofReal_re, Complex.exp_ofReal_re] at hre
  have hlin := Real.exp_injective hre; norm_num at hlin

/-! ### Matrix-variate Gaussian distributions, affine transformations, and marginals -/

/-- The Kronecker product `Sigma₂ ⊗ₖ Sigma₁` of two positive semidefinite matrices is positive
semidefinite. -/
theorem posSemidef_kronecker {ι₁ ι₂ : Type*}
    {Sigma₁ : Matrix ι₁ ι₁ ℝ} {Sigma₂ : Matrix ι₂ ι₂ ℝ}
    (h₁ : Sigma₁.PosSemidef) (h₂ : Sigma₂.PosSemidef) :
    (Sigma₂ ⊗ₖ Sigma₁).PosSemidef := h₂.kronecker h₁
private theorem quad_kronecker_eq_trace {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {Sigma₁ : Matrix ι₁ ι₁ ℝ} {Sigma₂ : Matrix ι₂ ι₂ ℝ}
    (h₂ : Sigma₂.PosSemidef) (T : Matrix ι₁ ι₂ ℝ) :
    (matVec T).ofLp ⬝ᵥ (Sigma₂ ⊗ₖ Sigma₁) *ᵥ (matVec T).ofLp =
      (Tᵀ * Sigma₁ * T * Sigma₂).trace := by
  classical
  have hSymm : Sigma₂ᵀ = Sigma₂ := by simpa using h₂.1.eq
  have hmv : (Sigma₂ ⊗ₖ Sigma₁) *ᵥ (matVec T).ofLp = (matVec (Sigma₁ * T * Sigma₂)).ofLp := by
    conv_rhs => rw [← hSymm]
    rw [matVec_mul_mul_transpose]; rfl
  rw [hmv]; have hdot : (matVec T).ofLp ⬝ᵥ (matVec (Sigma₁ * T * Sigma₂)).ofLp =
      ⟪matVec T, matVec (Sigma₁ * T * Sigma₂)⟫ := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [hdot, inner_matVec]; simp [Matrix.mul_assoc]

section MatrixGaussian

variable {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- A random matrix `X` follows the matrix-variate Gaussian distribution `N(M, Sigma₁, Sigma₂)`
under `P` if `Sigma₁` and `Sigma₂` are positive semidefinite and `matVec X` has multivariate
Gaussian law `N(matVec M, Sigma₂ ⊗ₖ Sigma₁)`. -/
def IsMatrixGaussian (X : Ω → Matrix ι₁ ι₂ ℝ) (M : Matrix ι₁ ι₂ ℝ)
    (Sigma₁ : Matrix ι₁ ι₁ ℝ) (Sigma₂ : Matrix ι₂ ι₂ ℝ) (P : Measure Ω) : Prop :=
  Sigma₁.PosSemidef ∧ Sigma₂.PosSemidef ∧
    HasLaw (fun ω ↦ matVec (X ω)) (multivariateGaussian (matVec M) (Sigma₂ ⊗ₖ Sigma₁)) P
theorem isMatrixGaussian_def (X : Ω → Matrix ι₁ ι₂ ℝ) (M : Matrix ι₁ ι₂ ℝ)
    (Sigma₁ : Matrix ι₁ ι₁ ℝ) (Sigma₂ : Matrix ι₂ ι₂ ℝ) (P : Measure Ω) :
    IsMatrixGaussian X M Sigma₁ Sigma₂ P = (Sigma₁.PosSemidef ∧ Sigma₂.PosSemidef ∧
        HasLaw (fun ω ↦ matVec (X ω)) (multivariateGaussian (matVec M) (Sigma₂ ⊗ₖ Sigma₁)) P) := rfl
@[simp, grind =] theorem isMatrixGaussian_iff (X : Ω → Matrix ι₁ ι₂ ℝ) (M : Matrix ι₁ ι₂ ℝ)
    (Sigma₁ : Matrix ι₁ ι₁ ℝ) (Sigma₂ : Matrix ι₂ ι₂ ℝ) (P : Measure Ω) :
    IsMatrixGaussian X M Sigma₁ Sigma₂ P ↔ Sigma₁.PosSemidef ∧ Sigma₂.PosSemidef ∧
        HasLaw (fun ω ↦ matVec (X ω)) (multivariateGaussian (matVec M) (Sigma₂ ⊗ₖ Sigma₁)) P :=
  Iff.rfl

variable {X : Ω → Matrix ι₁ ι₂ ℝ} {M : Matrix ι₁ ι₂ ℝ}
  {Sigma₁ : Matrix ι₁ ι₁ ℝ} {Sigma₂ : Matrix ι₂ ι₂ ℝ} {P : Measure Ω}

theorem IsMatrixGaussian.posSemidef_left (h : IsMatrixGaussian X M Sigma₁ Sigma₂ P) :
    Sigma₁.PosSemidef := h.1
theorem IsMatrixGaussian.posSemidef_right (h : IsMatrixGaussian X M Sigma₁ Sigma₂ P) :
    Sigma₂.PosSemidef := h.2.1
theorem IsMatrixGaussian.hasLaw_matVec (h : IsMatrixGaussian X M Sigma₁ Sigma₂ P) :
    HasLaw (fun ω ↦ matVec (X ω)) (multivariateGaussian (matVec M) (Sigma₂ ⊗ₖ Sigma₁)) P := h.2.2
theorem IsMatrixGaussian.isProbabilityMeasure (h : IsMatrixGaussian X M Sigma₁ Sigma₂ P) :
    IsProbabilityMeasure P := h.2.2.isProbabilityMeasure
theorem IsMatrixGaussian.aemeasurable (h : IsMatrixGaussian X M Sigma₁ Sigma₂ P) :
    AEMeasurable X P :=
  (measurable_matVecInv.comp_aemeasurable h.2.2.aemeasurable).congr
    (ae_of_all P fun ω ↦ (matVecInv_matVec (X ω)).symm)

/-- `IsMatrixGaussian` at `(0, 1, 1)` coincides with `IsSNDMatrix`. -/
theorem isMatrixGaussian_zero_one_one_iff :
    IsMatrixGaussian X 0 1 1 P ↔ IsSNDMatrix X P := by
  rw [isMatrixGaussian_iff, isSNDMatrix_iff_isStdNormalVec_matVec, isStdNormalVec_iff]
  have h0 : matVec (0 : Matrix ι₁ ι₂ ℝ) = 0 := by ext ⟨j, i⟩; simp
  rw [h0, Matrix.one_kronecker_one, multivariateGaussian_zero_one]; simp [Matrix.PosSemidef.one]

/-- Characteristic function `φ_X(T) = exp(i Tr(Tᵀ M) - Tr(Tᵀ Sigma₁ T Sigma₂) / 2)` of any
matrix-variate Gaussian random matrix `X ~ N(M, Sigma₁, Sigma₂)`. -/
theorem IsMatrixGaussian.matCharFun_eq (h : IsMatrixGaussian X M Sigma₁ Sigma₂ P)
    (T : Matrix ι₁ ι₂ ℝ) : matCharFun X P T =
      Complex.exp (↑((Tᵀ * M).trace) * Complex.I - ↑((Tᵀ * Sigma₁ * T * Sigma₂).trace) / 2) := by
  rw [matCharFun_def, h.2.2.map_eq,
    charFun_multivariateGaussian (posSemidef_kronecker h.1 h.2.1) (matVec T),
    inner_matVec, quad_kronecker_eq_trace h.2.1 T]

/-- Two-sided affine transformation of a Gaussian matrix: if `X ~ N(μ, Sigma₁, Sigma₂)`, then
`B₁ * X * B₂ᵀ + C ~ N(C + B₁ * μ * B₂ᵀ, B₁ * Sigma₁ * B₁ᵀ, B₂ * Sigma₂ * B₂ᵀ)`. -/
theorem IsMatrixGaussian.affineTransform {κ₁ κ₂ : Type*}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂] {μ : Matrix ι₁ ι₂ ℝ}
    (h : IsMatrixGaussian X μ Sigma₁ Sigma₂ P)
    (B₁ : Matrix κ₁ ι₁ ℝ) (B₂ : Matrix κ₂ ι₂ ℝ) (C : Matrix κ₁ κ₂ ℝ) :
    IsMatrixGaussian (fun ω ↦ B₁ * X ω * B₂ᵀ + C)
      (C + B₁ * μ * B₂ᵀ) (B₁ * Sigma₁ * B₁ᵀ) (B₂ * Sigma₂ * B₂ᵀ) P := by
  have hProb : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hX : AEMeasurable X P := h.aemeasurable
  have hB₁ : (B₁ * Sigma₁ * B₁ᵀ).PosSemidef := by simpa using h.1.mul_mul_conjTranspose_same B₁
  have hB₂ : (B₂ * Sigma₂ * B₂ᵀ).PosSemidef := by simpa using h.2.1.mul_mul_conjTranspose_same B₂
  have hY : AEMeasurable (fun ω ↦ B₁ * X ω * B₂ᵀ + C) P :=
    (by fun_prop : Continuous fun A : Matrix ι₁ ι₂ ℝ ↦ B₁ * A * B₂ᵀ + C).measurable
      |>.comp_aemeasurable hX
  refine ⟨hB₁, hB₂, measurable_matVec.comp_aemeasurable hY, ?_⟩
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ (κ₂ × κ₁))
  ext t; let T : Matrix κ₁ κ₂ ℝ := matVecInv t
  have ht : t = matVec T := (matVec_matVecInv t).symm
  rw [ht, charFun_multivariateGaussian (posSemidef_kronecker hB₁ hB₂) (matVec T),
    inner_matVec, quad_kronecker_eq_trace hB₂ T]
  change matCharFun (fun ω ↦ B₁ * X ω * B₂ᵀ + C) P T = _
  rw [matCharFun_eq_expect hY T]; have hexp : ∀ ω, (Tᵀ * (B₁ * X ω * B₂ᵀ + C)).trace =
      (Tᵀ * C).trace + ((B₁ᵀ * T * B₂)ᵀ * X ω).trace := fun ω ↦ by
    rw [Matrix.mul_add, Matrix.trace_add, add_comm, add_right_inj]
    calc (Tᵀ * (B₁ * X ω * B₂ᵀ)).trace
      _ = ((Tᵀ * B₁ * X ω) * B₂ᵀ).trace := by simp [Matrix.mul_assoc]
      _ = (B₂ᵀ * (Tᵀ * B₁ * X ω)).trace := Matrix.trace_mul_comm _ _
      _ = ((B₁ᵀ * T * B₂)ᵀ * X ω).trace := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
  simp_rw [hexp, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [integral_const_mul, ← matCharFun_eq_expect hX (B₁ᵀ * T * B₂), h.matCharFun_eq,
    ← Complex.exp_add]
  congr 1; have hmean : (Tᵀ * C).trace + ((B₁ᵀ * T * B₂)ᵀ * μ).trace =
      (Tᵀ * (C + B₁ * μ * B₂ᵀ)).trace := by
    rw [Matrix.mul_add, Matrix.trace_add, add_right_inj]
    calc ((B₁ᵀ * T * B₂)ᵀ * μ).trace
      _ = (B₂ᵀ * (Tᵀ * B₁ * μ)).trace := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((Tᵀ * B₁ * μ) * B₂ᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (Tᵀ * (B₁ * μ * B₂ᵀ)).trace := by simp [Matrix.mul_assoc]
  have hcov : ((B₁ᵀ * T * B₂)ᵀ * Sigma₁ * (B₁ᵀ * T * B₂) * Sigma₂).trace =
      (Tᵀ * (B₁ * Sigma₁ * B₁ᵀ) * T * (B₂ * Sigma₂ * B₂ᵀ)).trace := by
    calc ((B₁ᵀ * T * B₂)ᵀ * Sigma₁ * (B₁ᵀ * T * B₂) * Sigma₂).trace
      _ = (B₂ᵀ * (Tᵀ * B₁ * Sigma₁ * B₁ᵀ * T * B₂ * Sigma₂)).trace := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((Tᵀ * B₁ * Sigma₁ * B₁ᵀ * T * B₂ * Sigma₂) * B₂ᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (Tᵀ * (B₁ * Sigma₁ * B₁ᵀ) * T * (B₂ * Sigma₂ * B₂ᵀ)).trace := by simp [Matrix.mul_assoc]
  rw [← hmean, hcov]; push_cast; ring

/-- Transposing a Gaussian matrix `X ~ N(M, Sigma₁, Sigma₂)` yields `Xᵀ ~ N(Mᵀ, Sigma₂, Sigma₁)`. -/
theorem IsMatrixGaussian.transpose (h : IsMatrixGaussian X M Sigma₁ Sigma₂ P) :
    IsMatrixGaussian (fun ω ↦ (X ω)ᵀ) Mᵀ Sigma₂ Sigma₁ P := by
  have hProb : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hmT : Measurable (Matrix.transpose : Matrix ι₁ ι₂ ℝ → Matrix ι₂ ι₁ ℝ) :=
    Matrix.measurable_iff.mpr fun _ _ ↦ Matrix.measurable_apply
  have hXT : AEMeasurable (fun ω ↦ (X ω)ᵀ) P := hmT.comp_aemeasurable h.aemeasurable
  refine ⟨h.2.1, h.1, measurable_matVec.comp_aemeasurable hXT, ?_⟩
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ (ι₁ × ι₂))
  ext t; let T : Matrix ι₂ ι₁ ℝ := matVecInv t
  have ht : t = matVec T := (matVec_matVecInv t).symm
  rw [ht, charFun_multivariateGaussian (posSemidef_kronecker h.2.1 h.1) (matVec T),
    inner_matVec, quad_kronecker_eq_trace h.1 T]
  change matCharFun (fun ω ↦ (X ω)ᵀ) P T = _; rw [matCharFun_eq_expect hXT T]
  have htr1 : ∀ A : Matrix ι₁ ι₂ ℝ, (Tᵀ * Aᵀ).trace = ((Tᵀ)ᵀ * A).trace := fun A ↦ by
    rw [← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.transpose_transpose,
      Matrix.trace_mul_comm]
  simp_rw [htr1]; rw [← matCharFun_eq_expect h.aemeasurable Tᵀ, h.matCharFun_eq Tᵀ]
  have hSymm₁ : Sigma₁ᵀ = Sigma₁ := by simpa using h.1.1.eq
  have hSymm₂ : Sigma₂ᵀ = Sigma₂ := by simpa using h.2.1.1.eq
  have hcov : ((Tᵀ)ᵀ * Sigma₁ * Tᵀ * Sigma₂).trace = (Tᵀ * Sigma₂ * T * Sigma₁).trace := by
    calc ((Tᵀ)ᵀ * Sigma₁ * Tᵀ * Sigma₂).trace
      _ = ((T * Sigma₁ * Tᵀ * Sigma₂)ᵀ).trace := by
          rw [Matrix.transpose_transpose, ← Matrix.trace_transpose]
      _ = (Sigma₂ᵀ * (T * Sigma₁ᵀ * Tᵀ)).trace := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Sigma₂ * (T * Sigma₁ * Tᵀ)).trace := by rw [hSymm₁, hSymm₂]
      _ = ((T * Sigma₁ * Tᵀ) * Sigma₂).trace := Matrix.trace_mul_comm _ _
      _ = ((T * Sigma₁) * (Tᵀ * Sigma₂)).trace := by simp [Matrix.mul_assoc]
      _ = ((Tᵀ * Sigma₂) * (T * Sigma₁)).trace := Matrix.trace_mul_comm _ _
      _ = (Tᵀ * Sigma₂ * T * Sigma₁).trace := by simp [Matrix.mul_assoc]
  rw [hcov]

/-- Row marginal of a Gaussian matrix: if `X ~ N(M, Sigma₁, Sigma₂)`, then the `i`-th row
`matRow X i` has multivariate Gaussian law `N(matRow M i, Sigma₁ i i • Sigma₂)`. -/
theorem IsMatrixGaussian.hasLaw_matRow (h : IsMatrixGaussian X M Sigma₁ Sigma₂ P) (i : ι₁) :
    HasLaw (fun ω ↦ matRow (X ω) i)
      (multivariateGaussian (matRow M i) (Sigma₁ i i • Sigma₂)) P := by
  have hProb : IsProbabilityMeasure P := h.isProbabilityMeasure
  let B₁ : Matrix Unit ι₁ ℝ := Matrix.of (fun _ k ↦ if k = i then 1 else 0)
  have hAff := h.affineTransform B₁ (1 : Matrix ι₂ ι₂ ℝ) 0
  have hSmulPSD : (Sigma₁ i i • Sigma₂).PosSemidef := h.2.1.smul h.1.diag_nonneg
  have hRowMeas : AEMeasurable (fun ω ↦ matRow (X ω) i) P :=
    (measurable_matRow i).comp_aemeasurable h.aemeasurable
  refine ⟨hRowMeas, ?_⟩
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ ι₂)
  ext t; rw [charFun_multivariateGaussian hSmulPSD t]
  let T : Matrix Unit ι₂ ℝ := Matrix.of (fun _ j ↦ t j)
  have hcf := hAff.matCharFun_eq T; rw [matCharFun_eq_expect hAff.aemeasurable T] at hcf
  have hlhs : MeasureTheory.charFun (P.map (fun ω ↦ matRow (X ω) i)) t =
      ∫ ω, Complex.exp (↑((Tᵀ * (B₁ * X ω * (1 : Matrix ι₂ ι₂ ℝ)ᵀ + 0)).trace) * Complex.I) ∂P := by
    rw [MeasureTheory.charFun_apply,
      integral_map hRowMeas (Measurable.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp only
    have htr : ⟪matRow (X ω) i, t⟫ = (Tᵀ * (B₁ * X ω * (1 : Matrix ι₂ ι₂ ℝ)ᵀ + 0)).trace := by
      simp [PiLp.inner_apply, T, B₁, Matrix.trace, Matrix.mul_apply, mul_comm]
    rw [htr]
  rw [hlhs, hcf]; congr 1
  have hmean : (Tᵀ * (0 + B₁ * M * (1 : Matrix ι₂ ι₂ ℝ)ᵀ)).trace = ⟪t, matRow M i⟫ := by
    simp [PiLp.inner_apply, T, B₁, Matrix.trace, Matrix.mul_apply, mul_comm]
  have hSymm₂ : Sigma₂ᵀ = Sigma₂ := by simpa using h.2.1.1.eq
  have hcov : (Tᵀ * (B₁ * Sigma₁ * B₁ᵀ) * T * ((1 : Matrix ι₂ ι₂ ℝ) * Sigma₂ * 1ᵀ)).trace =
      t.ofLp ⬝ᵥ (Sigma₁ i i • Sigma₂) *ᵥ t.ofLp := by
    have hB₁S : B₁ * Sigma₁ * B₁ᵀ = (Sigma₁ i i) • (1 : Matrix Unit Unit ℝ) := by
      ext ⟨⟩ ⟨⟩; simp [B₁, Matrix.mul_apply]
    rw [hB₁S, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace,
      Fintype.univ_punit, Finset.sum_singleton, Matrix.diag_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, smul_eq_mul]
    simp only [T, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hjk : Sigma₂ k j = Sigma₂ j k := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hSymm₂ j) k
    rw [hjk]; ring
  rw [hmean, hcov]

/-- Column marginal of a Gaussian matrix: if `X ~ N(M, Sigma₁, Sigma₂)`, then the `j`-th column
`matCol X j` has multivariate Gaussian law `N(matCol M j, Sigma₂ j j • Sigma₁)`. -/
theorem IsMatrixGaussian.hasLaw_matCol (h : IsMatrixGaussian X M Sigma₁ Sigma₂ P) (j : ι₂) :
    HasLaw (fun ω ↦ matCol (X ω) j) (multivariateGaussian (matCol M j) (Sigma₂ j j • Sigma₁)) P :=
  h.transpose.hasLaw_matRow j

/-- Entry marginal of a Gaussian matrix: if `X ~ N(M, Sigma₁, Sigma₂)`, then the `(i, j)` entry
`X i j` has univariate Gaussian law `N(M i j, Sigma₁ i i * Sigma₂ j j)`. -/
theorem IsMatrixGaussian.hasLaw_entry (h : IsMatrixGaussian X M Sigma₁ Sigma₂ P) (i : ι₁) (j : ι₂) :
    HasLaw (fun ω ↦ X ω i j) (gaussianReal (M i j) (Sigma₁ i i * Sigma₂ j j).toNNReal) P := by
  have hSmulPSD : (Sigma₁ i i • Sigma₂).PosSemidef := h.2.1.smul h.1.diag_nonneg
  exact (measurePreserving_eval_multivariateGaussian hSmulPSD (i := j)).fun_comp_hasLaw
    (h.hasLaw_matRow i)

end MatrixGaussian

/-! ### Counterexamples for row/column marginal insufficiency and entry variance squaring -/
private noncomputable def signedPerm2 (a b : ℝ) (hab : a ^ 2 = 1 ∧ b ^ 2 = 1)
    (swapIdx : Bool) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := if swapIdx then toLp 2 ![a * z 1, b * z 0] else toLp 2 ![a * z 0, b * z 1]
  invFun w := if swapIdx then toLp 2 ![b * w 1, a * w 0] else toLp 2 ![a * w 0, b * w 1]
  left_inv z := by
    have ha : ∀ x, a * (a * x) = x := fun x ↦ by rw [← mul_assoc, ← sq, hab.1, one_mul]
    have hb : ∀ x, b * (b * x) = x := fun x ↦ by rw [← mul_assoc, ← sq, hab.2, one_mul]
    rcases swapIdx with _ | _ <;> ext i <;> fin_cases i <;> simp [ha, hb]
  right_inv w := by
    have ha : ∀ x, a * (a * x) = x := fun x ↦ by rw [← mul_assoc, ← sq, hab.1, one_mul]
    have hb : ∀ x, b * (b * x) = x := fun x ↦ by rw [← mul_assoc, ← sq, hab.2, one_mul]
    rcases swapIdx with _ | _ <;> ext i <;> fin_cases i <;> simp [ha, hb]
  map_add' z w := by rcases swapIdx with _ | _ <;> ext i <;> fin_cases i <;> simp <;> ring
  map_smul' c z := by rcases swapIdx with _ | _ <;> ext i <;> fin_cases i <;> simp <;> ring
  norm_map' z := by
    have hsq : ‖(if swapIdx then (toLp 2 ![a * z 1, b * z 0] : EuclideanSpace ℝ (Fin 2))
        else toLp 2 ![a * z 0, b * z 1])‖ ^ 2 = ‖z‖ ^ 2 := by
      rcases swapIdx with _ | _ <;>
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two] <;>
        simp [mul_pow, hab.1, hab.2, add_comm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem hasLaw_signedPerm2 (a b : ℝ) (hab : a ^ 2 = 1 ∧ b ^ 2 = 1) (sw : Bool) :
    HasLaw (signedPerm2 a b hab sw) (stdGaussian (EuclideanSpace ℝ (Fin 2)))
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
  ⟨(signedPerm2 a b hab sw).continuous.measurable.aemeasurable, stdGaussian_map _⟩

/-- Every row of `brahmaguptaMatrix` has multivariate Gaussian law `N(0, I₂)`. -/
theorem brahmaguptaMatrix_hasLaw_matRow (i : Fin 2) :
    HasLaw (fun z ↦ matRow (brahmaguptaMatrix z) i)
      (multivariateGaussian (matRow 0 i) ((1 : Matrix (Fin 2) (Fin 2) ℝ) i i • 1))
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  have hRow0 : matRow (0 : Matrix (Fin 2) (Fin 2) ℝ) i = 0 := by ext j; simp
  have hCov : (1 : Matrix (Fin 2) (Fin 2) ℝ) i i • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    fin_cases i <;> simp
  rw [hRow0, hCov, multivariateGaussian_zero_one]; fin_cases i
  · exact (hasLaw_signedPerm2 1 1 (by norm_num) false).congr (ae_of_all _ fun z ↦ by
      ext j; fin_cases j <;> simp [signedPerm2, brahmaguptaMatrix])
  · exact (hasLaw_signedPerm2 (-1) 1 (by norm_num) true).congr (ae_of_all _ fun z ↦ by
      ext j; fin_cases j <;> simp [signedPerm2, brahmaguptaMatrix])

/-- Every column of `brahmaguptaMatrix` has multivariate Gaussian law `N(0, I₂)`. -/
theorem brahmaguptaMatrix_hasLaw_matCol (j : Fin 2) :
    HasLaw (fun z ↦ matCol (brahmaguptaMatrix z) j)
      (multivariateGaussian (matCol 0 j) ((1 : Matrix (Fin 2) (Fin 2) ℝ) j j • 1))
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  have hCol0 : matCol (0 : Matrix (Fin 2) (Fin 2) ℝ) j = 0 := by ext i; simp
  have hCov : (1 : Matrix (Fin 2) (Fin 2) ℝ) j j • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    fin_cases j <;> simp
  rw [hCol0, hCov, multivariateGaussian_zero_one]; fin_cases j
  · exact (hasLaw_signedPerm2 1 (-1) (by norm_num) false).congr (ae_of_all _ fun z ↦ by
      ext i; fin_cases i <;> simp [signedPerm2, brahmaguptaMatrix])
  · exact (hasLaw_signedPerm2 1 1 (by norm_num) true).congr (ae_of_all _ fun z ↦ by
      ext i; fin_cases i <;> simp [signedPerm2, brahmaguptaMatrix])

/-- Although `1 : Matrix (Fin 2) (Fin 2) ℝ` is positive definite and `brahmaguptaMatrix` satisfies
both the row marginal condition and the column marginal condition for `(0, 1, 1)`, it is not a
matrix-variate Gaussian `N(0, 1, 1)` random matrix. -/
theorem brahmaguptaMatrix_not_isMatrixGaussian : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      (∀ i : Fin 2, HasLaw (fun z ↦ matRow (brahmaguptaMatrix z) i)
        (multivariateGaussian (matRow 0 i) ((1 : Matrix (Fin 2) (Fin 2) ℝ) i i • 1))
        (stdGaussian (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ j : Fin 2, HasLaw (fun z ↦ matCol (brahmaguptaMatrix z) j)
        (multivariateGaussian (matCol 0 j) ((1 : Matrix (Fin 2) (Fin 2) ℝ) j j • 1))
        (stdGaussian (EuclideanSpace ℝ (Fin 2)))) ∧
      ¬ IsMatrixGaussian brahmaguptaMatrix 0 1 1 (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
  ⟨Matrix.PosDef.one, brahmaguptaMatrix_hasLaw_matRow, brahmaguptaMatrix_hasLaw_matCol,
    fun h ↦ brahmaguptaMatrix_not_isSNDMatrix (isMatrixGaussian_zero_one_one_iff.mp h)⟩

/-- Counterexample showing that for positive definite `Sigma₁ = 2 • I₂` and `Sigma₂ = 2 • I₂`, the
`(0, 0)` entry of `X ~ N(0, Sigma₁, Sigma₂)` has variance `Sigma₁ 0 0 * Sigma₂ 0 0 = 4`, not
`(Sigma₁ 0 0 * Sigma₂ 0 0)^2 = 16`. -/
theorem entry_variance_ne_sq_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Matrix (Fin 2) (Fin 2) ℝ) (Sigma₁ Sigma₂ : Matrix (Fin 2) (Fin 2) ℝ),
      Sigma₁.PosDef ∧ Sigma₂.PosDef ∧ IsMatrixGaussian X 0 Sigma₁ Sigma₂ P ∧
      ¬ HasLaw (fun ω ↦ X ω 0 0) (gaussianReal 0 ((Sigma₁ 0 0 * Sigma₂ 0 0) ^ 2).toNNReal) P := by
  obtain ⟨Ω, mΩ, P, hP, Z, _hZm, hZSND⟩ := exists_isSNDMatrix (Fin 2) (Fin 2)
  let A : Matrix (Fin 2) (Fin 2) ℝ := (Real.sqrt 2) • 1
  let S : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  have hSPD : S.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hAA : A * Aᵀ = S := by
    calc A * Aᵀ
      _ = (Real.sqrt 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (Real.sqrt 2 • 1)ᵀ := rfl
      _ = (Real.sqrt 2 * Real.sqrt 2) • 1 := by simp [smul_smul]
      _ = S := by rw [Real.mul_self_sqrt (by norm_num)]
  have hX : IsMatrixGaussian (fun ω ↦ A * Z ω * Aᵀ + 0) 0 S S P := by
    have h0 := (isMatrixGaussian_zero_one_one_iff.mpr hZSND).affineTransform A A 0
    simpa [hAA] using h0
  refine ⟨Ω, mΩ, P, hP, fun ω ↦ A * Z ω * Aᵀ + 0, S, S, hSPD, hSPD, hX, ?_⟩
  intro hBad; have hGood := hX.hasLaw_entry 0 0
  have heq : gaussianReal 0 (S 0 0 * S 0 0).toNNReal =
      gaussianReal 0 ((S 0 0 * S 0 0) ^ 2).toNNReal :=
    hGood.map_eq.symm.trans hBad.map_eq
  have hvar := congr_arg (fun m : Measure ℝ ↦ Var[id; m]) heq
  dsimp only [S] at hvar
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    variance_id_gaussianReal] at hvar
  norm_num at hvar

/-! ### Affine SND representation, density, characteristic function, and submatrices -/

universe u₁ u₂

section RepresentationAndDensity

variable {Ω : Type*} {ι₁ : Type u₁} {ι₂ : Type u₂} [MeasurableSpace Ω]
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  {X : Ω → Matrix ι₁ ι₂ ℝ} {M : Matrix ι₁ ι₂ ℝ}
  {Sigma₁ A₁ : Matrix ι₁ ι₁ ℝ} {Sigma₂ A₂ : Matrix ι₂ ι₂ ℝ} {P : Measure Ω}

/-- When `Sigma₁ = A₁ * A₁ᵀ` and `Sigma₂ = A₂ * A₂ᵀ` with nonsingular `A₁` and `A₂`, a random
matrix `X` is matrix-variate Gaussian `N(M, Sigma₁, Sigma₂)` on `(Ω, P)` if and only if
`X ω = A₁ * Z ω * A₂ᵀ + M` for an SND random matrix `Z` on `(Ω, P)`. -/
theorem isMatrixGaussian_iff_exists_snd (h₁ : Sigma₁ = A₁ * A₁ᵀ) (h₂ : Sigma₂ = A₂ * A₂ᵀ)
    (hA₁ : IsUnit A₁.det) (hA₂ : IsUnit A₂.det) : IsMatrixGaussian X M Sigma₁ Sigma₂ P ↔
      ∃ Z : Ω → Matrix ι₁ ι₂ ℝ, IsSNDMatrix Z P ∧ ∀ ω, X ω = A₁ * Z ω * A₂ᵀ + M := by
  constructor
  · intro hX
    let Z : Ω → Matrix ι₁ ι₂ ℝ := fun ω ↦ A₁⁻¹ * X ω * (A₂⁻¹)ᵀ + (- (A₁⁻¹ * M * (A₂⁻¹)ᵀ))
    have hZGauss := hX.affineTransform A₁⁻¹ A₂⁻¹ (- (A₁⁻¹ * M * (A₂⁻¹)ᵀ))
    have hc₁ : A₁⁻¹ * Sigma₁ * (A₁⁻¹)ᵀ = 1 := by
      rw [h₁]; calc A₁⁻¹ * (A₁ * A₁ᵀ) * (A₁⁻¹)ᵀ
        _ = (A₁⁻¹ * A₁) * (A₁⁻¹ * A₁)ᵀ := by simp [Matrix.mul_assoc, Matrix.transpose_mul]
        _ = 1 := by rw [Matrix.nonsing_inv_mul _ hA₁, Matrix.transpose_one, mul_one]
    have hc₂ : A₂⁻¹ * Sigma₂ * (A₂⁻¹)ᵀ = 1 := by
      rw [h₂]; calc A₂⁻¹ * (A₂ * A₂ᵀ) * (A₂⁻¹)ᵀ
        _ = (A₂⁻¹ * A₂) * (A₂⁻¹ * A₂)ᵀ := by simp [Matrix.mul_assoc, Matrix.transpose_mul]
        _ = 1 := by rw [Matrix.nonsing_inv_mul _ hA₂, Matrix.transpose_one, mul_one]
    rw [neg_add_cancel, hc₁, hc₂, isMatrixGaussian_zero_one_one_iff] at hZGauss
    refine ⟨Z, hZGauss, fun ω ↦ ?_⟩
    simp only [Z, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul]
    have hinv : ∀ B : Matrix ι₁ ι₂ ℝ, A₁ * (A₁⁻¹ * B * (A₂⁻¹)ᵀ) * A₂ᵀ = B := fun B ↦ by
      calc A₁ * (A₁⁻¹ * B * (A₂⁻¹)ᵀ) * A₂ᵀ
        _ = (A₁ * A₁⁻¹) * B * (A₂ * A₂⁻¹)ᵀ := by simp [Matrix.mul_assoc, Matrix.transpose_mul]
        _ = B := by rw [Matrix.mul_nonsing_inv _ hA₁, Matrix.mul_nonsing_inv _ hA₂,
                      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rw [hinv (X ω), hinv M, neg_add_cancel_right]
  · rintro ⟨Z, hZSND, hEq⟩
    have hAff := (isMatrixGaussian_zero_one_one_iff.mpr hZSND).affineTransform A₁ A₂ M
    rw [funext hEq, h₁, h₂]; simpa using hAff

/-- Any Gaussian matrix `X ~ N(M, A₁ * A₁ᵀ, A₂ * A₂ᵀ)` has the same law as `A₁ * Z * A₂ᵀ + M`
for every SND random matrix `Z` on any probability space `(Ω', P')`. -/
theorem IsMatrixGaussian.map_eq_snd_affine {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    (hGauss : IsMatrixGaussian X M Sigma₁ Sigma₂ P) (h₁ : Sigma₁ = A₁ * A₁ᵀ)
    (h₂ : Sigma₂ = A₂ * A₂ᵀ) (Z : Ω' → Matrix ι₁ ι₂ ℝ) (hZSND : IsSNDMatrix Z P') :
    P.map X = P'.map (fun ω' ↦ A₁ * Z ω' * A₂ᵀ + M) := by
  have hY : IsMatrixGaussian (fun ω' ↦ A₁ * Z ω' * A₂ᵀ + M) M Sigma₁ Sigma₂ P' := by
    have h0 := (isMatrixGaussian_zero_one_one_iff.mpr hZSND).affineTransform A₁ A₂ M
    rwa [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_one, Matrix.mul_one, ← h₁, ← h₂]
      at h0
  have hVecEq : (P.map X).map matVec = (P'.map (fun ω' ↦ A₁ * Z ω' * A₂ᵀ + M)).map matVec := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_matVec.aemeasurable hGauss.aemeasurable,
      AEMeasurable.map_map_of_aemeasurable measurable_matVec.aemeasurable hY.aemeasurable,
      Function.comp_def, Function.comp_def, hGauss.2.2.map_eq, hY.2.2.map_eq]
  have hInv : ∀ m : Measure (Matrix ι₁ ι₂ ℝ), (m.map matVec).map matVecInv = m := fun m ↦ by
    rw [Measure.map_map measurable_matVecInv measurable_matVec]
    change m.map id = m; exact Measure.map_id
  rw [← hInv (P.map X), hVecEq, hInv]

/-- Existential distributional form of the affine SND representation on some probability space. -/
theorem isMatrixGaussian_iff_exists_snd_map_eq (hX : AEMeasurable X P)
    (h₁ : Sigma₁ = A₁ * A₁ᵀ) (h₂ : Sigma₂ = A₂ * A₂ᵀ) : IsMatrixGaussian X M Sigma₁ Sigma₂ P ↔
      ∃ (Ω₀ : Type (max u₂ u₁)) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀)
        (_ : IsProbabilityMeasure P₀) (Z : Ω₀ → Matrix ι₁ ι₂ ℝ),
        IsSNDMatrix Z P₀ ∧ P.map X = P₀.map (fun ω₀ ↦ A₁ * Z ω₀ * A₂ᵀ + M) := by
  constructor
  · intro hGauss; obtain ⟨Ω₀, mΩ₀, P₀, hP₀, Z, _hZm, hZSND⟩ := exists_isSNDMatrix ι₁ ι₂
    exact ⟨Ω₀, mΩ₀, P₀, hP₀, Z, hZSND, hGauss.map_eq_snd_affine h₁ h₂ Z hZSND⟩
  · rintro ⟨Ω₀, mΩ₀, P₀, hP₀, Z, hZSND, hMap⟩
    have hPSD₁ : Sigma₁.PosSemidef := by
      rw [h₁]; simpa using Matrix.posSemidef_self_mul_conjTranspose A₁
    have hPSD₂ : Sigma₂.PosSemidef := by
      rw [h₂]; simpa using Matrix.posSemidef_self_mul_conjTranspose A₂
    have hY : IsMatrixGaussian (fun ω₀ ↦ A₁ * Z ω₀ * A₂ᵀ + M) M Sigma₁ Sigma₂ P₀ := by
      have h0 := (isMatrixGaussian_zero_one_one_iff.mpr hZSND).affineTransform A₁ A₂ M
      rwa [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_one, Matrix.mul_one, ← h₁, ← h₂]
        at h0
    refine ⟨hPSD₁, hPSD₂, measurable_matVec.comp_aemeasurable hX, ?_⟩
    have h1 := AEMeasurable.map_map_of_aemeasurable measurable_matVec.aemeasurable hX
    have h2 := AEMeasurable.map_map_of_aemeasurable measurable_matVec.aemeasurable hY.aemeasurable
    rw [Function.comp_def] at h1 h2; rw [← h1, hMap, h2, hY.2.2.map_eq]

/-- Distributional form of the affine SND representation: `X ~ N(M, Sigma₁, Sigma₂)` if and only if
for every SND random matrix `Z` on any probability space `(Ω', P')`, `X` has the same distribution
as `A₁ * Z * A₂ᵀ + M`. -/
theorem isMatrixGaussian_iff_forall_snd_map_eq (hX : AEMeasurable X P)
    (h₁ : Sigma₁ = A₁ * A₁ᵀ) (h₂ : Sigma₂ = A₂ * A₂ᵀ) : IsMatrixGaussian X M Sigma₁ Sigma₂ P ↔
      ∀ {Ω' : Type (max u₂ u₁)} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        (Z : Ω' → Matrix ι₁ ι₂ ℝ),
        IsSNDMatrix Z P' → P.map X = P'.map (fun ω' ↦ A₁ * Z ω' * A₂ᵀ + M) :=
  ⟨fun hGauss _ _ _ _ Z hZ ↦ hGauss.map_eq_snd_affine h₁ h₂ Z hZ, fun hAll ↦
    let ⟨Ω₀, m₀, P₀, hP₀, Z, _, hZ⟩ := exists_isSNDMatrix ι₁ ι₂
    (isMatrixGaussian_iff_exists_snd_map_eq hX h₁ h₂).mpr ⟨Ω₀, m₀, P₀, hP₀, Z, hZ, hAll Z hZ⟩⟩

/-- Mahalanobis trace quadratic form `ω_T = Tr[(T - M)ᵀ Sigma₁⁻¹ (T - M) Sigma₂⁻¹]`. -/
noncomputable def omegaQuad (M : Matrix ι₁ ι₂ ℝ) (Sigma₁ : Matrix ι₁ ι₁ ℝ)
    (Sigma₂ : Matrix ι₂ ι₂ ℝ) (T : Matrix ι₁ ι₂ ℝ) : ℝ :=
  ((T - M)ᵀ * Sigma₁⁻¹ * (T - M) * Sigma₂⁻¹).trace
theorem omegaQuad_def (M : Matrix ι₁ ι₂ ℝ) (Sigma₁ : Matrix ι₁ ι₁ ℝ) (Sigma₂ : Matrix ι₂ ι₂ ℝ)
    (T : Matrix ι₁ ι₂ ℝ) : omegaQuad M Sigma₁ Sigma₂ T =
      ((T - M)ᵀ * Sigma₁⁻¹ * (T - M) * Sigma₂⁻¹).trace := rfl
@[simp, grind =] theorem omegaQuad_apply (M : Matrix ι₁ ι₂ ℝ) (Sigma₁ : Matrix ι₁ ι₁ ℝ)
    (Sigma₂ : Matrix ι₂ ι₂ ℝ) (T : Matrix ι₁ ι₂ ℝ) : omegaQuad M Sigma₁ Sigma₂ T =
      ((T - M)ᵀ * Sigma₁⁻¹ * (T - M) * Sigma₂⁻¹).trace := rfl

/-- Probability density function of a nondegenerate matrix-variate Gaussian distribution. -/
noncomputable def gaussianMatrixPDF (M : Matrix ι₁ ι₂ ℝ) (Sigma₁ : Matrix ι₁ ι₁ ℝ)
    (Sigma₂ : Matrix ι₂ ι₂ ℝ) (T : Matrix ι₁ ι₂ ℝ) : ℝ :=
  (2 * Real.pi) ^ (- ((Fintype.card ι₁ * Fintype.card ι₂ : ℕ) : ℝ) / 2) *
    Sigma₁.det ^ (- (Fintype.card ι₂ : ℝ) / 2) * Sigma₂.det ^ (- (Fintype.card ι₁ : ℝ) / 2) *
    Real.exp (- omegaQuad M Sigma₁ Sigma₂ T / 2)
theorem gaussianMatrixPDF_def (M : Matrix ι₁ ι₂ ℝ) (Sigma₁ : Matrix ι₁ ι₁ ℝ)
    (Sigma₂ : Matrix ι₂ ι₂ ℝ) (T : Matrix ι₁ ι₂ ℝ) : gaussianMatrixPDF M Sigma₁ Sigma₂ T =
      (2 * Real.pi) ^ (- ((Fintype.card ι₁ * Fintype.card ι₂ : ℕ) : ℝ) / 2) *
        Sigma₁.det ^ (- (Fintype.card ι₂ : ℝ) / 2) * Sigma₂.det ^ (- (Fintype.card ι₁ : ℝ) / 2) *
        Real.exp (- omegaQuad M Sigma₁ Sigma₂ T / 2) := rfl
@[fun_prop] theorem measurable_gaussianMatrixPDF (M : Matrix ι₁ ι₂ ℝ)
    (Sigma₁ : Matrix ι₁ ι₁ ℝ) (Sigma₂ : Matrix ι₂ ι₂ ℝ) :
    Measurable (gaussianMatrixPDF M Sigma₁ Sigma₂) :=
  (by unfold gaussianMatrixPDF omegaQuad; fun_prop : Continuous _).measurable
private noncomputable def colStackPiEquiv (α β : Type*) : Matrix α β ℝ ≃ᵐ ((β × α) → ℝ) :=
  (Matrix.ofMeasurableEquiv α β ℝ).symm.trans ((curryPiEquiv α β).symm.trans (swapPiEquiv α β))
private theorem measurePreserving_colStackPiEquiv (α β : Type*) [Fintype α] [Fintype β] :
    MeasurePreserving (colStackPiEquiv α β) (matrixVolume α β)
      (volume : Measure ((β × α) → ℝ)) := by
  have hm1 : MeasurePreserving (Matrix.ofMeasurableEquiv α β ℝ).symm
      (matrixVolume α β) (volume : Measure (α → β → ℝ)) := by
    refine ⟨(Matrix.ofMeasurableEquiv α β ℝ).symm.measurable, ?_⟩
    rw [matrixVolume_def, Measure.map_map (Matrix.ofMeasurableEquiv α β ℝ).symm.measurable
      (Matrix.ofMeasurableEquiv α β ℝ).measurable]; simp
  have hv1 : (volume : Measure (α → β → ℝ)) =
      Measure.pi (fun _ : α ↦ Measure.pi fun _ : β ↦ (volume : Measure ℝ)) := by simp_rw [volume_pi]
  have hv2 : (volume : Measure ((β × α) → ℝ)) =
      Measure.pi (fun _ : β × α ↦ (volume : Measure ℝ)) := volume_pi
  have hm2 : MeasurePreserving ((curryPiEquiv α β).symm.trans (swapPiEquiv α β))
      (volume : Measure (α → β → ℝ)) (volume : Measure ((β × α) → ℝ)) := by
    rw [hv1, hv2]; exact (measurePreserving_swapPiEquiv (volume : Measure ℝ)).comp
      (measurePreserving_curryPiEquiv (volume : Measure ℝ)).symm
  exact hm2.comp hm1

/-- Genuine Lebesgue probability density of a matrix-variate Gaussian random matrix
`X ~ N(M, Sigma₁, Sigma₂)` with positive definite covariance factors `Sigma₁` and `Sigma₂`. -/
theorem IsMatrixGaussian.map_eq_withDensity (h : IsMatrixGaussian X M Sigma₁ Sigma₂ P)
    (h₁ : Sigma₁.PosDef) (h₂ : Sigma₂.PosDef) : P.map X = (matrixVolume ι₁ ι₂).withDensity
      (fun T ↦ ENNReal.ofReal (gaussianMatrixPDF M Sigma₁ Sigma₂ T)) := by
  let A₁ : Matrix ι₁ ι₁ ℝ := CFC.sqrt Sigma₁; let A₂ : Matrix ι₂ ι₂ ℝ := CFC.sqrt Sigma₂
  have hA₁Symm : A₁ᵀ = A₁ := by simpa using (CFC.sqrt_nonneg Sigma₁).posSemidef.1.eq
  have hA₂Symm : A₂ᵀ = A₂ := by simpa using (CFC.sqrt_nonneg Sigma₂).posSemidef.1.eq
  have hA₁Sq : A₁ * A₁ = Sigma₁ := CFC.sqrt_mul_sqrt_self Sigma₁ h₁.posSemidef.nonneg
  have hA₂Sq : A₂ * A₂ = Sigma₂ := CFC.sqrt_mul_sqrt_self Sigma₂ h₂.posSemidef.nonneg
  have hEq₁ : Sigma₁ = A₁ * A₁ᵀ := by rw [hA₁Symm, hA₁Sq]
  have hEq₂ : Sigma₂ = A₂ * A₂ᵀ := by rw [hA₂Symm, hA₂Sq]
  have hDet₁ : 0 < Sigma₁.det := h₁.det_pos; have hDet₂ : 0 < Sigma₂.det := h₂.det_pos
  have hDetA₁ : A₁.det = Real.sqrt Sigma₁.det := by simpa using h₁.posSemidef.det_sqrt
  have hDetA₂ : A₂.det = Real.sqrt Sigma₂.det := by simpa using h₂.posSemidef.det_sqrt
  have hDetA₁Pos : 0 < A₁.det := by rw [hDetA₁]; exact Real.sqrt_pos.mpr hDet₁
  have hDetA₂Pos : 0 < A₂.det := by rw [hDetA₂]; exact Real.sqrt_pos.mpr hDet₂
  have hUnitA₁ : IsUnit A₁.det := isUnit_iff_ne_zero.mpr hDetA₁Pos.ne'
  have hUnitA₂ : IsUnit A₂.det := isUnit_iff_ne_zero.mpr hDetA₂Pos.ne'
  obtain ⟨Z, hZSND, hXZ⟩ := (isMatrixGaussian_iff_exists_snd hEq₁ hEq₂ hUnitA₁ hUnitA₂).mp h
  let Φ : Matrix ι₁ ι₂ ℝ ≃ᵐ Matrix ι₁ ι₂ ℝ :=
    { toFun := fun W ↦ A₁ * W * A₂ᵀ + M
      invFun := fun T ↦ A₁⁻¹ * (T - M) * (A₂⁻¹)ᵀ
      left_inv := fun W ↦ by
        simp only [add_sub_cancel_right]
        calc A₁⁻¹ * (A₁ * W * A₂ᵀ) * (A₂⁻¹)ᵀ
          _ = (A₁⁻¹ * A₁) * W * (A₂⁻¹ * A₂)ᵀ := by simp [Matrix.mul_assoc, Matrix.transpose_mul]
          _ = W := by rw [Matrix.nonsing_inv_mul _ hUnitA₁, Matrix.nonsing_inv_mul _ hUnitA₂,
                        Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun T ↦ by
        calc A₁ * (A₁⁻¹ * (T - M) * (A₂⁻¹)ᵀ) * A₂ᵀ + M
          _ = (A₁ * A₁⁻¹) * (T - M) * (A₂ * A₂⁻¹)ᵀ + M := by
              simp [Matrix.mul_assoc, Matrix.transpose_mul]
          _ = T := by rw [Matrix.mul_nonsing_inv _ hUnitA₁, Matrix.mul_nonsing_inv _ hUnitA₂,
                        Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, sub_add_cancel]
      measurable_toFun :=
        (by fun_prop : Continuous (fun W : Matrix ι₁ ι₂ ℝ ↦ A₁ * W * A₂ᵀ + M)).measurable
      measurable_invFun :=
        (by fun_prop : Continuous (fun T : Matrix ι₁ ι₂ ℝ ↦ A₁⁻¹ * (T - M) * (A₂⁻¹)ᵀ)).measurable }
  have hXZ' : X = Φ ∘ Z := funext hXZ
  rw [hXZ', ← AEMeasurable.map_map_of_aemeasurable Φ.measurable.aemeasurable hZSND.aemeasurable,
    hZSND.map_eq_withDensity]
  let K : Matrix (ι₂ × ι₁) (ι₂ × ι₁) ℝ := A₂ ⊗ₖ A₁
  have hDetK : K.det = A₂.det ^ Fintype.card ι₁ * A₁.det ^ Fintype.card ι₂ :=
    Matrix.det_kronecker A₂ A₁
  have hDetKPos : 0 < K.det := by rw [hDetK]; positivity
  have hVolMap : (matrixVolume ι₁ ι₂).map Φ = ENNReal.ofReal (K.det)⁻¹ • (matrixVolume ι₁ ι₂) := by
    let e := colStackPiEquiv ι₁ ι₂; have he := measurePreserving_colStackPiEquiv ι₁ ι₂
    have hΦ_decomp : (Φ : Matrix ι₁ ι₂ ℝ → Matrix ι₁ ι₂ ℝ) =
        e.symm ∘ (fun v ↦ v + e M) ∘ Matrix.toLin' K ∘ e := by
      ext W i j
      have hmv : (A₁ * W * A₂ᵀ) i j = (K *ᵥ fun q : ι₂ × ι₁ ↦ W q.2 q.1) (j, i) := by
        simpa [K, Matrix.toLpLin_apply, matVec_def] using
          congr_arg (fun u : EuclideanSpace ℝ (ι₂ × ι₁) ↦ u (j, i))
            (matVec_mul_mul_transpose A₁ W A₂)
      simpa [Φ, e, colStackPiEquiv, curryPiEquiv, swapPiEquiv, Matrix.toLin'_apply] using hmv
    have hmLin : Measurable (Matrix.toLin' K) :=
      (LinearMap.continuous_on_pi (Matrix.toLin' K)).measurable
    have hmAdd : Measurable (fun v : (ι₂ × ι₁) → ℝ ↦ v + e M) := by fun_prop
    rw [hΦ_decomp, ← Measure.map_map e.symm.measurable (hmAdd.comp (hmLin.comp e.measurable)),
      ← Measure.map_map hmAdd (hmLin.comp e.measurable), ← Measure.map_map hmLin e.measurable,
      he.map_eq, Real.map_matrix_volume_pi_eq_smul_volume_pi hDetKPos.ne',
      Measure.map_smul, (measurePreserving_add_right volume (e M)).map_eq,
      Measure.map_smul, he.symm.map_eq, abs_of_pos (inv_pos.mpr hDetKPos)]
    · exact e.symm.measurable.aemeasurable
    · exact hmAdd.aemeasurable
  ext s hs
  rw [Φ.map_apply s, withDensity_apply _ (hs.preimage Φ.measurable), withDensity_apply _ hs]
  have hm_comp : Measurable (fun T ↦ ENNReal.ofReal (sndMatrixPDF (Φ.symm T))) :=
    (Measurable.ennreal_ofReal measurable_sndMatrixPDF).comp Φ.symm.measurable
  have hL : ∫⁻ W in Φ ⁻¹' s, ENNReal.ofReal (sndMatrixPDF W) ∂(matrixVolume ι₁ ι₂) =
      ∫⁻ T in s, ENNReal.ofReal (sndMatrixPDF (Φ.symm T)) ∂((matrixVolume ι₁ ι₂).map Φ) := by
    rw [setLIntegral_map hs hm_comp Φ.measurable]
    exact setLIntegral_congr_fun (hs.preimage Φ.measurable) fun W _ ↦
      congr_arg (fun U ↦ ENNReal.ofReal (sndMatrixPDF U)) (Φ.symm_apply_apply W).symm
  rw [hL, hVolMap, setLIntegral_smul_measure]; change ENNReal.ofReal (K.det)⁻¹ * _ = _
  rw [← lintegral_const_mul _ hm_comp]; refine setLIntegral_congr_fun hs fun T _ ↦ ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hDetKPos.le)]; congr 1
  have hDetFactor : (K.det)⁻¹ =
      Sigma₁.det ^ (- (Fintype.card ι₂ : ℝ) / 2) * Sigma₂.det ^ (- (Fintype.card ι₁ : ℝ) / 2) := by
    rw [hDetK, mul_inv, mul_comm, hDetA₁, hDetA₂]; congr 1
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hDet₁.le,
        ← Real.rpow_neg hDet₁.le]; congr 1; ring
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hDet₂.le,
        ← Real.rpow_neg hDet₂.le]; congr 1; ring
  have hTrace : ((Φ.symm T)ᵀ * Φ.symm T).trace = omegaQuad M Sigma₁ Sigma₂ T := by
    have hInvSymm₁ : (A₁⁻¹)ᵀ = A₁⁻¹ := by rw [Matrix.transpose_nonsing_inv, hA₁Symm]
    have hInvSymm₂ : (A₂⁻¹)ᵀ = A₂⁻¹ := by rw [Matrix.transpose_nonsing_inv, hA₂Symm]
    have hInvSq₁ : A₁⁻¹ * A₁⁻¹ = Sigma₁⁻¹ := by rw [← Matrix.mul_inv_rev, hA₁Sq]
    have hInvSq₂ : A₂⁻¹ * A₂⁻¹ = Sigma₂⁻¹ := by rw [← Matrix.mul_inv_rev, hA₂Sq]
    have hSymmT : Φ.symm T = A₁⁻¹ * (T - M) * A₂⁻¹ := by simp [Φ, hInvSymm₂]
    rw [hSymmT, omegaQuad_def]
    calc ((A₁⁻¹ * (T - M) * A₂⁻¹)ᵀ * (A₁⁻¹ * (T - M) * A₂⁻¹)).trace
      _ = (A₂⁻¹ * ((T - M)ᵀ * (A₁⁻¹ * A₁⁻¹) * (T - M) * A₂⁻¹)).trace := by
          simp [Matrix.transpose_mul, hInvSymm₁, hInvSymm₂, Matrix.mul_assoc]
      _ = ((T - M)ᵀ * (A₁⁻¹ * A₁⁻¹) * (T - M) * (A₂⁻¹ * A₂⁻¹)).trace := by
          rw [Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
      _ = ((T - M)ᵀ * Sigma₁⁻¹ * (T - M) * Sigma₂⁻¹).trace := by rw [hInvSq₁, hInvSq₂]
  rw [hDetFactor, sndMatrixPDF_def, hTrace, gaussianMatrixPDF_def]; ring

/-- Every matrix-variate Gaussian random matrix with positive definite covariance factors `Sigma₁`
and `Sigma₂` has a Lebesgue probability density (`MeasureTheory.HasPDF`). -/
theorem IsMatrixGaussian.hasPDF (h : IsMatrixGaussian X M Sigma₁ Sigma₂ P)
    (h₁ : Sigma₁.PosDef) (h₂ : Sigma₂.PosDef) : HasPDF X P (matrixVolume ι₁ ι₂) :=
  hasPDF_of_map_eq_withDensity h.aemeasurable _
    (Measurable.ennreal_ofReal (measurable_gaussianMatrixPDF M Sigma₁ Sigma₂)).aemeasurable
    (h.map_eq_withDensity h₁ h₂)

end RepresentationAndDensity

/-! ### Submatrices of Gaussian matrices -/

/-- Submatrix `A[S₁ | S₂]` obtained by restricting row indices to `S₁` and column indices to
`S₂`. -/
def submatrixSet {ι₁ ι₂ : Type*} (A : Matrix ι₁ ι₂ ℝ)
    (S₁ : Finset ι₁) (S₂ : Finset ι₂) : Matrix S₁ S₂ ℝ := A.submatrix Subtype.val Subtype.val
theorem submatrixSet_def {ι₁ ι₂ : Type*} (A : Matrix ι₁ ι₂ ℝ) (S₁ : Finset ι₁) (S₂ : Finset ι₂) :
    submatrixSet A S₁ S₂ = A.submatrix Subtype.val Subtype.val := rfl
@[simp, grind =] theorem submatrixSet_apply {ι₁ ι₂ : Type*} (A : Matrix ι₁ ι₂ ℝ)
    (S₁ : Finset ι₁) (S₂ : Finset ι₂) (i : S₁) (j : S₂) : submatrixSet A S₁ S₂ i j = A i.1 j.1 :=
  rfl

/-- Principal submatrix `A[S]` obtained by restricting both rows and columns to `S`. -/
def principalSubmatrixSet {ι : Type*} (A : Matrix ι ι ℝ) (S : Finset ι) : Matrix S S ℝ :=
  submatrixSet A S S
theorem principalSubmatrixSet_def {ι : Type*} (A : Matrix ι ι ℝ) (S : Finset ι) :
    principalSubmatrixSet A S = submatrixSet A S S := rfl
@[simp, grind =] theorem principalSubmatrixSet_apply {ι : Type*} (A : Matrix ι ι ℝ) (S : Finset ι)
    (i j : S) : principalSubmatrixSet A S i j = A i.1 j.1 := rfl

/-- Any submatrix `X[S₁ | S₂]` of a Gaussian matrix `X ~ N(μ, Sigma₁, Sigma₂)` is again Gaussian
with parameters `(μ[S₁ | S₂], Sigma₁[S₁], Sigma₂[S₂])`. -/
theorem IsMatrixGaussian.submatrixSet {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {X : Ω → Matrix ι₁ ι₂ ℝ} {μ : Matrix ι₁ ι₂ ℝ}
    {Sigma₁ : Matrix ι₁ ι₁ ℝ} {Sigma₂ : Matrix ι₂ ι₂ ℝ} {P : Measure Ω}
    (h : IsMatrixGaussian X μ Sigma₁ Sigma₂ P) (S₁ : Finset ι₁) (S₂ : Finset ι₂) :
    IsMatrixGaussian (fun ω ↦ Papers.arxiv_1908_01131.submatrixSet (X ω) S₁ S₂)
      (Papers.arxiv_1908_01131.submatrixSet μ S₁ S₂)
      (principalSubmatrixSet Sigma₁ S₁) (principalSubmatrixSet Sigma₂ S₂) P := by
  let P₁ : Matrix S₁ ι₁ ℝ := Matrix.of (fun i k ↦ if i.1 = k then 1 else 0)
  let P₂ : Matrix S₂ ι₂ ℝ := Matrix.of (fun j l ↦ if j.1 = l then 1 else 0)
  have hSub : ∀ A : Matrix ι₁ ι₂ ℝ,
      P₁ * A * P₂ᵀ = Papers.arxiv_1908_01131.submatrixSet A S₁ S₂ := fun A ↦ by
    ext i j; simp [P₁, P₂, Matrix.mul_apply]
  have hPrin₁ : P₁ * Sigma₁ * P₁ᵀ = principalSubmatrixSet Sigma₁ S₁ := by
    ext i i'; simp [P₁, Matrix.mul_apply]
  have hPrin₂ : P₂ * Sigma₂ * P₂ᵀ = principalSubmatrixSet Sigma₂ S₂ := by
    ext j j'; simp [P₂, Matrix.mul_apply]
  simpa [hSub, hPrin₁, hPrin₂] using h.affineTransform P₁ P₂ 0

/-- Ordered `Fin r₁ × Fin r₂` submatrix `A[S₁ | S₂]` using `Finset.orderEmbOfFin`. -/
def submatrixFin {ι₁ ι₂ : Type*} [LinearOrder ι₁] [LinearOrder ι₂] {r₁ r₂ : ℕ}
    (A : Matrix ι₁ ι₂ ℝ) (S₁ : Finset ι₁) (S₂ : Finset ι₂)
    (hS₁ : S₁.card = r₁) (hS₂ : S₂.card = r₂) : Matrix (Fin r₁) (Fin r₂) ℝ :=
  A.submatrix (S₁.orderEmbOfFin hS₁) (S₂.orderEmbOfFin hS₂)
theorem submatrixFin_def {ι₁ ι₂ : Type*} [LinearOrder ι₁] [LinearOrder ι₂] {r₁ r₂ : ℕ}
    (A : Matrix ι₁ ι₂ ℝ) (S₁ : Finset ι₁) (S₂ : Finset ι₂)
    (hS₁ : S₁.card = r₁) (hS₂ : S₂.card = r₂) : submatrixFin A S₁ S₂ hS₁ hS₂ =
      A.submatrix (S₁.orderEmbOfFin hS₁) (S₂.orderEmbOfFin hS₂) := rfl
@[simp, grind =] theorem submatrixFin_apply {ι₁ ι₂ : Type*} [LinearOrder ι₁] [LinearOrder ι₂]
    {r₁ r₂ : ℕ} (A : Matrix ι₁ ι₂ ℝ) (S₁ : Finset ι₁) (S₂ : Finset ι₂)
    (hS₁ : S₁.card = r₁) (hS₂ : S₂.card = r₂) (i : Fin r₁) (j : Fin r₂) :
    submatrixFin A S₁ S₂ hS₁ hS₂ i j = A (S₁.orderEmbOfFin hS₁ i) (S₂.orderEmbOfFin hS₂ j) := rfl

/-- Ordered `Fin r × Fin r` principal submatrix `A[S]`. -/
def principalSubmatrixFin {ι : Type*} [LinearOrder ι] {r : ℕ}
    (A : Matrix ι ι ℝ) (S : Finset ι) (hS : S.card = r) : Matrix (Fin r) (Fin r) ℝ :=
  submatrixFin A S S hS hS
theorem principalSubmatrixFin_def {ι : Type*} [LinearOrder ι] {r : ℕ}
    (A : Matrix ι ι ℝ) (S : Finset ι) (hS : S.card = r) :
    principalSubmatrixFin A S hS = submatrixFin A S S hS hS := rfl
@[simp, grind =] theorem principalSubmatrixFin_apply {ι : Type*} [LinearOrder ι] {r : ℕ}
    (A : Matrix ι ι ℝ) (S : Finset ι) (hS : S.card = r) (i j : Fin r) :
    principalSubmatrixFin A S hS i j = A (S.orderEmbOfFin hS i) (S.orderEmbOfFin hS j) := rfl

/-- Ordered `Fin r₁ × Fin r₂` version of submatrix Gaussianity. -/
theorem IsMatrixGaussian.submatrixFin {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    [Fintype ι₁] [LinearOrder ι₁] [Fintype ι₂] [LinearOrder ι₂] {r₁ r₂ : ℕ}
    {X : Ω → Matrix ι₁ ι₂ ℝ} {μ : Matrix ι₁ ι₂ ℝ}
    {Sigma₁ : Matrix ι₁ ι₁ ℝ} {Sigma₂ : Matrix ι₂ ι₂ ℝ} {P : Measure Ω}
    (h : IsMatrixGaussian X μ Sigma₁ Sigma₂ P)
    (S₁ : Finset ι₁) (S₂ : Finset ι₂) (hS₁ : S₁.card = r₁) (hS₂ : S₂.card = r₂) : IsMatrixGaussian
      (fun ω ↦ Papers.arxiv_1908_01131.submatrixFin (X ω) S₁ S₂ hS₁ hS₂)
      (Papers.arxiv_1908_01131.submatrixFin μ S₁ S₂ hS₁ hS₂)
      (principalSubmatrixFin Sigma₁ S₁ hS₁) (principalSubmatrixFin Sigma₂ S₂ hS₂) P := by
  let P₁ : Matrix (Fin r₁) ι₁ ℝ :=
    Matrix.of (fun i k ↦ if S₁.orderEmbOfFin hS₁ i = k then 1 else 0)
  let P₂ : Matrix (Fin r₂) ι₂ ℝ :=
    Matrix.of (fun j l ↦ if S₂.orderEmbOfFin hS₂ j = l then 1 else 0)
  have hSub : ∀ A : Matrix ι₁ ι₂ ℝ,
      P₁ * A * P₂ᵀ = Papers.arxiv_1908_01131.submatrixFin A S₁ S₂ hS₁ hS₂ := fun A ↦ by
    ext i j; simp [P₁, P₂, Matrix.mul_apply]
  have hPrin₁ : P₁ * Sigma₁ * P₁ᵀ = principalSubmatrixFin Sigma₁ S₁ hS₁ := by
    ext i i'; simp [P₁, Matrix.mul_apply]
  have hPrin₂ : P₂ * Sigma₂ * P₂ᵀ = principalSubmatrixFin Sigma₂ S₂ hS₂ := by
    ext j j'; simp [P₂, Matrix.mul_apply]
  simpa [hSub, hPrin₁, hPrin₂] using h.affineTransform P₁ P₂ 0

end Papers.arxiv_1908_01131
