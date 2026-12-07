module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Cao, Jianfeng Lu, "Tensorization of the
   strong data processing inequality for quantum chi-square divergences", arXiv:1904.06562 (v2),
   https://arxiv.org/abs/1904.06562v2, DOI: https://doi.org/10.22331/q-2019-10-28-199. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_06562.Comparison

import Papers.arxiv_1904_06562.KappaBounds

/-!
# Binary Tensorization of Quantum Chi-Square SDPI (`arXiv:1904.06562`)

Binary ($N = 2$) tensorization of the strong data processing inequality constant
$\eta_{\chi^2_{\kappa}}(\mathcal{E}_1 \otimes \mathcal{E}_2, \sigma_1 \otimes \sigma_2) =
\max(\eta_{\chi^2_{\kappa}}(\mathcal{E}_1, \sigma_1),
\eta_{\chi^2_{\kappa}}(\mathcal{E}_2, \sigma_2))$ from Yu Cao and Jianfeng Lu, *Tensorization of
the strong data processing inequality for quantum chi-square divergences* (`arXiv:1904.06562v2`,
§3, lines 958–1119):

## Main declarations

- `tensorMap_kronecker`, `tensorMap_id`, `tensorMap_comp`, `tensorMap_adjointMap`,
  `tensorMap_isQuantumChannel`, `isDensityMatrix_kronecker`, `tensorMap_partialTraceLeft`,
  `tensorMap_partialTraceRight`: calculus, adjoints, partial traces, and channel closure.
- `sdpiConst_tensorMap_ge_left`, `sdpiConst_tensorMap_ge_right`: lower bounds for
  $\eta_{\chi^2_{\kappa}}(\mathcal{E}_1 \otimes \mathcal{E}_2, \sigma_1 \otimes \sigma_2)$.
- `upsilonOp_half_tensorMap`, `re_hsInner_omegaOp_half_tensorMap_traceless`,
  `sdpiConst_tensorMap_half`: Case (i) binary tensorization for $\kappa = \kappa_{1/2}$.
- `tracelessKronSpan`, `tracelessKronSpan_def`, `mem_tracelessKronSpan_iff`,
  `hsInner_tensorMap_omegaOp_decomp`, `hsInner_omegaOp_decomp`, `tildeH_reduction`,
  `sdpiConst_tensorMap_eq_max_of_traceless`, `sdpiConst_tensorMap_qc`: reduction lemma
  `tildeH_reduction` and Case (ii) binary tensorization for $\kappa \ge \kappa_{1/2}$ and QC
  channels.

## Source correspondence

Cites `main.tex` (`arXiv:1904.06562v2`, §3 lines 958–1119):
- , :
  `sdpiConst_tensorMap_ge_left`, `sdpiConst_tensorMap_ge_right`, `sdpiConst_tensorMap_half`,
  `sdpiConst_tensorMap_qc`.
- , , :
  `hsInner_tensorMap_omegaOp_decomp`, `hsInner_omegaOp_decomp`.
- , :
  `tracelessKronSpan`, `mem_tracelessKronSpan_iff`, `tildeH_reduction`,
  `sdpiConst_tensorMap_eq_max_of_traceless`.
-  (binary $N = 2$ Case (i) and Case (ii)):
  `sdpiConst_tensorMap_half`, `sdpiConst_tensorMap_qc`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder Kronecker MatrixOrder InnerProductSpace

namespace Papers.arxiv_1904_06562

/-! ### 1. Binary `tensorMap` Calculus, Partial Traces, and Quantum Channels -/

section TensorMapCalculus

private lemma matrix_eq_sum_single_kronecker {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    (X : Matrix (m₁ × m₂) (m₁ × m₂) ℂ) :
    X = ∑ a : m₁, ∑ b : m₁, Matrix.single a b (1 : ℂ) ⊗ₖ X.submatrix (a, ·) (b, ·) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.sum_apply, kronecker_apply, Matrix.submatrix_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single_of_mem i₁ (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem j₁ (Finset.mem_univ _)]
    · simp
    · intro b _ hbj; simp [hbj]
  · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [hai]

private lemma sum_kronecker_left {l m n p ι : Type*} (s : Finset ι) (A : ι → Matrix l m ℂ)
    (B : Matrix n p ℂ) : (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, (A i ⊗ₖ B) := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.sum_apply, Finset.sum_mul]

/-- Binary tensor product evaluation on a Kronecker product:
`tensorMap T₁ T₂ (A₁ ⊗ₖ A₂) = T₁ A₁ ⊗ₖ T₂ A₂`. -/
theorem tensorMap_kronecker {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    (T₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ) (T₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)
    (A₁ : Matrix m₁ m₁ ℂ) (A₂ : Matrix m₂ m₂ ℂ) :
    tensorMap T₁ T₂ (A₁ ⊗ₖ A₂) = T₁ A₁ ⊗ₖ T₂ A₂ := by
  have hsub (a b : m₁) : (A₁ ⊗ₖ A₂).submatrix (a, ·) (b, ·) = A₁ a b • A₂ := by
    ext r s; simp [Matrix.submatrix_apply]
  rw [tensorMap_apply]
  simp_rw [hsub, map_smul, Matrix.kronecker_smul, ← Matrix.smul_kronecker, ← sum_kronecker_left,
    ← map_smul, ← map_sum, Matrix.smul_single, smul_eq_mul, mul_one, ← matrix_eq_sum_single A₁]

/-- Functoriality at identity: `tensorMap LinearMap.id LinearMap.id = LinearMap.id`. -/
theorem tensorMap_id {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] :
    tensorMap (LinearMap.id : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ)
      (LinearMap.id : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ) = LinearMap.id := by
  ext1 X; rw [tensorMap_apply]; exact (matrix_eq_sum_single_kronecker X).symm

/-- Functoriality under composition:
`(tensorMap E₁' E₂').comp (tensorMap E₁ E₂) = tensorMap (E₁'.comp E₁) (E₂'.comp E₂)`. -/
theorem tensorMap_comp {m₁ n₁ p₁ m₂ n₂ p₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype n₁] [DecidableEq n₁]
    (E₁' : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix p₁ p₁ ℂ) (E₂' : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix p₂ p₂ ℂ)
    (E₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ) (E₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) :
    (tensorMap E₁' E₂').comp (tensorMap E₁ E₂) = tensorMap (E₁'.comp E₁) (E₂'.comp E₂) := by
  ext1 X
  conv_lhs => rw [LinearMap.comp_apply, matrix_eq_sum_single_kronecker X]
  conv_rhs => rw [matrix_eq_sum_single_kronecker X]
  simp only [map_sum, tensorMap_kronecker, LinearMap.comp_apply]

private lemma single_prod_eq_kronecker {m₁ m₂ : Type*} [DecidableEq m₁] [DecidableEq m₂]
    (a₁ b₁ : m₁) (a₂ b₂ : m₂) :
    Matrix.single (a₁, a₂) (b₁, b₂) (1 : ℂ) =
      Matrix.single a₁ b₁ (1 : ℂ) ⊗ₖ Matrix.single a₂ b₂ (1 : ℂ) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [Matrix.single_apply, kronecker_apply]
  by_cases h1 : a₁ = i₁ <;> by_cases h2 : a₂ = i₂ <;>
    by_cases h3 : b₁ = j₁ <;> by_cases h4 : b₂ = j₂ <;> simp [h1, h2, h3, h4, Prod.ext_iff]

/-- Hilbert–Schmidt adjoint of a binary tensor product superoperator:
`Matrix.adjointMap (tensorMap E₁ E₂) = tensorMap (Matrix.adjointMap E₁) (Matrix.adjointMap E₂)`. -/
theorem tensorMap_adjointMap {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [DecidableEq m₂] [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
    (E₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ) (E₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) :
    Matrix.adjointMap (tensorMap E₁ E₂) =
      tensorMap (Matrix.adjointMap E₁) (Matrix.adjointMap E₂) := by
  ext1 P
  conv_lhs => rw [matrix_eq_sum_single_kronecker P]
  conv_rhs => rw [matrix_eq_sum_single_kronecker P]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [tensorMap_kronecker]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [Matrix.adjointMap_apply, kronecker_apply, Matrix.adjointMap_apply, Matrix.adjointMap_apply,
    single_prod_eq_kronecker, tensorMap_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker]

private def swapMatrixMap (p q : Type*) :
    Matrix (p × q) (p × q) ℂ →ₗ[ℂ] Matrix (q × p) (q × p) ℂ where
  toFun X := X.submatrix Prod.swap Prod.swap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma swapMatrixMap_apply {p q : Type*} (X : Matrix (p × q) (p × q) ℂ) :
    swapMatrixMap p q X = X.submatrix Prod.swap Prod.swap := rfl

private lemma idTensorMap_kronecker {r p q : Type*} (Φ : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ)
    (A : Matrix r r ℂ) (B : Matrix p p ℂ) : Matrix.idTensorMap r Φ (A ⊗ₖ B) = A ⊗ₖ Φ B := by
  ext ⟨i, r'⟩ ⟨j, s'⟩
  have hsub : (A ⊗ₖ B).submatrix (i, ·) (j, ·) = A i j • B := by
    ext u v; simp [Matrix.submatrix_apply]
  rw [Matrix.idTensorMap_apply, hsub, map_smul, kronecker_apply, Matrix.smul_apply, smul_eq_mul]

private lemma tensorMap_eq_comp_idTensorMap {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    (E₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ) (E₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) :
    tensorMap E₁ E₂ = (swapMatrixMap n₂ n₁).comp ((Matrix.idTensorMap n₂ E₁).comp
      ((swapMatrixMap m₁ n₂).comp (Matrix.idTensorMap m₁ E₂))) := by
  ext1 X
  conv_lhs => rw [matrix_eq_sum_single_kronecker X]
  conv_rhs => rw [matrix_eq_sum_single_kronecker X]
  simp only [map_sum, LinearMap.comp_apply, tensorMap_kronecker, idTensorMap_kronecker,
    swapMatrixMap_apply, Matrix.submatrix_swap_kronecker]

private lemma isCompletelyPositiveMap_comp {p q r : Type*}
    {Ψ : Matrix q q ℂ →ₗ[ℂ] Matrix r r ℂ} {Φ : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ}
    (hΨ : Matrix.IsCompletelyPositiveMap Ψ) (hΦ : Matrix.IsCompletelyPositiveMap Φ) :
    Matrix.IsCompletelyPositiveMap (Ψ.comp Φ) := fun k X hX ↦ by
  rw [Matrix.idTensorMap_comp, LinearMap.comp_apply]; exact hΨ k (hΦ k hX)

private lemma isCompletelyPositiveMap_swapMatrixMap (p q : Type*) :
    Matrix.IsCompletelyPositiveMap (swapMatrixMap p q) := fun k X hX ↦ by
  let e : Fin k × (q × p) ≃ Fin k × (p × q) :=
    Equiv.prodCongr (Equiv.refl (Fin k)) (Equiv.prodComm q p)
  have hsub : Matrix.idTensorMap (Fin k) (swapMatrixMap p q) X = X.submatrix e e := rfl
  rw [hsub]; exact hX.submatrix e

private lemma isCompletelyPositiveMap_idTensorMap {p q r : Type*} [Finite r]
    {Φ : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ} (hΦ : Matrix.IsCompletelyPositiveMap Φ) :
    Matrix.IsCompletelyPositiveMap (Matrix.idTensorMap r Φ) := fun k X hX ↦ by
  let e₁ : (Fin k × r) × p ≃ Fin k × (r × p) := Equiv.prodAssoc (Fin k) r p
  let e₂ : (Fin k × r) × q ≃ Fin k × (r × q) := Equiv.prodAssoc (Fin k) r q
  have hsub : Matrix.idTensorMap (Fin k) (Matrix.idTensorMap r Φ) X =
      (Matrix.idTensorMap (Fin k × r) Φ (X.submatrix e₁ e₁)).submatrix e₂.symm e₂.symm := rfl
  rw [hsub]; exact (hΦ.isPositiveMap_idTensorMap (Fin k × r) (hX.submatrix e₁)).submatrix e₂.symm

private lemma isTracePreservingMap_swapMatrixMap (p q : Type*) [Fintype p] [Fintype q] :
    Matrix.IsTracePreservingMap (swapMatrixMap p q) := fun X ↦ by
  change (X.submatrix Prod.swap Prod.swap).trace = X.trace
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Equiv.sum_comp (Equiv.prodComm q p) fun ij ↦ X ij ij

/-- Binary tensor products of quantum channels are quantum channels. -/
theorem tensorMap_isQuantumChannel {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype n₁] [Fintype m₂] [Fintype n₂]
    {E₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ} {E₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hE₁ : Matrix.IsQuantumChannel E₁) (hE₂ : Matrix.IsQuantumChannel E₂) :
    Matrix.IsQuantumChannel (tensorMap E₁ E₂) := by
  rw [tensorMap_eq_comp_idTensorMap]
  refine ⟨isCompletelyPositiveMap_comp (isCompletelyPositiveMap_swapMatrixMap n₂ n₁)
    (isCompletelyPositiveMap_comp (isCompletelyPositiveMap_idTensorMap hE₁.1)
      (isCompletelyPositiveMap_comp (isCompletelyPositiveMap_swapMatrixMap m₁ n₂)
        (isCompletelyPositiveMap_idTensorMap hE₂.1))), fun X ↦ ?_⟩
  simp only [LinearMap.comp_apply]
  rw [isTracePreservingMap_swapMatrixMap n₂ n₁, hE₁.2.idTensorMap,
    isTracePreservingMap_swapMatrixMap m₁ n₂, hE₂.2.idTensorMap]

/-- Kronecker products of density matrices are density matrices. -/
theorem isDensityMatrix_kronecker {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    {σ₁ : Matrix m₁ m₁ ℂ} {σ₂ : Matrix m₂ m₂ ℂ}
    (h₁ : σ₁.IsDensityMatrix) (h₂ : σ₂.IsDensityMatrix) : (σ₁ ⊗ₖ σ₂).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨h₁.posSemidef.kronecker h₂.posSemidef,
    by rw [Matrix.trace_kronecker, h₁.trace, h₂.trace, mul_one]⟩

private lemma partialTraceLeft_sum {m n ι : Type*} [Fintype m]
    (s : Finset ι) (f : ι → Matrix (m × n) (m × n) ℂ) :
    (∑ i ∈ s, f i).partialTraceLeft = ∑ i ∈ s, (f i).partialTraceLeft := by
  ext p q; simp only [Matrix.partialTraceLeft_apply, Matrix.sum_apply]; exact Finset.sum_comm

private lemma partialTraceRight_sum {m n ι : Type*} [Fintype n]
    (s : Finset ι) (f : ι → Matrix (m × n) (m × n) ℂ) :
    (∑ i ∈ s, f i).partialTraceRight = ∑ i ∈ s, (f i).partialTraceRight := by
  ext p q; simp only [Matrix.partialTraceRight_apply, Matrix.sum_apply]; exact Finset.sum_comm

private lemma partialTraceLeft_sub {m n : Type*} [Fintype m] (Y Z : Matrix (m × n) (m × n) ℂ) :
    (Y - Z).partialTraceLeft = Y.partialTraceLeft - Z.partialTraceLeft := by
  ext i j; simp [Matrix.partialTraceLeft_apply]

private lemma partialTraceRight_sub {m n : Type*} [Fintype n] (Y Z : Matrix (m × n) (m × n) ℂ) :
    (Y - Z).partialTraceRight = Y.partialTraceRight - Z.partialTraceRight := by
  ext i j; simp [Matrix.partialTraceRight_apply]

private lemma trace_single_one {m : Type*} [Fintype m] [DecidableEq m] (a b : m) :
    (Matrix.single a b (1 : ℂ)).trace = if a = b then 1 else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a (fun k _ hka ↦ by simp [hka.symm]) (by simp)]
    simp
  · simp only [hab, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hk : a = k
      · subst hk; simp [Ne.symm hab]
      · simp [hk]

/-- Left partial trace commutes with `tensorMap E₁ E₂` when `E₁` is trace-preserving. -/
theorem tensorMap_partialTraceLeft {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype n₁] {E₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ}
    (hE₁ : Matrix.IsTracePreservingMap E₁) (E₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)
    (X : Matrix (m₁ × m₂) (m₁ × m₂) ℂ) :
    (tensorMap E₁ E₂ X).partialTraceLeft = E₂ X.partialTraceLeft := by
  rw [tensorMap_apply]
  have htr (a b : m₁) : (E₁ (Matrix.single a b 1)).trace = if a = b then 1 else 0 := by
    rw [hE₁, trace_single_one]
  simp_rw [partialTraceLeft_sum, Matrix.partialTraceLeft_kronecker, htr]
  have hdiag : (∑ a : m₁, ∑ b : m₁,
      (if a = b then (1 : ℂ) else 0) • E₂ (X.submatrix (a, ·) (b, ·))) =
      ∑ a : m₁, E₂ (X.submatrix (a, ·) (a, ·)) :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba.symm]) (by simp)]
      simp
  rw [hdiag, ← map_sum]
  congr 1; ext i j; simp [Matrix.partialTraceLeft_apply, Matrix.sum_apply]

/-- Right partial trace commutes with `tensorMap E₁ E₂` when `E₂` is trace-preserving. -/
theorem tensorMap_partialTraceRight {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [Fintype n₂] (E₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ)
    {E₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ} (hE₂ : Matrix.IsTracePreservingMap E₂)
    (X : Matrix (m₁ × m₂) (m₁ × m₂) ℂ) :
    (tensorMap E₁ E₂ X).partialTraceRight = E₁ X.partialTraceRight := by
  rw [tensorMap_apply]
  have htr (a b : m₁) :
      (E₂ (X.submatrix (a, ·) (b, ·))).trace = X.partialTraceRight a b := by
    rw [hE₂, Matrix.partialTraceRight_apply]; rfl
  simp_rw [partialTraceRight_sum, Matrix.partialTraceRight_kronecker, htr, ← map_smul, ← map_sum]
  congr 1; conv_rhs => rw [matrix_eq_sum_single X.partialTraceRight]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.smul_single, smul_eq_mul, mul_one]

end TensorMapCalculus

/-! ### 2. Lower Bounds and Case (i) ($\kappa = \kappa_{1/2}$) -/

section KappaHalfCase

private lemma hsInner_kronecker {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (A₁ B₁ : Matrix m₁ m₁ ℂ) (A₂ B₂ : Matrix m₂ m₂ ℂ) :
    hsInner (A₁ ⊗ₖ A₂) (B₁ ⊗ₖ B₂) = hsInner A₁ B₁ * hsInner A₂ B₂ := by
  rw [hsInner_apply, hsInner_apply, hsInner_apply, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

private lemma sub_kronecker {l m n p : Type*} (A₁ A₂ : Matrix l m ℂ) (B : Matrix n p ℂ) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by ext ⟨a, b⟩ ⟨c, d⟩; simp [sub_mul]

private lemma kronecker_sub {l m n p : Type*} (A : Matrix l m ℂ) (B₁ B₂ : Matrix n p ℂ) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by ext ⟨a, b⟩ ⟨c, d⟩; simp [mul_sub]

private lemma hsInner_add_left {m n : Type*} [Fintype m] [Fintype n] (A₁ A₂ B : Matrix m n ℂ) :
    hsInner (A₁ + A₂) B = hsInner A₁ B + hsInner A₂ B := by simp [hsInner_apply, Matrix.add_mul]

private lemma hsInner_add_right {m n : Type*} [Fintype m] [Fintype n] (A B₁ B₂ : Matrix m n ℂ) :
    hsInner A (B₁ + B₂) = hsInner A B₁ + hsInner A B₂ := by simp [hsInner_apply, Matrix.mul_add]

private lemma hsInner_sum_right {m n ι : Type*} [Fintype m] [Fintype n]
    (s : Finset ι) (A : Matrix m n ℂ) (B : ι → Matrix m n ℂ) :
    hsInner A (∑ i ∈ s, B i) = ∑ i ∈ s, hsInner A (B i) := by
  simp [hsInner_apply, Matrix.mul_sum, Matrix.trace_sum]

private lemma chiSquareDivReal_kronecker_right {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] (κ : ℝ → ℝ) (hκ : IsOperatorKappa κ)
    {ρ₁ σ₁ : Matrix m₁ m₁ ℂ} (hσ₁ : σ₁.PosDef)
    {τ₂ : Matrix m₂ m₂ ℂ} (hτ₂_h : τ₂.IsHermitian) (hτ₂_tr : τ₂.trace = 1) (hτ₂ : τ₂.PosDef) :
    chiSquareDivReal κ (ρ₁ ⊗ₖ τ₂) (σ₁ ⊗ₖ τ₂) = chiSquareDivReal κ ρ₁ σ₁ := by
  have hhs : hsInner ((ρ₁ - σ₁) ⊗ₖ τ₂) (omegaOp κ (σ₁ ⊗ₖ τ₂) ((ρ₁ - σ₁) ⊗ₖ τ₂)) =
      hsInner (ρ₁ - σ₁) (omegaOp κ σ₁ (ρ₁ - σ₁)) := by
    rw [omegaOp_kronecker_right κ hσ₁ hτ₂ (ρ₁ - σ₁), hsInner_kronecker, hsInner_apply τ₂ 1,
      Matrix.mul_one, hτ₂_h.eq, hτ₂_tr, mul_one]
  rw [chiSquareDivReal_def, chiSquareDivReal_def,
    chiSquareDiv_of_posDef κ _ (hσ₁.kronecker hτ₂), chiSquareDiv_of_posDef κ ρ₁ hσ₁,
    (sub_kronecker ρ₁ σ₁ τ₂).symm, hhs,
    ENNReal.toReal_ofReal (hsInner_omegaOp_nonneg hκ hσ₁.posSemidef _)]

private lemma chiSquareDivReal_kronecker_left {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] (κ : ℝ → ℝ) (hκ : IsOperatorKappa κ)
    {τ₁ : Matrix m₁ m₁ ℂ} (hτ₁_h : τ₁.IsHermitian) (hτ₁_tr : τ₁.trace = 1) (hτ₁ : τ₁.PosDef)
    {ρ₂ σ₂ : Matrix m₂ m₂ ℂ} (hσ₂ : σ₂.PosDef) :
    chiSquareDivReal κ (τ₁ ⊗ₖ ρ₂) (τ₁ ⊗ₖ σ₂) = chiSquareDivReal κ ρ₂ σ₂ := by
  have hhs : hsInner (τ₁ ⊗ₖ (ρ₂ - σ₂)) (omegaOp κ (τ₁ ⊗ₖ σ₂) (τ₁ ⊗ₖ (ρ₂ - σ₂))) =
      hsInner (ρ₂ - σ₂) (omegaOp κ σ₂ (ρ₂ - σ₂)) := by
    rw [omegaOp_kronecker_left κ hτ₁ hσ₂ (ρ₂ - σ₂), hsInner_kronecker, hsInner_apply τ₁ 1,
      Matrix.mul_one, hτ₁_h.eq, hτ₁_tr, one_mul]
  rw [chiSquareDivReal_def, chiSquareDivReal_def,
    chiSquareDiv_of_posDef κ _ (hτ₁.kronecker hσ₂), chiSquareDiv_of_posDef κ ρ₂ hσ₂,
    (kronecker_sub τ₁ ρ₂ σ₂).symm, hhs,
    ENNReal.toReal_ofReal (hsInner_omegaOp_nonneg hκ hσ₂.posSemidef _)]

private lemma bddAbove_chiSquareDiv_ratio {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ : σ.PosDef) (hEσ : (E σ).PosDef) :
    BddAbove {r : ℝ | ∃ ρ : Matrix m m ℂ, ρ.IsDensityMatrix ∧ ρ ≠ σ ∧
      r = chiSquareDivReal κ (E ρ) (E σ) / chiSquareDivReal κ ρ σ} := by
  refine ⟨1, ?_⟩; rintro r ⟨ρ, -, -, rfl⟩
  rw [chiSquareDivReal_def, chiSquareDivReal_def, chiSquareDiv_of_posDef κ _ hEσ,
    chiSquareDiv_of_posDef κ _ hσ,
    ENNReal.toReal_ofReal (hsInner_omegaOp_nonneg hκ hEσ.posSemidef _),
    ENNReal.toReal_ofReal (hsInner_omegaOp_nonneg hκ hσ.posSemidef _), ← map_sub, ← sdpiRatio_def]
  exact sdpiRatio_le_one hκ hE hσ hEσ (ρ - σ)

/-- Left lower bound for binary tensorization:
`sdpiConst κ E₁ σ₁ ≤ sdpiConst κ (tensorMap E₁ E₂) (σ₁ ⊗ₖ σ₂)`. -/
theorem sdpiConst_tensorMap_ge_left {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype n₁] [DecidableEq n₁] [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ} {E₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hE₁ : Matrix.IsQuantumChannel E₁) (hE₂ : Matrix.IsQuantumChannel E₂)
    {σ₁ : Matrix m₁ m₁ ℂ} {σ₂ : Matrix m₂ m₂ ℂ}
    (hσ₁_dm : σ₁.IsDensityMatrix) (hσ₁ : σ₁.PosDef) (hEσ₁ : (E₁ σ₁).PosDef)
    (hσ₂_dm : σ₂.IsDensityMatrix) (hσ₂ : σ₂.PosDef) (hEσ₂ : (E₂ σ₂).PosDef) :
    sdpiConst κ E₁ σ₁ ≤ sdpiConst κ (tensorMap E₁ E₂) (σ₁ ⊗ₖ σ₂) := by
  have hE := tensorMap_isQuantumChannel hE₁ hE₂
  have hσ_dm := isDensityMatrix_kronecker hσ₁_dm hσ₂_dm
  have hσ := hσ₁.kronecker hσ₂
  have hEσ : (tensorMap E₁ E₂ (σ₁ ⊗ₖ σ₂)).PosDef := by
    rw [tensorMap_kronecker]; exact hEσ₁.kronecker hEσ₂
  rw [sdpiConst_eq_sSup_of_posDef κ E₁ hσ₁ hEσ₁]
  refine Real.sSup_le ?_ (sdpiConst_nonneg hκ (tensorMap E₁ E₂) hσ_dm hσ hEσ)
  rintro r ⟨ρ₁, hρ₁, hne, rfl⟩
  rw [sdpiConst_eq_sSup_of_posDef κ (tensorMap E₁ E₂) hσ hEσ]
  refine le_csSup (bddAbove_chiSquareDiv_ratio hκ hE hσ hEσ)
    ⟨ρ₁ ⊗ₖ σ₂, isDensityMatrix_kronecker hρ₁ hσ₂_dm, fun heq ↦ hne <| by
      simpa only [Matrix.partialTraceRight_kronecker, hσ₂_dm.trace, one_smul]
        using congrArg Matrix.partialTraceRight heq, ?_⟩
  rw [tensorMap_kronecker, tensorMap_kronecker,
    chiSquareDivReal_kronecker_right κ hκ hEσ₁ (hE₂.isDensityMatrix hσ₂_dm).isHermitian
      ((hE₂.isTracePreservingMap σ₂).trans hσ₂_dm.trace) hEσ₂,
    chiSquareDivReal_kronecker_right κ hκ hσ₁ hσ₂_dm.isHermitian hσ₂_dm.trace hσ₂]

/-- Right lower bound for binary tensorization:
`sdpiConst κ E₂ σ₂ ≤ sdpiConst κ (tensorMap E₁ E₂) (σ₁ ⊗ₖ σ₂)`. -/
theorem sdpiConst_tensorMap_ge_right {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype n₁] [DecidableEq n₁] [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ} {E₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hE₁ : Matrix.IsQuantumChannel E₁) (hE₂ : Matrix.IsQuantumChannel E₂)
    {σ₁ : Matrix m₁ m₁ ℂ} {σ₂ : Matrix m₂ m₂ ℂ}
    (hσ₁_dm : σ₁.IsDensityMatrix) (hσ₁ : σ₁.PosDef) (hEσ₁ : (E₁ σ₁).PosDef)
    (hσ₂_dm : σ₂.IsDensityMatrix) (hσ₂ : σ₂.PosDef) (hEσ₂ : (E₂ σ₂).PosDef) :
    sdpiConst κ E₂ σ₂ ≤ sdpiConst κ (tensorMap E₁ E₂) (σ₁ ⊗ₖ σ₂) := by
  have hE := tensorMap_isQuantumChannel hE₁ hE₂
  have hσ_dm := isDensityMatrix_kronecker hσ₁_dm hσ₂_dm
  have hσ := hσ₁.kronecker hσ₂
  have hEσ : (tensorMap E₁ E₂ (σ₁ ⊗ₖ σ₂)).PosDef := by
    rw [tensorMap_kronecker]; exact hEσ₁.kronecker hEσ₂
  rw [sdpiConst_eq_sSup_of_posDef κ E₂ hσ₂ hEσ₂]
  refine Real.sSup_le ?_ (sdpiConst_nonneg hκ (tensorMap E₁ E₂) hσ_dm hσ hEσ)
  rintro r ⟨ρ₂, hρ₂, hne, rfl⟩
  rw [sdpiConst_eq_sSup_of_posDef κ (tensorMap E₁ E₂) hσ hEσ]
  refine le_csSup (bddAbove_chiSquareDiv_ratio hκ hE hσ hEσ)
    ⟨σ₁ ⊗ₖ ρ₂, isDensityMatrix_kronecker hσ₁_dm hρ₂, fun heq ↦ hne <| by
      simpa only [Matrix.partialTraceLeft_kronecker, hσ₁_dm.trace, one_smul]
        using congrArg Matrix.partialTraceLeft heq, ?_⟩
  rw [tensorMap_kronecker, tensorMap_kronecker,
    chiSquareDivReal_kronecker_left κ hκ (hE₁.isDensityMatrix hσ₁_dm).isHermitian
      ((hE₁.isTracePreservingMap σ₁).trans hσ₁_dm.trace) hEσ₁ hEσ₂,
    chiSquareDivReal_kronecker_left κ hκ hσ₁_dm.isHermitian hσ₁_dm.trace hσ₁ hσ₂]

/-- For $\kappa = \kappa_{1/2}$, $\Upsilon$ tensorizes:
`upsilonOp kappaHalf (tensorMap E₁ E₂) (σ₁ ⊗ₖ σ₂) =
tensorMap (upsilonOp kappaHalf E₁ σ₁) (upsilonOp kappaHalf E₂ σ₂)`. -/
theorem upsilonOp_half_tensorMap {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype n₁] [DecidableEq n₁] [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (E₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ) (E₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)
    {σ₁ : Matrix m₁ m₁ ℂ} {σ₂ : Matrix m₂ m₂ ℂ}
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) (hEσ₁ : (E₁ σ₁).PosDef) (hEσ₂ : (E₂ σ₂).PosDef) :
    upsilonOp kappaHalf (tensorMap E₁ E₂) (σ₁ ⊗ₖ σ₂) =
      tensorMap (upsilonOp kappaHalf E₁ σ₁) (upsilonOp kappaHalf E₂ σ₂) := by
  have hinv_kron :
      Ring.inverse (omegaOp kappaHalf (σ₁ ⊗ₖ σ₂)) =
        tensorMap (Ring.inverse (omegaOp kappaHalf σ₁)) (Ring.inverse (omegaOp kappaHalf σ₂)) := by
    let T₁ := omegaOp kappaHalf σ₁; let T₂ := omegaOp kappaHalf σ₂
    let S₁ := Ring.inverse T₁; let S₂ := Ring.inverse T₂
    have h₁ := omegaOp_isUnit_of_posDef isOperatorKappa_kappaHalf hσ₁
    have h₂ := omegaOp_isUnit_of_posDef isOperatorKappa_kappaHalf hσ₂
    have hl₁ : S₁.comp T₁ = LinearMap.id := by
      simpa [Module.End.mul_eq_comp, Module.End.one_eq_id] using Ring.inverse_mul_cancel T₁ h₁
    have hl₂ : S₂.comp T₂ = LinearMap.id := by
      simpa [Module.End.mul_eq_comp, Module.End.one_eq_id] using Ring.inverse_mul_cancel T₂ h₂
    have hr₁ : T₁.comp S₁ = LinearMap.id := by
      simpa [Module.End.mul_eq_comp, Module.End.one_eq_id] using Ring.mul_inverse_cancel T₁ h₁
    have hr₂ : T₂.comp S₂ = LinearMap.id := by
      simpa [Module.End.mul_eq_comp, Module.End.one_eq_id] using Ring.mul_inverse_cancel T₂ h₂
    have hleft : tensorMap S₁ S₂ * tensorMap T₁ T₂ = 1 := by
      rw [Module.End.mul_eq_comp, tensorMap_comp, hl₁, hl₂, tensorMap_id, Module.End.one_eq_id]
    have hright : tensorMap T₁ T₂ * tensorMap S₁ S₂ = 1 := by
      rw [Module.End.mul_eq_comp, tensorMap_comp, hr₁, hr₂, tensorMap_id, Module.End.one_eq_id]
    let u : (Matrix (m₁ × m₂) (m₁ × m₂) ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ)ˣ :=
      ⟨tensorMap T₁ T₂, tensorMap S₁ S₂, hright, hleft⟩
    rw [omegaOp_kronecker_half hσ₁ hσ₂]; simpa [u] using Ring.inverse_unit u
  rw [upsilonOp_def, upsilonOp_def, upsilonOp_def, hinv_kron, tensorMap_adjointMap,
    tensorMap_kronecker, omegaOp_kronecker_half hEσ₁ hEσ₂, tensorMap_comp, tensorMap_comp,
    tensorMap_comp]

private def hermSubmodule (m : Type*) : Submodule ℝ (Matrix m m ℂ) where
  carrier := {A : Matrix m m ℂ | A.IsHermitian}
  zero_mem' := Matrix.isHermitian_zero
  add_mem' ha hb := ha.add hb
  smul_mem' _ _ ha := by
    rw [Set.mem_ofPred_eq, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, ha.eq]

private def hermComplexEquiv (m : Type*) :
    (hermSubmodule m × hermSubmodule m) ≃ₗ[ℝ] Matrix m m ℂ where
  toFun p := p.1.1 + I • p.2.1
  invFun A :=
    (⟨(2⁻¹ : ℂ) • (A + Aᴴ), by
        change ((2⁻¹ : ℂ) • (A + Aᴴ)).IsHermitian
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_conjTranspose, add_comm Aᴴ A, show star (2⁻¹ : ℂ) = 2⁻¹ by simp]⟩,
      ⟨(-(I / 2)) • (A - Aᴴ), by
        change ((-(I / 2)) • (A - Aᴴ)).IsHermitian
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_conjTranspose, show star (-(I / 2)) = I / 2 by simp [neg_div],
          ← neg_sub A Aᴴ, smul_neg, ← neg_smul]⟩)
  left_inv p := by
    ext1 <;> ext i j
    · simp [smul_eq_mul, p.1.2.apply i j, p.2.2.apply i j]; ring
    · simp [smul_eq_mul, p.1.2.apply i j, p.2.2.apply i j]; ring_nf; simp [Complex.I_sq]
  right_inv A := by ext i j; simp [smul_eq_mul]; ring_nf; simp [Complex.I_sq]; ring
  map_add' _ _ := by ext i j; simp [smul_eq_mul]; ring
  map_smul' _ _ := by ext i j; simp [smul_eq_mul]; ring

private lemma finrank_hermSubmodule (m : Type*) [Fintype m] :
    Module.finrank ℝ (hermSubmodule m) = Fintype.card m ^ 2 := by
  have : FiniteDimensional ℝ (Matrix m m ℂ) := Module.Finite.trans ℂ (Matrix m m ℂ)
  have h2 : 2 * Module.finrank ℝ (hermSubmodule m) = 2 * Fintype.card m ^ 2 := by
    rw [two_mul, ← Module.finrank_prod (R := ℝ), LinearEquiv.finrank_eq (hermComplexEquiv m),
      ← Module.finrank_mul_finrank ℝ ℂ (Matrix m m ℂ),
      Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin,
      Module.finrank_matrix, Module.finrank_self, mul_one, sq]
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2

@[instance_reducible]
private def omegaOpInnerCore {m : Type*} [Fintype m] [DecidableEq m]
    {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {σ : Matrix m m ℂ} (hσ : σ.PosDef) :
    InnerProductSpace.Core ℝ (hermSubmodule m) where
  inner x y := RCLike.re (opInner (omegaOp κ σ) x.1 y.1)
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]; exact opInner_omegaOp_symm_real κ σ y.1 x.1
  re_inner_nonneg x := by
    rw [RCLike.re_to_real, opInner_apply]; exact hsInner_omegaOp_nonneg hκ hσ.posSemidef x.1
  add_left x y z := by
    simp only [Submodule.coe_add, opInner_apply, hsInner_apply, Matrix.conjTranspose_add,
      Matrix.add_mul, Matrix.trace_add, map_add]
  smul_left x y r := by
    simp only [SetLike.val_smul, opInner_apply, hsInner_apply, Matrix.conjTranspose_smul,
      star_trivial, Matrix.smul_mul, Matrix.trace_smul, starRingEnd_apply]
    simp
  definite x hx := by_contra fun hne ↦
    (hsInner_omegaOp_pos hκ hσ (fun h0 ↦ hne (Subtype.ext h0))).ne' (by rwa [← opInner_apply])

private lemma hsInner_right_one_kronecker {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] (A : Matrix (m₁ × m₂) (m₁ × m₂) ℂ) (B : Matrix m₂ m₂ ℂ) :
    hsInner A ((1 : Matrix m₁ m₁ ℂ) ⊗ₖ B) = hsInner A.partialTraceLeft B := by
  rw [hsInner_apply, hsInner_apply, ← Matrix.trace_partialTraceLeft,
    ← Matrix.partialTraceLeft_conjTranspose, Matrix.partialTraceLeft_mul_one_kronecker]

private lemma hsInner_right_kronecker_one {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂] [DecidableEq m₂]
    (A : Matrix (m₁ × m₂) (m₁ × m₂) ℂ) (B : Matrix m₁ m₁ ℂ) :
    hsInner A (B ⊗ₖ (1 : Matrix m₂ m₂ ℂ)) = hsInner A.partialTraceRight B := by
  rw [hsInner_apply, hsInner_apply, ← Matrix.trace_partialTraceRight,
    ← Matrix.partialTraceRight_conjTranspose, Matrix.partialTraceRight_mul_kronecker_one]

private lemma hsInner_one_kronecker {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂]
    (B : Matrix m₂ m₂ ℂ) (A : Matrix (m₁ × m₂) (m₁ × m₂) ℂ) :
    hsInner ((1 : Matrix m₁ m₁ ℂ) ⊗ₖ B) A = hsInner B A.partialTraceLeft := by
  rw [hsInner_apply, hsInner_apply, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.trace_partialTraceLeft, Matrix.partialTraceLeft_one_kronecker_mul]

private lemma hsInner_kronecker_one {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂] [DecidableEq m₂]
    (B : Matrix m₁ m₁ ℂ) (A : Matrix (m₁ × m₂) (m₁ × m₂) ℂ) :
    hsInner (B ⊗ₖ (1 : Matrix m₂ m₂ ℂ)) A = hsInner B A.partialTraceRight := by
  rw [hsInner_apply, hsInner_apply, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.trace_partialTraceRight, Matrix.partialTraceRight_kronecker_one_mul]

private lemma opInner_half_kron_left_unit {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] {σ₁ : Matrix m₁ m₁ ℂ} {σ₂ : Matrix m₂ m₂ ℂ}
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) (V₂ : Matrix m₂ m₂ ℂ)
    {A : Matrix (m₁ × m₂) (m₁ × m₂) ℂ} (hAL : A.partialTraceLeft = 0) :
    opInner (omegaOp kappaHalf (σ₁ ⊗ₖ σ₂)) (σ₁ ⊗ₖ V₂) A = 0 := by
  rw [opInner_apply, hsInner_omegaOp_self_symm, omegaOp_kronecker_left kappaHalf hσ₁ hσ₂,
    hsInner_one_kronecker, hAL, hsInner_apply, Matrix.mul_zero, Matrix.trace_zero]

private lemma opInner_half_kron_right_unit {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] {σ₁ : Matrix m₁ m₁ ℂ} {σ₂ : Matrix m₂ m₂ ℂ}
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) (V₁ : Matrix m₁ m₁ ℂ)
    {A : Matrix (m₁ × m₂) (m₁ × m₂) ℂ} (hAR : A.partialTraceRight = 0) :
    opInner (omegaOp kappaHalf (σ₁ ⊗ₖ σ₂)) (V₁ ⊗ₖ σ₂) A = 0 := by
  rw [opInner_apply, hsInner_omegaOp_self_symm, omegaOp_kronecker_right kappaHalf hσ₁ hσ₂,
    hsInner_kronecker_one, hAR, hsInner_apply, Matrix.mul_zero, Matrix.trace_zero]

private lemma kron_herm_expansion {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂]
    {σ₁ : Matrix m₁ m₁ ℂ} {σ₂ : Matrix m₂ m₂ ℂ} (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    (V₁ : Fin (Fintype.card m₁ ^ 2) → Matrix m₁ m₁ ℂ)
    (V₂ : Fin (Fintype.card m₂ ^ 2) → Matrix m₂ m₂ ℂ)
    (hV₁h : ∀ j₁, (V₁ j₁).IsHermitian) (hV₂h : ∀ j₂, (V₂ j₂).IsHermitian)
    (hV₁_orth : ∀ j₁ k₁, opInner (omegaOp kappaHalf σ₁) (V₁ j₁) (V₁ k₁) =
      if j₁ = k₁ then 1 else 0)
    (hV₂_orth : ∀ j₂ k₂, opInner (omegaOp kappaHalf σ₂) (V₂ j₂) (V₂ k₂) =
      if j₂ = k₂ then 1 else 0)
    {A : Matrix (m₁ × m₂) (m₁ × m₂) ℂ} (hA : A.IsHermitian) :
    ∃ c : Fin (Fintype.card m₁ ^ 2) × Fin (Fintype.card m₂ ^ 2) → ℝ,
      (∀ p, c p = RCLike.re (opInner (omegaOp kappaHalf (σ₁ ⊗ₖ σ₂)) (V₁ p.1 ⊗ₖ V₂ p.2) A)) ∧
      A = ∑ p, (c p : ℂ) • (V₁ p.1 ⊗ₖ V₂ p.2) ∧
      RCLike.re (hsInner A (omegaOp kappaHalf (σ₁ ⊗ₖ σ₂) A)) = ∑ p, c p ^ 2 := by
  classical
  rcases isEmpty_or_nonempty m₁ with h1 | _
  · have : IsEmpty (Fin (Fintype.card m₁ ^ 2) × Fin (Fintype.card m₂ ^ 2)) :=
      ⟨fun p ↦ absurd p.1.isLt (by simp)⟩
    refine ⟨0, fun p ↦ (IsEmpty.false p).elim, ?_, ?_⟩ <;>
      simp [show A = 0 from by ext ⟨i, _⟩; exact h1.elim i]
  rcases isEmpty_or_nonempty m₂ with h2 | _
  · have : IsEmpty (Fin (Fintype.card m₁ ^ 2) × Fin (Fintype.card m₂ ^ 2)) :=
      ⟨fun p ↦ absurd p.2.isLt (by simp)⟩
    refine ⟨0, fun p ↦ (IsEmpty.false p).elim, ?_, ?_⟩ <;>
      simp [show A = 0 from by ext ⟨_, j⟩; exact h2.elim j]
  let cd := omegaOpInnerCore isOperatorKappa_kappaHalf (hσ₁.kronecker hσ₂)
  let : NormedAddCommGroup (hermSubmodule (m₁ × m₂)) := cd.toNormedAddCommGroup
  let : InnerProductSpace ℝ (hermSubmodule (m₁ × m₂)) := InnerProductSpace.ofCore cd.toCore
  let v : Fin (Fintype.card m₁ ^ 2) × Fin (Fintype.card m₂ ^ 2) → hermSubmodule (m₁ × m₂) :=
    fun p ↦ ⟨V₁ p.1 ⊗ₖ V₂ p.2, (hV₁h p.1).kronecker (hV₂h p.2)⟩
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro p q
    change RCLike.re (opInner (omegaOp kappaHalf (σ₁ ⊗ₖ σ₂))
      (V₁ p.1 ⊗ₖ V₂ p.2) (V₁ q.1 ⊗ₖ V₂ q.2)) = if p = q then 1 else 0
    rw [opInner_apply, omegaOp_kronecker_half hσ₁ hσ₂, tensorMap_kronecker, hsInner_kronecker,
      ← opInner_apply, ← opInner_apply, hV₁_orth p.1 q.1, hV₂_orth p.2 q.2]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2, Prod.ext_iff]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) :=
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, finrank_hermSubmodule,
        Fintype.card_prod, mul_pow])).ge
  let b := OrthonormalBasis.mk hon hsp
  have hb_coe (p) : b p = v p := by rw [OrthonormalBasis.coe_mk]
  let x : hermSubmodule (m₁ × m₂) := ⟨A, hA⟩
  have hrepr : x = ∑ p, ⟪b p, x⟫_ℝ • b p := (b.sum_repr' x).symm
  refine ⟨fun p ↦ ⟪b p, x⟫_ℝ, fun p ↦ ?_, ?_, ?_⟩
  · change RCLike.re (opInner (omegaOp kappaHalf (σ₁ ⊗ₖ σ₂)) (b p).1 x.1) = _; rw [hb_coe]
  · simpa [b, hb_coe, v, RCLike.real_smul_eq_coe_smul] using congrArg Subtype.val hrepr
  · rw [← opInner_apply]
    have h : RCLike.re (opInner (omegaOp kappaHalf (σ₁ ⊗ₖ σ₂)) A A) = ⟪x, x⟫_ℝ := rfl
    conv_lhs => rw [h, hrepr, b.orthonormal.inner_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [starRingEnd_apply, star_trivial]; ring

private lemma kron_upsilonOp_half_expansion {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    {E₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ} {E₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hE₁ : Matrix.IsQuantumChannel E₁) (hE₂ : Matrix.IsQuantumChannel E₂)
    {σ₁ : Matrix m₁ m₁ ℂ} {σ₂ : Matrix m₂ m₂ ℂ}
    (hσ₁ : σ₁.PosDef) (hEσ₁ : (E₁ σ₁).PosDef) (hσ₂ : σ₂.PosDef) (hEσ₂ : (E₂ σ₂).PosDef)
    (V₁ : Fin (Fintype.card m₁ ^ 2) → Matrix m₁ m₁ ℂ) (θ₁ : Fin (Fintype.card m₁ ^ 2) → ℝ)
    (hV₁h : ∀ j₁, (V₁ j₁).IsHermitian)
    (hV₁_orth : ∀ j₁ k₁, opInner (omegaOp kappaHalf σ₁) (V₁ j₁) (V₁ k₁) =
      if j₁ = k₁ then 1 else 0)
    (hV₁_eig : ∀ j₁, upsilonOp kappaHalf E₁ σ₁ (V₁ j₁) = (θ₁ j₁ : ℂ) • V₁ j₁)
    (V₂ : Fin (Fintype.card m₂ ^ 2) → Matrix m₂ m₂ ℂ) (θ₂ : Fin (Fintype.card m₂ ^ 2) → ℝ)
    (hV₂h : ∀ j₂, (V₂ j₂).IsHermitian)
    (hV₂_orth : ∀ j₂ k₂, opInner (omegaOp kappaHalf σ₂) (V₂ j₂) (V₂ k₂) =
      if j₂ = k₂ then 1 else 0)
    (hV₂_eig : ∀ j₂, upsilonOp kappaHalf E₂ σ₂ (V₂ j₂) = (θ₂ j₂ : ℂ) • V₂ j₂)
    {A : Matrix (m₁ × m₂) (m₁ × m₂) ℂ} (hA : A.IsHermitian) :
    ∃ c : Fin (Fintype.card m₁ ^ 2) × Fin (Fintype.card m₂ ^ 2) → ℝ,
      (∀ p, c p = RCLike.re (opInner (omegaOp kappaHalf (σ₁ ⊗ₖ σ₂)) (V₁ p.1 ⊗ₖ V₂ p.2) A)) ∧
      RCLike.re (hsInner A (omegaOp kappaHalf (σ₁ ⊗ₖ σ₂) A)) = ∑ p, c p ^ 2 ∧
      RCLike.re (hsInner (tensorMap E₁ E₂ A)
        (omegaOp kappaHalf (E₁ σ₁ ⊗ₖ E₂ σ₂) (tensorMap E₁ E₂ A))) =
        ∑ p, (θ₁ p.1 * θ₂ p.2) * c p ^ 2 := by
  obtain ⟨c, hc, hA_repr, hnorm_sq⟩ :=
    kron_herm_expansion hσ₁ hσ₂ V₁ V₂ hV₁h hV₂h hV₁_orth hV₂_orth hA
  refine ⟨c, hc, hnorm_sq, ?_⟩
  rw [← tensorMap_kronecker, ← opInner_omegaOp_upsilonOp isOperatorKappa_kappaHalf
    (tensorMap_isQuantumChannel hE₁ hE₂) (hσ₁.kronecker hσ₂) A A,
    upsilonOp_half_tensorMap E₁ E₂ hσ₁ hσ₂ hEσ₁ hEσ₂]
  have hTA : tensorMap (upsilonOp kappaHalf E₁ σ₁) (upsilonOp kappaHalf E₂ σ₂) A =
      ∑ q, ((c q * (θ₁ q.1 * θ₂ q.2) : ℝ) : ℂ) • (V₁ q.1 ⊗ₖ V₂ q.2) := by
    conv_lhs => rw [hA_repr]
    simp only [map_sum, map_smul, tensorMap_kronecker, hV₁_eig, hV₂_eig,
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, ← Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by ring_nf
  rw [hTA, opInner_apply, map_sum, hsInner_sum_right, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hre : opInner (omegaOp kappaHalf (σ₁ ⊗ₖ σ₂)) A (V₁ q.1 ⊗ₖ V₂ q.2) =
      ((RCLike.re (opInner (omegaOp kappaHalf (σ₁ ⊗ₖ σ₂)) A (V₁ q.1 ⊗ₖ V₂ q.2)) : ℝ) : ℂ) :=
    (opInner_omegaOp_symm_re isOperatorKappa_kappaHalf (σ₁ ⊗ₖ σ₂) hA
      ((hV₁h q.1).kronecker (hV₂h q.2))).symm
  rw [map_smul, hsInner_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← hsInner_apply,
    ← opInner_apply, hre, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re,
    opInner_omegaOp_symm_real, ← hc q]
  ring

private lemma nontrivial_of_fin_sq_ne_zero {m : Type*} [Fintype m]
    {j : Fin (Fintype.card m ^ 2)} (hj : j.val ≠ 0) : Nontrivial m := by
  rw [← Fintype.one_lt_card_iff_nontrivial]; by_contra hle
  have hsq : Fintype.card m ^ 2 ≤ 1 := by simpa using Nat.pow_le_pow_left (Nat.le_of_not_lt hle) 2
  exact absurd j.isLt (not_lt.mpr (hsq.trans (Nat.pos_of_ne_zero hj)))

private lemma upsilonOp_half_eigenvalue_le_sdpiConst {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hE : Matrix.IsQuantumChannel E) {σ : Matrix m m ℂ} (hσ_dm : σ.IsDensityMatrix)
    (hσ : σ.PosDef) (hEσ : (E σ).PosDef)
    (V : Fin (Fintype.card m ^ 2) → Matrix m m ℂ) (θ : Fin (Fintype.card m ^ 2) → ℝ)
    (hθ_anti : Antitone θ)
    (hV0 : V ⟨0, pow_pos (Fintype.card_pos_iff.mpr hσ_dm.nonempty) 2⟩ = σ)
    (hVh : ∀ j, (V j).IsHermitian)
    (hV_orth : ∀ j k, opInner (omegaOp kappaHalf σ) (V j) (V k) = if j = k then 1 else 0)
    (hV_eig : ∀ j, upsilonOp kappaHalf E σ (V j) = (θ j : ℂ) • V j)
    {j : Fin (Fintype.card m ^ 2)} (hj : j.val ≠ 0) : θ j ≤ sdpiConst kappaHalf E σ := by
  have := nontrivial_of_fin_sq_ne_zero hj
  rw [sdpi_variational_of_eigenbasis isOperatorKappa_kappaHalf hE hσ_dm hσ hEσ V θ
    hθ_anti hV0 hVh hV_orth hV_eig]
  exact hθ_anti (Fin.mk_le_mk.mpr (Nat.pos_of_ne_zero hj))

/-- Multiplicative contraction on doubly traceless Hermitian matrices for $\kappa = \kappa_{1/2}$:
`Re ⟨(E₁ ⊗ E₂)(A), Ω_{E₁(σ₁) ⊗ E₂(σ₂)}^{κ_{1/2}}((E₁ ⊗ E₂)(A))⟩_HS ≤
η_{1/2}(E₁, σ₁) η_{1/2}(E₂, σ₂) Re ⟨A, Ω_{σ₁ ⊗ σ₂}^{κ_{1/2}}(A)⟩_HS`. -/
theorem re_hsInner_omegaOp_half_tensorMap_traceless
    {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    {E₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ} {E₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hE₁ : Matrix.IsQuantumChannel E₁) (hE₂ : Matrix.IsQuantumChannel E₂)
    {σ₁ : Matrix m₁ m₁ ℂ} {σ₂ : Matrix m₂ m₂ ℂ}
    (hσ₁_dm : σ₁.IsDensityMatrix) (hσ₁ : σ₁.PosDef) (hEσ₁ : (E₁ σ₁).PosDef)
    (hσ₂_dm : σ₂.IsDensityMatrix) (hσ₂ : σ₂.PosDef) (hEσ₂ : (E₂ σ₂).PosDef)
    {A : Matrix (m₁ × m₂) (m₁ × m₂) ℂ} (hA : A.IsHermitian)
    (hAL : A.partialTraceLeft = 0) (hAR : A.partialTraceRight = 0) :
    RCLike.re (hsInner (tensorMap E₁ E₂ A)
        (omegaOp kappaHalf (E₁ σ₁ ⊗ₖ E₂ σ₂) (tensorMap E₁ E₂ A))) ≤
      (sdpiConst kappaHalf E₁ σ₁ * sdpiConst kappaHalf E₂ σ₂) *
        RCLike.re (hsInner A (omegaOp kappaHalf (σ₁ ⊗ₖ σ₂) A)) := by
  obtain ⟨V₁, θ₁, hθ₁_anti, _, hV₁0, hV₁h, hV₁_orth, hV₁_eig, _⟩ :=
    exists_upsilonOp_eigenbasis isOperatorKappa_kappaHalf hE₁ hσ₁_dm hσ₁ hEσ₁
  obtain ⟨V₂, θ₂, hθ₂_anti, _, hV₂0, hV₂h, hV₂_orth, hV₂_eig, hθ₂_bnd⟩ :=
    exists_upsilonOp_eigenbasis isOperatorKappa_kappaHalf hE₂ hσ₂_dm hσ₂ hEσ₂
  obtain ⟨c, hc, hnorm_sq, hlhs_eq⟩ := kron_upsilonOp_half_expansion hE₁ hE₂ hσ₁ hEσ₁ hσ₂ hEσ₂
    V₁ θ₁ hV₁h hV₁_orth hV₁_eig V₂ θ₂ hV₂h hV₂_orth hV₂_eig hA
  rw [hlhs_eq, hnorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases hp1 : p.1.val = 0
  · simp [show c p = 0 by rw [hc, show p.1 = ⟨0, pow_pos (Fintype.card_pos_iff.mpr
      hσ₁_dm.nonempty) 2⟩ from Fin.ext hp1, hV₁0, opInner_half_kron_left_unit hσ₁ hσ₂ _ hAL,
      map_zero]]
  · by_cases hp2 : p.2.val = 0
    · simp [show c p = 0 by rw [hc, show p.2 = ⟨0, pow_pos (Fintype.card_pos_iff.mpr
        hσ₂_dm.nonempty) 2⟩ from Fin.ext hp2, hV₂0, opInner_half_kron_right_unit hσ₁ hσ₂ _ hAR,
        map_zero]]
    · have h1 := upsilonOp_half_eigenvalue_le_sdpiConst hE₁ hσ₁_dm hσ₁ hEσ₁ V₁ θ₁ hθ₁_anti
        hV₁0 hV₁h hV₁_orth hV₁_eig hp1
      have h2 := upsilonOp_half_eigenvalue_le_sdpiConst hE₂ hσ₂_dm hσ₂ hEσ₂ V₂ θ₂ hθ₂_anti
        hV₂0 hV₂h hV₂_orth hV₂_eig hp2
      exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (hθ₂_bnd p.2).1
        (sdpiConst_nonneg isOperatorKappa_kappaHalf E₁ hσ₁_dm hσ₁ hEσ₁)) (sq_nonneg _)

/-- **Theorem `thm::chisq_tensorize` Case (i)** (binary $N = 2$): for $\kappa = \kappa_{1/2}$ and
any quantum channels $\mathcal{E}_1, \mathcal{E}_2$ with $\sigma_j, \mathcal{E}_j(\sigma_j) > 0$,
`sdpiConst kappaHalf (tensorMap E₁ E₂) (σ₁ ⊗ₖ σ₂) =
max (sdpiConst kappaHalf E₁ σ₁) (sdpiConst kappaHalf E₂ σ₂)`. -/
theorem sdpiConst_tensorMap_half {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype n₁] [DecidableEq n₁] [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    {E₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ} {E₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hE₁ : Matrix.IsQuantumChannel E₁) (hE₂ : Matrix.IsQuantumChannel E₂)
    {σ₁ : Matrix m₁ m₁ ℂ} {σ₂ : Matrix m₂ m₂ ℂ}
    (hσ₁_dm : σ₁.IsDensityMatrix) (hσ₁ : σ₁.PosDef) (hEσ₁ : (E₁ σ₁).PosDef)
    (hσ₂_dm : σ₂.IsDensityMatrix) (hσ₂ : σ₂.PosDef) (hEσ₂ : (E₂ σ₂).PosDef) :
    sdpiConst kappaHalf (tensorMap E₁ E₂) (σ₁ ⊗ₖ σ₂) =
      max (sdpiConst kappaHalf E₁ σ₁) (sdpiConst kappaHalf E₂ σ₂) := by
  have hlower := max_le
    (sdpiConst_tensorMap_ge_left isOperatorKappa_kappaHalf hE₁ hE₂ hσ₁_dm hσ₁ hEσ₁ hσ₂_dm hσ₂ hEσ₂)
    (sdpiConst_tensorMap_ge_right isOperatorKappa_kappaHalf hE₁ hE₂ hσ₁_dm hσ₁ hEσ₁ hσ₂_dm hσ₂ hEσ₂)
  have hσ_dm := isDensityMatrix_kronecker hσ₁_dm hσ₂_dm
  have hσ := hσ₁.kronecker hσ₂
  have hEσ : (tensorMap E₁ E₂ (σ₁ ⊗ₖ σ₂)).PosDef := by
    rw [tensorMap_kronecker]; exact hEσ₁.kronecker hEσ₂
  obtain ⟨V₁, θ₁, hθ₁_anti, _, hV₁0, hV₁h, hV₁_orth, hV₁_eig, hθ₁_bnd⟩ :=
    exists_upsilonOp_eigenbasis isOperatorKappa_kappaHalf hE₁ hσ₁_dm hσ₁ hEσ₁
  obtain ⟨V₂, θ₂, hθ₂_anti, _, hV₂0, hV₂h, hV₂_orth, hV₂_eig, hθ₂_bnd⟩ :=
    exists_upsilonOp_eigenbasis isOperatorKappa_kappaHalf hE₂ hσ₂_dm hσ₂ hEσ₂
  refine le_antisymm ?_ hlower
  rw [sdpiConst_eq_sSup_sdpiRatio isOperatorKappa_kappaHalf (tensorMap E₁ E₂) hσ_dm hσ hEσ]
  refine Real.sSup_le ?_
    (le_trans (sdpiConst_nonneg isOperatorKappa_kappaHalf E₁ hσ₁_dm hσ₁ hEσ₁) (le_max_left _ _))
  rintro r ⟨A, hA, hAtr, hAne, rfl⟩
  obtain ⟨c, hc, hnorm_sq, hlhs_eq⟩ := kron_upsilonOp_half_expansion hE₁ hE₂ hσ₁ hEσ₁ hσ₂ hEσ₂
    V₁ θ₁ hV₁h hV₁_orth hV₁_eig V₂ θ₂ hV₂h hV₂_orth hV₂_eig hA
  rw [sdpiRatio_def, div_le_iff₀ (hsInner_omegaOp_pos isOperatorKappa_kappaHalf hσ hAne),
    tensorMap_kronecker, hlhs_eq, hnorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases hp1 : p.1.val = 0
  · by_cases hp2 : p.2.val = 0
    · simp [show c p = 0 by rw [hc, show p.1 = ⟨0, pow_pos (Fintype.card_pos_iff.mpr
        hσ₁_dm.nonempty) 2⟩ from Fin.ext hp1, show p.2 = ⟨0, pow_pos (Fintype.card_pos_iff.mpr
        hσ₂_dm.nonempty) 2⟩ from Fin.ext hp2, hV₁0, hV₂0, opInner_apply,
        hsInner_omegaOp_unit_left isOperatorKappa_kappaHalf hσ, hAtr, map_zero]]
    · have h2 := upsilonOp_half_eigenvalue_le_sdpiConst hE₂ hσ₂_dm hσ₂ hEσ₂ V₂ θ₂ hθ₂_anti
        hV₂0 hV₂h hV₂_orth hV₂_eig hp2
      have hprod : θ₁ p.1 * θ₂ p.2 ≤ sdpiConst kappaHalf E₂ σ₂ := by
        simpa using mul_le_mul (hθ₁_bnd p.1).2 h2 (hθ₂_bnd p.2).1 zero_le_one
      exact mul_le_mul_of_nonneg_right (hprod.trans (le_max_right _ _)) (sq_nonneg _)
  · have h1 := upsilonOp_half_eigenvalue_le_sdpiConst hE₁ hσ₁_dm hσ₁ hEσ₁ V₁ θ₁ hθ₁_anti
      hV₁0 hV₁h hV₁_orth hV₁_eig hp1
    have hprod : θ₁ p.1 * θ₂ p.2 ≤ sdpiConst kappaHalf E₁ σ₁ := by
      simpa using mul_le_mul h1 (hθ₂_bnd p.2).2 (hθ₂_bnd p.2).1
        (sdpiConst_nonneg isOperatorKappa_kappaHalf E₁ hσ₁_dm hσ₁ hEσ₁)
    exact mul_le_mul_of_nonneg_right (hprod.trans (le_max_left _ _)) (sq_nonneg _)

end KappaHalfCase

/-! ### 3. Reduction Lemma (`lem::tilde_H`) and Binary Case (ii) -/

section TildeHReductionAndQC

/-- The real subspace $\mathcal{H}_{m_1}^0 \otimes \mathcal{H}_{m_2}^0$ spanned by Kronecker
products $A_1 \otimes A_2$ of traceless Hermitian matrices. -/
def tracelessKronSpan (m₁ m₂ : Type*) [Fintype m₁] [Fintype m₂] :
    Submodule ℝ (Matrix (m₁ × m₂) (m₁ × m₂) ℂ) :=
  Submodule.span ℝ {X : Matrix (m₁ × m₂) (m₁ × m₂) ℂ |
    ∃ (A₁ : Matrix m₁ m₁ ℂ) (A₂ : Matrix m₂ m₂ ℂ),
      A₁.IsHermitian ∧ A₁.trace = 0 ∧ A₂.IsHermitian ∧ A₂.trace = 0 ∧ X = A₁ ⊗ₖ A₂}

/-- Definitional expansion of `tracelessKronSpan`. -/
theorem tracelessKronSpan_def (m₁ m₂ : Type*) [Fintype m₁] [Fintype m₂] :
    tracelessKronSpan m₁ m₂ = Submodule.span ℝ {X : Matrix (m₁ × m₂) (m₁ × m₂) ℂ |
      ∃ (A₁ : Matrix m₁ m₁ ℂ) (A₂ : Matrix m₂ m₂ ℂ),
        A₁.IsHermitian ∧ A₁.trace = 0 ∧ A₂.IsHermitian ∧ A₂.trace = 0 ∧ X = A₁ ⊗ₖ A₂} := by
  rfl

private lemma trace_eq_zero_of_orth_unit {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {σ : Matrix m m ℂ} (hσ : σ.PosDef) {V : Fin (Fintype.card m ^ 2) → Matrix m m ℂ}
    (hV0 : V ⟨0, pow_pos Fintype.card_pos 2⟩ = σ)
    (hV_orth : ∀ j k, opInner (omegaOp kappaHalf σ) (V j) (V k) = if j = k then 1 else 0)
    {j : Fin (Fintype.card m ^ 2)} (hj : j.val ≠ 0) : (V j).trace = 0 := by
  have hne : (⟨0, pow_pos Fintype.card_pos 2⟩ : Fin (Fintype.card m ^ 2)) ≠ j :=
    fun h ↦ hj (congrArg Fin.val h).symm
  have h0 := hV_orth ⟨0, pow_pos Fintype.card_pos 2⟩ j
  rwa [ite_eq_right fun h ↦ absurd h hne, hV0, opInner_apply,
    hsInner_omegaOp_unit_left isOperatorKappa_kappaHalf hσ] at h0

/-- Membership characterization for `tracelessKronSpan m₁ m₂`: a bipartite matrix lies in
$\mathcal{H}_{m_1}^0 \otimes \mathcal{H}_{m_2}^0$ iff it is Hermitian with vanishing both-side
partial traces. -/
@[simp, grind =]
theorem mem_tracelessKronSpan_iff {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    {A : Matrix (m₁ × m₂) (m₁ × m₂) ℂ} :
    A ∈ tracelessKronSpan m₁ m₂ ↔
      A.IsHermitian ∧ A.partialTraceLeft = 0 ∧ A.partialTraceRight = 0 := by
  classical
  constructor
  · intro hmem; rw [tracelessKronSpan_def] at hmem
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro X ⟨A₁, A₂, hA₁, hA₁tr, hA₂, hA₂tr, rfl⟩
      exact ⟨hA₁.kronecker hA₂, by rw [Matrix.partialTraceLeft_kronecker, hA₁tr, zero_smul],
        by rw [Matrix.partialTraceRight_kronecker, hA₂tr, zero_smul]⟩
    · exact ⟨Matrix.isHermitian_zero, Matrix.partialTraceLeft_zero, Matrix.partialTraceRight_zero⟩
    · rintro X Y _ _ ⟨hXh, hXL, hXR⟩ ⟨hYh, hYL, hYR⟩
      exact ⟨hXh.add hYh, by rw [Matrix.partialTraceLeft_add, hXL, hYL, add_zero],
        by rw [Matrix.partialTraceRight_add, hXR, hYR, add_zero]⟩
    · rintro c X _ ⟨hXh, hXL, hXR⟩
      exact ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hXh.eq],
        by rw [Matrix.partialTraceLeft_smul, hXL, smul_zero],
        by rw [Matrix.partialTraceRight_smul, hXR, smul_zero]⟩
  · rintro ⟨hA, hAL, hAR⟩
    rcases isEmpty_or_nonempty m₁ with _ | _
    · rw [show A = 0 from by ext ⟨i, _⟩; exact IsEmpty.elim ‹_› i]; exact Submodule.zero_mem _
    rcases isEmpty_or_nonempty m₂ with _ | _
    · rw [show A = 0 from by ext ⟨_, j⟩; exact IsEmpty.elim ‹_› j]; exact Submodule.zero_mem _
    let σ₁ : Matrix m₁ m₁ ℂ := (Fintype.card m₁ : ℝ)⁻¹ • 1
    let σ₂ : Matrix m₂ m₂ ℂ := (Fintype.card m₂ : ℝ)⁻¹ • 1
    have hσ₁ : σ₁.PosDef := Matrix.posDef_inv_card_smul_one
    have hσ₂ : σ₂.PosDef := Matrix.posDef_inv_card_smul_one
    obtain ⟨V₁, _, _, _, hV₁0, hV₁h, hV₁_orth, _, _⟩ := exists_upsilonOp_eigenbasis
      isOperatorKappa_kappaHalf (Matrix.IsQuantumChannel.id (m := m₁))
      Matrix.isDensityMatrix_inv_card_smul_one hσ₁ (by simpa using hσ₁)
    obtain ⟨V₂, _, _, _, hV₂0, hV₂h, hV₂_orth, _, _⟩ := exists_upsilonOp_eigenbasis
      isOperatorKappa_kappaHalf (Matrix.IsQuantumChannel.id (m := m₂))
      Matrix.isDensityMatrix_inv_card_smul_one hσ₂ (by simpa using hσ₂)
    obtain ⟨c, hc, hA_repr, _⟩ :=
      kron_herm_expansion hσ₁ hσ₂ V₁ V₂ hV₁h hV₂h hV₁_orth hV₂_orth hA
    rw [hA_repr]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    by_cases hp1 : p.1.val = 0
    · have hc0 : c p = 0 := by
        rw [hc, show p.1 = ⟨0, pow_pos Fintype.card_pos 2⟩ from Fin.ext hp1, hV₁0,
          opInner_half_kron_left_unit hσ₁ hσ₂ _ hAL, map_zero]
      simp [hc0]
    · by_cases hp2 : p.2.val = 0
      · have hc0 : c p = 0 := by
          rw [hc, show p.2 = ⟨0, pow_pos Fintype.card_pos 2⟩ from Fin.ext hp2, hV₂0,
            opInner_half_kron_right_unit hσ₁ hσ₂ _ hAR, map_zero]
        simp [hc0]
      · rw [Complex.coe_smul]
        exact Submodule.smul_mem _ (c p) (Submodule.subset_span
          ⟨V₁ p.1, V₂ p.2, hV₁h p.1, trace_eq_zero_of_orth_unit hσ₁ hV₁0 hV₁_orth hp1,
            hV₂h p.2, trace_eq_zero_of_orth_unit hσ₂ hV₂0 hV₂_orth hp2, rfl⟩)

/-- Orthogonal decomposition (`eqn::H_decomp` and `eqn::H_Upsilon_H_expansion`) of
$\langle \mathcal{E}(A), \Omega_{\mathcal{E}(\sigma)}^{\kappa}(\mathcal{E}(A))
\rangle_{\mathrm{HS}}$ along $A = \sigma_1 \otimes A_2 + A_1 \otimes \sigma_2 + \tilde{A}$. -/
theorem hsInner_tensorMap_omegaOp_decomp {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype n₁] [DecidableEq n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
    (κ : ℝ → ℝ) {E₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ}
    {E₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hE₁ : Matrix.IsTracePreservingMap E₁) (hE₂ : Matrix.IsTracePreservingMap E₂)
    {σ₁ : Matrix m₁ m₁ ℂ} {σ₂ : Matrix m₂ m₂ ℂ}
    (hσ₁_dm : σ₁.IsDensityMatrix) (hEσ₁ : (E₁ σ₁).PosDef)
    (hσ₂_dm : σ₂.IsDensityMatrix) (hEσ₂ : (E₂ σ₂).PosDef)
    {A : Matrix (m₁ × m₂) (m₁ × m₂) ℂ} (hAtr : A.trace = 0) :
    let A₁ := A.partialTraceRight
    let A₂ := A.partialTraceLeft
    let Atilde := A - σ₁ ⊗ₖ A₂ - A₁ ⊗ₖ σ₂
    hsInner (tensorMap E₁ E₂ A) (omegaOp κ (E₁ σ₁ ⊗ₖ E₂ σ₂) (tensorMap E₁ E₂ A)) =
      hsInner (E₂ A₂) (omegaOp κ (E₂ σ₂) (E₂ A₂)) +
        hsInner (E₁ A₁) (omegaOp κ (E₁ σ₁) (E₁ A₁)) +
        hsInner (tensorMap E₁ E₂ Atilde)
          (omegaOp κ (E₁ σ₁ ⊗ₖ E₂ σ₂) (tensorMap E₁ E₂ Atilde)) := by
  intro A₁ A₂ Atilde
  let E := tensorMap E₁ E₂; let τ₁ := E₁ σ₁; let τ₂ := E₂ σ₂; let τ := τ₁ ⊗ₖ τ₂
  have hA₁_tr : A₁.trace = 0 := (Matrix.trace_partialTraceRight A).trans hAtr
  have hA₂_tr : A₂.trace = 0 := (Matrix.trace_partialTraceLeft A).trans hAtr
  have hAtilde_L : Atilde.partialTraceLeft = 0 := by
    simp only [Atilde, partialTraceLeft_sub, Matrix.partialTraceLeft_kronecker,
      hσ₁_dm.trace, one_smul, hA₁_tr, zero_smul, sub_self, A₂]
  have hAtilde_R : Atilde.partialTraceRight = 0 := by
    simp only [Atilde, partialTraceRight_sub, Matrix.partialTraceRight_kronecker,
      hA₂_tr, zero_smul, sub_zero, hσ₂_dm.trace, one_smul, sub_self, A₁]
  have hX₁_L : (E (A₁ ⊗ₖ σ₂)).partialTraceLeft = 0 := by
    rw [tensorMap_kronecker, Matrix.partialTraceLeft_kronecker, hE₁ A₁, hA₁_tr, zero_smul]
  have hAtilde_EL : (E Atilde).partialTraceLeft = 0 := by
    rw [tensorMap_partialTraceLeft hE₁, hAtilde_L, map_zero]
  have hAtilde_ER : (E Atilde).partialTraceRight = 0 := by
    rw [tensorMap_partialTraceRight E₁ hE₂, hAtilde_R, map_zero]
  have hcross_L (X : Matrix (n₁ × n₂) (n₁ × n₂) ℂ) (hXL : X.partialTraceLeft = 0) :
      hsInner X (omegaOp κ τ (E (σ₁ ⊗ₖ A₂))) = 0 ∧
        hsInner (E (σ₁ ⊗ₖ A₂)) (omegaOp κ τ X) = 0 := ⟨by
    rw [tensorMap_kronecker, omegaOp_kronecker_left κ hEσ₁ hEσ₂, hsInner_right_one_kronecker,
      hXL, hsInner_apply, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero], by
    rw [hsInner_omegaOp_self_symm, tensorMap_kronecker, omegaOp_kronecker_left κ hEσ₁ hEσ₂,
      hsInner_one_kronecker, hXL, hsInner_apply, Matrix.mul_zero, Matrix.trace_zero]⟩
  have hcross_R (X : Matrix (n₁ × n₂) (n₁ × n₂) ℂ) (hXR : X.partialTraceRight = 0) :
      hsInner X (omegaOp κ τ (E (A₁ ⊗ₖ σ₂))) = 0 ∧
        hsInner (E (A₁ ⊗ₖ σ₂)) (omegaOp κ τ X) = 0 := ⟨by
    rw [tensorMap_kronecker, omegaOp_kronecker_right κ hEσ₁ hEσ₂, hsInner_right_kronecker_one,
      hXR, hsInner_apply, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero], by
    rw [hsInner_omegaOp_self_symm, tensorMap_kronecker, omegaOp_kronecker_right κ hEσ₁ hEσ₂,
      hsInner_kronecker_one, hXR, hsInner_apply, Matrix.mul_zero, Matrix.trace_zero]⟩
  have hdiag_L : hsInner (E (σ₁ ⊗ₖ A₂)) (omegaOp κ τ (E (σ₁ ⊗ₖ A₂))) =
      hsInner (E₂ A₂) (omegaOp κ τ₂ (E₂ A₂)) := by
    rw [tensorMap_kronecker, omegaOp_kronecker_left κ hEσ₁ hEσ₂, hsInner_right_one_kronecker,
      Matrix.partialTraceLeft_kronecker, (hE₁ σ₁).trans hσ₁_dm.trace, one_smul]
  have hdiag_R : hsInner (E (A₁ ⊗ₖ σ₂)) (omegaOp κ τ (E (A₁ ⊗ₖ σ₂))) =
      hsInner (E₁ A₁) (omegaOp κ τ₁ (E₁ A₁)) := by
    rw [tensorMap_kronecker, omegaOp_kronecker_right κ hEσ₁ hEσ₂, hsInner_right_kronecker_one,
      Matrix.partialTraceRight_kronecker, (hE₂ σ₂).trans hσ₂_dm.trace, one_smul]
  have hEA : E A = E (σ₁ ⊗ₖ A₂) + E (A₁ ⊗ₖ σ₂) + E Atilde := by
    rw [show A = σ₁ ⊗ₖ A₂ + A₁ ⊗ₖ σ₂ + Atilde from by dsimp only [Atilde]; abel]
    simp only [map_add]
  have hbilin (U V : Matrix (n₁ × n₂) (n₁ × n₂) ℂ) :
      hsInner (U + V) (omegaOp κ τ (U + V)) =
        hsInner U (omegaOp κ τ U) + hsInner U (omegaOp κ τ V) +
          hsInner V (omegaOp κ τ U) + hsInner V (omegaOp κ τ V) := by
    rw [map_add, hsInner_add_left, hsInner_add_right, hsInner_add_right]; ring
  rw [hEA, hbilin (E (σ₁ ⊗ₖ A₂) + E (A₁ ⊗ₖ σ₂)) (E Atilde),
    hbilin (E (σ₁ ⊗ₖ A₂)) (E (A₁ ⊗ₖ σ₂)),
    (hcross_L (E (A₁ ⊗ₖ σ₂)) hX₁_L).2, (hcross_L (E (A₁ ⊗ₖ σ₂)) hX₁_L).1, add_zero, add_zero,
    hsInner_add_left, (hcross_L (E Atilde) hAtilde_EL).2, (hcross_R (E Atilde) hAtilde_ER).2,
    add_zero, map_add, hsInner_add_right, (hcross_L (E Atilde) hAtilde_EL).1,
    (hcross_R (E Atilde) hAtilde_ER).1, add_zero, hdiag_L, hdiag_R, add_zero, add_zero]

/-- Orthogonal decomposition (`eqn::hh`) of $\langle A, \Omega_{\sigma_1 \otimes \sigma_2}^{\kappa}
(A) \rangle_{\mathrm{HS}}$ along $A = \sigma_1 \otimes A_2 + A_1 \otimes \sigma_2 + \tilde{A}$. -/
theorem hsInner_omegaOp_decomp {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] (κ : ℝ → ℝ) {σ₁ : Matrix m₁ m₁ ℂ} {σ₂ : Matrix m₂ m₂ ℂ}
    (hσ₁_dm : σ₁.IsDensityMatrix) (hσ₁ : σ₁.PosDef)
    (hσ₂_dm : σ₂.IsDensityMatrix) (hσ₂ : σ₂.PosDef)
    {A : Matrix (m₁ × m₂) (m₁ × m₂) ℂ} (hAtr : A.trace = 0) :
    let A₁ := A.partialTraceRight
    let A₂ := A.partialTraceLeft
    let Atilde := A - σ₁ ⊗ₖ A₂ - A₁ ⊗ₖ σ₂
    hsInner A (omegaOp κ (σ₁ ⊗ₖ σ₂) A) =
      hsInner A₂ (omegaOp κ σ₂ A₂) + hsInner A₁ (omegaOp κ σ₁ A₁) +
        hsInner Atilde (omegaOp κ (σ₁ ⊗ₖ σ₂) Atilde) := by
  simpa only [tensorMap_id, LinearMap.id_apply] using
    hsInner_tensorMap_omegaOp_decomp κ (E₁ := LinearMap.id) (E₂ := LinearMap.id)
      (fun _ ↦ rfl) (fun _ ↦ rfl) hσ₁_dm hσ₁ hσ₂_dm hσ₂ hAtr

/-- **Reduction Lemma `lem::tilde_H`**: to prove
`sdpiConst κ (tensorMap E₁ E₂) (σ₁ ⊗ₖ σ₂) ≤ max (sdpiConst κ E₁ σ₁) (sdpiConst κ E₂ σ₂)`,
it suffices to establish the contraction inequality (`eqn::generic_alpha_suff_cond`) on the
doubly traceless subspace `tracelessKronSpan m₁ m₂`. -/
theorem tildeH_reduction {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype n₁] [DecidableEq n₁] [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ} {E₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hE₁ : Matrix.IsQuantumChannel E₁) (hE₂ : Matrix.IsQuantumChannel E₂)
    {σ₁ : Matrix m₁ m₁ ℂ} {σ₂ : Matrix m₂ m₂ ℂ}
    (hσ₁_dm : σ₁.IsDensityMatrix) (hσ₁ : σ₁.PosDef) (hEσ₁ : (E₁ σ₁).PosDef)
    (hσ₂_dm : σ₂.IsDensityMatrix) (hσ₂ : σ₂.PosDef) (hEσ₂ : (E₂ σ₂).PosDef)
    (htilde : ∀ A ∈ tracelessKronSpan m₁ m₂,
      RCLike.re (hsInner (tensorMap E₁ E₂ A)
          (omegaOp κ (E₁ σ₁ ⊗ₖ E₂ σ₂) (tensorMap E₁ E₂ A))) ≤
        max (sdpiConst κ E₁ σ₁) (sdpiConst κ E₂ σ₂) *
          RCLike.re (hsInner A (omegaOp κ (σ₁ ⊗ₖ σ₂) A))) :
    sdpiConst κ (tensorMap E₁ E₂) (σ₁ ⊗ₖ σ₂) ≤
      max (sdpiConst κ E₁ σ₁) (sdpiConst κ E₂ σ₂) := by
  have hσ_dm := isDensityMatrix_kronecker hσ₁_dm hσ₂_dm
  have hσ := hσ₁.kronecker hσ₂
  have hEσ : (tensorMap E₁ E₂ (σ₁ ⊗ₖ σ₂)).PosDef := by
    rw [tensorMap_kronecker]; exact hEσ₁.kronecker hEσ₂
  rw [sdpiConst_eq_sSup_sdpiRatio hκ (tensorMap E₁ E₂) hσ_dm hσ hEσ]
  refine Real.sSup_le ?_ (le_trans (sdpiConst_nonneg hκ E₁ hσ₁_dm hσ₁ hEσ₁) (le_max_left _ _))
  rintro r ⟨A, hA, hAtr, hAne, rfl⟩
  let A₁ := A.partialTraceRight; let A₂ := A.partialTraceLeft
  let Atilde := A - σ₁ ⊗ₖ A₂ - A₁ ⊗ₖ σ₂
  have hA₁_h : A₁.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.partialTraceRight_conjTranspose, hA.eq]
  have hA₂_h : A₂.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.partialTraceLeft_conjTranspose, hA.eq]
  have hA₁_tr : A₁.trace = 0 := (Matrix.trace_partialTraceRight A).trans hAtr
  have hA₂_tr : A₂.trace = 0 := (Matrix.trace_partialTraceLeft A).trans hAtr
  have hAtilde_mem : Atilde ∈ tracelessKronSpan m₁ m₂ := by
    rw [mem_tracelessKronSpan_iff]
    refine ⟨(hA.sub (hσ₁.isHermitian.kronecker hA₂_h)).sub
        (hA₁_h.kronecker hσ₂.isHermitian), ?_, ?_⟩
    · simp only [Atilde, partialTraceLeft_sub, Matrix.partialTraceLeft_kronecker,
        hσ₁_dm.trace, one_smul, hA₁_tr, zero_smul, sub_self, A₂]
    · simp only [Atilde, partialTraceRight_sub, Matrix.partialTraceRight_kronecker,
        hA₂_tr, zero_smul, sub_zero, hσ₂_dm.trace, one_smul, sub_self, A₁]
  have hnum := congrArg RCLike.re (hsInner_tensorMap_omegaOp_decomp κ hE₁.2 hE₂.2 hσ₁_dm hEσ₁
    hσ₂_dm hEσ₂ hAtr)
  have hden := congrArg RCLike.re (hsInner_omegaOp_decomp κ hσ₁_dm hσ₁ hσ₂_dm hσ₂ hAtr)
  simp only [map_add] at hnum hden
  let ηmax := max (sdpiConst κ E₁ σ₁) (sdpiConst κ E₂ σ₂)
  have hbound₂ : RCLike.re (hsInner (E₂ A₂) (omegaOp κ (E₂ σ₂) (E₂ A₂))) ≤
      ηmax * RCLike.re (hsInner A₂ (omegaOp κ σ₂ A₂)) :=
    (re_hsInner_omegaOp_channel_le_sdpiConst hκ hE₂ hσ₂_dm hσ₂ hEσ₂ hA₂_tr).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hsInner_omegaOp_nonneg hκ hσ₂.posSemidef A₂))
  have hbound₁ : RCLike.re (hsInner (E₁ A₁) (omegaOp κ (E₁ σ₁) (E₁ A₁))) ≤
      ηmax * RCLike.re (hsInner A₁ (omegaOp κ σ₁ A₁)) :=
    (re_hsInner_omegaOp_channel_le_sdpiConst hκ hE₁ hσ₁_dm hσ₁ hEσ₁ hA₁_tr).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hsInner_omegaOp_nonneg hκ hσ₁.posSemidef A₁))
  rw [sdpiRatio_def, div_le_iff₀ (hsInner_omegaOp_pos hκ hσ hAne), tensorMap_kronecker, hnum, hden]
  calc RCLike.re (hsInner (E₂ A₂) (omegaOp κ (E₂ σ₂) (E₂ A₂))) +
        RCLike.re (hsInner (E₁ A₁) (omegaOp κ (E₁ σ₁) (E₁ A₁))) +
        RCLike.re (hsInner (tensorMap E₁ E₂ Atilde)
          (omegaOp κ (E₁ σ₁ ⊗ₖ E₂ σ₂) (tensorMap E₁ E₂ Atilde)))
      ≤ ηmax * RCLike.re (hsInner A₂ (omegaOp κ σ₂ A₂)) +
          ηmax * RCLike.re (hsInner A₁ (omegaOp κ σ₁ A₁)) +
          ηmax * RCLike.re (hsInner Atilde (omegaOp κ (σ₁ ⊗ₖ σ₂) Atilde)) :=
        add_le_add (add_le_add hbound₂ hbound₁) (htilde Atilde hAtilde_mem)
    _ = ηmax * (RCLike.re (hsInner A₂ (omegaOp κ σ₂ A₂)) +
          RCLike.re (hsInner A₁ (omegaOp κ σ₁ A₁)) +
          RCLike.re (hsInner Atilde (omegaOp κ (σ₁ ⊗ₖ σ₂) Atilde))) := by ring

/-- Binary tensorization equality from `tracelessKronSpan` contraction (combining
`tildeH_reduction` with `sdpiConst_tensorMap_ge_left` and `sdpiConst_tensorMap_ge_right`). -/
theorem sdpiConst_tensorMap_eq_max_of_traceless {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype n₁] [DecidableEq n₁] [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ} {E₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hE₁ : Matrix.IsQuantumChannel E₁) (hE₂ : Matrix.IsQuantumChannel E₂)
    {σ₁ : Matrix m₁ m₁ ℂ} {σ₂ : Matrix m₂ m₂ ℂ}
    (hσ₁_dm : σ₁.IsDensityMatrix) (hσ₁ : σ₁.PosDef) (hEσ₁ : (E₁ σ₁).PosDef)
    (hσ₂_dm : σ₂.IsDensityMatrix) (hσ₂ : σ₂.PosDef) (hEσ₂ : (E₂ σ₂).PosDef)
    (htilde : ∀ A ∈ tracelessKronSpan m₁ m₂,
      RCLike.re (hsInner (tensorMap E₁ E₂ A)
          (omegaOp κ (E₁ σ₁ ⊗ₖ E₂ σ₂) (tensorMap E₁ E₂ A))) ≤
        max (sdpiConst κ E₁ σ₁) (sdpiConst κ E₂ σ₂) *
          RCLike.re (hsInner A (omegaOp κ (σ₁ ⊗ₖ σ₂) A))) :
    sdpiConst κ (tensorMap E₁ E₂) (σ₁ ⊗ₖ σ₂) =
      max (sdpiConst κ E₁ σ₁) (sdpiConst κ E₂ σ₂) :=
  le_antisymm
    (tildeH_reduction hκ hE₁ hE₂ hσ₁_dm hσ₁ hEσ₁ hσ₂_dm hσ₂ hEσ₂ htilde)
    (max_le
      (sdpiConst_tensorMap_ge_left hκ hE₁ hE₂ hσ₁_dm hσ₁ hEσ₁ hσ₂_dm hσ₂ hEσ₂)
      (sdpiConst_tensorMap_ge_right hκ hE₁ hE₂ hσ₁_dm hσ₁ hEσ₁ hσ₂_dm hσ₂ hEσ₂))

/-- **Theorem `thm::chisq_tensorize` Case (ii)** (binary $N = 2$): for $\kappa \in \mathcal{K}$
with $\kappa \ge \kappa_{1/2}$ on $(0, \infty)$ and any quantum-classical (QC) channels
$\mathcal{E}_1, \mathcal{E}_2$ with $\sigma_j, \mathcal{E}_j(\sigma_j) > 0$,
`sdpiConst κ (tensorMap E₁ E₂) (σ₁ ⊗ₖ σ₂) = max (sdpiConst κ E₁ σ₁) (sdpiConst κ E₂ σ₂)`. -/
theorem sdpiConst_tensorMap_qc {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    (hge : ∀ x ∈ Set.Ioi (0 : ℝ), kappaHalf x ≤ κ x)
    {E₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ} {E₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ}
    (hE₁ : IsQCChannel E₁) (hE₂ : IsQCChannel E₂)
    {σ₁ : Matrix m₁ m₁ ℂ} {σ₂ : Matrix m₂ m₂ ℂ}
    (hσ₁_dm : σ₁.IsDensityMatrix) (hσ₁ : σ₁.PosDef) (hEσ₁ : (E₁ σ₁).PosDef)
    (hσ₂_dm : σ₂.IsDensityMatrix) (hσ₂ : σ₂.PosDef) (hEσ₂ : (E₂ σ₂).PosDef) :
    sdpiConst κ (tensorMap E₁ E₂) (σ₁ ⊗ₖ σ₂) =
      max (sdpiConst κ E₁ σ₁) (sdpiConst κ E₂ σ₂) := by
  have hE₁_ch := hE₁.isQuantumChannel; have hE₂_ch := hE₂.isQuantumChannel
  refine sdpiConst_tensorMap_eq_max_of_traceless hκ hE₁_ch hE₂_ch hσ₁_dm hσ₁ hEσ₁
    hσ₂_dm hσ₂ hEσ₂ fun A hAmem ↦ ?_
  obtain ⟨hA, hAL, hAR⟩ := mem_tracelessKronSpan_iff.mp hAmem
  obtain ⟨F, ψ, hF, hE_eq⟩ := isQCChannel_iff.mp (isQCChannel_tensorMap hE₁ hE₂)
  have hFne : ∀ p, F p ≠ 0 := (qcChannel_posDef_iff hF ψ (hσ₁.kronecker hσ₂)).mp <| by
    rw [← hE_eq, tensorMap_kronecker]; exact hEσ₁.kronecker hEσ₂
  have hnum_eq :
      RCLike.re (hsInner (tensorMap E₁ E₂ A) (omegaOp κ (E₁ σ₁ ⊗ₖ E₂ σ₂) (tensorMap E₁ E₂ A))) =
        RCLike.re (hsInner (tensorMap E₁ E₂ A)
          (omegaOp kappaHalf (E₁ σ₁ ⊗ₖ E₂ σ₂) (tensorMap E₁ E₂ A))) := by
    rw [← tensorMap_kronecker, hE_eq,
      hsInner_qcChannel_omegaOp hκ hF hFne ψ (hσ₁.kronecker hσ₂) A,
      hsInner_qcChannel_omegaOp isOperatorKappa_kappaHalf hF hFne ψ (hσ₁.kronecker hσ₂) A]
  have hmax0 : 0 ≤ max (sdpiConst κ E₁ σ₁) (sdpiConst κ E₂ σ₂) :=
    le_trans (sdpiConst_nonneg hκ E₁ hσ₁_dm hσ₁ hEσ₁) (le_max_left _ _)
  have hη_le : sdpiConst kappaHalf E₁ σ₁ * sdpiConst kappaHalf E₂ σ₂ ≤
      max (sdpiConst κ E₁ σ₁) (sdpiConst κ E₂ σ₂) := by
    have h1 := (sdpiConst_half_le_sqrt hκ hE₁_ch hσ₁_dm hσ₁ hEσ₁).trans
      (Real.sqrt_le_sqrt (le_max_left (sdpiConst κ E₁ σ₁) (sdpiConst κ E₂ σ₂)))
    have h2 := (sdpiConst_half_le_sqrt hκ hE₂_ch hσ₂_dm hσ₂ hEσ₂).trans
      (Real.sqrt_le_sqrt (le_max_right (sdpiConst κ E₁ σ₁) (sdpiConst κ E₂ σ₂)))
    exact (mul_le_mul h1 h2 (sdpiConst_nonneg isOperatorKappa_kappaHalf E₂ hσ₂_dm hσ₂ hEσ₂)
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hmax0)
  rw [hnum_eq]
  exact (re_hsInner_omegaOp_half_tensorMap_traceless hE₁_ch hE₂_ch hσ₁_dm hσ₁ hEσ₁
    hσ₂_dm hσ₂ hEσ₂ hA hAL hAR).trans <|
    (mul_le_mul_of_nonneg_right hη_le
      (hsInner_omegaOp_nonneg isOperatorKappa_kappaHalf (hσ₁.kronecker hσ₂).posSemidef A)).trans
    (mul_le_mul_of_nonneg_left (hsInner_omegaOp_ge_half hge (hσ₁.kronecker hσ₂) A) hmax0)

end TildeHReductionAndQC

end Papers.arxiv_1904_06562
