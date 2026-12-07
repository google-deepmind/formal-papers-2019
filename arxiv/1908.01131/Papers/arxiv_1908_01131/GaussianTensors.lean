module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changqing Xu, Kaijie Xu, "Random Tensors and their Normal Distributions", arXiv:1908.01131 (v3),
https://arxiv.org/abs/1908.01131. Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1908_01131.SNDTensors

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# General Gaussian Random Tensors and Multi-Mode Contractions

Formalizes the remainder of Section 4 of Changqing Xu and Kaijie Xu, *Random Tensors and their
Normal Distributions* (`arXiv:1908.01131v3`), covering multi-mode matrix contractions, $2m$-order
tensor operators, general $m$-order Gaussian random tensors, mode-fiber marginals, characteristic
functions, mode-unfolding characterizations, affine transformations, and non-vacuity and
counterexample witnesses under standard Lean axioms.

## Main declarations

* `tensorMultiModeRight`, `tensorModeMul`, `tensorMultiModeRight_three_eq_modeMul`,
  `tensorMultiModeLeft`, `TensorOp2m`, `multiMatTensorProd`, `tensorSq`, `tensorMulOp`,
  `opMulTensor`, `tensorOp2mInner`, `tensorMultiModeRight_eq_tensorMulOp`,
  `opMulTensor_eq_tensorMultiModeLeft`, `inner_tensorMulOp_right`, `inner_tensorMulOp_left`.
* `tensorKronCov`, `omegaKron`, `posSemidef_tensorKronCov`, `posSemidef_omegaKron`,
  `IsGaussianTensor`, `isGaussianTensor_zero_ones_iff`, `IsGaussianTensor.hasLaw_assocPoly`,
  `IsGaussianTensor.tensorCharFun_eq`, `IsGaussianTensor.isMatrixGaussian_modeUnfold`,
  `IsGaussianTensor.hasLaw_tensorModeFiber`, `isGaussianTensor_iff_modeUnfold`,
  `IsSNDTensor.isGaussianTensor_multiModeRight`, `IsSNDTensor3.isGaussianTensor_multiModeRight`,
  `isGaussianTensor_three_iff_exists_snd3`, `isGaussianTensor_iff_exists_snd_multiModeRight`,
  `not_isGaussianTensor_of_mul_transpose_only`, `not_isGaussianTensor_multiModeRight_of_mean_ne`,
  `witnessGaussianTensor3`, `isGaussianTensor_witnessGaussianTensor3`,
  `witnessGaussianTensor3_not_iIndepFun_tensorModeFiber`, `brahmaguptaHypercube2`,
  `brahmaguptaHypercube2_forall_assocPoly_gaussian_not_isGaussianTensor`.

## Source correspondence

* `main.tex`, Section 4 (lines 923–967):
  - General $m$-order Gaussian tensors, Eq. (4.1) (lines 923–930), hypercubic polynomial remark
    (line 933), Theorem 4.4 (lines 936–939), Theorem 4.5 (lines 947–953), Conjecture 4.6
    (lines 955–958), and Theorem 4.7 (lines 960–967) -> `tensorKronCov`, `omegaKron`,
    `IsGaussianTensor`, `IsGaussianTensor.hasLaw_assocPoly`,
    `IsGaussianTensor.isMatrixGaussian_modeUnfold`, `IsGaussianTensor.hasLaw_tensorModeFiber`,
    `isGaussianTensor_iff_modeUnfold`, `IsSNDTensor.isGaussianTensor_multiModeRight`,
    `IsSNDTensor3.isGaussianTensor_multiModeRight`, `isGaussianTensor_three_iff_exists_snd3`,
    `isGaussianTensor_iff_exists_snd_multiModeRight`.
  - Auxiliary multi-mode contraction, $2m$-order tensor operator adjoint, and general Gaussian
    characteristic-function lemmas used in those proofs -> `tensorMultiModeRight`, `tensorModeMul`,
    `tensorMultiModeLeft`, `TensorOp2m`, `multiMatTensorProd`, `tensorSq`, `tensorMulOp`,
    `opMulTensor`, `tensorOp2mInner`, `tensorMultiModeRight_eq_tensorMulOp`,
    `opMulTensor_eq_tensorMultiModeLeft`, `inner_tensorMulOp_right`, `inner_tensorMulOp_left`,
    `IsGaussianTensor.tensorCharFun_eq`.

## Formalization Notes

* Eq. (4.1) (`main.tex` lines 923–930; prose variant lines 944–945) and hypercubic polynomial
  remark (`main.tex` line 933): mode-$k$ fibers have Gaussian marginals
  $\mathcal{N}(M^{(k)}(:, J), (\prod_{s \ne k} (\Sigma_s)_{J_s, J_s})\Sigma_k)$
  (`IsGaussianTensor.hasLaw_tensorModeFiber`), but are correlated rather than independent when
  off-mode covariances are non-diagonal (`witnessGaussianTensor3_not_iIndepFun_tensorModeFiber`);
  moreover, univariate Gaussianity of $\mathcal{A}\mathbf{x}^m$ for all $\mathbf{x} \ne 0$ does not
  imply that $\mathcal{A}$ is a Gaussian tensor for $n \ge 2$
  (`brahmaguptaHypercube2_forall_assocPoly_gaussian_not_isGaussianTensor`).
* Theorem 4.5 (`main.tex` lines 947–953) and Conjecture 4.6 (`main.tex` lines 955–958): under the
  right mode-$k$ contraction convention (`main.tex` line 358),
  $\mathcal{Z} \times_1 U_1 \cdots \times_m U_m$ has mode-$k$ covariance $\Sigma_k = U_k^\top U_k$
  rather than $U_k U_k^\top$ (`not_isGaussianTensor_of_mul_transpose_only`), and Conjecture 4.6
  requires the mean shift $\mathcal{M} + \cdots$ when $\mathcal{M} \ne 0$
  (`not_isGaussianTensor_multiModeRight_of_mean_ne`) together with $U_k^\top U_k = \Sigma_k$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix WithLp Complex PaperLib
open scoped ENNReal NNReal RealInnerProductSpace Kronecker MatrixOrder

namespace Papers.arxiv_1908_01131

/-! ### Multi-mode matrix contractions and $2m$-order tensor operators -/

section MultiModeAndOperators

/-- Right multi-mode matrix product
$\mathcal{A} \cdot [U_1, \dots, U_m] = \mathcal{A} \times_1 U_1 \cdots \times_m U_m$. -/
def tensorMultiModeRight {m : ℕ} {n p : Fin m → ℕ} (𝒜 : RealTensor m n)
    (U : (k : Fin m) → Matrix (Fin (n k)) (Fin (p k)) ℝ) : RealTensor m p :=
  WithLp.toLp 2 (fun I ↦ ∑ J : (k : Fin m) → Fin (n k), 𝒜 J * ∏ k : Fin m, U k (J k) (I k))
theorem tensorMultiModeRight_def {m : ℕ} {n p : Fin m → ℕ} (𝒜 : RealTensor m n)
    (U : (k : Fin m) → Matrix (Fin (n k)) (Fin (p k)) ℝ) : tensorMultiModeRight 𝒜 U =
      WithLp.toLp 2 (fun I ↦ ∑ J : (k : Fin m) → Fin (n k), 𝒜 J * ∏ k : Fin m, U k (J k) (I k)) :=
  rfl
@[simp, grind =] theorem tensorMultiModeRight_apply {m : ℕ} {n p : Fin m → ℕ} (𝒜 : RealTensor m n)
    (U : (k : Fin m) → Matrix (Fin (n k)) (Fin (p k)) ℝ) (I : (k : Fin m) → Fin (p k)) :
    tensorMultiModeRight 𝒜 U I =
      ∑ J : (k : Fin m) → Fin (n k), 𝒜 J * ∏ k : Fin m, U k (J k) (I k) := rfl

@[fun_prop] theorem continuous_tensorMultiModeRight {m : ℕ} {n p : Fin m → ℕ}
    (U : (k : Fin m) → Matrix (Fin (n k)) (Fin (p k)) ℝ) :
    Continuous (fun 𝒜 : RealTensor m n ↦ tensorMultiModeRight 𝒜 U) := by
  unfold tensorMultiModeRight; fun_prop

/-- Single-mode matrix product $\mathcal{A} \times_k U$ along mode $k \in [m]$ for
$U \in \mathbb{R}^{d_k \times q}$. -/
def tensorModeMul {m : ℕ} {d : Fin m → ℕ} {q : ℕ} (𝒜 : RealTensor m d) (k : Fin m)
    (U : Matrix (Fin (d k)) (Fin q) ℝ) : RealTensor m (Function.update d k q) :=
  WithLp.toLp 2 (fun I ↦ ∑ j : Fin (d k),
    𝒜 (fun r ↦ if h : r = k then h ▸ j else Fin.cast (Function.update_of_ne h q d) (I r)) *
      U j (Fin.cast (Function.update_self k q d) (I k)))
@[simp, grind =] theorem tensorModeMul_apply {m : ℕ} {d : Fin m → ℕ} {q : ℕ} (𝒜 : RealTensor m d)
    (k : Fin m) (U : Matrix (Fin (d k)) (Fin q) ℝ)
    (I : (r : Fin m) → Fin (Function.update d k q r)) :
    tensorModeMul 𝒜 k U I = ∑ j : Fin (d k),
      𝒜 (fun r ↦ if h : r = k then h ▸ j else Fin.cast (Function.update_of_ne h q d) (I r)) *
        U j (Fin.cast (Function.update_self k q d) (I k)) := rfl

/-- Canonical reindexing of `RealTensor m d` across a dimension equality `d = d'`. -/
def tensorCastDim {m : ℕ} {d d' : Fin m → ℕ} (h : d = d') (𝒜 : RealTensor m d) : RealTensor m d' :=
  WithLp.toLp 2 (fun I ↦ 𝒜 (fun r ↦ Fin.cast (congr_fun h.symm r) (I r)))
@[simp, grind =] theorem tensorCastDim_apply {m : ℕ} {d d' : Fin m → ℕ} (h : d = d')
    (𝒜 : RealTensor m d) (I : (r : Fin m) → Fin (d' r)) :
    tensorCastDim h 𝒜 I = 𝒜 (fun r ↦ Fin.cast (congr_fun h.symm r) (I r)) := rfl

/-- Square single-mode matrix product $\mathcal{A} \times_k U_k$ via `tensorModeMul`. -/
def tensorModeMulSq {m : ℕ} {d : Fin m → ℕ} (𝒜 : RealTensor m d) (k : Fin m)
    (U : Matrix (Fin (d k)) (Fin (d k)) ℝ) : RealTensor m d :=
  tensorCastDim (Function.update_eq_self k d) (tensorModeMul 𝒜 k U)
@[simp, grind =] theorem tensorModeMulSq_apply {m : ℕ} {d : Fin m → ℕ} (𝒜 : RealTensor m d)
    (k : Fin m) (U : Matrix (Fin (d k)) (Fin (d k)) ℝ) (I : (r : Fin m) → Fin (d r)) :
    tensorModeMulSq 𝒜 k U I = ∑ j : Fin (d k), 𝒜 (Function.update I k j) * U j (I k) := by
  rw [tensorModeMulSq, tensorCastDim_apply, tensorModeMul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ congr_arg₂ (· * ·) (congr_arg (fun J ↦ 𝒜 J) ?_) rfl
  funext r; by_cases h : r = k
  · subst h; simp
  · simp [h]

private def fin3RevEquiv (d : Fin 3 → ℕ) :
    ((Fin (d 2) × Fin (d 1)) × Fin (d 0)) ≃ ((r : Fin 3) → Fin (d r)) where
  toFun p r := match r with | ⟨0, _⟩ => p.2 | ⟨1, _⟩ => p.1.2 | ⟨2, _⟩ => p.1.1
  invFun J := ((J 2, J 1), J 0)
  left_inv _ := rfl
  right_inv J := by funext r; fin_cases r <;> rfl

/-- For third-order tensors (`d : Fin 3 → ℕ`, including `![n₁, n₂, n₃]`) and square mode matrices
$U_k$, `tensorMultiModeRight 𝒜 U` equals sequential mode-0, mode-1, and mode-2 multiplication. -/
theorem tensorMultiModeRight_three_eq_modeMul {d : Fin 3 → ℕ}
    (𝒜 : RealTensor 3 d) (U : (k : Fin 3) → Matrix (Fin (d k)) (Fin (d k)) ℝ) :
    tensorMultiModeRight 𝒜 U =
      tensorModeMulSq (tensorModeMulSq (tensorModeMulSq 𝒜 0 (U 0)) 1 (U 1)) 2 (U 2) := by
  ext I; rw [tensorMultiModeRight_apply, tensorModeMulSq_apply]
  simp_rw [tensorModeMulSq_apply, Finset.sum_mul]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  symm; refine Fintype.sum_equiv (fin3RevEquiv d)
    (fun p : (Fin (d 2) × Fin (d 1)) × Fin (d 0) ↦
      𝒜 (Function.update (Function.update (Function.update I 2 p.1.1) 1 p.1.2) 0 p.2) *
        U 0 p.2 (Function.update (Function.update I 2 p.1.1) 1 p.1.2 0) *
        U 1 p.1.2 (Function.update I 2 p.1.1 1) * U 2 p.1.1 (I 2))
    (fun J : (r : Fin 3) → Fin (d r) ↦ 𝒜 J * ∏ k : Fin 3, U k (J k) (I k))
    fun ⟨⟨j₂, j₁⟩, j₀⟩ ↦ ?_
  have hidx : Function.update (Function.update (Function.update I 2 j₂) 1 j₁) 0 j₀ =
      fin3RevEquiv d ((j₂, j₁), j₀) := by funext r; fin_cases r <;> rfl
  have hi0 : Function.update (Function.update I 2 j₂) 1 j₁ 0 = I 0 := rfl
  have hi1 : Function.update I 2 j₂ 1 = I 1 := rfl
  have hf0 : fin3RevEquiv d ((j₂, j₁), j₀) 0 = j₀ := rfl
  have hf1 : fin3RevEquiv d ((j₂, j₁), j₀) 1 = j₁ := rfl
  have hf2 : fin3RevEquiv d ((j₂, j₁), j₀) 2 = j₂ := rfl
  rw [hidx, hi0, hi1, Fin.prod_univ_three, hf0, hf1, hf2]; ring

/-- Left multi-mode matrix product $[U_1, \dots, U_m] \cdot \mathcal{A}$. -/
def tensorMultiModeLeft {m : ℕ} {n p : Fin m → ℕ}
    (U : (k : Fin m) → Matrix (Fin (n k)) (Fin (p k)) ℝ) (𝒜 : RealTensor m p) : RealTensor m n :=
  WithLp.toLp 2 (fun J ↦ ∑ I : (k : Fin m) → Fin (p k), (∏ k : Fin m, U k (J k) (I k)) * 𝒜 I)
theorem tensorMultiModeLeft_def {m : ℕ} {n p : Fin m → ℕ}
    (U : (k : Fin m) → Matrix (Fin (n k)) (Fin (p k)) ℝ) (𝒜 : RealTensor m p) :
    tensorMultiModeLeft U 𝒜 = WithLp.toLp 2
      (fun J ↦ ∑ I : (k : Fin m) → Fin (p k), (∏ k : Fin m, U k (J k) (I k)) * 𝒜 I) := rfl
@[simp, grind =] theorem tensorMultiModeLeft_apply {m : ℕ} {n p : Fin m → ℕ}
    (U : (k : Fin m) → Matrix (Fin (n k)) (Fin (p k)) ℝ) (𝒜 : RealTensor m p)
    (J : (k : Fin m) → Fin (n k)) : tensorMultiModeLeft U 𝒜 J =
      ∑ I : (k : Fin m) → Fin (p k), (∏ k : Fin m, U k (J k) (I k)) * 𝒜 I := rfl

/-- Space of $2m$-order bi-multi-indexed tensor operators. -/
abbrev TensorOp2m {m : ℕ} (n p : Fin m → ℕ) :=
  ((k : Fin m) → Fin (n k)) → ((k : Fin m) → Fin (p k)) → ℝ

/-- Tensor product $U_1 \times \cdots \times U_m$ of $m$ matrices in `TensorOp2m n p`. -/
def multiMatTensorProd {m : ℕ} {n p : Fin m → ℕ}
    (U : (k : Fin m) → Matrix (Fin (n k)) (Fin (p k)) ℝ) : TensorOp2m n p :=
  fun J I ↦ ∏ k : Fin m, U k (J k) (I k)
@[simp, grind =] theorem multiMatTensorProd_apply {m : ℕ} {n p : Fin m → ℕ}
    (U : (k : Fin m) → Matrix (Fin (n k)) (Fin (p k)) ℝ)
    (J : (k : Fin m) → Fin (n k)) (I : (k : Fin m) → Fin (p k)) :
    multiMatTensorProd U J I = ∏ k : Fin m, U k (J k) (I k) := rfl

/-- Tensor-product square $\mathcal{T}^{[2]} = \mathcal{T} \times \mathcal{T}$ of an $m$-order
tensor. -/
def tensorSq {m : ℕ} {n : Fin m → ℕ} (𝒯 : RealTensor m n) : TensorOp2m n n :=
  fun I J ↦ 𝒯 I * 𝒯 J
@[simp, grind =] theorem tensorSq_apply {m : ℕ} {n : Fin m → ℕ} (𝒯 : RealTensor m n)
    (I J : (k : Fin m) → Fin (n k)) : tensorSq 𝒯 I J = 𝒯 I * 𝒯 J := rfl

/-- Right contraction $\mathcal{A}\mathcal{U}$ of an $m$-order tensor with a $2m$-order operator. -/
def tensorMulOp {m : ℕ} {n p : Fin m → ℕ} (𝒜 : RealTensor m n) (𝒰 : TensorOp2m n p) :
    RealTensor m p :=
  WithLp.toLp 2 (fun I ↦ ∑ J : (k : Fin m) → Fin (n k), 𝒜 J * 𝒰 J I)
@[simp, grind =] theorem tensorMulOp_apply {m : ℕ} {n p : Fin m → ℕ} (𝒜 : RealTensor m n)
    (𝒰 : TensorOp2m n p) (I : (k : Fin m) → Fin (p k)) :
    tensorMulOp 𝒜 𝒰 I = ∑ J : (k : Fin m) → Fin (n k), 𝒜 J * 𝒰 J I := rfl

/-- Left contraction $\mathcal{U}\mathcal{A}$ of a $2m$-order operator with an $m$-order tensor. -/
def opMulTensor {m : ℕ} {n p : Fin m → ℕ} (𝒰 : TensorOp2m n p) (𝒜 : RealTensor m p) :
    RealTensor m n :=
  WithLp.toLp 2 (fun J ↦ ∑ I : (k : Fin m) → Fin (p k), 𝒰 J I * 𝒜 I)
@[simp, grind =] theorem opMulTensor_apply {m : ℕ} {n p : Fin m → ℕ} (𝒰 : TensorOp2m n p)
    (𝒜 : RealTensor m p) (J : (k : Fin m) → Fin (n k)) :
    opMulTensor 𝒰 𝒜 J = ∑ I : (k : Fin m) → Fin (p k), 𝒰 J I * 𝒜 I := rfl

/-- Frobenius inner product $\langle \mathcal{U}, \mathcal{V} \rangle$ on $2m$-order operators. -/
def tensorOp2mInner {m : ℕ} {n p : Fin m → ℕ} (𝒰 𝒱 : TensorOp2m n p) : ℝ :=
  ∑ J : (k : Fin m) → Fin (n k), ∑ I : (k : Fin m) → Fin (p k), 𝒰 J I * 𝒱 J I
theorem tensorOp2mInner_def {m : ℕ} {n p : Fin m → ℕ} (𝒰 𝒱 : TensorOp2m n p) :
    tensorOp2mInner 𝒰 𝒱 =
      ∑ J : (k : Fin m) → Fin (n k), ∑ I : (k : Fin m) → Fin (p k), 𝒰 J I * 𝒱 J I := rfl

/-- Right multi-mode matrix multiplication equals right contraction by $U_1 \times \cdots \times
U_m$. -/
theorem tensorMultiModeRight_eq_tensorMulOp {m : ℕ} {n p : Fin m → ℕ} (𝒜 : RealTensor m n)
    (U : (k : Fin m) → Matrix (Fin (n k)) (Fin (p k)) ℝ) :
    tensorMultiModeRight 𝒜 U = tensorMulOp 𝒜 (multiMatTensorProd U) := rfl

/-- Left contraction by $U_1 \times \cdots \times U_m$ equals left multi-mode matrix
multiplication. -/
theorem opMulTensor_eq_tensorMultiModeLeft {m : ℕ} {n p : Fin m → ℕ}
    (U : (k : Fin m) → Matrix (Fin (n k)) (Fin (p k)) ℝ) (𝒜 : RealTensor m p) :
    opMulTensor (multiMatTensorProd U) 𝒜 = tensorMultiModeLeft U 𝒜 := rfl

/-- Adjoint identity $\langle \mathcal{A}, \mathcal{B}\mathcal{U} \rangle =
\langle \mathcal{U}\mathcal{A}, \mathcal{B} \rangle$ for $2m$-order tensor operators. -/
theorem inner_tensorMulOp_right {m : ℕ} {n p : Fin m → ℕ}
    (𝒜 : RealTensor m p) (ℬ : RealTensor m n) (𝒰 : TensorOp2m n p) :
    ⟪𝒜, tensorMulOp ℬ 𝒰⟫ = ⟪opMulTensor 𝒰 𝒜, ℬ⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, tensorMulOp_apply,
    opMulTensor_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun I _ ↦ by ring

/-- Symmetric adjoint identity $\langle \mathcal{A}\mathcal{U}, \mathcal{B} \rangle =
\langle \mathcal{A}, \mathcal{U}\mathcal{B} \rangle$ for $2m$-order tensor operators. -/
theorem inner_tensorMulOp_left {m : ℕ} {n p : Fin m → ℕ}
    (𝒜 : RealTensor m n) (ℬ : RealTensor m p) (𝒰 : TensorOp2m n p) :
    ⟪tensorMulOp 𝒜 𝒰, ℬ⟫ = ⟪𝒜, opMulTensor 𝒰 ℬ⟫ := by
  rw [real_inner_comm, inner_tensorMulOp_right, real_inner_comm]

end MultiModeAndOperators

/-! ### General $m$-order Gaussian tensors, unfoldings, affine transforms, and counterexamples -/

section GaussianTensors

/-- Full $m$-mode Kronecker covariance matrix
$(\bigotimes_{k=1}^m \Sigma_k)_{I, J} = \prod_{k=1}^m (\Sigma_k)_{I_k, J_k}$. -/
def tensorKronCov {m : ℕ} {n : Fin m → ℕ}
    (Sigma : (k : Fin m) → Matrix (Fin (n k)) (Fin (n k)) ℝ) :
    Matrix ((k : Fin m) → Fin (n k)) ((k : Fin m) → Fin (n k)) ℝ :=
  Matrix.of (fun I J ↦ ∏ k : Fin m, Sigma k (I k) (J k))
@[simp, grind =] theorem tensorKronCov_apply {m : ℕ} {n : Fin m → ℕ}
    (Sigma : (k : Fin m) → Matrix (Fin (n k)) (Fin (n k)) ℝ)
    (I J : (k : Fin m) → Fin (n k)) :
    tensorKronCov Sigma I J = ∏ k : Fin m, Sigma k (I k) (J k) := rfl

/-- Complementary $(m-1)$-mode Kronecker covariance matrix $\Omega_k = \bigotimes_{s \ne k}
\Sigma_s$ on `RealTensor.ModeRestIdx n k`. -/
def omegaKron {m : ℕ} {n : Fin m → ℕ}
    (Sigma : (r : Fin m) → Matrix (Fin (n r)) (Fin (n r)) ℝ) (k : Fin m) :
    Matrix (RealTensor.ModeRestIdx n k) (RealTensor.ModeRestIdx n k) ℝ :=
  Matrix.of (fun J₁ J₂ ↦ ∏ s : {s : Fin m // s ≠ k}, Sigma s.1 (J₁ s) (J₂ s))
@[simp, grind =] theorem omegaKron_apply {m : ℕ} {n : Fin m → ℕ}
    (Sigma : (r : Fin m) → Matrix (Fin (n r)) (Fin (n r)) ℝ) (k : Fin m)
    (J₁ J₂ : RealTensor.ModeRestIdx n k) :
    omegaKron Sigma k J₁ J₂ = ∏ s : {s : Fin m // s ≠ k}, Sigma s.1 (J₁ s) (J₂ s) := rfl

private theorem posSemidef_piKron {ι : Type*} [Fintype ι] {d : ι → ℕ}
    {S : (i : ι) → Matrix (Fin (d i)) (Fin (d i)) ℝ} (hS : ∀ i, (S i).PosSemidef) :
    (Matrix.of fun I J : (i : ι) → Fin (d i) ↦ ∏ i, S i (I i) (J i)).PosSemidef := by
  classical
  let U : (i : ι) → Matrix (Fin (d i)) (Fin (d i)) ℝ := fun i ↦ CFC.sqrt (S i)
  have hUSymm : ∀ i, (U i)ᵀ = U i := fun i ↦
    by simpa using (CFC.sqrt_nonneg (S i)).posSemidef.1.eq
  have hUSq : ∀ i, U i * U i = S i := fun i ↦ CFC.sqrt_mul_sqrt_self (S i) (hS i).nonneg
  let M : Matrix ((i : ι) → Fin (d i)) ((i : ι) → Fin (d i)) ℝ :=
    Matrix.of fun K I ↦ ∏ i, U i (K i) (I i)
  have hEq : (Matrix.of fun I J : (i : ι) → Fin (d i) ↦ ∏ i, S i (I i) (J i)) = Mᴴ * M := by
    ext I J
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
    have hprod : (∏ i : ι, ∑ r : Fin (d i), U i r (I i) * U i r (J i)) =
        ∑ K : (i : ι) → Fin (d i), ∏ i : ι, (U i (K i) (I i) * U i (K i) (J i)) := by
      simpa [Fintype.piFinset_univ] using
        Fintype.prod_sum (fun (i : ι) (r : Fin (d i)) ↦ U i r (I i) * U i r (J i))
    have hfac : ∀ i, S i (I i) (J i) = ∑ r : Fin (d i), U i r (I i) * U i r (J i) := fun i ↦ by
      rw [← hUSq i, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsym := congr_fun (congr_fun (hUSymm i) r) (I i)
      dsimp [Matrix.transpose_apply] at hsym; rw [hsym]
    simp_rw [hfac, hprod]
    exact Finset.sum_congr rfl fun K _ ↦ Finset.prod_mul_distrib
  rw [hEq]; exact Matrix.posSemidef_conjTranspose_mul_self M

/-- Positive semidefiniteness of `tensorKronCov Sigma` when every `Sigma k` is PSD. -/
theorem posSemidef_tensorKronCov {m : ℕ} {n : Fin m → ℕ}
    {Sigma : (k : Fin m) → Matrix (Fin (n k)) (Fin (n k)) ℝ}
    (hS : ∀ k : Fin m, (Sigma k).PosSemidef) : (tensorKronCov Sigma).PosSemidef :=
  posSemidef_piKron hS

/-- Positive semidefiniteness of `omegaKron Sigma k` when every `Sigma r` is PSD. -/
theorem posSemidef_omegaKron {m : ℕ} {n : Fin m → ℕ}
    {Sigma : (r : Fin m) → Matrix (Fin (n r)) (Fin (n r)) ℝ}
    (hS : ∀ r : Fin m, (Sigma r).PosSemidef) (k : Fin m) : (omegaKron Sigma k).PosSemidef :=
  posSemidef_piKron fun s ↦ hS s.1

/-- Tensor normal distribution $\mathcal{X} \sim \mathcal{N}(\mu, \Sigma_1, \dots, \Sigma_m)$ under
$P$: every $\Sigma_k$ is positive semidefinite and $\mathcal{X}$ has law
`multivariateGaussian μ (tensorKronCov Sigma)`. -/
def IsGaussianTensor {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {n : Fin m → ℕ}
    (𝒳 : Ω → RealTensor m n) (μ : RealTensor m n)
    (Sigma : (k : Fin m) → Matrix (Fin (n k)) (Fin (n k)) ℝ) (P : Measure Ω) : Prop :=
  (∀ k : Fin m, (Sigma k).PosSemidef) ∧
    HasLaw 𝒳 (multivariateGaussian μ (tensorKronCov Sigma)) P
theorem isGaussianTensor_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {n : Fin m → ℕ}
    (𝒳 : Ω → RealTensor m n) (μ : RealTensor m n)
    (Sigma : (k : Fin m) → Matrix (Fin (n k)) (Fin (n k)) ℝ) (P : Measure Ω) :
    IsGaussianTensor 𝒳 μ Sigma P = ((∀ k : Fin m, (Sigma k).PosSemidef) ∧
      HasLaw 𝒳 (multivariateGaussian μ (tensorKronCov Sigma)) P) := rfl
@[simp, grind =] theorem isGaussianTensor_iff {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {n : Fin m → ℕ} (𝒳 : Ω → RealTensor m n) (μ : RealTensor m n)
    (Sigma : (k : Fin m) → Matrix (Fin (n k)) (Fin (n k)) ℝ) (P : Measure Ω) :
    IsGaussianTensor 𝒳 μ Sigma P ↔ (∀ k : Fin m, (Sigma k).PosSemidef) ∧
      HasLaw 𝒳 (multivariateGaussian μ (tensorKronCov Sigma)) P := Iff.rfl

theorem IsGaussianTensor.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {n : Fin m → ℕ} {𝒳 : Ω → RealTensor m n} {μ : RealTensor m n}
    {Sigma : (k : Fin m) → Matrix (Fin (n k)) (Fin (n k)) ℝ} {P : Measure Ω}
    (h : IsGaussianTensor 𝒳 μ Sigma P) : IsProbabilityMeasure P := h.2.isProbabilityMeasure
theorem IsGaussianTensor.aemeasurable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {n : Fin m → ℕ}
    {𝒳 : Ω → RealTensor m n} {μ : RealTensor m n}
    {Sigma : (k : Fin m) → Matrix (Fin (n k)) (Fin (n k)) ℝ} {P : Measure Ω}
    (h : IsGaussianTensor 𝒳 μ Sigma P) : AEMeasurable 𝒳 P := h.2.aemeasurable

/-- `IsGaussianTensor` with zero mean and identity mode covariances coincides with
`IsSNDTensor`. -/
theorem isGaussianTensor_zero_ones_iff {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {n : Fin m → ℕ}
    {𝒳 : Ω → RealTensor m n} {P : Measure Ω} :
    IsGaussianTensor 𝒳 0 (fun k ↦ (1 : Matrix (Fin (n k)) (Fin (n k)) ℝ)) P ↔ IsSNDTensor 𝒳 P := by
  have h1 : tensorKronCov (fun k : Fin m ↦ (1 : Matrix (Fin (n k)) (Fin (n k)) ℝ)) = 1 := by
    ext I J; rw [tensorKronCov_apply]
    by_cases h : I = J
    · subst h; simp
    · rw [Matrix.one_apply_ne h]; obtain ⟨k, hk⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)
  rw [isGaussianTensor_iff, isSNDTensor_iff, h1, multivariateGaussian_zero_one]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ ↦ Matrix.PosSemidef.one, h⟩⟩

private theorem quad_tensorKronCov_eq {m : ℕ} {n : Fin m → ℕ}
    (Sigma : (k : Fin m) → Matrix (Fin (n k)) (Fin (n k)) ℝ) (𝒯 : RealTensor m n) :
    𝒯.ofLp ⬝ᵥ tensorKronCov Sigma *ᵥ 𝒯.ofLp =
      tensorOp2mInner (tensorSq 𝒯) (multiMatTensorProd Sigma) := by
  simp only [dotProduct, Matrix.mulVec, tensorKronCov_apply, tensorOp2mInner_def, tensorSq_apply,
    multiMatTensorProd_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ by ring

/-- Characteristic function $\phi_{\mathcal{X}}(\mathcal{T}) = \exp(\mathrm{i}\langle \mathcal{T},
\mu \rangle - \langle \mathcal{T}^{[2]}, \Sigma_1 \times \cdots \times \Sigma_m \rangle / 2)$ of an
$m$-order Gaussian random tensor. -/
theorem IsGaussianTensor.tensorCharFun_eq {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {n : Fin m → ℕ}
    {𝒳 : Ω → RealTensor m n} {μ : RealTensor m n}
    {Sigma : (k : Fin m) → Matrix (Fin (n k)) (Fin (n k)) ℝ} {P : Measure Ω}
    (h : IsGaussianTensor 𝒳 μ Sigma P) (𝒯 : RealTensor m n) :
    tensorCharFun 𝒳 P 𝒯 = Complex.exp
      (↑⟪𝒯, μ⟫ * Complex.I - ↑(tensorOp2mInner (tensorSq 𝒯) (multiMatTensorProd Sigma)) / 2) := by
  rw [tensorCharFun_def, h.2.map_eq, charFun_multivariateGaussian (posSemidef_tensorKronCov h.1) 𝒯,
    quad_tensorKronCov_eq]

/-- Homogeneous polynomial projection of a hypercubic Gaussian tensor:
$\mathcal{A}\mathbf{x}^m \sim \mathcal{N}(\mathcal{M}\mathbf{x}^m,
\prod_{k=1}^m \mathbf{x}^\top \Sigma_k \mathbf{x})$. -/
theorem IsGaussianTensor.hasLaw_assocPoly {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {𝒜 : Ω → HypercubeTensor m n} {ℳ : HypercubeTensor m n}
    {Sigma : (k : Fin m) → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω}
    (h : IsGaussianTensor 𝒜 ℳ Sigma P) (x : EuclideanSpace ℝ (Fin n)) :
    HasLaw (fun ω ↦ assocPoly (𝒜 ω) x)
      (gaussianReal (assocPoly ℳ x) (∏ k : Fin m, x.ofLp ⬝ᵥ Sigma k *ᵥ x.ofLp).toNNReal) P := by
  have hProb : IsProbabilityMeasure P := h.isProbabilityMeasure
  let v : HypercubeTensor m n := vecTensorPow m x
  let L : StrongDual ℝ (HypercubeTensor m n) := InnerProductSpace.toDual ℝ _ v
  have hPoly : (fun ω ↦ assocPoly (𝒜 ω) x) = L ∘ 𝒜 := by
    funext ω; dsimp only [Function.comp_apply]
    rw [assocPoly_eq_inner_vecTensorPow, real_inner_comm]; rfl
  rw [hPoly]; refine ⟨L.continuous.measurable.comp_aemeasurable h.aemeasurable, ?_⟩
  rw [show P.map (L ∘ 𝒜) = (P.map 𝒜).map L from
    (AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable h.aemeasurable).symm,
    h.2.map_eq]
  have hPSD := posSemidef_tensorKronCov h.1
  have hvQuad : v.ofLp ⬝ᵥ tensorKronCov Sigma *ᵥ v.ofLp =
      ∏ k : Fin m, x.ofLp ⬝ᵥ Sigma k *ᵥ x.ofLp := by
    rw [quad_tensorKronCov_eq, tensorOp2mInner_def]
    simp only [tensorSq_apply, multiMatTensorProd_apply, dotProduct, Matrix.mulVec]
    have hp1 : (∏ k : Fin m, ∑ i : Fin n, x i * ∑ j : Fin n, Sigma k i j * x j) =
        ∑ I : Fin m → Fin n, ∏ k : Fin m, (x (I k) * ∑ j : Fin n, Sigma k (I k) j * x j) := by
      simpa [Fintype.piFinset_univ] using Fintype.prod_sum
        (fun (k : Fin m) (i : Fin n) ↦ x i * ∑ j : Fin n, Sigma k i j * x j)
    rw [hp1]; symm; refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    have hp2 : (∏ k : Fin m, ∑ j : Fin n, Sigma k (I k) j * x j) =
        ∑ J : Fin m → Fin n, ∏ k : Fin m, (Sigma k (I k) (J k) * x (J k)) := by
      simpa [Fintype.piFinset_univ] using Fintype.prod_sum
        (fun (k : Fin m) (j : Fin n) ↦ Sigma k (I k) j * x j)
    rw [hp2, Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    change (∏ k, x (I k)) * ((∏ k, Sigma k (I k) (J k)) * ∏ k, x (J k)) =
      vecTensorPow m x I * vecTensorPow m x J * ∏ k, Sigma k (I k) (J k)
    simp_rw [vecTensorPow_apply]; ring
  apply Measure.ext_of_charFun; ext u
  rw [MeasureTheory.charFun_apply_real, integral_map L.continuous.measurable.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop)), charFun_gaussianReal]
  have hlin : ∀ z : HypercubeTensor m n, (↑u * ↑(L z) * Complex.I : ℂ) = ↑⟪z, u • v⟫ * Complex.I :=
    fun z ↦ by simp [L, inner_smul_right, real_inner_comm, mul_comm]
  simp_rw [hlin]
  rw [← MeasureTheory.charFun_apply, charFun_multivariateGaussian hPSD (u • v)]
  have h1 : ⟪u • v, ℳ⟫ = u * assocPoly ℳ x := by
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm, assocPoly_eq_inner_vecTensorPow]
  have h2 : (u • v).ofLp ⬝ᵥ tensorKronCov Sigma *ᵥ (u • v).ofLp =
      u ^ 2 * ((∏ k : Fin m, x.ofLp ⬝ᵥ Sigma k *ᵥ x.ofLp).toNNReal : ℝ) := by
    have hnn : 0 ≤ v.ofLp ⬝ᵥ tensorKronCov Sigma *ᵥ v.ofLp := by
      simpa using hPSD.dotProduct_mulVec_nonneg v.ofLp
    rw [Real.coe_toNNReal _ (hvQuad ▸ hnn), ← hvQuad]
    simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, sq, mul_assoc]
  rw [h1, h2]; push_cast; ring_nf

private theorem prod_modeSplit_sigma {m : ℕ} {n : Fin m → ℕ}
    (Sigma : (r : Fin m) → Matrix (Fin (n r)) (Fin (n r)) ℝ) (k : Fin m)
    (i₁ i₂ : Fin (n k)) (J₁ J₂ : RealTensor.ModeRestIdx n k) :
    Sigma k i₁ i₂ * omegaKron Sigma k J₁ J₂ =
      ∏ r : Fin m, Sigma r ((RealTensor.modeEquivSplit n k).symm (i₁, J₁) r)
        ((RealTensor.modeEquivSplit n k).symm (i₂, J₂) r) := by
  let I₁ := (RealTensor.modeEquivSplit n k).symm (i₁, J₁)
  let I₂ := (RealTensor.modeEquivSplit n k).symm (i₂, J₂)
  have he₁ := (RealTensor.modeEquivSplit n k).apply_symm_apply (i₁, J₁)
  have he₂ := (RealTensor.modeEquivSplit n k).apply_symm_apply (i₂, J₂)
  have hk₁ : I₁ k = i₁ := congr_arg Prod.fst he₁
  have hk₂ : I₂ k = i₂ := congr_arg Prod.fst he₂
  have hs₁ : ∀ s : {s : Fin m // s ≠ k}, I₁ s.1 = J₁ s :=
    fun s ↦ congr_fun (congr_arg Prod.snd he₁) s
  have hs₂ : ∀ s : {s : Fin m // s ≠ k}, I₂ s.1 = J₂ s :=
    fun s ↦ congr_fun (congr_arg Prod.snd he₂) s
  rw [omegaKron_apply]
  change Sigma k i₁ i₂ * ∏ s : {s : Fin m // s ≠ k}, Sigma s.1 (J₁ s) (J₂ s) =
    ∏ r : Fin m, Sigma r (I₁ r) (I₂ r)
  rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ Sigma r (I₁ r) (I₂ r)) (Finset.mem_univ k),
    hk₁, hk₂]
  congr 1; rw [← Finset.prod_attach (Finset.univ.erase k)]
  refine Finset.prod_equiv
    { toFun := fun s ↦ ⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩⟩
      invFun := fun s ↦ ⟨s.1, (Finset.mem_erase.mp s.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (fun _ ↦ by simp) (fun s _ ↦ ?_)
  change Sigma s.1 (J₁ s) (J₂ s) = Sigma s.1 (I₁ s.1) (I₂ s.1)
  rw [hs₁ s, hs₂ s]

private theorem trace_modeUnfold_eq_op2mInner {m : ℕ} {n : Fin m → ℕ}
    {Sigma : (r : Fin m) → Matrix (Fin (n r)) (Fin (n r)) ℝ}
    (hS : ∀ r : Fin m, (Sigma r).PosSemidef) (k : Fin m) (𝒯 : RealTensor m n) :
    ((RealTensor.modeUnfold 𝒯 k)ᵀ * Sigma k * RealTensor.modeUnfold 𝒯 k *
      omegaKron Sigma k).trace =
      tensorOp2mInner (tensorSq 𝒯) (multiMatTensorProd Sigma) := by
  have hSymm : (omegaKron Sigma k)ᵀ = omegaKron Sigma k := by
    simpa using (posSemidef_omegaKron hS k).1.eq
  have hΩ : ∀ J₁ J₂, omegaKron Sigma k J₂ J₁ = omegaKron Sigma k J₁ J₂ := fun J₁ J₂ ↦ by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hSymm J₁) J₂
  set T : Matrix (Fin (n k)) (RealTensor.ModeRestIdx n k) ℝ := RealTensor.modeUnfold 𝒯 k with hT
  have htr : (Tᵀ * Sigma k * T * omegaKron Sigma k).trace =
      ∑ p₁ : Fin (n k) × RealTensor.ModeRestIdx n k,
        ∑ p₂ : Fin (n k) × RealTensor.ModeRestIdx n k,
          (T p₁.1 p₁.2 * T p₂.1 p₂.2) * (Sigma k p₁.1 p₂.1 * omegaKron Sigma k p₁.2 p₂.2) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, hΩ]
    have h1 : ∀ J₁, (∑ J₂, (∑ i₂, (∑ i₁, T i₁ J₁ * Sigma k i₁ i₂) * T i₂ J₂) *
        omegaKron Sigma k J₁ J₂) =
        ∑ i₁, ∑ p₂ : Fin (n k) × RealTensor.ModeRestIdx n k,
          (T i₁ J₁ * T p₂.1 p₂.2) * (Sigma k i₁ p₂.1 * omegaKron Sigma k J₁ p₂.2) := fun J₁ ↦ by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      calc
        ∑ i₂, ∑ J₂, ∑ i₁, T i₁ J₁ * Sigma k i₁ i₂ * T i₂ J₂ * omegaKron Sigma k J₁ J₂
          = ∑ i₂, ∑ i₁, ∑ J₂,
              (T i₁ J₁ * T i₂ J₂) * (Sigma k i₁ i₂ * omegaKron Sigma k J₁ J₂) :=
            Finset.sum_congr rfl fun i₂ _ ↦ by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ i₁, ∑ i₂, ∑ J₂,
              (T i₁ J₁ * T i₂ J₂) * (Sigma k i₁ i₂ * omegaKron Sigma k J₁ J₂) := Finset.sum_comm
        _ = ∑ i₁, ∑ p₂ : Fin (n k) × RealTensor.ModeRestIdx n k,
              (T i₁ J₁ * T p₂.1 p₂.2) * (Sigma k i₁ p₂.1 * omegaKron Sigma k J₁ p₂.2) :=
            Finset.sum_congr rfl fun i₁ _ ↦ (Fintype.sum_prod_type' ..).symm
    simp_rw [h1]
    rw [Finset.sum_comm]
    exact (Fintype.sum_prod_type' ..).symm
  rw [htr, tensorOp2mInner_def]
  refine Fintype.sum_equiv (RealTensor.modeEquivSplit n k).symm _ _ fun ⟨i₁, J₁⟩ ↦ ?_
  refine Fintype.sum_equiv (RealTensor.modeEquivSplit n k).symm _ _ fun ⟨i₂, J₂⟩ ↦ ?_
  rw [tensorSq_apply, multiMatTensorProd_apply, ← prod_modeSplit_sigma Sigma k i₁ i₂ J₁ J₂, hT]
  rfl

private theorem trace_transpose_modeUnfold_eq_inner {m : ℕ} {n : Fin m → ℕ} (k : Fin m)
    (𝒯 𝒜 : RealTensor m n) :
    ((RealTensor.modeUnfold 𝒯 k)ᵀ * RealTensor.modeUnfold 𝒜 k).trace = ⟪𝒯, 𝒜⟫ := by
  rw [← inner_matVec, ← modeUnfoldVecEquiv_apply, ← modeUnfoldVecEquiv_apply,
    LinearIsometryEquiv.inner_map_map]

/-- Every mode-$k$ matricization of $\mathcal{X} \sim \mathcal{N}(\mu, \Sigma_1, \dots, \Sigma_m)$
is matrix-variate Gaussian $\mathcal{X}[k] \sim \mathcal{N}(\mu[k], \Sigma_k, \Omega_k)$. -/
theorem IsGaussianTensor.isMatrixGaussian_modeUnfold {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {n : Fin m → ℕ} {𝒳 : Ω → RealTensor m n} {μ : RealTensor m n}
    {Sigma : (r : Fin m) → Matrix (Fin (n r)) (Fin (n r)) ℝ} {P : Measure Ω}
    (h : IsGaussianTensor 𝒳 μ Sigma P) (k : Fin m) :
    IsMatrixGaussian (fun ω ↦ RealTensor.modeUnfold (𝒳 ω) k) (RealTensor.modeUnfold μ k)
      (Sigma k) (omegaKron Sigma k) P := by
  have hProb : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hΩPSD : (omegaKron Sigma k).PosSemidef := posSemidef_omegaKron h.1 k
  have hmUnfold : Measurable (fun 𝒜 : RealTensor m n ↦ RealTensor.modeUnfold 𝒜 k) :=
    Matrix.measurable_iff.mpr fun i J ↦
      (PiLp.continuous_apply 2 _ ((RealTensor.modeEquivSplit n k).symm (i, J))).measurable
  have hUk : AEMeasurable (fun ω ↦ RealTensor.modeUnfold (𝒳 ω) k) P :=
    hmUnfold.comp_aemeasurable h.aemeasurable
  refine ⟨h.1 k, hΩPSD, measurable_matVec.comp_aemeasurable hUk, ?_⟩
  apply Measure.ext_of_charFun
    (E := EuclideanSpace ℝ (RealTensor.ModeRestIdx n k × Fin (n k)))
  ext v; let 𝒯 : RealTensor m n := (modeUnfoldVecEquiv m n k).symm v
  have hv : v = matVec (RealTensor.modeUnfold 𝒯 k) := by
    rw [← modeUnfoldVecEquiv_apply, LinearIsometryEquiv.apply_symm_apply]
  have hquad : v.ofLp ⬝ᵥ (omegaKron Sigma k ⊗ₖ Sigma k) *ᵥ v.ofLp =
      ((RealTensor.modeUnfold 𝒯 k)ᵀ * Sigma k * RealTensor.modeUnfold 𝒯 k *
        omegaKron Sigma k).trace := by
    have hSymm : (omegaKron Sigma k)ᵀ = omegaKron Sigma k := by simpa using hΩPSD.1.eq
    have hmv : (omegaKron Sigma k ⊗ₖ Sigma k) *ᵥ v.ofLp =
        (matVec (Sigma k * RealTensor.modeUnfold 𝒯 k * omegaKron Sigma k)).ofLp := by
      conv_rhs => rw [← hSymm]
      rw [hv, matVec_mul_mul_transpose]; rfl
    rw [hmv]
    have hdot : v.ofLp ⬝ᵥ
        (matVec (Sigma k * RealTensor.modeUnfold 𝒯 k * omegaKron Sigma k)).ofLp =
        ⟪v, matVec (Sigma k * RealTensor.modeUnfold 𝒯 k * omegaKron Sigma k)⟫ := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hdot, hv, inner_matVec]; simp [Matrix.mul_assoc]
  rw [charFun_multivariateGaussian (posSemidef_kronecker (h.1 k) hΩPSD) v, hquad, hv,
    inner_matVec, trace_transpose_modeUnfold_eq_inner, trace_modeUnfold_eq_op2mInner h.1 k 𝒯]
  change matCharFun (fun ω ↦ RealTensor.modeUnfold (𝒳 ω) k) P (RealTensor.modeUnfold 𝒯 k) = _
  rw [matCharFun_eq_expect hUk]
  simp_rw [trace_transpose_modeUnfold_eq_inner]
  rw [← tensorCharFun_eq_expect h.aemeasurable 𝒯, h.tensorCharFun_eq 𝒯]

/-- Mode-$k$ fiber marginal of a Gaussian tensor: for every mode $k$ and rest-index $J$,
$A^{(k)}(:, J) \sim \mathcal{N}(M^{(k)}(:, J), (\prod_{s \ne k} (\Sigma_s)_{J_s, J_s}) \Sigma_k)$.
-/
theorem IsGaussianTensor.hasLaw_tensorModeFiber {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {n : Fin m → ℕ} {𝒳 : Ω → RealTensor m n} {μ : RealTensor m n}
    {Sigma : (r : Fin m) → Matrix (Fin (n r)) (Fin (n r)) ℝ} {P : Measure Ω}
    (h : IsGaussianTensor 𝒳 μ Sigma P) (k : Fin m) (J : RealTensor.ModeRestIdx n k) :
    HasLaw (fun ω ↦ tensorModeFiber (𝒳 ω) k J)
      (multivariateGaussian (tensorModeFiber μ k J)
        ((∏ s : {s : Fin m // s ≠ k}, Sigma s.1 (J s) (J s)) • Sigma k)) P := by
  simpa only [← tensorModeFiber_eq_matCol, omegaKron_apply] using
    (h.isMatrixGaussian_modeUnfold k).hasLaw_matCol J

/-- For $m > 0$, an a.e.-measurable tensor $\mathcal{X}$ is Gaussian
$\mathcal{N}(\mu, \Sigma_1, \dots, \Sigma_m)$ iff every mode-$k$ matricization is
$\mathcal{N}(\mu[k], \Sigma_k, \Omega_k)$. -/
theorem isGaussianTensor_iff_modeUnfold {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {n : Fin m → ℕ} (hm : 0 < m) {P : Measure Ω}
    {𝒳 : Ω → RealTensor m n} (hX : AEMeasurable 𝒳 P) {μ : RealTensor m n}
    {Sigma : (r : Fin m) → Matrix (Fin (n r)) (Fin (n r)) ℝ} :
    IsGaussianTensor 𝒳 μ Sigma P ↔
      ∀ k : Fin m, IsMatrixGaussian (fun ω ↦ RealTensor.modeUnfold (𝒳 ω) k)
        (RealTensor.modeUnfold μ k) (Sigma k) (omegaKron Sigma k) P := by
  refine ⟨fun h k ↦ h.isMatrixGaussian_modeUnfold k, fun hAll ↦ ?_⟩
  have hS : ∀ r : Fin m, (Sigma r).PosSemidef := fun r ↦ (hAll r).posSemidef_left
  let k₀ : Fin m := ⟨0, hm⟩
  have hProb : IsProbabilityMeasure P := (hAll k₀).isProbabilityMeasure
  refine ⟨hS, hX, ?_⟩
  apply Measure.ext_of_charFun (E := RealTensor m n); ext 𝒯
  rw [charFun_multivariateGaussian (posSemidef_tensorKronCov hS) 𝒯, quad_tensorKronCov_eq]
  change tensorCharFun 𝒳 P 𝒯 = _; rw [tensorCharFun_eq_expect hX 𝒯]
  simp_rw [← trace_transpose_modeUnfold_eq_inner k₀ 𝒯]
  rw [← matCharFun_eq_expect (hAll k₀).aemeasurable (RealTensor.modeUnfold 𝒯 k₀),
    (hAll k₀).matCharFun_eq, trace_transpose_modeUnfold_eq_inner,
    trace_modeUnfold_eq_op2mInner hS k₀ 𝒯]

private theorem hquad_multiModeRight {m : ℕ} {n p : Fin m → ℕ}
    (U : (k : Fin m) → Matrix (Fin (n k)) (Fin (p k)) ℝ)
    (Sigma : (k : Fin m) → Matrix (Fin (n k)) (Fin (n k)) ℝ) (𝒯 : RealTensor m p) :
    tensorOp2mInner (tensorSq (opMulTensor (multiMatTensorProd U) 𝒯))
      (multiMatTensorProd Sigma) =
      tensorOp2mInner (tensorSq 𝒯) (multiMatTensorProd fun k ↦ (U k)ᵀ * Sigma k * U k) := by
  have hL : tensorOp2mInner (tensorSq (opMulTensor (multiMatTensorProd U) 𝒯))
      (multiMatTensorProd Sigma) =
      ∑ y : ((k : Fin m) → Fin (p k)) × ((k : Fin m) → Fin (p k)),
        (𝒯 y.1 * 𝒯 y.2) *
          ∑ x : ((k : Fin m) → Fin (n k)) × ((k : Fin m) → Fin (n k)),
            ∏ k : Fin m, (U k (x.1 k) (y.1 k) * Sigma k (x.1 k) (x.2 k) * U k (x.2 k) (y.2 k)) := by
    simp only [tensorOp2mInner_def, tensorSq_apply, opMulTensor_apply, multiMatTensorProd_apply]
    have h1 : ∀ J₁ J₂ : (k : Fin m) → Fin (n k),
        (∑ I₁, (∏ k, U k (J₁ k) (I₁ k)) * 𝒯 I₁) *
          (∑ I₂, (∏ k, U k (J₂ k) (I₂ k)) * 𝒯 I₂) * (∏ k, Sigma k (J₁ k) (J₂ k)) =
        ∑ y : ((k : Fin m) → Fin (p k)) × ((k : Fin m) → Fin (p k)),
          (𝒯 y.1 * 𝒯 y.2) *
            ∏ k, (U k (J₁ k) (y.1 k) * Sigma k (J₁ k) (J₂ k) * U k (J₂ k) (y.2 k)) :=
      fun J₁ J₂ ↦ by
        rw [Finset.sum_mul, Finset.sum_mul]
        rw [show (∑ I₁, ((∏ k, U k (J₁ k) (I₁ k)) * 𝒯 I₁ *
              ∑ I₂, (∏ k, U k (J₂ k) (I₂ k)) * 𝒯 I₂) * ∏ k, Sigma k (J₁ k) (J₂ k)) =
            ∑ I₁, ∑ I₂, (𝒯 I₁ * 𝒯 I₂) *
              ∏ k, (U k (J₁ k) (I₁ k) * Sigma k (J₁ k) (J₂ k) * U k (J₂ k) (I₂ k)) from
          Finset.sum_congr rfl fun I₁ _ ↦ by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun I₂ _ ↦ by
              rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring]
        exact (Fintype.sum_prod_type' ..).symm
    simp_rw [h1]
    rw [← Fintype.sum_prod_type', Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum ..).symm
  have hR : tensorOp2mInner (tensorSq 𝒯) (multiMatTensorProd fun k ↦ (U k)ᵀ * Sigma k * U k) =
      ∑ y : ((k : Fin m) → Fin (p k)) × ((k : Fin m) → Fin (p k)),
        (𝒯 y.1 * 𝒯 y.2) *
          ∑ x : ((k : Fin m) → Fin (n k)) × ((k : Fin m) → Fin (n k)),
            ∏ k : Fin m, (U k (x.1 k) (y.1 k) * Sigma k (x.1 k) (x.2 k) * U k (x.2 k) (y.2 k)) := by
    simp only [tensorOp2mInner_def, tensorSq_apply, multiMatTensorProd_apply]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun ⟨I₁, I₂⟩ _ ↦ congr_arg _ ?_
    have hentry : ∀ k : Fin m, ((U k)ᵀ * Sigma k * U k) (I₁ k) (I₂ k) =
        ∑ r : Fin (n k) × Fin (n k), (U k r.1 (I₁ k) * Sigma k r.1 r.2 * U k r.2 (I₂ k)) :=
      fun k ↦ by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    simp_rw [hentry]
    have hp : (∏ k : Fin m, ∑ r : Fin (n k) × Fin (n k),
          (U k r.1 (I₁ k) * Sigma k r.1 r.2 * U k r.2 (I₂ k))) =
        ∑ Q : (k : Fin m) → Fin (n k) × Fin (n k),
          ∏ k : Fin m, (U k (Q k).1 (I₁ k) * Sigma k (Q k).1 (Q k).2 * U k (Q k).2 (I₂ k)) := by
      simpa [Fintype.piFinset_univ] using Fintype.prod_sum
        (fun (k : Fin m) (r : Fin (n k) × Fin (n k)) ↦
          U k r.1 (I₁ k) * Sigma k r.1 r.2 * U k r.2 (I₂ k))
    rw [hp]
    exact Fintype.sum_equiv
      { toFun := fun Q ↦ (fun k ↦ (Q k).1, fun k ↦ (Q k).2)
        invFun := fun q k ↦ (q.1 k, q.2 k)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
      _ _ fun _ ↦ rfl
  exact hL.trans hR.symm

/-- Multi-mode affine transformation of a Gaussian tensor:
$c + \mathcal{X} \cdot [U_1, \dots, U_m] \sim
\mathcal{N}(c + \mu \cdot [U_1, \dots, U_m], U_1^\top \Sigma_1 U_1, \dots, U_m^\top \Sigma_m U_m)$.
-/
theorem IsGaussianTensor.multiModeRight {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {n p : Fin m → ℕ} {𝒳 : Ω → RealTensor m n} {μ : RealTensor m n}
    {Sigma : (k : Fin m) → Matrix (Fin (n k)) (Fin (n k)) ℝ} {P : Measure Ω}
    (h : IsGaussianTensor 𝒳 μ Sigma P)
    (c : RealTensor m p) (U : (k : Fin m) → Matrix (Fin (n k)) (Fin (p k)) ℝ) :
    IsGaussianTensor (fun ω ↦ c + tensorMultiModeRight (𝒳 ω) U)
      (c + tensorMultiModeRight μ U) (fun k ↦ (U k)ᵀ * Sigma k * U k) P := by
  have hProb : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hPSD : ∀ k : Fin m, ((U k)ᵀ * Sigma k * U k).PosSemidef := fun k ↦ by
    simpa [Matrix.mul_assoc] using (h.1 k).conjTranspose_mul_mul_same (U k)
  have hY : AEMeasurable (fun ω ↦ c + tensorMultiModeRight (𝒳 ω) U) P :=
    ((continuous_const.add (continuous_tensorMultiModeRight U)).measurable).comp_aemeasurable
      h.aemeasurable
  refine ⟨hPSD, hY, ?_⟩
  apply Measure.ext_of_charFun (E := RealTensor m p); ext 𝒯
  rw [charFun_multivariateGaussian (posSemidef_tensorKronCov hPSD) 𝒯, quad_tensorKronCov_eq]
  change tensorCharFun (fun ω ↦ c + tensorMultiModeRight (𝒳 ω) U) P 𝒯 = _
  rw [tensorCharFun_eq_expect hY 𝒯]
  have hInner : ∀ 𝒜 : RealTensor m n,
      ⟪𝒯, c + tensorMultiModeRight 𝒜 U⟫ = ⟪𝒯, c⟫ + ⟪opMulTensor (multiMatTensorProd U) 𝒯, 𝒜⟫ :=
    fun 𝒜 ↦ by rw [inner_add_right, tensorMultiModeRight_eq_tensorMulOp, inner_tensorMulOp_right]
  simp_rw [hInner, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [integral_const_mul, ← tensorCharFun_eq_expect h.aemeasurable, h.tensorCharFun_eq,
    ← Complex.exp_add, hquad_multiModeRight U Sigma 𝒯]
  exact congr_arg Complex.exp (by ring)

/-- Multi-mode affine image of an SND tensor: $\mathcal{M} + \mathcal{Z} \cdot [U_1, \dots, U_m]
\sim \mathcal{N}(\mathcal{M}, U_1^\top U_1, \dots, U_m^\top U_m)$. -/
theorem IsSNDTensor.isGaussianTensor_multiModeRight {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {n p : Fin m → ℕ} {𝒵 : Ω → RealTensor m n} {P : Measure Ω}
    (hZ : IsSNDTensor 𝒵 P) (ℳ : RealTensor m p)
    (U : (k : Fin m) → Matrix (Fin (n k)) (Fin (p k)) ℝ) :
    IsGaussianTensor (fun ω ↦ ℳ + tensorMultiModeRight (𝒵 ω) U)
      ℳ (fun k ↦ (U k)ᵀ * U k) P := by
  have h0 := (isGaussianTensor_zero_ones_iff.mpr hZ).multiModeRight ℳ U
  have hzero : tensorMultiModeRight (0 : RealTensor m n) U = 0 := by ext _; simp
  simpa [hzero] using h0

/-- Third-order multi-mode affine theorem: $\mathcal{M} + \mathcal{X} \times_1 U_1 \times_2 U_2
\times_3 U_3 \sim \mathcal{N}(\mathcal{M}, U_1^\top U_1, U_2^\top U_2, U_3^\top U_3)$. -/
theorem IsSNDTensor3.isGaussianTensor_multiModeRight {Ω : Type*} [MeasurableSpace Ω]
    {n₁ n₂ n₃ : ℕ} {𝒳 : Ω → RealTensor 3 ![n₁, n₂, n₃]} {P : Measure Ω}
    (hX : IsSNDTensor3 𝒳 P) (ℳ : RealTensor 3 ![n₁, n₂, n₃])
    (U : (k : Fin 3) → Matrix (Fin (![n₁, n₂, n₃] k)) (Fin (![n₁, n₂, n₃] k)) ℝ) :
    IsGaussianTensor (fun ω ↦ ℳ + tensorMultiModeRight (𝒳 ω) U)
      ℳ (fun k ↦ (U k)ᵀ * U k) P :=
  hX.isSNDTensor.isGaussianTensor_multiModeRight ℳ U

private theorem tensorMultiModeRight_comp {m : ℕ} {n p q : Fin m → ℕ}
    (𝒜 : RealTensor m n) (U : (k : Fin m) → Matrix (Fin (n k)) (Fin (p k)) ℝ)
    (V : (k : Fin m) → Matrix (Fin (p k)) (Fin (q k)) ℝ) :
    tensorMultiModeRight (tensorMultiModeRight 𝒜 U) V =
      tensorMultiModeRight 𝒜 (fun k ↦ U k * V k) := by
  ext I; simp only [tensorMultiModeRight_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hp : (∏ k : Fin m, ∑ r : Fin (p k), U k (J k) r * V k r (I k)) =
      ∑ K : (k : Fin m) → Fin (p k), ∏ k : Fin m, (U k (J k) (K k) * V k (K k) (I k)) := by
    simpa [Fintype.piFinset_univ] using Fintype.prod_sum
      (fun (k : Fin m) (r : Fin (p k)) ↦ U k (J k) r * V k r (I k))
  rw [hp, Finset.mul_sum]; refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

private theorem tensorMultiModeRight_ones {m : ℕ} {n : Fin m → ℕ} (𝒜 : RealTensor m n) :
    tensorMultiModeRight 𝒜 (fun k ↦ (1 : Matrix (Fin (n k)) (Fin (n k)) ℝ)) = 𝒜 := by
  ext I; rw [tensorMultiModeRight_apply]
  have hterm : ∀ J : (k : Fin m) → Fin (n k),
      (∏ k : Fin m, (1 : Matrix (Fin (n k)) (Fin (n k)) ℝ) (J k) (I k)) =
        if J = I then 1 else 0 := fun J ↦ by
    by_cases h : J = I
    · subst h; simp
    · simp only [h, ↓reduceIte]; obtain ⟨k, hk⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)
  simp [hterm]

/-- Pathwise invertible third-order SND representation when every $U_k$ is nonsingular and
$\Sigma_k = U_k^\top U_k$. -/
theorem isGaussianTensor_three_iff_exists_snd3 {Ω : Type*} [MeasurableSpace Ω]
    {n₁ n₂ n₃ : ℕ} {𝒴 : Ω → RealTensor 3 ![n₁, n₂, n₃]} {ℳ : RealTensor 3 ![n₁, n₂, n₃]}
    {Sigma U : (k : Fin 3) → Matrix (Fin (![n₁, n₂, n₃] k)) (Fin (![n₁, n₂, n₃] k)) ℝ}
    {P : Measure Ω} (hSigma : ∀ k, Sigma k = (U k)ᵀ * U k) (hU : ∀ k, IsUnit (U k).det) :
    IsGaussianTensor 𝒴 ℳ Sigma P ↔
      ∃ 𝒳 : Ω → RealTensor 3 ![n₁, n₂, n₃],
        IsSNDTensor3 𝒳 P ∧ ∀ ω, 𝒴 ω = ℳ + tensorMultiModeRight (𝒳 ω) U := by
  constructor
  · intro hY
    let Uinv : (k : Fin 3) → Matrix (Fin (![n₁, n₂, n₃] k)) (Fin (![n₁, n₂, n₃] k)) ℝ :=
      fun k ↦ (U k)⁻¹
    let c : RealTensor 3 ![n₁, n₂, n₃] := - tensorMultiModeRight ℳ Uinv
    have hX := hY.multiModeRight c Uinv
    have hmean : c + tensorMultiModeRight ℳ Uinv = 0 := neg_add_cancel _
    have hcov : (fun k ↦ (Uinv k)ᵀ * Sigma k * Uinv k) = fun _ ↦ 1 := by
      funext k; dsimp only [Uinv]; rw [hSigma k]
      calc ((U k)⁻¹)ᵀ * ((U k)ᵀ * U k) * (U k)⁻¹
        _ = (U k * (U k)⁻¹)ᵀ * (U k * (U k)⁻¹) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv _ (hU k), Matrix.transpose_one, mul_one]
    rw [hmean, hcov, isGaussianTensor_zero_ones_iff, isSNDTensor_three_iff_isSNDTensor3] at hX
    refine ⟨fun ω ↦ c + tensorMultiModeRight (𝒴 ω) Uinv, hX, fun ω ↦ ?_⟩
    have hlin : ∀ 𝒜 ℬ : RealTensor 3 ![n₁, n₂, n₃],
        tensorMultiModeRight (𝒜 + ℬ) U =
          tensorMultiModeRight 𝒜 U + tensorMultiModeRight ℬ U := fun 𝒜 ℬ ↦ by
      ext I; simp [tensorMultiModeRight_apply, add_mul, Finset.sum_add_distrib]
    have hneg : ∀ 𝒜 : RealTensor 3 ![n₁, n₂, n₃],
        tensorMultiModeRight (-𝒜) U = - tensorMultiModeRight 𝒜 U := fun 𝒜 ↦ by
      ext I; simp [tensorMultiModeRight_apply]
    have hinvU : (fun k ↦ Uinv k * U k) = fun _ ↦ 1 :=
      funext fun k ↦ Matrix.nonsing_inv_mul (U k) (hU k)
    rw [hlin, dsimp% hneg (tensorMultiModeRight ℳ Uinv), tensorMultiModeRight_comp,
      tensorMultiModeRight_comp, hinvU, tensorMultiModeRight_ones, tensorMultiModeRight_ones]
    abel
  · rintro ⟨𝒳, hXSND, hEq⟩
    rw [funext hSigma, funext hEq]; exact hXSND.isGaussianTensor_multiModeRight ℳ U

/-- Distributional multi-mode SND representation of general $m$-order Gaussian tensors via square
factors satisfying $U_k^\top U_k = \Sigma_k$. -/
theorem isGaussianTensor_iff_exists_snd_multiModeRight {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {n : Fin m → ℕ} {P : Measure Ω}
    {𝒳 : Ω → RealTensor m n} (hX : AEMeasurable 𝒳 P) {μ : RealTensor m n}
    {Sigma : (k : Fin m) → Matrix (Fin (n k)) (Fin (n k)) ℝ} :
    IsGaussianTensor 𝒳 μ Sigma P ↔
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
        (_ : IsProbabilityMeasure P') (𝒵 : Ω' → RealTensor m n)
        (U : (k : Fin m) → Matrix (Fin (n k)) (Fin (n k)) ℝ),
        (∀ k : Fin m, (U k)ᵀ * U k = Sigma k) ∧ IsSNDTensor 𝒵 P' ∧
        P.map 𝒳 = P'.map (fun ω' ↦ μ + tensorMultiModeRight (𝒵 ω') U) := by
  constructor
  · intro hG
    let U : (k : Fin m) → Matrix (Fin (n k)) (Fin (n k)) ℝ := fun k ↦ CFC.sqrt (Sigma k)
    have hUTU : ∀ k : Fin m, (U k)ᵀ * U k = Sigma k := fun k ↦ by
      have hSymm : (U k)ᵀ = U k := by simpa using (CFC.sqrt_nonneg (Sigma k)).posSemidef.1.eq
      rw [hSymm]; exact CFC.sqrt_mul_sqrt_self (Sigma k) (hG.1 k).nonneg
    have hZSND : IsSNDTensor (id : RealTensor m n → RealTensor m n) (stdGaussian _) := HasLaw.id
    have hY := hZSND.isGaussianTensor_multiModeRight μ U; rw [funext hUTU] at hY
    exact ⟨RealTensor m n, inferInstance, stdGaussian (RealTensor m n), inferInstance,
      id, U, hUTU, hZSND, hG.2.map_eq.trans hY.2.map_eq.symm⟩
  · rintro ⟨Ω', mΩ', P', hP', 𝒵, U, hUTU, hZSND, hMap⟩
    have hY := hZSND.isGaussianTensor_multiModeRight μ U; rw [funext hUTU] at hY
    exact ⟨hY.1, hX, hMap.trans hY.2.map_eq⟩

/-- Counterexample showing that $U_k U_k^\top = \Sigma_k$ alone does not make
$\mathcal{Z} \cdot [U_1, \dots, U_m]$ follow $\mathcal{N}(0, \Sigma_1, \dots, \Sigma_m)$ under the
right multi-mode contraction convention. -/
theorem not_isGaussianTensor_of_mul_transpose_only :
    let U₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 0]]
    let Sigma₀ : Matrix (Fin 2) (Fin 2) ℝ := U₀ * U₀ᵀ
    let P : Measure (HypercubeTensor 3 2) := stdGaussian (HypercubeTensor 3 2)
    U₀ * U₀ᵀ = Sigma₀ ∧ IsSNDTensor (id : HypercubeTensor 3 2 → HypercubeTensor 3 2) P ∧
      ¬ IsGaussianTensor (fun ω ↦ tensorMultiModeRight ω (fun _ : Fin 3 ↦ U₀))
          0 (fun _ : Fin 3 ↦ Sigma₀) P := by
  intro U₀ Sigma₀ P
  have hSND : IsSNDTensor (id : HypercubeTensor 3 2 → HypercubeTensor 3 2) P := HasLaw.id
  refine ⟨rfl, hSND, fun hBad ↦ ?_⟩
  have hGood : IsGaussianTensor (fun ω : HypercubeTensor 3 2 ↦
      tensorMultiModeRight ω (fun _ : Fin 3 ↦ U₀)) 0 (fun _ : Fin 3 ↦ U₀ᵀ * U₀) P := by
    simpa using hSND.isGaussianTensor_multiModeRight 0 (fun _ : Fin 3 ↦ U₀)
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hPolyGood := hGood.hasLaw_assocPoly x; have hPolyBad := hBad.hasLaw_assocPoly x
  have hqGood : (∏ _ : Fin 3, x.ofLp ⬝ᵥ (U₀ᵀ * U₀) *ᵥ x.ofLp) = 1 := by
    simp [x, U₀, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]
  have hqBad : (∏ _ : Fin 3, x.ofLp ⬝ᵥ Sigma₀ *ᵥ x.ofLp) = 8 := by
    have hS0 : Sigma₀ = Matrix.of ![![(2 : ℝ), 0], ![0, 0]] := by
      ext i j
      rw [show Sigma₀ = U₀ * U₀ᵀ from rfl, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.transpose_apply, Matrix.transpose_apply]
      fin_cases i <;> fin_cases j <;> norm_num [U₀]
    rw [hS0]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two, x, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hvar := congr_arg (fun m : Measure ℝ ↦ Var[id; m])
    (hPolyGood.map_eq.symm.trans hPolyBad.map_eq)
  rw [hqGood, hqBad] at hvar; simp only [variance_id_gaussianReal] at hvar; norm_num at hvar

/-- Counterexample showing that omitting the mean shift $\mathcal{M} + \cdots$ fails whenever
$\mathcal{M} \ne 0$. -/
theorem not_isGaussianTensor_multiModeRight_of_mean_ne {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {n : Fin m → ℕ} {𝒳 : Ω → RealTensor m n} {P : Measure Ω}
    (hX : IsSNDTensor 𝒳 P) {ℳ : RealTensor m n} (hℳ : ℳ ≠ 0)
    (Sigma U : (k : Fin m) → Matrix (Fin (n k)) (Fin (n k)) ℝ) :
    ¬ IsGaussianTensor (fun ω ↦ tensorMultiModeRight (𝒳 ω) U) ℳ Sigma P := by
  intro hBad
  have hGood : IsGaussianTensor (fun ω ↦ tensorMultiModeRight (𝒳 ω) U)
      0 (fun k ↦ (U k)ᵀ * U k) P := by simpa using hX.isGaussianTensor_multiModeRight 0 U
  let 𝒯 : RealTensor m n := (Real.pi / (2 * ‖ℳ‖ ^ 2)) • ℳ
  have hNormPos : 0 < ‖ℳ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hℳ)
  have hInner : ⟪𝒯, ℳ⟫ = Real.pi / 2 := by
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    field_simp [hNormPos.ne']
  have hcf1 := hGood.tensorCharFun_eq 𝒯; have hcf2 := hBad.tensorCharFun_eq 𝒯
  rw [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub] at hcf1; rw [hInner] at hcf2
  have hre1 : 0 < (tensorCharFun (fun ω ↦ tensorMultiModeRight (𝒳 ω) U) P 𝒯).re := by
    rw [hcf1, show (-(↑(tensorOp2mInner (tensorSq 𝒯) (multiMatTensorProd fun k ↦ (U k)ᵀ * U k)) /
      2) : ℂ) = ↑(- tensorOp2mInner (tensorSq 𝒯) (multiMatTensorProd fun k ↦ (U k)ᵀ * U k) / 2)
      by push_cast; ring, Complex.exp_ofReal_re]
    exact Real.exp_pos _
  have hre2 : (tensorCharFun (fun ω ↦ tensorMultiModeRight (𝒳 ω) U) P 𝒯).re = 0 := by
    let q : ℝ := - tensorOp2mInner (tensorSq 𝒯) (multiMatTensorProd Sigma) / 2
    rw [hcf2, show (↑(Real.pi / 2) * Complex.I -
      ↑(tensorOp2mInner (tensorSq 𝒯) (multiMatTensorProd Sigma)) / 2 : ℂ) =
      (q : ℂ) + (↑Real.pi / 2) * Complex.I by dsimp only [q]; push_cast; ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← Complex.ofReal_exp]
    simp [Complex.mul_re]
  linarith

/-- Nonsingular upper-triangular $2 \times 2$ mode factors for `witnessGaussianTensor3`. -/
def witnessU3 : (k : Fin 3) → Matrix (Fin (![2, 2, 2] k)) (Fin (![2, 2, 2] k)) ℝ
  | ⟨0, _⟩ => Matrix.of ![![1, 1], ![0, 1]]
  | ⟨1, _⟩ => Matrix.of ![![1, -1], ![0, 2]]
  | ⟨2, _⟩ => Matrix.of ![![2, 1], ![0, 1]]

/-- Nonzero $2 \times 2 \times 2$ mean tensor for `witnessGaussianTensor3`. -/
noncomputable def witnessMean3 : RealTensor 3 ![2, 2, 2] :=
  hypercube3Equiv 2 (WithLp.toLp 2 fun I : Fin 3 → Fin 2 ↦ (I 0 : ℝ) + 1)

/-- Strictly positive-definite non-diagonal mode covariances $\Sigma_k = U_k^\top U_k$. -/
def witnessSigma3 : (k : Fin 3) → Matrix (Fin (![2, 2, 2] k)) (Fin (![2, 2, 2] k)) ℝ :=
  fun k ↦ (witnessU3 k)ᵀ * witnessU3 k

/-- Explicit non-degenerate $2 \times 2 \times 2$ Gaussian random tensor on
`stdGaussian (RealTensor 3 ![2, 2, 2])`. -/
noncomputable def witnessGaussianTensor3 (ω : RealTensor 3 ![2, 2, 2]) : RealTensor 3 ![2, 2, 2] :=
  witnessMean3 + tensorMultiModeRight ω witnessU3

/-- Joint non-vacuity verification for `witnessGaussianTensor3`: nonzero mean, strictly
positive-definite mode covariances, `IsGaussianTensor`, mode-unfolding Gaussianity, and
characteristic function formula. -/
theorem isGaussianTensor_witnessGaussianTensor3 :
    let P := stdGaussian (RealTensor 3 ![2, 2, 2])
    witnessMean3 ≠ 0 ∧ (∀ k : Fin 3, (witnessSigma3 k).PosDef) ∧
      IsGaussianTensor witnessGaussianTensor3 witnessMean3 witnessSigma3 P ∧
      (∀ k : Fin 3, IsMatrixGaussian (fun ω ↦ RealTensor.modeUnfold (witnessGaussianTensor3 ω) k)
        (RealTensor.modeUnfold witnessMean3 k) (witnessSigma3 k) (omegaKron witnessSigma3 k) P) ∧
      (∀ 𝒯 : RealTensor 3 ![2, 2, 2], tensorCharFun witnessGaussianTensor3 P 𝒯 =
        Complex.exp (↑⟪𝒯, witnessMean3⟫ * Complex.I -
          ↑(tensorOp2mInner (tensorSq 𝒯) (multiMatTensorProd witnessSigma3)) / 2)) := by
  intro P
  have hMeanNe : witnessMean3 ≠ 0 := by
    intro h0
    have h1 : ((hypercube3Equiv 2).symm witnessMean3) (fun _ ↦ 0) = 0 := by
      rw [h0, map_zero]; rfl
    unfold witnessMean3 at h1; rw [LinearIsometryEquiv.symm_apply_apply] at h1; simp at h1
  have hPosDef2 : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.det ≠ 0 → (Aᵀ * A).PosDef := fun A hdet ↦ by
    have hUnit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
    exact Matrix.PosDef.conjTranspose_mul_self A fun x y hxy ↦ by
      have := congr_arg (A⁻¹ *ᵥ ·) hxy
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hUnit] using this
  have hSPD : ∀ k : Fin 3, (witnessSigma3 k).PosDef := fun k ↦ by
    fin_cases k
    · exact hPosDef2 (Matrix.of ![![1, 1], ![0, 1]]) (by simp [Matrix.det_fin_two])
    · exact hPosDef2 (Matrix.of ![![1, -1], ![0, 2]]) (by simp [Matrix.det_fin_two])
    · exact hPosDef2 (Matrix.of ![![2, 1], ![0, 1]]) (by simp [Matrix.det_fin_two])
  have hSND : IsSNDTensor (id : RealTensor 3 ![2, 2, 2] → _) P := HasLaw.id
  have hG : IsGaussianTensor witnessGaussianTensor3 witnessMean3 witnessSigma3 P :=
    hSND.isGaussianTensor_multiModeRight witnessMean3 witnessU3
  exact ⟨hMeanNe, hSPD, hG, hG.isMatrixGaussian_modeUnfold, hG.tensorCharFun_eq⟩

private theorem norm_tensorCharFun_eq_of_isGaussianTensor {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {n : Fin m → ℕ} {𝒳 : Ω → RealTensor m n} {μ : RealTensor m n}
    {Sigma : (k : Fin m) → Matrix (Fin (n k)) (Fin (n k)) ℝ} {P : Measure Ω}
    (h : IsGaussianTensor 𝒳 μ Sigma P) (𝒯 : RealTensor m n) :
    ‖tensorCharFun 𝒳 P 𝒯‖ =
      Real.exp (- (𝒯.ofLp ⬝ᵥ tensorKronCov Sigma *ᵥ 𝒯.ofLp) / 2) := by
  rw [h.tensorCharFun_eq 𝒯, ← quad_tensorKronCov_eq, Complex.norm_exp]; congr 1
  simp [Complex.sub_re, Complex.mul_re]; ring

/-- Counterexample to mode-$k$ fiber independence in Eq. (4.1): for the strictly positive-definite
$2 \times 2 \times 2$ Gaussian tensor `witnessGaussianTensor3`, every mode-0 fiber has its Gaussian
marginal law, yet the mode-0 fibers are not independent. -/
theorem witnessGaussianTensor3_not_iIndepFun_tensorModeFiber :
    let P := stdGaussian (RealTensor 3 ![2, 2, 2])
    (∀ k : Fin 3, (witnessSigma3 k).PosDef) ∧
      IsGaussianTensor witnessGaussianTensor3 witnessMean3 witnessSigma3 P ∧
      (∀ J : RealTensor.ModeRestIdx ![2, 2, 2] 0,
        HasLaw (fun ω ↦ tensorModeFiber (witnessGaussianTensor3 ω) 0 J)
          (multivariateGaussian (tensorModeFiber witnessMean3 0 J)
            ((∏ s : {s : Fin 3 // s ≠ 0}, witnessSigma3 s.1 (J s) (J s)) • witnessSigma3 0)) P) ∧
      ¬ ProbabilityTheory.iIndepFun
          (fun J ω ↦ tensorModeFiber (witnessGaussianTensor3 ω) 0 J) P := by
  intro P
  obtain ⟨_, hSPD, hG, _, _⟩ := isGaussianTensor_witnessGaussianTensor3
  refine ⟨hSPD, hG, hG.hasLaw_tensorModeFiber 0, fun hInd ↦ ?_⟩
  have hProb : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let z0 : Fin (![2, 2, 2] 0) := ⟨0, by decide⟩
  let J₀ : RealTensor.ModeRestIdx ![2, 2, 2] 0 :=
    fun s ↦ ⟨0, by rcases s with ⟨s, _⟩; fin_cases s <;> decide +revert⟩
  let J₁ : RealTensor.ModeRestIdx ![2, 2, 2] 0 := fun s ↦
    if s.1 = 1 then ⟨1, by rcases s with ⟨s, _⟩; fin_cases s <;> decide +revert⟩
    else ⟨0, by rcases s with ⟨s, _⟩; fin_cases s <;> decide +revert⟩
  have hJne : J₀ ≠ J₁ := fun h ↦ by
    have := congr_arg Fin.val (congr_fun h ⟨⟨1, by decide⟩, by decide⟩); simp [J₀, J₁] at this
  let I₀ : (k : Fin 3) → Fin (![2, 2, 2] k) :=
    (RealTensor.modeEquivSplit ![2, 2, 2] 0).symm (z0, J₀)
  let I₁ : (k : Fin 3) → Fin (![2, 2, 2] k) :=
    (RealTensor.modeEquivSplit ![2, 2, 2] 0).symm (z0, J₁)
  let e₀ : RealTensor 3 ![2, 2, 2] := EuclideanSpace.single I₀ 1
  let e₁ : RealTensor 3 ![2, 2, 2] := EuclideanSpace.single I₁ 1
  let u : EuclideanSpace ℝ (Fin (![2, 2, 2] 0)) := EuclideanSpace.single z0 1
  let F := fun (J : RealTensor.ModeRestIdx ![2, 2, 2] 0) ω ↦
    tensorModeFiber (witnessGaussianTensor3 ω) 0 J
  have hmF : ∀ J, AEMeasurable (F J) P := fun J ↦ (hG.hasLaw_tensorModeFiber 0 J).aemeasurable
  have hcfF : ∀ J, MeasureTheory.charFun (P.map (F J)) u =
      tensorCharFun witnessGaussianTensor3 P
        (EuclideanSpace.single ((RealTensor.modeEquivSplit ![2, 2, 2] 0).symm (z0, J)) 1) :=
    fun J ↦ by
      rw [MeasureTheory.charFun_apply, integral_map (hmF J)
        (Measurable.aestronglyMeasurable (by fun_prop)),
        tensorCharFun_eq_expect hG.aemeasurable]
      refine integral_congr_ae (ae_of_all P fun ω ↦ ?_); dsimp only [F, u]
      rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left]; simp
  have hcfAdd : MeasureTheory.charFun (P.map (fun ω ↦ F J₀ ω + F J₁ ω)) u =
      tensorCharFun witnessGaussianTensor3 P (e₀ + e₁) := by
    have hmAdd : AEMeasurable (fun ω ↦ F J₀ ω + F J₁ ω) P := (hmF J₀).add (hmF J₁)
    rw [MeasureTheory.charFun_apply, integral_map hmAdd
      (Measurable.aestronglyMeasurable (by fun_prop)),
      tensorCharFun_eq_expect hG.aemeasurable]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_); dsimp only [F, u, e₀, e₁]
    rw [inner_add_left, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right,
      inner_add_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp [I₀, I₁]
  have hMul := congr_fun ((hInd.indepFun hJne).charFun_map_fun_add_eq_mul (hmF J₀) (hmF J₁)) u
  dsimp only [Pi.mul_apply] at hMul; rw [hcfAdd, hcfF J₀, hcfF J₁] at hMul
  have hNorm := congr_arg (‖·‖) hMul
  rw [norm_mul, norm_tensorCharFun_eq_of_isGaussianTensor hG (e₀ + e₁),
    norm_tensorCharFun_eq_of_isGaussianTensor hG e₀,
    norm_tensorCharFun_eq_of_isGaussianTensor hG e₁, ← Real.exp_add] at hNorm
  have hLin := Real.exp_injective hNorm
  have hQuad : (e₀ + e₁).ofLp ⬝ᵥ tensorKronCov witnessSigma3 *ᵥ (e₀ + e₁).ofLp =
      e₀.ofLp ⬝ᵥ tensorKronCov witnessSigma3 *ᵥ e₀.ofLp +
        tensorKronCov witnessSigma3 I₀ I₁ + tensorKronCov witnessSigma3 I₁ I₀ +
        e₁.ofLp ⬝ᵥ tensorKronCov witnessSigma3 *ᵥ e₁.ofLp := by
    have hsingle : ∀ a b : (k : Fin 3) → Fin (![2, 2, 2] k),
        (EuclideanSpace.single a (1 : ℝ)).ofLp ⬝ᵥ
          tensorKronCov witnessSigma3 *ᵥ (EuclideanSpace.single b (1 : ℝ)).ofLp =
          tensorKronCov witnessSigma3 a b := fun a b ↦ by
      simp [dotProduct, Matrix.mulVec]
    simp only [WithLp.ofLp_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
    rw [show e₀.ofLp ⬝ᵥ tensorKronCov witnessSigma3 *ᵥ e₁.ofLp =
        tensorKronCov witnessSigma3 I₀ I₁ from hsingle I₀ I₁,
      show e₁.ofLp ⬝ᵥ tensorKronCov witnessSigma3 *ᵥ e₀.ofLp =
        tensorKronCov witnessSigma3 I₁ I₀ from hsingle I₁ I₀]
    ring
  rw [hQuad] at hLin
  have hCross : tensorKronCov witnessSigma3 I₀ I₁ = -4 ∧
      tensorKronCov witnessSigma3 I₁ I₀ = -4 := by
    have hI₀ : I₀ 0 = (0 : Fin 2) ∧ I₀ 1 = (0 : Fin 2) ∧ I₀ 2 = (0 : Fin 2) :=
      ⟨Fin.ext rfl, Fin.ext rfl, Fin.ext rfl⟩
    have hI₁ : I₁ 0 = (0 : Fin 2) ∧ I₁ 1 = (1 : Fin 2) ∧ I₁ 2 = (0 : Fin 2) :=
      ⟨Fin.ext rfl, Fin.ext rfl, Fin.ext rfl⟩
    have hS0 : witnessSigma3 0 (0 : Fin 2) (0 : Fin 2) = 1 := by
      change ((Matrix.of ![![(1 : ℝ), 1], ![0, 1]])ᵀ *
        Matrix.of ![![(1 : ℝ), 1], ![0, 1]]) 0 0 = 1
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hS1a : witnessSigma3 1 (0 : Fin 2) (1 : Fin 2) = -1 := by
      change ((Matrix.of ![![(1 : ℝ), -1], ![0, 2]])ᵀ *
        Matrix.of ![![(1 : ℝ), -1], ![0, 2]]) 0 1 = -1
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hS1b : witnessSigma3 1 (1 : Fin 2) (0 : Fin 2) = -1 := by
      change ((Matrix.of ![![(1 : ℝ), -1], ![0, 2]])ᵀ *
        Matrix.of ![![(1 : ℝ), -1], ![0, 2]]) 1 0 = -1
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hS2 : witnessSigma3 2 (0 : Fin 2) (0 : Fin 2) = 4 := by
      change ((Matrix.of ![![(2 : ℝ), 1], ![0, 1]])ᵀ *
        Matrix.of ![![(2 : ℝ), 1], ![0, 1]]) 0 0 = 4
      simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    refine ⟨?_, ?_⟩
    · rw [tensorKronCov_apply, Fin.prod_univ_three, hI₀.1, hI₀.2.1, hI₀.2.2, hI₁.1, hI₁.2.1,
        hI₁.2.2, hS0, hS1a, hS2]; norm_num
    · rw [tensorKronCov_apply, Fin.prod_univ_three, hI₀.1, hI₀.2.1, hI₀.2.2, hI₁.1, hI₁.2.1,
        hI₁.2.2, hS0, hS1b, hS2]; norm_num
  linarith [hCross.1, hCross.2]

/-- Hypercubic order-2 tensor in `HypercubeTensor 2 2` induced by `brahmaguptaMatrix`. -/
noncomputable def brahmaguptaHypercube2 (z : EuclideanSpace ℝ (Fin 2)) : HypercubeTensor 2 2 :=
  WithLp.toLp 2 fun I : Fin 2 → Fin 2 ↦ brahmaguptaMatrix z (I 0) (I 1)

/-- Counterexample to the hypercubic polynomial `"if"` converse (`main.tex` line 933): for every
vector $\mathbf{x} \in \mathbb{R}^2$, $\mathcal{A}(z)\mathbf{x}^2$ follows a univariate Gaussian
distribution, yet $\mathcal{A} = \mathrm{brahmaguptaHypercube2}$ is not a Gaussian tensor for any
parameters $(\mathcal{M}, \Sigma_1, \Sigma_2)$. -/
theorem brahmaguptaHypercube2_forall_assocPoly_gaussian_not_isGaussianTensor :
    let P := stdGaussian (EuclideanSpace ℝ (Fin 2))
    (∀ x : EuclideanSpace ℝ (Fin 2), ∃ (m₀ : ℝ) (v₀ : ℝ≥0),
      HasLaw (fun z ↦ assocPoly (brahmaguptaHypercube2 z) x) (gaussianReal m₀ v₀) P) ∧
      ∀ (ℳ : HypercubeTensor 2 2) (Sigma : (k : Fin 2) → Matrix (Fin 2) (Fin 2) ℝ),
        ¬ IsGaussianTensor brahmaguptaHypercube2 ℳ Sigma P := by
  intro P; refine ⟨fun x ↦ ?_, fun ℳ Sigma hG ↦ ?_⟩
  · let c : ℝ := (x 0) ^ 2 + (x 1) ^ 2
    have hStd : IsStdNormalVec (id : EuclideanSpace ℝ (Fin 2) → _) P := HasLaw.id
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hu₀ : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_sphere_zero_iff_norm]; refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [u₀]
    have hZ0 : HasLaw (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (gaussianReal 0 1) P :=
      ((isStdNormalVec_iff_unit_inner measurable_id.aemeasurable).mp hStd u₀ hu₀).congr
        (ae_of_all P fun z ↦ by dsimp only; simp [PiLp.inner_apply, Fin.sum_univ_two, u₀])
    refine ⟨_, _, (gaussianReal_const_mul hZ0 c).congr (ae_of_all P fun z ↦ ?_)⟩
    dsimp only [c, brahmaguptaHypercube2]
    rw [assocPoly_eq_sum]
    have hsum : (∑ I : Fin 2 → Fin 2,
        (WithLp.toLp 2 (fun J : Fin 2 → Fin 2 ↦ brahmaguptaMatrix z (J 0) (J 1)) :
          HypercubeTensor 2 2) I * ∏ r : Fin 2, x (I r)) =
        ∑ i : Fin 2, ∑ j : Fin 2, brahmaguptaMatrix z i j * (x i * x j) := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv
        { toFun := fun I : Fin 2 → Fin 2 ↦ (I 0, I 1)
          invFun := fun p r ↦ match r with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
          left_inv := fun I ↦ by funext r; fin_cases r <;> rfl
          right_inv := fun _ ↦ rfl }
        _ _ fun I ↦ by rw [Fin.prod_univ_two]; rfl
    rw [hsum]
    simp only [Fin.sum_univ_two, brahmaguptaMatrix_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · have hSymm0 : Sigma 0 1 0 = Sigma 0 0 1 := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hG.1 0).1.eq 0) 1
    have hSymm1 : Sigma 1 1 0 = Sigma 1 0 1 := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hG.1 1).1.eq 0) 1
    have hQuadEval : ∀ (a₀₀ a₀₁ a₁₀ a₁₁ : ℝ),
        let 𝒯 : HypercubeTensor 2 2 := WithLp.toLp 2 fun I : Fin 2 → Fin 2 ↦
          match I 0, I 1 with
          | ⟨0, _⟩, ⟨0, _⟩ => a₀₀ | ⟨0, _⟩, ⟨1, _⟩ => a₀₁
          | ⟨1, _⟩, ⟨0, _⟩ => a₁₀ | ⟨1, _⟩, ⟨1, _⟩ => a₁₁
        (∀ z, ⟪𝒯, brahmaguptaHypercube2 z⟫ = (a₀₀ + a₁₁) * z 0 + (a₀₁ - a₁₀) * z 1) ∧
          𝒯.ofLp ⬝ᵥ tensorKronCov Sigma *ᵥ 𝒯.ofLp =
            a₀₀ ^ 2 * (Sigma 0 0 0 * Sigma 1 0 0) + a₀₁ ^ 2 * (Sigma 0 0 0 * Sigma 1 1 1) +
              a₁₀ ^ 2 * (Sigma 0 1 1 * Sigma 1 0 0) + a₁₁ ^ 2 * (Sigma 0 1 1 * Sigma 1 1 1) +
              2 * a₀₀ * a₀₁ * (Sigma 0 0 0 * Sigma 1 0 1) +
              2 * a₁₀ * a₁₁ * (Sigma 0 1 1 * Sigma 1 0 1) +
              2 * a₀₀ * a₁₀ * (Sigma 0 0 1 * Sigma 1 0 0) +
              2 * a₀₁ * a₁₁ * (Sigma 0 0 1 * Sigma 1 1 1) +
              2 * (a₀₀ * a₁₁ + a₀₁ * a₁₀) * (Sigma 0 0 1 * Sigma 1 0 1) := by
      intro a₀₀ a₀₁ a₁₀ a₁₁ 𝒯
      have hFin2 : ∀ f : (Fin 2 → Fin 2) → ℝ,
          ∑ I : Fin 2 → Fin 2, f I = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := fun f ↦ by
        rw [← Fintype.sum_equiv
          { toFun := fun p : Fin 2 × Fin 2 ↦ ![p.1, p.2]
            invFun := fun I ↦ (I 0, I 1)
            left_inv := fun _ ↦ rfl
            right_inv := fun I ↦ by ext r; fin_cases r <;> rfl }
          (fun p ↦ f ![p.1, p.2]) f (fun _ ↦ rfl), Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two]; ring
      refine ⟨fun z ↦ ?_, ?_⟩
      · rw [PiLp.inner_apply, hFin2]
        simp only [𝒯, brahmaguptaHypercube2, RCLike.inner_apply, conj_trivial,
          brahmaguptaMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      · simp only [dotProduct, Matrix.mulVec]
        rw [hFin2]; simp only [hFin2]
        simp only [𝒯, tensorKronCov_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, hSymm0, hSymm1]
        ring
    have hNormFromVec : ∀ (a₀₀ a₀₁ a₁₀ a₁₁ : ℝ),
        let 𝒯 : HypercubeTensor 2 2 := WithLp.toLp 2 fun I : Fin 2 → Fin 2 ↦
          match I 0, I 1 with
          | ⟨0, _⟩, ⟨0, _⟩ => a₀₀ | ⟨0, _⟩, ⟨1, _⟩ => a₀₁
          | ⟨1, _⟩, ⟨0, _⟩ => a₁₀ | ⟨1, _⟩, ⟨1, _⟩ => a₁₁
        𝒯.ofLp ⬝ᵥ tensorKronCov Sigma *ᵥ 𝒯.ofLp = (a₀₀ + a₁₁) ^ 2 + (a₀₁ - a₁₀) ^ 2 := by
      intro a₀₀ a₀₁ a₁₀ a₁₁ 𝒯
      obtain ⟨hInn, _⟩ := hQuadEval a₀₀ a₀₁ a₁₀ a₁₁
      let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a₀₀ + a₁₁, a₀₁ - a₁₀]
      have hcf : tensorCharFun brahmaguptaHypercube2 P 𝒯 = MeasureTheory.charFun P w := by
        rw [tensorCharFun_eq_expect hG.aemeasurable, MeasureTheory.charFun_apply]
        refine integral_congr_ae (ae_of_all P fun z ↦ ?_); dsimp only
        rw [hInn z, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [w, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hw : ‖w‖ ^ 2 = (a₀₀ + a₁₁) ^ 2 + (a₀₁ - a₁₀) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [w]
      have hN := congr_arg (‖·‖) hcf
      rw [norm_tensorCharFun_eq_of_isGaussianTensor hG 𝒯, charFun_stdGaussian,
        Complex.norm_exp] at hN
      have hInj := Real.exp_injective hN
      have hre : (- (‖w‖ : ℂ) ^ 2 / 2).re = -(((a₀₀ + a₁₁) ^ 2 + (a₀₁ - a₁₀) ^ 2) / 2) := by
        have hc : (- (‖w‖ : ℂ) ^ 2 / 2) =
            (((-(((a₀₀ + a₁₁) ^ 2 + (a₀₁ - a₁₀) ^ 2) / 2) : ℝ) : ℂ)) := by
          rw [← hw]; push_cast; ring
        rw [hc, Complex.ofReal_re]
      rw [hre] at hInj; linarith
    have h1 := (hQuadEval 1 0 0 1).2; rw [hNormFromVec 1 0 0 1] at h1
    have h2 := (hQuadEval 1 0 0 (-1)).2; rw [hNormFromVec 1 0 0 (-1)] at h2
    have h3 := (hQuadEval 0 1 1 0).2; rw [hNormFromVec 0 1 1 0] at h3
    have hd00 : 0 ≤ Sigma 0 0 0 * Sigma 1 1 1 :=
      mul_nonneg ((hG.1 0).diag_nonneg) ((hG.1 1).diag_nonneg)
    have hd11 : 0 ≤ Sigma 0 1 1 * Sigma 1 0 0 :=
      mul_nonneg ((hG.1 0).diag_nonneg) ((hG.1 1).diag_nonneg)
    linarith

end GaussianTensors

end Papers.arxiv_1908_01131
