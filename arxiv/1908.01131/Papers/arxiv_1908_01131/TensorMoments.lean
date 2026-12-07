module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changqing Xu, Kaijie Xu, "Random Tensors and their Normal Distributions", arXiv:1908.01131 (v3),
https://arxiv.org/abs/1908.01131. Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.LinearAlgebra.TensorProduct.RealTensor
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.List.FinRange
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

/-!
# Multiway Tensor Cones, High-Order Differentiation Tensors, and Vector Moments

Formalizes the foundational tensor algebra, high-order multivariate differentiation tensors, and
characteristic-function moment identities for random vectors from Section 1 of Changqing Xu and
Kaijie Xu, *Random Tensors and their Normal Distributions* (`arXiv:1908.01131v3`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1908_01131.HypercubeTensor`, `Papers.arxiv_1908_01131.IsSymmetricTensor`,
  `Papers.arxiv_1908_01131.vecTensorPow`, `Papers.arxiv_1908_01131.assocPoly`:
  $m$-th order $n$-dimensional real tensors $\mathcal{T}_{m;n}$, symmetric tensors
  $\mathcal{ST}_{m;n}$, rank-$1$ tensor powers $\mathbf{x}^k$, and associated $m$-homogeneous
  polynomials $f_{\mathcal{A}}(\mathbf{x}) = \mathcal{A}\mathbf{x}^m$.
* `Papers.arxiv_1908_01131.IsPosSemidefTensor`, `Papers.arxiv_1908_01131.IsPosDefTensor`,
  `Papers.arxiv_1908_01131.IsCopositiveTensor`, `Papers.arxiv_1908_01131.identityTensor`:
  positive semidefinite, positive definite, and copositive symmetric tensor cones, cone inclusions,
  and non-degenerate even-order rank-$1$ and diagonal identity witnesses.
* `Papers.arxiv_1908_01131.tensorSlice`, `Papers.arxiv_1908_01131.sliceIdxEquivModeRest`:
  mode-$k$ tensor slices $\mathcal{A}^{(k)}[j]$, linearity, Frobenius norm decomposition across
  slices, and entrywise correspondence with mode-$k$ matricization `RealTensor.modeUnfold`.
* `Papers.arxiv_1908_01131.jacobiMatrix`, `Papers.arxiv_1908_01131.kDiffScalarTensor`,
  `Papers.arxiv_1908_01131.kDiffMapTensor`:
  Jacobian matrices and high-order differentiation tensors $\mathcal{H}^k(\mathbf{y}, \mathbf{x})$,
  with permutation symmetry and recursive coordinate partial-derivative compatibility for $C^k$
  maps.
* `Papers.arxiv_1908_01131.vecCharFun`, `Papers.arxiv_1908_01131.vecMoment`,
  `Papers.arxiv_1908_01131.vecCentralMoment`,
  `Papers.arxiv_1908_01131.kDiffScalarTensor_vecCharFun`,
  `Papers.arxiv_1908_01131.vecMoment_eq_charFun_kDiff_zero`:
  random-vector characteristic functions, $k$-th raw and central moment tensors, consistency with
  mean and covariance for $k \le 2$, the $k$-th derivative formula for
  $\phi_{\mathbf{x}}(\mathbf{t})$, the moment identity via characteristic-function differentiation
  at $0$, and a concrete two-dimensional standard Gaussian verification.

## Source correspondence

* `main.tex`, Section 1 (lines 234–338):
  - Multiway, hypercubic, and symmetric tensors $\mathcal{T}(\mathrm{I})$, $\mathcal{T}_{m;n}$,
    $\mathcal{ST}_{m;n}$ (lines 269–275) -> `HypercubeTensor`, `IsSymmetricTensor`, `vecTensorPow`
  - Associated homogeneous polynomial Eq. (1.1) (lines 275–280) -> `assocPoly`, `assocPoly_eq_sum`,
    `assocPoly_vecTensorPow`, `assocPoly_smul_vec`
  - Positive semidefinite, positive definite, and copositive tensors (lines 281–283) ->
    `IsPosSemidefTensor`, `IsPosDefTensor`, `IsCopositiveTensor`,
    `IsPosDefTensor.isPosSemidefTensor`, `IsPosSemidefTensor.isCopositiveTensor`,
    `isPosSemidefTensor_vecTensorPow_even`, `isPosDefTensor_identityTensor_even`
  - Mode-$k$ slices $A^{(k)}[j]$ and mode flattenings $A[k]$ (lines 284–288) -> `tensorSlice`,
    `sum_norm_sq_tensorSlice`, `sliceIdxEquivModeRest`, `modeUnfold_eq_tensorSlice`,
    `tensorSlice_eq_modeUnfold`
  - Characteristic function $\phi_{\mathbf{x}}(\mathbf{t})$ (lines 291–292) -> `vecCharFun`,
    `vecCharFun_eq_expect`
  - Jacobi matrix $H(\mathbf{y}, \mathbf{x})$ and $k$-order differentiation tensor
    $\mathcal{H}^k(\mathbf{y}, \mathbf{x})$, Eqs. (1.3)–(1.4) (lines 299–312) -> `jacobiMatrix`,
    `kDiffScalarTensor`, `kDiffMapTensor`, `kDiffScalarTensor_comp_perm`,
    `kDiffScalarTensor_succ_cons`
  - Raw $k$-moment $m_k[\mathbf{x}] = \mathbb{E}[\mathbf{x}^k]$, Eqs. (1.2) and (1.5)
    (lines 293–298, 313–318) -> `vecMoment`, `vecMoment_eq_integral_vecTensorPow`,
    `isSymmetricTensor_vecMoment`, `vecMoment_one_apply`, `vecMoment_two_apply`
  - Lemma 1.1, Eqs. (1.6)–(1.7) (lines 320–334) -> `kDiffScalarTensor_vecCharFun`,
    `vecMoment_eq_charFun_kDiff_zero`, `stdGaussian_vecMoment_two_eq_charFun_kDiff_zero`
  - Central $k$-moment $\bar{m}_k[\mathbf{x}] = \mathbb{E}[(\mathbf{x} - \mathbb{E}[\mathbf{x}])^k]$
    and consistency for $k \le 2$ (lines 336–338) -> `vecCentralMoment`, `vecCentralMoment_one`,
    `vecCentralMoment_two_apply`

## Formalization Notes

None in Section 1 (standard finite-$k$-th-moment integrability `MemLp X k P` is stated explicitly
for Bochner expectations and characteristic-function differentiability).
-/

@[expose] public section

open PaperLib
open scoped InnerProductSpace Matrix ProbabilityTheory

namespace Papers.arxiv_1908_01131

/-! ### Multiway, hypercubic, symmetric, PSD, positive-definite, and copositive tensors -/

/-- An $m$-th order $n$-dimensional real hypercubic tensor ($\mathcal{T}_{m;n}$), modeled as
`RealTensor m (fun _ ↦ n)`. -/
abbrev HypercubeTensor (m n : ℕ) := RealTensor m (fun _ : Fin m ↦ n)

section SymmetricAndCones

variable {m n : ℕ}

/-- A hypercubic tensor $\mathcal{A} \in \mathcal{T}_{m;n}$ is symmetric ($\mathcal{ST}_{m;n}$) if
its entries are invariant under every permutation of the $m$ mode indices. -/
def IsSymmetricTensor (𝒜 : HypercubeTensor m n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin m)) (I : Fin m → Fin n), 𝒜 (I ∘ σ) = 𝒜 I

/-- Definitional expansion of `IsSymmetricTensor`. -/
theorem isSymmetricTensor_def (𝒜 : HypercubeTensor m n) :
    IsSymmetricTensor 𝒜 = ∀ (σ : Equiv.Perm (Fin m)) (I : Fin m → Fin n), 𝒜 (I ∘ σ) = 𝒜 I := rfl

/-- Pointwise permutation-invariance characterization of `IsSymmetricTensor`. -/
@[simp, grind =]
theorem isSymmetricTensor_iff {𝒜 : HypercubeTensor m n} :
    IsSymmetricTensor 𝒜 ↔ ∀ (σ : Equiv.Perm (Fin m)) (I : Fin m → Fin n), 𝒜 (I ∘ σ) = 𝒜 I :=
  Iff.rfl

/-- The zero hypercubic tensor is symmetric. -/
theorem isSymmetricTensor_zero : IsSymmetricTensor (0 : HypercubeTensor m n) :=
  fun _ _ ↦ rfl

/-- Symmetric hypercubic tensors are closed under addition. -/
theorem IsSymmetricTensor.add {𝒜 ℬ : HypercubeTensor m n}
    (h𝒜 : IsSymmetricTensor 𝒜) (hℬ : IsSymmetricTensor ℬ) :
    IsSymmetricTensor (𝒜 + ℬ) := by
  intro σ I
  simp [PiLp.add_apply, h𝒜 σ I, hℬ σ I]

/-- Symmetric hypercubic tensors are closed under negation. -/
theorem IsSymmetricTensor.neg {𝒜 : HypercubeTensor m n} (h𝒜 : IsSymmetricTensor 𝒜) :
    IsSymmetricTensor (-𝒜) := by
  intro σ I
  simp [PiLp.neg_apply, h𝒜 σ I]

/-- Symmetric hypercubic tensors are closed under subtraction. -/
theorem IsSymmetricTensor.sub {𝒜 ℬ : HypercubeTensor m n}
    (h𝒜 : IsSymmetricTensor 𝒜) (hℬ : IsSymmetricTensor ℬ) :
    IsSymmetricTensor (𝒜 - ℬ) := by
  intro σ I
  simp [PiLp.sub_apply, h𝒜 σ I, hℬ σ I]

/-- Symmetric hypercubic tensors are closed under real scalar multiplication. -/
theorem IsSymmetricTensor.smul (c : ℝ) {𝒜 : HypercubeTensor m n} (h𝒜 : IsSymmetricTensor 𝒜) :
    IsSymmetricTensor (c • 𝒜) := by
  intro σ I
  simp [PiLp.smul_apply, h𝒜 σ I]

/-- Finite sums of symmetric hypercubic tensors are symmetric. -/
theorem isSymmetricTensor_sum {ι : Type*} (s : Finset ι) (f : ι → HypercubeTensor m n)
    (hf : ∀ a ∈ s, IsSymmetricTensor (f a)) :
    IsSymmetricTensor (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- The $k$-th rank-$1$ symmetric tensor power $\mathbf{x}^k = \mathbf{x} \otimes \cdots \otimes
\mathbf{x} \in \mathcal{T}_{k;n}$ of a vector $\mathbf{x} \in \mathbb{R}^n$. -/
def vecTensorPow (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : HypercubeTensor k n :=
  RealTensor.outerProd (fun _ : Fin k ↦ x)

/-- Definitional formula for `vecTensorPow` in terms of `RealTensor.outerProd`. -/
theorem vecTensorPow_def (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    vecTensorPow k x = RealTensor.outerProd (fun _ : Fin k ↦ x) := rfl

/-- Coordinate formula $(\mathbf{x}^k)_{i_1 \dots i_k} = \prod_{r=1}^k x_{i_r}$. -/
@[simp, grind =]
theorem vecTensorPow_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (I : Fin k → Fin n) :
    vecTensorPow k x I = ∏ r : Fin k, x (I r) := rfl

/-- The Euclidean (Frobenius) norm of $\mathbf{x}^k$ equals $\|\mathbf{x}\|^k$. -/
theorem norm_vecTensorPow (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖vecTensorPow k x‖ = ‖x‖ ^ k := by
  simp [vecTensorPow_def, RealTensor.norm_outerProd]

/-- Continuity of the tensor-power map $\mathbf{x} \mapsto \mathbf{x}^k$. -/
@[fun_prop]
theorem continuous_vecTensorPow (k : ℕ) :
    Continuous (vecTensorPow k : EuclideanSpace ℝ (Fin n) → HypercubeTensor k n) :=
  RealTensor.continuous_outerProd.comp (continuous_pi fun _ ↦ continuous_id)

/-- Scaling homogeneity $(c\mathbf{x})^k = c^k \mathbf{x}^k$ of the rank-$1$ tensor power. -/
theorem vecTensorPow_smul (k : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    vecTensorPow k (c • x) = (c ^ k) • vecTensorPow k x := by
  ext I
  simp [vecTensorPow_apply, PiLp.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- For positive order $k > 0$, the $k$-th tensor power of the zero vector is zero. -/
theorem vecTensorPow_zero_of_pos {k : ℕ} (hk : 0 < k) :
    vecTensorPow k (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simpa [zero_pow hk.ne'] using vecTensorPow_smul k 0 (0 : EuclideanSpace ℝ (Fin n))

/-- Every rank-$1$ tensor power $\mathbf{x}^k$ is a symmetric tensor. -/
theorem isSymmetricTensor_vecTensorPow (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    IsSymmetricTensor (vecTensorPow k x) := by
  intro σ I
  simpa [vecTensorPow_apply, Function.comp_apply] using
    Equiv.prod_comp σ (fun r : Fin k ↦ x (I r))

/-- The $m$-homogeneous polynomial $f_{\mathcal{A}}(\mathbf{x}) = \mathcal{A}\mathbf{x}^m$
associated with $\mathcal{A} \in \mathcal{T}_{m;n}$. -/
noncomputable def assocPoly (𝒜 : HypercubeTensor m n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  RealTensor.eval 𝒜 (fun _ : Fin m ↦ x)

/-- Definitional formula for `assocPoly` via `RealTensor.eval`. -/
theorem assocPoly_def (𝒜 : HypercubeTensor m n) (x : EuclideanSpace ℝ (Fin n)) :
    assocPoly 𝒜 x = RealTensor.eval 𝒜 (fun _ : Fin m ↦ x) := rfl

/-- Inner-product representation $f_{\mathcal{A}}(\mathbf{x}) = \langle \mathcal{A}, \mathbf{x}^m
\rangle$ of the associated homogeneous polynomial. -/
theorem assocPoly_eq_inner_vecTensorPow (𝒜 : HypercubeTensor m n)
    (x : EuclideanSpace ℝ (Fin n)) :
    assocPoly 𝒜 x = ⟪𝒜, vecTensorPow m x⟫_ℝ := rfl

/-- Coordinate sum expansion
$f_{\mathcal{A}}(\mathbf{x}) = \sum_{i_1,\dots,i_m} A_{i_1\dots i_m} x_{i_1}\cdots x_{i_m}$. -/
theorem assocPoly_eq_sum (𝒜 : HypercubeTensor m n) (x : EuclideanSpace ℝ (Fin n)) :
    assocPoly 𝒜 x = ∑ I : Fin m → Fin n, 𝒜 I * ∏ r : Fin m, x (I r) :=
  RealTensor.eval_eq_sum 𝒜 (fun _ : Fin m ↦ x)

/-- Evaluating the zero tensor's associated polynomial yields $0$. -/
@[simp]
theorem assocPoly_zero_left (x : EuclideanSpace ℝ (Fin n)) :
    assocPoly (0 : HypercubeTensor m n) x = 0 :=
  RealTensor.eval_zero_left (fun _ : Fin m ↦ x)

/-- Additivity of $f_{\mathcal{A}}(\mathbf{x})$ in the tensor $\mathcal{A}$. -/
theorem assocPoly_add_left (𝒜 ℬ : HypercubeTensor m n) (x : EuclideanSpace ℝ (Fin n)) :
    assocPoly (𝒜 + ℬ) x = assocPoly 𝒜 x + assocPoly ℬ x :=
  RealTensor.eval_add_left 𝒜 ℬ (fun _ : Fin m ↦ x)

/-- Real scalar homogeneity of $f_{\mathcal{A}}(\mathbf{x})$ in the tensor $\mathcal{A}$. -/
theorem assocPoly_smul_left (c : ℝ) (𝒜 : HypercubeTensor m n) (x : EuclideanSpace ℝ (Fin n)) :
    assocPoly (c • 𝒜) x = c * assocPoly 𝒜 x :=
  RealTensor.eval_smul_left c 𝒜 (fun _ : Fin m ↦ x)

/-- Finite-sum linearity of `assocPoly` in the tensor argument. -/
theorem assocPoly_sum_left {ι : Type*} (s : Finset ι) (f : ι → HypercubeTensor m n)
    (x : EuclideanSpace ℝ (Fin n)) :
    assocPoly (∑ a ∈ s, f a) x = ∑ a ∈ s, assocPoly (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, assocPoly_add_left, ih, Finset.sum_insert ha]

/-- Evaluating the associated polynomial of a rank-$1$ tensor power $\mathbf{v}^m$ at $\mathbf{x}$
yields $\langle \mathbf{v}, \mathbf{x} \rangle^m$. -/
@[simp, grind =]
theorem assocPoly_vecTensorPow (v x : EuclideanSpace ℝ (Fin n)) :
    assocPoly (vecTensorPow m v) x = ⟪v, x⟫_ℝ ^ m := by
  simp [assocPoly_def, vecTensorPow_def, RealTensor.eval_outerProd]

/-- Degree-$m$ homogeneity $f_{\mathcal{A}}(c\mathbf{x}) = c^m f_{\mathcal{A}}(\mathbf{x})$. -/
theorem assocPoly_smul_vec (𝒜 : HypercubeTensor m n) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    assocPoly 𝒜 (c • x) = c ^ m * assocPoly 𝒜 x := by
  rw [assocPoly_eq_inner_vecTensorPow, vecTensorPow_smul, real_inner_smul_right,
    ← assocPoly_eq_inner_vecTensorPow]

/-- For $m > 0$, the homogeneous polynomial $f_{\mathcal{A}}$ vanishes at the origin. -/
theorem assocPoly_zero_right (hm : 0 < m) (𝒜 : HypercubeTensor m n) :
    assocPoly 𝒜 0 = 0 := by
  simpa [zero_pow hm.ne'] using assocPoly_smul_vec 𝒜 0 (0 : EuclideanSpace ℝ (Fin n))

/-- A symmetric tensor $\mathcal{A} \in \mathcal{ST}_{m;n}$ is positive semidefinite (PSD) if
$f_{\mathcal{A}}(\mathbf{x}) \ge 0$ for every $\mathbf{x} \in \mathbb{R}^n$. -/
def IsPosSemidefTensor (𝒜 : HypercubeTensor m n) : Prop :=
  IsSymmetricTensor 𝒜 ∧ ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ assocPoly 𝒜 x

/-- Definitional formula for `IsPosSemidefTensor`. -/
theorem isPosSemidefTensor_def (𝒜 : HypercubeTensor m n) :
    IsPosSemidefTensor 𝒜 =
      (IsSymmetricTensor 𝒜 ∧ ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ assocPoly 𝒜 x) := rfl

/-- Characterization of positive semidefinite symmetric tensors. -/
@[simp, grind =]
theorem isPosSemidefTensor_iff {𝒜 : HypercubeTensor m n} :
    IsPosSemidefTensor 𝒜 ↔
      IsSymmetricTensor 𝒜 ∧ ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ assocPoly 𝒜 x :=
  Iff.rfl

/-- For positive order $m > 0$, nonnegativity of $f_{\mathcal{A}}(\mathbf{x})$ on all vectors is
equivalent to nonnegativity on all nonzero vectors. -/
theorem isPosSemidefTensor_iff_ne_zero (hm : 0 < m) {𝒜 : HypercubeTensor m n} :
    IsPosSemidefTensor 𝒜 ↔
      IsSymmetricTensor 𝒜 ∧ ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 ≤ assocPoly 𝒜 x := by
  refine ⟨fun ⟨hs, hp⟩ ↦ ⟨hs, fun x _ ↦ hp x⟩, fun ⟨hs, hp⟩ ↦ ⟨hs, fun x ↦ ?_⟩⟩
  by_cases hx : x = 0
  · subst hx; simp [assocPoly_zero_right hm]
  · exact hp x hx

/-- A symmetric tensor $\mathcal{A} \in \mathcal{ST}_{m;n}$ is positive definite if
$f_{\mathcal{A}}(\mathbf{x}) > 0$ for every nonzero $\mathbf{x} \in \mathbb{R}^n$. -/
def IsPosDefTensor (𝒜 : HypercubeTensor m n) : Prop :=
  IsSymmetricTensor 𝒜 ∧ ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < assocPoly 𝒜 x

/-- Definitional formula for `IsPosDefTensor`. -/
theorem isPosDefTensor_def (𝒜 : HypercubeTensor m n) :
    IsPosDefTensor 𝒜 =
      (IsSymmetricTensor 𝒜 ∧ ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < assocPoly 𝒜 x) := rfl

/-- Characterization of positive definite symmetric tensors. -/
@[simp, grind =]
theorem isPosDefTensor_iff {𝒜 : HypercubeTensor m n} :
    IsPosDefTensor 𝒜 ↔
      IsSymmetricTensor 𝒜 ∧ ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < assocPoly 𝒜 x :=
  Iff.rfl

/-- A symmetric tensor $\mathcal{A} \in \mathcal{ST}_{m;n}$ is copositive if
$f_{\mathcal{A}}(\mathbf{x}) \ge 0$ for every entrywise nonnegative vector $\mathbf{x} \in
\mathbb{R}_+^n$. -/
def IsCopositiveTensor (𝒜 : HypercubeTensor m n) : Prop :=
  IsSymmetricTensor 𝒜 ∧ ∀ x : EuclideanSpace ℝ (Fin n), (∀ i : Fin n, 0 ≤ x i) → 0 ≤ assocPoly 𝒜 x

/-- Definitional formula for `IsCopositiveTensor`. -/
theorem isCopositiveTensor_def (𝒜 : HypercubeTensor m n) :
    IsCopositiveTensor 𝒜 =
      (IsSymmetricTensor 𝒜 ∧
        ∀ x : EuclideanSpace ℝ (Fin n), (∀ i : Fin n, 0 ≤ x i) → 0 ≤ assocPoly 𝒜 x) := rfl

/-- Characterization of copositive symmetric tensors. -/
@[simp, grind =]
theorem isCopositiveTensor_iff {𝒜 : HypercubeTensor m n} :
    IsCopositiveTensor 𝒜 ↔
      IsSymmetricTensor 𝒜 ∧
        ∀ x : EuclideanSpace ℝ (Fin n), (∀ i : Fin n, 0 ≤ x i) → 0 ≤ assocPoly 𝒜 x :=
  Iff.rfl

/-- For positive order $m > 0$, every positive definite tensor is positive semidefinite. -/
theorem IsPosDefTensor.isPosSemidefTensor (hm : 0 < m) {𝒜 : HypercubeTensor m n}
    (h : IsPosDefTensor 𝒜) : IsPosSemidefTensor 𝒜 :=
  (isPosSemidefTensor_iff_ne_zero hm).mpr ⟨h.1, fun x hx ↦ (h.2 x hx).le⟩

/-- Every positive semidefinite tensor is copositive. -/
theorem IsPosSemidefTensor.isCopositiveTensor {𝒜 : HypercubeTensor m n}
    (h : IsPosSemidefTensor 𝒜) : IsCopositiveTensor 𝒜 :=
  ⟨h.1, fun x _ ↦ h.2 x⟩

/-- Any even-order rank-$1$ tensor power $\mathbf{v}^{2r}$ is positive semidefinite. -/
theorem isPosSemidefTensor_vecTensorPow_even (r : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    IsPosSemidefTensor (vecTensorPow (2 * r) v) := by
  refine ⟨isSymmetricTensor_vecTensorPow (2 * r) v, fun x ↦ ?_⟩
  rw [assocPoly_vecTensorPow, pow_mul]
  exact pow_nonneg (sq_nonneg _) r

/-- The order-$m$ diagonal identity hypercubic tensor $\sum_{i=1}^n \mathbf{e}_i^{\otimes m}$. -/
noncomputable def identityTensor (m n : ℕ) : HypercubeTensor m n :=
  ∑ i : Fin n, vecTensorPow m (EuclideanSpace.single i 1)

/-- Evaluating the associated polynomial of `identityTensor m n` gives the power sum
$\sum_{i=1}^n x_i^m$. -/
theorem assocPoly_identityTensor (m n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    assocPoly (identityTensor m n) x = ∑ i : Fin n, x i ^ m := by
  rw [identityTensor, assocPoly_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [assocPoly_vecTensorPow, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Every even-order diagonal identity tensor $\sum_{i=1}^n \mathbf{e}_i^{2r}$ is strictly positive
definite. -/
theorem isPosDefTensor_identityTensor_even (r n : ℕ) :
    IsPosDefTensor (identityTensor (2 * r) n) := by
  refine ⟨isSymmetricTensor_sum Finset.univ _ fun i _ ↦
    isSymmetricTensor_vecTensorPow (2 * r) _, fun x hx ↦ ?_⟩
  have hex : ∃ i : Fin n, x i ≠ 0 := by
    by_contra! h0
    exact hx (PiLp.ext h0)
  rcases hex with ⟨i₀, hi₀⟩
  rw [assocPoly_identityTensor]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · rw [pow_mul]; exact pow_nonneg (sq_nonneg _) r
  · rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hi₀) r

/-- For positive even order $2r$ ($r > 0$), the diagonal identity tensor is positive
semidefinite. -/
theorem isPosSemidefTensor_identityTensor_even {r : ℕ} (hr : 0 < r) (n : ℕ) :
    IsPosSemidefTensor (identityTensor (2 * r) n) :=
  (isPosDefTensor_identityTensor_even r n).isPosSemidefTensor (by omega)

/-- Concrete $4$-th order $2$-dimensional positive-definite benchmark witness. -/
theorem assocPoly_identityTensor_four_two_single :
    IsPosDefTensor (identityTensor 4 2) ∧
      assocPoly (identityTensor 4 2) (EuclideanSpace.single 0 1) = 1 := by
  refine ⟨isPosDefTensor_identityTensor_even 2 2, ?_⟩
  rw [assocPoly_identityTensor, Fin.sum_univ_two]
  simp

end SymmetricAndCones

/-! ### Mode-$k$ tensor slices and flattenings -/

section TensorSlices

/-- The $j$-th slice $\mathcal{A}^{(k)}[j]$ of an $(m+1)$-order tensor $\mathcal{A}$ along mode
$k$, obtained by fixing the $k$-th subscript to $j$. -/
def tensorSlice {m : ℕ} {d : Fin (m + 1) → ℕ} (𝒜 : RealTensor (m + 1) d)
    (k : Fin (m + 1)) (j : Fin (d k)) : RealTensor m (Fin.removeNth k d) :=
  WithLp.toLp 2 (fun I : (r : Fin m) → Fin (Fin.removeNth k d r) ↦ 𝒜 (k.insertNth j I))

/-- Definitional formula for `tensorSlice`. -/
theorem tensorSlice_def {m : ℕ} {d : Fin (m + 1) → ℕ} (𝒜 : RealTensor (m + 1) d)
    (k : Fin (m + 1)) (j : Fin (d k)) :
    tensorSlice 𝒜 k j =
      WithLp.toLp 2 (fun I : (r : Fin m) → Fin (Fin.removeNth k d r) ↦ 𝒜 (k.insertNth j I)) := rfl

/-- Evaluates coordinate `I` of the mode-$k$ slice `tensorSlice 𝒜 k j`. -/
@[simp, grind =]
theorem tensorSlice_apply {m : ℕ} {d : Fin (m + 1) → ℕ} (𝒜 : RealTensor (m + 1) d)
    (k : Fin (m + 1)) (j : Fin (d k)) (I : (r : Fin m) → Fin (Fin.removeNth k d r)) :
    tensorSlice 𝒜 k j I = 𝒜 (k.insertNth j I) := rfl

/-- Slicing the zero tensor yields the zero slice. -/
@[simp]
theorem tensorSlice_zero {m : ℕ} {d : Fin (m + 1) → ℕ} (k : Fin (m + 1)) (j : Fin (d k)) :
    tensorSlice (0 : RealTensor (m + 1) d) k j = 0 := by
  ext I; simp

/-- Slicing along mode $k$ is additive in the tensor. -/
theorem tensorSlice_add {m : ℕ} {d : Fin (m + 1) → ℕ} (𝒜 ℬ : RealTensor (m + 1) d)
    (k : Fin (m + 1)) (j : Fin (d k)) :
    tensorSlice (𝒜 + ℬ) k j = tensorSlice 𝒜 k j + tensorSlice ℬ k j := by
  ext I; simp [PiLp.add_apply]

/-- Slicing along mode $k$ commutes with scalar multiplication. -/
theorem tensorSlice_smul {m : ℕ} {d : Fin (m + 1) → ℕ} (c : ℝ) (𝒜 : RealTensor (m + 1) d)
    (k : Fin (m + 1)) (j : Fin (d k)) :
    tensorSlice (c • 𝒜) k j = c • tensorSlice 𝒜 k j := by
  ext I; simp [PiLp.smul_apply]

/-- Slicing a rank-$1$ outer product along mode $k$ at index $j$ scales the complementary outer
product by $x_k(j)$. -/
theorem tensorSlice_outerProd {m : ℕ} {d : Fin (m + 1) → ℕ}
    (x : (r : Fin (m + 1)) → EuclideanSpace ℝ (Fin (d r))) (k : Fin (m + 1)) (j : Fin (d k)) :
    tensorSlice (RealTensor.outerProd x) k j = (x k j) • RealTensor.outerProd (k.removeNth x) := by
  ext I
  let I' : (r : Fin m) → Fin (d (k.succAbove r)) := I
  change (∏ r : Fin (m + 1), x r (k.insertNth (α := fun s ↦ Fin (d s)) j I' r)) =
    x k j * ∏ r : Fin m, x (k.succAbove r) (I' r)
  rw [Fin.prod_univ_succAbove _ k]
  simp

/-- Squared Frobenius norm identity across mode-$k$ slices:
$\sum_{j} \|\mathcal{A}^{(k)}[j]\|^2 = \|\mathcal{A}\|^2$. -/
theorem sum_norm_sq_tensorSlice {m : ℕ} {d : Fin (m + 1) → ℕ} (𝒜 : RealTensor (m + 1) d)
    (k : Fin (m + 1)) :
    ∑ j : Fin (d k), ‖tensorSlice 𝒜 k j‖ ^ 2 = ‖𝒜‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, tensorSlice_apply, Real.norm_eq_abs, sq_abs]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.insertNthEquiv (fun r ↦ Fin (d r)) k)
    (fun p : Fin (d k) × ((r : Fin m) → Fin (Fin.removeNth k d r)) ↦
      (𝒜 (k.insertNth p.1 p.2)) ^ 2)
    (fun I : (r : Fin (m + 1)) → Fin (d r) ↦ (𝒜 I) ^ 2)
    fun _ ↦ rfl

/-- Two $(m+1)$-order tensors are equal if and only if all of their mode-$k$ slices coincide. -/
theorem tensorSlice_ext_iff {m : ℕ} {d : Fin (m + 1) → ℕ} {𝒜 ℬ : RealTensor (m + 1) d}
    (k : Fin (m + 1)) :
    (∀ j : Fin (d k), tensorSlice 𝒜 k j = tensorSlice ℬ k j) ↔ 𝒜 = ℬ := by
  refine ⟨fun h ↦ ?_, fun h _ ↦ h ▸ rfl⟩
  ext I
  let I' : (r : Fin m) → Fin (Fin.removeNth k d r) := fun r ↦ I (k.succAbove r)
  have hj : 𝒜 (k.insertNth (α := fun r ↦ Fin (d r)) (I k) (k.removeNth I)) =
      ℬ (k.insertNth (α := fun r ↦ Fin (d r)) (I k) (k.removeNth I)) :=
    congrArg (fun T ↦ T I') (h (I k))
  rwa [Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩] at hj

/-- Computable equivalence between `Fin m` and `{r : Fin (m + 1) // r ≠ k}` via `Fin.succAbove`. -/
def succAboveNeEquiv {m : ℕ} (k : Fin (m + 1)) : Fin m ≃ {r : Fin (m + 1) // r ≠ k} where
  toFun r := ⟨k.succAbove r, k.succAbove_ne r⟩
  invFun r :=
    if h : r.1.1 < k.1 then ⟨r.1.1, by omega⟩
    else ⟨r.1.1 - 1, by have := r.2; have := Fin.ext_iff.not.mp this; omega⟩
  left_inv r := by
    by_cases h : r.1 < k.1
    · have hc : r.castSucc < k := Fin.lt_def.mpr h
      simp [Fin.succAbove_of_castSucc_lt k r hc, h]
    · have hc : k ≤ r.castSucc := Fin.le_def.mpr (Nat.not_lt.mp h)
      have hnot : ¬ (r.1 + 1 < k.1) := by omega
      ext; simp [Fin.succAbove_of_le_castSucc k r hc, hnot]
  right_inv r := by
    rcases r with ⟨r, hr⟩
    apply Subtype.ext; apply Fin.ext
    have hr' : r.1 ≠ k.1 := Fin.ext_iff.not.mp hr
    by_cases h : r.1 < k.1
    · have hc : (⟨r.1, by omega⟩ : Fin m).castSucc < k := Fin.lt_def.mpr h
      simp [h, Fin.succAbove_of_castSucc_lt k ⟨r.1, by omega⟩ hc]
    · have hc : k ≤ (⟨r.1 - 1, by omega⟩ : Fin m).castSucc := Fin.le_def.mpr (by dsimp; omega)
      simp [h, Fin.succAbove_of_le_castSucc k ⟨r.1 - 1, by omega⟩ hc]
      omega

/-- Canonical index equivalence between slice multi-indices
`(r : Fin m) → Fin (Fin.removeNth k d r)` and `RealTensor.ModeRestIdx d k` for mode-$k$
matricization. -/
def sliceIdxEquivModeRest {m : ℕ} (d : Fin (m + 1) → ℕ) (k : Fin (m + 1)) :
    ((r : Fin m) → Fin (Fin.removeNth k d r)) ≃ RealTensor.ModeRestIdx d k where
  toFun I r :=
    Fin.cast
      (by
        exact (Fin.removeNth_apply k d ((succAboveNeEquiv k).symm r)).trans
          (congrArg d (congrArg Subtype.val ((succAboveNeEquiv k).apply_symm_apply r))))
      (I ((succAboveNeEquiv k).symm r))
  invFun J r := J ⟨k.succAbove r, k.succAbove_ne r⟩
  left_inv I := by
    funext r; apply Fin.ext
    exact (Fin.val_cast _ _).trans
      (congrArg (fun s ↦ (I s : ℕ)) ((succAboveNeEquiv k).symm_apply_apply r))
  right_inv J := by
    funext r; apply Fin.ext
    exact (Fin.val_cast _ _).trans
      (congrArg (fun s : {r : Fin (m + 1) // r ≠ k} ↦ (J s : ℕ))
        ((succAboveNeEquiv k).apply_symm_apply r))

/-- Inverse action of `sliceIdxEquivModeRest` restricts a complementary multi-index along
`k.succAbove`. -/
@[simp, grind =]
theorem sliceIdxEquivModeRest_symm_apply {m : ℕ} (d : Fin (m + 1) → ℕ) (k : Fin (m + 1))
    (J : RealTensor.ModeRestIdx d k) (r : Fin m) :
    (sliceIdxEquivModeRest d k).symm J r = J ⟨k.succAbove r, k.succAbove_ne r⟩ := rfl

/-- Row $j$ of the mode-$k$ matricization `RealTensor.modeUnfold 𝒜 k` equals the $j$-th mode-$k$
slice `tensorSlice 𝒜 k j` reindexed by `sliceIdxEquivModeRest`. -/
theorem modeUnfold_eq_tensorSlice {m : ℕ} {d : Fin (m + 1) → ℕ} (𝒜 : RealTensor (m + 1) d)
    (k : Fin (m + 1)) (j : Fin (d k)) (J : RealTensor.ModeRestIdx d k) :
    RealTensor.modeUnfold 𝒜 k j J = tensorSlice 𝒜 k j ((sliceIdxEquivModeRest d k).symm J) := by
  let I' : (r : Fin m) → Fin (d (k.succAbove r)) := fun r ↦ J ⟨k.succAbove r, k.succAbove_ne r⟩
  change 𝒜 ((RealTensor.modeEquivSplit d k).symm (j, J)) =
    𝒜 (k.insertNth (α := fun s ↦ Fin (d s)) j I')
  refine congrArg (fun I ↦ 𝒜 I) ((RealTensor.modeEquivSplit d k).symm_apply_eq.mpr ?_)
  apply Prod.ext
  · change j = k.insertNth (α := fun s ↦ Fin (d s)) j I' k
    exact (Fin.insertNth_apply_same (α := fun s ↦ Fin (d s)) k j I').symm
  · funext r
    change J r = k.insertNth (α := fun s ↦ Fin (d s)) j I' r.1
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq r.2
    have hri : r = ⟨k.succAbove i, k.succAbove_ne i⟩ := Subtype.ext hi.symm
    subst hri
    exact (Fin.insertNth_apply_succAbove (α := fun s ↦ Fin (d s)) k j I' i).symm

/-- Conversely, every entry of `tensorSlice 𝒜 k j` is read directly from row $j$ of
`RealTensor.modeUnfold 𝒜 k`. -/
theorem tensorSlice_eq_modeUnfold {m : ℕ} {d : Fin (m + 1) → ℕ} (𝒜 : RealTensor (m + 1) d)
    (k : Fin (m + 1)) (j : Fin (d k)) (I : (r : Fin m) → Fin (Fin.removeNth k d r)) :
    tensorSlice 𝒜 k j I = RealTensor.modeUnfold 𝒜 k j (sliceIdxEquivModeRest d k I) := by
  rw [modeUnfold_eq_tensorSlice, Equiv.symm_apply_apply]

end TensorSlices

/-! ### High-order differentiation tensors $\mathcal{H}^k(\mathbf{y}, \mathbf{x})$ -/

section HighOrderDifferentiation

variable {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- The Jacobian matrix $H(\mathbf{y}, \mathbf{x}) = (\partial y_i / \partial x_j)$ of a map
$f : \mathbb{R}^n \to \mathbb{K}^m$ at $\mathbf{x} \in \mathbb{R}^n$. -/
noncomputable def jacobiMatrix (f : EuclideanSpace ℝ (Fin n) → Fin m → 𝕜)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ fderiv ℝ (fun z ↦ f z i) x (EuclideanSpace.single j 1)

/-- Definitional formula for `jacobiMatrix`. -/
theorem jacobiMatrix_def (f : EuclideanSpace ℝ (Fin n) → Fin m → 𝕜)
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobiMatrix f x =
      Matrix.of fun i j ↦ fderiv ℝ (fun z ↦ f z i) x (EuclideanSpace.single j 1) := rfl

/-- Evaluates entry $(i, j)$ of `jacobiMatrix f x` as the $j$-th partial derivative of $f_i$. -/
@[simp, grind =]
theorem jacobiMatrix_apply (f : EuclideanSpace ℝ (Fin n) → Fin m → 𝕜)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    jacobiMatrix f x i j = fderiv ℝ (fun z ↦ f z i) x (EuclideanSpace.single j 1) := rfl

/-- The $k$-th order scalar differentiation array
$(\partial^k g / \partial x_{j_1} \cdots \partial x_{j_k})(\mathbf{x})$ of a scalar function
$g : \mathbb{R}^n \to \mathbb{K}$, defined via the $k$-th Fréchet derivative evaluated on standard
basis vectors. -/
noncomputable def kDiffScalarTensor (k : ℕ) (g : EuclideanSpace ℝ (Fin n) → 𝕜)
    (x : EuclideanSpace ℝ (Fin n)) : (Fin k → Fin n) → 𝕜 :=
  fun J ↦ iteratedFDeriv ℝ k g x (fun r ↦ EuclideanSpace.single (J r) 1)

/-- Definitional formula for `kDiffScalarTensor`. -/
theorem kDiffScalarTensor_def (k : ℕ) (g : EuclideanSpace ℝ (Fin n) → 𝕜)
    (x : EuclideanSpace ℝ (Fin n)) :
    kDiffScalarTensor k g x =
      fun J ↦ iteratedFDeriv ℝ k g x (fun r ↦ EuclideanSpace.single (J r) 1) := rfl

/-- Evaluates entry `J` of `kDiffScalarTensor k g x`. -/
@[simp, grind =]
theorem kDiffScalarTensor_apply (k : ℕ) (g : EuclideanSpace ℝ (Fin n) → 𝕜)
    (x : EuclideanSpace ℝ (Fin n)) (J : Fin k → Fin n) :
    kDiffScalarTensor k g x J =
      iteratedFDeriv ℝ k g x (fun r ↦ EuclideanSpace.single (J r) 1) := rfl

/-- At order $k = 0$, `kDiffScalarTensor 0 g x` evaluates to $g(\mathbf{x})$. -/
theorem kDiffScalarTensor_zero_apply (g : EuclideanSpace ℝ (Fin n) → 𝕜)
    (x : EuclideanSpace ℝ (Fin n)) (J : Fin 0 → Fin n) :
    kDiffScalarTensor 0 g x J = g x := by
  simp [kDiffScalarTensor_apply]

/-- The $(k+1)$-order differentiation tensor $\mathcal{H}^k(\mathbf{y}, \mathbf{x})$ of size
$m \times n \times \cdots \times n$ for a vector-valued map
$f : \mathbb{R}^n \to \mathbb{K}^m$. -/
noncomputable def kDiffMapTensor (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → Fin m → 𝕜)
    (x : EuclideanSpace ℝ (Fin n)) : Fin m → (Fin k → Fin n) → 𝕜 :=
  fun i J ↦ iteratedFDeriv ℝ k (fun z ↦ f z i) x (fun r ↦ EuclideanSpace.single (J r) 1)

/-- Definitional formula for `kDiffMapTensor`. -/
theorem kDiffMapTensor_def (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → Fin m → 𝕜)
    (x : EuclideanSpace ℝ (Fin n)) :
    kDiffMapTensor k f x =
      fun i J ↦ iteratedFDeriv ℝ k (fun z ↦ f z i) x (fun r ↦ EuclideanSpace.single (J r) 1) := rfl

/-- Evaluates entry $(i, J)$ of `kDiffMapTensor k f x`. -/
@[simp, grind =]
theorem kDiffMapTensor_apply (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → Fin m → 𝕜)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) (J : Fin k → Fin n) :
    kDiffMapTensor k f x i J =
      iteratedFDeriv ℝ k (fun z ↦ f z i) x (fun r ↦ EuclideanSpace.single (J r) 1) := rfl

/-- Each component $i$ of `kDiffMapTensor k f x` is `kDiffScalarTensor k (fun z ↦ f z i) x`. -/
theorem kDiffMapTensor_eq_kDiffScalarTensor (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → Fin m → 𝕜)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    kDiffMapTensor k f x i = kDiffScalarTensor k (fun z ↦ f z i) x := rfl

/-- At order $k = 1$, `kDiffMapTensor 1 f x` recovers the Jacobian matrix `jacobiMatrix f x`. -/
theorem kDiffMapTensor_one_apply (f : EuclideanSpace ℝ (Fin n) → Fin m → 𝕜)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    kDiffMapTensor 1 f x i (fun _ ↦ j) = jacobiMatrix f x i j := by
  simp [kDiffMapTensor_apply, jacobiMatrix_apply, iteratedFDeriv_one_apply]

/-- For a $C^k$ scalar map $g$, `kDiffScalarTensor k g x` is symmetric under all index permutations
$\sigma \in S_k$. -/
theorem kDiffScalarTensor_comp_perm {k : ℕ} {g : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hg : ContDiff ℝ k g) (x : EuclideanSpace ℝ (Fin n)) (σ : Equiv.Perm (Fin k))
    (J : Fin k → Fin n) :
    kDiffScalarTensor k g x (J ∘ σ) = kDiffScalarTensor k g x J := by
  let v : Fin k → EuclideanSpace ℝ (Fin n) := fun r ↦ EuclideanSpace.single (J r) 1
  change iteratedFDeriv ℝ k g x (v ∘ σ) = iteratedFDeriv ℝ k g x v
  rw [← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hg (v ∘ σ) x,
    ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hg v x]
  have hperm : (List.ofFn (v ∘ σ)).Perm (List.ofFn v) := σ.ofFn_comp_perm v
  exact congrFun (hperm.iteratedFDerivAlong_eq hg (by simp)) x

/-- For a map $f$ with $C^k$ components, `kDiffMapTensor k f x i` is symmetric in its $k$
differentiation indices. -/
theorem kDiffMapTensor_comp_perm {k : ℕ} {f : EuclideanSpace ℝ (Fin n) → Fin m → 𝕜}
    (i : Fin m) (hf : ContDiff ℝ k (fun z ↦ f z i)) (x : EuclideanSpace ℝ (Fin n))
    (σ : Equiv.Perm (Fin k)) (J : Fin k → Fin n) :
    kDiffMapTensor k f x i (J ∘ σ) = kDiffMapTensor k f x i J :=
  kDiffScalarTensor_comp_perm hf x σ J

/-- Recursive partial-derivative identity for $C^{k+1}$ scalar maps:
$(\partial^{k+1} g / \partial x_j \partial x_{j_1} \cdots \partial x_{j_k})(\mathbf{x})$ equals the
$j$-th partial derivative of $\mathbf{z} \mapsto (\partial^k g / \partial x_{j_1} \cdots
\partial x_{j_k})(\mathbf{z})$ at $\mathbf{x}$. -/
theorem kDiffScalarTensor_succ_cons {k : ℕ} {g : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hg : ContDiff ℝ (k + 1 : ℕ) g) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n)
    (J : Fin k → Fin n) :
    kDiffScalarTensor (k + 1) g x (Fin.cons j J) =
      fderiv ℝ (fun z ↦ kDiffScalarTensor k g z J) x (EuclideanSpace.single j 1) := by
  have hgk : ContDiff ℝ k g := hg.of_le (by exact_mod_cast Nat.le_succ k)
  have hcoord : (fun z ↦ kDiffScalarTensor k g z J) = TauCeti.coordinateDeriv (List.ofFn J) g := by
    funext z
    exact (TauCeti.coordinateDeriv_ofFn_eq_iteratedFDeriv J hgk z).symm
  rw [kDiffScalarTensor_apply, ← TauCeti.coordinateDeriv_ofFn_eq_iteratedFDeriv (Fin.cons j J) hg x,
    List.ofFn_succ, Fin.cons_zero]
  have htail : (fun i : Fin k ↦ Fin.cons (α := fun _ ↦ Fin n) j J i.succ) = J := by
    ext i; simp
  rw [htail, TauCeti.coordinateDeriv_cons, hcoord]

/-- Real-valued high-order scalar derivative packaged as an element of `HypercubeTensor k n`. -/
noncomputable def kDiffRealTensor (k : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : HypercubeTensor k n :=
  WithLp.toLp 2 (kDiffScalarTensor k g x)

/-- Evaluates entry `J` of `kDiffRealTensor k g x`. -/
@[simp, grind =]
theorem kDiffRealTensor_apply (k : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (J : Fin k → Fin n) :
    kDiffRealTensor k g x J = kDiffScalarTensor k g x J := rfl

/-- For a $C^k$ real-valued scalar function $g$, `kDiffRealTensor k g x` belongs to the symmetric
tensor space $\mathcal{ST}_{k;n}$. -/
theorem isSymmetricTensor_kDiffRealTensor {k : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ k g) (x : EuclideanSpace ℝ (Fin n)) :
    IsSymmetricTensor (kDiffRealTensor k g x) :=
  fun σ J ↦ kDiffScalarTensor_comp_perm hg x σ J

end HighOrderDifferentiation

/-! ### Characteristic functions, raw and central $k$-moments, and moment differentiation -/

section VectorMoments

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- The characteristic function $\phi_{\mathbf{x}}(\mathbf{t}) =
\mathbb{E}[\exp(\mathrm{i}\langle \mathbf{t}, \mathbf{x} \rangle)]$ of a random vector
$X : \Omega \to \mathbb{R}^n$ under a measure $P$. -/
noncomputable def vecCharFun (X : Ω → EuclideanSpace ℝ (Fin n)) (P : MeasureTheory.Measure Ω)
    (t : EuclideanSpace ℝ (Fin n)) : ℂ :=
  MeasureTheory.charFun (P.map X) t

/-- Definitional formula for `vecCharFun` via `MeasureTheory.charFun`. -/
theorem vecCharFun_def (X : Ω → EuclideanSpace ℝ (Fin n)) (P : MeasureTheory.Measure Ω)
    (t : EuclideanSpace ℝ (Fin n)) :
    vecCharFun X P t = MeasureTheory.charFun (P.map X) t := rfl

/-- Evaluates `vecCharFun X P` at `t`. -/
@[simp, grind =]
theorem vecCharFun_apply (X : Ω → EuclideanSpace ℝ (Fin n)) (P : MeasureTheory.Measure Ω)
    (t : EuclideanSpace ℝ (Fin n)) :
    vecCharFun X P t = MeasureTheory.charFun (P.map X) t := rfl

/-- Integral representation $\phi_{\mathbf{x}}(\mathbf{t}) = \int_\Omega
\exp(\mathrm{i}\langle \mathbf{t}, X(\omega) \rangle)\,dP(\omega)$ for an a.e.-measurable random
vector $X$. -/
theorem vecCharFun_eq_expect {X : Ω → EuclideanSpace ℝ (Fin n)} {P : MeasureTheory.Measure Ω}
    (hX : AEMeasurable X P) (t : EuclideanSpace ℝ (Fin n)) :
    vecCharFun X P t = ∫ ω, Complex.exp (↑⟪t, X ω⟫_ℝ * Complex.I) ∂P := by
  rw [vecCharFun_def, MeasureTheory.charFun_apply,
    MeasureTheory.integral_map hX (by fun_prop)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [real_inner_comm]

/-- The $k$-th raw moment tensor $m_k[\mathbf{x}] = \mathbb{E}[\mathbf{x}^k] \in \mathcal{T}_{k;n}$
of a random vector $X : \Omega \to \mathbb{R}^n$ under $P$. -/
noncomputable def vecMoment (k : ℕ) (X : Ω → EuclideanSpace ℝ (Fin n))
    (P : MeasureTheory.Measure Ω) : HypercubeTensor k n :=
  WithLp.toLp 2 (fun J : Fin k → Fin n ↦ ∫ ω, (∏ r : Fin k, X ω (J r)) ∂P)

/-- Definitional formula for `vecMoment`. -/
theorem vecMoment_def (k : ℕ) (X : Ω → EuclideanSpace ℝ (Fin n))
    (P : MeasureTheory.Measure Ω) :
    vecMoment k X P =
      WithLp.toLp 2 (fun J : Fin k → Fin n ↦ ∫ ω, (∏ r : Fin k, X ω (J r)) ∂P) := rfl

/-- Entrywise expectation formula
$(m_k[\mathbf{x}])_{j_1\dots j_k} = \int_\Omega \prod_{r=1}^k X_{j_r}(\omega)\,dP(\omega)$. -/
@[simp, grind =]
theorem vecMoment_apply (k : ℕ) (X : Ω → EuclideanSpace ℝ (Fin n))
    (P : MeasureTheory.Measure Ω) (J : Fin k → Fin n) :
    vecMoment k X P J = ∫ ω, (∏ r : Fin k, X ω (J r)) ∂P := rfl

/-- For every $k$, the raw moment tensor `vecMoment k X P` is symmetric. -/
theorem isSymmetricTensor_vecMoment (k : ℕ) (X : Ω → EuclideanSpace ℝ (Fin n))
    (P : MeasureTheory.Measure Ω) :
    IsSymmetricTensor (vecMoment k X P) := by
  intro σ J
  simp only [vecMoment_apply, Function.comp_apply]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact Equiv.prod_comp σ (fun r : Fin k ↦ X ω (J r))

/-- First moment consistency: $m_1[\mathbf{x}]_i = \mathbb{E}[X_i]$. -/
theorem vecMoment_one_apply (X : Ω → EuclideanSpace ℝ (Fin n)) (P : MeasureTheory.Measure Ω)
    (J : Fin 1 → Fin n) :
    vecMoment 1 X P J = ∫ ω, X ω (J 0) ∂P := by
  simp [vecMoment_apply]

/-- Second moment consistency: $m_2[\mathbf{x}]_{ij} = \mathbb{E}[X_i X_j]$. -/
theorem vecMoment_two_apply (X : Ω → EuclideanSpace ℝ (Fin n)) (P : MeasureTheory.Measure Ω)
    (i j : Fin n) :
    vecMoment 2 X P ![i, j] = ∫ ω, X ω i * X ω j ∂P := by
  simp [vecMoment_apply, Fin.prod_univ_two]

/-- When $X \in L^k(P)$ on a finite measure space, the tensor power $\omega \mapsto X(\omega)^k$ is
Bochner integrable. -/
theorem integrable_vecTensorPow {k : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure P]
    (hX : MeasureTheory.MemLp X k P) :
    MeasureTheory.Integrable (fun ω ↦ vecTensorPow k (X ω)) P := by
  refine (hX.integrable_norm_pow').mono'
    ((continuous_vecTensorPow k).comp_aestronglyMeasurable hX.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun ω ↦ by rw [norm_vecTensorPow]

/-- Whenever $X \in L^k(P)$, the entrywise moment tensor `vecMoment k X P` coincides with the
Bochner integral $\int_\Omega X(\omega)^k\,dP(\omega)$. -/
theorem vecMoment_eq_integral_vecTensorPow {k : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)}
    {P : MeasureTheory.Measure Ω} (hX : MeasureTheory.MemLp X k P) :
    vecMoment k X P = ∫ ω, vecTensorPow k (X ω) ∂P := by
  rcases eq_or_ne k 0 with rfl | hk
  · have hconst : (fun ω : Ω ↦ vecTensorPow 0 (X ω)) =
        fun _ ↦ WithLp.toLp 2 (fun _ : Fin 0 → Fin n ↦ (1 : ℝ)) := by
      funext ω; ext J; simp
    ext J
    rw [vecMoment_apply, hconst, MeasureTheory.integral_const]
    simp [MeasureTheory.integral_const, PiLp.smul_apply]
  · have hint : MeasureTheory.Integrable (fun ω ↦ vecTensorPow k (X ω)) P := by
      refine (hX.integrable_norm_pow hk).mono'
        ((continuous_vecTensorPow k).comp_aestronglyMeasurable hX.aestronglyMeasurable) ?_
      exact Filter.Eventually.of_forall fun ω ↦ by rw [norm_vecTensorPow]
    ext J
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) J).integral_comp_comm hint
    simpa [EuclideanSpace.coe_proj, Function.comp_def, vecMoment_apply, vecTensorPow_apply] using
      hproj

/-- The $k$-th central moment tensor
$\bar{m}_k[\mathbf{x}] = \mathbb{E}[(\mathbf{x} - \mathbb{E}[\mathbf{x}])^k] \in \mathcal{T}_{k;n}$
of a random vector $X : \Omega \to \mathbb{R}^n$ under $P$. -/
noncomputable def vecCentralMoment (k : ℕ) (X : Ω → EuclideanSpace ℝ (Fin n))
    (P : MeasureTheory.Measure Ω) : HypercubeTensor k n :=
  vecMoment k (fun ω ↦ X ω - ∫ ω', X ω' ∂P) P

/-- Definitional formula for `vecCentralMoment`. -/
theorem vecCentralMoment_def (k : ℕ) (X : Ω → EuclideanSpace ℝ (Fin n))
    (P : MeasureTheory.Measure Ω) :
    vecCentralMoment k X P = vecMoment k (fun ω ↦ X ω - ∫ ω', X ω' ∂P) P := rfl

/-- Entrywise expectation formula for `vecCentralMoment`. -/
@[simp, grind =]
theorem vecCentralMoment_apply (k : ℕ) (X : Ω → EuclideanSpace ℝ (Fin n))
    (P : MeasureTheory.Measure Ω) (J : Fin k → Fin n) :
    vecCentralMoment k X P J =
      ∫ ω, (∏ r : Fin k, (X ω (J r) - (∫ ω', X ω' ∂P) (J r))) ∂P := by
  simp [vecCentralMoment_def, PiLp.sub_apply]

/-- For every $k$, the central moment tensor `vecCentralMoment k X P` is symmetric. -/
theorem isSymmetricTensor_vecCentralMoment (k : ℕ) (X : Ω → EuclideanSpace ℝ (Fin n))
    (P : MeasureTheory.Measure Ω) :
    IsSymmetricTensor (vecCentralMoment k X P) :=
  isSymmetricTensor_vecMoment k _ P

private theorem integral_coord_eq {X : Ω → EuclideanSpace ℝ (Fin n)} {P : MeasureTheory.Measure Ω}
    (hX : MeasureTheory.Integrable X P) (i : Fin n) :
    (∫ ω, X ω ∂P) i = ∫ ω, X ω i ∂P := by
  simpa [EuclideanSpace.coe_proj, Function.comp_def] using
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hX).symm

/-- First central moment consistency: for an integrable random vector on a probability space,
$\bar{m}_1[\mathbf{x}] = 0$. -/
theorem vecCentralMoment_one {X : Ω → EuclideanSpace ℝ (Fin n)} {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] (hX : MeasureTheory.Integrable X P) :
    vecCentralMoment 1 X P = 0 := by
  ext J
  have hi : MeasureTheory.Integrable (fun ω ↦ X ω (J 0)) P := by
    simpa [EuclideanSpace.coe_proj, Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) (J 0)).integrable_comp hX
  rw [vecCentralMoment_apply]
  simp only [Fin.prod_univ_one, Fin.isValue, integral_coord_eq hX (J 0), PiLp.zero_apply]
  rw [MeasureTheory.integral_sub hi (MeasureTheory.integrable_const _)]
  simp

/-- Second central moment consistency for any integrable vector: entry $(i, j)$ of
$\bar{m}_2[\mathbf{x}]$ equals `ProbabilityTheory.covariance (X · i) (X · j) P`. -/
theorem vecCentralMoment_two_apply_of_integrable {X : Ω → EuclideanSpace ℝ (Fin n)}
    {P : MeasureTheory.Measure Ω} (hX : MeasureTheory.Integrable X P) (i j : Fin n) :
    vecCentralMoment 2 X P ![i, j] =
      ProbabilityTheory.covariance (fun ω ↦ X ω i) (fun ω ↦ X ω j) P := by
  rw [vecCentralMoment_apply, ProbabilityTheory.covariance]
  simp [Fin.prod_univ_two, integral_coord_eq hX i, integral_coord_eq hX j]

/-- Second central moment consistency on a probability space when $X \in L^2(P)$:
$(\bar{m}_2[\mathbf{x}])_{ij} = \mathrm{Cov}(X_i, X_j)$. -/
theorem vecCentralMoment_two_apply {X : Ω → EuclideanSpace ℝ (Fin n)}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    (hX : MeasureTheory.MemLp X 2 P) (i j : Fin n) :
    vecCentralMoment 2 X P ![i, j] =
      ProbabilityTheory.covariance (fun ω ↦ X ω i) (fun ω ↦ X ω j) P :=
  vecCentralMoment_two_apply_of_integrable (hX.integrable one_le_two) i j

/-- Intermediate high-order differentiation formula for the characteristic function of a random
vector $X \in L^k(P)$ at an arbitrary frequency $\mathbf{t} \in \mathbb{R}^n$:
$(\partial^k \phi_{\mathbf{x}} / \partial t_{j_1}\cdots\partial t_{j_k})(\mathbf{t}) =
\mathrm{i}^k \int_\Omega (\prod_{r=1}^k X_{j_r}(\omega)) \exp(\mathrm{i}\langle \mathbf{t},
X(\omega)\rangle)\,dP(\omega)$. -/
theorem kDiffScalarTensor_vecCharFun {k : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    (hX : MeasureTheory.MemLp X k P) (t : EuclideanSpace ℝ (Fin n)) (J : Fin k → Fin n) :
    kDiffScalarTensor k (vecCharFun X P) t J =
      Complex.I ^ k *
        ∫ ω, (∏ r : Fin k, (X ω (J r) : ℂ)) * Complex.exp (↑⟪t, X ω⟫_ℝ * Complex.I) ∂P := by
  have hX_meas : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hid : MeasureTheory.MemLp id k (P.map X) :=
    (MeasureTheory.memLp_map_measure_iff aestronglyMeasurable_id hX_meas).mpr hX
  rw [kDiffScalarTensor_apply, show vecCharFun X P = MeasureTheory.charFun (P.map X) from rfl,
    MeasureTheory.iteratedFDeriv_charFun hid]
  congr 1
  have hmeas_integrand : MeasureTheory.AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((∏ i : Fin k, ⟪y, EuclideanSpace.single (J i) 1⟫_ℝ : ℝ) : ℂ) *
          Complex.exp (↑⟪y, t⟫_ℝ * Complex.I)) (P.map X) := by
    fun_prop
  rw [MeasureTheory.integral_map hX_meas hmeas_integrand]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  simp [EuclideanSpace.inner_single_right, real_inner_comm]

/-- Equivalence of the tensor $k$-moment $\mathbb{E}[\mathbf{x}^k]$ with $\mathrm{i}^{-k}$ times
the $k$-th differentiation tensor of the characteristic function $\phi_{\mathbf{x}}$ at $0$. -/
theorem vecMoment_eq_charFun_kDiff_zero {k : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    (hX : MeasureTheory.MemLp X k P) (J : Fin k → Fin n) :
    ((vecMoment k X P J : ℝ) : ℂ) =
      (1 / Complex.I ^ k) * kDiffScalarTensor k (vecCharFun X P) 0 J := by
  rw [kDiffScalarTensor_vecCharFun hX 0 J, ← mul_assoc, one_div_mul_cancel
    (pow_ne_zero k Complex.I_ne_zero), one_mul]
  simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    ← Complex.ofReal_prod]
  rw [integral_complex_ofReal, vecMoment_apply]

/-- Concrete non-vacuity verification of `vecMoment_eq_charFun_kDiff_zero` on the two-dimensional
standard Gaussian distribution `ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))` at order
$k = 2$, evaluating both diagonal and off-diagonal entries. -/
theorem stdGaussian_vecMoment_two_eq_charFun_kDiff_zero :
    let P := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))
    (((vecMoment 2 id P ![0, 0] : ℝ) : ℂ) =
        (1 / Complex.I ^ 2) * kDiffScalarTensor 2 (vecCharFun id P) 0 ![0, 0]) ∧
      vecMoment 2 id P ![0, 0] = 1 ∧
      vecMoment 2 id P ![0, 1] = 0 := by
  dsimp only
  have hX : MeasureTheory.MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
    ProbabilityTheory.IsGaussian.memLp_two_id
  refine ⟨vecMoment_eq_charFun_kDiff_zero hX ![0, 0], ?_, ?_⟩
  · have hmean : ∫ x, x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)) = 0 :=
      ProbabilityTheory.integral_id_stdGaussian
    have hcent :
        vecMoment 2 id (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) ![0, 0] =
          vecCentralMoment 2 id (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)))
            ![0, 0] := by
      simp [vecCentralMoment_def, hmean]
    rw [hcent, vecCentralMoment_two_apply hX, ← ProbabilityTheory.multivariateGaussian_zero_one]
    simpa using ProbabilityTheory.covariance_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 2))) Matrix.PosSemidef.one 0 0
  · have hmean : ∫ x, x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)) = 0 :=
      ProbabilityTheory.integral_id_stdGaussian
    have hcent :
        vecMoment 2 id (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) ![0, 1] =
          vecCentralMoment 2 id (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)))
            ![0, 1] := by
      simp [vecCentralMoment_def, hmean]
    rw [hcent, vecCentralMoment_two_apply hX, ← ProbabilityTheory.multivariateGaussian_zero_one]
    simpa using ProbabilityTheory.covariance_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 2))) Matrix.PosSemidef.one 0 1

end VectorMoments

end Papers.arxiv_1908_01131
