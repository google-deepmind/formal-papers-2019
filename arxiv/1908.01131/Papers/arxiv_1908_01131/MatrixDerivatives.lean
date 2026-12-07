module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changqing Xu, Kaijie Xu, "Random Tensors and their Normal Distributions", arXiv:1908.01131 (v3),
https://arxiv.org/abs/1908.01131. Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tensor Forms of Matrix Products and Matrix Derivatives

This module formalizes the 4-order tensor outer products of matrices, matrix-tensor contractions,
mode-$k$ matrix products, $2k$-order matrix tensor powers, and tensor-valued matrix calculus in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1908_01131.Tensor4`: 4-order tensors `α₁ → α₂ → α₃ → α₄ → R`.
* `Papers.arxiv_1908_01131.matTensorProd`, `Papers.arxiv_1908_01131.matCrossProd`,
  `Papers.arxiv_1908_01131.matProd23`, `Papers.arxiv_1908_01131.matProd12`,
  `Papers.arxiv_1908_01131.matProd13`, `Papers.arxiv_1908_01131.matProd14`: the six slot-pair
  outer products of two matrices, together with the commutation tensor
  `Papers.arxiv_1908_01131.commutationTensor` ($\mathcal{K}_{m,n} = I_m \times_{(2,3)} I_n$).
* `Papers.arxiv_1908_01131.ModePair4`, `Papers.arxiv_1908_01131.matModePairProd`,
  `Papers.arxiv_1908_01131.tensor4ContractRight`, `Papers.arxiv_1908_01131.matContractLeft`:
  general slot-pair outer products and contractions along an arbitrary ordered pair
  $\theta = \{s < t\} \subset \{0, 1, 2, 3\}$.
* `Papers.arxiv_1908_01131.matBoxPow`, `Papers.arxiv_1908_01131.matParenPow`: $2k$-order
  recursive matrix powers $A^{[k]}$ and $A^{(k)}$.
* `Papers.arxiv_1908_01131.tensor4MulMat`, `Papers.arxiv_1908_01131.matMulTensor4`,
  `Papers.arxiv_1908_01131.tensor4Mode2`, `Papers.arxiv_1908_01131.tensor4Mode3`,
  `Papers.arxiv_1908_01131.tensor4Mode4`, `Papers.arxiv_1908_01131.tensor4Comp`: matrix-tensor
  contractions, mode products, and 4-order tensor composition.
* `Papers.arxiv_1908_01131.matDeriv`, `Papers.arxiv_1908_01131.matScalarDeriv`: 4-order tensor
  derivative $\frac{dY}{dX}$ and matrix-valued scalar derivative $\frac{df}{dX}$, with chain rules
  and derivatives of identity, transpose, matrix product, matrix powers, two-sided multiplication,
  determinant, trace, and matrix inverse.

## Source correspondence

* Section 2 of `arXiv:1908.01131v3` (`main.tex`, lines 340–574):
  * Slot-pair products, contractions, mode products, composition, and recursive powers (lines
    343–361, 427–430, 447–451, 568–574).
  * Proposition 2.1 (lines 363–393, Eq. (2.1)): `tensor4ContractRight_matModePairProd`,
    `tensor4MulMat_matTensorProd`, `tensor4Contract24_matCrossProd`,
    `tensor4ContractRight_compl_matModePairProd_eq_matContractLeft`,
    `tensor4Mode4_matTensorProd`, `tensor4Comp_matCrossProd`, `tensor4Comp_matProd13`,
    `tensor4Comp_matTensorProd`, `not_forall_modePair4_tensor4Comp_eq`.
  * Corollary 2.2 (lines 432–440): `tensor4ContractRight_matModePairProd_one`,
    `tensor4MulMat_matTensorProd_one_one`, `matMulTensor4_matCrossProd_one_one`,
    `tensor4MulMat_matCrossProd_one_one`, `matMulTensor4_transpose_matProd23_one_one`,
    `tensor4MulMat_commutationTensor_transpose`.
  * Lemma 2.3 (lines 456–473, Eq. (2.6)): `matDeriv_comp`.
  * Lemma 2.4 (lines 476–488, Eqs. (2.7)–(2.8)): `matDeriv_comp_pi`,
    `fderiv_comp₃_eq_matMulTensor4_tensor4Comp`, `fderiv_comp₃_eq_iterated_matMulTensor4`.
  * Theorem 2.5 (lines 493–532): `matDeriv_id`, `matDeriv_transpose`, `matDeriv_mul`,
    `matDeriv_sq`, `matDeriv_pow`.
  * Corollary 2.6 (lines 534–566): `matDeriv_const_mul_mul_const`, `matScalarDeriv_det`,
    `matScalarDeriv_det_of_isUnit`, `matScalarDeriv_trace`, `matDeriv_inv`,
    `matDeriv_inv_one_ne_neg_matTensorProd`.

## Formalization Notes

* In Proposition 2.1(4) (`main.tex` line 369), the general slot-pair mixed-product display
  $(A \times_{(s,t)} B)(C \times_{(s,t)} D) = (AC) \times_{(s,t)} (BD)$ (printed with
  $B \times_{(s,t)} D$ on the right-hand side) is checked in Eq. (2.1) (`main.tex` lines 380–392)
  for the cross product $(A_1 \times_{(1,3)} A_2)_{i_1 i_2 i_3 i_4} = (A_1)_{i_1 i_3}(A_2)_{i_2
  i_4}$ (denoted $A_1 \times_c A_2 = A_1 \times_{(2,4)} A_2$ on lines 428, 769, where it holds via
  `tensor4Comp_matCrossProd`, as well as for the swapped cross pair in `tensor4Comp_matProd13`).
  For the standard outer product $A \times B$ (`matTensorProd`, slots $(3, 4)$ for $B$ as on line
  769), 4-tensor composition contracts $(3, 4)$ of the first factor with $(1, 2)$ of the second,
  giving $(A \times B)(C \times D) = \langle B, C \rangle (A \times D)$
  (`tensor4Comp_matTensorProd`), which differs from $(AC) \times (BD)$ on $2 \times 2$ real
  matrices (`tensor4Comp_matTensorProd_ne`, `not_forall_modePair4_tensor4Comp_eq`).
* In Corollary 2.6(4) (`main.tex` line 540), $\frac{dX^{-1}}{dX}$ is written $- X^{-\top} \times
  X^{-1}$ with unsubscripted $\times = \times_{(3,4)}$, whereas differentiating $X X^{-1} = I_n$
  sends the coordinate basis matrix $E_{i_1 i_2}$ to $- X^{-1} E_{i_1 i_2} X^{-1}$, whose
  $(i_3, i_4)$ entry is $- (X^{-\top})_{i_1 i_3} (X^{-1})_{i_2 i_4} =
  (- X^{-\top} \times_c X^{-1})_{i_1 i_2 i_3 i_4}$ (`matDeriv_inv`), using $\times_c$ rather than
  $\times$ (witnessed at $X = I_2$ by `matDeriv_inv_one_ne_neg_matTensorProd`). In Corollary
  2.6(2), the cofactor identity $\frac{d(\det X)}{dX} = (\mathrm{adj}(X))^\top$ holds for all
  square matrices (`matScalarDeriv_det`) and agrees with $\det(X) X^{-\top}$ when $\det(X)$ is
  invertible (`matScalarDeriv_det_of_isUnit`).
-/

public section

open scoped Matrix BigOperators Matrix.Norms.Frobenius

namespace Papers.arxiv_1908_01131

/-! ### 4-order tensors and slot-pair outer products -/

/-- A 4-order tensor with mode index types `α₁, α₂, α₃, α₄` and entries in `R`. -/
abbrev Tensor4 (α₁ α₂ α₃ α₄ R : Type*) : Type _ := α₁ → α₂ → α₃ → α₄ → R

/-- Convert a homogeneous 4-tuple tensor `(Fin 4 → ι) → R` into `Tensor4 ι ι ι ι R`. -/
def tupleToTensor4 {ι R : Type*} (𝒯 : (Fin 4 → ι) → R) : Tensor4 ι ι ι ι R :=
  fun i₁ i₂ i₃ i₄ ↦ 𝒯 ![i₁, i₂, i₃, i₄]

theorem tupleToTensor4_def {ι R : Type*} (𝒯 : (Fin 4 → ι) → R) :
    tupleToTensor4 𝒯 = fun i₁ i₂ i₃ i₄ ↦ 𝒯 ![i₁, i₂, i₃, i₄] := by rfl

@[simp, grind =]
theorem tupleToTensor4_apply {ι R : Type*} (𝒯 : (Fin 4 → ι) → R) (i₁ i₂ i₃ i₄ : ι) :
    tupleToTensor4 𝒯 i₁ i₂ i₃ i₄ = 𝒯 ![i₁, i₂, i₃, i₄] := by rfl

section OuterProducts

variable {α₁ β₁ α₂ β₂ R : Type*} [Mul R]

/-- Standard `(3, 4)` outer product $A \times B = A \times_{(3,4)} B$ of two matrices, with entries
$(A \times B)_{i_1 i_2 i_3 i_4} = A_{i_1 i_2} B_{i_3 i_4}$. -/
def matTensorProd (A : Matrix α₁ β₁ R) (B : Matrix α₂ β₂ R) : Tensor4 α₁ β₁ α₂ β₂ R :=
  fun i₁ i₂ i₃ i₄ ↦ A i₁ i₂ * B i₃ i₄

theorem matTensorProd_def (A : Matrix α₁ β₁ R) (B : Matrix α₂ β₂ R) :
    matTensorProd A B = fun i₁ i₂ i₃ i₄ ↦ A i₁ i₂ * B i₃ i₄ := by rfl

@[simp, grind =]
theorem matTensorProd_apply (A : Matrix α₁ β₁ R) (B : Matrix α₂ β₂ R)
    (i₁ : α₁) (i₂ : β₁) (i₃ : α₂) (i₄ : β₂) :
    matTensorProd A B i₁ i₂ i₃ i₄ = A i₁ i₂ * B i₃ i₄ := by rfl

/-- Cross `(2, 4)` outer product $A \times_c B = A \times_{(2,4)} B$ of two matrices, with entries
$(A \times_c B)_{i_1 i_2 i_3 i_4} = A_{i_1 i_3} B_{i_2 i_4}$. -/
def matCrossProd (A : Matrix α₁ β₁ R) (B : Matrix α₂ β₂ R) : Tensor4 α₁ α₂ β₁ β₂ R :=
  fun i₁ i₂ i₃ i₄ ↦ A i₁ i₃ * B i₂ i₄

theorem matCrossProd_def (A : Matrix α₁ β₁ R) (B : Matrix α₂ β₂ R) :
    matCrossProd A B = fun i₁ i₂ i₃ i₄ ↦ A i₁ i₃ * B i₂ i₄ := by rfl

@[simp, grind =]
theorem matCrossProd_apply (A : Matrix α₁ β₁ R) (B : Matrix α₂ β₂ R)
    (i₁ : α₁) (i₂ : α₂) (i₃ : β₁) (i₄ : β₂) :
    matCrossProd A B i₁ i₂ i₃ i₄ = A i₁ i₃ * B i₂ i₄ := by rfl

/-- Slot-pair `(2, 3)` outer product $A \times_{(2,3)} B$ of two matrices, with entries
$(A \times_{(2,3)} B)_{i_1 i_2 i_3 i_4} = A_{i_1 i_4} B_{i_2 i_3}$. -/
def matProd23 (A : Matrix α₁ β₁ R) (B : Matrix α₂ β₂ R) : Tensor4 α₁ α₂ β₂ β₁ R :=
  fun i₁ i₂ i₃ i₄ ↦ A i₁ i₄ * B i₂ i₃

theorem matProd23_def (A : Matrix α₁ β₁ R) (B : Matrix α₂ β₂ R) :
    matProd23 A B = fun i₁ i₂ i₃ i₄ ↦ A i₁ i₄ * B i₂ i₃ := by rfl

@[simp, grind =]
theorem matProd23_apply (A : Matrix α₁ β₁ R) (B : Matrix α₂ β₂ R)
    (i₁ : α₁) (i₂ : α₂) (i₃ : β₂) (i₄ : β₁) :
    matProd23 A B i₁ i₂ i₃ i₄ = A i₁ i₄ * B i₂ i₃ := by rfl

/-- Slot-pair `(1, 2)` outer product $A \times_{(1,2)} B$ of two matrices, with entries
$(A \times_{(1,2)} B)_{i_1 i_2 i_3 i_4} = A_{i_3 i_4} B_{i_1 i_2}$. -/
def matProd12 (A : Matrix α₁ β₁ R) (B : Matrix α₂ β₂ R) : Tensor4 α₂ β₂ α₁ β₁ R :=
  fun i₁ i₂ i₃ i₄ ↦ A i₃ i₄ * B i₁ i₂

theorem matProd12_def (A : Matrix α₁ β₁ R) (B : Matrix α₂ β₂ R) :
    matProd12 A B = fun i₁ i₂ i₃ i₄ ↦ A i₃ i₄ * B i₁ i₂ := by rfl

@[simp, grind =]
theorem matProd12_apply (A : Matrix α₁ β₁ R) (B : Matrix α₂ β₂ R)
    (i₁ : α₂) (i₂ : β₂) (i₃ : α₁) (i₄ : β₁) :
    matProd12 A B i₁ i₂ i₃ i₄ = A i₃ i₄ * B i₁ i₂ := by rfl

/-- Slot-pair `(1, 3)` outer product $A \times_{(1,3)} B$ of two matrices, with entries
$(A \times_{(1,3)} B)_{i_1 i_2 i_3 i_4} = A_{i_2 i_4} B_{i_1 i_3}$. -/
def matProd13 (A : Matrix α₁ β₁ R) (B : Matrix α₂ β₂ R) : Tensor4 α₂ α₁ β₂ β₁ R :=
  fun i₁ i₂ i₃ i₄ ↦ A i₂ i₄ * B i₁ i₃

theorem matProd13_def (A : Matrix α₁ β₁ R) (B : Matrix α₂ β₂ R) :
    matProd13 A B = fun i₁ i₂ i₃ i₄ ↦ A i₂ i₄ * B i₁ i₃ := by rfl

@[simp, grind =]
theorem matProd13_apply (A : Matrix α₁ β₁ R) (B : Matrix α₂ β₂ R)
    (i₁ : α₂) (i₂ : α₁) (i₃ : β₂) (i₄ : β₁) :
    matProd13 A B i₁ i₂ i₃ i₄ = A i₂ i₄ * B i₁ i₃ := by rfl

/-- Slot-pair `(1, 4)` outer product $A \times_{(1,4)} B$ of two matrices, with entries
$(A \times_{(1,4)} B)_{i_1 i_2 i_3 i_4} = A_{i_2 i_3} B_{i_1 i_4}$. -/
def matProd14 (A : Matrix α₁ β₁ R) (B : Matrix α₂ β₂ R) : Tensor4 α₂ α₁ β₁ β₂ R :=
  fun i₁ i₂ i₃ i₄ ↦ A i₂ i₃ * B i₁ i₄

theorem matProd14_def (A : Matrix α₁ β₁ R) (B : Matrix α₂ β₂ R) :
    matProd14 A B = fun i₁ i₂ i₃ i₄ ↦ A i₂ i₃ * B i₁ i₄ := by rfl

@[simp, grind =]
theorem matProd14_apply (A : Matrix α₁ β₁ R) (B : Matrix α₂ β₂ R)
    (i₁ : α₂) (i₂ : α₁) (i₃ : β₁) (i₄ : β₂) :
    matProd14 A B i₁ i₂ i₃ i₄ = A i₂ i₃ * B i₁ i₄ := by rfl

end OuterProducts

/-- Commutation 4-order tensor $\mathcal{K}_{m,n} = I_m \times_{(2,3)} I_n$ of size
$m \times n \times n \times m$. -/
def commutationTensor {R : Type*} [Zero R] [One R] [Mul R] (m n : ℕ) :
    Tensor4 (Fin m) (Fin n) (Fin n) (Fin m) R :=
  matProd23 (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin n) (Fin n) R)

theorem commutationTensor_def {R : Type*} [Zero R] [One R] [Mul R] (m n : ℕ) :
    commutationTensor (R := R) m n =
      matProd23 (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin n) (Fin n) R) := by rfl

@[simp, grind =]
theorem commutationTensor_apply {R : Type*} [Zero R] [One R] [Mul R] (m n : ℕ)
    (i₁ : Fin m) (i₂ i₃ : Fin n) (i₄ : Fin m) :
    commutationTensor (R := R) m n i₁ i₂ i₃ i₄ =
      (1 : Matrix (Fin m) (Fin m) R) i₁ i₄ * (1 : Matrix (Fin n) (Fin n) R) i₂ i₃ := by rfl

/-- An ordered pair of mode indices `(s, t)` in `Fin 4` with `s < t`. -/
@[ext]
structure ModePair4 where
  /-- First (smaller) mode index. -/
  s : Fin 4
  /-- Second (larger) mode index. -/
  t : Fin 4
  /-- Strict ordering `s < t`. -/
  hst : s < t
  deriving DecidableEq

/-- Ordered mode pair `(0, 1)` (1-indexed `(1, 2)`). -/
def ModePair4.p12 : ModePair4 := ⟨0, 1, by decide⟩
/-- Ordered mode pair `(0, 2)` (1-indexed `(1, 3)`). -/
def ModePair4.p13 : ModePair4 := ⟨0, 2, by decide⟩
/-- Ordered mode pair `(0, 3)` (1-indexed `(1, 4)`). -/
def ModePair4.p14 : ModePair4 := ⟨0, 3, by decide⟩
/-- Ordered mode pair `(1, 2)` (1-indexed `(2, 3)`). -/
def ModePair4.p23 : ModePair4 := ⟨1, 2, by decide⟩
/-- Ordered mode pair `(1, 3)` (1-indexed `(2, 4)`). -/
def ModePair4.p24 : ModePair4 := ⟨1, 3, by decide⟩
/-- Ordered mode pair `(2, 3)` (1-indexed `(3, 4)`). -/
def ModePair4.p34 : ModePair4 := ⟨2, 3, by decide⟩

/-- The complementary ordered mode pair `{p < q} = {s, t}ᶜ` in `Fin 4`. -/
def ModePair4.compl (θ : ModePair4) : ModePair4 :=
  if θ.s = 0 then
    if θ.t = 1 then ⟨2, 3, by decide⟩
    else if θ.t = 2 then ⟨1, 3, by decide⟩
    else ⟨1, 2, by decide⟩
  else if θ.s = 1 then
    if θ.t = 2 then ⟨0, 3, by decide⟩
    else ⟨0, 2, by decide⟩
  else ⟨0, 1, by decide⟩

/-- The 2-element `Finset (Fin 4)` associated to `θ : ModePair4`. -/
def ModePair4.toFinset (θ : ModePair4) : Finset (Fin 4) := {θ.s, θ.t}

@[simp, grind =]
theorem ModePair4.compl_compl (θ : ModePair4) : θ.compl.compl = θ := by
  rcases θ with ⟨s, t, hst⟩
  fin_cases s <;> fin_cases t <;> first | exact absurd hst (by decide) | rfl

@[simp, grind =]
theorem ModePair4.toFinset_compl (θ : ModePair4) : θ.compl.toFinset = θ.toFinsetᶜ := by
  rcases θ with ⟨s, t, hst⟩
  fin_cases s <;> fin_cases t <;> first
    | exact absurd hst (by decide)
    | (ext x; fin_cases x <;> simp [ModePair4.compl, ModePair4.toFinset])

/-- Assemble a 4-tuple `Fin 4 → ι` placing `(u, v)` in `θ.compl` and `(x, y)` in `θ`. -/
def ModePair4.mkTuple {ι : Type*} (θ : ModePair4) (u v x y : ι) : Fin 4 → ι :=
  if θ.s = 0 then
    if θ.t = 1 then ![x, y, u, v]
    else if θ.t = 2 then ![x, u, y, v]
    else ![x, u, v, y]
  else if θ.s = 1 then
    if θ.t = 2 then ![u, x, y, v]
    else ![u, x, v, y]
  else ![u, v, x, y]

@[simp, grind =]
theorem ModePair4.mkTuple_s {ι : Type*} (θ : ModePair4) (u v x y : ι) :
    θ.mkTuple u v x y θ.s = x := by
  rcases θ with ⟨s, t, hst⟩
  fin_cases s <;> fin_cases t <;> first | exact absurd hst (by decide) | rfl

@[simp, grind =]
theorem ModePair4.mkTuple_t {ι : Type*} (θ : ModePair4) (u v x y : ι) :
    θ.mkTuple u v x y θ.t = y := by
  rcases θ with ⟨s, t, hst⟩
  fin_cases s <;> fin_cases t <;> first | exact absurd hst (by decide) | rfl

@[simp, grind =]
theorem ModePair4.mkTuple_compl_s {ι : Type*} (θ : ModePair4) (u v x y : ι) :
    θ.mkTuple u v x y θ.compl.s = u := by
  rcases θ with ⟨s, t, hst⟩
  fin_cases s <;> fin_cases t <;> first | exact absurd hst (by decide) | rfl

@[simp, grind =]
theorem ModePair4.mkTuple_compl_t {ι : Type*} (θ : ModePair4) (u v x y : ι) :
    θ.mkTuple u v x y θ.compl.t = v := by
  rcases θ with ⟨s, t, hst⟩
  fin_cases s <;> fin_cases t <;> first | exact absurd hst (by decide) | rfl

@[simp, grind =]
theorem ModePair4.mkTuple_compl {ι : Type*} (θ : ModePair4) (u v x y : ι) :
    θ.compl.mkTuple x y u v = θ.mkTuple u v x y := by
  rcases θ with ⟨s, t, hst⟩
  fin_cases s <;> fin_cases t <;> first | exact absurd hst (by decide) | rfl

@[simp]
theorem ModePair4.mkTuple_eta {ι : Type*} (θ : ModePair4) (I : Fin 4 → ι) :
    θ.mkTuple (I θ.compl.s) (I θ.compl.t) (I θ.s) (I θ.t) = I := by
  rcases θ with ⟨s, t, hst⟩
  fin_cases s <;> fin_cases t <;> first
    | exact absurd hst (by decide)
    | (ext k; fin_cases k <;> rfl)

section ModePairProd

variable {ι R : Type*} [Mul R]

/-- General slot-pair outer product $A \times_{(s,t)} B$ along `θ : ModePair4` for square matrices
`A B : Matrix ι ι R`, sending `I : Fin 4 → ι` to $A_{I_p I_q} B_{I_s I_t}$. -/
def matModePairProd (θ : ModePair4) (A B : Matrix ι ι R) : (Fin 4 → ι) → R :=
  fun I ↦ A (I θ.compl.s) (I θ.compl.t) * B (I θ.s) (I θ.t)

theorem matModePairProd_def (θ : ModePair4) (A B : Matrix ι ι R) :
    matModePairProd θ A B = fun I ↦ A (I θ.compl.s) (I θ.compl.t) * B (I θ.s) (I θ.t) := by rfl

@[simp, grind =]
theorem matModePairProd_apply (θ : ModePair4) (A B : Matrix ι ι R) (I : Fin 4 → ι) :
    matModePairProd θ A B I = A (I θ.compl.s) (I θ.compl.t) * B (I θ.s) (I θ.t) := by rfl

@[simp, grind =]
theorem tupleToTensor4_matModePairProd_p34 {h : (2 : Fin 4) < 3} (A B : Matrix ι ι R) :
    tupleToTensor4 (matModePairProd ⟨2, 3, h⟩ A B) = matTensorProd A B := by rfl

@[simp, grind =]
theorem tupleToTensor4_matModePairProd_p24 {h : (1 : Fin 4) < 3} (A B : Matrix ι ι R) :
    tupleToTensor4 (matModePairProd ⟨1, 3, h⟩ A B) = matCrossProd A B := by rfl

@[simp, grind =]
theorem tupleToTensor4_matModePairProd_p23 {h : (1 : Fin 4) < 2} (A B : Matrix ι ι R) :
    tupleToTensor4 (matModePairProd ⟨1, 2, h⟩ A B) = matProd23 A B := by rfl

@[simp, grind =]
theorem tupleToTensor4_matModePairProd_p12 {h : (0 : Fin 4) < 1} (A B : Matrix ι ι R) :
    tupleToTensor4 (matModePairProd ⟨0, 1, h⟩ A B) = matProd12 A B := by rfl

@[simp, grind =]
theorem tupleToTensor4_matModePairProd_p13 {h : (0 : Fin 4) < 2} (A B : Matrix ι ι R) :
    tupleToTensor4 (matModePairProd ⟨0, 2, h⟩ A B) = matProd13 A B := by rfl

@[simp, grind =]
theorem tupleToTensor4_matModePairProd_p14 {h : (0 : Fin 4) < 3} (A B : Matrix ι ι R) :
    tupleToTensor4 (matModePairProd ⟨0, 3, h⟩ A B) = matProd14 A B := by rfl

theorem matModePairProd_p34_eq_matTensorProd {h : (2 : Fin 4) < 3}
    (A B : Matrix ι ι R) (i₁ i₂ i₃ i₄ : ι) :
    matModePairProd ⟨2, 3, h⟩ A B ![i₁, i₂, i₃, i₄] = matTensorProd A B i₁ i₂ i₃ i₄ := by rfl

theorem matModePairProd_p24_eq_matCrossProd {h : (1 : Fin 4) < 3}
    (A B : Matrix ι ι R) (i₁ i₂ i₃ i₄ : ι) :
    matModePairProd ⟨1, 3, h⟩ A B ![i₁, i₂, i₃, i₄] = matCrossProd A B i₁ i₂ i₃ i₄ := by rfl

theorem matModePairProd_p23_eq_matProd23 {h : (1 : Fin 4) < 2}
    (A B : Matrix ι ι R) (i₁ i₂ i₃ i₄ : ι) :
    matModePairProd ⟨1, 2, h⟩ A B ![i₁, i₂, i₃, i₄] = matProd23 A B i₁ i₂ i₃ i₄ := by rfl

end ModePairProd

section TensorPowers

variable {α β R : Type*}

/-- Standard tensor square $A^{[2]} := A \times A$ of a matrix. -/
def matTensorSq [Mul R] (A : Matrix α β R) : Tensor4 α β α β R := matTensorProd A A

theorem matTensorSq_def [Mul R] (A : Matrix α β R) : matTensorSq A = matTensorProd A A := by rfl

@[simp, grind =]
theorem matTensorSq_apply [Mul R] (A : Matrix α β R) (i₁ : α) (i₂ : β) (i₃ : α) (i₄ : β) :
    matTensorSq A i₁ i₂ i₃ i₄ = A i₁ i₂ * A i₃ i₄ := by rfl

/-- Cross tensor square $A^{(2)} := A \times_c A$ of a matrix. -/
def matCrossSq [Mul R] (A : Matrix α β R) : Tensor4 α α β β R := matCrossProd A A

theorem matCrossSq_def [Mul R] (A : Matrix α β R) : matCrossSq A = matCrossProd A A := by rfl

@[simp, grind =]
theorem matCrossSq_apply [Mul R] (A : Matrix α β R) (i₁ i₂ : α) (i₃ i₄ : β) :
    matCrossSq A i₁ i₂ i₃ i₄ = A i₁ i₃ * A i₂ i₄ := by rfl

/-- $2k$-order standard tensor power $A^{[k]}$ indexed by `Fin k → α × β`. -/
def matBoxPow [CommMonoid R] (k : ℕ) (A : Matrix α β R) : (Fin k → α × β) → R :=
  fun I ↦ ∏ r : Fin k, A (I r).1 (I r).2

theorem matBoxPow_def [CommMonoid R] (k : ℕ) (A : Matrix α β R) :
    matBoxPow k A = fun I ↦ ∏ r : Fin k, A (I r).1 (I r).2 := by rfl

@[simp, grind =]
theorem matBoxPow_apply [CommMonoid R] (k : ℕ) (A : Matrix α β R) (I : Fin k → α × β) :
    matBoxPow k A I = ∏ r : Fin k, A (I r).1 (I r).2 := by rfl

@[grind =]
theorem matBoxPow_zero [CommMonoid R] (A : Matrix α β R) (I : Fin 0 → α × β) :
    matBoxPow 0 A I = 1 := by simp [matBoxPow]

theorem matBoxPow_succ [CommMonoid R] (k : ℕ) (A : Matrix α β R) (I : Fin (k + 1) → α × β) :
    matBoxPow (k + 1) A I =
      matBoxPow k A (Fin.init I) * A (I (Fin.last k)).1 (I (Fin.last k)).2 := by
  simp [matBoxPow, Fin.prod_univ_castSucc, Fin.init]

theorem matBoxPow_two [CommMonoid R] (A : Matrix α β R) (i₁ : α) (j₁ : β) (i₂ : α) (j₂ : β) :
    matBoxPow 2 A ![(i₁, j₁), (i₂, j₂)] = matTensorSq A i₁ j₁ i₂ j₂ := by
  simp [matBoxPow, Fin.prod_univ_two]

/-- $2k$-order cross tensor power $A^{(k)}$ indexed by `(Fin k → α) → (Fin k → β)`. -/
def matParenPow [CommMonoid R] (k : ℕ) (A : Matrix α β R) : (Fin k → α) → (Fin k → β) → R :=
  fun I J ↦ ∏ r : Fin k, A (I r) (J r)

theorem matParenPow_def [CommMonoid R] (k : ℕ) (A : Matrix α β R) :
    matParenPow k A = fun I J ↦ ∏ r : Fin k, A (I r) (J r) := by rfl

@[simp, grind =]
theorem matParenPow_apply [CommMonoid R] (k : ℕ) (A : Matrix α β R)
    (I : Fin k → α) (J : Fin k → β) :
    matParenPow k A I J = ∏ r : Fin k, A (I r) (J r) := by rfl

@[grind =]
theorem matParenPow_zero [CommMonoid R] (A : Matrix α β R) (I : Fin 0 → α) (J : Fin 0 → β) :
    matParenPow 0 A I J = 1 := by simp [matParenPow]

theorem matParenPow_succ [CommMonoid R] (k : ℕ) (A : Matrix α β R)
    (I : Fin (k + 1) → α) (J : Fin (k + 1) → β) :
    matParenPow (k + 1) A I J =
      matParenPow k A (Fin.init I) (Fin.init J) * A (I (Fin.last k)) (J (Fin.last k)) := by
  simp [matParenPow, Fin.prod_univ_castSucc, Fin.init]

theorem matParenPow_two [CommMonoid R] (A : Matrix α β R) (i₁ i₂ : α) (j₁ j₂ : β) :
    matParenPow 2 A ![i₁, i₂] ![j₁, j₂] = matCrossSq A i₁ i₂ j₁ j₂ := by
  simp [matParenPow, Fin.prod_univ_two]

end TensorPowers

/-! ### Matrix inner product, contractions, mode products, and 4-tensor composition -/

/-- Entrywise Frobenius pairing $\langle X, Y \rangle = \sum_{i,j} X_{ij} Y_{ij}$. -/
def matInner {α β R : Type*} [Fintype α] [Fintype β] [NonUnitalNonAssocSemiring R]
    (X Y : Matrix α β R) : R :=
  ∑ i : α, ∑ j : β, X i j * Y i j

theorem matInner_def {α β R : Type*} [Fintype α] [Fintype β] [NonUnitalNonAssocSemiring R]
    (X Y : Matrix α β R) :
    matInner X Y = ∑ i : α, ∑ j : β, X i j * Y i j := by rfl

theorem matInner_eq_trace_transpose_mul {α β R : Type*} [Fintype α] [Fintype β] [Semiring R]
    (X Y : Matrix α β R) :
    matInner X Y = (Xᵀ * Y).trace := by
  simp only [matInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem matInner_comm {α β R : Type*} [Fintype α] [Fintype β] [CommSemiring R]
    (X Y : Matrix α β R) :
    matInner X Y = matInner Y X := by simp only [matInner, mul_comm]

@[simp, grind =]
theorem matInner_one_left {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    (A : Matrix α α R) : matInner (1 : Matrix α α R) A = A.trace := by
  simp [matInner, Matrix.one_apply, Matrix.trace]

@[simp, grind =]
theorem matInner_one_right {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    (A : Matrix α α R) : matInner A (1 : Matrix α α R) = A.trace := by
  simp [matInner, Matrix.one_apply, Matrix.trace]

@[grind =]
theorem matInner_one_self {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R] :
    matInner (1 : Matrix α α R) (1 : Matrix α α R) = (Fintype.card α : R) := by
  simp [Matrix.trace]

section ContractionsAndModes

variable {ι α₁ α₂ α₃ α₄ β₁ β₂ γ₁ γ₂ κ R : Type*}

/-- Right contraction $\mathcal{A} B = \mathcal{A} \times_{(3,4)} B$ of a 4-order tensor with a
matrix along modes `(3, 4)`. -/
def tensor4MulMat [Fintype α₃] [Fintype α₄] [NonUnitalNonAssocSemiring R]
    (𝒜 : Tensor4 α₁ α₂ α₃ α₄ R) (B : Matrix α₃ α₄ R) : Matrix α₁ α₂ R :=
  Matrix.of fun i j ↦ ∑ i' : α₃, ∑ j' : α₄, 𝒜 i j i' j' * B i' j'

theorem tensor4MulMat_def [Fintype α₃] [Fintype α₄] [NonUnitalNonAssocSemiring R]
    (𝒜 : Tensor4 α₁ α₂ α₃ α₄ R) (B : Matrix α₃ α₄ R) :
    tensor4MulMat 𝒜 B = Matrix.of fun i j ↦ ∑ i' : α₃, ∑ j' : α₄, 𝒜 i j i' j' * B i' j' := by rfl

@[simp, grind =]
theorem tensor4MulMat_apply [Fintype α₃] [Fintype α₄] [NonUnitalNonAssocSemiring R]
    (𝒜 : Tensor4 α₁ α₂ α₃ α₄ R) (B : Matrix α₃ α₄ R) (i : α₁) (j : α₂) :
    tensor4MulMat 𝒜 B i j = ∑ i' : α₃, ∑ j' : α₄, 𝒜 i j i' j' * B i' j' := by rfl

/-- Left contraction $P \mathcal{A}$ of a matrix with a 4-order tensor along modes `(1, 2)`. -/
def matMulTensor4 [Fintype α₁] [Fintype α₂] [NonUnitalNonAssocSemiring R]
    (P : Matrix α₁ α₂ R) (𝒜 : Tensor4 α₁ α₂ α₃ α₄ R) : Matrix α₃ α₄ R :=
  Matrix.of fun i j ↦ ∑ i' : α₁, ∑ j' : α₂, P i' j' * 𝒜 i' j' i j

theorem matMulTensor4_def [Fintype α₁] [Fintype α₂] [NonUnitalNonAssocSemiring R]
    (P : Matrix α₁ α₂ R) (𝒜 : Tensor4 α₁ α₂ α₃ α₄ R) :
    matMulTensor4 P 𝒜 = Matrix.of fun i j ↦ ∑ i' : α₁, ∑ j' : α₂, P i' j' * 𝒜 i' j' i j := by rfl

@[simp, grind =]
theorem matMulTensor4_apply [Fintype α₁] [Fintype α₂] [NonUnitalNonAssocSemiring R]
    (P : Matrix α₁ α₂ R) (𝒜 : Tensor4 α₁ α₂ α₃ α₄ R) (i : α₃) (j : α₄) :
    matMulTensor4 P 𝒜 i j = ∑ i' : α₁, ∑ j' : α₂, P i' j' * 𝒜 i' j' i j := by rfl

/-- Right contraction $\mathcal{A} \times_{(2,4)} C$ of a rectangular 4-order tensor with a matrix
along modes `(2, 4)`. -/
def tensor4Contract24 [Fintype α₂] [Fintype β₂] [NonUnitalNonAssocSemiring R]
    (𝒜 : Tensor4 α₁ α₂ β₁ β₂ R) (C : Matrix α₂ β₂ R) : Matrix α₁ β₁ R :=
  Matrix.of fun i₁ i₃ ↦ ∑ i₂ : α₂, ∑ i₄ : β₂, 𝒜 i₁ i₂ i₃ i₄ * C i₂ i₄

theorem tensor4Contract24_def [Fintype α₂] [Fintype β₂] [NonUnitalNonAssocSemiring R]
    (𝒜 : Tensor4 α₁ α₂ β₁ β₂ R) (C : Matrix α₂ β₂ R) :
    tensor4Contract24 𝒜 C =
      Matrix.of fun i₁ i₃ ↦ ∑ i₂ : α₂, ∑ i₄ : β₂, 𝒜 i₁ i₂ i₃ i₄ * C i₂ i₄ := by rfl

@[simp, grind =]
theorem tensor4Contract24_apply [Fintype α₂] [Fintype β₂] [NonUnitalNonAssocSemiring R]
    (𝒜 : Tensor4 α₁ α₂ β₁ β₂ R) (C : Matrix α₂ β₂ R) (i₁ : α₁) (i₃ : β₁) :
    tensor4Contract24 𝒜 C i₁ i₃ = ∑ i₂ : α₂, ∑ i₄ : β₂, 𝒜 i₁ i₂ i₃ i₄ * C i₂ i₄ := by rfl

/-- General slot-pair right contraction $\mathcal{T} \times_{(s,t)} C$ along `θ : ModePair4`,
summing over `(I θ.s, I θ.t)` with `(I θ.compl.s, I θ.compl.t) = (u, v)`. -/
def tensor4ContractRight [Fintype ι] [NonUnitalNonAssocSemiring R]
    (θ : ModePair4) (𝒯 : (Fin 4 → ι) → R) (C : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun u v ↦ ∑ x : ι, ∑ y : ι, 𝒯 (θ.mkTuple u v x y) * C x y

theorem tensor4ContractRight_def [Fintype ι] [NonUnitalNonAssocSemiring R]
    (θ : ModePair4) (𝒯 : (Fin 4 → ι) → R) (C : Matrix ι ι R) :
    tensor4ContractRight θ 𝒯 C =
      Matrix.of fun u v ↦ ∑ x : ι, ∑ y : ι, 𝒯 (θ.mkTuple u v x y) * C x y := by rfl

@[simp, grind =]
theorem tensor4ContractRight_apply [Fintype ι] [NonUnitalNonAssocSemiring R]
    (θ : ModePair4) (𝒯 : (Fin 4 → ι) → R) (C : Matrix ι ι R) (u v : ι) :
    tensor4ContractRight θ 𝒯 C u v = ∑ x : ι, ∑ y : ι, 𝒯 (θ.mkTuple u v x y) * C x y := by rfl

/-- General slot-pair left contraction $A \times_{(s,t)} \mathcal{T}$ along `θ : ModePair4`,
summing `A (I θ.compl.s) (I θ.compl.t) * 𝒯 I` over `(I θ.compl.s, I θ.compl.t)` with
`(I θ.s, I θ.t) = (u, v)`. -/
def matContractLeft [Fintype ι] [NonUnitalNonAssocSemiring R]
    (θ : ModePair4) (A : Matrix ι ι R) (𝒯 : (Fin 4 → ι) → R) : Matrix ι ι R :=
  Matrix.of fun u v ↦ ∑ x : ι, ∑ y : ι, A x y * 𝒯 (θ.mkTuple x y u v)

theorem matContractLeft_def [Fintype ι] [NonUnitalNonAssocSemiring R]
    (θ : ModePair4) (A : Matrix ι ι R) (𝒯 : (Fin 4 → ι) → R) :
    matContractLeft θ A 𝒯 =
      Matrix.of fun u v ↦ ∑ x : ι, ∑ y : ι, A x y * 𝒯 (θ.mkTuple x y u v) := by rfl

@[simp, grind =]
theorem matContractLeft_apply [Fintype ι] [NonUnitalNonAssocSemiring R]
    (θ : ModePair4) (A : Matrix ι ι R) (𝒯 : (Fin 4 → ι) → R) (u v : ι) :
    matContractLeft θ A 𝒯 u v = ∑ x : ι, ∑ y : ι, A x y * 𝒯 (θ.mkTuple x y u v) := by rfl

@[simp, grind =]
theorem tensor4ContractRight_p34 [Fintype ι] [NonUnitalNonAssocSemiring R]
    {h : (2 : Fin 4) < 3} (𝒯 : (Fin 4 → ι) → R) (C : Matrix ι ι R) :
    tensor4ContractRight ⟨2, 3, h⟩ 𝒯 C = tensor4MulMat (tupleToTensor4 𝒯) C := by rfl

@[simp, grind =]
theorem matContractLeft_p34 [Fintype ι] [NonUnitalNonAssocSemiring R]
    {h : (2 : Fin 4) < 3} (A : Matrix ι ι R) (𝒯 : (Fin 4 → ι) → R) :
    matContractLeft ⟨2, 3, h⟩ A 𝒯 = matMulTensor4 A (tupleToTensor4 𝒯) := by rfl

@[simp, grind =]
theorem tensor4ContractRight_p24 [Fintype ι] [NonUnitalNonAssocSemiring R]
    {h : (1 : Fin 4) < 3} (𝒯 : (Fin 4 → ι) → R) (C : Matrix ι ι R) :
    tensor4ContractRight ⟨1, 3, h⟩ 𝒯 C = tensor4Contract24 (tupleToTensor4 𝒯) C := by rfl

/-- Mode-4 tensor-matrix product $\mathcal{A} \times_4 B$, contracting the 4th mode of `𝒜` with
the row index of `B`. -/
def tensor4Mode4 [Fintype κ] [NonUnitalNonAssocSemiring R]
    (𝒜 : Tensor4 α₁ α₂ α₃ κ R) (B : Matrix κ α₄ R) : Tensor4 α₁ α₂ α₃ α₄ R :=
  fun i₁ i₂ i₃ i₄ ↦ ∑ k : κ, 𝒜 i₁ i₂ i₃ k * B k i₄

theorem tensor4Mode4_def [Fintype κ] [NonUnitalNonAssocSemiring R]
    (𝒜 : Tensor4 α₁ α₂ α₃ κ R) (B : Matrix κ α₄ R) :
    tensor4Mode4 𝒜 B = fun i₁ i₂ i₃ i₄ ↦ ∑ k : κ, 𝒜 i₁ i₂ i₃ k * B k i₄ := by rfl

@[simp, grind =]
theorem tensor4Mode4_apply [Fintype κ] [NonUnitalNonAssocSemiring R]
    (𝒜 : Tensor4 α₁ α₂ α₃ κ R) (B : Matrix κ α₄ R) (i₁ : α₁) (i₂ : α₂) (i₃ : α₃) (i₄ : α₄) :
    tensor4Mode4 𝒜 B i₁ i₂ i₃ i₄ = ∑ k : κ, 𝒜 i₁ i₂ i₃ k * B k i₄ := by rfl

/-- Mode-3 tensor-matrix product $\mathcal{A} \times_3 B$, contracting the 3rd mode of `𝒜` with
the row index of `B`. -/
def tensor4Mode3 [Fintype κ] [NonUnitalNonAssocSemiring R]
    (𝒜 : Tensor4 α₁ α₂ κ α₄ R) (B : Matrix κ α₃ R) : Tensor4 α₁ α₂ α₃ α₄ R :=
  fun i₁ i₂ i₃ i₄ ↦ ∑ k : κ, 𝒜 i₁ i₂ k i₄ * B k i₃

theorem tensor4Mode3_def [Fintype κ] [NonUnitalNonAssocSemiring R]
    (𝒜 : Tensor4 α₁ α₂ κ α₄ R) (B : Matrix κ α₃ R) :
    tensor4Mode3 𝒜 B = fun i₁ i₂ i₃ i₄ ↦ ∑ k : κ, 𝒜 i₁ i₂ k i₄ * B k i₃ := by rfl

@[simp, grind =]
theorem tensor4Mode3_apply [Fintype κ] [NonUnitalNonAssocSemiring R]
    (𝒜 : Tensor4 α₁ α₂ κ α₄ R) (B : Matrix κ α₃ R) (i₁ : α₁) (i₂ : α₂) (i₃ : α₃) (i₄ : α₄) :
    tensor4Mode3 𝒜 B i₁ i₂ i₃ i₄ = ∑ k : κ, 𝒜 i₁ i₂ k i₄ * B k i₃ := by rfl

/-- Mode-2 tensor-matrix product $\mathcal{A} \times_2 B$, contracting the 2nd mode of `𝒜` with
the row index of `B`. -/
def tensor4Mode2 [Fintype κ] [NonUnitalNonAssocSemiring R]
    (𝒜 : Tensor4 α₁ κ α₃ α₄ R) (B : Matrix κ α₂ R) : Tensor4 α₁ α₂ α₃ α₄ R :=
  fun i₁ i₂ i₃ i₄ ↦ ∑ k : κ, 𝒜 i₁ k i₃ i₄ * B k i₂

theorem tensor4Mode2_def [Fintype κ] [NonUnitalNonAssocSemiring R]
    (𝒜 : Tensor4 α₁ κ α₃ α₄ R) (B : Matrix κ α₂ R) :
    tensor4Mode2 𝒜 B = fun i₁ i₂ i₃ i₄ ↦ ∑ k : κ, 𝒜 i₁ k i₃ i₄ * B k i₂ := by rfl

@[simp, grind =]
theorem tensor4Mode2_apply [Fintype κ] [NonUnitalNonAssocSemiring R]
    (𝒜 : Tensor4 α₁ κ α₃ α₄ R) (B : Matrix κ α₂ R) (i₁ : α₁) (i₂ : α₂) (i₃ : α₃) (i₄ : α₄) :
    tensor4Mode2 𝒜 B i₁ i₂ i₃ i₄ = ∑ k : κ, 𝒜 i₁ k i₃ i₄ * B k i₂ := by rfl

@[simp, grind =]
theorem tensor4Mode4_matCrossProd [Fintype κ] [Semiring R]
    (A : Matrix α₁ β₁ R) (B : Matrix α₂ κ R) (C : Matrix κ β₂ R) :
    tensor4Mode4 (matCrossProd A B) C = matCrossProd A (B * C) := by
  ext i₁ i₂ i₃ i₄
  simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]

@[simp, grind =]
theorem tensor4Mode3_matCrossProd [Fintype κ] [CommSemiring R]
    (A : Matrix α₁ κ R) (B : Matrix α₂ β₂ R) (C : Matrix κ β₁ R) :
    tensor4Mode3 (matCrossProd A B) C = matCrossProd (A * C) B := by
  ext i₁ i₂ i₃ i₄
  simp only [tensor4Mode3_apply, matCrossProd_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

@[simp, grind =]
theorem tensor4Mode2_matCrossProd [Fintype κ] [CommSemiring R]
    (A : Matrix α₁ β₁ R) (B : Matrix κ β₂ R) (C : Matrix κ α₂ R) :
    tensor4Mode2 (matCrossProd A B) C = matCrossProd A (Cᵀ * B) := by
  ext i₁ i₂ i₃ i₄
  simp only [tensor4Mode2_apply, matCrossProd_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

theorem tensor4Mode4_sum [Fintype κ] [NonUnitalNonAssocSemiring R]
    (s : Finset ι) (f : ι → Tensor4 α₁ α₂ α₃ κ R) (B : Matrix κ α₄ R) :
    tensor4Mode4 (∑ p ∈ s, f p) B = ∑ p ∈ s, tensor4Mode4 (f p) B := by
  ext i₁ i₂ i₃ i₄
  simp only [tensor4Mode4_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Composition $\mathcal{A}\mathcal{B}$ of two 4-order tensors along modes `(3, 4)` of `𝒜` and
`(1, 2)` of `ℬ`. -/
def tensor4Comp [Fintype β₁] [Fintype β₂] [NonUnitalNonAssocSemiring R]
    (𝒜 : Tensor4 α₁ α₂ β₁ β₂ R) (ℬ : Tensor4 β₁ β₂ γ₁ γ₂ R) : Tensor4 α₁ α₂ γ₁ γ₂ R :=
  fun i₁ i₂ j₁ j₂ ↦ ∑ k₁ : β₁, ∑ k₂ : β₂, 𝒜 i₁ i₂ k₁ k₂ * ℬ k₁ k₂ j₁ j₂

theorem tensor4Comp_def [Fintype β₁] [Fintype β₂] [NonUnitalNonAssocSemiring R]
    (𝒜 : Tensor4 α₁ α₂ β₁ β₂ R) (ℬ : Tensor4 β₁ β₂ γ₁ γ₂ R) :
    tensor4Comp 𝒜 ℬ =
      fun i₁ i₂ j₁ j₂ ↦ ∑ k₁ : β₁, ∑ k₂ : β₂, 𝒜 i₁ i₂ k₁ k₂ * ℬ k₁ k₂ j₁ j₂ := by rfl

@[simp, grind =]
theorem tensor4Comp_apply [Fintype β₁] [Fintype β₂] [NonUnitalNonAssocSemiring R]
    (𝒜 : Tensor4 α₁ α₂ β₁ β₂ R) (ℬ : Tensor4 β₁ β₂ γ₁ γ₂ R)
    (i₁ : α₁) (i₂ : α₂) (j₁ : γ₁) (j₂ : γ₂) :
    tensor4Comp 𝒜 ℬ i₁ i₂ j₁ j₂ = ∑ k₁ : β₁, ∑ k₂ : β₂, 𝒜 i₁ i₂ k₁ k₂ * ℬ k₁ k₂ j₁ j₂ := by rfl

end ContractionsAndModes

private theorem sum2_comm {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] (f : α → β → γ → M) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  trans ∑ a, ∑ c, ∑ b, f a b c
  · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  · exact Finset.sum_comm

private theorem sum4_comm {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  rw [sum2_comm]
  exact Finset.sum_congr rfl fun c _ ↦ sum2_comm _

theorem tensor4Comp_assoc {α₁ α₂ β₁ β₂ γ₁ γ₂ δ₁ δ₂ R : Type*}
    [Fintype β₁] [Fintype β₂] [Fintype γ₁] [Fintype γ₂] [Semiring R]
    (𝒜 : Tensor4 α₁ α₂ β₁ β₂ R) (ℬ : Tensor4 β₁ β₂ γ₁ γ₂ R) (𝒞 : Tensor4 γ₁ γ₂ δ₁ δ₂ R) :
    tensor4Comp (tensor4Comp 𝒜 ℬ) 𝒞 = tensor4Comp 𝒜 (tensor4Comp ℬ 𝒞) := by
  ext i₁ i₂ d₁ d₂
  simp only [tensor4Comp_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact (sum4_comm _).symm

theorem matMulTensor4_tensor4Comp {α₁ α₂ β₁ β₂ γ₁ γ₂ R : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂] [Semiring R]
    (P : Matrix α₁ α₂ R) (𝒜 : Tensor4 α₁ α₂ β₁ β₂ R) (ℬ : Tensor4 β₁ β₂ γ₁ γ₂ R) :
    matMulTensor4 P (tensor4Comp 𝒜 ℬ) = matMulTensor4 (matMulTensor4 P 𝒜) ℬ := by
  ext j₁ j₂
  simp only [matMulTensor4_apply, tensor4Comp_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact sum4_comm _

/-! ### Associativity and mixed-product identities -/

/-- General slot-pair contraction identity $(A \times_{(s,t)} B) \times_{(s,t)} C =
\langle B, C \rangle A$. -/
theorem tensor4ContractRight_matModePairProd {ι R : Type*} [Fintype ι] [CommSemiring R]
    (θ : ModePair4) (A B C : Matrix ι ι R) :
    tensor4ContractRight θ (matModePairProd θ A B) C = matInner B C • A := by
  ext u v
  simp only [tensor4ContractRight_apply, matModePairProd_apply, ModePair4.mkTuple_compl_s,
    ModePair4.mkTuple_compl_t, ModePair4.mkTuple_s, ModePair4.mkTuple_t, Matrix.smul_apply,
    matInner_def, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Rectangular `(3, 4)` contraction identity $(A \times B) C = \langle B, C \rangle A$. -/
theorem tensor4MulMat_matTensorProd {α₁ α₂ β₁ β₂ R : Type*} [Fintype β₁] [Fintype β₂]
    [CommSemiring R] (A : Matrix α₁ α₂ R) (B C : Matrix β₁ β₂ R) :
    tensor4MulMat (matTensorProd A B) C = matInner B C • A := by
  ext i j
  simp only [tensor4MulMat_apply, matTensorProd_apply, Matrix.smul_apply, matInner_def,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring

/-- Rectangular `(2, 4)` contraction identity $(A \times_c B) \times_{(2,4)} C =
\langle B, C \rangle A$. -/
theorem tensor4Contract24_matCrossProd {α₁ β₁ α₂ β₂ R : Type*} [Fintype α₂] [Fintype β₂]
    [CommSemiring R] (A : Matrix α₁ β₁ R) (B C : Matrix α₂ β₂ R) :
    tensor4Contract24 (matCrossProd A B) C = matInner B C • A := by
  ext i₁ i₃
  simp only [tensor4Contract24_apply, matCrossProd_apply, Matrix.smul_apply, matInner_def,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₄ _ ↦ by ring

/-- Complementary slot-pair associativity $(A \times_{(s,t)} B) \times_{(p,q)} C =
A \times_{(s,t)} (B \times_{(p,q)} C)$ for any ordered mode pair `θ : ModePair4` and its
complement `θ.compl`. -/
theorem tensor4ContractRight_compl_matModePairProd_eq_matContractLeft {ι R : Type*} [Fintype ι]
    [Semiring R] (θ : ModePair4) (A B C : Matrix ι ι R) :
    tensor4ContractRight θ.compl (matModePairProd θ A B) C =
      matContractLeft θ A (matModePairProd θ.compl B C) := by
  ext u v
  simp only [tensor4ContractRight_apply, matContractLeft_apply, matModePairProd_apply,
    ModePair4.mkTuple_compl, ModePair4.compl_compl, ModePair4.mkTuple_compl_s,
    ModePair4.mkTuple_compl_t, ModePair4.mkTuple_s, ModePair4.mkTuple_t, mul_assoc]

/-- Complementary right contraction $(A \times_{(s,t)} B) \times_{(p,q)} C =
\langle A, C \rangle B$. -/
theorem tensor4ContractRight_compl_matModePairProd {ι R : Type*} [Fintype ι] [CommSemiring R]
    (θ : ModePair4) (A B C : Matrix ι ι R) :
    tensor4ContractRight θ.compl (matModePairProd θ A B) C = matInner A C • B := by
  ext u v
  simp only [tensor4ContractRight_apply, matModePairProd_apply, ModePair4.mkTuple_compl,
    ModePair4.mkTuple_compl_s, ModePair4.mkTuple_compl_t, ModePair4.mkTuple_s, ModePair4.mkTuple_t,
    Matrix.smul_apply, matInner_def, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Complementary left contraction $A \times_{(s,t)} (B \times_{(p,q)} C) =
\langle A, C \rangle B$. -/
theorem matContractLeft_matModePairProd_compl {ι R : Type*} [Fintype ι] [CommSemiring R]
    (θ : ModePair4) (A B C : Matrix ι ι R) :
    matContractLeft θ A (matModePairProd θ.compl B C) = matInner A C • B := by
  rw [← tensor4ContractRight_compl_matModePairProd_eq_matContractLeft,
    tensor4ContractRight_compl_matModePairProd]

/-- Rectangular left contraction identity $A (B \times C) = \langle A, B \rangle C$. -/
theorem matMulTensor4_matTensorProd {α₁ α₂ β₁ β₂ R : Type*} [Fintype α₁] [Fintype α₂]
    [CommSemiring R] (A B : Matrix α₁ α₂ R) (C : Matrix β₁ β₂ R) :
    matMulTensor4 A (matTensorProd B C) = matInner A B • C := by
  ext i j
  simp [matInner_def, Finset.sum_mul, mul_assoc]

/-- Mode-4 associativity $(A \times B) \times_4 C = A \times (B C)$ for rectangular matrices. -/
theorem tensor4Mode4_matTensorProd {m₁ n₁ m₂ n₂ q₂ R : Type*} [Fintype n₂] [Semiring R]
    (A : Matrix m₁ n₁ R) (B : Matrix m₂ n₂ R) (C : Matrix n₂ q₂ R) :
    tensor4Mode4 (matTensorProd A B) C = matTensorProd A (B * C) := by
  ext i₁ i₂ i₃ i₄
  simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]

/-- Mode-3 compatibility $(A \times B) \times_3 C = A \times (C^\top B)$ for rectangular
matrices. -/
theorem tensor4Mode3_matTensorProd {m₁ n₁ κ m₂ n₂ R : Type*} [Fintype κ] [CommSemiring R]
    (A : Matrix m₁ n₁ R) (B : Matrix κ n₂ R) (C : Matrix κ m₂ R) :
    tensor4Mode3 (matTensorProd A B) C = matTensorProd A (Cᵀ * B) := by
  ext i₁ i₂ i₃ i₄
  simp only [tensor4Mode3_apply, matTensorProd_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Mixed-product identity $(A_1 \times_c A_2)(B_1 \times_c B_2) = (A_1 B_1) \times_c (A_2 B_2)$
for rectangular matrices under the cross `(2, 4)` product. -/
theorem tensor4Comp_matCrossProd {m₁ n₁ p₁ m₂ n₂ p₂ R : Type*}
    [Fintype n₁] [Fintype n₂] [CommSemiring R]
    (A₁ : Matrix m₁ n₁ R) (A₂ : Matrix m₂ n₂ R)
    (B₁ : Matrix n₁ p₁ R) (B₂ : Matrix n₂ p₂ R) :
    tensor4Comp (matCrossProd A₁ A₂) (matCrossProd B₁ B₂) =
      matCrossProd (A₁ * B₁) (A₂ * B₂) := by
  ext i₁ i₂ i₃ i₄
  simp only [tensor4Comp_apply, matCrossProd_apply, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ by ring

/-- Mixed-product identity $(A_1 \times_{(1,3)} A_2)(B_1 \times_{(1,3)} B_2) =
(A_1 B_1) \times_{(1,3)} (A_2 B_2)$ for rectangular matrices under the `(1, 3)` product. -/
theorem tensor4Comp_matProd13 {m₁ n₁ p₁ m₂ n₂ p₂ R : Type*}
    [Fintype n₁] [Fintype n₂] [CommSemiring R]
    (A₁ : Matrix m₁ n₁ R) (A₂ : Matrix m₂ n₂ R)
    (B₁ : Matrix n₁ p₁ R) (B₂ : Matrix n₂ p₂ R) :
    tensor4Comp (matProd13 A₁ A₂) (matProd13 B₁ B₂) =
      matProd13 (A₁ * B₁) (A₂ * B₂) := by
  ext i₁ i₂ i₃ i₄
  simp only [tensor4Comp_apply, matProd13_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring

/-- Composition of standard `(3, 4)` outer products satisfies
$(A \times B)(C \times D) = \langle B, C \rangle (A \times D)$. -/
theorem tensor4Comp_matTensorProd {α₁ α₂ β₁ β₂ γ₁ γ₂ R : Type*}
    [Fintype β₁] [Fintype β₂] [CommSemiring R]
    (A : Matrix α₁ α₂ R) (B C : Matrix β₁ β₂ R) (D : Matrix γ₁ γ₂ R) :
    tensor4Comp (matTensorProd A B) (matTensorProd C D) =
      matInner B C • matTensorProd A D := by
  ext i₁ i₂ j₁ j₂
  simp only [tensor4Comp_apply, matTensorProd_apply, Pi.smul_apply, matInner_def, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring

/-- Concrete $2 \times 2$ real counterexample showing that for the `(3, 4)` outer product $\times$,
$(A \times B)(C \times D) \neq (AC) \times (BD)$. -/
theorem tensor4Comp_matTensorProd_ne :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 1 1 1
    let D : Matrix (Fin 2) (Fin 2) ℝ := 1
    tensor4Comp (matTensorProd A B) (matTensorProd C D) ≠ matTensorProd (A * C) (B * D) := by
  intro A B C D h
  have hval := congr_fun (congr_fun (congr_fun (congr_fun h 1) 1) 0) 0
  simp [A, B, C, D, tensor4Comp, matTensorProd, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.single] at hval

/-- The mixed-product formula $(A \times_{(s,t)} B)(C \times_{(s,t)} D) =
(AC) \times_{(s,t)} (BD)$ does not hold for all ordered mode pairs $\theta \in \mathrm{ModePair4}$
on $2 \times 2$ real matrices (failing at $\theta = (2, 3)$, i.e., 1-indexed $(3, 4)$). -/
theorem not_forall_modePair4_tensor4Comp_eq :
    ¬ ∀ (θ : ModePair4) (A B C D : Matrix (Fin 2) (Fin 2) ℝ),
      tensor4Comp (tupleToTensor4 (matModePairProd θ A B))
        (tupleToTensor4 (matModePairProd θ C D)) =
        tupleToTensor4 (matModePairProd θ (A * C) (B * D)) := by
  intro h
  have h34 := h ⟨2, 3, by decide⟩ 1 (Matrix.single 0 0 1) (Matrix.single 1 1 1) 1
  simp only [tupleToTensor4_matModePairProd_p34] at h34
  exact tensor4Comp_matTensorProd_ne h34

/-! ### Identity and commutation tensor contractions -/

/-- Contracting $(A \times_{(s,t)} I_n)$ with $I_n$ along $\theta = (s, t)$ yields $n A$. -/
theorem tensor4ContractRight_matModePairProd_one {R : Type*} [CommSemiring R] (n : ℕ)
    (θ : ModePair4) (A : Matrix (Fin n) (Fin n) R) :
    tensor4ContractRight θ (matModePairProd θ A (1 : Matrix (Fin n) (Fin n) R)) 1 =
      (n : R) • A := by
  rw [tensor4ContractRight_matModePairProd, matInner_one_self, Fintype.card_fin]

/-- Rectangular `(3, 4)` contraction $(A \times I_n) I_n = n A$. -/
theorem tensor4MulMat_matTensorProd_one {α β R : Type*} [CommSemiring R] (n : ℕ)
    (A : Matrix α β R) :
    tensor4MulMat (matTensorProd A (1 : Matrix (Fin n) (Fin n) R)) 1 = (n : R) • A := by
  rw [tensor4MulMat_matTensorProd, matInner_one_self, Fintype.card_fin]

/-- Rectangular `(2, 4)` contraction $(A \times_c I_n) \times_{(2,4)} I_n = n A$. -/
theorem tensor4Contract24_matCrossProd_one {α β R : Type*} [CommSemiring R] (n : ℕ)
    (A : Matrix α β R) :
    tensor4Contract24 (matCrossProd A (1 : Matrix (Fin n) (Fin n) R)) 1 = (n : R) • A := by
  rw [tensor4Contract24_matCrossProd, matInner_one_self, Fintype.card_fin]

/-- Contraction $(I_m \times I_n) A = \mathrm{Tr}(A) I_m$ for any $A \in R^{n \times n}$. -/
theorem tensor4MulMat_matTensorProd_one_one {R : Type*} [CommSemiring R] (m : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    tensor4MulMat
      (matTensorProd (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin n) (Fin n) R)) A =
      A.trace • (1 : Matrix (Fin m) (Fin m) R) := by
  rw [tensor4MulMat_matTensorProd, matInner_one_left]

/-- Left identity property $A (I_\alpha \times_c I_\beta) = A$ of the cross product of identity
matrices. -/
@[simp, grind =]
theorem matMulTensor4_matCrossProd_one {α β R : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Semiring R] (A : Matrix α β R) :
    matMulTensor4 A (matCrossProd (1 : Matrix α α R) (1 : Matrix β β R)) = A := by
  ext i j; simp [Matrix.one_apply]

/-- Right identity property $(I_\alpha \times_c I_\beta) A = A$ of the cross product of identity
matrices. -/
@[simp, grind =]
theorem tensor4MulMat_matCrossProd_one {α β R : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Semiring R] (A : Matrix α β R) :
    tensor4MulMat (matCrossProd (1 : Matrix α α R) (1 : Matrix β β R)) A = A := by
  ext i j; simp [Matrix.one_apply]

/-- Left identity property $A (I_m \times_c I_n) = A$ on `Fin m × Fin n`. -/
theorem matMulTensor4_matCrossProd_one_one {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    matMulTensor4 A
      (matCrossProd (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin n) (Fin n) R)) = A :=
  matMulTensor4_matCrossProd_one A

/-- Right identity property $(I_m \times_c I_n) A = A$ on `Fin m × Fin n`. -/
theorem tensor4MulMat_matCrossProd_one_one {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    tensor4MulMat
      (matCrossProd (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin n) (Fin n) R)) A = A :=
  tensor4MulMat_matCrossProd_one A

/-- Left transposition property $A^\top (I_n \times_{(2,3)} I_m) = A$ for $A \in R^{m \times n}$. -/
theorem matMulTensor4_transpose_matProd23_one_one {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    matMulTensor4 Aᵀ
      (matProd23 (1 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin m) (Fin m) R)) = A := by
  ext i j; simp [Matrix.one_apply]

/-- Right commutation property $\mathcal{K}_{m,n} A^\top = A$ for $A \in R^{m \times n}$. -/
theorem tensor4MulMat_commutationTensor_transpose {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    tensor4MulMat (commutationTensor m n) Aᵀ = A := by
  ext i j; simp [commutationTensor, Matrix.one_apply]

/-! ### Matrix derivatives, chain rules, powers, determinant, trace, and inverse -/

/-- Continuous linear map extracting the `(i, j)` entry of a real matrix equipped with the
Frobenius norm. -/
private noncomputable def matEntryCLM {α β : Type*} [Fintype α] [Fintype β] (i : α) (j : β) :
    Matrix α β ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [Real.norm_eq_abs, one_mul]
      exact Matrix.norm_apply_le_frobenius_norm M i j)

@[simp]
private theorem matEntryCLM_apply {α β : Type*} [Fintype α] [Fintype β] (i : α) (j : β)
    (M : Matrix α β ℝ) :
    matEntryCLM i j M = M i j := rfl

private theorem matrix_eq_sum_smul_single {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α β ℝ) :
    M = ∑ i : α, ∑ j : β, M i j • Matrix.single i j (1 : ℝ) := by
  ext a b
  rw [Matrix.sum_apply]
  simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [Matrix.single]
    · intro j _ hjb; rw [Matrix.single, Matrix.of_apply]; split_ifs with h
      · exact absurd h.2 hjb
      · exact mul_zero _
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.single, Matrix.of_apply]; split_ifs with h
    · exact absurd h.1 hia
    · exact mul_zero _
  · intro ha; exact absurd (Finset.mem_univ a) ha

private theorem differentiableAt_matrix_iff {E α β : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite α] [Finite β] {Y : E → Matrix α β ℝ} {x : E} :
    DifferentiableAt ℝ Y x ↔ ∀ i j, DifferentiableAt ℝ (fun w ↦ Y w i j) x := by
  classical
  cases nonempty_fintype α; cases nonempty_fintype β
  constructor
  · intro hY i j; exact (matEntryCLM i j).differentiableAt.comp x hY
  · intro h
    have hsum : DifferentiableAt ℝ
        (fun w ↦ ∑ i : α, ∑ j : β, Y w i j • Matrix.single i j (1 : ℝ)) x :=
      DifferentiableAt.fun_sum fun i _ ↦
        DifferentiableAt.fun_sum fun j _ ↦ (h i j).smul_const (Matrix.single i j (1 : ℝ))
    simpa only [← matrix_eq_sum_smul_single] using hsum

private theorem fderiv_matrix_entry {E α β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite α] [Finite β] {Y : E → Matrix α β ℝ} {x : E} (hY : DifferentiableAt ℝ Y x)
    (v : E) (i : α) (j : β) :
    fderiv ℝ (fun w ↦ Y w i j) x v = (fderiv ℝ Y x v) i j := by
  cases nonempty_fintype α; cases nonempty_fintype β
  have h1 := DFunLike.congr_fun (fderiv_comp x (matEntryCLM i j).differentiableAt hY) v
  have h2 : (fderiv ℝ (matEntryCLM i j) (Y x)) (fderiv ℝ Y x v) = (fderiv ℝ Y x v) i j :=
    DFunLike.congr_fun (matEntryCLM i j).fderiv (fderiv ℝ Y x v)
  exact h1.trans h2

/-- Tensor-valued derivative $\frac{dY}{dX}$ of a matrix function
`Y : Matrix α₁ α₂ ℝ → Matrix β₁ β₂ ℝ` at `X`, whose `(i₁, i₂, i₃, i₄)` entry is the partial
derivative of `Y_{i₃ i₄}` along the basis matrix `Matrix.single i₁ i₂ 1`. -/
noncomputable def matDeriv {α₁ α₂ β₁ β₂ : Type*} [DecidableEq α₁] [DecidableEq α₂]
    (Y : Matrix α₁ α₂ ℝ → Matrix β₁ β₂ ℝ) (X : Matrix α₁ α₂ ℝ) : Tensor4 α₁ α₂ β₁ β₂ ℝ :=
  fun i₁ i₂ i₃ i₄ ↦ fderiv ℝ (fun M ↦ Y M i₃ i₄) X (Matrix.single i₁ i₂ 1)

theorem matDeriv_def {α₁ α₂ β₁ β₂ : Type*} [DecidableEq α₁] [DecidableEq α₂]
    (Y : Matrix α₁ α₂ ℝ → Matrix β₁ β₂ ℝ) (X : Matrix α₁ α₂ ℝ) :
    matDeriv Y X =
      fun i₁ i₂ i₃ i₄ ↦ fderiv ℝ (fun M ↦ Y M i₃ i₄) X (Matrix.single i₁ i₂ 1) := by rfl

@[simp, grind =]
theorem matDeriv_apply {α₁ α₂ β₁ β₂ : Type*} [DecidableEq α₁] [DecidableEq α₂]
    (Y : Matrix α₁ α₂ ℝ → Matrix β₁ β₂ ℝ) (X : Matrix α₁ α₂ ℝ)
    (i₁ : α₁) (i₂ : α₂) (i₃ : β₁) (i₄ : β₂) :
    matDeriv Y X i₁ i₂ i₃ i₄ = fderiv ℝ (fun M ↦ Y M i₃ i₄) X (Matrix.single i₁ i₂ 1) := by rfl

/-- Matrix-valued derivative $\frac{df}{dX}$ of a scalar function `f : Matrix α₁ α₂ ℝ → ℝ` at `X`,
whose `(i, j)` entry is the partial derivative of `f` along `Matrix.single i j 1`. -/
noncomputable def matScalarDeriv {α₁ α₂ : Type*} [DecidableEq α₁] [DecidableEq α₂]
    (f : Matrix α₁ α₂ ℝ → ℝ) (X : Matrix α₁ α₂ ℝ) : Matrix α₁ α₂ ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ f X (Matrix.single i j 1)

theorem matScalarDeriv_def {α₁ α₂ : Type*} [DecidableEq α₁] [DecidableEq α₂]
    (f : Matrix α₁ α₂ ℝ → ℝ) (X : Matrix α₁ α₂ ℝ) :
    matScalarDeriv f X = Matrix.of fun i j ↦ fderiv ℝ f X (Matrix.single i j 1) := by rfl

@[simp, grind =]
theorem matScalarDeriv_apply {α₁ α₂ : Type*} [DecidableEq α₁] [DecidableEq α₂]
    (f : Matrix α₁ α₂ ℝ → ℝ) (X : Matrix α₁ α₂ ℝ) (i : α₁) (j : α₂) :
    matScalarDeriv f X i j = fderiv ℝ f X (Matrix.single i j 1) := by rfl

/-- Norm-independent coordinate line-derivative characterization of `fderiv` along
`Matrix.single i₁ i₂ 1`. -/
theorem fderiv_single_eq_deriv {α₁ α₂ E : Type*} [Finite α₁] [Finite α₂]
    [DecidableEq α₁] [DecidableEq α₂] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Matrix α₁ α₂ ℝ → E} {X : Matrix α₁ α₂ ℝ}
    (hg : DifferentiableAt ℝ g X) (i₁ : α₁) (i₂ : α₂) :
    fderiv ℝ g X (Matrix.single i₁ i₂ 1) =
      deriv (fun t : ℝ ↦ g (X + t • Matrix.single i₁ i₂ 1)) 0 := by
  cases nonempty_fintype α₁; cases nonempty_fintype α₂
  have hline : HasDerivAt (fun t : ℝ ↦ X + t • Matrix.single i₁ i₂ (1 : ℝ))
      ((1 : ℝ) • Matrix.single i₁ i₂ 1) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const (Matrix.single i₁ i₂ (1 : ℝ))).const_add X
  rw [one_smul] at hline
  have hg' : HasFDerivAt g (fderiv ℝ g X) (X + (0 : ℝ) • Matrix.single i₁ i₂ 1) := by
    simpa using hg.hasFDerivAt
  exact (hg'.comp_hasDerivAt (0 : ℝ) hline).deriv.symm

/-- Norm-independent coordinate line-derivative characterization of `matDeriv`. -/
theorem matDeriv_apply_eq_deriv {α₁ α₂ β₁ β₂ : Type*} [Finite α₁] [Finite α₂]
    [DecidableEq α₁] [DecidableEq α₂] {Y : Matrix α₁ α₂ ℝ → Matrix β₁ β₂ ℝ} {X : Matrix α₁ α₂ ℝ}
    (i₁ : α₁) (i₂ : α₂) (i₃ : β₁) (i₄ : β₂)
    (hY : DifferentiableAt ℝ (fun M ↦ Y M i₃ i₄) X) :
    matDeriv Y X i₁ i₂ i₃ i₄ =
      deriv (fun t : ℝ ↦ Y (X + t • Matrix.single i₁ i₂ 1) i₃ i₄) 0 :=
  fderiv_single_eq_deriv hY i₁ i₂

/-- Norm-independent coordinate line-derivative characterization of `matScalarDeriv`. -/
theorem matScalarDeriv_apply_eq_deriv {α₁ α₂ : Type*} [Finite α₁] [Finite α₂]
    [DecidableEq α₁] [DecidableEq α₂] {f : Matrix α₁ α₂ ℝ → ℝ} {X : Matrix α₁ α₂ ℝ}
    (hf : DifferentiableAt ℝ f X) (i : α₁) (j : α₂) :
    matScalarDeriv f X i j = deriv (fun t : ℝ ↦ f (X + t • Matrix.single i j 1)) 0 :=
  fderiv_single_eq_deriv hf i j

/-- Directional differential identity $dY(dX) = dX \cdot \frac{dY}{dX}$. -/
theorem fderiv_eq_matMulTensor4_matDeriv {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂] [Finite β₁] [Finite β₂]
    {Y : Matrix α₁ α₂ ℝ → Matrix β₁ β₂ ℝ} {X : Matrix α₁ α₂ ℝ}
    (hY : DifferentiableAt ℝ Y X) (dX : Matrix α₁ α₂ ℝ) :
    fderiv ℝ Y X dX = matMulTensor4 dX (matDeriv Y X) := by
  cases nonempty_fintype β₁; cases nonempty_fintype β₂
  ext i₃ i₄
  refine (fderiv_matrix_entry hY dX i₃ i₄).symm.trans ?_
  let L : Matrix α₁ α₂ ℝ →L[ℝ] ℝ := fderiv ℝ (matEntryCLM i₃ i₄ ∘ Y) X
  change L dX = matMulTensor4 dX (matDeriv Y X) i₃ i₄
  rw [matMulTensor4_apply]
  conv_lhs => rw [matrix_eq_sum_smul_single dX]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by rw [matDeriv_apply]; rfl

/-- Chain rule $\frac{d(Z \circ Y)}{dX} = \frac{dY}{dX} \frac{dZ}{dY}$ for differentiable matrix
maps. -/
theorem matDeriv_comp {α₁ α₂ β₁ β₂ γ₁ γ₂ : Type*}
    [Finite α₁] [Finite α₂] [DecidableEq α₁] [DecidableEq α₂]
    [Fintype β₁] [Fintype β₂] [DecidableEq β₁] [DecidableEq β₂] [Finite γ₁] [Finite γ₂]
    {Y : Matrix α₁ α₂ ℝ → Matrix β₁ β₂ ℝ} {Z : Matrix β₁ β₂ ℝ → Matrix γ₁ γ₂ ℝ}
    {X : Matrix α₁ α₂ ℝ} (hY : DifferentiableAt ℝ Y X) (hZ : DifferentiableAt ℝ Z (Y X)) :
    matDeriv (Z ∘ Y) X = tensor4Comp (matDeriv Y X) (matDeriv Z (Y X)) := by
  cases nonempty_fintype α₁; cases nonempty_fintype α₂
  cases nonempty_fintype γ₁; cases nonempty_fintype γ₂
  ext i₁ i₂ i₃ i₄
  let v := Matrix.single i₁ i₂ (1 : ℝ)
  have hZY : DifferentiableAt ℝ (Z ∘ Y) X := hZ.comp X hY
  have h1 : matDeriv (Z ∘ Y) X i₁ i₂ i₃ i₄ = (fderiv ℝ (Z ∘ Y) X v) i₃ i₄ := by
    rw [matDeriv_apply]; exact fderiv_matrix_entry hZY v i₃ i₄
  have h2 : fderiv ℝ (Z ∘ Y) X v = matMulTensor4 (fderiv ℝ Y X v) (matDeriv Z (Y X)) :=
    (DFunLike.congr_fun (fderiv_comp X hZ hY) v).trans
      (fderiv_eq_matMulTensor4_matDeriv hZ (fderiv ℝ Y X v))
  refine h1.trans ((congr_fun (congr_fun h2 i₃) i₄).trans ?_)
  rw [matMulTensor4_apply, tensor4Comp_apply]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  have h3 : (fderiv ℝ Y X v) j₁ j₂ = matDeriv Y X i₁ i₂ j₁ j₂ := by
    rw [matDeriv_apply]; exact (fderiv_matrix_entry hY v j₁ j₂).symm
  exact congr_arg (· * matDeriv Z (Y X) j₁ j₂ i₃ i₄) h3

/-- Multivariable matrix chain rule for `Z : (Fin r → Matrix β₁ β₂ ℝ) → Matrix γ₁ γ₂ ℝ` composed
with differentiable matrix maps `Y : Fin r → Matrix α₁ α₂ ℝ → Matrix β₁ β₂ ℝ`. -/
theorem matDeriv_comp_pi {r : ℕ} {α₁ α₂ β₁ β₂ γ₁ γ₂ : Type*}
    [Finite α₁] [Finite α₂] [DecidableEq α₁] [DecidableEq α₂]
    [Fintype β₁] [Fintype β₂] [DecidableEq β₁] [DecidableEq β₂] [Finite γ₁] [Finite γ₂]
    {Z : (Fin r → Matrix β₁ β₂ ℝ) → Matrix γ₁ γ₂ ℝ}
    {Y : Fin r → Matrix α₁ α₂ ℝ → Matrix β₁ β₂ ℝ} {X : Matrix α₁ α₂ ℝ}
    (hZ : DifferentiableAt ℝ Z (fun k ↦ Y k X)) (hY : ∀ k, DifferentiableAt ℝ (Y k) X) :
    matDeriv (fun M ↦ Z (fun k ↦ Y k M)) X =
      ∑ k : Fin r, tensor4Comp (matDeriv (Y k) X)
        (fun j₁ j₂ i₃ i₄ ↦ fderiv ℝ (fun W ↦ Z W i₃ i₄) (fun l ↦ Y l X)
          (Pi.single k (Matrix.single j₁ j₂ 1))) := by
  cases nonempty_fintype α₁; cases nonempty_fintype α₂
  cases nonempty_fintype γ₁; cases nonempty_fintype γ₂
  ext i₁ i₂ i₃ i₄
  let Φ : Matrix α₁ α₂ ℝ → (Fin r → Matrix β₁ β₂ ℝ) := fun M k ↦ Y k M
  let g : (Fin r → Matrix β₁ β₂ ℝ) → ℝ := matEntryCLM i₃ i₄ ∘ Z
  have hΦ : DifferentiableAt ℝ Φ X := differentiableAt_pi.mpr hY
  have hg : DifferentiableAt ℝ g (Φ X) := (matEntryCLM i₃ i₄).differentiableAt.comp (Φ X) hZ
  let V : Fin r → Matrix β₁ β₂ ℝ := fderiv ℝ Φ X (Matrix.single i₁ i₂ 1)
  have hcomp : matDeriv (fun M ↦ Z (fun k ↦ Y k M)) X i₁ i₂ i₃ i₄ = fderiv ℝ g (Φ X) V := by
    rw [matDeriv_apply]
    exact DFunLike.congr_fun (fderiv_comp X hg hΦ) (Matrix.single i₁ i₂ 1)
  have hV : V = ∑ k : Fin r, ∑ j₁ : β₁, ∑ j₂ : β₂,
      V k j₁ j₂ • Pi.single k (Matrix.single j₁ j₂ 1) := by
    ext l a b
    rw [Finset.sum_apply]; simp_rw [Finset.sum_apply]; rw [Finset.sum_eq_single l]
    · simp_rw [Pi.smul_apply, Pi.single_eq_same]
      have := congr_fun (congr_fun (matrix_eq_sum_smul_single (V l)) a) b
      simpa only [Matrix.sum_apply] using this
    · intro k _ hkl
      refine Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ ?_
      simp [Pi.single_eq_of_ne (Ne.symm hkl)]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  have hlin : fderiv ℝ g (Φ X) V = ∑ k : Fin r, ∑ j₁ : β₁, ∑ j₂ : β₂,
      V k j₁ j₂ * fderiv ℝ g (Φ X) (Pi.single k (Matrix.single j₁ j₂ 1)) := by
    conv_lhs => rw [hV]
    simp only [map_sum, map_smul, smul_eq_mul]
  refine hcomp.trans (hlin.trans ?_)
  change _ = (∑ k : Fin r, tensor4Comp (matDeriv (Y k) X)
    (fun j₁ j₂ i₃' i₄' ↦ fderiv ℝ (matEntryCLM i₃' i₄' ∘ Z) (Φ X)
      (Pi.single k (Matrix.single j₁ j₂ 1)))) i₁ i₂ i₃ i₄
  simp only [Finset.sum_apply, tensor4Comp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
    Finset.sum_congr rfl fun j₂ _ ↦ ?_
  have hVk : V k = fderiv ℝ (Y k) X (Matrix.single i₁ i₂ 1) :=
    congr_fun (DFunLike.congr_fun (fderiv_pi hY) (Matrix.single i₁ i₂ 1)) k
  have hent : (V k) j₁ j₂ = matDeriv (Y k) X i₁ i₂ j₁ j₂ := by
    rw [hVk, matDeriv_apply]; exact (fderiv_matrix_entry (hY k) (Matrix.single i₁ i₂ 1) j₁ j₂).symm
  exact congr_arg (· * fderiv ℝ g (Φ X) (Pi.single k (Matrix.single j₁ j₂ 1))) hent

/-- Three-step directional differential chain rule
$dU = dX \cdot \left(\frac{dY}{dX} \frac{dZ}{dY} \frac{dU}{dZ}\right)$. -/
theorem fderiv_comp₃_eq_matMulTensor4_tensor4Comp {α₁ α₂ β₁ β₂ γ₁ γ₂ δ₁ δ₂ : Type*}
    [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂]
    [Fintype β₁] [Fintype β₂] [DecidableEq β₁] [DecidableEq β₂]
    [Fintype γ₁] [Fintype γ₂] [DecidableEq γ₁] [DecidableEq γ₂] [Finite δ₁] [Finite δ₂]
    {Y : Matrix α₁ α₂ ℝ → Matrix β₁ β₂ ℝ} {Z : Matrix β₁ β₂ ℝ → Matrix γ₁ γ₂ ℝ}
    {U : Matrix γ₁ γ₂ ℝ → Matrix δ₁ δ₂ ℝ} {X dX : Matrix α₁ α₂ ℝ}
    (hY : DifferentiableAt ℝ Y X) (hZ : DifferentiableAt ℝ Z (Y X))
    (hU : DifferentiableAt ℝ U (Z (Y X))) :
    fderiv ℝ (U ∘ Z ∘ Y) X dX =
      matMulTensor4 dX
        (tensor4Comp (matDeriv Y X) (tensor4Comp (matDeriv Z (Y X)) (matDeriv U (Z (Y X))))) := by
  cases nonempty_fintype δ₁; cases nonempty_fintype δ₂
  have hZY : DifferentiableAt ℝ (Z ∘ Y) X := hZ.comp X hY
  have hUZY : DifferentiableAt ℝ (U ∘ Z ∘ Y) X := hU.comp X hZY
  rw [fderiv_eq_matMulTensor4_matDeriv hUZY dX]
  change matMulTensor4 dX (matDeriv (U ∘ (Z ∘ Y)) X) = _
  rw [matDeriv_comp hZY hU, matDeriv_comp hY hZ, tensor4Comp_assoc]; rfl

/-- Iterated left-contraction form of the three-step differential chain rule
$dU = (((dX \cdot \frac{dY}{dX}) \cdot \frac{dZ}{dY}) \cdot \frac{dU}{dZ})$. -/
theorem fderiv_comp₃_eq_iterated_matMulTensor4 {α₁ α₂ β₁ β₂ γ₁ γ₂ δ₁ δ₂ : Type*}
    [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂]
    [Fintype β₁] [Fintype β₂] [DecidableEq β₁] [DecidableEq β₂]
    [Fintype γ₁] [Fintype γ₂] [DecidableEq γ₁] [DecidableEq γ₂] [Finite δ₁] [Finite δ₂]
    {Y : Matrix α₁ α₂ ℝ → Matrix β₁ β₂ ℝ} {Z : Matrix β₁ β₂ ℝ → Matrix γ₁ γ₂ ℝ}
    {U : Matrix γ₁ γ₂ ℝ → Matrix δ₁ δ₂ ℝ} {X dX : Matrix α₁ α₂ ℝ}
    (hY : DifferentiableAt ℝ Y X) (hZ : DifferentiableAt ℝ Z (Y X))
    (hU : DifferentiableAt ℝ U (Z (Y X))) :
    fderiv ℝ (U ∘ Z ∘ Y) X dX =
      matMulTensor4
        (matMulTensor4 (matMulTensor4 dX (matDeriv Y X)) (matDeriv Z (Y X)))
        (matDeriv U (Z (Y X))) := by
  rw [fderiv_comp₃_eq_matMulTensor4_tensor4Comp hY hZ hU, matMulTensor4_tensor4Comp,
    matMulTensor4_tensor4Comp]

/-- Derivative of the identity matrix map: $\frac{dX}{dX} = I_{\alpha_1} \times_c I_{\alpha_2}$. -/
@[simp, grind =]
theorem matDeriv_id {α₁ α₂ : Type*} [Finite α₁] [Finite α₂]
    [DecidableEq α₁] [DecidableEq α₂] (X : Matrix α₁ α₂ ℝ) :
    matDeriv (id : Matrix α₁ α₂ ℝ → Matrix α₁ α₂ ℝ) X = matCrossProd 1 1 := by
  cases nonempty_fintype α₁; cases nonempty_fintype α₂
  ext i₁ i₂ i₃ i₄; rw [matDeriv_apply]
  change fderiv ℝ (matEntryCLM i₃ i₄) X (Matrix.single i₁ i₂ 1) = _
  rw [(matEntryCLM i₃ i₄).fderiv]
  by_cases h₁ : i₁ = i₃ <;> by_cases h₂ : i₂ = i₄ <;> simp [Matrix.single, h₁, h₂]

/-- Derivative of matrix transposition on general finite index types:
$\frac{dX^\top}{dX} = I_{\alpha_1} \times_{(2,3)} I_{\alpha_2}$. -/
theorem matDeriv_transpose_eq_matProd23 {α₁ α₂ : Type*} [Finite α₁] [Finite α₂]
    [DecidableEq α₁] [DecidableEq α₂] (X : Matrix α₁ α₂ ℝ) :
    matDeriv (Matrix.transpose : Matrix α₁ α₂ ℝ → Matrix α₂ α₁ ℝ) X = matProd23 1 1 := by
  cases nonempty_fintype α₁; cases nonempty_fintype α₂
  ext i₁ i₂ i₃ i₄; rw [matDeriv_apply]
  change fderiv ℝ (matEntryCLM i₄ i₃) X (Matrix.single i₁ i₂ 1) = _
  rw [(matEntryCLM i₄ i₃).fderiv]
  by_cases h₁ : i₁ = i₄ <;> by_cases h₂ : i₂ = i₃ <;> simp [Matrix.single, h₁, h₂]

/-- Derivative of matrix transposition on `Fin m × Fin n`:
$\frac{dX^\top}{dX} = I_m \times_{(2,3)} I_n = \mathcal{K}_{m,n}$. -/
@[simp, grind =]
theorem matDeriv_transpose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    matDeriv Matrix.transpose X = commutationTensor m n :=
  matDeriv_transpose_eq_matProd23 X

private theorem differentiableAt_matrix_mul {E β₁ κ β₂ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite β₁] [Fintype κ] [Finite β₂]
    {Y : E → Matrix β₁ κ ℝ} {Z : E → Matrix κ β₂ ℝ} {x : E}
    (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x) :
    DifferentiableAt ℝ (fun w ↦ Y w * Z w) x := by
  cases nonempty_fintype β₁; cases nonempty_fintype β₂
  rw [differentiableAt_matrix_iff]; intro i j; simp only [Matrix.mul_apply]
  refine DifferentiableAt.fun_sum fun k _ ↦ ?_
  have hy : DifferentiableAt ℝ (fun w ↦ Y w i k) x := (matEntryCLM i k).differentiableAt.comp x hY
  have hz : DifferentiableAt ℝ (fun w ↦ Z w k j) x := (matEntryCLM k j).differentiableAt.comp x hZ
  exact hy.mul hz

private theorem differentiableAt_matrix_pow {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (X : Matrix α α ℝ) :
    DifferentiableAt ℝ (fun M : Matrix α α ℝ ↦ M ^ k) X := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ]; exact differentiableAt_matrix_mul ih differentiableAt_fun_id

/-- Product rule for matrix derivatives:
$\frac{d(YZ)}{dX} = \frac{dY}{dX} \times_4 Z + \frac{dZ}{dX} \times_3 Y^\top$. -/
theorem matDeriv_mul {α₁ α₂ β₁ κ β₂ : Type*}
    [Finite α₁] [Finite α₂] [DecidableEq α₁] [DecidableEq α₂]
    [Finite β₁] [Fintype κ] [Finite β₂]
    {Y : Matrix α₁ α₂ ℝ → Matrix β₁ κ ℝ} {Z : Matrix α₁ α₂ ℝ → Matrix κ β₂ ℝ}
    {X : Matrix α₁ α₂ ℝ} (hY : DifferentiableAt ℝ Y X) (hZ : DifferentiableAt ℝ Z X) :
    matDeriv (fun M ↦ Y M * Z M) X =
      tensor4Mode4 (matDeriv Y X) (Z X) + tensor4Mode3 (matDeriv Z X) (Y X)ᵀ := by
  cases nonempty_fintype α₁; cases nonempty_fintype α₂
  cases nonempty_fintype β₁; cases nonempty_fintype β₂
  ext i₁ i₂ i₃ i₄
  let y : κ → Matrix α₁ α₂ ℝ → ℝ := fun k ↦ matEntryCLM i₃ k ∘ Y
  let z : κ → Matrix α₁ α₂ ℝ → ℝ := fun k ↦ matEntryCLM k i₄ ∘ Z
  have hf : ∀ k : κ, HasFDerivAt (fun M ↦ y k M * z k M)
      (y k X • fderiv ℝ (z k) X + z k X • fderiv ℝ (y k) X) X := by
    intro k
    have hyk : DifferentiableAt ℝ (y k) X := (matEntryCLM i₃ k).differentiableAt.comp X hY
    have hzk : DifferentiableAt ℝ (z k) X := (matEntryCLM k i₄).differentiableAt.comp X hZ
    exact hyk.hasFDerivAt.mul hzk.hasFDerivAt
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hf k).fderiv
  have h1 : matDeriv (fun M ↦ Y M * Z M) X i₁ i₂ i₃ i₄ =
      (∑ k : κ, (y k X • fderiv ℝ (z k) X + z k X • fderiv ℝ (y k) X))
        (Matrix.single i₁ i₂ 1) := by
    rw [matDeriv_apply]
    exact DFunLike.congr_fun hsum (Matrix.single i₁ i₂ 1)
  have h2 : (tensor4Mode4 (matDeriv Y X) (Z X) + tensor4Mode3 (matDeriv Z X) (Y X)ᵀ)
      i₁ i₂ i₃ i₄ =
      (∑ k : κ, fderiv ℝ (y k) X (Matrix.single i₁ i₂ 1) * z k X) +
        (∑ k : κ, fderiv ℝ (z k) X (Matrix.single i₁ i₂ 1) * y k X) := by
    change tensor4Mode4 (matDeriv Y X) (Z X) i₁ i₂ i₃ i₄ +
      tensor4Mode3 (matDeriv Z X) (Y X)ᵀ i₁ i₂ i₃ i₄ = _
    rw [tensor4Mode4_apply, tensor4Mode3_apply]
    congr 1
  refine (h1.trans ?_).trans h2.symm
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Derivative of the matrix square:
$\frac{dX^2}{dX} = I_n \times_c X + X^\top \times_c I_n$. -/
theorem matDeriv_sq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    matDeriv (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M ^ 2) X =
      matCrossProd 1 X + matCrossProd Xᵀ 1 := by
  have hsq : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M ^ 2) = fun M ↦ M * M := by ext M i j; simp [sq]
  rw [hsq, matDeriv_mul differentiableAt_fun_id differentiableAt_fun_id]
  change tensor4Mode4 (matDeriv id X) X + tensor4Mode3 (matDeriv id X) Xᵀ = _; simp

/-- Derivative of the $k$-th matrix power for all $k \in \mathbb{N}$:
$\frac{dX^k}{dX} = \sum_{p=0}^{k-1} (X^\top)^p \times_c X^{k-1-p}$. -/
theorem matDeriv_pow {n : ℕ} (k : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    matDeriv (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M ^ k) X =
      ∑ p ∈ Finset.range k, matCrossProd ((Xᵀ) ^ p) (X ^ (k - 1 - p)) := by
  induction k with
  | zero => ext i₁ i₂ i₃ i₄; simp [matDeriv_apply]
  | succ k ih =>
    have hpow : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M ^ (k + 1)) = fun M ↦ M ^ k * M := by
      ext M i j; simp [pow_succ]
    rw [hpow, matDeriv_mul (differentiableAt_matrix_pow k X) differentiableAt_fun_id, ih]
    change tensor4Mode4 (∑ p ∈ Finset.range k, matCrossProd ((Xᵀ) ^ p) (X ^ (k - 1 - p))) X +
        tensor4Mode3 (matDeriv id X) ((X ^ k)ᵀ) = _
    rw [tensor4Mode4_sum, matDeriv_id, tensor4Mode3_matCrossProd, Matrix.one_mul,
      Matrix.transpose_pow, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero]
    congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_range] at hp
    have hsub : k - 1 - p + 1 = k - p := by omega
    rw [tensor4Mode4_matCrossProd, ← pow_succ, hsub]

/-- Derivative of two-sided constant matrix multiplication:
$\frac{d(AXB)}{dX} = A^\top \times_c B$. -/
theorem matDeriv_const_mul_mul_const {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₂] [DecidableEq α₂] [Fintype β₂] [DecidableEq β₂]
    (A : Matrix α₁ α₂ ℝ) (B : Matrix β₂ β₁ ℝ) (X : Matrix α₂ β₂ ℝ) :
    matDeriv (fun M : Matrix α₂ β₂ ℝ ↦ A * M * B) X = matCrossProd Aᵀ B := by
  ext i₁ i₂ i₃ i₄
  let L : Matrix α₂ β₂ ℝ →L[ℝ] ℝ :=
    ∑ k : α₂, ∑ l : β₂, (A i₃ k * B l i₄) • matEntryCLM k l
  have hfun : (fun M : Matrix α₂ β₂ ℝ ↦ (A * M * B) i₃ i₄) = ⇑L := by
    ext M
    simp only [L, Matrix.mul_apply, sum_apply, smul_apply, matEntryCLM_apply, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hfd : matDeriv (fun M : Matrix α₂ β₂ ℝ ↦ A * M * B) X i₁ i₂ i₃ i₄ =
      fderiv ℝ (⇑L) X (Matrix.single i₁ i₂ 1) := by
    rw [matDeriv_apply]
    exact DFunLike.congr_fun (congr_arg (fun f ↦ fderiv ℝ f X) hfun) (Matrix.single i₁ i₂ 1)
  refine hfd.trans ?_
  rw [L.fderiv]
  simp only [L, sum_apply, smul_apply, matEntryCLM_apply, smul_eq_mul, matCrossProd_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_eq_single i₁]
  · rw [Finset.sum_eq_single i₂]
    · simp [Matrix.single]
    · intro l _ hli₂; rw [Matrix.single, Matrix.of_apply]; split_ifs with h
      · exact absurd h.2.symm hli₂
      · exact mul_zero _
    · intro hi₂; exact absurd (Finset.mem_univ i₂) hi₂
  · intro k _ hki₁
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [Matrix.single, Matrix.of_apply]; split_ifs with h
    · exact absurd h.1.symm hki₁
    · exact mul_zero _
  · intro hi₁; exact absurd (Finset.mem_univ i₁) hi₁

private theorem differentiable_det {α : Type*} [Fintype α] [DecidableEq α] :
    Differentiable ℝ (Matrix.det : Matrix α α ℝ → ℝ) := by
  intro X
  have hdet : (Matrix.det : Matrix α α ℝ → ℝ) =
      fun M ↦ ∑ σ : Equiv.Perm α, (Equiv.Perm.sign σ : ℝ) * ∏ i : α, M (σ i) i := by
    ext M; simp [Matrix.det_apply']
  rw [hdet]
  refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul ?_ _
  have hprod := HasFDerivAt.finsetProd (u := Finset.univ) (x := X)
    fun i _ ↦ (matEntryCLM (σ i) i).hasFDerivAt
  exact hprod.differentiableAt

private theorem det_add_smul_single {α : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix α α ℝ) (i j : α) (t : ℝ) :
    (X + t • Matrix.single i j 1).det = X.det + t * X.adjugate j i := by
  rw [Matrix.det_eq_sum_mul_adjugate_row (X + t • Matrix.single i j 1) i]
  have hadj : ∀ k : α, (X + t • Matrix.single i j 1).adjugate k i = X.adjugate k i := by
    intro k; rw [Matrix.adjugate_apply, Matrix.adjugate_apply]; congr 1; ext r c
    by_cases hri : r = i
    · subst hri; simp
    · rw [Matrix.updateRow_ne hri, Matrix.updateRow_ne hri, Matrix.add_apply, Matrix.smul_apply,
        Matrix.single, Matrix.of_apply]
      split_ifs with h
      · exact absurd h.1.symm hri
      · rw [smul_zero, add_zero]
  simp_rw [hadj, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, ← Matrix.det_eq_sum_mul_adjugate_row X i]
  congr 1; simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
  rw [Finset.sum_eq_single j]
  · simp [Matrix.single]
  · intro k _ hkj; rw [Matrix.single, Matrix.of_apply]; split_ifs with h
    · exact absurd h.2.symm hkj
    · exact zero_mul _
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Cofactor derivative of the determinant for any square real matrix:
$\frac{d(\det X)}{dX} = (\mathrm{adj}(X))^\top$. -/
theorem matScalarDeriv_det {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    matScalarDeriv Matrix.det X = (Matrix.adjugate X)ᵀ := by
  ext i j
  rw [matScalarDeriv_apply_eq_deriv (differentiable_det X) i j]
  simp_rw [det_add_smul_single X i j]
  have hd : HasDerivAt (fun t : ℝ ↦ X.det + t * X.adjugate j i) (X.adjugate j i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (X.adjugate j i)).const_add X.det
  rw [hd.deriv, Matrix.transpose_apply]

/-- Derivative of the determinant of an invertible square real matrix:
$\frac{d(\det X)}{dX} = \det(X) X^{-\top}$. -/
theorem matScalarDeriv_det_of_isUnit {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsUnit X.det) :
    matScalarDeriv Matrix.det X = X.det • (X⁻¹)ᵀ := by
  have hne : X.det ≠ 0 := isUnit_iff_ne_zero.mp hX
  rw [matScalarDeriv_det, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.transpose_smul,
    smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- Derivative of the matrix trace: $\frac{d(\mathrm{Tr}(X))}{dX} = I_n$. -/
@[simp, grind =]
theorem matScalarDeriv_trace {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    matScalarDeriv Matrix.trace X = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  have htr : (Matrix.trace : Matrix (Fin n) (Fin n) ℝ → ℝ) =
      ⇑(∑ k : Fin n, matEntryCLM k k) := by ext M; simp [Matrix.trace]
  rw [matScalarDeriv_apply, htr, ContinuousLinearMap.fderiv, sum_apply, Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij; simp [Matrix.single]
    · simp [Matrix.single, Ne.symm hij, hij]
  · intro k _ hki; rw [matEntryCLM_apply, Matrix.single, Matrix.of_apply]; split_ifs with h
    · exact absurd h.1.symm hki
    · rfl
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Fréchet derivative of matrix inversion at an invertible real matrix `X` (`IsUnit X.det`):
$d(X^{-1})(H) = - X^{-1} H X^{-1}$. -/
theorem hasFDerivAt_matrix_inv {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsUnit X.det) :
    HasFDerivAt (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) X⁻¹ X⁻¹) X := by
  have hu : IsUnit X := X.isUnit_iff_isUnit_det.mpr hX
  let u : (Matrix (Fin n) (Fin n) ℝ)ˣ := hu.unit
  have hring := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hfun : (Ring.inverse : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) = Inv.inv :=
    funext fun M ↦ (@Matrix.nonsing_inv_eq_ringInverse _ _ _ _ _ M).symm
  have hval : (↑u : Matrix (Fin n) (Fin n) ℝ) = X := hu.unit_spec
  have hinv : (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) = X⁻¹ := by rw [Matrix.coe_units_inv, hval]
  rwa [hfun, hval, hinv] at hring

/-- Tensor derivative of the matrix inverse at an invertible real matrix `X` (`IsUnit X.det`):
$\frac{dX^{-1}}{dX} = - X^{-\top} \times_c X^{-1}$. -/
theorem matDeriv_inv {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsUnit X.det) :
    matDeriv (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) X =
      -matCrossProd (X⁻¹)ᵀ (X⁻¹) := by
  have hfd := hasFDerivAt_matrix_inv hX
  ext i₁ i₂ i₃ i₄
  let v := Matrix.single i₁ i₂ (1 : ℝ)
  have h1 : matDeriv (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
      X i₁ i₂ i₃ i₄ = (fderiv ℝ Inv.inv X v) i₃ i₄ := by
    rw [matDeriv_apply]; exact fderiv_matrix_entry hfd.differentiableAt v i₃ i₄
  have h2 : fderiv ℝ (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) X v =
      -(X⁻¹ * v * X⁻¹) := DFunLike.congr_fun hfd.fderiv v
  refine h1.trans ((congr_fun (congr_fun h2 i₃) i₄).trans ?_)
  simp only [Matrix.neg_apply, Matrix.mul_apply, Pi.neg_apply, matCrossProd_apply,
    Matrix.transpose_apply]
  congr 1
  trans ∑ k : Fin n, (if k = i₂ then X⁻¹ i₃ i₁ else 0) * X⁻¹ k i₄
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; rw [Finset.sum_eq_single i₁]
    · simp [v, Matrix.single, eq_comm]
    · intro l _ hli₁; dsimp only [v]; rw [Matrix.single, Matrix.of_apply]; split_ifs with h
      · exact absurd h.1.symm hli₁
      · exact mul_zero _
    · intro hi₁; exact absurd (Finset.mem_univ i₁) hi₁
  · simp

/-- Concrete $2 \times 2$ counterexample at the invertible matrix $X = I_2$ (`det I_2 = 1`) showing
that $\frac{dX^{-1}}{dX}$ equals $- X^{-\top} \times_c X^{-1}$ (`matCrossProd`) rather than
$- X^{-\top} \times X^{-1}$ (`matTensorProd`). -/
theorem matDeriv_inv_one_ne_neg_matTensorProd :
    matDeriv (Inv.inv : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) 1 ≠
      -matTensorProd ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹)ᵀ ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹) := by
  have hdet : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ).det := by simp
  rw [matDeriv_inv hdet]
  intro h
  have hval := congr_fun (congr_fun (congr_fun (congr_fun h 0) 1) 0) 1
  simp [matCrossProd_apply, matTensorProd_apply] at hval

end Papers.arxiv_1908_01131
