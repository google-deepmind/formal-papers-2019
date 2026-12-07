module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammam Qassim, Joel J. Wallman, Joseph
   Emerson, "Clifford recompilation for faster classical simulation of quantum circuits",
   arXiv:1902.02359, https://arxiv.org/abs/1902.02359, DOI:
   https://doi.org/10.22331/q-2019-08-05-170. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Core Definitions for Clifford Recompilation (`arXiv:1902.02359`)

This module establishes the canonical mathematical carriers used throughout our formalization of
Qassim, Wallman, and Emerson, *"Clifford recompilation for faster classical simulation of quantum
circuits"* (`arXiv:1902.02359`):

## Main definitions

* `QubitState`, `QubitMatrix`, `QubitUnitary`, `compBasis`, `zeroState`, `applyMatrix`,
  `applyUnitary` — built directly on `InformationTheory.Coding.QubitHilbert`,
  `InformationTheory.Coding.PauliOp`, `Cslib.Quantum.ket`, and `Cslib.Quantum.unitaryEquiv`.
* `pauliXAt`, `pauliYAt`, `pauliZAt`, `unsignedPauli`, `IsHermitianPauli`, `IsNonScalarPauli`,
  `Anticommute` — multi-qubit Hermitian Pauli operators and commutation/anticommutation API.
* `pauliExp`, `pauliExpUnitary` — exponentiated Pauli operators $\exp(i\theta P)$ via Mathlib's
  `NormedSpace.exp`, together with the Euler formula $\cos\theta\,I + i\sin\theta\,P$, unitary
  conjugation, and the $\pi/4$-rotation conjugation rule (`main.tex:476-482`).
* `CliffordGroup` — the $n$-qubit Clifford group as a `Subgroup (QubitUnitary n)` normalizing the
  Pauli group.
* `CliffordDecomp`, `cliffordExtent`, `IsContractiveDecomp`, `qubitKron` — Clifford decompositions,
  minimum 1-norm extent $\Omega(A)$ (`main.tex:425-442`), and multi-qubit tensor products.
-/

public section

noncomputable section

open Complex Finset Matrix
open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_1902_02359

open InformationTheory.Coding

/-! ### 1. Qubit Hilbert Space, Computational Basis, and Linear Actions -/

/-- The $n$-qubit computational-basis Hilbert space $\ell^2(\mathbb{F}_2^n, \mathbb{C})$. -/
abbrev QubitState (n : ℕ) := QubitHilbert (Fin n)

/-- Complex $2^n \times 2^n$ operators acting on $n$ qubits. -/
abbrev QubitMatrix (n : ℕ) := Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ

/-- The $n$-qubit unitary group $U(2^n)$ on $\mathbb{F}_2^n$. -/
abbrev QubitUnitary (n : ℕ) := Matrix.unitaryGroup (Fin n → ZMod 2) ℂ

/-- Computational basis ket $\ket{s}$ for $s \in \mathbb{F}_2^n$. -/
def compBasis {n : ℕ} (s : Fin n → ZMod 2) : QubitState n :=
  Cslib.Quantum.ket s

/-- Computational basis zero state $\ket{0^n}$. -/
def zeroState (n : ℕ) : QubitState n :=
  compBasis (0 : Fin n → ZMod 2)

theorem zeroState_eq_compBasis (n : ℕ) : zeroState n = compBasis (0 : Fin n → ZMod 2) := by
  rfl

/-- Action of a matrix $A$ on an $n$-qubit state $\ket{\psi}$. -/
def applyMatrix {n : ℕ} (A : QubitMatrix n) (ψ : QubitState n) : QubitState n :=
  Matrix.toEuclideanLin A ψ

/-- Action of a unitary $U \in U(2^n)$ on an $n$-qubit state $\ket{\psi}$. -/
def applyUnitary {n : ℕ} (U : QubitUnitary n) (ψ : QubitState n) : QubitState n :=
  Cslib.Quantum.unitaryEquiv U ψ

@[simp] theorem compBasis_ofLp {n : ℕ} (s x : Fin n → ZMod 2) :
    (compBasis s).ofLp x = if x = s then 1 else 0 :=
  Cslib.Quantum.ket_apply s x

@[simp] theorem norm_compBasis {n : ℕ} (s : Fin n → ZMod 2) :
    ‖compBasis s‖ = 1 :=
  Cslib.Quantum.norm_ket s

@[simp] theorem norm_zeroState (n : ℕ) : ‖zeroState n‖ = 1 :=
  norm_compBasis 0

@[simp] theorem applyMatrix_ofLp {n : ℕ} (A : QubitMatrix n) (ψ : QubitState n) :
    (applyMatrix A ψ).ofLp = A *ᵥ ψ.ofLp := by
  rfl

@[simp] theorem applyUnitary_ofLp {n : ℕ} (U : QubitUnitary n) (ψ : QubitState n) :
    (applyUnitary U ψ).ofLp = (U : QubitMatrix n) *ᵥ ψ.ofLp :=
  Cslib.Quantum.unitaryEquiv_apply U ψ

theorem applyUnitary_eq_applyMatrix {n : ℕ} (U : QubitUnitary n) (ψ : QubitState n) :
    applyUnitary U ψ = applyMatrix (U : QubitMatrix n) ψ := by
  ext x; simp

@[simp] theorem applyMatrix_one {n : ℕ} (ψ : QubitState n) :
    applyMatrix (1 : QubitMatrix n) ψ = ψ := by
  ext x; simp

@[simp] theorem applyMatrix_mul {n : ℕ} (A B : QubitMatrix n) (ψ : QubitState n) :
    applyMatrix (A * B) ψ = applyMatrix A (applyMatrix B ψ) := by
  ext x; simp [Matrix.mulVec_mulVec]

@[simp] theorem applyMatrix_add {n : ℕ} (A B : QubitMatrix n) (ψ : QubitState n) :
    applyMatrix (A + B) ψ = applyMatrix A ψ + applyMatrix B ψ := by
  ext x; simp [Matrix.add_mulVec]

@[simp] theorem applyMatrix_smul {n : ℕ} (c : ℂ) (A : QubitMatrix n) (ψ : QubitState n) :
    applyMatrix (c • A) ψ = c • applyMatrix A ψ := by
  ext x; simp [Matrix.smul_mulVec]

@[simp] theorem applyMatrix_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → QubitMatrix n)
    (ψ : QubitState n) :
    applyMatrix (∑ i ∈ s, f i) ψ = ∑ i ∈ s, applyMatrix (f i) ψ := by
  classical
  induction s using Finset.induction with
  | empty => ext x; simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, applyMatrix_add, ih, Finset.sum_insert hat]

@[simp] theorem applyMatrix_vec_add {n : ℕ} (A : QubitMatrix n) (ψ φ : QubitState n) :
    applyMatrix A (ψ + φ) = applyMatrix A ψ + applyMatrix A φ := by
  ext x; simp [Matrix.mulVec_add]

@[simp] theorem applyMatrix_vec_smul {n : ℕ} (A : QubitMatrix n) (c : ℂ) (ψ : QubitState n) :
    applyMatrix A (c • ψ) = c • applyMatrix A ψ := by
  ext x; simp [Matrix.mulVec_smul]

@[simp] theorem applyUnitary_one {n : ℕ} (ψ : QubitState n) :
    applyUnitary (1 : QubitUnitary n) ψ = ψ :=
  Cslib.Quantum.unitaryEquiv_one ψ

@[simp] theorem applyUnitary_mul {n : ℕ} (U V : QubitUnitary n) (ψ : QubitState n) :
    applyUnitary (U * V) ψ = applyUnitary U (applyUnitary V ψ) :=
  Cslib.Quantum.unitaryEquiv_mul U V ψ

@[simp] theorem norm_applyUnitary {n : ℕ} (U : QubitUnitary n) (ψ : QubitState n) :
    ‖applyUnitary U ψ‖ = ‖ψ‖ :=
  (Cslib.Quantum.unitaryEquiv U).norm_map ψ

@[simp] theorem applyUnitary_smul {n : ℕ} (U : QubitUnitary n) (c : ℂ) (ψ : QubitState n) :
    applyUnitary U (c • ψ) = c • applyUnitary U ψ :=
  (Cslib.Quantum.unitaryEquiv U).map_smul c ψ

@[simp] theorem applyUnitary_add {n : ℕ} (U : QubitUnitary n) (ψ φ : QubitState n) :
    applyUnitary U (ψ + φ) = applyUnitary U ψ + applyUnitary U φ :=
  (Cslib.Quantum.unitaryEquiv U).map_add ψ φ

/-- Computational-basis inner product $\langle x \mid \psi \rangle = \psi_x$. -/
@[simp] theorem inner_compBasis {n : ℕ} (x : Fin n → ZMod 2) (ψ : QubitState n) :
    @inner ℂ _ _ (compBasis x) ψ = ψ.ofLp x := by
  rw [PiLp.inner_apply, Finset.sum_eq_single x]
  · simp [compBasis_ofLp]
  · intro y _ hyx; simp [compBasis_ofLp, hyx]
  · intro h; exact (h (Finset.mem_univ x)).elim

/-- Matrix entry $\langle y \mid A \mid x \rangle = A_{yx}$. -/
theorem applyMatrix_compBasis_ofLp {n : ℕ} (A : QubitMatrix n) (x y : Fin n → ZMod 2) :
    (applyMatrix A (compBasis x)).ofLp y = A y x := by
  rw [applyMatrix_ofLp, Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
  · simp [compBasis_ofLp]
  · intro z _ hzx; simp [compBasis_ofLp, hzx]
  · intro h; exact (h (Finset.mem_univ x)).elim

/-- Inner product adjoint identity for `applyMatrix`. -/
theorem inner_applyMatrix_right {n : ℕ} (A : QubitMatrix n) (φ ψ : QubitState n) :
    @inner ℂ _ _ φ (applyMatrix A ψ) = @inner ℂ _ _ (applyMatrix Aᴴ φ) ψ := by
  simp only [PiLp.inner_apply, applyMatrix_ofLp, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul,
    RCLike.inner_apply, starRingEnd_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [star_star]; ring

/-- Matrix extensionality from action on computational basis vectors. -/
theorem matrix_eq_of_applyMatrix_compBasis {n : ℕ} {A B : QubitMatrix n}
    (h : ∀ x : Fin n → ZMod 2, applyMatrix A (compBasis x) = applyMatrix B (compBasis x)) :
    A = B := by
  ext y x
  have h' := congrArg (fun ψ : QubitState n ↦ ψ.ofLp y) (h x)
  simpa [applyMatrix_compBasis_ofLp] using h'

/-- Unitary matrix inverse equals conjugate transpose. -/
theorem unitary_mul_conjTranspose {n : ℕ} (U : QubitUnitary n) :
    (U : QubitMatrix n) * (U : QubitMatrix n)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.2

/-- Unitary conjugate transpose times unitary equals identity. -/
theorem unitary_conjTranspose_mul {n : ℕ} (U : QubitUnitary n) :
    (U : QubitMatrix n)ᴴ * (U : QubitMatrix n) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.2

/-- The inverse of a unitary group element has matrix equal to its conjugate transpose. -/
theorem coe_unitary_inv {n : ℕ} (U : QubitUnitary n) :
    ((U⁻¹ : QubitUnitary n) : QubitMatrix n) = (U : QubitMatrix n)ᴴ :=
  rfl

/-- Scalar multiple of identity by a unit-modulus complex phase is unitary. -/
def phaseUnitary (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) : QubitUnitary n :=
  ⟨z • (1 : QubitMatrix n), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
    have hmul : z * star z = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hz]; norm_num
    rw [hmul, one_smul]⟩

@[simp] theorem coe_phaseUnitary (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    (phaseUnitary n z hz : QubitMatrix n) = z • (1 : QubitMatrix n) := by
  rfl

/-! ### 2. Multi-Qubit Hermitian Pauli Operators and Commutation -/

/-- Single-qubit Pauli $X$ on wire `q`. -/
def pauliXAt {n : ℕ} (q : Fin n) : PauliOp (Fin n) :=
  PauliOp.pauliX (Pi.single q 1)

theorem pauliXAt_eq {n : ℕ} (q : Fin n) : pauliXAt q = PauliOp.pauliX (Pi.single q 1) := by
  rfl

/-- Single-qubit Pauli $Z$ on wire `q`. -/
def pauliZAt {n : ℕ} (q : Fin n) : PauliOp (Fin n) :=
  PauliOp.pauliZ (Pi.single q 1)

theorem pauliZAt_eq {n : ℕ} (q : Fin n) : pauliZAt q = PauliOp.pauliZ (Pi.single q 1) := by
  rfl

/-- Single-qubit Pauli $Y = i X Z$ on wire `q`. -/
def pauliYAt {n : ℕ} (q : Fin n) : PauliOp (Fin n) :=
  PauliOp.ofLocalFactors 0 (Pi.single q (1, 1))

theorem pauliYAt_eq {n : ℕ} (q : Fin n) :
    pauliYAt q = PauliOp.ofLocalFactors 0 (Pi.single q (1, 1)) := by
  rfl

/-- Unsigned Hermitian multi-qubit Pauli $P_{(x, z)} = i^{x \cdot z} X[x] Z[z]$ (`main.tex:520`). -/
def unsignedPauli {n : ℕ} (x z : Fin n → ZMod 2) : PauliOp (Fin n) :=
  PauliOp.ofLocalFactors 0 (fun q ↦ (x q, z q))

theorem unsignedPauli_eq {n : ℕ} (x z : Fin n → ZMod 2) :
    unsignedPauli x z = PauliOp.ofLocalFactors 0 (fun q ↦ (x q, z q)) := by
  rfl

@[simp] theorem unsignedPauli_xVec {n : ℕ} (x z : Fin n → ZMod 2) :
    (unsignedPauli x z).xVec = x := by
  simp [unsignedPauli, PauliOp.ofLocalFactors_def]

@[simp] theorem unsignedPauli_zVec {n : ℕ} (x z : Fin n → ZMod 2) :
    (unsignedPauli x z).zVec = z := by
  simp [unsignedPauli, PauliOp.ofLocalFactors_def]

/-- Predicate asserting that a multi-qubit Pauli operator is Hermitian ($P^2 = I$). -/
def IsHermitianPauli {n : ℕ} (P : PauliOp (Fin n)) : Prop :=
  P * P = 1

theorem isHermitianPauli_iff {n : ℕ} (P : PauliOp (Fin n)) :
    IsHermitianPauli P ↔ P * P = 1 := by
  rfl

theorem isHermitianPauli_pauliX {n : ℕ} (x : Fin n → ZMod 2) :
    IsHermitianPauli (PauliOp.pauliX x) := by
  rw [isHermitianPauli_iff, PauliOp.pauliX_mul_pauliX]
  have h0 : x + x = 0 := by ext r; exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  rw [h0, PauliOp.pauliX_zero]

theorem isHermitianPauli_pauliZ {n : ℕ} (z : Fin n → ZMod 2) :
    IsHermitianPauli (PauliOp.pauliZ z) := by
  rw [isHermitianPauli_iff, PauliOp.pauliZ_mul_pauliZ]
  have h0 : z + z = 0 := by ext r; exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  rw [h0, PauliOp.pauliZ_zero]

theorem isHermitianPauli_mul_of_commute {n : ℕ} {P Q : PauliOp (Fin n)}
    (hP : IsHermitianPauli P) (hQ : IsHermitianPauli Q) (hcomm : Commute P Q) :
    IsHermitianPauli (P * Q) := by
  rw [isHermitianPauli_iff] at hP hQ ⊢
  calc
    (P * Q) * (P * Q) = P * (Q * P) * Q := by group
    _ = P * (P * Q) * Q := by rw [← hcomm.eq]
    _ = (P * P) * (Q * Q) := by group
    _ = 1 := by rw [hP, hQ, mul_one]

/-- Predicate asserting that a multi-qubit Pauli operator is non-scalar
($P \notin \{\pm I, \pm iI\}$). -/
def IsNonScalarPauli {n : ℕ} (P : PauliOp (Fin n)) : Prop :=
  P.symplecticVec ≠ 0

theorem isNonScalarPauli_iff {n : ℕ} (P : PauliOp (Fin n)) :
    IsNonScalarPauli P ↔ P.xVec ≠ 0 ∨ P.zVec ≠ 0 := by
  unfold IsNonScalarPauli
  constructor
  · intro h
    by_contra h'
    push Not at h'
    apply h
    ext q
    · simpa [PauliOp.symplecticVec_apply] using congrFun h'.1 q
    · simpa [PauliOp.symplecticVec_apply] using congrFun h'.2 q
  · intro h h0
    rcases h with hx | hz
    · apply hx
      ext q
      simpa [PauliOp.symplecticVec_apply] using congrArg Prod.fst (congrFun h0 q)
    · apply hz
      ext q
      simpa [PauliOp.symplecticVec_apply] using congrArg Prod.snd (congrFun h0 q)

/-- Anticommutation of two Pauli operators ($PQ = -QP$). -/
def Anticommute {n : ℕ} (P Q : PauliOp (Fin n)) : Prop :=
  P * Q = PauliOp.negOne * (Q * P)

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod2_val_sum_two_mul {ι : Type*} [Fintype ι] (f : ι → ZMod 2) :
    2 * ((∑ i : ι, f i).val : ZMod 4) = ∑ i : ι, 2 * ((f i).val : ZMod 4) := by
  classical
  suffices ∀ (s : Finset ι), 2 * ((∑ i ∈ s, f i).val : ZMod 4) =
      ∑ i ∈ s, 2 * ((f i).val : ZMod 4) from this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih]
    exact (by decide : ∀ x y : ZMod 2,
      2 * ((x + y).val : ZMod 4) = 2 * (x.val : ZMod 4) + 2 * (y.val : ZMod 4)) _ _

theorem isHermitianPauli_one {n : ℕ} : IsHermitianPauli (1 : PauliOp (Fin n)) :=
  mul_one 1

theorem isHermitianPauli_negOne {n : ℕ} : IsHermitianPauli (PauliOp.negOne : PauliOp (Fin n)) := by
  unfold IsHermitianPauli
  ext q
  · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne, PauliOp.xVec_negOne,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero, add_zero,
      PauliOp.phase_one]; decide
  · simp
  · simp

theorem isHermitianPauli_unsignedPauli {n : ℕ} (x z : Fin n → ZMod 2) :
    IsHermitianPauli (unsignedPauli x z) :=
  PauliOp.ofLocalFactors_zero_mul_self _

theorem isHermitianPauli_pauliXAt {n : ℕ} (q : Fin n) : IsHermitianPauli (pauliXAt q) := by
  unfold IsHermitianPauli pauliXAt
  rw [PauliOp.pauliX_mul_pauliX]
  have h0 : Pi.single q (1 : ZMod 2) + Pi.single q (1 : ZMod 2) = (0 : Fin n → ZMod 2) := by
    ext r
    exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  rw [h0, PauliOp.pauliX_zero]

theorem isHermitianPauli_pauliZAt {n : ℕ} (q : Fin n) : IsHermitianPauli (pauliZAt q) := by
  unfold IsHermitianPauli pauliZAt
  rw [PauliOp.pauliZ_mul_pauliZ]
  have h0 : Pi.single q (1 : ZMod 2) + Pi.single q (1 : ZMod 2) = (0 : Fin n → ZMod 2) := by
    ext r
    exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  rw [h0, PauliOp.pauliZ_zero]

theorem isHermitianPauli_pauliYAt {n : ℕ} (q : Fin n) : IsHermitianPauli (pauliYAt q) :=
  PauliOp.ofLocalFactors_zero_mul_self _

theorem isHermitianPauli_negOne_mul {n : ℕ} {P : PauliOp (Fin n)} (hP : IsHermitianPauli P) :
    IsHermitianPauli (PauliOp.negOne * P) := by
  unfold IsHermitianPauli at hP ⊢
  have hcomm : Commute (PauliOp.negOne : PauliOp (Fin n)) P := by
    rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
    simp
  calc
    (PauliOp.negOne * P) * (PauliOp.negOne * P)
        = PauliOp.negOne * (P * PauliOp.negOne) * P := by group
    _ = PauliOp.negOne * (PauliOp.negOne * P) * P := by rw [← hcomm.eq]
    _ = (PauliOp.negOne * PauliOp.negOne) * (P * P) := by group
    _ = 1 := by rw [isHermitianPauli_negOne, hP, mul_one]

theorem isHermitianPauli_iff_inv_eq {n : ℕ} (P : PauliOp (Fin n)) :
    IsHermitianPauli P ↔ P⁻¹ = P := by
  constructor
  · intro h; exact inv_eq_of_mul_eq_one_right h
  · intro h; calc P * P = P * P⁻¹ := by rw [h]
      _ = 1 := mul_inv_cancel P

theorem toMatrix_conjTranspose_eq_inv {n : ℕ} (P : PauliOp (Fin n)) :
    P.toMatrixᴴ = (P⁻¹).toMatrix := by
  calc
    P.toMatrixᴴ = P.toMatrixᴴ * (P * P⁻¹).toMatrix := by simp
    _ = (P.toMatrixᴴ * P.toMatrix) * (P⁻¹).toMatrix := by
        rw [PauliOp.toMatrix_mul, Matrix.mul_assoc]
    _ = (P⁻¹).toMatrix := by rw [PauliOp.toMatrix_conjTranspose_mul_self, Matrix.one_mul]

/-- A Pauli operator satisfies `IsHermitianPauli` iff its matrix is Hermitian. -/
theorem isHermitianPauli_iff_matrix_isHermitian {n : ℕ} (P : PauliOp (Fin n)) :
    IsHermitianPauli P ↔ P.toMatrix.IsHermitian := by
  rw [isHermitianPauli_iff_inv_eq, Matrix.IsHermitian, toMatrix_conjTranspose_eq_inv]
  exact PauliOp.toMatrix_injective.eq_iff.symm

/-- Every Hermitian Pauli satisfies `P.toMatrix * P.toMatrix = 1`. -/
theorem toMatrix_mul_self_of_hermitian {n : ℕ} {P : PauliOp (Fin n)} (hP : IsHermitianPauli P) :
    P.toMatrix * P.toMatrix = 1 := by
  rw [← PauliOp.toMatrix_mul, hP, PauliOp.toMatrix_one]

/-- Every Pauli operator is a unitary matrix. -/
def pauliUnitary {n : ℕ} (P : PauliOp (Fin n)) : QubitUnitary n :=
  ⟨P.toMatrix, Matrix.mem_unitaryGroup_iff.mpr (PauliOp.toMatrix_mul_conjTranspose P)⟩

@[simp] theorem coe_pauliUnitary {n : ℕ} (P : PauliOp (Fin n)) :
    (pauliUnitary P : QubitMatrix n) = P.toMatrix := by
  rfl

/-- Exact commutation/anticommutation relation between any two Pauli operators. -/
theorem pauli_mul_comm_factor {n : ℕ} (P Q : PauliOp (Fin n)) :
    P * Q = (if PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 0 then 1
      else PauliOp.negOne) * (Q * P) := by
  have h1 : ∀ a b : ZMod 2, 2 * (a.val : ZMod 4) - 2 * (b.val : ZMod 4) =
      2 * ((a + b).val : ZMod 4) := by decide
  by_cases h : PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 0
  · simp only [h, ↓reduceIte, one_mul]
    exact (PauliOp.commute_iff_symplecticInner_eq_zero P Q).mpr h
  · have h1' : PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 1 :=
      (zmod2_eq_zero_or_one _).resolve_left h
    simp only [h, ↓reduceIte]
    ext q
    · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne, Pi.zero_apply,
        zero_mul, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero]
      have hdiff : 2 * ((∑ q : Fin n, P.zVec q * Q.xVec q).val : ZMod 4) -
          2 * ((∑ q : Fin n, Q.zVec q * P.xVec q).val : ZMod 4) = 2 := by
        rw [h1, ← Finset.sum_add_distrib]
        have hsymp : (∑ q : Fin n, (P.zVec q * Q.xVec q + Q.zVec q * P.xVec q)) = 1 := by
          rw [← h1', PauliOp.symplecticInner_def]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [PauliOp.symplecticVec_apply]; ring
        rw [hsymp]; decide
      linear_combination hdiff
    · simp only [PauliOp.xVec_mul, PauliOp.xVec_negOne, Pi.zero_apply, zero_add, Pi.add_apply]
      ring
    · simp only [PauliOp.zVec_mul, PauliOp.zVec_negOne, Pi.zero_apply, zero_add, Pi.add_apply]
      ring

/-- Two Pauli operators anticommute iff their binary symplectic inner product is `1`. -/
theorem anticommute_iff_symplecticInner_eq_one {n : ℕ} (P Q : PauliOp (Fin n)) :
    Anticommute P Q ↔ PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 1 := by
  constructor
  · intro h
    by_contra hne
    have h0 : PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 0 :=
      (zmod2_eq_zero_or_one _).resolve_right hne
    have hcomm : P * Q = Q * P := (PauliOp.commute_iff_symplecticInner_eq_zero P Q).mpr h0
    have hneg : (PauliOp.negOne : PauliOp (Fin n)) * (Q * P) = 1 * (Q * P) := by
      rw [one_mul, ← h, hcomm]
    exact PauliOp.negOne_ne_one (mul_right_cancel hneg)
  · intro h1
    have hne0 : PauliOp.symplecticInner P.symplecticVec Q.symplecticVec ≠ 0 := by
      rw [h1]; decide
    have hmul := pauli_mul_comm_factor P Q
    simpa [hne0, Anticommute] using hmul

/-- Every pair of Pauli operators either commutes or anticommutes. -/
theorem commute_or_anticommute {n : ℕ} (P Q : PauliOp (Fin n)) :
    Commute P Q ∨ Anticommute P Q := by
  rcases zmod2_eq_zero_or_one (PauliOp.symplecticInner P.symplecticVec Q.symplecticVec) with h | h
  · exact .inl ((PauliOp.commute_iff_symplecticInner_eq_zero P Q).mpr h)
  · exact .inr ((anticommute_iff_symplecticInner_eq_one P Q).mpr h)

/-- Matrix form of anticommutation: $P Q = - Q P$. -/
theorem toMatrix_mul_of_anticommute {n : ℕ} {P Q : PauliOp (Fin n)} (h : Anticommute P Q) :
    P.toMatrix * Q.toMatrix = -(Q.toMatrix * P.toMatrix) := by
  rw [← PauliOp.toMatrix_mul, h, PauliOp.toMatrix_mul, PauliOp.toMatrix_negOne,
    Matrix.neg_mul, Matrix.one_mul, PauliOp.toMatrix_mul]

/-- Every Hermitian Pauli equals `± unsignedPauli P.xVec P.zVec`. -/
theorem eq_unsigned_or_negOne_mul_unsigned {n : ℕ} {P : PauliOp (Fin n)}
    (hP : IsHermitianPauli P) :
    P = unsignedPauli P.xVec P.zVec ∨ P = PauliOp.negOne * unsignedPauli P.xVec P.zVec := by
  set U := unsignedPauli P.xVec P.zVec
  have hP' := hP
  unfold IsHermitianPauli at hP'
  have hph : (P * P).phase = 0 := congrArg PauliOp.phase hP'
  simp only [PauliOp.phase_mul] at hph
  have hUeq : U = ⟨∑ q : Fin n, ((P.xVec q * P.zVec q).val : ZMod 4), P.xVec, P.zVec⟩ := by
    simp only [U, unsignedPauli, PauliOp.ofLocalFactors_def, zero_add]
  have hUph : U.phase = ∑ q : Fin n, ((P.xVec q * P.zVec q).val : ZMod 4) := by
    rw [hUeq]
  have hUx : U.xVec = P.xVec := by rw [hUeq]
  have hUz : U.zVec = P.zVec := by rw [hUeq]
  have hsum : 2 * ((∑ q : Fin n, P.zVec q * P.xVec q).val : ZMod 4) =
      2 * U.phase := by
    rw [hUph, zmod2_val_sum_two_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [mul_comm (P.zVec q)]
  have h2 : 2 * (P.phase - U.phase) = 0 := by
    have h4 : (4 : ZMod 4) * U.phase = 0 := by
      change (0 : ZMod 4) * U.phase = 0; rw [zero_mul]
    calc
      2 * (P.phase - U.phase) = (P.phase + P.phase + 2 * U.phase) - 4 * U.phase := by ring
      _ = (P.phase + P.phase + 2 * ((∑ q : Fin n, P.zVec q * P.xVec q).val : ZMod 4)) - 0 := by
          rw [hsum, h4]
      _ = 0 := by rw [hph, sub_zero]
  have hdiff : P.phase - U.phase = 0 ∨ P.phase - U.phase = 2 :=
    (by decide : ∀ x : ZMod 4, 2 * x = 0 → x = 0 ∨ x = 2) (P.phase - U.phase) h2
  rcases hdiff with hd | hd
  · left
    ext q
    · exact sub_eq_zero.mp hd
    · rw [hUx]
    · rw [hUz]
  · right
    ext q
    · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne, Pi.zero_apply,
        zero_mul, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero]
      linear_combination hd
    · simp [hUx]
    · simp [hUz]

/-- Scalar Hermitian Paulis are precisely `1` and `PauliOp.negOne`. -/
theorem eq_one_or_negOne_of_symplecticVec_eq_zero {n : ℕ} {P : PauliOp (Fin n)}
    (hP : IsHermitianPauli P) (h0 : P.symplecticVec = 0) :
    P = 1 ∨ P = PauliOp.negOne := by
  have hx : P.xVec = 0 := funext fun q ↦ by
    have hq := congrArg Prod.fst (congrFun h0 q)
    simpa [PauliOp.symplecticVec_apply] using hq
  have hz : P.zVec = 0 := funext fun q ↦ by
    have hq := congrArg Prod.snd (congrFun h0 q)
    simpa [PauliOp.symplecticVec_apply] using hq
  have hU : unsignedPauli P.xVec P.zVec = 1 := by
    simp only [unsignedPauli, PauliOp.ofLocalFactors_def, hx, hz, Pi.zero_apply, mul_zero,
      ZMod.val_zero, Nat.cast_zero, Finset.sum_const_zero, add_zero]
    ext q <;> rfl
  rcases eq_unsigned_or_negOne_mul_unsigned hP with h | h
  · left; exact h.trans hU
  · right; rw [h, hU, mul_one]

/-- Every non-scalar Pauli operator admits a Hermitian Pauli that anticommutes with it. -/
theorem exists_anticommuting_hermitian {n : ℕ} {P : PauliOp (Fin n)} (hP : IsNonScalarPauli P) :
    ∃ Q : PauliOp (Fin n), IsHermitianPauli Q ∧ Anticommute P Q := by
  have hne : ∃ q : Fin n, P.xVec q ≠ 0 ∨ P.zVec q ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hP
    ext q
    · simpa [PauliOp.symplecticVec_apply] using (hall q).1
    · simpa [PauliOp.symplecticVec_apply] using (hall q).2
  obtain ⟨q, hxq | hzq⟩ := hne
  · refine ⟨pauliZAt q, isHermitianPauli_pauliZAt q, ?_⟩
    rw [anticommute_iff_symplecticInner_eq_one, PauliOp.symplecticInner_def]
    rw [Finset.sum_eq_single q]
    · have hxq1 : P.xVec q = 1 := (zmod2_eq_zero_or_one _).resolve_left hxq
      simp [pauliZAt, hxq1]
    · intro r _ hrq; simp [pauliZAt, Pi.single_eq_of_ne hrq]
    · intro h; exact (h (Finset.mem_univ q)).elim
  · refine ⟨pauliXAt q, isHermitianPauli_pauliXAt q, ?_⟩
    rw [anticommute_iff_symplecticInner_eq_one, PauliOp.symplecticInner_def]
    rw [Finset.sum_eq_single q]
    · have hzq1 : P.zVec q = 1 := (zmod2_eq_zero_or_one _).resolve_left hzq
      simp [pauliXAt, hzq1]
    · intro r _ hrq; simp [pauliXAt, Pi.single_eq_of_ne hrq]
    · intro h; exact (h (Finset.mem_univ q)).elim

/-- Every non-scalar Pauli matrix is traceless ($\mathrm{Tr}(P) = 0$). -/
theorem trace_toMatrix_eq_zero_of_nonScalar {n : ℕ} {P : PauliOp (Fin n)}
    (hns : IsNonScalarPauli P) : P.toMatrix.trace = 0 := by
  obtain ⟨Q, hQh, hanti⟩ := exists_anticommuting_hermitian hns
  have hQP : Q.toMatrix * P.toMatrix = -(P.toMatrix * Q.toMatrix) := by
    rw [toMatrix_mul_of_anticommute hanti, neg_neg]
  have htr : P.toMatrix.trace = -P.toMatrix.trace := by
    calc
      P.toMatrix.trace
          = (Q.toMatrix * P.toMatrix * Q.toMatrix).trace := by
              rw [Matrix.trace_mul_cycle, toMatrix_mul_self_of_hermitian hQh, Matrix.one_mul]
      _ = (-(P.toMatrix * Q.toMatrix) * Q.toMatrix).trace := by rw [hQP]
      _ = -(P.toMatrix * (Q.toMatrix * Q.toMatrix)).trace := by
              rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
      _ = -P.toMatrix.trace := by
              rw [toMatrix_mul_self_of_hermitian hQh, Matrix.mul_one]
  linear_combination (1 / 2 : ℂ) * htr

/-- Quarter-turn scalar Pauli operator $i I$. -/
def pauliPhaseI {n : ℕ} : PauliOp (Fin n) := ⟨1, 0, 0⟩

@[simp] theorem pauliPhaseI_xVec {n : ℕ} : (pauliPhaseI (n := n)).xVec = 0 := by rfl

@[simp] theorem pauliPhaseI_zVec {n : ℕ} : (pauliPhaseI (n := n)).zVec = 0 := by rfl

@[simp] theorem toMatrix_pauliPhaseI {n : ℕ} :
    (pauliPhaseI (n := n)).toMatrix = Complex.I • (1 : QubitMatrix n) := by
  have hv1 : (1 : ZMod 4).val = 1 := by decide
  ext u v
  by_cases huv : u = v
  · subst huv; simp [pauliPhaseI, hv1]
  · simp [pauliPhaseI, huv]

/-- Product `i P Q` of two anticommuting Hermitian Paulis is a Hermitian Pauli. -/
theorem isHermitianPauli_phaseI_mul_of_anticommute {n : ℕ} {P Q : PauliOp (Fin n)}
    (hP : IsHermitianPauli P) (hQ : IsHermitianPauli Q) (hanti : Anticommute P Q) :
    IsHermitianPauli (pauliPhaseI * P * Q) := by
  rw [isHermitianPauli_iff_matrix_isHermitian]
  have hPh := (isHermitianPauli_iff_matrix_isHermitian P).mp hP
  have hQh := (isHermitianPauli_iff_matrix_isHermitian Q).mp hQ
  rw [Matrix.IsHermitian, PauliOp.toMatrix_mul, PauliOp.toMatrix_mul, toMatrix_pauliPhaseI,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, hPh, hQh, Complex.star_def, Complex.conj_I, neg_smul,
    ← smul_neg, ← toMatrix_mul_of_anticommute hanti]

/-! ### 3. Exponentiated Pauli Operators $\exp(i\theta P)$ -/

/-- The exponentiated Pauli operator $\exp(i\theta P)$ defined via `NormedSpace.exp`. -/
def pauliExp {n : ℕ} (θ : ℝ) (P : PauliOp (Fin n)) : QubitMatrix n :=
  NormedSpace.exp ((Complex.I * (θ : ℂ)) • P.toMatrix)

private lemma exp_smul_idempotent {n : ℕ} {E : QubitMatrix n} (hE : E * E = E) (z : ℂ) :
    NormedSpace.exp (z • E) = (1 - E) + Complex.exp z • E := by
  open scoped Matrix.Norms.Operator in
  have hpow : ∀ k : ℕ, E ^ (k + 1) = E := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, hE]
  open scoped Matrix.Norms.Operator in
  have hsum : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * z ^ k) • E ^ k)
      (NormedSpace.exp (z • E)) := by
    have h0 : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • (z • E) ^ k)
        (NormedSpace.exp (z • E)) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • E)
    refine h0.congr_fun fun k ↦ ?_
    rw [smul_pow, smul_smul]
  have hsumC : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ * z ^ k) (Complex.exp z) := by
    have h0 := NormedSpace.expSeries_div_hasSum_exp z
    rw [Complex.exp_eq_exp_ℂ]
    refine h0.congr_fun fun k ↦ ?_
    rw [div_eq_inv_mul]
  have htailC : HasSum (fun k : ℕ ↦ ((k + 1).factorial : ℂ)⁻¹ * z ^ (k + 1))
      (Complex.exp z - 1) := by
    have hshift := (hasSum_nat_add_iff' 1).mpr hsumC
    simpa [Finset.sum_range_one] using hshift
  open scoped Matrix.Norms.Operator in
  have htailE : HasSum (fun k : ℕ ↦ (((k + 1).factorial : ℂ)⁻¹ * z ^ (k + 1)) • E)
      ((Complex.exp z - 1) • E) :=
    htailC.smul_const E
  open scoped Matrix.Norms.Operator in
  have htail_eq : HasSum (fun k : ℕ ↦ (((k + 1).factorial : ℂ)⁻¹ * z ^ (k + 1)) • E ^ (k + 1))
      ((Complex.exp z - 1) • E) :=
    htailE.congr_fun fun k ↦ by rw [hpow k]
  open scoped Matrix.Norms.Operator in
  have hfull : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * z ^ k) • E ^ k)
      (1 + (Complex.exp z - 1) • E) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [Finset.sum_range_one] using htail_eq
  open scoped Matrix.Norms.Operator in
  have heq := hsum.unique hfull
  rw [heq, sub_smul, one_smul]
  abel

/-- Euler identity for Hermitian Pauli exponentials:
$\exp(i\theta P) = \cos\theta\,I + i\sin\theta\,P$. -/
theorem pauliExp_eq_cos_add_sin {n : ℕ} (θ : ℝ) {P : PauliOp (Fin n)} (hP : IsHermitianPauli P) :
    pauliExp θ P = (Real.cos θ : ℂ) • (1 : QubitMatrix n) +
      (Complex.I * (Real.sin θ : ℂ)) • P.toMatrix := by
  have hP2 : P.toMatrix * P.toMatrix = 1 := toMatrix_mul_self_of_hermitian hP
  set Ep : QubitMatrix n := ((1 / 2 : ℂ)) • (1 + P.toMatrix)
  set Em : QubitMatrix n := ((1 / 2 : ℂ)) • (1 - P.toMatrix)
  have hEp2 : Ep * Ep = Ep := by
    simp only [Ep, Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul, Matrix.one_mul,
      Matrix.mul_one, hP2]
    ext u v
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hEm2 : Em * Em = Em := by
    simp only [Em, Matrix.smul_mul, Matrix.mul_smul, mul_sub, sub_mul, Matrix.one_mul,
      Matrix.mul_one, hP2]
    ext u v
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hEpEm : Ep * Em = 0 := by
    simp only [Ep, Em, Matrix.smul_mul, Matrix.mul_smul, mul_sub, add_mul,
      Matrix.one_mul, Matrix.mul_one, hP2]
    ext u v
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  have hEmEp : Em * Ep = 0 := by
    simp only [Ep, Em, Matrix.smul_mul, Matrix.mul_smul, mul_add, sub_mul,
      Matrix.one_mul, Matrix.mul_one, hP2]
    ext u v
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  have hsum1 : Ep + Em = 1 := by
    ext u v
    simp only [Ep, Em, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hdiffP : Ep - Em = P.toMatrix := by
    ext u v
    simp only [Ep, Em, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h1Ep : 1 - Ep = Em := by rw [← hsum1]; abel
  have h1Em : 1 - Em = Ep := by rw [← hsum1]; abel
  have hdecomp : (Complex.I * (θ : ℂ)) • P.toMatrix =
      (Complex.I * (θ : ℂ)) • Ep + (-(Complex.I * (θ : ℂ))) • Em := by
    rw [← hdiffP, smul_sub, neg_smul, sub_eq_add_neg]
  have hEpEmComm : Commute Ep Em := hEpEm.trans hEmEp.symm
  have hcomm : Commute ((Complex.I * (θ : ℂ)) • Ep) ((-(Complex.I * (θ : ℂ))) • Em) :=
    (hEpEmComm.smul_left _).smul_right _
  rw [pauliExp, hdecomp, Matrix.exp_add_of_commute _ _ hcomm,
    exp_smul_idempotent hEp2, exp_smul_idempotent hEm2, h1Ep, h1Em]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, hEp2, hEm2,
    hEpEm, hEmEp, smul_zero, zero_add, add_zero]
  have hexpP : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hexpM : Complex.exp (-(Complex.I * (θ : ℂ))) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    have h1 : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  ext u v
  simp only [Ep, Em, hexpP, hexpM, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

@[simp] theorem pauliExp_zero {n : ℕ} (P : PauliOp (Fin n)) :
    pauliExp 0 P = 1 := by
  simp [pauliExp, NormedSpace.exp_zero]

theorem pauliExp_add {n : ℕ} (θ φ : ℝ) {P : PauliOp (Fin n)} :
    pauliExp (θ + φ) P = pauliExp θ P * pauliExp φ P := by
  unfold pauliExp
  have harg : (Complex.I * ((θ + φ : ℝ) : ℂ)) • P.toMatrix =
      (Complex.I * (θ : ℂ)) • P.toMatrix + (Complex.I * (φ : ℂ)) • P.toMatrix := by
    push_cast; rw [mul_add, add_smul]
  rw [harg]
  apply Matrix.exp_add_of_commute
  rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, mul_comm]

theorem pauliExp_conjTranspose {n : ℕ} (θ : ℝ) {P : PauliOp (Fin n)} (hP : IsHermitianPauli P) :
    (pauliExp θ P)ᴴ = pauliExp (-θ) P := by
  have hPh := (isHermitianPauli_iff_matrix_isHermitian P).mp hP
  rw [pauliExp, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hPh, Complex.star_def,
    map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, pauliExp]
  congr 1; push_cast; simp [mul_neg]

/-- Every Hermitian Pauli exponential $\exp(i\theta P)$ is unitary. -/
theorem pauliExp_mem_unitaryGroup {n : ℕ} (θ : ℝ) {P : PauliOp (Fin n)} (hP : IsHermitianPauli P) :
    pauliExp θ P ∈ QubitUnitary n := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliExp_conjTranspose θ hP,
    ← pauliExp_add, add_neg_cancel, pauliExp_zero]

/-- Bundled unitary `pauliExpUnitary θ P hP : QubitUnitary n`. -/
def pauliExpUnitary {n : ℕ} (θ : ℝ) (P : PauliOp (Fin n)) (hP : IsHermitianPauli P) :
    QubitUnitary n :=
  ⟨pauliExp θ P, pauliExp_mem_unitaryGroup θ hP⟩

@[simp] theorem coe_pauliExpUnitary {n : ℕ} (θ : ℝ) (P : PauliOp (Fin n))
    (hP : IsHermitianPauli P) :
    (pauliExpUnitary θ P hP : QubitMatrix n) = pauliExp θ P := by
  rfl

/-- Negating a Hermitian Pauli negates the rotation angle:
$\exp(i\theta(-P)) = \exp(-i\theta P)$. -/
theorem pauliExp_negOne_mul {n : ℕ} (θ : ℝ) {P : PauliOp (Fin n)} (hP : IsHermitianPauli P) :
    pauliExp θ (PauliOp.negOne * P) = pauliExp (-θ) P := by
  rw [pauliExp_eq_cos_add_sin θ (isHermitianPauli_negOne_mul hP),
    pauliExp_eq_cos_add_sin (-θ) hP, Real.cos_neg, Real.sin_neg, PauliOp.toMatrix_mul,
    PauliOp.toMatrix_negOne, Matrix.neg_mul, Matrix.one_mul]
  push_cast; simp [smul_neg, mul_neg]

/-- Unitary conjugation pushes inside `pauliExp`:
$U \exp(i\theta P) U^\dagger = \exp(i\theta U P U^\dagger)$. -/
theorem unitary_conj_pauliExp {n : ℕ} (U : QubitUnitary n) (θ : ℝ) (P : PauliOp (Fin n)) :
    (U : QubitMatrix n) * pauliExp θ P * (U : QubitMatrix n)ᴴ =
      NormedSpace.exp ((Complex.I * (θ : ℂ)) •
        ((U : QubitMatrix n) * P.toMatrix * (U : QubitMatrix n)ᴴ)) := by
  let u : (QubitMatrix n)ˣ :=
    ⟨U, (U : QubitMatrix n)ᴴ, unitary_mul_conjTranspose U, unitary_conjTranspose_mul U⟩
  have hconj := Matrix.exp_units_conj u ((Complex.I * (θ : ℂ)) • P.toMatrix)
  simpa [u, pauliExp, Matrix.mul_smul, Matrix.smul_mul] using hconj.symm

/-- Conjugation of `pauliExp` when $U P U^\dagger = Q$. -/
theorem unitary_conj_pauliExp_eq {n : ℕ} (U : QubitUnitary n) (θ : ℝ) {P Q : PauliOp (Fin n)}
    (h : (U : QubitMatrix n) * P.toMatrix * (U : QubitMatrix n)ᴴ = Q.toMatrix) :
    (U : QubitMatrix n) * pauliExp θ P * (U : QubitMatrix n)ᴴ = pauliExp θ Q := by
  rw [unitary_conj_pauliExp, h]; rfl

/-- Conjugation by $\exp(i\theta P)$ on a commuting Pauli leaves it fixed. -/
theorem pauliExp_conj_of_commute {n : ℕ} (θ : ℝ) {P Q : PauliOp (Fin n)}
    (hP : IsHermitianPauli P) (hcomm : Commute P Q) :
    pauliExp θ P * Q.toMatrix * pauliExp (-θ) P = Q.toMatrix := by
  have hQ : P.toMatrix * Q.toMatrix = Q.toMatrix * P.toMatrix := by
    rw [← PauliOp.toMatrix_mul, hcomm.eq, PauliOp.toMatrix_mul]
  have hcommE : pauliExp θ P * Q.toMatrix = Q.toMatrix * pauliExp θ P := by
    rw [pauliExp_eq_cos_add_sin θ hP]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      hQ]
  rw [hcommE, Matrix.mul_assoc, ← pauliExp_add, add_neg_cancel, pauliExp_zero, Matrix.mul_one]

/-- Conjugation by $\exp(i\theta P)$ on an anticommuting Pauli gives
$\cos(2\theta)\,Q + i\sin(2\theta)\,PQ$. -/
theorem pauliExp_conj_of_anticommute {n : ℕ} (θ : ℝ) {P Q : PauliOp (Fin n)}
    (hP : IsHermitianPauli P) (hanti : Anticommute P Q) :
    pauliExp θ P * Q.toMatrix * pauliExp (-θ) P =
      (Real.cos (2 * θ) : ℂ) • Q.toMatrix +
        (Complex.I * (Real.sin (2 * θ) : ℂ)) • (P.toMatrix * Q.toMatrix) := by
  have hPQ := toMatrix_mul_of_anticommute hanti
  have hswap : Q.toMatrix * pauliExp (-θ) P = pauliExp θ P * Q.toMatrix := by
    rw [pauliExp_eq_cos_add_sin (-θ) hP, pauliExp_eq_cos_add_sin θ hP, Real.cos_neg, Real.sin_neg]
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hPQ]
    push_cast; simp [mul_neg, neg_smul]
  rw [Matrix.mul_assoc, hswap, ← Matrix.mul_assoc, ← pauliExp_add, ← two_mul,
    pauliExp_eq_cos_add_sin (2 * θ) hP, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]

/-- The $\pi/4$-conjugation rule (`main.tex:476-482`):
$e^{i\frac{\pi}{4} P} Q e^{-i\frac{\pi}{4} P} = Q$ if $[P, Q] = 0$,
and $i P Q$ if $\{P, Q\} = 0$. -/
theorem pauliExp_quarterPi_conj_comm {n : ℕ} {P Q : PauliOp (Fin n)}
    (hP : IsHermitianPauli P) (hcomm : Commute P Q) :
    pauliExp (Real.pi / 4) P * Q.toMatrix * pauliExp (-(Real.pi / 4)) P = Q.toMatrix :=
  pauliExp_conj_of_commute (Real.pi / 4) hP hcomm

theorem pauliExp_quarterPi_conj_anticomm {n : ℕ} {P Q : PauliOp (Fin n)}
    (hP : IsHermitianPauli P) (hanti : Anticommute P Q) :
    pauliExp (Real.pi / 4) P * Q.toMatrix * pauliExp (-(Real.pi / 4)) P =
      (pauliPhaseI * P * Q).toMatrix := by
  rw [pauliExp_conj_of_anticommute (Real.pi / 4) hP hanti]
  have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [h2, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp [PauliOp.toMatrix_mul]

/-! ### 4. The $n$-Qubit Clifford Group -/

/-- A unitary $U \in U(2^n)$ is Clifford if it normalizes the $n$-qubit Pauli group. -/
def IsClifford {n : ℕ} (U : QubitUnitary n) : Prop :=
  ∀ P : PauliOp (Fin n), ∃ P' : PauliOp (Fin n),
    (U : QubitMatrix n) * P.toMatrix * (U : QubitMatrix n)ᴴ = P'.toMatrix

/-- The $n$-qubit Clifford group as a subgroup of $U(2^n)$. -/
def CliffordGroup (n : ℕ) : Subgroup (QubitUnitary n) where
  carrier := {U | IsClifford U}
  one_mem' P := ⟨P, by simp⟩
  mul_mem' {U V} hU hV P := by
    obtain ⟨Q, hQ⟩ := hV P
    obtain ⟨R, hR⟩ := hU Q
    refine ⟨R, ?_⟩
    simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul]
    calc
      (U : QubitMatrix n) * (V : QubitMatrix n) * P.toMatrix *
          ((V : QubitMatrix n)ᴴ * (U : QubitMatrix n)ᴴ)
          = (U : QubitMatrix n) * ((V : QubitMatrix n) * P.toMatrix * (V : QubitMatrix n)ᴴ) *
              (U : QubitMatrix n)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (U : QubitMatrix n) * Q.toMatrix * (U : QubitMatrix n)ᴴ := by rw [hQ]
      _ = R.toMatrix := hR
  inv_mem' {U} hU Q := by
    let f : PauliOp (Fin n) → PauliOp (Fin n) := fun P ↦ (hU P).choose
    have hf : ∀ P, (U : QubitMatrix n) * P.toMatrix * (U : QubitMatrix n)ᴴ = (f P).toMatrix :=
      fun P ↦ (hU P).choose_spec
    have hinj : Function.Injective f := by
      intro P₁ P₂ h12
      apply PauliOp.toMatrix_injective
      have hEq : (U : QubitMatrix n) * P₁.toMatrix * (U : QubitMatrix n)ᴴ =
          (U : QubitMatrix n) * P₂.toMatrix * (U : QubitMatrix n)ᴴ := by
        rw [hf P₁, hf P₂, h12]
      calc
        P₁.toMatrix = (U : QubitMatrix n)ᴴ * ((U : QubitMatrix n) * P₁.toMatrix *
            (U : QubitMatrix n)ᴴ) * (U : QubitMatrix n) := by
            simp only [← Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.one_mul]
            simp only [Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.mul_one]
        _ = (U : QubitMatrix n)ᴴ * ((U : QubitMatrix n) * P₂.toMatrix *
            (U : QubitMatrix n)ᴴ) * (U : QubitMatrix n) := by rw [hEq]
        _ = P₂.toMatrix := by
            simp only [← Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.one_mul]
            simp only [Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.mul_one]
    have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
    obtain ⟨P, hP⟩ := hsurj Q
    refine ⟨P, ?_⟩
    simp only [coe_unitary_inv, Matrix.conjTranspose_conjTranspose]
    calc
      (U : QubitMatrix n)ᴴ * Q.toMatrix * (U : QubitMatrix n)
          = (U : QubitMatrix n)ᴴ * ((U : QubitMatrix n) * P.toMatrix * (U : QubitMatrix n)ᴴ) *
              (U : QubitMatrix n) := by rw [← hP, ← hf P]
      _ = P.toMatrix := by
          simp only [← Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.one_mul]
          simp only [Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.mul_one]

theorem mem_cliffordGroup_iff {n : ℕ} {U : QubitUnitary n} :
    U ∈ CliffordGroup n ↔ IsClifford U :=
  Iff.rfl

theorem isClifford_iff {n : ℕ} {U : QubitUnitary n} :
    IsClifford U ↔ ∀ P : PauliOp (Fin n), ∃ P' : PauliOp (Fin n),
      (U : QubitMatrix n) * P.toMatrix * (U : QubitMatrix n)ᴴ = P'.toMatrix := by
  rfl

/-- Every scalar phase unitary $e^{i\phi} I$ belongs to `CliffordGroup n`. -/
theorem phaseUnitary_mem_cliffordGroup (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    phaseUnitary n z hz ∈ CliffordGroup n := by
  intro P
  refine ⟨P, ?_⟩
  simp only [coe_phaseUnitary, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  have hmul : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', hz]; norm_num
  rw [hmul, one_smul]

/-- Every Pauli operator belongs to `CliffordGroup n`. -/
theorem pauliUnitary_mem_cliffordGroup {n : ℕ} (P : PauliOp (Fin n)) :
    pauliUnitary P ∈ CliffordGroup n := by
  intro Q
  refine ⟨P * Q * P⁻¹, ?_⟩
  simp [PauliOp.toMatrix_mul, toMatrix_conjTranspose_eq_inv]

/-- Conjugating a Hermitian Pauli by a Clifford yields a Hermitian Pauli. -/
theorem clifford_conj_hermitian {n : ℕ} (U : CliffordGroup n) {P : PauliOp (Fin n)}
    (hP : IsHermitianPauli P) :
    ∃ P' : PauliOp (Fin n), IsHermitianPauli P' ∧
      (U.1 : QubitMatrix n) * P.toMatrix * (U.1 : QubitMatrix n)ᴴ = P'.toMatrix := by
  obtain ⟨P', hP'⟩ := U.2 P
  refine ⟨P', ?_, hP'⟩
  apply PauliOp.toMatrix_injective
  rw [PauliOp.toMatrix_mul, PauliOp.toMatrix_one, ← hP']
  calc
    ((U.1 : QubitMatrix n) * P.toMatrix * (U.1 : QubitMatrix n)ᴴ) *
        ((U.1 : QubitMatrix n) * P.toMatrix * (U.1 : QubitMatrix n)ᴴ)
        = (U.1 : QubitMatrix n) * P.toMatrix * ((U.1 : QubitMatrix n)ᴴ * (U.1 : QubitMatrix n)) *
            P.toMatrix * (U.1 : QubitMatrix n)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (U.1 : QubitMatrix n) * (P.toMatrix * P.toMatrix) * (U.1 : QubitMatrix n)ᴴ := by
        rw [unitary_conjTranspose_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (U.1 : QubitMatrix n) * (U.1 : QubitMatrix n)ᴴ := by
        rw [toMatrix_mul_self_of_hermitian hP, Matrix.mul_one]
    _ = 1 := unitary_mul_conjTranspose U.1

/-- $\exp(i\frac{\pi}{4} P)$ belongs to `CliffordGroup n` for every Hermitian Pauli $P$. -/
theorem pauliExp_quarterPi_mem_cliffordGroup {n : ℕ} (P : PauliOp (Fin n))
    (hP : IsHermitianPauli P) :
    pauliExpUnitary (Real.pi / 4) P hP ∈ CliffordGroup n := by
  intro Q
  rcases commute_or_anticommute P Q with hcomm | hanti
  · refine ⟨Q, ?_⟩
    simpa [pauliExp_conjTranspose _ hP] using pauliExp_quarterPi_conj_comm hP hcomm
  · refine ⟨pauliPhaseI * P * Q, ?_⟩
    simpa [pauliExp_conjTranspose _ hP] using pauliExp_quarterPi_conj_anticomm hP hanti

/-- $\exp(i k \frac{\pi}{4} P)$ belongs to `CliffordGroup n` for every $k \in \mathbb{Z}$ and
Hermitian Pauli $P$. -/
theorem pauliExp_int_mul_quarterPi_mem_cliffordGroup {n : ℕ} (k : ℤ) (P : PauliOp (Fin n))
    (hP : IsHermitianPauli P) :
    pauliExpUnitary ((k : ℝ) * (Real.pi / 4)) P hP ∈ CliffordGroup n := by
  have hpow : pauliExpUnitary ((k : ℝ) * (Real.pi / 4)) P hP =
      (pauliExpUnitary (Real.pi / 4) P hP) ^ k := by
    apply Subtype.ext
    have hnat : ∀ m : ℕ,
        ((pauliExpUnitary (Real.pi / 4) P hP ^ m : QubitUnitary n) : QubitMatrix n) =
        pauliExp ((m : ℝ) * (Real.pi / 4)) P := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Submonoid.coe_mul, ih, coe_pauliExpUnitary, ← pauliExp_add]
        congr 1; push_cast; ring
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · simpa using (hnat m).symm
    · rw [_root_.zpow_neg, zpow_natCast, coe_unitary_inv, hnat m, pauliExp_conjTranspose _ hP]
      simp [neg_mul]
  rw [hpow]
  exact (CliffordGroup n).zpow_mem (pauliExp_quarterPi_mem_cliffordGroup P hP) k

/-! ### 5. Clifford Decomposition Extent $\Omega(A)$ and Tensor Products (`main.tex:425-442`) -/

/-- A finite Clifford decomposition $A = \sum_{j=1}^k a_j C_j$ with $C_j \in \mathcal{C}_n$. -/
@[ext]
structure CliffordDecomp (n : ℕ) (A : QubitMatrix n) where
  /-- Number of Clifford terms in the decomposition. -/
  terms : ℕ
  /-- Complex expansion coefficients $a_j$. -/
  coeff : Fin terms → ℂ
  /-- Clifford unitaries $C_j \in \mathcal{C}_n$. -/
  gate : Fin terms → CliffordGroup n
  /-- Representation identity $A = \sum_j a_j C_j$. -/
  eq_sum : A = ∑ j : Fin terms, coeff j • (gate j : QubitMatrix n)

/-- The $\ell^1$-norm $\sum_j |a_j|$ of a Clifford decomposition. -/
def CliffordDecomp.l1Norm {n : ℕ} {A : QubitMatrix n} (d : CliffordDecomp n A) : ℝ :=
  ∑ j : Fin d.terms, ‖d.coeff j‖

theorem CliffordDecomp.l1Norm_eq {n : ℕ} {A : QubitMatrix n} (d : CliffordDecomp n A) :
    d.l1Norm = ∑ j : Fin d.terms, ‖d.coeff j‖ := by rfl

theorem CliffordDecomp.l1Norm_nonneg {n : ℕ} {A : QubitMatrix n} (d : CliffordDecomp n A) :
    0 ≤ d.l1Norm :=
  Finset.sum_nonneg fun j _ ↦ norm_nonneg (d.coeff j)

/-- The minimum 1-norm $\Omega(A)$ over all Clifford decompositions of $A$ (`main.tex:425`). -/
def cliffordExtent (n : ℕ) (A : QubitMatrix n) : ℝ :=
  sInf {r : ℝ | ∃ d : CliffordDecomp n A, d.l1Norm = r}

theorem cliffordExtent_eq (n : ℕ) (A : QubitMatrix n) :
    cliffordExtent n A = sInf {r : ℝ | ∃ d : CliffordDecomp n A, d.l1Norm = r} := by
  rfl

/-- A Clifford decomposition of $AB$ is contractive if its 1-norm is strictly less than
$\Omega(A)\Omega(B)$ (`main.tex:430`). -/
def IsContractiveDecomp {n : ℕ} {A B : QubitMatrix n} (d : CliffordDecomp n (A * B)) : Prop :=
  d.l1Norm < cliffordExtent n A * cliffordExtent n B

theorem isContractiveDecomp_iff {n : ℕ} {A B : QubitMatrix n} (d : CliffordDecomp n (A * B)) :
    IsContractiveDecomp d ↔ d.l1Norm < cliffordExtent n A * cliffordExtent n B := by rfl

/-- Canonical bitstring splitting
$\mathbb{F}_2^{m+k} \simeq \mathbb{F}_2^m \times \mathbb{F}_2^k$. -/
def splitBits (m k : ℕ) : (Fin (m + k) → ZMod 2) ≃ (Fin m → ZMod 2) × (Fin k → ZMod 2) where
  toFun x := (fun i ↦ x (Fin.castAdd k i), fun j ↦ x (Fin.natAdd m j))
  invFun p t :=
    if h : t.val < m then p.1 ⟨t.val, h⟩
    else p.2 ⟨t.val - m, by omega⟩
  left_inv x := by
    ext t
    by_cases h : t.val < m
    · simp [h, Fin.castAdd]
    · simp only [h, ↓reduceDIte, Fin.natAdd]
      congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    ext i
    · simp [Fin.castAdd, i.isLt]
    · have hnot : ¬ (m + i.val < m) := by omega
      simp [Fin.natAdd, hnot]

theorem splitBits_fst {m k : ℕ} (u : Fin (m + k) → ZMod 2) :
    (splitBits m k u).1 = fun i ↦ u (Fin.castAdd k i) := by
  rfl

theorem splitBits_snd {m k : ℕ} (u : Fin (m + k) → ZMod 2) :
    (splitBits m k u).2 = fun j ↦ u (Fin.natAdd m j) := by
  rfl

/-- Multi-qubit Kronecker tensor product $A \otimes B$ on $m + k$ qubits. -/
def qubitKron {m k : ℕ} (A : QubitMatrix m) (B : QubitMatrix k) : QubitMatrix (m + k) :=
  Matrix.of fun u v ↦
    A (splitBits m k u).1 (splitBits m k v).1 * B (splitBits m k u).2 (splitBits m k v).2

theorem qubitKron_apply {m k : ℕ} (A : QubitMatrix m) (B : QubitMatrix k)
    (u v : Fin (m + k) → ZMod 2) :
    qubitKron A B u v =
      A (splitBits m k u).1 (splitBits m k v).1 * B (splitBits m k u).2 (splitBits m k v).2 := by
  rfl

theorem qubitKron_one (m k : ℕ) :
    qubitKron (1 : QubitMatrix m) (1 : QubitMatrix k) = (1 : QubitMatrix (m + k)) := by
  ext u v
  simp only [qubitKron_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv; simp
  · have hne : (splitBits m k u).1 ≠ (splitBits m k v).1 ∨
        (splitBits m k u).2 ≠ (splitBits m k v).2 := by
      by_contra hall
      push Not at hall
      exact huv ((splitBits m k).injective (Prod.ext hall.1 hall.2))
    rcases hne with h1 | h2
    · simp [huv, h1]
    · simp [huv, h2]

theorem qubitKron_mul {m k : ℕ} (A₁ A₂ : QubitMatrix m) (B₁ B₂ : QubitMatrix k) :
    qubitKron A₁ B₁ * qubitKron A₂ B₂ = qubitKron (A₁ * A₂) (B₁ * B₂) := by
  ext u v
  rw [Matrix.mul_apply, qubitKron_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (splitBits m k) _ _ fun w ↦ ?_
  simp only [qubitKron_apply]
  ring

theorem qubitKron_conjTranspose {m k : ℕ} (A : QubitMatrix m) (B : QubitMatrix k) :
    (qubitKron A B)ᴴ = qubitKron Aᴴ Bᴴ := by
  ext u v
  simp [qubitKron_apply, Matrix.conjTranspose_apply]

theorem qubitKron_add_left {m k : ℕ} (A₁ A₂ : QubitMatrix m) (B : QubitMatrix k) :
    qubitKron (A₁ + A₂) B = qubitKron A₁ B + qubitKron A₂ B := by
  ext u v; simp [qubitKron_apply, add_mul]

theorem qubitKron_add_right {m k : ℕ} (A : QubitMatrix m) (B₁ B₂ : QubitMatrix k) :
    qubitKron A (B₁ + B₂) = qubitKron A B₁ + qubitKron A B₂ := by
  ext u v; simp [qubitKron_apply, mul_add]

theorem qubitKron_smul_left {m k : ℕ} (c : ℂ) (A : QubitMatrix m) (B : QubitMatrix k) :
    qubitKron (c • A) B = c • qubitKron A B := by
  ext u v; simp [qubitKron_apply, mul_assoc]

theorem qubitKron_smul_right {m k : ℕ} (c : ℂ) (A : QubitMatrix m) (B : QubitMatrix k) :
    qubitKron A (c • B) = c • qubitKron A B := by
  ext u v; simp [qubitKron_apply]; ring

/-- Trace is multiplicative under `qubitKron`. -/
theorem trace_qubitKron {m k : ℕ} (A : QubitMatrix m) (B : QubitMatrix k) :
    (qubitKron A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (splitBits m k) _ _ fun u ↦ by simp [qubitKron_apply]

/-- Tensor product of two Pauli operators matches `qubitKron`. -/
def pauliKron {m k : ℕ} (P : PauliOp (Fin m)) (Q : PauliOp (Fin k)) : PauliOp (Fin (m + k)) where
  phase := P.phase + Q.phase
  xVec := (splitBits m k).symm (P.xVec, Q.xVec)
  zVec := (splitBits m k).symm (P.zVec, Q.zVec)

theorem toMatrix_pauliKron {m k : ℕ} (P : PauliOp (Fin m)) (Q : PauliOp (Fin k)) :
    (pauliKron P Q).toMatrix = qubitKron P.toMatrix Q.toMatrix := by
  have hI : ∀ α β : ZMod 4,
      (Complex.I : ℂ) ^ (α + β).val = Complex.I ^ α.val * Complex.I ^ β.val := by
    intro α β
    have h4 : ∀ n : ℕ, (Complex.I : ℂ) ^ n = Complex.I ^ (n % 4) := fun n ↦ by
      conv_lhs => rw [← Nat.div_add_mod n 4]
      rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
    rw [← pow_add, h4 (α + β).val, h4 (α.val + β.val)]
    congr 1; revert α β; decide
  ext u v
  simp only [PauliOp.toMatrix_apply, pauliKron, qubitKron_apply]
  have hsplit_add : splitBits m k (v + (splitBits m k).symm (P.xVec, Q.xVec)) =
      ((splitBits m k v).1 + P.xVec, (splitBits m k v).2 + Q.xVec) := by
    ext i
    · change v (Fin.castAdd k i) +
        (if h : (Fin.castAdd k i).val < m then P.xVec ⟨(Fin.castAdd k i).val, h⟩
          else Q.xVec ⟨(Fin.castAdd k i).val - m, by omega⟩) =
        v (Fin.castAdd k i) + P.xVec i
      have hlt : (Fin.castAdd k i).val < m := i.isLt
      simp only [hlt, ↓reduceDIte]
      rfl
    · have hnot : ¬ (Fin.natAdd m i).val < m := by simp [Fin.natAdd]
      change v (Fin.natAdd m i) +
        (if h : (Fin.natAdd m i).val < m then P.xVec ⟨(Fin.natAdd m i).val, h⟩
          else Q.xVec ⟨(Fin.natAdd m i).val - m, by omega⟩) =
        v (Fin.natAdd m i) + Q.xVec i
      rw [dite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
      congr 2; apply Fin.ext; simp [Fin.natAdd]
  have heq_iff : u = v + (splitBits m k).symm (P.xVec, Q.xVec) ↔
      (splitBits m k u).1 = (splitBits m k v).1 + P.xVec ∧
        (splitBits m k u).2 = (splitBits m k v).2 + Q.xVec := by
    rw [← (splitBits m k).injective.eq_iff, hsplit_add, Prod.ext_iff]
  by_cases hu : u = v + (splitBits m k).symm (P.xVec, Q.xVec)
  · have ⟨h1, h2⟩ := heq_iff.mp hu
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hu).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h h2).elim), hI]
    have hprod : (∏ q : Fin (m + k),
        (-1 : ℂ) ^ (((splitBits m k).symm (P.zVec, Q.zVec) q * v q).val)) =
        (∏ i : Fin m, (-1 : ℂ) ^ (P.zVec i * (splitBits m k v).1 i).val) *
        (∏ j : Fin k, (-1 : ℂ) ^ (Q.zVec j * (splitBits m k v).2 j).val) := by
      rw [Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [splitBits, i.isLt]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hnot : ¬ (m + j.val < m) := by omega
        simp [splitBits, hnot]
    rw [hprod]; ring
  · have hnot : ¬ ((splitBits m k u).1 = (splitBits m k v).1 + P.xVec ∧
        (splitBits m k u).2 = (splitBits m k v).2 + Q.xVec) := fun h ↦ hu (heq_iff.mpr h)
    by_cases h1 : (splitBits m k u).1 = (splitBits m k v).1 + P.xVec
    · have h2 : (splitBits m k u).2 ≠ (splitBits m k v).2 + Q.xVec := fun h2 ↦ hnot ⟨h1, h2⟩
      simp [hu, h1, h2]
    · simp [hu, h1]

/-- Tensor product of two unitaries is unitary. -/
def unitaryKron {m k : ℕ} (U : QubitUnitary m) (V : QubitUnitary k) : QubitUnitary (m + k) :=
  ⟨qubitKron U.1 V.1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, qubitKron_conjTranspose,
      qubitKron_mul, unitary_mul_conjTranspose, unitary_mul_conjTranspose, qubitKron_one]⟩

@[simp] theorem coe_unitaryKron {m k : ℕ} (U : QubitUnitary m) (V : QubitUnitary k) :
    (unitaryKron U V : QubitMatrix (m + k)) = qubitKron U.1 V.1 := by
  rfl

/-- Tensor product of two Clifford unitaries is a Clifford unitary. -/
theorem unitaryKron_mem_cliffordGroup {m k : ℕ} (U : CliffordGroup m) (V : CliffordGroup k) :
    unitaryKron U.1 V.1 ∈ CliffordGroup (m + k) := by
  intro P
  let P₁ : PauliOp (Fin m) := ⟨P.phase, (splitBits m k P.xVec).1, (splitBits m k P.zVec).1⟩
  let P₂ : PauliOp (Fin k) := ⟨0, (splitBits m k P.xVec).2, (splitBits m k P.zVec).2⟩
  have hP : P = pauliKron P₁ P₂ := by
    ext i <;> simp [pauliKron, P₁, P₂]
  obtain ⟨Q₁, hQ₁⟩ := U.2 P₁
  obtain ⟨Q₂, hQ₂⟩ := V.2 P₂
  refine ⟨pauliKron Q₁ Q₂, ?_⟩
  rw [hP, toMatrix_pauliKron, toMatrix_pauliKron, coe_unitaryKron, qubitKron_conjTranspose,
    qubitKron_mul, qubitKron_mul, hQ₁, hQ₂]

end Papers.arxiv_1902_02359
