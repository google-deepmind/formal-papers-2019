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

public import Papers.arxiv_1902_02359.CHForm

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Clifford Recompilation and Canonical Form (`arXiv:1902.02359`)

This module formalizes the Clifford recompilation procedure of Section 2 (`main.tex:253-316`) and
the canonical form of Clifford+$e^{i\theta P}$ circuits from Section 3 (`main.tex:465-483`).

## Main definitions

* `layeredCircuit`, `cliffordSuffixProd`, `cliffordAllProd`, `pulledGate`, `prodGates` — layered
  Clifford + non-Clifford circuit representation (Eq. (4), `main.tex:257`) and
  its recompiled form (Eq. (5), `main.tex:262`).
* `PauliExpTerm`, `CliffordPauliExpTerm`, `pauliExpProd`, `cliffordPauliExpProd`,
  `applyCliffordPauliExpSeqCH` — exponentiated-Pauli decompositions and their sequential CH-form
  updates (Eq. (10), `main.tex:294-316`).

## Main results

* `layeredCircuit_eq_pulled` & `layeredCircuit_apply_zeroState` — Eqs. (5) and
  (6) (`main.tex:261-269`): pulling all non-Clifford gates past the Clifford
  layers and absorbing all Cliffords into a stabilizer state $\ket{\phi} = C_{m:0}\ket{0^n}$.
* `clifford_conj_pauliExp_unsigned` & `recompiled_clifford_decomp` — Eq. (10)
  (`main.tex:294-305`): conjugating a product of Pauli
  exponentials by a Clifford produces a product of Pauli exponentials with $\theta' \in
  \{\pm\theta\}$
  and unsigned Hermitian Paulis.
* `applyCliffordPauliExpSeqCH_correct` & `applyCliffordPauliExpSeqCH_ops_le` — $O(m n^2)$ CH-form
  update complexity for recompiled trajectories (`main.tex:315-316, 345`).
* `pauliExpUnitary_mem_cliffordGroup_iff` — exact Clifford criterion for Pauli exponentials:
  for non-scalar Hermitian $P$, $e^{i\theta P} \in \mathcal{C}_n \iff \theta \in (\pi/4)\mathbb{Z}$
  (`main.tex:473`).
* `clifford_pauliExp_canonical_form` — canonical form Eq. (19)
  (`main.tex:469-483`): reducing any $m$-gate Clifford+$e^{i\theta P}$ circuit output to
  $e^{i\theta'_r Q'_r} \cdots e^{i\theta'_1 Q'_1}\ket{\phi'}$ with $r \le m$, $\theta'_j \in
  (0,\pi/4)$,
  non-scalar Hermitian $Q'_j$, and stabilizer state $\ket{\phi'}$.
-/

public section

noncomputable section

open Complex Finset Matrix
open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_1902_02359

open InformationTheory.Coding

/-! ### 1. Circuit Pulling -/

/-- Product of $m$ unitaries $U_{m-1} \cdots U_0$ in operator-application order. -/
def prodGates {n : ℕ} : ∀ {m : ℕ}, (Fin m → QubitUnitary n) → QubitUnitary n
  | 0, _ => 1
  | _ + 1, U => U (Fin.last _) * prodGates (fun i ↦ U i.castSucc)

/-- Layered circuit $C_m U_m C_{m-1} U_{m-1} \cdots C_1 U_1 C_0$ (Eq. (4),
`main.tex:257`). Here `U i` (0-indexed) sits between `C i.castSucc` on its right and `C i.succ`
on its left. -/
def layeredCircuit {n : ℕ} :
    ∀ {m : ℕ}, (Fin (m + 1) → CliffordGroup n) → (Fin m → QubitUnitary n) → QubitUnitary n
  | 0, C, _ => (C 0).1
  | _ + 1, C, U =>
      (C (Fin.last _)).1 * U (Fin.last _) *
        layeredCircuit (fun i ↦ C i.castSucc) (fun i ↦ U i.castSucc)

/-- Cumulative product $C_{m:0} = C_m C_{m-1} \cdots C_0 \in \mathcal{C}_n$ (`main.tex:262`). -/
def cliffordAllProd {n : ℕ} : ∀ {m : ℕ}, (Fin (m + 1) → CliffordGroup n) → CliffordGroup n
  | 0, C => C 0
  | _ + 1, C => C (Fin.last _) * cliffordAllProd (fun i ↦ C i.castSucc)

/-- Suffix Clifford product $C_{m:i+1} = C_m C_{m-1} \cdots C_{i+1}$ sitting to the left of `U i`
(`main.tex:264`). -/
def cliffordSuffixProd {n : ℕ} :
    ∀ {m : ℕ}, (Fin (m + 1) → CliffordGroup n) → Fin m → CliffordGroup n
  | 0, _, i => Fin.elim0 i
  | _ + 1, C, i =>
      Fin.lastCases (C (Fin.last _))
        (fun j ↦ C (Fin.last _) * cliffordSuffixProd (fun k ↦ C k.castSucc) j) i

/-- Recompiled (pulled) non-Clifford gate $U'_i = C_{m:i+1} U_i C_{m:i+1}^\dagger$
(`main.tex:264`). -/
def pulledGate {n m : ℕ} (C : Fin (m + 1) → CliffordGroup n) (U : Fin m → QubitUnitary n)
    (i : Fin m) : QubitUnitary n :=
  (cliffordSuffixProd C i).1 * U i * ((cliffordSuffixProd C i).1)⁻¹

private lemma prodGates_conj {n m : ℕ} (W : QubitUnitary n) (U : Fin m → QubitUnitary n) :
    prodGates (fun i ↦ W * U i * W⁻¹) = W * prodGates U * W⁻¹ := by
  induction m with
  | zero => simp [prodGates]
  | succ m ih =>
    simp only [prodGates, ih]
    group

/-- Eq. (5) (`main.tex:261-264`): pulling all non-Clifford gates to the end of
the circuit gives $C_m U_m \cdots C_1 U_1 C_0 = U'_m \cdots U'_1 C_{m:0}$. -/
theorem layeredCircuit_eq_pulled {n m : ℕ} (C : Fin (m + 1) → CliffordGroup n)
    (U : Fin m → QubitUnitary n) :
    layeredCircuit C U = prodGates (pulledGate C U) * (cliffordAllProd C).1 := by
  induction m with
  | zero =>
    simp [layeredCircuit, prodGates, cliffordAllProd]
  | succ m ih =>
    simp only [layeredCircuit, prodGates, cliffordAllProd, Subgroup.coe_mul]
    rw [ih (fun i ↦ C i.castSucc) (fun i ↦ U i.castSucc)]
    have hlast : pulledGate C U (Fin.last m) =
        (C (Fin.last (m + 1))).1 * U (Fin.last m) * ((C (Fin.last (m + 1))).1)⁻¹ := by
      simp [pulledGate, cliffordSuffixProd]
    have hcast : (fun i : Fin m ↦ pulledGate C U i.castSucc) =
        fun i : Fin m ↦ (C (Fin.last (m + 1))).1 *
          pulledGate (fun k ↦ C k.castSucc) (fun k ↦ U k.castSucc) i *
          ((C (Fin.last (m + 1))).1)⁻¹ := by
      funext i
      simp only [pulledGate, cliffordSuffixProd, Fin.lastCases_castSucc, Subgroup.coe_mul,
        _root_.mul_inv_rev]
      group
    rw [hlast, hcast, prodGates_conj]
    group

/-- Eq. (6) (`main.tex:266-269`): the circuit output state equals
$U'_{m:1} \ket{\phi}$ where $\ket{\phi} = C_{m:0} \ket{0^n}$ is a stabilizer state. -/
theorem layeredCircuit_apply_zeroState {n m : ℕ} (C : Fin (m + 1) → CliffordGroup n)
    (U : Fin m → QubitUnitary n) :
    applyUnitary (layeredCircuit C U) (zeroState n) =
        applyUnitary (prodGates (pulledGate C U))
          (applyUnitary (cliffordAllProd C).1 (zeroState n)) ∧
      IsStabilizerState (applyUnitary (cliffordAllProd C).1 (zeroState n)) := by
  refine ⟨?_, (isStabilizerState_zeroState n).apply_clifford (cliffordAllProd C)⟩
  rw [layeredCircuit_eq_pulled, applyUnitary_mul]

/-! ### 2. Pauli-Exponential Recompilation (Eq. (10), `main.tex:294-316`) -/

/-- A single exponentiated Hermitian Pauli factor $\exp(i\theta P)$. -/
@[ext]
structure PauliExpTerm (n : ℕ) where
  /-- Rotation angle $\theta \in \mathbb{R}$. -/
  theta : ℝ
  /-- Hermitian Pauli generator $P$. -/
  pauli : PauliOp (Fin n)
  /-- Proof that $P$ is Hermitian ($P^2 = I$). -/
  hermitian : IsHermitianPauli pauli

/-- Unitary $\exp(i\theta P)$ represented by a `PauliExpTerm`. -/
def PauliExpTerm.toUnitary {n : ℕ} (t : PauliExpTerm n) : QubitUnitary n :=
  pauliExpUnitary t.theta t.pauli t.hermitian

/-- Ordered product $\prod_k \exp(i\theta_k P_k)$ of a list of Pauli exponentials. -/
def pauliExpProd {n : ℕ} : List (PauliExpTerm n) → QubitUnitary n
  | [] => 1
  | t :: ts => t.toUnitary * pauliExpProd ts

/-- A Clifford Pauli-exponential factor $\exp(i k \frac{\pi}{4} P)$ ($k \in \mathbb{Z}$). -/
@[ext]
structure CliffordPauliExpTerm (n : ℕ) where
  /-- Integer multiple $k \in \mathbb{Z}$ of $\pi/4$. -/
  steps : ℤ
  /-- Hermitian Pauli generator $P$. -/
  pauli : PauliOp (Fin n)
  /-- Proof that $P$ is Hermitian ($P^2 = I$). -/
  hermitian : IsHermitianPauli pauli

/-- Clifford unitary $\exp(i k \frac{\pi}{4} P) \in \mathcal{C}_n$. -/
def CliffordPauliExpTerm.toClifford {n : ℕ} (t : CliffordPauliExpTerm n) : CliffordGroup n :=
  ⟨pauliExpUnitary ((t.steps : ℝ) * (Real.pi / 4)) t.pauli t.hermitian,
    pauliExp_int_mul_quarterPi_mem_cliffordGroup t.steps t.pauli t.hermitian⟩

/-- Ordered product of Clifford Pauli exponentials. -/
def cliffordPauliExpProd {n : ℕ} : List (CliffordPauliExpTerm n) → CliffordGroup n
  | [] => 1
  | t :: ts => t.toClifford * cliffordPauliExpProd ts

/-- Every Hermitian Pauli $Q$ equals $\pm P'$ for the unsigned Hermitian Pauli
$P' = \mathrm{unsignedPauli}(Q_x, Q_z)$. -/
theorem hermitianPauli_eq_pm_unsigned {n : ℕ} {Q : PauliOp (Fin n)} (hQ : IsHermitianPauli Q) :
    Q = unsignedPauli Q.xVec Q.zVec ∨ Q = PauliOp.negOne * unsignedPauli Q.xVec Q.zVec :=
  eq_unsigned_or_negOne_mul_unsigned hQ

/-- Conjugating $\exp(i\theta P)$ by a Clifford $C$ yields $\exp(i\theta' P')$ where
$\theta' \in \{\pm \theta\}$ and $P'$ is an unsigned Hermitian Pauli (`main.tex:298-305`). -/
theorem clifford_conj_pauliExp_unsigned {n : ℕ} (C : CliffordGroup n) (θ : ℝ)
    {P : PauliOp (Fin n)} (hP : IsHermitianPauli P) :
    ∃ (θ' : ℝ) (P' : PauliOp (Fin n)),
      (θ' = θ ∨ θ' = -θ) ∧ P' = unsignedPauli P'.xVec P'.zVec ∧ IsHermitianPauli P' ∧
      (C.1 : QubitMatrix n) * pauliExp θ P * (C.1 : QubitMatrix n)ᴴ = pauliExp θ' P' := by
  obtain ⟨Q, hQh, hQeq⟩ := clifford_conj_hermitian C hP
  have hconj := unitary_conj_pauliExp_eq C.1 θ hQeq
  set P' := unsignedPauli Q.xVec Q.zVec
  have hP'_uns : P' = unsignedPauli P'.xVec P'.zVec := by
    simp [P']
  have hP'_herm : IsHermitianPauli P' := isHermitianPauli_unsignedPauli Q.xVec Q.zVec
  rcases hermitianPauli_eq_pm_unsigned hQh with hpos | hneg
  · exact ⟨θ, P', Or.inl rfl, hP'_uns, hP'_herm, by rw [hconj, hpos]⟩
  · refine ⟨-θ, P', Or.inr rfl, hP'_uns, hP'_herm, ?_⟩
    rw [hconj, hneg, pauliExp_negOne_mul θ hP'_herm]

/-- Eq. (10) (`main.tex:294-305`): conjugating a Clifford
decomposition whose terms are products of Pauli exponentials yields a decomposition of
$C U C^\dagger$ with the same coefficients, sign-flipped angles $\theta'_{jk} \in
\{\pm\theta_{jk}\}$,
and unsigned Hermitian Pauli generators. -/
theorem recompiled_clifford_decomp {n r : ℕ} (C : CliffordGroup n) (U : QubitMatrix n)
    (b : Fin r → ℂ) (terms : Fin r → List (PauliExpTerm n))
    (hU : U = ∑ j : Fin r, b j • (pauliExpProd (terms j) : QubitMatrix n)) :
    ∃ terms' : Fin r → List (PauliExpTerm n),
      (∀ j, (terms' j).length = (terms j).length) ∧
      (∀ j, List.Forall₂
        (fun t t' ↦ (t'.theta = t.theta ∨ t'.theta = -t.theta) ∧
          t'.pauli = unsignedPauli t'.pauli.xVec t'.pauli.zVec)
        (terms j) (terms' j)) ∧
      (C.1 : QubitMatrix n) * U * (C.1 : QubitMatrix n)ᴴ =
        ∑ j : Fin r, b j • (pauliExpProd (terms' j) : QubitMatrix n) := by
  have hlist : ∀ l : List (PauliExpTerm n),
      ∃ l' : List (PauliExpTerm n),
        l'.length = l.length ∧
        List.Forall₂
          (fun t t' ↦ (t'.theta = t.theta ∨ t'.theta = -t.theta) ∧
            t'.pauli = unsignedPauli t'.pauli.xVec t'.pauli.zVec) l l' ∧
        (C.1 : QubitMatrix n) * (pauliExpProd l : QubitMatrix n) * (C.1 : QubitMatrix n)ᴴ =
          (pauliExpProd l' : QubitMatrix n) := by
    intro l
    induction l with
    | nil =>
      refine ⟨[], rfl, List.Forall₂.nil, ?_⟩
      simp [pauliExpProd, unitary_mul_conjTranspose]
    | cons t ts ih =>
      obtain ⟨ts', hlen, hrel, hprod⟩ := ih
      obtain ⟨θ', P', hsign, huns, hherm, hconj⟩ :=
        clifford_conj_pauliExp_unsigned C t.theta t.hermitian
      let t' : PauliExpTerm n := ⟨θ', P', hherm⟩
      refine ⟨t' :: ts', by simp [hlen], List.Forall₂.cons ⟨hsign, huns⟩ hrel, ?_⟩
      simp only [pauliExpProd, Submonoid.coe_mul, PauliExpTerm.toUnitary, coe_pauliExpUnitary]
      calc
        (C.1 : QubitMatrix n) * (pauliExp t.theta t.pauli * (pauliExpProd ts : QubitMatrix n)) *
            (C.1 : QubitMatrix n)ᴴ
            = ((C.1 : QubitMatrix n) * pauliExp t.theta t.pauli * (C.1 : QubitMatrix n)ᴴ) *
              ((C.1 : QubitMatrix n) * (pauliExpProd ts : QubitMatrix n) *
                (C.1 : QubitMatrix n)ᴴ) := by
                simp only [Matrix.mul_assoc]
                congr 2
                rw [← Matrix.mul_assoc ((C.1 : QubitMatrix n)ᴴ), unitary_conjTranspose_mul,
                  Matrix.one_mul]
        _ = pauliExp θ' P' * (pauliExpProd ts' : QubitMatrix n) := by rw [hconj, hprod]
  choose terms' hlen hrel hprod using fun j ↦ hlist (terms j)
  refine ⟨terms', hlen, hrel, ?_⟩
  rw [hU, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hprod j]

/-- Sequentially update a CH-form under a list of Clifford Pauli exponentials
(applied right-to-left to match `cliffordPauliExpProd`), accumulating exact operation counts. -/
def applyCliffordPauliExpSeqCH {n : ℕ} (ch : CHForm n) :
    List (CliffordPauliExpTerm n) → CHForm n × ℕ
  | [] => (ch, 0)
  | t :: ts =>
    let (ch1, ops1) := applyCliffordPauliExpSeqCH ch ts
    let res := updateCHByPauliExp ch1 t.steps t.pauli
    (res.ch, ops1 + res.bitOps)

/-- Exactness of sequential CH-form updating under recompiled Clifford Pauli exponentials
(`main.tex:315-316`). -/
theorem applyCliffordPauliExpSeqCH_correct {n : ℕ} (ch : CHForm n)
    (ts : List (CliffordPauliExpTerm n)) :
    (applyCliffordPauliExpSeqCH ch ts).1.toState =
      applyUnitary (cliffordPauliExpProd ts).1 ch.toState := by
  induction ts with
  | nil =>
    dsimp only [applyCliffordPauliExpSeqCH, cliffordPauliExpProd]
    rw [Subgroup.coe_one, applyUnitary_one ch.toState]
  | cons t ts ih =>
    simp only [applyCliffordPauliExpSeqCH, cliffordPauliExpProd, Subgroup.coe_mul,
      applyUnitary_mul]
    rw [exponentialPauliUpdate_correct _ t.steps t.hermitian, ih, applyUnitary_eq_applyMatrix,
      applyUnitary_eq_applyMatrix]
    simp only [CliffordPauliExpTerm.toClifford, coe_pauliExpUnitary]

/-- $O(m n^2)$ CH-form trajectory update complexity (`main.tex:315-316, 345`):
updating a CH-form through $L$ Clifford Pauli-exponential factors takes at most
$L (9 n^2 + 23 n + 7)$ elementary bit/arithmetic operations (hence $O(m n^2)$ when $L = O(m)$). -/
theorem applyCliffordPauliExpSeqCH_ops_le {n : ℕ} (ch : CHForm n)
    (ts : List (CliffordPauliExpTerm n)) :
    (applyCliffordPauliExpSeqCH ch ts).2 ≤ ts.length * (9 * n ^ 2 + 23 * n + 7) := by
  induction ts with
  | nil => simp [applyCliffordPauliExpSeqCH]
  | cons t ts ih =>
    simp only [applyCliffordPauliExpSeqCH, List.length_cons]
    have hstep := (exponentialPauliUpdate_ops_le (applyCliffordPauliExpSeqCH ch ts).1
      t.steps t.pauli).2
    nlinarith

/-! ### 3. Clifford Criterion and Canonical Form (`main.tex:469-483`) -/

/-- Hilbert–Schmidt trace orthogonality of Pauli matrices:
$\mathrm{Tr}(P^\dagger Q) = 0$ whenever $(P_x, P_z) \neq (Q_x, Q_z)$. -/
theorem trace_pauli_conjTranspose_mul_eq_zero {n : ℕ} {P Q : PauliOp (Fin n)}
    (hne : P.xVec ≠ Q.xVec ∨ P.zVec ≠ Q.zVec) :
    (P.toMatrixᴴ * Q.toMatrix).trace = 0 := by
  rw [toMatrix_conjTranspose_eq_inv, ← PauliOp.toMatrix_mul]
  have hnonscalar : IsNonScalarPauli (P⁻¹ * Q) := by
    rw [isNonScalarPauli_iff]
    rcases hne with hx | hz
    · left
      intro h0
      apply hx
      ext i
      have hi := congrFun h0 i
      simp only [PauliOp.xVec_mul, PauliOp.xVec_inv, Pi.add_apply, Pi.zero_apply] at hi
      have h2 : P.xVec i + P.xVec i = 0 := (by decide : ∀ a : ZMod 2, a + a = 0) _
      calc P.xVec i = P.xVec i + (P.xVec i + Q.xVec i) := by rw [hi, add_zero]
        _ = (P.xVec i + P.xVec i) + Q.xVec i := by rw [add_assoc]
        _ = Q.xVec i := by rw [h2, zero_add]
    · right
      intro h0
      apply hz
      ext i
      have hi := congrFun h0 i
      simp only [PauliOp.zVec_mul, PauliOp.zVec_inv, Pi.add_apply, Pi.zero_apply] at hi
      have h2 : P.zVec i + P.zVec i = 0 := (by decide : ∀ a : ZMod 2, a + a = 0) _
      calc P.zVec i = P.zVec i + (P.zVec i + Q.zVec i) := by rw [hi, add_zero]
        _ = (P.zVec i + P.zVec i) + Q.zVec i := by rw [add_assoc]
        _ = Q.zVec i := by rw [h2, zero_add]
  exact trace_toMatrix_eq_zero_of_nonScalar hnonscalar

/-- Trace of $Q^\dagger Q$ is $2^n$ for any Pauli operator $Q$. -/
theorem trace_pauli_conjTranspose_mul_self {n : ℕ} (Q : PauliOp (Fin n)) :
    (Q.toMatrixᴴ * Q.toMatrix).trace = (2 : ℂ) ^ n := by
  have h1 : Q.toMatrixᴴ * Q.toMatrix = 1 := by
    rw [toMatrix_conjTranspose_eq_inv, ← PauliOp.toMatrix_mul, inv_mul_cancel, PauliOp.toMatrix_one]
  rw [h1, Matrix.trace_one, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  norm_cast

/-- Exact Clifford criterion for Pauli exponentials (`main.tex:473`):
for any non-scalar Hermitian Pauli $P$, $\exp(i\theta P) \in \mathcal{C}_n$ if and only if
$\theta \in (\pi/4)\mathbb{Z}$. -/
theorem pauliExpUnitary_mem_cliffordGroup_iff {n : ℕ} (θ : ℝ) {P : PauliOp (Fin n)}
    (hP : IsHermitianPauli P) (hns : IsNonScalarPauli P) :
    pauliExpUnitary θ P hP ∈ CliffordGroup n ↔ ∃ k : ℤ, θ = (k : ℝ) * (Real.pi / 4) := by
  constructor
  · intro hC
    obtain ⟨Q, _, hanti⟩ := exists_anticommuting_hermitian hns
    obtain ⟨R, hR⟩ := (isClifford_iff.mp (mem_cliffordGroup_iff.mp hC)) Q
    have hconj := pauliExp_conj_of_anticommute θ hP hanti
    have hEq : (Real.cos (2 * θ) : ℂ) • Q.toMatrix +
        (Real.sin (2 * θ) : ℂ) • (pauliPhaseI * P * Q).toMatrix = R.toMatrix := by
      rw [coe_pauliExpUnitary, pauliExp_conjTranspose θ hP] at hR
      rw [← hR, hconj]
      simp only [PauliOp.toMatrix_mul, toMatrix_pauliPhaseI, Matrix.smul_mul, Matrix.one_mul,
        smul_smul]
      congr 2; ring
    have hdiff : Q.xVec ≠ (pauliPhaseI * P * Q).xVec ∨ Q.zVec ≠ (pauliPhaseI * P * Q).zVec := by
      rcases (isNonScalarPauli_iff P).mp hns with hx | hz
      · left; intro heq; apply hx; ext i
        have hi := congrFun heq i
        simp only [PauliOp.xVec_mul, pauliPhaseI_xVec, Pi.add_apply, zero_add] at hi
        have h2 : Q.xVec i + Q.xVec i = 0 := (by decide : ∀ a : ZMod 2, a + a = 0) _
        calc P.xVec i = (P.xVec i + Q.xVec i) + Q.xVec i := by rw [add_assoc, h2, add_zero]
          _ = Q.xVec i + Q.xVec i := by rw [← hi]
          _ = 0 := h2
      · right; intro heq; apply hz; ext i
        have hi := congrFun heq i
        simp only [PauliOp.zVec_mul, pauliPhaseI_zVec, Pi.add_apply, zero_add] at hi
        have h2 : Q.zVec i + Q.zVec i = 0 := (by decide : ∀ a : ZMod 2, a + a = 0) _
        calc P.zVec i = (P.zVec i + Q.zVec i) + Q.zVec i := by rw [add_assoc, h2, add_zero]
          _ = Q.zVec i + Q.zVec i := by rw [← hi]
          _ = 0 := h2
    have htrQ : (Q.toMatrixᴴ * R.toMatrix).trace = (Real.cos (2 * θ) : ℂ) * (2 : ℂ) ^ n := by
      rw [← hEq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, trace_pauli_conjTranspose_mul_self Q,
        trace_pauli_conjTranspose_mul_eq_zero hdiff]
      simp
    have htrPQ : ((pauliPhaseI * P * Q).toMatrixᴴ * R.toMatrix).trace =
        (Real.sin (2 * θ) : ℂ) * (2 : ℂ) ^ n := by
      have hdiff' : (pauliPhaseI * P * Q).xVec ≠ Q.xVec ∨
          (pauliPhaseI * P * Q).zVec ≠ Q.zVec := by
        rcases hdiff with h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      rw [← hEq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, trace_pauli_conjTranspose_mul_eq_zero hdiff',
        trace_pauli_conjTranspose_mul_self]
      simp
    have h2ne : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    have hzero : Real.cos (2 * θ) = 0 ∨ Real.sin (2 * θ) = 0 := by
      by_cases hQR : Q.xVec = R.xVec ∧ Q.zVec = R.zVec
      · right
        have hne' : (pauliPhaseI * P * Q).xVec ≠ R.xVec ∨
            (pauliPhaseI * P * Q).zVec ≠ R.zVec := by
          rw [← hQR.1, ← hQR.2]
          rcases hdiff with h | h
          · exact Or.inl h.symm
          · exact Or.inr h.symm
        have h0 := trace_pauli_conjTranspose_mul_eq_zero hne'
        rw [htrPQ] at h0
        have hsc : (Real.sin (2 * θ) : ℂ) = 0 := (mul_eq_zero.mp h0).resolve_right h2ne
        exact Complex.ofReal_eq_zero.mp hsc
      · left
        have hne' : Q.xVec ≠ R.xVec ∨ Q.zVec ≠ R.zVec := by tauto
        have h0 := trace_pauli_conjTranspose_mul_eq_zero hne'
        rw [htrQ] at h0
        have hcc : (Real.cos (2 * θ) : ℂ) = 0 := (mul_eq_zero.mp h0).resolve_right h2ne
        exact Complex.ofReal_eq_zero.mp hcc
    have hsin4 : Real.sin (4 * θ) = 0 := by
      have : 4 * θ = 2 * (2 * θ) := by ring
      rw [this, Real.sin_two_mul]
      rcases hzero with hc | hs
      · rw [hc]; ring
      · rw [hs]; ring
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin4
    refine ⟨k, ?_⟩
    linarith
  · rintro ⟨k, rfl⟩
    exact pauliExp_int_mul_quarterPi_mem_cliffordGroup k P hP

/-- Conjugating a non-scalar Hermitian Pauli by a Clifford preserves non-scalarity and
Hermiticity. -/
theorem clifford_conj_nonScalar_hermitian {n : ℕ} (C : CliffordGroup n) {P : PauliOp (Fin n)}
    (hP : IsHermitianPauli P) (hns : IsNonScalarPauli P) :
    ∃ P' : PauliOp (Fin n), IsHermitianPauli P' ∧ IsNonScalarPauli P' ∧
      (C.1 : QubitMatrix n) * P.toMatrix * (C.1 : QubitMatrix n)ᴴ = P'.toMatrix := by
  obtain ⟨P', hP', hEq⟩ := clifford_conj_hermitian C hP
  refine ⟨P', hP', ?_, hEq⟩
  rw [isNonScalarPauli_iff]
  by_contra hsc
  push Not at hsc
  have htr0 := trace_toMatrix_eq_zero_of_nonScalar hns
  have htr_eq : P'.toMatrix.trace = P.toMatrix.trace := by
    rw [← hEq, Matrix.trace_mul_cycle, unitary_conjTranspose_mul, Matrix.one_mul]
  rw [htr0] at htr_eq
  rcases hsc with ⟨hx, hz⟩
  have hdiag : P'.toMatrix = (Complex.I ^ P'.phase.val) • (1 : QubitMatrix n) := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp [PauliOp.toMatrix_apply, hx, hz]
    · simp [PauliOp.toMatrix_apply, hx, huv]
  rw [hdiag, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fun, ZMod.card,
    Fintype.card_fin] at htr_eq
  have hI : (Complex.I : ℂ) ^ P'.phase.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have h2 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := by norm_cast; exact pow_ne_zero n (by norm_num)
  simp only [smul_eq_mul] at htr_eq
  exact mul_ne_zero hI h2 htr_eq

/-- Pulling a Clifford unitary $C$ to the right past a list of canonical Pauli-exponential gates
preserves the length, angles, Hermiticity, and non-scalarity. -/
private lemma pull_clifford_past_canonical {n : ℕ} (C : CliffordGroup n)
    (ts : List (PauliExpTerm n))
    (hcan : ∀ t ∈ ts, IsNonScalarPauli t.pauli ∧ 0 < t.theta ∧ t.theta < Real.pi / 4) :
    ∃ ts' : List (PauliExpTerm n),
      ts'.length = ts.length ∧
      (∀ t ∈ ts', IsNonScalarPauli t.pauli ∧ 0 < t.theta ∧ t.theta < Real.pi / 4) ∧
      (C.1 : QubitMatrix n) * (pauliExpProd ts : QubitMatrix n) =
        (pauliExpProd ts' : QubitMatrix n) * (C.1 : QubitMatrix n) := by
  induction ts with
  | nil =>
    refine ⟨[], rfl, fun _ h ↦ (List.not_mem_nil h).elim, ?_⟩
    simp [pauliExpProd]
  | cons t ts ih =>
    have ht := hcan t List.mem_cons_self
    obtain ⟨ts', hlen, hcan', hpull⟩ := ih fun s hs ↦ hcan s (List.mem_cons_of_mem t hs)
    obtain ⟨P', hherm', hns', hconj⟩ := clifford_conj_nonScalar_hermitian C t.hermitian ht.1
    let t' : PauliExpTerm n := ⟨t.theta, P', hherm'⟩
    refine ⟨t' :: ts', by simp [hlen], ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨hns', ht.2⟩
      · exact hcan' s hs'
    · have hexp := unitary_conj_pauliExp_eq C.1 t.theta hconj
      have hcomm : (C.1 : QubitMatrix n) * pauliExp t.theta t.pauli =
          pauliExp t.theta P' * (C.1 : QubitMatrix n) := by
        calc
          (C.1 : QubitMatrix n) * pauliExp t.theta t.pauli
              = ((C.1 : QubitMatrix n) * pauliExp t.theta t.pauli * (C.1 : QubitMatrix n)ᴴ) *
                  (C.1 : QubitMatrix n) := by
                  simp only [Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.mul_one]
          _ = pauliExp t.theta P' * (C.1 : QubitMatrix n) := by rw [hexp]
      simp only [pauliExpProd, Submonoid.coe_mul, PauliExpTerm.toUnitary, coe_pauliExpUnitary, t']
      rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hpull, ← Matrix.mul_assoc]

/-- Canonical form of Clifford+$e^{i\theta P}$ circuits (Eq. (19),
`main.tex:469-483`): any circuit with $m$ arbitrary Pauli exponentials $\exp(i\theta_j P_j)$
interleaved with arbitrary Cliffords $C_0, \dots, C_m$ prepares
$e^{i\theta'_r Q'_r} \cdots e^{i\theta'_1 Q'_1}\ket{\phi'}$ with $r \le m$,
$\theta'_j \in (0, \pi/4)$, non-scalar Hermitian $Q'_j$, and stabilizer state $\ket{\phi'}$. -/
theorem clifford_pauliExp_canonical_form {n m : ℕ}
    (C : Fin (m + 1) → CliffordGroup n) (U : Fin m → PauliExpTerm n) :
    ∃ (ts : List (PauliExpTerm n)) (φ : QubitState n),
      ts.length ≤ m ∧
      (∀ t ∈ ts, IsNonScalarPauli t.pauli ∧ 0 < t.theta ∧ t.theta < Real.pi / 4) ∧
      IsStabilizerState φ ∧
      applyUnitary (layeredCircuit C (fun i ↦ (U i).toUnitary)) (zeroState n) =
        applyUnitary (pauliExpProd ts) φ := by
  have hreduce_list : ∀ (l : List (PauliExpTerm n)) (φ₀ : QubitState n),
      IsStabilizerState φ₀ →
      ∃ (ts : List (PauliExpTerm n)) (φ : QubitState n),
        ts.length ≤ l.length ∧
        (∀ t ∈ ts, IsNonScalarPauli t.pauli ∧ 0 < t.theta ∧ t.theta < Real.pi / 4) ∧
        IsStabilizerState φ ∧
        applyUnitary (pauliExpProd l) φ₀ = applyUnitary (pauliExpProd ts) φ := by
    intro l
    induction l with
    | nil =>
      intro φ₀ hφ₀
      exact ⟨[], φ₀, le_rfl, fun _ h ↦ (List.not_mem_nil h).elim, hφ₀, rfl⟩
    | cons t rest ih =>
      intro φ₀ hφ₀
      obtain ⟨ts, φ, hlen, hcan, hφ, hrec⟩ := ih φ₀ hφ₀
      simp only [pauliExpProd, applyUnitary_mul, hrec]
      by_cases hns : IsNonScalarPauli t.pauli
      · have hpi4_pos : (0 : ℝ) < Real.pi / 4 := by positivity
        let k : ℤ := ⌊t.theta / (Real.pi / 4)⌋
        let α : ℝ := t.theta - (k : ℝ) * (Real.pi / 4)
        have hα_nonneg : 0 ≤ α := by
          have hk := Int.floor_le (t.theta / (Real.pi / 4))
          have hmul := (le_div_iff₀ hpi4_pos).mp hk
          dsimp only [α, k]; linarith
        have hα_lt : α < Real.pi / 4 := by
          have hk := Int.lt_floor_add_one (t.theta / (Real.pi / 4))
          have hmul := (div_lt_iff₀ hpi4_pos).mp hk
          dsimp only [α, k]; linarith
        let Ck : CliffordGroup n :=
          ⟨pauliExpUnitary ((k : ℝ) * (Real.pi / 4)) t.pauli t.hermitian,
            pauliExp_int_mul_quarterPi_mem_cliffordGroup k t.pauli t.hermitian⟩
        have hsplit : t.toUnitary = pauliExpUnitary α t.pauli t.hermitian * Ck.1 := by
          apply Subtype.ext
          simp only [PauliExpTerm.toUnitary, Submonoid.coe_mul, coe_pauliExpUnitary, Ck,
            ← pauliExp_add]
          congr 1; simp only [α]; ring
        obtain ⟨ts', hlen', hcan', hpull⟩ := pull_clifford_past_canonical Ck ts hcan
        have hpull_vec : applyUnitary Ck.1 (applyUnitary (pauliExpProd ts) φ) =
            applyUnitary (pauliExpProd ts') (applyUnitary Ck.1 φ) := by
          rw [applyUnitary_eq_applyMatrix, applyUnitary_eq_applyMatrix, ← applyMatrix_mul,
            hpull, applyMatrix_mul, ← applyUnitary_eq_applyMatrix, ← applyUnitary_eq_applyMatrix]
        by_cases hα0 : α = 0
        · refine ⟨ts', applyUnitary Ck.1 φ, by rw [hlen', List.length_cons]; omega, hcan',
            hφ.apply_clifford Ck, ?_⟩
          rw [hsplit, applyUnitary_mul, hpull_vec]
          have h1 : pauliExpUnitary α t.pauli t.hermitian = 1 := by
            apply Subtype.ext; simp [hα0]
          rw [h1, applyUnitary_one]
        · have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg (Ne.symm hα0)
          let t' : PauliExpTerm n := ⟨α, t.pauli, t.hermitian⟩
          refine ⟨t' :: ts', applyUnitary Ck.1 φ, by simp [hlen', hlen], ?_,
            hφ.apply_clifford Ck, ?_⟩
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact ⟨hns, hα_pos, hα_lt⟩
            · exact hcan' s hs'
          · rw [hsplit, applyUnitary_mul, hpull_vec]
            simp only [pauliExpProd, applyUnitary_mul, PauliExpTerm.toUnitary, t']
      · -- Scalar Hermitian Pauli ($P = \pm I$): $\exp(i\theta P)$ is Clifford.
        have hsc : t.pauli.xVec = 0 ∧ t.pauli.zVec = 0 := by
          rw [isNonScalarPauli_iff] at hns
          push Not at hns; exact hns
        have hC_scalar : t.toUnitary ∈ CliffordGroup n := by
          rw [mem_cliffordGroup_iff, isClifford_iff]
          intro Q
          refine ⟨Q, ?_⟩
          have hcomm : Commute t.pauli Q := by
            rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
            simp [hsc.1, hsc.2]
          simpa [PauliExpTerm.toUnitary, pauliExp_conjTranspose _ t.hermitian] using
            pauliExp_conj_of_commute t.theta t.hermitian hcomm
        let Cs : CliffordGroup n := ⟨t.toUnitary, hC_scalar⟩
        obtain ⟨ts', hlen', hcan', hpull⟩ := pull_clifford_past_canonical Cs ts hcan
        refine ⟨ts', applyUnitary Cs.1 φ, by rw [hlen', List.length_cons]; omega, hcan',
          hφ.apply_clifford Cs, ?_⟩
        rw [applyUnitary_eq_applyMatrix, applyUnitary_eq_applyMatrix, ← applyMatrix_mul]
        change applyMatrix ((Cs.1 : QubitMatrix n) * (pauliExpProd ts : QubitMatrix n)) φ = _
        rw [hpull, applyMatrix_mul, ← applyUnitary_eq_applyMatrix, ← applyUnitary_eq_applyMatrix]
  -- Convert `prodGates (pulledGate C U)` into a list of `m` `PauliExpTerm`s.
  have hbuild_list : ∀ {k : ℕ} (C' : Fin (k + 1) → CliffordGroup n) (U' : Fin k → PauliExpTerm n),
      ∃ l : List (PauliExpTerm n),
        l.length = k ∧
        pauliExpProd l = prodGates (pulledGate C' (fun i ↦ (U' i).toUnitary)) := by
    intro k
    induction k with
    | zero =>
      intro C' U'
      exact ⟨[], rfl, rfl⟩
    | succ k ih =>
      intro C' U'
      obtain ⟨l0, hlen0, hprod0⟩ := ih (fun i ↦ C' i.castSucc) (fun i ↦ U' i.castSucc)
      let W : CliffordGroup n := C' (Fin.last (k + 1))
      -- Conjugate `l0` by `W`:
      have hconj_list : ∀ l : List (PauliExpTerm n),
          ∃ l' : List (PauliExpTerm n),
            l'.length = l.length ∧
            pauliExpProd l' = W.1 * pauliExpProd l * W.1⁻¹ := by
        intro l
        induction l with
        | nil =>
          exact ⟨[], rfl, by simp [pauliExpProd]⟩
        | cons a as ihas =>
          obtain ⟨as', hlena, hproda⟩ := ihas
          obtain ⟨Q, hQh, hQeq⟩ := clifford_conj_hermitian W a.hermitian
          let a' : PauliExpTerm n := ⟨a.theta, Q, hQh⟩
          refine ⟨a' :: as', by simp [hlena], ?_⟩
          apply Subtype.ext
          simp only [pauliExpProd, Submonoid.coe_mul, hproda, PauliExpTerm.toUnitary,
            coe_pauliExpUnitary, coe_unitary_inv, a']
          have hexp := unitary_conj_pauliExp_eq W.1 a.theta hQeq
          rw [← hexp]
          simp only [Matrix.mul_assoc]
          congr 2
          rw [← Matrix.mul_assoc ((W.1 : QubitMatrix n)ᴴ), unitary_conjTranspose_mul,
            Matrix.one_mul]
      obtain ⟨l0', hlen0', hprod0'⟩ := hconj_list l0
      obtain ⟨Qlast, hQlast_h, hQlast_eq⟩ := clifford_conj_hermitian W (U' (Fin.last k)).hermitian
      let tlast : PauliExpTerm n := ⟨(U' (Fin.last k)).theta, Qlast, hQlast_h⟩
      refine ⟨tlast :: l0', by simp [hlen0', hlen0], ?_⟩
      apply Subtype.ext
      have hlast_eq : (pulledGate C' (fun i ↦ (U' i).toUnitary) (Fin.last k) : QubitMatrix n) =
          pauliExp (U' (Fin.last k)).theta Qlast := by
        simp only [pulledGate, cliffordSuffixProd, Fin.lastCases_last, Submonoid.coe_mul,
          coe_unitary_inv, PauliExpTerm.toUnitary, coe_pauliExpUnitary]
        exact unitary_conj_pauliExp_eq W.1 _ hQlast_eq
      have hrest_eq : prodGates (fun i : Fin k ↦
          pulledGate C' (fun j ↦ (U' j).toUnitary) i.castSucc) = pauliExpProd l0' := by
        rw [hprod0', hprod0]
        have hcast : (fun i : Fin k ↦ pulledGate C' (fun j ↦ (U' j).toUnitary) i.castSucc) =
            fun i : Fin k ↦ W.1 *
              pulledGate (fun j ↦ C' j.castSucc) (fun j ↦ (U' j.castSucc).toUnitary) i *
              W.1⁻¹ := by
          funext i
          simp only [pulledGate, cliffordSuffixProd, Fin.lastCases_castSucc, Subgroup.coe_mul,
            _root_.mul_inv_rev, W]
          group
        rw [hcast, prodGates_conj]
      simp only [pauliExpProd, prodGates, Submonoid.coe_mul]
      rw [hlast_eq, hrest_eq]
      simp [tlast, PauliExpTerm.toUnitary]
  obtain ⟨l, hlen_l, hprod_l⟩ := hbuild_list C U
  have ⟨hstate, hstab⟩ := layeredCircuit_apply_zeroState C (fun i ↦ (U i).toUnitary)
  obtain ⟨ts, φ, hlen_ts, hcan_ts, hφ_stab, hred⟩ := hreduce_list l _ hstab
  refine ⟨ts, φ, hlen_l ▸ hlen_ts, hcan_ts, hφ_stab, ?_⟩
  rw [hstate, ← hprod_l, hred]

end Papers.arxiv_1902_02359
