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

public import Papers.arxiv_1902_02359.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Elementary Clifford Gates and Stabilizer CH-Form (`arXiv:1902.02359`)

This module constructs the elementary Clifford gates ($H$, $S$, $CZ$, $CNOT$), proves the
Pauli-exponential decompositions of Eq. (8) (`main.tex:282-284`),
and defines stabilizer states, C-type and H-type Cliffords, C-type stabilizer tableaux, and the
CH-form $\ket{\phi} = \omega U_C U_H \ket{s}$ (`main.tex:227-237`).

## Main definitions

* `hadamardGate`, `phaseGate`, `czGate`, `cnotGate` — elementary Clifford unitaries in
  `QubitUnitary n`, all proved to lie in `CliffordGroup n`.
* `IsStabilizerState`, `IsCTypeClifford`, `hTypeUnitary` — stabilizer states, C-type Cliffords
  ($U_C \ket{0^n} = \ket{0^n}$), and H-type Cliffords ($U_H(v) = \bigotimes_q H^{v_q}$).
* `CTypeTableau`, `CHForm`, `CHForm.toState` — concrete $O(n^2)$ binary stabilizer tableau
  $(F, G, M, \gamma)$ coupled to $U_C$, and the CH-form tuple $(\omega, U_C, U_H, s)$.

## Main results

* `hadamardGate_eq_pauliExp`, `phaseGate_eq_pauliExp`, `czGate_eq_pauliExp` — Eq. (8)
  (`main.tex:282-284`).
* `hTypeUnitary_apply` — exact product entry formula for $U_H(v)$.
* `CHForm.isStabilizerState_of_norm_eq_one` — unit-modulus CH-forms yield stabilizer states.
-/

public section

noncomputable section

open Complex Finset Matrix
open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_1902_02359

open InformationTheory.Coding

private lemma zmod2_eq_zero_or_one' (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma norm_exp_I_mul (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma sqrt_two_div_two : (Real.sqrt 2 : ℂ) / 2 = (Real.sqrt 2 : ℂ)⁻¹ := by
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
  have hmul : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  calc
    (Real.sqrt 2 : ℂ) / 2 = (Real.sqrt 2 : ℂ) / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by
      rw [hmul]
    _ = (Real.sqrt 2 : ℂ)⁻¹ := by rw [div_mul_eq_div_div, div_self hne, one_div]

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

/-! ### 1. Elementary Clifford Gates ($H$, $S$, $CZ$, $CNOT$) -/

/-- Single-qubit Hadamard gate $H_q$ acting on wire `q`. -/
def hadamardGate {n : ℕ} (q : Fin n) : QubitUnitary n :=
  ⟨Matrix.of fun u v ↦
    if ∀ r, r ≠ q → u r = v r then
      ((Real.sqrt 2 : ℂ)⁻¹) * (-1 : ℂ) ^ (u q * v q).val
    else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext u w
    rw [Matrix.mul_apply]
    by_cases hoff : ∀ r, r ≠ q → u r = w r
    · let w0 : Fin n → ZMod 2 := Function.update w q 0
      let w1 : Fin n → ZMod 2 := Function.update w q 1
      have hne01 : w0 ≠ w1 := fun h ↦ by have := congrFun h q; simp [w0, w1] at this
      have hw0 : ∀ r, r ≠ q → w r = w0 r := fun r hr ↦ by simp [w0, hr]
      have hw1 : ∀ r, r ≠ q → w r = w1 r := fun r hr ↦ by simp [w1, hr]
      have hu0 : ∀ r, r ≠ q → u r = w0 r := fun r hr ↦ (hoff r hr).trans (hw0 r hr)
      have hu1 : ∀ r, r ≠ q → u r = w1 r := fun r hr ↦ (hoff r hr).trans (hw1 r hr)
      have hw0q : w0 q = 0 := Function.update_self q 0 w
      have hw1q : w1 q = 1 := Function.update_self q 1 w
      have hsum : (∑ v : Fin n → ZMod 2,
          (if ∀ r, r ≠ q → u r = v r then ((Real.sqrt 2 : ℂ)⁻¹) * (-1 : ℂ) ^ (u q * v q).val
            else 0) *
          star (if ∀ r, r ≠ q → w r = v r then ((Real.sqrt 2 : ℂ)⁻¹) * (-1 : ℂ) ^ (w q * v q).val
            else 0)) =
          ((Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u q * 0).val) *
            star ((Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (w q * 0).val) +
          ((Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u q * 1).val) *
            star ((Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (w q * 1).val) := by
        rw [← Finset.sum_subset (s₁ := {w0, w1}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne01, hw0q, hw1q, ite_eq_left_iff.mpr (fun h ↦ (h hu0).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hw0).elim), ite_eq_left_iff.mpr (fun h ↦ (h hu1).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hw1).elim)]
        · intro v _ hv
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
          have hnot : ¬ ∀ r, r ≠ q → w r = v r := by
            intro hall
            rcases zmod2_eq_zero_or_one' (v q) with hvq | hvq
            · apply hv.1; ext r; by_cases hr : r = q
              · subst hr; simp [w0, hvq]
              · simp [w0, hr, hall r hr]
            · apply hv.2; ext r; by_cases hr : r = q
              · subst hr; simp [w1, hvq]
              · simp [w1, hr, hall r hr]
          simp [hnot]
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [hsum]
      have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
        rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, inv_sqrt_two_mul_self]
      have hval1 : (1 : ZMod 2).val = 1 := rfl
      rcases zmod2_eq_zero_or_one' (u q) with huq | huq <;>
        rcases zmod2_eq_zero_or_one' (w q) with hwq | hwq
      · have heq : u = w := funext fun r ↦
          if hr : r = q then hr ▸ huq.trans hwq.symm else hoff r hr
        subst heq
        simp only [Matrix.one_apply_eq, huq, mul_zero, mul_one, ZMod.val_zero, pow_zero, mul_one]
        linear_combination hsq + hsq
      · have hne : u ≠ w := fun h ↦ by
          have := congrFun h q; rw [huq, hwq] at this; revert this; decide
        simp only [Matrix.one_apply_ne hne, huq, hwq, mul_zero, mul_one, ZMod.val_zero,
          hval1, pow_zero, pow_one, mul_one, mul_neg, star_neg]
        ring
      · have hne : u ≠ w := fun h ↦ by
          have := congrFun h q; rw [huq, hwq] at this; revert this; decide
        simp only [Matrix.one_apply_ne hne, huq, hwq, mul_zero, mul_one, ZMod.val_zero,
          hval1, pow_zero, pow_one, mul_one, mul_neg]
        ring
      · have heq : u = w := funext fun r ↦
          if hr : r = q then hr ▸ huq.trans hwq.symm else hoff r hr
        subst heq
        simp only [Matrix.one_apply_eq, huq, mul_zero, mul_one, ZMod.val_zero, hval1, pow_zero,
          pow_one, mul_one, mul_neg, star_neg, neg_mul, neg_neg]
        linear_combination hsq + hsq
    · have hne : u ≠ w := fun h ↦ hoff fun r _ ↦ congrFun h r
      rw [Matrix.one_apply_ne hne]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hu : ∀ r, r ≠ q → u r = v r
      · have hw : ¬ ∀ r, r ≠ q → w r = v r := fun hw ↦
          hoff fun r hr ↦ (hu r hr).trans (hw r hr).symm
        simp [hw]
      · simp [hu]⟩

theorem hadamardGate_apply {n : ℕ} (q : Fin n) (u v : Fin n → ZMod 2) :
    (hadamardGate q : QubitMatrix n) u v =
      if ∀ r, r ≠ q → u r = v r then
        ((Real.sqrt 2 : ℂ)⁻¹) * (-1 : ℂ) ^ (u q * v q).val
      else 0 := by
  rfl

/-- Single-qubit phase gate $S_q = \mathrm{diag}(1, i)$ acting on wire `q`. -/
def phaseGate {n : ℕ} (q : Fin n) : QubitUnitary n :=
  ⟨Matrix.diagonal fun u ↦ if u q = 0 then 1 else Complex.I, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext u v
    by_cases huv : u = v
    · subst huv
      rcases zmod2_eq_zero_or_one' (u q) with h | h <;> simp [h]
    · simp [huv]⟩

theorem phaseGate_apply {n : ℕ} (q : Fin n) (u v : Fin n → ZMod 2) :
    (phaseGate q : QubitMatrix n) u v =
      if u = v then (if u q = 0 then 1 else Complex.I) else 0 := by
  simp [phaseGate, Matrix.diagonal_apply]

/-- Controlled-$Z$ (CPHASE) gate $CZ_{q,r}$ acting on distinct wires `q ≠ r`. -/
def czGate {n : ℕ} {q r : Fin n} (_hqr : q ≠ r) : QubitUnitary n :=
  ⟨Matrix.diagonal fun u ↦ (-1 : ℂ) ^ (u q * u r).val, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext u v
    by_cases huv : u = v
    · subst huv
      rcases zmod2_eq_zero_or_one' (u q * u r) with h | h
      · simp [h]
      · have hv1 : (1 : ZMod 2).val = 1 := rfl
        simp [h, hv1]
    · simp [huv]⟩

theorem czGate_apply {n : ℕ} {q r : Fin n} (hqr : q ≠ r) (u v : Fin n → ZMod 2) :
    (czGate hqr : QubitMatrix n) u v =
      if u = v then (-1 : ℂ) ^ (u q * u r).val else 0 := by
  simp [czGate, Matrix.diagonal_apply]

/-- Controlled-NOT gate $CNOT_{q \to r}$ acting on distinct wires `q ≠ r`. -/
def cnotGate {n : ℕ} {q r : Fin n} (hqr : q ≠ r) : QubitUnitary n :=
  ⟨Matrix.of fun u v ↦ if u = Function.update v r (v r + v q) then 1 else 0, by
    let f : (Fin n → ZMod 2) → Fin n → ZMod 2 := fun v ↦ Function.update v r (v r + v q)
    have hinv : Function.Involutive f := by
      intro v; ext i
      by_cases hi : i = r
      · rw [hi]
        simp only [f, Function.update_self, Function.update_of_ne hqr]
        rw [add_assoc, (by decide : ∀ a : ZMod 2, a + a = 0), add_zero]
      · simp [f, Function.update_of_ne hi]
    rw [Matrix.mem_unitaryGroup_iff]
    ext u w
    rw [Matrix.mul_apply]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply]
    change (∑ v : Fin n → ZMod 2, (if u = f v then (1 : ℂ) else 0) *
        star (if w = f v then (1 : ℂ) else 0)) = (1 : QubitMatrix n) u w
    rw [Finset.sum_eq_single (f u)]
    · have hfu : u = f (f u) := (hinv u).symm
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hfu).elim), one_mul]
      by_cases huw : u = w
      · subst huw; rw [ite_eq_left_iff.mpr (fun h ↦ (h hfu).elim), star_one, Matrix.one_apply_eq]
      · have hwne : w ≠ f (f u) := fun h ↦ huw (hfu.trans h.symm)
        rw [ite_eq_right_iff.mpr (fun h ↦ (hwne h).elim), star_zero, Matrix.one_apply_ne huw]
    · intro v _ hv
      have hne : u ≠ f v := fun h ↦ hv (by rw [h, hinv v])
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim⟩

theorem cnotGate_apply {n : ℕ} {q r : Fin n} (hqr : q ≠ r) (u v : Fin n → ZMod 2) :
    (cnotGate hqr : QubitMatrix n) u v =
      if u = Function.update v r (v r + v q) then 1 else 0 := by
  rfl

/-! ### 2. Eq. (8) (`main.tex:282-284`) and Clifford Membership -/

private lemma exp_I_pi_div_two : Complex.exp (Complex.I * (Real.pi / 2 : ℝ)) = Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

private lemma exp_I_pi_div_four :
    Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) =
      ((Real.sqrt 2 : ℂ)⁻¹) + Complex.I * ((Real.sqrt 2 : ℂ)⁻¹) := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; rw [sqrt_two_div_two]; ring

private lemma pauliZAt_toMatrix_apply {n : ℕ} (q : Fin n) (u v : Fin n → ZMod 2) :
    (pauliZAt q).toMatrix u v = if u = v then (-1 : ℂ) ^ (v q).val else 0 := by
  rw [pauliZAt_eq]
  simp only [PauliOp.toMatrix_apply, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ,
    PauliOp.phase_pauliZ, add_zero, ZMod.val_zero, pow_zero, one_mul]
  by_cases huv : u = v
  · subst huv; simp only [↓reduceIte]
    rw [Finset.prod_eq_single q]
    · simp
    · intro r _ hrq; simp [Pi.single_eq_of_ne hrq]
    · intro h; exact (h (Finset.mem_univ q)).elim
  · simp [huv]

private lemma pauliYAt_toMatrix_apply {n : ℕ} (q : Fin n) (u v : Fin n → ZMod 2) :
    (pauliYAt q).toMatrix u v =
      if u = v + Pi.single q 1 then Complex.I * (-1 : ℂ) ^ (v q).val else 0 := by
  let g : Fin n → ZMod 2 × ZMod 2 := Pi.single q ((1 : ZMod 2), (1 : ZMod 2))
  have hYdef : pauliYAt q =
      ⟨∑ r : Fin n, (((g r).1 * (g r).2).val : ZMod 4),
       fun r ↦ (g r).1, fun r ↦ (g r).2⟩ := by
    rw [pauliYAt_eq, PauliOp.ofLocalFactors_def, zero_add]
  have hph : (pauliYAt q).phase = 1 := by
    rw [hYdef, Finset.sum_eq_single q]
    · simp [g]; rfl
    · intro r _ hrq; simp [g, Pi.single_eq_of_ne hrq]
    · intro h; exact (h (Finset.mem_univ q)).elim
  have hx : (pauliYAt q).xVec = Pi.single q 1 := by
    rw [hYdef]
    ext r; by_cases hr : r = q
    · subst hr; simp [g]
    · simp [g, Pi.single_eq_of_ne hr]
  have hz : (pauliYAt q).zVec = Pi.single q 1 := by
    rw [hYdef]
    ext r; by_cases hr : r = q
    · subst hr; simp [g]
    · simp [g, Pi.single_eq_of_ne hr]
  simp only [PauliOp.toMatrix_apply, hph, hx, hz]
  have hv1 : (1 : ZMod 4).val = 1 := by decide
  rw [hv1, pow_one]
  by_cases huv : u = v + Pi.single q 1
  · subst huv; simp only [↓reduceIte]
    congr 1
    rw [Finset.prod_eq_single q]
    · simp
    · intro r _ hrq; simp [Pi.single_eq_of_ne hrq]
    · intro h; exact (h (Finset.mem_univ q)).elim
  · simp [huv]

/-- Eq. (8) (1) (`main.tex:282`):
$H_q = e^{i\pi/2} e^{-i\frac{\pi}{2} Z_q} e^{i\frac{\pi}{4} Y_q}$. -/
theorem hadamardGate_eq_pauliExp {n : ℕ} (q : Fin n) :
    (hadamardGate q : QubitMatrix n) =
      Complex.exp (Complex.I * (Real.pi / 2 : ℝ)) •
        (pauliExp (-(Real.pi / 2)) (pauliZAt q) * pauliExp (Real.pi / 4) (pauliYAt q)) := by
  rw [exp_I_pi_div_two, pauliExp_eq_cos_add_sin _ (isHermitianPauli_pauliZAt q),
    pauliExp_eq_cos_add_sin _ (isHermitianPauli_pauliYAt q), Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext u v
  simp only [hadamardGate_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.add_apply,
    Matrix.one_apply, pauliZAt_toMatrix_apply, pauliYAt_toMatrix_apply, smul_eq_mul,
    Complex.ofReal_zero, Complex.ofReal_one, zero_mul, zero_add, Complex.ofReal_neg,
    mul_neg, mul_one, neg_mul]
  rw [Finset.sum_eq_single u]
  · simp only [↓reduceIte, Complex.ofReal_div, Complex.ofReal_ofNat, sqrt_two_div_two]
    by_cases hoff : ∀ r, r ≠ q → u r = v r
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hoff).elim)]
      have hval1 : (1 : ZMod 2).val = 1 := rfl
      rcases zmod2_eq_zero_or_one' (u q) with huq | huq <;>
        rcases zmod2_eq_zero_or_one' (v q) with hvq | hvq
      · have heq : u = v := funext fun r ↦
          if hr : r = q then hr ▸ huq.trans hvq.symm else hoff r hr
        subst heq
        have hne : u ≠ u + Pi.single q 1 := by
          intro h; have := congrFun h q; simp at this
        simp only [hne, ↓reduceIte, hvq, mul_zero, ZMod.val_zero, pow_zero, mul_one]
        ring_nf; simp
      · have hne : u ≠ v := fun h ↦ by
          have := congrFun h q; rw [huq, hvq] at this; revert this; decide
        have heq : u = v + Pi.single q 1 := funext fun r ↦ by
          by_cases hr : r = q
          · subst hr; simp only [Pi.add_apply, Pi.single_eq_same, huq, hvq]; decide
          · simp [hoff r hr, Pi.single_eq_of_ne hr]
        rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h heq).elim), huq, hvq]
        simp only [ZMod.val_zero, hval1, pow_zero, pow_one, mul_one, mul_zero, zero_add]
        ring_nf; simp
      · have hne : u ≠ v := fun h ↦ by
          have := congrFun h q; rw [huq, hvq] at this; revert this; decide
        have heq : u = v + Pi.single q 1 := funext fun r ↦ by
          by_cases hr : r = q
          · subst hr; simp [huq, hvq]
          · simp [hoff r hr, Pi.single_eq_of_ne hr]
        rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h heq).elim), huq, hvq]
        simp only [mul_zero, ZMod.val_zero, hval1, pow_zero, pow_one, mul_one, zero_add]
        ring_nf; simp
      · have heq : u = v := funext fun r ↦
          if hr : r = q then hr ▸ huq.trans hvq.symm else hoff r hr
        subst heq
        have hne : u ≠ u + Pi.single q 1 := by
          intro h; have := congrFun h q; simp at this
        simp only [hne, ↓reduceIte, hvq, mul_one, hval1, pow_one]
        ring_nf; simp
    · simp only [hoff, ↓reduceIte]
      have hne1 : u ≠ v := fun h ↦ hoff fun r _ ↦ congrFun h r
      have hne2 : u ≠ v + Pi.single q 1 := fun h ↦ hoff fun r hr ↦ by
        have := congrFun h r; simpa [Pi.single_eq_of_ne hr] using this
      simp [hne1, hne2]
  · intro x _ hxu; simp [Ne.symm hxu]
  · intro h; exact (h (Finset.mem_univ u)).elim

/-- Eq. (8) (2) (`main.tex:283`):
$S_q = e^{i\pi/4} e^{-i\frac{\pi}{4} Z_q}$. -/
theorem phaseGate_eq_pauliExp {n : ℕ} (q : Fin n) :
    (phaseGate q : QubitMatrix n) =
      Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) • pauliExp (-(Real.pi / 4)) (pauliZAt q) := by
  rw [exp_I_pi_div_four, pauliExp_eq_cos_add_sin _ (isHermitianPauli_pauliZAt q),
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext u v
  simp only [phaseGate_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    pauliZAt_toMatrix_apply, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat, sqrt_two_div_two]
  by_cases huv : u = v
  · subst huv
    rcases zmod2_eq_zero_or_one' (u q) with huq | huq
    · simp only [↓reduceIte, huq, ZMod.val_zero, pow_zero, mul_one]
      have hcalc : ((Real.sqrt 2 : ℂ)⁻¹ + Complex.I * (Real.sqrt 2 : ℂ)⁻¹) *
          ((Real.sqrt 2 : ℂ)⁻¹ + Complex.I * -(Real.sqrt 2 : ℂ)⁻¹) =
          2 * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by
        ring_nf; simp [Complex.I_sq]; ring
      rw [hcalc, inv_sqrt_two_mul_self]; norm_num
    · have hv1 : (1 : ZMod 2).val = 1 := rfl
      have hne : (1 : ZMod 2) ≠ 0 := by decide
      simp only [↓reduceIte, huq, hne, hv1, pow_one, mul_one]
      have hcalc : ((Real.sqrt 2 : ℂ)⁻¹ + Complex.I * (Real.sqrt 2 : ℂ)⁻¹) *
          ((Real.sqrt 2 : ℂ)⁻¹ + Complex.I * -(Real.sqrt 2 : ℂ)⁻¹ * -1) =
          2 * Complex.I * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by
        ring_nf; simp [Complex.I_sq]
      rw [hcalc, inv_sqrt_two_mul_self]; ring
  · simp [huv]

private lemma pauliExp_pauliZ_diagonal {n : ℕ} (z : Fin n → ZMod 2) (θ : ℝ) :
    pauliExp θ (PauliOp.pauliZ z) =
      Matrix.diagonal fun u ↦
        Complex.exp (Complex.I * (θ : ℂ) * (-1 : ℂ) ^ (∑ i, z i * u i).val) := by
  rw [pauliExp_eq_cos_add_sin θ (isHermitianPauli_pauliZ z)]
  ext u v
  by_cases huv : u = v
  · subst huv
    have hprod : (∏ i : Fin n, (-1 : ℂ) ^ (z i * u i).val) =
        (-1 : ℂ) ^ (∑ i : Fin n, z i * u i).val := by
      suffices ∀ (s : Finset (Fin n)), (∏ i ∈ s, (-1 : ℂ) ^ (z i * u i).val) =
          (-1 : ℂ) ^ (∑ i ∈ s, z i * u i).val from this Finset.univ
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.sum_insert hat, ih]
        have hstep : ∀ x y : ZMod 2, (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ y.val =
            (-1 : ℂ) ^ (x + y).val := fun x y ↦ by
          have hv1 : (1 : ZMod 2).val = 1 := rfl
          rcases zmod2_eq_zero_or_one' x with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one' y with rfl | rfl <;>
            simp [hv1, (by decide : (1 : ZMod 2) + 1 = 0)]
        exact hstep _ _
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
      PauliOp.toMatrix_apply, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, PauliOp.phase_pauliZ,
      add_zero, ↓reduceIte, ZMod.val_zero, pow_zero, one_mul, smul_eq_mul, hprod]
    rcases zmod2_eq_zero_or_one' (∑ i, z i * u i) with hs | hs
    · rw [hs, ZMod.val_zero, pow_zero, mul_one, mul_one, mul_one, mul_comm Complex.I (θ : ℂ),
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    · have hv1 : (1 : ZMod 2).val = 1 := rfl
      rw [hs, hv1, pow_one, mul_one, mul_neg_one]
      have harg : Complex.I * (θ : ℂ) * (-1 : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
        Real.sin_neg]; push_cast; ring
  · simp [huv, PauliOp.toMatrix_apply]

/-- Eq. (8) (3) (`main.tex:284`):
$CZ_{q,r} = e^{i\pi/4} e^{i\frac{\pi}{4} Z_q Z_r}
  e^{-i\frac{\pi}{4} Z_q} e^{-i\frac{\pi}{4} Z_r}$. -/
theorem czGate_eq_pauliExp {n : ℕ} {q r : Fin n} (hqr : q ≠ r) :
    (czGate hqr : QubitMatrix n) =
      Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) •
        (pauliExp (Real.pi / 4) (pauliZAt q * pauliZAt r) *
          pauliExp (-(Real.pi / 4)) (pauliZAt q) *
          pauliExp (-(Real.pi / 4)) (pauliZAt r)) := by
  rw [pauliZAt_eq q, pauliZAt_eq r, PauliOp.pauliZ_mul_pauliZ,
    pauliExp_pauliZ_diagonal, pauliExp_pauliZ_diagonal, pauliExp_pauliZ_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext u v
  by_cases huv : u = v
  · subst huv
    simp only [czGate_apply, ↓reduceIte, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      smul_eq_mul, ← Complex.exp_add]
    have hsq : (∑ i : Fin n, (Pi.single q (1 : ZMod 2) : Fin n → ZMod 2) i * u i) = u q := by
      rw [Finset.sum_eq_single q]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact (h (Finset.mem_univ q)).elim
    have hsr : (∑ i : Fin n, (Pi.single r (1 : ZMod 2) : Fin n → ZMod 2) i * u i) = u r := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact (h (Finset.mem_univ r)).elim
    have hsqr : (∑ i : Fin n, ((Pi.single q (1 : ZMod 2) : Fin n → ZMod 2) +
        (Pi.single r (1 : ZMod 2) : Fin n → ZMod 2)) i * u i) = u q + u r := by
      simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib, hsq, hsr]
    rw [hsq, hsr, hsqr]
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    rcases zmod2_eq_zero_or_one' (u q) with hq | hq <;>
      rcases zmod2_eq_zero_or_one' (u r) with hr | hr
    · simp only [hq, hr, zero_mul, add_zero, ZMod.val_zero, pow_zero, mul_one]
      have h0 : Complex.I * (Real.pi / 4 : ℝ) +
          (Complex.I * (Real.pi / 4 : ℝ) + Complex.I * (-(Real.pi / 4) : ℝ) +
            Complex.I * (-(Real.pi / 4) : ℝ)) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero]
    · simp only [hq, hr, zero_add, ZMod.val_zero, hv1, pow_zero, pow_one, mul_one,
        mul_neg_one]
      have h0 : Complex.I * (Real.pi / 4 : ℝ) +
          (-(Complex.I * (Real.pi / 4 : ℝ)) + Complex.I * (-(Real.pi / 4) : ℝ) +
            -(Complex.I * (-(Real.pi / 4) : ℝ))) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero]
    · simp only [hq, hr, mul_zero, add_zero, ZMod.val_zero, hv1, pow_zero, pow_one, mul_one,
        mul_neg_one]
      have h0 : Complex.I * (Real.pi / 4 : ℝ) +
          (-(Complex.I * (Real.pi / 4 : ℝ)) + -(Complex.I * (-(Real.pi / 4) : ℝ)) +
            Complex.I * (-(Real.pi / 4) : ℝ)) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero]
    · simp only [hq, hr, mul_one, hv1, (by decide : (1 : ZMod 2) + 1 = 0), ZMod.val_zero,
        pow_zero, pow_one, mul_one, mul_neg_one]
      have hpi : Complex.I * (Real.pi / 4 : ℝ) +
          (Complex.I * (Real.pi / 4 : ℝ) + -(Complex.I * (-(Real.pi / 4) : ℝ)) +
            -(Complex.I * (-(Real.pi / 4) : ℝ))) = (Real.pi : ℂ) * Complex.I := by
        push_cast; ring
      rw [hpi, Complex.exp_pi_mul_I]
  · simp [czGate_apply, huv]

/-- Relation $CNOT_{q \to r} = H_r CZ_{q,r} H_r$. -/
theorem cnotGate_eq_hadamard_cz_hadamard {n : ℕ} {q r : Fin n} (hqr : q ≠ r) :
    cnotGate hqr = hadamardGate r * czGate hqr * hadamardGate r := by
  apply Subtype.ext
  ext u v
  simp only [cnotGate_apply, Submonoid.coe_mul, Matrix.mul_apply, hadamardGate_apply, czGate_apply]
  have h1 : (∑ x : Fin n → ZMod 2,
      (∑ y : Fin n → ZMod 2,
        (if ∀ i, i ≠ r → u i = y i then (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u r * y r).val
          else 0) *
        (if y = x then (-1 : ℂ) ^ (y q * y r).val else 0)) *
      (if ∀ i, i ≠ r → x i = v i then (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (x r * v r).val
        else 0)) =
      ∑ x : Fin n → ZMod 2,
        (if ∀ i, i ≠ r → u i = x i then (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u r * x r).val
          else 0) *
        (-1 : ℂ) ^ (x q * x r).val *
        (if ∀ i, i ≠ r → x i = v i then (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (x r * v r).val
          else 0) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [hyx]
    · intro h; exact (h (Finset.mem_univ x)).elim
  rw [h1]
  by_cases hoff : ∀ i, i ≠ r → u i = v i
  · let v0 : Fin n → ZMod 2 := Function.update v r 0
    let v1 : Fin n → ZMod 2 := Function.update v r 1
    have hne01 : v0 ≠ v1 := fun h ↦ by have := congrFun h r; simp [v0, v1] at this
    have hv0 : ∀ i, i ≠ r → v0 i = v i := fun i hi ↦ by simp [v0, hi]
    have hv1 : ∀ i, i ≠ r → v1 i = v i := fun i hi ↦ by simp [v1, hi]
    have hu0 : ∀ i, i ≠ r → u i = v0 i := fun i hi ↦ (hoff i hi).trans (hv0 i hi).symm
    have hu1 : ∀ i, i ≠ r → u i = v1 i := fun i hi ↦ (hoff i hi).trans (hv1 i hi).symm
    have hv0r : v0 r = 0 := Function.update_self r 0 v
    have hv1r : v1 r = 1 := Function.update_self r 1 v
    have hv0q : v0 q = v q := Function.update_of_ne hqr 0 v
    have hv1q : v1 q = v q := Function.update_of_ne hqr 1 v
    rw [← Finset.sum_subset (s₁ := {v0, v1}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne01, hv0r, hv1r, hv0q, hv1q,
        ite_eq_left_iff.mpr (fun h ↦ (h hu0).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hv0).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hu1).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hv1).elim)]
      have hbit : (if u = Function.update v r (v r + v q) then (1 : ℂ) else 0) =
          if u r = v r + v q then 1 else 0 := by
        refine if_congr ?_ rfl rfl
        constructor
        · intro h; simpa using congrFun h r
        · intro hr; ext i
          by_cases hi : i = r
          · subst hi; simpa using hr
          · simp [hoff i hi, Function.update_of_ne hi]
      rw [hbit]
      have hval1 : (1 : ZMod 2).val = 1 := rfl
      have hsq := inv_sqrt_two_mul_self
      rcases zmod2_eq_zero_or_one' (u r) with hur | hur <;>
        rcases zmod2_eq_zero_or_one' (v r) with hvr | hvr <;>
        rcases zmod2_eq_zero_or_one' (v q) with hvq | hvq
      · simp only [hur, hvr, hvq, add_zero, ↓reduceIte, mul_zero, ZMod.val_zero,
          pow_zero, mul_one]; linear_combination -(hsq + hsq)
      · simp only [hur, hvr, hvq, zero_add, (by decide : (0 : ZMod 2) ≠ 1), ↓reduceIte, mul_zero,
          mul_one, ZMod.val_zero, hval1, pow_zero, pow_one, mul_one, mul_neg]; ring
      · simp only [hur, hvr, hvq, add_zero, (by decide : (0 : ZMod 2) ≠ 1), ↓reduceIte, mul_zero,
          mul_one, ZMod.val_zero, hval1, pow_zero, pow_one, mul_one, mul_neg]; ring
      · simp only [hur, hvr, hvq, (by decide : (1 : ZMod 2) + 1 = 0), ↓reduceIte, mul_zero,
          mul_one, ZMod.val_zero, hval1, pow_zero, pow_one, mul_one, mul_neg, neg_mul,
          neg_neg]; linear_combination -(hsq + hsq)
      · simp only [hur, hvr, hvq, add_zero, (by decide : (1 : ZMod 2) ≠ 0), ↓reduceIte, mul_zero,
          mul_one, ZMod.val_zero, hval1, pow_zero, pow_one, mul_one, mul_neg, neg_mul]
        ring
      · simp only [hur, hvr, hvq, zero_add, ↓reduceIte, mul_zero, mul_one,
          ZMod.val_zero, hval1, pow_zero, pow_one, mul_one, mul_neg, neg_neg]
        linear_combination -(hsq + hsq)
      · simp only [hur, hvr, hvq, add_zero, ↓reduceIte, mul_zero, mul_one,
          ZMod.val_zero, hval1, pow_zero, pow_one, mul_one, mul_neg, neg_mul, neg_neg]
        linear_combination -(hsq + hsq)
      · simp only [hur, hvr, hvq, (by decide : (1 : ZMod 2) + 1 = 0),
          (by decide : (1 : ZMod 2) ≠ 0), ↓reduceIte, mul_zero, mul_one, ZMod.val_zero,
          hval1, pow_zero, pow_one, mul_one, mul_neg, neg_neg]; ring
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      have hnot : ¬ ∀ i, i ≠ r → x i = v i := by
        intro hall
        rcases zmod2_eq_zero_or_one' (x r) with hxr | hxr
        · apply hx.1; ext i; by_cases hi : i = r
          · subst hi; simp [v0, hxr]
          · simp [v0, hi, hall i hi]
        · apply hx.2; ext i; by_cases hi : i = r
          · subst hi; simp [v1, hxr]
          · simp [v1, hi, hall i hi]
      simp [hnot]
  · have hne : u ≠ Function.update v r (v r + v q) := fun h ↦ hoff fun i hi ↦ by
      have := congrFun h i; simpa [Function.update_of_ne hi] using this
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
    symm
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hu : ∀ i, i ≠ r → u i = x i
    · have hv : ¬ ∀ i, i ≠ r → x i = v i := fun hv ↦ hoff fun i hi ↦ (hu i hi).trans (hv i hi)
      simp [hv]
    · simp [hu]

/-- `hadamardGate q` belongs to `CliffordGroup n`. -/
theorem hadamardGate_mem_cliffordGroup {n : ℕ} (q : Fin n) :
    hadamardGate q ∈ CliffordGroup n := by
  have h1 := phaseUnitary_mem_cliffordGroup n
    (Complex.exp (Complex.I * (Real.pi / 2 : ℝ))) (norm_exp_I_mul _)
  have h2 := pauliExp_int_mul_quarterPi_mem_cliffordGroup (-2) (pauliZAt q)
    (isHermitianPauli_pauliZAt q)
  have h3 := pauliExp_quarterPi_mem_cliffordGroup (pauliYAt q) (isHermitianPauli_pauliYAt q)
  have heq : hadamardGate q =
      phaseUnitary n (Complex.exp (Complex.I * (Real.pi / 2 : ℝ))) (norm_exp_I_mul _) *
        (pauliExpUnitary (((-2 : ℤ) : ℝ) * (Real.pi / 4)) (pauliZAt q)
          (isHermitianPauli_pauliZAt q) *
        pauliExpUnitary (Real.pi / 4) (pauliYAt q) (isHermitianPauli_pauliYAt q)) := by
    apply Subtype.ext
    rw [hadamardGate_eq_pauliExp]
    have hangle : ((-2 : ℤ) : ℝ) * (Real.pi / 4) = -(Real.pi / 2) := by push_cast; ring
    simp only [Submonoid.coe_mul, coe_phaseUnitary, coe_pauliExpUnitary, Matrix.smul_mul,
      Matrix.one_mul, hangle]
  rw [heq]
  exact (CliffordGroup n).mul_mem h1 ((CliffordGroup n).mul_mem h2 h3)

/-- `phaseGate q` belongs to `CliffordGroup n`. -/
theorem phaseGate_mem_cliffordGroup {n : ℕ} (q : Fin n) :
    phaseGate q ∈ CliffordGroup n := by
  have h1 := phaseUnitary_mem_cliffordGroup n
    (Complex.exp (Complex.I * (Real.pi / 4 : ℝ))) (norm_exp_I_mul _)
  have h2 := pauliExp_int_mul_quarterPi_mem_cliffordGroup (-1) (pauliZAt q)
    (isHermitianPauli_pauliZAt q)
  have heq : phaseGate q =
      phaseUnitary n (Complex.exp (Complex.I * (Real.pi / 4 : ℝ))) (norm_exp_I_mul _) *
        pauliExpUnitary (((-1 : ℤ) : ℝ) * (Real.pi / 4)) (pauliZAt q)
          (isHermitianPauli_pauliZAt q) := by
    apply Subtype.ext
    rw [phaseGate_eq_pauliExp]
    have hangle : ((-1 : ℤ) : ℝ) * (Real.pi / 4) = -(Real.pi / 4) := by push_cast; ring
    simp only [Submonoid.coe_mul, coe_phaseUnitary, coe_pauliExpUnitary, Matrix.smul_mul,
      Matrix.one_mul, hangle]
  rw [heq]
  exact (CliffordGroup n).mul_mem h1 h2

/-- `czGate hqr` belongs to `CliffordGroup n`. -/
theorem czGate_mem_cliffordGroup {n : ℕ} {q r : Fin n} (hqr : q ≠ r) :
    czGate hqr ∈ CliffordGroup n := by
  have hZqZr : IsHermitianPauli (pauliZAt q * pauliZAt r) := by
    rw [pauliZAt_eq q, pauliZAt_eq r, PauliOp.pauliZ_mul_pauliZ]
    exact isHermitianPauli_pauliZ _
  have h0 := phaseUnitary_mem_cliffordGroup n
    (Complex.exp (Complex.I * (Real.pi / 4 : ℝ))) (norm_exp_I_mul _)
  have h1 := pauliExp_quarterPi_mem_cliffordGroup (pauliZAt q * pauliZAt r) hZqZr
  have h2 := pauliExp_int_mul_quarterPi_mem_cliffordGroup (-1) (pauliZAt q)
    (isHermitianPauli_pauliZAt q)
  have h3 := pauliExp_int_mul_quarterPi_mem_cliffordGroup (-1) (pauliZAt r)
    (isHermitianPauli_pauliZAt r)
  have heq : czGate hqr =
      phaseUnitary n (Complex.exp (Complex.I * (Real.pi / 4 : ℝ))) (norm_exp_I_mul _) *
        (pauliExpUnitary (Real.pi / 4) (pauliZAt q * pauliZAt r) hZqZr *
          pauliExpUnitary (((-1 : ℤ) : ℝ) * (Real.pi / 4)) (pauliZAt q)
            (isHermitianPauli_pauliZAt q) *
          pauliExpUnitary (((-1 : ℤ) : ℝ) * (Real.pi / 4)) (pauliZAt r)
            (isHermitianPauli_pauliZAt r)) := by
    apply Subtype.ext
    rw [czGate_eq_pauliExp hqr]
    have hangle : ((-1 : ℤ) : ℝ) * (Real.pi / 4) = -(Real.pi / 4) := by push_cast; ring
    simp only [Submonoid.coe_mul, coe_phaseUnitary, coe_pauliExpUnitary, Matrix.smul_mul,
      Matrix.one_mul, hangle]
  rw [heq]
  exact (CliffordGroup n).mul_mem h0
    ((CliffordGroup n).mul_mem ((CliffordGroup n).mul_mem h1 h2) h3)

/-- `cnotGate hqr` belongs to `CliffordGroup n`. -/
theorem cnotGate_mem_cliffordGroup {n : ℕ} {q r : Fin n} (hqr : q ≠ r) :
    cnotGate hqr ∈ CliffordGroup n := by
  rw [cnotGate_eq_hadamard_cz_hadamard hqr]
  exact (CliffordGroup n).mul_mem
    ((CliffordGroup n).mul_mem (hadamardGate_mem_cliffordGroup r) (czGate_mem_cliffordGroup hqr))
    (hadamardGate_mem_cliffordGroup r)

/-! ### 3. Stabilizer States, C-Type / H-Type Cliffords, and CH-Form (`main.tex:227-237`) -/

/-- A normalized $n$-qubit state is a stabilizer state if it equals $U \ket{0^n}$ for some
Clifford unitary $U \in \mathcal{C}_n$. -/
def IsStabilizerState {n : ℕ} (ψ : QubitState n) : Prop :=
  ∃ U : CliffordGroup n, ψ = applyUnitary U.1 (zeroState n)

theorem isStabilizerState_zeroState (n : ℕ) : IsStabilizerState (zeroState n) :=
  ⟨1, (applyUnitary_one _).symm⟩

theorem IsStabilizerState.apply_clifford {n : ℕ} {ψ : QubitState n} (hψ : IsStabilizerState ψ)
    (C : CliffordGroup n) : IsStabilizerState (applyUnitary C.1 ψ) := by
  obtain ⟨U, rfl⟩ := hψ
  exact ⟨C * U, (applyUnitary_mul C.1 U.1 (zeroState n)).symm⟩

theorem IsStabilizerState.norm_eq_one {n : ℕ} {ψ : QubitState n} (hψ : IsStabilizerState ψ) :
    ‖ψ‖ = 1 := by
  obtain ⟨U, rfl⟩ := hψ
  rw [norm_applyUnitary, zeroState_eq_compBasis, norm_compBasis]

/-- A C-type Clifford satisfies $U_C \in \mathcal{C}_n$ and $U_C \ket{0^n} = \ket{0^n}$
(`main.tex:228`). -/
def IsCTypeClifford {n : ℕ} (U : QubitUnitary n) : Prop :=
  U ∈ CliffordGroup n ∧ applyUnitary U (zeroState n) = zeroState n

theorem IsCTypeClifford.mem_cliffordGroup {n : ℕ} {U : QubitUnitary n}
    (h : IsCTypeClifford U) : U ∈ CliffordGroup n :=
  h.1

theorem IsCTypeClifford.apply_zeroState {n : ℕ} {U : QubitUnitary n}
    (h : IsCTypeClifford U) : applyUnitary U (zeroState n) = zeroState n :=
  h.2

theorem isCTypeClifford_one (n : ℕ) : IsCTypeClifford (1 : QubitUnitary n) :=
  ⟨(CliffordGroup n).one_mem, applyUnitary_one _⟩

theorem isCTypeClifford_mul {n : ℕ} {U V : QubitUnitary n}
    (hU : IsCTypeClifford U) (hV : IsCTypeClifford V) :
    IsCTypeClifford (U * V) :=
  ⟨(CliffordGroup n).mul_mem hU.1 hV.1, by rw [applyUnitary_mul, hV.2, hU.2]⟩

theorem isCTypeClifford_phaseGate {n : ℕ} (q : Fin n) : IsCTypeClifford (phaseGate q) := by
  refine ⟨phaseGate_mem_cliffordGroup q, ?_⟩
  ext x
  rw [applyUnitary_eq_applyMatrix, zeroState_eq_compBasis, applyMatrix_compBasis_ofLp,
    phaseGate_apply, compBasis_ofLp]
  by_cases hx : x = 0
  · subst hx; simp
  · simp [hx]

theorem isCTypeClifford_czGate {n : ℕ} {q r : Fin n} (hqr : q ≠ r) :
    IsCTypeClifford (czGate hqr) := by
  refine ⟨czGate_mem_cliffordGroup hqr, ?_⟩
  ext x
  rw [applyUnitary_eq_applyMatrix, zeroState_eq_compBasis, applyMatrix_compBasis_ofLp,
    czGate_apply, compBasis_ofLp]
  by_cases hx : x = 0
  · subst hx; simp
  · simp [hx]

theorem isCTypeClifford_cnotGate {n : ℕ} {q r : Fin n} (hqr : q ≠ r) :
    IsCTypeClifford (cnotGate hqr) := by
  refine ⟨cnotGate_mem_cliffordGroup hqr, ?_⟩
  ext x
  rw [applyUnitary_eq_applyMatrix, zeroState_eq_compBasis, applyMatrix_compBasis_ofLp,
    cnotGate_apply, compBasis_ofLp]
  have h0 : Function.update (0 : Fin n → ZMod 2) r
      ((0 : Fin n → ZMod 2) r + (0 : Fin n → ZMod 2) q) = 0 := by
    ext i; by_cases hi : i = r <;> simp [hi]
  rw [h0]

/-- H-type Clifford $U_H(v) = \bigotimes_{q} H^{v_q}$ for $v \in \mathbb{F}_2^n$
(`main.tex:229`). -/
def hTypeUnitary {n : ℕ} (v : Fin n → ZMod 2) : QubitUnitary n :=
  (List.finRange n).foldr (fun q acc ↦ if v q = 0 then acc else hadamardGate q * acc) 1

theorem hTypeUnitary_eq_foldr {n : ℕ} (v : Fin n → ZMod 2) :
    hTypeUnitary v =
      (List.finRange n).foldr (fun q acc ↦ if v q = 0 then acc else hadamardGate q * acc) 1 := by
  rfl

/-- H-type Cliffords belong to `CliffordGroup n`. -/
theorem hTypeUnitary_mem_cliffordGroup {n : ℕ} (v : Fin n → ZMod 2) :
    hTypeUnitary v ∈ CliffordGroup n := by
  unfold hTypeUnitary
  induction (List.finRange n) with
  | nil => exact (CliffordGroup n).one_mem
  | cons q l ih =>
    simp only [List.foldr_cons]
    split_ifs
    · exact ih
    · exact (CliffordGroup n).mul_mem (hadamardGate_mem_cliffordGroup q) ih

private def hTypeFold {n : ℕ} (v : Fin n → ZMod 2) : List (Fin n) → QubitUnitary n
  | [] => 1
  | q :: l => if v q = 0 then hTypeFold v l else hadamardGate q * hTypeFold v l

private lemma hTypeFold_eq_foldr {n : ℕ} (v : Fin n → ZMod 2) (l : List (Fin n)) :
    hTypeFold v l = l.foldr (fun q acc ↦ if v q = 0 then acc else hadamardGate q * acc) 1 := by
  induction l with
  | nil => rfl
  | cons q l ih => simp [hTypeFold, ih]

/-- Entrywise product formula for $U_H(v) = \bigotimes_q H^{v_q}$. -/
theorem hTypeUnitary_apply {n : ℕ} (v : Fin n → ZMod 2) (u s : Fin n → ZMod 2) :
    (hTypeUnitary v : QubitMatrix n) u s =
      ∏ q : Fin n, if v q = 0 then (if u q = s q then 1 else 0)
        else ((Real.sqrt 2 : ℂ)⁻¹) * (-1 : ℂ) ^ (u q * s q).val := by
  have hfold : ∀ (l : List (Fin n)), l.Nodup → ∀ u : Fin n → ZMod 2,
      (hTypeFold v l : QubitMatrix n) u s =
      (if ∀ q, q ∉ l → u q = s q then 1 else 0) *
        ∏ q ∈ l.toFinset, if v q = 0 then (if u q = s q then 1 else 0)
          else ((Real.sqrt 2 : ℂ)⁻¹) * (-1 : ℂ) ^ (u q * s q).val := by
    intro l
    induction l with
    | nil =>
      intro _ u
      simp only [hTypeFold, OneMemClass.coe_one, Matrix.one_apply, List.not_mem_nil,
        not_false_eq_true, forall_const, List.toFinset_nil, Finset.prod_empty, mul_one]
      by_cases h : u = s
      · subst h; simp
      · have hne : ¬ ∀ q, u q = s q := fun hall ↦ h (funext hall)
        simp [h, hne]
    | cons q l ih =>
      intro hnodup u
      rcases List.nodup_cons.mp hnodup with ⟨hqnot, hl⟩
      have hqnot_fin : q ∉ l.toFinset := by simpa using hqnot
      rw [List.toFinset_cons, Finset.prod_insert hqnot_fin]
      by_cases hvq : v q = 0
      · simp only [hTypeFold, hvq, ↓reduceIte]
        rw [ih hl u]
        by_cases huq : u q = s q
        · simp only [huq, ↓reduceIte, one_mul]
          congr 1
          refine if_congr ?_ rfl rfl
          constructor
          · intro h r hr; exact h r fun hmem ↦ hr (List.mem_cons_of_mem q hmem)
          · intro h r hr
            by_cases hrq : r = q
            · exact hrq ▸ huq
            · exact h r (by simp [hr, hrq])
        · simp only [huq, ↓reduceIte, zero_mul, mul_zero]
          have hnot : ¬ ∀ r, r ∉ l → u r = s r := fun h ↦ huq (h q hqnot)
          rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), zero_mul]
      · simp only [hTypeFold, hvq, ↓reduceIte, Submonoid.coe_mul, Matrix.mul_apply,
          hadamardGate_apply]
        let u0 : Fin n → ZMod 2 := Function.update u q 0
        let u1 : Fin n → ZMod 2 := Function.update u q 1
        have hne01 : u0 ≠ u1 := fun h ↦ by have := congrFun h q; simp [u0, u1] at this
        have hu0 : ∀ r, r ≠ q → u r = u0 r := fun r hr ↦ by simp [u0, hr]
        have hu1 : ∀ r, r ≠ q → u r = u1 r := fun r hr ↦ by simp [u1, hr]
        have hu0q : u0 q = 0 := Function.update_self q 0 u
        have hu1q : u1 q = 1 := Function.update_self q 1 u
        rw [← Finset.sum_subset (s₁ := {u0, u1}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne01, hu0q, hu1q,
            ite_eq_left_iff.mpr (fun h ↦ (h hu0).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hu1).elim), ih hl u0, ih hl u1]
          have hrest_eq : ∀ (x : Fin n → ZMod 2), (∀ r, r ≠ q → u r = x r) →
              (∏ r ∈ l.toFinset, if v r = 0 then (if x r = s r then 1 else 0)
                else (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (x r * s r).val) =
              (∏ r ∈ l.toFinset, if v r = 0 then (if u r = s r then 1 else 0)
                else (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u r * s r).val) := by
            intro x hx
            refine Finset.prod_congr rfl fun r hr ↦ ?_
            have hrq : r ≠ q := fun h ↦ hqnot (by simpa [h] using hr)
            rw [← hx r hrq]
          rw [hrest_eq u0 hu0, hrest_eq u1 hu1]
          have hcond : ∀ b : ZMod 2,
              (∀ r, r ∉ l → Function.update u q b r = s r) ↔
                ((∀ r, r ∉ q :: l → u r = s r) ∧ b = s q) := by
            intro b
            constructor
            · intro hall
              refine ⟨fun r hr ↦ ?_, by simpa using hall q hqnot⟩
              have hrq : r ≠ q := fun h ↦ hr (by simp [h])
              have hrl : r ∉ l := fun h ↦ hr (by simp [h])
              simpa [Function.update_of_ne hrq] using hall r hrl
            · rintro ⟨hall, hbs⟩ r hrl
              by_cases hrq : r = q
              · subst hrq; simpa using hbs
              · simpa [Function.update_of_ne hrq] using hall r (by simp [hrq, hrl])
          have hc0 : (if ∀ r, r ∉ l → u0 r = s r then (1 : ℂ) else 0) =
              if (∀ r, r ∉ q :: l → u r = s r) ∧ (0 : ZMod 2) = s q then 1 else 0 :=
            if_congr (hcond 0) rfl rfl
          have hc1 : (if ∀ r, r ∉ l → u1 r = s r then (1 : ℂ) else 0) =
              if (∀ r, r ∉ q :: l → u r = s r) ∧ (1 : ZMod 2) = s q then 1 else 0 :=
            if_congr (hcond 1) rfl rfl
          rw [hc0, hc1]
          rcases zmod2_eq_zero_or_one' (s q) with hsq | hsq
          · have hne : (1 : ZMod 2) ≠ 0 := by decide
            simp [hsq, hne]
          · have hne : (0 : ZMod 2) ≠ 1 := by decide
            simp [hsq, hne]
        · intro x _ hx
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          have hnot : ¬ ∀ r, r ≠ q → u r = x r := by
            intro hall
            rcases zmod2_eq_zero_or_one' (x q) with hxq | hxq
            · apply hx.1; ext r; by_cases hr : r = q
              · subst hr; simp [u0, hxq]
              · simp [u0, hr, hall r hr]
            · apply hx.2; ext r; by_cases hr : r = q
              · subst hr; simp [u1, hxq]
              · simp [u1, hr, hall r hr]
          simp [hnot]
  have h := hfold (List.finRange n) (List.nodup_finRange n) u
  rw [hTypeFold_eq_foldr] at h
  unfold hTypeUnitary
  simpa [List.mem_finRange, List.toFinset_finRange] using h

/-- Concrete stabilizer tableau of a C-type Clifford $U_C$ (`main.tex:235-237`), storing the
$O(n^2)$ binary tableau $(F, G, M, \gamma)$ coupled directly to the unitary $U_C$. -/
@[ext]
structure CTypeTableau (n : ℕ) where
  /-- $X$-part rows of $U_C^\dagger X_p U_C$. -/
  fMat : Fin n → Fin n → ZMod 2
  /-- $Z$-part rows of $U_C^\dagger Z_p U_C$. -/
  gMat : Fin n → Fin n → ZMod 2
  /-- $Z$-part rows of $U_C^\dagger X_p U_C$. -/
  mMat : Fin n → Fin n → ZMod 2
  /-- Quarter-turn phase vector $\gamma_p \in \mathbb{Z}_4$ of $U_C^\dagger X_p U_C$. -/
  gamma : Fin n → ZMod 4
  /-- Realized C-type Clifford unitary $U_C \in U(2^n)$. -/
  uC : QubitUnitary n
  /-- $U_C$ is a C-type Clifford ($U_C \in \mathcal{C}_n$ and $U_C \ket{0^n} = \ket{0^n}$). -/
  isCType : IsCTypeClifford uC
  /-- Tableau invariant on $Z_p$: $U_C^\dagger Z_p U_C = Z(G_p)$. -/
  conjZ : ∀ p : Fin n,
    (uC : QubitMatrix n)ᴴ * (pauliZAt p).toMatrix * (uC : QubitMatrix n) =
      (PauliOp.pauliZ (gMat p)).toMatrix
  /-- Tableau invariant on $X_p$: $U_C^\dagger X_p U_C = i^{\gamma_p} X(F_p) Z(M_p)$. -/
  conjX : ∀ p : Fin n,
    (uC : QubitMatrix n)ᴴ * (pauliXAt p).toMatrix * (uC : QubitMatrix n) =
      (PauliOp.mk (gamma p) (fMat p) (mMat p)).toMatrix

/-- Identity C-type stabilizer tableau representing $U_C = I$. -/
def CTypeTableau.id (n : ℕ) : CTypeTableau n where
  fMat p := Pi.single p 1
  gMat p := Pi.single p 1
  mMat _ := 0
  gamma _ := 0
  uC := 1
  isCType := isCTypeClifford_one n
  conjZ p := by simp [pauliZAt_eq]
  conjX p := by
    simp only [OneMemClass.coe_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      pauliXAt_eq, PauliOp.pauliX_def]

/-- CH-form $(\omega, U_C, U_H, s)$ representing $\ket{\phi} = \omega U_C U_H \ket{s}$
(`main.tex:231-236`). -/
@[ext]
structure CHForm (n : ℕ) where
  /-- Complex scalar prefactor $\omega \in \mathbb{C}$. -/
  omega : ℂ
  /-- Stabilizer tableau of the C-type Clifford $U_C$. -/
  tableau : CTypeTableau n
  /-- Bitmask $v \in \mathbb{F}_2^n$ specifying the H-type Clifford
  $U_H(v) = \bigotimes_q H^{v_q}$. -/
  hMask : Fin n → ZMod 2
  /-- Computational basis label $s \in \mathbb{F}_2^n$. -/
  sVec : Fin n → ZMod 2

/-- State vector $\omega U_C U_H \ket{s}$ represented by a CH-form (`main.tex:232`). -/
def CHForm.toState {n : ℕ} (ch : CHForm n) : QubitState n :=
  ch.omega • applyUnitary ch.tableau.uC (applyUnitary (hTypeUnitary ch.hMask) (compBasis ch.sVec))

theorem CHForm.toState_eq {n : ℕ} (ch : CHForm n) :
    ch.toState = ch.omega •
      applyUnitary ch.tableau.uC (applyUnitary (hTypeUnitary ch.hMask) (compBasis ch.sVec)) :=
  by rfl

theorem CHForm.norm_toState {n : ℕ} (ch : CHForm n) : ‖ch.toState‖ = ‖ch.omega‖ := by
  rw [ch.toState_eq, norm_smul, norm_applyUnitary, norm_applyUnitary, norm_compBasis, mul_one]

/-- Standard CH-form of the computational zero state $\ket{0^n}$. -/
def CHForm.zero (n : ℕ) : CHForm n where
  omega := 1
  tableau := CTypeTableau.id n
  hMask := 0
  sVec := 0

theorem CHForm.toState_zero (n : ℕ) : (CHForm.zero n).toState = zeroState n := by
  unfold CHForm.toState CHForm.zero
  rw [zeroState_eq_compBasis]
  have hh : hTypeUnitary (0 : Fin n → ZMod 2) = 1 := by
    apply Subtype.ext
    ext u s
    rw [hTypeUnitary_apply]
    simp only [Pi.zero_apply, ↓reduceIte, OneMemClass.coe_one, Matrix.one_apply]
    by_cases hus : u = s
    · subst hus; simp
    · have ⟨q, hq⟩ := Function.ne_iff.mp hus
      simp only [hus, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])
  rw [hh, one_smul, applyUnitary_one, CTypeTableau.id, applyUnitary_one]

/-- Every CH-form with `‖ch.omega‖ = 1` represents a stabilizer state. -/
theorem CHForm.isStabilizerState_of_norm_eq_one {n : ℕ} (ch : CHForm n) (hω : ‖ch.omega‖ = 1) :
    IsStabilizerState ch.toState := by
  let U : QubitUnitary n :=
    phaseUnitary n ch.omega hω * ch.tableau.uC * hTypeUnitary ch.hMask *
      pauliUnitary (PauliOp.pauliX ch.sVec)
  have hU : U ∈ CliffordGroup n :=
    (CliffordGroup n).mul_mem
      ((CliffordGroup n).mul_mem
        ((CliffordGroup n).mul_mem (phaseUnitary_mem_cliffordGroup n ch.omega hω)
          ch.tableau.isCType.1)
        (hTypeUnitary_mem_cliffordGroup ch.hMask))
      (pauliUnitary_mem_cliffordGroup _)
  refine ⟨⟨U, hU⟩, ?_⟩
  have hx : applyUnitary (pauliUnitary (PauliOp.pauliX ch.sVec)) (zeroState n) =
      compBasis ch.sVec := by
    ext y
    rw [applyUnitary_eq_applyMatrix, zeroState_eq_compBasis, applyMatrix_compBasis_ofLp,
      coe_pauliUnitary, PauliOp.toMatrix_apply, compBasis_ofLp]
    simp
  simp only [U, applyUnitary_mul, hx]
  rw [applyUnitary_eq_applyMatrix, coe_phaseUnitary, applyMatrix_smul, applyMatrix_one]
  rfl

end Papers.arxiv_1902_02359
