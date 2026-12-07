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


public import Papers.arxiv_1902_02359.Tableau

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# CH-Form Updates under Exponentiated Paulis and Amplitude Evaluation (`arXiv:1902.02359`)

This module formalizes Proposition 1 (Section 2, `main.tex:239-251`)
and the $O(n^2)$ CH-form computational-basis amplitude evaluator (`main.tex:567`), proving
Bravyi et al.s superposition reduction constructively under standard Lean axioms.

## Main definitions

* `CHUpdateResult`, `updateSuperposition`, `updateCHByPauliExp` — constructive CH-form update
  under $\exp(i k \frac{\pi}{4} P)$ tracking both C-type tableau updates and elementary bit and
  arithmetic operations executed.
* `chAmplitudeTimed`, `chAmplitude`, `chAmplitudeOps` — step-counted $O(n^2)$ computational-basis
  amplitude evaluator $\langle x \mid \omega U_C U_H \ket{s} \rangle$ (`main.tex:567`).

## Main results

* `exponentialPauliUpdate_correct` & `exponentialPauliUpdate_ops_le` — **Proposition 1**
  (Section 2, `main.tex:239-251`): updating $(\omega, U_C, U_H, s)$
  under $\exp(i\theta P)$ for any Hermitian Pauli $P$ and $\theta \in (\pi/4)\mathbb{Z}$ is
  algebraically exact and executes in $O(n^2)$ elementary operations.
* `chAmplitude_eq_inner` & `chAmplitudeOps_le` — exactness and $O(n^2)$ step count of computing
  $\langle x \mid \phi \rangle$ from a CH-form (`main.tex:567`).
-/

public section

noncomputable section

open Complex Finset Matrix
open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_1902_02359

open InformationTheory.Coding

private lemma zmod2_cases' (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod4_cases' (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod2_cases' a with rfl | rfl <;> rcases zmod2_cases' b with rfl | rfl <;>
    simp [hv1, (by decide : (1 : ZMod 2) + 1 = 0)]

private lemma I_pow_zmod4_add (α β : ZMod 4) :
    (Complex.I : ℂ) ^ (α + β).val = Complex.I ^ α.val * Complex.I ^ β.val := by
  have h4 : ∀ k : ℕ, (Complex.I : ℂ) ^ k = Complex.I ^ (k % 4) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 4]
    rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  rw [← pow_add, h4 (α + β).val, h4 (α.val + β.val)]
  congr 1; revert α β; decide

private lemma I_pow_two_mul_zmod2 (a : ZMod 2) :
    (Complex.I : ℂ) ^ (2 * (a.val : ZMod 4)).val = (-1 : ℂ) ^ a.val := by
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hv2 : (2 : ZMod 4).val = 2 := by decide
  rcases zmod2_cases' a with rfl | rfl
  · simp
  · simp [hv1, hv2, Complex.I_sq]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma zmod2_add_eq_of_ne {a b c d : ZMod 2} (h1 : a ≠ b) (h2 : c ≠ d) :
    a + c = b + d := by
  revert a b c d h1 h2; decide

/-! ### 1. Superposition Reduction (Bravyi et al. Proposition 4, `main.tex:248-250`) -/

/-- Output of a CH-form update together with its exact tableau-update and elementary bit-operation
counts. -/
@[ext]
structure CHUpdateResult (n : ℕ) where
  /-- Updated CH-form. -/
  ch : CHForm n
  /-- Exact number of $O(n)$ C-type right-multiplication tableau updates executed. -/
  tableauUpdates : ℕ
  /-- Exact number of elementary bit and arithmetic operations executed. -/
  bitOps : ℕ

private lemma cnotGate_mul_self {n : ℕ} {q r : Fin n} (hqr : q ≠ r) :
    cnotGate hqr * cnotGate hqr = 1 := by
  apply Subtype.ext
  apply matrix_eq_of_applyMatrix_compBasis
  intro s
  rw [← applyUnitary_eq_applyMatrix, applyUnitary_mul, applyUnitary_cnotGate_compBasis,
    applyUnitary_cnotGate_compBasis, OneMemClass.coe_one, applyMatrix_one]
  congr 1; ext i
  by_cases hi : i = r
  · rw [hi]; simp only [Function.update_self, Function.update_of_ne hqr]
    rw [add_assoc, zmod2_add_self, add_zero]
  · simp [Function.update_of_ne hi]

/-- Commutation of $CNOT_{q \to r}$ past $U_H(v)$ when $v_q = v_r = 0$. -/
private lemma hTypeUnitary_cnot_of_zero {n : ℕ} (v : Fin n → ZMod 2) {q r : Fin n} (hqr : q ≠ r)
    (hvq : v q = 0) (hvr : v r = 0) (s : Fin n → ZMod 2) :
    applyUnitary (hTypeUnitary v) (compBasis s) =
      applyUnitary (cnotGate hqr)
        (applyUnitary (hTypeUnitary v) (compBasis (Function.update s r (s r + s q)))) := by
  have hcnot_comm : cnotGate hqr * hTypeUnitary v = hTypeUnitary v * cnotGate hqr := by
    apply Subtype.ext
    ext u w
    simp only [Submonoid.coe_mul, Matrix.mul_apply, cnotGate_apply]
    let f : (Fin n → ZMod 2) → Fin n → ZMod 2 := fun x ↦ Function.update x r (x r + x q)
    have hinv : Function.Involutive f := by
      intro x; ext i
      by_cases hi : i = r
      · rw [hi]; simp only [f, Function.update_self, Function.update_of_ne hqr]
        rw [add_assoc, zmod2_add_self, add_zero]
      · simp [f, Function.update_of_ne hi]
    have hlhs : (∑ x : Fin n → ZMod 2,
        (if u = f x then (1 : ℂ) else 0) * (hTypeUnitary v : QubitMatrix n) x w) =
        (hTypeUnitary v : QubitMatrix n) (f u) w := by
      rw [Finset.sum_eq_single (f u)]
      · simp [hinv u]
      · intro x _ hx; have hne : u ≠ f x := fun h ↦ hx (by rw [h, hinv x]); simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hrhs : (∑ x : Fin n → ZMod 2,
        (hTypeUnitary v : QubitMatrix n) u x * (if x = f w then (1 : ℂ) else 0)) =
        (hTypeUnitary v : QubitMatrix n) u (f w) := by
      rw [Finset.sum_eq_single (f w)]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hlhs, hrhs, hTypeUnitary_apply, hTypeUnitary_apply]
    have hr_in : r ∈ Finset.univ.erase q := Finset.mem_erase.mpr ⟨hqr.symm, Finset.mem_univ r⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
      ← Finset.mul_prod_erase _ _ hr_in,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
      ← Finset.mul_prod_erase _ _ hr_in]
    have hrest : (∏ i ∈ (Finset.univ.erase q).erase r,
        if v i = 0 then (if f u i = w i then (1 : ℂ) else 0)
        else (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (f u i * w i).val) =
        ∏ i ∈ (Finset.univ.erase q).erase r,
          if v i = 0 then (if u i = f w i then (1 : ℂ) else 0)
          else (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u i * f w i).val := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hir : i ≠ r := (Finset.mem_erase.mp hi).1
      simp [f, Function.update_of_ne hir]
    rw [hrest]
    simp only [hvq, hvr, ↓reduceIte, f, Function.update_of_ne hqr, Function.update_self]
    by_cases huq : u q = w q
    · rw [huq]
      have hiff : u r + w q = w r ↔ u r = w r + w q := by
        constructor <;> intro h
        · rw [← h, add_assoc, zmod2_add_self, add_zero]
        · rw [h, add_assoc, zmod2_add_self, add_zero]
      simp [hiff]
    · simp [huq]
  calc
    applyUnitary (hTypeUnitary v) (compBasis s)
        = applyUnitary (hTypeUnitary v)
            (applyUnitary (cnotGate hqr * cnotGate hqr) (compBasis s)) := by
            rw [cnotGate_mul_self hqr, applyUnitary_one]
    _ = applyUnitary (hTypeUnitary v * cnotGate hqr)
          (applyUnitary (cnotGate hqr) (compBasis s)) := by rw [applyUnitary_mul, applyUnitary_mul]
    _ = applyUnitary (cnotGate hqr * hTypeUnitary v)
          (compBasis (Function.update s r (s r + s q))) := by
            rw [← hcnot_comm, applyUnitary_cnotGate_compBasis]
    _ = applyUnitary (cnotGate hqr)
          (applyUnitary (hTypeUnitary v) (compBasis (Function.update s r (s r + s q)))) := by
            rw [applyUnitary_mul]

/-- Commutation of $CNOT_{q \to r}$ past $U_H(v)$ when $v_q = v_r = 1$:
$U_H(v) CNOT_{q \to r} = CNOT_{r \to q} U_H(v)$. -/
private lemma hTypeUnitary_cnot_of_one {n : ℕ} (v : Fin n → ZMod 2) {q r : Fin n} (hqr : q ≠ r)
    (hvq : v q = 1) (hvr : v r = 1) (s : Fin n → ZMod 2) :
    applyUnitary (hTypeUnitary v) (compBasis s) =
      applyUnitary (cnotGate hqr.symm)
        (applyUnitary (hTypeUnitary v) (compBasis (Function.update s r (s r + s q)))) := by
  have hcnot_comm : cnotGate hqr.symm * hTypeUnitary v = hTypeUnitary v * cnotGate hqr := by
    apply Subtype.ext
    ext u w
    simp only [Submonoid.coe_mul, Matrix.mul_apply, cnotGate_apply]
    let fL : (Fin n → ZMod 2) → Fin n → ZMod 2 := fun x ↦ Function.update x q (x q + x r)
    let fR : (Fin n → ZMod 2) → Fin n → ZMod 2 := fun x ↦ Function.update x r (x r + x q)
    have hinvL : Function.Involutive fL := by
      intro x; ext i
      by_cases hi : i = q
      · rw [hi]; simp only [fL, Function.update_self, Function.update_of_ne hqr.symm]
        rw [add_assoc, zmod2_add_self, add_zero]
      · simp [fL, Function.update_of_ne hi]
    have hlhs : (∑ x : Fin n → ZMod 2,
        (if u = fL x then (1 : ℂ) else 0) * (hTypeUnitary v : QubitMatrix n) x w) =
        (hTypeUnitary v : QubitMatrix n) (fL u) w := by
      rw [Finset.sum_eq_single (fL u)]
      · simp [hinvL u]
      · intro x _ hx; have hne : u ≠ fL x := fun h ↦ hx (by rw [h, hinvL x]); simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hrhs : (∑ x : Fin n → ZMod 2,
        (hTypeUnitary v : QubitMatrix n) u x * (if x = fR w then (1 : ℂ) else 0)) =
        (hTypeUnitary v : QubitMatrix n) u (fR w) := by
      rw [Finset.sum_eq_single (fR w)]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hlhs, hrhs, hTypeUnitary_apply, hTypeUnitary_apply]
    have hr_in : r ∈ Finset.univ.erase q := Finset.mem_erase.mpr ⟨hqr.symm, Finset.mem_univ r⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
      ← Finset.mul_prod_erase _ _ hr_in,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
      ← Finset.mul_prod_erase _ _ hr_in]
    have hrest : (∏ i ∈ (Finset.univ.erase q).erase r,
        if v i = 0 then (if fL u i = w i then (1 : ℂ) else 0)
        else (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (fL u i * w i).val) =
        ∏ i ∈ (Finset.univ.erase q).erase r,
          if v i = 0 then (if u i = fR w i then (1 : ℂ) else 0)
          else (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u i * fR w i).val := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hir : i ≠ r := (Finset.mem_erase.mp hi).1
      have hiq : i ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [fL, fR, Function.update_of_ne hiq, Function.update_of_ne hir]
    rw [hrest]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [hvq, hvr, h10, ↓reduceIte, fL, fR, Function.update_self, Function.update_of_ne hqr,
      Function.update_of_ne hqr.symm]
    have hpow : (-1 : ℂ) ^ ((u q + u r) * w q).val * (-1 : ℂ) ^ (u r * w r).val =
        (-1 : ℂ) ^ (u q * w q).val * (-1 : ℂ) ^ (u r * (w r + w q)).val := by
      rw [← neg_one_pow_zmod2_add, ← neg_one_pow_zmod2_add]; congr 2; ring
    linear_combination ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ *
      ∏ i ∈ (Finset.univ.erase q).erase r,
        if v i = 0 then (if u i = fR w i then (1 : ℂ) else 0)
        else (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u i * fR w i).val) * hpow
  calc
    applyUnitary (hTypeUnitary v) (compBasis s)
        = applyUnitary (hTypeUnitary v)
            (applyUnitary (cnotGate hqr * cnotGate hqr) (compBasis s)) := by
            rw [cnotGate_mul_self hqr, applyUnitary_one]
    _ = applyUnitary (hTypeUnitary v * cnotGate hqr)
          (applyUnitary (cnotGate hqr) (compBasis s)) := by rw [applyUnitary_mul, applyUnitary_mul]
    _ = applyUnitary (cnotGate hqr.symm * hTypeUnitary v)
          (compBasis (Function.update s r (s r + s q))) := by
            rw [← hcnot_comm, applyUnitary_cnotGate_compBasis]
    _ = applyUnitary (cnotGate hqr.symm)
          (applyUnitary (hTypeUnitary v) (compBasis (Function.update s r (s r + s q)))) := by
            rw [applyUnitary_mul]

/-- Commutation of $CZ_{q_0, q_1}$ with $U_H(v)$ when $v_{q_0} = 0$ and $v_{q_1} = 1$:
$CZ_{q_0, q_1} U_H(v) \ket{s} = U_H(v) \ket{\mathrm{update}(s, q_1, s_{q_1} + s_{q_0})}$. -/
private lemma czGate_hTypeUnitary_compBasis {n : ℕ} (v : Fin n → ZMod 2) {q₀ q₁ : Fin n}
    (hne : q₀ ≠ q₁) (hv0 : v q₀ = 0) (hv1 : v q₁ = 1) (s : Fin n → ZMod 2) :
    applyUnitary (czGate hne) (applyUnitary (hTypeUnitary v) (compBasis s)) =
      applyUnitary (hTypeUnitary v) (compBasis (Function.update s q₁ (s q₁ + s q₀))) := by
  ext u
  rw [applyUnitary_eq_applyMatrix, applyUnitary_eq_applyMatrix, applyUnitary_eq_applyMatrix,
    ← applyMatrix_mul, applyMatrix_compBasis_ofLp, applyMatrix_compBasis_ofLp, Matrix.mul_apply]
  have hlhs : (∑ x : Fin n → ZMod 2, (czGate hne : QubitMatrix n) u x *
      (hTypeUnitary v : QubitMatrix n) x s) =
      (-1 : ℂ) ^ (u q₀ * u q₁).val * (hTypeUnitary v : QubitMatrix n) u s := by
    rw [Finset.sum_eq_single u]
    · simp [czGate_apply]
    · intro x _ hxu; simp [czGate_apply, Ne.symm hxu]
    · intro h; exact (h (Finset.mem_univ u)).elim
  rw [hlhs, hTypeUnitary_apply, hTypeUnitary_apply]
  have hq1_in : q₁ ∈ Finset.univ.erase q₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ q₁⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q₀),
    ← Finset.mul_prod_erase _ _ hq1_in,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ q₀),
    ← Finset.mul_prod_erase _ _ hq1_in]
  have hrest : (∏ i ∈ (Finset.univ.erase q₀).erase q₁,
      if v i = 0 then (if u i = s i then (1 : ℂ) else 0)
      else (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u i * s i).val) =
      ∏ i ∈ (Finset.univ.erase q₀).erase q₁,
        if v i = 0 then (if u i = Function.update s q₁ (s q₁ + s q₀) i then (1 : ℂ) else 0)
        else (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u i * Function.update s q₁ (s q₁ + s q₀) i).val := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi1 : i ≠ q₁ := (Finset.mem_erase.mp hi).1
    simp [Function.update_of_ne hi1]
  rw [hrest]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [hv0, hv1, h10, ↓reduceIte, Function.update_of_ne hne, Function.update_self]
  by_cases hu0 : u q₀ = s q₀
  · rw [hu0]
    have hpow : (-1 : ℂ) ^ (s q₀ * u q₁).val * (-1 : ℂ) ^ (u q₁ * s q₁).val =
        (-1 : ℂ) ^ (u q₁ * (s q₁ + s q₀)).val := by
      rw [← neg_one_pow_zmod2_add]; congr 2; ring
    simp only [↓reduceIte, one_mul]
    linear_combination ((Real.sqrt 2 : ℂ)⁻¹ *
      ∏ i ∈ (Finset.univ.erase q₀).erase q₁,
        if v i = 0 then (if u i = Function.update s q₁ (s q₁ + s q₀) i then (1 : ℂ) else 0)
        else (Real.sqrt 2 : ℂ)⁻¹ *
          (-1 : ℂ) ^ (u i * Function.update s q₁ (s q₁ + s q₀) i).val) * hpow
  · simp [hu0]

/-- Single-qubit superposition reduction when $s, s'$ differ only at $q$ ($s_q = 0, s'_q = 1$). -/
private def updateSingleDiff {n : ℕ} (ω : ℂ) (T : CTypeTableau n) (v s : Fin n → ZMod 2)
    (q : Fin n) (δ : ZMod 4) : CHUpdateResult n :=
  if v q = 0 then
    match δ.val with
    | 0 => ⟨⟨ω, T, Function.update v q 1, s⟩, 0, 2⟩
    | 1 =>
      let tS := T.rightMulSTimed q
      ⟨⟨ω, tS.val, Function.update v q 1, s⟩, 1, tS.ops + 2⟩
    | 2 => ⟨⟨ω, T, Function.update v q 1, Function.update s q 1⟩, 0, 2⟩
    | _ =>
      let tS := T.rightMulSTimed q
      ⟨⟨ω, tS.val, Function.update v q 1, Function.update s q 1⟩, 1, tS.ops + 2⟩
  else
    match δ.val with
    | 0 => ⟨⟨ω, T, Function.update v q 0, s⟩, 0, 2⟩
    | 1 =>
      let tS := T.rightMulSTimed q
      ⟨⟨ω * Complex.exp (Complex.I * (Real.pi / 4 : ℝ)),
        tS.val, v, Function.update s q 1⟩, 1, tS.ops + 2⟩
    | 2 => ⟨⟨ω, T, Function.update v q 0, Function.update s q 1⟩, 0, 2⟩
    | _ =>
      let tS := T.rightMulSTimed q
      ⟨⟨ω * Complex.exp (-(Complex.I * (Real.pi / 4 : ℝ))),
        tS.val, v, s⟩, 1, tS.ops + 2⟩

private lemma updateSingleDiff_cost_le {n : ℕ} (ω : ℂ) (T : CTypeTableau n) (v s : Fin n → ZMod 2)
    (q : Fin n) (δ : ZMod 4) :
    (updateSingleDiff ω T v s q δ).tableauUpdates ≤ 1 ∧
      (updateSingleDiff ω T v s q δ).bitOps ≤ 2 * n + 2 := by
  have h0 : (0 : ZMod 4).val = 0 := rfl
  have h1 : (1 : ZMod 4).val = 1 := by decide
  have h2 : (2 : ZMod 4).val = 2 := by decide
  have h3 : (3 : ZMod 4).val = 3 := by decide
  unfold updateSingleDiff
  split_ifs <;> rcases zmod4_cases' δ with rfl | rfl | rfl | rfl <;>
    simp only [h0, h1, h2, h3, CTypeTableau.rightMulSTimed_ops] <;> omega

private lemma hTypeUnitary_update_eq {n : ℕ} (v : Fin n → ZMod 2) (q : Fin n) (b : ZMod 2)
    (u s : Fin n → ZMod 2) :
    (hTypeUnitary (Function.update v q b) : QubitMatrix n) u s =
      (if b = 0 then (if u q = s q then (1 : ℂ) else 0)
        else (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u q * s q).val) *
      ∏ i ∈ Finset.univ.erase q,
        if v i = 0 then (if u i = s i then (1 : ℂ) else 0)
        else (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u i * s i).val := by
  rw [hTypeUnitary_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private lemma updateSingleDiff_correct {n : ℕ} (ω : ℂ) (T : CTypeTableau n) (v s : Fin n → ZMod 2)
    (q : Fin n) (hsq : s q = 0) (δ : ZMod 4) :
    (updateSingleDiff ω T v s q δ).ch.toState =
      ω • applyUnitary T.uC (applyUnitary (hTypeUnitary v)
        (((Real.sqrt 2 : ℂ)⁻¹) • (compBasis s +
          (Complex.I ^ δ.val) • compBasis (Function.update s q 1)))) := by
  have hsqrt2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hexpP : Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) =
      (Real.sqrt 2 : ℂ)⁻¹ + Complex.I * (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have h2 : (Real.sqrt 2 : ℂ) / 2 = (Real.sqrt 2 : ℂ)⁻¹ := by
      have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
      have hmul : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      calc (Real.sqrt 2 : ℂ) / 2 = (Real.sqrt 2 : ℂ) / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by
            rw [hmul]
        _ = (Real.sqrt 2 : ℂ)⁻¹ := by rw [div_mul_eq_div_div, div_self hne, one_div]
    push_cast; rw [h2]; ring
  have hexpM : Complex.exp (-(Complex.I * (Real.pi / 4 : ℝ))) =
      (Real.sqrt 2 : ℂ)⁻¹ - Complex.I * (Real.sqrt 2 : ℂ)⁻¹ := by
    have harg : -(Complex.I * (Real.pi / 4 : ℝ)) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have h2 : (Real.sqrt 2 : ℂ) / 2 = (Real.sqrt 2 : ℂ)⁻¹ := by
      have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
      have hmul : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      calc (Real.sqrt 2 : ℂ) / 2 = (Real.sqrt 2 : ℂ) / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by
            rw [hmul]
        _ = (Real.sqrt 2 : ℂ)⁻¹ := by rw [div_mul_eq_div_div, div_self hne, one_div]
    push_cast; rw [h2]; ring
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have hz4_0 : (0 : ZMod 4).val = 0 := rfl
  have hz4_1 : (1 : ZMod 4).val = 1 := by decide
  have hz4_2 : (2 : ZMod 4).val = 2 := by decide
  have hz4_3 : (3 : ZMod 4).val = 3 := by decide
  have hprod_rest : ∀ u : Fin n → ZMod 2,
      (∏ i ∈ Finset.univ.erase q,
        if v i = 0 then (if u i = Function.update s q 1 i then (1 : ℂ) else 0)
        else (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u i * Function.update s q 1 i).val) =
      ∏ i ∈ Finset.univ.erase q,
        if v i = 0 then (if u i = s i then (1 : ℂ) else 0)
        else (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u i * s i).val := by
    intro u; refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hphase_apply : ∀ (ψ : QubitState n) (u : Fin n → ZMod 2),
      (applyUnitary (phaseGate q) ψ).ofLp u = (if u q = 0 then 1 else Complex.I) * ψ.ofLp u := by
    intro ψ u
    rw [applyUnitary_ofLp, Matrix.mulVec, dotProduct, Finset.sum_eq_single u]
    · simp [phaseGate_apply]
    · intro x _ hxu; simp [phaseGate_apply, Ne.symm hxu]
    · intro h; exact (h (Finset.mem_univ u)).elim
  have hmain : ∀ (c : ℂ) (useS : Bool) (v' s' : Fin n → ZMod 2),
      (c • (if useS then applyUnitary (phaseGate q) (applyUnitary (hTypeUnitary v') (compBasis s'))
        else applyUnitary (hTypeUnitary v') (compBasis s'))) =
      applyUnitary (hTypeUnitary v) (((Real.sqrt 2 : ℂ)⁻¹) •
        (compBasis s + (Complex.I ^ δ.val) • compBasis (Function.update s q 1))) →
      (ω * c) • applyUnitary (if useS then T.uC * phaseGate q else T.uC)
          (applyUnitary (hTypeUnitary v') (compBasis s')) =
        ω • applyUnitary T.uC (applyUnitary (hTypeUnitary v)
          (((Real.sqrt 2 : ℂ)⁻¹) • (compBasis s +
            (Complex.I ^ δ.val) • compBasis (Function.update s q 1)))) := by
    intro c useS v' s' h
    rw [mul_smul, ← applyUnitary_smul]
    cases useS
    · simpa using congrArg (fun x ↦ ω • applyUnitary T.uC x) h
    · simpa [applyUnitary_mul, applyUnitary_smul] using
        congrArg (fun x ↦ ω • applyUnitary T.uC x) h
  unfold updateSingleDiff
  simp only [CTypeTableau.rightMulSTimed_val]
  by_cases hvq : v q = 0
  · simp only [hvq, ↓reduceIte]
    rcases zmod4_cases' δ with rfl | rfl | rfl | rfl
    · simp only [hz4_0]
      have h := hmain 1 false (Function.update v q 1) s (by
        ext u
        simp only [one_smul, Bool.false_eq_true, ↓reduceIte, applyUnitary_smul, applyUnitary_add,
          PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        simp only [applyUnitary_eq_applyMatrix, applyMatrix_compBasis_ofLp,
          hTypeUnitary_update_eq, h10, hsq]
        rw [hTypeUnitary_apply, hTypeUnitary_apply,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ q), hprod_rest]
        simp only [hvq, ↓reduceIte, hsq, Function.update_self, hz4_0, pow_zero, one_mul]
        rcases zmod2_cases' (u q) with huq | huq <;> simp [huq, h10])
      simpa [CHForm.toState_eq, hz4_0] using h
    · simp only [hz4_1]
      have h := hmain 1 true (Function.update v q 1) s (by
        ext u
        simp only [one_smul, ↓reduceIte, hphase_apply, applyUnitary_smul, applyUnitary_add,
          PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        simp only [applyUnitary_eq_applyMatrix, applyMatrix_compBasis_ofLp,
          hTypeUnitary_update_eq, h10, hsq]
        rw [hTypeUnitary_apply, hTypeUnitary_apply,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ q), hprod_rest]
        simp only [hvq, ↓reduceIte, hsq, Function.update_self, hz4_1, pow_one]
        rcases zmod2_cases' (u q) with huq | huq <;> simp [huq, h10]; ring)
      simpa [CHForm.toState_eq, hz4_1] using h
    · simp only [hz4_2]
      have h := hmain 1 false (Function.update v q 1) (Function.update s q 1) (by
        ext u
        simp only [one_smul, Bool.false_eq_true, ↓reduceIte, applyUnitary_smul, applyUnitary_add,
          PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        simp only [applyUnitary_eq_applyMatrix, applyMatrix_compBasis_ofLp,
          hTypeUnitary_update_eq, h10, hprod_rest, Function.update_self]
        rw [hTypeUnitary_apply, hTypeUnitary_apply,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ q), hprod_rest]
        simp only [hvq, ↓reduceIte, hsq, Function.update_self, hz4_2, Complex.I_sq]
        rcases zmod2_cases' (u q) with huq | huq <;> simp [huq, h10, hval1])
      simpa [CHForm.toState_eq, hz4_2] using h
    · simp only [hz4_3]
      have h := hmain 1 true (Function.update v q 1) (Function.update s q 1) (by
        ext u
        simp only [one_smul, ↓reduceIte, hphase_apply, applyUnitary_smul, applyUnitary_add,
          PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        simp only [applyUnitary_eq_applyMatrix, applyMatrix_compBasis_ofLp,
          hTypeUnitary_update_eq, h10, hprod_rest, Function.update_self]
        rw [hTypeUnitary_apply, hTypeUnitary_apply,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ q), hprod_rest]
        simp only [hvq, ↓reduceIte, hsq, Function.update_self, hz4_3, pow_three]
        rcases zmod2_cases' (u q) with huq | huq <;> simp [huq, h10, hval1]; ring)
      simpa [CHForm.toState_eq, hz4_3] using h
  · have hvq1 : v q = 1 := (zmod2_cases' (v q)).resolve_left hvq
    simp only [hvq, ↓reduceIte]
    rcases zmod4_cases' δ with rfl | rfl | rfl | rfl
    · simp only [hz4_0]
      have h := hmain 1 false (Function.update v q 0) s (by
        ext u
        simp only [one_smul, Bool.false_eq_true, ↓reduceIte, applyUnitary_smul, applyUnitary_add,
          PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        simp only [applyUnitary_eq_applyMatrix, applyMatrix_compBasis_ofLp,
          hTypeUnitary_update_eq, hsq]
        rw [hTypeUnitary_apply, hTypeUnitary_apply,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ q), hprod_rest]
        simp only [hvq1, h10, ↓reduceIte, hsq, Function.update_self, hz4_0, pow_zero, one_mul]
        rcases zmod2_cases' (u q) with huq | huq
        · simp only [huq, ↓reduceIte, mul_zero, mul_one, ZMod.val_zero, pow_zero, mul_one]
          linear_combination -(2 * (∏ i ∈ Finset.univ.erase q,
            if v i = 0 then (if u i = s i then (1 : ℂ) else 0)
            else (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u i * s i).val)) * hsqrt2
        · simp only [huq, h10, ↓reduceIte, mul_zero, mul_one, ZMod.val_zero, hval1, pow_zero,
            pow_one, mul_one, mul_neg]; ring)
      simpa [CHForm.toState_eq, hz4_0] using h
    · simp only [hz4_1]
      have h := hmain (Complex.exp (Complex.I * (Real.pi / 4 : ℝ))) true v
          (Function.update s q 1) (by
        ext u
        simp only [↓reduceIte, applyUnitary_smul, applyUnitary_add, PiLp.smul_apply,
          PiLp.add_apply, hphase_apply, smul_eq_mul]
        simp only [applyUnitary_eq_applyMatrix, applyMatrix_compBasis_ofLp]
        rw [hTypeUnitary_apply, hTypeUnitary_apply,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ q), hprod_rest]
        simp only [hvq1, h10, ↓reduceIte, hsq, Function.update_self, hz4_1, pow_one, hexpP]
        rcases zmod2_cases' (u q) with huq | huq
        · simp only [huq, ↓reduceIte, mul_zero, ZMod.val_zero, pow_zero, mul_one]
          ring
        · simp only [huq, h10, ↓reduceIte, mul_zero, mul_one, ZMod.val_zero, hval1, pow_zero,
            pow_one, mul_one, mul_neg]
          ring_nf; simp [Complex.I_sq])
      simpa [CHForm.toState_eq, hz4_1] using h
    · simp only [hz4_2]
      have h := hmain 1 false (Function.update v q 0) (Function.update s q 1) (by
        ext u
        simp only [one_smul, Bool.false_eq_true, ↓reduceIte, applyUnitary_smul, applyUnitary_add,
          PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        simp only [applyUnitary_eq_applyMatrix, applyMatrix_compBasis_ofLp,
          hTypeUnitary_update_eq, hprod_rest, Function.update_self]
        rw [hTypeUnitary_apply, hTypeUnitary_apply,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ q), hprod_rest]
        simp only [hvq1, h10, ↓reduceIte, hsq, Function.update_self, hz4_2, Complex.I_sq]
        rcases zmod2_cases' (u q) with huq | huq
        · simp only [huq, h10.symm, ↓reduceIte, mul_zero, zero_mul, ZMod.val_zero, pow_zero,
            mul_one]; ring
        · simp only [huq, ↓reduceIte, mul_zero, mul_one, ZMod.val_zero, hval1, pow_zero, pow_one,
            mul_one, mul_neg]
          linear_combination -(2 * (∏ i ∈ Finset.univ.erase q,
            if v i = 0 then (if u i = s i then (1 : ℂ) else 0)
            else (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u i * s i).val)) * hsqrt2)
      simpa [CHForm.toState_eq, hz4_2] using h
    · simp only [hz4_3]
      have h := hmain (Complex.exp (-(Complex.I * (Real.pi / 4 : ℝ)))) true v s (by
        ext u
        simp only [↓reduceIte, applyUnitary_smul, applyUnitary_add, PiLp.smul_apply,
          PiLp.add_apply, hphase_apply, smul_eq_mul]
        simp only [applyUnitary_eq_applyMatrix, applyMatrix_compBasis_ofLp]
        rw [hTypeUnitary_apply, hTypeUnitary_apply,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ q), hprod_rest]
        have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
        simp only [hvq1, h10, ↓reduceIte, hsq, Function.update_self, hz4_3, hI3, hexpM]
        rcases zmod2_cases' (u q) with huq | huq
        · simp only [huq, ↓reduceIte, mul_zero, ZMod.val_zero, pow_zero, mul_one]
          ring
        · simp only [huq, h10, ↓reduceIte, mul_zero, mul_one, ZMod.val_zero, hval1, pow_zero,
            pow_one, mul_one, mul_neg]
          ring_nf; simp [Complex.I_sq])
      simpa [CHForm.toState_eq, hz4_3] using h

/-- Apply a list of CNOTs with control `q` to collapse differing coordinates with equal `v`-bit,
returning `(T', s', s'', cnt, ops)` with exact tableau-update and bit-operation counts. -/
private def collapseDiffs {n : ℕ} (v : Fin n → ZMod 2) (q : Fin n) (isH : Bool) :
    List (Fin n) → CTypeTableau n × (Fin n → ZMod 2) × (Fin n → ZMod 2) × ℕ × ℕ →
      CTypeTableau n × (Fin n → ZMod 2) × (Fin n → ZMod 2) × ℕ × ℕ
  | [], st => st
  | j :: js, (T, s, s', cnt, ops) =>
    if h : j ≠ q ∧ s j ≠ s' j ∧ (if isH then v j = 1 else v j = 0) then
      let tCNOT := if isH then T.rightMulCNOTTimed h.1 else T.rightMulCNOTTimed h.1.symm
      let s1 := Function.update s j (s j + s q)
      let s'1 := Function.update s' j (s' j + s' q)
      collapseDiffs v q isH js (tCNOT.val, s1, s'1, cnt + 1, ops + tCNOT.ops + 3)
    else
      collapseDiffs v q isH js (T, s, s', cnt, ops + 1)

private lemma collapseDiffs_spec {n : ℕ} (v : Fin n → ZMod 2) (q : Fin n) (isH : Bool)
    (hvq : if isH then v q = 1 else v q = 0) (js : List (Fin n)) :
    ∀ (T : CTypeTableau n) (s s' : Fin n → ZMod 2) (cnt ops : ℕ) (δ : ZMod 4),
      s q ≠ s' q →
      let res := collapseDiffs v q isH js (T, s, s', cnt, ops)
      (res.2.2.2.1 ≤ cnt + js.length ∧ res.2.2.2.2 ≤ ops + js.length * (3 * n + 3)) ∧
      res.2.1 q = s q ∧ res.2.2.1 q = s' q ∧
      (∀ i, i ∉ js → res.2.1 i = s i ∧ res.2.2.1 i = s' i) ∧
      (∀ i, (i ∈ js ∧ i ≠ q ∧ (if isH then v i = 1 else v i = 0)) → res.2.1 i = res.2.2.1 i) ∧
      (∀ i, s i = s' i → res.2.1 i = res.2.2.1 i) ∧
      applyUnitary res.1.uC (applyUnitary (hTypeUnitary v)
        (compBasis res.2.1 + (Complex.I ^ δ.val) • compBasis res.2.2.1)) =
      applyUnitary T.uC (applyUnitary (hTypeUnitary v)
        (compBasis s + (Complex.I ^ δ.val) • compBasis s')) := by
  induction js with
  | nil =>
    intro T s s' cnt ops δ _
    simp only [collapseDiffs, List.length_nil]
    refine ⟨⟨by omega, by omega⟩, trivial, trivial, fun _ _ ↦ ⟨trivial, trivial⟩,
      fun _ h ↦ (List.not_mem_nil h.1).elim, fun _ h ↦ h, trivial⟩
  | cons j js ih =>
    intro T s s' cnt ops δ hsq
    simp only [collapseDiffs, List.length_cons]
    by_cases h : j ≠ q ∧ s j ≠ s' j ∧ (if isH then v j = 1 else v j = 0)
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      rcases h with ⟨hjq, hsj, hvj⟩
      set tCNOT := if isH then T.rightMulCNOTTimed hjq else T.rightMulCNOTTimed hjq.symm
      set T' := tCNOT.val
      have htOps : tCNOT.ops = 3 * n := by
        cases isH <;> simp [tCNOT, CTypeTableau.rightMulCNOTTimed_ops]
      set s1 := Function.update s j (s j + s q)
      set s'1 := Function.update s' j (s' j + s' q)
      have hs1q : s1 q = s q := Function.update_of_ne hjq.symm _ s
      have hs'1q : s'1 q = s' q := Function.update_of_ne hjq.symm _ s'
      have hsq1 : s1 q ≠ s'1 q := by rw [hs1q, hs'1q]; exact hsq
      have hs1j_eq : s1 j = s'1 j := by
        simp only [s1, s'1, Function.update_self]
        exact zmod2_add_eq_of_ne hsj hsq
      have hpres_eq : ∀ i, s i = s' i → s1 i = s'1 i := fun i hi ↦ by
        by_cases hij : i = j
        · subst hij; exact hs1j_eq
        · simp [s1, s'1, Function.update_of_ne hij, hi]
      have hstate_step : applyUnitary T'.uC (applyUnitary (hTypeUnitary v)
          (compBasis s1 + (Complex.I ^ δ.val) • compBasis s'1)) =
          applyUnitary T.uC (applyUnitary (hTypeUnitary v)
            (compBasis s + (Complex.I ^ δ.val) • compBasis s')) := by
        cases isH
        · simp only [Bool.false_eq_true, ↓reduceIte] at hvq hvj tCNOT
          have hT' : T' = T.rightMulCNOT hjq.symm := by
            simp [T', tCNOT, CTypeTableau.rightMulCNOTTimed_val]
          rw [hT', CTypeTableau.uC_rightMulCNOT T hjq.symm]
          rw [applyUnitary_mul, applyUnitary_add, applyUnitary_smul, applyUnitary_add,
            applyUnitary_smul, applyUnitary_add, applyUnitary_smul,
            ← hTypeUnitary_cnot_of_zero v hjq.symm hvq hvj s,
            ← hTypeUnitary_cnot_of_zero v hjq.symm hvq hvj s',
            applyUnitary_add, applyUnitary_smul, applyUnitary_add, applyUnitary_smul]
        · simp only [↓reduceIte] at hvq hvj tCNOT
          have hT' : T' = T.rightMulCNOT hjq := by
            simp [T', tCNOT, CTypeTableau.rightMulCNOTTimed_val]
          rw [hT', CTypeTableau.uC_rightMulCNOT T hjq]
          have hsymm : hjq.symm.symm = hjq := rfl
          rw [applyUnitary_mul, applyUnitary_add, applyUnitary_smul, applyUnitary_add,
            applyUnitary_smul, applyUnitary_add, applyUnitary_smul,
            ← hsymm, ← hTypeUnitary_cnot_of_one v hjq.symm hvq hvj s,
            ← hTypeUnitary_cnot_of_one v hjq.symm hvq hvj s',
            applyUnitary_add, applyUnitary_smul, applyUnitary_add, applyUnitary_smul]
      have hrec := ih T' s1 s'1 (cnt + 1) (ops + tCNOT.ops + 3) δ hsq1
      refine ⟨⟨by omega, ?_⟩, hrec.2.1.trans hs1q, hrec.2.2.1.trans hs'1q, ?_, ?_, ?_,
        hrec.2.2.2.2.2.2.trans hstate_step⟩
      · calc
          (collapseDiffs v q isH js (T', s1, s'1, cnt + 1, ops + tCNOT.ops + 3)).2.2.2.2
              ≤ ops + tCNOT.ops + 3 + js.length * (3 * n + 3) := hrec.1.2
          _ = ops + (js.length + 1) * (3 * n + 3) := by rw [htOps]; ring
      · intro i hi
        have hij : i ≠ j := fun h ↦ hi (h ▸ List.mem_cons_self)
        have hijs : i ∉ js := fun h ↦ hi (List.mem_cons_of_mem j h)
        have ⟨h1, h2⟩ := hrec.2.2.2.1 i hijs
        exact ⟨h1.trans (Function.update_of_ne hij _ s), h2.trans (Function.update_of_ne hij _ s')⟩
      · intro i ⟨hi, hiq, hvi⟩
        rcases List.mem_cons.mp hi with rfl | hijs
        · exact hrec.2.2.2.2.2.1 i hs1j_eq
        · exact hrec.2.2.2.2.1 i ⟨hijs, hiq, hvi⟩
      · intro i hi; exact hrec.2.2.2.2.2.1 i (hpres_eq i hi)
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      have hrec := ih T s s' cnt (ops + 1) δ hsq
      refine ⟨⟨by omega, ?_⟩, hrec.2.1, hrec.2.2.1, ?_, ?_, hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2⟩
      · have hle := hrec.1.2
        nlinarith
      · intro i hi
        exact hrec.2.2.2.1 i (fun hmem ↦ hi (List.mem_cons_of_mem j hmem))
      · intro i ⟨hi, hiq, hvi⟩
        rcases List.mem_cons.mp hi with rfl | hijs
        · by_cases hsj : s i = s' i
          · exact hrec.2.2.2.2.2.1 i hsj
          · exact (h ⟨hiq, hsj, hvi⟩).elim
        · exact hrec.2.2.2.2.1 i ⟨hijs, hiq, hvi⟩

/-- Constructive Bravyi et al. Proposition 4 (`main.tex:248-250`): rewrite
$\omega U_C U_H \frac{\ket{s} + i^\delta \ket{s'}}{\sqrt{2}}$ ($s \neq s'$) in CH-form using
at most $n + 1$ C-type tableau updates ($O(n^2)$ operations). -/
def updateSuperposition {n : ℕ} (ch : CHForm n) (δ : ZMod 4) (s' : Fin n → ZMod 2)
    (hne : ch.sVec ≠ s') : CHUpdateResult n :=
  let scanOps : ℕ := 2 * n
  match hd0 : (List.finRange n).filter (fun q ↦ ch.sVec q ≠ s' q ∧ ch.hMask q = 0),
        hd1 : (List.finRange n).filter (fun q ↦ ch.sVec q ≠ s' q ∧ ch.hMask q = 1) with
  | q₀ :: rest₀, q₁ :: rest₁ =>
    if hq : q₀ ≠ q₁ then
      let st0 := collapseDiffs ch.hMask q₀ false rest₀ (ch.tableau, ch.sVec, s', 0, 0)
      let st1 := collapseDiffs ch.hMask q₁ true rest₁ st0
      let (ω2, s2, δ2) :=
        if st1.2.1 q₀ = 0 then (ch.omega, st1.2.1, δ)
        else (ch.omega * Complex.I ^ δ.val, st1.2.2.1, -δ)
      let tCZ := st1.1.rightMulCZTimed hq
      let res := updateSingleDiff ω2 tCZ.val ch.hMask s2 q₀ δ2
      ⟨res.ch, st1.2.2.2.1 + 1 + res.tableauUpdates,
        scanOps + st1.2.2.2.2 + tCZ.ops + res.bitOps⟩
    else ⟨ch, 0, scanOps⟩
  | q₀ :: rest₀, [] =>
    let st0 := collapseDiffs ch.hMask q₀ false rest₀ (ch.tableau, ch.sVec, s', 0, 0)
    let (ω2, s2, δ2) :=
      if st0.2.1 q₀ = 0 then (ch.omega, st0.2.1, δ)
      else (ch.omega * Complex.I ^ δ.val, st0.2.2.1, -δ)
    let res := updateSingleDiff ω2 st0.1 ch.hMask s2 q₀ δ2
    ⟨res.ch, st0.2.2.2.1 + res.tableauUpdates, scanOps + st0.2.2.2.2 + res.bitOps⟩
  | [], q₁ :: rest₁ =>
    let st1 := collapseDiffs ch.hMask q₁ true rest₁ (ch.tableau, ch.sVec, s', 0, 0)
    let (ω2, s2, δ2) :=
      if st1.2.1 q₁ = 0 then (ch.omega, st1.2.1, δ)
      else (ch.omega * Complex.I ^ δ.val, st1.2.2.1, -δ)
    let res := updateSingleDiff ω2 st1.1 ch.hMask s2 q₁ δ2
    ⟨res.ch, st1.2.2.2.1 + res.tableauUpdates, scanOps + st1.2.2.2.2 + res.bitOps⟩
  | [], [] =>
    have hcontra : False := by
      obtain ⟨q, hq⟩ := Function.ne_iff.mp hne
      rcases zmod2_cases' (ch.hMask q) with hv | hv
      · have hmem : q ∈ (List.finRange n).filter (fun q ↦ ch.sVec q ≠ s' q ∧ ch.hMask q = 0) :=
          List.mem_filter.mpr ⟨List.mem_finRange q, by simp [hq, hv]⟩
        rw [hd0] at hmem; exact List.not_mem_nil hmem
      · have hmem : q ∈ (List.finRange n).filter (fun q ↦ ch.sVec q ≠ s' q ∧ ch.hMask q = 1) :=
          List.mem_filter.mpr ⟨List.mem_finRange q, by simp [hq, hv]⟩
        rw [hd1] at hmem; exact List.not_mem_nil hmem
    hcontra.elim

private lemma swap_superposition {n : ℕ} (ω : ℂ) (T : CTypeTableau n) (v s s' : Fin n → ZMod 2)
    (δ : ZMod 4) :
    (ω * Complex.I ^ δ.val) • applyUnitary T.uC (applyUnitary (hTypeUnitary v)
      (((Real.sqrt 2 : ℂ)⁻¹) • (compBasis s' + (Complex.I ^ (-δ).val) • compBasis s))) =
    ω • applyUnitary T.uC (applyUnitary (hTypeUnitary v)
      (((Real.sqrt 2 : ℂ)⁻¹) • (compBasis s + (Complex.I ^ δ.val) • compBasis s'))) := by
  have hinv : Complex.I ^ δ.val * Complex.I ^ (-δ).val = 1 := by
    rw [← I_pow_zmod4_add, add_neg_cancel, ZMod.val_zero, pow_zero]
  rw [mul_smul]
  congr 1
  rw [← applyUnitary_smul, ← applyUnitary_smul, smul_comm, smul_add, smul_smul, hinv, one_smul,
    add_comm]

theorem updateSuperposition_cost_le {n : ℕ} (ch : CHForm n) (δ : ZMod 4) (s' : Fin n → ZMod 2)
    (hne : ch.sVec ≠ s') :
    (updateSuperposition ch δ s' hne).tableauUpdates ≤ n + 1 ∧
      (updateSuperposition ch δ s' hne).bitOps ≤ 3 * n ^ 2 + 10 * n + 2 := by
  unfold updateSuperposition
  dsimp only
  set d0 := (List.finRange n).filter fun q ↦ ch.sVec q ≠ s' q ∧ ch.hMask q = 0
  set d1 := (List.finRange n).filter fun q ↦ ch.sVec q ≠ s' q ∧ ch.hMask q = 1
  have hlen : d0.length + d1.length ≤ n := by
    have hdisj : Disjoint d0.toFinset d1.toFinset := by
      rw [Finset.disjoint_left]
      intro q h0 h1
      have h0' := (List.mem_filter.mp (List.mem_toFinset.mp h0)).2
      have h1' := (List.mem_filter.mp (List.mem_toFinset.mp h1)).2
      simp only [decide_eq_true_eq] at h0' h1'
      rw [h0'.2] at h1'; exact (by decide : (0 : ZMod 2) ≠ 1) h1'.2
    have hnd0 : d0.Nodup := (List.nodup_finRange n).filter _
    have hnd1 : d1.Nodup := (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd0, ← List.toFinset_card_of_nodup hnd1,
      ← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  split
  · rename_i q₀ rest₀ q₁ rest₁ hd0 hd1
    change d0 = q₀ :: rest₀ at hd0
    change d1 = q₁ :: rest₁ at hd1
    have hq0_spec := (List.mem_filter.mp (hd0 ▸ List.mem_cons_self)).2
    have hq1_spec := (List.mem_filter.mp (hd1 ▸ List.mem_cons_self)).2
    simp only [decide_eq_true_eq] at hq0_spec hq1_spec
    by_cases hq : q₀ ≠ q₁
    · rw [dite_eq_left_of_eq_true (eq_true hq)]
      set st0 := collapseDiffs ch.hMask q₀ false rest₀ (ch.tableau, ch.sVec, s', 0, 0)
      have h0 := collapseDiffs_spec ch.hMask q₀ false hq0_spec.2 rest₀ ch.tableau ch.sVec s' 0 0 δ
        hq0_spec.1
      have hq1_not : q₁ ∉ rest₀ := fun hm ↦ by
        have hmem : q₁ ∈ d0 := hd0 ▸ List.mem_cons_of_mem q₀ hm
        have h' := (List.mem_filter.mp hmem).2
        simp only [decide_eq_true_eq] at h'
        rw [h'.2] at hq1_spec; exact (by decide : (0 : ZMod 2) ≠ 1) hq1_spec.2
      have hq1_diff := h0.2.2.2.1 q₁ hq1_not
      set st1 := collapseDiffs ch.hMask q₁ true rest₁ st0
      have h1 := collapseDiffs_spec ch.hMask q₁ true hq1_spec.2 rest₁ st0.1 st0.2.1 st0.2.2.1
        st0.2.2.2.1 st0.2.2.2.2 δ (by rw [hq1_diff.1, hq1_diff.2]; exact hq1_spec.1)
      have hl0 : d0.length = rest₀.length + 1 := by rw [hd0]; rfl
      have hl1 : d1.length = rest₁.length + 1 := by rw [hd1]; rfl
      have hcb : st0.2.2.2.1 ≤ 0 + rest₀.length := h0.1.1
      have hcb1 : st1.2.2.2.1 ≤ st0.2.2.2.1 + rest₁.length := h1.1.1
      have hob : st0.2.2.2.2 ≤ 0 + rest₀.length * (3 * n + 3) := h0.1.2
      have hob1 : st1.2.2.2.2 ≤ st0.2.2.2.2 + rest₁.length * (3 * n + 3) := h1.1.2
      have hczOps : (st1.1.rightMulCZTimed hq).ops = 3 * n :=
        CTypeTableau.rightMulCZTimed_ops st1.1 hq
      dsimp only
      by_cases hs : st1.2.1 q₀ = 0
      · simp only [hs, ↓reduceIte]
        have hsingle := updateSingleDiff_cost_le ch.omega (st1.1.rightMulCZTimed hq).val ch.hMask
          st1.2.1 q₀ δ
        refine ⟨by omega, ?_⟩
        nlinarith
      · simp only [hs, ↓reduceIte]
        have hsingle := updateSingleDiff_cost_le (ch.omega * Complex.I ^ δ.val)
          (st1.1.rightMulCZTimed hq).val ch.hMask st1.2.2.1 q₀ (-δ)
        refine ⟨by omega, ?_⟩
        nlinarith
    · rw [dite_eq_right_of_eq_false (eq_false hq)]; dsimp only; exact ⟨by omega, by nlinarith⟩
  · rename_i q₀ rest₀ hd0 hd1
    change d0 = q₀ :: rest₀ at hd0
    change d1 = [] at hd1
    have hq0_spec := (List.mem_filter.mp (hd0 ▸ List.mem_cons_self)).2
    simp only [decide_eq_true_eq] at hq0_spec
    set st0 := collapseDiffs ch.hMask q₀ false rest₀ (ch.tableau, ch.sVec, s', 0, 0)
    have h0 := collapseDiffs_spec ch.hMask q₀ false hq0_spec.2 rest₀ ch.tableau ch.sVec s' 0 0 δ
      hq0_spec.1
    have hl0 : d0.length = rest₀.length + 1 := by rw [hd0]; rfl
    have hcb : st0.2.2.2.1 ≤ 0 + rest₀.length := h0.1.1
    have hob : st0.2.2.2.2 ≤ 0 + rest₀.length * (3 * n + 3) := h0.1.2
    dsimp only
    by_cases hs : st0.2.1 q₀ = 0
    · simp only [hs, ↓reduceIte]
      have hsingle := updateSingleDiff_cost_le ch.omega st0.1 ch.hMask st0.2.1 q₀ δ
      refine ⟨by omega, ?_⟩
      nlinarith
    · simp only [hs, ↓reduceIte]
      have hsingle := updateSingleDiff_cost_le (ch.omega * Complex.I ^ δ.val) st0.1 ch.hMask
        st0.2.2.1 q₀ (-δ)
      refine ⟨by omega, ?_⟩
      nlinarith
  · rename_i q₁ rest₁ hd0 hd1
    change d0 = [] at hd0
    change d1 = q₁ :: rest₁ at hd1
    have hq1_spec := (List.mem_filter.mp (hd1 ▸ List.mem_cons_self)).2
    simp only [decide_eq_true_eq] at hq1_spec
    set st1 := collapseDiffs ch.hMask q₁ true rest₁ (ch.tableau, ch.sVec, s', 0, 0)
    have h1 := collapseDiffs_spec ch.hMask q₁ true hq1_spec.2 rest₁ ch.tableau ch.sVec s' 0 0 δ
      hq1_spec.1
    have hl1 : d1.length = rest₁.length + 1 := by rw [hd1]; rfl
    have hcb : st1.2.2.2.1 ≤ 0 + rest₁.length := h1.1.1
    have hob : st1.2.2.2.2 ≤ 0 + rest₁.length * (3 * n + 3) := h1.1.2
    dsimp only
    by_cases hs : st1.2.1 q₁ = 0
    · simp only [hs, ↓reduceIte]
      have hsingle := updateSingleDiff_cost_le ch.omega st1.1 ch.hMask st1.2.1 q₁ δ
      refine ⟨by omega, ?_⟩
      nlinarith
    · simp only [hs, ↓reduceIte]
      have hsingle := updateSingleDiff_cost_le (ch.omega * Complex.I ^ δ.val) st1.1 ch.hMask
        st1.2.2.1 q₁ (-δ)
      refine ⟨by omega, ?_⟩
      nlinarith
  · rename_i hd0 hd1
    change d0 = [] at hd0
    change d1 = [] at hd1
    exfalso
    obtain ⟨q, hq⟩ := Function.ne_iff.mp hne
    rcases zmod2_cases' (ch.hMask q) with hv | hv
    · have hmem : q ∈ d0 := List.mem_filter.mpr ⟨List.mem_finRange q, by simp [hq, hv]⟩
      rw [hd0] at hmem; exact List.not_mem_nil hmem
    · have hmem : q ∈ d1 := List.mem_filter.mpr ⟨List.mem_finRange q, by simp [hq, hv]⟩
      rw [hd1] at hmem; exact List.not_mem_nil hmem

theorem updateSuperposition_correct {n : ℕ} (ch : CHForm n) (δ : ZMod 4) (s' : Fin n → ZMod 2)
    (hne : ch.sVec ≠ s') :
    (updateSuperposition ch δ s' hne).ch.toState =
      ch.omega • applyUnitary ch.tableau.uC (applyUnitary (hTypeUnitary ch.hMask)
        (((Real.sqrt 2 : ℂ)⁻¹) • (compBasis ch.sVec + (Complex.I ^ δ.val) • compBasis s'))) := by
  unfold updateSuperposition
  dsimp only
  set d0 := (List.finRange n).filter fun q ↦ ch.sVec q ≠ s' q ∧ ch.hMask q = 0
  set d1 := (List.finRange n).filter fun q ↦ ch.sVec q ≠ s' q ∧ ch.hMask q = 1
  split
  · rename_i q₀ rest₀ q₁ rest₁ hd0 hd1
    change d0 = q₀ :: rest₀ at hd0
    change d1 = q₁ :: rest₁ at hd1
    have hq0_spec := (List.mem_filter.mp (hd0 ▸ List.mem_cons_self)).2
    have hq1_spec := (List.mem_filter.mp (hd1 ▸ List.mem_cons_self)).2
    simp only [decide_eq_true_eq] at hq0_spec hq1_spec
    have hqne : q₀ ≠ q₁ := by
      intro h; subst h; rw [hq0_spec.2] at hq1_spec; exact (by decide : (0 : ZMod 2) ≠ 1) hq1_spec.2
    rw [dite_eq_left_of_eq_true (eq_true hqne)]
    dsimp only
    have h0 := collapseDiffs_spec ch.hMask q₀ false hq0_spec.2 rest₀ ch.tableau ch.sVec s' 0 0 δ
      hq0_spec.1
    set st0 := collapseDiffs ch.hMask q₀ false rest₀ (ch.tableau, ch.sVec, s', 0, 0)
    have hq1_not : q₁ ∉ rest₀ := fun hm ↦ by
      have hmem : q₁ ∈ d0 := hd0 ▸ List.mem_cons_of_mem q₀ hm
      have h' := (List.mem_filter.mp hmem).2
      simp only [decide_eq_true_eq] at h'
      rw [h'.2] at hq1_spec; exact (by decide : (0 : ZMod 2) ≠ 1) hq1_spec.2
    have hq0_not1 : q₀ ∉ rest₁ := fun hm ↦ by
      have hmem : q₀ ∈ d1 := hd1 ▸ List.mem_cons_of_mem q₁ hm
      have h' := (List.mem_filter.mp hmem).2
      simp only [decide_eq_true_eq] at h'
      rw [h'.2] at hq0_spec; exact (by decide : (1 : ZMod 2) ≠ 0) hq0_spec.2
    have hq1_diff := h0.2.2.2.1 q₁ hq1_not
    have h1 := collapseDiffs_spec ch.hMask q₁ true hq1_spec.2 rest₁ st0.1 st0.2.1 st0.2.2.1
      st0.2.2.2.1 st0.2.2.2.2 δ (by rw [hq1_diff.1, hq1_diff.2]; exact hq1_spec.1)
    set st1 := collapseDiffs ch.hMask q₁ true rest₁ st0
    have hq0_pres := h1.2.2.2.1 q₀ hq0_not1
    have hs1_q0 : st1.2.1 q₀ ≠ st1.2.2.1 q₀ := by
      rw [hq0_pres.1, hq0_pres.2, h0.2.1, h0.2.2.1]; exact hq0_spec.1
    have hs1_q1 : st1.2.1 q₁ ≠ st1.2.2.1 q₁ := by
      rw [h1.2.1, h1.2.2.1, hq1_diff.1, hq1_diff.2]; exact hq1_spec.1
    have hother : ∀ i, i ≠ q₀ → i ≠ q₁ → st1.2.1 i = st1.2.2.1 i := by
      intro i hi0 hi1
      by_cases horig : ch.sVec i = s' i
      · exact h1.2.2.2.2.2.1 i (h0.2.2.2.2.2.1 i horig)
      · rcases zmod2_cases' (ch.hMask i) with hvi | hvi
        · have hmem : i ∈ d0 := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [horig, hvi]⟩
          rw [hd0] at hmem
          have hrest : i ∈ rest₀ := (List.mem_cons.mp hmem).resolve_left hi0
          exact h1.2.2.2.2.2.1 i (h0.2.2.2.2.1 i ⟨hrest, hi0, hvi⟩)
        · have hmem : i ∈ d1 := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [horig, hvi]⟩
          rw [hd1] at hmem
          have hrest : i ∈ rest₁ := (List.mem_cons.mp hmem).resolve_left hi1
          exact h1.2.2.2.2.1 i ⟨hrest, hi1, hvi⟩
    have hchain : ch.omega • applyUnitary st1.1.uC (applyUnitary (hTypeUnitary ch.hMask)
        (((Real.sqrt 2 : ℂ)⁻¹) • (compBasis st1.2.1 + (Complex.I ^ δ.val) • compBasis st1.2.2.1))) =
        ch.omega • applyUnitary ch.tableau.uC (applyUnitary (hTypeUnitary ch.hMask)
          (((Real.sqrt 2 : ℂ)⁻¹) • (compBasis ch.sVec + (Complex.I ^ δ.val) • compBasis s'))) := by
      rw [applyUnitary_smul, applyUnitary_smul, applyUnitary_smul, applyUnitary_smul,
        h1.2.2.2.2.2.2, h0.2.2.2.2.2.2]
    have hcz_step : ∀ (ω2 : ℂ) (a b : Fin n → ZMod 2) (δ2 : ZMod 4),
        a q₀ = 0 → b q₀ = 1 → a q₁ ≠ b q₁ → (∀ i, i ≠ q₀ → i ≠ q₁ → a i = b i) →
        (updateSingleDiff ω2 (st1.1.rightMulCZTimed hqne).val ch.hMask a q₀ δ2).ch.toState =
          ω2 • applyUnitary st1.1.uC (applyUnitary (hTypeUnitary ch.hMask)
            (((Real.sqrt 2 : ℂ)⁻¹) • (compBasis a + (Complex.I ^ δ2.val) • compBasis b))) := by
      intro ω2 a b δ2 ha0 hb0 hab1 hoth
      rw [updateSingleDiff_correct _ _ _ _ _ ha0, CTypeTableau.rightMulCZTimed_val,
        CTypeTableau.uC_rightMulCZ]
      rw [applyUnitary_mul, applyUnitary_smul, applyUnitary_add, applyUnitary_smul,
        applyUnitary_smul, applyUnitary_add, applyUnitary_smul, applyUnitary_smul,
        czGate_hTypeUnitary_compBasis ch.hMask hqne hq0_spec.2 hq1_spec.2 a,
        czGate_hTypeUnitary_compBasis ch.hMask hqne hq0_spec.2 hq1_spec.2 (Function.update a q₀ 1)]
      have ha_fix : Function.update a q₁ (a q₁ + a q₀) = a := by
        ext i; by_cases hi : i = q₁
        · subst hi; simp [ha0]
        · simp [Function.update_of_ne hi]
      have hb_eq : Function.update (Function.update a q₀ 1) q₁
          (Function.update a q₀ 1 q₁ + Function.update a q₀ 1 q₀) = b := by
        ext i
        by_cases hi1 : i = q₁
        · subst hi1
          simp only [Function.update_self, Function.update_of_ne hqne.symm]
          rcases zmod2_cases' (a i) with h1' | h1' <;> rcases zmod2_cases' (b i) with h2' | h2'
          · exact (hab1 (h1'.trans h2'.symm)).elim
          · simp [h1', h2']
          · rw [h1', h2']; decide
          · exact (hab1 (h1'.trans h2'.symm)).elim
        · by_cases hi0 : i = q₀
          · subst hi0; simp [Function.update_of_ne hi1, hb0]
          · simp [Function.update_of_ne hi1, Function.update_of_ne hi0, hoth i hi0 hi1]
      simp only [ha_fix, hb_eq, applyUnitary_smul, applyUnitary_add]
    rw [← hchain]
    by_cases hs0 : st1.2.1 q₀ = 0
    · simp only [hs0, ↓reduceIte]
      have hb0 : st1.2.2.1 q₀ = 1 :=
        (zmod2_cases' _).resolve_left (by rw [← hs0]; exact hs1_q0.symm)
      exact hcz_step ch.omega st1.2.1 st1.2.2.1 δ hs0 hb0 hs1_q1 hother
    · simp only [hs0, ↓reduceIte]
      have ha0 : st1.2.1 q₀ = 1 := (zmod2_cases' _).resolve_left hs0
      have hb0 : st1.2.2.1 q₀ = 0 :=
        (zmod2_cases' _).resolve_right (by rw [← ha0]; exact hs1_q0.symm)
      rw [hcz_step (ch.omega * Complex.I ^ δ.val) st1.2.2.1 st1.2.1 (-δ) hb0 ha0 hs1_q1.symm
        (fun i hi0 hi1 ↦ (hother i hi0 hi1).symm), swap_superposition]
  · rename_i q₀ rest₀ hd0 hd1
    change d0 = q₀ :: rest₀ at hd0
    change d1 = [] at hd1
    dsimp only
    have hq0_spec := (List.mem_filter.mp (hd0 ▸ List.mem_cons_self)).2
    simp only [decide_eq_true_eq] at hq0_spec
    have h0 := collapseDiffs_spec ch.hMask q₀ false hq0_spec.2 rest₀ ch.tableau ch.sVec s' 0 0 δ
      hq0_spec.1
    set st0 := collapseDiffs ch.hMask q₀ false rest₀ (ch.tableau, ch.sVec, s', 0, 0)
    have hs1_q0 : st0.2.1 q₀ ≠ st0.2.2.1 q₀ := by rw [h0.2.1, h0.2.2.1]; exact hq0_spec.1
    have hother : ∀ i, i ≠ q₀ → st0.2.1 i = st0.2.2.1 i := by
      intro i hi0
      by_cases horig : ch.sVec i = s' i
      · exact h0.2.2.2.2.2.1 i horig
      · rcases zmod2_cases' (ch.hMask i) with hvi | hvi
        · have hmem : i ∈ d0 := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [horig, hvi]⟩
          rw [hd0] at hmem
          exact h0.2.2.2.2.1 i ⟨(List.mem_cons.mp hmem).resolve_left hi0, hi0, hvi⟩
        · have hmem : i ∈ d1 := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [horig, hvi]⟩
          rw [hd1] at hmem; exact (List.not_mem_nil hmem).elim
    have hchain : ch.omega • applyUnitary st0.1.uC (applyUnitary (hTypeUnitary ch.hMask)
        (((Real.sqrt 2 : ℂ)⁻¹) • (compBasis st0.2.1 + (Complex.I ^ δ.val) • compBasis st0.2.2.1))) =
        ch.omega • applyUnitary ch.tableau.uC (applyUnitary (hTypeUnitary ch.hMask)
          (((Real.sqrt 2 : ℂ)⁻¹) • (compBasis ch.sVec + (Complex.I ^ δ.val) • compBasis s'))) := by
      rw [applyUnitary_smul, applyUnitary_smul, applyUnitary_smul, applyUnitary_smul,
        h0.2.2.2.2.2.2]
    rw [← hchain]
    by_cases hs0 : st0.2.1 q₀ = 0
    · simp only [hs0, ↓reduceIte]
      have hb0 : st0.2.2.1 q₀ = 1 :=
        (zmod2_cases' _).resolve_left (by rw [← hs0]; exact hs1_q0.symm)
      have heqb : Function.update st0.2.1 q₀ 1 = st0.2.2.1 := funext fun i ↦ by
        by_cases hi : i = q₀
        · subst hi; simp [hb0]
        · simp [Function.update_of_ne hi, hother i hi]
      rw [updateSingleDiff_correct _ _ _ _ _ hs0, heqb]
    · simp only [hs0, ↓reduceIte]
      have ha0 : st0.2.1 q₀ = 1 := (zmod2_cases' _).resolve_left hs0
      have hb0 : st0.2.2.1 q₀ = 0 :=
        (zmod2_cases' _).resolve_right (by rw [← ha0]; exact hs1_q0.symm)
      have heqa : Function.update st0.2.2.1 q₀ 1 = st0.2.1 := funext fun i ↦ by
        by_cases hi : i = q₀
        · subst hi; simp [ha0]
        · simp [Function.update_of_ne hi, (hother i hi).symm]
      rw [updateSingleDiff_correct _ _ _ _ _ hb0, heqa, swap_superposition]
  · rename_i q₁ rest₁ hd0 hd1
    change d0 = [] at hd0
    change d1 = q₁ :: rest₁ at hd1
    dsimp only
    have hq1_spec := (List.mem_filter.mp (hd1 ▸ List.mem_cons_self)).2
    simp only [decide_eq_true_eq] at hq1_spec
    have h1 := collapseDiffs_spec ch.hMask q₁ true hq1_spec.2 rest₁ ch.tableau ch.sVec s' 0 0 δ
      hq1_spec.1
    set st1 := collapseDiffs ch.hMask q₁ true rest₁ (ch.tableau, ch.sVec, s', 0, 0)
    have hs1_q1 : st1.2.1 q₁ ≠ st1.2.2.1 q₁ := by rw [h1.2.1, h1.2.2.1]; exact hq1_spec.1
    have hother : ∀ i, i ≠ q₁ → st1.2.1 i = st1.2.2.1 i := by
      intro i hi1
      by_cases horig : ch.sVec i = s' i
      · exact h1.2.2.2.2.2.1 i horig
      · rcases zmod2_cases' (ch.hMask i) with hvi | hvi
        · have hmem : i ∈ d0 := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [horig, hvi]⟩
          rw [hd0] at hmem; exact (List.not_mem_nil hmem).elim
        · have hmem : i ∈ d1 := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [horig, hvi]⟩
          rw [hd1] at hmem
          exact h1.2.2.2.2.1 i ⟨(List.mem_cons.mp hmem).resolve_left hi1, hi1, hvi⟩
    have hchain : ch.omega • applyUnitary st1.1.uC (applyUnitary (hTypeUnitary ch.hMask)
        (((Real.sqrt 2 : ℂ)⁻¹) • (compBasis st1.2.1 + (Complex.I ^ δ.val) • compBasis st1.2.2.1))) =
        ch.omega • applyUnitary ch.tableau.uC (applyUnitary (hTypeUnitary ch.hMask)
          (((Real.sqrt 2 : ℂ)⁻¹) • (compBasis ch.sVec + (Complex.I ^ δ.val) • compBasis s'))) := by
      rw [applyUnitary_smul, applyUnitary_smul, applyUnitary_smul, applyUnitary_smul,
        h1.2.2.2.2.2.2]
    rw [← hchain]
    by_cases hs0 : st1.2.1 q₁ = 0
    · simp only [hs0, ↓reduceIte]
      have hb0 : st1.2.2.1 q₁ = 1 :=
        (zmod2_cases' _).resolve_left (by rw [← hs0]; exact hs1_q1.symm)
      have heqb : Function.update st1.2.1 q₁ 1 = st1.2.2.1 := funext fun i ↦ by
        by_cases hi : i = q₁
        · subst hi; simp [hb0]
        · simp [Function.update_of_ne hi, hother i hi]
      rw [updateSingleDiff_correct _ _ _ _ _ hs0, heqb]
    · simp only [hs0, ↓reduceIte]
      have ha0 : st1.2.1 q₁ = 1 := (zmod2_cases' _).resolve_left hs0
      have hb0 : st1.2.2.1 q₁ = 0 :=
        (zmod2_cases' _).resolve_right (by rw [← ha0]; exact hs1_q1.symm)
      have heqa : Function.update st1.2.2.1 q₁ 1 = st1.2.1 := funext fun i ↦ by
        by_cases hi : i = q₁
        · subst hi; simp [ha0]
        · simp [Function.update_of_ne hi, (hother i hi).symm]
      rw [updateSingleDiff_correct _ _ _ _ _ hb0, heqa, swap_superposition]
  · rename_i hd0 hd1
    change d0 = [] at hd0
    change d1 = [] at hd1
    exfalso
    obtain ⟨q, hq⟩ := Function.ne_iff.mp hne
    rcases zmod2_cases' (ch.hMask q) with hv | hv
    · have hmem : q ∈ d0 := List.mem_filter.mpr ⟨List.mem_finRange q, by simp [hq, hv]⟩
      rw [hd0] at hmem; exact List.not_mem_nil hmem
    · have hmem : q ∈ d1 := List.mem_filter.mpr ⟨List.mem_finRange q, by simp [hq, hv]⟩
      rw [hd1] at hmem; exact List.not_mem_nil hmem

/-! ### 5. Proposition 1 (Section 2, `main.tex:239-251`) -/

/-- Step-counted update of a CH-form under $\exp(i \frac{\pi}{4} Q)$ for a Hermitian Pauli $Q$
already conjugated past $U_C U_H$ (i.e. $Q = (U_C U_H)^\dagger P (U_C U_H)$). -/
private def updateCHByQuarterPiConj {n : ℕ} (ch : CHForm n) (Q : PauliOp (Fin n)) :
    CHUpdateResult n :=
  let dot := bitDotTimed Q.zVec ch.sVec
  let δ : ZMod 4 := Q.phase + 1 + 2 * (dot.val.val : ZMod 4)
  let sXor := bitXorTimed ch.sVec Q.xVec
  let eqS := bitEqTimed ch.sVec sXor.val
  let preOps : ℕ := dot.ops + sXor.ops + eqS.ops + 1
  if heq : eqS.val = true then
    ⟨⟨ch.omega * ((Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.I ^ δ.val)),
      ch.tableau, ch.hMask, ch.sVec⟩, 0, preOps + 1⟩
  else
    have hne : ch.sVec ≠ sXor.val := fun h ↦ heq ((bitEqTimed_val ch.sVec sXor.val).mpr h)
    let res := updateSuperposition ch δ sXor.val hne
    ⟨res.ch, res.tableauUpdates, preOps + res.bitOps⟩

private lemma updateCHByQuarterPiConj_cost_le {n : ℕ} (ch : CHForm n) (Q : PauliOp (Fin n)) :
    (updateCHByQuarterPiConj ch Q).tableauUpdates ≤ n + 1 ∧
      (updateCHByQuarterPiConj ch Q).bitOps ≤ 3 * n ^ 2 + 13 * n + 3 ∧
      0 < (updateCHByQuarterPiConj ch Q).bitOps := by
  have hdot : (bitDotTimed Q.zVec ch.sVec).ops = n := bitDotTimed_ops Q.zVec ch.sVec
  have hxor : (bitXorTimed ch.sVec Q.xVec).ops = n := bitXorTimed_ops ch.sVec Q.xVec
  have heqOps : (bitEqTimed ch.sVec (bitXorTimed ch.sVec Q.xVec).val).ops = n :=
    bitEqTimed_ops ch.sVec (bitXorTimed ch.sVec Q.xVec).val
  unfold updateCHByQuarterPiConj
  dsimp only
  split_ifs with heq
  · dsimp only
    refine ⟨by omega, ?_, by omega⟩
    nlinarith
  · have hsup := updateSuperposition_cost_le ch
      (Q.phase + 1 + 2 * ((bitDotTimed Q.zVec ch.sVec).val.val : ZMod 4))
      (bitXorTimed ch.sVec Q.xVec).val
      (fun h ↦ heq ((bitEqTimed_val ch.sVec (bitXorTimed ch.sVec Q.xVec).val).mpr h))
    dsimp only
    refine ⟨hsup.1, ?_, by omega⟩
    nlinarith

private lemma updateCHByQuarterPiConj_correct {n : ℕ} (ch : CHForm n) (Q : PauliOp (Fin n))
    (hQ : IsHermitianPauli Q) :
    (updateCHByQuarterPiConj ch Q).ch.toState =
      ch.omega • applyUnitary ch.tableau.uC (applyUnitary (hTypeUnitary ch.hMask)
        (applyMatrix (pauliExp (Real.pi / 4) Q) (compBasis ch.sVec))) := by
  have hexp : applyMatrix (pauliExp (Real.pi / 4) Q) (compBasis ch.sVec) =
      ((Real.sqrt 2 : ℂ)⁻¹) • (compBasis ch.sVec +
        (Complex.I ^ (Q.phase + 1 + 2 * ((∑ q, Q.zVec q * ch.sVec q).val : ZMod 4)).val) •
          compBasis (ch.sVec + Q.xVec)) := by
    rw [pauliExp_eq_cos_add_sin _ hQ, Real.cos_pi_div_four, Real.sin_pi_div_four,
      applyMatrix_add, applyMatrix_smul, applyMatrix_one, applyMatrix_smul,
      applyMatrix_pauli_compBasis, smul_smul, smul_add, smul_smul]
    have h2 : (Real.sqrt 2 : ℂ) / 2 = (Real.sqrt 2 : ℂ)⁻¹ := by
      have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
      have hmul : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      calc (Real.sqrt 2 : ℂ) / 2 = (Real.sqrt 2 : ℂ) / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by
            rw [hmul]
        _ = (Real.sqrt 2 : ℂ)⁻¹ := by rw [div_mul_eq_div_div, div_self hne, one_div]
    have hI1 : (1 : ZMod 4).val = 1 := by decide
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat, h2, I_pow_zmod4_add, hI1, pow_one,
      I_pow_two_mul_zmod2]
    congr 1; congr 1; ring
  rw [hexp]
  unfold updateCHByQuarterPiConj
  dsimp only
  split_ifs with heq
  · dsimp only
    have h : ch.sVec = ch.sVec + Q.xVec := by
      rw [← bitXorTimed_val ch.sVec Q.xVec]
      exact (bitEqTimed_val _ _).mp heq
    have hadd : compBasis ch.sVec +
        (Complex.I ^ (Q.phase + 1 + 2 * ((∑ q, Q.zVec q * ch.sVec q).val : ZMod 4)).val) •
          compBasis (ch.sVec + Q.xVec) =
        (1 + Complex.I ^ (Q.phase + 1 + 2 * ((∑ q, Q.zVec q * ch.sVec q).val : ZMod 4)).val) •
          compBasis ch.sVec := by rw [← h, add_smul, one_smul]
    rw [CHForm.toState_eq, hadd, bitDotTimed_val, smul_smul, applyUnitary_smul,
      applyUnitary_smul, smul_smul]
  · rw [updateSuperposition_correct]
    simp only [bitDotTimed_val, bitXorTimed_val]

/-- Constructive step-counted CH-form update under $\exp(i k \frac{\pi}{4} P)$ for any
$k \in \mathbb{Z}$ and Hermitian Pauli $P$ (**Proposition 1**, `main.tex:239-251`). -/
def updateCHByPauliExp {n : ℕ} (ch : CHForm n) (k : ℤ) (P : PauliOp (Fin n)) :
    CHUpdateResult n :=
  match (k % 8).toNat with
  | 0 => ⟨ch, 0, 1⟩
  | 1 =>
    let tP' := conjPauliByCHTimed ch P
    let res := updateCHByQuarterPiConj ch tP'.val
    ⟨res.ch, res.tableauUpdates, tP'.ops + res.bitOps⟩
  | 2 =>
    let tP' := conjPauliByCHTimed ch P
    let P' := tP'.val
    let dot := bitDotTimed P'.zVec ch.sVec
    let sXor := bitXorTimed ch.sVec P'.xVec
    let ph : ZMod 4 := P'.phase + 1 + 2 * (dot.val.val : ZMod 4)
    ⟨⟨ch.omega * Complex.I ^ ph.val, ch.tableau, ch.hMask, sXor.val⟩,
      0, tP'.ops + dot.ops + sXor.ops + 2⟩
  | 3 =>
    let tP' := conjPauliByCHTimed ch P
    let res := updateCHByQuarterPiConj ⟨-ch.omega, ch.tableau, ch.hMask, ch.sVec⟩
      (PauliOp.negOne * tP'.val)
    ⟨res.ch, res.tableauUpdates, tP'.ops + res.bitOps + 2⟩
  | 4 => ⟨⟨-ch.omega, ch.tableau, ch.hMask, ch.sVec⟩, 0, 1⟩
  | 5 =>
    let tP' := conjPauliByCHTimed ch P
    let res := updateCHByQuarterPiConj ⟨-ch.omega, ch.tableau, ch.hMask, ch.sVec⟩ tP'.val
    ⟨res.ch, res.tableauUpdates, tP'.ops + res.bitOps + 1⟩
  | 6 =>
    let tP' := conjPauliByCHTimed ch P
    let P' := tP'.val
    let dot := bitDotTimed P'.zVec ch.sVec
    let sXor := bitXorTimed ch.sVec P'.xVec
    let ph : ZMod 4 := P'.phase + 3 + 2 * (dot.val.val : ZMod 4)
    ⟨⟨ch.omega * Complex.I ^ ph.val, ch.tableau, ch.hMask, sXor.val⟩,
      0, tP'.ops + dot.ops + sXor.ops + 2⟩
  | _ =>
    let tP' := conjPauliByCHTimed ch P
    let res := updateCHByQuarterPiConj ch (PauliOp.negOne * tP'.val)
    ⟨res.ch, res.tableauUpdates, tP'.ops + res.bitOps + 1⟩

private lemma pauliExp_int_mod8 {n : ℕ} (k : ℤ) {P : PauliOp (Fin n)} (hP : IsHermitianPauli P) :
    pauliExp ((k : ℝ) * (Real.pi / 4)) P =
      pauliExp ((((k % 8).toNat : ℕ) : ℝ) * (Real.pi / 4)) P := by
  have hmod_nonneg : 0 ≤ k % 8 := Int.emod_nonneg k (by norm_num)
  have hdiv : (k : ℝ) * (Real.pi / 4) =
      (((k % 8).toNat : ℕ) : ℝ) * (Real.pi / 4) + (k / 8 : ℤ) * (2 * Real.pi) := by
    have hkR : (k : ℝ) = ((k % 8).toNat : ℝ) + 8 * (k / 8 : ℤ) := by
      exact_mod_cast (by omega : k = (k % 8).toNat + 8 * (k / 8))
    rw [hkR]; ring
  rw [pauliExp_eq_cos_add_sin _ hP, pauliExp_eq_cos_add_sin _ hP, hdiv,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- **Proposition 1 (Correctness)** (Section 2, `main.tex:239-251`):
Updating a CH-form under $\exp(i k \frac{\pi}{4} P)$ produces the exact CH-form of
$\exp(i k \frac{\pi}{4} P) (\omega U_C U_H \ket{s})$. -/
theorem exponentialPauliUpdate_correct {n : ℕ} (ch : CHForm n) (k : ℤ) {P : PauliOp (Fin n)}
    (hP : IsHermitianPauli P) :
    (updateCHByPauliExp ch k P).ch.toState =
      applyMatrix (pauliExp ((k : ℝ) * (Real.pi / 4)) P) ch.toState := by
  set P' := (conjPauliByCHTimed ch P).val
  have hP'_eq : P' = conjPauliByCH ch P := conjPauliByCHTimed_val ch P
  have hP' : IsHermitianPauli P' := hP'_eq ▸ conjPauliByCH_hermitian ch hP
  have hconj : ∀ θ : ℝ,
      applyMatrix (pauliExp θ P) ch.toState =
        ch.omega • applyUnitary ch.tableau.uC (applyUnitary (hTypeUnitary ch.hMask)
          (applyMatrix (pauliExp θ P') (compBasis ch.sVec))) := by
    intro θ
    let U : QubitUnitary n := ch.tableau.uC * hTypeUnitary ch.hMask
    have hconjP : ((U⁻¹ : QubitUnitary n) : QubitMatrix n) * P.toMatrix *
        ((U⁻¹ : QubitUnitary n) : QubitMatrix n)ᴴ = P'.toMatrix := by
      rw [coe_unitary_inv, Matrix.conjTranspose_conjTranspose, hP'_eq]
      exact conjPauliByCH_correct ch P
    have h1 : (U : QubitMatrix n)ᴴ * pauliExp θ P * (U : QubitMatrix n) = pauliExp θ P' := by
      have h := unitary_conj_pauliExp_eq U⁻¹ θ hconjP
      rwa [coe_unitary_inv, Matrix.conjTranspose_conjTranspose] at h
    have hPU : pauliExp θ P * (U : QubitMatrix n) = (U : QubitMatrix n) * pauliExp θ P' := by
      calc
        pauliExp θ P * (U : QubitMatrix n)
            = (U : QubitMatrix n) *
                ((U : QubitMatrix n)ᴴ * pauliExp θ P * (U : QubitMatrix n)) := by
                simp only [← Matrix.mul_assoc, unitary_mul_conjTranspose, Matrix.one_mul]
        _ = (U : QubitMatrix n) * pauliExp θ P' := by rw [h1]
    rw [CHForm.toState_eq, applyMatrix_vec_smul, ← applyUnitary_mul, applyUnitary_eq_applyMatrix,
      applyUnitary_eq_applyMatrix, ← applyMatrix_mul, hPU, applyMatrix_mul,
      ← applyUnitary_eq_applyMatrix, applyUnitary_mul, ← applyUnitary_eq_applyMatrix]
  rw [pauliExp_int_mod8 k hP, hconj]
  have hmod_lt : (k % 8).toNat < 8 := by
    have h1 : 0 ≤ k % 8 := Int.emod_nonneg k (by norm_num)
    have h2 : k % 8 < 8 := Int.emod_lt_of_pos k (by norm_num)
    omega
  unfold updateCHByPauliExp
  dsimp only
  have hI1 : (1 : ZMod 4).val = 1 := by decide
  have hI3 : (3 : ZMod 4).val = 3 := by decide
  interval_cases hr : (k % 8).toNat
  · simp [CHForm.toState_eq]
  · simp only [Nat.cast_one, one_mul]
    exact updateCHByQuarterPiConj_correct ch P' hP'
  · have hpi2 : ((2 : ℕ) : ℝ) * (Real.pi / 4) = Real.pi / 2 := by norm_num; ring
    rw [hpi2, pauliExp_eq_cos_add_sin _ hP', Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [Complex.ofReal_zero, zero_smul, Complex.ofReal_one, mul_one, zero_add,
      applyMatrix_smul, applyMatrix_pauli_compBasis, smul_smul, applyUnitary_smul,
      CHForm.toState_eq, bitDotTimed_val, bitXorTimed_val, I_pow_zmod4_add, hI1, pow_one,
      I_pow_two_mul_zmod2]
    congr 1; ring
  · have h34 : ((3 : ℕ) : ℝ) * (Real.pi / 4) = Real.pi - Real.pi / 4 := by norm_num; ring
    have heq3 : pauliExp (((3 : ℕ) : ℝ) * (Real.pi / 4)) P' =
        (-1 : ℂ) • pauliExp (Real.pi / 4) (PauliOp.negOne * P') := by
      rw [pauliExp_negOne_mul _ hP', pauliExp_eq_cos_add_sin _ hP', pauliExp_eq_cos_add_sin _ hP',
        h34, Real.cos_sub, Real.sin_sub, Real.cos_pi, Real.sin_pi, Real.cos_neg, Real.sin_neg]
      ext u v; simp; ring
    rw [heq3, applyMatrix_smul, applyUnitary_smul, applyUnitary_smul, smul_smul, mul_neg_one]
    exact updateCHByQuarterPiConj_correct ⟨-ch.omega, ch.tableau, ch.hMask, ch.sVec⟩
      (PauliOp.negOne * P') (isHermitianPauli_negOne_mul hP')
  · have hpi : ((4 : ℕ) : ℝ) * (Real.pi / 4) = Real.pi := by norm_num; ring
    rw [hpi, pauliExp_eq_cos_add_sin _ hP', Real.cos_pi, Real.sin_pi]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_smul,
      add_zero, applyMatrix_smul, applyMatrix_one, applyUnitary_smul, smul_smul, mul_neg_one,
      CHForm.toState_eq]
  · have h54 : ((5 : ℕ) : ℝ) * (Real.pi / 4) = Real.pi + Real.pi / 4 := by norm_num; ring
    have heq5 : pauliExp (((5 : ℕ) : ℝ) * (Real.pi / 4)) P' =
        (-1 : ℂ) • pauliExp (Real.pi / 4) P' := by
      rw [pauliExp_eq_cos_add_sin _ hP', pauliExp_eq_cos_add_sin _ hP', h54,
        Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi]
      ext u v; simp; ring
    rw [heq5, applyMatrix_smul, applyUnitary_smul, applyUnitary_smul, smul_smul, mul_neg_one]
    exact updateCHByQuarterPiConj_correct ⟨-ch.omega, ch.tableau, ch.hMask, ch.sVec⟩ P' hP'
  · have h3pi2 : ((6 : ℕ) : ℝ) * (Real.pi / 4) = Real.pi + Real.pi / 2 := by norm_num; ring
    have hI3' : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    rw [h3pi2, pauliExp_eq_cos_add_sin _ hP', Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [mul_zero, mul_one, sub_zero, zero_add, Complex.ofReal_zero, zero_smul,
      Complex.ofReal_neg, Complex.ofReal_one, mul_neg, applyMatrix_smul,
      applyMatrix_pauli_compBasis, smul_smul, applyUnitary_smul, CHForm.toState_eq,
      bitDotTimed_val, bitXorTimed_val, I_pow_zmod4_add, hI3, hI3', I_pow_two_mul_zmod2]
    congr 1; ring
  · have h74 : ((7 : ℕ) : ℝ) * (Real.pi / 4) = 2 * Real.pi - Real.pi / 4 := by norm_num; ring
    have heq7 : pauliExp (((7 : ℕ) : ℝ) * (Real.pi / 4)) P' =
        pauliExp (Real.pi / 4) (PauliOp.negOne * P') := by
      rw [pauliExp_negOne_mul _ hP', pauliExp_eq_cos_add_sin _ hP', pauliExp_eq_cos_add_sin _ hP',
        h74, Real.cos_sub, Real.sin_sub, Real.cos_two_pi, Real.sin_two_pi,
        Real.cos_neg, Real.sin_neg]
      ext u v; simp
    rw [heq7]
    exact updateCHByQuarterPiConj_correct ch (PauliOp.negOne * P') (isHermitianPauli_negOne_mul hP')

/-- **Proposition 1 ($O(n^2)$ Complexity)** (Section 2,
`main.tex:239-251`): Updating a CH-form under $\exp(i k \frac{\pi}{4} P)$ performs at most $n + 1$
elementary $O(n)$ tableau updates and at most $9 n^2 + 23 n + 7$ elementary bit/arithmetic
operations. -/
theorem exponentialPauliUpdate_ops_le {n : ℕ} (ch : CHForm n) (k : ℤ) (P : PauliOp (Fin n)) :
    (updateCHByPauliExp ch k P).tableauUpdates ≤ n + 1 ∧
      (updateCHByPauliExp ch k P).bitOps ≤ 9 * n ^ 2 + 23 * n + 7 := by
  have hconjOps : (conjPauliByCHTimed ch P).ops ≤ 6 * n ^ 2 + 10 * n + 2 :=
    conjPauliByCHTimed_ops_le ch P
  have hq : ∀ (c : CHForm n) (Q : PauliOp (Fin n)),
      (updateCHByQuarterPiConj c Q).tableauUpdates ≤ n + 1 ∧
        (updateCHByQuarterPiConj c Q).bitOps ≤ 3 * n ^ 2 + 13 * n + 3 ∧
        0 < (updateCHByQuarterPiConj c Q).bitOps :=
    fun c Q ↦ updateCHByQuarterPiConj_cost_le c Q
  unfold updateCHByPauliExp
  split <;> dsimp only
  · exact ⟨by omega, by omega⟩
  · have h := hq ch (conjPauliByCHTimed ch P).val
    exact ⟨h.1, by nlinarith⟩
  · have hdot := bitDotTimed_ops (conjPauliByCHTimed ch P).val.zVec ch.sVec
    have hxor := bitXorTimed_ops ch.sVec (conjPauliByCHTimed ch P).val.xVec
    exact ⟨by omega, by nlinarith⟩
  · have h := hq ⟨-ch.omega, ch.tableau, ch.hMask, ch.sVec⟩
      (PauliOp.negOne * (conjPauliByCHTimed ch P).val)
    exact ⟨h.1, by nlinarith⟩
  · exact ⟨by omega, by omega⟩
  · have h := hq ⟨-ch.omega, ch.tableau, ch.hMask, ch.sVec⟩ (conjPauliByCHTimed ch P).val
    exact ⟨h.1, by nlinarith⟩
  · have hdot := bitDotTimed_ops (conjPauliByCHTimed ch P).val.zVec ch.sVec
    have hxor := bitXorTimed_ops ch.sVec (conjPauliByCHTimed ch P).val.xVec
    exact ⟨by omega, by nlinarith⟩
  · have h := hq ch (PauliOp.negOne * (conjPauliByCHTimed ch P).val)
    exact ⟨h.1, by nlinarith⟩

/-- Non-triviality of step counting in `updateCHByPauliExp`: every branch executes `> 0` ops. -/
theorem exponentialPauliUpdate_bitOps_pos {n : ℕ} (ch : CHForm n) (k : ℤ) (P : PauliOp (Fin n)) :
    0 < (updateCHByPauliExp ch k P).bitOps := by
  have h1 := (updateCHByQuarterPiConj_cost_le ch (conjPauliByCHTimed ch P).val).2.2
  unfold updateCHByPauliExp
  split <;> dsimp only <;> omega

/-! ### 6. $O(n^2)$ CH-Form Computational-Basis Amplitude Evaluator (`main.tex:567`) -/

/-- Step-counted $O(n^2)$ evaluator for $\langle x \mid \omega U_C U_H \ket{s} \rangle$
(`main.tex:567`), using $\bra{x} U_C = \bra{0^n} X(x) U_C = \bra{0^n} Q$ with
$Q = U_C^\dagger X(x) U_C$. -/
def chAmplitudeTimed {n : ℕ} (ch : CHForm n) (x : Fin n → ZMod 2) : Timed ℂ :=
  let tQ := conjPauliByCTimed ch.tableau (PauliOp.pauliX x)
  let Q := tQ.val
  let dot := bitDotTimed Q.zVec Q.xVec
  let prod := (List.finRange n).foldl
    (fun (acc : Timed ℂ) q ↦
      let factor : ℂ :=
        if ch.hMask q = 0 then (if Q.xVec q = ch.sVec q then 1 else 0)
        else (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (Q.xVec q * ch.sVec q).val
      ⟨acc.val * factor, acc.ops + 1⟩)
    ⟨ch.omega * Complex.I ^ Q.phase.val * (-1 : ℂ) ^ dot.val.val, 1⟩
  ⟨prod.val, tQ.ops + dot.ops + prod.ops⟩

/-- Exact $O(n^2)$ evaluator for $\langle x \mid \omega U_C U_H \ket{s} \rangle$
(`main.tex:567`). -/
def chAmplitude {n : ℕ} (ch : CHForm n) (x : Fin n → ZMod 2) : ℂ := (chAmplitudeTimed ch x).val

/-- Exact instrumented bit/arithmetic operation count executed by `chAmplitudeTimed ch x`. -/
def chAmplitudeOps {n : ℕ} (ch : CHForm n) (x : Fin n → ZMod 2) : ℕ := (chAmplitudeTimed ch x).ops

private lemma prodLoop_spec {n : ℕ} (f : Fin n → ℂ) :
    ∀ (l : List (Fin n)) (z : ℂ) (k : ℕ), l.Nodup →
      (l.foldl (fun (acc : Timed ℂ) q ↦ ⟨acc.val * f q, acc.ops + 1⟩) ⟨z, k⟩).val =
        z * ∏ q ∈ l.toFinset, f q ∧
      (l.foldl (fun (acc : Timed ℂ) q ↦ ⟨acc.val * f q, acc.ops + 1⟩) ⟨z, k⟩).ops =
        k + l.length := by
  intro l
  induction l with
  | nil => intro z k _; simp
  | cons q l ih =>
    intro z k hnd
    rcases List.nodup_cons.mp hnd with ⟨hq, hl⟩
    have hqfin : q ∉ l.toFinset := by simpa using hq
    rcases ih (z * f q) (k + 1) hl with ⟨hv, ho⟩
    refine ⟨?_, ?_⟩
    · simp only [List.foldl_cons, List.toFinset_cons, Finset.prod_insert hqfin, hv]
      ring
    · simp only [List.foldl_cons, List.length_cons, ho]; omega

private lemma chAmplitudeTimed_ops_eq {n : ℕ} (ch : CHForm n) (x : Fin n → ZMod 2) :
    chAmplitudeOps ch x =
      (conjPauliByCTimed ch.tableau (PauliOp.pauliX x)).ops + n + (n + 1) := by
  set tQ := conjPauliByCTimed ch.tableau (PauliOp.pauliX x)
  set Q := tQ.val
  have hdot := bitDotTimed_ops Q.zVec Q.xVec
  let f : Fin n → ℂ := fun q ↦
    if ch.hMask q = 0 then (if Q.xVec q = ch.sVec q then 1 else 0)
    else (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (Q.xVec q * ch.sVec q).val
  have hprod := (prodLoop_spec f (List.finRange n)
    (ch.omega * Complex.I ^ Q.phase.val * (-1 : ℂ) ^ (bitDotTimed Q.zVec Q.xVec).val.val) 1
    (List.nodup_finRange n)).2
  simp only [List.length_finRange] at hprod
  change tQ.ops + (bitDotTimed Q.zVec Q.xVec).ops +
      ((List.finRange n).foldl (fun (acc : Timed ℂ) q ↦ ⟨acc.val * f q, acc.ops + 1⟩)
        ⟨ch.omega * Complex.I ^ Q.phase.val *
          (-1 : ℂ) ^ (bitDotTimed Q.zVec Q.xVec).val.val, 1⟩).ops = _
  omega

/-- $O(n^2)$ step count of `chAmplitudeTimed` (`main.tex:567`). -/
theorem chAmplitudeOps_le {n : ℕ} (ch : CHForm n) (x : Fin n → ZMod 2) :
    chAmplitudeOps ch x ≤ 3 * n ^ 2 + 8 * n + 3 := by
  have htQ := conjPauliByCTimed_pauliX_ops_le ch.tableau x
  rw [chAmplitudeTimed_ops_eq]
  omega

/-- Non-triviality of `chAmplitudeOps`: every amplitude evaluation executes at least `1` step. -/
theorem chAmplitudeOps_pos {n : ℕ} (ch : CHForm n) (x : Fin n → ZMod 2) :
    0 < chAmplitudeOps ch x := by
  rw [chAmplitudeTimed_ops_eq]
  omega

/-- Correctness of the $O(n^2)$ CH-form amplitude evaluator (`main.tex:567`):
`chAmplitude ch x = ⟪compBasis x, ch.toState⟫_ℂ`. -/
theorem chAmplitude_eq_inner {n : ℕ} (ch : CHForm n) (x : Fin n → ZMod 2) :
    chAmplitude ch x = @inner ℂ _ _ (compBasis x) ch.toState := by
  set tQ := conjPauliByCTimed ch.tableau (PauliOp.pauliX x)
  set Q := conjPauliByC ch.tableau (PauliOp.pauliX x)
  have hQ_eq : tQ.val = Q := conjPauliByCTimed_val ch.tableau (PauliOp.pauliX x)
  have hQ_herm : IsHermitianPauli Q := by
    rw [isHermitianPauli_iff_matrix_isHermitian, ← conjPauliByC_correct]
    have hxH := (isHermitianPauli_iff_matrix_isHermitian (PauliOp.pauliX x)).mp
      (isHermitianPauli_pauliX x)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hxH, Matrix.mul_assoc]
  have hQx : applyMatrix (PauliOp.pauliX x).toMatrix (zeroState n) = compBasis x := by
    rw [zeroState_eq_compBasis, applyMatrix_pauli_compBasis]
    simp
  have huC_zero : applyUnitary ch.tableau.uC (zeroState n) = zeroState n :=
    ch.tableau.isCType.apply_zeroState
  have hinner : @inner ℂ _ _ (compBasis x) ch.toState =
      ch.omega * @inner ℂ _ _ (applyMatrix Q.toMatrix (zeroState n))
        (applyUnitary (hTypeUnitary ch.hMask) (compBasis ch.sVec)) := by
    rw [CHForm.toState_eq, inner_smul_right, ← hQx, applyUnitary_eq_applyMatrix,
      inner_applyMatrix_right, ← applyMatrix_mul]
    have hmul : (ch.tableau.uC : QubitMatrix n)ᴴ * (PauliOp.pauliX x).toMatrix =
        Q.toMatrix * (ch.tableau.uC : QubitMatrix n)ᴴ := by
      have h1 := conjPauliByC_correct ch.tableau (PauliOp.pauliX x)
      calc
        (ch.tableau.uC : QubitMatrix n)ᴴ * (PauliOp.pauliX x).toMatrix
            = ((ch.tableau.uC : QubitMatrix n)ᴴ * (PauliOp.pauliX x).toMatrix *
                (ch.tableau.uC : QubitMatrix n)) * (ch.tableau.uC : QubitMatrix n)ᴴ := by
                simp only [Matrix.mul_assoc, unitary_mul_conjTranspose, Matrix.mul_one]
        _ = Q.toMatrix * (ch.tableau.uC : QubitMatrix n)ᴴ := by rw [h1]
    rw [hmul, applyMatrix_mul]
    have huCh_zero : applyMatrix (ch.tableau.uC : QubitMatrix n)ᴴ (zeroState n) = zeroState n := by
      calc
        applyMatrix (ch.tableau.uC : QubitMatrix n)ᴴ (zeroState n)
            = applyMatrix (ch.tableau.uC : QubitMatrix n)ᴴ
                (applyMatrix (ch.tableau.uC : QubitMatrix n) (zeroState n)) := by
                rw [← applyUnitary_eq_applyMatrix, huC_zero]
        _ = zeroState n := by
            rw [← applyMatrix_mul, unitary_conjTranspose_mul, applyMatrix_one]
    rw [huCh_zero]
  rw [hinner]
  have hQ0 : applyMatrix Q.toMatrix (zeroState n) =
      (Complex.I ^ Q.phase.val) • compBasis Q.xVec := by
    rw [zeroState_eq_compBasis, applyMatrix_pauli_compBasis]
    simp
  let f : Fin n → ℂ := fun q ↦
    if ch.hMask q = 0 then (if Q.xVec q = ch.sVec q then 1 else 0)
    else (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (Q.xVec q * ch.sVec q).val
  have hamp : chAmplitude ch x =
      ch.omega * Complex.I ^ Q.phase.val * (-1 : ℂ) ^ (∑ q : Fin n, Q.zVec q * Q.xVec q).val *
        ∏ q : Fin n, f q := by
    change ((List.finRange n).foldl
      (fun (acc : Timed ℂ) q ↦
        let factor : ℂ :=
          if ch.hMask q = 0 then (if tQ.val.xVec q = ch.sVec q then 1 else 0)
          else (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (tQ.val.xVec q * ch.sVec q).val
        ⟨acc.val * factor, acc.ops + 1⟩)
      ⟨ch.omega * Complex.I ^ tQ.val.phase.val *
        (-1 : ℂ) ^ (bitDotTimed tQ.val.zVec tQ.val.xVec).val.val, 1⟩).val = _
    rw [hQ_eq, bitDotTimed_val]
    have hprod := (prodLoop_spec f (List.finRange n)
      (ch.omega * Complex.I ^ Q.phase.val * (-1 : ℂ) ^ (∑ q : Fin n, Q.zVec q * Q.xVec q).val) 1
      (List.nodup_finRange n)).1
    rw [List.toFinset_finRange] at hprod
    exact hprod
  rw [hQ0, inner_smul_left, inner_compBasis, applyUnitary_eq_applyMatrix,
    applyMatrix_compBasis_ofLp, hTypeUnitary_apply, hamp]
  have hconj_phase : (starRingEnd ℂ) (Complex.I ^ Q.phase.val) =
      Complex.I ^ Q.phase.val * (-1 : ℂ) ^ (∑ q : Fin n, Q.zVec q * Q.xVec q).val := by
    have hQph : (Q * Q).phase = 0 := congrArg PauliOp.phase ((isHermitianPauli_iff Q).mp hQ_herm)
    simp only [PauliOp.phase_mul] at hQph
    have hneg : -Q.phase = Q.phase + 2 * ((∑ q : Fin n, Q.zVec q * Q.xVec q).val : ZMod 4) := by
      linear_combination -hQph
    have hstar : (starRingEnd ℂ) (Complex.I ^ Q.phase.val) = Complex.I ^ (-Q.phase).val := by
      have h1 : (1 : ZMod 4).val = 1 := by decide
      have h2 : (2 : ZMod 4).val = 2 := by decide
      have h3 : (3 : ZMod 4).val = 3 := by decide
      rcases zmod4_cases' Q.phase with hp | hp | hp | hp
      · rw [hp]; simp
      · rw [hp, (by decide : -(1 : ZMod 4) = 3), h1, h3]
        simp [pow_three]
      · rw [hp, (by decide : -(2 : ZMod 4) = 2), h2]
        simp [Complex.I_sq]
      · rw [hp, (by decide : -(3 : ZMod 4) = 1), h1, h3]
        simp [pow_three]
    rw [hstar, hneg, I_pow_zmod4_add, I_pow_two_mul_zmod2]
  rw [hconj_phase]
  dsimp only [f]
  ring

end Papers.arxiv_1902_02359
