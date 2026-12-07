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

public import Papers.arxiv_1902_02359.PauliTransitivity

/-!
# One- and Two-Gate Clifford Extent Bounds (`arXiv:1902.02359`, Section 3)

This module proves the exact 1-gate and 2-gate Clifford extent theorems of Qassim, Wallman, and
Emerson (`main.tex:436, 485-516`), together with the strict submultiplicativity witness and the
exact 2-gate Clifford membership characterization (including a formal counterexample and sharp
repair for the signed `$PQ = -I$` case of `main.tex:511`):

- `pauliExp_optimal_decomp`, `pauliExp_neg_optimal_decomp`
- `pauliWitness1`, `norm_trace_pauliWitness1_clifford_le_one`: reusable 1-qubit dual witness
- `cliffordExtent_pauliExp_eq`: $\Omega(e^{i\theta P}) = \cos\theta + (\sqrt{2}-1)\sin\theta$
  for every $n \ge 1$, non-scalar Hermitian Pauli $P$, and $\theta \in [0, \pi/4]$
- `cliffordExtent_mul_strict_witness`: strict inequality in
  Eq. (17) (`main.tex:428, 436`) at $A = B = e^{i\frac{\pi}{8} Z_0}$
- `cliffordExtent_two_pauliExp_mul`: $\Omega(e^{i\theta_1 P} e^{i\theta_2 Q}) =
  \Omega(e^{i\theta_1 P})\Omega(e^{i\theta_2 Q})$ for all distinct non-scalar Hermitian $P, Q$
- `two_pauliExp_clifford_literal_counterexample` & `two_pauliExp_mem_cliffordGroup_iff`
-/

public section

noncomputable section

open Complex Finset Matrix
open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_1902_02359

open InformationTheory.Coding

/-! ### 1. Optimal Single-Gate Pauli-Exponential Decompositions (`main.tex:485-493`) -/

/-- Eq. (21) (`main.tex:487`, `+` sign):
$e^{i\theta P} = (\cos\theta - \sin\theta) I + (\sqrt{2}\sin\theta) e^{i\frac{\pi}{4} P}$. -/
theorem pauliExp_optimal_decomp {n : ℕ} (θ : ℝ) {P : PauliOp (Fin n)} (hP : IsHermitianPauli P) :
    pauliExp θ P =
      ((Real.cos θ - Real.sin θ : ℝ) : ℂ) • (1 : QubitMatrix n) +
      ((Real.sqrt 2 * Real.sin θ : ℝ) : ℂ) • pauliExp (Real.pi / 4) P := by
  rw [pauliExp_eq_cos_add_sin θ hP, pauliExp_eq_cos_add_sin (Real.pi / 4) hP,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2) = 1 := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    linear_combination (1 / 2 : ℂ) * h2
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  linear_combination
    -((Real.sin θ : ℂ) * ((1 : QubitMatrix n) u v + Complex.I * P.toMatrix u v)) * hsq

/-- Eq. (21) (`main.tex:487`, `-` sign):
$e^{-i\theta P} = (\cos\theta - \sin\theta) I + (\sqrt{2}\sin\theta) e^{-i\frac{\pi}{4} P}$. -/
theorem pauliExp_neg_optimal_decomp {n : ℕ} (θ : ℝ) {P : PauliOp (Fin n)}
    (hP : IsHermitianPauli P) :
    pauliExp (-θ) P =
      ((Real.cos θ - Real.sin θ : ℝ) : ℂ) • (1 : QubitMatrix n) +
      ((Real.sqrt 2 * Real.sin θ : ℝ) : ℂ) • pauliExp (-(Real.pi / 4)) P := by
  rw [← pauliExp_negOne_mul θ hP, ← pauliExp_negOne_mul (Real.pi / 4) hP]
  exact pauliExp_optimal_decomp θ (isHermitianPauli_negOne_mul hP)

/-- Helper: $\sin\theta \le \cos\theta$ on $[0, \pi/4]$, with strict inequality on $[0, \pi/4)$. -/
theorem sin_le_cos_of_mem_Icc {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 4) :
    Real.sin θ ≤ Real.cos θ := by
  rw [← Real.cos_pi_div_two_sub]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

/-- Helper: $\sin\theta < \cos\theta$ for $0 \le \theta < \pi/4$. -/
theorem sin_lt_cos_of_lt_pi_div_four {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < Real.pi / 4) :
    Real.sin θ < Real.cos θ := by
  rw [← Real.cos_pi_div_two_sub]
  exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-- Algebraic excess identity: $(\cos\theta + (\sqrt{2}-1)\sin\theta)^2 - 1 =
2(\sqrt{2}-1)\sin\theta(\cos\theta - \sin\theta)$. -/
theorem one_gate_extent_sq_sub_one (θ : ℝ) :
    (Real.cos θ + (Real.sqrt 2 - 1) * Real.sin θ) ^ 2 - 1 =
      2 * (Real.sqrt 2 - 1) * Real.sin θ * (Real.cos θ - Real.sin θ) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- Strict positivity $\cos\theta + (\sqrt{2}-1)\sin\theta > 1$ for $\theta \in (0, \pi/4)$. -/
theorem one_lt_one_gate_extent {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 4) :
    1 < Real.cos θ + (Real.sqrt 2 - 1) * Real.sin θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hdiff : 0 < Real.cos θ - Real.sin θ :=
    sub_pos.mpr (sin_lt_cos_of_lt_pi_div_four h0.le h1)
  have hs2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq_gt : 1 < (Real.cos θ + (Real.sqrt 2 - 1) * Real.sin θ) ^ 2 := by
    have h := one_gate_extent_sq_sub_one θ
    have hpos : 0 < 2 * (Real.sqrt 2 - 1) * Real.sin θ * (Real.cos θ - Real.sin θ) := by
      positivity
    linarith
  have hnonneg : 0 ≤ Real.cos θ + (Real.sqrt 2 - 1) * Real.sin θ := by
    have hcos : 0 ≤ Real.cos θ := by linarith
    nlinarith
  nlinarith

/-- Upper bound $\Omega(e^{i\theta P}) \le \cos\theta + (\sqrt{2}-1)\sin\theta$ for
$\theta \in [0, \pi/4]$. -/
theorem cliffordExtent_pauliExp_le {n : ℕ} (θ : ℝ) {P : PauliOp (Fin n)}
    (hP : IsHermitianPauli P) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 4) :
    cliffordExtent n (pauliExp θ P) ≤ Real.cos θ + (Real.sqrt 2 - 1) * Real.sin θ := by
  let c0 : ℝ := Real.cos θ - Real.sin θ
  let c1 : ℝ := Real.sqrt 2 * Real.sin θ
  have hc0 : 0 ≤ c0 := sub_nonneg.mpr (sin_le_cos_of_mem_Icc h0 h1)
  have hsin0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hc1 : 0 ≤ c1 := mul_nonneg (Real.sqrt_nonneg 2) hsin0
  let C1 : CliffordGroup n :=
    ⟨pauliExpUnitary (Real.pi / 4) P hP, pauliExp_quarterPi_mem_cliffordGroup P hP⟩
  let d : CliffordDecomp n (pauliExp θ P) :=
    ⟨2, fun j ↦ if j.val = 0 then (c0 : ℂ) else (c1 : ℂ),
      fun j ↦ if j.val = 0 then 1 else C1, by
        rw [Fin.sum_univ_two]
        simpa [c0, c1, C1] using pauliExp_optimal_decomp θ hP⟩
  calc
    cliffordExtent n (pauliExp θ P) ≤ d.l1Norm := cliffordExtent_le d
    _ = ‖(c0 : ℂ)‖ + ‖(c1 : ℂ)‖ := by simp [CliffordDecomp.l1Norm_eq, d, Fin.sum_univ_two]
    _ = c0 + c1 := by
          rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hc0,
            Real.norm_of_nonneg hc1]
    _ = Real.cos θ + (Real.sqrt 2 - 1) * Real.sin θ := by dsimp only [c0, c1]; ring

/-! ### 2. Universal Single-Qubit Dual Witness Criterion -/

/-- Single-qubit Hermitian-skew Pauli witness matrix
$W(r_I, r_X, r_Y, r_Z) = r_I I + i r_X X + i r_Y Y + i r_Z Z$. -/
def pauliWitness1 (rI rX rY rZ : ℝ) : QubitMatrix 1 :=
  (rI : ℂ) • (1 : QubitMatrix 1) +
  (Complex.I * (rX : ℂ)) • (pauliXAt (0 : Fin 1)).toMatrix +
  (Complex.I * (rY : ℂ)) • (pauliYAt (0 : Fin 1)).toMatrix +
  (Complex.I * (rZ : ℂ)) • (pauliZAt (0 : Fin 1)).toMatrix

private lemma pauliZ0_apply_1 (u v : Fin 1 → ZMod 2) :
    (pauliZAt (0 : Fin 1)).toMatrix u v = if u = v then (-1 : ℂ) ^ (v 0).val else 0 := by
  simp [pauliZAt_eq, PauliOp.toMatrix_apply]

private lemma eq_add_single0_iff (u v : Fin 1 → ZMod 2) :
    u = v + Pi.single (M := fun _ : Fin 1 ↦ ZMod 2) 0 1 ↔ u 0 ≠ v 0 := by
  constructor
  · intro h
    have h0 : u 0 = v 0 + 1 := by
      simpa only [Pi.add_apply, Pi.single_eq_same] using congrFun h 0
    exact (by decide : ∀ x y : ZMod 2, x = y + 1 → x ≠ y) (u 0) (v 0) h0
  · intro h; ext i; fin_cases i
    change u 0 = v 0 + (Pi.single (M := fun _ : Fin 1 ↦ ZMod 2) 0 1) 0
    rw [Pi.single_eq_same]
    exact (by decide : ∀ x y : ZMod 2, x ≠ y → x = y + 1) (u 0) (v 0) h

private lemma pauliX0_apply_1 (u v : Fin 1 → ZMod 2) :
    (pauliXAt (0 : Fin 1)).toMatrix u v = if u 0 ≠ v 0 then 1 else 0 := by
  simp only [pauliXAt_eq, PauliOp.toMatrix_apply, PauliOp.phase_pauliX, PauliOp.xVec_pauliX,
    PauliOp.zVec_pauliX, Pi.zero_apply, ZMod.val_zero, pow_zero, zero_mul, Finset.prod_const_one,
    one_mul]
  exact if_congr (eq_add_single0_iff u v) rfl rfl

private lemma pauliY0_apply_1 (u v : Fin 1 → ZMod 2) :
    (pauliYAt (0 : Fin 1)).toMatrix u v =
      if u 0 ≠ v 0 then Complex.I * (-1 : ℂ) ^ (v 0).val else 0 := by
  simp only [pauliYAt_eq, PauliOp.toMatrix_apply, PauliOp.ofLocalFactors_def, zero_add,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.single_eq_same, one_mul,
    Finset.prod_singleton]
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hv4 : (1 : ZMod 4).val = 1 := by decide
  have hx : (fun q : Fin 1 ↦ (Pi.single (M := fun _ : Fin 1 ↦ ZMod 2 × ZMod 2) 0 (1, 1) q).1) =
      Pi.single (M := fun _ : Fin 1 ↦ ZMod 2) 0 1 := funext fun q ↦ by fin_cases q; simp
  rw [hv1, Nat.cast_one, hv4, pow_one, hx]
  exact if_congr (eq_add_single0_iff u v) rfl rfl

private lemma mem_fin1_zmod2 (f : Fin 1 → ZMod 2) :
    f = (fun _ ↦ 0) ∨ f = (fun _ ↦ 1) := by
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (f 0) with h | h
  · left; ext i; fin_cases i; exact h
  · right; ext i; fin_cases i; exact h

private lemma univ_fin1_zmod2 :
    (Finset.univ : Finset (Fin 1 → ZMod 2)) = {fun _ ↦ 0, fun _ ↦ 1} := by
  ext f; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact mem_fin1_zmod2 f

private lemma ne_z0_z1 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) ≠ (fun _ : Fin 1 ↦ (1 : ZMod 2)) := by
  intro h; have := congrFun h 0; exact (by decide : (0 : ZMod 2) ≠ 1) this

/-- Trace of $W(r_I, r_X, r_Y, r_Z)^\dagger \cdot (a_I I + a_X X + a_Y Y + a_Z Z)$. -/
theorem trace_pauliWitness1_conjTranspose_mul_pauliSum (rI rX rY rZ : ℝ) (aI aX aY aZ : ℂ) :
    ((pauliWitness1 rI rX rY rZ)ᴴ *
      (aI • (1 : QubitMatrix 1) + aX • (pauliXAt 0).toMatrix +
        aY • (pauliYAt 0).toMatrix + aZ • (pauliZAt 0).toMatrix)).trace =
      2 * ((rI : ℂ) * aI - Complex.I * (rX : ℂ) * aX -
        Complex.I * (rY : ℂ) * aY - Complex.I * (rZ : ℂ) * aZ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    pauliWitness1, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pauliX0_apply_1,
    pauliY0_apply_1, pauliZ0_apply_1, univ_fin1_zmod2, Finset.sum_pair ne_z0_z1,
    smul_eq_mul, map_add, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  norm_num [ne_z0_z1, ne_z0_z1.symm, ZMod.val_zero, ZMod.val_one,
    (by decide : (1 : ZMod 2) ≠ 0), (by decide : (0 : ZMod 2) ≠ 1)]
  linear_combination ((rY : ℂ) * aY * 2 * Complex.I) * Complex.I_sq

private lemma trace_pauliWitness1_clifford1Rep (rI rX rY rZ : ℝ) (a : Fin 6) (b : Fin 4) :
    ((pauliWitness1 rI rX rY rZ)ᴴ * ((clifford1Rep a b).1 : QubitMatrix 1)).trace =
      let ι : ℂ := Complex.I ^ b.val
      let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
      match a with
      | ⟨0, _⟩ => ((rI : ℂ) - Complex.I * (rZ : ℂ)) + ((rI : ℂ) + Complex.I * (rZ : ℂ)) * ι
      | ⟨1, _⟩ => (-Complex.I * (rX : ℂ) - (rY : ℂ)) + (-Complex.I * (rX : ℂ) + (rY : ℂ)) * ι
      | ⟨2, _⟩ => s * (((rI : ℂ) - Complex.I * (rZ : ℂ) - Complex.I * (rX : ℂ) - (rY : ℂ)) +
          (-(rI : ℂ) - Complex.I * (rZ : ℂ) - Complex.I * (rX : ℂ) + (rY : ℂ)) * ι)
      | ⟨3, _⟩ => s * (((rI : ℂ) - Complex.I * (rZ : ℂ) + Complex.I * (rX : ℂ) + (rY : ℂ)) +
          ((rI : ℂ) + Complex.I * (rZ : ℂ) - Complex.I * (rX : ℂ) + (rY : ℂ)) * ι)
      | ⟨4, _⟩ => s * (((rI : ℂ) - Complex.I * (rZ : ℂ) + (rX : ℂ) - Complex.I * (rY : ℂ)) +
          (-Complex.I * (rI : ℂ) + (rZ : ℂ) - Complex.I * (rX : ℂ) + (rY : ℂ)) * ι)
      | ⟨5, _⟩ => s * (((rI : ℂ) - Complex.I * (rZ : ℂ) - (rX : ℂ) + Complex.I * (rY : ℂ)) +
          (Complex.I * (rI : ℂ) - (rZ : ℂ) - Complex.I * (rX : ℂ) + (rY : ℂ)) * ι) := by
  have hpowS : ∀ k : ℕ,
      (((⟨phaseGate 0, phaseGate_mem_cliffordGroup 0⟩ : CliffordGroup 1) ^ k).1 :
        QubitMatrix 1) =
        Matrix.of fun u v ↦ if u = v then (if u 0 = 0 then 1 else Complex.I ^ k) else 0 := by
    intro k; induction k with
    | zero => ext u v; simp [Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ, Subgroup.coe_mul, Submonoid.coe_mul, ih]; ext u v
      simp only [Matrix.mul_apply, Matrix.of_apply, phaseGate_apply, univ_fin1_zmod2,
        Finset.sum_pair ne_z0_z1]
      rcases mem_fin1_zmod2 u with rfl | rfl <;> rcases mem_fin1_zmod2 v with rfl | rfl <;>
        simp [ne_z0_z1, ne_z0_z1.symm, pow_succ]
  have htr_mat : ∀ M : QubitMatrix 1,
      ((pauliWitness1 rI rX rY rZ)ᴴ * M).trace =
        ((rI : ℂ) - Complex.I * (rZ : ℂ)) * M (fun _ ↦ 0) (fun _ ↦ 0) +
        ((rI : ℂ) + Complex.I * (rZ : ℂ)) * M (fun _ ↦ 1) (fun _ ↦ 1) +
        (-Complex.I * (rX : ℂ) - (rY : ℂ)) * M (fun _ ↦ 1) (fun _ ↦ 0) +
        (-Complex.I * (rX : ℂ) + (rY : ℂ)) * M (fun _ ↦ 0) (fun _ ↦ 1) := by
    intro M
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      pauliWitness1, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pauliX0_apply_1,
      pauliY0_apply_1, pauliZ0_apply_1, univ_fin1_zmod2, Finset.sum_pair ne_z0_z1,
      smul_eq_mul, map_add, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    norm_num [ne_z0_z1, ne_z0_z1.symm, ZMod.val_zero, ZMod.val_one,
      (by decide : (1 : ZMod 2) ≠ 0), (by decide : (0 : ZMod 2) ≠ 1)]
    linear_combination
      ((rY : ℂ) * M (fun _ ↦ 1) (fun _ ↦ 0) - (rY : ℂ) * M (fun _ ↦ 0) (fun _ ↦ 1)) * Complex.I_sq
  rw [htr_mat, clifford1Rep_eq, Subgroup.coe_mul, Submonoid.coe_mul, hpowS b.val]
  fin_cases a <;>
    simp only [clifford1Base_eq, Subgroup.coe_mul, Submonoid.coe_mul, OneMemClass.coe_one,
      Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, coe_pauliUnitary, hadamardGate_apply,
      phaseGate_apply, pauliX0_apply_1, univ_fin1_zmod2, Finset.sum_pair ne_z0_z1,
      ne_z0_z1, ne_z0_z1.symm, ↓reduceIte] <;>
    norm_num [ZMod.val_zero, ZMod.val_one, (by decide : (1 : ZMod 2) ≠ 0),
      (by decide : (0 : ZMod 2) ≠ 1)] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- Universal 1-qubit dual feasibility criterion: if $|r_I| \le \frac{1}{2}$,
$|r_X|, |r_Y|, |r_Z| \le \frac{\sqrt{2}-1}{2}$, and $|r_I| + |r_X| + |r_Y| + |r_Z| \le 1$,
then $|\mathrm{Tr}(W(r_I, r_X, r_Y, r_Z)^\dagger C)| \le 1$ for every
$C \in \mathcal{C}_1$. -/
theorem norm_trace_pauliWitness1_clifford_le_one {rI rX rY rZ : ℝ}
    (hI : |rI| ≤ 1 / 2)
    (hX : |rX| ≤ (Real.sqrt 2 - 1) / 2)
    (hY : |rY| ≤ (Real.sqrt 2 - 1) / 2)
    (hZ : |rZ| ≤ (Real.sqrt 2 - 1) / 2)
    (hsum : |rI| + |rX| + |rY| + |rZ| ≤ 1) (C : CliffordGroup 1) :
    ‖((pauliWitness1 rI rX rY rZ)ᴴ * (C.1 : QubitMatrix 1)).trace‖ ≤ 1 := by
  obtain ⟨ω, a, b, hω, hC⟩ := clifford1_exists_phase_eq C
  rw [hC, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, hω, one_mul,
    trace_pauliWitness1_clifford1Rep]
  clear hC
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_re : ((Real.sqrt 2 : ℂ)⁻¹).re = Real.sqrt 2 / 2 := by
    simp [Complex.inv_re, Complex.normSq_ofReal]
  have hinv_im : ((Real.sqrt 2 : ℂ)⁻¹).im = 0 := by simp [Complex.inv_im]
  have hbd_single : ∀ x : ℝ, |x| ≤ 1 / 2 → (2 * x) ^ 2 ≤ 1 := fun x hx ↦ by
    have := abs_le.mp hx; nlinarith
  have hbd_pair : ∀ x y : ℝ, |x| + |y| ≤ Real.sqrt 2 / 2 → 2 * (x + y) ^ 2 ≤ 1 ∧
      2 * (x - y) ^ 2 ≤ 1 := fun x y hxy ↦
    ⟨by nlinarith [abs_le.mp ((abs_add_le x y).trans hxy)],
     by nlinarith [abs_le.mp ((abs_sub x y).trans hxy)]⟩
  have f4 : ∀ s1 s2 s3 s4 : ℝ, |s1| = |rI| → |s2| = |rX| → |s3| = |rY| → |s4| = |rZ| →
      (s1 + s2 + s3 + s4) ^ 2 ≤ 1 := fun s1 s2 s3 s4 h1 h2 h3 h4 ↦ by
    have habs : |s1 + s2 + s3 + s4| ≤ 1 := by
      linarith [abs_add_le (s1 + s2 + s3) s4, abs_add_le (s1 + s2) s3, abs_add_le s1 s2]
    nlinarith [abs_le.mp habs]
  let target : Fin 6 → Fin 4 → { x : ℝ // x ≤ 1 }
    | ⟨0, _⟩, ⟨0, _⟩ => ⟨(2 * rI) ^ 2, hbd_single rI hI⟩
    | ⟨0, _⟩, ⟨1, _⟩ => ⟨2 * (rI - rZ) ^ 2, (hbd_pair rI rZ (by linarith)).2⟩
    | ⟨0, _⟩, ⟨2, _⟩ => ⟨(2 * rZ) ^ 2, hbd_single rZ (by nlinarith)⟩
    | ⟨0, _⟩, ⟨3, _⟩ => ⟨2 * (rI + rZ) ^ 2, (hbd_pair rI rZ (by linarith)).1⟩
    | ⟨1, _⟩, ⟨0, _⟩ => ⟨(2 * rX) ^ 2, hbd_single rX (by nlinarith)⟩
    | ⟨1, _⟩, ⟨1, _⟩ => ⟨2 * (rX - rY) ^ 2, (hbd_pair rX rY (by nlinarith)).2⟩
    | ⟨1, _⟩, ⟨2, _⟩ => ⟨(2 * rY) ^ 2, hbd_single rY (by nlinarith)⟩
    | ⟨1, _⟩, ⟨3, _⟩ => ⟨2 * (rX + rY) ^ 2, (hbd_pair rX rY (by nlinarith)).1⟩
    | ⟨2, _⟩, ⟨0, _⟩ => ⟨2 * (rX + rZ) ^ 2, (hbd_pair rX rZ (by nlinarith)).1⟩
    | ⟨2, _⟩, ⟨1, _⟩ => ⟨(rI + rX + (-rY) + rZ) ^ 2, f4 rI rX (-rY) rZ rfl rfl (abs_neg _) rfl⟩
    | ⟨2, _⟩, ⟨2, _⟩ => ⟨2 * (rI - rY) ^ 2, (hbd_pair rI rY (by linarith)).2⟩
    | ⟨2, _⟩, ⟨3, _⟩ =>
        ⟨(rI + (-rX) + (-rY) + (-rZ)) ^ 2,
          f4 rI (-rX) (-rY) (-rZ) rfl (abs_neg _) (abs_neg _) (abs_neg _)⟩
    | ⟨3, _⟩, ⟨0, _⟩ => ⟨2 * (rI + rY) ^ 2, (hbd_pair rI rY (by linarith)).1⟩
    | ⟨3, _⟩, ⟨1, _⟩ => ⟨(rI + rX + rY + (-rZ)) ^ 2, f4 rI rX rY (-rZ) rfl rfl rfl (abs_neg _)⟩
    | ⟨3, _⟩, ⟨2, _⟩ => ⟨2 * (rX - rZ) ^ 2, (hbd_pair rX rZ (by nlinarith)).2⟩
    | ⟨3, _⟩, ⟨3, _⟩ => ⟨(rI + (-rX) + rY + rZ) ^ 2, f4 rI (-rX) rY rZ rfl (abs_neg _) rfl rfl⟩
    | ⟨4, _⟩, ⟨0, _⟩ => ⟨(rI + rX + rY + rZ) ^ 2, f4 rI rX rY rZ rfl rfl rfl rfl⟩
    | ⟨4, _⟩, ⟨1, _⟩ => ⟨2 * (rI + rX) ^ 2, (hbd_pair rI rX (by linarith)).1⟩
    | ⟨4, _⟩, ⟨2, _⟩ =>
        ⟨(rI + rX + (-rY) + (-rZ)) ^ 2, f4 rI rX (-rY) (-rZ) rfl rfl (abs_neg _) (abs_neg _)⟩
    | ⟨4, _⟩, ⟨3, _⟩ => ⟨2 * (rY + rZ) ^ 2, (hbd_pair rY rZ (by nlinarith)).1⟩
    | ⟨5, _⟩, ⟨0, _⟩ =>
        ⟨(rI + (-rX) + rY + (-rZ)) ^ 2, f4 rI (-rX) rY (-rZ) rfl (abs_neg _) rfl (abs_neg _)⟩
    | ⟨5, _⟩, ⟨1, _⟩ => ⟨2 * (rY - rZ) ^ 2, (hbd_pair rY rZ (by nlinarith)).2⟩
    | ⟨5, _⟩, ⟨2, _⟩ =>
        ⟨(rI + (-rX) + (-rY) + rZ) ^ 2, f4 rI (-rX) (-rY) rZ rfl (abs_neg _) (abs_neg _) rfl⟩
    | ⟨5, _⟩, ⟨3, _⟩ => ⟨2 * (rI - rX) ^ 2, (hbd_pair rI rX (by linarith)).2⟩
  suffices hsq_le : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 ≤ 1 → ‖z‖ ≤ 1 by
    apply hsq_le
    refine le_trans (le_of_eq ?_) (target a b).2
    have hIb : Complex.I ^ b.val = match b with
        | ⟨0, _⟩ => 1 | ⟨1, _⟩ => Complex.I | ⟨2, _⟩ => -1 | ⟨3, _⟩ => -Complex.I := by
      fin_cases b <;> simp [pow_three, Complex.I_sq]
    rw [hIb]; clear hIb
    by_cases ha2 : a.val < 2
    · fin_cases a <;> simp at ha2 <;> fin_cases b <;>
        (simp only [target, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]; ring)
    · fin_cases a <;> simp at ha2 <;> fin_cases b <;>
        (simp only [target, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
          hinv_re, hinv_im]; ring_nf; simp only [hsq2]; ring)
  intro z hz
  have hnorm : ‖z‖ ^ 2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq]; simpa [Complex.normSq_apply, sq] using hz
  nlinarith [norm_nonneg z]

/-! ### 3. Exact Single-Gate Clifford Extent -/

private theorem cliffordExtent_pauliExp_pauliZ0_one {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 4) :
    cliffordExtent 1 (pauliExp θ (pauliZAt (0 : Fin 1))) =
      Real.cos θ + (Real.sqrt 2 - 1) * Real.sin θ := by
  refine le_antisymm (cliffordExtent_pauliExp_le θ (isHermitianPauli_pauliZAt 0) h0 h1) ?_
  let W1 := pauliWitness1 (1 / 2) 0 0 ((Real.sqrt 2 - 1) / 2)
  have hs2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hW1 : ∀ C : CliffordGroup 1, ‖(W1ᴴ * (C.1 : QubitMatrix 1)).trace‖ ≤ 1 := by
    refine norm_trace_pauliWitness1_clifford_le_one ?_ ?_ ?_ ?_ ?_
    · rw [abs_of_nonneg (by norm_num)]
    · simp; linarith
    · simp; linarith
    · rw [abs_of_nonneg (by linarith)]
    · rw [abs_of_nonneg (by norm_num), abs_zero, abs_of_nonneg (by linarith)]; nlinarith
  have htr : (W1ᴴ * pauliExp θ (pauliZAt (0 : Fin 1))).trace =
      ((Real.cos θ + (Real.sqrt 2 - 1) * Real.sin θ : ℝ) : ℂ) := by
    have hexp : pauliExp θ (pauliZAt (0 : Fin 1)) =
        (Real.cos θ : ℂ) • (1 : QubitMatrix 1) + (0 : ℂ) • (pauliXAt 0).toMatrix +
          (0 : ℂ) • (pauliYAt 0).toMatrix +
          (Complex.I * (Real.sin θ : ℂ)) • (pauliZAt 0).toMatrix := by
      rw [pauliExp_eq_cos_add_sin θ (isHermitianPauli_pauliZAt 0)]; simp
    rw [hexp, trace_pauliWitness1_conjTranspose_mul_pauliSum]
    push_cast
    ring_nf
    rw [Complex.I_sq]; ring
  have hnonneg : 0 ≤ Real.cos θ + (Real.sqrt 2 - 1) * Real.sin θ := by
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
    have hcos : 0 ≤ Real.cos θ := by linarith [sin_le_cos_of_mem_Icc h0 h1]
    nlinarith
  have hlb := cliffordExtent_dual_lower_bound (pauliExp θ (pauliZAt 0)) W1 hW1
  rw [htr, Complex.norm_real, Real.norm_of_nonneg hnonneg] at hlb
  exact hlb

private lemma eq_iff_splitBits {a b : ℕ} (u v : Fin (a + b) → ZMod 2) :
    u = v ↔
      (fun i : Fin a ↦ u (Fin.castAdd b i)) = (fun i : Fin a ↦ v (Fin.castAdd b i)) ∧
      (fun j : Fin b ↦ u (Fin.natAdd a j)) = (fun j : Fin b ↦ v (Fin.natAdd a j)) := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · rintro ⟨ha, hb⟩; ext i
    by_cases hi : i.val < a
    · have : i = Fin.castAdd b ⟨i.val, hi⟩ := Fin.ext rfl
      rw [this]; exact congrFun ha ⟨i.val, hi⟩
    · have hlt : i.val - a < b := by omega
      have : i = Fin.natAdd a ⟨i.val - a, hlt⟩ := Fin.ext (by dsimp [Fin.natAdd]; omega)
      rw [this]; exact congrFun hb ⟨i.val - a, hlt⟩

private lemma pauliExp_kron_one {a b : ℕ} (θ : ℝ) {P : PauliOp (Fin (a + b))} {Q : PauliOp (Fin a)}
    (hP : IsHermitianPauli P) (hQ : IsHermitianPauli Q)
    (hPQ : P.toMatrix = qubitKron Q.toMatrix (1 : QubitMatrix b)) :
    pauliExp θ P = qubitKron (pauliExp θ Q) (1 : QubitMatrix b) := by
  rw [pauliExp_eq_cos_add_sin θ hP, pauliExp_eq_cos_add_sin θ hQ, hPQ]
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, qubitKron_apply, splitBits_fst, splitBits_snd,
    Matrix.one_apply, smul_eq_mul]
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ↓reduceIte]
    by_cases ha : (fun i : Fin a ↦ u (Fin.castAdd b i)) = (fun i : Fin a ↦ v (Fin.castAdd b i))
    · have hb : (fun j : Fin b ↦ u (Fin.natAdd a j)) ≠
          (fun j : Fin b ↦ v (Fin.natAdd a j)) := fun hb ↦ huv ((eq_iff_splitBits u v).mpr ⟨ha, hb⟩)
      simp [ha, hb]
    · simp [ha]

private lemma pauliZAt0_eq_kron_one (m : ℕ) :
    (pauliZAt (⟨0, by omega⟩ : Fin (1 + m))).toMatrix =
      qubitKron (pauliZAt (0 : Fin 1)).toMatrix (1 : QubitMatrix m) := by
  have hpos : 0 < 1 + m := by omega
  ext u v
  simp only [qubitKron_apply, splitBits_fst, splitBits_snd, pauliZAt_eq, PauliOp.toMatrix_apply,
    PauliOp.phase_pauliZ, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, ZMod.val_zero, pow_zero,
    add_zero, one_mul, Matrix.one_apply]
  have hprod : (∏ q : Fin (1 + m), (-1 : ℂ) ^ (Pi.single (M := fun _ : Fin (1 + m) ↦ ZMod 2)
      ⟨0, hpos⟩ (1 : ZMod 2) q * v q).val) = (-1 : ℂ) ^ (v ⟨0, hpos⟩).val := by
    rw [Finset.prod_eq_single ⟨0, hpos⟩]
    · simp
    · intro q _ hq
      have hne : q ≠ (⟨0, hpos⟩ : Fin (1 + m)) := hq
      rw [Pi.single_eq_of_ne hne]; simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hprod1 : (∏ q : Fin 1, (-1 : ℂ) ^ (Pi.single (M := fun _ : Fin 1 ↦ ZMod 2) (0 : Fin 1)
      (1 : ZMod 2) q * v (Fin.castAdd m q)).val) = (-1 : ℂ) ^ (v ⟨0, hpos⟩).val := by
    have h0 : Fin.castAdd m (0 : Fin 1) = (⟨0, hpos⟩ : Fin (1 + m)) := Fin.ext rfl
    simp [h0]
  rw [hprod, hprod1]
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ↓reduceIte]
    by_cases h1 : (fun i : Fin 1 ↦ u (Fin.castAdd m i)) = (fun i : Fin 1 ↦ v (Fin.castAdd m i))
    · have h2 : (fun j : Fin m ↦ u (Fin.natAdd 1 j)) ≠
          (fun j : Fin m ↦ v (Fin.natAdd 1 j)) := fun h2 ↦ huv ((eq_iff_splitBits u v).mpr ⟨h1, h2⟩)
      simp [h1, h2]
    · simp [h1]

private lemma pauliXAt0_eq_kron_one (m : ℕ) :
    (pauliXAt (⟨0, by omega⟩ : Fin (1 + m))).toMatrix =
      qubitKron (pauliXAt (0 : Fin 1)).toMatrix (1 : QubitMatrix m) := by
  have hpos : 0 < 1 + m := by omega
  ext u v
  simp only [qubitKron_apply, splitBits_fst, splitBits_snd, pauliXAt_eq, PauliOp.toMatrix_apply,
    PauliOp.phase_pauliX, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX, Pi.zero_apply, ZMod.val_zero,
    pow_zero, zero_mul, Finset.prod_const_one, one_mul, Matrix.one_apply]
  have hcast0 : Fin.castAdd m (0 : Fin 1) = (⟨0, hpos⟩ : Fin (1 + m)) := Fin.ext rfl
  have hiff : u = v + Pi.single (M := fun _ : Fin (1 + m) ↦ ZMod 2) ⟨0, hpos⟩ 1 ↔
      (fun i : Fin 1 ↦ u (Fin.castAdd m i)) =
        (fun i : Fin 1 ↦ v (Fin.castAdd m i)) + Pi.single (M := fun _ : Fin 1 ↦ ZMod 2) 0 1 ∧
      (fun j : Fin m ↦ u (Fin.natAdd 1 j)) = (fun j : Fin m ↦ v (Fin.natAdd 1 j)) := by
    constructor
    · intro h
      constructor <;> funext i
      · fin_cases i
        change u (Fin.castAdd m 0) =
          v (Fin.castAdd m 0) + (Pi.single (M := fun _ : Fin 1 ↦ ZMod 2) 0 1) 0
        rw [hcast0, Pi.single_eq_same]
        simpa only [Pi.add_apply, Pi.single_eq_same] using congrFun h ⟨0, hpos⟩
      · have := congrFun h (Fin.natAdd 1 i)
        have hne : Fin.natAdd 1 i ≠ (⟨0, hpos⟩ : Fin (1 + m)) := by
          intro heq; have := congrArg Fin.val heq; dsimp [Fin.natAdd] at this; omega
        simpa [Fin.natAdd, Pi.single_eq_of_ne hne] using this
    · rintro ⟨h1, h2⟩; ext i
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, hpos⟩ := Fin.ext hi
        rw [hi0, Pi.add_apply, Pi.single_eq_same]
        have := congrFun h1 0
        simpa only [Pi.add_apply, Pi.single_eq_same, hcast0] using this
      · have hlt : i.val - 1 < m := by omega
        have hi1 : i = Fin.natAdd 1 ⟨i.val - 1, hlt⟩ := Fin.ext (by dsimp [Fin.natAdd]; omega)
        have hne : i ≠ (⟨0, hpos⟩ : Fin (1 + m)) := fun h ↦ hi (congrArg Fin.val h)
        rw [Pi.add_apply, Pi.single_eq_of_ne hne, add_zero, hi1]
        exact congrFun h2 ⟨i.val - 1, hlt⟩
  by_cases h : u = v + Pi.single (M := fun _ : Fin (1 + m) ↦ ZMod 2) ⟨0, hpos⟩ 1
  · obtain ⟨h1, h2⟩ := hiff.mp h
    have ht : (u = v + Pi.single (M := fun _ : Fin (1 + m) ↦ ZMod 2) ⟨0, hpos⟩ 1) = True :=
      eq_true h
    have ht1 : ((fun i : Fin 1 ↦ u (Fin.castAdd m i)) =
        (fun i : Fin 1 ↦ v (Fin.castAdd m i)) +
          Pi.single (M := fun _ : Fin 1 ↦ ZMod 2) 0 1) = True := eq_true h1
    have ht2 : ((fun j : Fin m ↦ u (Fin.natAdd 1 j)) =
        (fun j : Fin m ↦ v (Fin.natAdd 1 j))) = True := eq_true h2
    simp only [ht, ht1, ht2, ↓reduceIte, mul_one]
  · simp only [h, ↓reduceIte]
    by_cases h1 : (fun i : Fin 1 ↦ u (Fin.castAdd m i)) =
        (fun i : Fin 1 ↦ v (Fin.castAdd m i)) + Pi.single (M := fun _ : Fin 1 ↦ ZMod 2) 0 1
    · have h2 : (fun j : Fin m ↦ u (Fin.natAdd 1 j)) ≠
          (fun j : Fin m ↦ v (Fin.natAdd 1 j)) := fun h2 ↦ h (hiff.mpr ⟨h1, h2⟩)
      simp [h1, h2]
    · simp [h1]

/-- **Eq. (22) (`main.tex:489-493`)**:
For every $n \ge 1$, every non-scalar Hermitian $n$-qubit Pauli $P$, and every
$\theta \in [0, \pi/4]$,
$$\Omega(e^{i\theta P}) = \cos\theta + (\sqrt{2} - 1)\sin\theta.$$ -/
theorem cliffordExtent_pauliExp_eq {n : ℕ} (θ : ℝ) {P : PauliOp (Fin n)}
    (hP : IsHermitianPauli P) (hns : IsNonScalarPauli P)
    (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 4) :
    cliffordExtent n (pauliExp θ P) = Real.cos θ + (Real.sqrt 2 - 1) * Real.sin θ := by
  have hn : 0 < n := by
    by_contra hc
    have hn0 : n = 0 := by omega
    subst hn0
    rw [isNonScalarPauli_iff] at hns
    rcases hns with hx | hz
    · exact hx (funext fun i ↦ Fin.elim0 i)
    · exact hz (funext fun i ↦ Fin.elim0 i)
  obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
  obtain ⟨C, hCP⟩ := exists_clifford_conj_eq_pauliZ0 hn hP hns
  have hconj := unitary_conj_pauliExp_eq C.1 θ hCP
  have hkron := pauliExp_kron_one θ (isHermitianPauli_pauliZAt (⟨0, hn⟩ : Fin (1 + m)))
    (isHermitianPauli_pauliZAt (0 : Fin 1)) (pauliZAt0_eq_kron_one m)
  rw [← cliffordExtent_conj_clifford C (pauliExp θ P), hconj, hkron,
    cliffordExtent_kron_one_right, cliffordExtent_pauliExp_pauliZ0_one h0 h1]

/-- **Strict Submultiplicativity Witness (`main.tex:436`)**:
Two non-Clifford gates ($A = B = e^{i\frac{\pi}{8} Z_0}$) multiply to a Clifford gate
($e^{i\frac{\pi}{4} Z_0}$), yielding strict inequality $\Omega(AB) < \Omega(A)\Omega(B)$
in Eq. (17) (`main.tex:428`). -/
theorem cliffordExtent_mul_strict_witness :
    let A := pauliExp (Real.pi / 8) (pauliZAt (0 : Fin 1))
    cliffordExtent 1 (A * A) < cliffordExtent 1 A * cliffordExtent 1 A := by
  dsimp only
  have hZ := isHermitianPauli_pauliZAt (0 : Fin 1)
  have hns : IsNonScalarPauli (pauliZAt (0 : Fin 1)) := by
    rw [isNonScalarPauli_iff]; right
    intro h0; have := congrFun h0 0; simp [pauliZAt_eq] at this
  have hmul : pauliExp (Real.pi / 8) (pauliZAt (0 : Fin 1)) *
      pauliExp (Real.pi / 8) (pauliZAt (0 : Fin 1)) =
      pauliExp (Real.pi / 4) (pauliZAt (0 : Fin 1)) := by
    rw [← pauliExp_add]; congr 1; ring
  have hC : pauliExpUnitary (Real.pi / 4) (pauliZAt (0 : Fin 1)) hZ ∈ CliffordGroup 1 :=
    pauliExp_quarterPi_mem_cliffordGroup _ hZ
  have hAB : cliffordExtent 1 (pauliExp (Real.pi / 4) (pauliZAt (0 : Fin 1))) = 1 := by
    simpa only [coe_pauliExpUnitary] using
      cliffordExtent_clifford_eq_one ⟨pauliExpUnitary (Real.pi / 4) _ hZ, hC⟩
  have hA : cliffordExtent 1 (pauliExp (Real.pi / 8) (pauliZAt (0 : Fin 1))) =
      Real.cos (Real.pi / 8) + (Real.sqrt 2 - 1) * Real.sin (Real.pi / 8) :=
    cliffordExtent_pauliExp_eq (Real.pi / 8) hZ hns (by positivity) (by linarith [Real.pi_pos])
  have hgt : 1 < cliffordExtent 1 (pauliExp (Real.pi / 8) (pauliZAt (0 : Fin 1))) := by
    rw [hA]
    exact one_lt_one_gate_extent (by positivity) (by linarith [Real.pi_pos])
  rw [hmul, hAB]
  nlinarith

/-! ### 4. Two-Gate Exact Multiplicativity (`main.tex:512-516`) -/

/-- Exact 2-gate anticommuting extent on 1 qubit:
$\Omega(e^{i\theta_1 Z_0} e^{i\theta_2 X_0}) = \Omega(e^{i\theta_1 Z_0}) \Omega(e^{i\theta_2 X_0})$
for $\theta_1, \theta_2 \in [0, \pi/4]$. -/
private theorem cliffordExtent_two_anticomm_one {θ₁ θ₂ : ℝ}
    (h10 : 0 ≤ θ₁) (h11 : θ₁ ≤ Real.pi / 4) (h20 : 0 ≤ θ₂) (h21 : θ₂ ≤ Real.pi / 4) :
    cliffordExtent 1 (pauliExp θ₁ (pauliZAt (0 : Fin 1)) * pauliExp θ₂ (pauliXAt 0)) =
      (Real.cos θ₁ + (Real.sqrt 2 - 1) * Real.sin θ₁) *
      (Real.cos θ₂ + (Real.sqrt 2 - 1) * Real.sin θ₂) := by
  have hZ := isHermitianPauli_pauliZAt (0 : Fin 1)
  have hX := isHermitianPauli_pauliXAt (0 : Fin 1)
  have hZns : IsNonScalarPauli (pauliZAt (0 : Fin 1)) := by
    rw [isNonScalarPauli_iff]; right; intro h0; have := congrFun h0 0; simp [pauliZAt_eq] at this
  have hXns : IsNonScalarPauli (pauliXAt (0 : Fin 1)) := by
    rw [isNonScalarPauli_iff]; left; intro h0; have := congrFun h0 0; simp [pauliXAt_eq] at this
  refine le_antisymm ?_ ?_
  · calc
      cliffordExtent 1 (pauliExp θ₁ (pauliZAt 0) * pauliExp θ₂ (pauliXAt 0))
          ≤ cliffordExtent 1 (pauliExp θ₁ (pauliZAt 0)) *
              cliffordExtent 1 (pauliExp θ₂ (pauliXAt 0)) := cliffordExtent_mul_le _ _
      _ = _ := by
            rw [cliffordExtent_pauliExp_eq θ₁ hZ hZns h10 h11,
              cliffordExtent_pauliExp_eq θ₂ hX hXns h20 h21]
  · let Wzx := pauliWitness1 (1 / 2) ((Real.sqrt 2 - 1) / 2) (-((3 - 2 * Real.sqrt 2) / 2))
      ((Real.sqrt 2 - 1) / 2)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs2gt1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h32 : 0 ≤ 3 - 2 * Real.sqrt 2 := by nlinarith
    have hWzx : ∀ C : CliffordGroup 1, ‖(Wzxᴴ * (C.1 : QubitMatrix 1)).trace‖ ≤ 1 := by
      refine norm_trace_pauliWitness1_clifford_le_one ?_ ?_ ?_ ?_ ?_
      · rw [abs_of_nonneg (by norm_num)]
      · rw [abs_of_nonneg (by linarith)]
      · rw [abs_neg, abs_of_nonneg (by linarith)]; nlinarith
      · rw [abs_of_nonneg (by linarith)]
      · rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith), abs_neg,
          abs_of_nonneg (by linarith)]; ring_nf; exact le_rfl
    have hZX : (pauliZAt (0 : Fin 1)).toMatrix * (pauliXAt (0 : Fin 1)).toMatrix =
        Complex.I • (pauliYAt (0 : Fin 1)).toMatrix := by
      ext u v
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliZ0_apply_1,
        pauliX0_apply_1, pauliY0_apply_1, univ_fin1_zmod2, Finset.sum_pair ne_z0_z1]
      rcases mem_fin1_zmod2 u with rfl | rfl <;> rcases mem_fin1_zmod2 v with rfl | rfl <;>
        norm_num [ne_z0_z1, ne_z0_z1.symm, ZMod.val_zero, ZMod.val_one,
          (by decide : (1 : ZMod 2) ≠ 0), (by decide : (0 : ZMod 2) ≠ 1), Complex.I_sq]
    have hprod : pauliExp θ₁ (pauliZAt (0 : Fin 1)) * pauliExp θ₂ (pauliXAt 0) =
        ((Real.cos θ₁ * Real.cos θ₂ : ℝ) : ℂ) • (1 : QubitMatrix 1) +
        (Complex.I * (Real.cos θ₁ * Real.sin θ₂ : ℝ)) • (pauliXAt 0).toMatrix +
        (-(Complex.I * (Real.sin θ₁ * Real.sin θ₂ : ℝ))) • (pauliYAt 0).toMatrix +
        (Complex.I * (Real.sin θ₁ * Real.cos θ₂ : ℝ)) • (pauliZAt 0).toMatrix := by
      rw [pauliExp_eq_cos_add_sin θ₁ hZ, pauliExp_eq_cos_add_sin θ₂ hX]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul, hZX]
      ext u v
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      linear_combination
        (Complex.ofReal (Real.sin θ₁) * Complex.ofReal (Real.sin θ₂) *
          (pauliYAt 0).toMatrix u v * Complex.I) * Complex.I_sq
    have htr : (Wzxᴴ * (pauliExp θ₁ (pauliZAt (0 : Fin 1)) * pauliExp θ₂ (pauliXAt 0))).trace =
        (((Real.cos θ₁ + (Real.sqrt 2 - 1) * Real.sin θ₁) *
          (Real.cos θ₂ + (Real.sqrt 2 - 1) * Real.sin θ₂) : ℝ) : ℂ) := by
      rw [hprod, trace_pauliWitness1_conjTranspose_mul_pauliSum]
      have hsqc : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      push_cast
      ring_nf
      rw [Complex.I_sq, hsqc]; ring
    have hnn1 : 0 ≤ Real.cos θ₁ + (Real.sqrt 2 - 1) * Real.sin θ₁ := by
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi h10 (by linarith [Real.pi_pos])
      have hc := sin_le_cos_of_mem_Icc h10 h11
      nlinarith
    have hnn2 : 0 ≤ Real.cos θ₂ + (Real.sqrt 2 - 1) * Real.sin θ₂ := by
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi h20 (by linarith [Real.pi_pos])
      have hc := sin_le_cos_of_mem_Icc h20 h21
      nlinarith
    have hlb := cliffordExtent_dual_lower_bound
      (pauliExp θ₁ (pauliZAt (0 : Fin 1)) * pauliExp θ₂ (pauliXAt 0)) Wzx hWzx
    rw [htr, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hnn1 hnn2)] at hlb
    exact hlb

/-- Diagonal 2-qubit Clifford trace bound for $W_2 = W_1 \otimes W_1$: for any
$\alpha, \beta \in \{1, i, -1, -i\}$ and $\epsilon \in \{1, -1\}$,
$\left|w_0^2 + w_0 w_1 \beta + w_1 w_0 \alpha + w_1^2 \epsilon\alpha\beta\right| \le 1$
where $w_0 = \frac{1}{2} - i\frac{\sqrt{2}-1}{2}$ and $w_1 =
  \frac{1}{2} + i\frac{\sqrt{2}-1}{2}$. -/
private lemma diag_clifford2_trace_norm_le (a b : Fin 4) (eps : Bool) :
    let c : ℝ := (Real.sqrt 2 - 1) / 2
    let w0 : ℂ := (1 / 2 : ℂ) - Complex.I * (c : ℂ)
    let w1 : ℂ := (1 / 2 : ℂ) + Complex.I * (c : ℂ)
    let α : ℂ := Complex.I ^ a.val
    let β : ℂ := Complex.I ^ b.val
    let e : ℂ := if eps then 1 else -1
    ‖w0 * w0 + w0 * w1 * β + w1 * w0 * α + w1 * w1 * (e * α * β)‖ ≤ 1 := by
  dsimp only
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hle_sq : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 ≤ 1 → ‖z‖ ≤ 1 := fun z hz ↦ by
    have hnorm : ‖z‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq]; simpa [Complex.normSq_apply, sq] using hz
    nlinarith [norm_nonneg z]
  apply hle_sq
  have hsq2c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, hsq2]; norm_num
  have h00 : ((1 / 2 : ℂ) - Complex.I * (((Real.sqrt 2 - 1) / 2 : ℝ) : ℂ)) *
      ((1 / 2 : ℂ) - Complex.I * (((Real.sqrt 2 - 1) / 2 : ℝ) : ℂ)) =
      (((Real.sqrt 2 - 1) / 2 : ℝ) : ℂ) - Complex.I * (((Real.sqrt 2 - 1) / 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination
      ((Real.sqrt 2 - 1 : ℂ) ^ 2 / 4) * Complex.I_sq - (1 / 4 : ℂ) * hsq2c
  have h01 : ((1 / 2 : ℂ) - Complex.I * (((Real.sqrt 2 - 1) / 2 : ℝ) : ℂ)) *
      ((1 / 2 : ℂ) + Complex.I * (((Real.sqrt 2 - 1) / 2 : ℝ) : ℂ)) =
      (((2 - Real.sqrt 2) / 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination
      -((Real.sqrt 2 - 1 : ℂ) ^ 2 / 4) * Complex.I_sq + (1 / 4 : ℂ) * hsq2c
  have h10 : ((1 / 2 : ℂ) + Complex.I * (((Real.sqrt 2 - 1) / 2 : ℝ) : ℂ)) *
      ((1 / 2 : ℂ) - Complex.I * (((Real.sqrt 2 - 1) / 2 : ℝ) : ℂ)) =
      (((2 - Real.sqrt 2) / 2 : ℝ) : ℂ) := by rw [mul_comm, h01]
  have h11 : ((1 / 2 : ℂ) + Complex.I * (((Real.sqrt 2 - 1) / 2 : ℝ) : ℂ)) *
      ((1 / 2 : ℂ) + Complex.I * (((Real.sqrt 2 - 1) / 2 : ℝ) : ℂ)) =
      (((Real.sqrt 2 - 1) / 2 : ℝ) : ℂ) + Complex.I * (((Real.sqrt 2 - 1) / 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination
      ((Real.sqrt 2 - 1 : ℂ) ^ 2 / 4) * Complex.I_sq - (1 / 4 : ℂ) * hsq2c
  rw [h00, h01, h10, h11]
  have hIa : Complex.I ^ a.val = match a with
      | ⟨0, _⟩ => 1 | ⟨1, _⟩ => Complex.I | ⟨2, _⟩ => -1 | ⟨3, _⟩ => -Complex.I := by
    fin_cases a <;> simp [pow_three, Complex.I_sq]
  have hIb : Complex.I ^ b.val = match b with
      | ⟨0, _⟩ => 1 | ⟨1, _⟩ => Complex.I | ⟨2, _⟩ => -1 | ⟨3, _⟩ => -Complex.I := by
    fin_cases b <;> simp [pow_three, Complex.I_sq]
  rw [hIa, hIb]
  fin_cases a <;> fin_cases b <;> cases eps <;>
    simp only [↓reduceIte, Bool.false_eq_true, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im] <;>
    nlinarith [hsq2, hs2pos]

/-- Dual feasibility of $W_2 = W_1 \otimes W_1$ on the entire 2-qubit Clifford group
$\mathcal{C}_2$: $|\mathrm{Tr}(W_2^\dagger C)| \le 1$ for all $C \in \mathcal{C}_2$. -/
private theorem norm_trace_W2_clifford_le_one (C : CliffordGroup 2) :
    let W1 := pauliWitness1 (1 / 2) 0 0 ((Real.sqrt 2 - 1) / 2)
    ‖((qubitKron W1 W1)ᴴ * (C.1 : QubitMatrix 2)).trace‖ ≤ 1 := by
  intro W1
  let c : ℝ := (Real.sqrt 2 - 1) / 2
  let w0 : ℂ := (1 / 2 : ℂ) - Complex.I * (c : ℂ)
  let w1 : ℂ := (1 / 2 : ℂ) + Complex.I * (c : ℂ)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hw0_norm : ‖w0‖ ^ 2 = (2 - Real.sqrt 2) / 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [w0, c, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
    nlinarith
  have hw1_norm : ‖w1‖ ^ 2 = (2 - Real.sqrt 2) / 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [w1, c, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
    nlinarith
  have hW1_diag : ∀ u v : Fin 1 → ZMod 2,
      W1ᴴ u v = if u = v then (if u 0 = 0 then w0 else w1) else 0 := by
    intro u v
    simp only [W1, pauliWitness1, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, pauliX0_apply_1, pauliY0_apply_1, pauliZ0_apply_1, smul_eq_mul,
      Complex.ofReal_zero, mul_zero, zero_mul, add_zero, map_add, map_mul,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    by_cases huv : u = v
    · subst huv
      have hu : u 0 = 0 ∨ u 0 = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (u 0)
      rcases hu with h0 | h1
      · simp only [↓reduceIte, h0, ZMod.val_zero, pow_zero, map_one, w0, c]
        push_cast; ring
      · simp only [↓reduceIte, h1, (by decide : (1 : ZMod 2) ≠ 0),
          ZMod.val_one, pow_one, map_one, map_neg, w1, c]
        push_cast; ring
    · simp [huv, Ne.symm huv]
  let dW2 : (Fin 2 → ZMod 2) → ℂ := fun u ↦
    (if u 0 = 0 then w0 else w1) * (if u 1 = 0 then w0 else w1)
  have hdW2_norm : ∀ u : Fin 2 → ZMod 2, ‖dW2 u‖ = (2 - Real.sqrt 2) / 2 := by
    intro u
    have hnn : 0 ≤ (2 - Real.sqrt 2) / 2 := by nlinarith
    have hsq : ‖dW2 u‖ ^ 2 = ((2 - Real.sqrt 2) / 2) ^ 2 := by
      simp only [dW2, norm_mul, mul_pow]
      by_cases h0 : u 0 = 0 <;> by_cases h1 : u 1 = 0 <;>
        simp only [h0, h1, ↓reduceIte, hw0_norm, hw1_norm] <;> ring
    nlinarith [norm_nonneg (dW2 u)]
  have htrace_eq : ((qubitKron W1 W1)ᴴ * (C.1 : QubitMatrix 2)).trace =
      ∑ u : Fin 2 → ZMod 2, dW2 u * (C.1 : QubitMatrix 2) u u := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      qubitKron_apply, splitBits_fst, splitBits_snd, star_mul']
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single u]
    · have h1 := hW1_diag (fun i : Fin 1 ↦ u (Fin.castAdd 1 i))
        (fun i : Fin 1 ↦ u (Fin.castAdd 1 i))
      have h2 := hW1_diag (fun j : Fin 1 ↦ u (Fin.natAdd 1 j))
        (fun j : Fin 1 ↦ u (Fin.natAdd 1 j))
      simp only [Matrix.conjTranspose_apply, ↓reduceIte] at h1 h2
      rw [h1, h2]; rfl
    · intro v _ hvu
      by_cases h1 : (fun i : Fin 1 ↦ u (Fin.castAdd 1 i)) = (fun i : Fin 1 ↦ v (Fin.castAdd 1 i))
      · have h2 : (fun j : Fin 1 ↦ u (Fin.natAdd 1 j)) ≠
            (fun j : Fin 1 ↦ v (Fin.natAdd 1 j)) := by
          intro h2; apply hvu; ext k; fin_cases k
          · exact (congrFun h1 0).symm
          · exact (congrFun h2 0).symm
        have hw := hW1_diag (fun j : Fin 1 ↦ u (Fin.natAdd 1 j))
          (fun j : Fin 1 ↦ v (Fin.natAdd 1 j))
        simp only [Matrix.conjTranspose_apply, h2, ↓reduceIte] at hw
        rw [hw, mul_zero, zero_mul]
      · have hw := hW1_diag (fun i : Fin 1 ↦ u (Fin.castAdd 1 i))
          (fun i : Fin 1 ↦ v (Fin.castAdd 1 i))
        simp only [Matrix.conjTranspose_apply, h1, ↓reduceIte] at hw
        rw [hw, zero_mul, zero_mul]
    · intro h; exact (h (Finset.mem_univ u)).elim
  rw [htrace_eq]
  -- Conjugate $Z_0$ and $Z_1$ by $C$:
  obtain ⟨S0, hS0h, hS0eq⟩ := clifford_conj_hermitian C (isHermitianPauli_pauliZAt (0 : Fin 2))
  obtain ⟨S1, hS1h, hS1eq⟩ := clifford_conj_hermitian C (isHermitianPauli_pauliZAt (1 : Fin 2))
  have hcol_norm : ∀ u : Fin 2 → ZMod 2, ∑ v : Fin 2 →
    ZMod 2, ‖(C.1 : QubitMatrix 2) v u‖ ^ 2 = 1 := by
    intro u
    have h := congrFun (congrFun (unitary_conjTranspose_mul C.1) u) u
    have hre := congrArg Complex.re h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hentry_le : ∀ u v : Fin 2 → ZMod 2, ‖(C.1 : QubitMatrix 2) v u‖ ≤ 1 := fun u v ↦ by
    have hle : ‖(C.1 : QubitMatrix 2) v u‖ ^ 2 ≤ 1 := by
      rw [← hcol_norm u]
      exact Finset.single_le_sum (f := fun x ↦ ‖(C.1 : QubitMatrix 2) x u‖ ^ 2)
        (fun x _ ↦ sq_nonneg _) (Finset.mem_univ v)
    nlinarith [norm_nonneg ((C.1 : QubitMatrix 2) v u)]
  -- Helper: if $C Z_k = S_k C$, then $|C_{u + S_{k,x}, u}| = |C_{u, u}|$.
  have hshift_norm : ∀ (k : Fin 2) (S : PauliOp (Fin 2)),
      (C.1 : QubitMatrix 2) * (pauliZAt k).toMatrix * (C.1 : QubitMatrix 2)ᴴ = S.toMatrix →
      ∀ u : Fin 2 → ZMod 2,
        ‖(C.1 : QubitMatrix 2) (u + S.xVec) u‖ = ‖(C.1 : QubitMatrix 2) u u‖ := by
    intro k S hSeq u
    have hcomm : S.toMatrix * (C.1 : QubitMatrix 2) =
        (C.1 : QubitMatrix 2) * (pauliZAt k).toMatrix := by
      rw [← hSeq]; simp only [Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.mul_one]
    have h := congrFun (congrFun hcomm u) u
    simp only [Matrix.mul_apply] at h
    have hL : (∑ x : Fin 2 → ZMod 2, S.toMatrix u x * (C.1 : QubitMatrix 2) x u) =
        (Complex.I ^ S.phase.val * ∏ q : Fin 2, (-1 : ℂ) ^ (S.zVec q * (u + S.xVec) q).val) *
          (C.1 : QubitMatrix 2) (u + S.xVec) u := by
      rw [Finset.sum_eq_single (u + S.xVec)]
      · have hux : u = u + S.xVec + S.xVec := funext fun q ↦ by
          simp only [Pi.add_apply]; rw [add_assoc]
          have : S.xVec q + S.xVec q = 0 := (by decide : ∀ t : ZMod 2, t + t = 0) (S.xVec q)
          rw [this, add_zero]
        simp [PauliOp.toMatrix_apply, ← hux]
      · intro x _ hxne
        have hne : u ≠ x + S.xVec := fun heq ↦ hxne (funext fun q ↦ by
          have hq := congrFun heq q; simp only [Pi.add_apply] at hq ⊢
          have : S.xVec q + S.xVec q = 0 := (by decide : ∀ t : ZMod 2, t + t = 0) (S.xVec q)
          calc x q = (x q + S.xVec q) + S.xVec q := by rw [add_assoc, this, add_zero]
            _ = u q + S.xVec q := by rw [← hq])
        simp [PauliOp.toMatrix_apply, hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hR : (∑ x : Fin 2 → ZMod 2, (C.1 : QubitMatrix 2) u x * (pauliZAt k).toMatrix x u) =
        (C.1 : QubitMatrix 2) u u * (-1 : ℂ) ^ (u k).val := by
      rw [Finset.sum_eq_single u]
      · simp only [pauliZAt_eq, PauliOp.toMatrix_apply, PauliOp.phase_pauliZ,
          PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, ZMod.val_zero, pow_zero, add_zero, ↓reduceIte,
          one_mul]
        congr 1
        rw [Finset.prod_eq_single k]
        · simp
        · intro q _ hqk; simp [Pi.single_eq_of_ne hqk]
        · intro hm; exact (hm (Finset.mem_univ k)).elim
      · intro x _ hxu
        simp [pauliZAt_eq, PauliOp.toMatrix_apply, hxu]
      · intro hm; exact (hm (Finset.mem_univ u)).elim
    rw [hL, hR] at h
    have hnorm := congrArg (‖·‖) h
    have hunit1 : ‖(Complex.I : ℂ) ^ S.phase.val *
        ∏ q : Fin 2, (-1 : ℂ) ^ (S.zVec q * (u + S.xVec) q).val‖ = 1 := by simp
    have hunit2 : ‖(-1 : ℂ) ^ (u k).val‖ = 1 := by simp
    rw [norm_mul, hunit1, one_mul, norm_mul, hunit2, mul_one] at hnorm
    exact hnorm
  -- Case 1: If either $S_0$ or $S_1$ has nonzero $x$-vector, then $|C_{u,u}| \le 1/\sqrt{2}$ for
  -- all $u$, giving $|\mathrm{Tr}(W_2^\dagger C)| \le 2\sqrt{2} - 2 < 1$.
  by_cases hnonDiag : S0.xVec ≠ 0 ∨ S1.xVec ≠ 0
  · have hdiag_le : ∀ u : Fin 2 → ZMod 2, ‖(C.1 : QubitMatrix 2) u u‖ ≤ (Real.sqrt 2)⁻¹ := by
      intro u
      have hex : ∃ x : Fin 2 → ZMod 2, x ≠ 0 ∧
          ‖(C.1 : QubitMatrix 2) (u + x) u‖ = ‖(C.1 : QubitMatrix 2) u u‖ := by
        rcases hnonDiag with h0 | h1
        · exact ⟨S0.xVec, h0, hshift_norm 0 S0 hS0eq u⟩
        · exact ⟨S1.xVec, h1, hshift_norm 1 S1 hS1eq u⟩
      obtain ⟨x, hx0, hxeq⟩ := hex
      have hne : u + x ≠ u := fun h ↦ hx0 (funext fun q ↦ by
        have hq := congrFun h q; simp only [Pi.add_apply] at hq
        have h2 : u q + u q = 0 := (by decide : ∀ t : ZMod 2, t + t = 0) (u q)
        calc x q = (u q + u q) + x q := by rw [h2, zero_add]
          _ = u q + (u q + x q) := by rw [add_assoc]
          _ = u q + u q := by rw [hq]
          _ = 0 := h2)
      have hpair : ‖(C.1 : QubitMatrix 2) u u‖ ^ 2 + ‖(C.1 : QubitMatrix 2) (u + x) u‖ ^ 2 ≤ 1 := by
        rw [← hcol_norm u]
        have hsub : ({u, u + x} : Finset (Fin 2 → ZMod 2)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun v ↦ ‖(C.1 : QubitMatrix 2) v u‖ ^ 2) hsub (fun _ _ _ ↦ sq_nonneg _)
        simpa [Finset.sum_pair hne.symm] using hsum_le
      rw [hxeq] at hpair
      have hinv_sq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, hsq2]; norm_num
      nlinarith [norm_nonneg ((C.1 : QubitMatrix 2) u u), inv_pos.mpr hs2pos]
    calc
      ‖∑ u : Fin 2 → ZMod 2, dW2 u * (C.1 : QubitMatrix 2) u u‖
          ≤ ∑ u : Fin 2 → ZMod 2, ‖dW2 u * (C.1 : QubitMatrix 2) u u‖ := norm_sum_le _ _
      _ ≤ ∑ _u : Fin 2 → ZMod 2, ((2 - Real.sqrt 2) / 2) * (Real.sqrt 2)⁻¹ := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            rw [norm_mul, hdW2_norm]
            exact mul_le_mul_of_nonneg_left (hdiag_le u) (by nlinarith)
      _ = 4 * (((2 - Real.sqrt 2) / 2) * (Real.sqrt 2)⁻¹) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
              Fintype.card_fin]; norm_num
      _ ≤ 1 := by
            have hinv : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ hs2pos.ne'
            have : 4 * (((2 - Real.sqrt 2) / 2) * (Real.sqrt 2)⁻¹) = 2 * Real.sqrt 2 - 2 := by
              have h2eq : (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
                calc (2 : ℝ) * (Real.sqrt 2)⁻¹ = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by
                      rw [Real.mul_self_sqrt (by norm_num)]
                  _ = Real.sqrt 2 * (Real.sqrt 2 * (Real.sqrt 2)⁻¹) := by ring
                  _ = Real.sqrt 2 := by rw [hinv, mul_one]
              linear_combination 2 * h2eq - 2 * hinv
            rw [this]; nlinarith
  · -- Case 2: $S_0$ and $S_1$ are both diagonal ($S_{0,x} = S_{1,x} = 0$).
    push Not at hnonDiag
    rcases hnonDiag with ⟨hS0x, hS1x⟩
    -- Subcase 2a: If at most 2 diagonal entries of $C$ are nonzero, bound by $2 - \sqrt{2} < 1$.
    by_cases hfew : (Finset.univ.filter fun u : Fin 2 → ZMod 2 ↦
        (C.1 : QubitMatrix 2) u u ≠ 0).card ≤ 2
    · have hnn2s : 0 ≤ (2 - Real.sqrt 2) / 2 := by nlinarith
      calc
        ‖∑ u : Fin 2 → ZMod 2, dW2 u * (C.1 : QubitMatrix 2) u u‖
            = ‖∑ u ∈ Finset.univ.filter (fun u : Fin 2 → ZMod 2 ↦ (C.1 : QubitMatrix 2) u u ≠ 0),
                dW2 u * (C.1 : QubitMatrix 2) u u‖ := by
              congr 1
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              by_cases hu : (C.1 : QubitMatrix 2) u u = 0 <;> simp [hu]
        _ ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin 2 → ZMod 2 ↦ (C.1 : QubitMatrix 2) u u ≠ 0),
              ‖dW2 u * (C.1 : QubitMatrix 2) u u‖ := norm_sum_le _ _
        _ ≤ ∑ _u ∈ Finset.univ.filter (fun u : Fin 2 → ZMod 2 ↦ (C.1 : QubitMatrix 2) u u ≠ 0),
              (2 - Real.sqrt 2) / 2 := by
              refine Finset.sum_le_sum fun u _ ↦ ?_
              rw [norm_mul, hdW2_norm]
              simpa using mul_le_mul_of_nonneg_left (hentry_le u u) hnn2s
        _ = ((Finset.univ.filter fun u : Fin 2 → ZMod 2 ↦
              (C.1 : QubitMatrix 2) u u ≠ 0).card : ℝ) * ((2 - Real.sqrt 2) / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * ((2 - Real.sqrt 2) / 2) := by
              have hcard : ((Finset.univ.filter fun u : Fin 2 → ZMod 2 ↦
                  (C.1 : QubitMatrix 2) u u ≠ 0).card : ℝ) ≤ 2 := by exact_mod_cast hfew
              nlinarith
        _ ≤ 1 := by nlinarith
    · -- Subcase 2b: $\ge 3$ diagonal entries of $C$ are nonzero. Since $S_0, S_1$ are diagonal,
      -- $C_{u,v} \neq 0$ forces the linear constraint $v_k = S_k.zVec \cdot u + b_k$, so $\ge 3$
      -- fixed points on $\mathbb{F}_2^2$ forces $S_0 = Z_0, S_1 = Z_1$ and $C$ diagonal!
      have hcard_ge3 : 3 ≤ (Finset.univ.filter fun u : Fin 2 → ZMod 2 ↦
          (C.1 : QubitMatrix 2) u u ≠ 0).card := by omega
      have hdiag_S : ∀ (k : Fin 2) (S : PauliOp (Fin 2)),
          IsHermitianPauli S → S.xVec = 0 →
          (C.1 : QubitMatrix 2) * (pauliZAt k).toMatrix * (C.1 : QubitMatrix 2)ᴴ = S.toMatrix →
          ∃ b : ZMod 2, ∀ u v : Fin 2 → ZMod 2, (C.1 : QubitMatrix 2) u v ≠ 0 →
            v k = ∑ q : Fin 2, S.zVec q * u q + b := by
        intro k S hSh hSx hSeq
        have hph_cases : S.phase = 0 ∨ S.phase = 2 := by
          have hsq' := congrArg PauliOp.phase ((isHermitianPauli_iff S).mp hSh)
          simp only [PauliOp.phase_mul, hSx, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
            ZMod.val_zero, Nat.cast_zero, add_zero, PauliOp.phase_one] at hsq'
          exact (by decide : ∀ p : ZMod 4, p + p = 0 → p = 0 ∨ p = 2) S.phase hsq'
        let b : ZMod 2 := if S.phase = 0 then 0 else 1
        refine ⟨b, fun u v hCuv ↦ ?_⟩
        have hcomm : S.toMatrix * (C.1 : QubitMatrix 2) =
            (C.1 : QubitMatrix 2) * (pauliZAt k).toMatrix := by
          rw [← hSeq]; simp only [Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.mul_one]
        have h := congrFun (congrFun hcomm u) v
        simp only [Matrix.mul_apply] at h
        have hL : (∑ x : Fin 2 → ZMod 2, S.toMatrix u x * (C.1 : QubitMatrix 2) x v) =
            (Complex.I ^ S.phase.val * ∏ q : Fin 2, (-1 : ℂ) ^ (S.zVec q * u q).val) *
              (C.1 : QubitMatrix 2) u v := by
          rw [Finset.sum_eq_single u]
          · simp [PauliOp.toMatrix_apply, hSx]
          · intro x _ hxu; simp [PauliOp.toMatrix_apply, hSx, Ne.symm hxu]
          · intro hm; exact (hm (Finset.mem_univ u)).elim
        have hR : (∑ x : Fin 2 → ZMod 2, (C.1 : QubitMatrix 2) u x * (pauliZAt k).toMatrix x v) =
            (C.1 : QubitMatrix 2) u v * (-1 : ℂ) ^ (v k).val := by
          rw [Finset.sum_eq_single v]
          · simp only [pauliZAt_eq, PauliOp.toMatrix_apply, PauliOp.phase_pauliZ,
              PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, ZMod.val_zero, pow_zero, add_zero,
              ↓reduceIte, one_mul]
            congr 1; rw [Finset.prod_eq_single k]
            · simp
            · intro q _ hqk; simp [Pi.single_eq_of_ne hqk]
            · intro hm; exact (hm (Finset.mem_univ k)).elim
          · intro x _ hxv; simp [pauliZAt_eq, PauliOp.toMatrix_apply, hxv]
          · intro hm; exact (hm (Finset.mem_univ v)).elim
        rw [hL, hR, mul_comm ((C.1 : QubitMatrix 2) u v)] at h
        have hphase_eq := mul_right_cancel₀ hCuv h
        have hIp : (Complex.I : ℂ) ^ S.phase.val = (-1 : ℂ) ^ b.val := by
          rcases hph_cases with hp | hp
          · simp [hp, b]
          · simp [hp, b, (by decide : (2 : ZMod 4) ≠ 0), (by decide : (2 : ZMod 4).val = 2),
              ZMod.val_one, Complex.I_sq]
        have hz2_mul : ∀ x y : ZMod 2,
            (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ y.val = (-1 : ℂ) ^ (x + y).val := fun x y ↦ by
          have hx : x = 0 ∨ x = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) x
          have hy : y = 0 ∨ y = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) y
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            norm_num [ZMod.val_one, (by decide : (1 : ZMod 2) + 1 = 0),
              (by decide : (2 : ZMod 2).val = 0)]
        have hprod_eq : (∏ q : Fin 2, (-1 : ℂ) ^ (S.zVec q * u q).val) =
            (-1 : ℂ) ^ (∑ q : Fin 2, S.zVec q * u q).val := by
          rw [Fin.prod_univ_two, Fin.sum_univ_two, hz2_mul]
        rw [hIp, hprod_eq] at hphase_eq
        have hcomb : (-1 : ℂ) ^ b.val * (-1 : ℂ) ^ (∑ q : Fin 2, S.zVec q * u q).val =
            (-1 : ℂ) ^ (∑ q : Fin 2, S.zVec q * u q + b).val := by
          rw [hz2_mul, add_comm]
        rw [hcomb] at hphase_eq
        have hbit : ∀ x y : ZMod 2, (-1 : ℂ) ^ x.val = (-1 : ℂ) ^ y.val → y = x := by
          intro x y hxy
          have hx : x = 0 ∨ x = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) x
          have hy : y = 0 ∨ y = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) y
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            first | rfl | norm_num [ZMod.val_one] at hxy
        exact hbit _ _ hphase_eq
      obtain ⟨b0, hb0⟩ := hdiag_S 0 S0 hS0h hS0x hS0eq
      obtain ⟨b1, hb1⟩ := hdiag_S 1 S1 hS1h hS1x hS1eq
      -- Since `≥ 3` of the 4 vectors in `Fin 2 → ZMod 2` satisfy `u k = S_k.zVec · u + b_k`,
      -- an affine equation on $\mathbb{F}_2^2$ with $\ge 3$ solutions holds identically!
      have haff_id : ∀ (z : Fin 2 → ZMod 2) (b : ZMod 2) (k : Fin 2),
          3 ≤ (Finset.univ.filter fun u : Fin 2 → ZMod 2 ↦
              u k = z 0 * u 0 + z 1 * u 1 + b).card →
          ∀ u : Fin 2 → ZMod 2, u k = z 0 * u 0 + z 1 * u 1 + b := by
        intro z b k h3
        have hall : ∀ (z0 z1 b0 : ZMod 2) (k0 : Fin 2),
            (3 ≤ (Finset.univ.filter fun p : ZMod 2 × ZMod 2 ↦
              (if k0 = 0 then p.1 else p.2) = z0 * p.1 + z1 * p.2 + b0).card) →
            ∀ p : ZMod 2 × ZMod 2,
              (if k0 = 0 then p.1 else p.2) = z0 * p.1 + z1 * p.2 + b0 := by decide
        let e : (Fin 2 → ZMod 2) ≃ ZMod 2 × ZMod 2 :=
          { toFun := fun u ↦ (u 0, u 1)
            invFun := fun p i ↦ if i = 0 then p.1 else p.2
            left_inv := fun u ↦ by ext i; fin_cases i <;> rfl
            right_inv := fun p ↦ by cases p; rfl }
        have hcard_eq : (Finset.univ.filter fun u : Fin 2 → ZMod 2 ↦
              u k = z 0 * u 0 + z 1 * u 1 + b).card =
            (Finset.univ.filter fun p : ZMod 2 × ZMod 2 ↦
              (if k = 0 then p.1 else p.2) = z 0 * p.1 + z 1 * p.2 + b).card := by
          refine Finset.card_bij (fun u _ ↦ e u) ?_ ?_ ?_
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            fin_cases k <;> simpa [e] using hu
          · intro u₁ _ u₂ _ h; exact e.injective h
          · intro p hp
            refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            fin_cases k <;> simpa [e] using hp
        rw [hcard_eq] at h3
        intro u
        have hp := hall (z 0) (z 1) b k h3 (u 0, u 1)
        fin_cases k <;> simpa using hp
      have h0_id : ∀ u : Fin 2 → ZMod 2, u 0 = S0.zVec 0 * u 0 + S0.zVec 1 * u 1 + b0 := by
        apply haff_id S0.zVec b0 0
        refine hcard_ge3.trans (Finset.card_le_card fun u hu ↦ ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        simpa [Fin.sum_univ_two] using hb0 u u hu
      have h1_id : ∀ u : Fin 2 → ZMod 2, u 1 = S1.zVec 0 * u 0 + S1.zVec 1 * u 1 + b1 := by
        apply haff_id S1.zVec b1 1
        refine hcard_ge3.trans (Finset.card_le_card fun u hu ↦ ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        simpa [Fin.sum_univ_two] using hb1 u u hu
      -- Therefore `C` is strictly diagonal (`C u v = 0` for `u ≠ v`)!
      have hC_diag : ∀ u v : Fin 2 → ZMod 2, u ≠ v → (C.1 : QubitMatrix 2) u v = 0 := by
        intro u v huv
        by_contra hne0
        apply huv; ext k; fin_cases k
        · exact (h0_id u).trans (by simpa [Fin.sum_univ_two] using (hb0 u v hne0).symm)
        · exact (h1_id u).trans (by simpa [Fin.sum_univ_two] using (hb1 u v hne0).symm)
      -- Every diagonal entry of unitary diagonal `C` has unit norm!
      have hC_unit : ∀ u : Fin 2 → ZMod 2, ‖(C.1 : QubitMatrix 2) u u‖ = 1 := by
        intro u
        have h := hcol_norm u
        rw [Finset.sum_eq_single u] at h
        · nlinarith [norm_nonneg ((C.1 : QubitMatrix 2) u u)]
        · intro v _ hvu; simp [hC_diag v u hvu]
        · intro hm; exact (hm (Finset.mem_univ u)).elim
      let u00 : Fin 2 → ZMod 2 := fun _ ↦ 0
      let u01 : Fin 2 → ZMod 2 := fun i ↦ if i = 0 then 0 else 1
      let u10 : Fin 2 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
      let u11 : Fin 2 → ZMod 2 := fun _ ↦ 1
      -- Conjugate $X_0$ and $X_1$ by diagonal $C$ to pin ratios $d_{10}/d_{00}, d_{01}/d_{00},
      -- d_{11}/d_{01}$!
      obtain ⟨Q0, _, hQ0eq⟩ := clifford_conj_hermitian C (isHermitianPauli_pauliXAt (0 : Fin 2))
      obtain ⟨Q1, _, hQ1eq⟩ := clifford_conj_hermitian C (isHermitianPauli_pauliXAt (1 : Fin 2))
      have hdiag_conj_X : ∀ (k : Fin 2) (Q : PauliOp (Fin 2)),
          (C.1 : QubitMatrix 2) * (pauliXAt k).toMatrix * (C.1 : QubitMatrix 2)ᴴ = Q.toMatrix →
          ∀ u : Fin 2 → ZMod 2,
            (C.1 : QubitMatrix 2) (u + Pi.single k 1) (u + Pi.single k 1) *
              star ((C.1 : QubitMatrix 2) u u) =
            Q.toMatrix (u + Pi.single k 1) u := by
        intro k Q hQeq u
        have h := congrFun (congrFun hQeq (u + Pi.single k 1)) u
        rw [← h]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single (u + Pi.single k 1)]
          · simp [pauliXAt_eq, PauliOp.toMatrix_apply]
          · intro x _ hne; simp [hC_diag _ x (Ne.symm hne)]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro y _ hne; simp [hC_diag u y (Ne.symm hne)]
        · intro hm; exact (hm (Finset.mem_univ u)).elim
      have hQ0_10 := hdiag_conj_X 0 Q0 hQ0eq u00
      have hQ0_11 := hdiag_conj_X 0 Q0 hQ0eq u01
      have hQ1_01 := hdiag_conj_X 1 Q1 hQ1eq u00
      have hu00_0 : u00 + Pi.single 0 1 = u10 := by ext i; fin_cases i <;> simp [u00, u10]
      have hu01_0 : u01 + Pi.single 0 1 = u11 := by ext i; fin_cases i <;> simp [u01, u11]
      have hu00_1 : u00 + Pi.single 1 1 = u01 := by ext i; fin_cases i <;> simp [u00, u01]
      rw [hu00_0] at hQ0_10; rw [hu01_0] at hQ0_11; rw [hu00_1] at hQ1_01
      have hu00_zero : u00 = 0 := rfl
      have hQ0x : Q0.xVec = u10 := by
        by_contra hne
        have h0 : Q0.toMatrix u10 u00 = 0 := by
          have hcond : u10 ≠ u00 + Q0.xVec := fun h ↦ hne (by simpa [hu00_zero] using h.symm)
          simp [PauliOp.toMatrix_apply, hcond]
        rw [h0] at hQ0_10
        have h1 : ‖(C.1 : QubitMatrix 2) u10 u10 * star ((C.1 : QubitMatrix 2) u00 u00)‖ = 1 := by
          rw [norm_mul, norm_star, hC_unit u10, hC_unit u00, mul_one]
        rw [hQ0_10, norm_zero] at h1; norm_num at h1
      have hQ1x : Q1.xVec = u01 := by
        by_contra hne
        have h0 : Q1.toMatrix u01 u00 = 0 := by
          have hcond : u01 ≠ u00 + Q1.xVec := fun h ↦ hne (by simpa [hu00_zero] using h.symm)
          simp [PauliOp.toMatrix_apply, hcond]
        rw [h0] at hQ1_01
        have h1 : ‖(C.1 : QubitMatrix 2) u01 u01 * star ((C.1 : QubitMatrix 2) u00 u00)‖ = 1 := by
          rw [norm_mul, norm_star, hC_unit u01, hC_unit u00, mul_one]
        rw [hQ1_01, norm_zero] at h1; norm_num at h1
      have hQ0_10_val : Q0.toMatrix u10 u00 = Complex.I ^ Q0.phase.val := by
        simp [PauliOp.toMatrix_apply, hQ0x, hu00_zero]
      have hQ0_11_val : Q0.toMatrix u11 u01 =
          (-1 : ℂ) ^ (Q0.zVec 1).val * Complex.I ^ Q0.phase.val := by
        have hcond : u11 = u01 + Q0.xVec := by
          rw [hQ0x]; ext i; fin_cases i <;> simp [u11, u01, u10]
        simp only [PauliOp.toMatrix_apply, hcond, ↓reduceIte, Fin.prod_univ_two, u01,
          (by decide : (1 : Fin 2) ≠ 0), mul_zero, mul_one, ZMod.val_zero, pow_zero, one_mul]
        ring
      have hQ1_01_val : Q1.toMatrix u01 u00 = Complex.I ^ Q1.phase.val := by
        simp [PauliOp.toMatrix_apply, hQ1x, hu00_zero]
      set ω : ℂ := (C.1 : QubitMatrix 2) u00 u00
      have hω_norm : ‖ω‖ = 1 := hC_unit u00
      have hω_mul : star ω * ω = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', hω_norm]; norm_num
      have hd10 : (C.1 : QubitMatrix 2) u10 u10 = ω * Complex.I ^ Q0.phase.val := by
        calc (C.1 : QubitMatrix 2) u10 u10
            = (C.1 : QubitMatrix 2) u10 u10 * (star ω * ω) := by rw [hω_mul, mul_one]
          _ = ((C.1 : QubitMatrix 2) u10 u10 * star ω) * ω := by ring
          _ = ω * Complex.I ^ Q0.phase.val := by rw [hQ0_10, hQ0_10_val]; ring
      have hd01 : (C.1 : QubitMatrix 2) u01 u01 = ω * Complex.I ^ Q1.phase.val := by
        calc (C.1 : QubitMatrix 2) u01 u01
            = (C.1 : QubitMatrix 2) u01 u01 * (star ω * ω) := by rw [hω_mul, mul_one]
          _ = ((C.1 : QubitMatrix 2) u01 u01 * star ω) * ω := by ring
          _ = ω * Complex.I ^ Q1.phase.val := by rw [hQ1_01, hQ1_01_val]; ring
      have hd01_mul : star ((C.1 : QubitMatrix 2) u01 u01) * (C.1 : QubitMatrix 2) u01 u01 = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', hC_unit u01]; norm_num
      have hd11 : (C.1 : QubitMatrix 2) u11 u11 =
          ω * (((-1 : ℂ) ^ (Q0.zVec 1).val) * Complex.I ^ Q0.phase.val *
            Complex.I ^ Q1.phase.val) := by
        calc (C.1 : QubitMatrix 2) u11 u11
            = (C.1 : QubitMatrix 2) u11 u11 *
                (star ((C.1 : QubitMatrix 2) u01 u01) * (C.1 : QubitMatrix 2) u01 u01) := by
              rw [hd01_mul, mul_one]
          _ = ((C.1 : QubitMatrix 2) u11 u11 * star ((C.1 : QubitMatrix 2) u01 u01)) *
                (C.1 : QubitMatrix 2) u01 u01 := by ring
          _ = _ := by rw [hQ0_11, hQ0_11_val, hd01]; ring
      -- Expand the 4-term sum over `Fin 2 → ZMod 2` and factor out `ω`:
      have huniv2 : (Finset.univ : Finset (Fin 2 → ZMod 2)) = {u00, u01, u10, u11} := by
        ext u
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have h0 : u 0 = 0 ∨ u 0 = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (u 0)
        have h1 : u 1 = 0 ∨ u 1 = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (u 1)
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        · left; ext i; fin_cases i <;> simp [u00, h0, h1]
        · right; left; ext i; fin_cases i <;> simp [u01, h0, h1]
        · right; right; left; ext i; fin_cases i <;> simp [u10, h0, h1]
        · right; right; right; ext i; fin_cases i <;> simp [u11, h0, h1]
      have hne01 : u00 ≠ u01 := fun h ↦ by have := congrFun h 1; simp [u00, u01] at this
      have hne02 : u00 ≠ u10 := fun h ↦ by have := congrFun h 0; simp [u00, u10] at this
      have hne03 : u00 ≠ u11 := fun h ↦ by have := congrFun h 0; simp [u00, u11] at this
      have hne12 : u01 ≠ u10 := fun h ↦ by have := congrFun h 0; simp [u01, u10] at this
      have hne13 : u01 ≠ u11 := fun h ↦ by have := congrFun h 0; simp [u01, u11] at this
      have hne23 : u10 ≠ u11 := fun h ↦ by have := congrFun h 1; simp [u10, u11] at this
      rw [huniv2, Finset.sum_insert (by simp [hne01, hne02, hne03]),
        Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23]
      let a : Fin 4 := ⟨Q0.phase.val, ZMod.val_lt _⟩
      let b : Fin 4 := ⟨Q1.phase.val, ZMod.val_lt _⟩
      let eps : Bool := decide (Q0.zVec 1 = 0)
      have heps : (-1 : ℂ) ^ (Q0.zVec 1).val = if eps then 1 else -1 := by
        have h : Q0.zVec 1 = 0 ∨ Q0.zVec 1 = 1 :=
          (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (Q0.zVec 1)
        rcases h with h0 | h1
        · simp [eps, h0]
        · simp [eps, h1, (by decide : (1 : ZMod 2) ≠ 0), ZMod.val_one]
      have hfact : dW2 u00 * (C.1 : QubitMatrix 2) u00 u00 +
          (dW2 u01 * (C.1 : QubitMatrix 2) u01 u01 +
            (dW2 u10 * (C.1 : QubitMatrix 2) u10 u10 +
              dW2 u11 * (C.1 : QubitMatrix 2) u11 u11)) =
          ω * (w0 * w0 + w0 * w1 * Complex.I ^ b.val + w1 * w0 * Complex.I ^ a.val +
            w1 * w1 * ((if eps then (1 : ℂ) else -1) * Complex.I ^ a.val *
              Complex.I ^ b.val)) := by
        simp only [dW2, u00, u01, u10, u11, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0),
          (by decide : (1 : ZMod 2) ≠ 0), hd01, hd10, hd11, heps]
        ring
      rw [hfact, norm_mul, hω_norm, one_mul]
      exact diag_clifford2_trace_norm_le a b eps

/-- Exact 2-gate commuting extent on 2 qubits:
$\Omega(e^{i\theta_1 Z_0} e^{i\theta_2 Z_1}) = \Omega(e^{i\theta_1 Z_0}) \Omega(e^{i\theta_2 Z_1})$
for $\theta_1, \theta_2 \in [0, \pi/4]$. -/
private theorem cliffordExtent_two_comm_two {θ₁ θ₂ : ℝ}
    (h10 : 0 ≤ θ₁) (h11 : θ₁ ≤ Real.pi / 4) (h20 : 0 ≤ θ₂) (h21 : θ₂ ≤ Real.pi / 4) :
    cliffordExtent 2 (pauliExp θ₁ (pauliZAt (0 : Fin 2)) * pauliExp θ₂ (pauliZAt 1)) =
      (Real.cos θ₁ + (Real.sqrt 2 - 1) * Real.sin θ₁) *
      (Real.cos θ₂ + (Real.sqrt 2 - 1) * Real.sin θ₂) := by
  have hZ0 := isHermitianPauli_pauliZAt (0 : Fin 2)
  have hZ1 := isHermitianPauli_pauliZAt (1 : Fin 2)
  have hZ0ns : IsNonScalarPauli (pauliZAt (0 : Fin 2)) := by
    rw [isNonScalarPauli_iff]; right; intro h0; have := congrFun h0 0; simp [pauliZAt_eq] at this
  have hZ1ns : IsNonScalarPauli (pauliZAt (1 : Fin 2)) := by
    rw [isNonScalarPauli_iff]; right; intro h0; have := congrFun h0 1; simp [pauliZAt_eq] at this
  refine le_antisymm ?_ ?_
  · calc
      cliffordExtent 2 (pauliExp θ₁ (pauliZAt 0) * pauliExp θ₂ (pauliZAt 1))
          ≤ cliffordExtent 2 (pauliExp θ₁ (pauliZAt 0)) *
              cliffordExtent 2 (pauliExp θ₂ (pauliZAt 1)) := cliffordExtent_mul_le _ _
      _ = _ := by
            rw [cliffordExtent_pauliExp_eq θ₁ hZ0 hZ0ns h10 h11,
              cliffordExtent_pauliExp_eq θ₂ hZ1 hZ1ns h20 h21]
  · let W1 := pauliWitness1 (1 / 2) 0 0 ((Real.sqrt 2 - 1) / 2)
    have hkron : pauliExp θ₁ (pauliZAt (0 : Fin 2)) * pauliExp θ₂ (pauliZAt (1 : Fin 2)) =
        qubitKron (pauliExp θ₁ (pauliZAt (0 : Fin 1))) (pauliExp θ₂ (pauliZAt (0 : Fin 1))) := by
      rw [pauliExp_eq_cos_add_sin θ₁ hZ0, pauliExp_eq_cos_add_sin θ₂ hZ1,
        pauliExp_eq_cos_add_sin θ₁ (isHermitianPauli_pauliZAt 0),
        pauliExp_eq_cos_add_sin θ₂ (isHermitianPauli_pauliZAt 0)]
      ext u v
      have hZ_ent : ∀ (n : ℕ) (k : Fin n) (x y : Fin n → ZMod 2),
          (pauliZAt k).toMatrix x y = if x = y then (-1 : ℂ) ^ (y k).val else 0 := fun n k x y ↦ by
        simp only [pauliZAt_eq, PauliOp.toMatrix_apply, PauliOp.phase_pauliZ,
          PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, ZMod.val_zero, pow_zero, add_zero, one_mul]
        refine if_congr Iff.rfl ?_ rfl
        rw [Finset.prod_eq_single k]
        · simp
        · intro q _ hqk; simp [Pi.single_eq_of_ne hqk]
        · intro hm; exact (hm (Finset.mem_univ k)).elim
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        qubitKron_apply, splitBits_fst, splitBits_snd, hZ_ent, smul_eq_mul]
      rw [Finset.sum_eq_single u]
      · by_cases huv : u = v
        · subst huv; simp [Fin.castAdd, Fin.natAdd]
        · simp only [huv, ↓reduceIte, mul_zero, add_zero]
          by_cases h0 : (fun i : Fin 1 ↦ u (Fin.castAdd 1 i)) =
              (fun i : Fin 1 ↦ v (Fin.castAdd 1 i))
          · have h1 : (fun j : Fin 1 ↦ u (Fin.natAdd 1 j)) ≠
                (fun j : Fin 1 ↦ v (Fin.natAdd 1 j)) := fun h1 ↦ huv (by
              ext k; fin_cases k
              · exact congrFun h0 0
              · exact congrFun h1 0)
            simp only [h1, ↓reduceIte, mul_zero, add_zero]
          · simp only [h0, ↓reduceIte, mul_zero, add_zero, zero_mul]
      · intro w _ hwu; simp [Ne.symm hwu]
      · intro hm; exact (hm (Finset.mem_univ u)).elim
    have htr1 : ∀ θ : ℝ, (W1ᴴ * pauliExp θ (pauliZAt (0 : Fin 1))).trace =
        ((Real.cos θ + (Real.sqrt 2 - 1) * Real.sin θ : ℝ) : ℂ) := fun θ ↦ by
      have hexp : pauliExp θ (pauliZAt (0 : Fin 1)) =
          (Real.cos θ : ℂ) • (1 : QubitMatrix 1) + (0 : ℂ) • (pauliXAt 0).toMatrix +
            (0 : ℂ) • (pauliYAt 0).toMatrix +
            (Complex.I * (Real.sin θ : ℂ)) • (pauliZAt 0).toMatrix := by
        rw [pauliExp_eq_cos_add_sin θ (isHermitianPauli_pauliZAt 0)]; simp
      rw [hexp, trace_pauliWitness1_conjTranspose_mul_pauliSum]
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hmul_kron : (qubitKron W1 W1)ᴴ *
        qubitKron (pauliExp θ₁ (pauliZAt (0 : Fin 1))) (pauliExp θ₂ (pauliZAt (0 : Fin 1))) =
        qubitKron (W1ᴴ * pauliExp θ₁ (pauliZAt 0)) (W1ᴴ * pauliExp θ₂ (pauliZAt 0)) := by
      rw [qubitKron_conjTranspose, qubitKron_mul]
    have htr : ((qubitKron W1 W1)ᴴ *
        (pauliExp θ₁ (pauliZAt (0 : Fin 2)) * pauliExp θ₂ (pauliZAt 1))).trace =
        (((Real.cos θ₁ + (Real.sqrt 2 - 1) * Real.sin θ₁) *
          (Real.cos θ₂ + (Real.sqrt 2 - 1) * Real.sin θ₂) : ℝ) : ℂ) := by
      rw [hkron, hmul_kron, trace_qubitKron, htr1 θ₁, htr1 θ₂, Complex.ofReal_mul]
    have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hnn1 : 0 ≤ Real.cos θ₁ + (Real.sqrt 2 - 1) * Real.sin θ₁ := by
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi h10 (by linarith [Real.pi_pos])
      have hc := sin_le_cos_of_mem_Icc h10 h11
      nlinarith
    have hnn2 : 0 ≤ Real.cos θ₂ + (Real.sqrt 2 - 1) * Real.sin θ₂ := by
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi h20 (by linarith [Real.pi_pos])
      have hc := sin_le_cos_of_mem_Icc h20 h21
      nlinarith
    have hlb := cliffordExtent_dual_lower_bound
      (pauliExp θ₁ (pauliZAt (0 : Fin 2)) * pauliExp θ₂ (pauliZAt 1))
      (qubitKron W1 W1) norm_trace_W2_clifford_le_one
    rw [htr, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hnn1 hnn2)] at hlb
    exact hlb

private lemma pauliZAt_two_eq_kron_one (m : ℕ) (k : Fin 2) :
    (pauliZAt (⟨k.val, by omega⟩ : Fin (2 + m))).toMatrix =
      qubitKron (pauliZAt k).toMatrix (1 : QubitMatrix m) := by
  ext u v
  simp only [qubitKron_apply, splitBits_fst, splitBits_snd, pauliZAt_eq, PauliOp.toMatrix_apply,
    PauliOp.phase_pauliZ, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, ZMod.val_zero, pow_zero,
    add_zero, one_mul, Matrix.one_apply]
  have hprod : (∏ q : Fin (2 + m), (-1 : ℂ) ^ (Pi.single (M := fun _ : Fin (2 + m) ↦ ZMod 2)
      ⟨k.val, by omega⟩ (1 : ZMod 2) q * v q).val) = (-1 : ℂ) ^ (v ⟨k.val, by omega⟩).val := by
    rw [Finset.prod_eq_single ⟨k.val, by omega⟩]
    · simp
    · intro q _ hq; simp [Pi.single_eq_of_ne hq]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hprod2 : (∏ q : Fin 2, (-1 : ℂ) ^ (Pi.single (M := fun _ : Fin 2 ↦ ZMod 2) k (1 : ZMod 2) q *
      v (Fin.castAdd m q)).val) = (-1 : ℂ) ^ (v ⟨k.val, by omega⟩).val := by
    have hk : Fin.castAdd m k = (⟨k.val, by omega⟩ : Fin (2 + m)) := Fin.ext rfl
    rw [Finset.prod_eq_single k]
    · simp [hk]
    · intro q _ hq; simp [Pi.single_eq_of_ne hq]
    · intro h; exact (h (Finset.mem_univ k)).elim
  rw [hprod, hprod2]
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ↓reduceIte]
    by_cases ha : (fun i : Fin 2 ↦ u (Fin.castAdd m i)) = (fun i : Fin 2 ↦ v (Fin.castAdd m i))
    · have hb : (fun j : Fin m ↦ u (Fin.natAdd 2 j)) ≠
          (fun j : Fin m ↦ v (Fin.natAdd 2 j)) := fun hb ↦ huv ((eq_iff_splitBits u v).mpr ⟨ha, hb⟩)
      simp [ha, hb]
    · simp [ha]

private lemma qubitKron_mul_one {a b : ℕ} (A B : QubitMatrix a) :
    qubitKron A (1 : QubitMatrix b) * qubitKron B (1 : QubitMatrix b) =
      qubitKron (A * B) (1 : QubitMatrix b) := by
  rw [qubitKron_mul, Matrix.mul_one]

/-- **Two-Gate Exact Multiplicativity (`main.tex:512-516`)**:
For any $n \in \mathbb{N}$, any two non-scalar Hermitian $n$-qubit Paulis $P, Q$ with
$(P_x, P_z) \neq (Q_x, Q_z)$ (equivalently $PQ \neq \pm I$), and any
$\theta_1, \theta_2 \in [0, \pi/4]$,
$$\Omega(e^{i\theta_1 P} e^{i\theta_2 Q}) =
  \Omega(e^{i\theta_1 P}) \Omega(e^{i\theta_2 Q}).$$ -/
theorem cliffordExtent_two_pauliExp_mul {n : ℕ} (θ₁ θ₂ : ℝ) {P Q : PauliOp (Fin n)}
    (hP : IsHermitianPauli P) (hPns : IsNonScalarPauli P)
    (hQ : IsHermitianPauli Q) (hQns : IsNonScalarPauli Q)
    (hdiff : P.xVec ≠ Q.xVec ∨ P.zVec ≠ Q.zVec)
    (h10 : 0 ≤ θ₁) (h11 : θ₁ ≤ Real.pi / 4)
    (h20 : 0 ≤ θ₂) (h21 : θ₂ ≤ Real.pi / 4) :
    cliffordExtent n (pauliExp θ₁ P * pauliExp θ₂ Q) =
      cliffordExtent n (pauliExp θ₁ P) * cliffordExtent n (pauliExp θ₂ Q) := by
  rw [cliffordExtent_pauliExp_eq θ₁ hP hPns h10 h11,
    cliffordExtent_pauliExp_eq θ₂ hQ hQns h20 h21]
  have hconj_mul : ∀ (C : CliffordGroup n) (A B : QubitMatrix n),
      (C.1 : QubitMatrix n) * (A * B) * (C.1 : QubitMatrix n)ᴴ =
      ((C.1 : QubitMatrix n) * A * (C.1 : QubitMatrix n)ᴴ) *
      ((C.1 : QubitMatrix n) * B * (C.1 : QubitMatrix n)ᴴ) := fun C A B ↦ by
    simp only [Matrix.mul_assoc]
    congr 2; rw [← Matrix.mul_assoc ((C.1 : QubitMatrix n)ᴴ), unitary_conjTranspose_mul,
      Matrix.one_mul]
  rcases commute_or_anticommute P Q with hcomm | hanti
  · obtain ⟨hn, C, hCP, hCQ⟩ := exists_clifford_conj_comm_pair hP hPns hQ hQns hcomm hdiff
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n - 2, by omega⟩
    have hZ0 := pauliExp_kron_one θ₁ (isHermitianPauli_pauliZAt (⟨0, by omega⟩ : Fin (2 + m)))
      (isHermitianPauli_pauliZAt (0 : Fin 2)) (pauliZAt_two_eq_kron_one m 0)
    have hZ1 := pauliExp_kron_one θ₂ (isHermitianPauli_pauliZAt (⟨1, hn⟩ : Fin (2 + m)))
      (isHermitianPauli_pauliZAt (1 : Fin 2)) (pauliZAt_two_eq_kron_one m 1)
    rw [← cliffordExtent_conj_clifford C, hconj_mul,
      unitary_conj_pauliExp_eq C.1 θ₁ hCP, unitary_conj_pauliExp_eq C.1 θ₂ hCQ,
      hZ0, hZ1, qubitKron_mul_one, cliffordExtent_kron_one_right,
      cliffordExtent_two_comm_two h10 h11 h20 h21]
  · obtain ⟨hn, C, hCP, hCQ⟩ := exists_clifford_conj_anticomm_pair hP hQ hanti
    obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
    have hZ0 := pauliExp_kron_one θ₁ (isHermitianPauli_pauliZAt (⟨0, hn⟩ : Fin (1 + m)))
      (isHermitianPauli_pauliZAt (0 : Fin 1)) (pauliZAt0_eq_kron_one m)
    have hX0 := pauliExp_kron_one θ₂ (isHermitianPauli_pauliXAt (⟨0, hn⟩ : Fin (1 + m)))
      (isHermitianPauli_pauliXAt (0 : Fin 1)) (pauliXAt0_eq_kron_one m)
    rw [← cliffordExtent_conj_clifford C, hconj_mul,
      unitary_conj_pauliExp_eq C.1 θ₁ hCP, unitary_conj_pauliExp_eq C.1 θ₂ hCQ,
      hZ0, hX0, qubitKron_mul_one, cliffordExtent_kron_one_right,
      cliffordExtent_two_anticomm_one h10 h11 h20 h21]

/-! ### 5. Exact 2-Gate Clifford Criterion (`main.tex:511` Counterexample & Repair) -/

/-- **Counterexample to the literal `main.tex:511` two-gate Clifford equivalence**:
For $P = Z_0$ and $Q = -Z_0$ (so $PQ = -I$, satisfying $PQ = \pm I$), both directions of
$e^{i\theta P} e^{i\phi Q} \in \mathcal{C}_1 \iff PQ = \pm I \land \theta+\phi \in
(\pi/4)\mathbb{Z}$'' fail on $(0, \pi/4)$:
1. At $\theta = \phi = \pi/12$, $e^{i\theta P} e^{i\phi Q} = I \in \mathcal{C}_1$ while
   $\theta + \phi = \pi/6 \notin (\pi/4)\mathbb{Z}$.
2. At $\theta = \pi/6, \phi = \pi/12$, $PQ = -I$ and $\theta + \phi = \pi/4 \in (\pi/4)\mathbb{Z}$,
   yet $e^{i\theta P} e^{i\phi Q} = e^{i\frac{\pi}{12} Z_0} \notin \mathcal{C}_1$. -/
theorem two_pauliExp_clifford_literal_counterexample :
    let P : PauliOp (Fin 1) := pauliZAt 0
    let Q : PauliOp (Fin 1) := PauliOp.negOne * pauliZAt 0
    let hP : IsHermitianPauli P := isHermitianPauli_pauliZAt 0
    let hQ : IsHermitianPauli Q := isHermitianPauli_negOne_mul hP
    P * Q = PauliOp.negOne ∧
      (pauliExpUnitary (Real.pi / 12) P hP * pauliExpUnitary (Real.pi / 12) Q hQ ∈
          CliffordGroup 1 ∧
        ¬ ∃ k : ℤ, Real.pi / 12 + Real.pi / 12 = (k : ℝ) * (Real.pi / 4)) ∧
      ((∃ k : ℤ, Real.pi / 6 + Real.pi / 12 = (k : ℝ) * (Real.pi / 4)) ∧
        pauliExpUnitary (Real.pi / 6) P hP * pauliExpUnitary (Real.pi / 12) Q hQ ∉
          CliffordGroup 1) := by
  dsimp only
  have hP := isHermitianPauli_pauliZAt (0 : Fin 1)
  have hQ := isHermitianPauli_negOne_mul hP
  have hZns : IsNonScalarPauli (pauliZAt (0 : Fin 1)) := by
    rw [isNonScalarPauli_iff]; right; intro h0; have := congrFun h0 0; simp [pauliZAt_eq] at this
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hPQ : pauliZAt (0 : Fin 1) * (PauliOp.negOne * pauliZAt 0) = PauliOp.negOne := by
    have hcomm : Commute (pauliZAt (0 : Fin 1)) PauliOp.negOne := by
      rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
      simp [PauliOp.symplecticVec_apply]
    calc pauliZAt (0 : Fin 1) * (PauliOp.negOne * pauliZAt 0)
        = (pauliZAt 0 * PauliOp.negOne) * pauliZAt 0 := by group
      _ = (PauliOp.negOne * pauliZAt 0) * pauliZAt 0 := by rw [hcomm.eq]
      _ = PauliOp.negOne * (pauliZAt 0 * pauliZAt 0) := by group
      _ = PauliOp.negOne := by rw [(isHermitianPauli_iff _).mp hP, mul_one]
  refine ⟨hPQ, ⟨?_, ?_⟩, ⟨⟨1, by ring⟩, ?_⟩⟩
  · have h1 : pauliExpUnitary (Real.pi / 12) (pauliZAt 0) hP *
        pauliExpUnitary (Real.pi / 12) (PauliOp.negOne * pauliZAt 0) hQ = 1 := by
      apply Subtype.ext
      simp only [Submonoid.coe_mul, coe_pauliExpUnitary, OneMemClass.coe_one,
        pauliExp_negOne_mul _ hP, ← pauliExp_add, add_neg_cancel, pauliExp_zero]
    rw [h1]; exact (CliffordGroup 1).one_mem
  · rintro ⟨k, hk⟩
    have hmul : (3 : ℝ) * (k : ℝ) = 2 := by
      have : (2 : ℝ) * Real.pi = (3 : ℝ) * (k : ℝ) * Real.pi := by linarith
      nlinarith
    have hint : (3 : ℤ) * k = 2 := by exact_mod_cast hmul
    omega
  · intro hC
    have hEq : pauliExpUnitary (Real.pi / 6) (pauliZAt 0) hP *
        pauliExpUnitary (Real.pi / 12) (PauliOp.negOne * pauliZAt 0) hQ =
        pauliExpUnitary (Real.pi / 12) (pauliZAt 0) hP := by
      apply Subtype.ext
      simp only [Submonoid.coe_mul, coe_pauliExpUnitary, pauliExp_negOne_mul _ hP,
        ← pauliExp_add]
      congr 1; ring
    rw [hEq, pauliExpUnitary_mem_cliffordGroup_iff _ hP hZns] at hC
    obtain ⟨k, hk⟩ := hC
    have hmul : (3 : ℝ) * (k : ℝ) = 1 := by
      have : Real.pi = (3 : ℝ) * (k : ℝ) * Real.pi := by linarith
      nlinarith
    have hint : (3 : ℤ) * k = 1 := by exact_mod_cast hmul
    omega

/-- **Sharp Repair of `main.tex:511` (Exact Two-Gate Clifford Criterion)**:
For any non-scalar Hermitian $n$-qubit Paulis $P, Q$ and angles $\theta, \phi \in (0, \pi/4)$,
$e^{i\theta P} e^{i\phi Q} \in \mathcal{C}_n$ if and only if either
$P = Q$ and $\theta + \phi = \pi/4$ (equivalently $\theta + \phi \in (\pi/4)\mathbb{Z}$), or
$P = -Q$ and $\theta = \phi$ (equivalently $\theta - \phi \in (\pi/4)\mathbb{Z}$). -/
theorem two_pauliExp_mem_cliffordGroup_iff {n : ℕ} {θ φ : ℝ} {P Q : PauliOp (Fin n)}
    (hP : IsHermitianPauli P) (hPns : IsNonScalarPauli P)
    (hQ : IsHermitianPauli Q) (hQns : IsNonScalarPauli Q)
    (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 4) (hφ0 : 0 < φ) (hφ1 : φ < Real.pi / 4) :
    pauliExpUnitary θ P hP * pauliExpUnitary φ Q hQ ∈ CliffordGroup n ↔
      (P = Q ∧ θ + φ = Real.pi / 4) ∨ (P = PauliOp.negOne * Q ∧ θ = φ) := by
  constructor
  · intro hC
    by_cases hdiff : P.xVec ≠ Q.xVec ∨ P.zVec ≠ Q.zVec
    · exfalso
      have hOm1 : cliffordExtent n (pauliExp θ P * pauliExp φ Q) = 1 := by
        simpa only [Submonoid.coe_mul, coe_pauliExpUnitary] using
          cliffordExtent_clifford_eq_one ⟨pauliExpUnitary θ P hP * pauliExpUnitary φ Q hQ, hC⟩
      have hOm2 := cliffordExtent_two_pauliExp_mul θ φ hP hPns hQ hQns hdiff
        hθ0.le hθ1.le hφ0.le hφ1.le
      rw [cliffordExtent_pauliExp_eq θ hP hPns hθ0.le hθ1.le,
        cliffordExtent_pauliExp_eq φ hQ hQns hφ0.le hφ1.le] at hOm2
      have h1 := one_lt_one_gate_extent hθ0 hθ1
      have h2 := one_lt_one_gate_extent hφ0 hφ1
      nlinarith
    · push Not at hdiff
      rcases hdiff with ⟨hx, hz⟩
      have hP_pm := hermitianPauli_eq_pm_unsigned hP
      have hQ_pm := hermitianPauli_eq_pm_unsigned hQ
      rw [hx, hz] at hP_pm
      have hPQ_cases : P = Q ∨ P = PauliOp.negOne * Q := by
        have hneg2 : (PauliOp.negOne : PauliOp (Fin n)) * PauliOp.negOne = 1 :=
          (isHermitianPauli_iff _).mp isHermitianPauli_negOne
        let U := unsignedPauli Q.xVec Q.zVec
        change P = U ∨ P = PauliOp.negOne * U at hP_pm
        change Q = U ∨ Q = PauliOp.negOne * U at hQ_pm
        rcases hP_pm with hPeq | hPeq <;> rcases hQ_pm with hQeq | hQeq
        · exact Or.inl (hPeq.trans hQeq.symm)
        · exact Or.inr (by rw [hPeq, hQeq, ← mul_assoc, hneg2, one_mul])
        · exact Or.inr (by rw [hPeq, hQeq])
        · exact Or.inl (hPeq.trans hQeq.symm)
      rcases hPQ_cases with rfl | rfl
      · left
        have hprod : pauliExpUnitary θ P hP * pauliExpUnitary φ P hQ =
            pauliExpUnitary (θ + φ) P hP := by
          apply Subtype.ext; simp only [Submonoid.coe_mul, coe_pauliExpUnitary, pauliExp_add]
        rw [hprod, pauliExpUnitary_mem_cliffordGroup_iff _ hP hPns] at hC
        obtain ⟨k, hk⟩ := hC
        have hpi4 : (0 : ℝ) < Real.pi / 4 := by positivity
        have hk_gt : (0 : ℝ) < (k : ℝ) := by nlinarith
        have hk_lt : (k : ℝ) < 2 := by nlinarith
        have hk1 : k = 1 := by
          have h1 : (0 : ℤ) < k := by exact_mod_cast hk_gt
          have h2 : k < (2 : ℤ) := by exact_mod_cast hk_lt
          omega
        exact ⟨rfl, by rw [hk, hk1]; norm_num⟩
      · right
        have hprod : pauliExpUnitary θ (PauliOp.negOne * Q) hP * pauliExpUnitary φ Q hQ =
            pauliExpUnitary (φ - θ) Q hQ := by
          apply Subtype.ext
          simp only [Submonoid.coe_mul, coe_pauliExpUnitary, pauliExp_negOne_mul _ hQ,
            ← pauliExp_add]
          congr 1; ring
        rw [hprod, pauliExpUnitary_mem_cliffordGroup_iff _ hQ hQns] at hC
        obtain ⟨k, hk⟩ := hC
        have hpi4 : (0 : ℝ) < Real.pi / 4 := by positivity
        have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
        have hk_lt : (k : ℝ) < 1 := by nlinarith
        have hk0 : k = 0 := by
          have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
          have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
          omega
        exact ⟨rfl, by rw [hk0] at hk; simp at hk; linarith⟩
  · rintro (⟨rfl, hsum⟩ | ⟨rfl, rfl⟩)
    · have hprod : pauliExpUnitary θ P hP * pauliExpUnitary φ P hQ =
          pauliExpUnitary (Real.pi / 4) P hP := by
        apply Subtype.ext
        simp only [Submonoid.coe_mul, coe_pauliExpUnitary, ← pauliExp_add, hsum]
      rw [hprod]; exact pauliExp_quarterPi_mem_cliffordGroup P hP
    · have hprod : pauliExpUnitary θ (PauliOp.negOne * Q) hP * pauliExpUnitary θ Q hQ = 1 := by
        apply Subtype.ext
        simp only [Submonoid.coe_mul, coe_pauliExpUnitary, OneMemClass.coe_one,
          pauliExp_negOne_mul _ hQ, ← pauliExp_add, neg_add_cancel, pauliExp_zero]
      rw [hprod]; exact (CliffordGroup n).one_mem

end Papers.arxiv_1902_02359
