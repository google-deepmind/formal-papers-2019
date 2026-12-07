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

public import Papers.arxiv_1902_02359.OneAndTwoGateBounds
public import Papers.arxiv_1902_02359.MonteCarlo
public import Papers.arxiv_1902_02359.MatchgateProduct

/-!
# Three-Gate Contraction, Optimal Expansions, and Joint Non-Vacuity (`arXiv:1902.02359`)

This module proves the three-gate strict contraction and optimal Clifford expansion results of
Section 3 (`main.tex:526-548`) together with unconditional non-degenerate joint non-vacuity
witnesses for the core formalization structures:

- `cliffordExtent_three_pauliExp_strict_lt` & `exists_contractiveDecomp_three_pauliExp`
  (`main.tex:430, 528-530`): strict contraction
  $\Omega(e^{i\theta_1 X} e^{i\theta_2 Y} e^{i\theta_3 Z}) <
  \Omega(e^{i\theta_1 X})\Omega(e^{i\theta_2 Y})\Omega(e^{i\theta_3 Z})$ for all
  $\theta_1, \theta_2, \theta_3 \in (0, \pi/4)$.
- `cliffordExtent_three_pauliExp_clifford_transfer` (`main.tex:541-546`): transferring any
  1-qubit Clifford decomposition (and its optimality) to any Clifford-equivalent $n$-qubit triple.
- `footnote_three_gate_xyz_counterexample` (counterexample to literal `main.tex:534-536`).
- `footnote_three_gate_xzy_optimal` (exact 4-term identity & extent optimality for
  $e^{i\theta X} e^{i\theta Z} e^{i\theta Y}$ on $[0, \pi/8]$).
- `footnote_three_gate_xyz_optimal` (exact 3-term identity & extent optimality for
  $e^{i\theta X} e^{i\theta Y} e^{i\theta Z}$ on $[0, \pi/4]$).
- Non-degenerate $n = 2, m = 2$ joint non-vacuity witnesses for `CHForm`, `DecomposedCircuit`,
  `AdaptiveProtocol`, and `IsContractiveDecomp`.
-/

public section

noncomputable section

open Complex Finset Matrix
open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_1902_02359

open InformationTheory.Coding

/-! ### 1. Single-Qubit Pauli Matrix Helpers -/

private lemma z1_univ :
    (Finset.univ : Finset (Fin 1 → ZMod 2)) = {fun _ ↦ 0, fun _ ↦ 1} := by
  ext f; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have h : f 0 = 0 ∨ f 0 = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (f 0)
  rcases h with h | h
  · left; ext i; fin_cases i; exact h
  · right; ext i; fin_cases i; exact h

private lemma z1_ne : (fun _ : Fin 1 ↦ (0 : ZMod 2)) ≠ (fun _ : Fin 1 ↦ (1 : ZMod 2)) := by
  intro h; have := congrFun h 0; exact (by decide : (0 : ZMod 2) ≠ 1) this

private lemma z1_cases (u : Fin 1 → ZMod 2) : u = (fun _ ↦ 0) ∨ u = (fun _ ↦ 1) := by
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (u 0) with h | h
  · left; ext i; fin_cases i; exact h
  · right; ext i; fin_cases i; exact h

private lemma pauliZ0_ent (u v : Fin 1 → ZMod 2) :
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

private lemma pauliX0_ent (u v : Fin 1 → ZMod 2) :
    (pauliXAt (0 : Fin 1)).toMatrix u v = if u 0 ≠ v 0 then 1 else 0 := by
  simp only [pauliXAt_eq, PauliOp.toMatrix_apply, PauliOp.phase_pauliX, PauliOp.xVec_pauliX,
    PauliOp.zVec_pauliX, Pi.zero_apply, ZMod.val_zero, pow_zero, zero_mul, Finset.prod_const_one,
    one_mul]
  exact if_congr (eq_add_single0_iff u v) rfl rfl

private lemma pauliY0_ent (u v : Fin 1 → ZMod 2) :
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

private lemma sqrt2_mul_half_sqrt2_C : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2) = 1 := by
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  linear_combination (1 / 2 : ℂ) * h

private lemma inv_sqrt2_eq_half_sqrt2_C : (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) / 2 := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hne]; linear_combination -h

private lemma pauli1_mul_table :
    ((pauliXAt (0 : Fin 1)).toMatrix * (pauliYAt 0).toMatrix =
      Complex.I • (pauliZAt 0).toMatrix) ∧
    ((pauliYAt (0 : Fin 1)).toMatrix * (pauliZAt 0).toMatrix =
      Complex.I • (pauliXAt 0).toMatrix) ∧
    ((pauliXAt (0 : Fin 1)).toMatrix * (pauliZAt 0).toMatrix =
      (-Complex.I) • (pauliYAt 0).toMatrix) ∧
    ((pauliZAt (0 : Fin 1)).toMatrix * (pauliYAt 0).toMatrix =
      (-Complex.I) • (pauliXAt 0).toMatrix) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext u v; rcases z1_cases u with rfl | rfl <;> rcases z1_cases v with rfl | rfl <;>
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliX0_ent, pauliY0_ent,
        pauliZ0_ent, z1_univ, Finset.sum_pair z1_ne] <;>
      norm_num [z1_ne, z1_ne.symm, ZMod.val_zero, ZMod.val_one,
        (by decide : (1 : ZMod 2) ≠ 0), (by decide : (0 : ZMod 2) ≠ 1), Complex.I_sq])

private lemma pauli_mul_XY : (pauliXAt (0 : Fin 1)).toMatrix * (pauliYAt 0).toMatrix =
    Complex.I • (pauliZAt 0).toMatrix := pauli1_mul_table.1

private lemma pauli_mul_YZ : (pauliYAt (0 : Fin 1)).toMatrix * (pauliZAt 0).toMatrix =
    Complex.I • (pauliXAt 0).toMatrix := pauli1_mul_table.2.1

private lemma pauli_mul_XZ : (pauliXAt (0 : Fin 1)).toMatrix * (pauliZAt 0).toMatrix =
    (-Complex.I) • (pauliYAt 0).toMatrix := pauli1_mul_table.2.2.1

private lemma pauli_mul_ZY : (pauliZAt (0 : Fin 1)).toMatrix * (pauliYAt 0).toMatrix =
    (-Complex.I) • (pauliXAt 0).toMatrix := pauli1_mul_table.2.2.2

/-! ### 2. Three-Gate Strict Contraction (`main.tex:528-530`) -/

/-- Exact cancellation identity among single-qubit $\pi/4$ Pauli rotations:
$e^{i\frac{\pi}{4} X} e^{i\frac{\pi}{4} Y} + e^{i\frac{\pi}{4} Y} e^{i\frac{\pi}{4} Z} =
\sqrt{2}\, e^{i\frac{\pi}{4} Y}$. -/
private lemma pauliExp_quarterPi_XY_add_YZ :
    pauliExp (Real.pi / 4) (pauliXAt (0 : Fin 1)) * pauliExp (Real.pi / 4) (pauliYAt 0) +
      pauliExp (Real.pi / 4) (pauliYAt 0) * pauliExp (Real.pi / 4) (pauliZAt 0) =
    (Real.sqrt 2 : ℂ) • pauliExp (Real.pi / 4) (pauliYAt 0) := by
  rw [pauliExp_eq_cos_add_sin _ (isHermitianPauli_pauliXAt 0),
    pauliExp_eq_cos_add_sin _ (isHermitianPauli_pauliYAt 0),
    pauliExp_eq_cos_add_sin _ (isHermitianPauli_pauliZAt 0),
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, pauli_mul_XY, pauli_mul_YZ]
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  linear_combination ((Real.sqrt 2 : ℂ) ^ 2 * Complex.I *
    ((pauliXAt 0).toMatrix u v + (pauliZAt 0).toMatrix u v) / 4) * Complex.I_sq

/-- **Three-Gate Strict Contraction (`main.tex:528-530`)**:
For every choice of angles $\theta_1, \theta_2, \theta_3 \in (0, \pi/4)$,
$$\Omega\!\left(e^{i\theta_1 X} e^{i\theta_2 Y} e^{i\theta_3 Z}\right) <
  \Omega\!\left(e^{i\theta_1 X}\right) \Omega\!\left(e^{i\theta_2 Y}\right)
  \Omega\!\left(e^{i\theta_3 Z}\right).$$ -/
theorem cliffordExtent_three_pauliExp_strict_lt {θ₁ θ₂ θ₃ : ℝ}
    (h10 : 0 < θ₁) (h11 : θ₁ < Real.pi / 4)
    (h20 : 0 < θ₂) (h21 : θ₂ < Real.pi / 4)
    (h30 : 0 < θ₃) (h31 : θ₃ < Real.pi / 4) :
    cliffordExtent 1
        (pauliExp θ₁ (pauliXAt (0 : Fin 1)) * pauliExp θ₂ (pauliYAt 0) *
          pauliExp θ₃ (pauliZAt 0)) <
      cliffordExtent 1 (pauliExp θ₁ (pauliXAt 0)) *
      cliffordExtent 1 (pauliExp θ₂ (pauliYAt 0)) *
      cliffordExtent 1 (pauliExp θ₃ (pauliZAt 0)) := by
  have hX := isHermitianPauli_pauliXAt (0 : Fin 1)
  have hY := isHermitianPauli_pauliYAt (0 : Fin 1)
  have hZ := isHermitianPauli_pauliZAt (0 : Fin 1)
  have hXns : IsNonScalarPauli (pauliXAt (0 : Fin 1)) := by
    rw [isNonScalarPauli_iff]; left; intro h0; have := congrFun h0 0; simp [pauliXAt_eq] at this
  have hYns : IsNonScalarPauli (pauliYAt (0 : Fin 1)) := by
    rw [isNonScalarPauli_iff]; left; intro h0; have := congrFun h0 0
    simp [pauliYAt_eq, PauliOp.ofLocalFactors_def] at this
  have hZns : IsNonScalarPauli (pauliZAt (0 : Fin 1)) := by
    rw [isNonScalarPauli_iff]; right; intro h0; have := congrFun h0 0; simp [pauliZAt_eq] at this
  rw [cliffordExtent_pauliExp_eq θ₁ hX hXns h10.le h11.le,
    cliffordExtent_pauliExp_eq θ₂ hY hYns h20.le h21.le,
    cliffordExtent_pauliExp_eq θ₃ hZ hZns h30.le h31.le]
  let a1 : ℝ := Real.cos θ₁ - Real.sin θ₁
  let b1 : ℝ := Real.sqrt 2 * Real.sin θ₁
  let a2 : ℝ := Real.cos θ₂ - Real.sin θ₂
  let b2 : ℝ := Real.sqrt 2 * Real.sin θ₂
  let a3 : ℝ := Real.cos θ₃ - Real.sin θ₃
  let b3 : ℝ := Real.sqrt 2 * Real.sin θ₃
  have ha1 : 0 < a1 := sub_pos.mpr (sin_lt_cos_of_lt_pi_div_four h10.le h11)
  have ha2 : 0 < a2 := sub_pos.mpr (sin_lt_cos_of_lt_pi_div_four h20.le h21)
  have ha3 : 0 < a3 := sub_pos.mpr (sin_lt_cos_of_lt_pi_div_four h30.le h31)
  have hb1 : 0 < b1 := mul_pos (Real.sqrt_pos.mpr (by norm_num))
    (Real.sin_pos_of_pos_of_lt_pi h10 (by linarith [Real.pi_pos]))
  have hb2 : 0 < b2 := mul_pos (Real.sqrt_pos.mpr (by norm_num))
    (Real.sin_pos_of_pos_of_lt_pi h20 (by linarith [Real.pi_pos]))
  have hb3 : 0 < b3 := mul_pos (Real.sqrt_pos.mpr (by norm_num))
    (Real.sin_pos_of_pos_of_lt_pi h30 (by linarith [Real.pi_pos]))
  let m : ℝ := min (b1 * b2 * a3) (a1 * b2 * b3)
  have hm_pos : 0 < m := lt_min (by positivity) (by positivity)
  have hm_le1 : m ≤ b1 * b2 * a3 := min_le_left _ _
  have hm_le2 : m ≤ a1 * b2 * b3 := min_le_right _ _
  let EX : CliffordGroup 1 :=
    ⟨pauliExpUnitary (Real.pi / 4) (pauliXAt 0) hX, pauliExp_quarterPi_mem_cliffordGroup _ hX⟩
  let EY : CliffordGroup 1 :=
    ⟨pauliExpUnitary (Real.pi / 4) (pauliYAt 0) hY, pauliExp_quarterPi_mem_cliffordGroup _ hY⟩
  let EZ : CliffordGroup 1 :=
    ⟨pauliExpUnitary (Real.pi / 4) (pauliZAt 0) hZ, pauliExp_quarterPi_mem_cliffordGroup _ hZ⟩
  let c : Fin 8 → ℝ :=
    ![a1 * a2 * a3, a1 * a2 * b3, a1 * b2 * a3 + Real.sqrt 2 * m, b1 * a2 * a3,
      b1 * a2 * b3, b1 * b2 * b3, b1 * b2 * a3 - m, a1 * b2 * b3 - m]
  let g : Fin 8 → CliffordGroup 1 :=
    ![1, EZ, EY, EX, EX * EZ, EX * EY * EZ, EX * EY, EY * EZ]
  have hc_nonneg : ∀ j : Fin 8, 0 ≤ c j := by
    intro j; fin_cases j <;> dsimp [c] <;> positivity
  have heq : pauliExp θ₁ (pauliXAt (0 : Fin 1)) * pauliExp θ₂ (pauliYAt 0) *
      pauliExp θ₃ (pauliZAt 0) =
      ∑ j : Fin 8, (c j : ℂ) • ((g j).1 : QubitMatrix 1) := by
    rw [pauliExp_optimal_decomp θ₁ hX, pauliExp_optimal_decomp θ₂ hY,
      pauliExp_optimal_decomp θ₃ hZ]
    rw [Fin.sum_univ_eight]
    simp only [c, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      OneMemClass.coe_one, Subgroup.coe_mul, Submonoid.coe_mul, EX, EY, EZ, coe_pauliExpUnitary]
    have hmerge : ((m : ℂ) * (Real.sqrt 2 : ℂ)) • pauliExp (Real.pi / 4) (pauliYAt (0 : Fin 1)) =
        (m : ℂ) • (pauliExp (Real.pi / 4) (pauliXAt 0) * pauliExp (Real.pi / 4) (pauliYAt 0)) +
        (m : ℂ) • (pauliExp (Real.pi / 4) (pauliYAt 0) * pauliExp (Real.pi / 4) (pauliZAt 0)) := by
      rw [← smul_smul, ← pauliExp_quarterPi_XY_add_YZ, smul_add]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, a1, b1, a2, b2, a3, b3]
    ext u v
    have hm_uv := congrFun (congrFun hmerge u) v
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hm_uv ⊢
    linear_combination -hm_uv
  let d : CliffordDecomp 1
      (pauliExp θ₁ (pauliXAt (0 : Fin 1)) * pauliExp θ₂ (pauliYAt 0) *
        pauliExp θ₃ (pauliZAt 0)) :=
    ⟨8, fun j ↦ (c j : ℂ), g, heq⟩
  have hnorm : d.l1Norm =
      (a1 + b1) * (a2 + b2) * (a3 + b3) - (2 - Real.sqrt 2) * m := by
    rw [CliffordDecomp.l1Norm_eq]
    have hstep : ∀ j : Fin 8, ‖(c j : ℂ)‖ = c j := fun j ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (hc_nonneg j)]
    simp_rw [d, hstep]
    rw [Fin.sum_univ_eight]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hs2_lt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hdrop : 0 < (2 - Real.sqrt 2) * m := mul_pos (by linarith) hm_pos
  have hab : (a1 + b1) * (a2 + b2) * (a3 + b3) =
      (Real.cos θ₁ + (Real.sqrt 2 - 1) * Real.sin θ₁) *
      (Real.cos θ₂ + (Real.sqrt 2 - 1) * Real.sin θ₂) *
      (Real.cos θ₃ + (Real.sqrt 2 - 1) * Real.sin θ₃) := by
    dsimp only [a1, b1, a2, b2, a3, b3]; ring
  calc
    cliffordExtent 1 _ ≤ d.l1Norm := cliffordExtent_le d
    _ < (a1 + b1) * (a2 + b2) * (a3 + b3) := by linarith
    _ = _ := hab

/-- Existence of a genuine contractive Clifford decomposition (`IsContractiveDecomp`,
`main.tex:430, 528-530`) for $A = e^{i\theta_1 X} e^{i\theta_2 Y}$ and $B = e^{i\theta_3 Z}$. -/
theorem exists_contractiveDecomp_three_pauliExp {θ₁ θ₂ θ₃ : ℝ}
    (h10 : 0 < θ₁) (h11 : θ₁ < Real.pi / 4)
    (h20 : 0 < θ₂) (h21 : θ₂ < Real.pi / 4)
    (h30 : 0 < θ₃) (h31 : θ₃ < Real.pi / 4) :
    ∃ d : CliffordDecomp 1
        ((pauliExp θ₁ (pauliXAt (0 : Fin 1)) * pauliExp θ₂ (pauliYAt 0)) *
          pauliExp θ₃ (pauliZAt 0)),
      IsContractiveDecomp d := by
  have hX := isHermitianPauli_pauliXAt (0 : Fin 1)
  have hY := isHermitianPauli_pauliYAt (0 : Fin 1)
  have hXns : IsNonScalarPauli (pauliXAt (0 : Fin 1)) := by
    rw [isNonScalarPauli_iff]; left; intro h0; have := congrFun h0 0; simp [pauliXAt_eq] at this
  have hYns : IsNonScalarPauli (pauliYAt (0 : Fin 1)) := by
    rw [isNonScalarPauli_iff]; left; intro h0; have := congrFun h0 0
    simp [pauliYAt_eq, PauliOp.ofLocalFactors_def] at this
  have hdiff : (pauliXAt (0 : Fin 1)).xVec ≠ (pauliYAt 0).xVec ∨
      (pauliXAt (0 : Fin 1)).zVec ≠ (pauliYAt 0).zVec := by
    right; intro h; have := congrFun h 0
    simp [pauliXAt_eq, pauliYAt_eq, PauliOp.ofLocalFactors_def] at this
  have hXY := cliffordExtent_two_pauliExp_mul θ₁ θ₂ hX hXns hY hYns hdiff
    h10.le h11.le h20.le h21.le
  have hlt := cliffordExtent_three_pauliExp_strict_lt h10 h11 h20 h21 h30 h31
  rw [← hXY] at hlt
  conv_lhs at hlt => rw [cliffordExtent_eq]
  have hcs := exists_lt_of_csInf_lt (cliffordExtent_nonempty _) hlt
  rcases hcs with ⟨r, ⟨d, rfl⟩, hr⟩
  exact ⟨d, (isContractiveDecomp_iff d).mpr hr⟩

/-! ### 3. Clifford Transfer to Many-Body Triples (`main.tex:541-546`) -/

/-- **Many-Body Triple Transfer (`main.tex:541-546`)**:
If a Clifford $V \in \mathcal{C}_{1+m}$ conjugates an $n$-qubit Hermitian Pauli triple
$(P, Q, W)$ to $(X_0 \otimes I^{\otimes m}, Y_0 \otimes I^{\otimes m}, Z_0 \otimes I^{\otimes m})$,
then every 1-qubit Clifford decomposition $e^{i\theta_1 X} e^{i\theta_2 Y} e^{i\theta_3 Z} =
\sum_i \alpha_i C_i$ transfers directly to
$e^{i\theta_1 P} e^{i\theta_2 Q} e^{i\theta_3 W} =
\sum_i \alpha_i V^\dagger (C_i \otimes I^{\otimes m}) V$
with identical Clifford extent $\Omega$. -/
theorem cliffordExtent_three_pauliExp_clifford_transfer {m : ℕ} (θ₁ θ₂ θ₃ : ℝ)
    {P Q W : PauliOp (Fin (1 + m))}
    (hP : IsHermitianPauli P) (hQ : IsHermitianPauli Q) (hW : IsHermitianPauli W)
    (V : CliffordGroup (1 + m))
    (hVP : (V.1 : QubitMatrix (1 + m)) * P.toMatrix * (V.1 : QubitMatrix (1 + m))ᴴ =
      qubitKron (pauliXAt (0 : Fin 1)).toMatrix (1 : QubitMatrix m))
    (hVQ : (V.1 : QubitMatrix (1 + m)) * Q.toMatrix * (V.1 : QubitMatrix (1 + m))ᴴ =
      qubitKron (pauliYAt (0 : Fin 1)).toMatrix (1 : QubitMatrix m))
    (hVW : (V.1 : QubitMatrix (1 + m)) * W.toMatrix * (V.1 : QubitMatrix (1 + m))ᴴ =
      qubitKron (pauliZAt (0 : Fin 1)).toMatrix (1 : QubitMatrix m))
    (d : CliffordDecomp 1
      (pauliExp θ₁ (pauliXAt (0 : Fin 1)) * pauliExp θ₂ (pauliYAt 0) *
        pauliExp θ₃ (pauliZAt 0))) :
    (pauliExp θ₁ P * pauliExp θ₂ Q * pauliExp θ₃ W =
      ∑ j : Fin d.terms, d.coeff j •
        ((V.1 : QubitMatrix (1 + m))ᴴ *
          qubitKron ((d.gate j).1 : QubitMatrix 1) (1 : QubitMatrix m) *
          (V.1 : QubitMatrix (1 + m)))) ∧
    cliffordExtent (1 + m) (pauliExp θ₁ P * pauliExp θ₂ Q * pauliExp θ₃ W) =
      cliffordExtent 1
        (pauliExp θ₁ (pauliXAt (0 : Fin 1)) * pauliExp θ₂ (pauliYAt 0) *
          pauliExp θ₃ (pauliZAt 0)) := by
  have hkron_exp : ∀ (θ : ℝ) (R : PauliOp (Fin (1 + m))) (S : PauliOp (Fin 1)),
      IsHermitianPauli R → IsHermitianPauli S →
      (V.1 : QubitMatrix (1 + m)) * R.toMatrix * (V.1 : QubitMatrix (1 + m))ᴴ =
        qubitKron S.toMatrix (1 : QubitMatrix m) →
      (V.1 : QubitMatrix (1 + m)) * pauliExp θ R * (V.1 : QubitMatrix (1 + m))ᴴ =
        qubitKron (pauliExp θ S) (1 : QubitMatrix m) := by
    intro θ R S hR hS hVRS
    rw [pauliExp_eq_cos_add_sin θ hR, pauliExp_eq_cos_add_sin θ hS]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      unitary_mul_conjTranspose, hVRS]
    ext u v
    simp only [Matrix.add_apply, Matrix.smul_apply, qubitKron_apply, splitBits_fst, splitBits_snd,
      Matrix.one_apply, smul_eq_mul]
    have hiff : u = v ↔
        (fun i : Fin 1 ↦ u (Fin.castAdd m i)) = (fun i : Fin 1 ↦ v (Fin.castAdd m i)) ∧
        (fun j : Fin m ↦ u (Fin.natAdd 1 j)) = (fun j : Fin m ↦ v (Fin.natAdd 1 j)) := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨ha, hb⟩; ext i
        by_cases hi : i.val = 0
        · have : i = Fin.castAdd m 0 := Fin.ext hi; rw [this]; exact congrFun ha 0
        · have hlt : i.val - 1 < m := by omega
          have : i = Fin.natAdd 1 ⟨i.val - 1, hlt⟩ := Fin.ext (by dsimp [Fin.natAdd]; omega)
          rw [this]; exact congrFun hb ⟨i.val - 1, hlt⟩
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ↓reduceIte]
      by_cases ha : (fun i : Fin 1 ↦ u (Fin.castAdd m i)) = (fun i : Fin 1 ↦ v (Fin.castAdd m i))
      · have hb : (fun j : Fin m ↦ u (Fin.natAdd 1 j)) ≠
            (fun j : Fin m ↦ v (Fin.natAdd 1 j)) := fun hb ↦ huv (hiff.mpr ⟨ha, hb⟩)
        simp [ha, hb]
      · simp [ha]
  have hkron_mul : ∀ A B : QubitMatrix 1,
      qubitKron A (1 : QubitMatrix m) * qubitKron B (1 : QubitMatrix m) =
        qubitKron (A * B) (1 : QubitMatrix m) := fun A B ↦ by
    rw [qubitKron_mul, Matrix.mul_one]
  have hconj3 : (V.1 : QubitMatrix (1 + m)) * (pauliExp θ₁ P * pauliExp θ₂ Q * pauliExp θ₃ W) *
      (V.1 : QubitMatrix (1 + m))ᴴ =
      qubitKron (pauliExp θ₁ (pauliXAt (0 : Fin 1)) * pauliExp θ₂ (pauliYAt 0) *
        pauliExp θ₃ (pauliZAt 0)) (1 : QubitMatrix m) := by
    have hsplit : (V.1 : QubitMatrix (1 + m)) * (pauliExp θ₁ P * pauliExp θ₂ Q * pauliExp θ₃ W) *
        (V.1 : QubitMatrix (1 + m))ᴴ =
        ((V.1 : QubitMatrix (1 + m)) * pauliExp θ₁ P * (V.1 : QubitMatrix (1 + m))ᴴ) *
        ((V.1 : QubitMatrix (1 + m)) * pauliExp θ₂ Q * (V.1 : QubitMatrix (1 + m))ᴴ) *
        ((V.1 : QubitMatrix (1 + m)) * pauliExp θ₃ W * (V.1 : QubitMatrix (1 + m))ᴴ) := by
      have hVV : ∀ X : QubitMatrix (1 + m),
          (V.1 : QubitMatrix (1 + m))ᴴ * ((V.1 : QubitMatrix (1 + m)) * X) = X := fun X ↦ by
        rw [← Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.one_mul]
      simp only [Matrix.mul_assoc, hVV]
    rw [hsplit, hkron_exp θ₁ P _ hP (isHermitianPauli_pauliXAt 0) hVP,
      hkron_exp θ₂ Q _ hQ (isHermitianPauli_pauliYAt 0) hVQ,
      hkron_exp θ₃ W _ hW (isHermitianPauli_pauliZAt 0) hVW, hkron_mul, hkron_mul]
  constructor
  · have hback : pauliExp θ₁ P * pauliExp θ₂ Q * pauliExp θ₃ W =
        (V.1 : QubitMatrix (1 + m))ᴴ *
          qubitKron (pauliExp θ₁ (pauliXAt (0 : Fin 1)) * pauliExp θ₂ (pauliYAt 0) *
            pauliExp θ₃ (pauliZAt 0)) (1 : QubitMatrix m) *
          (V.1 : QubitMatrix (1 + m)) := by
      rw [← hconj3]
      simp only [← Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.one_mul]
      simp only [Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.mul_one]
    have hback2 := congrArg (fun X ↦ (V.1 : QubitMatrix (1 + m))ᴴ *
      qubitKron X (1 : QubitMatrix m) * (V.1 : QubitMatrix (1 + m))) d.eq_sum
    rw [hback, hback2]
    have hkron_sum : qubitKron (∑ j : Fin d.terms, d.coeff j • ((d.gate j).1 : QubitMatrix 1))
        (1 : QubitMatrix m) =
        ∑ j : Fin d.terms, d.coeff j •
          qubitKron ((d.gate j).1 : QubitMatrix 1) (1 : QubitMatrix m) := by
      ext u v
      simp only [qubitKron_apply, splitBits_fst, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hkron_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  · rw [← cliffordExtent_conj_clifford V, hconj3, cliffordExtent_kron_one_right]

/-! ### 4. Footnote 3-Gate Counterexample & Exact Optimal Expansions (`main.tex:534-536`) -/

private lemma clifford_SH_pauli :
    Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) •
      ((phaseGate (0 : Fin 1) : QubitMatrix 1) * (hadamardGate (0 : Fin 1) : QubitMatrix 1)) =
    (1 / 2 : ℂ) • (1 : QubitMatrix 1) + (Complex.I / 2) • (pauliXAt 0).toMatrix +
      (Complex.I / 2) • (pauliYAt 0).toMatrix + (Complex.I / 2) • (pauliZAt 0).toMatrix := by
  have hexp : Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) =
      (Real.sqrt 2 : ℂ) / 2 + Complex.I * ((Real.sqrt 2 : ℂ) / 2) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat]; ring
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ext u v; rcases z1_cases u with rfl | rfl <;> rcases z1_cases v with rfl | rfl <;>
    (simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply,
      smul_eq_mul, phaseGate_apply, hadamardGate_apply, pauliX0_ent, pauliY0_ent, pauliZ0_ent,
      z1_univ, Finset.sum_pair z1_ne, hexp, inv_sqrt2_eq_half_sqrt2_C];
     norm_num [z1_ne, z1_ne.symm, ZMod.val_zero, ZMod.val_one,
       (by decide : (1 : ZMod 2) ≠ 0), (by decide : (0 : ZMod 2) ≠ 1)])
  · linear_combination ((1 + Complex.I) / 4) * hsq2
  · linear_combination ((1 + Complex.I) / 4) * hsq2 + (1 / 2 : ℂ) * Complex.I_sq
  · linear_combination ((Complex.I + Complex.I ^ 2) / 4) * hsq2
  · linear_combination -((Complex.I + Complex.I ^ 2) / 4) * hsq2 - (1 / 2 : ℂ) * Complex.I_sq

private lemma clifford_HX_pauli :
    (hadamardGate (0 : Fin 1) : QubitMatrix 1) * (pauliXAt 0).toMatrix =
    ((Real.sqrt 2 : ℂ) / 2) • (1 : QubitMatrix 1) +
      (Complex.I * ((Real.sqrt 2 : ℂ) / 2)) • (pauliYAt 0).toMatrix := by
  ext u v; rcases z1_cases u with rfl | rfl <;> rcases z1_cases v with rfl | rfl <;>
    (simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply,
      smul_eq_mul, hadamardGate_apply, pauliX0_ent, pauliY0_ent, z1_univ, Finset.sum_pair z1_ne,
      inv_sqrt2_eq_half_sqrt2_C];
     norm_num [z1_ne, z1_ne.symm, ZMod.val_zero, ZMod.val_one,
       (by decide : (1 : ZMod 2) ≠ 0), (by decide : (0 : ZMod 2) ≠ 1)])
  · linear_combination ((Real.sqrt 2 : ℂ) / 2) * Complex.I_sq
  · linear_combination -((Real.sqrt 2 : ℂ) / 2) * Complex.I_sq

private lemma clifford_SHS_pauli :
    (phaseGate (0 : Fin 1) : QubitMatrix 1) * (hadamardGate (0 : Fin 1) : QubitMatrix 1) *
      (phaseGate (0 : Fin 1) : QubitMatrix 1) =
    ((Real.sqrt 2 : ℂ) / 2) • (1 : QubitMatrix 1) +
      (Complex.I * ((Real.sqrt 2 : ℂ) / 2)) • (pauliXAt 0).toMatrix := by
  ext u v; rcases z1_cases u with rfl | rfl <;> rcases z1_cases v with rfl | rfl <;>
    (simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply,
      smul_eq_mul, phaseGate_apply, hadamardGate_apply, pauliX0_ent, z1_univ,
      Finset.sum_pair z1_ne, inv_sqrt2_eq_half_sqrt2_C];
     norm_num [z1_ne, z1_ne.symm, ZMod.val_zero, ZMod.val_one,
       (by decide : (1 : ZMod 2) ≠ 0), (by decide : (0 : ZMod 2) ≠ 1)])
  · ring
  · linear_combination -((Real.sqrt 2 : ℂ) / 2) * Complex.I_sq

private lemma pauliExp_XYZ_expand (θ : ℝ) :
    pauliExp θ (pauliXAt (0 : Fin 1)) * pauliExp θ (pauliYAt 0) * pauliExp θ (pauliZAt 0) =
      ((Real.cos θ ^ 3 + Real.sin θ ^ 3 : ℝ) : ℂ) • (1 : QubitMatrix 1) +
      (Complex.I * ((Real.cos θ * Real.sin θ * (Real.cos θ - Real.sin θ) : ℝ) : ℂ)) •
        (pauliXAt 0).toMatrix +
      (Complex.I * ((Real.cos θ * Real.sin θ * (Real.cos θ + Real.sin θ) : ℝ) : ℂ)) •
        (pauliYAt 0).toMatrix +
      (Complex.I * ((Real.cos θ * Real.sin θ * (Real.cos θ - Real.sin θ) : ℝ) : ℂ)) •
        (pauliZAt 0).toMatrix := by
  rw [pauliExp_eq_cos_add_sin θ (isHermitianPauli_pauliXAt 0),
    pauliExp_eq_cos_add_sin θ (isHermitianPauli_pauliYAt 0),
    pauliExp_eq_cos_add_sin θ (isHermitianPauli_pauliZAt 0)]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, pauli_mul_XY, pauli_mul_YZ, pauli_mul_XZ,
    toMatrix_mul_self_of_hermitian (isHermitianPauli_pauliZAt (0 : Fin 1))]
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
  linear_combination
    ((Complex.I ^ 2 - 1) * (Real.sin θ : ℂ) ^ 3 * (1 : QubitMatrix 1) u v +
      Complex.I * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) ^ 2 *
        ((pauliXAt 0).toMatrix u v - (pauliYAt 0).toMatrix u v + (pauliZAt 0).toMatrix u v)) *
      Complex.I_sq

private lemma pauliExp_XZY_expand (θ : ℝ) :
    pauliExp θ (pauliXAt (0 : Fin 1)) * pauliExp θ (pauliZAt 0) * pauliExp θ (pauliYAt 0) =
      ((Real.cos θ ^ 3 - Real.sin θ ^ 3 : ℝ) : ℂ) • (1 : QubitMatrix 1) +
      (Complex.I * ((Real.cos θ * Real.sin θ * (Real.cos θ + Real.sin θ) : ℝ) : ℂ)) •
        (pauliXAt 0).toMatrix +
      (Complex.I * ((Real.cos θ * Real.sin θ * (Real.cos θ + Real.sin θ) : ℝ) : ℂ)) •
        (pauliYAt 0).toMatrix +
      (Complex.I * ((Real.cos θ * Real.sin θ * (Real.cos θ - Real.sin θ) : ℝ) : ℂ)) •
        (pauliZAt 0).toMatrix := by
  rw [pauliExp_eq_cos_add_sin θ (isHermitianPauli_pauliXAt 0),
    pauliExp_eq_cos_add_sin θ (isHermitianPauli_pauliZAt 0),
    pauliExp_eq_cos_add_sin θ (isHermitianPauli_pauliYAt 0)]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, pauli_mul_XY, pauli_mul_XZ, pauli_mul_ZY,
    toMatrix_mul_self_of_hermitian (isHermitianPauli_pauliYAt (0 : Fin 1))]
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
  linear_combination
    (-(Complex.I ^ 2 - 1) * (Real.sin θ : ℂ) ^ 3 * (1 : QubitMatrix 1) u v +
      Complex.I * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) ^ 2 *
        (-(pauliXAt 0).toMatrix u v - (pauliYAt 0).toMatrix u v + (pauliZAt 0).toMatrix u v)) *
      Complex.I_sq

/-- The literal 4-term RHS of the footnote at `main.tex:534-536` equals
$e^{i\theta X} e^{i\theta Z} e^{i\theta Y}$ for all $\theta \in \mathbb{R}$. -/
theorem footnote_three_gate_xzy_eq (θ : ℝ) :
    pauliExp θ (pauliXAt (0 : Fin 1)) * pauliExp θ (pauliZAt 0) * pauliExp θ (pauliYAt 0) =
      ((Real.cos (3 * θ) - Real.sin θ : ℝ) : ℂ) • (1 : QubitMatrix 1) +
      (Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) *
        ((Real.sin (2 * θ) * (Real.cos θ - Real.sin θ) : ℝ) : ℂ)) •
        ((phaseGate (0 : Fin 1) : QubitMatrix 1) * (hadamardGate (0 : Fin 1) : QubitMatrix 1)) +
      ((Real.sqrt 2 * Real.sin (2 * θ) * Real.sin θ : ℝ) : ℂ) •
        ((hadamardGate (0 : Fin 1) : QubitMatrix 1) * (pauliXAt 0).toMatrix) +
      ((Real.sqrt 2 * Real.sin (2 * θ) * Real.sin θ : ℝ) : ℂ) •
        ((phaseGate (0 : Fin 1) : QubitMatrix 1) * (hadamardGate (0 : Fin 1) : QubitMatrix 1) *
          (phaseGate (0 : Fin 1) : QubitMatrix 1)) := by
  rw [pauliExp_XZY_expand θ]
  have hSH : (Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) *
      ((Real.sin (2 * θ) * (Real.cos θ - Real.sin θ) : ℝ) : ℂ)) •
        ((phaseGate (0 : Fin 1) : QubitMatrix 1) * (hadamardGate (0 : Fin 1) : QubitMatrix 1)) =
      ((Real.sin (2 * θ) * (Real.cos θ - Real.sin θ) : ℝ) : ℂ) •
        (Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) •
          ((phaseGate (0 : Fin 1) : QubitMatrix 1) *
            (hadamardGate (0 : Fin 1) : QubitMatrix 1))) := by
    rw [smul_smul, mul_comm]
  rw [hSH, clifford_SH_pauli, clifford_HX_pauli, clifford_SHS_pauli, Real.cos_three_mul,
    Real.sin_two_mul]
  have hcs : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hsq : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2) = 1 := sqrt2_mul_half_sqrt2_C
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  linear_combination
    -(3 * (Real.cos θ : ℂ) + (Real.sin θ : ℂ)) * (1 : QubitMatrix 1) u v * hcs -
    (2 * (Real.sin θ : ℂ) ^ 2 * (Real.cos θ : ℂ)) *
      (2 * (1 : QubitMatrix 1) u v + Complex.I * (pauliXAt 0).toMatrix u v +
        Complex.I * (pauliYAt 0).toMatrix u v) * hsq

/-- **Counterexample to the literal footnote identity (`main.tex:534-536`)**:
At $\theta = \pi/8 \in [0, \pi/8]$, the literal LHS $e^{i\theta X} e^{i\theta Y} e^{i\theta Z}$
differs from the footnote's 4-term RHS (which equals $e^{i\theta X} e^{i\theta Z} e^{i\theta Y}$,
differing by $2 \sin^3(\pi/8) \neq 0$ in the $(0, 0)$ entry). -/
theorem footnote_three_gate_xyz_counterexample :
    let θ : ℝ := Real.pi / 8
    pauliExp θ (pauliXAt (0 : Fin 1)) * pauliExp θ (pauliYAt 0) * pauliExp θ (pauliZAt 0) ≠
      ((Real.cos (3 * θ) - Real.sin θ : ℝ) : ℂ) • (1 : QubitMatrix 1) +
      (Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) *
        ((Real.sin (2 * θ) * (Real.cos θ - Real.sin θ) : ℝ) : ℂ)) •
        ((phaseGate (0 : Fin 1) : QubitMatrix 1) * (hadamardGate (0 : Fin 1) : QubitMatrix 1)) +
      ((Real.sqrt 2 * Real.sin (2 * θ) * Real.sin θ : ℝ) : ℂ) •
        ((hadamardGate (0 : Fin 1) : QubitMatrix 1) * (pauliXAt 0).toMatrix) +
      ((Real.sqrt 2 * Real.sin (2 * θ) * Real.sin θ : ℝ) : ℂ) •
        ((phaseGate (0 : Fin 1) : QubitMatrix 1) * (hadamardGate (0 : Fin 1) : QubitMatrix 1) *
          (phaseGate (0 : Fin 1) : QubitMatrix 1)) := by
  dsimp only
  rw [← footnote_three_gate_xzy_eq (Real.pi / 8)]
  intro h
  have h00 := congrFun (congrFun h (fun _ ↦ 0)) (fun _ ↦ 0)
  rw [pauliExp_XYZ_expand, pauliExp_XZY_expand] at h00
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, pauliX0_ent, pauliY0_ent,
    pauliZ0_ent, ↓reduceIte, ne_eq, not_true_eq_false, mul_zero, add_zero, smul_eq_mul, mul_one,
    ZMod.val_zero, pow_zero] at h00
  have hre := congrArg Complex.re h00
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul] at hre
  have hsin_pos : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcub : 0 < Real.sin (Real.pi / 8) ^ 3 := pow_pos hsin_pos 3
  linarith

/-- **Exact Repair A of `main.tex:534-536` (Optimality of the footnote's 4-term expansion for
$e^{i\theta X} e^{i\theta Z} e^{i\theta Y}$)**:
For every $\theta \in [0, \pi/8]$, the footnote's 4-term expansion is exact and achieves the
minimum Clifford extent $\Omega(e^{i\theta X} e^{i\theta Z} e^{i\theta Y})$. -/
theorem footnote_three_gate_xzy_optimal {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 8) :
    cliffordExtent 1
        (pauliExp θ (pauliXAt (0 : Fin 1)) * pauliExp θ (pauliZAt 0) * pauliExp θ (pauliYAt 0)) =
      (Real.cos (3 * θ) - Real.sin θ) + Real.sin (2 * θ) * (Real.cos θ - Real.sin θ) +
        2 * Real.sqrt 2 * Real.sin (2 * θ) * Real.sin θ := by
  have hpi := Real.pi_pos
  have hc1_nn : 0 ≤ Real.cos (3 * θ) - Real.sin θ := by
    rw [sub_nonneg, ← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hsin2_nn : 0 ≤ Real.sin (2 * θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcs_nn : 0 ≤ Real.cos θ - Real.sin θ :=
    sub_nonneg.mpr (sin_le_cos_of_mem_Icc h0 (by linarith))
  have hc2_nn : 0 ≤ Real.sin (2 * θ) * (Real.cos θ - Real.sin θ) := mul_nonneg hsin2_nn hcs_nn
  have hc3_nn : 0 ≤ Real.sqrt 2 * Real.sin (2 * θ) * Real.sin θ := by positivity
  refine le_antisymm ?_ ?_
  · let C_S : CliffordGroup 1 := ⟨phaseGate 0, phaseGate_mem_cliffordGroup 0⟩
    let C_H : CliffordGroup 1 := ⟨hadamardGate 0, hadamardGate_mem_cliffordGroup 0⟩
    let C_X : CliffordGroup 1 := ⟨pauliUnitary (pauliXAt 0), pauliUnitary_mem_cliffordGroup _⟩
    let C_eSH : CliffordGroup 1 :=
      ⟨phaseUnitary 1 (Complex.exp (Complex.I * (Real.pi / 4 : ℝ)))
          (by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _),
        phaseUnitary_mem_cliffordGroup _ _ _⟩ * (C_S * C_H)
    let c : Fin 4 → ℂ :=
      ![((Real.cos (3 * θ) - Real.sin θ : ℝ) : ℂ),
        ((Real.sin (2 * θ) * (Real.cos θ - Real.sin θ) : ℝ) : ℂ),
        ((Real.sqrt 2 * Real.sin (2 * θ) * Real.sin θ : ℝ) : ℂ),
        ((Real.sqrt 2 * Real.sin (2 * θ) * Real.sin θ : ℝ) : ℂ)]
    let g : Fin 4 → CliffordGroup 1 := ![1, C_eSH, C_H * C_X, C_S * C_H * C_S]
    let d : CliffordDecomp 1
        (pauliExp θ (pauliXAt (0 : Fin 1)) * pauliExp θ (pauliZAt 0) * pauliExp θ (pauliYAt 0)) :=
      ⟨4, c, g, by
        rw [Fin.sum_univ_four]
        simp only [c, g, C_eSH, C_S, C_H, C_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, OneMemClass.coe_one, Subgroup.coe_mul, Submonoid.coe_mul,
          coe_phaseUnitary, coe_pauliUnitary, Matrix.smul_mul, Matrix.one_mul, smul_smul]
        rw [mul_comm ((Real.sin (2 * θ) * (Real.cos θ - Real.sin θ) : ℝ) : ℂ)]
        exact footnote_three_gate_xzy_eq θ⟩
    calc
      cliffordExtent 1 _ ≤ d.l1Norm := cliffordExtent_le d
      _ = _ := by
            rw [CliffordDecomp.l1Norm_eq, Fin.sum_univ_four]
            simp only [d, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Complex.norm_real, Real.norm_of_nonneg hc1_nn, Real.norm_of_nonneg hc2_nn,
              Real.norm_of_nonneg hc3_nn]
            ring
  · let Wxzy := pauliWitness1 (1 / 2) ((Real.sqrt 2 - 1) / 2) ((Real.sqrt 2 - 1) / 2)
      ((3 - 2 * Real.sqrt 2) / 2)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2gt1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h32 : 0 ≤ 3 - 2 * Real.sqrt 2 := by nlinarith
    have hW : ∀ C : CliffordGroup 1, ‖(Wxzyᴴ * (C.1 : QubitMatrix 1)).trace‖ ≤ 1 := by
      refine norm_trace_pauliWitness1_clifford_le_one ?_ ?_ ?_ ?_ ?_
      · rw [abs_of_nonneg (by norm_num)]
      · rw [abs_of_nonneg (by linarith)]
      · rw [abs_of_nonneg (by linarith)]
      · rw [abs_of_nonneg (by linarith)]; nlinarith
      · rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; ring_nf; exact le_rfl
    have htr : (Wxzyᴴ *
        (pauliExp θ (pauliXAt (0 : Fin 1)) * pauliExp θ (pauliZAt 0) *
          pauliExp θ (pauliYAt 0))).trace =
        (((Real.cos (3 * θ) - Real.sin θ) + Real.sin (2 * θ) * (Real.cos θ - Real.sin θ) +
          2 * Real.sqrt 2 * Real.sin (2 * θ) * Real.sin θ : ℝ) : ℂ) := by
      rw [pauliExp_XZY_expand θ, trace_pauliWitness1_conjTranspose_mul_pauliSum,
        Real.cos_three_mul, Real.sin_two_mul]
      have hcs : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      have hII : ∀ x y : ℂ, Complex.I * x * (Complex.I * y) = -(x * y) := fun x y ↦ by
        linear_combination (x * y) * Complex.I_sq
      simp only [hII, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
      linear_combination -(3 * (Real.cos θ : ℂ) + (Real.sin θ : ℂ)) * hcs
    have hlb := cliffordExtent_dual_lower_bound
      (pauliExp θ (pauliXAt (0 : Fin 1)) * pauliExp θ (pauliZAt 0) * pauliExp θ (pauliYAt 0))
      Wxzy hW
    have htot_nn : 0 ≤ (Real.cos (3 * θ) - Real.sin θ) +
        Real.sin (2 * θ) * (Real.cos θ - Real.sin θ) +
        2 * Real.sqrt 2 * Real.sin (2 * θ) * Real.sin θ := by linarith
    rw [htr, Complex.norm_real, Real.norm_of_nonneg htot_nn] at hlb
    exact hlb

/-- **Exact Repair B of `main.tex:534-536` (3-term optimal expansion for
$e^{i\theta X} e^{i\theta Y} e^{i\theta Z}$ on $[0, \pi/4]$)**:
For every $\theta \in [0, \pi/4]$,
$$e^{i\theta X} e^{i\theta Y} e^{i\theta Z} = (\cos\theta - \sin\theta)\cos(2\theta)\, I +
  e^{i\pi/4} \sin(2\theta)(\cos\theta - \sin\theta)\, SH +
  (\sqrt{2}\sin(2\theta)\sin\theta)\, HX$$
is exact and attains the minimum Clifford extent
$\Omega(e^{i\theta X} e^{i\theta Y} e^{i\theta Z})$. -/
theorem footnote_three_gate_xyz_optimal {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 4) :
    (pauliExp θ (pauliXAt (0 : Fin 1)) * pauliExp θ (pauliYAt 0) * pauliExp θ (pauliZAt 0) =
      (((Real.cos θ - Real.sin θ) * Real.cos (2 * θ) : ℝ) : ℂ) • (1 : QubitMatrix 1) +
      (Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) *
        ((Real.sin (2 * θ) * (Real.cos θ - Real.sin θ) : ℝ) : ℂ)) •
        ((phaseGate (0 : Fin 1) : QubitMatrix 1) * (hadamardGate (0 : Fin 1) : QubitMatrix 1)) +
      ((Real.sqrt 2 * Real.sin (2 * θ) * Real.sin θ : ℝ) : ℂ) •
        ((hadamardGate (0 : Fin 1) : QubitMatrix 1) * (pauliXAt 0).toMatrix)) ∧
    cliffordExtent 1
        (pauliExp θ (pauliXAt (0 : Fin 1)) * pauliExp θ (pauliYAt 0) * pauliExp θ (pauliZAt 0)) =
      (Real.cos θ - Real.sin θ) * Real.cos (2 * θ) +
        Real.sin (2 * θ) * (Real.cos θ - Real.sin θ) +
        Real.sqrt 2 * Real.sin (2 * θ) * Real.sin θ := by
  have heq : pauliExp θ (pauliXAt (0 : Fin 1)) * pauliExp θ (pauliYAt 0) *
      pauliExp θ (pauliZAt 0) =
      (((Real.cos θ - Real.sin θ) * Real.cos (2 * θ) : ℝ) : ℂ) • (1 : QubitMatrix 1) +
      (Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) *
        ((Real.sin (2 * θ) * (Real.cos θ - Real.sin θ) : ℝ) : ℂ)) •
        ((phaseGate (0 : Fin 1) : QubitMatrix 1) * (hadamardGate (0 : Fin 1) : QubitMatrix 1)) +
      ((Real.sqrt 2 * Real.sin (2 * θ) * Real.sin θ : ℝ) : ℂ) •
        ((hadamardGate (0 : Fin 1) : QubitMatrix 1) * (pauliXAt 0).toMatrix) := by
    rw [pauliExp_XYZ_expand θ]
    have hSH : (Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) *
        ((Real.sin (2 * θ) * (Real.cos θ - Real.sin θ) : ℝ) : ℂ)) •
          ((phaseGate (0 : Fin 1) : QubitMatrix 1) * (hadamardGate (0 : Fin 1) : QubitMatrix 1)) =
        ((Real.sin (2 * θ) * (Real.cos θ - Real.sin θ) : ℝ) : ℂ) •
          (Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) •
            ((phaseGate (0 : Fin 1) : QubitMatrix 1) *
              (hadamardGate (0 : Fin 1) : QubitMatrix 1))) := by
      rw [smul_smul, mul_comm]
    rw [hSH, clifford_SH_pauli, clifford_HX_pauli, Real.cos_two_mul, Real.sin_two_mul]
    have hcs : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    have hsq : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2) = 1 := sqrt2_mul_half_sqrt2_C
    ext u v
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_one]
    linear_combination
      -((Real.cos θ : ℂ) - (Real.sin θ : ℂ)) * (1 : QubitMatrix 1) u v * hcs -
      (2 * (Real.sin θ : ℂ) ^ 2 * (Real.cos θ : ℂ)) *
        ((1 : QubitMatrix 1) u v + Complex.I * (pauliYAt 0).toMatrix u v) * hsq
  refine ⟨heq, le_antisymm ?_ ?_⟩
  · have hpi := Real.pi_pos
    have hcs_nn : 0 ≤ Real.cos θ - Real.sin θ := sub_nonneg.mpr (sin_le_cos_of_mem_Icc h0 h1)
    have hcos2_nn : 0 ≤ Real.cos (2 * θ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
    have hsin2_nn : 0 ≤ Real.sin (2 * θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hd1_nn : 0 ≤ (Real.cos θ - Real.sin θ) * Real.cos (2 * θ) := mul_nonneg hcs_nn hcos2_nn
    have hd2_nn : 0 ≤ Real.sin (2 * θ) * (Real.cos θ - Real.sin θ) := mul_nonneg hsin2_nn hcs_nn
    have hd3_nn : 0 ≤ Real.sqrt 2 * Real.sin (2 * θ) * Real.sin θ := by positivity
    let C_S : CliffordGroup 1 := ⟨phaseGate 0, phaseGate_mem_cliffordGroup 0⟩
    let C_H : CliffordGroup 1 := ⟨hadamardGate 0, hadamardGate_mem_cliffordGroup 0⟩
    let C_X : CliffordGroup 1 := ⟨pauliUnitary (pauliXAt 0), pauliUnitary_mem_cliffordGroup _⟩
    let C_eSH : CliffordGroup 1 :=
      ⟨phaseUnitary 1 (Complex.exp (Complex.I * (Real.pi / 4 : ℝ)))
          (by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _),
        phaseUnitary_mem_cliffordGroup _ _ _⟩ * (C_S * C_H)
    let c : Fin 3 → ℂ :=
      ![(((Real.cos θ - Real.sin θ) * Real.cos (2 * θ) : ℝ) : ℂ),
        ((Real.sin (2 * θ) * (Real.cos θ - Real.sin θ) : ℝ) : ℂ),
        ((Real.sqrt 2 * Real.sin (2 * θ) * Real.sin θ : ℝ) : ℂ)]
    let g : Fin 3 → CliffordGroup 1 := ![1, C_eSH, C_H * C_X]
    let d : CliffordDecomp 1
        (pauliExp θ (pauliXAt (0 : Fin 1)) * pauliExp θ (pauliYAt 0) * pauliExp θ (pauliZAt 0)) :=
      ⟨3, c, g, by
        rw [Fin.sum_univ_three]
        simp only [c, g, C_eSH, C_S, C_H, C_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, OneMemClass.coe_one, Subgroup.coe_mul, Submonoid.coe_mul,
          coe_phaseUnitary, coe_pauliUnitary, Matrix.smul_mul, Matrix.one_mul, smul_smul]
        rw [mul_comm ((Real.sin (2 * θ) * (Real.cos θ - Real.sin θ) : ℝ) : ℂ)]
        exact heq⟩
    calc
      cliffordExtent 1 _ ≤ d.l1Norm := cliffordExtent_le d
      _ = _ := by
            rw [CliffordDecomp.l1Norm_eq, Fin.sum_univ_three]
            simp only [d, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Complex.norm_real, Real.norm_of_nonneg hd1_nn, Real.norm_of_nonneg hd2_nn,
              Real.norm_of_nonneg hd3_nn]
  · let Wxyz := pauliWitness1 (1 / 2) ((2 - Real.sqrt 2) / 4) ((Real.sqrt 2 - 1) / 2)
      ((2 - Real.sqrt 2) / 4)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2gt1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hW : ∀ C : CliffordGroup 1, ‖(Wxyzᴴ * (C.1 : QubitMatrix 1)).trace‖ ≤ 1 := by
      refine norm_trace_pauliWitness1_clifford_le_one ?_ ?_ ?_ ?_ ?_
      · rw [abs_of_nonneg (by norm_num)]
      · rw [abs_of_nonneg (by linarith)]; nlinarith
      · rw [abs_of_nonneg (by linarith)]
      · rw [abs_of_nonneg (by linarith)]; nlinarith
      · rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; ring_nf; exact le_rfl
    have htr : (Wxyzᴴ *
        (pauliExp θ (pauliXAt (0 : Fin 1)) * pauliExp θ (pauliYAt 0) *
          pauliExp θ (pauliZAt 0))).trace =
        (((Real.cos θ - Real.sin θ) * Real.cos (2 * θ) +
          Real.sin (2 * θ) * (Real.cos θ - Real.sin θ) +
          Real.sqrt 2 * Real.sin (2 * θ) * Real.sin θ : ℝ) : ℂ) := by
      rw [pauliExp_XYZ_expand θ, trace_pauliWitness1_conjTranspose_mul_pauliSum,
        Real.cos_two_mul, Real.sin_two_mul]
      have hcs : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      have hII : ∀ x y : ℂ, Complex.I * x * (Complex.I * y) = -(x * y) := fun x y ↦ by
        linear_combination (x * y) * Complex.I_sq
      simp only [hII, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
      linear_combination -((Real.cos θ : ℂ) - (Real.sin θ : ℂ)) * hcs
    have hpi := Real.pi_pos
    have hcs_nn : 0 ≤ Real.cos θ - Real.sin θ := sub_nonneg.mpr (sin_le_cos_of_mem_Icc h0 h1)
    have hcos2_nn : 0 ≤ Real.cos (2 * θ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
    have hsin2_nn : 0 ≤ Real.sin (2 * θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have htot_nn : 0 ≤ (Real.cos θ - Real.sin θ) * Real.cos (2 * θ) +
        Real.sin (2 * θ) * (Real.cos θ - Real.sin θ) +
        Real.sqrt 2 * Real.sin (2 * θ) * Real.sin θ :=
      add_nonneg (add_nonneg (mul_nonneg hcs_nn hcos2_nn) (mul_nonneg hsin2_nn hcs_nn))
        (by positivity)
    have hlb := cliffordExtent_dual_lower_bound
      (pauliExp θ (pauliXAt (0 : Fin 1)) * pauliExp θ (pauliYAt 0) * pauliExp θ (pauliZAt 0))
      Wxyz hW
    rw [htr, Complex.norm_real, Real.norm_of_nonneg htot_nn] at hlb
    exact hlb

/-! ### 5. Unconditional Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Non-degenerate 2-qubit joint non-vacuity witness: there exists a 2-qubit, 2-gate
`DecomposedCircuit` of non-commuting non-Clifford Pauli exponentials
($U_0 = e^{i\frac{\pi}{8} Z_0}$, $U_1 = e^{i\frac{\pi}{8} X_0 Z_1}$) on an entangled stabilizer
initial state (Bell state obtained from `CHForm`), with strictly super-unit total $\ell^1$-norm
$1 < \|b\|_1$, unbiased Algorithm 1 expectation, and $O(n^2)$ CH-form amplitude evaluation. -/
theorem nondegenerate_circuit_joint_witness :
    ∃ (dc : DecomposedCircuit 2 2) (ch : CHForm 2),
      dc.init = ch.toState ∧
      IsStabilizerState dc.init ∧
      1 < dc.totalL1Norm ∧
      stateExpect dc.trajPMF dc.alg1Sample = dc.targetState ∧
      (∀ x : Fin 2 → ZMod 2, chAmplitude ch x = @inner ℂ _ _ (compBasis x) ch.toState) := by
  have hZ0 := isHermitianPauli_pauliZAt (0 : Fin 2)
  have hX0 := isHermitianPauli_pauliXAt (0 : Fin 2)
  have hZ1 := isHermitianPauli_pauliZAt (1 : Fin 2)
  have hcomm01 : Commute (pauliXAt (0 : Fin 2)) (pauliZAt 1) := by
    rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
    simp [pauliXAt_eq, pauliZAt_eq]
  have hX0Z1 : IsHermitianPauli (pauliXAt (0 : Fin 2) * pauliZAt 1) :=
    isHermitianPauli_mul_of_commute hX0 hZ1 hcomm01
  let θ : ℝ := Real.pi / 8
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < Real.pi / 4 := by dsimp [θ]; linarith [Real.pi_pos]
  let c0 : ℝ := Real.cos θ - Real.sin θ
  let c1 : ℝ := Real.sqrt 2 * Real.sin θ
  have hc0 : 0 < c0 := sub_pos.mpr (sin_lt_cos_of_lt_pi_div_four hθ0.le hθ1)
  have hc1 : 0 < c1 := mul_pos (Real.sqrt_pos.mpr (by norm_num))
    (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos]))
  have hsum_gt1 : 1 < c0 + c1 := by
    have := one_lt_one_gate_extent hθ0 hθ1
    dsimp [c0, c1]; linarith
  let mkDecomp : ∀ (P : PauliOp (Fin 2)) (hP : IsHermitianPauli P),
      CliffordDecomp 2 (pauliExp θ P) := fun P hP ↦
    ⟨2, fun j ↦ if j.val = 0 then (c0 : ℂ) else (c1 : ℂ),
      fun j ↦ if j.val = 0 then 1 else
        ⟨pauliExpUnitary (Real.pi / 4) P hP, pauliExp_quarterPi_mem_cliffordGroup P hP⟩,
      by rw [Fin.sum_univ_two]; simpa [c0, c1] using pauliExp_optimal_decomp θ hP⟩
  have hl1_eq : ∀ P hP, (mkDecomp P hP).l1Norm = c0 + c1 := fun P hP ↦ by
    simp [CliffordDecomp.l1Norm_eq, mkDecomp, Fin.sum_univ_two, Complex.norm_real,
      Real.norm_of_nonneg hc0.le, Real.norm_of_nonneg hc1.le]
  let P0 : PauliOp (Fin 2) := pauliZAt 0
  let P1 : PauliOp (Fin 2) := pauliXAt 0 * pauliZAt 1
  -- Build a non-trivial entangled 2-qubit CH-form via $\exp(i\frac{\pi}{4} X_0 Z_1) \ket{00}$:
  let ch : CHForm 2 := (updateCHByPauliExp (CHForm.zero 2) 1 P1).1
  have hch_eq : ch.toState =
      applyUnitary (pauliExpUnitary (Real.pi / 4) P1 hX0Z1) (zeroState 2) := by
    have hc := exponentialPauliUpdate_correct (CHForm.zero 2) 1 hX0Z1
    simp only [Int.cast_one, one_mul, CHForm.toState_zero] at hc
    rw [applyUnitary_eq_applyMatrix, coe_pauliExpUnitary]
    exact hc
  have hch_stab : IsStabilizerState ch.toState := by
    rw [hch_eq]
    exact (isStabilizerState_zeroState 2).apply_clifford
      ⟨pauliExpUnitary (Real.pi / 4) P1 hX0Z1, pauliExp_quarterPi_mem_cliffordGroup P1 hX0Z1⟩
  let gateFn : Fin 2 → QubitMatrix 2
    | ⟨0, _⟩ => pauliExp θ P0
    | ⟨1, _⟩ => pauliExp θ P1
  let decompFn : ∀ i : Fin 2, CliffordDecomp 2 (gateFn i)
    | ⟨0, _⟩ => mkDecomp P0 hZ0
    | ⟨1, _⟩ => mkDecomp P1 hX0Z1
  let dc : DecomposedCircuit 2 2 :=
    { gate := gateFn
      decomp := decompFn
      l1Pos := fun i ↦ by
        fin_cases i
        · simp [decompFn, hl1_eq]; linarith
        · simp [decompFn, hl1_eq]; linarith
      init := ch.toState
      norm_init := hch_stab.norm_eq_one }
  refine ⟨dc, ch, rfl, hch_stab, ?_, alg1_expectation_eq_target dc,
    fun x ↦ chAmplitude_eq_inner ch x⟩
  have htot : dc.totalL1Norm = (c0 + c1) * (c0 + c1) := by
    simp [DecomposedCircuit.totalL1Norm_eq, dc, decompFn, Fin.prod_univ_two, hl1_eq]
  rw [htot]
  nlinarith

/-- Non-degenerate 2-qubit, 2-step joint non-vacuity witness for `AdaptiveProtocol`:
there exists a 2-qubit, 2-step adaptive Monte Carlo protocol on an entangled stabilizer initial
state with strictly super-unit $\Delta$, satisfying $\Delta \le \|a\|_1$ and exact unbiasedness
$\mathbb{E}[\ket{z}] = \ket{\psi}$. -/
theorem nondegenerate_adaptiveProtocol_joint_witness :
    ∃ (ap : AdaptiveProtocol 2 2) (ch : CHForm 2),
      ap.initState = ch.toState ∧
      IsStabilizerState ch.toState ∧
      1 < ap.delta ∧
      ap.delta ≤ ap.nominalL1Norm ∧
      stateExpect ap.trajPMF ap.repairedSample = ap.targetState := by
  have hZ0 := isHermitianPauli_pauliZAt (0 : Fin 2)
  have hX0 := isHermitianPauli_pauliXAt (0 : Fin 2)
  have hZ1 := isHermitianPauli_pauliZAt (1 : Fin 2)
  have hcomm01 : Commute (pauliXAt (0 : Fin 2)) (pauliZAt 1) := by
    rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
    simp [pauliXAt_eq, pauliZAt_eq]
  have hX0Z1 : IsHermitianPauli (pauliXAt (0 : Fin 2) * pauliZAt 1) :=
    isHermitianPauli_mul_of_commute hX0 hZ1 hcomm01
  let θ : ℝ := Real.pi / 8
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < Real.pi / 4 := by dsimp [θ]; linarith [Real.pi_pos]
  let c0 : ℝ := Real.cos θ - Real.sin θ
  let c1 : ℝ := Real.sqrt 2 * Real.sin θ
  have hc0 : 0 < c0 := sub_pos.mpr (sin_lt_cos_of_lt_pi_div_four hθ0.le hθ1)
  have hc1 : 0 < c1 := mul_pos (Real.sqrt_pos.mpr (by norm_num))
    (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos]))
  have hsum_gt1 : 1 < c0 + c1 := by
    have := one_lt_one_gate_extent hθ0 hθ1
    dsimp [c0, c1]; linarith
  let mkDecomp : ∀ (P : PauliOp (Fin 2)) (hP : IsHermitianPauli P),
      CliffordDecomp 2 (pauliExp θ P) := fun P hP ↦
    ⟨2, fun j ↦ if j.val = 0 then (c0 : ℂ) else (c1 : ℂ),
      fun j ↦ if j.val = 0 then 1 else
        ⟨pauliExpUnitary (Real.pi / 4) P hP, pauliExp_quarterPi_mem_cliffordGroup P hP⟩,
      by rw [Fin.sum_univ_two]; simpa [c0, c1] using pauliExp_optimal_decomp θ hP⟩
  have hl1_eq : ∀ P hP, (mkDecomp P hP).l1Norm = c0 + c1 := fun P hP ↦ by
    simp [CliffordDecomp.l1Norm_eq, mkDecomp, Fin.sum_univ_two, Complex.norm_real,
      Real.norm_of_nonneg hc0.le, Real.norm_of_nonneg hc1.le]
  let P0 : PauliOp (Fin 2) := pauliZAt 0
  let P1 : PauliOp (Fin 2) := pauliXAt 0 * pauliZAt 1
  let ch : CHForm 2 := (updateCHByPauliExp (CHForm.zero 2) 1 P1).1
  have hch_eq : ch.toState =
      applyUnitary (pauliExpUnitary (Real.pi / 4) P1 hX0Z1) (zeroState 2) := by
    have hc := exponentialPauliUpdate_correct (CHForm.zero 2) 1 hX0Z1
    simp only [Int.cast_one, one_mul, CHForm.toState_zero] at hc
    rw [applyUnitary_eq_applyMatrix, coe_pauliExpUnitary]
    exact hc
  have hch_stab : IsStabilizerState ch.toState := by
    rw [hch_eq]
    exact (isStabilizerState_zeroState 2).apply_clifford
      ⟨pauliExpUnitary (Real.pi / 4) P1 hX0Z1, pauliExp_quarterPi_mem_cliffordGroup P1 hX0Z1⟩
  let mkStep : ∀ (P : PauliOp (Fin 2)) (hP : IsHermitianPauli P)
      (u : QubitState 2), ‖u‖ = 1 → AdaptiveStep 2 (pauliExp θ P) (c0 + c1) 2 u := fun P hP u hu ↦
    let d := mkDecomp P hP
    have hsum : ∑ l : Fin 2, ‖d.coeff l‖ = c0 + c1 := by
      simpa only [CliffordDecomp.l1Norm_eq, d, mkDecomp] using hl1_eq P hP
    { coeff := d.coeff
      nextState := fun l ↦ applyUnitary (d.gate l).1 u
      norm_next := fun l ↦ by rw [norm_applyUnitary, hu]
      eq_sum := by
        rw [congrArg (fun X ↦ applyMatrix X u) d.eq_sum, applyMatrix_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [applyMatrix_smul, applyUnitary_eq_applyMatrix]
      l1Pos := by rw [hsum]; linarith
      l1Le := hsum.le }
  let ap0 : AdaptiveProtocol 2 0 := .nil ch.toState hch_stab.norm_eq_one
  let ap1 : AdaptiveProtocol 2 1 :=
    .snoc ap0 (pauliExp θ P0) (c0 + c1) (by linarith) 2 (mkStep P0 hZ0)
  let ap2 : AdaptiveProtocol 2 2 :=
    .snoc ap1 (pauliExp θ P1) (c0 + c1) (by linarith) 2 (mkStep P1 hX0Z1)
  refine ⟨ap2, ch, by dsimp only [ap2, ap1, ap0]; simp only [AdaptiveProtocol.initState_snoc,
      AdaptiveProtocol.initState_nil], hch_stab, ?_, (alg2_repaired_delta_le ap2).2.2,
    alg2_repaired_expectation_eq_target ap2⟩
  let τ0 : ap0.Traj := ()
  let τ1 : ap1.Traj := (τ0, (0 : Fin 2))
  let τ2 : ap2.Traj := (τ1, (0 : Fin 2))
  have hle : ap2.trajL1Norm τ2 ≤ ap2.delta := (alg2_repaired_delta_le ap2).2.1 τ2
  have h0 : ap0.trajL1Norm τ0 = 1 := AdaptiveProtocol.trajL1Norm_nil _ _ τ0
  have h1 : ap1.trajL1Norm τ1 =
      ap0.trajL1Norm τ0 *
        (mkStep P0 hZ0 (ap0.trajUnitState τ0).1 (ap0.trajUnitState τ0).2).l1Norm :=
    AdaptiveProtocol.trajL1Norm_snoc ap0 _ _ _ _ _ τ1
  have h2 : ap2.trajL1Norm τ2 =
      ap1.trajL1Norm τ1 *
        (mkStep P1 hX0Z1 (ap1.trajUnitState τ1).1 (ap1.trajUnitState τ1).2).l1Norm :=
    AdaptiveProtocol.trajL1Norm_snoc ap1 _ _ _ _ _ τ2
  have hstep_norm : ∀ P hP u hu, (mkStep P hP u hu).l1Norm = c0 + c1 := fun P hP u hu ↦ by
    rw [AdaptiveStep.l1Norm_eq]
    simp [mkStep, mkDecomp, Fin.sum_univ_two, Complex.norm_real,
      Real.norm_of_nonneg hc0.le, Real.norm_of_nonneg hc1.le]
  rw [hstep_norm P0 hZ0 _ (ap0.trajUnitState τ0).2, h0, one_mul] at h1
  rw [hstep_norm P1 hX0Z1 _ (ap1.trajUnitState τ1).2, h1] at h2
  nlinarith

end Papers.arxiv_1902_02359
