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


public import Papers.arxiv_1902_02359.Recompilation

/-!
# Basic Properties of the Clifford Extent $\Omega(A)$ (`arXiv:1902.02359`)

This module develops the foundational properties of the Clifford extent $\Omega(A)$
(`main.tex:425-445`): existence of Clifford decompositions via the Pauli basis, dual lower-bound
certificates, exact Clifford invariance, scalar homogeneity, subadditivity, product
submultiplicativity (Eq. (17), `main.tex:428`), tensor
submultiplicativity (`main.tex:441`), and the open `TensorMultiplicativityConjecture`
(`main.tex:444`).
-/

public section

noncomputable section

open Complex Finset Matrix
open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_1902_02359

open InformationTheory.Coding

/-! ### 1. Basic Properties of the Clifford Extent $\Omega(A)$ (`main.tex:425-445`) -/

/-- Every $n$-qubit matrix admits a finite Clifford decomposition (via the Pauli basis). -/
theorem exists_cliffordDecomp {n : ℕ} (A : QubitMatrix n) : Nonempty (CliffordDecomp n A) := by
  classical
  let e : Fin (4 ^ n) ≃ (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
    (Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, prod_const, card_univ,
        Fintype.card_fin]
      rw [← mul_pow]; norm_num)).symm
  let P : Fin (4 ^ n) → PauliOp (Fin n) := fun j ↦ unsignedPauli (e j).1 (e j).2
  let c : Fin (4 ^ n) → ℂ := fun j ↦ ((2 : ℂ) ^ n)⁻¹ * ((P j).toMatrixᴴ * A).trace
  have hbasis : A = ∑ j : Fin (4 ^ n), c j • (P j).toMatrix := by
    -- Express `A` in the orthogonal Pauli basis by checking Hilbert-Schmidt inner products,
    -- or directly entrywise:
    ext u v
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, c, P, mul_assoc]
    rw [← Finset.mul_sum]
    have hsum : (∑ j : Fin (4 ^ n),
        ((unsignedPauli (e j).1 (e j).2).toMatrixᴴ * A).trace *
          (unsignedPauli (e j).1 (e j).2).toMatrix u v) = (2 : ℂ) ^ n * A u v := by
      rw [Fintype.sum_equiv e _
        (fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
          ((unsignedPauli p.1 p.2).toMatrixᴴ * A).trace * (unsignedPauli p.1 p.2).toMatrix u v)
        (fun _ ↦ rfl)]
      rw [Fintype.sum_prod_type]
      simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hswap : ∀ x : Fin n → ZMod 2,
          (∑ z : Fin n → ZMod 2,
            (∑ a : Fin n → ZMod 2, ∑ b : Fin n → ZMod 2,
              star ((unsignedPauli x z).toMatrix b a) * A b a) *
              (unsignedPauli x z).toMatrix u v) =
          ∑ a : Fin n → ZMod 2, ∑ b : Fin n → ZMod 2, A b a *
            ∑ z : Fin n → ZMod 2,
              star ((unsignedPauli x z).toMatrix b a) * (unsignedPauli x z).toMatrix u v := by
        intro x
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ by ring
      simp_rw [hswap]
      rw [Finset.sum_comm]
      calc
        ∑ a : Fin n → ZMod 2, ∑ x : Fin n → ZMod 2, ∑ b : Fin n → ZMod 2, A b a *
            ∑ z : Fin n → ZMod 2,
              star ((unsignedPauli x z).toMatrix b a) * (unsignedPauli x z).toMatrix u v
            = ∑ a : Fin n → ZMod 2, ∑ b : Fin n → ZMod 2, A b a *
                ∑ x : Fin n → ZMod 2, ∑ z : Fin n → ZMod 2,
                  star ((unsignedPauli x z).toMatrix b a) * (unsignedPauli x z).toMatrix u v := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ ↦ by rw [Finset.mul_sum]
        _ = (2 : ℂ) ^ n * A u v := by
              have hinner : ∀ a b : Fin n → ZMod 2,
                  (∑ x : Fin n → ZMod 2, ∑ z : Fin n → ZMod 2,
                    star ((unsignedPauli x z).toMatrix b a) * (unsignedPauli x z).toMatrix u v) =
                  if b = u ∧ a = v then (2 : ℂ) ^ n else 0 := by
                intro a b
                have hxterm : ∀ x z : Fin n → ZMod 2,
                    star ((unsignedPauli x z).toMatrix b a) * (unsignedPauli x z).toMatrix u v =
                    (if b = a + x ∧ u = v + x then
                      ∏ q : Fin n, (-1 : ℂ) ^ (z q * (a q + v q)).val
                    else 0) := by
                  intro x z
                  simp only [PauliOp.toMatrix_apply, unsignedPauli_xVec, unsignedPauli_zVec]
                  by_cases hba : b = a + x
                  · by_cases huv : u = v + x
                    · simp only [hba, huv, and_self, ↓reduceIte]
                      set ph : ℕ := (unsignedPauli x z).phase.val
                      have hstarI : star ((Complex.I : ℂ) ^ ph) * (Complex.I : ℂ) ^ ph = 1 := by
                        rw [Complex.star_def, mul_comm, Complex.mul_conj']
                        have : ‖(Complex.I : ℂ) ^ ph‖ = 1 := by simp
                        rw [this]; norm_num
                      have hstarProd : ∀ q : Fin n,
                          star ((-1 : ℂ) ^ (z q * a q).val) = (-1 : ℂ) ^ (z q * a q).val :=
                            fun q ↦ by
                        rw [star_pow, star_neg, star_one]
                      rw [star_mul, star_prod]
                      simp_rw [hstarProd]
                      calc
                        (∏ q, (-1 : ℂ) ^ (z q * a q).val) * star ((Complex.I : ℂ) ^ ph) *
                            ((Complex.I : ℂ) ^ ph * ∏ q, (-1 : ℂ) ^ (z q * v q).val)
                            = (star ((Complex.I : ℂ) ^ ph) * (Complex.I : ℂ) ^ ph) *
                              ∏ q, ((-1 : ℂ) ^ (z q * a q).val * (-1 : ℂ) ^ (z q * v q).val) := by
                                rw [Finset.prod_mul_distrib]; ring
                        _ = ∏ q, (-1 : ℂ) ^ (z q * (a q + v q)).val := by
                              rw [hstarI, one_mul]
                              refine Finset.prod_congr rfl fun q _ ↦ ?_
                              have hz2 : ∀ c d : ZMod 2,
                                  (-1 : ℂ) ^ c.val * (-1 : ℂ) ^ d.val = (-1 : ℂ) ^ (c + d).val :=
                                fun c d ↦ by
                                  have hc : c = 0 ∨ c = 1 :=
                                    (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) c
                                  have hd : d = 0 ∨ d = 1 :=
                                    (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) d
                                  have hv1 : (1 : ZMod 2).val = 1 := rfl
                                  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
                                    simp [hv1, (by decide : (1 : ZMod 2) + 1 = 0)]
                              rw [hz2, mul_add]
                    · simp [hba, huv]
                  · simp [hba]
                simp_rw [hxterm]
                have hchar : ∀ w : Fin n → ZMod 2,
                    (∑ z : Fin n → ZMod 2, ∏ q : Fin n, (-1 : ℂ) ^ (z q * w q).val) =
                    if w = 0 then (2 : ℂ) ^ n else 0 := by
                  intro w
                  have hprod_sum : (∑ z : Fin n → ZMod 2, ∏ q : Fin n, (-1 : ℂ) ^ (z q * w q).val) =
                      ∏ q : Fin n, ∑ b : ZMod 2, (-1 : ℂ) ^ (b * w q).val := by
                    exact (Fintype.prod_sum (fun q b ↦ (-1 : ℂ) ^ (b * w q).val)).symm
                  rw [hprod_sum]
                  by_cases hw : w = 0
                  · subst hw
                    simp only [Pi.zero_apply, mul_zero, ZMod.val_zero, pow_zero, Finset.sum_const,
                      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, Finset.prod_const,
                      Fintype.card_fin, ↓reduceIte]
                    norm_cast
                  · obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hw
                    simp only [hw, ↓reduceIte]
                    refine Finset.prod_eq_zero (Finset.mem_univ q₀) ?_
                    have h1 : w q₀ = 1 := by
                      have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
                      exact this _ hq₀
                    rw [h1]
                    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
                    rw [huniv, Finset.sum_pair (by decide)]
                    have hv1 : (1 : ZMod 2).val = 1 := rfl
                    simp [hv1]
                by_cases hav : a = v
                · subst a
                  have h2 : ∀ t : ZMod 2, t + t = 0 := by decide
                  by_cases hbu : b = u
                  · subst b
                    simp only [and_self, ↓reduceIte]
                    rw [Finset.sum_eq_single (u + v)]
                    · have heq : u = v + (u + v) := funext fun q ↦ by
                        simp only [Pi.add_apply]
                        calc u q = u q + (v q + v q) := by rw [h2, add_zero]
                          _ = v q + (u q + v q) := by ring
                      have hv0 : v + v = 0 := funext fun q ↦ h2 (v q)
                      simp only [← heq, ↓reduceIte]
                      simpa [hv0] using hchar (v + v)
                    · intro x _ hne
                      have hn' : u ≠ v + x := fun h ↦ hne (funext fun q ↦ by
                        have hq := congrFun h q
                        simp only [Pi.add_apply] at hq ⊢
                        calc x q = (v q + v q) + x q := by rw [h2, zero_add]
                          _ = v q + (v q + x q) := by rw [add_assoc]
                          _ = u q + v q := by rw [← hq, add_comm])
                      simp [hn']
                    · intro h; exact (h (Finset.mem_univ _)).elim
                  · simp only [hbu, false_and, ↓reduceIte]
                    refine Finset.sum_eq_zero fun x _ ↦ ?_
                    have hn : ¬ (b = v + x ∧ u = v + x) := fun h ↦ hbu (h.1.trans h.2.symm)
                    simp [hn]
                · simp only [hav, and_false, ↓reduceIte]
                  refine Finset.sum_eq_zero fun x _ ↦ ?_
                  by_cases hcond : b = a + x ∧ u = v + x
                  · simp only [hcond]
                    have hne0 : a + v ≠ 0 := fun h ↦ hav (funext fun q ↦ by
                      have hq := congrFun h q
                      simp only [Pi.add_apply, Pi.zero_apply] at hq
                      have h2 : v q + v q = 0 := (by decide : ∀ t : ZMod 2, t + t = 0) _
                      calc a q = (a q + v q) + v q := by rw [add_assoc, h2, add_zero]
                        _ = v q := by rw [hq, zero_add])
                    simpa [hne0] using hchar (a + v)
                  · simp [hcond]
              simp_rw [hinner]
              rw [Finset.sum_eq_single v]
              · rw [Finset.sum_eq_single u]
                · simp [mul_comm]
                · intro b _ hbu; simp [hbu]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro a _ hav
                refine Finset.sum_eq_zero fun b _ ↦ by simp [hav]
              · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
  exact ⟨⟨4 ^ n, c, fun j ↦ ⟨pauliUnitary (P j), pauliUnitary_mem_cliffordGroup (P j)⟩,
    by simpa [coe_pauliUnitary] using hbasis⟩⟩

theorem cliffordExtent_bddBelow {n : ℕ} (A : QubitMatrix n) :
    BddBelow {r : ℝ | ∃ d : CliffordDecomp n A, d.l1Norm = r} :=
  ⟨0, by rintro r ⟨d, rfl⟩; exact d.l1Norm_nonneg⟩

theorem cliffordExtent_nonempty {n : ℕ} (A : QubitMatrix n) :
    {r : ℝ | ∃ d : CliffordDecomp n A, d.l1Norm = r}.Nonempty := by
  obtain ⟨d⟩ := exists_cliffordDecomp A
  exact ⟨d.l1Norm, d, rfl⟩

/-- Any concrete Clifford decomposition upper-bounds $\Omega(A)$. -/
theorem cliffordExtent_le {n : ℕ} {A : QubitMatrix n} (d : CliffordDecomp n A) :
    cliffordExtent n A ≤ d.l1Norm := by
  rw [cliffordExtent_eq]
  exact csInf_le (cliffordExtent_bddBelow A) ⟨d, rfl⟩

theorem cliffordExtent_nonneg {n : ℕ} (A : QubitMatrix n) : 0 ≤ cliffordExtent n A := by
  rw [cliffordExtent_eq]
  exact le_csInf (cliffordExtent_nonempty A) (by rintro r ⟨d, rfl⟩; exact d.l1Norm_nonneg)

theorem cliffordExtent_zero (n : ℕ) : cliffordExtent n (0 : QubitMatrix n) = 0 := by
  refine le_antisymm ?_ (cliffordExtent_nonneg 0)
  let d : CliffordDecomp n (0 : QubitMatrix n) :=
    ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  simpa [CliffordDecomp.l1Norm_eq, d] using cliffordExtent_le d

/-- **Dual certificate lower bound**: if a witness matrix $W$ satisfies
$|\mathrm{Tr}(W^\dagger C)| \le 1$ for every Clifford $C \in \mathcal{C}_n$, then
$|\mathrm{Tr}(W^\dagger A)| \le \Omega(A)$. -/
theorem cliffordExtent_dual_lower_bound {n : ℕ} (A W : QubitMatrix n)
    (hW : ∀ C : CliffordGroup n, ‖(Wᴴ * (C.1 : QubitMatrix n)).trace‖ ≤ 1) :
    ‖(Wᴴ * A).trace‖ ≤ cliffordExtent n A := by
  rw [cliffordExtent_eq]
  refine le_csInf (cliffordExtent_nonempty A) ?_
  rintro r ⟨d, rfl⟩
  conv_lhs => rw [d.eq_sum]
  rw [Matrix.mul_sum, Matrix.trace_sum]
  calc
    ‖∑ j : Fin d.terms, (Wᴴ * (d.coeff j • (d.gate j : QubitMatrix n))).trace‖
        ≤ ∑ j : Fin d.terms, ‖(Wᴴ * (d.coeff j • (d.gate j : QubitMatrix n))).trace‖ :=
          norm_sum_le _ _
    _ = ∑ j : Fin d.terms, ‖d.coeff j‖ * ‖(Wᴴ * ((d.gate j).1 : QubitMatrix n)).trace‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul]
    _ ≤ ∑ j : Fin d.terms, ‖d.coeff j‖ * 1 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hW (d.gate j)) (norm_nonneg _)
    _ = d.l1Norm := by simp [CliffordDecomp.l1Norm_eq]

/-- Trace Cauchy–Schwarz bound for unitary matrices: $|\mathrm{Tr}(U^\dagger V)| \le 2^n$. -/
theorem norm_trace_unitary_conjTranspose_mul_le {n : ℕ} (U V : QubitUnitary n) :
    ‖((U : QubitMatrix n)ᴴ * (V : QubitMatrix n)).trace‖ ≤ (2 : ℝ) ^ n := by
  have htr_le : ∀ W : QubitUnitary n, ‖(W : QubitMatrix n).trace‖ ≤ (2 : ℝ) ^ n := by
    intro W
    have hdiag : ∀ u : Fin n → ZMod 2, ‖(W : QubitMatrix n) u u‖ ≤ 1 := by
      intro u
      have hcol : ∑ v : Fin n → ZMod 2, ‖(W : QubitMatrix n) v u‖ ^ 2 = 1 := by
        have huu := congrFun (congrFun (unitary_conjTranspose_mul W) u) u
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at huu
        have hre := congrArg Complex.re huu
        rw [Complex.re_sum, Complex.one_re] at hre
        rw [← hre]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hterm : ‖(W : QubitMatrix n) u u‖ ^ 2 ≤ 1 := by
        rw [← hcol]
        exact Finset.single_le_sum (f := fun v ↦ ‖(W : QubitMatrix n) v u‖ ^ 2)
          (fun v _ ↦ sq_nonneg _) (Finset.mem_univ u)
      nlinarith [norm_nonneg ((W : QubitMatrix n) u u)]
    calc
      ‖(W : QubitMatrix n).trace‖
          = ‖∑ u : Fin n → ZMod 2, (W : QubitMatrix n) u u‖ := rfl
      _ ≤ ∑ u : Fin n → ZMod 2, ‖(W : QubitMatrix n) u u‖ := norm_sum_le _ _
      _ ≤ ∑ _u : Fin n → ZMod 2, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ hdiag u
      _ = (2 : ℝ) ^ n := by
            simp [ZMod.card, Fintype.card_fin]
  have hmul := htr_le (U⁻¹ * V)
  simpa [Submonoid.coe_mul, coe_unitary_inv, Matrix.star_eq_conjTranspose] using hmul

/-- Every Clifford unitary $C \in \mathcal{C}_n$ has exact Clifford extent $\Omega(C) = 1$. -/
theorem cliffordExtent_clifford_eq_one {n : ℕ} (C : CliffordGroup n) :
    cliffordExtent n (C.1 : QubitMatrix n) = 1 := by
  refine le_antisymm ?_ ?_
  · let d : CliffordDecomp n (C.1 : QubitMatrix n) :=
      ⟨1, fun _ ↦ 1, fun _ ↦ C, by simp⟩
    simpa [CliffordDecomp.l1Norm_eq, d] using cliffordExtent_le d
  · let W : QubitMatrix n := (((2 : ℂ) ^ n)⁻¹) • (C.1 : QubitMatrix n)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hW : ∀ D : CliffordGroup n, ‖(Wᴴ * (D.1 : QubitMatrix n)).trace‖ ≤ 1 := by
      intro D
      have hstar : star (((2 : ℂ) ^ n)⁻¹) = (((2 : ℂ) ^ n)⁻¹) := by simp
      simp only [W, Matrix.conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
      rw [inv_mul_le_iff₀ h2pos, mul_one]
      exact norm_trace_unitary_conjTranspose_mul_le C.1 D.1
    have hlow := cliffordExtent_dual_lower_bound (C.1 : QubitMatrix n) W hW
    have htr : ‖(Wᴴ * (C.1 : QubitMatrix n)).trace‖ = 1 := by
      have hstar : star (((2 : ℂ) ^ n)⁻¹) = (((2 : ℂ) ^ n)⁻¹) := by simp
      simp only [W, Matrix.conjTranspose_smul, hstar, Matrix.smul_mul, unitary_conjTranspose_mul,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        smul_eq_mul]
      have hne : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      have hcast : ((2 ^ n : ℕ) : ℂ) = (2 : ℂ) ^ n := by norm_cast
      rw [hcast, inv_mul_cancel₀ hne, norm_one]
    linarith

/-- Left multiplication by a Clifford unitary preserves $\Omega$. -/
theorem cliffordExtent_mul_clifford_left {n : ℕ} (C : CliffordGroup n) (A : QubitMatrix n) :
    cliffordExtent n ((C.1 : QubitMatrix n) * A) = cliffordExtent n A := by
  have hle : ∀ (U : CliffordGroup n) (M : QubitMatrix n),
      cliffordExtent n ((U.1 : QubitMatrix n) * M) ≤ cliffordExtent n M := by
    intro U M
    rw [cliffordExtent_eq n M]
    refine le_csInf (cliffordExtent_nonempty M) ?_
    rintro r ⟨d, rfl⟩
    let d' : CliffordDecomp n ((U.1 : QubitMatrix n) * M) :=
      ⟨d.terms, d.coeff, fun j ↦ U * d.gate j, by
        conv_lhs => rw [d.eq_sum]
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by
          simp only [Matrix.mul_smul, Subgroup.coe_mul, Submonoid.coe_mul]⟩
    exact (cliffordExtent_le d').trans_eq (by simp [CliffordDecomp.l1Norm_eq, d'])
  refine le_antisymm (hle C A) ?_
  have h := hle C⁻¹ ((C.1 : QubitMatrix n) * A)
  have heq : ((C⁻¹).1 : QubitMatrix n) * ((C.1 : QubitMatrix n) * A) = A := by
    rw [← Matrix.mul_assoc, Subgroup.coe_inv, coe_unitary_inv, unitary_conjTranspose_mul,
      Matrix.one_mul]
  rwa [heq] at h

/-- Right multiplication by a Clifford unitary preserves $\Omega$. -/
theorem cliffordExtent_mul_clifford_right {n : ℕ} (A : QubitMatrix n) (C : CliffordGroup n) :
    cliffordExtent n (A * (C.1 : QubitMatrix n)) = cliffordExtent n A := by
  have hle : ∀ (M : QubitMatrix n) (U : CliffordGroup n),
      cliffordExtent n (M * (U.1 : QubitMatrix n)) ≤ cliffordExtent n M := by
    intro M U
    rw [cliffordExtent_eq n M]
    refine le_csInf (cliffordExtent_nonempty M) ?_
    rintro r ⟨d, rfl⟩
    let d' : CliffordDecomp n (M * (U.1 : QubitMatrix n)) :=
      ⟨d.terms, d.coeff, fun j ↦ d.gate j * U, by
        conv_lhs => rw [d.eq_sum]
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by
          simp only [Matrix.smul_mul, Subgroup.coe_mul, Submonoid.coe_mul]⟩
    exact (cliffordExtent_le d').trans_eq (by simp [CliffordDecomp.l1Norm_eq, d'])
  refine le_antisymm (hle A C) ?_
  have h := hle (A * (C.1 : QubitMatrix n)) C⁻¹
  have heq : A * (C.1 : QubitMatrix n) * ((C⁻¹).1 : QubitMatrix n) = A := by
    rw [Matrix.mul_assoc, Subgroup.coe_inv, coe_unitary_inv, unitary_mul_conjTranspose,
      Matrix.mul_one]
  rwa [heq] at h

/-- Conjugation by a Clifford unitary preserves $\Omega$ (`main.tex:493`). -/
theorem cliffordExtent_conj_clifford {n : ℕ} (C : CliffordGroup n) (A : QubitMatrix n) :
    cliffordExtent n ((C.1 : QubitMatrix n) * A * (C.1 : QubitMatrix n)ᴴ) =
      cliffordExtent n A := by
  have hinv : (C.1 : QubitMatrix n)ᴴ = ((C⁻¹).1 : QubitMatrix n) := by
    rw [Subgroup.coe_inv, coe_unitary_inv]
  rw [hinv, cliffordExtent_mul_clifford_right, cliffordExtent_mul_clifford_left]

/-- Scalar homogeneity $\Omega(c A) = |c| \Omega(A)$. -/
theorem cliffordExtent_smul {n : ℕ} (c : ℂ) (A : QubitMatrix n) :
    cliffordExtent n (c • A) = ‖c‖ * cliffordExtent n A := by
  by_cases hc : c = 0
  · subst hc; simp [cliffordExtent_zero]
  · have hle : ∀ (z : ℂ) (M : QubitMatrix n),
        cliffordExtent n (z • M) ≤ ‖z‖ * cliffordExtent n M := by
      intro z M
      by_cases hz : z = 0
      · subst hz; simp [cliffordExtent_zero]
      · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        rw [← div_le_iff₀' hzpos, cliffordExtent_eq n M]
        refine le_csInf (cliffordExtent_nonempty M) ?_
        rintro r ⟨d, rfl⟩
        rw [div_le_iff₀' hzpos]
        let d' : CliffordDecomp n (z • M) :=
          ⟨d.terms, fun j ↦ z * d.coeff j, d.gate, by
            conv_lhs => rw [d.eq_sum]
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]⟩
        calc cliffordExtent n (z • M) ≤ d'.l1Norm := cliffordExtent_le d'
          _ = ‖z‖ * d.l1Norm := by
                simp only [CliffordDecomp.l1Norm_eq, d', norm_mul, ← Finset.mul_sum]
    refine le_antisymm (hle c A) ?_
    have h1 := hle c⁻¹ (c • A)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h1
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    exact (le_inv_mul_iff₀ hcpos).mp h1

/-- Triangle inequality (subadditivity) $\Omega(A + B) \le \Omega(A) + \Omega(B)$. -/
theorem cliffordExtent_add_le {n : ℕ} (A B : QubitMatrix n) :
    cliffordExtent n (A + B) ≤ cliffordExtent n A + cliffordExtent n B := by
  have h1 : ∀ dA : CliffordDecomp n A,
      cliffordExtent n (A + B) - dA.l1Norm ≤ cliffordExtent n B := by
    intro dA
    rw [cliffordExtent_eq n B]
    refine le_csInf (cliffordExtent_nonempty B) ?_
    rintro rB ⟨dB, rfl⟩
    let d : CliffordDecomp n (A + B) :=
      ⟨dA.terms + dB.terms,
        Fin.addCases dA.coeff dB.coeff,
        Fin.addCases dA.gate dB.gate, by
          rw [Fin.sum_univ_add]
          conv_lhs => rw [dA.eq_sum, dB.eq_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by simp⟩
    have hle := cliffordExtent_le d
    have hnorm : d.l1Norm = dA.l1Norm + dB.l1Norm := by
      simp only [CliffordDecomp.l1Norm_eq, d, Fin.sum_univ_add, Fin.addCases_left,
        Fin.addCases_right]
    linarith
  have h2 : cliffordExtent n (A + B) - cliffordExtent n B ≤ cliffordExtent n A := by
    rw [cliffordExtent_eq n A]
    refine le_csInf (cliffordExtent_nonempty A) ?_
    rintro rA ⟨dA, rfl⟩
    linarith [h1 dA]
  linarith

/-- Eq. (17) (`main.tex:428`):
$\Omega(AB) \le \Omega(A) \Omega(B)$. -/
theorem cliffordExtent_mul_le {n : ℕ} (A B : QubitMatrix n) :
    cliffordExtent n (A * B) ≤ cliffordExtent n A * cliffordExtent n B := by
  have hpair : ∀ (dA : CliffordDecomp n A) (dB : CliffordDecomp n B),
      cliffordExtent n (A * B) ≤ dA.l1Norm * dB.l1Norm := by
    intro dA dB
    let e : Fin (dA.terms * dB.terms) ≃ Fin dA.terms × Fin dB.terms := finProdFinEquiv.symm
    let d : CliffordDecomp n (A * B) :=
      ⟨dA.terms * dB.terms,
        fun t ↦ dA.coeff (e t).1 * dB.coeff (e t).2,
        fun t ↦ dA.gate (e t).1 * dB.gate (e t).2, by
          rw [Fintype.sum_equiv e _
            (fun p : Fin dA.terms × Fin dB.terms ↦
              (dA.coeff p.1 * dB.coeff p.2) • ((dA.gate p.1 * dB.gate p.2 : CliffordGroup n).1 :
                QubitMatrix n))
            (fun _ ↦ rfl), Fintype.sum_prod_type]
          conv_lhs => rw [dA.eq_sum, dB.eq_sum]
          rw [Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Subgroup.coe_mul, Submonoid.coe_mul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, mul_comm (dB.coeff j)]⟩
    have hnorm : d.l1Norm = dA.l1Norm * dB.l1Norm := by
      simp only [CliffordDecomp.l1Norm_eq]
      rw [Fintype.sum_equiv e _
        (fun p : Fin dA.terms × Fin dB.terms ↦ ‖dA.coeff p.1‖ * ‖dB.coeff p.2‖)
        (fun t ↦ by simp [d]), Fintype.sum_prod_type, Finset.sum_mul_sum]
    rw [← hnorm]
    exact cliffordExtent_le d
  by_cases hA0 : cliffordExtent n A = 0
  · obtain ⟨dB⟩ := exists_cliffordDecomp B
    have h0 : cliffordExtent n (A * B) ≤ 0 := by
      by_cases hB0 : dB.l1Norm = 0
      · have := hpair (exists_cliffordDecomp A).some dB; rw [hB0, mul_zero] at this; exact this
      · have hBpos : 0 < dB.l1Norm := lt_of_le_of_ne dB.l1Norm_nonneg (Ne.symm hB0)
        have hdiv : cliffordExtent n (A * B) / dB.l1Norm ≤ cliffordExtent n A := by
          rw [cliffordExtent_eq n A]
          refine le_csInf (cliffordExtent_nonempty A) ?_
          rintro rA ⟨dA, rfl⟩
          exact (div_le_iff₀ hBpos).mpr (hpair dA dB)
        rw [hA0, div_le_iff₀ hBpos, zero_mul] at hdiv
        exact hdiv
    rw [hA0, zero_mul]; exact h0
  · have hApos : 0 < cliffordExtent n A :=
      lt_of_le_of_ne (cliffordExtent_nonneg A) (Ne.symm hA0)
    have h1 : ∀ dB : CliffordDecomp n B,
        cliffordExtent n (A * B) ≤ cliffordExtent n A * dB.l1Norm := by
      intro dB
      by_cases hB0 : dB.l1Norm = 0
      · have := hpair (exists_cliffordDecomp A).some dB
        rw [hB0, mul_zero] at this ⊢; exact this
      · have hBpos : 0 < dB.l1Norm := lt_of_le_of_ne dB.l1Norm_nonneg (Ne.symm hB0)
        rw [← div_le_iff₀ hBpos, cliffordExtent_eq n A]
        refine le_csInf (cliffordExtent_nonempty A) ?_
        rintro rA ⟨dA, rfl⟩
        exact (div_le_iff₀ hBpos).mpr (hpair dA dB)
    rw [← div_le_iff₀' hApos, cliffordExtent_eq n B]
    refine le_csInf (cliffordExtent_nonempty B) ?_
    rintro rB ⟨dB, rfl⟩
    exact (div_le_iff₀' hApos).mpr (h1 dB)

/-- Eq. (`main.tex:441`): submultiplicativity under tensor product,
$\Omega(A \otimes B) \le \Omega(A) \Omega(B)$. -/
theorem cliffordExtent_kron_le {m k : ℕ} (A : QubitMatrix m) (B : QubitMatrix k) :
    cliffordExtent (m + k) (qubitKron A B) ≤ cliffordExtent m A * cliffordExtent k B := by
  have hpair : ∀ (dA : CliffordDecomp m A) (dB : CliffordDecomp k B),
      cliffordExtent (m + k) (qubitKron A B) ≤ dA.l1Norm * dB.l1Norm := by
    intro dA dB
    let e : Fin (dA.terms * dB.terms) ≃ Fin dA.terms × Fin dB.terms := finProdFinEquiv.symm
    let d : CliffordDecomp (m + k) (qubitKron A B) :=
      ⟨dA.terms * dB.terms,
        fun t ↦ dA.coeff (e t).1 * dB.coeff (e t).2,
        fun t ↦ ⟨unitaryKron (dA.gate (e t).1).1 (dB.gate (e t).2).1,
          unitaryKron_mem_cliffordGroup (dA.gate (e t).1) (dB.gate (e t).2)⟩, by
          simp only [coe_unitaryKron]
          rw [Fintype.sum_equiv e _
            (fun p : Fin dA.terms × Fin dB.terms ↦
              (dA.coeff p.1 * dB.coeff p.2) •
                qubitKron ((dA.gate p.1).1 : QubitMatrix m) ((dB.gate p.2).1 : QubitMatrix k))
            (fun _ ↦ rfl), Fintype.sum_prod_type]
          conv_lhs => rw [dA.eq_sum, dB.eq_sum]
          ext u v
          simp only [qubitKron_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring⟩
    have hnorm : d.l1Norm = dA.l1Norm * dB.l1Norm := by
      simp only [CliffordDecomp.l1Norm_eq]
      rw [Fintype.sum_equiv e _
        (fun p : Fin dA.terms × Fin dB.terms ↦ ‖dA.coeff p.1‖ * ‖dB.coeff p.2‖)
        (fun t ↦ by simp [d]), Fintype.sum_prod_type, Finset.sum_mul_sum]
    rw [← hnorm]
    exact cliffordExtent_le d
  by_cases hA0 : cliffordExtent m A = 0
  · obtain ⟨dB⟩ := exists_cliffordDecomp B
    have h0 : cliffordExtent (m + k) (qubitKron A B) ≤ 0 := by
      by_cases hB0 : dB.l1Norm = 0
      · have := hpair (exists_cliffordDecomp A).some dB; rw [hB0, mul_zero] at this; exact this
      · have hBpos : 0 < dB.l1Norm := lt_of_le_of_ne dB.l1Norm_nonneg (Ne.symm hB0)
        have hdiv : cliffordExtent (m + k) (qubitKron A B) / dB.l1Norm ≤ cliffordExtent m A := by
          rw [cliffordExtent_eq m A]
          refine le_csInf (cliffordExtent_nonempty A) ?_
          rintro rA ⟨dA, rfl⟩
          exact (div_le_iff₀ hBpos).mpr (hpair dA dB)
        rw [hA0, div_le_iff₀ hBpos, zero_mul] at hdiv
        exact hdiv
    rw [hA0, zero_mul]; exact h0
  · have hApos : 0 < cliffordExtent m A :=
      lt_of_le_of_ne (cliffordExtent_nonneg A) (Ne.symm hA0)
    have h1 : ∀ dB : CliffordDecomp k B,
        cliffordExtent (m + k) (qubitKron A B) ≤ cliffordExtent m A * dB.l1Norm := by
      intro dB
      by_cases hB0 : dB.l1Norm = 0
      · have := hpair (exists_cliffordDecomp A).some dB
        rw [hB0, mul_zero] at this ⊢; exact this
      · have hBpos : 0 < dB.l1Norm := lt_of_le_of_ne dB.l1Norm_nonneg (Ne.symm hB0)
        rw [← div_le_iff₀ hBpos, cliffordExtent_eq m A]
        refine le_csInf (cliffordExtent_nonempty A) ?_
        rintro rA ⟨dA, rfl⟩
        exact (div_le_iff₀ hBpos).mpr (hpair dA dB)
    rw [← div_le_iff₀' hApos, cliffordExtent_eq k B]
    refine le_csInf (cliffordExtent_nonempty B) ?_
    rintro rB ⟨dB, rfl⟩
    exact (div_le_iff₀' hApos).mpr (h1 dB)

/-- Open conjecture (`main.tex:443-444`): $\Omega$ is multiplicative under tensor products of
1- and 2-qubit unitaries. Stated strictly as a `Prop` definition (not an axiom). -/
def TensorMultiplicativityConjecture : Prop :=
  ∀ (m k : ℕ), m ≤ 2 → k ≤ 2 →
    ∀ (U : QubitUnitary m) (V : QubitUnitary k),
      cliffordExtent (m + k) (qubitKron U.1 V.1) =
        cliffordExtent m U.1 * cliffordExtent k V.1


end Papers.arxiv_1902_02359
