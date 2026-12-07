module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heike Faßbender, Martin Halwaß, "A note on
   the singular value decomposition of (skew-)involutory and (skew-)coninvolutory matrices",
   arXiv:1905.11106, https://arxiv.org/abs/1905.11106. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1905_11106.Coninvolutory
public import Papers.arxiv_1905_11106.SkewConinvolutory
public import Papers.arxiv_1905_11106.HornSergeichukSquare
public import Papers.arxiv_1905_11106.HornSergeichukConjBlocks

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Normal
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Horn–Sergeichuk Canonical Form under Unitary Congruence: Uniqueness & Specializations

Uniqueness for Theorem 9 (Section 4 lines 824–825), coninvolutory
specialization (Section 4 lines 827–831), skew-coninvolutory specialization (Section 5 lines
893–894), and concrete non-normal non-vacuity witnesses, from Heike Faßbender and Martin Halwaß,
*"A note on the singular value decomposition of (skew-)involutory and (skew-)coninvolutory
matrices"* (`arXiv:1905.11106v2`), formalized under standard Lean axioms (with canonical
direct-sum carrier Eq. (4.3), classification theorem, and block-swap symmetry re-exported
from `HornSergeichukConjBlocks`).

## Main declarations

- **Uniqueness (Theorem 9, lines 824–825)**:
  `HSConjTwoBlockEquiv` (`_def`, `_iff`, `.refl`, `.symm`, `.trans`) and
  `hsConjCanonical_unique_of_isUnitarilyCongruent`.
- **Coninvolutory specialization (Section 4 lines 827–831)**:
  `hsConjCanonical_isConinvolutory_iff`, `IsConinvolutory.hsConjCanonical_params`,
  `IsConinvolutory.hsConjCanonical_norm_params`, `hsTwoBlock_coninvolutory_svd`,
  `hsTwoBlock_coninvolutory_isConsimilar_one`, `IsConinvolutory.hsConjCanonical_svd_and_triplets`,
  `IsConinvolutory.hsConjCanonical_isConsimilar_one`, and
  `IsConinvolutory.hsConjCanonical_param_comparison`.
- **Skew-coninvolutory specialization (Section 5 lines 893–894)**:
  `hsConjCanonical_isSkewConinvolutory_iff`, `IsSkewConinvolutory.hsConjCanonical_params`,
  `IsSkewConinvolutory.hsConjCanonical_norm_params`, `hsTwoBlock_skewConinvolutory_svd`,
  `hsTwoBlock_skewConinvolutory_isConsimilar_J`,
  `IsSkewConinvolutory.hsConjCanonical_svd_and_triplets`,
  `IsSkewConinvolutory.hsConjCanonical_isConsimilar_neg_J`, and
  `IsSkewConinvolutory.hsConjCanonical_param_comparison`.
- **Non-vacuity witnesses**:
  `hsConjWitness5` (`5 × 5` non-normal matrix with normal `A.map star * A` realizing `n₁ = 1`,
  `n₂ = 2`), `hsConinvolWitness4` (`4 × 4` non-normal coninvolutory matrix in Eq. (4.3)
  form), and `hsSkewConinvolWitness4` (`4 × 4` non-normal skew-coninvolutory matrix in
  Eq. (4.3) form).

## Source correspondence

- `svd_invol_matrices_rev1.tex` (`arXiv:1905.11106v2`), Section 4
  lines 818–831 (Theorem 9, Eq. (4.3), coninvolutory specialization)
  and Section 5 lines 893–894 (skew-coninvolutory specialization).
-/

public section

namespace Papers.arxiv_1905_11106

open Matrix
open scoped ComplexOrder InnerProductSpace

section Helpers

private lemma unitary_mul_conj {n : Type*} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := mem_unitaryGroup_iff.mp U.property
private lemma unitary_conj_mul {n : Type*} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := mem_unitaryGroup_iff'.mp U.property
private lemma map_conj_mul {m k n : Type*} [Fintype k] (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
  ext i j; simp [Matrix.mul_apply]
private lemma conjTranspose_map_conj {m n : Type*} (A : Matrix m n ℂ) :
    Aᴴ.map (starRingEnd ℂ) = Aᵀ := by ext i j; simp [conjTranspose_apply]
private lemma map_conj_conjTranspose {m n : Type*} (A : Matrix m n ℂ) :
    (A.map (starRingEnd ℂ))ᴴ = Aᵀ := by ext i j; simp [conjTranspose_apply]
private lemma transpose_map_conj {m n : Type*} (A : Matrix m n ℂ) :
    (A.map (starRingEnd ℂ))ᵀ = Aᴴ := by ext i j; simp [conjTranspose_apply]
private lemma map_conj_transpose {m n : Type*} (A : Matrix m n ℂ) :
    Aᵀ.map (starRingEnd ℂ) = Aᴴ := by ext i j; simp [conjTranspose_apply]
private lemma unitary_transpose_mul_map_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᵀ * (U : Matrix n n ℂ).map (starRingEnd ℂ) = 1 := by
  simpa [transpose_mul, ← transpose_map_conj] using congrArg Matrix.transpose (unitary_conj_mul U)
private lemma reindex_mul {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  rw [reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv]
private lemma apply_eq_zero_of_diagonal_intertwine {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {d₁ : m → ℂ} {d₂ : n → ℂ} {M : Matrix m n ℂ}
    (h : diagonal d₁ * M = M * diagonal d₂) {i : m} {j : n} (hne : d₁ i ≠ d₂ j) : M i j = 0 := by
  have he := congr_fun₂ h i j; rw [diagonal_mul, mul_diagonal] at he
  exact (mul_eq_zero.mp (by rw [sub_mul, he, mul_comm (M i j), sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

private lemma multiset_map_eq_of_biunitary_intertwine {α β γ : Type*}
    [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    (Y : Matrix β γ ℂ) (hYYh : Y * Yᴴ = 1) (hYhY : Yᴴ * Y = 1) (f : β → α) (g : γ → α)
    (hzero : ∀ i j, f i ≠ g j → Y i j = 0) :
    Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val := by
  classical
  refine Multiset.ext.mpr fun a ↦ Nat.cast_injective (R := ℂ) ?_
  let P := diagonal fun i : β ↦ if f i = a then (1 : ℂ) else 0
  let Q := diagonal fun j : γ ↦ if g j = a then (1 : ℂ) else 0
  have hPQ : P * Y = Y * Q := by
    ext i j; simp only [P, Q, diagonal_mul, mul_diagonal]
    by_cases hfg : f i = g j; · rw [hfg]; split_ifs <;> ring
    · rw [hzero i j hfg, mul_zero, zero_mul]
  have htr : P.trace = Q.trace := calc
    P.trace = (P * (Y * Yᴴ)).trace := by rw [hYYh, Matrix.mul_one]
    _ = (Yᴴ * (Y * Q)).trace := by rw [← Matrix.mul_assoc, hPQ, Matrix.trace_mul_comm (Y * Q) Yᴴ]
    _ = Q.trace := by rw [← Matrix.mul_assoc, hYhY, Matrix.one_mul]
  have htrL : P.trace = ((Multiset.count a (Multiset.map f Finset.univ.val) : ℕ) : ℂ) := by
    rw [Matrix.trace_diagonal, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
      Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hia : f i = a <;> simp [hia, Ne.symm]
  have htrR : Q.trace = ((Multiset.count a (Multiset.map g Finset.univ.val) : ℕ) : ℂ) := by
    rw [Matrix.trace_diagonal, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
      Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hja : g j = a <;> simp [hja, Ne.symm]
  exact htrL.symm.trans (htr.trans htrR)

private lemma exists_equiv_of_multiset_map_eq {α β γ : Type*} [Fintype β] [Fintype γ]
    (f : β → α) (g : γ → α)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ π : β ≃ γ, ∀ i, f i = g (π i) := by
  classical
  let eFib (a : α) : {i : β // f i = a} ≃ {j : γ // g j = a} := Fintype.equivOfCardEq <| by
    have hc := congrArg (Multiset.count a) h
    simp only [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def] at hc
    simpa [Fintype.card_subtype, eq_comm] using hc
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv g)),
    fun i ↦ ((eFib (f i) ⟨i, rfl⟩).2).symm⟩

private lemma multiset_map_univ_sum_equiv {α β₁ β₂ γ : Type*} [Fintype β₁] [Fintype β₂]
    [Fintype γ] (e : β₁ ⊕ β₂ ≃ γ) (f : γ → α) :
    Multiset.map f Finset.univ.val =
      Multiset.map (fun x ↦ f (e (Sum.inl x))) Finset.univ.val +
      Multiset.map (fun y ↦ f (e (Sum.inr y))) Finset.univ.val := by
  classical
  refine Multiset.ext.mpr fun a ↦ ?_
  simp only [Multiset.count_add, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
    Finset.card_filter, ← e.sum_comp, Fintype.sum_sum_type]

private lemma multiset_map_fin_two_prod {α : Type*} {n₂ : ℕ} (f : Fin 2 × Fin n₂ → α) :
    Multiset.map f Finset.univ.val =
      Multiset.map (fun j ↦ f (0, j)) Finset.univ.val +
      Multiset.map (fun j ↦ f (1, j)) Finset.univ.val :=
  multiset_map_univ_sum_equiv
    { toFun := Sum.elim (fun j : Fin n₂ ↦ ((0 : Fin 2), j)) (fun j : Fin n₂ ↦ ((1 : Fin 2), j))
      invFun := fun ⟨p, j⟩ ↦ if p = 0 then Sum.inl j else Sum.inr j
      left_inv := fun x ↦ by rcases x with j | j <;> simp
      right_inv := fun ⟨p, j⟩ ↦ by fin_cases p <;> rfl } f

private lemma singularValues_filter_card_of_unordered_svd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {U V : unitaryGroup (Fin n) ℂ} {σ : Fin n → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) (p : ℝ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun k : Fin n ↦ p ((toEuclideanLin A).singularValues k)).card =
      (Finset.univ.filter fun i : Fin n ↦ p (σ i)).card := by
  classical
  let π : Equiv.Perm (Fin n) := Tuple.sort (fun i ↦ OrderDual.toDual (σ i))
  let Pπ : unitaryGroup (Fin n) ℂ :=
    ⟨Equiv.Perm.permMatrix ℂ π.symm, permMatrix_mem_unitary π.symm⟩
  let σOrd : Fin n → ℝ := σ ∘ π
  have hdiag_perm : diagonal (fun i ↦ (σ i : ℂ)) = (Pπ : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i ↦ (σOrd i : ℂ)) * (Pπ : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    have hmul : (Pπ : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σOrd i : ℂ)) =
        diagonal (fun i ↦ (σ i : ℂ)) * (Pπ : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j; change (Equiv.Perm.permMatrix ℂ π.symm * diagonal (fun k ↦ (σOrd k : ℂ))) i j =
        (diagonal (fun k ↦ (σ k : ℂ)) * Equiv.Perm.permMatrix ℂ π.symm) i j
      rw [mul_diagonal, diagonal_mul]; by_cases hij : π j = i
      · subst hij; simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Option.mem_def, σOrd,
          π.symm_apply_apply]
      · have hinv : π.symm i ≠ j := fun h ↦ hij (by rw [← h]; exact π.apply_symm_apply i)
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Option.mem_def, hinv]
    calc diagonal (fun i ↦ (σ i : ℂ))
        = (diagonal (fun i ↦ (σ i : ℂ)) * (Pπ : Matrix (Fin n) (Fin n) ℂ)) *
            (Pπ : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
          rw [Matrix.mul_assoc, unitary_mul_conj Pπ, Matrix.mul_one]
      _ = _ := by rw [← hmul]
  have hA_ord : A = ((U * Pπ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i ↦ (σOrd i : ℂ)) *
      ((V * Pπ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [hA, hdiag_perm, UnitaryGroup.mul_val, UnitaryGroup.mul_val, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hsv : ∀ k : Fin n, (toEuclideanLin A).singularValues k = σOrd k :=
    singularValues_eq_of_ordered_svd (fun i ↦ hσ (π i))
      (fun _ _ hij ↦ Tuple.monotone_sort (fun k ↦ OrderDual.toDual (σ k)) hij) hA_ord
  simp_rw [hsv]; refine Finset.card_bij (fun k _ ↦ π k) (fun k hk ↦ by simpa [σOrd] using hk)
    (fun _ _ _ _ h ↦ π.injective h)
    (fun i hi ↦ ⟨π.symm i, by simpa [σOrd] using hi, π.apply_symm_apply i⟩)

private noncomputable def hsConjModSigma {n₁ n₂ : ℕ} (lam₀ : ℝ) (τ : Fin n₂ → ℝ) :
    Fin n₁ ⊕ (Fin 2 × Fin n₂) → ℝ
  | Sum.inl _ => lam₀ | Sum.inr (r, j) => if r = 0 then (τ j)⁻¹ else τ j

private lemma hsConjCanonical_block_svd {n n₁ n₂ : ℕ} (hn : n₁ + 2 * n₂ = n)
    {A : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n₁ → ℝ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ}
    (V₀ : unitaryGroup (Fin n) ℂ)
    (hV₀ : A = (V₀ : Matrix (Fin n) (Fin n) ℂ) * hsConjCanonical hn lam τ μ *
      (V₀ : Matrix (Fin n) (Fin n) ℂ)ᵀ)
    (lam₀ : ℝ) (hlam : diagonal (fun i : Fin n₁ ↦ (lam i : ℂ)) =
      1 * diagonal fun _ : Fin n₁ ↦ (lam₀ : ℂ))
    (hlam₀ : 0 ≤ lam₀) (hτ_pos : ∀ j, 0 < τ j)
    (P₂ : Matrix (Fin 2) (Fin 2) ℂ) (hP₂ : P₂ * P₂ᴴ = 1)
    (hmul₂ : ∀ j : Fin n₂,
      P₂ * diagonal ![((τ j)⁻¹ : ℂ), (τ j : ℂ)] = hsTwoBlock (τ j) (μ j)) :
    let e := hsSquareEquiv n₁ n₂ hn
    ∃ Usvd Vsvd : unitaryGroup (Fin n) ℂ,
      (∀ k, 0 ≤ hsConjModSigma lam₀ τ (e.symm k)) ∧
      A = (Usvd : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun k ↦ (hsConjModSigma lam₀ τ (e.symm k) : ℂ)) *
        (Vsvd : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      (∀ z : Fin n₁ ⊕ (Fin 2 × Fin n₂), (Vsvd : Matrix (Fin n) (Fin n) ℂ).col (e z) =
        star ((V₀ : Matrix (Fin n) (Fin n) ℂ).col (e z))) ∧
      (∀ i : Fin n₁, (Usvd : Matrix (Fin n) (Fin n) ℂ).col (e (Sum.inl i)) =
        (V₀ : Matrix (Fin n) (Fin n) ℂ).col (e (Sum.inl i))) ∧
      (∀ (j : Fin n₂) (r : Fin 2), (Usvd : Matrix (Fin n) (Fin n) ℂ).col (e (Sum.inr (r, j))) =
        P₂ (1 - r) r • (V₀ : Matrix (Fin n) (Fin n) ℂ).col (e (Sum.inr (1 - r, j))) +
        P₂ r r • (V₀ : Matrix (Fin n) (Fin n) ℂ).col (e (Sum.inr (r, j)))) := by
  intro e
  let S₂ : Fin n₂ → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦ diagonal ![((τ j)⁻¹ : ℂ), (τ j : ℂ)]
  let TmodBlock : Matrix (Fin n₁ ⊕ (Fin 2 × Fin n₂)) (Fin n₁ ⊕ (Fin 2 × Fin n₂)) ℂ :=
    fromBlocks (1 : Matrix (Fin n₁) (Fin n₁) ℂ) 0 0 (blockDiagonal fun _ : Fin n₂ ↦ P₂)
  let Tmod : unitaryGroup (Fin n) ℂ := ⟨Matrix.reindex e e TmodBlock, by
    rw [reindex_apply, submatrix_equiv_mem_unitary, mem_unitaryGroup_iff, star_eq_conjTranspose,
      fromBlocks_conjTranspose, fromBlocks_multiply, blockDiagonal_conjTranspose,
      ← blockDiagonal_mul]
    simp [show (fun _ : Fin n₂ ↦ P₂ * P₂ᴴ) = 1 from funext fun _ ↦ hP₂,
      blockDiagonal_one, fromBlocks_one]⟩
  let Usvd : unitaryGroup (Fin n) ℂ := V₀ * Tmod; let Vsvd := UnitaryGroup.map_star V₀
  have hσ_nonneg : ∀ k, 0 ≤ hsConjModSigma lam₀ τ (e.symm k) := fun k ↦ by
    rcases e.symm k with _ | ⟨r, j⟩
    · exact hlam₀
    · fin_cases r <;> [exact (inv_pos.mpr (hτ_pos j)).le; exact (hτ_pos j).le]
  have hblock_eq : TmodBlock * diagonal (fun z ↦ (hsConjModSigma lam₀ τ z : ℂ)) =
      hsConjBlock lam τ μ := by
    have hS₂_diag : blockDiagonal S₂ = diagonal fun p : Fin 2 × Fin n₂ ↦
        (hsConjModSigma (n₁ := n₁) lam₀ τ (Sum.inr p) : ℂ) := by
      ext ⟨rx, jx⟩ ⟨ry, jy⟩; by_cases hj : jx = jy
      · subst hj; fin_cases rx <;> fin_cases ry <;> simp [S₂, hsConjModSigma]
      · simp [blockDiagonal_apply, hj,
          show (rx, jx) ≠ (ry, jy) from fun h ↦ hj (congrArg Prod.snd h)]
    have hdiag_split : diagonal (fun z ↦ (hsConjModSigma lam₀ τ z : ℂ)) =
        fromBlocks (diagonal fun _ : Fin n₁ ↦ (lam₀ : ℂ)) 0 0 (blockDiagonal S₂) := by
      rw [hS₂_diag, fromBlocks_diagonal]; congr 1; funext z; rcases z with i | ⟨r, j⟩ <;> rfl
    have hbd₂ : (blockDiagonal fun _ : Fin n₂ ↦ P₂) * blockDiagonal S₂ =
        blockDiagonal fun j : Fin n₂ ↦ hsTwoBlock (τ j) (μ j) := by
      rw [← blockDiagonal_mul]; congr 1; funext j; exact hmul₂ j
    rw [hdiag_split, hsConjBlock_def, hlam]; dsimp only [TmodBlock]; rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hbd₂]
  have hdiag_re : diagonal (fun k ↦ (hsConjModSigma lam₀ τ (e.symm k) : ℂ)) =
      Matrix.reindex e e (diagonal fun z ↦ (hsConjModSigma lam₀ τ z : ℂ)) := by
    ext a b; by_cases hab : a = b <;> simp [hab, e.symm.injective.ne]
  have hcan_eq : hsConjCanonical hn lam τ μ = (Tmod : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun k ↦ (hsConjModSigma lam₀ τ (e.symm k) : ℂ)) := by
    rw [hsConjCanonical_def, ← hblock_eq, hdiag_re]
    change Matrix.reindex e e (TmodBlock * diagonal fun z ↦ (hsConjModSigma lam₀ τ z : ℂ)) =
      Matrix.reindex e e TmodBlock *
        Matrix.reindex e e (diagonal fun z ↦ (hsConjModSigma lam₀ τ z : ℂ))
    rw [reindex_mul]
  have hA_svd : A = (Usvd : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun k ↦ (hsConjModSigma lam₀ τ (e.symm k) : ℂ)) *
      (Vsvd : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [hV₀, hcan_eq, show (Vsvd : Matrix (Fin n) (Fin n) ℂ)ᴴ =
      (V₀ : Matrix (Fin n) (Fin n) ℂ)ᵀ from map_conj_conjTranspose _, UnitaryGroup.mul_val]
    simp only [Matrix.mul_assoc]
  refine ⟨Usvd, Vsvd, hσ_nonneg, hA_svd, fun _ ↦ rfl, fun i ↦ ?_, fun j r ↦ ?_⟩
  · ext row; simp only [Usvd, UnitaryGroup.mul_val, col_apply, Matrix.mul_apply, Tmod,
      reindex_apply, submatrix_apply, e.symm_apply_apply]
    rw [← e.sum_comp, Finset.sum_eq_single (Sum.inl i)]
    · simp [TmodBlock]
    · intro w' _ hw'; rcases w' with i' | ⟨_, _⟩
      · simp [TmodBlock, show i' ≠ i from fun h ↦ hw' (congrArg Sum.inl h)]
      · simp [TmodBlock]
    · simp
  · ext row; simp only [Usvd, UnitaryGroup.mul_val, col_apply, Matrix.mul_apply, Tmod,
      reindex_apply, submatrix_apply, e.symm_apply_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [← e.sum_comp, Fintype.sum_sum_type, Finset.sum_eq_zero (fun i _ ↦ by simp [TmodBlock]),
      zero_add, Fintype.sum_prod_type]
    have hinner (x : Fin 2) : ∑ y : Fin n₂, (V₀ : Matrix (Fin n) (Fin n) ℂ) row
        (e (Sum.inr (x, y))) * TmodBlock (e.symm (e (Sum.inr (x, y)))) (Sum.inr (r, j)) =
        (V₀ : Matrix (Fin n) (Fin n) ℂ) row (e (Sum.inr (x, j))) * P₂ x r := by
      rw [Finset.sum_eq_single j]
      · simp [TmodBlock, blockDiagonal_apply]
      · intro y _ hy; simp [TmodBlock, blockDiagonal_apply, hy]
      · simp
    rw [Fin.sum_univ_two, hinner 0, hinner 1]; fin_cases r
    · exact (add_comm _ _).trans (congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _))
    · exact congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)

private lemma card_involSigma_gt_one {n ν μ₀ δ η : ℕ} (hdim : ν + μ₀ + δ + (ν + μ₀ + η) = n)
    (s : Fin ν → ℝ) (p : ℝ → Prop) [DecidablePred p] (hp1 : ¬p 1) (hpinv : ∀ j, ¬p (s j)⁻¹) :
    (Finset.univ.filter fun k : Fin n ↦
      p (involSigmaVec s ((involBlockEquiv ν μ₀ δ η hdim).symm k))).card =
      (Finset.univ.filter fun j : Fin ν ↦ p (s j)).card := by
  let e := involBlockEquiv ν μ₀ δ η hdim; symm
  refine Finset.card_bij (fun j _ ↦ e (Sum.inl j)) (fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; rwa [e.symm_apply_apply])
    (fun _ _ _ _ heq ↦ Sum.inl.inj (e.injective heq)) (fun k hk ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  rcases hx : e.symm k with j | j | i | j | j | i <;> rw [hx] at hk
  · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, (e.symm_apply_eq.mp hx).symm⟩
  all_goals exact absurd hk (by first | exact hp1 | exact hpinv j)

private lemma multiset_eq_of_gt_one_counts {α β : Type*} [Fintype α] [Fintype β]
    {f : α → ℝ} {g : β → ℝ} (hf : ∀ i, 1 < f i) (hg : ∀ j, 1 < g j)
    (hcnt : ∀ r, 1 < r →
      (Finset.univ.filter fun i ↦ f i = r).card = (Finset.univ.filter fun j ↦ g j = r).card) :
    Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val := by
  refine Multiset.ext.mpr fun r ↦ ?_
  rw [Multiset.count_map, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
    ← Finset.filter_val, ← Finset.card_def]
  simp_rw [eq_comm (a := r)]; by_cases hr : 1 < r; · exact hcnt r hr
  · have hL : Finset.univ.filter (fun i ↦ f i = r) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ h ↦ hr (h ▸ hf i)
    have hR : Finset.univ.filter (fun j ↦ g j = r) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ h ↦ hr (h ▸ hg j)
    rw [hL, hR]; rfl

private lemma card_hsConjSigma_eq_of_gt_one {n n₁ n₂ : ℕ} (hn : n₁ + 2 * n₂ = n) (lam₀ : ℝ)
    (hlam₀ : lam₀ ≤ 1) {τ : Fin n₂ → ℝ} (hτ_ge : ∀ j, 1 ≤ τ j) (r : ℝ) (hr : 1 < r) :
    let e := hsSquareEquiv n₁ n₂ hn
    (Finset.univ.filter fun k : Fin n ↦ hsConjModSigma lam₀ τ (e.symm k) = r).card =
      (Finset.univ.filter fun j : Fin n₂ ↦ τ j = r).card := by
  intro e; symm
  refine Finset.card_bij (fun j _ ↦ e (Sum.inr (1, j))) (fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [e.symm_apply_apply]; simpa [hsConjModSigma] using hj)
    (fun _ _ _ _ heq ↦ (Prod.ext_iff.mp (Sum.inr.inj (e.injective heq))).2) (fun k hk ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  rcases hx : e.symm k with i | ⟨p, j⟩ <;> rw [hx] at hk
  · change lam₀ = r at hk; linarith
  · fin_cases p
    · have := inv_le_one_of_one_le₀ (hτ_ge j); simp [hsConjModSigma] at hk; linarith
    · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hsConjModSigma] using hk⟩,
        (e.symm_apply_eq.mp hx).symm⟩

private lemma card_inv_pair_eq_one {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ Fin 2 × β) (g : α → ℝ) (s : β → ℝ)
    (hg : ∀ p j, g (e.symm (p, j)) = 1 ↔ s j = 1) :
    (Finset.univ.filter fun k : α ↦ g k = 1).card =
      2 * (Finset.univ.filter fun j : β ↦ s j = 1).card := by
  let S1 := Finset.univ.filter fun j : β ↦ s j = 1
  suffices h : (Finset.univ.filter fun k : α ↦ g k = 1).card =
      ((Finset.univ : Finset (Fin 2)) ×ˢ S1).card by rw [h, Finset.card_product, Finset.card_fin]
  refine Finset.card_bij (fun k _ ↦ e k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun ⟨p, j⟩ hpj ↦ ⟨e.symm (p, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hg p j).mpr
      (Finset.mem_filter.mp (Finset.mem_product.mp hpj).2).2⟩, e.apply_symm_apply _⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (hg (e k).1 (e k).2).mp (by simpa [e.symm_apply_apply] using hk)⟩⟩

private lemma card_skewConinvolSigma_eq_gt_one {m : ℕ} {s : Fin m → ℝ}
    (hs_ge : ∀ j, 1 ≤ s j) (r : ℝ) (hr : 1 < r) :
    let e := skewConinvolEquiv m
    (Finset.univ.filter fun k : Fin (2 * m) ↦
      Sum.elim s (fun j ↦ (s j)⁻¹) (e.symm k) = r).card =
      (Finset.univ.filter fun j : Fin m ↦ s j = r).card := by
  intro e; symm
  refine Finset.card_bij (fun j _ ↦ e (Sum.inl j)) (fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; rwa [e.symm_apply_apply])
    (fun _ _ _ _ heq ↦ Sum.inl.inj (e.injective heq)) (fun k hk ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  rcases hx : e.symm k with j | j <;> rw [hx] at hk
  · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, (e.symm_apply_eq.mp hx).symm⟩
  · have := inv_le_one_of_one_le₀ (hs_ge j); simp at hk; linarith

private lemma hsConjCanonical_swap_ge_one {n₁ n₂ n : ℕ} (hn : n₁ + 2 * n₂ = n) (ε : ℂ)
    (hε : ‖ε‖ = 1) {lam : Fin n₁ → ℝ} {τ₀ : Fin n₂ → ℝ} {μ₀ : Fin n₂ → ℂ}
    (hP₀ : IsHSConjParams lam τ₀ μ₀) (hμ₀ : ∀ j, μ₀ j = ε * ((τ₀ j : ℂ) ^ 2)⁻¹) :
    ∃ (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ), IsHSConjParams lam τ μ ∧ (∀ j, 1 ≤ τ j) ∧
      (∀ j, τ₀ j < 1 → 1 < τ j) ∧ (∀ j, ¬τ₀ j < 1 → τ j = τ₀ j) ∧
      (∀ j, μ j = ε⁻¹ * ((τ j : ℂ) ^ 2)⁻¹ ∨ (¬τ₀ j < 1 ∧ μ j = μ₀ j)) ∧
      IsUnitarilyCongruent (hsConjCanonical hn lam τ₀ μ₀) (hsConjCanonical hn lam τ μ) := by
  classical
  have hτ₀_pos := (isHSConjParams_iff.mp hP₀).2.1
  have hε_ne : ε ≠ 0 := norm_pos_iff.mp (by rw [hε]; exact zero_lt_one)
  have hμ₀_ne : ∀ j, τ₀ j < 1 → μ₀ j ≠ 0 := fun j _ ↦ by
    rw [hμ₀ j]
    exact mul_ne_zero hε_ne
      (inv_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hτ₀_pos j).ne')))
  obtain ⟨hswap, hPswap⟩ :=
    hsConjCanonical_isUnitarilyCongruent_swap hn lam τ₀ μ₀ (τ₀ · < 1) hμ₀_ne
  let τ : Fin n₂ → ℝ := fun j ↦ if τ₀ j < 1 then τ₀ j * ‖μ₀ j‖ else τ₀ j
  let μ : Fin n₂ → ℂ := fun j ↦ if τ₀ j < 1 then (μ₀ j)⁻¹ else μ₀ j
  have hswapτ (j : Fin n₂) : τ₀ j * ‖μ₀ j‖ = (τ₀ j)⁻¹ := by
    have hnorm : ‖μ₀ j‖ = (τ₀ j ^ 2)⁻¹ := by
      rw [hμ₀ j, norm_mul, hε, one_mul, norm_inv, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (hτ₀_pos j).le]
    rw [hnorm, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hτ₀_pos j).ne', one_mul]
  refine ⟨τ, μ, hPswap hP₀, fun j ↦ ?_, fun j hlt ↦ ?_, fun j hge ↦ ?_, fun j ↦ ?_, hswap⟩
  · dsimp [τ]; split_ifs with hlt <;> [rw [hswapτ]; exact not_lt.mp hlt]
    exact (one_lt_inv₀ (hτ₀_pos j)).mpr hlt |>.le
  · dsimp [τ]; split_ifs; rw [hswapτ]; exact (one_lt_inv₀ (hτ₀_pos j)).mpr ‹_›
  · dsimp [τ]; split_ifs; rfl
  · dsimp [τ, μ]; split_ifs with hlt
    · left; rw [hswapτ, hμ₀ j, mul_inv, inv_inv, Complex.ofReal_inv, inv_pow, inv_inv, mul_comm]
    · exact Or.inr ⟨hlt, rfl⟩

end Helpers

/-! ### 3. Uniqueness (Theorem 9, lines 824–825) -/

section Uniqueness

/-- Equivalence relation on `2 × 2` block parameters `(τ, μ) : ℝ × ℂ` up to the Horn–Sergeichuk
swap `(τ, μ) ↔ (τ * ‖μ‖, μ⁻¹)` when `μ ≠ 0` (Theorem 9, line 824). -/
def HSConjTwoBlockEquiv (p q : ℝ × ℂ) : Prop :=
  (p.1 = q.1 ∧ p.2 = q.2) ∨ (p.2 ≠ 0 ∧ q.1 = p.1 * ‖p.2‖ ∧ q.2 = p.2⁻¹)

/-- Definitional expansion of `HSConjTwoBlockEquiv`. -/
theorem hsConjTwoBlockEquiv_def (p q : ℝ × ℂ) :
    HSConjTwoBlockEquiv p q =
      ((p.1 = q.1 ∧ p.2 = q.2) ∨ (p.2 ≠ 0 ∧ q.1 = p.1 * ‖p.2‖ ∧ q.2 = p.2⁻¹)) := by rfl

/-- Characterization of `HSConjTwoBlockEquiv`. -/
@[simp, grind =] theorem hsConjTwoBlockEquiv_iff {p q : ℝ × ℂ} :
    HSConjTwoBlockEquiv p q ↔
      (p.1 = q.1 ∧ p.2 = q.2) ∨ (p.2 ≠ 0 ∧ q.1 = p.1 * ‖p.2‖ ∧ q.2 = p.2⁻¹) := by rfl

/-- `HSConjTwoBlockEquiv` is reflexive. -/
@[refl] theorem HSConjTwoBlockEquiv.refl (p : ℝ × ℂ) : HSConjTwoBlockEquiv p p := Or.inl ⟨rfl, rfl⟩

/-- `HSConjTwoBlockEquiv` is symmetric. -/
@[symm] theorem HSConjTwoBlockEquiv.symm {p q : ℝ × ℂ} (h : HSConjTwoBlockEquiv p q) :
    HSConjTwoBlockEquiv q p := by
  rcases h with ⟨h1, h2⟩ | ⟨hp2, h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · refine Or.inr ⟨h2 ▸ inv_ne_zero hp2, ?_, h2 ▸ (inv_inv p.2).symm⟩
    rw [h1, h2, norm_inv, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp2), mul_one]

/-- `HSConjTwoBlockEquiv` is transitive. -/
@[trans] theorem HSConjTwoBlockEquiv.trans {p q r : ℝ × ℂ}
    (hpq : HSConjTwoBlockEquiv p q) (hqr : HSConjTwoBlockEquiv q r) :
    HSConjTwoBlockEquiv p r := by
  rcases hpq with ⟨h1, h2⟩ | ⟨hp2, h1, h2⟩ <;> rcases hqr with ⟨h3, h4⟩ | ⟨hq2, h3, h4⟩
  · exact Or.inl ⟨h1.trans h3, h2.trans h4⟩
  · exact Or.inr ⟨h2 ▸ hq2, by rw [h3, h1, h2], h2 ▸ h4⟩
  · exact Or.inr ⟨hp2, h3 ▸ h1, h4 ▸ h2⟩
  · refine Or.inl ⟨?_, by rw [h4, h2, inv_inv]⟩
    rw [h3, h1, h2, norm_inv, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp2), mul_one]

private noncomputable def hsConjBlockKey (p : ℝ × ℂ) : ℝ × ℂ :=
  if 1 < ‖p.2‖ then (p.1 * ‖p.2‖, p.2⁻¹)
  else if ‖p.2‖ = 1 ∧ p.2.im < 0 then (p.1, star p.2) else p

private lemma hsConjTwoBlockEquiv_key (p : ℝ × ℂ) : HSConjTwoBlockEquiv p (hsConjBlockKey p) := by
  dsimp [hsConjBlockKey]; split_ifs with h1 h2
  · exact Or.inr ⟨norm_pos_iff.mp (lt_trans zero_lt_one h1), rfl, rfl⟩
  · have hinv : p.2⁻¹ = star p.2 := by rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h2.1]; simp
    exact Or.inr ⟨norm_ne_zero_iff.mp (by linarith [h2.1]), by rw [h2.1, mul_one], hinv.symm⟩
  · exact HSConjTwoBlockEquiv.refl p

private lemma hsConjBlockKey_inv {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    hsConjBlockKey (p.1 * ‖p.2‖, p.2⁻¹) = hsConjBlockKey p := by
  have hnp : 0 < ‖p.2‖ := norm_pos_iff.mpr hp
  have hcan : p.1 * ‖p.2‖ * ‖p.2‖⁻¹ = p.1 := by rw [mul_assoc, mul_inv_cancel₀ hnp.ne', mul_one]
  simp only [hsConjBlockKey]; rcases lt_trichotomy ‖p.2‖ 1 with hlt | heq | hgt
  · simp [not_lt.mpr hlt.le, hlt.ne, (one_lt_inv₀ hnp).mpr hlt, hcan]
  · have hstar : p.2⁻¹ = star p.2 := by rw [Complex.inv_def, Complex.normSq_eq_norm_sq, heq]; simp
    have him : (p.2⁻¹).im = -p.2.im := by rw [hstar, Complex.star_def, Complex.conj_im]
    simp only [heq, norm_inv, inv_one, lt_irrefl, ↓reduceIte, mul_one, true_and, him]
    rcases lt_trichotomy p.2.im 0 with hneg | h0 | hpos
    · simp [hneg, (by linarith : ¬ (-p.2.im < 0)), hstar]
    · simp [h0, hstar, show star p.2 = p.2 from Complex.ext rfl (by simp [h0])]
    · simp [not_lt.mpr hpos.le, (by linarith : -p.2.im < 0), hstar]
  · simp [hgt, not_lt.mpr (inv_lt_one_of_one_lt₀ hgt).le, (inv_lt_one_of_one_lt₀ hgt).ne]

private lemma hsConjTwoBlockEquiv_iff_key_eq (p q : ℝ × ℂ) :
    HSConjTwoBlockEquiv p q ↔ hsConjBlockKey p = hsConjBlockKey q :=
  ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ congrArg hsConjBlockKey (Prod.ext h1 h2))
      fun ⟨hp2, h1, h2⟩ ↦
        (Prod.ext h1 h2 : q = (p.1 * ‖p.2‖, p.2⁻¹)) ▸ (hsConjBlockKey_inv hp2).symm,
   fun hk ↦ (hsConjTwoBlockEquiv_key p).trans (hk ▸ (hsConjTwoBlockEquiv_key q).symm)⟩

private noncomputable def hsConjBlockTriple {n₁ n₂ : ℕ} (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ)
    (μ : Fin n₂ → ℂ) : Fin n₁ ⊕ (Fin 2 × Fin n₂) → ℂ × ℂ × ℂ
  | Sum.inl i => (((lam i ^ 2 : ℝ) : ℂ), ((lam i ^ 2 : ℝ) : ℂ), ((lam i ^ 2 : ℝ) : ℂ))
  | Sum.inr (r, j) => if r = 0
      then ((τ j : ℂ) ^ 2 * star (μ j), ((τ j ^ 2 : ℝ) : ℂ), ((τ j ^ 2 * ‖μ j‖ ^ 2 : ℝ) : ℂ))
      else ((τ j : ℂ) ^ 2 * μ j, ((τ j ^ 2 * ‖μ j‖ ^ 2 : ℝ) : ℂ), ((τ j ^ 2 : ℝ) : ℂ))

private lemma hsConjBlockTriple_inl_iff {n₁ n₂ : ℕ} {lam : Fin n₁ → ℝ} {τ : Fin n₂ → ℝ}
    {μ : Fin n₂ → ℂ} (hP : IsHSConjParams lam τ μ) (x : Fin n₁ ⊕ (Fin 2 × Fin n₂)) :
    ((hsConjBlockTriple lam τ μ x).1 = (hsConjBlockTriple lam τ μ x).2.1 ∧
      (hsConjBlockTriple lam τ μ x).2.1 = (hsConjBlockTriple lam τ μ x).2.2) ↔
      ∃ i, x = Sum.inl i := by
  obtain ⟨_, hτ, hμ⟩ := isHSConjParams_iff.mp hP; rcases x with i | ⟨r, j⟩
  · exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩⟩
  · refine ⟨fun h ↦ False.elim ?_, fun ⟨_, hi⟩ ↦ by cases hi⟩
    have hτ_ne : (τ j : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hτ j).ne')
    fin_cases r <;> simp only [hsConjBlockTriple, ← Complex.ofReal_pow] at h
    · exact hμ j (by simpa using congrArg star (mul_left_cancel₀ hτ_ne
        (by simpa using h.1 : (τ j : ℂ) ^ 2 * star (μ j) = (τ j : ℂ) ^ 2 * 1)))
    · exact hμ j (mul_left_cancel₀ hτ_ne (by simpa using h.1.trans h.2))

private noncomputable def tripleToKey (t : ℂ × ℂ × ℂ) : ℝ × ℂ :=
  (Real.sqrt t.2.1.re, star t.1 / t.2.1)

private lemma hsConjBlockKey_snd_eq_zero_iff (p : ℝ × ℂ) :
    (hsConjBlockKey p).2 = 0 ↔ p.2 = 0 := by
  by_cases h1 : 1 < ‖p.2‖
  · simp [hsConjBlockKey, h1, norm_pos_iff.mp (lt_trans zero_lt_one h1)]
  · by_cases h2 : ‖p.2‖ = 1 ∧ p.2.im < 0
    · have hp2 : p.2 ≠ 0 := norm_ne_zero_iff.mp (by linarith [h2.1])
      simp [hsConjBlockKey, h2, hp2]
    · simp [hsConjBlockKey, h1, h2]

private lemma hsConj_nzKeys_eq {n₁ n₂ : ℕ} {lam : Fin n₁ → ℝ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ}
    (hτ : ∀ j, 0 < τ j) :
    Multiset.map (hsConjBlockKey ∘ tripleToKey)
      ((Multiset.map (fun p : Fin 2 × Fin n₂ ↦ hsConjBlockTriple lam τ μ (Sum.inr p))
        Finset.univ.val).filter fun t : ℂ × ℂ × ℂ ↦ t.2.1 ≠ 0) =
      Multiset.map (fun j ↦ hsConjBlockKey (τ j, μ j)) Finset.univ.val +
      Multiset.map (fun j ↦ hsConjBlockKey (τ j, μ j))
        (Finset.univ.filter fun j ↦ μ j ≠ 0).val := by
  classical
  let f := fun p : Fin 2 × Fin n₂ ↦ hsConjBlockTriple lam τ μ (Sum.inr p)
  have hτ_ne (j : Fin n₂) : (τ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hτ j).ne'
  have hkey0 (j : Fin n₂) : tripleToKey (f (0, j)) = (τ j, μ j) := by
    simp only [tripleToKey, f, hsConjBlockTriple, ↓reduceIte]
    refine Prod.ext (by rw [Complex.ofReal_re, Real.sqrt_sq (hτ j).le]) ?_
    rw [star_mul', star_pow, star_star, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
    field_simp [hτ_ne j]
  have hkey1 (j : Fin n₂) (hj : μ j ≠ 0) : tripleToKey (f (1, j)) = (τ j * ‖μ j‖, (μ j)⁻¹) := by
    have hn_ne : (‖μ j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hj)
    simp only [tripleToKey, f, hsConjBlockTriple, one_ne_zero, ↓reduceIte]
    refine Prod.ext (by rw [Complex.ofReal_re, ← mul_pow,
      Real.sqrt_sq (mul_nonneg (hτ j).le (norm_nonneg _))]) ?_
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_pow, star_mul', star_pow,
      Complex.star_def, Complex.conj_ofReal]; field_simp [hτ_ne j, hn_ne]
  change Multiset.map (hsConjBlockKey ∘ tripleToKey)
    ((Multiset.map f Finset.univ.val).filter fun t : ℂ × ℂ × ℂ ↦ t.2.1 ≠ 0) = _
  rw [multiset_map_fin_two_prod, Multiset.filter_add, Multiset.map_add, Multiset.filter_map,
    Multiset.filter_map, Multiset.map_map, Multiset.map_map, Multiset.filter_eq_self.mpr
      fun j _ ↦ by simp [f, hsConjBlockTriple, (hτ j).ne'],
    show (Finset.univ.val.filter ((fun t : ℂ × ℂ × ℂ ↦ t.2.1 ≠ 0) ∘ fun j ↦ f (1, j))) =
      (Finset.univ.filter fun j ↦ μ j ≠ 0).val from by
        rw [← Finset.filter_val]; congr 1; ext j; simp [f, hsConjBlockTriple, (hτ j).ne']]
  exact congrArg₂ (· + ·) (Multiset.map_congr rfl fun j _ ↦ by simp [hkey0 j])
    (Multiset.map_congr rfl fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp (Finset.mem_val.mp hj)).2
      simpa only [Function.comp_apply, hkey1 j hj'] using
        hsConjBlockKey_inv (p := (τ j, μ j)) hj')

private lemma hsConj_keys_eq_of_triples_eq {n₁ n₂ n₁' n₂' : ℕ}
    {lam : Fin n₁ → ℝ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ}
    {lam' : Fin n₁' → ℝ} {τ' : Fin n₂' → ℝ} {μ' : Fin n₂' → ℂ}
    (hτ : ∀ j, 0 < τ j) (hτ' : ∀ j, 0 < τ' j)
    (htri : Multiset.map (fun p : Fin 2 × Fin n₂ ↦ hsConjBlockTriple lam τ μ (Sum.inr p))
        Finset.univ.val = Multiset.map (fun p : Fin 2 × Fin n₂' ↦
        hsConjBlockTriple lam' τ' μ' (Sum.inr p)) Finset.univ.val) :
    Multiset.map (fun j ↦ hsConjBlockKey (τ j, μ j)) Finset.univ.val =
      Multiset.map (fun j' ↦ hsConjBlockKey (τ' j', μ' j')) Finset.univ.val := by
  classical
  have hnz := congrArg (fun S : Multiset (ℂ × ℂ × ℂ) ↦
    Multiset.map (hsConjBlockKey ∘ tripleToKey) (S.filter fun t : ℂ × ℂ × ℂ ↦ t.2.1 ≠ 0)) htri
  rw [hsConj_nzKeys_eq hτ, hsConj_nzKeys_eq hτ'] at hnz
  refine Multiset.ext.mpr fun k ↦ ?_; have hc := congrArg (Multiset.count k) hnz
  simp only [Multiset.count_add, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
    Finset.filter_filter, ne_eq] at hc ⊢
  have hflt {m : ℕ} (a : Fin m → ℝ) (b : Fin m → ℂ) :
      (Finset.univ.filter fun j ↦ ¬b j = 0 ∧ k = hsConjBlockKey (a j, b j)).card =
        if k.2 = 0 then 0 else
          (Finset.univ.filter fun j ↦ k = hsConjBlockKey (a j, b j)).card := by
    split_ifs with hk0
    · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ⟨hb, hkj⟩ ↦
        hb ((hsConjBlockKey_snd_eq_zero_iff (a j, b j)).mp (hkj ▸ hk0)))
    · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦
        ⟨fun h0 ↦ hk0 (h ▸ (hsConjBlockKey_snd_eq_zero_iff (a j, b j)).mpr h0), h⟩⟩
  rw [hflt τ μ, hflt τ' μ'] at hc; split_ifs at hc <;> omega

private lemma multiset_filter_sum_split {m₁ m₂ : ℕ} (f : Fin m₁ ⊕ (Fin 2 × Fin m₂) → ℂ × ℂ × ℂ)
    (p : ℂ × ℂ × ℂ → Prop) [DecidablePred p] (hf : ∀ x, p (f x) ↔ ∃ i, x = Sum.inl i) :
    (Multiset.map f Finset.univ.val).filter p =
      Multiset.map (fun i ↦ f (Sum.inl i)) Finset.univ.val ∧
    (Multiset.map f Finset.univ.val).filter (fun t ↦ ¬p t) =
      Multiset.map (fun q ↦ f (Sum.inr q)) Finset.univ.val := by
  have hL := multiset_map_univ_sum_equiv (Equiv.refl (Fin m₁ ⊕ (Fin 2 × Fin m₂))) f
  simp only [Equiv.refl_apply] at hL; rw [hL, Multiset.filter_add, Multiset.filter_add]
  have hf1 : (Multiset.map (fun x ↦ f (Sum.inl x)) Finset.univ.val).filter p =
      Multiset.map (fun x ↦ f (Sum.inl x)) Finset.univ.val :=
    Multiset.filter_eq_self.mpr fun _ ht ↦
      let ⟨i, _, hi⟩ := Multiset.mem_map.mp ht; hi ▸ (hf _).mpr ⟨i, rfl⟩
  have hf2 : (Multiset.map (fun y ↦ f (Sum.inr y)) Finset.univ.val).filter p = 0 :=
    Multiset.filter_eq_nil.mpr fun _ ht h ↦ by
      obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp ht; obtain ⟨_, hi⟩ := (hf _).mp h; cases hi
  have hg1 : (Multiset.map (fun x ↦ f (Sum.inl x)) Finset.univ.val).filter (fun t ↦ ¬p t) = 0 :=
    Multiset.filter_eq_nil.mpr fun _ ht hn ↦
      let ⟨i, _, hi⟩ := Multiset.mem_map.mp ht; hn (hi ▸ (hf _).mpr ⟨i, rfl⟩)
  have hg2 : (Multiset.map (fun y ↦ f (Sum.inr y)) Finset.univ.val).filter (fun t ↦ ¬p t) =
      Multiset.map (fun y ↦ f (Sum.inr y)) Finset.univ.val :=
    Multiset.filter_eq_self.mpr fun _ ht h ↦ by
      obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp ht; obtain ⟨_, hi⟩ := (hf _).mp h; cases hi
  exact ⟨by rw [hf1, hf2, add_zero], by rw [hg1, hg2, zero_add]⟩

private lemma hsConjBlock_triple_diags {n₁ n₂ : ℕ} (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ)
    (μ : Fin n₂ → ℂ) :
    let B := hsConjBlock lam τ μ; let t := hsConjBlockTriple lam τ μ
    B * B.map (starRingEnd ℂ) = diagonal (fun x ↦ (t x).1) ∧
      B * Bᴴ = diagonal (fun x ↦ (t x).2.1) ∧
      Bᵀ * B.map (starRingEnd ℂ) = diagonal (fun x ↦ (t x).2.2) := by
  refine ⟨?_, ?_, ?_⟩ <;> [rw [hsConjBlock_mul_map_conj]; rw [hsConjBlock_mul_conjTranspose];
      rw [hsConjBlock_transpose_mul_map_conj]] <;>
    (congr 1; funext x; rcases x with i | ⟨r, j⟩ <;> [rfl; fin_cases r <;> rfl])

/-- **Uniqueness up to block permutation and `(τ, μ) ↔ (τ * ‖μ‖, μ⁻¹)` in Theorem 9**: if two
admissible canonical forms `hsConjCanonical hn lam τ μ` and `hsConjCanonical hn' lam' τ' μ'` are
unitarily congruent, then `n₁ = n₁'`, `n₂ = n₂'`, the multisets of `1 × 1` entries `lam` and `lam'`
coincide, and there exists a bijection `π : Fin n₂ ≃ Fin n₂'` such that
`∀ j, HSConjTwoBlockEquiv (τ j, μ j) (τ' (π j), μ' (π j))`. -/
theorem hsConjCanonical_unique_of_isUnitarilyCongruent
    {n n₁ n₂ n₁' n₂' : ℕ} (hn : n₁ + 2 * n₂ = n) (hn' : n₁' + 2 * n₂' = n)
    {lam : Fin n₁ → ℝ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ}
    {lam' : Fin n₁' → ℝ} {τ' : Fin n₂' → ℝ} {μ' : Fin n₂' → ℂ}
    (hP : IsHSConjParams lam τ μ) (hP' : IsHSConjParams lam' τ' μ')
    (hUC : IsUnitarilyCongruent (hsConjCanonical hn lam τ μ)
      (hsConjCanonical hn' lam' τ' μ')) :
    n₁ = n₁' ∧ n₂ = n₂' ∧
      Multiset.map lam Finset.univ.val = Multiset.map lam' Finset.univ.val ∧
      ∃ π : Fin n₂ ≃ Fin n₂',
        ∀ j : Fin n₂, HSConjTwoBlockEquiv (τ j, μ j) (τ' (π j), μ' (π j)) := by
  classical
  rcases isUnitarilyCongruent_iff.mp hUC with ⟨U, hU⟩
  let e₁ := hsSquareEquiv n₁ n₂ hn; let e₂ := hsSquareEquiv n₁' n₂' hn'
  let B₁ := hsConjBlock lam τ μ; let B₂ := hsConjBlock lam' τ' μ'
  let Y := (U : Matrix (Fin n) (Fin n) ℂ).submatrix e₁ e₂
  have hYYh : Y * Yᴴ = 1 := by
    dsimp [Y]; rw [conjTranspose_submatrix, submatrix_mul_equiv, unitary_mul_conj U,
      submatrix_one_equiv]
  have hYhY : Yᴴ * Y = 1 := by
    dsimp [Y]; rw [conjTranspose_submatrix, submatrix_mul_equiv, unitary_conj_mul U,
      submatrix_one_equiv]
  have hsub_inter {X₁ : Matrix (Fin n₁ ⊕ (Fin 2 × Fin n₂)) (Fin n₁ ⊕ (Fin 2 × Fin n₂)) ℂ}
      {X₂ : Matrix (Fin n₁' ⊕ (Fin 2 × Fin n₂')) (Fin n₁' ⊕ (Fin 2 × Fin n₂')) ℂ}
      (h : Matrix.reindex e₁ e₁ X₁ = (U : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.reindex e₂ e₂ X₂ * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) : X₁ * Y = Y * X₂ := by
    have hm : Matrix.reindex e₁ e₁ X₁ * (U : Matrix (Fin n) (Fin n) ℂ) =
        (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.reindex e₂ e₂ X₂ := by
      rw [h, Matrix.mul_assoc, unitary_conj_mul U, Matrix.mul_one]
    have hU_sub : (U : Matrix (Fin n) (Fin n) ℂ) = Y.submatrix e₁.symm e₂.symm := by
      ext a b; simp [Y]
    have hL : (Matrix.reindex e₁ e₁ X₁ * (U : Matrix (Fin n) (Fin n) ℂ)).submatrix e₁ e₂ =
        X₁ * Y := by rw [reindex_apply]; conv_lhs => rw [hU_sub]; rw [submatrix_mul_equiv]; simp
    have hR : ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.reindex e₂ e₂ X₂).submatrix e₁ e₂ =
        Y * X₂ := by rw [reindex_apply]; conv_lhs => rw [hU_sub]; rw [submatrix_mul_equiv]; simp
    exact hL.symm.trans ((congrArg (·.submatrix e₁ e₂) hm).trans hR)
  have hUm : (hsConjCanonical hn lam τ μ).map (starRingEnd ℂ) =
      (U : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) *
        (hsConjCanonical hn' lam' τ' μ').map (starRingEnd ℂ) *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [hU, map_conj_mul, map_conj_mul, map_conj_transpose]
  have hconj_mul (L R : Matrix (Fin n) (Fin n) ℂ) :
      ((U : Matrix (Fin n) (Fin n) ℂ) * L * (U : Matrix (Fin n) (Fin n) ℂ)ᵀ) *
        ((U : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) * R *
          (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) =
        (U : Matrix (Fin n) (Fin n) ℂ) * (L * R) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) ℂ)ᵀ,
      unitary_transpose_mul_map_conj U, Matrix.one_mul]
  have hre_m {m₁ m₂ : ℕ} (hm : m₁ + 2 * m₂ = n) (l : Fin m₁ → ℝ) (t : Fin m₂ → ℝ)
      (c : Fin m₂ → ℂ) : Matrix.reindex (hsSquareEquiv m₁ m₂ hm) (hsSquareEquiv m₁ m₂ hm)
        ((hsConjBlock l t c).map (starRingEnd ℂ)) =
        (hsConjCanonical hm l t c).map (starRingEnd ℂ) := by rw [hsConjCanonical_def]; rfl
  have hre_h {m₁ m₂ : ℕ} (hm : m₁ + 2 * m₂ = n) (l : Fin m₁ → ℝ) (t : Fin m₂ → ℝ)
      (c : Fin m₂ → ℂ) : Matrix.reindex (hsSquareEquiv m₁ m₂ hm) (hsSquareEquiv m₁ m₂ hm)
        (hsConjBlock l t c)ᴴ = (hsConjCanonical hm l t c)ᴴ := by
    rw [hsConjCanonical_def, reindex_apply, reindex_apply, conjTranspose_submatrix]
  have hre_t {m₁ m₂ : ℕ} (hm : m₁ + 2 * m₂ = n) (l : Fin m₁ → ℝ) (t : Fin m₂ → ℝ)
      (c : Fin m₂ → ℂ) : Matrix.reindex (hsSquareEquiv m₁ m₂ hm) (hsSquareEquiv m₁ m₂ hm)
        (hsConjBlock l t c)ᵀ = (hsConjCanonical hm l t c)ᵀ := by
    rw [hsConjCanonical_def, reindex_apply, reindex_apply, transpose_submatrix]
  have hP_Y : (B₁ * B₁.map (starRingEnd ℂ)) * Y = Y * (B₂ * B₂.map (starRingEnd ℂ)) :=
    hsub_inter (by
      rw [reindex_mul, reindex_mul, hre_m hn lam τ μ, hre_m hn' lam' τ' μ',
        ← hsConjCanonical_def, ← hsConjCanonical_def]
      nth_rw 1 [hU]; rw [hUm]; exact hconj_mul _ _)
  have hG_Y : (B₁ * B₁ᴴ) * Y = Y * (B₂ * B₂ᴴ) := hsub_inter (by
    have hUh : (hsConjCanonical hn lam τ μ)ᴴ =
        (U : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) *
          (hsConjCanonical hn' lam' τ' μ')ᴴ * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
      rw [hU, conjTranspose_mul, conjTranspose_mul, ← map_conj_transpose, ← transpose_map_conj
        (U : Matrix (Fin n) (Fin n) ℂ), transpose_transpose, Matrix.mul_assoc]
    rw [reindex_mul, reindex_mul, hre_h hn lam τ μ, hre_h hn' lam' τ' μ',
      ← hsConjCanonical_def, ← hsConjCanonical_def]
    nth_rw 1 [hU]; rw [hUh]; exact hconj_mul _ _)
  have hR_Y : (B₁ᵀ * B₁.map (starRingEnd ℂ)) * Y = Y * (B₂ᵀ * B₂.map (starRingEnd ℂ)) :=
    hsub_inter (by
      have hUt : (hsConjCanonical hn lam τ μ)ᵀ = (U : Matrix (Fin n) (Fin n) ℂ) *
          (hsConjCanonical hn' lam' τ' μ')ᵀ * (U : Matrix (Fin n) (Fin n) ℂ)ᵀ := by
        rw [hU, transpose_mul, transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
      rw [reindex_mul, reindex_mul, hre_t hn lam τ μ, hre_t hn' lam' τ' μ',
        hre_m hn lam τ μ, hre_m hn' lam' τ' μ', hUt, hUm]
      exact hconj_mul _ _)
  let t₁ := hsConjBlockTriple lam τ μ; let t₂ := hsConjBlockTriple lam' τ' μ'
  obtain ⟨hd1P, hd1G, hd1R⟩ := hsConjBlock_triple_diags lam τ μ
  obtain ⟨hd2P, hd2G, hd2R⟩ := hsConjBlock_triple_diags lam' τ' μ'
  rw [hd1P, hd2P] at hP_Y; rw [hd1G, hd2G] at hG_Y; rw [hd1R, hd2R] at hR_Y
  have hMulti := multiset_map_eq_of_biunitary_intertwine Y hYYh hYhY t₁ t₂ fun x y hne ↦ by
    by_contra hnz; exact hne (Prod.ext
      (by_contra fun h ↦ hnz (apply_eq_zero_of_diagonal_intertwine hP_Y h))
      (Prod.ext (by_contra fun h ↦ hnz (apply_eq_zero_of_diagonal_intertwine hG_Y h))
        (by_contra fun h ↦ hnz (apply_eq_zero_of_diagonal_intertwine hR_Y h))))
  let isInlT (t : ℂ × ℂ × ℂ) : Prop := t.1 = t.2.1 ∧ t.2.1 = t.2.2
  obtain ⟨hsL₁, hsR₁⟩ := multiset_filter_sum_split t₁ isInlT (hsConjBlockTriple_inl_iff hP)
  obtain ⟨hsL₂, hsR₂⟩ := multiset_filter_sum_split t₂ isInlT (hsConjBlockTriple_inl_iff hP')
  have hInl : Multiset.map (fun i ↦ t₁ (Sum.inl i)) Finset.univ.val =
      Multiset.map (fun i' ↦ t₂ (Sum.inl i')) Finset.univ.val := by rw [← hsL₁, ← hsL₂, hMulti]
  have hn₁ : n₁ = n₁' := by simpa using congrArg Multiset.card hInl
  have hlam : Multiset.map lam Finset.univ.val = Multiset.map lam' Finset.univ.val := by
    have hm := congrArg (Multiset.map fun t : ℂ × ℂ × ℂ ↦ Real.sqrt t.1.re) hInl
    simp only [Multiset.map_map, Function.comp_def, t₁, t₂, hsConjBlockTriple,
      Complex.ofReal_re] at hm
    exact (Multiset.map_congr rfl fun i _ ↦ Real.sqrt_sq ((isHSConjParams_iff.mp hP).1 i)).symm
      |>.trans (hm.trans
        (Multiset.map_congr rfl fun i _ ↦ Real.sqrt_sq ((isHSConjParams_iff.mp hP').1 i)))
  have htri : Multiset.map (fun p : Fin 2 × Fin n₂ ↦ t₁ (Sum.inr p)) Finset.univ.val =
      Multiset.map (fun p : Fin 2 × Fin n₂' ↦ t₂ (Sum.inr p)) Finset.univ.val := by
    rw [← hsR₁, ← hsR₂, hMulti]
  obtain ⟨π, hπ⟩ := exists_equiv_of_multiset_map_eq _ _ (hsConj_keys_eq_of_triples_eq
    (isHSConjParams_iff.mp hP).2.1 (isHSConjParams_iff.mp hP').2.1 htri)
  exact ⟨hn₁, by omega, hlam, π, fun j ↦ (hsConjTwoBlockEquiv_iff_key_eq _ _).mpr (hπ j)⟩

end Uniqueness

/-! ### 4. Coninvolutory Specialization (Section 4, lines 827–831) -/

section ConinvolutorySpecialization

private lemma isConinvolutory_of_unitarilyCongruent_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hUC : IsUnitarilyCongruent A B) : IsConinvolutory A ↔ IsConinvolutory B :=
  ⟨fun hA ↦ (isUnitarilyConsimilar_iff_isUnitarilyCongruent.mpr
      hUC.symm).isConsimilar.isConinvolutory hA,
   fun hB ↦ (isUnitarilyConsimilar_iff_isUnitarilyCongruent.mpr
      hUC).isConsimilar.isConinvolutory hB⟩

/-- Equivalence characterizing when `hsConjCanonical hn lam τ μ` with admissible parameters
`IsHSConjParams lam τ μ` is coninvolutory (`A * A.map star = 1`). -/
theorem hsConjCanonical_isConinvolutory_iff {n₁ n₂ n : ℕ} (hn : n₁ + 2 * n₂ = n)
    {lam : Fin n₁ → ℝ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ} (hP : IsHSConjParams lam τ μ) :
    IsConinvolutory (hsConjCanonical hn lam τ μ) ↔
      (∀ i, lam i = 1) ∧ (∀ j, μ j = ((τ j : ℂ) ^ 2)⁻¹) := by
  obtain ⟨hlam_nn, hτ_pos, _⟩ := isHSConjParams_iff.mp hP; let e := hsSquareEquiv n₁ n₂ hn
  constructor
  · intro hcon; have hdiag := isConinvolutory_iff.mp hcon
    rw [hsConjCanonical_mul_map_conj] at hdiag; refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have he := congr_fun₂ hdiag (e (Sum.inl i)) (e (Sum.inl i))
      simp only [diagonal_apply_eq, Function.comp_apply, Matrix.one_apply_eq] at he
      rw [e.symm_apply_apply, Sum.elim_inl, ← Complex.ofReal_one] at he
      exact (sq_eq_one_iff.mp (Complex.ofReal_inj.mp he)).resolve_right (by linarith [hlam_nn i])
    · have he := congr_fun₂ hdiag (e (Sum.inr (1, j))) (e (Sum.inr (1, j)))
      simp only [diagonal_apply_eq, Function.comp_apply, Matrix.one_apply_eq] at he
      rw [e.symm_apply_apply, Sum.elim_inr] at he
      exact eq_inv_of_mul_eq_one_right (by simpa using he)
  · rintro ⟨h1, h2⟩; rw [isConinvolutory_iff, hsConjCanonical_mul_map_conj]
    ext a b; by_cases hab : a = b
    · subst hab; simp only [diagonal_apply_eq, Function.comp_apply, Matrix.one_apply_eq]
      rcases e.symm a with i | ⟨r, j⟩; · simp [h1 i]
      · have hmul : (τ j : ℂ) ^ 2 * μ j = 1 := by
          rw [h2 j, mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hτ_pos j).ne'))]
        have hst : (τ j : ℂ) ^ 2 * star (μ j) = 1 := by
          simpa [← Complex.ofReal_pow] using congrArg star hmul
        fin_cases r <;> simp_all
    · simp [hab]

/-- **Coninvolutory specialization of Theorem 9 (lines 827–831)**:
if `A` is coninvolutory (`A.map star * A = 1`) and unitarily congruent to
`hsConjCanonical hn lam τ μ` with `IsHSConjParams lam τ μ`, then every `1 × 1` entry satisfies
`lam i = 1` (refining `lam i = ±1` via `0 ≤ lam i`), and every `2 × 2` block satisfies `τ j ≠ 1`,
`(τ j : ℂ) ^ 2 * μ j = 1`, `μ j = ((τ j : ℂ) ^ 2)⁻¹`, `0 < (μ j).re`, `(μ j).im = 0`, and
`(τ j : ℂ) * μ j = (τ j : ℂ)⁻¹`. -/
theorem IsConinvolutory.hsConjCanonical_params {n n₁ n₂ : ℕ} (hn : n₁ + 2 * n₂ = n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsConinvolutory A)
    {lam : Fin n₁ → ℝ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ} (hP : IsHSConjParams lam τ μ)
    (hUC : IsUnitarilyCongruent A (hsConjCanonical hn lam τ μ)) :
    (∀ i, lam i = 1) ∧ (∀ j, τ j ≠ 1) ∧ (∀ j, (τ j : ℂ) ^ 2 * μ j = 1) ∧
      (∀ j, μ j = ((τ j : ℂ) ^ 2)⁻¹) ∧ (∀ j, 0 < (μ j).re ∧ (μ j).im = 0) ∧
      (∀ j, (τ j : ℂ) * μ j = (τ j : ℂ)⁻¹) := by
  obtain ⟨_, hτ_pos, hμ_ne⟩ := isHSConjParams_iff.mp hP
  obtain ⟨hlam, hμ⟩ := (hsConjCanonical_isConinvolutory_iff hn hP).mp
    ((isConinvolutory_of_unitarilyCongruent_iff hUC).mp hA)
  refine ⟨hlam, fun j h1 ↦ hμ_ne j (by simp [hμ j, h1]), fun j ↦ by
      rw [hμ j, mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hτ_pos j).ne'))],
    hμ, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hof : μ j = (((τ j ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [hμ j, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
    rw [hof, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨inv_pos.mpr (sq_pos_of_pos (hτ_pos j)), rfl⟩
  · have hτ_ne : (τ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hτ_pos j).ne'
    rw [hμ j, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hτ_ne, one_mul]

/-- **Normalized coninvolutory form with `1 < τ j` (lines 828–831)**: applying
`hsConjCanonical_isUnitarilyCongruent_swap` on blocks with `τ j < 1` transforms `hsConjCanonical`
into an equivalent coninvolutory canonical form where `lam i = 1`, `1 < τ' j`, and
`μ' j = ((τ' j : ℂ) ^ 2)⁻¹` (so `(μ' j).re < 1`). -/
theorem IsConinvolutory.hsConjCanonical_norm_params {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsConinvolutory A) :
    ∃ (n₁ n₂ : ℕ) (hn : n₁ + 2 * n₂ = n) (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ),
      IsHSConjParams lam τ μ ∧ (∀ i, lam i = 1) ∧ (∀ j, 1 < τ j) ∧
        (∀ j, μ j = ((τ j : ℂ) ^ 2)⁻¹) ∧
        (∀ j, 0 < (μ j).re ∧ (μ j).re < 1 ∧ (μ j).im = 0) ∧
        IsUnitarilyCongruent A (hsConjCanonical hn lam τ μ) := by
  obtain ⟨n₁, n₂, hn, lam₀, τ₀, μ₀, hP₀, hUC₀⟩ :=
    exists_unitarilyCongruent_hsConjCanonical_of_isStarNormal_mul (by
      rw [hA.conj_mul_self]; exact IsStarNormal.one)
  obtain ⟨hlam₀, hτ₀_ne, _, hμ₀, _, _⟩ := hA.hsConjCanonical_params hn hP₀ hUC₀
  obtain ⟨τ, μ, hP, hτ_ge, hτ_lt, hτ_nlt, hμ_or, hswap⟩ :=
    hsConjCanonical_swap_ge_one hn 1 norm_one hP₀ (fun j ↦ by rw [hμ₀ j, one_mul])
  have hτ_gt : ∀ j, 1 < τ j := fun j ↦ by
    by_cases hlt : τ₀ j < 1; · exact hτ_lt j hlt
    · rw [hτ_nlt j hlt]; exact lt_of_le_of_ne (hτ_nlt j hlt ▸ hτ_ge j) (hτ₀_ne j).symm
  have hμ_eq : ∀ j, μ j = ((τ j : ℂ) ^ 2)⁻¹ := fun j ↦ by
    rcases hμ_or j with h | ⟨hge, h⟩; · simpa using h
    · rw [h, hτ_nlt j hge, hμ₀ j]
  refine ⟨n₁, n₂, hn, lam₀, τ, μ, hP, hlam₀, hτ_gt, hμ_eq, fun j ↦ ?_, hUC₀.trans hswap⟩
  have hof : μ j = (((τ j ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [hμ_eq j, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
  rw [hof, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨inv_pos.mpr (sq_pos_of_pos ((isHSConjParams_iff.mp hP).2.1 j)),
    inv_lt_one_of_one_lt₀ (by nlinarith [hτ_gt j]), rfl⟩

/-- **Block SVD of a coninvolutory `2 × 2` block `hsTwoBlock τ ((τ : ℂ) ^ 2)⁻¹` (lines 828–831)**:
it admits `hsTwoBlock τ ((τ : ℂ) ^ 2)⁻¹ = I₂ * diag(τ, τ⁻¹) * Zᴴ` with paired full singular
triplets `(e₀, e₁, τ)` and `(e₁, e₀, τ⁻¹)` (`e₁ = star e₁`, `e₀ = star e₀`). -/
theorem hsTwoBlock_coninvolutory_svd (τ : ℝ) (hτ : 0 < τ) :
    let Z : unitaryGroup (Fin 2) ℂ :=
      ⟨Matrix.of ![![(0 : ℂ), 1], ![1, 0]], by
        rw [mem_unitaryGroup_iff, star_eq_conjTranspose]; ext a b; fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]⟩
    hsTwoBlock τ ((τ : ℂ) ^ 2)⁻¹ =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) * diagonal ![(τ : ℂ), (τ⁻¹ : ℂ)] *
          (Z : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ∧
      IsFullSingularTriplet (hsTwoBlock τ ((τ : ℂ) ^ 2)⁻¹) ![1, 0] ![0, 1] τ ∧
      IsFullSingularTriplet (hsTwoBlock τ ((τ : ℂ) ^ 2)⁻¹) ![0, 1] ![1, 0] τ⁻¹ :=
  hsTwoBlock_involutory_svd τ hτ

/-- **Consimilarity of a coninvolutory `2 × 2` block to `1` (cf. Corollary 8)**: for `0 < τ`,
`hsTwoBlock τ ((τ : ℂ) ^ 2)⁻¹` is consimilar to `(1 : Matrix (Fin 2) (Fin 2) ℂ)`. -/
theorem hsTwoBlock_coninvolutory_isConsimilar_one (τ : ℝ) (hτ : 0 < τ) :
    IsConsimilar (hsTwoBlock τ ((τ : ℂ) ^ 2)⁻¹) (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hcon : IsConinvolutory (hsTwoBlock τ ((τ : ℂ) ^ 2)⁻¹) := by
    have hτ_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    rw [isConinvolutory_iff]; ext a b; fin_cases a <;> fin_cases b <;>
      simp [hsTwoBlock_def, Matrix.mul_apply, Fin.sum_univ_two, pow_two] <;> field_simp [hτ_ne]
  exact hcon.isConsimilar_one

private lemma hsConjCanonical_p2_svd {n n₁ n₂ : ℕ} (hn : n₁ + 2 * n₂ = n)
    {A : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n₁ → ℝ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ}
    (V₀ : unitaryGroup (Fin n) ℂ) (hV₀ : A = (V₀ : Matrix (Fin n) (Fin n) ℂ) *
      hsConjCanonical hn lam τ μ * (V₀ : Matrix (Fin n) (Fin n) ℂ)ᵀ)
    (lam₀ s10 : ℝ) (hlam : diagonal (fun i : Fin n₁ ↦ (lam i : ℂ)) =
      1 * diagonal fun _ : Fin n₁ ↦ (lam₀ : ℂ)) (hlam₀ : 0 ≤ lam₀) (hτ_pos : ∀ j, 0 < τ j)
    (hs10 : s10 = 1 ∨ s10 = -1) (hprod : ∀ j, (τ j : ℂ) * μ j = (s10 : ℂ) * (τ j : ℂ)⁻¹) :
    let e := hsSquareEquiv n₁ n₂ hn
    let colU : Fin n₁ ⊕ (Fin 2 × Fin n₂) → (Fin n → ℂ) :=
      fun z ↦ (V₀ : Matrix (Fin n) (Fin n) ℂ).col (e z)
    (∀ i : Fin n₁, IsFullSingularTriplet A (colU (Sum.inl i)) (star (colU (Sum.inl i))) lam₀) ∧
    (∀ j : Fin n₂,
      IsFullSingularTriplet A (colU (Sum.inr (0, j))) (star (colU (Sum.inr (1, j)))) (τ j) ∧
      IsFullSingularTriplet A ((s10 : ℂ) • colU (Sum.inr (1, j)))
        (star (colU (Sum.inr (0, j)))) (τ j)⁻¹) ∧
    (∃ (Usvd Vsvd : unitaryGroup (Fin n) ℂ),
      (∀ k, 0 ≤ hsConjModSigma lam₀ τ (e.symm k)) ∧
      A = (Usvd : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun k ↦ (hsConjModSigma lam₀ τ (e.symm k) : ℂ)) *
        (Vsvd : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
  intro e colU
  let P₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(0 : ℂ), 1], ![(s10 : ℂ), 0]]
  have hP₂_unit : P₂ * P₂ᴴ = 1 := by
    rcases hs10 with rfl | rfl <;> (ext a b; fin_cases a <;> fin_cases b <;>
      simp [P₂, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply])
  have hmul₂ (j : Fin n₂) :
      P₂ * diagonal ![((τ j)⁻¹ : ℂ), (τ j : ℂ)] = hsTwoBlock (τ j) (μ j) := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [P₂, Matrix.mul_apply, Fin.sum_univ_two, hprod j]
  obtain ⟨Usvd, Vsvd, hσ_nonneg, hA_svd, hV_col, hU_inl, hU_inr⟩ :=
    hsConjCanonical_block_svd hn V₀ hV₀ lam₀ hlam hlam₀ hτ_pos P₂ hP₂_unit hmul₂
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, Usvd, Vsvd, hσ_nonneg, hA_svd⟩
  · have ht := IsFullSingularTriplet.of_svd hσ_nonneg hA_svd (e (Sum.inl i))
    rw [hU_inl i, hV_col, show hsConjModSigma (n₁ := n₁) lam₀ τ (e.symm (e (Sum.inl i))) =
      lam₀ from by rw [e.symm_apply_apply]; rfl] at ht; exact ht
  · have ht1 := IsFullSingularTriplet.of_svd hσ_nonneg hA_svd (e (Sum.inr (1, j)))
    have ht0 := IsFullSingularTriplet.of_svd hσ_nonneg hA_svd (e (Sum.inr (0, j)))
    have hU1 := hU_inr j 1; have hU0 := hU_inr j 0
    simp only [show (1 - 1 : Fin 2) = 0 from rfl, P₂, of_apply, cons_val_zero, cons_val_one,
      one_smul, zero_smul, add_zero] at hU1
    simp only [show (1 - 0 : Fin 2) = 1 from rfl, P₂, of_apply, cons_val_one, cons_val_zero,
      zero_smul, add_zero] at hU0
    rw [hU1, hV_col, show hsConjModSigma (n₁ := n₁) lam₀ τ (e.symm (e (Sum.inr (1, j)))) = τ j
      from by rw [e.symm_apply_apply]; simp [hsConjModSigma]] at ht1
    rw [hU0, hV_col, show hsConjModSigma (n₁ := n₁) lam₀ τ (e.symm (e (Sum.inr (0, j)))) = (τ j)⁻¹
      from by rw [e.symm_apply_apply]; simp [hsConjModSigma]] at ht0
    exact ⟨ht1, ht0⟩

/-- **Coninvolutory SVD modification from Eq. (4.3) (lines 828–831)**:
if `A` is coninvolutory and `A = V₀ * hsConjCanonical hn lam τ μ * V₀ᵀ` with
`IsHSConjParams lam τ μ` and `1 < τ j` (via `hsTwoBlock_isUnitarilyCongruent_inv_norm`),
then the columns `u_z := V₀.col (e z)` give:
1. Full singular triplets `(u_i, star u_i, 1)` on the `1 × 1` blocks (`λ = 1`);
2. Paired full singular triplets `(v_j, star w_j, τ j)` and `(w_j, star v_j, (τ j)⁻¹)` on each
   `2 × 2` block (`1 < τ j`), matching Theorem 7 (`U = \overline{V} * T`);
3. An explicit global modified unitary SVD `A = U_svd * diagonal σ * V_svdᴴ` where `σ` equals
   `1` on `1 × 1` blocks and `((τ j)⁻¹, τ j)` on `2 × 2` blocks, and the count of singular values
   `> 1` of `A` equals `n₂`. Note (lines 830–831): singular values `1` all reside in the
   `1 × 1` blocks of Eq. (4.3), so pairing of `1`-singular-value triplets (`μ` in
   Theorem 7) does not follow from Theorem 9 alone. -/
theorem IsConinvolutory.hsConjCanonical_svd_and_triplets {n n₁ n₂ : ℕ} (hn : n₁ + 2 * n₂ = n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsConinvolutory A)
    {lam : Fin n₁ → ℝ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ} (hP : IsHSConjParams lam τ μ)
    (hτ_gt : ∀ j, 1 < τ j) {V₀ : unitaryGroup (Fin n) ℂ}
    (hV₀ : A = (V₀ : Matrix (Fin n) (Fin n) ℂ) * hsConjCanonical hn lam τ μ *
      (V₀ : Matrix (Fin n) (Fin n) ℂ)ᵀ) :
    let e := hsSquareEquiv n₁ n₂ hn
    let colU : Fin n₁ ⊕ (Fin 2 × Fin n₂) → (Fin n → ℂ) :=
      fun z ↦ (V₀ : Matrix (Fin n) (Fin n) ℂ).col (e z)
    let σBlock : Fin n₁ ⊕ (Fin 2 × Fin n₂) → ℝ
      | Sum.inl _ => 1
      | Sum.inr (r, j) => if r = 0 then (τ j)⁻¹ else τ j
    (∀ i : Fin n₁,
      A *ᵥ star (colU (Sum.inl i)) = colU (Sum.inl i) ∧
      IsFullSingularTriplet A (colU (Sum.inl i)) (star (colU (Sum.inl i))) 1) ∧
    (∀ j : Fin n₂,
      1 < τ j ∧
      IsFullSingularTriplet A (colU (Sum.inr (0, j))) (star (colU (Sum.inr (1, j)))) (τ j) ∧
      IsFullSingularTriplet A (colU (Sum.inr (1, j))) (star (colU (Sum.inr (0, j)))) (τ j)⁻¹) ∧
    (∃ (Usvd Vsvd : unitaryGroup (Fin n) ℂ),
      (∀ k, 0 ≤ (σBlock ∘ e.symm) k) ∧
      A = (Usvd : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun k ↦ ((σBlock ∘ e.symm) k : ℂ)) * (Vsvd : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      (Finset.univ.filter fun k : Fin n ↦
        1 < (toEuclideanLin A).singularValues k).card = n₂) := by
  intro e colU σBlock
  obtain ⟨_, hτ_pos, _⟩ := isHSConjParams_iff.mp hP
  obtain ⟨hlam, _, _, _, _, hprod⟩ := hA.hsConjCanonical_params hn hP ⟨V₀, hV₀⟩
  obtain ⟨htInl, htInr, Usvd, Vsvd, hσ_nonneg, hA_svd⟩ := hsConjCanonical_p2_svd hn V₀ hV₀ 1 1
    (by rw [Matrix.one_mul]; congr 1; funext i; simp [hlam i]) zero_le_one hτ_pos (Or.inl rfl)
    (fun j ↦ by simpa using hprod j)
  refine ⟨fun i ↦ ⟨by simpa using (htInl i).1.2.2.2, htInl i⟩, fun j ↦ ?_,
    Usvd, Vsvd, hσ_nonneg, hA_svd, ?_⟩
  · have h2 := htInr j; simp only [Complex.ofReal_one, one_smul] at h2; exact ⟨hτ_gt j, h2⟩
  · rw [singularValues_filter_card_of_unordered_svd hσ_nonneg hA_svd (fun r ↦ 1 < r)]
    suffices hbij : (Finset.univ : Finset (Fin n₂)).card =
        (Finset.univ.filter fun k : Fin n ↦ 1 < hsConjModSigma 1 τ (e.symm k)).card by
      rw [← hbij, Finset.card_fin]
    refine Finset.card_bij (fun j _ ↦ e (Sum.inr (1, j))) (fun j _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [e.symm_apply_apply]; simpa [hsConjModSigma] using hτ_gt j)
      (fun _ _ _ _ heq ↦ (Prod.ext_iff.mp (Sum.inr.inj (e.injective heq))).2) (fun k hk ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rcases hx : e.symm k with i | ⟨p, j⟩ <;> rw [hx] at hk
    · change 1 < (1 : ℝ) at hk; linarith
    · fin_cases p
      · have := inv_lt_one_of_one_lt₀ (hτ_gt j); simp [hsConjModSigma] at hk; linarith
      · exact ⟨j, Finset.mem_univ _, (e.symm_apply_eq.mp hx).symm⟩

/-- **Consimilarity to `1` (`IsCondiagonalizable`) via Eq. (4.3)**: if `A` is coninvolutory
and unitarily congruent to `hsConjCanonical hn lam τ μ` (`IsHSConjParams`), then
`IsConsimilar A 1` and `IsCondiagonalizable A`. -/
theorem IsConinvolutory.hsConjCanonical_isConsimilar_one {n n₁ n₂ : ℕ} (hn : n₁ + 2 * n₂ = n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsConinvolutory A)
    {lam : Fin n₁ → ℝ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ} (hP : IsHSConjParams lam τ μ)
    (hUC : IsUnitarilyCongruent A (hsConjCanonical hn lam τ μ)) :
    IsConsimilar A 1 ∧ IsCondiagonalizable A := by
  have hcon := (isConinvolutory_of_unitarilyCongruent_iff hUC).mpr
    ((hsConjCanonical_isConinvolutory_iff hn hP).mpr (by
      obtain ⟨hlam, _, _, hμ, _, _⟩ := hA.hsConjCanonical_params hn hP hUC; exact ⟨hlam, hμ⟩))
  exact ⟨hcon.isConsimilar_one, hcon.isCondiagonalizable⟩

/-- **Parameter comparison with Theorem 7 (`coninvolTSigma` vs Eq. (4.3),
lines 828–831)**: comparing a normalized coninvolutory Eq. (4.3) canonical form (`1 < τ j`,
`lam i = 1`) against any canonical SVD `coninvolTSigma ν μ₀ δ η` gives `ν = n₂`,
`2 * μ₀ + δ + η = n₁` (counting all singular values `1`, showing why `1`-blocks cannot separate
`μ₀` paired `(1, 1)` blocks from `δ + η` collapsed `1 × 1` blocks), and equality of the `> 1`
singular-value multisets `Multiset.map s Finset.univ.val = Multiset.map τ Finset.univ.val`. -/
theorem IsConinvolutory.hsConjCanonical_param_comparison {n n₁ n₂ ν μ₀ δ η : ℕ}
    (hn : n₁ + 2 * n₂ = n) (hdim : ν + μ₀ + δ + (ν + μ₀ + η) = n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsConinvolutory A)
    {lam : Fin n₁ → ℝ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ} (hP : IsHSConjParams lam τ μ)
    (hτ_gt : ∀ j, 1 < τ j) (hUC : IsUnitarilyCongruent A (hsConjCanonical hn lam τ μ))
    {s : Fin ν → ℝ} (hs_gt : ∀ j, 1 < s j) {U V : unitaryGroup (Fin n) ℂ}
    (hA_svd : A = (U : Matrix (Fin n) (Fin n) ℂ) * coninvolSigma ν μ₀ δ η hdim s *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    ν = n₂ ∧ 2 * μ₀ + δ + η = n₁ ∧
      Multiset.map s Finset.univ.val = Multiset.map τ Finset.univ.val := by
  have hs_pos : ∀ j, 0 < s j := fun j ↦ lt_trans zero_lt_one (hs_gt j)
  rcases isUnitarilyCongruent_iff.mp hUC with ⟨V₀, hV₀⟩
  obtain ⟨_, _, Usvd, Vsvd, hσ_hs_nonneg, hA_svd_hs, hν_hs⟩ :=
    hA.hsConjCanonical_svd_and_triplets hn hP hτ_gt hV₀
  have hσ_svd_nonneg : ∀ k : Fin n,
      0 ≤ involSigmaVec s ((involBlockEquiv ν μ₀ δ η hdim).symm k) := fun k ↦ by
    rcases (involBlockEquiv ν μ₀ δ η hdim).symm k with j | j | i | j | j | i <;>
      first | exact (hs_pos j).le | exact (inv_pos.mpr (hs_pos j)).le | exact zero_le_one
  have hA_svd' : A = (U : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun k ↦ (involSigmaVec s ((involBlockEquiv ν μ₀ δ η hdim).symm k) : ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by simpa [coninvolSigma_def, involSigma_def] using hA_svd
  have hν_svd : (Finset.univ.filter fun k : Fin n ↦
      1 < (toEuclideanLin A).singularValues k).card = ν := by
    rw [singularValues_filter_card_of_unordered_svd hσ_svd_nonneg hA_svd' (1 < ·),
      card_involSigma_gt_one hdim s (1 < ·) (lt_irrefl 1)
        fun j h ↦ (inv_lt_one_of_one_lt₀ (hs_gt j)).not_gt h]
    exact (congrArg Finset.card (Finset.filter_eq_self.mpr fun j _ ↦ hs_gt j)).trans
      (Finset.card_fin ν)
  let e := hsSquareEquiv n₁ n₂ hn
  refine ⟨hν_svd.symm.trans hν_hs, by have := hν_svd.symm.trans hν_hs; omega,
    multiset_eq_of_gt_one_counts hs_gt hτ_gt fun r hr ↦ ?_⟩
  rw [← (card_involSigma_gt_one hdim s (· = r) hr.ne
      fun j h ↦ ((inv_lt_one_of_one_lt₀ (hs_gt j)).trans hr).ne h),
    ← singularValues_filter_card_of_unordered_svd hσ_svd_nonneg hA_svd' (· = r),
    singularValues_filter_card_of_unordered_svd (fun k ↦ hσ_hs_nonneg k)
      (hA_svd_hs : A = (Usvd : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun k ↦ (hsConjModSigma 1 τ (e.symm k) : ℂ)) *
        (Vsvd : Matrix (Fin n) (Fin n) ℂ)ᴴ) (· = r)]
  exact card_hsConjSigma_eq_of_gt_one hn 1 le_rfl (fun j ↦ (hτ_gt j).le) r hr

end ConinvolutorySpecialization

/-! ### 5. Skew-Coninvolutory Specialization (Section 5, lines 893–894) -/

section SkewConinvolutorySpecialization

private lemma isSkewConinvolutory_of_unitarilyCongruent_iff {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hUC : IsUnitarilyCongruent A B) :
    IsSkewConinvolutory A ↔ IsSkewConinvolutory B :=
  ⟨fun hA ↦ (isUnitarilyConsimilar_iff_isUnitarilyCongruent.mpr
      hUC.symm).isConsimilar.isSkewConinvolutory hA,
   fun hB ↦ (isUnitarilyConsimilar_iff_isUnitarilyCongruent.mpr
      hUC).isConsimilar.isSkewConinvolutory hB⟩

/-- Equivalence characterizing when `hsConjCanonical hn lam τ μ` with admissible parameters
`IsHSConjParams lam τ μ` is skew-coninvolutory (`A * A.map star = -1`). -/
theorem hsConjCanonical_isSkewConinvolutory_iff {n₁ n₂ n : ℕ} (hn : n₁ + 2 * n₂ = n)
    {lam : Fin n₁ → ℝ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ} (hP : IsHSConjParams lam τ μ) :
    IsSkewConinvolutory (hsConjCanonical hn lam τ μ) ↔
      n₁ = 0 ∧ (∀ j, μ j = -((τ j : ℂ) ^ 2)⁻¹) := by
  obtain ⟨_, hτ_pos, _⟩ := isHSConjParams_iff.mp hP; let e := hsSquareEquiv n₁ n₂ hn
  constructor
  · intro hskew; have hdiag := isSkewConinvolutory_iff.mp hskew
    rw [hsConjCanonical_mul_map_conj] at hdiag
    have hn1 : n₁ = 0 := by
      by_contra hne; let i0 : Fin n₁ := ⟨0, Nat.pos_of_ne_zero hne⟩
      have he := congr_fun₂ hdiag (e (Sum.inl i0)) (e (Sum.inl i0))
      simp only [diagonal_apply_eq, Function.comp_apply, Matrix.neg_apply, Matrix.one_apply_eq,
        ← Complex.ofReal_one, ← Complex.ofReal_neg] at he
      rw [e.symm_apply_apply, Sum.elim_inl] at he
      nlinarith [sq_nonneg (lam i0), Complex.ofReal_inj.mp he]
    refine ⟨hn1, fun j ↦ ?_⟩
    have he := congr_fun₂ hdiag (e (Sum.inr (1, j))) (e (Sum.inr (1, j)))
    simp only [diagonal_apply_eq, Function.comp_apply, Matrix.neg_apply,
      Matrix.one_apply_eq] at he
    rw [e.symm_apply_apply, Sum.elim_inr] at he
    have he1 : (τ j : ℂ) ^ 2 * μ j = -1 := by simpa using he
    exact neg_inj.mp ((eq_inv_of_mul_eq_one_right (by rw [mul_neg, he1, neg_neg])).trans
      (neg_neg _).symm)
  · rintro ⟨rfl, hμ⟩; rw [isSkewConinvolutory_iff, hsConjCanonical_mul_map_conj]
    ext a b; by_cases hab : a = b
    · subst hab; simp only [diagonal_apply_eq, Function.comp_apply, Matrix.neg_apply,
        Matrix.one_apply_eq]
      rcases e.symm a with i | ⟨r, j⟩; · exact i.elim0
      have hmul : (τ j : ℂ) ^ 2 * μ j = -1 := by rw [hμ j, mul_neg,
        mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hτ_pos j).ne'))]
      have hst : (τ j : ℂ) ^ 2 * star (μ j) = -1 := by
        simpa [← Complex.ofReal_pow] using congrArg star hmul
      fin_cases r <;> simp_all
    · simp [hab]

/-- **Skew-coninvolutory specialization of Theorem 9 (Section 5
lines 893–894)**: if `A` is skew-coninvolutory (`A * A.map star = -1`) and unitarily congruent to
`hsConjCanonical hn lam τ μ` with `IsHSConjParams lam τ μ`, then `n₁ = 0` (`IsEmpty (Fin n₁)`),
`Even n`, and every `2 × 2` block satisfies `(τ j : ℂ) ^ 2 * μ j = -1`,
`μ j = -((τ j : ℂ) ^ 2)⁻¹`, `(μ j).re < 0`, `(μ j).im = 0`, and
`(τ j : ℂ) * μ j = -(τ j : ℂ)⁻¹`. -/
theorem IsSkewConinvolutory.hsConjCanonical_params {n n₁ n₂ : ℕ} (hn : n₁ + 2 * n₂ = n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsSkewConinvolutory A)
    {lam : Fin n₁ → ℝ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ} (hP : IsHSConjParams lam τ μ)
    (hUC : IsUnitarilyCongruent A (hsConjCanonical hn lam τ μ)) :
    n₁ = 0 ∧ IsEmpty (Fin n₁) ∧ Even n ∧ (∀ j, (τ j : ℂ) ^ 2 * μ j = -1) ∧
      (∀ j, μ j = -((τ j : ℂ) ^ 2)⁻¹) ∧ (∀ j, (μ j).re < 0 ∧ (μ j).im = 0) ∧
      (∀ j, (τ j : ℂ) * μ j = -(τ j : ℂ)⁻¹) := by
  obtain ⟨_, hτ_pos, _⟩ := isHSConjParams_iff.mp hP
  obtain ⟨hn1, hμ⟩ := (hsConjCanonical_isSkewConinvolutory_iff hn hP).mp
    ((isSkewConinvolutory_of_unitarilyCongruent_iff hUC).mp hA)
  have hempty : IsEmpty (Fin n₁) := by subst hn1; infer_instance
  refine ⟨hn1, hempty, ⟨n₂, by omega⟩, fun j ↦ by rw [hμ j, mul_neg,
    mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hτ_pos j).ne'))], hμ,
    fun j ↦ ?_, fun j ↦ ?_⟩
  · have hof : μ j = ((-((τ j ^ 2)⁻¹) : ℝ) : ℂ) := by
      rw [hμ j, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.ofReal_neg]
    rw [hof, Complex.ofReal_re, Complex.ofReal_im, neg_lt_zero]
    exact ⟨inv_pos.mpr (sq_pos_of_pos (hτ_pos j)), rfl⟩
  · have hτ_ne : (τ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hτ_pos j).ne'
    rw [hμ j, mul_neg, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hτ_ne, one_mul]

/-- **Normalized skew-coninvolutory form with `1 ≤ τ j` (lines 893–894)**: applying
`hsConjCanonical_isUnitarilyCongruent_swap` on blocks with `τ j < 1` transforms `hsConjCanonical`
into an equivalent skew-coninvolutory canonical form with `n₁ = 0`, `1 ≤ τ j`, and
`μ j = -((τ j : ℂ) ^ 2)⁻¹`. -/
theorem IsSkewConinvolutory.hsConjCanonical_norm_params {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsSkewConinvolutory A) :
    ∃ (n₂ : ℕ) (hn : 0 + 2 * n₂ = n) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ),
      IsHSConjParams Fin.elim0 τ μ ∧ (∀ j, 1 ≤ τ j) ∧
        (∀ j, μ j = -((τ j : ℂ) ^ 2)⁻¹) ∧
        (∀ j, (μ j).re < 0 ∧ -1 ≤ (μ j).re ∧ (μ j).im = 0) ∧
        IsUnitarilyCongruent A (hsConjCanonical hn Fin.elim0 τ μ) := by
  obtain ⟨n₁, n₂, hn₀, lam₀, τ₀, μ₀, hP₀, hUC₀⟩ :=
    exists_unitarilyCongruent_hsConjCanonical_of_isStarNormal_mul (by
      rw [hA.conj_mul_self]; exact (IsStarNormal.one).neg)
  obtain ⟨hn1, _, _, _, hμ₀, _, _⟩ := hA.hsConjCanonical_params hn₀ hP₀ hUC₀; subst hn1
  have hlam₀ : lam₀ = Fin.elim0 := funext fun i ↦ i.elim0; subst hlam₀
  obtain ⟨τ, μ, hP, hτ_ge, _, hτ_nlt, hμ_or, hswap⟩ :=
    hsConjCanonical_swap_ge_one hn₀ (-1) (by simp) hP₀ (fun j ↦ by rw [hμ₀ j, neg_one_mul])
  have hμ_eq : ∀ j, μ j = -((τ j : ℂ) ^ 2)⁻¹ := fun j ↦ by
    rcases hμ_or j with h | ⟨hge, h⟩; · simpa using h
    · rw [h, hτ_nlt j hge, hμ₀ j]
  refine ⟨n₂, hn₀, τ, μ, hP, hτ_ge, hμ_eq, fun j ↦ ?_, hUC₀.trans hswap⟩
  have hof : μ j = ((-((τ j ^ 2)⁻¹) : ℝ) : ℂ) := by
    rw [hμ_eq j, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.ofReal_neg]
  rw [hof, Complex.ofReal_re, Complex.ofReal_im, neg_lt_zero, neg_le_neg_iff]
  exact ⟨inv_pos.mpr (sq_pos_of_pos ((isHSConjParams_iff.mp hP).2.1 j)),
    inv_le_one_of_one_le₀ (by nlinarith [hτ_ge j]), rfl⟩

/-- **Block SVD of a skew-coninvolutory `2 × 2` block `hsTwoBlock τ (-((τ : ℂ) ^ 2)⁻¹)`
(Section 5 lines 893–894)**: `hsTwoBlock τ (-((τ : ℂ) ^ 2)⁻¹) = I₂ * diag(τ, τ⁻¹) * Zᴴ` where
`Z = !![0, -1; 1, 0]` is unitary, giving paired full singular triplets `(e₀, e₁, τ)` and
`(e₁, -e₀, τ⁻¹)` (`-e₀ = -star e₀`, matching `(u, v, σ) ↔ (-\overline{v}, \overline{u}, σ⁻¹)`).
-/
theorem hsTwoBlock_skewConinvolutory_svd (τ : ℝ) (hτ : 0 < τ) :
    let Z : unitaryGroup (Fin 2) ℂ :=
      ⟨Matrix.of ![![(0 : ℂ), -1], ![1, 0]], by
        rw [mem_unitaryGroup_iff, star_eq_conjTranspose]; ext a b; fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]⟩
    hsTwoBlock τ (-((τ : ℂ) ^ 2)⁻¹) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) * diagonal ![(τ : ℂ), (τ⁻¹ : ℂ)] *
          (Z : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ∧
      IsFullSingularTriplet (hsTwoBlock τ (-((τ : ℂ) ^ 2)⁻¹)) ![1, 0] ![0, 1] τ ∧
      IsFullSingularTriplet (hsTwoBlock τ (-((τ : ℂ) ^ 2)⁻¹)) ![0, 1] ![-1, 0] τ⁻¹ :=
  hsTwoBlock_skewInvolutory_svd τ hτ

/-- **Consimilarity of a skew-coninvolutory `2 × 2` block to `-J₁` (cf. Corollary 11)**: for
`0 < τ`, `hsTwoBlock τ (-((τ : ℂ) ^ 2)⁻¹)` is consimilar to `-skewConinvolJ 1`. -/
theorem hsTwoBlock_skewConinvolutory_isConsimilar_J (τ : ℝ) (hτ : 0 < τ) :
    IsConsimilar (hsTwoBlock τ (-((τ : ℂ) ^ 2)⁻¹)) (-skewConinvolJ 1) := by
  have hτ_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  let Z : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(Real.sqrt τ : ℂ), -((Real.sqrt τ)⁻¹ : ℂ)]
  have hZ_unit : IsUnit Z := by
    rw [TauCeti.isUnit_diagonal_iff, Pi.isUnit_iff]; intro i
    fin_cases i <;> simp [(Real.sqrt_pos.mpr hτ).ne']
  have hZ_inv : (Z.map (starRingEnd ℂ))⁻¹ =
      diagonal ![((Real.sqrt τ)⁻¹ : ℂ), -(Real.sqrt τ : ℂ)] := by
    rw [show Z.map (starRingEnd ℂ) = Z from by ext i j; fin_cases i <;> fin_cases j <;> simp [Z]]
    refine Matrix.inv_eq_right_inv ?_; rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1
    funext i; fin_cases i <;> dsimp <;> norm_cast
    · rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hτ).ne']
    · rw [neg_mul_neg, inv_mul_cancel₀ (Real.sqrt_pos.mpr hτ).ne']
  have hJ1 : (-skewConinvolJ 1 : Matrix (Fin 2) (Fin 2) ℂ) = !![(0 : ℂ), -1; 1, 0] := by
    ext i j; rw [Matrix.neg_apply, skewConinvolJ_def, reindex_apply, submatrix_apply]
    have h0 : (skewConinvolEquiv 1).symm 0 = Sum.inl 0 := skewConinvolEquiv_symm_inl 1 0
    have h1 : (skewConinvolEquiv 1).symm 1 = Sum.inr 0 := by
      simpa using skewConinvolEquiv_symm_inr 1 0
    fin_cases i <;> fin_cases j <;> simp [h0, h1]
  have hsq : (Real.sqrt τ : ℂ) * (Real.sqrt τ : ℂ) = (τ : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt hτ.le
  have hsq_inv : ((Real.sqrt τ)⁻¹ : ℂ) * ((Real.sqrt τ)⁻¹ : ℂ) = (τ : ℂ)⁻¹ := by
    norm_cast; rw [← mul_inv, Real.mul_self_sqrt hτ.le]
  refine ⟨Z, hZ_unit, ?_⟩; rw [hZ_inv, hJ1]
  ext a b; fin_cases a <;> fin_cases b
  · simp [Z, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Z, Matrix.mul_apply, Fin.sum_univ_two, hsq]
  · suffices (τ : ℂ) * ((τ : ℂ) ^ 2)⁻¹ = ((Real.sqrt τ)⁻¹ : ℂ) * ((Real.sqrt τ)⁻¹ : ℂ) by
      simpa [Z, Matrix.mul_apply, Fin.sum_univ_two] using this
    rw [hsq_inv]; field_simp [hτ_ne]
  · simp [Z, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Skew-coninvolutory SVD modification from Eq. (4.3) (Section 5 lines 893–894)**:
if `A` is skew-coninvolutory and `A = V₀ * hsConjCanonical hn lam τ μ * V₀ᵀ` with
`IsHSConjParams lam τ μ` and `1 ≤ τ j` (via `hsTwoBlock_isUnitarilyCongruent_inv_norm`),
then `n₁ = 0` and the columns `u_z := V₀.col (e z)` give paired full singular triplets
`(v_j, star w_j, τ j)` and `(w_j, -star v_j, (τ j)⁻¹)` on each `2 × 2` block together with an
explicit global unitary SVD `A = U_svd * diagonal σ * V_svdᴴ` whose singular values equal
`((τ j)⁻¹, τ j)`. -/
theorem IsSkewConinvolutory.hsConjCanonical_svd_and_triplets {n n₁ n₂ : ℕ} (hn : n₁ + 2 * n₂ = n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsSkewConinvolutory A)
    {lam : Fin n₁ → ℝ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ} (hP : IsHSConjParams lam τ μ)
    (hτ_ge : ∀ j, 1 ≤ τ j) {V₀ : unitaryGroup (Fin n) ℂ}
    (hV₀ : A = (V₀ : Matrix (Fin n) (Fin n) ℂ) * hsConjCanonical hn lam τ μ *
      (V₀ : Matrix (Fin n) (Fin n) ℂ)ᵀ) :
    let e := hsSquareEquiv n₁ n₂ hn
    let colU : Fin n₁ ⊕ (Fin 2 × Fin n₂) → (Fin n → ℂ) :=
      fun z ↦ (V₀ : Matrix (Fin n) (Fin n) ℂ).col (e z)
    let σBlock : Fin n₁ ⊕ (Fin 2 × Fin n₂) → ℝ
      | Sum.inl _ => 0
      | Sum.inr (r, j) => if r = 0 then (τ j)⁻¹ else τ j
    n₁ = 0 ∧
    (∀ j : Fin n₂,
      1 ≤ τ j ∧
      IsFullSingularTriplet A (colU (Sum.inr (0, j))) (star (colU (Sum.inr (1, j)))) (τ j) ∧
      IsFullSingularTriplet A (colU (Sum.inr (1, j)))
        (-star (colU (Sum.inr (0, j)))) (τ j)⁻¹) ∧
    (∃ (Usvd Vsvd : unitaryGroup (Fin n) ℂ),
      (∀ k, 0 ≤ (σBlock ∘ e.symm) k) ∧
      A = (Usvd : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun k ↦ ((σBlock ∘ e.symm) k : ℂ)) * (Vsvd : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
  intro e colU σBlock
  obtain ⟨_, hτ_pos, _⟩ := isHSConjParams_iff.mp hP
  obtain ⟨hn1, hempty, _, _, _, _, hprod⟩ := hA.hsConjCanonical_params hn hP ⟨V₀, hV₀⟩
  obtain ⟨_, htInr, Usvd, Vsvd, hσ_nonneg, hA_svd⟩ := hsConjCanonical_p2_svd hn V₀ hV₀ 0 (-1)
    (by ext i; exact (hempty.false i).elim) le_rfl hτ_pos (Or.inr rfl)
    (fun j ↦ by simpa using hprod j)
  refine ⟨hn1, fun j ↦ ⟨hτ_ge j, (htInr j).1, ?_⟩, Usvd, Vsvd, hσ_nonneg, hA_svd⟩
  have ht0 := (htInr j).2.neg
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, neg_neg] using ht0

/-- **Consimilarity of skew-coninvolutory Eq. (4.3) to `-J_{n₂}`**:
if `A` is skew-coninvolutory and unitarily congruent to `hsConjCanonical hn lam τ μ`
(`IsHSConjParams`), then `n₁ = 0`, `2 * n₂ = n`, and `A` is consimilar to
`-skewConinvolJ n₂`. -/
theorem IsSkewConinvolutory.hsConjCanonical_isConsimilar_neg_J {n n₁ n₂ : ℕ}
    (hn : n₁ + 2 * n₂ = n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsSkewConinvolutory A)
    {lam : Fin n₁ → ℝ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ} (hP : IsHSConjParams lam τ μ)
    (hUC : IsUnitarilyCongruent A (hsConjCanonical hn lam τ μ)) :
    n₁ = 0 ∧ ∃ hn2 : 2 * n₂ = n,
      IsConsimilar (Matrix.reindex (finCongr hn2.symm) (finCongr hn2.symm) A)
        (-skewConinvolJ n₂) := by
  obtain ⟨hn1, _, _, _, _, _, _⟩ := hA.hsConjCanonical_params hn hP hUC
  have hn2 : 2 * n₂ = n := by omega
  let e := finCongr hn2.symm
  have hAre : IsSkewConinvolutory (Matrix.reindex e e A) := by
    rw [isSkewConinvolutory_iff,
      show (Matrix.reindex e e A).map (starRingEnd ℂ) =
        Matrix.reindex e e (A.map (starRingEnd ℂ)) from rfl,
      ← reindex_mul, isSkewConinvolutory_iff.mp hA]
    ext i j; by_cases hij : i = j <;> simp [hij]
  obtain ⟨_, _, _, _, _, hcon⟩ := hAre.exists_unitarilyConsimilar_and_isConsimilar_neg_J
  exact ⟨hn1, hn2, hcon⟩

/-- **Parameter comparison with Corollary 11 (`skewConinvolTSigma` vs
Eq. (4.3), Section 5 lines 893–894)**: comparing a normalized skew-coninvolutory
Eq. (4.3) canonical form (`1 ≤ τ j`, `n₁ = 0`, `2 * n₂ = n`) against any canonical SVD
`skewConinvolTSigma s` (`1 ≤ s j`) gives `n₁ = 0`, `n₂ = m` (where `n = 2 * m`), and equality of
the `≥ 1` singular-value multisets
`Multiset.map s Finset.univ.val = Multiset.map τ Finset.univ.val`. -/
theorem IsSkewConinvolutory.hsConjCanonical_param_comparison {m n₁ n₂ : ℕ}
    (hn : n₁ + 2 * n₂ = 2 * m) {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hA : IsSkewConinvolutory A) {lam : Fin n₁ → ℝ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ}
    (hP : IsHSConjParams lam τ μ) (hτ_ge : ∀ j, 1 ≤ τ j)
    (hUC : IsUnitarilyCongruent A (hsConjCanonical hn lam τ μ))
    {s : Fin m → ℝ} (hs_ge : ∀ j, 1 ≤ s j) {U V : unitaryGroup (Fin (2 * m)) ℂ}
    (hA_svd : A = (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) * skewConinvolSigma s *
      (V : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᴴ) :
    n₁ = 0 ∧ n₂ = m ∧ Multiset.map s Finset.univ.val = Multiset.map τ Finset.univ.val := by
  have hs_pos : ∀ j, 0 < s j := fun j ↦ lt_of_lt_of_le zero_lt_one (hs_ge j)
  rcases isUnitarilyCongruent_iff.mp hUC with ⟨V₀, hV₀⟩
  obtain ⟨hn1, _, Usvd, Vsvd, hσ_hs_nonneg, hA_svd_hs⟩ :=
    hA.hsConjCanonical_svd_and_triplets hn hP hτ_ge hV₀
  have hσ_svd_nonneg : ∀ k : Fin (2 * m),
      0 ≤ Sum.elim s (fun j ↦ (s j)⁻¹) ((skewConinvolEquiv m).symm k) := fun k ↦ by
    rcases (skewConinvolEquiv m).symm k with j | j <;>
      [exact (hs_pos j).le; exact (inv_pos.mpr (hs_pos j)).le]
  have hdiag_eq : skewConinvolSigma s = diagonal (fun k : Fin (2 * m) ↦
      ((Sum.elim s (fun j ↦ (s j)⁻¹) ((skewConinvolEquiv m).symm k) : ℝ) : ℂ)) := by
    rw [skewConinvolSigma_def]; congr 1; funext k
    rcases (skewConinvolEquiv m).symm k with j | j <;> simp
  have hA_svd'' : A = (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) * diagonal (fun k ↦
      ((Sum.elim s (fun j ↦ (s j)⁻¹) ((skewConinvolEquiv m).symm k) : ℝ) : ℂ)) *
      (V : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᴴ := by rwa [← hdiag_eq]
  let e := hsSquareEquiv n₁ n₂ hn
  refine ⟨hn1, by omega, Multiset.ext.mpr fun r ↦ ?_⟩
  rw [Multiset.count_map, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
    ← Finset.filter_val, ← Finset.card_def]; simp_rw [eq_comm (a := r)]
  by_cases hr : 1 ≤ r
  · by_cases hr1 : r = 1
    · subst hr1; subst hn1
      have hs1 := singularValues_filter_card_of_unordered_svd hσ_svd_nonneg hA_svd'' (· = 1)
      have hτ1 := singularValues_filter_card_of_unordered_svd (fun k ↦ hσ_hs_nonneg k)
        (hA_svd_hs : A = (Usvd : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) *
          diagonal (fun k ↦ (hsConjModSigma 0 τ (e.symm k) : ℂ)) *
          (Vsvd : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᴴ) (· = 1)
      let eSk : Fin (2 * m) ≃ Fin 2 × Fin m := (skewConinvolEquiv m).symm.trans
        { toFun := Sum.elim (0, ·) (1, ·)
          invFun := fun ⟨p, j⟩ ↦ if p = 0 then Sum.inl j else Sum.inr j
          left_inv := fun x ↦ by rcases x with j | j <;> simp
          right_inv := fun ⟨p, j⟩ ↦ by fin_cases p <;> rfl }
      let eHs : Fin (2 * m) ≃ Fin 2 × Fin n₂ := e.symm.trans
        { toFun := Sum.elim Fin.elim0 id, invFun := Sum.inr
          left_inv := fun x ↦ by rcases x with i | p <;> [exact i.elim0; rfl]
          right_inv := fun _ ↦ rfl }
      have hs_eq := card_inv_pair_eq_one eSk
        (fun k ↦ Sum.elim s (fun j ↦ (s j)⁻¹) ((skewConinvolEquiv m).symm k)) s
        fun p j ↦ by fin_cases p <;> simp [eSk]
      have hτ_eq := card_inv_pair_eq_one eHs (fun k ↦ hsConjModSigma 0 τ (e.symm k)) τ
        fun p j ↦ by
          change hsConjModSigma (n₁ := 0) 0 τ (e.symm (e (Sum.inr (p, j)))) = 1 ↔ τ j = 1
          rw [e.symm_apply_apply]; fin_cases p <;> simp [hsConjModSigma]
      change _ = (Finset.univ.filter fun k ↦ hsConjModSigma 0 τ (e.symm k) = 1).card at hτ1
      rw [hs_eq] at hs1; rw [hτ_eq] at hτ1; omega
    · have hr_gt : 1 < r := lt_of_le_of_ne hr (Ne.symm hr1)
      rw [← card_skewConinvolSigma_eq_gt_one hs_ge r hr_gt,
        ← singularValues_filter_card_of_unordered_svd hσ_svd_nonneg hA_svd'' (· = r),
        singularValues_filter_card_of_unordered_svd (fun k ↦ hσ_hs_nonneg k)
          (hA_svd_hs : A = (Usvd : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) *
            diagonal (fun k ↦ (hsConjModSigma 0 τ (e.symm k) : ℂ)) *
            (Vsvd : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᴴ) (· = r)]
      exact card_hsConjSigma_eq_of_gt_one hn 0 zero_le_one hτ_ge r hr_gt
  · have h1 : (Finset.univ.filter fun j : Fin m ↦ s j = r) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ h ↦ hr (h ▸ hs_ge j)
    have h2 : (Finset.univ.filter fun j : Fin n₂ ↦ τ j = r) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ h ↦ hr (h ▸ hτ_ge j)
    simp [h1, h2]

end SkewConinvolutorySpecialization

/-! ### 6. Concrete Non-Normal Non-Vacuity Witnesses -/

section Witnesses

private lemma hsConjCanonical_not_isStarNormal_of_zero_block {n₁ n₂ n : ℕ}
    (hn : n₁ + 2 * n₂ = n) (hn₂ : 0 < n₂) (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ)
    (h10 : ‖(τ ⟨0, hn₂⟩ : ℂ) * μ ⟨0, hn₂⟩‖ ≠ ‖(τ ⟨0, hn₂⟩ : ℂ)‖) :
    ¬ IsStarNormal (hsConjCanonical hn lam τ μ) := by
  intro ⟨h⟩; let e := hsSquareEquiv n₁ n₂ hn; let j0 : Fin n₂ := ⟨0, hn₂⟩
  have hL := congr_fun₂ (hsConjCanonical_transpose_mul_map_conj hn lam τ μ)
    (e (Sum.inr (0, j0))) (e (Sum.inr (0, j0)))
  have hR := congr_fun₂ (hsConjCanonical_mul_conjTranspose hn lam τ μ)
    (e (Sum.inr (0, j0))) (e (Sum.inr (0, j0)))
  have hnorm_eq :
      (hsConjCanonical hn lam τ μ)ᵀ * (hsConjCanonical hn lam τ μ).map (starRingEnd ℂ) =
      (hsConjCanonical hn lam τ μ * (hsConjCanonical hn lam τ μ)ᴴ).map (starRingEnd ℂ) := by
    have heq := h.eq; rw [star_eq_conjTranspose] at heq
    rw [← conjTranspose_map_conj, ← map_conj_mul, ← heq, map_conj_mul]
  have hL0 := congr_fun₂ hnorm_eq (e (Sum.inr (0, j0))) (e (Sum.inr (0, j0)))
  rw [hL, map_apply, hR] at hL0; simp only [diagonal_apply_eq, Function.comp_apply] at hL0
  rw [e.symm_apply_apply, Sum.elim_inr] at hL0
  have hsq_eq : ‖(τ j0 : ℂ) * μ j0‖ ^ 2 = ‖(τ j0 : ℂ)‖ ^ 2 := by
    simpa [norm_mul, mul_pow, Complex.norm_real] using Complex.ofReal_inj.mp (by simpa using hL0)
  exact h10 ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq)

/-- Concrete `5 × 5` non-normal, non-coninvolutory, non-skew-coninvolutory matrix `H` with normal
`H.map (starRingEnd ℂ) * H`, realizing Eq. (4.3) parameters `n₁ = 1` (`lam = ![2]`) and
`n₂ = 2` (`τ = ![3, 2]`, `μ = ![2 * Complex.I, -1]`) — including both a non-real `μ` block and a
`μ = -1` block. -/
noncomputable def hsConjWitness5 : Matrix (Fin 5) (Fin 5) ℂ :=
  hsConjCanonical (n₁ := 1) (n₂ := 2) rfl ![2] ![3, 2] ![2 * Complex.I, -1]

/-- Definitional expansion of `hsConjWitness5`. -/
theorem hsConjWitness5_def : hsConjWitness5 =
    hsConjCanonical (n₁ := 1) (n₂ := 2) rfl ![2] ![3, 2] ![2 * Complex.I, -1] := by rfl

/-- Non-vacuity witness for Theorem 9: `hsConjWitness5` satisfies
`IsHSConjParams`, has normal `H.map (starRingEnd ℂ) * H`, is non-normal, non-coninvolutory, and
non-skew-coninvolutory. -/
theorem hsConjWitness5_properties :
    IsHSConjParams (![2] : Fin 1 → ℝ) (![3, 2] : Fin 2 → ℝ) (![2 * Complex.I, -1] : Fin 2 → ℂ) ∧
      IsStarNormal (hsConjWitness5.map (starRingEnd ℂ) * hsConjWitness5) ∧
      ¬ IsStarNormal hsConjWitness5 ∧
      ¬ IsConinvolutory hsConjWitness5 ∧
      ¬ IsSkewConinvolutory hsConjWitness5 := by
  have hP : IsHSConjParams (![2] : Fin 1 → ℝ) (![3, 2] : Fin 2 → ℝ)
      (![2 * Complex.I, -1] : Fin 2 → ℂ) :=
    isHSConjParams_iff.mpr ⟨fun i ↦ by fin_cases i; norm_num, fun j ↦ by fin_cases j <;> norm_num,
      fun j h ↦ by
        fin_cases j <;> [exact absurd (congrArg Complex.im h) (by norm_num); norm_num at h]⟩
  refine ⟨hP, isStarNormal_conj_mul_of_unitarilyCongruent_hsConjCanonical (n₁ := 1) (n₂ := 2) rfl
      (IsUnitarilyCongruent.refl _), hsConjCanonical_not_isStarNormal_of_zero_block (n₁ := 1)
      (n₂ := 2) rfl (by omega) ![2] ![3, 2] ![2 * Complex.I, -1] (by norm_num [norm_mul]),
    fun hcon ↦ by have h1 := (hcon.hsConjCanonical_params (n₁ := 1) (n₂ := 2) rfl hP
      (IsUnitarilyCongruent.refl _)).1 0; norm_num at h1,
    fun hskew ↦ by have hn1 := (hskew.hsConjCanonical_params (n₁ := 1) (n₂ := 2) rfl hP
      (IsUnitarilyCongruent.refl _)).1; norm_num at hn1⟩

/-- Concrete `4 × 4` non-normal coninvolutory matrix in Horn–Sergeichuk canonical form
Eq. (4.3) with `n₁ = 2` (`lam = ![1, 1]`) and `n₂ = 1` (`τ = ![2]`, `μ = ![(4 : ℂ)⁻¹]`). -/
noncomputable def hsConinvolWitness4 : Matrix (Fin 4) (Fin 4) ℂ :=
  hsConjCanonical (n₁ := 2) (n₂ := 1) rfl ![1, 1] ![2] ![(4 : ℂ)⁻¹]

/-- Definitional expansion of `hsConinvolWitness4`. -/
theorem hsConinvolWitness4_def : hsConinvolWitness4 =
    hsConjCanonical (n₁ := 2) (n₂ := 1) rfl ![1, 1] ![2] ![(4 : ℂ)⁻¹] := by rfl

/-- Non-vacuity witness for coninvolutory Eq. (4.3) specialization (lines 827–831):
`hsConinvolWitness4` satisfies `IsHSConjParams`, is coninvolutory, non-normal, consimilar to `1`,
and has singular values `2, 1, 1, 2⁻¹`. -/
theorem hsConinvolWitness4_properties :
    IsHSConjParams (![1, 1] : Fin 2 → ℝ) (![2] : Fin 1 → ℝ) (![(4 : ℂ)⁻¹] : Fin 1 → ℂ) ∧
      IsConinvolutory hsConinvolWitness4 ∧ ¬ IsStarNormal hsConinvolWitness4 ∧
      IsConsimilar hsConinvolWitness4 1 ∧ (Finset.univ.filter fun k : Fin 4 ↦
        1 < (toEuclideanLin hsConinvolWitness4).singularValues k).card = 1 := by
  have hP : IsHSConjParams (![1, 1] : Fin 2 → ℝ) (![2] : Fin 1 → ℝ) (![(4 : ℂ)⁻¹] : Fin 1 → ℂ) :=
    isHSConjParams_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
      fun j ↦ by fin_cases j; norm_num, fun j ↦ by fin_cases j; norm_num⟩
  have hcon : IsConinvolutory hsConinvolWitness4 :=
    (hsConjCanonical_isConinvolutory_iff (n₁ := 2) (n₂ := 1) rfl hP).mpr
      ⟨fun i ↦ by fin_cases i <;> rfl, fun j ↦ by fin_cases j; norm_num⟩
  rcases (hcon.hsConjCanonical_svd_and_triplets (n₁ := 2) (n₂ := 1) rfl hP
    (fun j ↦ by fin_cases j; norm_num) (V₀ := 1) (by simp [hsConinvolWitness4_def])).2.2 with
    ⟨_, _, _, _, hcnt⟩
  exact ⟨hP, hcon, hsConjCanonical_not_isStarNormal_of_zero_block (n₁ := 2) (n₂ := 1) rfl
    (by omega) ![1, 1] ![2] ![(4 : ℂ)⁻¹] (by norm_num), hcon.isConsimilar_one, hcnt⟩

/-- Concrete `4 × 4` non-normal skew-coninvolutory matrix in Horn–Sergeichuk canonical form
Eq. (4.3) with `n₁ = 0` and `n₂ = 2` (`τ = ![2, 1]`, `μ = ![-(4 : ℂ)⁻¹, -1]`),
exhibiting both a `τ > 1` block and a `τ = 1` (`μ = -1`) block. -/
noncomputable def hsSkewConinvolWitness4 : Matrix (Fin 4) (Fin 4) ℂ :=
  hsConjCanonical (n₁ := 0) (n₂ := 2) rfl Fin.elim0 ![2, 1] ![-(4 : ℂ)⁻¹, -1]

/-- Definitional expansion of `hsSkewConinvolWitness4`. -/
theorem hsSkewConinvolWitness4_def : hsSkewConinvolWitness4 =
    hsConjCanonical (n₁ := 0) (n₂ := 2) rfl Fin.elim0 ![2, 1] ![-(4 : ℂ)⁻¹, -1] := by rfl

/-- Non-vacuity witness for skew-coninvolutory Eq. (4.3) specialization (Section 5 lines
893–894): `hsSkewConinvolWitness4` satisfies `IsHSConjParams`, is skew-coninvolutory, non-normal,
and consimilar to `-skewConinvolJ 2`. -/
theorem hsSkewConinvolWitness4_properties :
    IsHSConjParams Fin.elim0 (![2, 1] : Fin 2 → ℝ) (![-(4 : ℂ)⁻¹, -1] : Fin 2 → ℂ) ∧
      IsSkewConinvolutory hsSkewConinvolWitness4 ∧ ¬ IsStarNormal hsSkewConinvolWitness4 ∧
      IsConsimilar hsSkewConinvolWitness4 (-skewConinvolJ 2) := by
  have hP : IsHSConjParams Fin.elim0 (![2, 1] : Fin 2 → ℝ) (![-(4 : ℂ)⁻¹, -1] : Fin 2 → ℂ) :=
    isHSConjParams_iff.mpr ⟨fun i ↦ i.elim0, fun j ↦ by fin_cases j <;> norm_num,
      fun j ↦ by fin_cases j <;> norm_num⟩
  have hskew : IsSkewConinvolutory hsSkewConinvolWitness4 :=
    (hsConjCanonical_isSkewConinvolutory_iff (n₁ := 0) (n₂ := 2) rfl hP).mpr
      ⟨rfl, fun j ↦ by fin_cases j <;> norm_num⟩
  obtain ⟨_, _, _, _, _, hcon⟩ :=
    @IsSkewConinvolutory.exists_unitarilyConsimilar_and_isConsimilar_neg_J
      2 hsSkewConinvolWitness4 hskew
  exact ⟨hP, hskew, hsConjCanonical_not_isStarNormal_of_zero_block (n₁ := 0) (n₂ := 2) rfl
    (by omega) Fin.elim0 ![2, 1] ![-(4 : ℂ)⁻¹, -1] (by norm_num), hcon⟩

end Witnesses

end Papers.arxiv_1905_11106
