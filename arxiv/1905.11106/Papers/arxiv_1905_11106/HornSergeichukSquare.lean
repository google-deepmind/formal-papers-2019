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

public import Papers.arxiv_1905_11106.InvolutorySVD
public import Papers.arxiv_1905_11106.SkewInvolutory
public import Papers.arxiv_1905_11106.HornSergeichukSquareBlocks

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Normal
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Horn–Sergeichuk Canonical Form: Involutory & Skew-Involutory Specializations

Involutory specialization (Eq. (2.5), Section 2 lines 593–641), skew-involutory
specialization (Section 3 lines 686–688), erratum resolution on unitary diagonalizability, and
concrete non-normal non-vacuity witnesses for Theorem 6 (with the
canonical carrier, classification theorem, and uniqueness re-exported from
`HornSergeichukSquareBlocks`), from Heike Faßbender and Martin Halwaß, *"A note on the singular
value decomposition of (skew-)involutory and (skew-)coninvolutory matrices"*
(`arXiv:1905.11106v2`), formalized under standard Lean axioms.

## Main declarations

- **Involutory specialization (Eq. (2.5))**:
  `IsInvolutory.hsSquareCanonical_params`, `hsTwoBlock_involutory_svd`,
  `hsTwoBlock_involutory_isConj_diag`, `hsTwoBlock_involutory_not_unitarilyDiagonalizable`,
  `IsInvolutory.hsSquareCanonical_svd_and_triplets`,
  `IsInvolutory.hsSquareCanonical_charpoly_and_isConj_diag`, and
  `IsInvolutory.hsSquareCanonical_param_comparison`.
- **Skew-involutory specialization**:
  `IsSkewInvolutory.hsSquareCanonical_params`, `hsTwoBlock_skewInvolutory_svd`,
  `hsTwoBlock_skewInvolutory_isConj_diag`,
  `IsSkewInvolutory.hsSquareCanonical_svd_and_triplets`,
  `IsSkewInvolutory.hsSquareCanonical_charpoly_and_isConj_diag`, and
  `IsSkewInvolutory.hsSquareCanonical_param_comparison`.
- **Non-vacuity witnesses**:
  `hsSquareWitness5` (non-normal, non-involutory `5 × 5` matrix with normal square realizing
  `n₁ = 1, n₂ = 2`) and `hsInvolWitness4` (non-normal `4 × 4` involutory matrix realizing
  `n₁ = 2, n₂ = 1`).

## Source correspondence

- `svd_invol_matrices_rev1.tex` (`arXiv:1905.11106v2`), Section 2
  lines 581–641 (Theorem 6, Eq. (2.4), Eq. (2.5), SVD and
  eigendecomposition discussion, and parameter comparison with Corollary 4) and
  Section 3 lines 686–688 (skew-involutory specialization).

## Formalization notes

- In Section 2 lines 632–634 (`arXiv:1905.11106v2`), the remark states that each `2 × 2` block
  `τ [[0, 1], [μ, 0]]` (`1 < τ`, `μ = τ⁻²`) can be diagonalized by a unitary matrix, concluding
  that every involutory matrix is unitarily diagonalizable to `diag(-I_{n₁₁ + n₂}, I_{n₁₂ + n₂})`.
  Because `hsTwoBlock τ ((τ : ℂ) ^ 2)⁻¹` is non-normal for `1 < τ`, unitary diagonalizability does
  not hold (`hsTwoBlock_involutory_not_unitarilyDiagonalizable`); the eigendecomposition statement
  is formalized via matrix similarity (`IsConj`).
-/

public section

namespace Papers.arxiv_1905_11106

open Matrix Polynomial
open scoped ComplexOrder InnerProductSpace

section Helpers

private lemma unitary_mul_conj {n : Type*} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 :=
  mem_unitaryGroup_iff.mp U.property

private lemma unitary_conj_mul {n : Type*} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
  mem_unitaryGroup_iff'.mp U.property

private lemma isConj_charpoly_eq {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℂ}
    (h : IsConj M N) : M.charpoly = N.charpoly := by
  rcases h with ⟨u, hu⟩
  have hM : M = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) * N * (u : Matrix (Fin n) (Fin n) ℂ) := by
    calc M = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) * ((u : Matrix (Fin n) (Fin n) ℂ) * M) := by
          rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) * N * (u : Matrix (Fin n) (Fin n) ℂ) := by
          rw [hu.eq, Matrix.mul_assoc]
  rw [hM, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

private lemma isStarNormal_of_unitarilyHCongruent_diagonal {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℂ}
    (h : IsUnitarilyHCongruent M (diagonal d)) : IsStarNormal M := by
  rcases isUnitarilyHCongruent_iff.mp h with ⟨U, rfl⟩
  refine ⟨?_⟩
  have hd : (diagonal d)ᴴ * diagonal d = diagonal d * (diagonal d)ᴴ := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i; exact mul_comm _ _
  let Um : Matrix (Fin n) (Fin n) ℂ := U
  have h1 : Umᴴ * Um = 1 := unitary_conj_mul U
  rw [Commute, SemiconjBy, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  calc (Um * ((diagonal d)ᴴ * Umᴴ)) * (Um * diagonal d * Umᴴ)
      = Um * ((diagonal d)ᴴ * (Umᴴ * Um) * diagonal d) * Umᴴ := by
        simp only [Um, Matrix.mul_assoc]
    _ = Um * (diagonal d * (diagonal d)ᴴ) * Umᴴ := by rw [h1, Matrix.mul_one, hd]
    _ = Um * (diagonal d * (Umᴴ * Um) * (diagonal d)ᴴ) * Umᴴ := by rw [h1, Matrix.mul_one]
    _ = _ := by simp only [Um, Matrix.mul_assoc]

private lemma singularValues_filter_card_of_unordered_svd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {U V : unitaryGroup (Fin n) ℂ} {σ : Fin n → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) (p : ℝ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun k : Fin n ↦ p ((toEuclideanLin A).singularValues k)).card =
      (Finset.univ.filter fun i : Fin n ↦ p (σ i)).card := by
  classical
  let π : Equiv.Perm (Fin n) := Tuple.sort (fun i ↦ OrderDual.toDual (σ i))
  let πInv : Equiv.Perm (Fin n) := π.symm
  let Pπ : unitaryGroup (Fin n) ℂ := ⟨πInv.permMatrix ℂ, permMatrix_mem_unitary πInv⟩
  let σOrd : Fin n → ℝ := σ ∘ π
  have hσOrd_nonneg : ∀ i, 0 ≤ σOrd i := fun i ↦ hσ (π i)
  have hσOrd_anti : Antitone σOrd := fun i j hij ↦
    Tuple.monotone_sort (fun k ↦ OrderDual.toDual (σ k)) hij
  have hdiag_perm : diagonal (fun i ↦ (σ i : ℂ)) =
      (Pπ : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σOrd i : ℂ)) *
        (Pπ : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    have hmul : (Pπ : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σOrd i : ℂ)) =
        diagonal (fun i ↦ (σ i : ℂ)) * (Pπ : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      change ((πInv.permMatrix ℂ) * diagonal (fun k ↦ (σOrd k : ℂ))) i j =
        (diagonal (fun k ↦ (σ k : ℂ)) * (πInv.permMatrix ℂ)) i j
      rw [mul_diagonal, diagonal_mul]
      by_cases hij : π j = i
      · have hinv : πInv i = j := by rw [← hij]; exact π.symm_apply_apply j
        subst hij
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Option.mem_def, σOrd, hinv]
      · have hinv : πInv i ≠ j := fun h ↦ hij (by rw [← h]; exact π.apply_symm_apply i)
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
    singularValues_eq_of_ordered_svd hσOrd_nonneg hσOrd_anti hA_ord
  simp_rw [hsv]
  refine Finset.card_bij (fun k _ ↦ π k) (fun k hk ↦ by simpa [σOrd] using hk)
    (fun _ _ _ _ h ↦ π.injective h)
    (fun i hi ↦ ⟨π.symm i, by simpa [σOrd] using hi, π.apply_symm_apply i⟩)

private lemma charpoly_blockDiagonal_two {m : ℕ} (M : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    (blockDiagonal M).charpoly = ∏ j : Fin m, (M j).charpoly := by
  induction m with
  | zero =>
    have h0 : blockDiagonal M = (1 : Matrix (Fin 2 × Fin 0) (Fin 2 × Fin 0) ℂ) := by
      ext ⟨_, j⟩; exact j.elim0
    simp [h0]
  | succ m ih =>
    let e : Fin 2 ⊕ (Fin 2 × Fin m) ≃ Fin 2 × Fin (m + 1) :=
      { toFun := fun x ↦ match x with | Sum.inl r => (r, 0) | Sum.inr (r, j) => (r, j.succ)
        invFun := fun p ↦ Fin.cases (Sum.inl p.1) (fun j ↦ Sum.inr (p.1, j)) p.2
        left_inv := fun x ↦ by rcases x with r | ⟨r, j⟩ <;> simp
        right_inv := fun ⟨r, j⟩ ↦ by cases j using Fin.cases <;> rfl }
    have hblk : blockDiagonal M = Matrix.reindex e e
        (fromBlocks (M 0) 0 0 (blockDiagonal fun j : Fin m ↦ M j.succ)) := by
      ext ⟨r, j⟩ ⟨r', j'⟩
      cases j using Fin.cases <;> cases j' using Fin.cases <;>
        simp [e, blockDiagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
    rw [hblk, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁, ih (fun j ↦ M j.succ),
      Fin.prod_univ_succ]

private lemma hsSquareCanonical_charpoly_factor {n n₁ n₂ : ℕ} (hn : n₁ + 2 * n₂ = n)
    (lam : Fin n₁ → ℂ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) :
    (hsSquareCanonical hn lam τ μ).charpoly =
      (diagonal lam).charpoly * ∏ j : Fin n₂, (hsTwoBlock (τ j) (μ j)).charpoly := by
  rw [hsSquareCanonical_def hn lam τ μ, Matrix.charpoly_reindex, hsSquareBlock_def,
    Matrix.charpoly_fromBlocks_zero₂₁, charpoly_blockDiagonal_two]

private lemma roots_count_linear_pow_prod (α β : ℂ) (hne : α ≠ β) (a b : ℕ) :
    ((X - C α) ^ a * (X - C β) ^ b).roots.count α = a := by
  have hnz : ((X - C α) ^ a * (X - C β) ^ b) ≠ 0 :=
    mul_ne_zero (pow_ne_zero a (X_sub_C_ne_zero α)) (pow_ne_zero b (X_sub_C_ne_zero β))
  rw [Polynomial.roots_mul hnz, Polynomial.roots_pow, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Multiset.count_add, Multiset.count_nsmul,
    Multiset.count_nsmul, Multiset.count_singleton_self, Multiset.count_singleton]
  simp [hne]

private lemma card_involSigma_eq_of_gt_one {n ν μ₀ δ η : ℕ} (hdim : ν + μ₀ + δ + (ν + μ₀ + η) = n)
    {s : Fin ν → ℝ} (hs_gt : ∀ j, 1 < s j) (r : ℝ) (hr : 1 < r) :
    (Finset.univ.filter fun k : Fin n ↦
      involSigmaVec s ((involBlockEquiv ν μ₀ δ η hdim).symm k) = r).card =
      (Finset.univ.filter fun j : Fin ν ↦ s j = r).card := by
  let e := involBlockEquiv ν μ₀ δ η hdim
  symm
  refine Finset.card_bij (fun j _ ↦ e (Sum.inl j)) (fun j hj ↦ ?_)
    (fun _ _ _ _ heq ↦ Sum.inl.inj (e.injective heq)) (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [e.symm_apply_apply]; exact hj
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rcases hx : e.symm k with j | j | i | j | j | i <;> rw [hx] at hk
    · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, (e.symm_apply_eq.mp hx).symm⟩
    · change (1 : ℝ) = r at hk; linarith
    · change (1 : ℝ) = r at hk; linarith
    · change (s j)⁻¹ = r at hk; have := inv_lt_one_of_one_lt₀ (hs_gt j); linarith
    · change (1 : ℝ) = r at hk; linarith
    · change (1 : ℝ) = r at hk; linarith

private lemma card_hsSigmaBlock_eq_of_gt_one {n n₁ n₂ : ℕ} (hn : n₁ + 2 * n₂ = n)
    {τ : Fin n₂ → ℝ} (hτ_gt : ∀ j, 1 < τ j) (r : ℝ) (hr : 1 < r) :
    let e := hsSquareEquiv n₁ n₂ hn
    let σBlock : Fin n₁ ⊕ (Fin 2 × Fin n₂) → ℝ
      | Sum.inl _ => 1
      | Sum.inr (p, j) => if p = 0 then (τ j)⁻¹ else τ j
    (Finset.univ.filter fun k : Fin n ↦ (σBlock ∘ e.symm) k = r).card =
      (Finset.univ.filter fun j : Fin n₂ ↦ τ j = r).card := by
  intro e σBlock
  symm
  refine Finset.card_bij (fun j _ ↦ e (Sum.inr (1, j))) (fun j hj ↦ ?_)
    (fun _ _ _ _ heq ↦ (Prod.ext_iff.mp (Sum.inr.inj (e.injective heq))).2) (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    rw [e.symm_apply_apply]; simpa [σBlock] using hj
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk
    rcases hx : e.symm k with i | ⟨p, j⟩ <;> rw [hx] at hk
    · dsimp only [σBlock] at hk; linarith
    · fin_cases p
      · have := inv_lt_one_of_one_lt₀ (hτ_gt j)
        dsimp only [σBlock] at hk; simp at hk; linarith
      · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (e.symm_apply_eq.mp hx).symm⟩
        simpa [σBlock] using hk

end Helpers

/-! ### 4. Involutory Specialization (Eq. (2.5), Section 2 lines 593–641) -/

section InvolutorySpecialization

/-- **Involutory parameter specialization (Eq. (2.5), lines 593–602)**:
if an involutory matrix `A` is unitarily $H$-congruent to an admissible Horn–Sergeichuk canonical
form `hsSquareCanonical hn lam τ μ`, then every `1 × 1` entry satisfies `lam i = 1 ∨ lam i = -1`,
and every `2 × 2` block satisfies `1 < τ j`, `μ j = ((τ j : ℂ) ^ 2)⁻¹`, `0 < (μ j).re`,
`(μ j).re < 1`, `(μ j).im = 0`, and `(τ j : ℂ) * μ j = (τ j : ℂ)⁻¹`. -/
theorem IsInvolutory.hsSquareCanonical_params {n n₁ n₂ : ℕ} (hn : n₁ + 2 * n₂ = n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsInvolutory A)
    {lam : Fin n₁ → ℂ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ}
    (hP : IsHSSquareParams τ μ) (hHC : IsUnitarilyHCongruent A (hsSquareCanonical hn lam τ μ)) :
    (∀ i, lam i = 1 ∨ lam i = -1) ∧
      (∀ j, 1 < τ j) ∧
      (∀ j, μ j = ((τ j : ℂ) ^ 2)⁻¹) ∧
      (∀ j, 0 < (μ j).re ∧ (μ j).re < 1 ∧ (μ j).im = 0) ∧
      (∀ j, (τ j : ℂ) * μ j = (τ j : ℂ)⁻¹) := by
  obtain ⟨hτ_pos, hμ_lt⟩ := isHSSquareParams_iff.mp hP
  have hH_sq : hsSquareCanonical hn lam τ μ ^ 2 = 1 :=
    isInvolutory_iff.mp (hA.isConj hHC.symm.isConj)
  rw [hsSquareCanonical_sq] at hH_sq
  have hdiag_entry (x : Fin n₁ ⊕ (Fin 2 × Fin n₂)) :
      Sum.elim (fun i : Fin n₁ ↦ lam i ^ 2)
        (fun p : Fin 2 × Fin n₂ ↦ (τ p.2 : ℂ) ^ 2 * μ p.2) x = 1 := by
    simpa [diagonal_apply] using
      congr_fun₂ hH_sq (hsSquareEquiv n₁ n₂ hn x) (hsSquareEquiv n₁ n₂ hn x)
  have hlam : ∀ i, lam i = 1 ∨ lam i = -1 := fun i ↦ sq_eq_one_iff.mp (hdiag_entry (Sum.inl i))
  have hμ : ∀ j, μ j = ((τ j : ℂ) ^ 2)⁻¹ := fun j ↦
    eq_inv_of_mul_eq_one_right (hdiag_entry (Sum.inr (0, j)))
  have hτ : ∀ j, 1 < τ j := fun j ↦ by
    have hnorm : ‖μ j‖ = (τ j ^ 2)⁻¹ := by
      rw [hμ j, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hτ_pos j).le]
    have hlt : (τ j ^ 2)⁻¹ < 1 := hnorm ▸ hμ_lt j
    have h1_lt_sq : 1 < τ j ^ 2 := by
      rw [inv_lt_one_iff₀] at hlt; rcases hlt with h | h <;> linarith [sq_pos_of_pos (hτ_pos j)]
    nlinarith [hτ_pos j]
  have hμ_real : ∀ j, 0 < (μ j).re ∧ (μ j).re < 1 ∧ (μ j).im = 0 := fun j ↦ by
    have hof : μ j = (((τ j ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [hμ j, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
    rw [hof, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨inv_pos.mpr (sq_pos_of_pos (hτ_pos j)),
      inv_lt_one_of_one_lt₀ (by nlinarith [hτ j]), rfl⟩
  have hprod : ∀ j, (τ j : ℂ) * μ j = (τ j : ℂ)⁻¹ := fun j ↦ by
    have hτ_ne : (τ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hτ_pos j).ne'
    rw [hμ j, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hτ_ne, one_mul]
  exact ⟨hlam, hτ, hμ, hμ_real, hprod⟩

/-- **Block SVD of an involutory `2 × 2` Horn–Sergeichuk block (lines 609–626)**:
for `0 < τ`, `hsTwoBlock τ ((τ : ℂ) ^ 2)⁻¹ = I₂ * diag(τ, τ⁻¹) * Zᴴ` where `Z = !![0, 1; 1, 0]` is
unitary, giving singular value pair `(τ, τ⁻¹)` and full singular triplets `(e₀, e₁, τ)` and
`(e₁, e₀, τ⁻¹)` on the `2 × 2` block. -/
theorem hsTwoBlock_involutory_svd (τ : ℝ) (hτ : 0 < τ) :
    let Z : unitaryGroup (Fin 2) ℂ :=
      ⟨Matrix.of ![![(0 : ℂ), 1], ![1, 0]], by
        rw [mem_unitaryGroup_iff, star_eq_conjTranspose]; ext a b; fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]⟩
    hsTwoBlock τ ((τ : ℂ) ^ 2)⁻¹ =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) * diagonal ![(τ : ℂ), (τ⁻¹ : ℂ)] *
          (Z : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ∧
      IsFullSingularTriplet (hsTwoBlock τ ((τ : ℂ) ^ 2)⁻¹) ![1, 0] ![0, 1] τ ∧
      IsFullSingularTriplet (hsTwoBlock τ ((τ : ℂ) ^ 2)⁻¹) ![0, 1] ![1, 0] τ⁻¹ := by
  intro Z
  have hτ_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hτ_mul : (τ : ℂ) * ((τ : ℂ) ^ 2)⁻¹ = ((τ⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hτ_ne, one_mul]
  have hsvd : hsTwoBlock τ ((τ : ℂ) ^ 2)⁻¹ =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) * diagonal ![(τ : ℂ), (τ⁻¹ : ℂ)] *
        (Z : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Z, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, hτ_mul]
  have hσ_vec : ∀ i : Fin 2, 0 ≤ (![τ, τ⁻¹] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> [exact hτ.le; exact (inv_pos.mpr hτ).le]
  have hsvd' : hsTwoBlock τ ((τ : ℂ) ^ 2)⁻¹ =
      ((1 : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        diagonal (fun i ↦ ((![τ, τ⁻¹] : Fin 2 → ℝ) i : ℂ)) *
        (Z : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Z, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, hτ_mul]
  have ht0 := IsFullSingularTriplet.of_svd hσ_vec hsvd' 0
  have ht1 := IsFullSingularTriplet.of_svd hσ_vec hsvd' 1
  have hcU0 : ((1 : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).col 0 = ![1, 0] := by
    ext i; fin_cases i <;> simp
  have hcU1 : ((1 : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).col 1 = ![0, 1] := by
    ext i; fin_cases i <;> simp
  have hcZ0 : (Z : Matrix (Fin 2) (Fin 2) ℂ).col 0 = ![0, 1] := by ext i; fin_cases i <;> simp [Z]
  have hcZ1 : (Z : Matrix (Fin 2) (Fin 2) ℂ).col 1 = ![1, 0] := by ext i; fin_cases i <;> simp [Z]
  rw [hcU0, hcZ0] at ht0; rw [hcU1, hcZ1] at ht1
  exact ⟨hsvd, ht0, ht1⟩

/-- **Repaired eigendecomposition of an involutory `2 × 2` block (cf. lines 630–634)**:
for `0 < τ`, `hsTwoBlock τ ((τ : ℂ) ^ 2)⁻¹` is **similar** (`IsConj`) to `diagonal ![-1, 1]` via
the explicit invertible eigenvector matrix `S = !![-(τ : ℂ), τ; 1, 1]` and has characteristic
polynomial `(X + 1) * (X - 1)`. -/
theorem hsTwoBlock_involutory_isConj_diag (τ : ℝ) (hτ : 0 < τ) :
    IsConj (hsTwoBlock τ ((τ : ℂ) ^ 2)⁻¹) (diagonal ![(-1 : ℂ), 1]) ∧
      (hsTwoBlock τ ((τ : ℂ) ^ 2)⁻¹).charpoly = (X + 1) * (X - 1) := by
  have hτ_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-(τ : ℂ), (τ : ℂ)], ![1, 1]]
  have hdet : IsUnit S.det := by
    rw [Matrix.det_fin_two]; simp only [S, of_apply, cons_val_zero, cons_val_one]
    rw [show -(τ : ℂ) * 1 - (τ : ℂ) * 1 = -((2 : ℂ) * (τ : ℂ)) by ring]
    exact Ne.isUnit (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hτ_ne))
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det S).mpr hdet
  have hconj : IsConj (diagonal ![(-1 : ℂ), 1]) (hsTwoBlock τ ((τ : ℂ) ^ 2)⁻¹) := by
    refine ⟨u, ?_⟩; rw [SemiconjBy, hu]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hτ_ne]
  have hsym := hconj.symm
  have hchar : (hsTwoBlock τ ((τ : ℂ) ^ 2)⁻¹).charpoly = (X + 1) * (X - 1) := by
    rw [isConj_charpoly_eq hsym, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_one, sub_neg_eq_add]
  exact ⟨hsym, hchar⟩

/-- **Source erratum witness for lines 632–634 (`arXiv:1905.11106v2`)**:
for any `1 < τ`, the involutory `2 × 2` block `B = hsTwoBlock τ ((τ : ℂ) ^ 2)⁻¹` is NOT normal
(`Bᴴ * B ≠ B * Bᴴ`) and therefore CANNOT be unitarily diagonalizable
(`¬ ∃ d : Fin 2 → ℂ, IsUnitarilyHCongruent B (diagonal d)`), disproving the remark in
lines 632–634 that every `2 × 2` block can be diagonalized by a unitary matrix. -/
theorem hsTwoBlock_involutory_not_unitarilyDiagonalizable (τ : ℝ) (hτ : 1 < τ) :
    let B := hsTwoBlock τ ((τ : ℂ) ^ 2)⁻¹
    Bᴴ * B ≠ B * Bᴴ ∧ ¬ ∃ d : Fin 2 → ℂ, IsUnitarilyHCongruent B (diagonal d) := by
  intro B
  have hτ_pos : 0 < τ := lt_trans zero_lt_one hτ
  have hnonnorm : Bᴴ * B ≠ B * Bᴴ := by
    intro h
    have h00 := congr_fun₂ h 0 0
    rw [hsTwoBlock_conjTranspose_mul, hsTwoBlock_mul_conjTranspose] at h00
    simp only [diagonal_apply_eq, cons_val_zero] at h00
    have hnorm_sq : ‖((τ : ℂ) ^ 2)⁻¹‖ ^ 2 = (τ ^ 2)⁻¹ ^ 2 := by
      rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ_pos.le]
    rw [hnorm_sq] at h00
    have hreal := Complex.ofReal_inj.mp h00
    have hlt : τ ^ 2 * (τ ^ 2)⁻¹ ^ 2 < τ ^ 2 := by
      have hsq : 1 < τ ^ 2 := by nlinarith
      have hinv : (τ ^ 2)⁻¹ ^ 2 < 1 := by
        have h1 : (τ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq
        have h0 : 0 ≤ (τ ^ 2)⁻¹ := (inv_pos.mpr (sq_pos_of_pos hτ_pos)).le
        nlinarith
      nlinarith [sq_pos_of_pos hτ_pos]
    exact hlt.ne hreal
  refine ⟨hnonnorm, fun ⟨d, hd⟩ ↦ hnonnorm ?_⟩
  have hnorm : IsStarNormal B := isStarNormal_of_unitarilyHCongruent_diagonal hd
  simpa [star_eq_conjTranspose] using hnorm.star_comm_self.eq

/-- **Involutory SVD modification (Eq. (2.5), lines 604–628)**:
if `A` is involutory and `A = V₀ * hsSquareCanonical hn lam τ μ * V₀ᴴ` with
`IsHSSquareParams τ μ`, then the columns of `V₀` give:
1. Full singular triplets `(lam i • u_i, u_i, 1)` on the `1 × 1` blocks;
2. Paired full singular triplets `(v_j, w_j, τ j)` and `(w_j, v_j, (τ j)⁻¹)` on each `2 × 2` block
   with `1 < τ j`;
3. An explicit global modified unitary SVD `A = U_svd * diagonal σ * V₀ᴴ` where `σ` equals `1` on
   `1 × 1` blocks and `((τ j)⁻¹, τ j)` on `2 × 2` blocks, and the count of singular values `> 1`
   of `A` equals `n₂`. -/
theorem IsInvolutory.hsSquareCanonical_svd_and_triplets {n n₁ n₂ : ℕ} (hn : n₁ + 2 * n₂ = n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsInvolutory A)
    {lam : Fin n₁ → ℂ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ} (hP : IsHSSquareParams τ μ)
    {V₀ : unitaryGroup (Fin n) ℂ}
    (hV₀ : A = (V₀ : Matrix (Fin n) (Fin n) ℂ) * hsSquareCanonical hn lam τ μ *
      (V₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    let e := hsSquareEquiv n₁ n₂ hn
    let colU : Fin n₁ ⊕ (Fin 2 × Fin n₂) → (Fin n → ℂ) :=
      fun z ↦ (V₀ : Matrix (Fin n) (Fin n) ℂ).col (e z)
    let σBlock : Fin n₁ ⊕ (Fin 2 × Fin n₂) → ℝ
      | Sum.inl _ => 1
      | Sum.inr (r, j) => if r = 0 then (τ j)⁻¹ else τ j
    (∀ i : Fin n₁,
      A *ᵥ colU (Sum.inl i) = lam i • colU (Sum.inl i) ∧
      IsFullSingularTriplet A (lam i • colU (Sum.inl i)) (colU (Sum.inl i)) 1) ∧
    (∀ j : Fin n₂,
      1 < τ j ∧
      IsFullSingularTriplet A (colU (Sum.inr (0, j))) (colU (Sum.inr (1, j))) (τ j) ∧
      IsFullSingularTriplet A (colU (Sum.inr (1, j))) (colU (Sum.inr (0, j))) (τ j)⁻¹) ∧
    (∃ (Usvd : unitaryGroup (Fin n) ℂ),
      (∀ k, 0 ≤ (σBlock ∘ e.symm) k) ∧
      A = (Usvd : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun k ↦ ((σBlock ∘ e.symm) k : ℂ)) * (V₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      (Finset.univ.filter fun k : Fin n ↦
        1 < (toEuclideanLin A).singularValues k).card = n₂) := by
  intro e colU σBlock
  obtain ⟨hτ_pos, _⟩ := isHSSquareParams_iff.mp hP
  obtain ⟨hlam, hτ_gt, _, _, hprod⟩ := hA.hsSquareCanonical_params hn hP ⟨V₀, hV₀⟩
  let T₁ : Matrix (Fin n₁) (Fin n₁) ℂ := diagonal lam
  let P₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(0 : ℂ), 1], ![1, 0]]
  let S₂ : Fin n₂ → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦ diagonal ![((τ j)⁻¹ : ℂ), (τ j : ℂ)]
  let TmodBlock : Matrix (Fin n₁ ⊕ (Fin 2 × Fin n₂)) (Fin n₁ ⊕ (Fin 2 × Fin n₂)) ℂ :=
    fromBlocks T₁ 0 0 (blockDiagonal fun _ : Fin n₂ ↦ P₂)
  have hT₁_unit : T₁ * T₁ᴴ = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; rcases hlam i with h | h <;> simp [h]
    · simp [hij]
  have hP₂_unit : P₂ * P₂ᴴ = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [P₂, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  have hTmod_unit : TmodBlock * TmodBlockᴴ = 1 := by
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, blockDiagonal_conjTranspose,
      ← blockDiagonal_mul]
    have hbd : (blockDiagonal fun _ : Fin n₂ ↦ P₂ * P₂ᴴ) = 1 := by
      simp_rw [hP₂_unit]; exact blockDiagonal_one
    simp [hT₁_unit, hbd, fromBlocks_one]
  let Tmod : unitaryGroup (Fin n) ℂ :=
    ⟨Matrix.reindex e e TmodBlock, by
      rw [reindex_apply, submatrix_equiv_mem_unitary, mem_unitaryGroup_iff, star_eq_conjTranspose]
      exact hTmod_unit⟩
  let σ : Fin n → ℝ := σBlock ∘ e.symm
  have hσ_nonneg : ∀ k, 0 ≤ σ k := fun k ↦ by
    dsimp [σ]; rcases e.symm k with i | ⟨r, j⟩
    · exact zero_le_one
    · fin_cases r <;> [exact (inv_pos.mpr (hτ_pos j)).le; exact (hτ_pos j).le]
  have hblock_eq : TmodBlock * diagonal (fun z ↦ (σBlock z : ℂ)) = hsSquareBlock lam τ μ := by
    have hS₂_diag : blockDiagonal S₂ =
        diagonal fun p : Fin 2 × Fin n₂ ↦ (σBlock (Sum.inr p) : ℂ) := by
      ext ⟨rx, jx⟩ ⟨ry, jy⟩
      by_cases hj : jx = jy
      · subst hj; fin_cases rx <;> fin_cases ry <;> simp [S₂, σBlock]
      · simp [blockDiagonal_apply, hj,
          show (rx, jx) ≠ (ry, jy) from fun h ↦ hj (congrArg Prod.snd h)]
    have hdiag_split : diagonal (fun z : Fin n₁ ⊕ (Fin 2 × Fin n₂) ↦ (σBlock z : ℂ)) =
        fromBlocks (1 : Matrix (Fin n₁) (Fin n₁) ℂ) 0 0 (blockDiagonal S₂) := by
      rw [hS₂_diag, ← diagonal_one (α := ℂ) (n := Fin n₁), fromBlocks_diagonal]
      congr 1; funext z; rcases z with i | ⟨r, j⟩ <;> rfl
    have hmul₂ : (blockDiagonal fun _ : Fin n₂ ↦ P₂) * blockDiagonal S₂ =
        blockDiagonal fun j : Fin n₂ ↦ hsTwoBlock (τ j) (μ j) := by
      rw [← blockDiagonal_mul]; congr 1; funext j
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [P₂, S₂, Matrix.mul_apply, Fin.sum_univ_two, hprod j]
    rw [hdiag_split]; dsimp only [TmodBlock]
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hmul₂,
      hsSquareBlock_def, T₁]
  have hcan_eq : hsSquareCanonical hn lam τ μ =
      (Tmod : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun k ↦ (σ k : ℂ)) := by
    have hdiag_re : diagonal (fun k ↦ (σ k : ℂ)) =
        Matrix.reindex e e (diagonal fun z ↦ (σBlock z : ℂ)) := by
      ext a b; by_cases hab : a = b
      · subst hab; simp [σ, e]
      · simp [hab, e.symm.injective.ne hab]
    rw [hsSquareCanonical_def, ← hblock_eq]
    change Matrix.reindex e e (TmodBlock * diagonal fun z ↦ (σBlock z : ℂ)) =
      Matrix.reindex e e TmodBlock * diagonal (fun k ↦ (σ k : ℂ))
    rw [hdiag_re, reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv]
  let Usvd : unitaryGroup (Fin n) ℂ := V₀ * Tmod
  have hA_svd : A = (Usvd : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun k ↦ (σ k : ℂ)) *
      (V₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [hV₀, hcan_eq, UnitaryGroup.mul_val]; simp only [Matrix.mul_assoc]
  have hU_inl (i : Fin n₁) : (Usvd : Matrix (Fin n) (Fin n) ℂ).col (e (Sum.inl i)) =
      lam i • colU (Sum.inl i) := by
    ext row
    simp only [Usvd, UnitaryGroup.mul_val, col_apply, Matrix.mul_apply, Pi.smul_apply,
      smul_eq_mul, Tmod, reindex_apply, submatrix_apply, e.symm_apply_apply]
    rw [← e.sum_comp, Finset.sum_eq_single (Sum.inl i)]
    · simp [TmodBlock, T₁, colU, mul_comm]
    · intro z _ hz; rcases z with i' | ⟨rz, jz⟩
      · simp [TmodBlock, T₁, show i' ≠ i from fun h ↦ hz (congrArg Sum.inl h)]
      · simp [TmodBlock]
    · simp
  have hU_inr (j : Fin n₂) (r : Fin 2) :
      (Usvd : Matrix (Fin n) (Fin n) ℂ).col (e (Sum.inr (r, j))) = colU (Sum.inr (1 - r, j)) := by
    ext row
    simp only [Usvd, UnitaryGroup.mul_val, col_apply, Matrix.mul_apply, Tmod, reindex_apply,
      submatrix_apply, e.symm_apply_apply]
    rw [← e.sum_comp, Finset.sum_eq_single (Sum.inr (1 - r, j))]
    · fin_cases r <;> simp [TmodBlock, P₂, blockDiagonal_apply, colU]
    · intro z _ hz; rcases z with i' | ⟨rz, jz⟩
      · simp [TmodBlock]
      · by_cases hj : jz = j
        · subst hj
          fin_cases r <;> fin_cases rz <;>
            first | exact absurd rfl hz | simp [TmodBlock, P₂, blockDiagonal_apply]
        · simp [TmodBlock, blockDiagonal_apply, hj]
    · simp
  have htrip_1x1 (i : Fin n₁) :
      A *ᵥ colU (Sum.inl i) = lam i • colU (Sum.inl i) ∧
      IsFullSingularTriplet A (lam i • colU (Sum.inl i)) (colU (Sum.inl i)) 1 := by
    have ht := IsFullSingularTriplet.of_svd hσ_nonneg hA_svd (e (Sum.inl i))
    have hσi : σ (e (Sum.inl i)) = 1 := by simp [σ, σBlock, e]
    rw [hU_inl i, hσi] at ht
    exact ⟨by simpa [colU] using ht.1.2.2.2, ht⟩
  have htrip_2x2 (j : Fin n₂) :
      1 < τ j ∧
      IsFullSingularTriplet A (colU (Sum.inr (0, j))) (colU (Sum.inr (1, j))) (τ j) ∧
      IsFullSingularTriplet A (colU (Sum.inr (1, j))) (colU (Sum.inr (0, j))) (τ j)⁻¹ := by
    have ht1 := IsFullSingularTriplet.of_svd hσ_nonneg hA_svd (e (Sum.inr (1, j)))
    have ht0 := IsFullSingularTriplet.of_svd hσ_nonneg hA_svd (e (Sum.inr (0, j)))
    have hσ1 : σ (e (Sum.inr (1, j))) = τ j := by simp [σ, σBlock, e]
    have hσ0 : σ (e (Sum.inr (0, j))) = (τ j)⁻¹ := by simp [σ, σBlock, e]
    rw [hU_inr j 1, show (1 - 1 : Fin 2) = 0 from rfl, hσ1] at ht1
    rw [hU_inr j 0, show (1 - 0 : Fin 2) = 1 from rfl, hσ0] at ht0
    exact ⟨hτ_gt j, ht1, ht0⟩
  have hcard : (Finset.univ.filter fun k : Fin n ↦
      1 < (toEuclideanLin A).singularValues k).card = n₂ := by
    rw [singularValues_filter_card_of_unordered_svd hσ_nonneg hA_svd (fun r ↦ 1 < r)]
    symm; rw [← Finset.card_fin n₂]
    refine Finset.card_bij (fun j _ ↦ e (Sum.inr (1, j))) (fun j _ ↦ ?_)
      (fun _ _ _ _ heq ↦ (Prod.ext_iff.mp (Sum.inr.inj (e.injective heq))).2) (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ, Function.comp_apply,
        e.symm_apply_apply, σBlock]
      exact hτ_gt j
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ, Function.comp_apply] at hk
      rcases hx : e.symm k with i | ⟨p, j⟩ <;> rw [hx] at hk
      · simp [σBlock] at hk
      · fin_cases p
        · have := inv_lt_one_of_one_lt₀ (hτ_gt j); simp [σBlock] at hk; linarith
        · exact ⟨j, Finset.mem_univ _, (e.symm_apply_eq.mp hx).symm⟩
  exact ⟨htrip_1x1, htrip_2x2, Usvd, hσ_nonneg, hA_svd, hcard⟩

/-- **Characteristic polynomial and similarity diagonalization of involutory Horn–Sergeichuk form
(lines 630–639, repaired from unitary diagonalizability to `IsConj`)**:
with `n₁₁ := #{i | lam i = -1}` and `n₁₂ := #{i | lam i = 1}`, we have `n₁₁ + n₁₂ = n₁`,
`A.charpoly = (X + 1) ^ (n₁₁ + n₂) * (X - 1) ^ (n₁₂ + n₂)`, and
`IsConj A (diagonal fun i : Fin n ↦ if (i : ℕ) < n₁₁ + n₂ then -1 else 1)`. -/
theorem IsInvolutory.hsSquareCanonical_charpoly_and_isConj_diag {n n₁ n₂ : ℕ}
    (hn : n₁ + 2 * n₂ = n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsInvolutory A)
    {lam : Fin n₁ → ℂ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ} (hP : IsHSSquareParams τ μ)
    (hHC : IsUnitarilyHCongruent A (hsSquareCanonical hn lam τ μ)) :
    let n₁₁ := (Finset.univ.filter fun i : Fin n₁ ↦ lam i = -1).card
    let n₁₂ := (Finset.univ.filter fun i : Fin n₁ ↦ lam i = 1).card
    n₁₁ + n₁₂ = n₁ ∧
      A.charpoly = (X + 1) ^ (n₁₁ + n₂) * (X - 1) ^ (n₁₂ + n₂) ∧
      IsConj A (diagonal fun i : Fin n ↦ if (i : ℕ) < n₁₁ + n₂ then (-1 : ℂ) else 1) := by
  intro n₁₁ n₁₂
  obtain ⟨hτ_pos, _⟩ := isHSSquareParams_iff.mp hP
  obtain ⟨hlam, _, hμ, _, _⟩ := hA.hsSquareCanonical_params hn hP hHC
  have hsum : n₁₁ + n₁₂ = n₁ := by
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin n₁ ↦ lam i = -1)
        (Finset.univ.filter fun i : Fin n₁ ↦ lam i = 1) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; norm_num at h2
    have hunion :
        (Finset.univ.filter fun i : Fin n₁ ↦ lam i = -1) ∪
          (Finset.univ.filter fun i : Fin n₁ ↦ lam i = 1) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (hlam i).symm
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_fin] at hcard; exact hcard.symm
  have hlam_char : (diagonal lam).charpoly = (X + 1) ^ n₁₁ * (X - 1) ^ n₁₂ := by
    rw [Matrix.charpoly_diagonal, ← Finset.prod_filter_mul_prod_filter_not
      (Finset.univ : Finset (Fin n₁)) (fun i ↦ lam i = -1) (fun i ↦ X - C (lam i))]
    have hL : (∏ i ∈ Finset.univ.filter (fun i : Fin n₁ ↦ lam i = -1), (X - C (lam i))) =
        (X + 1) ^ n₁₁ := by
      rw [Finset.prod_congr rfl (fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2, map_neg, map_one, sub_neg_eq_add]), Finset.prod_const]
    have hR : (∏ i ∈ Finset.univ.filter (fun i : Fin n₁ ↦ ¬lam i = -1), (X - C (lam i))) =
        (X - 1) ^ n₁₂ := by
      have hf : (Finset.univ.filter fun i : Fin n₁ ↦ ¬lam i = -1) =
          Finset.univ.filter fun i : Fin n₁ ↦ lam i = 1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hne ↦ (hlam i).resolve_right hne,
          fun h1 hneg ↦ by rw [h1] at hneg; norm_num at hneg⟩
      rw [hf, Finset.prod_congr rfl (fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2, map_one]), Finset.prod_const]
    rw [hL, hR]
  have hblk_char : (∏ j : Fin n₂, (hsTwoBlock (τ j) (μ j)).charpoly) =
      (X + 1) ^ n₂ * (X - 1) ^ n₂ := by
    have hterm : ∀ j : Fin n₂, (hsTwoBlock (τ j) (μ j)).charpoly = (X + 1) * (X - 1) :=
      fun j ↦ by rw [hμ j]; exact (hsTwoBlock_involutory_isConj_diag (τ j) (hτ_pos j)).2
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hA_char : A.charpoly = (X + 1) ^ (n₁₁ + n₂) * (X - 1) ^ (n₁₂ + n₂) := by
    rw [isConj_charpoly_eq hHC.isConj, hsSquareCanonical_charpoly_factor, hlam_char, hblk_char]
    ring
  obtain ⟨μs, δs, ηs, _, ss, ε₁s, ε₂s, _, _, _, _, _, _, _, _, _, _, hch_svd, hdiag_svd⟩ :=
    hA.exists_unitarilySimilar_involTSigma_and_isConj_diag
  let νs := (Finset.univ.filter fun i : Fin n ↦ 1 < (toEuclideanLin A).singularValues i).card
  have heq_ch : (X + (1 : Polynomial ℂ)) ^ (νs + μs + involNegSignCount ε₁s ε₂s) *
      (X - 1) ^ (νs + μs + involPosSignCount ε₁s ε₂s) =
      (X + 1) ^ (n₁₁ + n₂) * (X - 1) ^ (n₁₂ + n₂) :=
    hch_svd.symm.trans hA_char
  have hcount_neg : νs + μs + involNegSignCount ε₁s ε₂s = n₁₁ + n₂ := by
    have hroots := congrArg (fun p : Polynomial ℂ ↦ p.roots.count (-1 : ℂ)) heq_ch
    have hL := roots_count_linear_pow_prod (-1 : ℂ) 1 (by norm_num)
      (νs + μs + involNegSignCount ε₁s ε₂s) (νs + μs + involPosSignCount ε₁s ε₂s)
    have hR := roots_count_linear_pow_prod (-1 : ℂ) 1 (by norm_num) (n₁₁ + n₂) (n₁₂ + n₂)
    simp only [map_neg, map_one, sub_neg_eq_add] at hL hR
    exact hL.symm.trans (hroots.trans hR)
  rw [hcount_neg] at hdiag_svd
  exact ⟨hsum, hA_char, hdiag_svd⟩

/-- **Parameter comparison with Corollary 4 (line 640)**:
comparing the involutory Horn–Sergeichuk canonical form (`n₁₁` copies of `[-1]`, `n₁₂` copies of
`[+1]`, and `n₂` blocks `τ_j [[0, 1], [μ_j, 0]]`) against any canonical SVD `involTSigma` of
Corollary 4 (`ν`, `μ₀`, `η₁ = involPosSignCount`, `η₂ = involNegSignCount`, `s`)
yields `ν = n₂`, `μ₀ + η₂ = n₁₁`, `μ₀ + η₁ = n₁₂`, and equality of the singular-value multisets
`Multiset.map s Finset.univ.val = Multiset.map τ Finset.univ.val`. -/
theorem IsInvolutory.hsSquareCanonical_param_comparison {n n₁ n₂ ν μ₀ δ η : ℕ}
    (hn : n₁ + 2 * n₂ = n) (hdim : ν + μ₀ + δ + (ν + μ₀ + η) = n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsInvolutory A)
    {lam : Fin n₁ → ℂ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ} (hP : IsHSSquareParams τ μ)
    (hHC : IsUnitarilyHCongruent A (hsSquareCanonical hn lam τ μ))
    {s : Fin ν → ℝ} (hs_gt : ∀ j, 1 < s j)
    {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1)
    {U V : unitaryGroup (Fin n) ℂ}
    (hUV : (U : Matrix (Fin n) (Fin n) ℂ) = (V : Matrix (Fin n) (Fin n) ℂ) *
      involT ν μ₀ δ η hdim ε₁ ε₂)
    (hA_svd : A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ₀ δ η hdim s *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    let n₁₁ := (Finset.univ.filter fun i : Fin n₁ ↦ lam i = -1).card
    let n₁₂ := (Finset.univ.filter fun i : Fin n₁ ↦ lam i = 1).card
    ν = n₂ ∧
      μ₀ + involNegSignCount ε₁ ε₂ = n₁₁ ∧
      μ₀ + involPosSignCount ε₁ ε₂ = n₁₂ ∧
      Multiset.map s Finset.univ.val = Multiset.map τ Finset.univ.val := by
  intro n₁₁ n₁₂
  have hs_pos : ∀ j, 0 < s j := fun j ↦ lt_trans zero_lt_one (hs_gt j)
  obtain ⟨_, _, _, _, _, _, hch_svd, _⟩ :=
    involCanonicalSVD_cor1 hdim hs_pos hε₁ hε₂ hUV hA_svd
  obtain ⟨hsum, hch_hs, _⟩ := hA.hsSquareCanonical_charpoly_and_isConj_diag hn hP hHC
  obtain ⟨_, hτ_gt, _, _, _⟩ := hA.hsSquareCanonical_params hn hP hHC
  rcases hHC with ⟨V₀, hV₀⟩
  obtain ⟨_, _, Usvd, hσ_hs_nonneg, hA_svd_hs, hν_hs⟩ :=
    hA.hsSquareCanonical_svd_and_triplets hn hP hV₀
  have hσ_svd_nonneg : ∀ k : Fin n,
      0 ≤ involSigmaVec s ((involBlockEquiv ν μ₀ δ η hdim).symm k) := fun k ↦ by
    rcases (involBlockEquiv ν μ₀ δ η hdim).symm k with j | j | i | j | j | i <;>
      first | exact (hs_pos j).le | exact (inv_pos.mpr (hs_pos j)).le | exact zero_le_one
  have hA_svd' : A = (U : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun k ↦ (involSigmaVec s ((involBlockEquiv ν μ₀ δ η hdim).symm k) : ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    simpa only [involSigma_def] using hA_svd
  have hν_svd : (Finset.univ.filter fun k : Fin n ↦
      1 < (toEuclideanLin A).singularValues k).card = ν := by
    rw [singularValues_filter_card_of_unordered_svd hσ_svd_nonneg hA_svd' (fun r ↦ 1 < r)]
    let e := involBlockEquiv ν μ₀ δ η hdim
    suffices hbij : (Finset.univ : Finset (Fin ν)).card =
        (Finset.univ.filter fun i : Fin n ↦ 1 < involSigmaVec s (e.symm i)).card by
      simpa [Finset.card_fin] using hbij.symm
    refine Finset.card_bij (fun j _ ↦ e (Sum.inl j)) (fun j _ ↦ ?_)
      (fun _ _ _ _ heq ↦ Sum.inl.inj (e.injective heq)) (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [e.symm_apply_apply]; exact hs_gt j
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rcases hx : e.symm k with j | j | i | j | j | i <;> rw [hx] at hk
      · exact ⟨j, Finset.mem_univ _, (e.symm_apply_eq.mp hx).symm⟩
      · change 1 < (1 : ℝ) at hk; linarith
      · change 1 < (1 : ℝ) at hk; linarith
      · change 1 < (s j)⁻¹ at hk; have := inv_lt_one_of_one_lt₀ (hs_gt j); linarith
      · change 1 < (1 : ℝ) at hk; linarith
      · change 1 < (1 : ℝ) at hk; linarith
  have hν_eq : ν = n₂ := hν_svd.symm.trans hν_hs
  have hpos_neg := involPosSignCount_add_involNegSignCount hε₁ hε₂
  have heq_ch : (X + (1 : Polynomial ℂ)) ^ (ν + μ₀ + involNegSignCount ε₁ ε₂) *
      (X - 1) ^ (ν + μ₀ + involPosSignCount ε₁ ε₂) =
      (X + 1) ^ (n₁₁ + n₂) * (X - 1) ^ (n₁₂ + n₂) := hch_svd.symm.trans hch_hs
  have hcnt_neg : ν + μ₀ + involNegSignCount ε₁ ε₂ = n₁₁ + n₂ := by
    have hroots := congrArg (fun p : Polynomial ℂ ↦ p.roots.count (-1 : ℂ)) heq_ch
    have hL := roots_count_linear_pow_prod (-1 : ℂ) 1 (by norm_num)
      (ν + μ₀ + involNegSignCount ε₁ ε₂) (ν + μ₀ + involPosSignCount ε₁ ε₂)
    have hR := roots_count_linear_pow_prod (-1 : ℂ) 1 (by norm_num) (n₁₁ + n₂) (n₁₂ + n₂)
    simp only [map_neg, map_one, sub_neg_eq_add] at hL hR
    exact hL.symm.trans (hroots.trans hR)
  have hmult : Multiset.map s Finset.univ.val = Multiset.map τ Finset.univ.val := by
    refine Multiset.ext.mpr fun r ↦ ?_
    rw [Multiset.count_map, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
      ← Finset.filter_val, ← Finset.card_def]
    simp_rw [eq_comm (a := r)]
    by_cases hr : 1 < r
    · have hs_cnt : (Finset.univ.filter fun j : Fin ν ↦ s j = r).card =
          (Finset.univ.filter fun k : Fin n ↦ (toEuclideanLin A).singularValues k = r).card := by
        rw [singularValues_filter_card_of_unordered_svd hσ_svd_nonneg hA_svd' (fun t ↦ t = r)]
        exact (card_involSigma_eq_of_gt_one hdim hs_gt r hr).symm
      have hτ_cnt : (Finset.univ.filter fun j : Fin n₂ ↦ τ j = r).card =
          (Finset.univ.filter fun k : Fin n ↦ (toEuclideanLin A).singularValues k = r).card := by
        rw [singularValues_filter_card_of_unordered_svd hσ_hs_nonneg hA_svd_hs (fun t ↦ t = r)]
        exact (card_hsSigmaBlock_eq_of_gt_one hn hτ_gt r hr).symm
      exact hs_cnt.trans hτ_cnt.symm
    · have h0L : Finset.univ.filter (fun j : Fin ν ↦ s j = r) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j _ h ↦ hr (h ▸ hs_gt j)
      have h0R : Finset.univ.filter (fun j : Fin n₂ ↦ τ j = r) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j _ h ↦ hr (h ▸ hτ_gt j)
      rw [h0L, h0R]; rfl
  exact ⟨hν_eq, by omega, by omega, hmult⟩

end InvolutorySpecialization

/-! ### 5. Skew-Involutory Specialization (Section 3 lines 686–688) -/

section SkewInvolutorySpecialization

private noncomputable def skewHSSwapPhaseUnitary {n₁ n₂ n : ℕ} (hn : n₁ + 2 * n₂ = n) :
    unitaryGroup (Fin n) ℂ :=
  let e := hsSquareEquiv n₁ n₂ hn
  let d : Fin n₁ ⊕ (Fin 2 × Fin n₂) → ℂ
    | Sum.inl _ => 1
    | Sum.inr (r, _) => if r = 0 then 1 else Complex.I
  ⟨Matrix.reindex e e (diagonal d), by
    rw [reindex_apply, submatrix_equiv_mem_unitary, mem_unitaryGroup_iff, star_eq_conjTranspose,
      diagonal_conjTranspose, diagonal_mul_diagonal]
    ext x y
    by_cases hxy : x = y
    · subst hxy; rcases x with i | ⟨r, j⟩
      · simp [d]
      · fin_cases r <;> simp [d, Complex.conj_I, Complex.I_mul_I]
    · simp [hxy]⟩

private lemma neg_I_smul_hsSquareCanonical_conj {n₁ n₂ n : ℕ} (hn : n₁ + 2 * n₂ = n)
    (lam : Fin n₁ → ℂ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) :
    let D := skewHSSwapPhaseUnitary hn
    (-Complex.I) • hsSquareCanonical hn lam τ μ =
      (D : Matrix (Fin n) (Fin n) ℂ) *
        hsSquareCanonical hn (fun i ↦ -Complex.I * lam i) τ (-μ) *
        (D : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  intro D
  let e := hsSquareEquiv n₁ n₂ hn
  let d : Fin n₁ ⊕ (Fin 2 × Fin n₂) → ℂ
    | Sum.inl _ => 1
    | Sum.inr (r, _) => if r = 0 then 1 else Complex.I
  have hblk : (-Complex.I) • hsSquareBlock lam τ μ =
      diagonal d * hsSquareBlock (fun i ↦ -Complex.I * lam i) τ (-μ) * (diagonal d)ᴴ := by
    rw [diagonal_conjTranspose]
    ext x y
    rcases x with i | ⟨rx, jx⟩ <;> rcases y with i' | ⟨ry, jy⟩
    · by_cases hi : i = i' <;> simp [hsSquareBlock_inl_inl, d, hi]
    · simp
    · simp
    · fin_cases rx <;> fin_cases ry <;> by_cases hj : jx = jy
      all_goals simp [hsSquareBlock_inr_inr, blockDiagonal_apply, d, hj, Complex.conj_I]
      · ring
  rw [hsSquareCanonical_def, hsSquareCanonical_def, reindex_apply]
  calc (-Complex.I) • (hsSquareBlock lam τ μ).submatrix e.symm e.symm
      = ((-Complex.I) • hsSquareBlock lam τ μ).submatrix e.symm e.symm := rfl
    _ = (diagonal d * hsSquareBlock (fun i ↦ -Complex.I * lam i) τ (-μ) *
          (diagonal d)ᴴ).submatrix e.symm e.symm := by rw [hblk]
    _ = (D : Matrix (Fin n) (Fin n) ℂ) *
          Matrix.reindex e e (hsSquareBlock (fun i ↦ -Complex.I * lam i) τ (-μ)) *
          (D : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
        dsimp [D, skewHSSwapPhaseUnitary]
        change (diagonal d * hsSquareBlock _ _ _ * (diagonal d)ᴴ).submatrix e.symm e.symm =
          (Matrix.reindex e e (diagonal d)) *
            Matrix.reindex e e (hsSquareBlock _ _ _) *
            (Matrix.reindex e e (diagonal d))ᴴ
        rw [reindex_apply, reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv,
          submatrix_mul_equiv]

private lemma neg_I_smul_hsSquareCanonical_conj_unitary {n n₁ n₂ : ℕ} (hn : n₁ + 2 * n₂ = n)
    {A : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n₁ → ℂ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ}
    {V₀ : unitaryGroup (Fin n) ℂ}
    (hV₀ : A = (V₀ : Matrix (Fin n) (Fin n) ℂ) * hsSquareCanonical hn lam τ μ *
      (V₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    (-Complex.I) • A =
      ((V₀ * skewHSSwapPhaseUnitary hn : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        hsSquareCanonical hn (fun i ↦ -Complex.I * lam i) τ (-μ) *
        ((V₀ * skewHSSwapPhaseUnitary hn : unitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  rw [UnitaryGroup.mul_val, conjTranspose_mul]
  calc (-Complex.I) • A
      = (V₀ : Matrix (Fin n) (Fin n) ℂ) * ((-Complex.I) • hsSquareCanonical hn lam τ μ) *
          (V₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
        rw [hV₀, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by
        rw [neg_I_smul_hsSquareCanonical_conj hn lam τ μ]; simp only [Matrix.mul_assoc]

private def hsSkewPhaseVecV {ν μ δ η : ℕ} :
    Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η → ℂ
  | Sum.inl _ => -Complex.I
  | Sum.inr (Sum.inl _) => -Complex.I
  | Sum.inr (Sum.inr (Sum.inl _)) => -Complex.I
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => -1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => -1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => -Complex.I

private lemma hsSkewPhaseVecV_star_mul {ν μ δ η : ℕ}
    (x : Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η) :
    star (hsSkewPhaseVecV x) * hsSkewPhaseVecV x = 1 := by
  rcases x with _ | _ | _ | _ | _ | _ <;> simp [hsSkewPhaseVecV, Complex.conj_I, Complex.I_mul_I]

private lemma hsSkewPhaseVecU_star_mul {ν μ δ η : ℕ}
    (x : Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η) :
    star (Complex.I * hsSkewPhaseVecV x) * (Complex.I * hsSkewPhaseVecV x) = 1 := by
  rcases x with _ | _ | _ | _ | _ | _ <;> simp [hsSkewPhaseVecV, Complex.conj_I, Complex.I_mul_I]

private def hsSkewPhaseUnitaryV (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n) :
    unitaryGroup (Fin n) ℂ :=
  ⟨diagonal fun i ↦ hsSkewPhaseVecV ((involBlockEquiv ν μ δ η h).symm i), by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact hsSkewPhaseVecV_star_mul _⟩

private def hsSkewPhaseUnitaryU (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n) :
    unitaryGroup (Fin n) ℂ :=
  ⟨diagonal fun i ↦ Complex.I * hsSkewPhaseVecV ((involBlockEquiv ν μ δ η h).symm i), by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact hsSkewPhaseVecU_star_mul _⟩

private lemma hsSkewPhaseU_eq_I_smul_V (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) :
    (hsSkewPhaseUnitaryU ν μ δ η h : Matrix (Fin n) (Fin n) ℂ) =
      Complex.I • (hsSkewPhaseUnitaryV ν μ δ η h : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j; by_cases hij : i = j <;> simp [hsSkewPhaseUnitaryU, hsSkewPhaseUnitaryV, hij]

private lemma hsSkewPhaseVecV_conj_match {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ)
    (x : Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η) :
    (skewInvolSignVec (ν := ν) (μ := μ) ε₁ ε₂ x : ℂ) =
      star (hsSkewPhaseVecV x) * (Complex.I * (involSignVec (ν := ν) (μ := μ) ε₁ ε₂ x : ℂ)) *
        hsSkewPhaseVecV (involSwapPerm ν μ δ η x) := by
  have h1 : (1 : ℂ) = star (-Complex.I) * (Complex.I * 1) * (-1) := by
    simp [Complex.conj_I, Complex.I_mul_I]
  have h2 : (-1 : ℂ) = star (-1 : ℂ) * (Complex.I * 1) * (-Complex.I) := by
    simp [Complex.I_mul_I]
  have h3 (t : ℝ) :
      Complex.I * (t : ℂ) = star (-Complex.I) * (Complex.I * (t : ℂ)) * (-Complex.I) := by
    simp [Complex.conj_I]; linear_combination (t : ℂ) * Complex.I * Complex.I_sq
  rcases x with a | a | a | a | a | a
  · rw [skewInvolSignVec_b1]; exact h1
  · rw [skewInvolSignVec_b2]; exact h1
  · rw [skewInvolSignVec_b3]; exact h3 (ε₁ a)
  · rw [skewInvolSignVec_b4]; exact h2
  · rw [skewInvolSignVec_b5]; exact h2
  · rw [skewInvolSignVec_b6]; exact h3 (ε₂ a)

private lemma hsSkewInvolT_eq_conj_I_smul_involT (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    skewInvolT ν μ δ η h ε₁ ε₂ =
      (hsSkewPhaseUnitaryV ν μ δ η h : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        (Complex.I • involT ν μ δ η h ε₁ ε₂) *
        (hsSkewPhaseUnitaryV ν μ δ η h : Matrix (Fin n) (Fin n) ℂ) := by
  let e := involBlockEquiv ν μ δ η h
  have hDV : (hsSkewPhaseUnitaryV ν μ δ η h : Matrix (Fin n) (Fin n) ℂ) =
      diagonal fun i ↦ hsSkewPhaseVecV (e.symm i) := rfl
  have hDVh : (hsSkewPhaseUnitaryV ν μ δ η h : Matrix (Fin n) (Fin n) ℂ)ᴴ =
      diagonal fun i ↦ star (hsSkewPhaseVecV (e.symm i)) := by
    rw [hDV, diagonal_conjTranspose]; rfl
  ext i j
  rw [hDVh, hDV, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
    involT_def, involTReal_def, map_apply, reindex_apply, submatrix_apply, skewInvolT_apply]
  change _ = _ * (Complex.I * ((if involSwapPerm ν μ δ η (e.symm i) = e.symm j then
    involSignVec ε₁ ε₂ (e.symm i) else 0 : ℝ) : ℂ)) * _
  by_cases hsw : involSwapPerm ν μ δ η (e.symm i) = e.symm j
  · rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hsw h0,
      ite_eq_left_iff.mpr fun h0 ↦ absurd hsw h0, ← hsw]
    exact hsSkewPhaseVecV_conj_match ε₁ ε₂ (e.symm i)
  · change (if involSwapPerm ν μ δ η (e.symm i) = e.symm j then
      skewInvolSignVec ε₁ ε₂ (e.symm i) else 0) = _
    simp [hsw]

/-- **Skew-involutory parameter specialization (Section 3 lines 686–688)**:
if a skew-involutory matrix `A` (`A ^ 2 = -1`) is unitarily $H$-congruent to an admissible
Horn–Sergeichuk canonical form `hsSquareCanonical hn lam τ μ`, then every `1 × 1` entry satisfies
`lam i = Complex.I ∨ lam i = -Complex.I`, and every `2 × 2` block satisfies `1 < τ j`,
`μ j = -((τ j : ℂ) ^ 2)⁻¹`, `(μ j).re < 0`, `-1 < (μ j).re`, `(μ j).im = 0`, and
`(τ j : ℂ) * μ j = -((τ j : ℂ)⁻¹)`. -/
theorem IsSkewInvolutory.hsSquareCanonical_params {n n₁ n₂ : ℕ} (hn : n₁ + 2 * n₂ = n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsSkewInvolutory A)
    {lam : Fin n₁ → ℂ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ} (hP : IsHSSquareParams τ μ)
    (hHC : IsUnitarilyHCongruent A (hsSquareCanonical hn lam τ μ)) :
    (∀ i, lam i = Complex.I ∨ lam i = -Complex.I) ∧
      (∀ j, 1 < τ j) ∧
      (∀ j, μ j = -((τ j : ℂ) ^ 2)⁻¹) ∧
      (∀ j, (μ j).re < 0 ∧ -1 < (μ j).re ∧ (μ j).im = 0) ∧
      (∀ j, (τ j : ℂ) * μ j = -(τ j : ℂ)⁻¹) := by
  obtain ⟨hτ_pos, hμ_lt⟩ := isHSSquareParams_iff.mp hP
  let C := (-Complex.I) • A
  have hC : IsInvolutory C := hA.neg_I_smul
  have hHC_C : IsUnitarilyHCongruent C
      (hsSquareCanonical hn (fun i ↦ -Complex.I * lam i) τ (-μ)) := by
    rcases isUnitarilyHCongruent_iff.mp hHC with ⟨V₀, hV₀⟩
    exact isUnitarilyHCongruent_iff.mpr
      ⟨V₀ * skewHSSwapPhaseUnitary hn, neg_I_smul_hsSquareCanonical_conj_unitary hn hV₀⟩
  have hP_neg : IsHSSquareParams τ (-μ) :=
    isHSSquareParams_iff.mpr ⟨hτ_pos, fun j ↦ by simpa [norm_neg] using hμ_lt j⟩
  obtain ⟨hlamC, hτ, hμC, hμC_real, hprodC⟩ := hC.hsSquareCanonical_params hn hP_neg hHC_C
  have hlam : ∀ i, lam i = Complex.I ∨ lam i = -Complex.I := fun i ↦ by
    rcases hlamC i with h | h
    · left; simpa [← mul_assoc, Complex.I_mul_I] using congrArg (Complex.I * ·) h
    · right; simpa [← mul_assoc, Complex.I_mul_I] using congrArg (Complex.I * ·) h
  have hμ : ∀ j, μ j = -((τ j : ℂ) ^ 2)⁻¹ := fun j ↦ by
    simpa [neg_neg] using congrArg Neg.neg (hμC j)
  have hμ_real : ∀ j, (μ j).re < 0 ∧ -1 < (μ j).re ∧ (μ j).im = 0 := fun j ↦ by
    obtain ⟨h0, h1, him⟩ := hμC_real j
    change 0 < (-μ j).re at h0; change (-μ j).re < 1 at h1; change (-μ j).im = 0 at him
    rw [Complex.neg_re] at h0 h1; rw [Complex.neg_im] at him
    exact ⟨by linarith, by linarith, by linarith⟩
  have hprod : ∀ j, (τ j : ℂ) * μ j = -(τ j : ℂ)⁻¹ := fun j ↦ by
    simpa [mul_neg, neg_neg] using congrArg Neg.neg (hprodC j)
  exact ⟨hlam, hτ, hμ, hμ_real, hprod⟩

/-- **Block SVD of a skew-involutory `2 × 2` Horn–Sergeichuk block (line 686)**:
for `0 < τ`, `hsTwoBlock τ (-((τ : ℂ) ^ 2)⁻¹) = I₂ * diag(τ, τ⁻¹) * Zᴴ` where
`Z = !![0, -1; 1, 0]` is unitary, giving full singular triplets `(e₀, e₁, τ)` and
`(e₁, -e₀, τ⁻¹)`. -/
theorem hsTwoBlock_skewInvolutory_svd (τ : ℝ) (hτ : 0 < τ) :
    let Z : unitaryGroup (Fin 2) ℂ :=
      ⟨Matrix.of ![![(0 : ℂ), -1], ![1, 0]], by
        rw [mem_unitaryGroup_iff, star_eq_conjTranspose]; ext a b; fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]⟩
    hsTwoBlock τ (-((τ : ℂ) ^ 2)⁻¹) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) * diagonal ![(τ : ℂ), (τ⁻¹ : ℂ)] *
          (Z : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ∧
      IsFullSingularTriplet (hsTwoBlock τ (-((τ : ℂ) ^ 2)⁻¹)) ![1, 0] ![0, 1] τ ∧
      IsFullSingularTriplet (hsTwoBlock τ (-((τ : ℂ) ^ 2)⁻¹)) ![0, 1] ![-1, 0] τ⁻¹ := by
  intro Z
  have hτ_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hτ_mul : (τ : ℂ) * (-((τ : ℂ) ^ 2)⁻¹) = -((τ⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, mul_neg, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hτ_ne, one_mul]
  have hsvd : hsTwoBlock τ (-((τ : ℂ) ^ 2)⁻¹) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) * diagonal ![(τ : ℂ), (τ⁻¹ : ℂ)] *
        (Z : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Z, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, hτ_mul]
  have hσ_vec : ∀ i : Fin 2, 0 ≤ (![τ, τ⁻¹] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> [exact hτ.le; exact (inv_pos.mpr hτ).le]
  have hsvd' : hsTwoBlock τ (-((τ : ℂ) ^ 2)⁻¹) =
      ((1 : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        diagonal (fun i ↦ ((![τ, τ⁻¹] : Fin 2 → ℝ) i : ℂ)) *
        (Z : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Z, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, hτ_mul]
  have ht0 := IsFullSingularTriplet.of_svd hσ_vec hsvd' 0
  have ht1 := IsFullSingularTriplet.of_svd hσ_vec hsvd' 1
  have hcU0 : ((1 : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).col 0 = ![1, 0] := by
    ext i; fin_cases i <;> simp
  have hcU1 : ((1 : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).col 1 = ![0, 1] := by
    ext i; fin_cases i <;> simp
  have hcZ0 : (Z : Matrix (Fin 2) (Fin 2) ℂ).col 0 = ![0, 1] := by ext i; fin_cases i <;> simp [Z]
  have hcZ1 : (Z : Matrix (Fin 2) (Fin 2) ℂ).col 1 = ![-1, 0] := by
    ext i; fin_cases i <;> simp [Z]
  rw [hcU0, hcZ0] at ht0; rw [hcU1, hcZ1] at ht1
  exact ⟨hsvd, ht0, ht1⟩

/-- **Eigendecomposition via similarity of a skew-involutory `2 × 2` block (line 686)**:
for `0 < τ`, `hsTwoBlock τ (-((τ : ℂ) ^ 2)⁻¹)` is similar (`IsConj`) to
`diagonal ![-Complex.I, Complex.I]` and has characteristic polynomial
`(X + C Complex.I) * (X - C Complex.I)`. -/
theorem hsTwoBlock_skewInvolutory_isConj_diag (τ : ℝ) (hτ : 0 < τ) :
    IsConj (hsTwoBlock τ (-((τ : ℂ) ^ 2)⁻¹)) (diagonal ![-Complex.I, Complex.I]) ∧
      (hsTwoBlock τ (-((τ : ℂ) ^ 2)⁻¹)).charpoly = (X + C Complex.I) * (X - C Complex.I) := by
  have hτ_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  let S : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![Complex.I * (τ : ℂ), -(Complex.I * (τ : ℂ))], ![1, 1]]
  have hdet : IsUnit S.det := by
    rw [Matrix.det_fin_two]; simp only [S, of_apply, cons_val_zero, cons_val_one]
    rw [show (Complex.I * (τ : ℂ)) * 1 - -(Complex.I * (τ : ℂ)) * 1 =
      (2 : ℂ) * Complex.I * (τ : ℂ) by ring]
    exact Ne.isUnit (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hτ_ne)
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det S).mpr hdet
  have hconj : IsConj (diagonal ![-Complex.I, Complex.I]) (hsTwoBlock τ (-((τ : ℂ) ^ 2)⁻¹)) := by
    refine ⟨u, ?_⟩; rw [SemiconjBy, hu]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -(τ : ℂ) * Complex.I_sq
    · linear_combination -(τ : ℂ) * Complex.I_sq
    · field_simp [hτ_ne]
    · field_simp [hτ_ne]
  have hsym := hconj.symm
  have hchar : (hsTwoBlock τ (-((τ : ℂ) ^ 2)⁻¹)).charpoly =
      (X + C Complex.I) * (X - C Complex.I) := by
    rw [isConj_charpoly_eq hsym, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, sub_neg_eq_add]
  exact ⟨hsym, hchar⟩

/-- **Skew-involutory SVD modification (lines 686–688)**:
if `A` is skew-involutory and `A = V₀ * hsSquareCanonical hn lam τ μ * V₀ᴴ` with
`IsHSSquareParams τ μ`, then the columns of `V₀` give:
1. Full singular triplets `(lam i • u_i, u_i, 1)` on the `1 × 1` blocks;
2. Paired full singular triplets `(v_j, w_j, τ j)` and `(w_j, -v_j, (τ j)⁻¹)` on each `2 × 2`
   block with `1 < τ j`;
3. A global unitary SVD with `n₂` singular values strictly greater than `1`. -/
theorem IsSkewInvolutory.hsSquareCanonical_svd_and_triplets {n n₁ n₂ : ℕ} (hn : n₁ + 2 * n₂ = n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsSkewInvolutory A)
    {lam : Fin n₁ → ℂ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ} (hP : IsHSSquareParams τ μ)
    {V₀ : unitaryGroup (Fin n) ℂ}
    (hV₀ : A = (V₀ : Matrix (Fin n) (Fin n) ℂ) * hsSquareCanonical hn lam τ μ *
      (V₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    let e := hsSquareEquiv n₁ n₂ hn
    let colU : Fin n₁ ⊕ (Fin 2 × Fin n₂) → (Fin n → ℂ) :=
      fun z ↦ (V₀ : Matrix (Fin n) (Fin n) ℂ).col (e z)
    (∀ i : Fin n₁,
      A *ᵥ colU (Sum.inl i) = lam i • colU (Sum.inl i) ∧
      IsFullSingularTriplet A (lam i • colU (Sum.inl i)) (colU (Sum.inl i)) 1) ∧
    (∀ j : Fin n₂,
      1 < τ j ∧
      IsFullSingularTriplet A (colU (Sum.inr (0, j))) (colU (Sum.inr (1, j))) (τ j) ∧
      IsFullSingularTriplet A (colU (Sum.inr (1, j))) (-(colU (Sum.inr (0, j)))) (τ j)⁻¹) ∧
    (Finset.univ.filter fun k : Fin n ↦ 1 < (toEuclideanLin A).singularValues k).card = n₂ := by
  intro e colU
  obtain ⟨hτ_pos, hμ_lt⟩ := isHSSquareParams_iff.mp hP
  let C := (-Complex.I) • A
  have hC : IsInvolutory C := hA.neg_I_smul
  let D := skewHSSwapPhaseUnitary hn
  let V₁ : unitaryGroup (Fin n) ℂ := V₀ * D
  have hV₁ : C = (V₁ : Matrix (Fin n) (Fin n) ℂ) *
      hsSquareCanonical hn (fun i ↦ -Complex.I * lam i) τ (-μ) *
      (V₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ :=
    neg_I_smul_hsSquareCanonical_conj_unitary hn hV₀
  have hP_neg : IsHSSquareParams τ (-μ) :=
    isHSSquareParams_iff.mpr ⟨hτ_pos, fun j ↦ by simpa [norm_neg] using hμ_lt j⟩
  obtain ⟨htrip1, htrip2, _, _, _, hcardC⟩ :=
    hC.hsSquareCanonical_svd_and_triplets hn hP_neg hV₁
  have hAC : A = Complex.I • C := by
    dsimp [C]; rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hAh : Aᴴ = (-Complex.I) • Cᴴ := by
    rw [hAC, conjTranspose_smul, Complex.star_def, Complex.conj_I]
  have htoLp_smul (c : ℂ) (x : Fin n → ℂ) : WithLp.toLp 2 (c • x) = c • WithLp.toLp 2 x := rfl
  have htoLp_neg (x : Fin n → ℂ) : WithLp.toLp 2 (-x) = -WithLp.toLp 2 x := rfl
  have hcol_inl (i : Fin n₁) : (V₁ : Matrix (Fin n) (Fin n) ℂ).col (e (Sum.inl i)) =
      colU (Sum.inl i) := by
    ext row
    simp only [V₁, UnitaryGroup.mul_val, col_apply, Matrix.mul_apply, D, skewHSSwapPhaseUnitary,
      reindex_apply, submatrix_apply]
    rw [← e.sum_comp, Finset.sum_eq_single (Sum.inl i)]
    · simp [e, colU]
    · intro z _ hz; rcases z with i' | ⟨rz, jz⟩
      · simp [e, show i' ≠ i from fun h ↦ hz (congrArg Sum.inl h)]
      · simp
    · simp
  have hcol_inr (j : Fin n₂) (r : Fin 2) :
      (V₁ : Matrix (Fin n) (Fin n) ℂ).col (e (Sum.inr (r, j))) =
        (if r = 0 then (1 : ℂ) else Complex.I) • colU (Sum.inr (r, j)) := by
    ext row
    simp only [V₁, UnitaryGroup.mul_val, col_apply, Matrix.mul_apply, D, skewHSSwapPhaseUnitary,
      reindex_apply, submatrix_apply, Pi.smul_apply, smul_eq_mul]
    rw [← e.sum_comp, Finset.sum_eq_single (Sum.inr (r, j))]
    · fin_cases r <;> simp [e, colU, mul_comm]
    · intro z _ hz; rcases z with i' | ⟨rz, jz⟩
      · simp
      · by_cases hj : jz = j
        · subst hj; fin_cases r <;> fin_cases rz <;> first | exact absurd rfl hz | simp [e]
        · simp [e, hj]
    · simp
  have htrip_scale {u v : Fin n → ℂ} {σ : ℝ} (ht : IsFullSingularTriplet C u v σ) :
      IsFullSingularTriplet A (Complex.I • u) v σ := by
    rcases _root_.Papers.arxiv_1905_11106.isFullSingularTriplet_iff.mp ht with
      ⟨⟨hu, hv, hσ, hCv⟩, hChu⟩
    refine _root_.Papers.arxiv_1905_11106.isFullSingularTriplet_iff.mpr ⟨⟨?_, hv, hσ, ?_⟩, ?_⟩
    · rw [htoLp_smul, norm_smul, Complex.norm_I, one_mul]; exact hu
    · rw [hAC, Matrix.smul_mulVec, hCv, smul_comm]
    · rw [hAh, Matrix.smul_mulVec, Matrix.mulVec_smul, hChu, smul_smul, neg_mul,
        Complex.I_mul_I, neg_neg, one_smul]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · obtain ⟨_, hft⟩ := htrip1 i
    have hftA := htrip_scale (show IsFullSingularTriplet C
        ((-Complex.I * lam i) • colU (Sum.inl i)) (colU (Sum.inl i)) 1 by
      simpa only [← hcol_inl i] using hft)
    have hlamI : Complex.I • ((-Complex.I * lam i) • colU (Sum.inl i)) =
        lam i • colU (Sum.inl i) := by
      rw [smul_smul, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [hlamI] at hftA
    exact ⟨by simpa using hftA.1.2.2.2, hftA⟩
  · obtain ⟨hτ, hft0, hft1⟩ := htrip2 j
    have hc0 : (V₁ : Matrix (Fin n) (Fin n) ℂ).col (hsSquareEquiv n₁ n₂ hn (Sum.inr (0, j))) =
        colU (Sum.inr (0, j)) := by simpa [e] using hcol_inr j 0
    have hc1 : (V₁ : Matrix (Fin n) (Fin n) ℂ).col (hsSquareEquiv n₁ n₂ hn (Sum.inr (1, j))) =
        Complex.I • colU (Sum.inr (1, j)) := by simpa [e] using hcol_inr j 1
    have hft0' : IsFullSingularTriplet C (colU (Sum.inr (0, j)))
        (Complex.I • colU (Sum.inr (1, j))) (τ j) := by simpa only [← hc0, ← hc1] using hft0
    have hft1' : IsFullSingularTriplet C (Complex.I • colU (Sum.inr (1, j)))
        (colU (Sum.inr (0, j))) (τ j)⁻¹ := by simpa only [← hc0, ← hc1] using hft1
    have hft0_clean : IsFullSingularTriplet A (colU (Sum.inr (0, j))) (colU (Sum.inr (1, j)))
        (τ j) := by
      rcases _root_.Papers.arxiv_1905_11106.isFullSingularTriplet_iff.mp hft0' with
        ⟨⟨hu, hv, hσ, hCv⟩, hChu⟩
      refine _root_.Papers.arxiv_1905_11106.isFullSingularTriplet_iff.mpr
        ⟨⟨hu, ?_, hσ, ?_⟩, ?_⟩
      · simpa [htoLp_smul, norm_smul] using hv
      · rw [hAC, Matrix.smul_mulVec, ← Matrix.mulVec_smul, hCv]
      · rw [hAh, Matrix.smul_mulVec, hChu, smul_smul, smul_smul]
        congr 1; linear_combination -(τ j : ℂ) * Complex.I_sq
    have hft1_clean : IsFullSingularTriplet A (colU (Sum.inr (1, j)))
        (-(colU (Sum.inr (0, j)))) (τ j)⁻¹ := by
      rcases _root_.Papers.arxiv_1905_11106.isFullSingularTriplet_iff.mp hft1' with
        ⟨⟨hu, hv, hσ, hCv⟩, hChu⟩
      refine _root_.Papers.arxiv_1905_11106.isFullSingularTriplet_iff.mpr
        ⟨⟨?_, ?_, hσ, ?_⟩, ?_⟩
      · simpa [htoLp_smul, norm_smul] using hu
      · simpa [htoLp_neg, norm_neg] using hv
      · rw [hAC, Matrix.mulVec_neg, Matrix.smul_mulVec, hCv, smul_smul, smul_smul, ← neg_smul]
        congr 1; linear_combination -(((τ j)⁻¹ : ℝ) : ℂ) * Complex.I_sq
      · have hw : colU (Sum.inr (1, j)) = (-Complex.I) • (Complex.I • colU (Sum.inr (1, j))) := by
          rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
        conv_lhs => rw [hw]
        rw [hAh, Matrix.smul_mulVec, Matrix.mulVec_smul, hChu, smul_smul, smul_smul, smul_neg,
          ← neg_smul]
        congr 1; linear_combination (((τ j)⁻¹ : ℝ) : ℂ) * Complex.I_sq
    exact ⟨hτ, hft0_clean, hft1_clean⟩
  · have heq : (Finset.univ.filter fun k : Fin n ↦
        1 < (toEuclideanLin A).singularValues k).card =
        (Finset.univ.filter fun k : Fin n ↦
          1 < (toEuclideanLin C).singularValues k).card := by
      dsimp [C]; rw [singularValues_neg_I_smul]
    exact heq.trans hcardC

/-- **Characteristic polynomial and similarity diagonalization of skew-involutory
Horn–Sergeichuk form (lines 686–688)**:
with `n₁₁ := #{i | lam i = -Complex.I}` and `n₁₂ := #{i | lam i = Complex.I}`, we have
`n₁₁ + n₁₂ = n₁`,
`A.charpoly = (X + C Complex.I) ^ (n₁₁ + n₂) * (X - C Complex.I) ^ (n₁₂ + n₂)`, and
`IsConj A (diagonal fun i : Fin n ↦ if (i : ℕ) < n₁₁ + n₂ then -Complex.I else Complex.I)`. -/
theorem IsSkewInvolutory.hsSquareCanonical_charpoly_and_isConj_diag {n n₁ n₂ : ℕ}
    (hn : n₁ + 2 * n₂ = n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsSkewInvolutory A)
    {lam : Fin n₁ → ℂ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ} (hP : IsHSSquareParams τ μ)
    (hHC : IsUnitarilyHCongruent A (hsSquareCanonical hn lam τ μ)) :
    let n₁₁ := (Finset.univ.filter fun i : Fin n₁ ↦ lam i = -Complex.I).card
    let n₁₂ := (Finset.univ.filter fun i : Fin n₁ ↦ lam i = Complex.I).card
    n₁₁ + n₁₂ = n₁ ∧
      A.charpoly = (X + C Complex.I) ^ (n₁₁ + n₂) * (X - C Complex.I) ^ (n₁₂ + n₂) ∧
      IsConj A (diagonal fun i : Fin n ↦
        if (i : ℕ) < n₁₁ + n₂ then -Complex.I else Complex.I) := by
  intro n₁₁ n₁₂
  obtain ⟨hτ_pos, _⟩ := isHSSquareParams_iff.mp hP
  obtain ⟨hlam, _, hμ, _, _⟩ := hA.hsSquareCanonical_params hn hP hHC
  have hsum : n₁₁ + n₁₂ = n₁ := by
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin n₁ ↦ lam i = -Complex.I)
        (Finset.univ.filter fun i : Fin n₁ ↦ lam i = Complex.I) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2
      exact (mul_ne_zero (by norm_num) Complex.I_ne_zero)
        (by linear_combination sub_eq_zero.mpr h2 : (-2 : ℂ) * Complex.I = 0)
    have hunion :
        (Finset.univ.filter fun i : Fin n₁ ↦ lam i = -Complex.I) ∪
          (Finset.univ.filter fun i : Fin n₁ ↦ lam i = Complex.I) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (hlam i).symm
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_fin] at hcard; exact hcard.symm
  have hlam_char : (diagonal lam).charpoly =
      (X + C Complex.I) ^ n₁₁ * (X - C Complex.I) ^ n₁₂ := by
    rw [Matrix.charpoly_diagonal, ← Finset.prod_filter_mul_prod_filter_not
      (Finset.univ : Finset (Fin n₁)) (fun i ↦ lam i = -Complex.I) (fun i ↦ X - C (lam i))]
    have hL : (∏ i ∈ Finset.univ.filter (fun i : Fin n₁ ↦ lam i = -Complex.I),
        (X - C (lam i))) = (X + C Complex.I) ^ n₁₁ := by
      rw [Finset.prod_congr rfl (fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2, map_neg, sub_neg_eq_add]), Finset.prod_const]
    have hR : (∏ i ∈ Finset.univ.filter (fun i : Fin n₁ ↦ ¬lam i = -Complex.I),
        (X - C (lam i))) = (X - C Complex.I) ^ n₁₂ := by
      have hf : (Finset.univ.filter fun i : Fin n₁ ↦ ¬lam i = -Complex.I) =
          Finset.univ.filter fun i : Fin n₁ ↦ lam i = Complex.I := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hne ↦ (hlam i).resolve_right hne, fun h1 hneg ↦
          (mul_ne_zero (by norm_num) Complex.I_ne_zero)
            (by rw [h1] at hneg; linear_combination hneg : (2 : ℂ) * Complex.I = 0)⟩
      rw [hf, Finset.prod_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
        Finset.prod_const]
    rw [hL, hR]
  have hblk_char : (∏ j : Fin n₂, (hsTwoBlock (τ j) (μ j)).charpoly) =
      (X + C Complex.I) ^ n₂ * (X - C Complex.I) ^ n₂ := by
    have hterm : ∀ j : Fin n₂,
        (hsTwoBlock (τ j) (μ j)).charpoly = (X + C Complex.I) * (X - C Complex.I) := fun j ↦ by
      rw [hμ j]; exact (hsTwoBlock_skewInvolutory_isConj_diag (τ j) (hτ_pos j)).2
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hA_char : A.charpoly =
      (X + C Complex.I) ^ (n₁₁ + n₂) * (X - C Complex.I) ^ (n₁₂ + n₂) := by
    rw [isConj_charpoly_eq hHC.isConj, hsSquareCanonical_charpoly_factor, hlam_char, hblk_char]
    ring
  obtain ⟨μs, δs, ηs, _, ss, ε₁s, ε₂s, _, _, _, _, _, _, _, _, _, _, _, hch_svd, hdiag_svd⟩ :=
    hA.exists_unitarilySimilar_skewInvolTSigma_and_isConj_diag
  let νs := (Finset.univ.filter fun i : Fin n ↦ 1 < (toEuclideanLin A).singularValues i).card
  have heq_ch : (X + C Complex.I) ^ (νs + μs + involNegSignCount ε₁s ε₂s) *
      (X - C Complex.I) ^ (νs + μs + involPosSignCount ε₁s ε₂s) =
      (X + C Complex.I) ^ (n₁₁ + n₂) * (X - C Complex.I) ^ (n₁₂ + n₂) :=
    hch_svd.symm.trans hA_char
  have hcount_neg : νs + μs + involNegSignCount ε₁s ε₂s = n₁₁ + n₂ := by
    have hroots := congrArg (fun p : Polynomial ℂ ↦ p.roots.count (-Complex.I)) heq_ch
    have hneI : (-Complex.I : ℂ) ≠ Complex.I := fun h ↦
      (mul_ne_zero (by norm_num) Complex.I_ne_zero)
        (by linear_combination -h : (2 : ℂ) * Complex.I = 0)
    have hL := roots_count_linear_pow_prod (-Complex.I) Complex.I hneI
      (νs + μs + involNegSignCount ε₁s ε₂s) (νs + μs + involPosSignCount ε₁s ε₂s)
    have hR := roots_count_linear_pow_prod (-Complex.I) Complex.I hneI (n₁₁ + n₂) (n₁₂ + n₂)
    simp only [map_neg, sub_neg_eq_add] at hL hR
    exact hL.symm.trans (hroots.trans hR)
  rw [hcount_neg] at hdiag_svd
  exact ⟨hsum, hA_char, hdiag_svd⟩

/-- **Parameter comparison for skew-involutory matrices (`skewInvolTSigma` vs Eq. (2.4),
lines 686–688)**:
comparing the skew-involutory Horn–Sergeichuk canonical form (`n₁₁` copies of `[-I]`, `n₁₂` copies
of `[+I]`, and `n₂` blocks `τ_j [[0, 1], [μ_j, 0]]`) against any skew-involutory canonical SVD
`skewInvolTSigma` gives `ν = n₂`, `μ₀ + η₂ = n₁₁`, `μ₀ + η₁ = n₁₂`, and
`Multiset.map s Finset.univ.val = Multiset.map τ Finset.univ.val`. -/
theorem IsSkewInvolutory.hsSquareCanonical_param_comparison {n n₁ n₂ ν μ₀ δ η : ℕ}
    (hn : n₁ + 2 * n₂ = n) (hdim : ν + μ₀ + δ + (ν + μ₀ + η) = n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsSkewInvolutory A)
    {lam : Fin n₁ → ℂ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ} (hP : IsHSSquareParams τ μ)
    (hHC : IsUnitarilyHCongruent A (hsSquareCanonical hn lam τ μ))
    {s : Fin ν → ℝ} (hs_gt : ∀ j, 1 < s j)
    {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1)
    {U V : unitaryGroup (Fin n) ℂ}
    (hUV : (U : Matrix (Fin n) (Fin n) ℂ) = (V : Matrix (Fin n) (Fin n) ℂ) *
      skewInvolT ν μ₀ δ η hdim ε₁ ε₂)
    (hA_svd : A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ₀ δ η hdim s *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    let n₁₁ := (Finset.univ.filter fun i : Fin n₁ ↦ lam i = -Complex.I).card
    let n₁₂ := (Finset.univ.filter fun i : Fin n₁ ↦ lam i = Complex.I).card
    ν = n₂ ∧
      μ₀ + involNegSignCount ε₁ ε₂ = n₁₁ ∧
      μ₀ + involPosSignCount ε₁ ε₂ = n₁₂ ∧
      Multiset.map s Finset.univ.val = Multiset.map τ Finset.univ.val := by
  intro n₁₁ n₁₂
  obtain ⟨hτ_pos, hμ_lt⟩ := isHSSquareParams_iff.mp hP
  let C := (-Complex.I) • A
  have hC : IsInvolutory C := hA.neg_I_smul
  have hHC_C : IsUnitarilyHCongruent C
      (hsSquareCanonical hn (fun i ↦ -Complex.I * lam i) τ (-μ)) := by
    rcases isUnitarilyHCongruent_iff.mp hHC with ⟨V₀, hV₀⟩
    exact isUnitarilyHCongruent_iff.mpr
      ⟨V₀ * skewHSSwapPhaseUnitary hn, neg_I_smul_hsSquareCanonical_conj_unitary hn hV₀⟩
  have hP_neg : IsHSSquareParams τ (-μ) :=
    isHSSquareParams_iff.mpr ⟨hτ_pos, fun j ↦ by simpa [norm_neg] using hμ_lt j⟩
  let DU := hsSkewPhaseUnitaryU ν μ₀ δ η hdim
  let DV := hsSkewPhaseUnitaryV ν μ₀ δ η hdim
  let UC : unitaryGroup (Fin n) ℂ := U * DU⁻¹
  let VC : unitaryGroup (Fin n) ℂ := V * DV⁻¹
  have hUC_eq : (UC : Matrix (Fin n) (Fin n) ℂ) =
      (U : Matrix (Fin n) (Fin n) ℂ) * (DU : Matrix (Fin n) (Fin n) ℂ)ᴴ := rfl
  have hVC_eq : (VC : Matrix (Fin n) (Fin n) ℂ) =
      (V : Matrix (Fin n) (Fin n) ℂ) * (DV : Matrix (Fin n) (Fin n) ℂ)ᴴ := rfl
  have hDU_eq : (DU : Matrix (Fin n) (Fin n) ℂ) =
      Complex.I • (DV : Matrix (Fin n) (Fin n) ℂ) := hsSkewPhaseU_eq_I_smul_V ν μ₀ δ η hdim
  have hUV_C : (UC : Matrix (Fin n) (Fin n) ℂ) =
      (VC : Matrix (Fin n) (Fin n) ℂ) * involT ν μ₀ δ η hdim ε₁ ε₂ := by
    have hconj : skewInvolT ν μ₀ δ η hdim ε₁ ε₂ =
        (DV : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Complex.I • involT ν μ₀ δ η hdim ε₁ ε₂) *
          (DV : Matrix (Fin n) (Fin n) ℂ) :=
      hsSkewInvolT_eq_conj_I_smul_involT ν μ₀ δ η hdim ε₁ ε₂
    have hDU_inv : (DU : Matrix (Fin n) (Fin n) ℂ)ᴴ =
        (-Complex.I) • (DV : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
      rw [hDU_eq, conjTranspose_smul, Complex.star_def, Complex.conj_I]
    have hskew_eq : skewInvolT ν μ₀ δ η hdim ε₁ ε₂ *
        ((-Complex.I) • (DV : Matrix (Fin n) (Fin n) ℂ)ᴴ) =
        (DV : Matrix (Fin n) (Fin n) ℂ)ᴴ * involT ν μ₀ δ η hdim ε₁ ε₂ := by
      rw [hconj, Matrix.mul_smul, Matrix.mul_assoc, unitary_mul_conj DV, Matrix.mul_one,
        Matrix.mul_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    calc (UC : Matrix (Fin n) (Fin n) ℂ)
        = (V : Matrix (Fin n) (Fin n) ℂ) * (skewInvolT ν μ₀ δ η hdim ε₁ ε₂ *
            ((-Complex.I) • (DV : Matrix (Fin n) (Fin n) ℂ)ᴴ)) := by
          rw [hUC_eq, hUV, hDU_inv, Matrix.mul_assoc]
      _ = (VC : Matrix (Fin n) (Fin n) ℂ) * involT ν μ₀ δ η hdim ε₁ ε₂ := by
          rw [hskew_eq, ← Matrix.mul_assoc, ← hVC_eq]
  have hC_svd : C = (UC : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ₀ δ η hdim s *
      (VC : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    have hcomm : (DU : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ₀ δ η hdim s =
        involSigma ν μ₀ δ η hdim s * (DU : Matrix (Fin n) (Fin n) ℂ) := by
      have hDU_diag : (DU : Matrix (Fin n) (Fin n) ℂ) =
          diagonal fun i ↦ Complex.I * hsSkewPhaseVecV ((involBlockEquiv ν μ₀ δ η hdim).symm i) :=
        rfl
      rw [hDU_diag, involSigma_def, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; funext i; ring
    have hVC_h : (VC : Matrix (Fin n) (Fin n) ℂ)ᴴ =
        (DV : Matrix (Fin n) (Fin n) ℂ) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
      rw [hVC_eq, conjTranspose_mul, conjTranspose_conjTranspose]
    have hDU_h : (DU : Matrix (Fin n) (Fin n) ℂ)ᴴ * (DV : Matrix (Fin n) (Fin n) ℂ) =
        (-Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [hDU_eq, conjTranspose_smul, Complex.star_def, Complex.conj_I, Matrix.smul_mul,
        unitary_conj_mul DV]
    have hcomm_h : (DU : Matrix (Fin n) (Fin n) ℂ)ᴴ * involSigma ν μ₀ δ η hdim s =
        involSigma ν μ₀ δ η hdim s * (DU : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
      calc (DU : Matrix (Fin n) (Fin n) ℂ)ᴴ * involSigma ν μ₀ δ η hdim s
          = (DU : Matrix (Fin n) (Fin n) ℂ)ᴴ * (involSigma ν μ₀ δ η hdim s *
              (DU : Matrix (Fin n) (Fin n) ℂ)) * (DU : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
            simp only [Matrix.mul_assoc, unitary_mul_conj DU, Matrix.mul_one]
        _ = (DU : Matrix (Fin n) (Fin n) ℂ)ᴴ * ((DU : Matrix (Fin n) (Fin n) ℂ) *
              involSigma ν μ₀ δ η hdim s) * (DU : Matrix (Fin n) (Fin n) ℂ)ᴴ := by rw [← hcomm]
        _ = involSigma ν μ₀ δ η hdim s * (DU : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
            rw [← Matrix.mul_assoc ((DU : Matrix (Fin n) (Fin n) ℂ)ᴴ), unitary_conj_mul DU,
              Matrix.one_mul]
    calc C = (-Complex.I) • ((U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ₀ δ η hdim s *
            (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by dsimp [C]; rw [hA_svd]
      _ = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ₀ δ η hdim s *
            (((-Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
              (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul]
      _ = (U : Matrix (Fin n) (Fin n) ℂ) *
            (involSigma ν μ₀ δ η hdim s * (DU : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
            ((DV : Matrix (Fin n) (Fin n) ℂ) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
          rw [← hDU_h]; simp only [Matrix.mul_assoc]
      _ = (UC : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ₀ δ η hdim s *
            (VC : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
          rw [← hcomm_h, hUC_eq, hVC_h]; simp only [Matrix.mul_assoc]
  obtain ⟨hν, hneg, hpos, hmult⟩ :=
    hC.hsSquareCanonical_param_comparison hn hdim hP_neg hHC_C hs_gt hε₁ hε₂ hUV_C hC_svd
  have h11 : (Finset.univ.filter fun i : Fin n₁ ↦ (-Complex.I * lam i) = -1).card = n₁₁ := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by simpa [← mul_assoc, Complex.I_mul_I] using congrArg (Complex.I * ·) h,
      fun h ↦ by rw [h]; simp [mul_neg, Complex.I_mul_I]⟩
  have h12 : (Finset.univ.filter fun i : Fin n₁ ↦ (-Complex.I * lam i) = 1).card = n₁₂ := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by simpa [← mul_assoc, Complex.I_mul_I] using congrArg (Complex.I * ·) h,
      fun h ↦ by rw [h]; simp [neg_mul, Complex.I_mul_I]⟩
  rw [h11] at hneg; rw [h12] at hpos
  exact ⟨hν, hneg, hpos, hmult⟩

end SkewInvolutorySpecialization

/-! ### 6. Concrete Non-Normal Non-Vacuity Witnesses -/

section Witnesses

private lemma hsSquareCanonical_not_isStarNormal_of_zero_block {n₁ n₂ n : ℕ}
    (hn : n₁ + 2 * n₂ = n) (hn₂ : 0 < n₂) (lam : Fin n₁ → ℂ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ)
    (hneq : ‖(hsSquareBlock lam τ μ) (Sum.inr (1, ⟨0, hn₂⟩)) (Sum.inr (0, ⟨0, hn₂⟩))‖ ≠
      ‖(hsSquareBlock lam τ μ) (Sum.inr (0, ⟨0, hn₂⟩)) (Sum.inr (1, ⟨0, hn₂⟩))‖) :
    ¬ IsStarNormal (hsSquareCanonical hn lam τ μ) := by
  intro ⟨h⟩
  let e := hsSquareEquiv n₁ n₂ hn
  let j0 : Fin n₂ := ⟨0, hn₂⟩
  let B := hsSquareBlock lam τ μ
  have hL : ((hsSquareCanonical hn lam τ μ)ᴴ * hsSquareCanonical hn lam τ μ)
      (e (Sum.inr (0, j0))) (e (Sum.inr (0, j0))) =
      (Bᴴ * B) (Sum.inr (0, j0)) (Sum.inr (0, j0)) := by
    rw [hsSquareCanonical_def, reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv]
    simp [e, B]
  have hR : (hsSquareCanonical hn lam τ μ * (hsSquareCanonical hn lam τ μ)ᴴ)
      (e (Sum.inr (0, j0))) (e (Sum.inr (0, j0))) =
      (B * Bᴴ) (Sum.inr (0, j0)) (Sum.inr (0, j0)) := by
    rw [hsSquareCanonical_def, reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv]
    simp [e, B]
  have hB_l : (Bᴴ * B) (Sum.inr (0, j0)) (Sum.inr (0, j0)) =
      ((τ j0 ^ 2 * ‖μ j0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
      Finset.sum_eq_zero (fun i _ ↦ by simp [B, conjTranspose_apply]), zero_add,
      Finset.sum_eq_single j0
        (fun j _ hj ↦ by simp [B, conjTranspose_apply, blockDiagonal_apply, hj]) (by simp),
      Finset.sum_eq_single j0
        (fun j _ hj ↦ by simp [B, conjTranspose_apply, blockDiagonal_apply, hj]) (by simp)]
    simp only [B, conjTranspose_apply, hsSquareBlock_inr_inr, blockDiagonal_apply_eq,
      hsTwoBlock_zero_zero, star_zero, zero_mul, hsTwoBlock_one_zero, zero_add]
    have hnorm : (starRingEnd ℂ) (μ j0) * μ j0 = ((‖μ j0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow]
    calc star ((τ j0 : ℂ) * μ j0) * ((τ j0 : ℂ) * μ j0)
        = (τ j0 : ℂ) ^ 2 * ((starRingEnd ℂ) (μ j0) * μ j0) := by
          rw [Complex.star_def, map_mul, Complex.conj_ofReal]; ring
      _ = ((τ j0 ^ 2 * ‖μ j0‖ ^ 2 : ℝ) : ℂ) := by
          rw [hnorm, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  have hB_r : (B * Bᴴ) (Sum.inr (0, j0)) (Sum.inr (0, j0)) = ((τ j0 ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
      Finset.sum_eq_zero (fun i _ ↦ by simp [B, conjTranspose_apply]), zero_add,
      Finset.sum_eq_single j0
        (fun j _ hj ↦ by simp [B, conjTranspose_apply, blockDiagonal_apply, hj.symm]) (by simp),
      Finset.sum_eq_single j0
        (fun j _ hj ↦ by simp [B, conjTranspose_apply, blockDiagonal_apply, hj.symm]) (by simp)]
    simp only [B, conjTranspose_apply, hsSquareBlock_inr_inr, blockDiagonal_apply_eq,
      hsTwoBlock_zero_zero, star_zero, mul_zero, hsTwoBlock_zero_one, zero_add]
    rw [Complex.star_def, Complex.conj_ofReal, ← sq, Complex.ofReal_pow]
  have heq := congr_fun₂ h.eq (e (Sum.inr (0, j0))) (e (Sum.inr (0, j0)))
  rw [star_eq_conjTranspose, hL, hR, hB_l, hB_r] at heq
  have hnorm_l : ‖B (Sum.inr (1, j0)) (Sum.inr (0, j0))‖ ^ 2 = τ j0 ^ 2 * ‖μ j0‖ ^ 2 := by
    simp [B, hsTwoBlock_one_zero, mul_pow]
  have hnorm_r : ‖B (Sum.inr (0, j0)) (Sum.inr (1, j0))‖ ^ 2 = τ j0 ^ 2 := by
    simp [B, hsTwoBlock_zero_one]
  rw [← hnorm_l, ← hnorm_r] at heq
  exact hneq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_inj.mp heq))

/-- Concrete `5 × 5` non-normal, non-involutory, non-skew-involutory matrix with normal square
realizing Horn–Sergeichuk canonical parameters `n₁ = 1` (`lam = ![1 + Complex.I]`) and `n₂ = 2`
(`τ = ![2, 3]`, `μ = ![(2 : ℂ)⁻¹, 0]`). -/
noncomputable def hsSquareWitness5 : Matrix (Fin 5) (Fin 5) ℂ :=
  hsSquareCanonical (n₁ := 1) (n₂ := 2) rfl ![1 + Complex.I] ![2, 3] ![(2 : ℂ)⁻¹, 0]

/-- Definitional expansion of `hsSquareWitness5`. -/
theorem hsSquareWitness5_def : hsSquareWitness5 =
    hsSquareCanonical (n₁ := 1) (n₂ := 2) rfl ![1 + Complex.I] ![2, 3] ![(2 : ℂ)⁻¹, 0] := by
  rfl

/-- Non-vacuity witness for Theorem 6: `hsSquareWitness5` has
admissible parameters (`IsHSSquareParams`), normal square (`IsStarNormal (hsSquareWitness5 ^ 2)`),
is non-normal, non-involutory, and non-skew-involutory. -/
theorem hsSquareWitness5_properties :
    IsHSSquareParams (![2, 3] : Fin 2 → ℝ) (![(2 : ℂ)⁻¹, 0] : Fin 2 → ℂ) ∧
      IsStarNormal (hsSquareWitness5 ^ 2) ∧
      ¬ IsStarNormal hsSquareWitness5 ∧
      ¬ IsInvolutory hsSquareWitness5 ∧
      ¬ IsSkewInvolutory hsSquareWitness5 := by
  have hP : IsHSSquareParams (![2, 3] : Fin 2 → ℝ) (![(2 : ℂ)⁻¹, 0] : Fin 2 → ℂ) :=
    isHSSquareParams_iff.mpr ⟨fun j ↦ by fin_cases j <;> norm_num,
      fun j ↦ by fin_cases j <;> norm_num⟩
  have hnorm2 : IsStarNormal (hsSquareWitness5 ^ 2) :=
    isStarNormal_sq_of_unitarilyHCongruent_hsSquareCanonical (n₁ := 1) (n₂ := 2) rfl
      (IsUnitarilyHCongruent.refl _)
  have hnonnorm : ¬ IsStarNormal hsSquareWitness5 :=
    hsSquareCanonical_not_isStarNormal_of_zero_block (n₁ := 1) (n₂ := 2) rfl (by omega)
      ![1 + Complex.I] ![2, 3] ![(2 : ℂ)⁻¹, 0] (by simp)
  have him_ne : ((1 + Complex.I) ^ 2).im ≠ 0 := by simp [sq]
  refine ⟨hP, hnorm2, hnonnorm, ?_, ?_⟩
  · intro hinv
    have heq := congr_fun₂ (isInvolutory_iff.mp hinv)
      (hsSquareEquiv 1 2 rfl (Sum.inl 0)) (hsSquareEquiv 1 2 rfl (Sum.inl 0))
    rw [hsSquareWitness5_def, hsSquareCanonical_sq] at heq
    simp only [diagonal_apply_eq, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
      Matrix.cons_val_zero, Matrix.one_apply_eq] at heq
    exact him_ne (by simpa using congrArg Complex.im heq)
  · intro hskew
    have heq := congr_fun₂ (isSkewInvolutory_iff.mp hskew)
      (hsSquareEquiv 1 2 rfl (Sum.inl 0)) (hsSquareEquiv 1 2 rfl (Sum.inl 0))
    rw [hsSquareWitness5_def, hsSquareCanonical_sq] at heq
    simp only [diagonal_apply_eq, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
      Matrix.cons_val_zero, Matrix.neg_apply, Matrix.one_apply_eq] at heq
    exact him_ne (by simpa using congrArg Complex.im heq)

/-- Concrete `4 × 4` non-normal involutory matrix realizing Horn–Sergeichuk form Eq. (2.5)
with `n₁ = 2` (`lam = ![-1, 1]`) and `n₂ = 1` (`τ = ![2]`, `μ = ![(4 : ℂ)⁻¹]`). -/
noncomputable def hsInvolWitness4 : Matrix (Fin 4) (Fin 4) ℂ :=
  hsSquareCanonical (n₁ := 2) (n₂ := 1) rfl ![-1, 1] ![2] ![(4 : ℂ)⁻¹]

/-- Definitional expansion of `hsInvolWitness4`. -/
theorem hsInvolWitness4_def : hsInvolWitness4 =
    hsSquareCanonical (n₁ := 2) (n₂ := 1) rfl ![-1, 1] ![2] ![(4 : ℂ)⁻¹] := by rfl

/-- Non-vacuity witness for involutory Horn–Sergeichuk specialization (Eq. (2.5)):
`hsInvolWitness4` is involutory, non-normal, not unitarily diagonalizable, has characteristic
polynomial `(X + 1) ^ 2 * (X - 1) ^ 2`, and is similar (`IsConj`) to `diag(-1, -1, 1, 1)`. -/
theorem hsInvolWitness4_properties :
    IsInvolutory hsInvolWitness4 ∧ ¬ IsStarNormal hsInvolWitness4 ∧
      ¬ (∃ d : Fin 4 → ℂ, IsUnitarilyHCongruent hsInvolWitness4 (diagonal d)) ∧
      hsInvolWitness4.charpoly = (X + 1) ^ 2 * (X - 1) ^ 2 ∧
      IsConj hsInvolWitness4
        (diagonal fun i : Fin 4 ↦ if (i : ℕ) < 2 then (-1 : ℂ) else 1) := by
  have hP : IsHSSquareParams (![2] : Fin 1 → ℝ) (![(4 : ℂ)⁻¹] : Fin 1 → ℂ) :=
    isHSSquareParams_iff.mpr ⟨fun j ↦ by fin_cases j; norm_num, fun j ↦ by fin_cases j; norm_num⟩
  have hinv : IsInvolutory hsInvolWitness4 := by
    rw [isInvolutory_iff, hsInvolWitness4_def, hsSquareCanonical_sq]
    ext a b; by_cases hab : a = b
    · subst hab; rcases hx : (hsSquareEquiv 2 1 rfl).symm a with i | ⟨r, j⟩
      · fin_cases i <;> simp [hx]
      · fin_cases j; simp [hx]; norm_num
    · simp [hab]
  obtain ⟨_, hchar, hconj⟩ := hinv.hsSquareCanonical_charpoly_and_isConj_diag
    (n₁ := 2) (n₂ := 1) rfl hP (IsUnitarilyHCongruent.refl _)
  have hn11 : (Finset.univ.filter fun i : Fin 2 ↦ (![-1, 1] : Fin 2 → ℂ) i = -1).card = 1 := by
    have hf : Finset.univ.filter (fun i : Fin 2 ↦ (![-1, 1] : Fin 2 → ℂ) i = -1) = {0} := by
      ext i; fin_cases i <;> simp; norm_num
    rw [hf, Finset.card_singleton]
  have hn12 : (Finset.univ.filter fun i : Fin 2 ↦ (![-1, 1] : Fin 2 → ℂ) i = 1).card = 1 := by
    have hf : Finset.univ.filter (fun i : Fin 2 ↦ (![-1, 1] : Fin 2 → ℂ) i = 1) = {1} := by
      ext i; fin_cases i <;> simp; norm_num
    rw [hf, Finset.card_singleton]
  rw [hn11] at hchar hconj; rw [hn12] at hchar
  have hnonnorm : ¬ IsStarNormal hsInvolWitness4 :=
    hsSquareCanonical_not_isStarNormal_of_zero_block (n₁ := 2) (n₂ := 1) rfl (by omega)
      ![-1, 1] ![2] ![(4 : ℂ)⁻¹] (by simp)
  refine ⟨hinv, hnonnorm,
    fun ⟨d, hd⟩ ↦ hnonnorm (isStarNormal_of_unitarilyHCongruent_diagonal hd), hchar, hconj⟩

end Witnesses

end Papers.arxiv_1905_11106
