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

public import Papers.arxiv_1905_11106.HornSergeichukSquareBlocks

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Papers.arxiv_1905_11106.Coninvolutory
import Papers.arxiv_1905_11106.SkewConinvolutory
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Normal

/-!
# Horn–Sergeichuk Canonical Form under Unitary Congruence: Blocks and Classification

Canonical direct-sum carrier (Eq. (4.3)), existence/equivalence proof, and parameter-swap
symmetry for Theorem 9 (complex square matrices `A` with normal
`A.map star * A`), from Heike Faßbender and Martin Halwaß, *"A note on the singular value
decomposition of (skew-)involutory and (skew-)coninvolutory matrices"* (`arXiv:1905.11106v2`),
formalized under standard Lean axioms. Uniqueness up to block permutation and
`(τ, μ) ↔ (τ * ‖μ‖, μ⁻¹)` together with coninvolutory and skew-coninvolutory specializations are
in `HornSergeichukConj`.

## Main declarations

- **Canonical direct-sum carrier (Eq. (4.3))**:
  `hsConjBlock`, `hsConjCanonical`, and `IsHSConjParams`, with entrywise `@[simp]` lemmas,
  `_def` / `_iff` expansions, and diagonal identities for `H.map star * H`, `H * H.map star`,
  `H * Hᴴ`, and `Hᵀ * H.map star`.
- **Characterization (Theorem 9)**:
  `isStarNormal_conj_mul_of_unitarilyCongruent_hsConjCanonical`,
  `exists_unitarilyCongruent_hsConjCanonical_of_isStarNormal_mul`, and
  `isStarNormal_conj_mul_iff_unitarilyCongruent_hsConjCanonical`.
- **Parameter swap symmetry (Theorem 9, lines 824–825)**:
  `hsConjSwapUnitary`, `hsConjSwapUnitary_mul_hsTwoBlock`,
  `hsTwoBlock_isUnitarilyCongruent_inv_norm`, and `hsConjCanonical_isUnitarilyCongruent_swap`.

## Source correspondence

- `svd_invol_matrices_rev1.tex` (`arXiv:1905.11106v2`), Section 4
  lines 818–826 (Theorem 9 and Eq. (4.3)).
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

private lemma map_conj_map_conj {m n : Type*} (A : Matrix m n ℂ) :
    (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = A := by ext i j; simp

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

private lemma unitary_map_conj_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ).map (starRingEnd ℂ) * (U : Matrix n n ℂ)ᵀ = 1 := by
  simpa [transpose_mul, ← transpose_map_conj] using congrArg Matrix.transpose (unitary_mul_conj U)

private lemma isStarNormal_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ) :
    IsStarNormal (diagonal d) :=
  ⟨by rw [Commute, SemiconjBy, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext i; exact mul_comm _ _⟩

private lemma isStarNormal_of_isUnitarilyHCongruent {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hAB : IsUnitarilyHCongruent A B) (hB : IsStarNormal B) :
    IsStarNormal A := by
  rcases isUnitarilyHCongruent_iff.mp hAB with ⟨U, rfl⟩
  have hn : Bᴴ * B = B * Bᴴ := by simpa [star_eq_conjTranspose] using hB.star_comm_self.eq
  refine ⟨by
    simp only [Commute, SemiconjBy, star_eq_conjTranspose, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ (U : Matrix n n ℂ), unitary_conj_mul U, Matrix.one_mul,
      ← Matrix.mul_assoc Bᴴ, hn, Matrix.mul_assoc]
    conv_rhs =>
      rw [← Matrix.mul_assoc _ (U : Matrix n n ℂ), unitary_conj_mul U, Matrix.one_mul]⟩

private lemma isStarNormal_map_conj_iff {n : Type*} [Fintype n] (M : Matrix n n ℂ) :
    IsStarNormal (M.map (starRingEnd ℂ)) ↔ IsStarNormal M := by
  have h1 (N : Matrix n n ℂ) (h : IsStarNormal (N.map (starRingEnd ℂ))) : IsStarNormal N := ⟨by
    have he := congrArg (Matrix.map · (starRingEnd ℂ)) h.1.eq
    simp only [star_eq_conjTranspose, map_conj_mul, map_conj_map_conj, map_conj_conjTranspose,
      map_conj_transpose] at he; simpa [Commute, SemiconjBy, star_eq_conjTranspose] using he⟩
  exact ⟨h1 M, fun h ↦ h1 (M.map (starRingEnd ℂ)) (by rwa [map_conj_map_conj])⟩

private lemma isUnitarilyHCongruent_conj_mul_of_isUnitarilyCongruent
    {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hAB : IsUnitarilyCongruent A B) :
    IsUnitarilyHCongruent (A.map (starRingEnd ℂ) * A) (B.map (starRingEnd ℂ) * B) := by
  rcases isUnitarilyCongruent_iff.mp hAB with ⟨U, rfl⟩
  refine isUnitarilyHCongruent_iff.mpr ⟨UnitaryGroup.map_star U, ?_⟩
  change _ = (U : Matrix n n ℂ).map (starRingEnd ℂ) * (B.map (starRingEnd ℂ) * B) *
    ((U : Matrix n n ℂ).map (starRingEnd ℂ))ᴴ
  rw [map_conj_conjTranspose, map_conj_mul, map_conj_mul, map_conj_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U : Matrix n n ℂ)ᴴ, unitary_conj_mul U, Matrix.one_mul]

private lemma isUnitarilyCongruent_of_map_conj_mul_conjTranspose {n : Type*} [Fintype n]
    [DecidableEq n] {A B : Matrix n n ℂ} (V : unitaryGroup n ℂ)
    (h : A = (V : Matrix n n ℂ).map (starRingEnd ℂ) * B * (V : Matrix n n ℂ)ᴴ) :
    IsUnitarilyCongruent A B :=
  ⟨UnitaryGroup.map_star V, by rwa [show ((UnitaryGroup.map_star V : unitaryGroup n ℂ) :
    Matrix n n ℂ)ᵀ = (V : Matrix n n ℂ)ᴴ from transpose_map_conj _]⟩

private lemma isUnitarilyCongruent_smul {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) {A B : Matrix n n ℂ} (hAB : IsUnitarilyCongruent A B) :
    IsUnitarilyCongruent (c • A) (c • B) := by
  rcases isUnitarilyCongruent_iff.mp hAB with ⟨U, rfl⟩; exact ⟨U, by simp⟩

private lemma reindex_mul {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  rw [reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv]

private lemma reindex_diagonal {α : Type*} [DecidableEq α] {n : ℕ} (e : α ≃ Fin n) (f : α → ℂ) :
    Matrix.reindex e e (diagonal f) = diagonal (f ∘ e.symm) := by
  ext a b; by_cases hab : a = b <;> simp [hab, e.symm.injective.ne]

private lemma isUnitarilyCongruent_of_submatrix_eq {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (e : α ≃ Fin n) {M : Matrix (Fin n) (Fin n) ℂ} {N : Matrix α α ℂ}
    (h : ∃ U : unitaryGroup α ℂ,
      M.submatrix e e = (U : Matrix α α ℂ) * N * (U : Matrix α α ℂ)ᵀ) :
    IsUnitarilyCongruent M (Matrix.reindex e e N) := by
  rcases h with ⟨U, hU⟩
  refine ⟨⟨Matrix.reindex e e (U : Matrix α α ℂ), by
    rw [reindex_apply, submatrix_equiv_mem_unitary]; exact U.property⟩, ?_⟩
  rw [show M = Matrix.reindex e e (M.submatrix e e) from by ext i j; simp, hU,
    reindex_mul, reindex_mul]; rfl

private lemma isUnitarilyCongruent_reindex {α : Type*} {n : ℕ} (e₁ e₂ : α ≃ Fin n)
    (M : Matrix α α ℂ) :
    IsUnitarilyCongruent (Matrix.reindex e₁ e₁ M) (Matrix.reindex e₂ e₂ M) := by
  let π : Equiv.Perm (Fin n) := e₁.symm.trans e₂
  refine ⟨⟨π.permMatrix ℂ, permMatrix_mem_unitary π⟩, ?_⟩; ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (π i) (fun k _ hk ↦ by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Option.mem_def, hk.symm]) (by simp),
    Matrix.mul_apply, Finset.sum_eq_single (π j) (fun k _ hk ↦ by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Option.mem_def, hk.symm]) (by simp)]
  simp [π, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Option.mem_def]

private lemma isUnitarilyCongruent_reindex_fromBlocks {k₁ k₂ n : ℕ} (e : Fin k₁ ⊕ Fin k₂ ≃ Fin n)
    {M₁ N₁ : Matrix (Fin k₁) (Fin k₁) ℂ} {M₂ N₂ : Matrix (Fin k₂) (Fin k₂) ℂ}
    (h₁ : IsUnitarilyCongruent M₁ N₁) (h₂ : IsUnitarilyCongruent M₂ N₂) :
    IsUnitarilyCongruent (Matrix.reindex e e (fromBlocks M₁ 0 0 M₂))
      (Matrix.reindex e e (fromBlocks N₁ 0 0 N₂)) := by
  rcases isUnitarilyCongruent_iff.mp h₁ with ⟨U₁, rfl⟩
  rcases isUnitarilyCongruent_iff.mp h₂ with ⟨U₂, rfl⟩
  exact isUnitarilyCongruent_of_submatrix_eq e
    ⟨⟨fromBlocks (U₁ : Matrix (Fin k₁) (Fin k₁) ℂ) 0 0 (U₂ : Matrix (Fin k₂) (Fin k₂) ℂ), by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, fromBlocks_conjTranspose,
        fromBlocks_multiply]; simp [unitary_mul_conj U₁, unitary_mul_conj U₂, fromBlocks_one]⟩,
    by ext x y; simp [fromBlocks_transpose, fromBlocks_multiply]⟩

private lemma apply_eq_zero_of_diagonal_intertwine {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {d₁ : m → ℂ} {d₂ : n → ℂ} {M : Matrix m n ℂ}
    (h : diagonal d₁ * M = M * diagonal d₂) {i : m} {j : n} (hne : d₁ i ≠ d₂ j) :
    M i j = 0 := by
  have he := congr_fun₂ h i j; rw [diagonal_mul, mul_diagonal] at he
  exact (mul_eq_zero.mp (by rw [sub_mul, he, mul_comm (M i j), sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

private noncomputable def predSplitEquiv {m : ℕ} (p : Fin m → Prop) [DecidablePred p] :
    Fin (Fintype.card {i : Fin m // p i}) ⊕ Fin (Fintype.card {i : Fin m // ¬p i}) ≃ Fin m :=
  (Equiv.sumCongr (Fintype.equivFin _).symm (Fintype.equivFin _).symm).trans (Equiv.sumCompl p)

end Helpers

/-! ### 1. Canonical Direct-Sum Carrier (Eq. (4.3)) -/

section CanonicalCarrier

/-- Unreindexed Horn–Sergeichuk direct-sum block matrix for unitary congruence (Eq. (4.3)):
`(diagonal fun i ↦ (lam i : ℂ)) ⊕ blockDiagonal hsTwoBlock` on `Fin n₁ ⊕ (Fin 2 × Fin n₂)`. -/
def hsConjBlock {n₁ n₂ : ℕ} (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) :
    Matrix (Fin n₁ ⊕ (Fin 2 × Fin n₂)) (Fin n₁ ⊕ (Fin 2 × Fin n₂)) ℂ :=
  fromBlocks (diagonal fun i ↦ (lam i : ℂ)) 0 0
    (blockDiagonal fun j : Fin n₂ ↦ hsTwoBlock (τ j) (μ j))

/-- Definitional expansion of `hsConjBlock`. -/
theorem hsConjBlock_def {n₁ n₂ : ℕ} (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) :
    hsConjBlock lam τ μ = fromBlocks (diagonal fun i ↦ (lam i : ℂ)) 0 0
      (blockDiagonal fun j : Fin n₂ ↦ hsTwoBlock (τ j) (μ j)) := by rfl

/-- `hsConjBlock lam τ μ` coincides with `hsSquareBlock` evaluated at `(lam · : ℂ)`. -/
theorem hsConjBlock_eq_hsSquareBlock {n₁ n₂ : ℕ} (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ)
    (μ : Fin n₂ → ℂ) : hsConjBlock lam τ μ = hsSquareBlock (fun i ↦ (lam i : ℂ)) τ μ := by
  rw [hsConjBlock_def, hsSquareBlock_def]

@[simp, grind =] theorem hsConjBlock_inl_inl {n₁ n₂ : ℕ} (lam : Fin n₁ → ℝ)
    (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) (i i' : Fin n₁) :
    hsConjBlock lam τ μ (Sum.inl i) (Sum.inl i') = diagonal (fun k ↦ (lam k : ℂ)) i i' := by rfl

@[simp, grind =] theorem hsConjBlock_inl_inr {n₁ n₂ : ℕ} (lam : Fin n₁ → ℝ)
    (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) (i : Fin n₁) (p : Fin 2 × Fin n₂) :
    hsConjBlock lam τ μ (Sum.inl i) (Sum.inr p) = 0 := by rfl

@[simp, grind =] theorem hsConjBlock_inr_inl {n₁ n₂ : ℕ} (lam : Fin n₁ → ℝ)
    (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) (p : Fin 2 × Fin n₂) (i : Fin n₁) :
    hsConjBlock lam τ μ (Sum.inr p) (Sum.inl i) = 0 := by rfl

@[simp, grind =] theorem hsConjBlock_inr_inr {n₁ n₂ : ℕ} (lam : Fin n₁ → ℝ)
    (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) (p q : Fin 2 × Fin n₂) :
    hsConjBlock lam τ μ (Sum.inr p) (Sum.inr q) =
      blockDiagonal (fun j : Fin n₂ ↦ hsTwoBlock (τ j) (μ j)) p q := by rfl

/-- Canonical Horn–Sergeichuk direct-sum matrix (Eq. (4.3)) for unitary congruence on
`Fin n` when `n₁ + 2 * n₂ = n`. -/
def hsConjCanonical {n₁ n₂ n : ℕ} (hn : n₁ + 2 * n₂ = n) (lam : Fin n₁ → ℝ)
    (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.reindex (hsSquareEquiv n₁ n₂ hn) (hsSquareEquiv n₁ n₂ hn) (hsConjBlock lam τ μ)

/-- Definitional expansion of `hsConjCanonical`. -/
theorem hsConjCanonical_def {n₁ n₂ n : ℕ} (hn : n₁ + 2 * n₂ = n) (lam : Fin n₁ → ℝ)
    (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) :
    hsConjCanonical hn lam τ μ =
      Matrix.reindex (hsSquareEquiv n₁ n₂ hn) (hsSquareEquiv n₁ n₂ hn)
        (hsConjBlock lam τ μ) := by rfl

/-- `hsConjCanonical hn lam τ μ` coincides with `hsSquareCanonical` at `(lam · : ℂ)`. -/
theorem hsConjCanonical_eq_hsSquareCanonical {n₁ n₂ n : ℕ} (hn : n₁ + 2 * n₂ = n)
    (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) :
    hsConjCanonical hn lam τ μ = hsSquareCanonical hn (fun i ↦ (lam i : ℂ)) τ μ := by
  rw [hsConjCanonical_def, hsSquareCanonical_def, hsConjBlock_eq_hsSquareBlock]

@[simp, grind =] theorem hsConjCanonical_apply {n₁ n₂ n : ℕ} (hn : n₁ + 2 * n₂ = n)
    (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) (a b : Fin n) :
    hsConjCanonical hn lam τ μ a b = hsConjBlock lam τ μ
      ((hsSquareEquiv n₁ n₂ hn).symm a) ((hsSquareEquiv n₁ n₂ hn).symm b) := by rfl

/-- Admissibility conditions `0 ≤ lam i`, `0 < τ j`, and `μ j ≠ 1` on the canonical parameters
of Eq. (4.3). -/
def IsHSConjParams {n₁ n₂ : ℕ} (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 < τ j) ∧ (∀ j, μ j ≠ 1)

/-- Definitional expansion of `IsHSConjParams`. -/
theorem isHSConjParams_def {n₁ n₂ : ℕ} (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) :
    IsHSConjParams lam τ μ = ((∀ i, 0 ≤ lam i) ∧ (∀ j, 0 < τ j) ∧ (∀ j, μ j ≠ 1)) := by rfl

/-- Characterization of `IsHSConjParams`. -/
@[simp, grind =] theorem isHSConjParams_iff {n₁ n₂ : ℕ} {lam : Fin n₁ → ℝ}
    {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ} :
    IsHSConjParams lam τ μ ↔ (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 < τ j) ∧ (∀ j, μ j ≠ 1) := by rfl

private lemma fromBlocks_diag_block_mul {n₁ n₂ : ℕ} (d₁ d₂ d : Fin n₁ → ℂ)
    (B₁ B₂ : Fin n₂ → Matrix (Fin 2) (Fin 2) ℂ) (g₀ g₁ : Fin n₂ → ℂ) (hd : ∀ i, d₁ i * d₂ i = d i)
    (hB : ∀ j, B₁ j * B₂ j = diagonal fun r : Fin 2 ↦ if r = 0 then g₀ j else g₁ j) :
    fromBlocks (diagonal d₁) 0 0 (blockDiagonal B₁) *
        fromBlocks (diagonal d₂) 0 0 (blockDiagonal B₂) =
      diagonal (Sum.elim d fun p : Fin 2 × Fin n₂ ↦ if p.1 = 0 then g₀ p.2 else g₁ p.2) := by
  rw [fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, diagonal_mul_diagonal,
    show (fun i ↦ d₁ i * d₂ i) = d from funext hd, ← blockDiagonal_mul,
    show (fun j ↦ B₁ j * B₂ j) = fun j ↦ diagonal fun r : Fin 2 ↦
      if r = 0 then g₀ j else g₁ j from funext hB, blockDiagonal_diagonal, fromBlocks_diagonal]

private lemma hsConjBlock_map_conj {n₁ n₂ : ℕ} (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ)
    (μ : Fin n₂ → ℂ) :
    (hsConjBlock lam τ μ).map (starRingEnd ℂ) = hsConjBlock lam τ (fun j ↦ star (μ j)) := by
  ext x y; rcases x with i | ⟨rx, jx⟩ <;> rcases y with i' | ⟨ry, jy⟩
  · by_cases hi : i = i' <;> simp [hsConjBlock, hi]
  · simp [hsConjBlock]
  · simp [hsConjBlock]
  · by_cases hj : jx = jy
    · subst hj; fin_cases rx <;> fin_cases ry <;> simp [hsConjBlock, blockDiagonal_apply]
    · simp [hsConjBlock, blockDiagonal_apply, hj]

/-- Product `(hsConjBlock lam τ μ).map star * hsConjBlock lam τ μ` is diagonal. -/
theorem hsConjBlock_map_conj_mul {n₁ n₂ : ℕ} (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ)
    (μ : Fin n₂ → ℂ) :
    (hsConjBlock lam τ μ).map (starRingEnd ℂ) * hsConjBlock lam τ μ =
      diagonal (Sum.elim (fun i : Fin n₁ ↦ ((lam i ^ 2 : ℝ) : ℂ))
        (fun p : Fin 2 × Fin n₂ ↦
          if p.1 = 0 then (τ p.2 : ℂ) ^ 2 * μ p.2 else (τ p.2 : ℂ) ^ 2 * star (μ p.2))) := by
  rw [hsConjBlock_map_conj, hsConjBlock_def, hsConjBlock_def]
  exact fromBlocks_diag_block_mul _ _ (fun i ↦ ((lam i ^ 2 : ℝ) : ℂ)) _ _
    (fun j ↦ (τ j : ℂ) ^ 2 * μ j) (fun j ↦ (τ j : ℂ) ^ 2 * star (μ j))
    (fun i ↦ by rw [← Complex.ofReal_mul, sq]) (fun j ↦ by
      rw [show hsTwoBlock (τ j) (star (μ j)) = (hsTwoBlock (τ j) (μ j)).map (starRingEnd ℂ)
        from by ext a b; fin_cases a <;> fin_cases b <;> simp, hsTwoBlock_map_conj_mul]
      ext a b; fin_cases a <;> fin_cases b <;> simp)

/-- Product `(hsConjCanonical hn lam τ μ).map star * hsConjCanonical hn lam τ μ` is diagonal. -/
theorem hsConjCanonical_map_conj_mul {n₁ n₂ n : ℕ} (hn : n₁ + 2 * n₂ = n) (lam : Fin n₁ → ℝ)
    (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) :
    (hsConjCanonical hn lam τ μ).map (starRingEnd ℂ) * hsConjCanonical hn lam τ μ =
      diagonal (Sum.elim (fun i : Fin n₁ ↦ ((lam i ^ 2 : ℝ) : ℂ))
        (fun p : Fin 2 × Fin n₂ ↦
          if p.1 = 0 then (τ p.2 : ℂ) ^ 2 * μ p.2 else (τ p.2 : ℂ) ^ 2 * star (μ p.2)) ∘
        (hsSquareEquiv n₁ n₂ hn).symm) := by
  rw [hsConjCanonical_def, show (Matrix.reindex (hsSquareEquiv n₁ n₂ hn) (hsSquareEquiv n₁ n₂ hn)
    (hsConjBlock lam τ μ)).map (starRingEnd ℂ) = Matrix.reindex (hsSquareEquiv n₁ n₂ hn)
      (hsSquareEquiv n₁ n₂ hn) ((hsConjBlock lam τ μ).map (starRingEnd ℂ)) from rfl,
    ← reindex_mul, hsConjBlock_map_conj_mul, reindex_diagonal]

/-- Product `hsConjBlock lam τ μ * (hsConjBlock lam τ μ).map star` is diagonal. -/
theorem hsConjBlock_mul_map_conj {n₁ n₂ : ℕ} (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ)
    (μ : Fin n₂ → ℂ) :
    hsConjBlock lam τ μ * (hsConjBlock lam τ μ).map (starRingEnd ℂ) =
      diagonal (Sum.elim (fun i : Fin n₁ ↦ ((lam i ^ 2 : ℝ) : ℂ))
        (fun p : Fin 2 × Fin n₂ ↦
          if p.1 = 0 then (τ p.2 : ℂ) ^ 2 * star (μ p.2) else (τ p.2 : ℂ) ^ 2 * μ p.2)) := by
  rw [show hsConjBlock lam τ μ * (hsConjBlock lam τ μ).map (starRingEnd ℂ) =
      ((hsConjBlock lam τ μ).map (starRingEnd ℂ) * hsConjBlock lam τ μ).map (starRingEnd ℂ)
    from by rw [map_conj_mul, map_conj_map_conj], hsConjBlock_map_conj_mul]
  ext x y; by_cases hxy : x = y
  · subst hxy; rcases x with i | ⟨r, j⟩ <;> [simp; fin_cases r <;> simp]
  · simp [hxy]

/-- Product `hsConjCanonical hn lam τ μ * (hsConjCanonical hn lam τ μ).map star` is diagonal. -/
theorem hsConjCanonical_mul_map_conj {n₁ n₂ n : ℕ} (hn : n₁ + 2 * n₂ = n) (lam : Fin n₁ → ℝ)
    (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) :
    hsConjCanonical hn lam τ μ * (hsConjCanonical hn lam τ μ).map (starRingEnd ℂ) =
      diagonal (Sum.elim (fun i : Fin n₁ ↦ ((lam i ^ 2 : ℝ) : ℂ))
        (fun p : Fin 2 × Fin n₂ ↦
          if p.1 = 0 then (τ p.2 : ℂ) ^ 2 * star (μ p.2) else (τ p.2 : ℂ) ^ 2 * μ p.2) ∘
        (hsSquareEquiv n₁ n₂ hn).symm) := by
  rw [hsConjCanonical_def, show (Matrix.reindex (hsSquareEquiv n₁ n₂ hn) (hsSquareEquiv n₁ n₂ hn)
    (hsConjBlock lam τ μ)).map (starRingEnd ℂ) = Matrix.reindex (hsSquareEquiv n₁ n₂ hn)
      (hsSquareEquiv n₁ n₂ hn) ((hsConjBlock lam τ μ).map (starRingEnd ℂ)) from rfl,
    ← reindex_mul, hsConjBlock_mul_map_conj, reindex_diagonal]

/-- Right Gram product `hsConjBlock lam τ μ * (hsConjBlock lam τ μ)ᴴ` is diagonal. -/
theorem hsConjBlock_mul_conjTranspose {n₁ n₂ : ℕ} (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ)
    (μ : Fin n₂ → ℂ) :
    hsConjBlock lam τ μ * (hsConjBlock lam τ μ)ᴴ =
      diagonal (Sum.elim (fun i : Fin n₁ ↦ ((lam i ^ 2 : ℝ) : ℂ))
        (fun p : Fin 2 × Fin n₂ ↦
          if p.1 = 0 then ((τ p.2 ^ 2 : ℝ) : ℂ) else ((τ p.2 ^ 2 * ‖μ p.2‖ ^ 2 : ℝ) : ℂ))) := by
  rw [hsConjBlock_def, fromBlocks_conjTranspose, diagonal_conjTranspose,
    blockDiagonal_conjTranspose]; simp only [conjTranspose_zero]
  exact fromBlocks_diag_block_mul _ _ (fun i ↦ ((lam i ^ 2 : ℝ) : ℂ)) _ _
    (fun j ↦ ((τ j ^ 2 : ℝ) : ℂ)) (fun j ↦ ((τ j ^ 2 * ‖μ j‖ ^ 2 : ℝ) : ℂ))
    (fun i ↦ by simp [← Complex.ofReal_mul, sq])
    (fun j ↦ by rw [hsTwoBlock_mul_conjTranspose]; ext a b; fin_cases a <;> fin_cases b <;> simp)

/-- Right Gram product `hsConjCanonical * (hsConjCanonical)ᴴ` is diagonal. -/
theorem hsConjCanonical_mul_conjTranspose {n₁ n₂ n : ℕ} (hn : n₁ + 2 * n₂ = n)
    (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) :
    hsConjCanonical hn lam τ μ * (hsConjCanonical hn lam τ μ)ᴴ =
      diagonal (Sum.elim (fun i : Fin n₁ ↦ ((lam i ^ 2 : ℝ) : ℂ))
        (fun p : Fin 2 × Fin n₂ ↦
          if p.1 = 0 then ((τ p.2 ^ 2 : ℝ) : ℂ) else ((τ p.2 ^ 2 * ‖μ p.2‖ ^ 2 : ℝ) : ℂ)) ∘
        (hsSquareEquiv n₁ n₂ hn).symm) := by
  rw [hsConjCanonical_def, reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv,
    ← reindex_apply, hsConjBlock_mul_conjTranspose, reindex_diagonal]

/-- Left transposed Gram product `(hsConjBlock lam τ μ)ᵀ * (hsConjBlock lam τ μ).map star` is
diagonal. -/
theorem hsConjBlock_transpose_mul_map_conj {n₁ n₂ : ℕ} (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ)
    (μ : Fin n₂ → ℂ) :
    (hsConjBlock lam τ μ)ᵀ * (hsConjBlock lam τ μ).map (starRingEnd ℂ) =
      diagonal (Sum.elim (fun i : Fin n₁ ↦ ((lam i ^ 2 : ℝ) : ℂ))
        (fun p : Fin 2 × Fin n₂ ↦
          if p.1 = 0 then ((τ p.2 ^ 2 * ‖μ p.2‖ ^ 2 : ℝ) : ℂ) else ((τ p.2 ^ 2 : ℝ) : ℂ))) := by
  rw [hsConjBlock_map_conj, hsConjBlock_def, hsConjBlock_def, fromBlocks_transpose,
    diagonal_transpose, blockDiagonal_transpose]; simp only [transpose_zero]
  exact fromBlocks_diag_block_mul _ _ (fun i ↦ ((lam i ^ 2 : ℝ) : ℂ)) _ _
    (fun j ↦ ((τ j ^ 2 * ‖μ j‖ ^ 2 : ℝ) : ℂ)) (fun j ↦ ((τ j ^ 2 : ℝ) : ℂ))
    (fun i ↦ by rw [← Complex.ofReal_mul, sq]) (fun j ↦ by
      rw [show hsTwoBlock (τ j) (star (μ j)) = (hsTwoBlock (τ j) (μ j)).map (starRingEnd ℂ)
        from by ext a b; fin_cases a <;> fin_cases b <;> simp, ← conjTranspose_map_conj,
        ← map_conj_mul, hsTwoBlock_conjTranspose_mul]
      ext a b; fin_cases a <;> fin_cases b <;> simp)

/-- Product `(hsConjCanonical)ᵀ * (hsConjCanonical).map star` is diagonal. -/
theorem hsConjCanonical_transpose_mul_map_conj {n₁ n₂ n : ℕ} (hn : n₁ + 2 * n₂ = n)
    (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) :
    (hsConjCanonical hn lam τ μ)ᵀ * (hsConjCanonical hn lam τ μ).map (starRingEnd ℂ) =
      diagonal (Sum.elim (fun i : Fin n₁ ↦ ((lam i ^ 2 : ℝ) : ℂ))
        (fun p : Fin 2 × Fin n₂ ↦
          if p.1 = 0 then ((τ p.2 ^ 2 * ‖μ p.2‖ ^ 2 : ℝ) : ℂ) else ((τ p.2 ^ 2 : ℝ) : ℂ)) ∘
        (hsSquareEquiv n₁ n₂ hn).symm) := by
  rw [hsConjCanonical_def, reindex_apply, transpose_submatrix]
  change (hsConjBlock lam τ μ)ᵀ.submatrix _ _ *
      ((hsConjBlock lam τ μ).map (starRingEnd ℂ)).submatrix _ _ = _
  rw [submatrix_mul_equiv, ← reindex_apply, hsConjBlock_transpose_mul_map_conj, reindex_diagonal]

/-- **Converse of Theorem 9**: any matrix unitarily congruent to
`hsConjCanonical hn lam τ μ` has normal `A.map (starRingEnd ℂ) * A`. -/
theorem isStarNormal_conj_mul_of_unitarilyCongruent_hsConjCanonical {n₁ n₂ n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hn : n₁ + 2 * n₂ = n) {lam : Fin n₁ → ℝ}
    {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ}
    (hUC : IsUnitarilyCongruent A (hsConjCanonical hn lam τ μ)) :
    IsStarNormal (A.map (starRingEnd ℂ) * A) := by
  refine isStarNormal_of_isUnitarilyHCongruent
    (isUnitarilyHCongruent_conj_mul_of_isUnitarilyCongruent hUC) ?_
  rw [hsConjCanonical_map_conj_mul]; exact isStarNormal_diagonal _

end CanonicalCarrier

/-! ### 2. Forward Direction and Equivalence (Theorem 9) -/

section NormalConjMulClassification

private def unitaryOfOrthonormal {n : ℕ} (v : Fin n → EuclideanSpace ℂ (Fin n))
    (hv : Orthonormal ℂ v) : unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.of fun i j ↦ (v j).ofLp i, by
    rw [mem_unitaryGroup_iff']; ext j k
    rw [star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply,
      ← orthonormal_iff_ite.mp hv j k]
    simp [conjTranspose_apply, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, mul_comm]⟩

private lemma orthonormal_cols_of_unitary {n m : ℕ} (U : unitaryGroup (Fin n) ℂ)
    (f : Fin m → Fin n) (hf : Function.Injective f) :
    Orthonormal ℂ (fun j ↦ WithLp.toLp 2 ((U : Matrix (Fin n) (Fin n) ℂ).col (f j))) := by
  rw [orthonormal_iff_ite]; intro i j
  simp only [← hf.eq_iff, ← Matrix.one_apply (α := ℂ), ← unitary_conj_mul U, Matrix.mul_apply,
    PiLp.inner_apply, conjTranspose_apply, col_apply, RCLike.inner_apply,
    RCLike.star_def, mul_comm]

private lemma orthonormal_star_cols_of_unitary {n m : ℕ} (V : unitaryGroup (Fin n) ℂ)
    (f : Fin m → Fin n) (hf : Function.Injective f) :
    Orthonormal ℂ (fun j ↦ WithLp.toLp 2 (star ((V : Matrix (Fin n) (Fin n) ℂ).col (f j)))) := by
  rw [orthonormal_iff_ite]; intro i j
  have h := orthonormal_iff_ite.mp (orthonormal_cols_of_unitary V f hf) j i
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, Pi.star_apply,
    starRingEnd_self_apply] at h ⊢; simpa [eq_comm, mul_comm] using h

private lemma filter_antitone_mem_iff {n : ℕ} {S : Finset (Fin n)}
    (hdown : ∀ i j : Fin n, i ≤ j → j ∈ S → i ∈ S) (i : Fin n) :
    i ∈ S ↔ (i : ℕ) < S.card := by
  refine ⟨fun hi ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hge; have hc := Finset.card_le_card (fun j hj ↦ hdown j i (Finset.mem_Iic.mp hj) hi)
    have hic := Fin.card_Iic i; omega
  · by_contra hni; have hc := Finset.card_le_card (s := S) (t := Finset.Iio i) fun j hj ↦
      Finset.mem_Iio.mpr <| by by_contra hge; exact hni (hdown i j (not_lt.mp hge) hj)
    rw [Fin.card_Iio] at hc; omega

private lemma map_conj_mul_and_intertwine {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    {d : Fin m → ℂ} (hMd : M * M.map (starRingEnd ℂ) = diagonal d) :
    M.map (starRingEnd ℂ) * M = diagonal (star ∘ d) ∧
      diagonal d * M = M * diagonal (star ∘ d) := by
  have h1 := congrArg (Matrix.map · (starRingEnd ℂ)) hMd
  rw [map_conj_mul, map_conj_map_conj] at h1
  have h2 : M.map (starRingEnd ℂ) * M = diagonal (star ∘ d) := by
    rw [h1]; ext i j; by_cases hij : i = j <;> simp [hij]
  exact ⟨h2, by rw [← hMd, ← h2, Matrix.mul_assoc]⟩

private lemma toBlocks_submatrix_diagonal {m k₁ k₂ : ℕ} (e : Fin k₁ ⊕ Fin k₂ ≃ Fin m)
    (d : Fin m → ℂ) :
    ((diagonal d).submatrix e e).toBlocks₁₁ = diagonal (fun a ↦ d (e (Sum.inl a))) ∧
    ((diagonal d).submatrix e e).toBlocks₂₂ = diagonal (fun b ↦ d (e (Sum.inr b))) :=
  ⟨ext fun a₁ a₂ ↦ by by_cases ha : a₁ = a₂ <;> simp [toBlocks₁₁, ha, e.injective.ne],
   ext fun b₁ b₂ ↦ by by_cases hb : b₁ = b₂ <;> simp [toBlocks₂₂, hb, e.injective.ne]⟩

private def hsConjTwoBlockMidEquiv (r : ℕ) : Fin r ⊕ Fin r ≃ Fin 0 ⊕ (Fin 2 × Fin r) where
  toFun := Sum.elim (fun j ↦ Sum.inr (0, j)) (fun j ↦ Sum.inr (1, j))
  invFun := Sum.elim Fin.elim0 (fun ⟨p, j⟩ ↦ if p = 0 then Sum.inl j else Sum.inr j)
  left_inv x := by rcases x with j | j <;> simp
  right_inv y := by rcases y with z | ⟨p, j⟩ <;> [exact z.elim0; fin_cases p <;> rfl]

private def hsConjMergeEquiv (a₁ b₁ a₂ b₂ : ℕ) :
    (Fin a₁ ⊕ (Fin 2 × Fin b₁)) ⊕ (Fin a₂ ⊕ (Fin 2 × Fin b₂)) ≃
      Fin (a₁ + a₂) ⊕ (Fin 2 × Fin (b₁ + b₂)) where
  toFun
    | Sum.inl (Sum.inl i₁) => Sum.inl (finSumFinEquiv (Sum.inl i₁))
    | Sum.inl (Sum.inr (r, j₁)) => Sum.inr (r, finSumFinEquiv (Sum.inl j₁))
    | Sum.inr (Sum.inl i₂) => Sum.inl (finSumFinEquiv (Sum.inr i₂))
    | Sum.inr (Sum.inr (r, j₂)) => Sum.inr (r, finSumFinEquiv (Sum.inr j₂))
  invFun
    | Sum.inl x => match finSumFinEquiv.symm x with
      | Sum.inl i₁ => Sum.inl (Sum.inl i₁) | Sum.inr i₂ => Sum.inr (Sum.inl i₂)
    | Sum.inr (r, y) => match finSumFinEquiv.symm y with
      | Sum.inl j₁ => Sum.inl (Sum.inr (r, j₁)) | Sum.inr j₂ => Sum.inr (Sum.inr (r, j₂))
  left_inv z := by rcases z with (i₁ | ⟨r, j₁⟩) | (i₂ | ⟨r, j₂⟩) <;> simp
  right_inv w := by
    rcases w with x | ⟨r, y⟩
    · cases hx : finSumFinEquiv.symm x <;> simpa [hx] using finSumFinEquiv.apply_symm_apply x
    · cases hy : finSumFinEquiv.symm y <;> simpa [hy] using congrArg (fun t ↦ (Sum.inr (r, t) :
        Fin (a₁ + a₂) ⊕ (Fin 2 × Fin (b₁ + b₂)))) (finSumFinEquiv.apply_symm_apply y)

private lemma hsConjCanonical_directSum {k₁ k₂ n a₁ b₁ a₂ b₂ : ℕ}
    (eSplit : Fin k₁ ⊕ Fin k₂ ≃ Fin n) (hk₁ : a₁ + 2 * b₁ = k₁) (hk₂ : a₂ + 2 * b₂ = k₂)
    {lam₁ : Fin a₁ → ℝ} {τ₁ : Fin b₁ → ℝ} {μ₁ : Fin b₁ → ℂ}
    {lam₂ : Fin a₂ → ℝ} {τ₂ : Fin b₂ → ℝ} {μ₂ : Fin b₂ → ℂ}
    (hP₁ : IsHSConjParams lam₁ τ₁ μ₁) (hP₂ : IsHSConjParams lam₂ τ₂ μ₂) :
    ∃ (n₁ n₂ : ℕ) (hn : n₁ + 2 * n₂ = n) (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ),
      IsHSConjParams lam τ μ ∧ IsUnitarilyCongruent (Matrix.reindex eSplit eSplit
        (fromBlocks (hsConjCanonical hk₁ lam₁ τ₁ μ₁) 0 0 (hsConjCanonical hk₂ lam₂ τ₂ μ₂)))
        (hsConjCanonical hn lam τ μ) := by
  have hk : k₁ + k₂ = n := by simpa [Fintype.card_sum] using Fintype.card_congr eSplit
  have hn : (a₁ + a₂) + 2 * (b₁ + b₂) = n := by omega
  let lam := Sum.elim lam₁ lam₂ ∘ finSumFinEquiv.symm
  let τ := Sum.elim τ₁ τ₂ ∘ finSumFinEquiv.symm; let μ := Sum.elim μ₁ μ₂ ∘ finSumFinEquiv.symm
  let eL := (Equiv.sumCongr (hsSquareEquiv a₁ b₁ hk₁) (hsSquareEquiv a₂ b₂ hk₂)).trans eSplit
  let eM := hsConjMergeEquiv a₁ b₁ a₂ b₂
  have hA : Matrix.reindex eSplit eSplit (fromBlocks (hsConjCanonical hk₁ lam₁ τ₁ μ₁) 0 0
      (hsConjCanonical hk₂ lam₂ τ₂ μ₂)) = Matrix.reindex eL eL
      (fromBlocks (hsConjBlock lam₁ τ₁ μ₁) 0 0 (hsConjBlock lam₂ τ₂ μ₂)) := by
    ext x y; rcases hx : eSplit.symm x with x₁ | x₂ <;> rcases hy : eSplit.symm y with y₁ | y₂ <;>
      simp [eL, hsConjCanonical_def, hx, hy]
  have hB : fromBlocks (hsConjBlock lam₁ τ₁ μ₁) 0 0 (hsConjBlock lam₂ τ₂ μ₂) =
      Matrix.reindex eM.symm eM.symm (hsConjBlock lam τ μ) := by
    ext x y; rcases x with (i₁ | ⟨r₁, j₁⟩) | (i₂ | ⟨r₂, j₂⟩) <;>
      rcases y with (i₁' | ⟨r₁', j₁'⟩) | (i₂' | ⟨r₂', j₂'⟩) <;>
      simp [eM, hsConjMergeEquiv, hsConjBlock_def, lam, τ, μ, diagonal_apply,
        blockDiagonal_apply] <;> (intro h; have hv := congrArg Fin.val h; simp at hv; omega)
  refine ⟨a₁ + a₂, b₁ + b₂, hn, lam, τ, μ,
    ⟨fun i ↦ by dsimp [lam]; cases finSumFinEquiv.symm i <;> [exact hP₁.1 _; exact hP₂.1 _],
     fun j ↦ by dsimp [τ]; cases finSumFinEquiv.symm j <;> [exact hP₁.2.1 _; exact hP₂.2.1 _],
     fun j ↦ by dsimp [μ]; cases finSumFinEquiv.symm j <;> [exact hP₁.2.2 _; exact hP₂.2.2 _]⟩,
    ?_⟩
  rw [hA, hB, show Matrix.reindex eL eL (Matrix.reindex eM.symm eM.symm (hsConjBlock lam τ μ)) =
    Matrix.reindex (eM.symm.trans eL) (eM.symm.trans eL) (hsConjBlock lam τ μ) from by
      ext x y; simp, hsConjCanonical_def]
  exact isUnitarilyCongruent_reindex (eM.symm.trans eL) (hsSquareEquiv _ _ hn) _

private lemma hsConjCanonical_r_smul {n₁ n₂ n : ℕ} (hn : n₁ + 2 * n₂ = n) (r₀ : ℝ)
    (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) :
    (r₀ : ℂ) • hsConjCanonical hn lam τ μ =
      hsConjCanonical hn (fun i ↦ r₀ * lam i) (fun j ↦ r₀ * τ j) μ := by
  ext a b; rw [Matrix.smul_apply, smul_eq_mul, hsConjCanonical_apply, hsConjCanonical_apply]
  rcases (hsSquareEquiv n₁ n₂ hn).symm a with i | ⟨ra, ja⟩ <;>
    rcases (hsSquareEquiv n₁ n₂ hn).symm b with i' | ⟨rb, jb⟩
  · by_cases hi : i = i' <;> simp [hi]
  · simp
  · simp
  · by_cases hj : ja = jb
    · subst hj; fin_cases ra <;> fin_cases rb <;> simp [blockDiagonal_apply, mul_assoc]
    · simp [blockDiagonal_apply, hj]

private lemma exists_hsConjCanonical_of_im_ne_zero {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℂ} {c : ℂ} (hc : c.im ≠ 0) (d : Fin m → ℂ)
    (hd : ∀ i, d i = c ∨ d i = star c) (hMd : M * M.map (starRingEnd ℂ) = diagonal d) :
    ∃ (n₁ n₂ : ℕ) (hn : n₁ + 2 * n₂ = m) (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ),
      IsHSConjParams lam τ μ ∧ IsUnitarilyCongruent M (hsConjCanonical hn lam τ μ) := by
  classical
  have hc_ne : c ≠ 0 := fun h ↦ hc (by simp [h])
  have hc_ne_star : c ≠ star c := fun h ↦
    hc (by have him := congrArg Complex.im h; simp at him; linarith)
  obtain ⟨_, hinter⟩ := map_conj_mul_and_intertwine hMd
  let p : Fin m → Prop := fun i ↦ d i = c; let eT := predSplitEquiv p
  let r₁ := Fintype.card {i : Fin m // p i}; let r₂ := Fintype.card {i : Fin m // ¬p i}
  have heT_inl (a : Fin r₁) : d (eT (Sum.inl a)) = c := ((Fintype.equivFin _).symm a).2
  have heT_inr (b : Fin r₂) : d (eT (Sum.inr b)) = star c :=
    (hd _).resolve_left ((Fintype.equivFin _).symm b).2
  let N := M.submatrix eT eT
  have hN_11 : N.toBlocks₁₁ = 0 := ext fun a a' ↦ apply_eq_zero_of_diagonal_intertwine hinter
    (by simp only [Function.comp_apply, heT_inl a, heT_inl a']; exact hc_ne_star)
  have hN_22 : N.toBlocks₂₂ = 0 := ext fun b b' ↦ apply_eq_zero_of_diagonal_intertwine hinter
    (by simp only [Function.comp_apply, heT_inr b, heT_inr b', star_star]; exact hc_ne_star.symm)
  let P₀ := N.toBlocks₁₂; let Q₀ := N.toBlocks₂₁
  have hN_blk : N = fromBlocks 0 P₀ Q₀ 0 := by rw [← fromBlocks_toBlocks N, hN_11, hN_22]
  have hN_prod : fromBlocks (P₀ * Q₀.map (starRingEnd ℂ)) 0 0 (Q₀ * P₀.map (starRingEnd ℂ)) =
      (diagonal d).submatrix eT eT := by
    have hmap : N.map (starRingEnd ℂ) =
        fromBlocks 0 (P₀.map (starRingEnd ℂ)) (Q₀.map (starRingEnd ℂ)) 0 := by
      rw [hN_blk]; ext x y; rcases x with a | b <;> rcases y with a' | b' <;> simp
    calc fromBlocks (P₀ * Q₀.map (starRingEnd ℂ)) 0 0 (Q₀ * P₀.map (starRingEnd ℂ))
        = N * N.map (starRingEnd ℂ) := by
          nth_rw 1 [hN_blk]; rw [hmap, fromBlocks_multiply]; simp [Matrix.zero_mul]
      _ = (diagonal d).submatrix eT eT := by
          rw [← hMd, ← submatrix_mul_equiv M (M.map (starRingEnd ℂ)) eT eT eT]; rfl
  obtain ⟨hd1, hd2⟩ := toBlocks_submatrix_diagonal eT d
  have hPQ₀ : P₀ * Q₀.map (starRingEnd ℂ) = c • (1 : Matrix (Fin r₁) (Fin r₁) ℂ) := by
    have h := congrArg toBlocks₁₁ hN_prod; rw [toBlocks_fromBlocks₁₁, hd1] at h
    rw [h]; ext a a'; by_cases ha : a = a' <;> simp [ha, heT_inl]
  have hr₁₂ : r₁ = r₂ := by
    have hQP₀ : Q₀ * P₀.map (starRingEnd ℂ) = (star c) • (1 : Matrix (Fin r₂) (Fin r₂) ℂ) := by
      have h := congrArg toBlocks₂₂ hN_prod; rw [toBlocks_fromBlocks₂₂, hd2] at h
      rw [h]; ext b b'; by_cases hb : b = b' <;> simp [hb, heT_inr]
    have htr : star (Q₀ * P₀.map (starRingEnd ℂ)).trace =
        (P₀ * Q₀.map (starRingEnd ℂ)).trace := by
      rw [Matrix.trace_mul_comm Q₀ _, Matrix.trace, Matrix.trace, star_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mul_apply]
    have htr2 := congrArg (fun X ↦ star (Matrix.trace X)) hQP₀
    rw [htr, hPQ₀] at htr2; simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, star_mul', star_natCast, star_star] at htr2
    exact Nat.cast_injective (mul_left_cancel₀ hc_ne htr2)
  let P₁ := P₀.submatrix id (finCongr hr₁₂); let Q₁₀ := Q₀.submatrix (finCongr hr₁₂) id
  have hPQ₀' : P₁ * Q₁₀.map (starRingEnd ℂ) = c • (1 : Matrix (Fin r₁) (Fin r₁) ℂ) := by
    rw [show Q₁₀.map (starRingEnd ℂ) = (Q₀.map (starRingEnd ℂ)).submatrix (finCongr hr₁₂) id
      from rfl, submatrix_mul_equiv, ← hPQ₀]; rfl
  obtain ⟨U₁, V₁, τ, hτ_nn, _, hP₁_svd⟩ := exists_ordered_svd P₁
  let Q₁ := (V₁ : Matrix (Fin r₁) (Fin r₁) ℂ)ᵀ * Q₁₀ *
    (U₁ : Matrix (Fin r₁) (Fin r₁) ℂ).map (starRingEnd ℂ)
  have hPQ₁ : diagonal (fun j : Fin r₁ ↦ (τ j : ℂ)) * Q₁.map (starRingEnd ℂ) =
      c • (1 : Matrix (Fin r₁) (Fin r₁) ℂ) := by
    have hQm : Q₁.map (starRingEnd ℂ) = (V₁ : Matrix (Fin r₁) (Fin r₁) ℂ)ᴴ *
        Q₁₀.map (starRingEnd ℂ) * (U₁ : Matrix (Fin r₁) (Fin r₁) ℂ) := by
      dsimp only [Q₁]; rw [map_conj_mul, map_conj_mul, map_conj_transpose, map_conj_map_conj]
    have hdiag : diagonal (fun j : Fin r₁ ↦ (τ j : ℂ)) =
        (U₁ : Matrix (Fin r₁) (Fin r₁) ℂ)ᴴ * P₁ * (V₁ : Matrix (Fin r₁) (Fin r₁) ℂ) := by
      rw [hP₁_svd]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U₁ : Matrix (Fin r₁) (Fin r₁) ℂ)ᴴ, unitary_conj_mul U₁,
        Matrix.one_mul, unitary_conj_mul V₁, Matrix.mul_one]
    rw [hdiag, hQm]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V₁ : Matrix (Fin r₁) (Fin r₁) ℂ), unitary_mul_conj V₁, Matrix.one_mul,
      ← Matrix.mul_assoc P₁, hPQ₀', Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      unitary_conj_mul]
  have hτ_pos (j : Fin r₁) : 0 < τ j := by
    have he := congr_fun₂ hPQ₁ j j
    rw [diagonal_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at he
    exact lt_of_le_of_ne (hτ_nn j)
      (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul (he.symm ▸ hc_ne))).symm
  let μ : Fin r₁ → ℂ := fun j ↦ star c / (τ j : ℂ) ^ 2
  have hQ₁_diag : Q₁ = diagonal fun j : Fin r₁ ↦ (τ j : ℂ) * μ j := by
    ext i j; have he := congr_fun₂ hPQ₁ i j
    rw [diagonal_mul, map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at he
    have hτi : (τ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hτ_pos i).ne'
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_one] at he
      have hst : (τ i : ℂ) * Q₁ i i = star c := by simpa [mul_comm] using congrArg star he
      simpa [diagonal_apply_eq] using mul_left_cancel₀ hτi (show (τ i : ℂ) * Q₁ i i =
        (τ i : ℂ) * ((τ i : ℂ) * μ i) by
          dsimp only [μ]; rw [hst, ← mul_assoc, ← sq, mul_div_cancel₀ _ (pow_ne_zero 2 hτi)])
    · simp only [hij, ↓reduceIte, mul_zero] at he
      have hq0 : Q₁ i j = 0 := by simpa using congrArg star ((mul_eq_zero.mp he).resolve_left hτi)
      simp [hq0, hij]
  let eFin := Equiv.sumCongr (Equiv.refl (Fin r₁)) (finCongr hr₁₂)
  let W := fromBlocks (U₁ : Matrix (Fin r₁) (Fin r₁) ℂ) 0 0
    ((V₁ : Matrix (Fin r₁) (Fin r₁) ℂ).map (starRingEnd ℂ))
  have hW_unit : W ∈ unitaryGroup (Fin r₁ ⊕ Fin r₁) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, fromBlocks_conjTranspose,
      fromBlocks_multiply, map_conj_conjTranspose, unitary_map_conj_mul_transpose V₁]
    simp [unitary_mul_conj U₁, fromBlocks_one]
  let B : Matrix (Fin r₁ ⊕ Fin r₁) (Fin r₁ ⊕ Fin r₁) ℂ :=
    fromBlocks 0 (diagonal fun j ↦ (τ j : ℂ)) (diagonal fun j ↦ (τ j : ℂ) * μ j) 0
  have hN_W : M.submatrix (eFin.trans eT) (eFin.trans eT) = W * B * Wᵀ := by
    have hsub : M.submatrix (eFin.trans eT) (eFin.trans eT) = fromBlocks 0 P₁ Q₁₀ 0 := by
      ext x y; rcases x with a | b <;> rcases y with a' | b' <;>
        first | rfl | exact congr_fun₂ hN_11 _ _ | exact congr_fun₂ hN_22 _ _
    have hP₁' : P₁ = (U₁ : Matrix (Fin r₁) (Fin r₁) ℂ) * diagonal (fun j ↦ (τ j : ℂ)) *
        ((V₁ : Matrix (Fin r₁) (Fin r₁) ℂ).map (starRingEnd ℂ))ᵀ := by
      rw [transpose_map_conj]; exact hP₁_svd
    have hQ₁' : Q₁₀ = ((V₁ : Matrix (Fin r₁) (Fin r₁) ℂ).map (starRingEnd ℂ)) * Q₁ *
        (U₁ : Matrix (Fin r₁) (Fin r₁) ℂ)ᵀ := by
      dsimp [Q₁]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((V₁ : Matrix (Fin r₁) (Fin r₁) ℂ).map (starRingEnd ℂ)),
        unitary_map_conj_mul_transpose V₁, Matrix.one_mul,
        unitary_map_conj_mul_transpose U₁, Matrix.mul_one]
    rw [hsub, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [← hQ₁_diag, ← hP₁', ← hQ₁']
  let eMid := hsConjTwoBlockMidEquiv r₁
  have hblk : Matrix.reindex eMid eMid B = hsConjBlock Fin.elim0 τ μ := by
    ext x y; rcases x with z | ⟨px, jx⟩ <;> [exact z.elim0; rcases y with z' | ⟨py, jy⟩]
    · exact z'.elim0
    · fin_cases px <;> fin_cases py <;> by_cases hj : jx = jy <;>
        simp [B, eMid, hsConjTwoBlockMidEquiv, blockDiagonal_apply, hj]
  have hn : 0 + 2 * r₁ = m := by
    have hs := Fintype.card_congr eT
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hs; omega
  have hUC := isUnitarilyCongruent_of_submatrix_eq (eFin.trans eT) ⟨⟨W, hW_unit⟩, hN_W⟩
  rw [show Matrix.reindex (eFin.trans eT) (eFin.trans eT) B =
      Matrix.reindex (eMid.symm.trans (eFin.trans eT)) (eMid.symm.trans (eFin.trans eT))
        (hsConjBlock Fin.elim0 τ μ) from by rw [← hblk]; ext x y; simp] at hUC
  exact ⟨0, r₁, hn, Fin.elim0, τ, μ, ⟨fun i ↦ i.elim0, hτ_pos, fun j h1 ↦ by
    have him := congrArg Complex.im ((div_eq_one_iff_eq
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hτ_pos j).ne'))).mp h1)
    rw [← Complex.ofReal_pow, Complex.ofReal_im, Complex.star_def, Complex.conj_im] at him
    exact hc (by linarith)⟩, hUC.trans (hsConjCanonical_def hn Fin.elim0 τ μ ▸
      isUnitarilyCongruent_reindex _ (hsSquareEquiv 0 r₁ hn) _)⟩

private def hsConjInvolZeroEquiv (ν δ η : ℕ) :
    (Fin δ ⊕ Fin η) ⊕ (Fin 2 × Fin ν) ≃ Fin ν ⊕ Fin 0 ⊕ Fin δ ⊕ Fin ν ⊕ Fin 0 ⊕ Fin η where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inr (Sum.inr (Sum.inl i))
    | Sum.inl (Sum.inr i) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
    | Sum.inr (r, j) => if r = 0 then Sum.inl j else Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
  invFun
    | Sum.inl j => Sum.inr (0, j) | Sum.inr (Sum.inl z) => z.elim0
    | Sum.inr (Sum.inr (Sum.inl i)) => Sum.inl (Sum.inl i)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => Sum.inr (1, j)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl z)))) => z.elim0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => Sum.inl (Sum.inr i)
  left_inv z := by rcases z with (i | i) | ⟨r, j⟩ <;> [rfl; rfl; (fin_cases r <;> rfl)]
  right_inv w := by rcases w with j | z | i | j | z | i <;> first | exact z.elim0 | rfl

private lemma hsConj_involSigmaVec_b1 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (j : Fin ν) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s (Sum.inl j) = s j := rfl
private lemma hsConj_involSigmaVec_b3 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (i : Fin δ) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s (Sum.inr (Sum.inr (Sum.inl i))) = 1 := rfl
private lemma hsConj_involSigmaVec_b4 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (j : Fin ν) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) = (s j)⁻¹ := rfl
private lemma hsConj_involSigmaVec_b6 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (i : Fin η) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) = 1 := rfl

private lemma exists_hsConjCanonical_of_coninvol {m : ℕ} {C : Matrix (Fin m) (Fin m) ℂ}
    (hC : IsConinvolutory C) :
    ∃ (n₁ n₂ : ℕ) (hn : n₁ + 2 * n₂ = m) (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ),
      IsHSConjParams lam τ μ ∧ IsUnitarilyCongruent C (hsConjCanonical hn lam τ μ) := by
  obtain ⟨δ, η, hdim, s, α₁, α₂, _, V, _, _, hs_gt, _, _, _, _, hC_TS, _, _⟩ :=
    exists_coninvolutory_canonical_svd_with_pairs hC 0 (Nat.zero_le _)
  let ν := (Finset.univ.filter fun i : Fin m ↦ 1 < (toEuclideanLin C).singularValues i).card
  have hn : (δ + η) + 2 * ν = m := by omega
  let lam : Fin (δ + η) → ℝ := fun _ ↦ 1; let μ : Fin ν → ℂ := fun j ↦ ((s j : ℂ) ^ 2)⁻¹
  let eOut0 := (hsConjInvolZeroEquiv ν δ η).trans (involBlockEquiv ν 0 δ η hdim)
  let eBridge : (Fin δ ⊕ Fin η) ⊕ (Fin 2 × Fin ν) ≃ Fin (δ + η) ⊕ (Fin 2 × Fin ν) :=
    Equiv.sumCongr finSumFinEquiv (Equiv.refl _)
  let ph : Fin δ ⊕ Fin η → ℂ := Sum.elim
    (fun i ↦ Complex.exp (((α₁ i / 2 : ℝ) : ℂ) * Complex.I))
    (fun i ↦ Complex.exp (((α₂ i / 2 : ℝ) : ℂ) * Complex.I))
  let W₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(0 : ℂ), 1], ![1, 0]]
  let WBlk := fromBlocks (diagonal ph) 0 0 (blockDiagonal fun _ : Fin ν ↦ W₂)
  have hWBlk_unit : WBlk ∈ unitaryGroup ((Fin δ ⊕ Fin η) ⊕ (Fin 2 × Fin ν)) ℂ := by
    have hW₂ : W₂ * W₂ᴴ = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [W₂, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
    have hph_mul (x : Fin δ ⊕ Fin η) : ph x * (starRingEnd ℂ) (ph x) = 1 := by
      rcases x with i | i <;>
        · dsimp [ph]; rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
            ← Complex.exp_add]; simp
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, fromBlocks_conjTranspose,
      fromBlocks_multiply, diagonal_conjTranspose, diagonal_mul_diagonal,
      blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Pi.star_apply, Complex.star_def, hph_mul, diagonal_one,
      show (fun _ : Fin ν ↦ W₂ * W₂ᴴ) = 1 from funext fun _ ↦ hW₂, blockDiagonal_one,
      fromBlocks_one]
  let B0 := fromBlocks (diagonal fun _ : Fin δ ⊕ Fin η ↦ (1 : ℂ)) 0 0
    (blockDiagonal fun j : Fin ν ↦ hsTwoBlock (s j) (μ j))
  have hblk_conj : (coninvolTSigma ν 0 δ η hdim s α₁ α₂).submatrix eOut0 eOut0 =
      WBlk * B0 * WBlkᵀ := by
    have hhs : WBlk * B0 * WBlkᵀ = fromBlocks (diagonal fun x : Fin δ ⊕ Fin η ↦ ph x * ph x) 0 0
        (blockDiagonal fun j : Fin ν ↦
          Matrix.of ![![(0 : ℂ), ((s j)⁻¹ : ℂ)], ![(s j : ℂ), 0]]) := by
      rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
      simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        diagonal_transpose, diagonal_mul_diagonal, blockDiagonal_transpose, ← blockDiagonal_mul]
      refine congrArg₂ (fromBlocks · 0 0 ·) (by congr 1; funext x; ring) (by
        congr 1; funext j
        have hsj : (s j : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (lt_trans zero_lt_one (hs_gt j)).ne'
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [W₂, hsTwoBlock_def, Matrix.mul_apply, Fin.sum_univ_two, μ]; field_simp [hsj])
    have hph {k : ℕ} (α : Fin k → ℝ) (i : Fin k) : Complex.exp ((α i : ℂ) * Complex.I) =
        Complex.exp (((α i / 2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((α i / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hsw1 (j : Fin ν) : involSwapPerm ν 0 δ η (Sum.inl j) =
        Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) := rfl
    have hsw3 (i : Fin δ) : involSwapPerm ν 0 δ η (Sum.inr (Sum.inr (Sum.inl i))) =
        Sum.inr (Sum.inr (Sum.inl i)) := rfl
    have hsw4 (j : Fin ν) : involSwapPerm ν 0 δ η (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) =
        Sum.inl j := rfl
    have hsw6 (i : Fin η) : involSwapPerm ν 0 δ η (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr i))))) = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) := rfl
    rw [hhs]; ext x y
    change (coninvolTSigma ν 0 δ η hdim s α₁ α₂).submatrix (involBlockEquiv ν 0 δ η hdim)
      (involBlockEquiv ν 0 δ η hdim) (hsConjInvolZeroEquiv ν δ η x)
      (hsConjInvolZeroEquiv ν δ η y) = _
    rw [coninvolTSigma_def, coninvolT_def, coninvolSigma_def, involSigma_def, submatrix_apply,
      Matrix.mul_diagonal, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, coninvolTBlock_apply]
    rcases x with (i | i) | ⟨rx, jx⟩ <;> rcases y with (i' | i') | ⟨ry, jy⟩ <;>
      dsimp only [hsConjInvolZeroEquiv, Equiv.coe_fn_mk]
    · by_cases hi : i = i' <;> simp [hi, hsw3, hsConj_involSigmaVec_b3, ph, hph]
    · simp [hsw3, hsConj_involSigmaVec_b6]
    · fin_cases ry <;> simp [hsw3, hsConj_involSigmaVec_b1, hsConj_involSigmaVec_b4]
    · simp [hsw6, hsConj_involSigmaVec_b3]
    · by_cases hi : i = i' <;> simp [hi, hsw6, hsConj_involSigmaVec_b6, ph, hph]
    · fin_cases ry <;> simp [hsw6, hsConj_involSigmaVec_b1, hsConj_involSigmaVec_b4]
    · fin_cases rx <;> simp [hsw1, hsw4, hsConj_involSigmaVec_b3]
    · fin_cases rx <;> simp [hsw1, hsw4, hsConj_involSigmaVec_b6]
    · fin_cases rx <;> fin_cases ry <;> by_cases hj : jx = jy <;> simp [hj, hsw1, hsw4,
        hsConj_involSigmaVec_b1, hsConj_involSigmaVec_b4, blockDiagonal_apply]
  have hB0_eq : Matrix.reindex eBridge eBridge B0 = hsConjBlock lam s μ := by
    ext x y; rw [reindex_apply, submatrix_apply]
    rcases x with i | ⟨rx, jx⟩ <;> rcases y with i' | ⟨ry, jy⟩
    · by_cases hi : i = i' <;> simp [eBridge, B0, lam, hi, finSumFinEquiv.symm.injective.ne]
    · simp [eBridge, B0]
    · simp [eBridge, B0]
    · by_cases hj : jx = jy
      · subst hj; fin_cases rx <;> fin_cases ry <;> simp [eBridge, B0, blockDiagonal_apply]
      · simp [eBridge, B0, blockDiagonal_apply, hj]
  have hUC2 := isUnitarilyCongruent_of_submatrix_eq eOut0 ⟨⟨WBlk, hWBlk_unit⟩, hblk_conj⟩
  rw [show Matrix.reindex eOut0 eOut0 B0 = Matrix.reindex (eBridge.symm.trans eOut0)
      (eBridge.symm.trans eOut0) (hsConjBlock lam s μ) from by
    rw [← hB0_eq]; ext a b; simp] at hUC2
  exact ⟨δ + η, ν, hn, lam, s, μ, ⟨fun _ ↦ zero_le_one,
    fun j ↦ lt_trans zero_lt_one (hs_gt j), fun j h1 ↦ by
      have hsq1 : s j ^ 2 = 1 := Complex.ofReal_inj.mp
        (by simpa [μ, ← Complex.ofReal_pow] using congrArg Inv.inv h1)
      nlinarith [hs_gt j]⟩,
    (isUnitarilyCongruent_of_map_conj_mul_conjTranspose V hC_TS).trans
      (hUC2.trans (hsConjCanonical_def hn lam s μ ▸
        isUnitarilyCongruent_reindex (eBridge.symm.trans eOut0) (hsSquareEquiv (δ + η) ν hn) _))⟩

private lemma exists_hsConjCanonical_of_skewConinvol {m : ℕ} {C : Matrix (Fin m) (Fin m) ℂ}
    (hC : IsSkewConinvolutory C) :
    ∃ (n₂ : ℕ) (hn : 0 + 2 * n₂ = m) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ),
      IsHSConjParams Fin.elim0 τ μ ∧
        IsUnitarilyCongruent C (hsConjCanonical hn Fin.elim0 τ μ) := by
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp hC.even
  let eFin : Fin m ≃ Fin (2 * k) := finCongr hk; let C' := Matrix.reindex eFin eFin C
  have hC' : IsSkewConinvolutory C' := by
    rw [isSkewConinvolutory_iff,
      show C'.map (starRingEnd ℂ) = Matrix.reindex eFin eFin (C.map (starRingEnd ℂ)) from rfl,
      ← reindex_mul, isSkewConinvolutory_iff.mp hC]
    ext i j; by_cases hij : i = j <;> simp [hij]
  obtain ⟨_, V, s, _, hs_ge, _, _, _, hC'_TS, _⟩ := exists_skewConinvolutory_canonical_svd hC'
  have hs_pos (j : Fin k) : 0 < s j := lt_of_lt_of_le zero_lt_one (hs_ge j)
  have hUC_C' : IsUnitarilyCongruent C' (skewConinvolTSigma s) :=
    isUnitarilyCongruent_of_map_conj_mul_conjTranspose V
      (by rw [skewConinvolTSigma_def, Matrix.mul_neg, Matrix.neg_mul]
          simpa [Matrix.neg_mul] using hC'_TS)
  let μ : Fin k → ℂ := fun j ↦ -((s j : ℂ) ^ 2)⁻¹
  let eSkew := (Equiv.sumComm (Fin k) (Fin k)).trans (hsConjTwoBlockMidEquiv k)
  let eBlock : Fin (2 * k) ≃ Fin 0 ⊕ (Fin 2 × Fin k) := (skewConinvolEquiv k).symm.trans eSkew
  have hTS_eq :
      Matrix.reindex eBlock eBlock (skewConinvolTSigma s) = hsConjBlock Fin.elim0 s μ := by
    ext x y; rw [reindex_apply, submatrix_apply, skewConinvolTSigma_eq_reindex_fromBlocks,
      reindex_apply, submatrix_apply,
      show (skewConinvolEquiv k).symm (eBlock.symm x) = eSkew.symm x from by simp [eBlock],
      show (skewConinvolEquiv k).symm (eBlock.symm y) = eSkew.symm y from by simp [eBlock]]
    rcases x with z | ⟨rx, jx⟩ <;> [exact z.elim0; rcases y with z' | ⟨ry, jy⟩]
    · exact z'.elim0
    · by_cases hj : jx = jy
      · subst hj; have hmul : (s jx : ℂ) * (-((s jx : ℂ) ^ 2)⁻¹) = -((s jx : ℂ)⁻¹) := by
          field_simp [Complex.ofReal_ne_zero.mpr (hs_pos jx).ne']
        fin_cases rx <;> fin_cases ry <;>
          simp [eSkew, hsConjTwoBlockMidEquiv, blockDiagonal_apply, μ, hmul]
      · fin_cases rx <;> fin_cases ry <;>
          simp [eSkew, hsConjTwoBlockMidEquiv, blockDiagonal_apply, hj]
  rcases isUnitarilyCongruent_iff.mp hUC_C' with ⟨U, hU⟩
  have hUC_C := isUnitarilyCongruent_of_submatrix_eq eFin.symm (N := skewConinvolTSigma s)
    ⟨U, by rw [show C.submatrix eFin.symm eFin.symm = C' from rfl]; exact hU⟩
  rw [show Matrix.reindex eFin.symm eFin.symm (skewConinvolTSigma s) =
      Matrix.reindex (eBlock.symm.trans eFin.symm) (eBlock.symm.trans eFin.symm)
        (hsConjBlock Fin.elim0 s μ) from by rw [← hTS_eq]; ext i j; simp] at hUC_C
  have hn : 0 + 2 * k = m := by omega
  exact ⟨k, hn, s, μ, ⟨fun i ↦ i.elim0, hs_pos, fun j h1 ↦ by
    have hneg : (μ j).re < 0 := by
      rw [show μ j = ((-((s j ^ 2)⁻¹) : ℝ) : ℂ) by simp [μ], Complex.ofReal_re, neg_lt_zero]
      exact inv_pos.mpr (sq_pos_of_pos (hs_pos j))
    linarith [Complex.one_re ▸ congrArg Complex.re h1]⟩,
    hUC_C.trans (hsConjCanonical_def hn Fin.elim0 s μ ▸
      isUnitarilyCongruent_reindex _ (hsSquareEquiv 0 k hn) _)⟩

private lemma exists_hsConjCanonical_of_mul_map_conj_eq_zero {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℂ} (hM : M * M.map (starRingEnd ℂ) = 0) :
    ∃ (n₁ n₂ : ℕ) (hn : n₁ + 2 * n₂ = m) (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ),
      IsHSConjParams lam τ μ ∧ IsUnitarilyCongruent M (hsConjCanonical hn lam τ μ) := by
  classical
  obtain ⟨U, V, σ, hσ, hanti, hsvd⟩ := exists_ordered_svd M
  let Spos : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 0 < σ i; let r := Spos.card
  have hpos_iff (i : Fin m) : 0 < σ i ↔ (i : ℕ) < r := by
    simpa [Spos, r] using filter_antitone_mem_iff (S := Spos) (fun _ _ hab hb ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hb).2
        (hanti hab)⟩) i
  have hzero_of_ge {i : Fin m} (hi : r ≤ (i : ℕ)) : σ i = 0 :=
    le_antisymm (not_lt.mp (mt (hpos_iff i).mp (not_lt.mpr hi))) (hσ i)
  let ι : Fin r → Fin m := fun j ↦ ⟨j, lt_of_lt_of_le j.isLt
    ((Finset.card_le_univ Spos).trans_eq (Fintype.card_fin m))⟩
  have hι_inj : Function.Injective ι := fun i j hij ↦ Fin.ext (Fin.mk.inj hij)
  let D : Matrix (Fin m) (Fin m) ℂ := diagonal fun i ↦ (σ i : ℂ)
  have hDVD : D * ((V : Matrix (Fin m) (Fin m) ℂ)ᴴ *
      (U : Matrix (Fin m) (Fin m) ℂ).map (starRingEnd ℂ)) * D = 0 := by
    have hM_conj : M.map (starRingEnd ℂ) = (U : Matrix (Fin m) (Fin m) ℂ).map (starRingEnd ℂ) *
        D * (V : Matrix (Fin m) (Fin m) ℂ)ᵀ := by
      rw [hsvd, map_conj_mul, map_conj_mul, conjTranspose_map_conj,
        show D.map (starRingEnd ℂ) = D from by ext i j; by_cases hij : i = j <;> simp [D, hij]]
    have h1 := congrArg (fun X ↦ (U : Matrix (Fin m) (Fin m) ℂ)ᴴ * X *
      (V : Matrix (Fin m) (Fin m) ℂ).map (starRingEnd ℂ)) hM
    nth_rw 1 [hsvd] at h1; rw [hM_conj, Matrix.mul_zero, Matrix.zero_mul] at h1
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix (Fin m) (Fin m) ℂ)ᴴ,
      unitary_conj_mul U, Matrix.one_mul,
      unitary_transpose_mul_map_conj V, Matrix.mul_one] using h1
  let uVec : Fin r → EuclideanSpace ℂ (Fin m) :=
    fun j ↦ WithLp.toLp 2 ((U : Matrix (Fin m) (Fin m) ℂ).col (ι j))
  let wVec : Fin r → EuclideanSpace ℂ (Fin m) :=
    fun j ↦ WithLp.toLp 2 (star ((V : Matrix (Fin m) (Fin m) ℂ).col (ι j)))
  have hu_w_inner (i j : Fin r) : ⟪uVec i, wVec j⟫_ℂ = 0 := by
    have he := congr_fun₂ hDVD (ι j) (ι i)
    dsimp only [D] at he; rw [Matrix.zero_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    have hVU : ((V : Matrix (Fin m) (Fin m) ℂ)ᴴ *
        (U : Matrix (Fin m) (Fin m) ℂ).map (starRingEnd ℂ)) (ι j) (ι i) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
        (Complex.ofReal_ne_zero.mpr ((hpos_iff (ι i)).mpr i.isLt).ne'))).resolve_left
        (Complex.ofReal_ne_zero.mpr ((hpos_iff (ι j)).mpr j.isLt).ne')
    simpa [uVec, wVec, Matrix.mul_apply, conjTranspose_apply, PiLp.inner_apply,
      RCLike.inner_apply, RCLike.star_def, col_apply, mul_comm] using hVU
  let uwFam := Sum.elim uVec wVec
  have huw_ortho : Orthonormal ℂ uwFam := orthonormal_iff_ite.mpr fun x y ↦ by
    rcases x with i | i <;> rcases y with j | j
    · simpa [uwFam] using orthonormal_iff_ite.mp (orthonormal_cols_of_unitary U ι hι_inj) i j
    · simpa [uwFam] using hu_w_inner i j
    · simpa [uwFam] using inner_eq_zero_symm.mp (hu_w_inner j i)
    · simpa [uwFam] using orthonormal_iff_ite.mp (orthonormal_star_cols_of_unitary V ι hι_inj) i j
  let S := Submodule.span ℂ (Set.range uwFam); let k := Module.finrank ℂ ↥Sᗮ
  have hn : k + 2 * r = m := by
    have htot := S.finrank_add_finrank_orthogonal
    rw [finrank_span_eq_card huw_ortho.linearIndependent, Fintype.card_sum, Fintype.card_fin,
      finrank_euclideanSpace_fin] at htot; dsimp [k]; omega
  let bPerp : OrthonormalBasis (Fin k) ℂ ↥Sᗮ := stdOrthonormalBasis ℂ ↥Sᗮ
  have hb_uw_ortho (i : Fin k) (q : Fin r ⊕ Fin r) :
      ⟪(bPerp i : EuclideanSpace ℂ (Fin m)), uwFam q⟫_ℂ = 0 := by
    rw [← inner_conj_symm, (Submodule.mem_orthogonal S _).mp (bPerp i).2 (uwFam q)
      (Submodule.subset_span ⟨q, rfl⟩), map_zero]
  let basisFam : Fin k ⊕ (Fin 2 × Fin r) → EuclideanSpace ℂ (Fin m)
    | Sum.inl i => (bPerp i : EuclideanSpace ℂ (Fin m))
    | Sum.inr (p, j) => uwFam (if p = 0 then Sum.inl j else Sum.inr j)
  have hbasis_ortho : Orthonormal ℂ basisFam := orthonormal_iff_ite.mpr fun x y ↦ by
    rcases x with i | ⟨px, jx⟩ <;> rcases y with j | ⟨py, jy⟩
    · simpa [basisFam, Submodule.coe_inner] using orthonormal_iff_ite.mp bPerp.orthonormal i j
    · simpa [basisFam] using hb_uw_ortho i _
    · simpa [basisFam] using inner_eq_zero_symm.mp (hb_uw_ortho j _)
    · have hbij : (if px = 0 then Sum.inl jx else Sum.inr jx : Fin r ⊕ Fin r) =
          (if py = 0 then Sum.inl jy else Sum.inr jy) ↔ (px, jx) = (py, jy) := by
        fin_cases px <;> fin_cases py <;> simp
      simpa [basisFam, hbij] using orthonormal_iff_ite.mp huw_ortho
        (if px = 0 then Sum.inl jx else Sum.inr jx) (if py = 0 then Sum.inl jy else Sum.inr jy)
  let e := hsSquareEquiv k r hn
  let W := unitaryOfOrthonormal (basisFam ∘ e.symm) (hbasis_ortho.comp e.symm e.symm.injective)
  have hW_col (z : Fin k ⊕ (Fin 2 × Fin r)) :
      (W : Matrix (Fin m) (Fin m) ℂ).col (e z) = (basisFam z).ofLp := by
    change (Matrix.of fun i j ↦ (basisFam (e.symm j)).ofLp i).col (e z) = _; ext i; simp
  have hM_star_zero_of_w_ortho {x : EuclideanSpace ℂ (Fin m)}
      (hx : ∀ j : Fin r, ⟪x, wVec j⟫_ℂ = 0) : M *ᵥ star x.ofLp = 0 := by
    have hDV : D *ᵥ ((V : Matrix (Fin m) (Fin m) ℂ)ᴴ *ᵥ star x.ofLp) = 0 := by
      ext t; rw [Pi.zero_apply, mulVec_diagonal]; by_cases ht : (t : ℕ) < r
      · rw [show ((V : Matrix (Fin m) (Fin m) ℂ)ᴴ *ᵥ star x.ofLp) t = 0 from by
          simpa [wVec, ι, mulVec, dotProduct, conjTranspose_apply, PiLp.inner_apply,
            RCLike.inner_apply, RCLike.star_def, col_apply, mul_comm] using hx ⟨t, ht⟩, mul_zero]
      · rw [hzero_of_ge (not_lt.mp ht), Complex.ofReal_zero, zero_mul]
    rw [hsvd, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hDV, mulVec_zero]
  let τ : Fin r → ℝ := fun j ↦ σ (ι j)
  let H := hsConjCanonical hn (fun _ : Fin k ↦ (0 : ℝ)) τ (fun _ : Fin r ↦ (0 : ℂ))
  have hH_eq : (W : Matrix (Fin m) (Fin m) ℂ)ᴴ * M *
      (W : Matrix (Fin m) (Fin m) ℂ).map (starRingEnd ℂ) = H := by
    ext row col; obtain ⟨zr, rfl⟩ := e.surjective row; obtain ⟨zc, rfl⟩ := e.surjective col
    dsimp only [H]; rw [hsConjCanonical_apply, e.symm_apply_apply, e.symm_apply_apply]
    have hent : ((W : Matrix (Fin m) (Fin m) ℂ)ᴴ * M *
        (W : Matrix (Fin m) (Fin m) ℂ).map (starRingEnd ℂ)) (e zr) (e zc) =
        ⟪basisFam zr, WithLp.toLp 2 (M *ᵥ star (basisFam zc).ofLp)⟫_ℂ := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp only [conjTranspose_apply, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def,
        ← hW_col zr, ← hW_col zc, col_apply, mulVec, dotProduct, Pi.star_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hent]; rcases zc with ic | ⟨pc, jc⟩
    · rw [hM_star_zero_of_w_ortho (fun j ↦ hb_uw_ortho ic (Sum.inr j)),
        show WithLp.toLp 2 (0 : Fin m → ℂ) = 0 from rfl, inner_zero_right]
      rcases zr with ir | ⟨pr, jr⟩ <;> simp
    · rcases (by fin_cases pc <;> [exact Or.inl rfl; exact Or.inr rfl] : pc = 0 ∨ pc = 1) with
        rfl | rfl
      · have hMv0 : M *ᵥ star (basisFam (Sum.inr (0, jc))).ofLp = 0 :=
          hM_star_zero_of_w_ortho fun j ↦ by simpa [basisFam, uwFam] using hu_w_inner jc j
        rw [hMv0, show WithLp.toLp 2 (0 : Fin m → ℂ) = 0 from rfl, inner_zero_right]
        rcases zr with ir | ⟨pr, jr⟩ <;> [simp;
          (by_cases hj : jr = jc <;> fin_cases pr <;> simp [blockDiagonal_apply, hj])]
      · have hMv : M *ᵥ star (basisFam (Sum.inr (1, jc))).ofLp = (τ jc : ℂ) • (uVec jc).ofLp := by
          rw [show star (basisFam (Sum.inr (1, jc))).ofLp =
            (V : Matrix (Fin m) (Fin m) ℂ).col (ι jc) from by simp [basisFam, uwFam, wVec]]
          simpa [uVec, τ] using (IsFullSingularTriplet.of_svd hσ hsvd (ι jc)).1.2.2.2
        rw [hMv]; change ⟪basisFam zr, (τ jc : ℂ) • basisFam (Sum.inr (0, jc))⟫_ℂ = _
        rw [inner_smul_right, orthonormal_iff_ite.mp hbasis_ortho zr (Sum.inr (0, jc))]
        rcases zr with ir | ⟨pr, jr⟩ <;> [simp;
          (fin_cases pr <;> by_cases hj : jr = jc <;> simp [blockDiagonal_apply, hj])]
  refine ⟨k, r, hn, fun _ ↦ 0, τ, fun _ ↦ 0,
    ⟨fun _ ↦ le_rfl, fun j ↦ (hpos_iff (ι j)).mpr j.isLt, fun _ ↦ zero_ne_one⟩, ⟨W, ?_⟩⟩
  calc M = ((W : Matrix (Fin m) (Fin m) ℂ) * (W : Matrix (Fin m) (Fin m) ℂ)ᴴ) * M *
            ((W : Matrix (Fin m) (Fin m) ℂ).map (starRingEnd ℂ) *
              (W : Matrix (Fin m) (Fin m) ℂ)ᵀ) := by
          rw [unitary_mul_conj W, unitary_map_conj_mul_transpose W,
            Matrix.one_mul, Matrix.mul_one]
    _ = (W : Matrix (Fin m) (Fin m) ℂ) * H * (W : Matrix (Fin m) (Fin m) ℂ)ᵀ := by
          rw [← hH_eq]; simp only [Matrix.mul_assoc]

/-- **Forward direction of Theorem 9**: if
`A.map (starRingEnd ℂ) * A` is normal, then `A` is unitarily congruent to
`hsConjCanonical hn lam τ μ` for admissible parameters satisfying `IsHSConjParams lam τ μ`. -/
theorem exists_unitarilyCongruent_hsConjCanonical_of_isStarNormal_mul {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsStarNormal (A.map (starRingEnd ℂ) * A)) :
    ∃ (n₁ n₂ : ℕ) (hn : n₁ + 2 * n₂ = n) (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ),
      IsHSConjParams lam τ μ ∧ IsUnitarilyCongruent A (hsConjCanonical hn lam τ μ) := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨0, 0, rfl, Fin.elim0, Fin.elim0, Fin.elim0,
        ⟨fun i ↦ i.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩,
        Subsingleton.elim A _ ▸ IsUnitarilyCongruent.refl _⟩
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      let B' : Matrix (Fin n) (Fin n) ℂ := A * A.map (starRingEnd ℂ)
      have hB' : IsStarNormal B' := by
        rw [show B' = (A.map (starRingEnd ℂ) * A).map (starRingEnd ℂ) from by
          dsimp [B']; rw [map_conj_mul, map_conj_map_conj], isStarNormal_map_conj_iff]; exact hA
      obtain ⟨U₀, hU₀, d, hd⟩ :=
        @Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal (Fin n) _ _ B' hB'
      let U : unitaryGroup (Fin n) ℂ := ⟨U₀, hU₀⟩
      let A₁ := (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A *
        (U : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ)
      have hUC_A₁ : IsUnitarilyCongruent A A₁ := ⟨U, by
        dsimp [A₁]; simp only [Matrix.mul_assoc]
        rw [unitary_map_conj_mul_transpose U, Matrix.mul_one, ← Matrix.mul_assoc,
          unitary_mul_conj U, Matrix.one_mul]⟩
      have hA₁_prod : A₁ * A₁.map (starRingEnd ℂ) = diagonal d := by
        have hd' : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * B' * (U : Matrix (Fin n) (Fin n) ℂ) =
            diagonal d := by simpa [U, star_eq_conjTranspose] using hd
        have hA₁_m : A₁.map (starRingEnd ℂ) = (U : Matrix (Fin n) (Fin n) ℂ)ᵀ *
            A.map (starRingEnd ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) := by
          dsimp [A₁]; rw [map_conj_mul, map_conj_mul, conjTranspose_map_conj, map_conj_map_conj]
        rw [← hd', hA₁_m]; dsimp [A₁, B']; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((U : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ)),
          unitary_map_conj_mul_transpose U, Matrix.one_mul]
      obtain ⟨_, hinter⟩ := map_conj_mul_and_intertwine hA₁_prod
      let c := d ⟨0, hn_pos⟩; let p : Fin n → Prop := fun i ↦ d i = c ∨ d i = star c
      let eSplit := predSplitEquiv p
      let k₁ := Fintype.card {i : Fin n // p i}; let k₂ := Fintype.card {i : Fin n // ¬p i}
      have hk₂_lt : k₂ < n := by
        have hk₁_pos : 0 < k₁ := Fintype.card_pos_iff.mpr ⟨⟨⟨0, hn_pos⟩, Or.inl rfl⟩⟩
        have hsum := Fintype.card_congr eSplit
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hsum; omega
      have he_inl (a : Fin k₁) : d (eSplit (Sum.inl a)) = c ∨ d (eSplit (Sum.inl a)) = star c :=
        ((Fintype.equivFin _).symm a).2
      have he_inr (b : Fin k₂) :
          ¬(d (eSplit (Sum.inr b)) = c ∨ d (eSplit (Sum.inr b)) = star c) :=
        ((Fintype.equivFin _).symm b).2
      let A₂ := A₁.submatrix eSplit eSplit
      have hA₂_12 : A₂.toBlocks₁₂ = 0 := ext fun a b ↦
        apply_eq_zero_of_diagonal_intertwine hinter fun heq ↦ he_inr b <| by
          have hst := congrArg star heq; simp only [Function.comp_apply, star_star] at hst
          rcases he_inl a with h | h <;> rw [h] at hst <;>
            [exact Or.inr hst.symm; exact Or.inl (by simpa using hst.symm)]
      have hA₂_21 : A₂.toBlocks₂₁ = 0 := ext fun b a ↦
        apply_eq_zero_of_diagonal_intertwine hinter fun heq ↦ he_inr b <| by
          simp only [Function.comp_apply] at heq
          rcases he_inl a with h | h <;> rw [h] at heq <;>
            [exact Or.inr heq; exact Or.inl (by simpa using heq)]
      let M₁ := A₂.toBlocks₁₁; let M₂ := A₂.toBlocks₂₂
      have hA₂_blk : A₂ = fromBlocks M₁ 0 0 M₂ := by rw [← fromBlocks_toBlocks A₂, hA₂_12, hA₂_21]
      have hprod_blk : fromBlocks (M₁ * M₁.map (starRingEnd ℂ)) 0 0
          (M₂ * M₂.map (starRingEnd ℂ)) = (diagonal d).submatrix eSplit eSplit := by
        have hmapA₂ : A₂.map (starRingEnd ℂ) =
            fromBlocks (M₁.map (starRingEnd ℂ)) 0 0 (M₂.map (starRingEnd ℂ)) := by
          rw [hA₂_blk]; ext x y; rcases x with a | b <;> rcases y with a' | b' <;> simp
        calc fromBlocks (M₁ * M₁.map (starRingEnd ℂ)) 0 0 (M₂ * M₂.map (starRingEnd ℂ))
            = A₂ * A₂.map (starRingEnd ℂ) := by
              nth_rw 1 [hA₂_blk]; rw [hmapA₂, fromBlocks_multiply]; simp [Matrix.zero_mul]
          _ = (diagonal d).submatrix eSplit eSplit := by
              rw [← hA₁_prod, ← submatrix_mul_equiv A₁ (A₁.map (starRingEnd ℂ))
                eSplit eSplit eSplit]; rfl
      obtain ⟨hd1, hd2⟩ := toBlocks_submatrix_diagonal eSplit d
      have hM₁_prod : M₁ * M₁.map (starRingEnd ℂ) =
          diagonal fun a : Fin k₁ ↦ d (eSplit (Sum.inl a)) := by
        have h11 := congrArg toBlocks₁₁ hprod_blk; rwa [toBlocks_fromBlocks₁₁, hd1] at h11
      have hM₂_prod : M₂ * M₂.map (starRingEnd ℂ) =
          diagonal fun b : Fin k₂ ↦ d (eSplit (Sum.inr b)) := by
        have h22 := congrArg toBlocks₂₂ hprod_blk; rwa [toBlocks_fromBlocks₂₂, hd2] at h22
      have hM₁_can : ∃ (a₁ b₁ : ℕ) (hk₁ : a₁ + 2 * b₁ = k₁) (lam₁ : Fin a₁ → ℝ)
            (τ₁ : Fin b₁ → ℝ) (μ₁ : Fin b₁ → ℂ), IsHSConjParams lam₁ τ₁ μ₁ ∧
              IsUnitarilyCongruent M₁ (hsConjCanonical hk₁ lam₁ τ₁ μ₁) := by
        by_cases him : c.im ≠ 0
        · exact exists_hsConjCanonical_of_im_ne_zero him _ he_inl hM₁_prod
        · push Not at him
          have hc_star : star c = c := Complex.ext rfl (by simp [him])
          have hM₁_smul : M₁ * M₁.map (starRingEnd ℂ) = c • (1 : Matrix (Fin k₁) (Fin k₁) ℂ) := by
            rw [hM₁_prod]; ext i j; by_cases hij : i = j
            · subst hij; rcases he_inl i with h | h <;> simp [h, hc_star]
            · simp [hij]
          have hc_real : (c.re : ℂ) = c := Complex.ext rfl him.symm
          by_cases h0 : c.re = 0
          · exact exists_hsConjCanonical_of_mul_map_conj_eq_zero
              (by simpa [show c = 0 from Complex.ext h0 him] using hM₁_smul)
          · let r₀ := Real.sqrt |c.re|; have hr₀ : 0 < r₀ := Real.sqrt_pos.mpr (abs_pos.mpr h0)
            let C : Matrix (Fin k₁) (Fin k₁) ℂ := ((r₀⁻¹ : ℝ) : ℂ) • M₁
            have hM₁_eq : M₁ = (r₀ : ℂ) • C := by
              dsimp only [C]; rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr₀.ne',
                Complex.ofReal_one, one_smul]
            have hCC : C * C.map (starRingEnd ℂ) =
                ((r₀⁻¹ * r₀⁻¹ * c.re : ℝ) : ℂ) • (1 : Matrix (Fin k₁) (Fin k₁) ℂ) := by
              dsimp only [C]
              rw [show (((r₀⁻¹ : ℝ) : ℂ) • M₁).map (starRingEnd ℂ) =
                  ((r₀⁻¹ : ℝ) : ℂ) • M₁.map (starRingEnd ℂ) from by ext i j; simp,
                Matrix.smul_mul, Matrix.mul_smul, hM₁_smul, smul_smul, smul_smul,
                Complex.ofReal_mul, Complex.ofReal_mul, hc_real]
            rcases lt_or_gt_of_ne h0 with hneg | hpos
            · have hC : IsSkewConinvolutory C := by
                rw [isSkewConinvolutory_iff, hCC, show r₀⁻¹ * r₀⁻¹ * c.re = -1 by
                  have hsq : r₀ * r₀ = -c.re :=
                    (Real.mul_self_sqrt (abs_nonneg _)).trans (abs_of_neg hneg)
                  field_simp [hr₀.ne']; linarith [hsq], Complex.ofReal_neg, Complex.ofReal_one,
                  neg_smul, one_smul]
              obtain ⟨b₁, hk₁, τ₁, μ₁, hP₁, hUC₁⟩ := exists_hsConjCanonical_of_skewConinvol hC
              have hUC' := isUnitarilyCongruent_smul (r₀ : ℂ) hUC₁
              rw [← hM₁_eq, hsConjCanonical_r_smul hk₁, show (fun i : Fin 0 ↦
                r₀ * Fin.elim0 i) = Fin.elim0 from funext fun i ↦ i.elim0] at hUC'
              exact ⟨0, b₁, hk₁, Fin.elim0, fun j ↦ r₀ * τ₁ j, μ₁,
                ⟨fun i ↦ i.elim0, fun j ↦ mul_pos hr₀ (hP₁.2.1 j), hP₁.2.2⟩, hUC'⟩
            · have hC : IsConinvolutory C := by
                rw [isConinvolutory_iff, hCC, show r₀⁻¹ * r₀⁻¹ * c.re = 1 by
                  have hsq : r₀ * r₀ = c.re :=
                    (Real.mul_self_sqrt (abs_nonneg _)).trans (abs_of_pos hpos)
                  field_simp [hr₀.ne']; linarith [hsq], Complex.ofReal_one, one_smul]
              obtain ⟨a₁, b₁, hk₁, lam₁, τ₁, μ₁, hP₁, hUC₁⟩ :=
                exists_hsConjCanonical_of_coninvol hC
              have hUC' := isUnitarilyCongruent_smul (r₀ : ℂ) hUC₁
              rw [← hM₁_eq, hsConjCanonical_r_smul hk₁] at hUC'
              exact ⟨a₁, b₁, hk₁, fun i ↦ r₀ * lam₁ i, fun j ↦ r₀ * τ₁ j, μ₁,
                ⟨fun i ↦ mul_nonneg hr₀.le (hP₁.1 i), fun j ↦ mul_pos hr₀ (hP₁.2.1 j), hP₁.2.2⟩,
                hUC'⟩
      have hM₂_norm : IsStarNormal (M₂.map (starRingEnd ℂ) * M₂) := by
        rw [show M₂.map (starRingEnd ℂ) * M₂ = (M₂ * M₂.map (starRingEnd ℂ)).map (starRingEnd ℂ)
          from by rw [map_conj_mul, map_conj_map_conj], isStarNormal_map_conj_iff, hM₂_prod]
        exact isStarNormal_diagonal _
      obtain ⟨a₁, b₁, hk₁, lam₁, τ₁, μ₁, hP₁, hUC₁⟩ := hM₁_can
      obtain ⟨a₂, b₂, hk₂, lam₂, τ₂, μ₂, hP₂, hUC₂⟩ := ih k₂ hk₂_lt hM₂_norm
      obtain ⟨n₁, n₂, hn, lam, τ, μ, hP, hUC_merge⟩ :=
        hsConjCanonical_directSum eSplit hk₁ hk₂ hP₁ hP₂
      refine ⟨n₁, n₂, hn, lam, τ, μ, hP, hUC_A₁.trans ?_⟩
      rw [show A₁ = Matrix.reindex eSplit eSplit A₂ from by ext i j; simp [A₂], hA₂_blk]
      exact (isUnitarilyCongruent_reindex_fromBlocks eSplit hUC₁ hUC₂).trans hUC_merge

/-- **Theorem 9 (Horn–Sergeichuk canonical form under unitary
congruence)**: a complex `n × n` matrix `A` has normal `A.map (starRingEnd ℂ) * A` if and only if
`A` is unitarily congruent to `hsConjCanonical hn lam τ μ` with `0 ≤ lam i`, `0 < τ j`, and
`μ j ≠ 1`. -/
theorem isStarNormal_conj_mul_iff_unitarilyCongruent_hsConjCanonical {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    IsStarNormal (A.map (starRingEnd ℂ) * A) ↔
      ∃ (n₁ n₂ : ℕ) (hn : n₁ + 2 * n₂ = n) (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ),
        IsHSConjParams lam τ μ ∧ IsUnitarilyCongruent A (hsConjCanonical hn lam τ μ) :=
  ⟨exists_unitarilyCongruent_hsConjCanonical_of_isStarNormal_mul,
    fun ⟨_, _, hn, _, _, _, _, hUC⟩ ↦
      isStarNormal_conj_mul_of_unitarilyCongruent_hsConjCanonical hn hUC⟩

end NormalConjMulClassification

/-! ### 3. Parameter Swap Symmetry (Theorem 9, lines 824–825) -/

section SwapSymmetry

/-- Explicit unitary matrix `P = !![0, 1; starRingEnd ℂ μ / ‖μ‖, 0]` realizing the `2 × 2` block
swap `(τ, μ) ↔ (τ * ‖μ‖, μ⁻¹)` under unitary congruence for `μ ≠ 0`. -/
noncomputable def hsConjSwapUnitary (μ : ℂ) (hμ : μ ≠ 0) : unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![(0 : ℂ), 1], ![(starRingEnd ℂ μ) / (‖μ‖ : ℂ), 0]], by
    have hn_ne : (‖μ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hμ)
    have hmul : (starRingEnd ℂ μ / (‖μ‖ : ℂ)) * (μ / (‖μ‖ : ℂ)) = 1 := by
      rw [div_mul_div_comm, Complex.conj_mul', ← sq, div_self (pow_ne_zero 2 hn_ne)]
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]; ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, hmul]⟩

/-- Conjugating `hsTwoBlock τ μ` by `hsConjSwapUnitary μ hμ` transforms `(τ, μ)` into
`(τ * ‖μ‖, μ⁻¹)`. -/
theorem hsConjSwapUnitary_mul_hsTwoBlock (τ : ℝ) {μ : ℂ} (hμ : μ ≠ 0) :
    (hsConjSwapUnitary μ hμ : Matrix (Fin 2) (Fin 2) ℂ) * hsTwoBlock τ μ *
        (hsConjSwapUnitary μ hμ : Matrix (Fin 2) (Fin 2) ℂ)ᵀ =
      hsTwoBlock (τ * ‖μ‖) μ⁻¹ := by
  have hn_ne : (‖μ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hμ)
  have h01 : (τ : ℂ) * μ * (starRingEnd ℂ μ / (‖μ‖ : ℂ)) = ((τ * ‖μ‖ : ℝ) : ℂ) := by
    rw [mul_assoc, ← mul_div_assoc, mul_comm μ, Complex.conj_mul', sq,
      mul_div_cancel_right₀ _ hn_ne, Complex.ofReal_mul]
  have h10 : (τ : ℂ) * (starRingEnd ℂ μ / (‖μ‖ : ℂ)) = ((τ * ‖μ‖ : ℝ) : ℂ) * μ⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_pow]; field_simp [hn_ne]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [hsConjSwapUnitary, hsTwoBlock_def, Matrix.mul_apply, Fin.sum_univ_two]
  · simpa [mul_assoc, mul_left_comm, mul_comm] using h01
  · simpa [mul_assoc, mul_left_comm, mul_comm] using h10

/-- **Block-swap unitary congruence symmetry (Theorem 9, lines 824–825)**:
for `μ ≠ 0`, `hsTwoBlock τ μ` is unitarily congruent to `hsTwoBlock (τ * ‖μ‖) μ⁻¹`. -/
theorem hsTwoBlock_isUnitarilyCongruent_inv_norm (τ : ℝ) {μ : ℂ} (hμ : μ ≠ 0) :
    IsUnitarilyCongruent (hsTwoBlock τ μ) (hsTwoBlock (τ * ‖μ‖) μ⁻¹) :=
  IsUnitarilyCongruent.symm ⟨hsConjSwapUnitary μ hμ, (hsConjSwapUnitary_mul_hsTwoBlock τ hμ).symm⟩

/-- **Selective block-swap unitary congruence on `hsConjCanonical`**: replacing any subset of
blocks `{j | swap j}` having `μ j ≠ 0` by `(τ j * ‖μ j‖, (μ j)⁻¹)` preserves unitary congruence
and admissibility `IsHSConjParams`. -/
theorem hsConjCanonical_isUnitarilyCongruent_swap {n₁ n₂ n : ℕ} (hn : n₁ + 2 * n₂ = n)
    (lam : Fin n₁ → ℝ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ)
    (swap : Fin n₂ → Prop) [DecidablePred swap] (hμ_ne : ∀ j, swap j → μ j ≠ 0) :
    let τ' : Fin n₂ → ℝ := fun j ↦ if swap j then τ j * ‖μ j‖ else τ j
    let μ' : Fin n₂ → ℂ := fun j ↦ if swap j then (μ j)⁻¹ else μ j
    IsUnitarilyCongruent (hsConjCanonical hn lam τ μ) (hsConjCanonical hn lam τ' μ') ∧
      (IsHSConjParams lam τ μ → IsHSConjParams lam τ' μ') := by
  intro τ' μ'; let e := hsSquareEquiv n₁ n₂ hn
  let B₂ : Fin n₂ → unitaryGroup (Fin 2) ℂ := fun j ↦
    if hj : swap j then hsConjSwapUnitary (μ j) (hμ_ne j hj) else 1
  let WBlk := fromBlocks (1 : Matrix (Fin n₁) (Fin n₁) ℂ) 0 0
    (blockDiagonal fun j : Fin n₂ ↦ (B₂ j : Matrix (Fin 2) (Fin 2) ℂ))
  have hWBlk_unit : WBlk ∈ unitaryGroup (Fin n₁ ⊕ (Fin 2 × Fin n₂)) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, fromBlocks_conjTranspose,
      fromBlocks_multiply, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp [show (fun j : Fin n₂ ↦ (B₂ j : Matrix (Fin 2) (Fin 2) ℂ) *
        (B₂ j : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) = 1 from funext fun j ↦ unitary_mul_conj _,
      blockDiagonal_one, fromBlocks_one]
  have hblk_conj : (hsConjCanonical hn lam τ' μ').submatrix e e =
      WBlk * hsConjBlock lam τ μ * WBlkᵀ := by
    rw [hsConjCanonical_def, reindex_apply, submatrix_submatrix, Equiv.symm_comp_self,
      submatrix_id_id, hsConjBlock_def, hsConjBlock_def, fromBlocks_transpose,
      fromBlocks_multiply, fromBlocks_multiply, blockDiagonal_transpose]
    simp only [transpose_one, transpose_zero, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, ← blockDiagonal_mul]
    congr 2; funext j; dsimp only [B₂, τ', μ']; split_ifs with hj
    · exact (hsConjSwapUnitary_mul_hsTwoBlock (τ j) (hμ_ne j hj)).symm
    · simp
  refine ⟨(isUnitarilyCongruent_of_submatrix_eq e ⟨⟨WBlk, hWBlk_unit⟩, hblk_conj⟩).symm,
    fun hP ↦ ?_⟩
  obtain ⟨hlam, hτ, hμ⟩ := isHSConjParams_iff.mp hP
  refine isHSConjParams_iff.mpr ⟨hlam, fun j ↦ ?_, fun j ↦ ?_⟩
  · dsimp [τ']; split_ifs with hj
    exacts [mul_pos (hτ j) (norm_pos_iff.mpr (hμ_ne j hj)), hτ j]
  · dsimp [μ']; split_ifs with hj
    exacts [fun hinv ↦ hμ j (by simpa using congrArg Inv.inv hinv), hμ j]

end SwapSymmetry

end Papers.arxiv_1905_11106
