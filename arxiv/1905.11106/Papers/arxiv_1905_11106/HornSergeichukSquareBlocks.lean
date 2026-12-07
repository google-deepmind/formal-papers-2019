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

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Normal
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Horn–Sergeichuk Canonical Form Blocks, Classification, and Uniqueness

Canonical direct-sum carrier (Eq. (2.4)), existence/equivalence proof, and uniqueness up to
block permutation for Theorem 6 (complex square matrices with normal
square), from Heike Faßbender and Martin Halwaß, *"A note on the singular value decomposition of
(skew-)involutory and (skew-)coninvolutory matrices"* (`arXiv:1905.11106v2`), formalized under
standard Lean axioms.

## Main declarations

- **Canonical direct-sum carrier (Eq. (2.4))**:
  `hsTwoBlock`, `hsSquareEquiv`, `hsSquareBlock`, `hsSquareCanonical`, and `IsHSSquareParams`,
  with entrywise `@[simp]` lemmas, `_def` / `_iff` expansions, and algebraic identities for
  squares, Gram products, self-commutators, and entrywise-conjugate products.
- **Characterization and uniqueness (Theorem 6)**:
  `isStarNormal_sq_of_unitarilyHCongruent_hsSquareCanonical`,
  `exists_unitarilyHCongruent_hsSquareCanonical_of_isStarNormal_sq`,
  `isStarNormal_sq_iff_unitarilyHCongruent_hsSquareCanonical`, and
  `hsSquareCanonical_unique_of_isUnitarilyHCongruent`.

## Source correspondence

- `svd_invol_matrices_rev1.tex` (`arXiv:1905.11106v2`), Section 2
  lines 581–592 (Theorem 6 and Eq. (2.4)).
-/

public section

namespace Papers.arxiv_1905_11106

open Matrix
open scoped ComplexOrder InnerProductSpace

section Helpers

private lemma unitary_mul_conj {n : Type*} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 :=
  mem_unitaryGroup_iff.mp U.property

private lemma unitary_conj_mul {n : Type*} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
  mem_unitaryGroup_iff'.mp U.property

private lemma isStarNormal_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ) :
    IsStarNormal (diagonal d) :=
  ⟨by
    rw [Commute, SemiconjBy, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i; exact mul_comm _ _⟩

private lemma isStarNormal_of_isUnitarilyHCongruent {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hAB : IsUnitarilyHCongruent A B) (hB : IsStarNormal B) :
    IsStarNormal A := by
  rcases isUnitarilyHCongruent_iff.mp hAB with ⟨U, rfl⟩
  refine ⟨?_⟩
  have hnorm : Bᴴ * B = B * Bᴴ := by simpa [star_eq_conjTranspose] using hB.star_comm_self.eq
  rw [Commute, SemiconjBy]
  simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  calc (U : Matrix n n ℂ) * (Bᴴ * (U : Matrix n n ℂ)ᴴ) *
        ((U : Matrix n n ℂ) * B * (U : Matrix n n ℂ)ᴴ)
      = (U : Matrix n n ℂ) * Bᴴ * ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
          B * (U : Matrix n n ℂ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n ℂ) * (Bᴴ * B) * (U : Matrix n n ℂ)ᴴ := by
        rw [unitary_conj_mul U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n ℂ) * (B * Bᴴ) * (U : Matrix n n ℂ)ᴴ := by rw [hnorm]
    _ = (U : Matrix n n ℂ) * B * (U : Matrix n n ℂ)ᴴ *
          ((U : Matrix n n ℂ) * (Bᴴ * (U : Matrix n n ℂ)ᴴ)) := by
        calc (U : Matrix n n ℂ) * (B * Bᴴ) * (U : Matrix n n ℂ)ᴴ
            = (U : Matrix n n ℂ) * B * ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
                Bᴴ * (U : Matrix n n ℂ)ᴴ := by
              rw [unitary_conj_mul U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]

private lemma isUnitarilyHCongruent_pow {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hAB : IsUnitarilyHCongruent A B) (k : ℕ) :
    IsUnitarilyHCongruent (A ^ k) (B ^ k) := by
  rcases isUnitarilyHCongruent_iff.mp hAB with ⟨U, rfl⟩
  refine isUnitarilyHCongruent_iff.mpr ⟨U, ?_⟩
  induction k with
  | zero => simp [unitary_mul_conj]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    calc (U : Matrix n n ℂ) * B ^ k * (U : Matrix n n ℂ)ᴴ *
          ((U : Matrix n n ℂ) * B * (U : Matrix n n ℂ)ᴴ)
        = (U : Matrix n n ℂ) * B ^ k * ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
            B * (U : Matrix n n ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix n n ℂ) * (B ^ k * B) * (U : Matrix n n ℂ)ᴴ := by
          rw [unitary_conj_mul U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]

private lemma isUnitarilyHCongruent_reindex {α : Type*} {n : ℕ}
    (e₁ e₂ : α ≃ Fin n) (M : Matrix α α ℂ) :
    IsUnitarilyHCongruent (Matrix.reindex e₁ e₁ M) (Matrix.reindex e₂ e₂ M) := by
  let π : Equiv.Perm (Fin n) := e₁.symm.trans e₂
  let P : unitaryGroup (Fin n) ℂ := ⟨π.permMatrix ℂ, permMatrix_mem_unitary π⟩
  refine isUnitarilyHCongruent_iff.mpr ⟨P, ?_⟩
  ext i j
  have hmul : ((P : Matrix (Fin n) (Fin n) ℂ) * Matrix.reindex e₂ e₂ M *
      (P : Matrix (Fin n) (Fin n) ℂ)ᴴ) i j =
      (Matrix.reindex e₂ e₂ M) (π i) (π j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (π j)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (π i)]
      · simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, conjTranspose_apply,
          Option.mem_def]
      · intro k _ hk
        have hne : π i ≠ k := hk.symm
        simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Option.mem_def, hne]
      · simp
    · intro k _ hk
      have hne : π j ≠ k := hk.symm
      simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, conjTranspose_apply,
        Option.mem_def, hne]
    · simp
  rw [hmul]
  simp [π]

private lemma isUnitarilyHCongruent_reindex_fromBlocks {k₁ k₂ n : ℕ}
    (e : Fin k₁ ⊕ Fin k₂ ≃ Fin n)
    {M₁ N₁ : Matrix (Fin k₁) (Fin k₁) ℂ} {M₂ N₂ : Matrix (Fin k₂) (Fin k₂) ℂ}
    (h₁ : IsUnitarilyHCongruent M₁ N₁) (h₂ : IsUnitarilyHCongruent M₂ N₂) :
    IsUnitarilyHCongruent (Matrix.reindex e e (fromBlocks M₁ 0 0 M₂))
      (Matrix.reindex e e (fromBlocks N₁ 0 0 N₂)) := by
  rcases isUnitarilyHCongruent_iff.mp h₁ with ⟨U₁, rfl⟩
  rcases isUnitarilyHCongruent_iff.mp h₂ with ⟨U₂, rfl⟩
  have hU_mem : Matrix.reindex e e
      (fromBlocks (U₁ : Matrix (Fin k₁) (Fin k₁) ℂ) 0 0
        (U₂ : Matrix (Fin k₂) (Fin k₂) ℂ)) ∈ unitaryGroup (Fin n) ℂ := by
    rw [reindex_apply, submatrix_equiv_mem_unitary, mem_unitaryGroup_iff, star_eq_conjTranspose,
      fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [unitary_mul_conj U₁, unitary_mul_conj U₂, fromBlocks_one]
  refine isUnitarilyHCongruent_iff.mpr ⟨⟨_, hU_mem⟩, ?_⟩
  change Matrix.reindex e e _ = Matrix.reindex e e _ * Matrix.reindex e e _ *
    (Matrix.reindex e e _)ᴴ
  rw [reindex_apply, reindex_apply, reindex_apply, conjTranspose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv, fromBlocks_conjTranspose,
    fromBlocks_multiply, fromBlocks_multiply]
  simp

private lemma multiset_map_eq_of_biunitary_intertwine {α : Type*}
    {m m' : ℕ} (Y : Matrix (Fin m) (Fin m') ℂ)
    (hYYh : Y * Yᴴ = 1) (hYhY : Yᴴ * Y = 1)
    (f : Fin m → α) (g : Fin m' → α)
    (hzero : ∀ i j, f i ≠ g j → Y i j = 0) :
    m = m' ∧ Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val := by
  classical
  have hm_eq : m = m' := by
    have htr := Matrix.trace_mul_comm Y Yᴴ
    rw [hYYh, hYhY, Matrix.trace_one, Matrix.trace_one, Fintype.card_fin, Fintype.card_fin] at htr
    exact Nat.cast_injective htr
  refine ⟨hm_eq, Multiset.ext.mpr fun a ↦ ?_⟩
  let P : Matrix (Fin m) (Fin m) ℂ := diagonal fun i ↦ if f i = a then 1 else 0
  let Q : Matrix (Fin m') (Fin m') ℂ := diagonal fun j ↦ if g j = a then 1 else 0
  have hPQ : P * Y = Y * Q := by
    ext i j
    simp only [P, Q, diagonal_mul, mul_diagonal]
    by_cases hfg : f i = g j
    · rw [hfg]; split_ifs <;> ring
    · rw [hzero i j hfg, mul_zero, zero_mul]
  have htrP : P.trace = Q.trace := by
    calc P.trace = (P * (Y * Yᴴ)).trace := by rw [hYYh, Matrix.mul_one]
      _ = ((Y * Q) * Yᴴ).trace := by rw [← Matrix.mul_assoc, hPQ]
      _ = (Yᴴ * (Y * Q)).trace := Matrix.trace_mul_comm (Y * Q) Yᴴ
      _ = Q.trace := by rw [← Matrix.mul_assoc, hYhY, Matrix.one_mul]
  have hcount {k : ℕ} (h : Fin k → α) :
      (diagonal fun i : Fin k ↦ if h i = a then (1 : ℂ) else 0).trace =
        ((Multiset.count a (Multiset.map h Finset.univ.val) : ℕ) : ℂ) := by
    rw [Matrix.trace_diagonal, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hia : h i = a
    · simp [hia]
    · simp [hia, Ne.symm hia]
  exact Nat.cast_injective ((hcount f).symm.trans (htrP.trans (hcount g)))

end Helpers

/-! ### 1. Canonical Direct-Sum Carrier (Eq. (2.4)) -/

section CanonicalCarrier

/-- Canonical `2 × 2` Horn–Sergeichuk block `τ • [[0, 1], [μ, 0]]` (Eq. (2.4)). -/
def hsTwoBlock (τ : ℝ) (μ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (τ : ℂ) • Matrix.of ![![(0 : ℂ), 1], ![μ, 0]]

/-- Definitional expansion of `hsTwoBlock`. -/
theorem hsTwoBlock_def (τ : ℝ) (μ : ℂ) :
    hsTwoBlock τ μ = (τ : ℂ) • Matrix.of ![![(0 : ℂ), 1], ![μ, 0]] := by rfl

@[simp, grind =] theorem hsTwoBlock_zero_zero (τ : ℝ) (μ : ℂ) :
    hsTwoBlock τ μ 0 0 = 0 := by simp [hsTwoBlock]

@[simp, grind =] theorem hsTwoBlock_zero_one (τ : ℝ) (μ : ℂ) :
    hsTwoBlock τ μ 0 1 = τ := by simp [hsTwoBlock]

@[simp, grind =] theorem hsTwoBlock_one_zero (τ : ℝ) (μ : ℂ) :
    hsTwoBlock τ μ 1 0 = (τ : ℂ) * μ := by simp [hsTwoBlock]

@[simp, grind =] theorem hsTwoBlock_one_one (τ : ℝ) (μ : ℂ) :
    hsTwoBlock τ μ 1 1 = 0 := by simp [hsTwoBlock]

/-- Entrywise formula for `hsTwoBlock τ μ`. -/
theorem hsTwoBlock_apply (τ : ℝ) (μ : ℂ) (r c : Fin 2) :
    hsTwoBlock τ μ r c =
      if r = 0 ∧ c = 1 then (τ : ℂ) else if r = 1 ∧ c = 0 then (τ : ℂ) * μ else 0 := by
  fin_cases r <;> fin_cases c <;> simp

/-- The square of `hsTwoBlock τ μ` is the scalar matrix `(τ ^ 2 * μ) • 1`. -/
theorem hsTwoBlock_sq (τ : ℝ) (μ : ℂ) :
    hsTwoBlock τ μ ^ 2 = ((τ : ℂ) ^ 2 * μ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [sq]
  ext r c
  fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Left Gram product `(hsTwoBlock τ μ)ᴴ * hsTwoBlock τ μ = diag(τ² ‖μ‖², τ²)`. -/
theorem hsTwoBlock_conjTranspose_mul (τ : ℝ) (μ : ℂ) :
    (hsTwoBlock τ μ)ᴴ * hsTwoBlock τ μ =
      diagonal ![((τ ^ 2 * ‖μ‖ ^ 2 : ℝ) : ℂ), ((τ ^ 2 : ℝ) : ℂ)] := by
  have hnorm : (starRingEnd ℂ) μ * μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
  have h00 : (τ : ℂ) * (starRingEnd ℂ) μ * ((τ : ℂ) * μ) = (τ : ℂ) ^ 2 * (‖μ‖ : ℂ) ^ 2 := by
    calc (τ : ℂ) * (starRingEnd ℂ) μ * ((τ : ℂ) * μ)
        = (τ : ℂ) ^ 2 * ((starRingEnd ℂ) μ * μ) := by ring
      _ = (τ : ℂ) ^ 2 * (‖μ‖ : ℂ) ^ 2 := by rw [hnorm, Complex.ofReal_pow]
  ext r c
  fin_cases r <;> fin_cases c
  · simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, h00]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]; ring

/-- Right Gram product `hsTwoBlock τ μ * (hsTwoBlock τ μ)ᴴ = diag(τ², τ² ‖μ‖²)`. -/
theorem hsTwoBlock_mul_conjTranspose (τ : ℝ) (μ : ℂ) :
    hsTwoBlock τ μ * (hsTwoBlock τ μ)ᴴ =
      diagonal ![((τ ^ 2 : ℝ) : ℂ), ((τ ^ 2 * ‖μ‖ ^ 2 : ℝ) : ℂ)] := by
  have hnorm : μ * (starRingEnd ℂ) μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow]
  have h11 : (τ : ℂ) * μ * ((τ : ℂ) * (starRingEnd ℂ) μ) = (τ : ℂ) ^ 2 * (‖μ‖ : ℂ) ^ 2 := by
    calc (τ : ℂ) * μ * ((τ : ℂ) * (starRingEnd ℂ) μ)
        = (τ : ℂ) ^ 2 * (μ * (starRingEnd ℂ) μ) := by ring
      _ = (τ : ℂ) ^ 2 * (‖μ‖ : ℂ) ^ 2 := by rw [hnorm, Complex.ofReal_pow]
  ext r c
  fin_cases r <;> fin_cases c
  · simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, h11]

/-- Self-commutator `H * Hᴴ - Hᴴ * H` of `H = hsTwoBlock τ μ`. -/
theorem hsTwoBlock_selfCommutator (τ : ℝ) (μ : ℂ) :
    hsTwoBlock τ μ * (hsTwoBlock τ μ)ᴴ - (hsTwoBlock τ μ)ᴴ * hsTwoBlock τ μ =
      diagonal ![((τ ^ 2 * (1 - ‖μ‖ ^ 2) : ℝ) : ℂ), ((- (τ ^ 2 * (1 - ‖μ‖ ^ 2)) : ℝ) : ℂ)] := by
  rw [hsTwoBlock_mul_conjTranspose, hsTwoBlock_conjTranspose_mul]
  ext r c
  fin_cases r <;> fin_cases c <;> simp <;> ring

/-- Product `(hsTwoBlock τ μ).map conj * hsTwoBlock τ μ = diag(τ² μ, τ² conj(μ))`. -/
theorem hsTwoBlock_map_conj_mul (τ : ℝ) (μ : ℂ) :
    (hsTwoBlock τ μ).map (starRingEnd ℂ) * hsTwoBlock τ μ =
      diagonal ![(τ : ℂ) ^ 2 * μ, (τ : ℂ) ^ 2 * star μ] := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Product `hsTwoBlock τ μ * (hsTwoBlock τ μ).map conj = diag(τ² conj(μ), τ² μ)`. -/
theorem hsTwoBlock_mul_map_conj (τ : ℝ) (μ : ℂ) :
    hsTwoBlock τ μ * (hsTwoBlock τ μ).map (starRingEnd ℂ) =
      diagonal ![(τ : ℂ) ^ 2 * star μ, (τ : ℂ) ^ 2 * μ] := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Canonical index equivalence `Fin n₁ ⊕ (Fin 2 × Fin n₂) ≃ Fin n` for a direct sum of `n₁`
`1 × 1` blocks and `n₂` `2 × 2` blocks when `n₁ + 2 * n₂ = n`. -/
def hsSquareEquiv (n₁ n₂ : ℕ) {n : ℕ} (hn : n₁ + 2 * n₂ = n) :
    Fin n₁ ⊕ (Fin 2 × Fin n₂) ≃ Fin n :=
  (Equiv.sumCongr (Equiv.refl (Fin n₁)) finProdFinEquiv).trans
    (finSumFinEquiv.trans (finCongr hn))

/-- Definitional expansion of `hsSquareEquiv`. -/
theorem hsSquareEquiv_def (n₁ n₂ : ℕ) {n : ℕ} (hn : n₁ + 2 * n₂ = n) :
    hsSquareEquiv n₁ n₂ hn =
      (Equiv.sumCongr (Equiv.refl (Fin n₁)) finProdFinEquiv).trans
        (finSumFinEquiv.trans (finCongr hn)) := by rfl

@[simp] theorem hsSquareEquiv_inl_val (n₁ n₂ : ℕ) {n : ℕ} (hn : n₁ + 2 * n₂ = n) (i : Fin n₁) :
    (hsSquareEquiv n₁ n₂ hn (Sum.inl i) : ℕ) = i := by
  simp [hsSquareEquiv]

@[simp] theorem hsSquareEquiv_inr_val (n₁ n₂ : ℕ) {n : ℕ} (hn : n₁ + 2 * n₂ = n)
    (r : Fin 2) (j : Fin n₂) :
    (hsSquareEquiv n₁ n₂ hn (Sum.inr (r, j)) : ℕ) = n₁ + n₂ * (r : ℕ) + j := by
  simp [hsSquareEquiv, finProdFinEquiv]; omega

/-- Unreindexed Horn–Sergeichuk direct-sum block matrix
`(diagonal lam) ⊕ blockDiagonal hsTwoBlock` on `Fin n₁ ⊕ (Fin 2 × Fin n₂)`. -/
def hsSquareBlock {n₁ n₂ : ℕ} (lam : Fin n₁ → ℂ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) :
    Matrix (Fin n₁ ⊕ (Fin 2 × Fin n₂)) (Fin n₁ ⊕ (Fin 2 × Fin n₂)) ℂ :=
  fromBlocks (diagonal lam) 0 0 (blockDiagonal fun j : Fin n₂ ↦ hsTwoBlock (τ j) (μ j))

/-- Definitional expansion of `hsSquareBlock`. -/
theorem hsSquareBlock_def {n₁ n₂ : ℕ} (lam : Fin n₁ → ℂ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) :
    hsSquareBlock lam τ μ =
      fromBlocks (diagonal lam) 0 0
        (blockDiagonal fun j : Fin n₂ ↦ hsTwoBlock (τ j) (μ j)) := by rfl

@[simp, grind =] theorem hsSquareBlock_inl_inl {n₁ n₂ : ℕ} (lam : Fin n₁ → ℂ)
    (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) (i i' : Fin n₁) :
    hsSquareBlock lam τ μ (Sum.inl i) (Sum.inl i') = diagonal lam i i' := by rfl

@[simp, grind =] theorem hsSquareBlock_inl_inr {n₁ n₂ : ℕ} (lam : Fin n₁ → ℂ)
    (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) (i : Fin n₁) (p : Fin 2 × Fin n₂) :
    hsSquareBlock lam τ μ (Sum.inl i) (Sum.inr p) = 0 := by rfl

@[simp, grind =] theorem hsSquareBlock_inr_inl {n₁ n₂ : ℕ} (lam : Fin n₁ → ℂ)
    (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) (p : Fin 2 × Fin n₂) (i : Fin n₁) :
    hsSquareBlock lam τ μ (Sum.inr p) (Sum.inl i) = 0 := by rfl

@[simp, grind =] theorem hsSquareBlock_inr_inr {n₁ n₂ : ℕ} (lam : Fin n₁ → ℂ)
    (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) (p q : Fin 2 × Fin n₂) :
    hsSquareBlock lam τ μ (Sum.inr p) (Sum.inr q) =
      blockDiagonal (fun j : Fin n₂ ↦ hsTwoBlock (τ j) (μ j)) p q := by rfl

/-- Canonical Horn–Sergeichuk direct-sum matrix (Eq. (2.4)) on `Fin n` when
`n₁ + 2 * n₂ = n`. -/
def hsSquareCanonical {n₁ n₂ n : ℕ} (hn : n₁ + 2 * n₂ = n) (lam : Fin n₁ → ℂ)
    (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.reindex (hsSquareEquiv n₁ n₂ hn) (hsSquareEquiv n₁ n₂ hn) (hsSquareBlock lam τ μ)

/-- Definitional expansion of `hsSquareCanonical`. -/
theorem hsSquareCanonical_def {n₁ n₂ n : ℕ} (hn : n₁ + 2 * n₂ = n) (lam : Fin n₁ → ℂ)
    (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) :
    hsSquareCanonical hn lam τ μ =
      Matrix.reindex (hsSquareEquiv n₁ n₂ hn) (hsSquareEquiv n₁ n₂ hn)
        (hsSquareBlock lam τ μ) := by rfl

@[simp, grind =] theorem hsSquareCanonical_apply {n₁ n₂ n : ℕ} (hn : n₁ + 2 * n₂ = n)
    (lam : Fin n₁ → ℂ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) (a b : Fin n) :
    hsSquareCanonical hn lam τ μ a b =
      hsSquareBlock lam τ μ ((hsSquareEquiv n₁ n₂ hn).symm a)
        ((hsSquareEquiv n₁ n₂ hn).symm b) := by rfl

/-- Admissibility conditions `0 < τ j` and `‖μ j‖ < 1` on the `2 × 2` blocks of
Eq. (2.4). -/
def IsHSSquareParams {n₂ : ℕ} (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) : Prop :=
  (∀ j, 0 < τ j) ∧ (∀ j, ‖μ j‖ < 1)

/-- Definitional expansion of `IsHSSquareParams`. -/
theorem isHSSquareParams_def {n₂ : ℕ} (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) :
    IsHSSquareParams τ μ = ((∀ j, 0 < τ j) ∧ (∀ j, ‖μ j‖ < 1)) := by rfl

/-- Characterization of `IsHSSquareParams`. -/
@[simp, grind =] theorem isHSSquareParams_iff {n₂ : ℕ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ} :
    IsHSSquareParams τ μ ↔ (∀ j, 0 < τ j) ∧ (∀ j, ‖μ j‖ < 1) := by rfl

/-- The square of `hsSquareBlock lam τ μ` is diagonal with entries `lam i ^ 2` and
`τ j ^ 2 * μ j`. -/
theorem hsSquareBlock_sq {n₁ n₂ : ℕ} (lam : Fin n₁ → ℂ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) :
    hsSquareBlock lam τ μ ^ 2 =
      diagonal (Sum.elim (fun i : Fin n₁ ↦ lam i ^ 2)
        (fun p : Fin 2 × Fin n₂ ↦ (τ p.2 : ℂ) ^ 2 * μ p.2)) := by
  have hdiag1 : diagonal lam ^ 2 = diagonal fun i ↦ lam i ^ 2 := by
    rw [sq, diagonal_mul_diagonal]; congr 1; funext i; rw [sq]
  have hdiag2 : (blockDiagonal fun j : Fin n₂ ↦ hsTwoBlock (τ j) (μ j)) ^ 2 =
      diagonal fun p : Fin 2 × Fin n₂ ↦ (τ p.2 : ℂ) ^ 2 * μ p.2 := by
    rw [← blockDiagonal_pow]
    have hpow : ((fun j : Fin n₂ ↦ hsTwoBlock (τ j) (μ j)) ^ 2) =
        fun j : Fin n₂ ↦ diagonal (fun _ : Fin 2 ↦ (τ j : ℂ) ^ 2 * μ j) := by
      funext j
      rw [Pi.pow_apply, hsTwoBlock_sq, smul_one_eq_diagonal]
    rw [hpow, blockDiagonal_diagonal]
  rw [hsSquareBlock_def, fromBlocks_diagonal_pow, hdiag1, hdiag2, fromBlocks_diagonal]

/-- The square of `hsSquareCanonical hn lam τ μ` is diagonal. -/
theorem hsSquareCanonical_sq {n₁ n₂ n : ℕ} (hn : n₁ + 2 * n₂ = n) (lam : Fin n₁ → ℂ)
    (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) :
    hsSquareCanonical hn lam τ μ ^ 2 =
      diagonal (Sum.elim (fun i : Fin n₁ ↦ lam i ^ 2)
        (fun p : Fin 2 × Fin n₂ ↦ (τ p.2 : ℂ) ^ 2 * μ p.2) ∘
          (hsSquareEquiv n₁ n₂ hn).symm) := by
  let e := hsSquareEquiv n₁ n₂ hn
  have hsq : hsSquareCanonical hn lam τ μ ^ 2 =
      Matrix.reindex e e (hsSquareBlock lam τ μ ^ 2) := by
    rw [hsSquareCanonical_def, sq, sq, reindex_apply, submatrix_mul_equiv]; rfl
  rw [hsq, hsSquareBlock_sq]
  ext a b
  by_cases hab : a = b
  · subst hab; simp [e]
  · simp [hab, e.symm.injective.ne hab]

/-- **Converse of Theorem 6**: any matrix unitarily $H$-congruent to a
direct sum `hsSquareCanonical hn lam τ μ` has normal square `IsStarNormal (A ^ 2)`. -/
theorem isStarNormal_sq_of_unitarilyHCongruent_hsSquareCanonical {n₁ n₂ n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hn : n₁ + 2 * n₂ = n) {lam : Fin n₁ → ℂ}
    {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ}
    (hHC : IsUnitarilyHCongruent A (hsSquareCanonical hn lam τ μ)) :
    IsStarNormal (A ^ 2) := by
  refine isStarNormal_of_isUnitarilyHCongruent (isUnitarilyHCongruent_pow hHC 2) ?_
  rw [hsSquareCanonical_sq]
  exact isStarNormal_diagonal _

end CanonicalCarrier

/-! ### 2. Forward Direction and Equivalence (Theorem 6) -/

section NormalSquareClassification

private lemma unitaryOfOrthonormal_mem {n : ℕ} (v : Fin n → EuclideanSpace ℂ (Fin n))
    (hv : Orthonormal ℂ v) :
    Matrix.of (fun i j : Fin n ↦ (v j).ofLp i) ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext j k
  rw [star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.mp hv j k]
  simp [conjTranspose_apply, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, mul_comm]

private def unitaryOfOrthonormal {n : ℕ} (v : Fin n → EuclideanSpace ℂ (Fin n))
    (hv : Orthonormal ℂ v) : unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.of fun i j ↦ (v j).ofLp i, unitaryOfOrthonormal_mem v hv⟩

private lemma unitaryOfOrthonormal_col {n : ℕ} (v : Fin n → EuclideanSpace ℂ (Fin n))
    (hv : Orthonormal ℂ v) (j : Fin n) :
    (unitaryOfOrthonormal v hv : Matrix (Fin n) (Fin n) ℂ).col j = (v j).ofLp := rfl

private lemma orthonormal_cols_of_unitary {n m : ℕ} (U : unitaryGroup (Fin n) ℂ)
    (f : Fin m → Fin n) (hf : Function.Injective f) :
    Orthonormal ℂ (fun j : Fin m ↦ WithLp.toLp 2 ((U : Matrix (Fin n) (Fin n) ℂ).col (f j))) := by
  rw [orthonormal_iff_ite]; intro i j
  simp only [← hf.eq_iff, ← Matrix.one_apply (α := ℂ), ← unitary_conj_mul U, Matrix.mul_apply,
    PiLp.inner_apply, conjTranspose_apply, col_apply, RCLike.inner_apply, RCLike.star_def,
    mul_comm]

private lemma filter_antitone_mem_iff {n : ℕ} {S : Finset (Fin n)}
    (hdown : ∀ i j : Fin n, i ≤ j → j ∈ S → i ∈ S) (i : Fin n) :
    i ∈ S ↔ (i : ℕ) < S.card := by
  refine ⟨fun hi ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hge; rw [not_lt] at hge
    have hcard := Finset.card_le_card (fun j hj ↦ hdown j i (Finset.mem_Iic.mp hj) hi)
    have hic := Fin.card_Iic i; omega
  · by_contra hni
    have hcard := Finset.card_le_card (s := S) (t := Finset.Iio i) fun j hj ↦
      Finset.mem_Iio.mpr <| by by_contra hge; exact hni (hdown i j (not_lt.mp hge) hj)
    rw [Fin.card_Iio] at hcard; omega

private def hsMergeEquiv (a₁ b₁ a₂ b₂ : ℕ) :
    (Fin a₁ ⊕ (Fin 2 × Fin b₁)) ⊕ (Fin a₂ ⊕ (Fin 2 × Fin b₂)) ≃
      Fin (a₁ + a₂) ⊕ (Fin 2 × Fin (b₁ + b₂)) where
  toFun
    | Sum.inl (Sum.inl i₁) => Sum.inl (finSumFinEquiv (Sum.inl i₁))
    | Sum.inl (Sum.inr (r, j₁)) => Sum.inr (r, finSumFinEquiv (Sum.inl j₁))
    | Sum.inr (Sum.inl i₂) => Sum.inl (finSumFinEquiv (Sum.inr i₂))
    | Sum.inr (Sum.inr (r, j₂)) => Sum.inr (r, finSumFinEquiv (Sum.inr j₂))
  invFun
    | Sum.inl x => match finSumFinEquiv.symm x with
      | Sum.inl i₁ => Sum.inl (Sum.inl i₁)
      | Sum.inr i₂ => Sum.inr (Sum.inl i₂)
    | Sum.inr (r, y) => match finSumFinEquiv.symm y with
      | Sum.inl j₁ => Sum.inl (Sum.inr (r, j₁))
      | Sum.inr j₂ => Sum.inr (Sum.inr (r, j₂))
  left_inv z := by
    rcases z with (i₁ | ⟨r, j₁⟩) | (i₂ | ⟨r, j₂⟩) <;> simp
  right_inv w := by
    rcases w with x | ⟨r, y⟩
    · cases hx : finSumFinEquiv.symm x <;>
        simpa [hx] using finSumFinEquiv.apply_symm_apply x
    · cases hy : finSumFinEquiv.symm y <;>
        simpa [hy] using congrArg (fun t ↦ (Sum.inr (r, t) :
          Fin (a₁ + a₂) ⊕ (Fin 2 × Fin (b₁ + b₂)))) (finSumFinEquiv.apply_symm_apply y)

private lemma hsSquareCanonical_directSum {k₁ k₂ n a₁ b₁ a₂ b₂ : ℕ}
    (eSplit : Fin k₁ ⊕ Fin k₂ ≃ Fin n)
    (hk₁ : a₁ + 2 * b₁ = k₁) (hk₂ : a₂ + 2 * b₂ = k₂)
    {lam₁ : Fin a₁ → ℂ} {τ₁ : Fin b₁ → ℝ} {μ₁ : Fin b₁ → ℂ}
    {lam₂ : Fin a₂ → ℂ} {τ₂ : Fin b₂ → ℝ} {μ₂ : Fin b₂ → ℂ}
    (hP₁ : IsHSSquareParams τ₁ μ₁) (hP₂ : IsHSSquareParams τ₂ μ₂) :
    ∃ (n₁ n₂ : ℕ) (hn : n₁ + 2 * n₂ = n) (lam : Fin n₁ → ℂ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ),
      IsHSSquareParams τ μ ∧
        IsUnitarilyHCongruent
          (Matrix.reindex eSplit eSplit
            (fromBlocks (hsSquareCanonical hk₁ lam₁ τ₁ μ₁) 0 0
              (hsSquareCanonical hk₂ lam₂ τ₂ μ₂)))
          (hsSquareCanonical hn lam τ μ) := by
  have hk : k₁ + k₂ = n := by
    simpa [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr eSplit
  have hn : (a₁ + a₂) + 2 * (b₁ + b₂) = n := by omega
  let lam : Fin (a₁ + a₂) → ℂ := Sum.elim lam₁ lam₂ ∘ finSumFinEquiv.symm
  let τ : Fin (b₁ + b₂) → ℝ := Sum.elim τ₁ τ₂ ∘ finSumFinEquiv.symm
  let μ : Fin (b₁ + b₂) → ℂ := Sum.elim μ₁ μ₂ ∘ finSumFinEquiv.symm
  have hP : IsHSSquareParams τ μ := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;>
      (dsimp [τ, μ]; rcases finSumFinEquiv.symm j with j₁ | j₂)
    · exact hP₁.1 j₁
    · exact hP₂.1 j₂
    · exact hP₁.2 j₁
    · exact hP₂.2 j₂
  let e₁ := hsSquareEquiv a₁ b₁ hk₁
  let e₂ := hsSquareEquiv a₂ b₂ hk₂
  let eLeft : (Fin a₁ ⊕ (Fin 2 × Fin b₁)) ⊕ (Fin a₂ ⊕ (Fin 2 × Fin b₂)) ≃ Fin n :=
    (Equiv.sumCongr e₁ e₂).trans eSplit
  have hrew : Matrix.reindex eSplit eSplit
      (fromBlocks (hsSquareCanonical hk₁ lam₁ τ₁ μ₁) 0 0
        (hsSquareCanonical hk₂ lam₂ τ₂ μ₂)) =
      Matrix.reindex eLeft eLeft
        (fromBlocks (hsSquareBlock lam₁ τ₁ μ₁) 0 0 (hsSquareBlock lam₂ τ₂ μ₂)) := by
    ext x y
    rcases hx : eSplit.symm x with x₁ | x₂ <;> rcases hy : eSplit.symm y with y₁ | y₂ <;>
      simp [eLeft, e₁, e₂, hsSquareCanonical_def, hx, hy]
  let eM := hsMergeEquiv a₁ b₁ a₂ b₂
  have hblk : fromBlocks (hsSquareBlock lam₁ τ₁ μ₁) 0 0 (hsSquareBlock lam₂ τ₂ μ₂) =
      Matrix.reindex eM.symm eM.symm (hsSquareBlock lam τ μ) := by
    ext x y
    rcases x with (i₁ | ⟨r₁, j₁⟩) | (i₂ | ⟨r₂, j₂⟩) <;>
      rcases y with (i₁' | ⟨r₁', j₁'⟩) | (i₂' | ⟨r₂', j₂'⟩) <;>
      simp [eM, hsMergeEquiv, lam, τ, μ, diagonal_apply, blockDiagonal_apply] <;>
      (intro h; have hval := congrArg Fin.val h; simp at hval; omega)
  refine ⟨a₁ + a₂, b₁ + b₂, hn, lam, τ, μ, hP, ?_⟩
  rw [hrew, hblk, hsSquareCanonical_def]
  have hcomp : Matrix.reindex eLeft eLeft
      (Matrix.reindex eM.symm eM.symm (hsSquareBlock lam τ μ)) =
      Matrix.reindex (eM.symm.trans eLeft) (eM.symm.trans eLeft) (hsSquareBlock lam τ μ) := by
    ext x y; simp
  rw [hcomp]
  exact isUnitarilyHCongruent_reindex (eM.symm.trans eLeft)
    (hsSquareEquiv (a₁ + a₂) (b₁ + b₂) hn) _

private def hsInvolZeroPairsEquiv (ν δ η : ℕ) :
    Fin (δ + η) ⊕ (Fin 2 × Fin ν) ≃
      Fin ν ⊕ Fin 0 ⊕ Fin δ ⊕ Fin ν ⊕ Fin 0 ⊕ Fin η where
  toFun
    | Sum.inl x => match finSumFinEquiv.symm x with
      | Sum.inl i => Sum.inr (Sum.inr (Sum.inl i))
      | Sum.inr i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
    | Sum.inr (r, j) =>
        if r = 0 then Sum.inl j else Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
  invFun
    | Sum.inl j => Sum.inr (0, j)
    | Sum.inr (Sum.inl z) => z.elim0
    | Sum.inr (Sum.inr (Sum.inl i)) => Sum.inl (finSumFinEquiv (Sum.inl i))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => Sum.inr (1, j)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl z)))) => z.elim0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => Sum.inl (finSumFinEquiv (Sum.inr i))
  left_inv z := by
    rcases z with x | ⟨r, j⟩
    · cases hx : finSumFinEquiv.symm x <;>
        simpa [hx] using congrArg (Sum.inl : Fin (δ + η) → Fin (δ + η) ⊕ (Fin 2 × Fin ν))
          (finSumFinEquiv.apply_symm_apply x)
    · fin_cases r <;> simp
  right_inv w := by
    rcases w with j | z | i | j | z | i
    · rfl
    · exact z.elim0
    · simp
    · rfl
    · exact z.elim0
    · simp

private lemma exists_hsSquareCanonical_of_sq_eq_smul_one_ne_zero {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℂ} {c : ℂ} (hc : c ≠ 0)
    (hM : M ^ 2 = c • (1 : Matrix (Fin m) (Fin m) ℂ)) :
    ∃ (n₁ n₂ : ℕ) (hn : n₁ + 2 * n₂ = m) (lam : Fin n₁ → ℂ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ),
      IsHSSquareParams τ μ ∧ IsUnitarilyHCongruent M (hsSquareCanonical hn lam τ μ) := by
  let r : ℝ := Real.sqrt ‖c‖
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (norm_pos_iff.mpr hc)
  let u : ℂ := Complex.exp (((c.arg / 2 : ℝ) : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I (c.arg / 2)
  have hu_star_mul : star u * u = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hu_norm, Complex.ofReal_one, one_pow]
  have hu_mul_star : u * star u = 1 := mul_comm (star u) u ▸ hu_star_mul
  let s : ℂ := (r : ℂ) * u
  have hs_sq : s ^ 2 = c := by
    have hr_sq : ((r : ℂ) ^ 2) = (‖c‖ : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg c)]
    have hu_sq : u ^ 2 = Complex.exp ((c.arg : ℂ) * Complex.I) := by
      rw [sq, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc s ^ 2 = (r : ℂ) ^ 2 * u ^ 2 := by ring
      _ = (‖c‖ : ℂ) * Complex.exp ((c.arg : ℂ) * Complex.I) := by rw [hr_sq, hu_sq]
      _ = c := Complex.norm_mul_exp_arg_mul_I c
  have hs_ne : s ≠ 0 := by
    intro hs0; rw [hs0, zero_pow two_ne_zero] at hs_sq; exact hc hs_sq.symm
  let C : Matrix (Fin m) (Fin m) ℂ := s⁻¹ • M
  have hC : IsInvolutory C := by
    rw [isInvolutory_iff, smul_pow, hM, smul_smul, inv_pow, hs_sq, inv_mul_cancel₀ hc, one_smul]
  have hM_eq : M = s • C := by rw [smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
  obtain ⟨δ, η, hdim, σ, ε₁, ε₂, _, V, _, _, hσ_gt, _, _, _, _, _, _, hC_TS, _⟩ :=
    exists_involutory_canonical_svd_with_pairs hC 0 (Nat.zero_le _)
  let ν := (Finset.univ.filter fun i : Fin m ↦ 1 < (toEuclideanLin C).singularValues i).card
  have hn : (δ + η) + 2 * ν = m := by omega
  have hHC1 : IsUnitarilyHCongruent M (s • involTSigma ν 0 δ η hdim σ ε₁ ε₂) := by
    refine isUnitarilyHCongruent_iff.mpr ⟨V, ?_⟩
    rw [hM_eq, hC_TS, Matrix.mul_smul, Matrix.smul_mul]
  let eInv := hsInvolZeroPairsEquiv ν δ η
  let eSix := involBlockEquiv ν 0 δ η hdim
  let lam : Fin (δ + η) → ℂ := fun x ↦
    match finSumFinEquiv.symm x with
    | Sum.inl i => s * (ε₁ i : ℂ)
    | Sum.inr i => s * (ε₂ i : ℂ)
  let rawTwo : Fin ν → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦
    s • Matrix.of ![![(0 : ℂ), (((σ j)⁻¹ : ℝ) : ℂ)], ![(σ j : ℂ), 0]]
  let hsw1 (j : Fin ν) : involSwapPerm ν 0 δ η (Sum.inl j) =
      Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) := rfl
  let hsw3 (i : Fin δ) : involSwapPerm ν 0 δ η (Sum.inr (Sum.inr (Sum.inl i))) =
      Sum.inr (Sum.inr (Sum.inl i)) := rfl
  let hsw4 (j : Fin ν) : involSwapPerm ν 0 δ η (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) =
      Sum.inl j := rfl
  let hsw6 (i : Fin η) :
      involSwapPerm ν 0 δ η (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) := rfl
  let hsg1 (j : Fin ν) : involSignVec (ν := ν) (μ := 0) ε₁ ε₂ (Sum.inl j) = 1 := rfl
  let hsg3 (i : Fin δ) :
      involSignVec (ν := ν) (μ := 0) ε₁ ε₂ (Sum.inr (Sum.inr (Sum.inl i))) = ε₁ i := rfl
  let hsg4 (j : Fin ν) :
      involSignVec (ν := ν) (μ := 0) ε₁ ε₂ (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) = 1 := rfl
  let hsg6 (i : Fin η) :
      involSignVec (ν := ν) (μ := 0) ε₁ ε₂
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) = ε₂ i := rfl
  let hsv1 (j : Fin ν) : involSigmaVec (μ := 0) (δ := δ) (η := η) σ (Sum.inl j) = σ j := rfl
  let hsv3 (i : Fin δ) :
      involSigmaVec (μ := 0) (δ := δ) (η := η) σ (Sum.inr (Sum.inr (Sum.inl i))) = 1 := rfl
  let hsv4 (j : Fin ν) :
      involSigmaVec (μ := 0) (δ := δ) (η := η) σ (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) =
        (σ j)⁻¹ := rfl
  let hsv6 (i : Fin η) :
      involSigmaVec (μ := 0) (δ := δ) (η := η) σ
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) = 1 := rfl
  have hblk_raw : s • involTSigma ν 0 δ η hdim σ ε₁ ε₂ =
      Matrix.reindex (eInv.trans eSix) (eInv.trans eSix)
        (fromBlocks (diagonal lam) 0 0 (blockDiagonal rawTwo)) := by
    have hpull : ∀ x y : Fin (δ + η) ⊕ (Fin 2 × Fin ν),
        (s • involTSigma ν 0 δ η hdim σ ε₁ ε₂) (eSix (eInv x)) (eSix (eInv y)) =
          fromBlocks (diagonal lam) 0 0 (blockDiagonal rawTwo) x y := by
      intro x y
      rw [Matrix.smul_apply, smul_eq_mul, involTSigma_def, involSigma_def, mul_diagonal,
        involT_def, involTReal_def, map_apply, reindex_apply, submatrix_apply]
      have hsymm (z : _) : eSix.symm (eSix z) = z := eSix.symm_apply_apply z
      rw [hsymm, hsymm]
      change s * ((((if involSwapPerm ν 0 δ η (eInv x) = eInv y then
        involSignVec ε₁ ε₂ (eInv x) else 0 : ℝ) : ℂ) *
        (involSigmaVec σ (eInv y) : ℂ))) =
        fromBlocks (diagonal lam) 0 0 (blockDiagonal rawTwo) x y
      have hfin2 (r : Fin 2) : r = 0 ∨ r = 1 := by
        fin_cases r <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases x with x₁ | ⟨rx, jx⟩ <;> rcases y with y₁ | ⟨ry, jy⟩
      · cases hx : finSumFinEquiv.symm x₁ with
        | inl i₁ =>
          cases hy : finSumFinEquiv.symm y₁ with
          | inl i₂ =>
            have heq : x₁ = y₁ ↔ i₁ = i₂ := by
              rw [← finSumFinEquiv.symm.injective.eq_iff, hx, hy, Sum.inl.injEq]
            have heInv_x : eInv (Sum.inl x₁) = Sum.inr (Sum.inr (Sum.inl i₁)) := by
              simp [eInv, hsInvolZeroPairsEquiv, hx]
            have heInv_y : eInv (Sum.inl y₁) = Sum.inr (Sum.inr (Sum.inl i₂)) := by
              simp [eInv, hsInvolZeroPairsEquiv, hy]
            rw [heInv_x, heInv_y, hsw3, hsg3, hsv3]
            by_cases hij : i₁ = i₂
            · subst hij; simp [lam, heq.mpr rfl, hy]
            · simp [hij, lam, heq]
          | inr i₂ =>
            have hne : x₁ ≠ y₁ := fun h ↦ by
              have hbad := hx.symm.trans (h ▸ hy); cases hbad
            have heInv_x : eInv (Sum.inl x₁) = Sum.inr (Sum.inr (Sum.inl i₁)) := by
              simp [eInv, hsInvolZeroPairsEquiv, hx]
            have heInv_y : eInv (Sum.inl y₁) =
                Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i₂)))) := by
              simp [eInv, hsInvolZeroPairsEquiv, hy]
            rw [heInv_x, heInv_y, hsw3]
            simp [hne]
        | inr i₁ =>
          cases hy : finSumFinEquiv.symm y₁ with
          | inl i₂ =>
            have hne : x₁ ≠ y₁ := fun h ↦ by
              have hbad := hx.symm.trans (h ▸ hy); cases hbad
            have heInv_x : eInv (Sum.inl x₁) =
                Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i₁)))) := by
              simp [eInv, hsInvolZeroPairsEquiv, hx]
            have heInv_y : eInv (Sum.inl y₁) = Sum.inr (Sum.inr (Sum.inl i₂)) := by
              simp [eInv, hsInvolZeroPairsEquiv, hy]
            rw [heInv_x, heInv_y, hsw6]
            simp [hne]
          | inr i₂ =>
            have heq : x₁ = y₁ ↔ i₁ = i₂ := by
              rw [← finSumFinEquiv.symm.injective.eq_iff, hx, hy, Sum.inr.injEq]
            have heInv_x : eInv (Sum.inl x₁) =
                Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i₁)))) := by
              simp [eInv, hsInvolZeroPairsEquiv, hx]
            have heInv_y : eInv (Sum.inl y₁) =
                Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i₂)))) := by
              simp [eInv, hsInvolZeroPairsEquiv, hy]
            rw [heInv_x, heInv_y, hsw6, hsg6, hsv6]
            by_cases hij : i₁ = i₂
            · subst hij; simp [lam, heq.mpr rfl, hy]
            · simp [hij, lam, heq]
      · cases hx : finSumFinEquiv.symm x₁ with
        | inl i₁ =>
          have heInv_x : eInv (Sum.inl x₁) = Sum.inr (Sum.inr (Sum.inl i₁)) := by
            simp [eInv, hsInvolZeroPairsEquiv, hx]
          rw [heInv_x, hsw3]
          rcases hfin2 ry with rfl | rfl <;> simp [eInv, hsInvolZeroPairsEquiv]
        | inr i₁ =>
          have heInv_x : eInv (Sum.inl x₁) =
              Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i₁)))) := by
            simp [eInv, hsInvolZeroPairsEquiv, hx]
          rw [heInv_x, hsw6]
          rcases hfin2 ry with rfl | rfl <;> simp [eInv, hsInvolZeroPairsEquiv]
      · rcases hfin2 rx with rfl | rfl <;> cases hy : finSumFinEquiv.symm y₁ with
        | inl i₂ =>
          have heInv_y : eInv (Sum.inl y₁) = Sum.inr (Sum.inr (Sum.inl i₂)) := by
            simp [eInv, hsInvolZeroPairsEquiv, hy]
          first
          | (have heInv_x : eInv (Sum.inr (0, jx)) = Sum.inl jx := by
                simp [eInv, hsInvolZeroPairsEquiv]
             rw [heInv_x, heInv_y, hsw1]; simp)
          | (have heInv_x : eInv (Sum.inr (1, jx)) =
                Sum.inr (Sum.inr (Sum.inr (Sum.inl jx))) := by
                simp [eInv, hsInvolZeroPairsEquiv]
             rw [heInv_x, heInv_y, hsw4]; simp)
        | inr i₂ =>
          have heInv_y : eInv (Sum.inl y₁) =
              Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i₂)))) := by
            simp [eInv, hsInvolZeroPairsEquiv, hy]
          first
          | (have heInv_x : eInv (Sum.inr (0, jx)) = Sum.inl jx := by
                simp [eInv, hsInvolZeroPairsEquiv]
             rw [heInv_x, heInv_y, hsw1]; simp)
          | (have heInv_x : eInv (Sum.inr (1, jx)) =
                Sum.inr (Sum.inr (Sum.inr (Sum.inl jx))) := by
                simp [eInv, hsInvolZeroPairsEquiv]
             rw [heInv_x, heInv_y, hsw4]; simp)
      · rcases hfin2 rx with rfl | rfl <;> rcases hfin2 ry with rfl | rfl
        · have hx0 : eInv (Sum.inr (0, jx)) = Sum.inl jx := by simp [eInv, hsInvolZeroPairsEquiv]
          have hy0 : eInv (Sum.inr (0, jy)) = Sum.inl jy := by simp [eInv, hsInvolZeroPairsEquiv]
          rw [hx0, hy0, hsw1]; by_cases hj : jx = jy <;> simp [blockDiagonal_apply, rawTwo, hj]
        · have hx0 : eInv (Sum.inr (0, jx)) = Sum.inl jx := by simp [eInv, hsInvolZeroPairsEquiv]
          have hy1 : eInv (Sum.inr (1, jy)) = Sum.inr (Sum.inr (Sum.inr (Sum.inl jy))) := by
            simp [eInv, hsInvolZeroPairsEquiv]
          rw [hx0, hy1, hsw1, hsg1, hsv4]
          by_cases hj : jx = jy <;> simp [blockDiagonal_apply, rawTwo, hj]
        · have hx1 : eInv (Sum.inr (1, jx)) = Sum.inr (Sum.inr (Sum.inr (Sum.inl jx))) := by
            simp [eInv, hsInvolZeroPairsEquiv]
          have hy0 : eInv (Sum.inr (0, jy)) = Sum.inl jy := by simp [eInv, hsInvolZeroPairsEquiv]
          rw [hx1, hy0, hsw4, hsg4, hsv1]
          by_cases hj : jx = jy <;> simp [blockDiagonal_apply, rawTwo, hj]
        · have hx1 : eInv (Sum.inr (1, jx)) = Sum.inr (Sum.inr (Sum.inr (Sum.inl jx))) := by
            simp [eInv, hsInvolZeroPairsEquiv]
          have hy1 : eInv (Sum.inr (1, jy)) = Sum.inr (Sum.inr (Sum.inr (Sum.inl jy))) := by
            simp [eInv, hsInvolZeroPairsEquiv]
          rw [hx1, hy1, hsw4]; by_cases hj : jx = jy <;> simp [blockDiagonal_apply, rawTwo, hj]
    ext a b
    obtain ⟨x, rfl⟩ := (eInv.trans eSix).surjective a
    obtain ⟨y, rfl⟩ := (eInv.trans eSix).surjective b
    simpa using hpull x y
  let τ : Fin ν → ℝ := fun j ↦ r * σ j
  let μ : Fin ν → ℂ := fun j ↦ u ^ 2 * ((σ j : ℂ) ^ 2)⁻¹
  have hP : IsHSSquareParams τ μ := by
    refine ⟨fun j ↦ mul_pos hr_pos (lt_trans zero_lt_one (hσ_gt j)), fun j ↦ ?_⟩
    have hgt : 1 < σ j ^ 2 := by have := hσ_gt j; nlinarith
    calc ‖μ j‖ = ‖u‖ ^ 2 * ‖((σ j : ℂ) ^ 2)⁻¹‖ := by simp [μ]
      _ = (σ j ^ 2)⁻¹ := by
          rw [hu_norm, one_pow, one_mul, norm_inv, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg (lt_trans zero_lt_one (hσ_gt j)).le]
      _ < 1 := inv_lt_one_of_one_lt₀ hgt
  have hu_mul_conj : u * (starRingEnd ℂ) u = 1 := by simpa [Complex.star_def] using hu_mul_star
  let W₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(0 : ℂ), 1], ![u, 0]]
  have hW₂_unit : W₂ * W₂ᴴ = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [W₂, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, hu_mul_conj]
  have hW₂_conj (j : Fin ν) : W₂ * hsTwoBlock (τ j) (μ j) * W₂ᴴ = rawTwo j := by
    have hσ_ne : (σ j : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (lt_trans zero_lt_one (hσ_gt j)).ne'
    have hWL : W₂ * hsTwoBlock (τ j) (μ j) =
        Matrix.of ![![(τ j : ℂ) * μ j, 0], ![0, u * (τ j : ℂ)]] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [W₂, Matrix.mul_apply, Fin.sum_univ_two]
    have hσ_inv : (σ j : ℂ) * ((σ j : ℂ) ^ 2)⁻¹ = (σ j : ℂ)⁻¹ := by
      rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hσ_ne, one_mul]
    rw [hWL]
    ext a b; revert a b
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · simp [W₂, rawTwo, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [W₂, rawTwo, τ, μ, s, conjTranspose_apply, of_apply,
        cons_val_zero, cons_val_one, Complex.ofReal_mul, Complex.ofReal_inv, Complex.star_def,
        map_zero, mul_zero, add_zero]
      calc (r : ℂ) * (σ j : ℂ) * (u ^ 2 * ((σ j : ℂ) ^ 2)⁻¹) * (starRingEnd ℂ) u
          = (r : ℂ) * (u * (u * (starRingEnd ℂ) u)) * ((σ j : ℂ) * ((σ j : ℂ) ^ 2)⁻¹) := by ring
        _ = (r : ℂ) * u * (σ j : ℂ)⁻¹ := by rw [hu_mul_conj, mul_one, hσ_inv]
    · simp [W₂, rawTwo, τ, s, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
      ring
    · simp [W₂, rawTwo, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  let eOut := eInv.trans eSix
  have hUblk_mem : Matrix.reindex eOut eOut
      (fromBlocks (1 : Matrix (Fin (δ + η)) (Fin (δ + η)) ℂ) 0 0
        (blockDiagonal fun _ : Fin ν ↦ W₂)) ∈ unitaryGroup (Fin m) ℂ := by
    rw [reindex_apply, submatrix_equiv_mem_unitary, mem_unitaryGroup_iff, star_eq_conjTranspose,
      fromBlocks_conjTranspose, fromBlocks_multiply, blockDiagonal_conjTranspose,
      ← blockDiagonal_mul]
    have hbd1 : (blockDiagonal fun _ : Fin ν ↦ W₂ * W₂ᴴ) = 1 := by
      simp_rw [hW₂_unit]; exact blockDiagonal_one
    simp [hbd1, fromBlocks_one]
  have hHC2 : IsUnitarilyHCongruent (s • involTSigma ν 0 δ η hdim σ ε₁ ε₂)
      (Matrix.reindex eOut eOut (hsSquareBlock lam τ μ)) := by
    refine isUnitarilyHCongruent_iff.mpr ⟨⟨_, hUblk_mem⟩, ?_⟩
    rw [hblk_raw]
    change Matrix.reindex eOut eOut _ =
      Matrix.reindex eOut eOut _ * Matrix.reindex eOut eOut _ * (Matrix.reindex eOut eOut _)ᴴ
    rw [reindex_apply, reindex_apply, reindex_apply, conjTranspose_submatrix,
      submatrix_mul_equiv, submatrix_mul_equiv, hsSquareBlock_def, fromBlocks_conjTranspose,
      fromBlocks_multiply, fromBlocks_multiply]
    simp only [conjTranspose_one, conjTranspose_zero, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_mul]
    simp_rw [hW₂_conj]
  have hHC3 : IsUnitarilyHCongruent (Matrix.reindex eOut eOut (hsSquareBlock lam τ μ))
      (hsSquareCanonical hn lam τ μ) := by
    rw [hsSquareCanonical_def]
    exact isUnitarilyHCongruent_reindex eOut (hsSquareEquiv (δ + η) ν hn) _
  exact ⟨δ + η, ν, hn, lam, τ, μ, hP, hHC1.trans (hHC2.trans hHC3)⟩

private lemma exists_hsSquareCanonical_of_sq_eq_zero {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℂ} (hM : M ^ 2 = 0) :
    ∃ (n₁ n₂ : ℕ) (hn : n₁ + 2 * n₂ = m) (lam : Fin n₁ → ℂ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ),
      IsHSSquareParams τ μ ∧ IsUnitarilyHCongruent M (hsSquareCanonical hn lam τ μ) := by
  classical
  obtain ⟨U, V, σ, hσ, hanti, hsvd⟩ := exists_ordered_svd M
  let Spos : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 0 < σ i
  let r := Spos.card
  have hpos_iff (i : Fin m) : 0 < σ i ↔ (i : ℕ) < r := by
    have hdown : ∀ a b : Fin m, a ≤ b → b ∈ Spos → a ∈ Spos := fun a b hab hb ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_lt_of_le (Finset.mem_filter.mp hb).2 (hanti hab)⟩
    simpa [Spos, r] using filter_antitone_mem_iff hdown i
  have hzero_of_ge {i : Fin m} (hi : r ≤ (i : ℕ)) : σ i = 0 :=
    le_antisymm (not_lt.mp (mt (hpos_iff i).mp (not_lt.mpr hi))) (hσ i)
  have hr_le : r ≤ m := (Finset.card_le_univ Spos).trans_eq (Fintype.card_fin m)
  let ι : Fin r → Fin m := fun j ↦ ⟨j, lt_of_lt_of_le j.isLt hr_le⟩
  have hι_inj : Function.Injective ι := fun i j hij ↦ Fin.ext (Fin.mk.inj hij)
  let D : Matrix (Fin m) (Fin m) ℂ := diagonal fun i ↦ (σ i : ℂ)
  have hDVD : D * ((V : Matrix (Fin m) (Fin m) ℂ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ)) * D = 0 := by
    have hMM : M * M = 0 := by simpa [sq] using hM
    have h1 := congrArg (fun X ↦ (U : Matrix (Fin m) (Fin m) ℂ)ᴴ * X *
      (V : Matrix (Fin m) (Fin m) ℂ)) hMM
    rw [Matrix.mul_zero, Matrix.zero_mul] at h1
    rw [hsvd] at h1
    calc D * ((V : Matrix (Fin m) (Fin m) ℂ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ)) * D
        = ((U : Matrix (Fin m) (Fin m) ℂ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ)) * D *
            ((V : Matrix (Fin m) (Fin m) ℂ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ)) * D *
            ((V : Matrix (Fin m) (Fin m) ℂ)ᴴ * (V : Matrix (Fin m) (Fin m) ℂ)) := by
          rw [unitary_conj_mul U, unitary_conj_mul V, Matrix.one_mul, Matrix.mul_one]
      _ = (U : Matrix (Fin m) (Fin m) ℂ)ᴴ *
            (((U : Matrix (Fin m) (Fin m) ℂ) * D * (V : Matrix (Fin m) (Fin m) ℂ)ᴴ) *
              ((U : Matrix (Fin m) (Fin m) ℂ) * D * (V : Matrix (Fin m) (Fin m) ℂ)ᴴ)) *
            (V : Matrix (Fin m) (Fin m) ℂ) := by simp only [Matrix.mul_assoc]
      _ = 0 := h1
  let uVec : Fin r → EuclideanSpace ℂ (Fin m) :=
    fun j ↦ WithLp.toLp 2 ((U : Matrix (Fin m) (Fin m) ℂ).col (ι j))
  let vVec : Fin r → EuclideanSpace ℂ (Fin m) :=
    fun j ↦ WithLp.toLp 2 ((V : Matrix (Fin m) (Fin m) ℂ).col (ι j))
  have hu_ortho : Orthonormal ℂ uVec := orthonormal_cols_of_unitary U ι hι_inj
  have hv_ortho : Orthonormal ℂ vVec := orthonormal_cols_of_unitary V ι hι_inj
  have hv_u_inner (i j : Fin r) : ⟪vVec i, uVec j⟫_ℂ = 0 := by
    have hentry := congr_fun₂ hDVD (ι i) (ι j)
    dsimp only [D] at hentry
    rw [Matrix.zero_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
    have hσi : (σ (ι i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((hpos_iff (ι i)).mpr i.isLt).ne'
    have hσj : (σ (ι j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((hpos_iff (ι j)).mpr j.isLt).ne'
    have hVU : ((V : Matrix (Fin m) (Fin m) ℂ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ)) (ι i) (ι j) =
        0 := ((mul_eq_zero.mp ((mul_eq_zero.mp hentry).resolve_right hσj)).resolve_left hσi)
    simpa [vVec, uVec, Matrix.mul_apply, conjTranspose_apply, PiLp.inner_apply,
      RCLike.inner_apply, RCLike.star_def, col_apply, mul_comm] using hVU
  have hu_v_inner (i j : Fin r) : ⟪uVec i, vVec j⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hv_u_inner j i, map_zero]
  let uvFam : Fin r ⊕ Fin r → EuclideanSpace ℂ (Fin m) := Sum.elim uVec vVec
  have huv_ortho : Orthonormal ℂ uvFam := by
    rw [orthonormal_iff_ite]; intro x y
    rcases x with i | i <;> rcases y with j | j <;>
      simp [uvFam, orthonormal_iff_ite.mp hu_ortho, orthonormal_iff_ite.mp hv_ortho,
        hu_v_inner, hv_u_inner]
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin m)) := Submodule.span ℂ (Set.range uvFam)
  let k := Module.finrank ℂ ↥Sᗮ
  have hn : k + 2 * r = m := by
    have hS_dim : Module.finrank ℂ ↥S = 2 * r := by
      rw [finrank_span_eq_card huv_ortho.linearIndependent, Fintype.card_sum, Fintype.card_fin]
      omega
    have htot := S.finrank_add_finrank_orthogonal
    rw [hS_dim, finrank_euclideanSpace_fin] at htot
    dsimp [k]; omega
  let bPerp : OrthonormalBasis (Fin k) ℂ ↥Sᗮ := stdOrthonormalBasis ℂ ↥Sᗮ
  have hb_u_ortho (i : Fin k) (j : Fin r) :
      ⟪(bPerp i : EuclideanSpace ℂ (Fin m)), uVec j⟫_ℂ = 0 := by
    have hu_mem : uVec j ∈ S := Submodule.subset_span ⟨Sum.inl j, rfl⟩
    rw [← inner_conj_symm, (Submodule.mem_orthogonal S _).mp (bPerp i).2 _ hu_mem, map_zero]
  have hb_v_ortho (i : Fin k) (j : Fin r) :
      ⟪(bPerp i : EuclideanSpace ℂ (Fin m)), vVec j⟫_ℂ = 0 := by
    have hv_mem : vVec j ∈ S := Submodule.subset_span ⟨Sum.inr j, rfl⟩
    rw [← inner_conj_symm, (Submodule.mem_orthogonal S _).mp (bPerp i).2 _ hv_mem, map_zero]
  let basisFam : Fin k ⊕ (Fin 2 × Fin r) → EuclideanSpace ℂ (Fin m) := fun z ↦
    match z with
    | Sum.inl i => (bPerp i : EuclideanSpace ℂ (Fin m))
    | Sum.inr (p, j) => if p = 0 then uVec j else vVec j
  have hbasis_ortho : Orthonormal ℂ basisFam := by
    have hb_ortho : Orthonormal ℂ (fun i : Fin k ↦ (bPerp i : EuclideanSpace ℂ (Fin m))) :=
      orthonormal_iff_ite.mpr fun i j ↦ by
        simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp bPerp.orthonormal i j
    have hu_b (j : Fin r) (i : Fin k) :
        ⟪uVec j, (bPerp i : EuclideanSpace ℂ (Fin m))⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hb_u_ortho i j, map_zero]
    have hv_b (j : Fin r) (i : Fin k) :
        ⟪vVec j, (bPerp i : EuclideanSpace ℂ (Fin m))⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hb_v_ortho i j, map_zero]
    rw [orthonormal_iff_ite]; intro x y
    rcases x with i | ⟨px, jx⟩ <;> rcases y with j | ⟨py, jy⟩
    · simpa [basisFam] using orthonormal_iff_ite.mp hb_ortho i j
    · fin_cases py <;> simp [basisFam, hb_u_ortho, hb_v_ortho]
    · fin_cases px <;> simp [basisFam, hu_b, hv_b]
    · fin_cases px <;> fin_cases py <;>
        simp [basisFam, orthonormal_iff_ite.mp hu_ortho, orthonormal_iff_ite.mp hv_ortho,
          hu_v_inner, hv_u_inner]
  let e := hsSquareEquiv k r hn
  let W := unitaryOfOrthonormal (basisFam ∘ e.symm) (hbasis_ortho.comp e.symm e.symm.injective)
  have hW_col (z : Fin k ⊕ (Fin 2 × Fin r)) :
      (W : Matrix (Fin m) (Fin m) ℂ).col (e z) = (basisFam z).ofLp := by
    rw [unitaryOfOrthonormal_col]; simp [e.symm_apply_apply]
  have hM_zero_of_v_ortho {x : EuclideanSpace ℂ (Fin m)} (hx : ∀ j : Fin r, ⟪vVec j, x⟫_ℂ = 0) :
      M *ᵥ x.ofLp = 0 := by
    have hDV : D *ᵥ ((V : Matrix (Fin m) (Fin m) ℂ)ᴴ *ᵥ x.ofLp) = 0 := by
      ext t
      rw [Pi.zero_apply, mulVec_diagonal]
      by_cases ht : (t : ℕ) < r
      · have hv_zero : ((V : Matrix (Fin m) (Fin m) ℂ)ᴴ *ᵥ x.ofLp) t = 0 := by
          have hinner := hx ⟨t, ht⟩
          simpa [vVec, ι, mulVec, dotProduct, conjTranspose_apply, PiLp.inner_apply,
            RCLike.inner_apply, RCLike.star_def, col_apply, mul_comm] using hinner
        rw [hv_zero, mul_zero]
      · rw [hzero_of_ge (not_lt.mp ht), Complex.ofReal_zero, zero_mul]
    rw [hsvd, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hDV, mulVec_zero]
  let τ : Fin r → ℝ := fun j ↦ σ (ι j)
  have hP : IsHSSquareParams τ (fun _ : Fin r ↦ (0 : ℂ)) :=
    ⟨fun j ↦ (hpos_iff (ι j)).mpr j.isLt, fun _ ↦ by simp⟩
  let H := hsSquareCanonical hn (fun _ : Fin k ↦ (0 : ℂ)) τ (fun _ : Fin r ↦ (0 : ℂ))
  have hMW : M * (W : Matrix (Fin m) (Fin m) ℂ) = (W : Matrix (Fin m) (Fin m) ℂ) * H := by
    have hcol_eq : ∀ z : Fin k ⊕ (Fin 2 × Fin r),
        M *ᵥ (W : Matrix (Fin m) (Fin m) ℂ).col (e z) =
          ((W : Matrix (Fin m) (Fin m) ℂ) * H).col (e z) := by
      intro z
      have hWH_col : ((W : Matrix (Fin m) (Fin m) ℂ) * H).col (e z) =
          ∑ w : Fin k ⊕ (Fin 2 × Fin r),
            hsSquareBlock (fun _ : Fin k ↦ (0 : ℂ)) τ (fun _ : Fin r ↦ (0 : ℂ)) w z •
              (basisFam w).ofLp := by
        ext row
        simp only [col_apply, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          H, hsSquareCanonical_apply, e]
        rw [← (hsSquareEquiv k r hn).sum_comp]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hwc := congr_fun (hW_col w) row
        simp only [col_apply, e] at hwc
        rw [hwc, Equiv.symm_apply_apply, Equiv.symm_apply_apply, mul_comm]
      rw [hW_col z, hWH_col]
      rcases z with i | ⟨p, j⟩
      · have h0 : M *ᵥ (basisFam (Sum.inl i)).ofLp = 0 :=
          hM_zero_of_v_ortho fun j' ↦ by rw [← inner_conj_symm, hb_v_ortho i j', map_zero]
        rw [h0]; symm
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        rcases w with i' | ⟨pw, jw⟩ <;> simp [diagonal_apply]
      · fin_cases p
        · change M *ᵥ (basisFam (Sum.inr (0, j))).ofLp =
            ∑ w, hsSquareBlock (fun _ ↦ 0) τ (fun _ ↦ 0) w (Sum.inr (0, j)) • (basisFam w).ofLp
          have h0 : M *ᵥ (basisFam (Sum.inr (0, j))).ofLp = 0 :=
            hM_zero_of_v_ortho fun j' ↦ hv_u_inner j' j
          rw [h0]; symm
          refine Finset.sum_eq_zero fun w _ ↦ ?_
          rcases w with i' | ⟨pw, jw⟩
          · simp
          · fin_cases pw <;> simp [blockDiagonal_apply]
        · change M *ᵥ (basisFam (Sum.inr (1, j))).ofLp =
            ∑ w, hsSquareBlock (fun _ ↦ 0) τ (fun _ ↦ 0) w (Sum.inr (1, j)) • (basisFam w).ofLp
          have hMv : M *ᵥ (basisFam (Sum.inr (1, j))).ofLp = (τ j : ℂ) • (uVec j).ofLp := by
            simpa [basisFam, vVec, uVec, τ] using
              (IsFullSingularTriplet.of_svd hσ hsvd (ι j)).1.2.2.2
          rw [hMv]; symm
          rw [Finset.sum_eq_single (Sum.inr (0, j))]
          · simp [basisFam, blockDiagonal_apply]
          · intro w _ hw
            rcases w with i' | ⟨pw, jw⟩
            · simp
            · fin_cases pw
              · have hjw : jw ≠ j := fun h ↦ hw (by simp [h])
                simp [blockDiagonal_apply, hjw]
              · simp [blockDiagonal_apply]
          · simp
    ext row col
    obtain ⟨z, rfl⟩ := e.surjective col
    have hz := congr_fun (hcol_eq z) row
    simpa [mulVec, dotProduct, Matrix.mul_apply, col_apply] using hz
  refine ⟨k, r, hn, fun _ ↦ 0, τ, fun _ ↦ 0, hP, isUnitarilyHCongruent_iff.mpr ⟨W, ?_⟩⟩
  calc M = M * ((W : Matrix (Fin m) (Fin m) ℂ) * (W : Matrix (Fin m) (Fin m) ℂ)ᴴ) := by
        rw [unitary_mul_conj W, Matrix.mul_one]
    _ = (W : Matrix (Fin m) (Fin m) ℂ) * H * (W : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
        rw [← Matrix.mul_assoc, hMW]

/-- **Forward direction of Theorem 6**: if `A ^ 2` is normal, then `A`
is unitarily $H$-congruent to `hsSquareCanonical hn lam τ μ` for admissible parameters satisfying
`IsHSSquareParams τ μ`. -/
theorem exists_unitarilyHCongruent_hsSquareCanonical_of_isStarNormal_sq {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA2 : IsStarNormal (A ^ 2)) :
    ∃ (n₁ n₂ : ℕ) (hn : n₁ + 2 * n₂ = n) (lam : Fin n₁ → ℂ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ),
      IsHSSquareParams τ μ ∧ IsUnitarilyHCongruent A (hsSquareCanonical hn lam τ μ) := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨0, 0, rfl, Fin.elim0, Fin.elim0, Fin.elim0,
        ⟨fun j ↦ j.elim0, fun j ↦ j.elim0⟩, ?_⟩
      exact Subsingleton.elim A _ ▸ IsUnitarilyHCongruent.refl _
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      obtain ⟨U₀, hU₀, d, hd⟩ :=
        @Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal (Fin n) _ _ (A ^ 2) hA2
      let U : unitaryGroup (Fin n) ℂ := ⟨U₀, hU₀⟩
      let A₁ : Matrix (Fin n) (Fin n) ℂ :=
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (U : Matrix (Fin n) (Fin n) ℂ)
      have hHC_A₁ : IsUnitarilyHCongruent A A₁ := by
        refine isUnitarilyHCongruent_iff.mpr ⟨U, ?_⟩
        dsimp [A₁]
        calc A = ((U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) * A *
              ((U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
              rw [unitary_mul_conj U, Matrix.one_mul, Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      have hA₁_sq : A₁ ^ 2 = diagonal d := by
        have hd' : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A ^ 2 * (U : Matrix (Fin n) (Fin n) ℂ) =
            diagonal d := by simpa [U, star_eq_conjTranspose] using hd
        rw [← hd', sq, sq]
        dsimp [A₁]
        calc (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (U : Matrix (Fin n) (Fin n) ℂ) *
              ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (U : Matrix (Fin n) (Fin n) ℂ))
            = (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A *
                ((U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
                A * (U : Matrix (Fin n) (Fin n) ℂ) := by simp only [Matrix.mul_assoc]
          _ = (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (A * A) * (U : Matrix (Fin n) (Fin n) ℂ) := by
              rw [unitary_mul_conj U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have hcomm : Commute (diagonal d) A₁ := by
        rw [Commute, SemiconjBy, ← hA₁_sq, sq, Matrix.mul_assoc]
      let c : ℂ := d ⟨0, hn_pos⟩
      let S₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ d i = c
      let S₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ d i ≠ c
      let k₁ := S₁.card
      let k₂ := S₂.card
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2 h1
      have hunion : S₁ ∪ S₂ = Finset.univ := by
        ext i; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact em _
      have hk_sum : k₁ + k₂ = n := by
        have htot := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_fin] at htot; exact htot.symm
      have hk₁_pos : 0 < k₁ :=
        Finset.card_pos.mpr ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hk₂_lt : k₂ < n := by omega
      let iso₁ := S₁.orderIsoOfFin rfl
      let iso₂ := S₂.orderIsoOfFin rfl
      let fSplit : Fin k₁ ⊕ Fin k₂ → Fin n := Sum.elim (fun a ↦ (iso₁ a).1) (fun b ↦ (iso₂ b).1)
      have hf_inj : Function.Injective fSplit := by
        intro x y hxy
        rcases x with a | b <;> rcases y with a' | b' <;> simp only [fSplit, Sum.elim_inl,
          Sum.elim_inr] at hxy
        · exact congrArg Sum.inl (iso₁.injective (Subtype.ext hxy))
        · exfalso
          exact Finset.disjoint_left.mp hdisj (hxy ▸ (iso₁ a).2) (iso₂ b').2
        · exfalso
          exact Finset.disjoint_right.mp hdisj (hxy ▸ (iso₂ b).2) (iso₁ a').2
        · exact congrArg Sum.inr (iso₂.injective (Subtype.ext hxy))
      let eSplit : Fin k₁ ⊕ Fin k₂ ≃ Fin n :=
        Equiv.ofBijective fSplit ((Fintype.bijective_iff_injective_and_card fSplit).mpr
          ⟨hf_inj, by simp [Fintype.card_sum, Fintype.card_fin, hk_sum]⟩)
      have he_inl (a : Fin k₁) : d (eSplit (Sum.inl a)) = c :=
        (Finset.mem_filter.mp (iso₁ a).2).2
      have he_inr (b : Fin k₂) : d (eSplit (Sum.inr b)) ≠ c :=
        (Finset.mem_filter.mp (iso₂ b).2).2
      let A₂ : Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂) ℂ := A₁.submatrix eSplit eSplit
      have hA₁_re : A₁ = Matrix.reindex eSplit eSplit A₂ := by
        ext i j; simp [A₂]
      have hA₂_12 : A₂.toBlocks₁₂ = 0 := by
        ext a b
        exact TauCeti.apply_eq_zero_of_commute_diagonal hcomm
          (by rw [he_inl a]; exact (he_inr b).symm)
      have hA₂_21 : A₂.toBlocks₂₁ = 0 := by
        ext b a
        exact TauCeti.apply_eq_zero_of_commute_diagonal hcomm
          (by rw [he_inl a]; exact he_inr b)
      let M₁ : Matrix (Fin k₁) (Fin k₁) ℂ := A₂.toBlocks₁₁
      let M₂ : Matrix (Fin k₂) (Fin k₂) ℂ := A₂.toBlocks₂₂
      have hA₂_blk : A₂ = fromBlocks M₁ 0 0 M₂ := by
        rw [← fromBlocks_toBlocks A₂, hA₂_12, hA₂_21]
      have hsq_blk : fromBlocks (M₁ ^ 2) 0 0 (M₂ ^ 2) =
          (diagonal d).submatrix eSplit eSplit := by
        rw [← fromBlocks_diagonal_pow, ← hA₂_blk, ← hA₁_sq, sq, sq]
        exact submatrix_mul_equiv A₁ A₁ eSplit eSplit eSplit
      have hM₁_sq : M₁ ^ 2 = c • 1 := by
        have h11 := congrArg toBlocks₁₁ hsq_blk
        rw [toBlocks_fromBlocks₁₁] at h11
        rw [h11]
        ext a₁ a₂
        by_cases ha : a₁ = a₂
        · subst ha; simp [toBlocks₁₁, he_inl]
        · simp [toBlocks₁₁, ha, eSplit.injective.ne (Sum.inl_injective.ne ha)]
      have hM₂_sq : M₂ ^ 2 = diagonal fun b : Fin k₂ ↦ d (eSplit (Sum.inr b)) := by
        have h22 := congrArg toBlocks₂₂ hsq_blk
        rw [toBlocks_fromBlocks₂₂] at h22
        rw [h22]
        ext b₁ b₂
        by_cases hb : b₁ = b₂
        · subst hb; simp [toBlocks₂₂]
        · simp [toBlocks₂₂, hb, eSplit.injective.ne (Sum.inr_injective.ne hb)]
      have hM₁_can :
          ∃ (a₁ b₁ : ℕ) (hk₁ : a₁ + 2 * b₁ = k₁) (lam₁ : Fin a₁ → ℂ)
            (τ₁ : Fin b₁ → ℝ) (μ₁ : Fin b₁ → ℂ),
            IsHSSquareParams τ₁ μ₁ ∧
              IsUnitarilyHCongruent M₁ (hsSquareCanonical hk₁ lam₁ τ₁ μ₁) := by
        by_cases hc0 : c = 0
        · rw [hc0, zero_smul] at hM₁_sq
          exact exists_hsSquareCanonical_of_sq_eq_zero hM₁_sq
        · exact exists_hsSquareCanonical_of_sq_eq_smul_one_ne_zero hc0 hM₁_sq
      have hM₂_norm : IsStarNormal (M₂ ^ 2) := by
        rw [hM₂_sq]; exact isStarNormal_diagonal _
      obtain ⟨a₁, b₁, hk₁, lam₁, τ₁, μ₁, hP₁, hHC₁⟩ := hM₁_can
      obtain ⟨a₂, b₂, hk₂, lam₂, τ₂, μ₂, hP₂, hHC₂⟩ := ih k₂ hk₂_lt hM₂_norm
      obtain ⟨n₁, n₂, hn, lam, τ, μ, hP, hHC_merge⟩ :=
        hsSquareCanonical_directSum eSplit hk₁ hk₂ hP₁ hP₂
      refine ⟨n₁, n₂, hn, lam, τ, μ, hP, hHC_A₁.trans ?_⟩
      rw [hA₁_re, hA₂_blk]
      exact (isUnitarilyHCongruent_reindex_fromBlocks eSplit hHC₁ hHC₂).trans hHC_merge

/-- **Theorem 6 (Horn–Sergeichuk canonical form for normal square)**:
a complex `n × n` matrix `A` has normal square `IsStarNormal (A ^ 2)` if and only if `A` is
unitarily $H$-congruent to `hsSquareCanonical hn lam τ μ` with `0 < τ j` and `‖μ j‖ < 1`. -/
theorem isStarNormal_sq_iff_unitarilyHCongruent_hsSquareCanonical {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    IsStarNormal (A ^ 2) ↔
      ∃ (n₁ n₂ : ℕ) (hn : n₁ + 2 * n₂ = n) (lam : Fin n₁ → ℂ) (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ),
        IsHSSquareParams τ μ ∧ IsUnitarilyHCongruent A (hsSquareCanonical hn lam τ μ) :=
  ⟨exists_unitarilyHCongruent_hsSquareCanonical_of_isStarNormal_sq,
    fun ⟨_, _, hn, _, _, _, _, hHC⟩ ↦
      isStarNormal_sq_of_unitarilyHCongruent_hsSquareCanonical hn hHC⟩

end NormalSquareClassification

/-! ### 3. Uniqueness up to Block Permutation (Theorem 6, line 590) -/

section Uniqueness

private noncomputable def hsCommDiag {n₁ n₂ : ℕ} (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) :
    Fin n₁ ⊕ (Fin 2 × Fin n₂) → ℝ
  | Sum.inl _ => 0
  | Sum.inr (r, j) =>
      if r = 0 then τ j ^ 2 * (1 - ‖μ j‖ ^ 2) else -(τ j ^ 2 * (1 - ‖μ j‖ ^ 2))

private noncomputable def hsRightGramDiag {n₁ n₂ : ℕ} (lam : Fin n₁ → ℂ) (τ : Fin n₂ → ℝ)
    (μ : Fin n₂ → ℂ) : Fin n₁ ⊕ (Fin 2 × Fin n₂) → ℝ
  | Sum.inl i => ‖lam i‖ ^ 2
  | Sum.inr (r, j) => if r = 0 then τ j ^ 2 else τ j ^ 2 * ‖μ j‖ ^ 2

private noncomputable def hsLeftGramDiag {n₁ n₂ : ℕ} (lam : Fin n₁ → ℂ) (τ : Fin n₂ → ℝ)
    (μ : Fin n₂ → ℂ) : Fin n₁ ⊕ (Fin 2 × Fin n₂) → ℝ
  | Sum.inl i => ‖lam i‖ ^ 2
  | Sum.inr (r, j) => if r = 0 then τ j ^ 2 * ‖μ j‖ ^ 2 else τ j ^ 2

private lemma hsSquareBlock_mul_conjTranspose {n₁ n₂ : ℕ} (lam : Fin n₁ → ℂ)
    (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) :
    hsSquareBlock lam τ μ * (hsSquareBlock lam τ μ)ᴴ =
      diagonal fun x ↦ (hsRightGramDiag lam τ μ x : ℂ) := by
  have h1 : diagonal lam * (diagonal lam)ᴴ = diagonal fun i ↦ ((‖lam i‖ ^ 2 : ℝ) : ℂ) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1; funext i
    rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have h2 : (blockDiagonal fun j : Fin n₂ ↦ hsTwoBlock (τ j) (μ j)) *
      (blockDiagonal fun j : Fin n₂ ↦ hsTwoBlock (τ j) (μ j))ᴴ =
      diagonal fun p : Fin 2 × Fin n₂ ↦
        ((if p.1 = 0 then τ p.2 ^ 2 else τ p.2 ^ 2 * ‖μ p.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    have hmul : (fun j : Fin n₂ ↦ hsTwoBlock (τ j) (μ j) * (hsTwoBlock (τ j) (μ j))ᴴ) =
        fun j : Fin n₂ ↦ diagonal fun r : Fin 2 ↦
          ((if r = 0 then τ j ^ 2 else τ j ^ 2 * ‖μ j‖ ^ 2 : ℝ) : ℂ) := by
      funext j; rw [hsTwoBlock_mul_conjTranspose]
      congr 1; funext r; fin_cases r <;> simp
    rw [hmul, blockDiagonal_diagonal]
  rw [hsSquareBlock_def, fromBlocks_conjTranspose, fromBlocks_multiply]
  simp only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [h1, h2, fromBlocks_diagonal]
  congr 1; funext x; rcases x with i | ⟨r, j⟩ <;> simp [hsRightGramDiag]

private lemma hsSquareBlock_conjTranspose_mul {n₁ n₂ : ℕ} (lam : Fin n₁ → ℂ)
    (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) :
    (hsSquareBlock lam τ μ)ᴴ * hsSquareBlock lam τ μ =
      diagonal fun x ↦ (hsLeftGramDiag lam τ μ x : ℂ) := by
  have h1 : (diagonal lam)ᴴ * diagonal lam = diagonal fun i ↦ ((‖lam i‖ ^ 2 : ℝ) : ℂ) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1; funext i
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have h2 : (blockDiagonal fun j : Fin n₂ ↦ hsTwoBlock (τ j) (μ j))ᴴ *
      (blockDiagonal fun j : Fin n₂ ↦ hsTwoBlock (τ j) (μ j)) =
      diagonal fun p : Fin 2 × Fin n₂ ↦
        ((if p.1 = 0 then τ p.2 ^ 2 * ‖μ p.2‖ ^ 2 else τ p.2 ^ 2 : ℝ) : ℂ) := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    have hmul : (fun j : Fin n₂ ↦ (hsTwoBlock (τ j) (μ j))ᴴ * hsTwoBlock (τ j) (μ j)) =
        fun j : Fin n₂ ↦ diagonal fun r : Fin 2 ↦
          ((if r = 0 then τ j ^ 2 * ‖μ j‖ ^ 2 else τ j ^ 2 : ℝ) : ℂ) := by
      funext j; rw [hsTwoBlock_conjTranspose_mul]
      congr 1; funext r; fin_cases r <;> simp
    rw [hmul, blockDiagonal_diagonal]
  rw [hsSquareBlock_def, fromBlocks_conjTranspose, fromBlocks_multiply]
  simp only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [h1, h2, fromBlocks_diagonal]
  congr 1; funext x; rcases x with i | ⟨r, j⟩ <;> simp [hsLeftGramDiag]

private lemma hsSquareBlock_selfCommutator {n₁ n₂ : ℕ} (lam : Fin n₁ → ℂ)
    (τ : Fin n₂ → ℝ) (μ : Fin n₂ → ℂ) :
    hsSquareBlock lam τ μ * (hsSquareBlock lam τ μ)ᴴ -
        (hsSquareBlock lam τ μ)ᴴ * hsSquareBlock lam τ μ =
      diagonal fun x ↦ (hsCommDiag τ μ x : ℂ) := by
  rw [hsSquareBlock_mul_conjTranspose, hsSquareBlock_conjTranspose_mul]
  ext x y
  by_cases hxy : x = y
  · subst hxy
    rcases x with i | ⟨r, j⟩
    · simp [hsRightGramDiag, hsLeftGramDiag, hsCommDiag]
    · fin_cases r <;> simp [hsRightGramDiag, hsLeftGramDiag, hsCommDiag] <;> ring
  · simp [hxy]

/-- **Uniqueness up to block permutation in Theorem 6**:
if two admissible canonical matrices `hsSquareCanonical hn lam τ μ` and
`hsSquareCanonical hn' lam' τ' μ'` are unitarily $H$-congruent, then `n₁ = n₁'`, `n₂ = n₂'`,
the multisets of `1 × 1` entries `lam` and `lam'` coincide, and the multisets of `2 × 2` block
parameter pairs `(τ j, μ j)` and `(τ' j, μ' j)` coincide. -/
theorem hsSquareCanonical_unique_of_isUnitarilyHCongruent
    {n n₁ n₂ n₁' n₂' : ℕ} (hn : n₁ + 2 * n₂ = n) (hn' : n₁' + 2 * n₂' = n)
    {lam : Fin n₁ → ℂ} {τ : Fin n₂ → ℝ} {μ : Fin n₂ → ℂ}
    {lam' : Fin n₁' → ℂ} {τ' : Fin n₂' → ℝ} {μ' : Fin n₂' → ℂ}
    (hP : IsHSSquareParams τ μ) (hP' : IsHSSquareParams τ' μ')
    (hHC : IsUnitarilyHCongruent (hsSquareCanonical hn lam τ μ)
      (hsSquareCanonical hn' lam' τ' μ')) :
    n₁ = n₁' ∧ n₂ = n₂' ∧
      Multiset.map lam Finset.univ.val = Multiset.map lam' Finset.univ.val ∧
      Multiset.map (fun j ↦ (τ j, μ j)) Finset.univ.val =
        Multiset.map (fun j ↦ (τ' j, μ' j)) Finset.univ.val := by
  rcases isUnitarilyHCongruent_iff.mp hHC with ⟨U, hU⟩
  let e₁ := hsSquareEquiv n₁ n₂ hn
  let e₂ := hsSquareEquiv n₁' n₂' hn'
  let B₁ := hsSquareBlock lam τ μ
  let B₂ := hsSquareBlock lam' τ' μ'
  let Y := (U : Matrix (Fin n) (Fin n) ℂ).submatrix e₁ e₂
  have hYYh : Y * Yᴴ = 1 := by
    dsimp [Y]
    rw [conjTranspose_submatrix, submatrix_mul_equiv, unitary_mul_conj U, submatrix_one_equiv]
  have hYhY : Yᴴ * Y = 1 := by
    dsimp [Y]
    rw [conjTranspose_submatrix, submatrix_mul_equiv, unitary_conj_mul U, submatrix_one_equiv]
  have hHU : hsSquareCanonical hn lam τ μ * (U : Matrix (Fin n) (Fin n) ℂ) =
      (U : Matrix (Fin n) (Fin n) ℂ) * hsSquareCanonical hn' lam' τ' μ' := by
    rw [hU, Matrix.mul_assoc, unitary_conj_mul U, Matrix.mul_one]
  have hHU_adj : (hsSquareCanonical hn lam τ μ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) =
      (U : Matrix (Fin n) (Fin n) ℂ) * (hsSquareCanonical hn' lam' τ' μ')ᴴ := by
    have hU_adj := congrArg conjTranspose hU
    simp only [conjTranspose_mul, conjTranspose_conjTranspose] at hU_adj
    calc (hsSquareCanonical hn lam τ μ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ)
        = (U : Matrix (Fin n) (Fin n) ℂ) * (hsSquareCanonical hn' lam' τ' μ')ᴴ *
            ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ)) := by
          rw [hU_adj]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [unitary_conj_mul U, Matrix.mul_one]
  have hU_sub : (U : Matrix (Fin n) (Fin n) ℂ) = Y.submatrix e₁.symm e₂.symm := by
    ext a b; simp [Y]
  have hBY : B₁ * Y = Y * B₂ := by
    have hsub := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.submatrix e₁ e₂) hHU
    have hL : (hsSquareCanonical hn lam τ μ * (U : Matrix (Fin n) (Fin n) ℂ)).submatrix e₁ e₂ =
        B₁ * Y := by
      rw [hsSquareCanonical_def, reindex_apply]
      conv_lhs => rw [hU_sub]
      rw [submatrix_mul_equiv]; ext a b; simp [e₁, B₁]
    have hR : ((U : Matrix (Fin n) (Fin n) ℂ) * hsSquareCanonical hn' lam' τ' μ').submatrix
        e₁ e₂ = Y * B₂ := by
      rw [hsSquareCanonical_def, reindex_apply]
      conv_lhs => rw [hU_sub]
      rw [submatrix_mul_equiv]; ext a b; simp [e₂, B₂]
    exact hL.symm.trans (hsub.trans hR)
  have hBhY : B₁ᴴ * Y = Y * B₂ᴴ := by
    have hsub := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.submatrix e₁ e₂) hHU_adj
    have hL : ((hsSquareCanonical hn lam τ μ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ)).submatrix e₁ e₂ =
        B₁ᴴ * Y := by
      rw [hsSquareCanonical_def, reindex_apply, conjTranspose_submatrix]
      conv_lhs => rw [hU_sub]
      rw [submatrix_mul_equiv]; ext a b; simp [e₁, B₁]
    have hR : ((U : Matrix (Fin n) (Fin n) ℂ) * (hsSquareCanonical hn' lam' τ' μ')ᴴ).submatrix
        e₁ e₂ = Y * B₂ᴴ := by
      rw [hsSquareCanonical_def, reindex_apply, conjTranspose_submatrix]
      conv_lhs => rw [hU_sub]
      rw [submatrix_mul_equiv]; ext a b; simp [e₂, B₂]
    exact hL.symm.trans (hsub.trans hR)
  have hBsqY : B₁ ^ 2 * Y = Y * B₂ ^ 2 := by
    rw [sq, sq, Matrix.mul_assoc, hBY, ← Matrix.mul_assoc, hBY, Matrix.mul_assoc]
  have hBBhY : (B₁ * B₁ᴴ) * Y = Y * (B₂ * B₂ᴴ) := by
    rw [Matrix.mul_assoc, hBhY, ← Matrix.mul_assoc, hBY, Matrix.mul_assoc]
  have hBhBY : (B₁ᴴ * B₁) * Y = Y * (B₂ᴴ * B₂) := by
    rw [Matrix.mul_assoc, hBY, ← Matrix.mul_assoc, hBhY, Matrix.mul_assoc]
  have hCommY : (B₁ * B₁ᴴ - B₁ᴴ * B₁) * Y = Y * (B₂ * B₂ᴴ - B₂ᴴ * B₂) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, hBBhY, hBhBY]
  have hY_zero_of_comm {x : Fin n₁ ⊕ (Fin 2 × Fin n₂)} {y : Fin n₁' ⊕ (Fin 2 × Fin n₂')}
      (hne : hsCommDiag τ μ x ≠ hsCommDiag τ' μ' y) : Y x y = 0 := by
    have hent := congr_fun₂ hCommY x y
    rw [hsSquareBlock_selfCommutator, hsSquareBlock_selfCommutator, diagonal_mul,
      mul_diagonal] at hent
    have hdiff : ((hsCommDiag τ μ x : ℂ) - (hsCommDiag τ' μ' y : ℂ)) * Y x y = 0 := by
      rw [sub_mul, hent, mul_comm (Y x y), sub_self]
    exact (mul_eq_zero.mp hdiff).resolve_left
      (sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr hne))
  have hpos1 (j : Fin n₂) : 0 < τ j ^ 2 * (1 - ‖μ j‖ ^ 2) := by
    have h1 : 0 < τ j ^ 2 := sq_pos_of_pos (hP.1 j)
    have h2 : ‖μ j‖ ^ 2 < 1 := by
      have hlt := hP.2 j; have hnn := norm_nonneg (μ j); nlinarith
    exact mul_pos h1 (sub_pos.mpr h2)
  have hpos2 (j : Fin n₂') : 0 < τ' j ^ 2 * (1 - ‖μ' j‖ ^ 2) := by
    have h1 : 0 < τ' j ^ 2 := sq_pos_of_pos (hP'.1 j)
    have h2 : ‖μ' j‖ ^ 2 < 1 := by
      have hlt := hP'.2 j; have hnn := norm_nonneg (μ' j); nlinarith
    exact mul_pos h1 (sub_pos.mpr h2)
  have hY_inl_inr (i : Fin n₁) (p : Fin 2 × Fin n₂') : Y (Sum.inl i) (Sum.inr p) = 0 := by
    rcases p with ⟨r, j⟩; fin_cases r
    · exact hY_zero_of_comm (fun h ↦ by dsimp [hsCommDiag] at h; linarith [hpos2 j])
    · exact hY_zero_of_comm (fun h ↦ by dsimp [hsCommDiag] at h; linarith [hpos2 j])
  have hY_inr_inl (p : Fin 2 × Fin n₂) (i' : Fin n₁') : Y (Sum.inr p) (Sum.inl i') = 0 := by
    rcases p with ⟨r, j⟩; fin_cases r
    · exact hY_zero_of_comm (fun h ↦ by dsimp [hsCommDiag] at h; linarith [hpos1 j])
    · exact hY_zero_of_comm (fun h ↦ by dsimp [hsCommDiag] at h; linarith [hpos1 j])
  have hY_0_1 (j : Fin n₂) (j' : Fin n₂') : Y (Sum.inr (0, j)) (Sum.inr (1, j')) = 0 :=
    hY_zero_of_comm (fun h ↦ by dsimp [hsCommDiag] at h; linarith [hpos1 j, hpos2 j'])
  have hY_1_0 (j : Fin n₂) (j' : Fin n₂') : Y (Sum.inr (1, j)) (Sum.inr (0, j')) = 0 :=
    hY_zero_of_comm (fun h ↦ by dsimp [hsCommDiag] at h; linarith [hpos1 j, hpos2 j'])
  let Y0 : Matrix (Fin n₁) (Fin n₁') ℂ := Matrix.of fun i i' ↦ Y (Sum.inl i) (Sum.inl i')
  have hY0_r : Y0 * Y0ᴴ = 1 := by
    ext i₁ i₂
    have hent := congr_fun₂ hYYh (Sum.inl i₁) (Sum.inl i₂)
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at hent
    have hz : ∑ p : Fin 2 × Fin n₂', Y (Sum.inl i₁) (Sum.inr p) *
        Yᴴ (Sum.inr p) (Sum.inl i₂) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by rw [hY_inl_inr, zero_mul]
    rw [hz, add_zero] at hent
    simpa [Y0, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using hent
  have hY0_l : Y0ᴴ * Y0 = 1 := by
    ext i₁' i₂'
    have hent := congr_fun₂ hYhY (Sum.inl i₁') (Sum.inl i₂')
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at hent
    have hz : ∑ p : Fin 2 × Fin n₂, Yᴴ (Sum.inl i₁') (Sum.inr p) *
        Y (Sum.inr p) (Sum.inl i₂') = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by rw [hY_inr_inl, mul_zero]
    rw [hz, add_zero] at hent
    simpa [Y0, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using hent
  have hY0_zero (i : Fin n₁) (i' : Fin n₁') (hne : lam i ≠ lam' i') : Y0 i i' = 0 := by
    have hent := congr_fun₂ hBY (Sum.inl i) (Sum.inl i')
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type] at hent
    simp only [B₁, B₂, hsSquareBlock_inl_inl, hsSquareBlock_inl_inr, hsSquareBlock_inr_inl,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, diagonal_apply, ite_mul, mul_ite,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hent
    have hdiff : (lam i - lam' i') * Y (Sum.inl i) (Sum.inl i') = 0 := by
      rw [sub_mul, hent, mul_comm, sub_self]
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
  obtain ⟨hn₁, hlam_eq⟩ :=
    multiset_map_eq_of_biunitary_intertwine Y0 hY0_r hY0_l lam lam' hY0_zero
  let Ypos : Matrix (Fin n₂) (Fin n₂') ℂ :=
    Matrix.of fun j j' ↦ Y (Sum.inr (0, j)) (Sum.inr (0, j'))
  have hYpos_r : Ypos * Yposᴴ = 1 := by
    ext j₁ j₂
    have hent := congr_fun₂ hYYh (Sum.inr (0, j₁)) (Sum.inr (0, j₂))
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two] at hent
    have hz1 : ∑ i' : Fin n₁', Y (Sum.inr (0, j₁)) (Sum.inl i') *
        Yᴴ (Sum.inl i') (Sum.inr (0, j₂)) = 0 :=
      Finset.sum_eq_zero fun i' _ ↦ by rw [hY_inr_inl, zero_mul]
    have hz2 : ∑ j' : Fin n₂', Y (Sum.inr (0, j₁)) (Sum.inr (1, j')) *
        Yᴴ (Sum.inr (1, j')) (Sum.inr (0, j₂)) = 0 :=
      Finset.sum_eq_zero fun j' _ ↦ by rw [hY_0_1, zero_mul]
    rw [hz1, hz2, zero_add, add_zero] at hent
    simpa [Ypos, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using hent
  have hYpos_l : Yposᴴ * Ypos = 1 := by
    ext j₁' j₂'
    have hent := congr_fun₂ hYhY (Sum.inr (0, j₁')) (Sum.inr (0, j₂'))
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two] at hent
    have hz1 : ∑ i : Fin n₁, Yᴴ (Sum.inr (0, j₁')) (Sum.inl i) *
        Y (Sum.inl i) (Sum.inr (0, j₂')) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hY_inl_inr, mul_zero]
    have hz2 : ∑ j : Fin n₂, Yᴴ (Sum.inr (0, j₁')) (Sum.inr (1, j)) *
        Y (Sum.inr (1, j)) (Sum.inr (0, j₂')) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hY_1_0, mul_zero]
    rw [hz1, hz2, zero_add, add_zero] at hent
    simpa [Ypos, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using hent
  have hYpos_zero (j : Fin n₂) (j' : Fin n₂') (hne : (τ j, μ j) ≠ (τ' j', μ' j')) :
      Ypos j j' = 0 := by
    by_contra hnz
    apply hne
    have h1 := congr_fun₂ hBBhY (Sum.inr (0, j)) (Sum.inr (0, j'))
    rw [hsSquareBlock_mul_conjTranspose, hsSquareBlock_mul_conjTranspose,
      diagonal_mul, mul_diagonal] at h1
    simp only [hsRightGramDiag, ↓reduceIte] at h1
    have hτ_sq_c : ((τ j ^ 2 : ℝ) : ℂ) = ((τ' j' ^ 2 : ℝ) : ℂ) := by
      have hd : (((τ j ^ 2 : ℝ) : ℂ) - ((τ' j' ^ 2 : ℝ) : ℂ)) *
          Y (Sum.inr (0, j)) (Sum.inr (0, j')) = 0 := by
        rw [sub_mul, h1, mul_comm, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hnz)
    have hτ_eq : τ j = τ' j' :=
      (sq_eq_sq₀ (hP.1 j).le (hP'.1 j').le).mp (Complex.ofReal_inj.mp hτ_sq_c)
    have h2 := congr_fun₂ hBsqY (Sum.inr (0, j)) (Sum.inr (0, j'))
    rw [hsSquareBlock_sq, hsSquareBlock_sq, diagonal_mul, mul_diagonal] at h2
    simp only [Sum.elim_inr] at h2
    have hprod_eq : (τ j : ℂ) ^ 2 * μ j = (τ' j' : ℂ) ^ 2 * μ' j' := by
      have hd : ((τ j : ℂ) ^ 2 * μ j - (τ' j' : ℂ) ^ 2 * μ' j') *
          Y (Sum.inr (0, j)) (Sum.inr (0, j')) = 0 := by
        rw [sub_mul, h2, mul_comm (Y _ _), sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hnz)
    rw [hτ_eq] at hprod_eq
    have hτ_ne : (τ' j' : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hP'.1 j').ne')
    have hμ_eq : μ j = μ' j' := mul_left_cancel₀ hτ_ne hprod_eq
    exact Prod.ext hτ_eq hμ_eq
  obtain ⟨hn₂, hpair_eq⟩ := multiset_map_eq_of_biunitary_intertwine Ypos hYpos_r hYpos_l
    (fun j ↦ (τ j, μ j)) (fun j' ↦ (τ' j', μ' j')) hYpos_zero
  exact ⟨hn₁, hn₂, hlam_eq, hpair_eq⟩

end Uniqueness

end Papers.arxiv_1905_11106
