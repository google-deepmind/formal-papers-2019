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

public import Papers.arxiv_1905_11106.Householder
public import Papers.arxiv_1905_11106.InvolutoryIdempotent
public import Papers.arxiv_1905_11106.SkewInvolutory

import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Formalization Notes and Counterexamples (`arXiv:1905.11106`)

Counterexamples and discrepancy proofs on canonical complex and real matrix carriers for the five
source discrepancies in `svd_invol_matrices_rev1.tex`
(`arXiv:1905.11106v2`) under standard Lean axioms: (1) Householder–Carpenter
(Theorem 1, lines 226–235); (2) idempotent-projector SVD remark (lines 542–548 &
570–574); (3) Horn–Sergeichuk unitary diagonalizability (lines 632–634); (4) skew-involutory `T`
sign error (lines 659–680); and (5) coninvolutory `1 × 1` `λ = ±1` remark (line 827).
-/

public section
namespace Papers.arxiv_1905_11106
open Matrix
open scoped ComplexOrder MatrixOrder

private lemma rank_fin2_fin1_and_linIndep (M : Matrix (Fin 2) (Fin 1) ℂ) {i : Fin 2}
    (hi : M i 0 ≠ 0) : M.rank = 1 ∧ LinearIndependent ℂ (fun j : Fin 1 ↦ M.col j) := by
  have hle : M.rank ≤ 1 := Matrix.rank_le_width M
  have hmv : M *ᵥ Pi.single 0 1 ≠ 0 := fun h ↦ hi (by simpa using congrFun h i)
  have hpos : 0 < M.rank := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨M *ᵥ Pi.single 0 1, ⟨Pi.single 0 1, rfl⟩⟩, fun h ↦ hmv (congrArg Subtype.val h)⟩
  refine ⟨by omega, Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_⟩
  fin_cases j; have h0 := congrFun hc i
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.smul_apply,
    col_apply, smul_eq_mul, Pi.zero_apply] at h0
  exact (mul_eq_zero.mp h0).resolve_right hi

private lemma rank_fin2_eq_one_of_factor {B : Matrix (Fin 2) (Fin 2) ℂ}
    {Q W : Matrix (Fin 2) (Fin 1) ℂ} (hB : B = Q * Wᴴ) (v : Fin 2 → ℂ) (hv : B *ᵥ v ≠ 0) :
    B.rank = 1 := by
  have hle : B.rank ≤ 1 := hB ▸ (Matrix.rank_mul_le_left Q Wᴴ).trans (Matrix.rank_le_width Q)
  have hpos : 0 < B.rank := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨B *ᵥ v, ⟨v, rfl⟩⟩, fun h ↦ hv (congrArg Subtype.val h)⟩
  omega

private lemma isStarNormal_of_unitarily_diagonalizable {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {U : unitaryGroup n ℂ} {d : n → ℂ}
    (hA : A = (U : Matrix n n ℂ) * diagonal d * (U : Matrix n n ℂ)ᴴ) : Aᴴ * A = A * Aᴴ := by
  have hUhU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := mem_unitaryGroup_iff'.mp U.property
  have hD : (diagonal d)ᴴ * diagonal d = diagonal d * (diagonal d)ᴴ := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i; exact mul_comm _ _
  have h1 : ∀ M : Matrix n n ℂ, (U : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * M) = M := fun M ↦ by
    rw [← Matrix.mul_assoc, hUhU, Matrix.one_mul]
  rw [hA, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc, h1]; rw [← Matrix.mul_assoc (diagonal d)ᴴ, hD, Matrix.mul_assoc]

private lemma involSignsD_eq {δ : ℕ} (ε₁ : Fin δ → ℝ) : involSignsD ε₁ = diagonal ε₁ := rfl
private lemma involTBlock_entry {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ)
    (x y : Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η) : involTBlock ν μ δ η ε₁ ε₂ x y =
      if involSwapPerm ν μ δ η x = y then involSignVec ε₁ ε₂ x else 0 := rfl
private lemma involSigmaVec_1 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (j : Fin ν) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s (.inl j) = s j := rfl
private lemma involSigmaVec_2 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (j : Fin μ) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s (.inr (.inl j)) = 1 := rfl
private lemma involSigmaVec_3 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (i : Fin δ) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s (.inr (.inr (.inl i))) = 1 := rfl
private lemma involSigmaVec_4 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (j : Fin ν) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s (.inr (.inr (.inr (.inl j)))) = (s j)⁻¹ := rfl
private lemma involSigmaVec_5 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (j : Fin μ) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s (.inr (.inr (.inr (.inr (.inl j))))) = 1 := rfl
private lemma involSigmaVec_6 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (i : Fin η) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s (.inr (.inr (.inr (.inr (.inr i))))) = 1 := rfl
private lemma involSwapPerm_1 (ν μ δ η : ℕ) (j : Fin ν) :
    involSwapPerm ν μ δ η (.inl j) = .inr (.inr (.inr (.inl j))) := rfl
private lemma involSwapPerm_2 (ν μ δ η : ℕ) (j : Fin μ) :
    involSwapPerm ν μ δ η (.inr (.inl j)) = .inr (.inr (.inr (.inr (.inl j)))) := rfl
private lemma involSwapPerm_3 (ν μ δ η : ℕ) (i : Fin δ) :
    involSwapPerm ν μ δ η (.inr (.inr (.inl i))) = .inr (.inr (.inl i)) := rfl
private lemma involSwapPerm_4 (ν μ δ η : ℕ) (j : Fin ν) :
    involSwapPerm ν μ δ η (.inr (.inr (.inr (.inl j)))) = .inl j := rfl
private lemma involSwapPerm_5 (ν μ δ η : ℕ) (j : Fin μ) :
    involSwapPerm ν μ δ η (.inr (.inr (.inr (.inr (.inl j))))) = .inr (.inl j) := rfl
private lemma involSwapPerm_6 (ν μ δ η : ℕ) (i : Fin η) : involSwapPerm ν μ δ η
    (.inr (.inr (.inr (.inr (.inr i))))) = .inr (.inr (.inr (.inr (.inr i)))) := rfl
private lemma involSignVec_3 {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (i : Fin δ) :
    involSignVec (ν := ν) (μ := μ) ε₁ ε₂ (.inr (.inr (.inl i))) = ε₁ i := rfl
private lemma involSignVec_6 {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (i : Fin η) :
    involSignVec (ν := ν) (μ := μ) ε₁ ε₂ (.inr (.inr (.inr (.inr (.inr i))))) = ε₂ i := rfl

/-! ### 1. Erratum 1: Householder–Carpenter Theorem (Theorem 1, lines 226–235) -/
/-- **Erratum 1(a) (missing `Qᴴ * Q = 1` condition, line 226)**: `A = diag(1, -1)` factors via
`Q = !![0; 2]`, `W = !![0; 2⁻¹]` of rank `1`, yet `Qᴴ * Q = !![4] ≠ 1` and
`¬ (Wᴴ * W - 1).PosSemidef`, unlike orthonormal `Q₀ = !![0; 1]`. -/
theorem erratum_householder_missing_orthonormal_cols :
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
    let Q : Matrix (Fin 2) (Fin 1) ℂ := !![0; (2 : ℂ)]
    let W : Matrix (Fin 2) (Fin 1) ℂ := !![0; (2 : ℂ)⁻¹]
    let Q₀ : Matrix (Fin 2) (Fin 1) ℂ := !![0; (1 : ℂ)]
    IsInvolutory A ∧ (idempotentMinus A).rank = 1 ∧ 1 ≤ 2 / 2 ∧ Q.rank = 1 ∧ W.rank = 1 ∧
    LinearIndependent ℂ (fun j : Fin 1 ↦ Q.col j) ∧
    LinearIndependent ℂ (fun j : Fin 1 ↦ W.col j) ∧
    idempotentMinus A = Q * Wᴴ ∧ Qᴴ * Q = !![(4 : ℂ)] ∧ Qᴴ * Q ≠ 1 ∧
    Wᴴ * W - 1 = !![(-3 / 4 : ℂ)] ∧ ¬ (Wᴴ * W - 1).PosSemidef ∧
    Q₀ᴴ * Q₀ = 1 ∧ idempotentMinus A = Q₀ * Q₀ᴴ ∧ (Q₀ᴴ * Q₀ - 1).PosSemidef := by
  intro A Q W Q₀
  have hA : IsInvolutory A := by
    rw [isInvolutory_iff, sq, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
    fin_cases i <;> simp
  have hB : idempotentMinus A = Q * Wᴴ := by
    rw [idempotentMinus_def]; ext i j
    (fin_cases i <;> fin_cases j <;> simp [A, Q, W, Matrix.mul_apply, conjTranspose_apply])
    norm_num
  have hB0 : idempotentMinus A = Q₀ * Q₀ᴴ := by
    rw [idempotentMinus_def]; ext i j
    (fin_cases i <;> fin_cases j <;> simp [A, Q₀, Matrix.mul_apply, conjTranspose_apply])
    norm_num
  obtain ⟨hQr, hQl⟩ := rank_fin2_fin1_and_linIndep Q (i := 1) (by simp [Q])
  obtain ⟨hWr, hWl⟩ := rank_fin2_fin1_and_linIndep W (i := 1) (by simp [W])
  have hQQ : Qᴴ * Q = !![(4 : ℂ)] := by
    ext i j; fin_cases i; fin_cases j
    simp [Q, Matrix.mul_apply, conjTranspose_apply, Complex.conj_ofNat]; norm_num
  have hWW : Wᴴ * W - 1 = !![(-3 / 4 : ℂ)] := by
    ext i j; fin_cases i; fin_cases j
    simp [W, Matrix.mul_apply, conjTranspose_apply, Complex.conj_ofNat]; norm_num
  have hQ0 : Q₀ᴴ * Q₀ = 1 := by ext i j; fin_cases i; fin_cases j; simp [Q₀, Matrix.mul_apply]
  exact ⟨hA, rank_fin2_eq_one_of_factor hB (Pi.single 1 1) (fun h ↦ by
      have h1 := congrFun h 1; simp [idempotentMinus_def, A] at h1),
    by decide, hQr, hWr, hQl, hWl, hB, hQQ,
    fun h ↦ by have h0 := congr_fun₂ h 0 0; rw [hQQ] at h0; norm_num at h0, hWW,
    fun hp ↦ by
      have hre := hp.re_dotProduct_nonneg ![1]; rw [hWW] at hre
      simp [dotProduct, mulVec] at hre; norm_num at hre,
    hQ0, hB0, by rw [hQ0, sub_self]; exact Matrix.PosSemidef.zero⟩

/-- **Erratum 1(b) (dimension typo `I_n` vs `I_r`, line 229)**: for `A = diag(1, -1)`,
`r := (idempotentMinus A).rank = 1 ≠ 2`, so `Wᴴ * W` has size `r × r`. -/
theorem erratum_householder_identity_dimension :
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
    let r : ℕ := (idempotentMinus A).rank; let W : Matrix (Fin 2) (Fin 1) ℂ := !![0; (1 : ℂ)]
    r = 1 ∧ r ≠ 2 ∧ Fintype.card (Fin r) ≠ Fintype.card (Fin 2) ∧
    Wᴴ * W = (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧ idempotentMinus A = W * Wᴴ ∧
    CFC.sqrt (Wᴴ * W) + CFC.sqrt (Wᴴ * W - (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  intro A r W; rcases erratum_householder_missing_orthonormal_cols with
    ⟨_, hr, _, _, _, _, _, _, _, _, _, _, hW, hB, _⟩
  refine ⟨hr, by dsimp only [r, A]; rw [hr]; decide, by simp [Fintype.card_fin, r, A, hr],
    hW, hB, ?_⟩; rw [hW, sub_self, CFC.sqrt_zero, CFC.sqrt_one, add_zero]

/-- **Erratum 1(c) (minimal multiplicity typo `2n - r` vs `n - 2r`, line 234)**:
`A = !![0, 2; 2⁻¹, 0]` is involutory with `r = 1`, singular values `2, 2⁻¹`, and `0` singular
values equal to `1` (`¬ (2 * 2 - 1 ≤ 0)`, whereas `2 - 2 * 1 ≤ 0`). -/
theorem erratum_householder_multiplicity_one_sv :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, (2 : ℂ); (2 : ℂ)⁻¹, 0]
    let mult := (Finset.univ.filter fun i : Fin 2 ↦ (toEuclideanLin A).singularValues i = 1).card
    IsInvolutory A ∧ (idempotentMinus A).rank = 1 ∧ (idempotentPlus A).rank = 1 ∧
    (toEuclideanLin A).singularValues 0 = 2 ∧ (toEuclideanLin A).singularValues 1 = (2 : ℝ)⁻¹ ∧
    mult = 0 ∧ ¬ (2 * 2 - 1 ≤ mult) ∧ 2 - 2 * 1 ≤ mult := by
  intro A mult
  have hA : IsInvolutory A := by
    rw [isInvolutory_iff, sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have hm_f : idempotentMinus A = !![(1 : ℂ); -(2 : ℂ)⁻¹] * !![(2 : ℂ)⁻¹; (-1 : ℂ)]ᴴ := by
    rw [idempotentMinus_def]; ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, conjTranspose_apply]
  have hp_f : idempotentPlus A = !![(1 : ℂ); (2 : ℂ)⁻¹] * !![(2 : ℂ)⁻¹; (1 : ℂ)]ᴴ := by
    rw [idempotentPlus_def]; ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, conjTranspose_apply]
  let V : unitaryGroup (Fin 2) ℂ := ⟨!![0, 1; 1, 0], by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
  let σ : Fin 2 → ℝ := ![(2 : ℝ), (2 : ℝ)⁻¹]
  have hSvd : A = ((1 : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
      diagonal (fun i ↦ (σ i : ℂ)) * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, V, σ, Matrix.mul_apply, conjTranspose_apply]
  have hsv : ∀ i : Fin 2, (toEuclideanLin A).singularValues i = σ i := fun i ↦ by
    simpa [σ] using singularValues_eq_of_ordered_svd (fun j ↦ by fin_cases j <;> norm_num [σ])
      (fun a b hab ↦ by (fin_cases a <;> fin_cases b <;> simp [σ] at hab ⊢); norm_num) hSvd i
  have hc : mult = 0 := by
    dsimp only [mult]; rw [Finset.filter_eq_empty_iff.mpr fun i _ ↦ by
      rw [hsv i]; fin_cases i <;> norm_num [σ], Finset.card_empty]
  exact ⟨hA, rank_fin2_eq_one_of_factor hm_f (Pi.single 0 1)
      (fun h ↦ by have h0 := congrFun h 0; simp [idempotentMinus_def, A] at h0),
    rank_fin2_eq_one_of_factor hp_f (Pi.single 0 1)
      (fun h ↦ by have h0 := congrFun h 0; simp [idempotentPlus_def, A] at h0),
    hsv 0, hsv 1, hc, by rw [hc]; decide, Nat.zero_le _⟩

/-! ### 2. Erratum 2: Section 2 Remark on `(1/2) • (1 ± A)` (lines 542–548 & 570–574) -/
/-- **Erratum 2(a) (general `+` sign rotation error, lines 542–548)**:
`!![c, s; -s, c] * diagonal ![σ + σ⁻¹, 0] * !![c, -s; s, c]` yields `!![σ, -1; -1, σ⁻¹]`
(`-1 ≠ 1` off-diagonally), whereas `idempOrtho2Plus σ` gives `idempBlock2Plus σ`. -/
theorem erratum_idempotentPlus_rotation_sign_ne {σ : ℝ} (hσ : 0 < σ) :
    let c := idempCos σ; let s := idempSin σ; let M : Matrix (Fin 2) (Fin 2) ℝ := !![c, s; -s, c]
    let D := diagonal ![σ + σ⁻¹, (0 : ℝ)]
    M * D * Mᵀ = !![σ, -1; -1, σ⁻¹] ∧ (M * D * Mᵀ) 0 1 = -1 ∧ M * D * Mᵀ ≠ idempBlock2Plus σ ∧
    idempOrtho2Plus σ * D * (idempOrtho2Plus σ)ᵀ = idempBlock2Plus σ := by
  intro c s M D; obtain ⟨_, h2, h3, h4⟩ := idempCos_idempSin_identities hσ
  have hp : M * D * Mᵀ = !![σ, -1; -1, σ⁻¹] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, D, c, s, Matrix.mul_apply, vecMul, dotProduct] <;> nlinarith
  have h01 : (M * D * Mᵀ) 0 1 = -1 := by rw [hp]; rfl
  refine ⟨hp, h01, fun h ↦ ?_, idempOrtho2Plus_mul_diag_mul_transpose hσ⟩
  have h1 := congr_fun₂ h 0 1; rw [h01, idempBlock2Plus_def] at h1; simp at h1; norm_num at h1

/-- **Erratum 2(a) (concrete `σ = 2` witness, lines 542–548)**:
`!![c, s; -s, c] * diagonal ![2 + 2⁻¹, 0] * !![c, -s; s, c]` has `(0, 1)` entry `-1 ≠ 1` and
equals `!![2, -1; -1, 2⁻¹] ≠ !![2, 1; 1, 2⁻¹]`. -/
theorem erratum_idempotentPlus_rotation_sign_two :
    let c := idempCos 2; let s := idempSin 2
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![c, s; -s, c]
    let Mt : Matrix (Fin 2) (Fin 2) ℝ := !![c, -s; s, c]; let D := diagonal ![2 + (2 : ℝ)⁻¹, 0]
    (M * D * Mt) 0 1 = -1 ∧ (-1 : ℝ) ≠ 1 ∧ M * D * Mt = !![(2 : ℝ), -1; -1, (2 : ℝ)⁻¹] ∧
    M * D * Mt ≠ !![(2 : ℝ), 1; 1, (2 : ℝ)⁻¹] ∧
    idempOrtho2Plus 2 * D * (idempOrtho2Plus 2)ᵀ = !![(2 : ℝ), 1; 1, (2 : ℝ)⁻¹] := by
  intro c s M Mt D
  obtain ⟨hp, h01, hne, hrep⟩ := erratum_idempotentPlus_rotation_sign_ne (σ := 2) (by norm_num)
  have ht : Mᵀ = Mt := by ext i j; fin_cases i <;> fin_cases j <;> simp [M, Mt]
  rw [ht] at hp h01 hne; rw [idempBlock2Plus_def] at hne hrep
  exact ⟨h01, by norm_num, hp, hne, hrep⟩

/-- Literal diagonal vector `diag(Ŝ, Î, D_δ - I_δ, E_η - I_η)` on line 572 for `Y = -X`. -/
noncomputable def idempDiagMinusPaperVec {ν μ δ η : ℕ} (s : Fin ν → ℝ)
    (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    (Fin ν × Fin 2) ⊕ (Fin μ × Fin 2) ⊕ Fin δ ⊕ Fin η → ℝ
  | Sum.inl (j, b) => if b = 0 then s j + (s j)⁻¹ else 0
  | Sum.inr (Sum.inl (_, b)) => if b = 0 then 2 else 0
  | Sum.inr (Sum.inr (Sum.inl i)) => ε₁ i - 1
  | Sum.inr (Sum.inr (Sum.inr i)) => ε₂ i - 1

/-- Definitional expansion of `idempDiagMinusPaperVec`. -/
theorem idempDiagMinusPaperVec_def {ν μ δ η : ℕ} (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ)
    (ε₂ : Fin η → ℝ) : idempDiagMinusPaperVec (ν := ν) (μ := μ) s ε₁ ε₂ = fun x ↦ match x with
      | Sum.inl (j, b) => if b = 0 then s j + (s j)⁻¹ else 0
      | Sum.inr (Sum.inl (_, b)) => if b = 0 then 2 else 0
      | Sum.inr (Sum.inr (Sum.inl i)) => ε₁ i - 1
      | Sum.inr (Sum.inr (Sum.inr i)) => ε₂ i - 1 := by
  funext x; rcases x with ⟨j, b⟩ | (⟨j, b⟩ | (i | i)) <;> rfl

@[simp, grind =] theorem idempDiagMinusPaperVec_b1 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ)
    (ε₂ : Fin η → ℝ) (j : Fin ν) (b : Fin 2) : idempDiagMinusPaperVec (μ := μ) (η := η) s ε₁ ε₂
      (Sum.inl (j, b)) = if b = 0 then s j + (s j)⁻¹ else 0 := by rfl
@[simp, grind =] theorem idempDiagMinusPaperVec_b2 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ)
    (ε₂ : Fin η → ℝ) (j : Fin μ) (b : Fin 2) : idempDiagMinusPaperVec (ν := ν) (δ := δ) (η := η)
      s ε₁ ε₂ (Sum.inr (Sum.inl (j, b))) = if b = 0 then 2 else 0 := by rfl
@[simp, grind =] theorem idempDiagMinusPaperVec_b3 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ)
    (ε₂ : Fin η → ℝ) (i : Fin δ) : idempDiagMinusPaperVec (ν := ν) (μ := μ) (η := η) s ε₁ ε₂
      (Sum.inr (Sum.inr (Sum.inl i))) = ε₁ i - 1 := by rfl
@[simp, grind =] theorem idempDiagMinusPaperVec_b4 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ)
    (ε₂ : Fin η → ℝ) (i : Fin η) : idempDiagMinusPaperVec (ν := ν) (μ := μ) (δ := δ) s ε₁ ε₂
      (Sum.inr (Sum.inr (Sum.inr i))) = ε₂ i - 1 := by rfl

/-- **Erratum 2(b) (concrete `1 × 1` `T - Σ` counterexample, lines 570–574)**:
for `ν = μ = η = 0, δ = 1, ε₁ = ![-1], A = !![(-1 : ℂ)]`, `D_δ - I_δ = !![(-2 : ℝ)] < 0`
and `(P₁ * P₂ * X) * D_paper * (P₁ * P₂ * (-X))ᵀ = !![(2 : ℝ)] ≠ !![(-2 : ℝ)]`. -/
theorem erratum_idempotentMinus_neg_X_counterexample :
    let h1 : 0 + 0 + 1 + (0 + 0 + 0) = 1 := rfl
    let s : Fin 0 → ℝ := Fin.elim0; let hs : ∀ j : Fin 0, 0 < s j := fun j ↦ j.elim0
    let ε₁ : Fin 1 → ℝ := ![(-1 : ℝ)]; let ε₂ : Fin 0 → ℝ := Fin.elim0
    let A : Matrix (Fin 1) (Fin 1) ℂ := !![(-1 : ℂ)]; let e := idempInterlacedEquiv 0 0 1 0 h1
    let P₁ : Matrix (Fin 1) (Fin 1) ℝ := idempPermP1 0 0 1 0 h1
    let P₂ : Matrix (Fin 1) (Fin 1) ℝ := idempPermP2 0 0 1 0 h1
    let X : Matrix (Fin 1) (Fin 1) ℝ := idempOrthoXMinus 0 0 1 0 h1 hs
    let Dp : Matrix (Fin 1) (Fin 1) ℝ := diagonal (idempDiagMinusPaperVec s ε₁ ε₂ ∘ e.symm)
    let Do : Matrix (Fin 1) (Fin 1) ℝ := diagonal (idempDiagMinusPosVec s ε₁ ε₂ ∘ e.symm)
    let lhs := P₁ * P₂ * X * Dp * (P₁ * P₂ * (-X))ᵀ
    let rhs := involTReal 0 0 1 0 h1 ε₁ ε₂ - involSigmaReal 0 0 1 0 h1 s
    let U₁ : Matrix (Fin 1) (Fin 1) ℂ := (1 : unitaryGroup (Fin 1) ℂ)
    IsInvolutory A ∧ involT 0 0 1 0 h1 ε₁ ε₂ = !![(-1 : ℂ)] ∧
    involSigma 0 0 1 0 h1 s = !![(1 : ℂ)] ∧ A = U₁ * involTSigma 0 0 1 0 h1 s ε₁ ε₂ * U₁ᴴ ∧
    involSignsD ε₁ - 1 = !![(-2 : ℝ)] ∧ (involSignsD ε₁ - 1) 0 0 < 0 ∧ Dp 0 0 < 0 ∧
    lhs = !![(2 : ℝ)] ∧ rhs = !![(-2 : ℝ)] ∧ lhs 0 0 = 2 ∧
    (involT 0 0 1 0 h1 ε₁ ε₂ - involSigma 0 0 1 0 h1 s) 0 0 = -2 ∧
    lhs ≠ rhs ∧ rhs = P₁ * P₂ * X * Do * (P₁ * P₂ * (-X))ᵀ := by
  intro h1 s hs ε₁ ε₂ A e P₁ P₂ X Dp Do lhs rhs U₁
  let Qorth := idempPermP1 0 0 1 0 h1 * idempPermP2 0 0 1 0 h1 * idempOrthoXMinus 0 0 1 0 h1 hs
  let Q : Matrix (Fin 1) (Fin 1) ℝ := Qorth
  have hb0 : (involBlockEquiv 0 0 1 0 h1).symm 0 = Sum.inr (Sum.inr (Sum.inl 0)) :=
    (Equiv.symm_apply_eq _).mpr (Fin.ext (by simp))
  have he0 : e.symm 0 = Sum.inr (Sum.inr (Sum.inl 0)) :=
    (Equiv.symm_apply_eq _).mpr (Fin.ext (by simp [e]))
  have hT : involT 0 0 1 0 h1 ε₁ ε₂ = !![(-1 : ℂ)] := by
    rw [involT_def, involTReal_def]; ext i j; fin_cases i; fin_cases j
    simp [hb0, involTBlock_entry, involSwapPerm_3, involSignVec_3, ε₁]
  have hS : involSigma 0 0 1 0 h1 s = !![(1 : ℂ)] := by
    rw [involSigma_def]; ext i j; fin_cases i; fin_cases j; simp [hb0, involSigmaVec_3]
  have hDδ : involSignsD ε₁ - 1 = !![(-2 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j; simp [involSignsD_eq, ε₁]; norm_num
  have hDp : Dp = !![(-2 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j; simp [Dp, he0, ε₁]; norm_num
  have hQ00 : Q 0 0 * Q 0 0 = 1 := by
    simpa [Q, Matrix.mul_apply, transpose_apply] using
      congr_fun₂ ((mem_orthogonalGroup_iff _ _).mp Qorth.property) 0 0
  have hLHS : lhs = !![(2 : ℝ)] := by
    change Q * Dp * (P₁ * P₂ * (-X))ᵀ = _
    rw [show P₁ * P₂ * (-X) = -Q by simp [P₁, P₂, X, Q, Qorth],
      transpose_neg, Matrix.mul_neg, hDp]; ext i j; fin_cases i; fin_cases j
    simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.isValue,
      transpose_apply, of_apply, cons_val', cons_val_fin_one]
    calc -(Q 0 0 * (-2) * Q 0 0) = 2 * (Q 0 0 * Q 0 0) := by ring
      _ = 2 := by rw [hQ00, mul_one]
  have hRHS : rhs = !![(-2 : ℝ)] := by
    dsimp only [rhs]; rw [involTReal_def, involSigmaReal_def]; ext i j; fin_cases i; fin_cases j
    simp [hb0, involTBlock_entry, involSwapPerm_3, involSignVec_3, involSigmaVec_3, ε₁]; norm_num
  have hinvA : IsInvolutory A := by
    rw [isInvolutory_iff, sq]; ext i j; fin_cases i; fin_cases j; simp [A]
  have hA_svd : A = U₁ * involTSigma 0 0 1 0 h1 s ε₁ ε₂ * U₁ᴴ := by
    rw [involTSigma_def, hT, hS]; ext i j; fin_cases i; fin_cases j; simp [A, U₁]
  exact ⟨hinvA, hT, hS, hA_svd, hDδ, by rw [hDδ]; norm_num, by rw [hDp]; norm_num, hLHS, hRHS,
    by rw [hLHS]; rfl, by rw [hT, hS]; simp; norm_num,
    fun h ↦ by have h0 := congr_fun₂ h 0 0; rw [hLHS, hRHS] at h0; norm_num at h0,
    involTReal_sub_sigma_eq_svd 0 0 1 0 h1 hs ε₁ ε₂⟩

/-- **Erratum 2(b) (general `-` sign failure whenever `D_δ ≠ I_δ`, lines 570–574)**:
for any block sizes `ν, μ, δ, η`, `s > 0`, `±1` vectors `ε₁, ε₂` with `ε₁ i₀ = -1`,
`(D_δ - I_δ) i₀ i₀ = -2 < 0` and the literal `Y = -X` identity on line 572 fails. -/
theorem erratum_idempotentMinus_neg_X_ne_of_neg_sign (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j)
    {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1)
    {i₀ : Fin δ} (hi₀ : ε₁ i₀ = -1) :
    let e := idempInterlacedEquiv ν μ δ η h
    let P₁ : Matrix (Fin n) (Fin n) ℝ := idempPermP1 ν μ δ η h
    let P₂ : Matrix (Fin n) (Fin n) ℝ := idempPermP2 ν μ δ η h
    let X : Matrix (Fin n) (Fin n) ℝ := idempOrthoXMinus ν μ δ η h hs
    let Dp : Matrix (Fin n) (Fin n) ℝ := diagonal (idempDiagMinusPaperVec s ε₁ ε₂ ∘ e.symm)
    (involSignsD ε₁ - 1) i₀ i₀ = -2 ∧ (involSignsD ε₁ - 1) i₀ i₀ < 0 ∧
    P₁ * P₂ * X * Dp * (P₁ * P₂ * (-X))ᵀ ≠
      involTReal ν μ δ η h ε₁ ε₂ - involSigmaReal ν μ δ η h s := by
  intro e P₁ P₂ X Dp; let e₀ := involBlockEquiv ν μ δ η h
  let Qorth := idempPermP1 ν μ δ η h * idempPermP2 ν μ δ η h * idempOrthoXMinus ν μ δ η h hs
  let Q : Matrix (Fin n) (Fin n) ℝ := Qorth
  have hQtQ : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).mp Qorth.property
  have hDδ : (involSignsD ε₁ - 1) i₀ i₀ = -2 := by simp [involSignsD_eq, hi₀]; norm_num
  refine ⟨hDδ, by rw [hDδ]; norm_num, fun heq ↦ ?_⟩
  have htr_lhs : (Q * Dp * (P₁ * P₂ * (-X))ᵀ).trace = -Dp.trace := by
    rw [show P₁ * P₂ * (-X) = -Q by simp [P₁, P₂, X, Q, Qorth], transpose_neg, Matrix.mul_neg,
      Matrix.trace_neg, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul]
  have htr_Dp : Dp.trace = (∑ j : Fin ν, s j) + (∑ j : Fin ν, (s j)⁻¹) +
      (Fintype.card (Fin μ) : ℝ) * 2 + (∑ i : Fin δ, (ε₁ i - 1)) +
      (∑ i : Fin η, (ε₂ i - 1)) := by
    rw [Matrix.trace_diagonal]; dsimp only [Function.comp_def]
    rw [e.symm.sum_comp (idempDiagMinusPaperVec s ε₁ ε₂)]
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, add_assoc]
  have htr_T :
      (involTReal ν μ δ η h ε₁ ε₂).trace = (∑ i : Fin δ, ε₁ i) + (∑ i : Fin η, ε₂ i) := by
    simp only [Matrix.trace, Matrix.diag, involTReal_def, reindex_apply, submatrix_apply]
    rw [e₀.symm.sum_comp (fun x ↦ involTBlock ν μ δ η ε₁ ε₂ x x)]
    simp [Fintype.sum_sum_type, involTBlock_entry, involSwapPerm_1, involSwapPerm_2,
      involSwapPerm_3, involSwapPerm_4, involSwapPerm_5, involSwapPerm_6,
      involSignVec_3, involSignVec_6]
  have htr_S : (involSigmaReal ν μ δ η h s).trace = (∑ j : Fin ν, s j) +
      (Fintype.card (Fin μ) : ℝ) + (Fintype.card (Fin δ) : ℝ) + (∑ j : Fin ν, (s j)⁻¹) +
      (Fintype.card (Fin μ) : ℝ) + (Fintype.card (Fin η) : ℝ) := by
    rw [involSigmaReal_def, Matrix.trace_diagonal, e₀.symm.sum_comp (involSigmaVec s)]
    simp [Fintype.sum_sum_type, involSigmaVec_1, involSigmaVec_2, involSigmaVec_3,
      involSigmaVec_4, involSigmaVec_5, involSigmaVec_6, Finset.sum_const, nsmul_eq_mul,
      add_assoc]
  have htr_eq := congrArg Matrix.trace heq
  change (Q * Dp * (P₁ * P₂ * (-X))ᵀ).trace = _ at htr_eq
  rw [htr_lhs, Matrix.trace_sub, htr_Dp, htr_T, htr_S] at htr_eq
  have hsum : (∑ i : Fin δ, (ε₁ i - 1)) + (∑ i : Fin η, (ε₂ i - 1)) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at htr_eq ⊢; linarith
  have hs1 : ∑ i ∈ Finset.univ.erase i₀, (ε₁ i - 1) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ by rcases hε₁ i with h1 | h1 <;> rw [h1] <;> norm_num
  have hs2 : ∑ i : Fin η, (ε₂ i - 1) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ by rcases hε₂ i with h1 | h1 <;> rw [h1] <;> norm_num
  have hsplit := (Finset.add_sum_erase Finset.univ (fun i ↦ ε₁ i - 1) (Finset.mem_univ i₀)).symm
  rw [hsplit, hi₀] at hsum; linarith

/-! ### 3. Erratum 3: Section 2 Horn–Sergeichuk Discussion (lines 632–634) -/
/-- **Erratum 3 (concrete counterexample to lines 632–634)**:
`A = !![0, (2 : ℂ); (2 : ℂ)⁻¹, 0]` (`τ = 2, μ = 1/4`) is involutory and diagonalizable
(`IsConj A (diagonal ![-1, 1])`), yet non-normal, hence **not** unitarily diagonalizable. -/
theorem erratum_hornsergeichuk_not_unitarily_diagonalizable :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, (2 : ℂ); (2 : ℂ)⁻¹, 0]
    IsInvolutory A ∧ (Aᴴ * A) 0 0 = (4 : ℂ)⁻¹ ∧ (A * Aᴴ) 0 0 = 4 ∧ Aᴴ * A ≠ A * Aᴴ ∧
    (¬ ∃ (U : unitaryGroup (Fin 2) ℂ) (d : Fin 2 → ℂ),
      A = (U : Matrix (Fin 2) (Fin 2) ℂ) * diagonal d * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) ∧
    IsConj A (diagonal ![(-1 : ℂ), 1]) := by
  intro A
  have hA : IsInvolutory A := by
    rw [isInvolutory_iff, sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have hL : (Aᴴ * A) 0 0 = (4 : ℂ)⁻¹ := by
    simp [A, Matrix.mul_apply, conjTranspose_apply, Complex.conj_ofNat]; norm_num
  have hR : (A * Aᴴ) 0 0 = 4 := by
    simp [A, Matrix.mul_apply, conjTranspose_apply, Complex.conj_ofNat]; norm_num
  have hnn : Aᴴ * A ≠ A * Aᴴ := fun h ↦ by
    have h00 := congr_fun₂ h 0 0; rw [hL, hR] at h00; norm_num at h00
  let S : Matrix (Fin 2) (Fin 2) ℂ := !![2, 2; -1, 1]
  let Sinv : Matrix (Fin 2) (Fin 2) ℂ := (4 : ℂ)⁻¹ • !![1, -2; 1, 2]
  have hSS : S * Sinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Sinv, Matrix.mul_apply] <;> norm_num
  have hSS' : Sinv * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Sinv, Matrix.mul_apply] <;> norm_num
  refine ⟨hA, hL, hR, hnn, fun ⟨_, _, hU⟩ ↦ hnn (isStarNormal_of_unitarily_diagonalizable hU),
    IsConj.symm ⟨⟨S, Sinv, hSS, hSS'⟩, ?_⟩⟩
  change S * diagonal ![(-1 : ℂ), 1] = A * S
  ext i j; fin_cases i <;> fin_cases j <;> simp [A, S, Matrix.mul_apply]

/-- **Erratum 3 (general `2 × 2` Horn–Sergeichuk block counterexample, lines 632–634)**:
every `B = (τ : ℂ) • !![0, 1; ((τ : ℂ) ^ 2)⁻¹, 0]` with `1 < τ` is involutory yet non-normal and
never unitarily diagonalizable. -/
theorem erratum_hsTwoBlock_not_unitarily_diagonalizable {τ : ℝ} (hτ : 1 < τ) :
    let B : Matrix (Fin 2) (Fin 2) ℂ := (τ : ℂ) • !![0, 1; ((τ : ℂ) ^ 2)⁻¹, 0]
    IsInvolutory B ∧ Bᴴ * B ≠ B * Bᴴ ∧
    ¬ ∃ (U : unitaryGroup (Fin 2) ℂ) (d : Fin 2 → ℂ),
      B = (U : Matrix (Fin 2) (Fin 2) ℂ) * diagonal d * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  intro B; have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hB : IsInvolutory B := by
    rw [isInvolutory_iff, sq]; ext i j
    (fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]) <;> field_simp [hτc]
  have hL : (Bᴴ * B) 0 0 = (((τ⁻¹) ^ 2 : ℝ) : ℂ) := by
    simp [B, Matrix.mul_apply, conjTranspose_apply]; field_simp [hτc]
  have hR : (B * Bᴴ) 0 0 = ((τ ^ 2 : ℝ) : ℂ) := by
    simp [B, Matrix.mul_apply, conjTranspose_apply]; ring
  have hnn : Bᴴ * B ≠ B * Bᴴ := fun h ↦ by
    have h00 : (τ⁻¹) ^ 2 = τ ^ 2 := Complex.ofReal_inj.mp (by rw [← hL, ← hR, h])
    have h1 := inv_lt_one_of_one_lt₀ hτ; have h2 := inv_nonneg.mpr (by linarith : 0 ≤ τ)
    nlinarith [sq_nonneg τ, sq_nonneg (τ⁻¹)]
  exact ⟨hB, hnn, fun ⟨_, _, hU⟩ ↦ hnn (isStarNormal_of_unitarily_diagonalizable hU)⟩

/-! ### 4. Erratum 4: Skew-Involutory `T` Sign Error (Section 3, lines 659–680) -/
/-- Literal sign vector in lines 660–666 (`-1` on top `(ν, μ)`, `+1` on bottom `(ν, μ)`,
`Complex.I * ε₁` on `δ`, `Complex.I * ε₂` on `η`), opposite on `(ν, μ)` to `skewInvolSignVec`. -/
def skewInvolTSignVecPaper {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η → ℂ
  | Sum.inl _ => -1 | Sum.inr (Sum.inl _) => -1
  | Sum.inr (Sum.inr (Sum.inl i)) => Complex.I * (ε₁ i : ℂ)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => Complex.I * (ε₂ i : ℂ)

/-- Definitional expansion of `skewInvolTSignVecPaper`. -/
theorem skewInvolTSignVecPaper_def {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    skewInvolTSignVecPaper (ν := ν) (μ := μ) ε₁ ε₂ = fun x ↦ match x with
      | Sum.inl _ => -1 | Sum.inr (Sum.inl _) => -1
      | Sum.inr (Sum.inr (Sum.inl i)) => Complex.I * (ε₁ i : ℂ)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => 1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => Complex.I * (ε₂ i : ℂ) := by
  funext x; rcases x with _ | _ | _ | _ | _ | _ <;> rfl

/-- Literal matrix `T` from Section 3 (lines 660–666), with `-I_{ν+μ}` top-right and `+I_{ν+μ}`
bottom-left. -/
def skewInvolTPaper (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.reindex (involBlockEquiv ν μ δ η h) (involBlockEquiv ν μ δ η h) (Matrix.of fun i j ↦
    if involSwapPerm ν μ δ η i = j then skewInvolTSignVecPaper ε₁ ε₂ i else 0)

/-- Definitional expansion of `skewInvolTPaper`. -/
theorem skewInvolTPaper_def (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) : skewInvolTPaper ν μ δ η h ε₁ ε₂ =
      Matrix.reindex (involBlockEquiv ν μ δ η h) (involBlockEquiv ν μ δ η h)
        (Matrix.of fun i j ↦
          if involSwapPerm ν μ δ η i = j then skewInvolTSignVecPaper ε₁ ε₂ i else 0) := by rfl

@[simp, grind =] theorem skewInvolTPaper_apply (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (i j : Fin n) :
    skewInvolTPaper ν μ δ η h ε₁ ε₂ i j =
      if involSwapPerm ν μ δ η ((involBlockEquiv ν μ δ η h).symm i) =
        (involBlockEquiv ν μ δ η h).symm j
      then skewInvolTSignVecPaper ε₁ ε₂ ((involBlockEquiv ν μ δ η h).symm i) else 0 := by rfl

/-- **Erratum 4 (general discrepancy for `ν > 0`, lines 659–680)**: for any canonical SVD
satisfying `U = V * skewInvolT` and `A = U * involSigma * Vᴴ`, whenever `0 < ν` and
`s ⟨0, hν⟩ ≠ 0`, `V * skewInvolTPaper ≠ U` and `V * skewInvolTPaper * involSigma * Vᴴ ≠ A`. -/
theorem erratum_skewInvolTPaper_ne_of_pos {n ν μ δ η : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (hν : 0 < ν)
    {A : Matrix (Fin n) (Fin n) ℂ} {U V : unitaryGroup (Fin n) ℂ}
    {s : Fin ν → ℝ} (hs : s ⟨0, hν⟩ ≠ 0) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ)
    (hUV : (U : Matrix (Fin n) (Fin n) ℂ) =
      (V : Matrix (Fin n) (Fin n) ℂ) * skewInvolT ν μ δ η h ε₁ ε₂)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η h s *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    (V : Matrix (Fin n) (Fin n) ℂ) * skewInvolTPaper ν μ δ η h ε₁ ε₂ ≠
        (U : Matrix (Fin n) (Fin n) ℂ) ∧
      (V : Matrix (Fin n) (Fin n) ℂ) * skewInvolTPaper ν μ δ η h ε₁ ε₂ *
          involSigma ν μ δ η h s * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ≠ A := by
  let j₀ : Fin ν := ⟨0, hν⟩; let i0 : Fin n := involBlockEquiv ν μ δ η h (Sum.inl j₀)
  let i3 : Fin n := involBlockEquiv ν μ δ η h (Sum.inr (Sum.inr (Sum.inr (Sum.inl j₀))))
  have hVhV : (V : Matrix (Fin n) (Fin n) ℂ)ᴴ * (V : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    mem_unitaryGroup_iff'.mp V.property
  have hcancel : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ * ((V : Matrix (Fin n) (Fin n) ℂ) * M) = M := fun M ↦ by
    rw [← Matrix.mul_assoc, hVhV, Matrix.one_mul]
  have hTp : skewInvolTPaper ν μ δ η h ε₁ ε₂ i3 i0 = 1 := by
    rw [skewInvolTPaper_apply]; simp [i3, i0, involSwapPerm_4, skewInvolTSignVecPaper]
  have hTr : skewInvolT ν μ δ η h ε₁ ε₂ i3 i0 = -1 := by
    rw [skewInvolT_apply]; simp [i3, i0, involSwapPerm_4, skewInvolSignVec_b4]
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩
  · rw [hUV] at hEq
    have hmul := congrArg ((V : Matrix (Fin n) (Fin n) ℂ)ᴴ * ·) hEq; simp only [hcancel] at hmul
    have hent := congr_fun₂ hmul i3 i0; rw [hTp, hTr] at hent; norm_num at hent
  · rw [hA, hUV] at hEq
    have hmul := congrArg (fun M ↦
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ * M * (V : Matrix (Fin n) (Fin n) ℂ)) hEq
    simp only [Matrix.mul_assoc, hVhV, Matrix.mul_one, hcancel] at hmul
    have hent := congr_fun₂ hmul i3 i0
    rw [involSigma_def, Matrix.mul_diagonal, Matrix.mul_diagonal, hTp, hTr] at hent
    simp only [i0, Equiv.symm_apply_apply, involSigmaVec_1, one_mul, neg_one_mul] at hent
    exact Complex.ofReal_ne_zero.mpr hs ((mul_eq_zero.mp
      (by linear_combination hent : (2 : ℂ) * (s j₀ : ℂ) = 0)).resolve_left two_ne_zero)

private lemma skew1000_mats :
    let h2 : 1 + 0 + 0 + (1 + 0 + 0) = 2 := rfl
    skewInvolT 1 0 0 0 h2 Fin.elim0 Fin.elim0 = !![0, (1 : ℂ); -1, 0] ∧
    skewInvolTPaper 1 0 0 0 h2 Fin.elim0 Fin.elim0 = !![0, (-1 : ℂ); 1, 0] ∧
    involSigma 1 0 0 0 h2 ![(2 : ℝ)] = diagonal ![(2 : ℂ), (2 : ℂ)⁻¹] := by
  have he0 : (involBlockEquiv 1 0 0 0 rfl).symm 0 = Sum.inl 0 :=
    (Equiv.symm_apply_eq _).mpr (Fin.ext (by simp))
  have he1 : (involBlockEquiv 1 0 0 0 rfl).symm 1 = Sum.inr (Sum.inr (Sum.inr (Sum.inl 0))) :=
    (Equiv.symm_apply_eq _).mpr (Fin.ext (by simp))
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [skewInvolT_apply, he0, he1,
      involSwapPerm_1, involSwapPerm_4, skewInvolSignVec_b1, skewInvolSignVec_b4],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [skewInvolTPaper_apply, he0, he1,
      involSwapPerm_1, involSwapPerm_4, skewInvolTSignVecPaper],
    by ext i j; fin_cases i <;> fin_cases j <;>
      simp [involSigma_def, he0, he1, involSigmaVec_1, involSigmaVec_4]⟩

/-- **Erratum 4 (concrete `2 × 2` witnesses for `T_paper` vs `skewInvolT`, lines 659–680)**:
for `ν = 1, μ = δ = η = 0, Sig = diagonal ![2, 2⁻¹]`:
(i) on `A = !![0, -2⁻¹; 2, 0]` with `U = !![0, 1; 1, 0]`, `V = !![1, 0; 0, -1]`,
`A = U * Sig * Vᴴ` and `V * skewInvolT = U`, whereas `V * skewInvolTPaper = -U ≠ U` and
`V * skewInvolTPaper * Sig * Vᴴ = -A ≠ A`;
(ii) on `A' = !![0, 2; -2⁻¹, 0]` with `U' = 1`, `V' = !![0, -1; 1, 0]`,
`A' = U' * Sig * V'ᴴ` and `V' * skewInvolT = U'`, whereas `V' * skewInvolTPaper = -1 = -U' ≠ U'`
and `V' * skewInvolTPaper * Sig * V'ᴴ = -A' ≠ A'`. -/
theorem erratum_skewInvolutory_T_sign_witness :
    let h2 : 1 + 0 + 0 + (1 + 0 + 0) = 2 := rfl
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, -(2 : ℂ)⁻¹; 2, 0]
    let A' : Matrix (Fin 2) (Fin 2) ℂ := !![0, (2 : ℂ); -(2 : ℂ)⁻¹, 0]
    let U : unitaryGroup (Fin 2) ℂ := ⟨!![0, 1; 1, 0], by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose]; ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
    let V : unitaryGroup (Fin 2) ℂ := ⟨!![1, 0; 0, -1], by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose]; ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
    let U' : unitaryGroup (Fin 2) ℂ := 1
    let V' : unitaryGroup (Fin 2) ℂ := ⟨!![0, -1; 1, 0], by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose]; ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
    let ε₁ : Fin 0 → ℝ := Fin.elim0; let ε₂ : Fin 0 → ℝ := Fin.elim0
    let Sig := involSigma 1 0 0 0 h2 ![(2 : ℝ)]
    let Um : Matrix (Fin 2) (Fin 2) ℂ := U; let Vm : Matrix (Fin 2) (Fin 2) ℂ := V
    let U'm : Matrix (Fin 2) (Fin 2) ℂ := U'; let V'm : Matrix (Fin 2) (Fin 2) ℂ := V'
    let Tr := skewInvolT 1 0 0 0 h2 ε₁ ε₂; let Tp := skewInvolTPaper 1 0 0 0 h2 ε₁ ε₂
    IsSkewInvolutory A ∧ IsSkewInvolutory A' ∧ Sig = diagonal ![(2 : ℂ), (2 : ℂ)⁻¹] ∧
    A = Um * Sig * Vmᴴ ∧ Vm * Tr = Um ∧ Vm * Tr * Sig * Vmᴴ = A ∧
    Vm * Tp = -Um ∧ Vm * Tp ≠ Um ∧ Vm * Tp * Sig * Vmᴴ = -A ∧ Vm * Tp * Sig * Vmᴴ ≠ A ∧
    A' = U'm * Sig * V'mᴴ ∧ V'm * Tr = U'm ∧ V'm * Tr * Sig * V'mᴴ = A' ∧
    V'm * Tp = -1 ∧ V'm * Tp = -U'm ∧ V'm * Tp ≠ U'm ∧
    V'm * Tp * Sig * V'mᴴ = -A' ∧ V'm * Tp * Sig * V'mᴴ ≠ A' := by
  intro h2 A A' U V U' V' ε₁ ε₂ Sig Um Vm U'm V'm Tr Tp
  obtain ⟨hT, hTp, hSig⟩ := skew1000_mats
  have hSVD : A = Um * Sig * Vmᴴ := by
    rw [show Sig = diagonal ![(2 : ℂ), (2 : ℂ)⁻¹] from hSig]; ext i j; fin_cases i <;>
      fin_cases j <;> simp [A, Um, U, Vm, V, Matrix.mul_apply, vecMul, dotProduct,
        conjTranspose_apply]
  have hVT : Vm * Tr = Um := by
    rw [show Tr = !![0, (1 : ℂ); -1, 0] from hT]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Um, U, Vm, V, Matrix.mul_apply]
  have hVTp : Vm * Tp = -Um := by
    rw [show Tp = !![0, (-1 : ℂ); 1, 0] from hTp]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Um, U, Vm, V, Matrix.mul_apply]
  have hSVD' : A' = U'm * Sig * V'mᴴ := by
    rw [show Sig = diagonal ![(2 : ℂ), (2 : ℂ)⁻¹] from hSig]; ext i j; fin_cases i <;>
      fin_cases j <;> simp [A', U'm, U', V'm, V', Matrix.mul_apply, conjTranspose_apply]
  have hVT' : V'm * Tr = U'm := by
    rw [show Tr = !![0, (1 : ℂ); -1, 0] from hT]; ext i j
    fin_cases i <;> fin_cases j <;> simp [U'm, U', V'm, V', Matrix.mul_apply]
  have hVTp' : V'm * Tp = -1 := by
    rw [show Tp = !![0, (-1 : ℂ); 1, 0] from hTp]; ext i j
    fin_cases i <;> fin_cases j <;> simp [V'm, V', Matrix.mul_apply]
  obtain ⟨hne1, hne2⟩ := erratum_skewInvolTPaper_ne_of_pos h2 zero_lt_one (by norm_num) ε₁ ε₂
    hVT.symm hSVD
  obtain ⟨hne1', hne2'⟩ := erratum_skewInvolTPaper_ne_of_pos h2 zero_lt_one (by norm_num) ε₁ ε₂
    hVT'.symm hSVD'
  refine ⟨?_, ?_, hSig, hSVD, hVT, by rw [hVT, ← hSVD], hVTp, hne1,
    by rw [hVTp, Matrix.neg_mul, Matrix.neg_mul, ← hSVD], hne2,
    hSVD', hVT', by rw [hVT', ← hSVD'], hVTp', hVTp', hne1',
    by rw [hVTp', Matrix.neg_mul, Matrix.neg_mul,
         show (1 : Matrix _ _ ℂ) = U'm from rfl, ← hSVD'],
    hne2'⟩
  · rw [isSkewInvolutory_iff, sq]; ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  · rw [isSkewInvolutory_iff, sq]; ext i j
    fin_cases i <;> fin_cases j <;> simp [A', Matrix.mul_apply]

/-! ### 5. Erratum 5: Section 4 `λ = ±1` Remark under Theorem 9 (line 827) -/
/-- **Erratum 5 (minor `λ = ±1` remark in Section 4, line 827)**: Eq. (4.3) restricts
`0 ≤ t`, so `(starRingEnd ℂ) (t : ℂ) * (t : ℂ) = 1 ∧ 0 ≤ t ↔ t = 1`; `t = -1` is unitarily
congruent to `1` via `U = !![Complex.I]`, though not unitarily `H`-congruent. -/
theorem erratum_hornsergeichuk2_one_block_nonneg :
    (∀ t : ℝ, (starRingEnd ℂ) (t : ℂ) * (t : ℂ) = 1 ↔ t = 1 ∨ t = -1) ∧
    (∀ t : ℝ, ((starRingEnd ℂ) (t : ℂ) * (t : ℂ) = 1 ∧ 0 ≤ t) ↔ t = 1) ∧
    (∀ t : ℝ, (IsConinvolutory !![(t : ℂ)] ∧ 0 ≤ t) ↔ t = 1) ∧
    (∃ U : unitaryGroup (Fin 1) ℂ, !![(-1 : ℂ)] =
      (U : Matrix (Fin 1) (Fin 1) ℂ) * !![(1 : ℂ)] * (U : Matrix (Fin 1) (Fin 1) ℂ)ᵀ) ∧
    IsUnitarilyCongruent !![(-1 : ℂ)] !![(1 : ℂ)] ∧
    ¬ IsUnitarilyHCongruent !![(-1 : ℂ)] !![(1 : ℂ)] := by
  have h1 : ∀ t : ℝ, (starRingEnd ℂ) (t : ℂ) * (t : ℂ) = 1 ↔ t = 1 ∨ t = -1 := fun t ↦ by
    rw [Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow, ← Complex.ofReal_one,
      Complex.ofReal_inj, sq_eq_one_iff]
  have h2 : ∀ t : ℝ, ((starRingEnd ℂ) (t : ℂ) * (t : ℂ) = 1 ∧ 0 ≤ t) ↔ t = 1 := fun t ↦ by
    rw [h1 t]
    exact ⟨fun ⟨ht, _⟩ ↦ ht.resolve_right (by linarith), fun h ↦ ⟨Or.inl h, by linarith⟩⟩
  have h3 : ∀ t : ℝ, (IsConinvolutory !![(t : ℂ)] ∧ 0 ≤ t) ↔ t = 1 := fun t ↦ by
    rw [isConinvolutory_iff, show (!![(t : ℂ)] * (!![(t : ℂ)]).map (starRingEnd ℂ) = 1) ↔
        (starRingEnd ℂ) (t : ℂ) * (t : ℂ) = 1 from
      ⟨fun h ↦ by simpa [Matrix.mul_apply, mul_comm] using congr_fun₂ h 0 0,
       fun h ↦ by ext i j; fin_cases i; fin_cases j; simpa [Matrix.mul_apply, mul_comm] using h⟩]
    exact h2 t
  let U : unitaryGroup (Fin 1) ℂ := ⟨!![Complex.I], by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, conjTranspose_apply, Complex.conj_I]⟩
  have hU : !![(-1 : ℂ)] =
      (U : Matrix (Fin 1) (Fin 1) ℂ) * !![(1 : ℂ)] * (U : Matrix (Fin 1) (Fin 1) ℂ)ᵀ := by
    ext i j; fin_cases i; fin_cases j; simp [U, Matrix.mul_apply]
  have hnot : ¬ IsUnitarilyHCongruent !![(-1 : ℂ)] !![(1 : ℂ)] := fun ⟨W, hW⟩ ↦ by
    have hW1 : (W : Matrix (Fin 1) (Fin 1) ℂ) * (W : Matrix (Fin 1) (Fin 1) ℂ)ᴴ = 1 :=
      mem_unitaryGroup_iff.mp W.property
    have h11 : (!![(1 : ℂ)] : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    have hmul := congr_fun₂ (hW.trans (by rw [h11, Matrix.mul_one, hW1])) 0 0
    simp at hmul; norm_num at hmul
  exact ⟨h1, h2, h3, ⟨U, hU⟩, isUnitarilyCongruent_iff.mpr ⟨U, hU⟩, hnot⟩
end Papers.arxiv_1905_11106
