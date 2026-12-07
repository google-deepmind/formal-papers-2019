module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Guerrini, R. Lebreton, I. Zappatore,
   "Polynomial Linear System Solving with Errors by Simultaneous Polynomial Reconstruction of
   Interleaved Reed-Solomon Codes", arXiv:1907.04401 (v1), https://arxiv.org/abs/1907.04401,
   DOI: https://doi.org/10.1109/ISIT.2019.8849582. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.InterleavedReedSolomon.BKY
public import PaperLib.InformationTheory.Coding.InterleavedReedSolomon.BMS
public import PaperLib.InformationTheory.Coding.InterleavedReedSolomon.Basic
public import Papers.arxiv_1907_04401.LinearSystemSetup

import Mathlib.RingTheory.Polynomial.DegreeLT
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# GLZ Evaluation Threshold, Pointwise Kernel Reduction, and Key-Equation Matrix

Formalization of Section 2 (Definition 1, Remark 1, Eq. (5), Theorems 2–3 via `PaperLib`) and
Section 3 (Eqs. (6)–(9), Remarks 2–3, Proposition 1, and Lemma 1) of E. Guerrini, R. Lebreton, and
I. Zappatore, *Polynomial Linear System Solving with Errors by Simultaneous Polynomial
Reconstruction of Interleaved Reed-Solomon Codes* (`arXiv:1907.04401v1`), under standard Lean
axioms.

## Main declarations

* `IsSPRInstance`, `sprKeyEquationMatrix`, `sprKeyEquationMatrix_apply_inl`,
  `sprKeyEquationMatrix_apply_inr`, `spr_bky_unique_kernel_prob_bound`,
  `spr_bms_unique_kernel_prob_bound`: recalls of Definition 1, Eq. (5), Theorem 2 (BKY), and
  Theorem 3 (BMS) from `PaperLib.InformationTheory.Coding.InterleavedReedSolomon`.
* `lGLZ`, `lGLZ_def`, `le_lGLZ_iff`, `mul_sub_ge_of_lGLZ_le`, `lGLZ_le_lBK`: the evaluation-point
  bound `L_GLZ = df + e + 1 + dg + (e + n - 1) / n`, its integer inequality equivalence
  `n * (L - (df + dg + e + 1)) ≥ e`, and its comparison `L_GLZ ≤ L_BK` against Kaltofen–Boyer.
* `augCoeffMat`, `rank_augCoeffMat_eq_of_square`, `rank_augCoeffMat_cases`,
  `kernel_generator_ratio_eq`, `extractedPointwiseSol`,
  `extractedPointwiseSol_eq_of_not_mem_errorSet`: augmented local linear system `[A_l | -b_l]`,
  rank and kernel-dimension analysis in square and rectangular regimes, and recovery of
  `f(α_l) / g(α_l)` at error-free evaluation points.
* `IsGLZKeySolution`, `glzKeyEqMatrix`, `glzKeyPolyKer`, `kerGlzKeyEqEquiv`,
  `glzKeyEqMatrix_eq_sprKeyEquationMatrix_of_dg_zero`, `glzErrorLocatorSolution`,
  `glzErrorLocatorSolution_mem_ker`, `one_le_finrank_ker_glzKeyEqMatrix`: the GLZ homogeneous key
  equations, their coefficient matrix `M_y`, bridge to `Coding.sprKeyEquationMatrix` when `g = 1`
  (Remark 1), and canonical error-locator kernel vector `(Λ f, Λ g)`.
* `glzSpliceY`, `exists_finrank_ker_glzKeyEqMatrix_eq_one`: deterministic planted error assignment
  `y_E°` producing a `1`-dimensional right kernel of `M_y` when `L ≥ L_GLZ` (Lemma 1).

## Source correspondence

* `arXiv:1907.04401v1`:
  * Section 2, Definition 1 (`main.tex:169-180`): `IsSPRInstance`.
  * Section 2, Remark 1 (`main.tex:186-195`) and Eq. (5) (`main.tex:198-204`):
    `sprKeyEquationMatrix`, `sprKeyEquationMatrix_apply_inl`, `sprKeyEquationMatrix_apply_inr`,
    `glzKeyEqMatrix_eq_sprKeyEquationMatrix_of_dg_zero`.
  * Section 2, Theorem 2 (`main.tex:208-219`): `spr_bky_unique_kernel_prob_bound`.
  * Section 2, Theorem 3 (`main.tex:230-241`): `spr_bms_unique_kernel_prob_bound`.
  * Section 3, Eq. (6) (`main.tex:282-284`) and Remark 2 (`main.tex:296-301`): `lGLZ`,
    `le_lGLZ_iff`, `mul_sub_ge_of_lGLZ_le`, `lGLZ_le_lBK`.
  * Section 3, Eq. (7) (`main.tex:308-310`), Remark 3 (`main.tex:312-317`), Proposition 1
    (`main.tex:319-326`), and Eq. (8) (`main.tex:336-338`): `augCoeffMat`,
    `rank_augCoeffMat_eq_of_square`, `rank_augCoeffMat_cases`, `kernel_generator_ratio_eq`,
    `extractedPointwiseSol`, `extractedPointwiseSol_eq_of_not_mem_errorSet`.
  * Section 3, Eq. (9) (`main.tex:359-365`) and `M_y` (`main.tex:380-391`): `IsGLZKeySolution`,
    `glzKeyEqMatrix`, `kerGlzKeyEqEquiv`, `glzErrorLocatorSolution_mem_ker`,
    `one_le_finrank_ker_glzKeyEqMatrix`.
  * Section 3, Lemma 1 (`main.tex:413-415`): `glzSpliceY`,
    `exists_finrank_ker_glzKeyEqMatrix_eq_one`.
-/

public section

noncomputable section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_1907_04401

section SPRRecall

/-- **Definition 1** (Simultaneous Polynomial Reconstruction, `main.tex:169-180`): recall of
`Coding.IsSPRInstance` from `PaperLib.InformationTheory.Coding.InterleavedReedSolomon.Basic`. -/
abbrev IsSPRInstance := @Coding.IsSPRInstance

/-- **Eq. (5)** (`main.tex:198-204`): key-equation matrix for Simultaneous
Polynomial Reconstruction, recalled from
`PaperLib.InformationTheory.Coding.InterleavedReedSolomon.Basic`. -/
abbrev sprKeyEquationMatrix := @Coding.sprKeyEquationMatrix

/-- Left-block entry of `sprKeyEquationMatrix` at column `Sum.inl (i', d)`, recalled from
`PaperLib.InformationTheory.Coding.InterleavedReedSolomon.Basic`. -/
theorem sprKeyEquationMatrix_apply_inl {F ι : Type*} [Field F] (α : ι → F) (r k e : ℕ)
    (y : Matrix (Fin r) ι F) (i : Fin r) (j : ι) (i' : Fin r) (d : Fin (k + e)) :
    sprKeyEquationMatrix α r k e y (i, j) (Sum.inl (i', d)) =
      if i = i' then (α j) ^ (d : ℕ) else 0 :=
  Coding.sprKeyEquationMatrix_apply_inl α r k e y i j i' d

/-- Right-block entry of `sprKeyEquationMatrix` at column `Sum.inr d`, recalled from
`PaperLib.InformationTheory.Coding.InterleavedReedSolomon.Basic`. -/
theorem sprKeyEquationMatrix_apply_inr {F ι : Type*} [Field F] (α : ι → F) (r k e : ℕ)
    (y : Matrix (Fin r) ι F) (i : Fin r) (j : ι) (d : Fin (e + 1)) :
    sprKeyEquationMatrix α r k e y (i, j) (Sum.inr d) = -(y i j * (α j) ^ (d : ℕ)) :=
  Coding.sprKeyEquationMatrix_apply_inr α r k e y i j d

/-- **Theorem 2** (`main.tex:208-219`): BKY unique-kernel
bound for the SPR key-equation system Eq. (5) (`main.tex:198-204`) under uniform error draws on
`E` and uniform degree-`< k` message polynomials, recalled from
`PaperLib.InformationTheory.Coding.InterleavedReedSolomon.BKY`. -/
theorem spr_bky_unique_kernel_prob_bound {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    [DecidableEq ι] {α : ι → F} (hα : Function.Injective α) {r k : ℕ} (hr : 1 ≤ r)
    (hk : k ≤ Fintype.card ι) {E : Finset ι}
    (hbound : (r + 1) * E.card ≤ r * (Fintype.card ι - k)) :
    let _fDeg : Fintype (Polynomial.degreeLT F k) :=
      Fintype.ofEquiv (Fin k → F) (Polynomial.degreeLTEquiv F k).symm.toEquiv
    let _mSpace : MeasurableSpace ((Fin r → Polynomial.degreeLT F k) × (Fin r → E → F)) := ⊤
    let μ : MeasureTheory.Measure ((Fin r → Polynomial.degreeLT F k) × (Fin r → E → F)) :=
      MeasureTheory.Measure.uniformOfFinset Finset.univ
    μ {p | 1 < Module.finrank F
      (LinearMap.ker (Coding.sprKeyEquationMatrix α r k E.card
        (Coding.sprSpliceY α E (fun i ↦ (p.1 i).1) p.2)).mulVecLin)} ≤
      (E.card : ENNReal) / (Fintype.card F : ENNReal) :=
  Coding.prob_finrank_ker_sprKeyEquationMatrix_gt_one_le_bky_uniform_msg hα hr hk hbound

/-- **Theorem 3** (`main.tex:230-241`): Brown–Minder–Shokrollahi exponential failure bound
`exp(q^(2 - r)) / (q - 1)` for the SPR key-equation system Eq. (5) (`main.tex:198-204`) when
`(r + 1) * |E| = r * (n - k)`, recalled from
`PaperLib.InformationTheory.Coding.InterleavedReedSolomon.BMS`. -/
theorem spr_bms_unique_kernel_prob_bound {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    [DecidableEq ι] {α : ι → F} (hα : Function.Injective α) {r k : ℕ} (hr : 1 ≤ r)
    (hk : k ≤ Fintype.card ι) {E : Finset ι}
    (hbms : (r + 1) * E.card = r * (Fintype.card ι - k))
    {f : Fin r → F[X]} (hf : ∀ i, f i ∈ Polynomial.degreeLT F k) :
    let _mSpace : MeasurableSpace (Fin r → E → F) := ⊤
    let μ : MeasureTheory.Measure (Fin r → E → F) :=
      MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin r → E → F))
    (μ {yE | 1 < Module.finrank F
        (LinearMap.ker (Coding.sprKeyEquationMatrix α r k E.card
          (Coding.sprSpliceY α E f yE)).mulVecLin)}).toReal
        ≤ Real.exp ((Fintype.card F : ℝ) ^ (2 - (r : ℤ))) / ((Fintype.card F : ℝ) - 1) ∧
      1 - Real.exp ((Fintype.card F : ℝ) ^ (2 - (r : ℤ))) / ((Fintype.card F : ℝ) - 1) ≤
        (μ {yE | Module.finrank F
          (LinearMap.ker (Coding.sprKeyEquationMatrix α r k E.card
            (Coding.sprSpliceY α E f yE)).mulVecLin) = 1}).toReal :=
  PaperLib.InformationTheory.Coding.prob_finrank_ker_sprKeyEquationMatrix_gt_one_le_bms
    hα hr hk hbms hf

end SPRRecall

section PointCount

/-- **Eq. (6)** (`main.tex:282-284`): evaluation-point threshold
`L_GLZ = ⌈(n * (df + e + 1 + dg) + e) / n⌉` expressed in natural arithmetic as
`df + e + 1 + dg + (e + n - 1) / n`. -/
def lGLZ (n df dg e : ℕ) : ℕ :=
  df + e + 1 + dg + (e + n - 1) / n

theorem lGLZ_def (n df dg e : ℕ) :
    lGLZ n df dg e = df + e + 1 + dg + (e + n - 1) / n :=
  (rfl)

/-- For `1 ≤ n`, `lGLZ n df dg e ≤ L` holds if and only if `n * (df + e + 1 + dg) + e ≤ n * L`. -/
theorem le_lGLZ_iff {n df dg e L : ℕ} (hn : 1 ≤ n) :
    lGLZ n df dg e ≤ L ↔ n * (df + e + 1 + dg) + e ≤ n * L := by
  rw [lGLZ_def]
  have hceil : ∀ a : ℕ, (e + n - 1) / n ≤ a ↔ e ≤ n * a := by
    intro a
    rw [Nat.div_le_iff_le_mul_add_pred hn]
    omega
  have hdiv_nonneg : 0 ≤ (e + n - 1) / n := Nat.zero_le _
  constructor
  · intro hL
    have h1 : df + e + 1 + dg ≤ L := by omega
    have h2 : (e + n - 1) / n ≤ L - (df + e + 1 + dg) := by omega
    have h3 : e ≤ n * (L - (df + e + 1 + dg)) := (hceil _).mp h2
    have hmul : n * (df + e + 1 + dg) + n * (L - (df + e + 1 + dg)) = n * L := by
      rw [← Nat.mul_add, Nat.add_sub_of_le h1]
    omega
  · intro hL
    have h1 : df + e + 1 + dg ≤ L := by
      by_contra hlt
      have hgt : L + 1 ≤ df + e + 1 + dg := by omega
      have hmul : n * (L + 1) ≤ n * (df + e + 1 + dg) := Nat.mul_le_mul_left n hgt
      have hmul2 : n * (L + 1) = n * L + n := by ring
      omega
    have hmul : n * (df + e + 1 + dg) + n * (L - (df + e + 1 + dg)) = n * L := by
      rw [← Nat.mul_add, Nat.add_sub_of_le h1]
    have h2 : e ≤ n * (L - (df + e + 1 + dg)) := by omega
    have h3 : (e + n - 1) / n ≤ L - (df + e + 1 + dg) := (hceil _).mpr h2
    omega

/-- When `1 ≤ n` and `lGLZ n df dg e ≤ L`, the excess points satisfy
`e ≤ n * (L - (df + dg + e + 1))`. -/
theorem mul_sub_ge_of_lGLZ_le {n df dg e L : ℕ} (hn : 1 ≤ n) (hL : lGLZ n df dg e ≤ L) :
    e ≤ n * (L - (df + dg + e + 1)) := by
  have h1 := (le_lGLZ_iff hn).mp hL
  have hdiv_nonneg : 0 ≤ (e + n - 1) / n := Nat.zero_le _
  have h2 : df + dg + e + 1 ≤ L := by
    rw [lGLZ_def] at hL
    omega
  have hmul : n * (df + dg + e + 1) + n * (L - (df + dg + e + 1)) = n * L := by
    rw [← Nat.mul_add, Nat.add_sub_of_le h2]
  have hcomm : n * (df + e + 1 + dg) = n * (df + dg + e + 1) := by ring
  omega

/-- **Remark 2** (`main.tex:296-301`): for `1 ≤ n`,
`lGLZ n df dg e ≤ lBK df dg e t`. -/
theorem lGLZ_le_lBK {n df dg e t : ℕ} (hn : 1 ≤ n) :
    lGLZ n df dg e ≤ lBK df dg e t := by
  rw [le_lGLZ_iff hn, lBK_def]
  have h1 : n * (df + e + 1 + dg) + e ≤ n * (df + e + 1 + dg) + n * e := by
    have : 1 * e ≤ n * e := Nat.mul_le_mul_right e hn
    omega
  have h2 : n * (df + e + 1 + dg) + n * e = n * (df + dg + 2 * e + 1) := by ring
  have h3 : n * (df + dg + 2 * e + 1) ≤ n * (df + dg + 2 * e + t + 1) :=
    Nat.mul_le_mul_left n (by omega)
  omega

end PointCount

section PointwiseKernel

variable {K : Type*} [Field K]

/-- **Eq. (7) & Remark 3** (`main.tex:308-317`): augmented local
coefficient matrix `C_l = [A_l | -b_l]` of the homogeneous system `A_l *ᵥ γ - σ • b_l = 0`. -/
def augCoeffMat {m n : ℕ} (A_l : Matrix (Fin m) (Fin n) K) (b_l : Fin m → K) :
    Matrix (Fin m) (Fin n ⊕ Unit) K :=
  Matrix.of fun r c ↦
    match c with
    | Sum.inl j => A_l r j
    | Sum.inr () => -b_l r

theorem augCoeffMat_def {m n : ℕ} (A_l : Matrix (Fin m) (Fin n) K) (b_l : Fin m → K) :
    augCoeffMat A_l b_l =
      Matrix.of fun r c ↦
        match c with
        | Sum.inl j => A_l r j
        | Sum.inr () => -b_l r :=
  (rfl)

@[simp, grind =]
theorem augCoeffMat_apply_inl {m n : ℕ} (A_l : Matrix (Fin m) (Fin n) K) (b_l : Fin m → K)
    (r : Fin m) (j : Fin n) :
    augCoeffMat A_l b_l r (Sum.inl j) = A_l r j :=
  (rfl)

@[simp, grind =]
theorem augCoeffMat_apply_inr {m n : ℕ} (A_l : Matrix (Fin m) (Fin n) K) (b_l : Fin m → K)
    (r : Fin m) :
    augCoeffMat A_l b_l r (Sum.inr ()) = -b_l r :=
  (rfl)

/-- Membership in the right kernel of `augCoeffMat A_l b_l` characterizes solutions `(γ, σ)` of
`A_l *ᵥ γ - σ • b_l = 0`. -/
theorem mem_ker_augCoeffMat_iff {m n : ℕ} (A_l : Matrix (Fin m) (Fin n) K) (b_l : Fin m → K)
    (v : Fin n ⊕ Unit → K) :
    v ∈ LinearMap.ker (augCoeffMat A_l b_l).mulVecLin ↔
      A_l *ᵥ (fun j ↦ v (Sum.inl j)) - v (Sum.inr ()) • b_l = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, funext_iff]
  refine forall_congr' fun r ↦ ?_
  simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply,
    dotProduct, Matrix.row_apply, Fintype.sum_sum_type, Fintype.sum_unique,
    augCoeffMat_apply_inl]
  change (∑ x : Fin n, A_l r x * v (Sum.inl x)) + (-b_l r) * v (Sum.inr ()) = 0 ↔
    (∑ x : Fin n, A_l r x * v (Sum.inl x)) - v (Sum.inr ()) * b_l r = 0
  ring_nf

/-- When `A_l` has full column rank `n`, `n ≤ (augCoeffMat A_l b_l).rank`. -/
theorem le_rank_augCoeffMat {m n : ℕ} {A_l : Matrix (Fin m) (Fin n) K} (b_l : Fin m → K)
    (hrank : A_l.rank = n) :
    n ≤ (augCoeffMat A_l b_l).rank := by
  calc
    n = A_l.rank := hrank.symm
    _ = Module.finrank K (Submodule.span K (Set.range A_l.col)) :=
          Matrix.rank_eq_finrank_span_cols A_l
    _ ≤ Module.finrank K (Submodule.span K (Set.range (augCoeffMat A_l b_l).col)) := by
          refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
          rintro _ ⟨j, rfl⟩
          exact Submodule.subset_span ⟨Sum.inl j, by ext r; rfl⟩
    _ = (augCoeffMat A_l b_l).rank := (Matrix.rank_eq_finrank_span_cols _).symm

/-- **Remark 3** (`main.tex:312-317`): in the square case `m = n` with
`A_l.rank = n`, the augmented matrix `C_l = [A_l | -b_l]` has rank `n` and a `1`-dimensional right
kernel. -/
theorem rank_augCoeffMat_eq_of_square {n : ℕ} {A_l : Matrix (Fin n) (Fin n) K} (b_l : Fin n → K)
    (hrank : A_l.rank = n) :
    (augCoeffMat A_l b_l).rank = n ∧
      Module.finrank K (LinearMap.ker (augCoeffMat A_l b_l).mulVecLin) = 1 := by
  have hle_height : (augCoeffMat A_l b_l).rank ≤ n := by
    simpa [Fintype.card_fin] using (augCoeffMat A_l b_l).rank_le_card_height
  have hrk : (augCoeffMat A_l b_l).rank = n :=
    le_antisymm hle_height (le_rank_augCoeffMat b_l hrank)
  have hnull := (augCoeffMat A_l b_l).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    at hnull
  change (augCoeffMat A_l b_l).rank +
      Module.finrank K (LinearMap.ker (augCoeffMat A_l b_l).mulVecLin) = n + 1 at hnull
  exact ⟨hrk, by omega⟩

/-- In the general rectangular case `m ≥ n` with `A_l.rank = n`, `(augCoeffMat A_l b_l).rank` is
either `n` (when the right kernel has dimension `1`) or `n + 1` (when the right kernel is
trivial). -/
theorem rank_augCoeffMat_cases {m n : ℕ} {A_l : Matrix (Fin m) (Fin n) K} (b_l : Fin m → K)
    (hrank : A_l.rank = n) :
    ((augCoeffMat A_l b_l).rank = n ∧
        Module.finrank K (LinearMap.ker (augCoeffMat A_l b_l).mulVecLin) = 1) ∨
      ((augCoeffMat A_l b_l).rank = n + 1 ∧
        Module.finrank K (LinearMap.ker (augCoeffMat A_l b_l).mulVecLin) = 0) := by
  have hge : n ≤ (augCoeffMat A_l b_l).rank := le_rank_augCoeffMat b_l hrank
  have hle : (augCoeffMat A_l b_l).rank ≤ n + 1 := by
    simpa [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] using
      (augCoeffMat A_l b_l).rank_le_card_width
  have hnull := (augCoeffMat A_l b_l).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    at hnull
  change (augCoeffMat A_l b_l).rank +
      Module.finrank K (LinearMap.ker (augCoeffMat A_l b_l).mulVecLin) = n + 1 at hnull
  rcases Nat.eq_or_lt_of_le hge with h1 | h2
  · left; exact ⟨h1.symm, by omega⟩
  · right
    have hrk : (augCoeffMat A_l b_l).rank = n + 1 := by omega
    exact ⟨hrk, by omega⟩

/-- **Proposition 1** (`main.tex:319-326`): for any nonzero vector `(γ, σ)` in the right kernel of
`augCoeffMat (A_eval l) (b_eval l)` at an error-free index `l ∉ errorSet f g α A_eval b_eval` with
`(A_eval l).rank = n` and `IsTupleCoprime f g`, we have `σ ≠ 0`, `g(α_l) ≠ 0`, and
`γ_i / σ = f_i(α_l) / g(α_l)`. -/
theorem kernel_generator_ratio_eq {m n L : ℕ}
    {f : Fin n → K[X]} {g : K[X]} {α : Fin L → K}
    {A_eval : Fin L → Matrix (Fin m) (Fin n) K} {b_eval : Fin L → Fin m → K}
    (hcop : IsTupleCoprime f g) {l : Fin L}
    (hl : l ∉ errorSet f g α A_eval b_eval)
    (hrank : (A_eval l).rank = n)
    {v : Fin n ⊕ Unit → K}
    (hv_ker : v ∈ LinearMap.ker (augCoeffMat (A_eval l) (b_eval l)).mulVecLin)
    (hv_ne : v ≠ 0) :
    v (Sum.inr ()) ≠ 0 ∧ g.eval (α l) ≠ 0 ∧
      ∀ i : Fin n, v (Sum.inl i) / v (Sum.inr ()) = (f i).eval (α l) / g.eval (α l) := by
  have hg_ne : g.eval (α l) ≠ 0 :=
    eval_g_ne_zero_of_not_mem_errorSet hcop hl hrank
  have hker_eq : A_eval l *ᵥ (fun j ↦ v (Sum.inl j)) = v (Sum.inr ()) • b_eval l :=
    sub_eq_zero.mp ((mem_ker_augCoeffMat_iff (A_eval l) (b_eval l) v).mp hv_ker)
  have hinj : Function.Injective (A_eval l).mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective (A_eval l)).mp (by simpa using hrank)
  have hσ_ne : v (Sum.inr ()) ≠ 0 := by
    intro hσ0
    rw [hσ0, zero_smul] at hker_eq
    have hγ0 : ∀ j : Fin n, v (Sum.inl j) = 0 :=
      congrFun (hinj (hker_eq.trans (Matrix.mulVec_zero _).symm))
    apply hv_ne
    ext c
    rcases c with j | ⟨⟩
    · exact hγ0 j
    · exact hσ0
  have hev_eq : A_eval l *ᵥ (fun j ↦ (f j).eval (α l)) = g.eval (α l) • b_eval l := by
    simpa [mem_errorSet] using hl
  have hmul_eq :
      A_eval l *ᵥ (fun j ↦ (f j).eval (α l) * v (Sum.inr ())) =
        A_eval l *ᵥ (fun j ↦ g.eval (α l) * v (Sum.inl j)) := by
    calc
      A_eval l *ᵥ (fun j ↦ (f j).eval (α l) * v (Sum.inr ()))
          = v (Sum.inr ()) • (A_eval l *ᵥ (fun j ↦ (f j).eval (α l))) := by
            have := Matrix.mulVec_smul (A_eval l) (v (Sum.inr ())) (fun j ↦ (f j).eval (α l))
            simpa [Pi.smul_def, mul_comm] using this
      _ = v (Sum.inr ()) • (g.eval (α l) • b_eval l) := by rw [hev_eq]
      _ = g.eval (α l) • (v (Sum.inr ()) • b_eval l) := smul_comm _ _ _
      _ = g.eval (α l) • (A_eval l *ᵥ (fun j ↦ v (Sum.inl j))) := by rw [hker_eq]
      _ = A_eval l *ᵥ (fun j ↦ g.eval (α l) * v (Sum.inl j)) := by
            simpa [Pi.smul_def] using
              (Matrix.mulVec_smul (A_eval l) (g.eval (α l)) (fun j ↦ v (Sum.inl j))).symm
  refine ⟨hσ_ne, hg_ne, fun i ↦ ?_⟩
  have hcoord := congrFun (hinj hmul_eq) i
  rw [div_eq_div_iff hσ_ne hg_ne]
  linear_combination hcoord.symm

/-- Normalized pointwise vector `y_l = σ⁻¹ • γ` extracted from a nonzero vector `(γ, σ)` in the
right kernel of `augCoeffMat A_l b_l` when that kernel is `1`-dimensional (`0` otherwise). -/
noncomputable def extractedPointwiseSol {m n : ℕ} (A_l : Matrix (Fin m) (Fin n) K)
    (b_l : Fin m → K) : Fin n → K :=
  let _ := Classical.propDecidable (Nontrivial (LinearMap.ker (augCoeffMat A_l b_l).mulVecLin))
  if h : Nontrivial (LinearMap.ker (augCoeffMat A_l b_l).mulVecLin) then
    let _ := h
    let v := (exists_ne (0 : LinearMap.ker (augCoeffMat A_l b_l).mulVecLin)).choose
    fun i ↦ v.1 (Sum.inl i) / v.1 (Sum.inr ())
  else
    0

/-- When `Module.finrank K (ker (augCoeffMat A_l b_l).mulVecLin) = 1`, `extractedPointwiseSol`
coincides with `fun i ↦ v (Sum.inl i) / v (Sum.inr ())` for every nonzero kernel vector `v`. -/
theorem extractedPointwiseSol_eq_of_finrank_eq_one {m n : ℕ}
    {A_l : Matrix (Fin m) (Fin n) K} {b_l : Fin m → K}
    (hdim : Module.finrank K (LinearMap.ker (augCoeffMat A_l b_l).mulVecLin) = 1)
    {v : Fin n ⊕ Unit → K}
    (hv_ker : v ∈ LinearMap.ker (augCoeffMat A_l b_l).mulVecLin)
    (hv_ne : v ≠ 0) :
    extractedPointwiseSol A_l b_l = fun i ↦ v (Sum.inl i) / v (Sum.inr ()) := by
  classical
  have hnt : Nontrivial (LinearMap.ker (augCoeffMat A_l b_l).mulVecLin) :=
    Module.nontrivial_of_finrank_eq_succ hdim
  have heq : extractedPointwiseSol A_l b_l =
      let v₀ := (exists_ne (0 : LinearMap.ker (augCoeffMat A_l b_l).mulVecLin)).choose
      fun i ↦ v₀.1 (Sum.inl i) / v₀.1 (Sum.inr ()) := by
    unfold extractedPointwiseSol
    split_ifs
    rfl
  rw [heq]
  let v₀ := (exists_ne (0 : LinearMap.ker (augCoeffMat A_l b_l).mulVecLin)).choose
  have hv₀_ne : v₀ ≠ 0 :=
    (exists_ne (0 : LinearMap.ker (augCoeffMat A_l b_l).mulVecLin)).choose_spec
  have htop : (⊤ : Submodule K (LinearMap.ker (augCoeffMat A_l b_l).mulVecLin)) =
      Submodule.span K {v₀} :=
    (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv₀_ne, hdim])).symm
  have hv_mem : (⟨v, hv_ker⟩ : LinearMap.ker (augCoeffMat A_l b_l).mulVecLin) ∈
      Submodule.span K {v₀} := by
    rw [← htop]
    trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_mem
  have hc_ne : c ≠ 0 := by
    intro hc0
    subst hc0
    rw [zero_smul] at hc
    exact hv_ne (congrArg Subtype.val hc.symm)
  ext i
  have hci : c * v₀.1 (Sum.inl i) = v (Sum.inl i) := by
    simpa [smul_eq_mul] using congrArg (fun x ↦ x.1 (Sum.inl i)) hc
  have hcσ : c * v₀.1 (Sum.inr ()) = v (Sum.inr ()) := by
    simpa [smul_eq_mul] using congrArg (fun x ↦ x.1 (Sum.inr ())) hc
  rw [← hci, ← hcσ, mul_div_mul_left _ _ hc_ne]

/-- **Proposition 1 & Eq. (8)** (`main.tex:319-338`): at any error-free index
`l ∉ errorSet f g α A_eval b_eval` where `augCoeffMat` has rank `n`, `extractedPointwiseSol`
equals `fun i ↦ (f i).eval (α l) / g.eval (α l)`. -/
theorem extractedPointwiseSol_eq_of_not_mem_errorSet {m n L : ℕ}
    {f : Fin n → K[X]} {g : K[X]} {α : Fin L → K}
    {A_eval : Fin L → Matrix (Fin m) (Fin n) K} {b_eval : Fin L → Fin m → K}
    (hcop : IsTupleCoprime f g) {l : Fin L}
    (hl : l ∉ errorSet f g α A_eval b_eval)
    (hrank : (A_eval l).rank = n)
    (hrankC : (augCoeffMat (A_eval l) (b_eval l)).rank = n) :
    extractedPointwiseSol (A_eval l) (b_eval l) =
      fun i ↦ (f i).eval (α l) / g.eval (α l) := by
  have hnull := (augCoeffMat (A_eval l) (b_eval l)).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    at hnull
  change (augCoeffMat (A_eval l) (b_eval l)).rank +
      Module.finrank K (LinearMap.ker (augCoeffMat (A_eval l) (b_eval l)).mulVecLin) =
    n + 1 at hnull
  have hdim :
      Module.finrank K (LinearMap.ker (augCoeffMat (A_eval l) (b_eval l)).mulVecLin) = 1 := by
    omega
  have hnt : Nontrivial (LinearMap.ker (augCoeffMat (A_eval l) (b_eval l)).mulVecLin) :=
    Module.nontrivial_of_finrank_eq_succ hdim
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : LinearMap.ker (augCoeffMat (A_eval l) (b_eval l)).mulVecLin)
  have hv_val_ne : v.1 ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext h0)
  rw [extractedPointwiseSol_eq_of_finrank_eq_one hdim v.2 hv_val_ne]
  ext i
  exact (kernel_generator_ratio_eq hcop hl hrank v.2 hv_val_ne).2.2 i

end PointwiseKernel

section KeyEquationMatrix

variable {K : Type*} [Field K]

/-- **Eq. (9)** (`main.tex:359-365`): polynomial key-equation predicate
`IsGLZKeySolution df dg e α y φ ψ`: `deg(φ_i) ≤ df + e`, `deg(ψ) ≤ dg + e`, and
`φ_i(α_l) = y_{li} ψ(α_l)` for all `l` and `i`. -/
def IsGLZKeySolution {n L : ℕ} (df dg e : ℕ) (α : Fin L → K) (y : Fin L → Fin n → K)
    (φ : Fin n → K[X]) (ψ : K[X]) : Prop :=
  (∀ i : Fin n, (φ i).natDegree ≤ df + e) ∧
    ψ.natDegree ≤ dg + e ∧
    ∀ (l : Fin L) (i : Fin n), (φ i).eval (α l) = y l i * ψ.eval (α l)

theorem isGLZKeySolution_def {n L : ℕ} (df dg e : ℕ) (α : Fin L → K) (y : Fin L → Fin n → K)
    (φ : Fin n → K[X]) (ψ : K[X]) :
    IsGLZKeySolution df dg e α y φ ψ ↔
      (∀ i : Fin n, (φ i).natDegree ≤ df + e) ∧
        ψ.natDegree ≤ dg + e ∧
        ∀ (l : Fin L) (i : Fin n), (φ i).eval (α l) = y l i * ψ.eval (α l) :=
  Iff.rfl

@[simp, grind =]
theorem isGLZKeySolution_iff {n L : ℕ} {df dg e : ℕ} {α : Fin L → K} {y : Fin L → Fin n → K}
    {φ : Fin n → K[X]} {ψ : K[X]} :
    IsGLZKeySolution df dg e α y φ ψ ↔
      (∀ i : Fin n, (φ i).natDegree ≤ df + e) ∧
        ψ.natDegree ≤ dg + e ∧
        ∀ (l : Fin L) (i : Fin n), (φ i).eval (α l) = y l i * ψ.eval (α l) :=
  Iff.rfl

/-- **Eq. (9)** (`main.tex:359-391`): coefficient matrix `M_y` of the
homogeneous GLZ key-equation system `φ_i(α_l) - y_{li} ψ(α_l) = 0`. -/
def glzKeyEqMatrix {n L : ℕ} (df dg e : ℕ) (α : Fin L → K) (y : Fin L → Fin n → K) :
    Matrix (Fin n × Fin L) ((Fin n × Fin (df + e + 1)) ⊕ Fin (dg + e + 1)) K :=
  Matrix.of fun p c ↦
    match c with
    | Sum.inl (i', d) => if p.1 = i' then (α p.2) ^ (d : ℕ) else 0
    | Sum.inr d => -(y p.2 p.1 * (α p.2) ^ (d : ℕ))

theorem glzKeyEqMatrix_def {n L : ℕ} (df dg e : ℕ) (α : Fin L → K) (y : Fin L → Fin n → K) :
    glzKeyEqMatrix df dg e α y =
      Matrix.of fun p c ↦
        match c with
        | Sum.inl (i', d) => if p.1 = i' then (α p.2) ^ (d : ℕ) else 0
        | Sum.inr d => -(y p.2 p.1 * (α p.2) ^ (d : ℕ)) :=
  (rfl)

@[simp, grind =]
theorem glzKeyEqMatrix_apply_inl {n L : ℕ} (df dg e : ℕ) (α : Fin L → K) (y : Fin L → Fin n → K)
    (i : Fin n) (l : Fin L) (i' : Fin n) (d : Fin (df + e + 1)) :
    glzKeyEqMatrix df dg e α y (i, l) (Sum.inl (i', d)) =
      if i = i' then (α l) ^ (d : ℕ) else 0 :=
  (rfl)

@[simp, grind =]
theorem glzKeyEqMatrix_apply_inr {n L : ℕ} (df dg e : ℕ) (α : Fin L → K) (y : Fin L → Fin n → K)
    (i : Fin n) (l : Fin L) (d : Fin (dg + e + 1)) :
    glzKeyEqMatrix df dg e α y (i, l) (Sum.inr d) = -(y l i * (α l) ^ (d : ℕ)) :=
  (rfl)

/-- **Remark 1** (`main.tex:186-195`) and **Eq. (5)** (`main.tex:198-204`): when `dg = 0` (i.e.
`g = 1`, with `A_l = I_n` yielding `y_l = b_l`),
`glzKeyEqMatrix df 0 e α y` is literally the SPR key-equation matrix
`Coding.sprKeyEquationMatrix α n (df + 1) e` applied to `Matrix.of fun i l ↦ y l i`, up to the
canonical column-index reindexing `df + e + 1 = (df + 1) + e`. -/
theorem glzKeyEqMatrix_eq_sprKeyEquationMatrix_of_dg_zero {n L : ℕ} (df e : ℕ)
    (α : Fin L → K) (y : Fin L → Fin n → K) :
    glzKeyEqMatrix df 0 e α y =
      (Coding.sprKeyEquationMatrix α n (df + 1) e (Matrix.of fun i l ↦ y l i)).submatrix id
        (Sum.map (Equiv.prodCongrRight fun _ ↦ finCongr (by omega)) (finCongr (by omega))) := by
  ext ⟨i, l⟩ (⟨i', d⟩ | d) <;> simp

/-- Polynomial characterization of `LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin`. -/
theorem mem_ker_glzKeyEqMatrix_iff {n L : ℕ} (df dg e : ℕ) (α : Fin L → K)
    (y : Fin L → Fin n → K)
    (v : ((Fin n × Fin (df + e + 1)) ⊕ Fin (dg + e + 1)) → K) :
    v ∈ LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin ↔
      ∀ (l : Fin L) (i : Fin n),
        ((Polynomial.degreeLTEquiv K (df + e + 1)).symm (fun d ↦ v (Sum.inl (i, d)))).1.eval (α l) =
          y l i *
            ((Polynomial.degreeLTEquiv K (dg + e + 1)).symm (fun d ↦ v (Sum.inr d))).1.eval
              (α l) := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  simp only [Pi.zero_apply, Prod.forall, Matrix.mulVec_apply, dotProduct, Matrix.row_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [forall_comm]
  refine forall₂_congr fun l i ↦ ?_
  have hleft :
      (∑ x : Fin n, ∑ d : Fin (df + e + 1),
        glzKeyEqMatrix df dg e α y (i, l) (Sum.inl (x, d)) * v (Sum.inl (x, d))) =
      ((Polynomial.degreeLTEquiv K (df + e + 1)).symm (fun d ↦ v (Sum.inl (i, d)))).1.eval
        (α l) := by
    rw [Finset.sum_eq_single i]
    · rw [Polynomial.eval_eq_sum_degreeLTEquiv
        ((Polynomial.degreeLTEquiv K (df + e + 1)).symm (fun d ↦ v (Sum.inl (i, d)))).2,
        LinearEquiv.apply_symm_apply]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp [mul_comm]
    · intro x _ hxi
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      simp [Ne.symm hxi]
    · simp
  have hright :
      (∑ d : Fin (dg + e + 1),
        glzKeyEqMatrix df dg e α y (i, l) (Sum.inr d) * v (Sum.inr d)) =
      -(y l i *
        ((Polynomial.degreeLTEquiv K (dg + e + 1)).symm (fun d ↦ v (Sum.inr d))).1.eval
          (α l)) := by
    rw [Polynomial.eval_eq_sum_degreeLTEquiv
      ((Polynomial.degreeLTEquiv K (dg + e + 1)).symm (fun d ↦ v (Sum.inr d))).2,
      LinearEquiv.apply_symm_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [glzKeyEqMatrix_apply_inr]
    ring
  rw [hleft, hright, ← sub_eq_add_neg, sub_eq_zero]

/-- Submodule of polynomial pairs
`(φ, ψ) ∈ (Fin n → degreeLT K (df + e + 1)) × degreeLT K (dg + e + 1)`
solving the homogeneous GLZ key equations `φ_i(α_l) = y_{li} ψ(α_l)`. -/
def glzKeyPolyKer {n L : ℕ} (df dg e : ℕ) (α : Fin L → K) (y : Fin L → Fin n → K) :
    Submodule K
      ((Fin n → Polynomial.degreeLT K (df + e + 1)) × Polynomial.degreeLT K (dg + e + 1)) where
  carrier := {p | ∀ (l : Fin L) (i : Fin n), (p.1 i).1.eval (α l) = y l i * p.2.1.eval (α l)}
  zero_mem' _ _ := by simp
  add_mem' ha hb l i := by
    simp only [Prod.fst_add, Pi.add_apply, Submodule.coe_add, Polynomial.eval_add, Prod.snd_add,
      ha l i, hb l i, mul_add]
  smul_mem' c p hp l i := by
    simp only [Prod.smul_fst, Pi.smul_apply, SetLike.val_smul, Prod.smul_snd,
      Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, hp l i]
    ring

@[simp]
theorem mem_glzKeyPolyKer {n L : ℕ} {df dg e : ℕ} {α : Fin L → K} {y : Fin L → Fin n → K}
    {p : (Fin n → Polynomial.degreeLT K (df + e + 1)) × Polynomial.degreeLT K (dg + e + 1)} :
    p ∈ glzKeyPolyKer df dg e α y ↔
      ∀ (l : Fin L) (i : Fin n), (p.1 i).1.eval (α l) = y l i * p.2.1.eval (α l) :=
  Iff.rfl

/-- Canonical `K`-linear isomorphism identifying the right kernel of `glzKeyEqMatrix` with the
polynomial solution space `glzKeyPolyKer`. -/
def kerGlzKeyEqEquiv {n L : ℕ} (df dg e : ℕ) (α : Fin L → K) (y : Fin L → Fin n → K) :
    LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin ≃ₗ[K]
      glzKeyPolyKer df dg e α y :=
  let eCoeff :
      (((Fin n × Fin (df + e + 1)) ⊕ Fin (dg + e + 1)) → K) ≃ₗ[K]
        ((Fin n → Polynomial.degreeLT K (df + e + 1)) × Polynomial.degreeLT K (dg + e + 1)) :=
    { toFun := fun v ↦
        (fun i ↦ (Polynomial.degreeLTEquiv K (df + e + 1)).symm (fun d ↦ v (Sum.inl (i, d))),
          (Polynomial.degreeLTEquiv K (dg + e + 1)).symm (fun d ↦ v (Sum.inr d)))
      invFun := fun p c ↦
        match c with
        | Sum.inl (i, d) => Polynomial.degreeLTEquiv K (df + e + 1) (p.1 i) d
        | Sum.inr d => Polynomial.degreeLTEquiv K (dg + e + 1) p.2 d
      left_inv := fun v ↦ by ext c; rcases c with ⟨i, d⟩ | d <;> simp
      right_inv := fun p ↦ Prod.ext (funext fun i ↦ by simp) (by simp)
      map_add' := fun v w ↦ Prod.ext
        (funext fun i ↦ by
          change (Polynomial.degreeLTEquiv K (df + e + 1)).symm
            ((fun d ↦ v (Sum.inl (i, d))) + (fun d ↦ w (Sum.inl (i, d)))) = _
          rw [map_add]; rfl)
        (by
          change (Polynomial.degreeLTEquiv K (dg + e + 1)).symm
            ((fun d ↦ v (Sum.inr d)) + (fun d ↦ w (Sum.inr d))) = _
          rw [map_add]; rfl)
      map_smul' := fun c v ↦ Prod.ext
        (funext fun i ↦ by
          change (Polynomial.degreeLTEquiv K (df + e + 1)).symm (c • fun d ↦ v (Sum.inl (i, d))) = _
          rw [map_smul]; rfl)
        (by
          change (Polynomial.degreeLTEquiv K (dg + e + 1)).symm (c • fun d ↦ v (Sum.inr d)) = _
          rw [map_smul]; rfl) }
  eCoeff.ofSubmodules (LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin)
    (glzKeyPolyKer df dg e α y) (by
      ext p
      rw [Submodule.mem_map_equiv]
      simpa [eCoeff, mem_ker_glzKeyEqMatrix_iff, mem_glzKeyPolyKer] using
        (mem_ker_glzKeyEqMatrix_iff df dg e α y (eCoeff.symm p)).trans (by simp [eCoeff]))

@[simp]
theorem kerGlzKeyEqEquiv_apply_fst {n L : ℕ} (df dg e : ℕ) (α : Fin L → K)
    (y : Fin L → Fin n → K) (v : LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin)
    (i : Fin n) :
    (kerGlzKeyEqEquiv df dg e α y v).1.1 i =
      (Polynomial.degreeLTEquiv K (df + e + 1)).symm (fun d ↦ v.1 (Sum.inl (i, d))) :=
  (rfl)

@[simp]
theorem kerGlzKeyEqEquiv_apply_snd {n L : ℕ} (df dg e : ℕ) (α : Fin L → K)
    (y : Fin L → Fin n → K) (v : LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin) :
    (kerGlzKeyEqEquiv df dg e α y v).1.2 =
      (Polynomial.degreeLTEquiv K (dg + e + 1)).symm (fun d ↦ v.1 (Sum.inr d)) :=
  (rfl)

/-- Helper converting `natDegree ≤ d` into membership in `Polynomial.degreeLT K (d + 1)`. -/
theorem mem_degreeLT_succ_of_natDegree_le {d : ℕ} {p : K[X]} (hp : p.natDegree ≤ d) :
    p ∈ Polynomial.degreeLT K (d + 1) := by
  rw [Polynomial.mem_degreeLT]
  by_cases hp0 : p = 0
  · simp [hp0]
  · rw [Polynomial.degree_eq_natDegree hp0]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp)

/-- The canonical GLZ key-equation coefficient vector `(Λ * f_i, Λ * g)` attached to
`Λ = errorLocator α E`. -/
def glzErrorLocatorSolution {n L : ℕ} (df dg e : ℕ) (α : Fin L → K) (E : Finset (Fin L))
    (f : Fin n → K[X]) (g : K[X]) :
    ((Fin n × Fin (df + e + 1)) ⊕ Fin (dg + e + 1)) → K
  | Sum.inl (i, d) => (errorLocator α E * f i).coeff d
  | Sum.inr d => (errorLocator α E * g).coeff d

@[simp, grind =]
theorem glzErrorLocatorSolution_apply_inl {n L : ℕ} (df dg e : ℕ) (α : Fin L → K)
    (E : Finset (Fin L)) (f : Fin n → K[X]) (g : K[X]) (i : Fin n) (d : Fin (df + e + 1)) :
    glzErrorLocatorSolution df dg e α E f g (Sum.inl (i, d)) =
      (errorLocator α E * f i).coeff d :=
  (rfl)

@[simp, grind =]
theorem glzErrorLocatorSolution_apply_inr {n L : ℕ} (df dg e : ℕ) (α : Fin L → K)
    (E : Finset (Fin L)) (f : Fin n → K[X]) (g : K[X]) (d : Fin (dg + e + 1)) :
    glzErrorLocatorSolution df dg e α E f g (Sum.inr d) = (errorLocator α E * g).coeff d :=
  (rfl)

/-- When `g` is monic and `E.card + g.natDegree ≤ dg + e`, the `E.card + g.natDegree` coordinate
of `glzErrorLocatorSolution` in the `Sum.inr` block equals `1`. -/
theorem glzErrorLocatorSolution_inr_top {n L : ℕ} (df dg e : ℕ) (α : Fin L → K)
    (E : Finset (Fin L)) (f : Fin n → K[X]) {g : K[X]} (hg : g.Monic)
    (hdeg : E.card + g.natDegree ≤ dg + e) :
    glzErrorLocatorSolution df dg e α E f g
        (Sum.inr ⟨E.card + g.natDegree, Nat.lt_succ_of_le hdeg⟩) = 1 := by
  rw [glzErrorLocatorSolution_apply_inr]
  have hmon : (errorLocator α E * g).Monic := (errorLocator_monic α E).mul hg
  have hnd : (errorLocator α E * g).natDegree = E.card + g.natDegree := by
    rw [Polynomial.natDegree_mul (errorLocator_ne_zero α E) hg.ne_zero, natDegree_errorLocator]
  change (errorLocator α E * g).coeff (E.card + g.natDegree) = 1
  rw [← hnd, ← Polynomial.leadingCoeff]
  exact hmon.leadingCoeff

/-- When `g` is monic and `E.card + g.natDegree ≤ dg + e`, `glzErrorLocatorSolution` is nonzero. -/
theorem glzErrorLocatorSolution_ne_zero {n L : ℕ} (df dg e : ℕ) (α : Fin L → K)
    (E : Finset (Fin L)) (f : Fin n → K[X]) {g : K[X]} (hg : g.Monic)
    (hdeg : E.card + g.natDegree ≤ dg + e) :
    glzErrorLocatorSolution df dg e α E f g ≠ 0 := by
  intro h0
  have h1 := congrFun h0 (Sum.inr ⟨E.card + g.natDegree, Nat.lt_succ_of_le hdeg⟩)
  rw [glzErrorLocatorSolution_inr_top df dg e α E f hg hdeg, Pi.zero_apply] at h1
  exact one_ne_zero h1

/-- Whenever `deg(f_i) ≤ df`, `deg(g) ≤ dg`, `E.card ≤ e`, and `y l i = f_i(α_l) / g(α_l)` with
`g(α_l) ≠ 0` for all `l ∉ E`, `glzErrorLocatorSolution` lies in the right kernel of
`glzKeyEqMatrix df dg e α y`. -/
theorem glzErrorLocatorSolution_mem_ker {n L : ℕ} {df dg e : ℕ} {α : Fin L → K}
    {E : Finset (Fin L)} {f : Fin n → K[X]} {g : K[X]} {y : Fin L → Fin n → K}
    (hE : E.card ≤ e) (hdf : ∀ i : Fin n, (f i).natDegree ≤ df) (hdg : g.natDegree ≤ dg)
    (hg_ne : ∀ l : Fin L, l ∉ E → g.eval (α l) ≠ 0)
    (hy : ∀ l : Fin L, l ∉ E → ∀ i : Fin n, y l i = (f i).eval (α l) / g.eval (α l)) :
    glzErrorLocatorSolution df dg e α E f g ∈
      LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin := by
  rw [mem_ker_glzKeyEqMatrix_iff]
  intro l i
  have hmul_f : errorLocator α E * f i ∈ Polynomial.degreeLT K (df + e + 1) :=
    mem_degreeLT_succ_of_natDegree_le
      (Polynomial.natDegree_mul_le.trans
        (by have := natDegree_errorLocator α E; have := hdf i; omega))
  have hmul_g : errorLocator α E * g ∈ Polynomial.degreeLT K (dg + e + 1) :=
    mem_degreeLT_succ_of_natDegree_le
      (Polynomial.natDegree_mul_le.trans (by have := natDegree_errorLocator α E; omega))
  have hφ : (Polynomial.degreeLTEquiv K (df + e + 1)).symm
      (fun d ↦ glzErrorLocatorSolution df dg e α E f g (Sum.inl (i, d))) =
      ⟨errorLocator α E * f i, hmul_f⟩ :=
    (Polynomial.degreeLTEquiv K (df + e + 1)).injective
      (by rw [LinearEquiv.apply_symm_apply]; ext d; rfl)
  have hψ : (Polynomial.degreeLTEquiv K (dg + e + 1)).symm
      (fun d ↦ glzErrorLocatorSolution df dg e α E f g (Sum.inr d)) =
      ⟨errorLocator α E * g, hmul_g⟩ :=
    (Polynomial.degreeLTEquiv K (dg + e + 1)).injective
      (by rw [LinearEquiv.apply_symm_apply]; ext d; rfl)
  rw [hφ, hψ]
  simp only [Polynomial.eval_mul]
  by_cases hl : l ∈ E
  · simp [eval_errorLocator_eq_zero_of_mem α hl]
  · rw [hy l hl i, mul_left_comm, div_mul_cancel₀ _ (hg_ne l hl), mul_comm]

/-- Under the hypotheses of `glzErrorLocatorSolution_mem_ker` with `g` monic, the right kernel
of `glzKeyEqMatrix df dg e α y` has dimension at least `1`. -/
theorem one_le_finrank_ker_glzKeyEqMatrix {n L : ℕ} {df dg e : ℕ} {α : Fin L → K}
    {E : Finset (Fin L)} {f : Fin n → K[X]} {g : K[X]} {y : Fin L → Fin n → K}
    (hE : E.card ≤ e) (hdf : ∀ i : Fin n, (f i).natDegree ≤ df)
    (hg_monic : g.Monic) (hdg : g.natDegree ≤ dg)
    (hg_ne : ∀ l : Fin L, l ∉ E → g.eval (α l) ≠ 0)
    (hy : ∀ l : Fin L, l ∉ E → ∀ i : Fin n, y l i = (f i).eval (α l) / g.eval (α l)) :
    1 ≤ Module.finrank K (LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin) := by
  have hker := glzErrorLocatorSolution_mem_ker hE hdf hdg hg_ne hy
  have hne : (⟨glzErrorLocatorSolution df dg e α E f g, hker⟩ :
      LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin) ≠ 0 := fun h0 ↦
    glzErrorLocatorSolution_ne_zero df dg e α E f hg_monic (by omega) (congrArg Subtype.val h0)
  have _ : Nontrivial (LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin) := ⟨⟨_, 0, hne⟩⟩
  exact Module.finrank_pos

end KeyEquationMatrix

section PlantedKernel

variable {K : Type*} [Field K]

/-- Spliced observation table `glzSpliceY f g α E yE` equal to `yE` on `E` and `f_i(α_l) / g(α_l)`
outside `E`. -/
noncomputable def glzSpliceY {n L : ℕ} (f : Fin n → K[X]) (g : K[X]) (α : Fin L → K)
    (E : Finset (Fin L)) (yE : E → Fin n → K) (l : Fin L) (i : Fin n) : K :=
  if hl : l ∈ E then yE ⟨l, hl⟩ i else (f i).eval (α l) / g.eval (α l)

theorem glzSpliceY_def {n L : ℕ} (f : Fin n → K[X]) (g : K[X]) (α : Fin L → K)
    (E : Finset (Fin L)) (yE : E → Fin n → K) :
    glzSpliceY f g α E yE =
      fun l i ↦ if hl : l ∈ E then yE ⟨l, hl⟩ i else (f i).eval (α l) / g.eval (α l) :=
  (rfl)

@[simp, grind =]
theorem glzSpliceY_apply {n L : ℕ} (f : Fin n → K[X]) (g : K[X]) (α : Fin L → K)
    (E : Finset (Fin L)) (yE : E → Fin n → K) (l : Fin L) (i : Fin n) :
    glzSpliceY f g α E yE l i =
      if hl : l ∈ E then yE ⟨l, hl⟩ i else (f i).eval (α l) / g.eval (α l) :=
  (rfl)

theorem glzSpliceY_apply_mem {n L : ℕ} (f : Fin n → K[X]) (g : K[X]) (α : Fin L → K)
    {E : Finset (Fin L)} (yE : E → Fin n → K) {l : Fin L} (hl : l ∈ E) (i : Fin n) :
    glzSpliceY f g α E yE l i = yE ⟨l, hl⟩ i := by
  simp [hl]

theorem glzSpliceY_apply_notMem {n L : ℕ} (f : Fin n → K[X]) (g : K[X]) (α : Fin L → K)
    {E : Finset (Fin L)} (yE : E → Fin n → K) {l : Fin L} (hl : l ∉ E) (i : Fin n) :
    glzSpliceY f g α E yE l i = (f i).eval (α l) / g.eval (α l) := by
  simp [hl]

private lemma exists_cover_card_le_of_card_le_mul_fin {ι : Type*} [DecidableEq ι]
    (n : ℕ) : ∀ (E : Finset ι) (m : ℕ), E.card ≤ n * m →
    ∃ I : Fin n → Finset ι,
      (∀ i, I i ⊆ E) ∧ (∀ i, (I i).card ≤ m) ∧ (Finset.univ.biUnion I = E) := by
  induction n with
  | zero =>
    intro E m hE
    have hE0 : E = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hE0
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
  | succ n ih =>
    intro E m hE
    by_cases hEm : E.card ≤ m
    · refine ⟨fun i ↦ if i = 0 then E else ∅, fun i ↦ by dsimp only; split_ifs <;> simp,
        fun i ↦ by dsimp only; split_ifs <;> simp [hEm], ?_⟩
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        split_ifs at hi
        · exact hi
        · simp at hi
      · intro hx
        exact ⟨0, by simp [hx]⟩
    · have hmE : m ≤ E.card := by omega
      obtain ⟨A, hAE, hAm⟩ := Finset.exists_subset_card_eq hmE
      have hdiff : (E \ A).card ≤ n * m := by
        have hnm : (n + 1) * m = n * m + m := by ring
        rw [Finset.card_sdiff_of_subset hAE, hAm]
        omega
      obtain ⟨I', hI'sub, hI'card, hI'cov⟩ := ih (E \ A) m hdiff
      refine ⟨Fin.cons A I', ?_, ?_, ?_⟩
      · exact Fin.cases hAE (fun j ↦ (hI'sub j).trans Finset.sdiff_subset)
      · exact Fin.cases hAm.le hI'card
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
          Fin.cons_zero, Fin.cons_succ]
        constructor
        · rintro (hx | ⟨j, hj⟩)
          · exact hAE hx
          · exact Finset.sdiff_subset (hI'sub j hj)
        · intro hx
          by_cases hxA : x ∈ A
          · exact Or.inl hxA
          · refine Or.inr ?_
            have hxs : x ∈ E \ A := Finset.mem_sdiff.mpr ⟨hx, hxA⟩
            rw [← hI'cov, Finset.mem_biUnion] at hxs
            obtain ⟨j, _, hj⟩ := hxs
            exact ⟨j, hj⟩

/-- **Lemma 1** (`main.tex:413-415`): when `1 ≤ n`, `α` is injective,
`GCD(f, g) = 1`, `g` is monic of degree `dg`, `deg(f_i) ≤ df`, `E.card = e`, `lGLZ n df dg e ≤ L`,
and `g(α_l) ≠ 0` for all `l`, there exists an error draw `yE₀ : E → Fin n → K` such that the right
kernel of `glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE₀)` has dimension `1`. -/
theorem exists_finrank_ker_glzKeyEqMatrix_eq_one {n L df dg e : ℕ}
    (hn : 1 ≤ n) {α : Fin L → K} (hα : Function.Injective α)
    {f : Fin n → K[X]} {g : K[X]}
    (hcop : IsTupleCoprime f g) (hg_monic : g.Monic) (hdg : g.natDegree = dg)
    (hdf : ∀ i : Fin n, (f i).natDegree ≤ df)
    {E : Finset (Fin L)} (hE : E.card = e) (hL : lGLZ n df dg e ≤ L)
    (hg_ne : ∀ l : Fin L, g.eval (α l) ≠ 0) :
    ∃ yE₀ : E → Fin n → K,
      Module.finrank K
        (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE₀)).mulVecLin) = 1 := by
  classical
  have hdiv_nonneg : 0 ≤ (e + n - 1) / n := Nat.zero_le _
  have hL_bound : df + dg + e + 1 ≤ L := by
    rw [lGLZ_def] at hL
    omega
  set m := L - (df + dg + e + 1)
  have hcov_bound : E.card ≤ n * m := hE.le.trans (mul_sub_ge_of_lGLZ_le hn hL)
  obtain ⟨I, _, hIcard, hIcov⟩ := exists_cover_card_le_of_card_le_mul_fin n E m hcov_bound
  let yE₀ : E → Fin n → K := fun l i ↦
    if l.1 ∈ I i then (f i).eval (α l.1) / g.eval (α l.1) + 1
    else (f i).eval (α l.1) / g.eval (α l.1)
  refine ⟨yE₀, ?_⟩
  rw [(kerGlzKeyEqEquiv df dg e α (glzSpliceY f g α E yE₀)).finrank_eq]
  have hmul_f : ∀ i : Fin n, errorLocator α E * f i ∈ Polynomial.degreeLT K (df + e + 1) :=
    fun i ↦ mem_degreeLT_succ_of_natDegree_le
      (Polynomial.natDegree_mul_le.trans
        (by have := natDegree_errorLocator α E; have := hdf i; omega))
  have hmul_g : errorLocator α E * g ∈ Polynomial.degreeLT K (dg + e + 1) :=
    mem_degreeLT_succ_of_natDegree_le
      (Polynomial.natDegree_mul_le.trans (by have := natDegree_errorLocator α E; omega))
  let sol : glzKeyPolyKer df dg e α (glzSpliceY f g α E yE₀) :=
    ⟨(fun i ↦ ⟨errorLocator α E * f i, hmul_f i⟩, ⟨errorLocator α E * g, hmul_g⟩),
      fun l i ↦ by
        simp only [Polynomial.eval_mul]
        by_cases hl : l ∈ E
        · simp [eval_errorLocator_eq_zero_of_mem α hl]
        · rw [glzSpliceY_apply_notMem f g α yE₀ hl i, mul_left_comm,
            div_mul_cancel₀ _ (hg_ne l), mul_comm]⟩
  have hsol0 : sol ≠ 0 := by
    intro h0
    have h1 : errorLocator α E * g = 0 := congrArg (fun p ↦ (p.1.2 : K[X])) h0
    exact ((errorLocator_monic α E).mul hg_monic).ne_zero h1
  have hspan : (⊤ : Submodule K (glzKeyPolyKer df dg e α (glzSpliceY f g α E yE₀))) =
      Submodule.span K {sol} := by
    refine (Submodule.eq_top_iff'.mpr fun ⟨⟨φPoly, ψ⟩, hm⟩ ↦ ?_).symm
    have hcross : ∀ i : Fin n, g * (φPoly i).1 = ψ.1 * f i := by
      intro i
      let P : K[X] := g * (φPoly i).1 - ψ.1 * f i
      have hφ_deg : (φPoly i).1.natDegree ≤ df + e := by
        by_cases h0 : (φPoly i).1 = 0
        · simp [h0]
        · have hlt := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
            (Polynomial.mem_degreeLT.mp (φPoly i).2)
          omega
      have hψ_deg : ψ.1.natDegree ≤ dg + e := by
        by_cases h0 : ψ.1 = 0
        · simp [h0]
        · have hlt := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
            (Polynomial.mem_degreeLT.mp ψ.2)
          omega
      have hP_deg : P.natDegree ≤ df + dg + e := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact Polynomial.natDegree_mul_le.trans (by omega)
        · exact Polynomial.natDegree_mul_le.trans (by have := hdf i; omega)
      let S : Finset (Fin L) := Finset.univ \ I i
      have hS_roots : ∀ l ∈ S, P.eval (α l) = 0 := by
        intro l hlS
        have hlI : l ∉ I i := (Finset.mem_sdiff.mp hlS).2
        have hmli := hm l i
        have hy : glzSpliceY f g α E yE₀ l i = (f i).eval (α l) / g.eval (α l) := by
          by_cases hlE : l ∈ E
          · rw [glzSpliceY_apply_mem f g α yE₀ hlE i]
            simp [yE₀, hlI]
          · exact glzSpliceY_apply_notMem f g α yE₀ hlE i
        rw [hy] at hmli
        have hmul : (φPoly i).1.eval (α l) * g.eval (α l) =
            (f i).eval (α l) * ψ.1.eval (α l) := by
          calc
            (φPoly i).1.eval (α l) * g.eval (α l)
                = ((f i).eval (α l) / g.eval (α l) * ψ.1.eval (α l)) * g.eval (α l) := by
                  rw [hmli]
            _ = ((f i).eval (α l) / g.eval (α l) * g.eval (α l)) * ψ.1.eval (α l) := by ring
            _ = (f i).eval (α l) * ψ.1.eval (α l) := by
                  rw [div_mul_cancel₀ _ (hg_ne l)]
        calc
          P.eval (α l)
              = (φPoly i).1.eval (α l) * g.eval (α l) - (f i).eval (α l) * ψ.1.eval (α l) := by
                simp only [P, Polynomial.eval_sub, Polynomial.eval_mul]
                ring
          _ = 0 := sub_eq_zero.mpr hmul
      have hS_card : df + dg + e + 1 ≤ S.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have := hIcard i
        omega
      have hP_zero : P = 0 := by
        by_contra hP0
        have hsub : (S.image α).val ⊆ P.roots := by
          intro x hx
          obtain ⟨l, hlS, rfl⟩ := Finset.mem_image.mp (Multiset.mem_toFinset.mp (by
            simpa using hx))
          exact (Polynomial.mem_roots hP0).mpr (hS_roots l hlS)
        have hle := Polynomial.card_le_degree_of_subset_roots hsub
        rw [Finset.card_image_of_injective S hα] at hle
        omega
      exact sub_eq_zero.mp hP_zero
    obtain ⟨R, hψ_eq⟩ := hcop.dvd_of_forall_dvd_mul fun i ↦ ⟨(φPoly i).1, (hcross i).symm⟩
    have hψ_eq' : ψ.1 = R * g := by rw [hψ_eq, mul_comm]
    have hφ_eq : ∀ i : Fin n, (φPoly i).1 = R * f i := by
      intro i
      apply mul_left_cancel₀ hg_monic.ne_zero
      calc
        g * (φPoly i).1 = ψ.1 * f i := hcross i
        _ = g * (R * f i) := by rw [hψ_eq']; ring
    have hR_deg : R.natDegree ≤ e := by
      by_cases hR0 : R = 0
      · simp [hR0]
      · have hψ_deg : ψ.1.natDegree ≤ dg + e := by
          by_cases h0 : ψ.1 = 0
          · simp [h0]
          · have hlt := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
              (Polynomial.mem_degreeLT.mp ψ.2)
            omega
        have hmul := Polynomial.natDegree_mul hR0 hg_monic.ne_zero
        rw [← hψ_eq', hdg] at hmul
        omega
    have hR_roots : ∀ l ∈ E, R.eval (α l) = 0 := by
      intro l hlE
      have hlcov : l ∈ Finset.univ.biUnion I := hIcov ▸ hlE
      rw [Finset.mem_biUnion] at hlcov
      obtain ⟨i, _, hlI⟩ := hlcov
      have hmli := hm l i
      rw [hφ_eq i, hψ_eq', Polynomial.eval_mul, Polynomial.eval_mul,
        glzSpliceY_apply_mem f g α yE₀ hlE i] at hmli
      have hy : yE₀ ⟨l, hlE⟩ i = (f i).eval (α l) / g.eval (α l) + 1 := by
        simp [yE₀, hlI]
      rw [hy] at hmli
      have hprod : R.eval (α l) * g.eval (α l) = 0 := by
        have h1 :
            R.eval (α l) *
              ((f i).eval (α l) - ((f i).eval (α l) / g.eval (α l) + 1) * g.eval (α l)) = 0 := by
          linear_combination hmli
        have h2 :
            (f i).eval (α l) - ((f i).eval (α l) / g.eval (α l) + 1) * g.eval (α l) =
              -g.eval (α l) := by
          rw [add_mul, div_mul_cancel₀ _ (hg_ne l), one_mul]
          ring
        rw [h2, mul_neg, neg_eq_zero] at h1
        exact h1
      exact (mul_eq_zero.mp hprod).resolve_right (hg_ne l)
    obtain ⟨Q, hR_eq⟩ := errorLocator_dvd_of_forall_eval_eq_zero hα hR_roots
    have hQ_deg : Q.natDegree = 0 := by
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · have hmul := Polynomial.natDegree_mul (errorLocator_ne_zero α E) hQ0
        rw [← hR_eq, natDegree_errorLocator, hE] at hmul
        omega
    let c : K := Q.coeff 0
    have hR_c : R = Polynomial.C c * errorLocator α E := by
      rw [hR_eq, Polynomial.eq_C_of_natDegree_eq_zero hQ_deg, mul_comm]
    rw [Submodule.mem_span_singleton]
    refine ⟨c, Subtype.ext (Prod.ext (funext fun i ↦ Subtype.ext ?_) (Subtype.ext ?_))⟩
    · change (c • (errorLocator α E * f i)) = (φPoly i).1
      rw [Polynomial.smul_eq_C_mul, hφ_eq i, hR_c]
      ring
    · change (c • (errorLocator α E * g)) = ψ.1
      rw [Polynomial.smul_eq_C_mul, hψ_eq', hR_c]
      ring
  rw [← finrank_top K (glzKeyPolyKer df dg e α (glzSpliceY f g α E yE₀)), hspan,
    finrank_span_singleton hsol0]

end PlantedKernel

end Papers.arxiv_1907_04401
