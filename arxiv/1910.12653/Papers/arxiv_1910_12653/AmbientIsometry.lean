module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Zander, Jürgen Beyerer, "The Mueller
   matrix cone and its application to filtering", arXiv:1910.12653 (v2),
   https://arxiv.org/abs/1910.12653v2. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1910_12653.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Ambient Isometry and Mueller–PSD Characterization (Zander–Beyerer, Section 2)

Formalizes Section 2 of *The Mueller matrix cone and its application to filtering*
(`arXiv:1910.12653v2`):

- **Lemma **: `cloudeTransformC` is a Hermitian unitary involution on
  `Matrix (Fin 4) (Fin 4) ℂ` with eigenvalues `1` (multiplicity `12`) and `-1` (multiplicity `4`)
  and determinant `1`.
- **Lemma **: The restriction `cloudeTransformHerm` of `T` to real
  `4 × 4` matrices is a non-singular orthogonal linear transformation
  `Matrix (Fin 4) (Fin 4) ℝ ≃ₗᵢ[ℝ] Matrix.HermFrobenius (Fin 4)`.
- **Theorem **: `IsMuellerMatrix M ↔ (cloudeTransform M).PosSemidef`,
  every physical Mueller matrix is a sum of at most four non-depolarising matrices, rank-`≤ 1`
  (equivalently, single nonzero eigenvalue) positive semidefinite coherency implies
  `IsNonDepolarising M`, and every Mueller matrix satisfies `SatisfiesStokesCriterion M`.
- **Corollary **: `T` is a Frobenius isometry on `M₄(ℂ)` and an
  isometry between `M₄(ℝ)` and `Matrix.HermFrobenius (Fin 4)` mapping `muellerCone` onto
  `ProperCone.hermPsdCone (Fin 4)`.
-/

noncomputable section

namespace Papers.arxiv_1910_12653

public section

open Matrix Complex Module
open scoped InnerProductSpace ComplexConjugate ComplexOrder Matrix.Norms.Frobenius

/-! ### 1. Pauli Completeness and Cloude Matrix Algebra -/

private lemma trace_mul_four_cyc (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    (A * B * C * D).trace = (B * C * D * A).trace := by
  rw [mul_assoc A B C, mul_assoc A (B * C) D, Matrix.trace_mul_comm A]

private lemma sum_trace_pauliBasis_mul_smul_pauliBasis (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ k : Fin 4, (pauliBasis k * A).trace • pauliBasis k = (2 : ℂ) • A := by
  ext r c
  simp only [Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
  fin_cases r <;> fin_cases c <;>
    simp [pauliBasis_one, pauliBasis_two, pauliBasis_three] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

private lemma sum_pauliBasis_mul_mul_pauliBasis (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ b : Fin 4, pauliBasis b * A * pauliBasis b =
      (2 * A.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext r c
  simp only [Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
  fin_cases r <;> fin_cases c <;>
    simp [pauliBasis_one, pauliBasis_two, pauliBasis_three] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

private lemma pauliBasis_mul_self (i : Fin 4) : pauliBasis i * pauliBasis i = 1 := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [pauliBasis_one, pauliBasis_two, pauliBasis_three]

private lemma sum_trace_pauliBasis_mul_mul (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ a : Fin 4, (pauliBasis a * X).trace * (pauliBasis a * Y).trace = 2 * (X * Y).trace := by
  calc ∑ a : Fin 4, (pauliBasis a * X).trace * (pauliBasis a * Y).trace
      = ((∑ a : Fin 4, (pauliBasis a * X).trace • pauliBasis a) * Y).trace := by
          simp only [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul,
            smul_eq_mul]
    _ = (((2 : ℂ) • X) * Y).trace := by rw [sum_trace_pauliBasis_mul_smul_pauliBasis]
    _ = 2 * (X * Y).trace := by simp [Matrix.trace_smul]

private lemma sum_swap_prod {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a : α, ∑ b : β, ∑ i : γ, ∑ j : δ, f a b i j =
      ∑ i : γ, ∑ j : δ, ∑ a : α, ∑ b : β, f a b i j := by
  calc ∑ a : α, ∑ b : β, ∑ i : γ, ∑ j : δ, f a b i j
      = ∑ a : α, ∑ i : γ, ∑ b : β, ∑ j : δ, f a b i j :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ i : γ, ∑ a : α, ∑ b : β, ∑ j : δ, f a b i j := Finset.sum_comm
    _ = ∑ i : γ, ∑ j : δ, ∑ a : α, ∑ b : β, f a b i j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          calc ∑ a : α, ∑ b : β, ∑ j : δ, f a b i j
              = ∑ a : α, ∑ j : δ, ∑ b : β, f a b i j :=
                  Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
            _ = ∑ j : δ, ∑ a : α, ∑ b : β, f a b i j := Finset.sum_comm

/-! ### 2. Lemma : Unitary Involution and Spectrum of `T` -/

/-- `cloudeTransformC` is an involution: `T(T(M)) = M` (`T^2 = I`). -/
@[simp]
theorem cloudeTransformC_involutive (M : Matrix (Fin 4) (Fin 4) ℂ) :
    cloudeTransformC (cloudeTransformC M) = M := by
  ext c d
  simp only [cloudeTransformC_apply]
  have hterm : ∀ i j : Fin 4,
      ∑ a : Fin 4, ∑ b : Fin 4,
        (pauliBasis a * pauliBasis i * pauliBasis b * pauliBasis j).trace *
          (pauliBasis c * pauliBasis a * pauliBasis d * pauliBasis b).trace =
        if i = c ∧ j = d then (16 : ℂ) else 0 := fun i j ↦ by
    have hinner : ∀ b : Fin 4,
        ∑ a : Fin 4,
          (pauliBasis a * pauliBasis i * pauliBasis b * pauliBasis j).trace *
            (pauliBasis c * pauliBasis a * pauliBasis d * pauliBasis b).trace =
          2 * (pauliBasis c * pauliBasis i *
            (pauliBasis b * (pauliBasis j * pauliBasis d) * pauliBasis b)).trace := fun b ↦ by
      have hrw : ∑ a : Fin 4,
            (pauliBasis a * pauliBasis i * pauliBasis b * pauliBasis j).trace *
              (pauliBasis c * pauliBasis a * pauliBasis d * pauliBasis b).trace =
          ∑ a : Fin 4,
            (pauliBasis a * (pauliBasis i * pauliBasis b * pauliBasis j)).trace *
              (pauliBasis a * (pauliBasis d * pauliBasis b * pauliBasis c)).trace := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1
        · simp only [mul_assoc]
        · rw [trace_mul_four_cyc]; simp only [mul_assoc]
      rw [hrw, sum_trace_pauliBasis_mul_mul]
      congr 1
      calc (pauliBasis i * pauliBasis b * pauliBasis j *
              (pauliBasis d * pauliBasis b * pauliBasis c)).trace
          = ((pauliBasis i * pauliBasis b * pauliBasis j * pauliBasis d * pauliBasis b) *
              pauliBasis c).trace := by simp only [mul_assoc]
        _ = (pauliBasis c *
              (pauliBasis i * pauliBasis b * pauliBasis j * pauliBasis d * pauliBasis b)).trace :=
              Matrix.trace_mul_comm _ _
        _ = (pauliBasis c * pauliBasis i *
              (pauliBasis b * (pauliBasis j * pauliBasis d) * pauliBasis b)).trace := by
              simp only [mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [hinner, ← Matrix.mul_assoc, ← Finset.mul_sum]
    have hmul_sum : ∑ b : Fin 4,
          (pauliBasis c * pauliBasis i * pauliBasis b * pauliBasis j * pauliBasis d *
            pauliBasis b).trace =
        (pauliBasis c * pauliBasis i *
          ∑ b : Fin 4, pauliBasis b * (pauliBasis j * pauliBasis d) * pauliBasis b).trace := by
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [mul_assoc]
    rw [hmul_sum, sum_pauliBasis_mul_mul_pauliBasis, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, smul_eq_mul, trace_pauliBasis_mul_pauliBasis,
      trace_pauliBasis_mul_pauliBasis]
    by_cases hic : i = c <;> by_cases hjd : j = d
    · subst hic hjd; simp; norm_num
    · simp [hic, hjd]
    · simp [hic, Ne.symm hic]
    · simp [hic, Ne.symm hic]
  have h1 : (1 / 4 : ℂ) * ∑ a : Fin 4, ∑ b : Fin 4,
        ((1 / 4 : ℂ) * ∑ i : Fin 4, ∑ j : Fin 4,
          M i j * (pauliBasis a * pauliBasis i * pauliBasis b * pauliBasis j).trace) *
        (pauliBasis c * pauliBasis a * pauliBasis d * pauliBasis b).trace =
      (1 / 16 : ℂ) * ∑ a : Fin 4, ∑ b : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        M i j * ((pauliBasis a * pauliBasis i * pauliBasis b * pauliBasis j).trace *
          (pauliBasis c * pauliBasis a * pauliBasis d * pauliBasis b).trace) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, sum_swap_prod]
  simp_rw [← Finset.mul_sum, hterm]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_eq_single c (fun i _ hic ↦ by simp [hic]) (by simp)]
  rw [Finset.sum_eq_single d (fun j _ hjd ↦ by simp [hjd]) (by simp)]
  simp
  ring

/-- `cloudeTransformC` is self-adjoint (`T† = T`) for the complex Frobenius inner product. -/
theorem inner_cloudeTransformC_left (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    ⟪cloudeTransformC X, Y⟫_ℂ = ⟪X, cloudeTransformC Y⟫_ℂ := by
  simp only [Matrix.frobenius_inner_eq_sum_conj_mul, cloudeTransformC_apply,
    map_mul, map_div₀, map_one, map_ofNat, map_sum, Finset.mul_sum, Finset.sum_mul]
  have hswap := sum_swap_prod (fun a b i j : Fin 4 ↦
    (star (X i j) * star ((pauliBasis a * pauliBasis i * pauliBasis b * pauliBasis j).trace) *
      (1 / 4 : ℂ)) * Y a b)
  calc ∑ a : Fin 4, ∑ b : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        ((1 / 4 : ℂ) * (star (X i j) *
          star (pauliBasis a * pauliBasis i * pauliBasis b * pauliBasis j).trace)) * Y a b
      = ∑ a : Fin 4, ∑ b : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
          (star (X i j) *
            star ((pauliBasis a * pauliBasis i * pauliBasis b * pauliBasis j).trace) *
            (1 / 4 : ℂ)) * Y a b := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          (star (X i j) *
            star ((pauliBasis a * pauliBasis i * pauliBasis b * pauliBasis j).trace) *
            (1 / 4 : ℂ)) * Y a b := hswap
    _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          star (X i j) * ((1 / 4 : ℂ) *
            (Y a b * (pauliBasis i * pauliBasis a * pauliBasis j * pauliBasis b).trace)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          have htr : star (pauliBasis a * pauliBasis i * pauliBasis b * pauliBasis j).trace =
              (pauliBasis i * pauliBasis a * pauliBasis j * pauliBasis b).trace := by
            rw [← Matrix.trace_conjTranspose]
            simp only [Matrix.conjTranspose_mul, conjTranspose_pauliBasis, mul_assoc]
            rw [Matrix.trace_mul_comm (pauliBasis j) _]
            simp only [mul_assoc]
            rw [Matrix.trace_mul_comm (pauliBasis b) _]
            simp only [mul_assoc]
          rw [htr]
          ring

/-- `cloudeTransformC` preserves the complex Frobenius inner product (`T† T = T T† = I`). -/
theorem inner_cloudeTransformC (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    ⟪cloudeTransformC X, cloudeTransformC Y⟫_ℂ = ⟪X, Y⟫_ℂ := by
  rw [inner_cloudeTransformC_left, cloudeTransformC_involutive]

/-- `cloudeTransformC` preserves the complex Frobenius norm. -/
theorem norm_cloudeTransformC (X : Matrix (Fin 4) (Fin 4) ℂ) :
    ‖cloudeTransformC X‖ = ‖X‖ := by
  have hsq : ‖cloudeTransformC X‖ ^ 2 = ‖X‖ ^ 2 := by
    have h1 : ‖cloudeTransformC X‖ ^ 2 = (⟪cloudeTransformC X, cloudeTransformC X⟫_ℂ).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    have h2 : ‖X‖ ^ 2 = (⟪X, X⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) _
    rw [h1, h2, inner_cloudeTransformC]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `cloudeTransformC` as a linear isometric equivalence (unitary operator) on `M₄(ℂ)`. -/
def cloudeTransformCLIE :
    Matrix (Fin 4) (Fin 4) ℂ ≃ₗᵢ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toLinearMap := cloudeTransformC
  invFun := cloudeTransformC
  left_inv := cloudeTransformC_involutive
  right_inv := cloudeTransformC_involutive
  norm_map' := norm_cloudeTransformC

theorem cloudeTransformCLIE_apply (X : Matrix (Fin 4) (Fin 4) ℂ) :
    cloudeTransformCLIE X = cloudeTransformC X := by
  rfl

/-- The trace of `cloudeTransformC` on `M₄(ℂ)` is `8`. -/
theorem cloudeTransformC_trace :
    LinearMap.trace ℂ (Matrix (Fin 4) (Fin 4) ℂ) cloudeTransformC = 8 := by
  let B := Matrix.stdBasis ℂ (Fin 4) (Fin 4)
  rw [LinearMap.trace_eq_matrix_trace ℂ B cloudeTransformC]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hrepr : ∀ (M : Matrix (Fin 4) (Fin 4) ℂ) (p : Fin 4 × Fin 4),
      B.repr M p = M p.1 p.2 := fun M ⟨i, j⟩ ↦ by
    simp [B, Matrix.stdBasis]
  have hdiag : ∀ p : Fin 4 × Fin 4,
      B.repr (cloudeTransformC (B p)) p = (1 / 2 : ℂ) := fun p ↦ by
    rw [hrepr, Matrix.stdBasis_eq_single, cloudeTransformC_apply]
    have hsum : ∑ i : Fin 4, ∑ j : Fin 4,
          Matrix.single p.1 p.2 (1 : ℂ) i j *
            (pauliBasis p.1 * pauliBasis i * pauliBasis p.2 * pauliBasis j).trace =
        (pauliBasis p.1 * pauliBasis p.1 * pauliBasis p.2 * pauliBasis p.2).trace := by
      rw [Finset.sum_eq_single p.1
        (fun i _ hi ↦ by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [hi.symm])
        (by simp)]
      rw [Finset.sum_eq_single p.2
        (fun j _ hj ↦ by simp [hj.symm])
        (by simp)]
      simp
    rw [hsum, pauliBasis_mul_self, Matrix.one_mul, pauliBasis_mul_self,
      Matrix.trace_one, Fintype.card_fin]
    norm_num
  simp_rw [hdiag]
  norm_num

/-- The `+1` and `-1` eigenspaces of `cloudeTransformC` are complementary in `M₄(ℂ)`. -/
theorem isCompl_eigenspace_cloudeTransformC :
    IsCompl (Module.End.eigenspace cloudeTransformC 1)
      (Module.End.eigenspace cloudeTransformC (-1)) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]
    intro X hX
    rcases hX with ⟨h1, h2⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, one_smul] at h1
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, neg_one_smul] at h2
    have hneg : X = -X := h1.symm.trans h2
    have h2X : (2 : ℂ) • X = 0 := by
      calc (2 : ℂ) • X = X + X := two_smul ℂ X
        _ = X + (-X) := by conv_rhs => rw [← hneg]
        _ = 0 := add_neg_cancel X
    exact (smul_eq_zero.mp h2X).resolve_left (by norm_num)
  · rw [eq_top_iff]
    intro X _
    let Xp : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • (X + cloudeTransformC X)
    let Xm : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • (X - cloudeTransformC X)
    have hXp : Xp ∈ Module.End.eigenspace cloudeTransformC 1 := by
      rw [Module.End.mem_eigenspace_iff, one_smul]
      simp only [Xp, map_smul, map_add, cloudeTransformC_involutive]
      rw [add_comm]
    have hXm : Xm ∈ Module.End.eigenspace cloudeTransformC (-1) := by
      rw [Module.End.mem_eigenspace_iff, neg_one_smul]
      simp only [Xm, map_smul, map_sub, cloudeTransformC_involutive, ← smul_neg, neg_sub]
    have hsum : Xp + Xm = X := by
      ext i j
      simp only [Xp, Xm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [← hsum]
    exact Submodule.add_mem_sup hXp hXm

private def eigenspaceEquiv :
    (↥(Module.End.eigenspace cloudeTransformC 1) ×
      ↥(Module.End.eigenspace cloudeTransformC (-1))) ≃ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun p := p.1.1 + p.2.1
  map_add' _ _ := by simp [add_add_add_comm]
  map_smul' _ _ := by simp [smul_add]
  invFun X :=
    (⟨(1 / 2 : ℂ) • (X + cloudeTransformC X), by
      rw [Module.End.mem_eigenspace_iff, one_smul]
      simp [map_add, map_smul, cloudeTransformC_involutive, add_comm]⟩,
     ⟨(1 / 2 : ℂ) • (X - cloudeTransformC X), by
      rw [Module.End.mem_eigenspace_iff, neg_one_smul]
      simp [map_sub, map_smul, cloudeTransformC_involutive, ← smul_neg, neg_sub]⟩)
  left_inv p := by
    have h1 : cloudeTransformC p.1.1 = p.1.1 := by
      simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp p.1.2
    have h2 : cloudeTransformC p.2.1 = -p.2.1 := by
      simpa only [neg_one_smul] using Module.End.mem_eigenspace_iff.mp p.2.2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
      · ext i j; simp [map_add, h1, h2]; ring
  right_inv X := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

private lemma toMatrix_cloudeTransformC_eigenspaceBasis :
    let E1 := Module.End.eigenspace cloudeTransformC 1
    let En := Module.End.eigenspace cloudeTransformC (-1)
    let b1 := Module.finBasis ℂ E1
    let bn := Module.finBasis ℂ En
    let b := (b1.prod bn).map eigenspaceEquiv
    LinearMap.toMatrix b b cloudeTransformC =
      Matrix.fromBlocks (1 : Matrix (Fin (finrank ℂ E1)) (Fin (finrank ℂ E1)) ℂ) 0 0
        (-1 : Matrix (Fin (finrank ℂ En)) (Fin (finrank ℂ En)) ℂ) := by
  intro E1 En b1 bn b
  have hconj : eigenspaceEquiv.symm.toLinearMap ∘ₗ cloudeTransformC ∘ₗ eigenspaceEquiv.toLinearMap =
      LinearMap.prodMap (LinearMap.id : E1 →ₗ[ℂ] E1) (-LinearMap.id : En →ₗ[ℂ] En) := by
    refine LinearMap.ext fun p ↦ ?_
    rcases p with ⟨x₁, x₂⟩
    have h1 : cloudeTransformC x₁.1 = x₁.1 := by
      simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp x₁.2
    have h2 : cloudeTransformC x₂.1 = -x₂.1 := by
      simpa only [neg_one_smul] using Module.End.mem_eigenspace_iff.mp x₂.2
    change eigenspaceEquiv.symm (cloudeTransformC (x₁.1 + x₂.1)) = (x₁, -x₂)
    rw [eigenspaceEquiv.symm_apply_eq, map_add, h1, h2]
    rfl
  have hmat : LinearMap.toMatrix b b cloudeTransformC =
      LinearMap.toMatrix (b1.prod bn) (b1.prod bn)
        (eigenspaceEquiv.symm.toLinearMap ∘ₗ cloudeTransformC ∘ₗ eigenspaceEquiv.toLinearMap) := by
    ext p q
    simp [b, LinearMap.toMatrix_apply, Basis.map_repr]
  rw [hmat, hconj]
  ext p q
  rcases p with i | i <;> rcases q with j | j <;>
    simp [LinearMap.toMatrix_apply, Basis.prod_apply, Finsupp.single_apply, Matrix.one_apply,
      eq_comm]

/-- The `+1` eigenspace of `cloudeTransformC` has complex dimension `12`. -/
theorem finrank_eigenspace_cloudeTransformC_one :
    Module.finrank ℂ (Module.End.eigenspace cloudeTransformC 1) = 12 := by
  let E1 := Module.End.eigenspace cloudeTransformC 1
  let En := Module.End.eigenspace cloudeTransformC (-1)
  let b1 := Module.finBasis ℂ E1
  let bn := Module.finBasis ℂ En
  let b := (b1.prod bn).map eigenspaceEquiv
  have hsum_dim : finrank ℂ E1 + finrank ℂ En = 16 := by
    rw [← finrank_prod, LinearEquiv.finrank_eq eigenspaceEquiv]
    simp [Module.finrank_matrix]
  have htr : LinearMap.trace ℂ (Matrix (Fin 4) (Fin 4) ℂ) cloudeTransformC =
      (finrank ℂ E1 : ℂ) - (finrank ℂ En : ℂ) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b cloudeTransformC,
      toMatrix_cloudeTransformC_eigenspaceBasis,
      Matrix.trace, Fintype.sum_sum_type]
    simp [Matrix.diag_apply, sub_eq_add_neg]
  rw [cloudeTransformC_trace] at htr
  have hdiff_nat : (finrank ℂ E1 : ℂ) + (finrank ℂ En : ℂ) = 16 := by exact_mod_cast hsum_dim
  have h24 : (finrank ℂ E1 : ℂ) = (12 : ℕ) := by
    calc (finrank ℂ E1 : ℂ) = ((finrank ℂ E1 : ℂ) + (finrank ℂ En : ℂ) +
          ((finrank ℂ E1 : ℂ) - (finrank ℂ En : ℂ))) / 2 := by ring
      _ = (16 + 8) / 2 := by rw [hdiff_nat, ← htr]
      _ = (12 : ℕ) := by norm_num
  exact Nat.cast_injective h24

/-- The `-1` eigenspace of `cloudeTransformC` has complex dimension `4`. -/
theorem finrank_eigenspace_cloudeTransformC_neg_one :
    Module.finrank ℂ (Module.End.eigenspace cloudeTransformC (-1)) = 4 := by
  have hsum_dim :
      finrank ℂ (Module.End.eigenspace cloudeTransformC 1) +
        finrank ℂ (Module.End.eigenspace cloudeTransformC (-1)) = 16 := by
    rw [← finrank_prod, LinearEquiv.finrank_eq eigenspaceEquiv]
    simp [Module.finrank_matrix]
  have h12 : finrank ℂ (Module.End.eigenspace cloudeTransformC 1) = 12 :=
    finrank_eigenspace_cloudeTransformC_one
  exact Nat.add_left_cancel (by
    calc 12 + finrank ℂ (Module.End.eigenspace cloudeTransformC (-1))
        = finrank ℂ (Module.End.eigenspace cloudeTransformC 1) +
            finrank ℂ (Module.End.eigenspace cloudeTransformC (-1)) := by rw [h12]
      _ = 16 := hsum_dim
      _ = 12 + 4 := by norm_num)

/-- The eigenvalues of `cloudeTransformC` are precisely `1` and `-1`. -/
theorem hasEigenvalue_cloudeTransformC_iff (μ : ℂ) :
    Module.End.HasEigenvalue cloudeTransformC μ ↔ μ = 1 ∨ μ = -1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨X, hXeig, hXne⟩ := h.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hXeig
    have hsq : cloudeTransformC (cloudeTransformC X) = (μ ^ 2) • X := by
      rw [hXeig, map_smul, hXeig, smul_smul, sq]
    rw [cloudeTransformC_involutive] at hsq
    have hsub : (μ ^ 2 - 1) • X = 0 := by
      rw [sub_smul, one_smul, ← hsq, sub_self]
    have hμ : μ ^ 2 - 1 = 0 := (smul_eq_zero.mp hsub).resolve_right hXne
    have hfac : (μ - 1) * (μ + 1) = 0 := by linear_combination hμ
    rcases mul_eq_zero.mp hfac with hm | hp
    · exact Or.inl (sub_eq_zero.mp hm)
    · exact Or.inr (add_eq_zero_iff_eq_neg.mp hp)
  · rintro (rfl | rfl)
    · rw [Module.End.hasEigenvalue_iff]
      intro hbot
      have h0 := congrArg (fun S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) ↦ finrank ℂ S) hbot
      simp [finrank_eigenspace_cloudeTransformC_one] at h0
    · rw [Module.End.hasEigenvalue_iff]
      intro hbot
      have h0 := congrArg (fun S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) ↦ finrank ℂ S) hbot
      simp [finrank_eigenspace_cloudeTransformC_neg_one] at h0

/-- `LinearMap.det cloudeTransformC = 1`. -/
theorem det_cloudeTransformC : LinearMap.det cloudeTransformC = 1 := by
  let E1 := Module.End.eigenspace cloudeTransformC 1
  let En := Module.End.eigenspace cloudeTransformC (-1)
  let b1 := Module.finBasis ℂ E1
  let bn := Module.finBasis ℂ En
  let b := (b1.prod bn).map eigenspaceEquiv
  rw [← LinearMap.det_toMatrix b cloudeTransformC,
    toMatrix_cloudeTransformC_eigenspaceBasis,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_neg, Matrix.det_one,
    mul_one, Fintype.card_fin, finrank_eigenspace_cloudeTransformC_neg_one]
  norm_num

/-! ### 3. Lemma : Real Orthogonal Isomorphism `R ≃ₗᵢ H⁴` -/

/-- Applying `cloudeTransformC` to a complex Hermitian matrix yields a real matrix. -/
theorem im_cloudeTransformC_of_isHermitian {H : Matrix (Fin 4) (Fin 4) ℂ}
    (hH : H.IsHermitian) (i j : Fin 4) : (cloudeTransformC H i j).im = 0 := by
  have hconj : star (cloudeTransformC H i j) = cloudeTransformC H i j := by
    simp only [cloudeTransformC_apply, star_def, map_mul, map_div₀, map_one, map_ofNat, map_sum]
    congr 1
    calc ∑ a : Fin 4, ∑ b : Fin 4,
          star (H a b) * star (pauliBasis i * pauliBasis a * pauliBasis j * pauliBasis b).trace
        = ∑ a : Fin 4, ∑ b : Fin 4,
            H b a * (pauliBasis i * pauliBasis b * pauliBasis j * pauliBasis a).trace := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          have hHab : star (H a b) = H b a := by
            simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hH b) a
          have htr : star (pauliBasis i * pauliBasis a * pauliBasis j * pauliBasis b).trace =
              (pauliBasis i * pauliBasis b * pauliBasis j * pauliBasis a).trace := by
            rw [← Matrix.trace_conjTranspose]
            simp only [Matrix.conjTranspose_mul, conjTranspose_pauliBasis, mul_assoc]
            rw [Matrix.trace_mul_comm (pauliBasis b) _]
            simp only [mul_assoc]
            rw [Matrix.trace_mul_comm (pauliBasis j) _]
            simp only [mul_assoc]
            rw [Matrix.trace_mul_comm (pauliBasis a) _]
            simp only [mul_assoc]
          rw [hHab, htr]
      _ = ∑ b : Fin 4, ∑ a : Fin 4,
            H b a * (pauliBasis i * pauliBasis b * pauliBasis j * pauliBasis a).trace :=
          Finset.sum_comm
  exact Complex.conj_eq_iff_im.mp hconj

/-- The inverse of `cloudeTransformHerm` from `Matrix.HermFrobenius (Fin 4)` to `M₄(ℝ)`. -/
def invCloudeTransformHerm :
    Matrix.HermFrobenius (Fin 4) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ where
  toFun H := Matrix.of fun i j ↦ (cloudeTransformC H.toMatrix i j).re
  map_add' H₁ H₂ := by
    ext i j
    simp [map_add]
  map_smul' c H := by
    ext i j
    have hs : (c • H).toMatrix = (c : ℂ) • H.toMatrix := by
      ext a b; simp [Complex.real_smul]
    simp [hs]

theorem invCloudeTransformHerm_apply (H : Matrix.HermFrobenius (Fin 4)) (i j : Fin 4) :
    invCloudeTransformHerm H i j = (cloudeTransformC H.toMatrix i j).re := by
  rfl

private lemma cloudeTransform_eq (M : Matrix (Fin 4) (Fin 4) ℝ) :
    cloudeTransform M = cloudeTransformC (M.map Complex.ofReal) := by
  ext a b; exact cloudeTransform_apply M a b

theorem invCloudeTransformHerm_cloudeTransformHerm (M : Matrix (Fin 4) (Fin 4) ℝ) :
    invCloudeTransformHerm (cloudeTransformHerm M) = M := by
  ext i j
  rw [invCloudeTransformHerm_apply, toMatrix_cloudeTransformHerm, cloudeTransform_eq,
    cloudeTransformC_involutive]
  simp

theorem cloudeTransformHerm_invCloudeTransformHerm (H : Matrix.HermFrobenius (Fin 4)) :
    cloudeTransformHerm (invCloudeTransformHerm H) = H := by
  apply Matrix.HermFrobenius.toMatrix_injective
  rw [toMatrix_cloudeTransformHerm]
  have hmap : (invCloudeTransformHerm H).map Complex.ofReal = cloudeTransformC H.toMatrix := by
    ext i j
    rw [Matrix.map_apply, invCloudeTransformHerm_apply]
    exact Complex.ext rfl (im_cloudeTransformC_of_isHermitian H.isHermitian_toMatrix i j).symm
  rw [cloudeTransform_eq, hmap, cloudeTransformC_involutive]

/-- `cloudeTransformHerm` preserves the real Frobenius inner product (orthogonal map `R → C`). -/
theorem inner_cloudeTransformHerm (M N : Matrix (Fin 4) (Fin 4) ℝ) :
    inner ℝ (cloudeTransformHerm M) (cloudeTransformHerm N) = ⟪M, N⟫_ℝ := by
  rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, toMatrix_cloudeTransformHerm,
    toMatrix_cloudeTransformHerm]
  have h1 : ((cloudeTransform M * cloudeTransform N).trace).re =
      (⟪cloudeTransform M, cloudeTransform N⟫_ℂ).re := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      (isHermitian_cloudeTransform M).eq]
  rw [h1, cloudeTransform_eq, cloudeTransform_eq, inner_cloudeTransformC,
    Matrix.frobenius_inner_eq_sum_conj_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Complex.conj_ofReal]

/-- `cloudeTransformHerm` preserves the real Frobenius norm. -/
theorem norm_cloudeTransformHerm (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ‖cloudeTransformHerm M‖ = ‖M‖ := by
  have hsq : ‖cloudeTransformHerm M‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_cloudeTransformHerm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Lemma : `cloudeTransformHerm` packaged as a linear isometric
equivalence `M₄(ℝ) ≃ₗᵢ[ℝ] Matrix.HermFrobenius (Fin 4)`. -/
def cloudeTransformHermEquiv :
    Matrix (Fin 4) (Fin 4) ℝ ≃ₗᵢ[ℝ] Matrix.HermFrobenius (Fin 4) where
  toLinearMap := cloudeTransformHerm
  invFun := invCloudeTransformHerm
  left_inv := invCloudeTransformHerm_cloudeTransformHerm
  right_inv := cloudeTransformHerm_invCloudeTransformHerm
  norm_map' := norm_cloudeTransformHerm

theorem cloudeTransformHermEquiv_apply (M : Matrix (Fin 4) (Fin 4) ℝ) :
    cloudeTransformHermEquiv M = cloudeTransformHerm M := by
  rfl

theorem cloudeTransformHermEquiv_symm_apply (H : Matrix.HermFrobenius (Fin 4)) :
    cloudeTransformHermEquiv.symm H = invCloudeTransformHerm H := by
  rfl

/-! ### 4. Theorem  and Corollary  -/

private lemma im_trace_pauliBasis_mul_jones_mul (J : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin 4) : ((pauliBasis i * J * pauliBasis j * Jᴴ).trace).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← RCLike.star_def, ← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    conjTranspose_pauliBasis, ← mul_assoc]
  rw [trace_mul_four_cyc, trace_mul_four_cyc, trace_mul_four_cyc]

/-- The complex `4`-vector associated with a Jones matrix `J ∈ M₂(ℂ)`:
`v_a = (1 / √2) Tr(σ_a J)`. -/
def jonesVector (J : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℂ :=
  fun a ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * (pauliBasis a * J).trace

theorem jonesVector_apply (J : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 4) :
    jonesVector J a = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (pauliBasis a * J).trace := by
  rfl

/-- Inverse reconstruction of a Jones matrix from a `4`-vector `v ∈ ℂ⁴`:
`J = (1 / √2) ∑ a, v_a σ_a`. -/
def jonesOfVector (v : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • ∑ a : Fin 4, v a • pauliBasis a

theorem jonesVector_jonesOfVector (v : Fin 4 → ℂ) :
    jonesVector (jonesOfVector v) = v := by
  ext a
  simp only [jonesVector_apply, jonesOfVector, Matrix.mul_smul, Matrix.mul_sum,
    Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, trace_pauliBasis_mul_pauliBasis]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  push_cast
  field_simp [hne]
  rw [hsq]
  ring

/-- The Cloude transform of a non-depolarising Mueller–Jones matrix `muellerOfJones J` is the
rank-`≤ 1` Hermitian outer product `(jonesVector J) (jonesVector J)ᴴ`. -/
theorem cloudeTransform_muellerOfJones (J : Matrix (Fin 2) (Fin 2) ℂ) :
    cloudeTransform (muellerOfJones J) =
      Matrix.vecMulVec (jonesVector J) (star (jonesVector J)) := by
  ext a b
  rw [cloudeTransform_apply, cloudeTransformC_apply]
  have hreal : ∀ i j : Fin 4,
      ((muellerOfJones J i j : ℝ) : ℂ) =
        (1 / 2 : ℂ) * (pauliBasis i * J * pauliBasis j * Jᴴ).trace := fun i j ↦ by
    rw [muellerOfJones_apply]
    refine Complex.ext rfl ?_
    simp [im_trace_pauliBasis_mul_jones_mul]
  simp_rw [Matrix.map_apply, hreal]
  have hinner : ∀ j : Fin 4,
      ∑ i : Fin 4,
        ((1 / 2 : ℂ) * (pauliBasis i * J * pauliBasis j * Jᴴ).trace) *
          (pauliBasis a * pauliBasis i * pauliBasis b * pauliBasis j).trace =
        (pauliBasis j * (Jᴴ * pauliBasis b) * pauliBasis j * (pauliBasis a * J)).trace := fun j ↦ by
    have hrw : ∑ i : Fin 4,
          ((1 / 2 : ℂ) * (pauliBasis i * J * pauliBasis j * Jᴴ).trace) *
            (pauliBasis a * pauliBasis i * pauliBasis b * pauliBasis j).trace =
        (1 / 2 : ℂ) * ∑ i : Fin 4,
          (pauliBasis i * (J * pauliBasis j * Jᴴ)).trace *
            (pauliBasis i * (pauliBasis b * pauliBasis j * pauliBasis a)).trace := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : (pauliBasis a * pauliBasis i * pauliBasis b * pauliBasis j).trace =
          (pauliBasis i * (pauliBasis b * pauliBasis j * pauliBasis a)).trace := by
        rw [trace_mul_four_cyc]; simp only [mul_assoc]
      rw [h1]
      simp only [mul_assoc]
    rw [hrw, sum_trace_pauliBasis_mul_mul]
    have hrot : (J * pauliBasis j * Jᴴ * (pauliBasis b * pauliBasis j * pauliBasis a)).trace =
        (pauliBasis j * (Jᴴ * pauliBasis b) * pauliBasis j * (pauliBasis a * J)).trace := by
      calc (J * pauliBasis j * Jᴴ * (pauliBasis b * pauliBasis j * pauliBasis a)).trace
          = (J * (pauliBasis j * Jᴴ * pauliBasis b * pauliBasis j * pauliBasis a)).trace := by
              simp only [mul_assoc]
        _ = ((pauliBasis j * Jᴴ * pauliBasis b * pauliBasis j * pauliBasis a) * J).trace :=
              Matrix.trace_mul_comm _ _
        _ = (pauliBasis j * (Jᴴ * pauliBasis b) * pauliBasis j * (pauliBasis a * J)).trace := by
              simp only [mul_assoc]
    rw [hrot]
    ring
  rw [Finset.sum_comm]
  simp_rw [hinner]
  have hsum_j : ∑ j : Fin 4,
        (pauliBasis j * (Jᴴ * pauliBasis b) * pauliBasis j * (pauliBasis a * J)).trace =
      2 * (Jᴴ * pauliBasis b).trace * (pauliBasis a * J).trace := by
    have hmul : ∑ j : Fin 4,
          (pauliBasis j * (Jᴴ * pauliBasis b) * pauliBasis j * (pauliBasis a * J)).trace =
        ((∑ j : Fin 4, pauliBasis j * (Jᴴ * pauliBasis b) * pauliBasis j) *
          (pauliBasis a * J)).trace := by
      rw [Finset.sum_mul, Matrix.trace_sum]
    rw [hmul, sum_pauliBasis_mul_mul_pauliBasis, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, smul_eq_mul, mul_assoc]
  rw [hsum_j]
  have hconj : star (pauliBasis b * J).trace = (Jᴴ * pauliBasis b).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, conjTranspose_pauliBasis]
  simp only [Matrix.vecMulVec_apply, jonesVector_apply, Pi.star_apply, star_mul', RCLike.star_def,
    Complex.conj_ofReal, hconj]
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  push_cast
  field_simp [hne]
  rw [hsq]
  ring

/-- Every Mueller–Jones matrix has positive semidefinite Cloude matrix. -/
theorem posSemidef_cloudeTransform_muellerOfJones (J : Matrix (Fin 2) (Fin 2) ℂ) :
    (cloudeTransform (muellerOfJones J)).PosSemidef := by
  rw [cloudeTransform_muellerOfJones]
  exact Matrix.posSemidef_vecMulVec_self_star (jonesVector J)

/-- Theorem  (forward ensemble decomposition into `≤ 4` pure Jones
components): if `(cloudeTransform M).PosSemidef`, then `M` is a sum of 4 Mueller–Jones matrices. -/
theorem exists_fin_four_muellerOfJones_of_posSemidef {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hPSD : (cloudeTransform M).PosSemidef) :
    ∃ J : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ, M = ∑ r : Fin 4, muellerOfJones (J r) := by
  let H := cloudeTransform M
  have hH : H.IsHermitian := hPSD.isHermitian
  let U := (hH.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ)
  let v : Fin 4 → Fin 4 → ℂ := fun r i ↦
    ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * U i r
  let J : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun r ↦ jonesOfVector (v r)
  refine ⟨J, ?_⟩
  apply cloudeTransformHermEquiv.injective
  apply Matrix.HermFrobenius.toMatrix_injective
  rw [cloudeTransformHermEquiv_apply, cloudeTransformHermEquiv_apply,
    toMatrix_cloudeTransformHerm, toMatrix_cloudeTransformHerm, map_sum]
  have hH_sum : H = ∑ r : Fin 4, Matrix.vecMulVec (v r) (star (v r)) := by
    ext i j
    rw [hH.apply_eq_sum_eigenvalues i j]
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, v, RCLike.star_def,
      map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hnn : 0 ≤ hH.eigenvalues r := hPSD.eigenvalues_nonneg r
    have hsq : ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) *
        ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) = (hH.eigenvalues r : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hnn
    calc (hH.eigenvalues r : ℂ) * U i r * star (U j r)
        = (((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) *
            ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ)) * U i r * star (U j r) := by rw [hsq]
      _ = ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * U i r *
            (((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * (star (U j r))) := by ring
  change H = ∑ r : Fin 4, cloudeTransform (muellerOfJones (J r))
  rw [hH_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [cloudeTransform_muellerOfJones, jonesVector_jonesOfVector]

/-- **Theorem **: a real `4 × 4` matrix `M` is a physical Mueller
matrix if and only if its Cloude Hermitian matrix `cloudeTransform M` is positive semidefinite.
-/
theorem isMuellerMatrix_iff_posSemidef (M : Matrix (Fin 4) (Fin 4) ℝ) :
    IsMuellerMatrix M ↔ (cloudeTransform M).PosSemidef := by
  refine ⟨?_, fun hPSD ↦ ?_⟩
  · intro hM
    rcases (isMuellerMatrix_iff).mp hM with ⟨k, J, rfl⟩
    rw [map_sum]
    exact Matrix.posSemidef_sum Finset.univ fun r _ ↦
      posSemidef_cloudeTransform_muellerOfJones (J r)
  · obtain ⟨J, hM⟩ := exists_fin_four_muellerOfJones_of_posSemidef hPSD
    exact (isMuellerMatrix_iff).mpr ⟨4, J, hM⟩

/-- Every physical Mueller matrix is the sum of at most four non-depolarising (Mueller–Jones)
matrices (Section 1 / Theorem ). -/
theorem exists_fin_four_muellerOfJones_of_isMuellerMatrix {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : IsMuellerMatrix M) :
    ∃ J : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ, M = ∑ r : Fin 4, muellerOfJones (J r) :=
  exists_fin_four_muellerOfJones_of_posSemidef
    ((isMuellerMatrix_iff_posSemidef M).mp hM)

/-- **Theorem  (non-depolarising rank-1 part)**: if `cloudeTransform M`
is positive semidefinite and has rank `≤ 1`, then `M` is non-depolarising (`∃ J, M = M(J)`). -/
theorem isNonDepolarising_of_posSemidef_rank_le_one {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hPSD : (cloudeTransform M).PosSemidef) (hrank : (cloudeTransform M).rank ≤ 1) :
    IsNonDepolarising M := by
  let H := cloudeTransform M
  have hH : H.IsHermitian := hPSD.isHermitian
  have hzeros : ∀ i : Fin (Fintype.card (Fin 4)), 1 ≤ (i : ℕ) → hH.eigenvalues₀ i = 0 :=
    (hPSD.rank_le_iff_eigenvalues₀_eq_zero 1).mp hrank
  let e : Fin (Fintype.card (Fin 4)) ≃ Fin 4 :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 4)))
  let i0 : Fin 4 := e ⟨0, by decide⟩
  let U := (hH.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ)
  let v : Fin 4 → ℂ := fun a ↦ ((Real.sqrt (hH.eigenvalues i0) : ℝ) : ℂ) * U a i0
  refine (isNonDepolarising_iff).mpr ⟨jonesOfVector v, ?_⟩
  apply cloudeTransformHermEquiv.injective
  apply Matrix.HermFrobenius.toMatrix_injective
  rw [cloudeTransformHermEquiv_apply, cloudeTransformHermEquiv_apply,
    toMatrix_cloudeTransformHerm, toMatrix_cloudeTransformHerm,
    cloudeTransform_muellerOfJones, jonesVector_jonesOfVector]
  change H = Matrix.vecMulVec v (star v)
  ext a b
  rw [hH.apply_eq_sum_eigenvalues a b]
  have hsingle : ∀ k : Fin 4, k ≠ i0 → hH.eigenvalues k = 0 := fun k hk ↦ by
    have hk_ne : e.symm k ≠ ⟨0, by decide⟩ := fun h ↦ hk (by simpa [i0] using congrArg e h)
    have hk_ge : 1 ≤ (e.symm k : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk_ne)
    have h0 := hzeros (e.symm k) hk_ge
    dsimp only [e] at h0 ⊢
    rwa [← hH.eigenvalues_apply_equivOfCardEq (e.symm k), Equiv.apply_symm_apply] at h0
  rw [Finset.sum_eq_single i0 (fun k _ hk ↦ by simp [hsingle k hk]) (by simp)]
  have hnn : 0 ≤ hH.eigenvalues i0 := hPSD.eigenvalues_nonneg i0
  have hsq : ((Real.sqrt (hH.eigenvalues i0) : ℝ) : ℂ) *
      ((Real.sqrt (hH.eigenvalues i0) : ℝ) : ℂ) = (hH.eigenvalues i0 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hnn
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, v, RCLike.star_def, map_mul,
    Complex.conj_ofReal]
  calc (hH.eigenvalues i0 : ℂ) * U a i0 * star (U b i0)
      = (((Real.sqrt (hH.eigenvalues i0) : ℝ) : ℂ) *
          ((Real.sqrt (hH.eigenvalues i0) : ℝ) : ℂ)) * U a i0 * star (U b i0) := by rw [hsq]
    _ = ((Real.sqrt (hH.eigenvalues i0) : ℝ) : ℂ) * U a i0 *
          (((Real.sqrt (hH.eigenvalues i0) : ℝ) : ℂ) * star (U b i0)) := by ring

/-- Exact one-nonzero-eigenvalue form of Theorem : if `cloudeTransform M`
is positive semidefinite and has exactly one nonzero eigenvalue, then `M` is non-depolarising. -/
theorem isNonDepolarising_of_card_nonzero_eigenvalues_eq_one {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hPSD : (cloudeTransform M).PosSemidef)
    (hcard : Fintype.card {i : Fin 4 // (isHermitian_cloudeTransform M).eigenvalues i ≠ 0} = 1) :
    IsNonDepolarising M := by
  have hrank : (cloudeTransform M).rank ≤ 1 := by
    let hH := isHermitian_cloudeTransform M
    rw [hH.rank_eq_card_non_zero_eigenvalues₀]
    let e : Fin (Fintype.card (Fin 4)) ≃ Fin 4 :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 4)))
    have heq : Fintype.card {i : Fin (Fintype.card (Fin 4)) // hH.eigenvalues₀ i ≠ 0} =
        Fintype.card {i : Fin 4 // hH.eigenvalues i ≠ 0} := by
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨i, hi⟩ ↦ ⟨e i, by
            dsimp only [e]
            rw [hH.eigenvalues_apply_equivOfCardEq i]; exact hi⟩
          invFun := fun ⟨j, hj⟩ ↦ ⟨e.symm j, by
            have heq_j := hH.eigenvalues_apply_equivOfCardEq (e.symm j)
            change hH.eigenvalues (e (e.symm j)) = hH.eigenvalues₀ (e.symm j) at heq_j
            rw [Equiv.apply_symm_apply] at heq_j
            rwa [← heq_j]⟩
          left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (e.symm_apply_apply i)
          right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (e.apply_symm_apply j) }
    rw [heq, hcard]
  exact isNonDepolarising_of_posSemidef_rank_le_one hPSD hrank

private def stokesHerm (s : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ i : Fin 4, (s i : ℂ) • pauliBasis i

private lemma isHermitian_stokesHerm (s : Fin 4 → ℝ) : (stokesHerm s).IsHermitian := by
  rw [IsHermitian, stokesHerm, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, conjTranspose_pauliBasis]

private lemma mem_stokesCone_iff_posSemidef (s : Fin 4 → ℝ) :
    s ∈ stokesCone ↔ (stokesHerm s).PosSemidef := by
  have hmat : stokesHerm s = !![((s 0 + s 3 : ℝ) : ℂ), (s 1 : ℂ) - (s 2 : ℂ) * I;
      (s 1 : ℂ) + (s 2 : ℂ) * I, ((s 0 - s 3 : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stokesHerm, Fin.sum_univ_four, pauliBasis_one, pauliBasis_two, pauliBasis_three] <;>
      ring
  have hpos_iff : (stokesHerm s).PosSemidef ↔
      ∀ x : Fin 2 → ℂ, 0 ≤ (star x ⬝ᵥ (stokesHerm s *ᵥ x)).re := by
    refine ⟨fun h x ↦ h.re_dotProduct_nonneg x, fun h ↦ ?_⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_stokesHerm s) fun x ↦ ?_
    rw [← Complex.re_nonneg_iff_nonneg ((isHermitian_stokesHerm s).star_dotProduct_mulVec_comm x x)]
    exact h x
  rw [mem_stokesCone_iff, hpos_iff]
  have hquad : ∀ a b c d : ℝ,
      (star ![a + c * I, b + d * I] ⬝ᵥ stokesHerm s *ᵥ ![a + c * I, b + d * I]).re =
        (s 0 + s 3) * (a ^ 2 + c ^ 2) + (s 0 - s 3) * (b ^ 2 + d ^ 2) +
          2 * s 1 * (a * b + c * d) + 2 * s 2 * (a * d - b * c) := fun a b c d ↦ by
    rw [hmat]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  refine ⟨fun ⟨hs0, hsdet⟩ x ↦ ?_, fun h ↦ ?_⟩
  · have hx0 : x = ![(x 0).re + (x 0).im * I, (x 1).re + (x 1).im * I] := by
      ext i; fin_cases i <;> simp [Complex.re_add_im]
    rw [hx0, hquad]
    set a := (x 0).re; set b := (x 1).re; set c := (x 0).im; set d := (x 1).im
    rcases eq_or_lt_of_le hs0 with h0 | hpos
    · have h123 : s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2 ≤ 0 := by nlinarith
      have h1 : s 1 = 0 := by nlinarith
      have h2 : s 2 = 0 := by nlinarith
      have h3 : s 3 = 0 := by nlinarith
      rw [← h0, h1, h2, h3]; ring_nf; exact le_rfl
    · have h01 : 0 ≤ s 0 + s 3 := by nlinarith
      have hmul : (s 0 + s 3) * ((s 0 + s 3) * (a ^ 2 + c ^ 2) + (s 0 - s 3) * (b ^ 2 + d ^ 2) +
          2 * s 1 * (a * b + c * d) + 2 * s 2 * (a * d - b * c)) =
          ((s 0 + s 3) * a + s 1 * b + s 2 * d) ^ 2 +
            ((s 0 + s 3) * c + s 1 * d - s 2 * b) ^ 2 +
            (s 0 ^ 2 - (s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2)) * (b ^ 2 + d ^ 2) := by ring
      rcases eq_or_lt_of_le h01 with hsum0 | hsum_pos
      · have h1 : s 1 = 0 := by nlinarith
        have h2 : s 2 = 0 := by nlinarith
        have h3 : s 3 = -s 0 := by linarith
        rw [h1, h2, h3]; nlinarith [sq_nonneg b, sq_nonneg d]
      · nlinarith [sq_nonneg ((s 0 + s 3) * a + s 1 * b + s 2 * d),
          sq_nonneg ((s 0 + s 3) * c + s 1 * d - s 2 * b),
          sq_nonneg b, sq_nonneg d]
  · have hquad_eval : ∀ a b c d : ℝ,
        0 ≤ (s 0 + s 3) * (a ^ 2 + c ^ 2) + (s 0 - s 3) * (b ^ 2 + d ^ 2) +
          2 * s 1 * (a * b + c * d) + 2 * s 2 * (a * d - b * c) := fun a b c d ↦ by
      rw [← hquad a b c d]
      exact h _
    have htop' : 0 ≤ s 0 + s 3 := by
      have h1 := hquad_eval 1 0 0 0
      linarith
    have hbot' : 0 ≤ s 0 - s 3 := by
      have h1 := hquad_eval 0 1 0 0
      linarith
    have hs0 : 0 ≤ s 0 := by linarith
    have hsdet : s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2 ≤ s 0 ^ 2 := by
      have hv := hquad_eval (-s 1) (s 0 + s 3) (s 2) 0
      have hid : (s 0 + s 3) * ((-s 1) ^ 2 + s 2 ^ 2) + (s 0 - s 3) * ((s 0 + s 3) ^ 2 + 0 ^ 2) +
          2 * s 1 * (-s 1 * (s 0 + s 3) + s 2 * 0) +
          2 * s 2 * (-s 1 * 0 - (s 0 + s 3) * s 2) =
          (s 0 + s 3) * (s 0 ^ 2 - (s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2)) := by ring
      rw [hid] at hv
      rcases eq_or_lt_of_le htop' with h03_eq | h03_pos
      · have hv1 := hquad_eval (-(2 * s 0 + 1)) (s 1) 0 (s 2)
        have h03' : s 3 = -s 0 := by linarith
        rw [h03'] at hv1
        have hsimpl : (s 0 + -s 0) * ((-(2 * s 0 + 1)) ^ 2 + 0 ^ 2) +
            (s 0 - -s 0) * (s 1 ^ 2 + s 2 ^ 2) +
            2 * s 1 * (-(2 * s 0 + 1) * s 1 + 0 * s 2) +
            2 * s 2 * (-(2 * s 0 + 1) * s 2 - s 1 * 0) =
            -2 * (s 0 + 1) * (s 1 ^ 2 + s 2 ^ 2) := by ring
        rw [hsimpl] at hv1
        have h12_le : s 1 ^ 2 + s 2 ^ 2 ≤ 0 := by nlinarith
        have hs12 : s 1 ^ 2 + s 2 ^ 2 = 0 := le_antisymm h12_le (by positivity)
        rw [h03']; nlinarith
      · nlinarith
    exact ⟨hs0, hsdet⟩

private lemma stokesHerm_muellerOfJones_mulVec (J : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 4 → ℝ) :
    stokesHerm (muellerOfJones J *ᵥ s) = J * stokesHerm s * Jᴴ := by
  have hreal : ∀ i : Fin 4, ((muellerOfJones J *ᵥ s) i : ℂ) =
      (1 / 2 : ℂ) * (pauliBasis i * (J * stokesHerm s * Jᴴ)).trace := fun i ↦ by
    rw [Matrix.mulVec, dotProduct]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    have hj : ∀ j : Fin 4, ((muellerOfJones J i j : ℝ) : ℂ) =
        (1 / 2 : ℂ) * (pauliBasis i * J * pauliBasis j * Jᴴ).trace := fun j ↦ by
      rw [muellerOfJones_apply]
      refine Complex.ext rfl ?_
      simp [im_trace_pauliBasis_mul_jones_mul]
    simp_rw [hj]
    calc ∑ j : Fin 4, (1 / 2 : ℂ) * (pauliBasis i * J * pauliBasis j * Jᴴ).trace * (s j : ℂ)
        = (1 / 2 : ℂ) * ∑ j : Fin 4,
            (s j : ℂ) * (pauliBasis i * J * pauliBasis j * Jᴴ).trace := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (1 / 2 : ℂ) *
            (pauliBasis i * J * (∑ j : Fin 4, (s j : ℂ) • pauliBasis j) * Jᴴ).trace := by
            congr 1
            rw [Matrix.mul_sum, Finset.sum_mul, Matrix.trace_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      _ = (1 / 2 : ℂ) * (pauliBasis i * (J * stokesHerm s * Jᴴ)).trace := by
            simp only [stokesHerm, mul_assoc]
  rw [stokesHerm]
  simp_rw [hreal]
  have hrw : ∑ i : Fin 4, ((1 / 2 : ℂ) * (pauliBasis i * (J * stokesHerm s * Jᴴ)).trace) •
        pauliBasis i =
      (1 / 2 : ℂ) • ∑ i : Fin 4, (pauliBasis i * (J * stokesHerm s * Jᴴ)).trace • pauliBasis i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
  rw [hrw, sum_trace_pauliBasis_mul_smul_pauliBasis, smul_smul]
  norm_num

/-- Every physical Mueller matrix satisfies the Stokes criterion (`M` maps `stokesCone` into
`stokesCone`). -/
theorem satisfiesStokesCriterion_of_isMuellerMatrix {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : IsMuellerMatrix M) : SatisfiesStokesCriterion M := by
  rcases (isMuellerMatrix_iff).mp hM with ⟨k, J, rfl⟩
  rw [satisfiesStokesCriterion_iff]
  intro s hs
  rw [mem_stokesCone_iff_posSemidef] at hs ⊢
  have hsum : stokesHerm ((∑ r : Fin k, muellerOfJones (J r)) *ᵥ s) =
      ∑ r : Fin k, stokesHerm (muellerOfJones (J r) *ᵥ s) := by
    simp only [stokesHerm, Matrix.sum_mulVec, Finset.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Finset.sum_smul]
  rw [hsum]
  exact Matrix.posSemidef_sum Finset.univ fun r _ ↦ by
    rw [stokesHerm_muellerOfJones_mulVec]
    exact hs.mul_mul_conjTranspose_same (J r)

private lemma stokesHerm_stokesOfJones (e : Fin 2 → ℂ) :
    stokesHerm (stokesOfJones e) = (2 : ℂ) • Matrix.vecMulVec e (star e) := by
  have htr : ∀ i : Fin 4, ((stokesOfJones e i : ℝ) : ℂ) =
      (pauliBasis i * Matrix.vecMulVec e (star e)).trace := fun i ↦ by
    rw [stokesOfJones_apply]
    have hreal : (star e ⬝ᵥ pauliBasis i *ᵥ e).im = 0 :=
      Complex.conj_eq_iff_im.mp (by
        simpa [RCLike.star_def] using (isHermitian_pauliBasis i).star_dotProduct_mulVec_comm e e)
    have heq : ((star e ⬝ᵥ pauliBasis i *ᵥ e).re : ℂ) = star e ⬝ᵥ pauliBasis i *ᵥ e :=
      Complex.ext rfl (by simpa using hreal.symm)
    rw [heq, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      dotProduct, Matrix.mulVec]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [stokesHerm]
  simp_rw [htr]
  exact sum_trace_pauliBasis_mul_smul_pauliBasis (Matrix.vecMulVec e (star e))

/-- Every pure Jones vector `e : Fin 2 → ℂ` maps into the physical Stokes cone `stokesCone`. -/
theorem stokesOfJones_mem_stokesCone (e : Fin 2 → ℂ) : stokesOfJones e ∈ stokesCone := by
  rw [mem_stokesCone_iff_posSemidef, stokesHerm_stokesOfJones]
  exact (Matrix.posSemidef_vecMulVec_self_star e).smul
    (RCLike.ofReal_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2))

private lemma stokesHerm_injective : Function.Injective stokesHerm := by
  intro s t hst
  ext i
  have h1 : (1 / 2 : ℂ) * (pauliBasis i * stokesHerm s).trace = (s i : ℂ) := by
    rw [stokesHerm, Matrix.mul_sum, Matrix.trace_sum]
    have hs : ∀ j : Fin 4, (pauliBasis i * ((s j : ℂ) • pauliBasis j)).trace =
        if i = j then (2 : ℂ) * s i else 0 := fun j ↦ by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliBasis_mul_pauliBasis]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]
    simp only [hs, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have h2 : (1 / 2 : ℂ) * (pauliBasis i * stokesHerm t).trace = (t i : ℂ) := by
    rw [stokesHerm, Matrix.mul_sum, Matrix.trace_sum]
    have ht : ∀ j : Fin 4, (pauliBasis i * ((t j : ℂ) • pauliBasis j)).trace =
        if i = j then (2 : ℂ) * t i else 0 := fun j ↦ by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliBasis_mul_pauliBasis]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]
    simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  exact Complex.ofReal_injective (h1.symm.trans ((congrArg (fun M ↦ (1 / 2 : ℂ) *
    (pauliBasis i * M).trace) hst).trans h2))

/-- A non-depolarising Mueller–Jones matrix `muellerOfJones J` transforms `stokesOfJones e` into
`stokesOfJones (J *ᵥ e)`. -/
theorem muellerOfJones_mulVec_stokesOfJones (J : Matrix (Fin 2) (Fin 2) ℂ) (e : Fin 2 → ℂ) :
    muellerOfJones J *ᵥ stokesOfJones e = stokesOfJones (J *ᵥ e) := by
  apply stokesHerm_injective
  rw [stokesHerm_muellerOfJones_mulVec, stokesHerm_stokesOfJones, stokesHerm_stokesOfJones,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  ext a b
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul']
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- **Corollary  (ambient isometries & cone bijection)**:
`cloudeTransformHermEquiv` is an isometry `M₄(ℝ) ≃ₗᵢ[ℝ] Matrix.HermFrobenius (Fin 4)` mapping
`muellerCone` bijectively onto `ProperCone.hermPsdCone (Fin 4)` (and `cloudeTransformCLIE` is a
unitary isometry on `M₄(ℂ)`). -/
theorem cloudeTransform_image_muellerCone :
    cloudeTransformHerm '' muellerCone =
      (ProperCone.hermPsdCone (Fin 4) : Set (Matrix.HermFrobenius (Fin 4))) := by
  ext H
  simp only [Set.mem_image, mem_muellerCone_iff, SetLike.mem_coe,
    ProperCone.mem_hermPsdCone_iff]
  refine ⟨?_, fun hPSD ↦ ?_⟩
  · rintro ⟨M, hM, rfl⟩
    rw [toMatrix_cloudeTransformHerm]
    exact (isMuellerMatrix_iff_posSemidef M).mp hM
  · refine ⟨invCloudeTransformHerm H, ?_, cloudeTransformHerm_invCloudeTransformHerm H⟩
    rw [isMuellerMatrix_iff_posSemidef]
    have heq : cloudeTransform (invCloudeTransformHerm H) = H.toMatrix := by
      rw [← toMatrix_cloudeTransformHerm, cloudeTransformHerm_invCloudeTransformHerm]
    rwa [heq]

theorem cloudeTransform_symmImage_hermPsdCone :
    cloudeTransformHermEquiv.symm ''
        (ProperCone.hermPsdCone (Fin 4) : Set (Matrix.HermFrobenius (Fin 4))) =
      muellerCone := by
  ext M
  simp only [Set.mem_image, SetLike.mem_coe, ProperCone.mem_hermPsdCone_iff, mem_muellerCone_iff,
    cloudeTransformHermEquiv_symm_apply]
  refine ⟨?_, fun hM ↦ ?_⟩
  · rintro ⟨H, hPSD, rfl⟩
    rw [isMuellerMatrix_iff_posSemidef]
    have heq : cloudeTransform (invCloudeTransformHerm H) = H.toMatrix := by
      rw [← toMatrix_cloudeTransformHerm, cloudeTransformHerm_invCloudeTransformHerm]
    rwa [heq]
  · refine ⟨cloudeTransformHerm M, ?_, invCloudeTransformHerm_cloudeTransformHerm M⟩
    rw [toMatrix_cloudeTransformHerm]
    exact (isMuellerMatrix_iff_posSemidef M).mp hM

end

end Papers.arxiv_1910_12653

end
