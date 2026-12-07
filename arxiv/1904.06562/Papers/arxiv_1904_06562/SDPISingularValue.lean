module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Cao, Jianfeng Lu, "Tensorization of the
   strong data processing inequality for quantum chi-square divergences", arXiv:1904.06562 (v2),
   https://arxiv.org/abs/1904.06562v2, DOI: https://doi.org/10.22331/q-2019-10-28-199. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_06562.SDPIVariational

import Papers.arxiv_1904_06562.KappaBounds
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Singular-Value Formalism of SDPI Constants (`arXiv:1904.06562`)

Relative-density operator $\mathscr{K} = \Gamma_{\mathcal{E}(\sigma)}^{-1} \circ \mathcal{E}
\circ \Gamma_{\sigma}$ and the singular-value / maximal-correlation variational formula for the
quantum $\chi^2_{\kappa}$ SDPI constant $\eta_{\chi^2_{\kappa}}(\mathcal{E}, \sigma)$ from Yu
Cao and Jianfeng Lu, *Tensorization of the strong data processing inequality for quantum chi-square
divergences* (`arXiv:1904.06562v2`, §2.3 lines 776–843):

## Main declarations

- `kopOp`, `kopOp_def`, `kopOp_apply`, `kopOp_eq_lrMul_inv_sqrt`, `gammaOp_kopOp`: the operator
  $\mathscr{K} = \Gamma_{\mathcal{E}(\sigma)}^{-1} \circ \mathcal{E} \circ \Gamma_{\sigma}$ and
  its $\Gamma$-intertwining relation.
- `kopOp_one`, `kopOp_isCompletelyPositiveMap`, `kopOp_isStarPreservingMap`: unitality, complete
  positivity, and star-preservation of `kopOp E σ`.
- `kopOp_adjoint_eq_petzRecovery`, `hsInner_kopOp_left`,
  `petzRecovery_isCompletelyPositiveMap`, `petzRecovery_isTracePreservingMap`,
  `petzRecovery_isQuantumChannel`, `petzRecovery_self`: identification of the Hilbert–Schmidt
  adjoint $\mathscr{K}^{\dagger}$ with `petzRecovery E σ`, its quantum-channel properties, and
  recovery $\mathcal{R}_{\mathcal{E}, \sigma}(\mathcal{E}(\sigma)) = \sigma$.
- `opInner_mhoOp_one_kopOp`, `opInner_mhoOp_kopOp_one`, `opInner_mhoOp_eq_omegaOp_gammaOp`,
  `opInner_mhoOp_kopOp`, `opInner_mhoOp_kopOp_norm_sq`: $\mho$-orthogonality preservation and
  quadratic-form transfer between $\mho_{\sigma}^{\kappa}$, $\mho_{\mathcal{E}(\sigma)}^{\kappa}$,
  and $\Omega^{\kappa}$.
- `opInner_mhoOp_im_eq_zero`, `norm_opInner_mhoOp_sq_le`: Cauchy–Schwarz inequality for
  `opInner (mhoOp κ τ)`.
- `svdCorrSet`, `svdCorrSet_def`, `mem_svdCorrSet`, `svdCorrSet_le_sqrt_sdpiConst`,
  `bddAbove_svdCorrSet`, `sSup_svdCorrSet_nonneg`, `svdCorrSet_mem_attained`, `sdpi_svd`:
  singular-value / maximal-correlation characterization
  $\sqrt{\eta_{\chi^2_{\kappa}}(\mathcal{E}, \sigma)} = \sup_{F, G}
  \lvert \langle \mathscr{K}(F), G \rangle_{\mho_{\mathcal{E}(\sigma)}^{\kappa}} \rvert$.

## Source correspondence

Cites `main.tex` (`arXiv:1904.06562v2`, lines 791–843):
- : `kopOp`, `kopOp_one`, `kopOp_isCompletelyPositiveMap`,
  `kopOp_isStarPreservingMap`, `kopOp_adjoint_eq_petzRecovery`, `petzRecovery_isQuantumChannel`,
  `petzRecovery_self`, `opInner_mhoOp_kopOp_one`, `opInner_mhoOp_kopOp_norm_sq`.
- , : `svdCorrSet`.
- : `svdCorrSet_mem_attained`, `sdpi_svd`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_1904_06562

/-! ### 1. The Operator $\mathscr{K}$ (`eqn::op_K`) and Petz Recovery Duality -/

section KopOperator

private lemma isCompletelyPositiveMap_comp {p q r : Type*}
    {Ψ : Matrix q q ℂ →ₗ[ℂ] Matrix r r ℂ} {Φ : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ}
    (hΨ : Matrix.IsCompletelyPositiveMap Ψ) (hΦ : Matrix.IsCompletelyPositiveMap Φ) :
    Matrix.IsCompletelyPositiveMap (Ψ ∘ₗ Φ) := by
  intro k X hX
  rw [Matrix.idTensorMap_comp, LinearMap.comp_apply]
  exact hΨ k (hΦ k hX)

private lemma idTensorMap_lrMul_conjTranspose' {k p q : Type*} [Fintype k] [DecidableEq k]
    [Fintype q] (K : Matrix p q ℂ) (X : Matrix (k × q) (k × q) ℂ) :
    Matrix.idTensorMap k (lrMul K Kᴴ) X =
      ((1 : Matrix k k ℂ) ⊗ₖ K) * X * ((1 : Matrix k k ℂ) ⊗ₖ K)ᴴ := by
  have hleft (a : k) (i : p) (d : k) (r : q) :
      (((1 : Matrix k k ℂ) ⊗ₖ K) * X) (a, i) (d, r) = ∑ s : q, K i s * X (a, s) (d, r) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca; simp [hca.symm]
    · simp
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.idTensorMap_apply, lrMul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    hleft, conjTranspose_apply, kronecker_apply, Matrix.one_apply, submatrix_apply]
  rw [Finset.sum_eq_single b]
  · simp [Finset.sum_mul, mul_assoc]
  · intro d _ hdb; simp [hdb.symm]
  · simp

private lemma lrMul_conjTranspose_cp {p q : Type*} [Finite p] [Fintype q]
    (K : Matrix p q ℂ) : Matrix.IsCompletelyPositiveMap (lrMul K Kᴴ) := by
  intro k X hX
  rw [idTensorMap_lrMul_conjTranspose']
  exact hX.mul_mul_conjTranspose_same ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K)

private lemma sqrt_inv_mul_mul_sqrt_inv {p : Type*} [Fintype p] [DecidableEq p]
    {τ : Matrix p p ℂ} (hτ : τ.PosDef) :
    (CFC.sqrt τ)⁻¹ * τ * (CFC.sqrt τ)⁻¹ = 1 := by
  have hsq : CFC.sqrt τ * CFC.sqrt τ = τ := CFC.sqrt_mul_sqrt_self τ hτ.posSemidef.nonneg
  have hdet : IsUnit (CFC.sqrt τ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_mul_isUnit_left (by rw [hsq]; exact hτ.isUnit))
  calc
    (CFC.sqrt τ)⁻¹ * τ * (CFC.sqrt τ)⁻¹
        = (CFC.sqrt τ)⁻¹ * (CFC.sqrt τ * CFC.sqrt τ) * (CFC.sqrt τ)⁻¹ := by rw [hsq]
    _ = ((CFC.sqrt τ)⁻¹ * CFC.sqrt τ) * (CFC.sqrt τ * (CFC.sqrt τ)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

private lemma trace_mul_single {p : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix p p ℂ) (j i : p) :
    (M * Matrix.single j i (1 : ℂ)).trace = M i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [hai.symm]
  · simp

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The relative-density operator $\mathscr{K} = \Gamma_{\mathcal{E}(\sigma)}^{-1} \circ
\mathcal{E} \circ \Gamma_{\sigma}$ (`arXiv:1904.06562`, Eq. `eqn::op_K`), expressed using
`omegaOp kappaHalf (E σ)` for $\Gamma_{\mathcal{E}(\sigma)}^{-1}$. -/
def kopOp (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (σ : Matrix m m ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ :=
  omegaOp kappaHalf (E σ) ∘ₗ E ∘ₗ gammaOp σ

/-- Definitional expansion of `kopOp`. -/
theorem kopOp_def (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (σ : Matrix m m ℂ) :
    kopOp E σ = omegaOp kappaHalf (E σ) ∘ₗ E ∘ₗ gammaOp σ := by
  rfl

/-- Evaluation of `kopOp`. -/
@[simp, grind =]
theorem kopOp_apply (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (σ X : Matrix m m ℂ) :
    kopOp E σ X = omegaOp kappaHalf (E σ) (E (gammaOp σ X)) := by
  rfl

/-- For positive definite `E σ`, `kopOp E σ` expands via left-right multiplication by
`(CFC.sqrt (E σ))⁻¹`. -/
theorem kopOp_eq_lrMul_inv_sqrt (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) {σ : Matrix m m ℂ}
    (hEσ : (E σ).PosDef) :
    kopOp E σ = lrMul (CFC.sqrt (E σ))⁻¹ (CFC.sqrt (E σ))⁻¹ ∘ₗ E ∘ₗ gammaOp σ := by
  rw [kopOp_def, omegaOp_half_eq_lrMul_inv_sqrt hEσ]

/-- Intertwining identity `gammaOp (E σ) (kopOp E σ X) = E (gammaOp σ X)` for positive definite
`E σ`. -/
theorem gammaOp_kopOp (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) {σ : Matrix m m ℂ}
    (hEσ : (E σ).PosDef) (X : Matrix m m ℂ) :
    gammaOp (E σ) (kopOp E σ X) = E (gammaOp σ X) := by
  rw [kopOp_apply]
  exact LinearMap.congr_fun (gammaOp_comp_omegaOp_half hEσ) (E (gammaOp σ X))

/-- Unitality of `kopOp E σ`: `kopOp E σ 1 = 1` when `σ` is positive semidefinite and `E σ` is
positive definite. -/
theorem kopOp_one (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) {σ : Matrix m m ℂ} (hσ : σ.PosSemidef)
    (hEσ : (E σ).PosDef) :
    kopOp E σ 1 = 1 := by
  have hγ : gammaOp σ 1 = σ := by
    rw [gammaOp_apply, Matrix.mul_one, CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
  have hγE : gammaOp (E σ) 1 = E σ := by
    rw [gammaOp_apply, Matrix.mul_one, CFC.sqrt_mul_sqrt_self (E σ) hEσ.posSemidef.nonneg]
  have hcomp := LinearMap.congr_fun (omegaOp_half_comp_gammaOp hEσ) 1
  simp only [LinearMap.comp_apply, LinearMap.id_apply, hγE] at hcomp
  rw [kopOp_apply, hγ, hcomp]

/-- Complete positivity of `kopOp E σ` for any completely positive map `E` and positive definite
`E σ`. -/
theorem kopOp_isCompletelyPositiveMap {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hE : Matrix.IsCompletelyPositiveMap E) {σ : Matrix m m ℂ} (hEσ : (E σ).PosDef) :
    Matrix.IsCompletelyPositiveMap (kopOp E σ) :=
  isCompletelyPositiveMap_comp (omegaOp_half_isCompletelyPositiveMap hEσ)
    (isCompletelyPositiveMap_comp hE (gammaOp_isCompletelyPositiveMap σ))

/-- Star-preservation of `kopOp E σ` for any star-preserving linear map `E`. -/
theorem kopOp_isStarPreservingMap {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hE : Matrix.IsStarPreservingMap E) (σ : Matrix m m ℂ) :
    Matrix.IsStarPreservingMap (kopOp E σ) := by
  intro A
  have hS : (CFC.sqrt σ).IsHermitian := (CFC.sqrt_nonneg σ).posSemidef.isHermitian
  have hγ : gammaOp σ Aᴴ = (gammaOp σ A)ᴴ := by
    simp only [gammaOp_apply, Matrix.conjTranspose_mul, hS.eq, Matrix.mul_assoc]
  rw [kopOp_apply, kopOp_apply, hγ, hE (gammaOp σ A),
    omegaOp_isStarPreservingMap isOperatorKappa_kappaHalf (E σ) (E (gammaOp σ A))]

/-- Identification of the Hilbert–Schmidt adjoint of `kopOp E σ` with the Petz recovery map
`petzRecovery E σ` (`eqn::op_K`). -/
theorem kopOp_adjoint_eq_petzRecovery (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) {σ : Matrix m m ℂ}
    (hEσ : (E σ).PosDef) :
    Matrix.adjointMap (kopOp E σ) = petzRecovery E σ := by
  ext P i j
  rw [Matrix.adjointMap_apply, kopOp_eq_lrMul_inv_sqrt E hEσ, LinearMap.comp_apply,
    LinearMap.comp_apply, lrMul_apply, gammaOp_apply]
  have h1 :
      (P * ((CFC.sqrt (E σ))⁻¹ * E (CFC.sqrt σ * Matrix.single j i (1 : ℂ) * CFC.sqrt σ) *
          (CFC.sqrt (E σ))⁻¹)).trace =
        ((CFC.sqrt (E σ))⁻¹ * P * (CFC.sqrt (E σ))⁻¹ *
          E (CFC.sqrt σ * Matrix.single j i (1 : ℂ) * CFC.sqrt σ)).trace := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm _ (CFC.sqrt (E σ))⁻¹]
    simp only [Matrix.mul_assoc]
  rw [h1, ← Matrix.trace_mul_adjointMap_eq, petzRecovery_apply]
  calc
    (Matrix.adjointMap E ((CFC.sqrt (E σ))⁻¹ * P * (CFC.sqrt (E σ))⁻¹) *
        (CFC.sqrt σ * Matrix.single j i (1 : ℂ) * CFC.sqrt σ)).trace
        = (CFC.sqrt σ * Matrix.adjointMap E ((CFC.sqrt (E σ))⁻¹ * P * (CFC.sqrt (E σ))⁻¹) *
            CFC.sqrt σ * Matrix.single j i (1 : ℂ)).trace := by
          simp only [← Matrix.mul_assoc]
          rw [Matrix.trace_mul_comm _ (CFC.sqrt σ)]
          simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt σ * Matrix.adjointMap E ((CFC.sqrt (E σ))⁻¹ * P * (CFC.sqrt (E σ))⁻¹) *
          CFC.sqrt σ) i j := trace_mul_single _ j i

/-- Hilbert–Schmidt duality `hsInner (kopOp E σ X) Y = hsInner X (petzRecovery E σ Y)` for
star-preserving `E` and positive definite `E σ`. -/
theorem hsInner_kopOp_left {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hE : Matrix.IsStarPreservingMap E) {σ : Matrix m m ℂ} (hEσ : (E σ).PosDef)
    (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    hsInner (kopOp E σ X) Y = hsInner X (petzRecovery E σ Y) := by
  rw [hsInner_apply, ← kopOp_isStarPreservingMap hE σ X, Matrix.trace_mul_comm,
    ← Matrix.trace_mul_adjointMap_eq, kopOp_adjoint_eq_petzRecovery E hEσ, Matrix.trace_mul_comm,
    hsInner_apply]

/-- Complete positivity of the Petz recovery map `petzRecovery E σ` when `E` is completely
positive. -/
theorem petzRecovery_isCompletelyPositiveMap {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hE : Matrix.IsCompletelyPositiveMap E) (σ : Matrix m m ℂ) :
    Matrix.IsCompletelyPositiveMap (petzRecovery E σ) := by
  have hS : (CFC.sqrt (E σ))⁻¹.IsHermitian :=
    (CFC.sqrt_nonneg (E σ)).posSemidef.isHermitian.inv
  have hlr : Matrix.IsCompletelyPositiveMap
      (lrMul (CFC.sqrt (E σ))⁻¹ (CFC.sqrt (E σ))⁻¹) := by
    have heq : lrMul (CFC.sqrt (E σ))⁻¹ (CFC.sqrt (E σ))⁻¹ =
        lrMul (CFC.sqrt (E σ))⁻¹ ((CFC.sqrt (E σ))⁻¹)ᴴ := by rw [hS.eq]
    rw [heq]
    exact lrMul_conjTranspose_cp _
  rw [petzRecovery_def]
  exact isCompletelyPositiveMap_comp (gammaOp_isCompletelyPositiveMap σ)
    (isCompletelyPositiveMap_comp (isCompletelyPositiveMap_adjointMap hE) hlr)

/-- Trace preservation of the Petz recovery map `petzRecovery E σ` when `σ` is positive
semidefinite and `E σ` is positive definite. -/
theorem petzRecovery_isTracePreservingMap (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    {σ : Matrix m m ℂ} (hσ : σ.PosSemidef) (hEσ : (E σ).PosDef) :
    Matrix.IsTracePreservingMap (petzRecovery E σ) := by
  intro X
  rw [petzRecovery_apply, Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self σ hσ.nonneg,
    Matrix.trace_mul_comm, Matrix.trace_mul_adjointMap_eq]
  calc
    ((CFC.sqrt (E σ))⁻¹ * X * (CFC.sqrt (E σ))⁻¹ * E σ).trace
        = (E σ * ((CFC.sqrt (E σ))⁻¹ * X * (CFC.sqrt (E σ))⁻¹)).trace :=
          Matrix.trace_mul_comm _ (E σ)
    _ = ((E σ * (CFC.sqrt (E σ))⁻¹ * X) * (CFC.sqrt (E σ))⁻¹).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((CFC.sqrt (E σ))⁻¹ * (E σ * (CFC.sqrt (E σ))⁻¹ * X)).trace :=
          Matrix.trace_mul_comm _ (CFC.sqrt (E σ))⁻¹
    _ = (((CFC.sqrt (E σ))⁻¹ * E σ * (CFC.sqrt (E σ))⁻¹) * X).trace := by
          simp only [Matrix.mul_assoc]
    _ = X.trace := by rw [sqrt_inv_mul_mul_sqrt_inv hEσ, Matrix.one_mul]

/-- The Petz recovery map `petzRecovery E σ` is a quantum channel when `E` is completely positive,
`σ` is positive semidefinite, and `E σ` is positive definite. -/
theorem petzRecovery_isQuantumChannel {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hE : Matrix.IsCompletelyPositiveMap E) {σ : Matrix m m ℂ} (hσ : σ.PosSemidef)
    (hEσ : (E σ).PosDef) :
    Matrix.IsQuantumChannel (petzRecovery E σ) :=
  ⟨petzRecovery_isCompletelyPositiveMap hE σ, petzRecovery_isTracePreservingMap E hσ hEσ⟩

/-- Fixed-point property `petzRecovery E σ (E σ) = σ` for trace-preserving `E`, positive
semidefinite `σ`, and positive definite `E σ`. -/
theorem petzRecovery_self {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hE : Matrix.IsTracePreservingMap E) {σ : Matrix m m ℂ} (hσ : σ.PosSemidef)
    (hEσ : (E σ).PosDef) :
    petzRecovery E σ (E σ) = σ := by
  rw [petzRecovery_apply, sqrt_inv_mul_mul_sqrt_inv hEσ, hE.adjointMap_one, Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self σ hσ.nonneg]

/-- Preservation of the $\mho$-pairing with the identity under `kopOp`:
`opInner (mhoOp κ (E σ)) 1 (kopOp E σ F) = opInner (mhoOp κ σ) 1 F`. -/
theorem opInner_mhoOp_one_kopOp {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsTracePreservingMap E)
    {σ : Matrix m m ℂ} (hσ : σ.PosSemidef) (hEσ : (E σ).PosDef) (F : Matrix m m ℂ) :
    opInner (mhoOp κ (E σ)) 1 (kopOp E σ F) = opInner (mhoOp κ σ) 1 F := by
  rw [hsInner_one_mhoOp_eq_trace hκ hEσ.posSemidef, hsInner_one_mhoOp_eq_trace hκ hσ,
    kopOp_eq_lrMul_inv_sqrt E hEσ, LinearMap.comp_apply, LinearMap.comp_apply, lrMul_apply]
  have hleft :
      (E σ * ((CFC.sqrt (E σ))⁻¹ * E (gammaOp σ F) * (CFC.sqrt (E σ))⁻¹)).trace =
        (E (gammaOp σ F)).trace := by
    calc
      (E σ * ((CFC.sqrt (E σ))⁻¹ * E (gammaOp σ F) * (CFC.sqrt (E σ))⁻¹)).trace
          = ((E σ * (CFC.sqrt (E σ))⁻¹ * E (gammaOp σ F)) * (CFC.sqrt (E σ))⁻¹).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((CFC.sqrt (E σ))⁻¹ * (E σ * (CFC.sqrt (E σ))⁻¹ * E (gammaOp σ F))).trace :=
            Matrix.trace_mul_comm _ (CFC.sqrt (E σ))⁻¹
      _ = (((CFC.sqrt (E σ))⁻¹ * E σ * (CFC.sqrt (E σ))⁻¹) * E (gammaOp σ F)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (E (gammaOp σ F)).trace := by rw [sqrt_inv_mul_mul_sqrt_inv hEσ, Matrix.one_mul]
  rw [hleft, hE (gammaOp σ F), gammaOp_apply, Matrix.trace_mul_cycle,
    CFC.sqrt_mul_sqrt_self σ hσ.nonneg]

/-- `kopOp E σ` preserves the $\mho$-orthogonal subspace to the identity (`main.tex:834`):
if `opInner (mhoOp κ σ) 1 F = 0`, then `opInner (mhoOp κ (E σ)) 1 (kopOp E σ F) = 0`. -/
theorem opInner_mhoOp_kopOp_one {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsTracePreservingMap E)
    {σ : Matrix m m ℂ} (hσ : σ.PosSemidef) (hEσ : (E σ).PosDef) {F : Matrix m m ℂ}
    (hF : opInner (mhoOp κ σ) 1 F = 0) :
    opInner (mhoOp κ (E σ)) 1 (kopOp E σ F) = 0 :=
  (opInner_mhoOp_one_kopOp hκ hE hσ hEσ F).trans hF

/-- Transfer between `opInner (mhoOp κ σ)` and `opInner (omegaOp κ σ)` via `gammaOp σ`. -/
theorem opInner_mhoOp_eq_omegaOp_gammaOp (κ : ℝ → ℝ) {σ : Matrix m m ℂ} (hσ : σ.PosSemidef)
    (X Y : Matrix m m ℂ) :
    opInner (mhoOp κ σ) X Y = opInner (omegaOp κ σ) (gammaOp σ X) (gammaOp σ Y) := by
  have hS : (CFC.sqrt σ).IsHermitian := (CFC.sqrt_nonneg σ).posSemidef.isHermitian
  rw [opInner_apply, mhoOp_eq_gammaOp_comp_omegaOp_comp_gammaOp κ hσ, LinearMap.comp_apply,
    LinearMap.comp_apply, hsInner_apply, opInner_apply, hsInner_apply]
  simp only [gammaOp_apply, Matrix.conjTranspose_mul, hS.eq]
  calc
    (Xᴴ * (CFC.sqrt σ * (omegaOp κ σ (CFC.sqrt σ * Y * CFC.sqrt σ)) * CFC.sqrt σ)).trace
        = ((Xᴴ * CFC.sqrt σ * omegaOp κ σ (CFC.sqrt σ * Y * CFC.sqrt σ)) * CFC.sqrt σ).trace := by
          simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt σ * (Xᴴ * CFC.sqrt σ * omegaOp κ σ (CFC.sqrt σ * Y * CFC.sqrt σ))).trace :=
          Matrix.trace_mul_comm _ (CFC.sqrt σ)
    _ = (CFC.sqrt σ * (Xᴴ * CFC.sqrt σ) * omegaOp κ σ (CFC.sqrt σ * Y * CFC.sqrt σ)).trace := by
          simp only [Matrix.mul_assoc]

/-- Sesquilinear pairing transfer under `kopOp`: for positive definite `E σ`,
`opInner (mhoOp κ (E σ)) (kopOp E σ F₁) (kopOp E σ F₂) =
opInner (omegaOp κ (E σ)) (E (gammaOp σ F₁)) (E (gammaOp σ F₂))`. -/
theorem opInner_mhoOp_kopOp (κ : ℝ → ℝ) (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    {σ : Matrix m m ℂ} (hEσ : (E σ).PosDef) (F₁ F₂ : Matrix m m ℂ) :
    opInner (mhoOp κ (E σ)) (kopOp E σ F₁) (kopOp E σ F₂) =
      opInner (omegaOp κ (E σ)) (E (gammaOp σ F₁)) (E (gammaOp σ F₂)) := by
  rw [opInner_mhoOp_eq_omegaOp_gammaOp κ hEσ.posSemidef, gammaOp_kopOp E hEσ F₁,
    gammaOp_kopOp E hEσ F₂]

/-- Quadratic-form identities (`main.tex:818-819`) connecting `opInner (mhoOp κ _)` and
`opInner (omegaOp κ _)` at `A = gammaOp σ F`. -/
theorem opInner_mhoOp_kopOp_norm_sq (κ : ℝ → ℝ) (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    {σ : Matrix m m ℂ} (hσ : σ.PosSemidef) (hEσ : (E σ).PosDef) (F : Matrix m m ℂ) :
    opInner (mhoOp κ σ) F F = opInner (omegaOp κ σ) (gammaOp σ F) (gammaOp σ F) ∧
      opInner (mhoOp κ (E σ)) (kopOp E σ F) (kopOp E σ F) =
        opInner (omegaOp κ (E σ)) (E (gammaOp σ F)) (E (gammaOp σ F)) :=
  ⟨opInner_mhoOp_eq_omegaOp_gammaOp κ hσ F F, opInner_mhoOp_kopOp κ E hEσ F F⟩

end KopOperator

/-! ### 2. `mhoOp` Cauchy–Schwarz and Singular-Value Variational Formula (`lem::sdpi_svd`) -/

section SingularValueFormula

private lemma star_opInner_mhoOp {p : Type*} [Fintype p] [DecidableEq p]
    (κ : ℝ → ℝ) (τ A B : Matrix p p ℂ) :
    star (opInner (mhoOp κ τ) A B) = opInner (mhoOp κ τ) B A := by
  rw [opInner_apply, opInner_apply, hsInner_apply, hsInner_apply, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← hsInner_apply,
    ← hsInner_mhoOp_self_symm, hsInner_apply, Matrix.trace_mul_comm]

/-- For every `κ`, `τ`, and `X`, `opInner (mhoOp κ τ) X X` has imaginary part `0`. -/
theorem opInner_mhoOp_im_eq_zero {p : Type*} [Fintype p] [DecidableEq p]
    (κ : ℝ → ℝ) (τ X : Matrix p p ℂ) :
    (opInner (mhoOp κ τ) X X).im = 0 :=
  Complex.conj_eq_iff_im.mp (star_opInner_mhoOp κ τ X X)

private lemma opInner_mhoOp_self_eq_coe_re {p : Type*} [Fintype p] [DecidableEq p]
    (κ : ℝ → ℝ) (τ X : Matrix p p ℂ) :
    opInner (mhoOp κ τ) X X = ((RCLike.re (opInner (mhoOp κ τ) X X) : ℝ) : ℂ) :=
  (Complex.conj_eq_iff_re.mp (star_opInner_mhoOp κ τ X X)).symm

private lemma opInner_mhoOp_smul_right {p : Type*} [Fintype p] [DecidableEq p]
    (κ : ℝ → ℝ) (τ X Y : Matrix p p ℂ) (c : ℂ) :
    opInner (mhoOp κ τ) X (c • Y) = c * opInner (mhoOp κ τ) X Y := by
  simp only [opInner_apply, map_smul, hsInner_apply, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]

private lemma opInner_mhoOp_smul_left {p : Type*} [Fintype p] [DecidableEq p]
    (κ : ℝ → ℝ) (τ X Y : Matrix p p ℂ) (c : ℂ) :
    opInner (mhoOp κ τ) (c • X) Y = star c * opInner (mhoOp κ τ) X Y := by
  simp only [opInner_apply, hsInner_apply, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]

/-- Cauchy–Schwarz inequality for the positive semidefinite sesquilinear form
`opInner (mhoOp κ τ)`. -/
theorem norm_opInner_mhoOp_sq_le {p : Type*} [Fintype p] [DecidableEq p]
    {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {τ : Matrix p p ℂ} (hτ : τ.PosSemidef)
    (X Y : Matrix p p ℂ) :
    ‖opInner (mhoOp κ τ) X Y‖ ^ 2 ≤
      RCLike.re (opInner (mhoOp κ τ) X X) * RCLike.re (opInner (mhoOp κ τ) Y Y) := by
  let a : ℝ := RCLike.re (opInner (mhoOp κ τ) X X)
  let b : ℝ := RCLike.re (opInner (mhoOp κ τ) Y Y)
  let z : ℂ := opInner (mhoOp κ τ) X Y
  have ha : opInner (mhoOp κ τ) X X = (a : ℂ) := opInner_mhoOp_self_eq_coe_re κ τ X
  have hb : opInner (mhoOp κ τ) Y Y = (b : ℂ) := opInner_mhoOp_self_eq_coe_re κ τ Y
  have hquad (c : ℂ) : 0 ≤ a + 2 * RCLike.re (c * z) + ‖c‖ ^ 2 * b := by
    have hnonneg : 0 ≤ RCLike.re (opInner (mhoOp κ τ) (X + c • Y) (X + c • Y)) := by
      rw [opInner_apply]
      exact hsInner_mhoOp_nonneg hκ hτ (X + c • Y)
    have hexp :
        opInner (mhoOp κ τ) (X + c • Y) (X + c • Y) =
          opInner (mhoOp κ τ) X X + c * opInner (mhoOp κ τ) X Y +
            star c * opInner (mhoOp κ τ) Y X + (star c * c) * opInner (mhoOp κ τ) Y Y := by
      simp only [opInner_apply, map_add, map_smul, hsInner_apply, Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      ring
    have hre :
        RCLike.re (opInner (mhoOp κ τ) (X + c • Y) (X + c • Y)) =
          a + 2 * RCLike.re (c * z) + ‖c‖ ^ 2 * b := by
      rw [hexp, ha, hb, ← star_opInner_mhoOp κ τ X Y]
      have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hcz : star c * star z = star (c * z) := (star_mul' c z).symm
      rw [hcc, hcz]
      simp only [map_add, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
      change a + (c * z).re + (c * z).re + ‖c‖ ^ 2 * b = a + 2 * (c * z).re + ‖c‖ ^ 2 * b
      ring
    linarith
  have hb0 : 0 ≤ b := by
    change 0 ≤ RCLike.re (opInner (mhoOp κ τ) Y Y)
    rw [opInner_apply]
    exact hsInner_mhoOp_nonneg hκ hτ Y
  rcases hb0.eq_or_lt with hbeq | hb_pos
  · change ‖z‖ ^ 2 ≤ a * b
    by_contra hgt
    have hz_pos : 0 < ‖z‖ ^ 2 := by
      have ha0 : 0 ≤ a := by
        change 0 ≤ RCLike.re (opInner (mhoOp κ τ) X X)
        rw [opInner_apply]
        exact hsInner_mhoOp_nonneg hκ hτ X
      rw [← hbeq, mul_zero] at hgt
      linarith
    let t : ℝ := (a + 1) / (2 * ‖z‖ ^ 2)
    have hq := hquad (-(t : ℂ) * star z)
    have hcz : RCLike.re ((-(t : ℂ) * star z) * z) = -(t * ‖z‖ ^ 2) := by
      rw [mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, neg_mul,
        ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.neg_re, Complex.ofReal_re]
    rw [hcz, ← hbeq, mul_zero, add_zero] at hq
    have hmul : 2 * -(t * ‖z‖ ^ 2) = -(a + 1) := by
      calc
        2 * -(t * ‖z‖ ^ 2) = -(((a + 1) / (2 * ‖z‖ ^ 2)) * (2 * ‖z‖ ^ 2)) := by
          dsimp only [t]; ring
        _ = -(a + 1) := by rw [div_mul_cancel₀ _ (by positivity)]
    linarith
  · have hq := hquad (-((b⁻¹ : ℝ) : ℂ) * star z)
    have hcz : RCLike.re ((-((b⁻¹ : ℝ) : ℂ) * star z) * z) = -(b⁻¹ * ‖z‖ ^ 2) := by
      rw [mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, neg_mul,
        ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.neg_re, Complex.ofReal_re]
    have hnorm : ‖-((b⁻¹ : ℝ) : ℂ) * star z‖ ^ 2 = b⁻¹ ^ 2 * ‖z‖ ^ 2 := by
      rw [norm_mul, norm_neg, Complex.norm_real, norm_star, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hb_pos), mul_pow]
    rw [hcz, hnorm] at hq
    have hsimp : b⁻¹ ^ 2 * ‖z‖ ^ 2 * b = b⁻¹ * ‖z‖ ^ 2 := by
      field_simp [hb_pos.ne']
    rw [hsimp] at hq
    have hle : b⁻¹ * ‖z‖ ^ 2 ≤ a := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle hb_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hb_pos.ne', one_mul, mul_comm b a] at hmul
    exact hmul

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Set of normalized $\mho$-correlations $\lvert \langle \mathscr{K}(F), G
\rangle_{\mho_{\mathcal{E}(\sigma)}^{\kappa}} \rvert$ appearing in `lem::sdpi_svd`
(`eqn::sdpi_max_corr`, `eqn::sdpi_max_corr_cond`). -/
def svdCorrSet (κ : ℝ → ℝ) (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (σ : Matrix m m ℂ) : Set ℝ :=
  {r : ℝ | ∃ (F : Matrix m m ℂ) (G : Matrix n n ℂ),
    opInner (mhoOp κ σ) 1 F = 0 ∧
    opInner (mhoOp κ (E σ)) 1 G = 0 ∧
    RCLike.re (opInner (mhoOp κ σ) F F) = 1 ∧
    RCLike.re (opInner (mhoOp κ (E σ)) G G) = 1 ∧
    r = ‖opInner (mhoOp κ (E σ)) (kopOp E σ F) G‖}

/-- Definitional expansion of `svdCorrSet`. -/
theorem svdCorrSet_def (κ : ℝ → ℝ) (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (σ : Matrix m m ℂ) :
    svdCorrSet κ E σ =
      {r : ℝ | ∃ (F : Matrix m m ℂ) (G : Matrix n n ℂ),
        opInner (mhoOp κ σ) 1 F = 0 ∧
        opInner (mhoOp κ (E σ)) 1 G = 0 ∧
        RCLike.re (opInner (mhoOp κ σ) F F) = 1 ∧
        RCLike.re (opInner (mhoOp κ (E σ)) G G) = 1 ∧
        r = ‖opInner (mhoOp κ (E σ)) (kopOp E σ F) G‖} := by
  rfl

/-- Membership characterization for `svdCorrSet`. -/
@[simp, grind =]
theorem mem_svdCorrSet {κ : ℝ → ℝ} {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} {σ : Matrix m m ℂ}
    {r : ℝ} :
    r ∈ svdCorrSet κ E σ ↔
      ∃ (F : Matrix m m ℂ) (G : Matrix n n ℂ),
        opInner (mhoOp κ σ) 1 F = 0 ∧
        opInner (mhoOp κ (E σ)) 1 G = 0 ∧
        RCLike.re (opInner (mhoOp κ σ) F F) = 1 ∧
        RCLike.re (opInner (mhoOp κ (E σ)) G G) = 1 ∧
        r = ‖opInner (mhoOp κ (E σ)) (kopOp E σ F) G‖ := by
  rfl

/-- Upper bound: every element of `svdCorrSet κ E σ` is at most `Real.sqrt (sdpiConst κ E σ)`. -/
theorem svdCorrSet_le_sqrt_sdpiConst {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ_dm : σ.IsDensityMatrix) (hσ : σ.PosDef) (hEσ : (E σ).PosDef)
    {r : ℝ} (hr : r ∈ svdCorrSet κ E σ) :
    r ≤ Real.sqrt (sdpiConst κ E σ) := by
  rcases mem_svdCorrSet.mp hr with ⟨F, G, hF1, -, hFn, hGn, rfl⟩
  let A : Matrix m m ℂ := gammaOp σ F
  have hAtr : A.trace = 0 := by
    dsimp only [A]
    rw [gammaOp_apply, Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg,
      ← hsInner_one_mhoOp_eq_trace hκ hσ.posSemidef F, hF1]
  have hcs :
      ‖opInner (mhoOp κ (E σ)) (kopOp E σ F) G‖ ^ 2 ≤
        RCLike.re (opInner (mhoOp κ (E σ)) (kopOp E σ F) (kopOp E σ F)) *
          RCLike.re (opInner (mhoOp κ (E σ)) G G) :=
    norm_opInner_mhoOp_sq_le hκ hEσ.posSemidef (kopOp E σ F) G
  have hnorm := opInner_mhoOp_kopOp_norm_sq κ E hσ.posSemidef hEσ F
  have hsdpi := re_hsInner_omegaOp_channel_le_sdpiConst hκ hE hσ_dm hσ hEσ hAtr
  have hsq : ‖opInner (mhoOp κ (E σ)) (kopOp E σ F) G‖ ^ 2 ≤ sdpiConst κ E σ := by
    rw [hGn, mul_one, hnorm.2, show gammaOp σ F = A from rfl] at hcs
    rw [← opInner_apply, ← opInner_apply, show A = gammaOp σ F from rfl, ← hnorm.1, hFn,
      mul_one] at hsdpi
    exact hcs.trans hsdpi
  exact Real.le_sqrt_of_sq_le hsq

/-- Boundedness above of `svdCorrSet κ E σ`. -/
theorem bddAbove_svdCorrSet {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ_dm : σ.IsDensityMatrix) (hσ : σ.PosDef) (hEσ : (E σ).PosDef) :
    BddAbove (svdCorrSet κ E σ) :=
  ⟨Real.sqrt (sdpiConst κ E σ), fun _ hr ↦
    svdCorrSet_le_sqrt_sdpiConst hκ hE hσ_dm hσ hEσ hr⟩

/-- Nonnegativity of `sSup (svdCorrSet κ E σ)`. -/
theorem sSup_svdCorrSet_nonneg (κ : ℝ → ℝ) (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (σ : Matrix m m ℂ) :
    0 ≤ sSup (svdCorrSet κ E σ) := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨-, -, -, -, -, -, rfl⟩
  exact norm_nonneg _

private lemma sdpiConst_eq_zero_of_subsingleton [Subsingleton m] {κ : ℝ → ℝ}
    (hκ : IsOperatorKappa κ) (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) {σ : Matrix m m ℂ}
    (hσ_dm : σ.IsDensityMatrix) (hσ : σ.PosDef) (hEσ : (E σ).PosDef) :
    sdpiConst κ E σ = 0 := by
  rw [sdpiConst_eq_sSup_sdpiRatio hκ E hσ_dm hσ hEσ]
  have hempty :
      {r : ℝ | ∃ A : Matrix m m ℂ,
        A.IsHermitian ∧ A.trace = 0 ∧ A ≠ 0 ∧ r = sdpiRatio κ E σ A} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro A _ hAtr hAne _
    apply hAne
    obtain ⟨i₀⟩ := hσ_dm.nonempty
    have htr : A.trace = A i₀ i₀ := by
      simp only [Matrix.trace, Matrix.diag_apply]
      exact Finset.sum_eq_single i₀ (fun i _ hi ↦ False.elim (hi (Subsingleton.elim i i₀)))
        (fun h ↦ False.elim (h (Finset.mem_univ i₀)))
    have h0 : A i₀ i₀ = 0 := htr.symm.trans hAtr
    ext i j
    rw [Subsingleton.elim i i₀, Subsingleton.elim j i₀, h0, Matrix.zero_apply]
  rw [hempty, Real.sSup_empty]

/-- Attainment of `Real.sqrt (sdpiConst κ E σ)` in `svdCorrSet κ E σ` whenever
`0 < sdpiConst κ E σ` (`lem::sdpi_svd`). -/
theorem svdCorrSet_mem_attained {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ_dm : σ.IsDensityMatrix) (hσ : σ.PosDef) (hEσ : (E σ).PosDef)
    (hpos : 0 < sdpiConst κ E σ) :
    Real.sqrt (sdpiConst κ E σ) ∈ svdCorrSet κ E σ := by
  have hnt : Nontrivial m := not_subsingleton_iff_nontrivial.mp fun hsub ↦
    hpos.ne' (sdpiConst_eq_zero_of_subsingleton hκ E hσ_dm hσ hEσ)
  obtain ⟨V, -, hVtr, hVne, hVeig⟩ := exists_sdpiConst_eigenvector hκ hE hσ_dm hσ hEσ
  let rV_sq : ℝ := RCLike.re (opInner (omegaOp κ σ) V V)
  have hrV_sq_pos : 0 < rV_sq := by
    dsimp only [rV_sq]
    rw [opInner_apply]
    exact hsInner_omegaOp_pos hκ hσ hVne
  let rV : ℝ := Real.sqrt rV_sq
  have hrV_pos : 0 < rV := Real.sqrt_pos.mpr hrV_sq_pos
  let V₀ : Matrix m m ℂ := ((rV⁻¹ : ℝ) : ℂ) • V
  have hV₀_tr : V₀.trace = 0 := by simp [V₀, Matrix.trace_smul, hVtr]
  have hV₀_eig : upsilonOp κ E σ V₀ = (sdpiConst κ E σ : ℂ) • V₀ := by
    dsimp only [V₀]
    rw [map_smul, hVeig, smul_comm]
  have hV₀_norm_re : RCLike.re (opInner (omegaOp κ σ) V₀ V₀) = 1 := by
    have hsm : opInner (omegaOp κ σ) V₀ V₀ =
        ((rV⁻¹ ^ 2 : ℝ) : ℂ) * opInner (omegaOp κ σ) V V := by
      dsimp only [V₀]
      simp only [opInner_apply, map_smul, hsInner_apply, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.star_def,
        Complex.conj_ofReal, ← mul_assoc, ← sq, Complex.ofReal_pow]
    rw [hsm, RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex]
    change rV⁻¹ ^ 2 * rV_sq = 1
    rw [inv_pow, Real.sq_sqrt hrV_sq_pos.le, inv_mul_cancel₀ hrV_sq_pos.ne']
  have hV₀_norm : opInner (omegaOp κ σ) V₀ V₀ = 1 := by
    have him : (opInner (omegaOp κ σ) V₀ V₀).im = 0 := by
      rw [opInner_apply]
      exact hsInner_omegaOp_im_eq_zero κ σ V₀
    exact Complex.ext (by simpa using hV₀_norm_re) him
  let F : Matrix m m ℂ := omegaOp kappaHalf σ V₀
  have hγF : gammaOp σ F = V₀ := LinearMap.congr_fun (gammaOp_comp_omegaOp_half hσ) V₀
  have hF1 : opInner (mhoOp κ σ) 1 F = 0 := by
    rw [hsInner_one_mhoOp_eq_trace hκ hσ.posSemidef,
      ← CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg,
      Matrix.trace_mul_comm (CFC.sqrt σ * CFC.sqrt σ) F, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (F * CFC.sqrt σ) (CFC.sqrt σ), ← Matrix.mul_assoc,
      ← gammaOp_apply, hγF, hV₀_tr]
  have hFn : RCLike.re (opInner (mhoOp κ σ) F F) = 1 := by
    rw [opInner_mhoOp_eq_omegaOp_gammaOp κ hσ.posSemidef, hγF, hV₀_norm_re]
  let KF : Matrix n n ℂ := kopOp E σ F
  have hKF1 : opInner (mhoOp κ (E σ)) 1 KF = 0 :=
    opInner_mhoOp_kopOp_one hκ hE.isTracePreservingMap hσ.posSemidef hEσ hF1
  have hKF_norm : opInner (mhoOp κ (E σ)) KF KF = (sdpiConst κ E σ : ℂ) := by
    rw [show KF = kopOp E σ F from rfl, opInner_mhoOp_kopOp κ E hEσ F F, hγF, opInner_apply,
      ← opInner_omegaOp_upsilonOp hκ hE hσ V₀ V₀, hV₀_eig, opInner_apply, map_smul, hsInner_apply,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← hsInner_apply, ← opInner_apply,
      hV₀_norm, mul_one]
  let s : ℝ := Real.sqrt (sdpiConst κ E σ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  let G : Matrix n n ℂ := ((s⁻¹ : ℝ) : ℂ) • KF
  have hG1 : opInner (mhoOp κ (E σ)) 1 G = 0 := by
    rw [show G = ((s⁻¹ : ℝ) : ℂ) • KF from rfl, opInner_mhoOp_smul_right, hKF1, mul_zero]
  have hGn : RCLike.re (opInner (mhoOp κ (E σ)) G G) = 1 := by
    have hgg : opInner (mhoOp κ (E σ)) G G = 1 := by
      dsimp only [G]
      rw [opInner_mhoOp_smul_left, opInner_mhoOp_smul_right, hKF_norm, Complex.star_def,
        Complex.conj_ofReal]
      have hsq : s⁻¹ * (s⁻¹ * sdpiConst κ E σ) = 1 := by
        rw [← Real.mul_self_sqrt hpos.le, show s = Real.sqrt (sdpiConst κ E σ) from rfl]
        field_simp [hs_pos.ne']
      exact_mod_cast hsq
    rw [hgg, RCLike.re_to_complex, Complex.one_re]
  have hpair : opInner (mhoOp κ (E σ)) KF G = (s : ℂ) := by
    dsimp only [G]
    rw [opInner_mhoOp_smul_right, hKF_norm]
    have hs_eq : s⁻¹ * sdpiConst κ E σ = s := by
      rw [← Real.mul_self_sqrt hpos.le, show s = Real.sqrt (sdpiConst κ E σ) from rfl]
      field_simp [hs_pos.ne']
    exact_mod_cast hs_eq
  refine mem_svdCorrSet.mpr ⟨F, G, hF1, hG1, hFn, hGn, ?_⟩
  rw [show kopOp E σ F = KF from rfl, hpair, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hs_pos]

/-- `lem::sdpi_svd` (`eqn::sdpi_max_corr`, `eqn::sdpi_max_corr_cond`): for positive definite states
$\sigma$ and $\mathcal{E}(\sigma)$, $\sqrt{\eta_{\chi^2_{\kappa}}(\mathcal{E}, \sigma)}$ equals
the maximal correlation $\sup_{F, G} \lvert \langle \mathscr{K}(F), G
\rangle_{\mho_{\mathcal{E}(\sigma)}^{\kappa}} \rvert$ over all $F, G$ satisfying
$\langle \mathbb{I}, F \rangle_{\mho_{\sigma}^{\kappa}} = \langle \mathbb{I}, G
\rangle_{\mho_{\mathcal{E}(\sigma)}^{\kappa}} = 0$ and $\lVert F \rVert_{\mho_{\sigma}^{\kappa}}
= \lVert G \rVert_{\mho_{\mathcal{E}(\sigma)}^{\kappa}} = 1$. -/
theorem sdpi_svd {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ_dm : σ.IsDensityMatrix) (hσ : σ.PosDef) (hEσ : (E σ).PosDef) :
    Real.sqrt (sdpiConst κ E σ) = sSup (svdCorrSet κ E σ) := by
  have hupper : sSup (svdCorrSet κ E σ) ≤ Real.sqrt (sdpiConst κ E σ) :=
    Real.sSup_le (fun _ hr ↦ svdCorrSet_le_sqrt_sdpiConst hκ hE hσ_dm hσ hEσ hr)
      (Real.sqrt_nonneg _)
  have hlower : Real.sqrt (sdpiConst κ E σ) ≤ sSup (svdCorrSet κ E σ) := by
    have hnonneg : 0 ≤ sdpiConst κ E σ := sdpiConst_nonneg hκ E hσ_dm hσ hEσ
    rcases hnonneg.eq_or_lt with h0 | hpos
    · rw [← h0, Real.sqrt_zero]
      exact sSup_svdCorrSet_nonneg κ E σ
    · exact le_csSup (bddAbove_svdCorrSet hκ hE hσ_dm hσ hEσ)
        (svdCorrSet_mem_attained hκ hE hσ_dm hσ hEσ hpos)
  exact le_antisymm hlower hupper

end SingularValueFormula

end Papers.arxiv_1904_06562
