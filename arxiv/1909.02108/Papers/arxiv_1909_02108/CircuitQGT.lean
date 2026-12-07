module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Stokes, Josh Izaac, Nathan Killoran,
   Giuseppe Carleo, "Quantum Natural Gradient", arXiv:1909.02108v3,
   https://arxiv.org/abs/1909.02108v3, DOI: https://doi.org/10.22331/q-2020-05-25-269. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_1909_02108.Optimization

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Layered Quantum Circuits and Block-Diagonal QGT Representation

This module formalizes the layered quantum-circuit ansatz and block-diagonal Quantum Geometric
Tensor representation of James Stokes, Josh Izaac, Nathan Killoran, and Giuseppe Carleo,
*Quantum Natural Gradient* (`arXiv:1909.02108v3`), Sections 2.4 and 2.5:

## Main definitions

* `Papers.arxiv_1909_02108.matCoordDeriv`: entrywise coordinate partial derivative of a
  parameter-dependent complex matrix.
* `Papers.arxiv_1909_02108.LayerParam`, `Papers.arxiv_1909_02108.LayeredCircuit`,
  `Papers.arxiv_1909_02108.layerSlice`, `Papers.arxiv_1909_02108.subcircuit`,
  `Papers.arxiv_1909_02108.fullCircuit`, `Papers.arxiv_1909_02108.layerState`,
  `Papers.arxiv_1909_02108.fullCircuitState`: layered parametrized unitary ansatz
  `U_L(θ) = V_L W_L ⋯ V_1 W_1` and layer-prepared states `ψ_l = U_{[1:l]} |0⟩`
  (Section 2.4, Eqs. (14)–(17)).
* `Papers.arxiv_1909_02108.blockDiagMatrix`: block-diagonal extraction along circuit layers
  (Section 2.5, Eq. (18)).

## Main results

* `Papers.arxiv_1909_02108.fullCircuit_eq_subcircuit_split`: exact subcircuit factorization
  `U_L(θ) = U_{(l:L]} V_l W_l U_{[1:l)}` (Section 2.4, Eq. (16)).
* `Papers.arxiv_1909_02108.commute_generators_of_layer_deriv`: proof that partial-derivative
  commutativity and unitarity of `V_l` imply `[K_i, K_j] = 0` (Section 2.5, Eqs. (19)–(20)).
* `Papers.arxiv_1909_02108.matCoordDeriv_fullCircuit`,
  `Papers.arxiv_1909_02108.matCoordDeriv_fullCircuit_conjTranspose`,
  `Papers.arxiv_1909_02108.inner_coordDeriv_fullCircuitState`,
  `Papers.arxiv_1909_02108.berryConnection_fullCircuitState`,
  `Papers.arxiv_1909_02108.qgt_layer_block`,
  `Papers.arxiv_1909_02108.fubiniStudyMetric_layer_block_eq_qgt`,
  `Papers.arxiv_1909_02108.fubiniStudyMetric_layer_diag`: exact covariance formula
  `G^{(l)}_{ij} = g^{(l)}_{ij} = ⟨ψ_l | K_i K_j | ψ_l⟩ - ⟨ψ_l | K_i | ψ_l⟩ ⟨ψ_l | K_j | ψ_l⟩`
  (Section 2.5, Eqs. (18)–(28)) and diagonal quantum variance (Section 3, step 3b).
* `Papers.arxiv_1909_02108.blockDiagMatrix_posSemidef`,
  `Papers.arxiv_1909_02108.diagMatrix_posSemidef`: positive semidefiniteness of the
  block-diagonal and diagonal approximations.
-/

public section

namespace Papers.arxiv_1909_02108

open scoped InnerProductSpace Matrix Topology
open Filter

/-! ### Entrywise matrix coordinate partial derivatives -/

section MatrixCalculus

variable {P ι : Type*} [DecidableEq P]

/-- Entrywise `i`-th coordinate partial derivative of a parameter-dependent matrix
`A : EuclideanSpace ℝ P → Matrix ι ι ℂ`. -/
noncomputable def matCoordDeriv (A : EuclideanSpace ℝ P → Matrix ι ι ℂ) (i : P)
    (θ : EuclideanSpace ℝ P) : Matrix ι ι ℂ :=
  Matrix.of fun a b ↦ coordDeriv (fun φ ↦ A φ a b) i θ

/-- Entry formula for `matCoordDeriv`. -/
theorem matCoordDeriv_apply (A : EuclideanSpace ℝ P → Matrix ι ι ℂ) (i : P)
    (θ : EuclideanSpace ℝ P) (a b : ι) :
    matCoordDeriv A i θ a b = coordDeriv (fun φ ↦ A φ a b) i θ := by
  rfl

/-- Constant matrix has zero `matCoordDeriv`. -/
theorem matCoordDeriv_const (M : Matrix ι ι ℂ) (i : P) (θ : EuclideanSpace ℝ P) :
    matCoordDeriv (fun _ ↦ M) i θ = 0 := by
  ext a b
  rw [matCoordDeriv_apply, coordDeriv_const, Matrix.zero_apply]

/-- Entrywise `matCoordDeriv` of a product `A φ * B φ` obeys the matrix product rule. -/
theorem matCoordDeriv_mul [Finite P] [Fintype ι]
    {A B : EuclideanSpace ℝ P → Matrix ι ι ℂ} {θ : EuclideanSpace ℝ P} (i : P)
    (hA : ∀ a b, DifferentiableAt ℝ (fun φ ↦ A φ a b) θ)
    (hB : ∀ a b, DifferentiableAt ℝ (fun φ ↦ B φ a b) θ) :
    matCoordDeriv (fun φ ↦ A φ * B φ) i θ =
      matCoordDeriv A i θ * B θ + A θ * matCoordDeriv B i θ := by
  have : Fintype P := Fintype.ofFinite P
  ext a b
  rw [matCoordDeriv_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_add_distrib]
  have hfn : (fun φ ↦ (A φ * B φ) a b) = fun φ ↦ ∑ k : ι, A φ a k * B φ k b := by
    ext φ; exact Matrix.mul_apply
  rw [hfn, coordDeriv_sum Finset.univ i (fun k _ ↦ (hA a k).fun_mul (hB k b))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hm := (hA a k).hasFDerivAt.fun_mul (hB k b).hasFDerivAt
  rw [coordDeriv_eq_fderiv, hm.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← coordDeriv_eq_fderiv, matCoordDeriv_apply]
  ring

/-- Left multiplication by a constant matrix commutes with `matCoordDeriv`. -/
theorem matCoordDeriv_const_mul [Finite P] [Fintype ι] (M : Matrix ι ι ℂ)
    {B : EuclideanSpace ℝ P → Matrix ι ι ℂ} {θ : EuclideanSpace ℝ P} (i : P)
    (hB : ∀ a b, DifferentiableAt ℝ (fun φ ↦ B φ a b) θ) :
    matCoordDeriv (fun φ ↦ M * B φ) i θ = M * matCoordDeriv B i θ := by
  rw [matCoordDeriv_mul (A := fun _ ↦ M) (B := B) i (fun _ _ ↦ differentiableAt_const _) hB,
    matCoordDeriv_const, Matrix.zero_mul, zero_add]

/-- Right multiplication by a constant matrix commutes with `matCoordDeriv`. -/
theorem matCoordDeriv_mul_const [Finite P] [Fintype ι]
    {A : EuclideanSpace ℝ P → Matrix ι ι ℂ} (M : Matrix ι ι ℂ) {θ : EuclideanSpace ℝ P} (i : P)
    (hA : ∀ a b, DifferentiableAt ℝ (fun φ ↦ A φ a b) θ) :
    matCoordDeriv (fun φ ↦ A φ * M) i θ = matCoordDeriv A i θ * M := by
  rw [matCoordDeriv_mul (A := A) (B := fun _ ↦ M) i hA (fun _ _ ↦ differentiableAt_const _),
    matCoordDeriv_const, Matrix.mul_zero, add_zero]

/-- Entrywise `matCoordDeriv` commutes with conjugate transpose `ᴴ`. -/
theorem matCoordDeriv_conjTranspose [Finite P]
    {A : EuclideanSpace ℝ P → Matrix ι ι ℂ} {θ : EuclideanSpace ℝ P} (i : P)
    (hA : ∀ a b, DifferentiableAt ℝ (fun φ ↦ A φ a b) θ) :
    matCoordDeriv (fun φ ↦ (A φ)ᴴ) i θ = (matCoordDeriv A i θ)ᴴ := by
  have : Fintype P := Fintype.ofFinite P
  ext a b
  rw [matCoordDeriv_apply, Matrix.conjTranspose_apply, matCoordDeriv_apply]
  have hcomp : HasFDerivAt (fun φ ↦ Complex.conjCLE (A φ b a))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (fun φ ↦ A φ b a) θ)) θ :=
    Complex.conjCLE.hasFDerivAt.comp θ (hA b a).hasFDerivAt
  have hfn : (fun φ ↦ (A φ)ᴴ a b) = fun φ ↦ Complex.conjCLE (A φ b a) := by
    ext φ; rfl
  rw [hfn, coordDeriv_eq_fderiv, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ← coordDeriv_eq_fderiv]
  rfl

/-- Applying a parameter-dependent matrix to a fixed vector `ψ₀` differentiates via
`matCoordDeriv`. -/
theorem coordDeriv_toEuclideanLin_const [Finite P] [Fintype ι] [DecidableEq ι]
    {A : EuclideanSpace ℝ P → Matrix ι ι ℂ} {θ : EuclideanSpace ℝ P}
    (hA : ∀ a b, DifferentiableAt ℝ (fun φ ↦ A φ a b) θ)
    (ψ₀ : EuclideanSpace ℂ ι) (i : P) :
    coordDeriv (fun φ ↦ (Matrix.toEuclideanLin (A φ)) ψ₀) i θ =
      (Matrix.toEuclideanLin (matCoordDeriv A i θ)) ψ₀ := by
  have : Fintype P := Fintype.ofFinite P
  have hcomp : ∀ a : ι,
      HasFDerivAt (fun φ ↦ ((Matrix.toEuclideanLin (A φ)) ψ₀).ofLp a)
        (∑ b : ι, (ContinuousLinearMap.mul ℝ ℂ (ψ₀.ofLp b)).comp
          (fderiv ℝ (fun φ ↦ A φ a b) θ)) θ := fun a ↦ by
    have hfn : (fun φ ↦ ((Matrix.toEuclideanLin (A φ)) ψ₀).ofLp a) =
        fun φ ↦ ∑ b : ι, ψ₀.ofLp b * A φ a b := by
      ext φ
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    rw [hfn]
    exact HasFDerivAt.fun_sum fun b _ ↦
      (ContinuousLinearMap.mul ℝ ℂ (ψ₀.ofLp b)).hasFDerivAt.comp θ (hA a b).hasFDerivAt
  let e : (ι → ℂ) ≃L[ℝ] EuclideanSpace ℂ ι :=
    ((EuclideanSpace.equiv ι ℂ).symm.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv
  have hvec : HasFDerivAt (fun φ ↦ (Matrix.toEuclideanLin (A φ)) ψ₀)
      (e.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun a ↦ ∑ b : ι,
          (ContinuousLinearMap.mul ℝ ℂ (ψ₀.ofLp b)).comp
            (fderiv ℝ (fun φ ↦ A φ a b) θ))) θ :=
    e.hasFDerivAt.comp θ (hasFDerivAt_pi.mpr fun a ↦ hcomp a)
  have he_apply : ∀ (v : ι → ℂ) (a : ι), (e v).ofLp a = v a := fun _ _ ↦ rfl
  rw [coordDeriv_eq_fderiv, hvec.fderiv]
  ext a
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, he_apply]
  simp only [ContinuousLinearMap.pi_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', ← coordDeriv_eq_fderiv, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, matCoordDeriv_apply]
  refine Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

/-- Differentiability of `φ ↦ (Matrix.toEuclideanLin (A φ)) ψ₀` from entrywise differentiability
of `A`. -/
theorem differentiableAt_toEuclideanLin_const {P' : Type*} [Finite P'] [Fintype ι] [DecidableEq ι]
    {A : EuclideanSpace ℝ P' → Matrix ι ι ℂ} {θ : EuclideanSpace ℝ P'}
    (hA : ∀ a b, DifferentiableAt ℝ (fun φ ↦ A φ a b) θ)
    (ψ₀ : EuclideanSpace ℂ ι) :
    DifferentiableAt ℝ (fun φ ↦ (Matrix.toEuclideanLin (A φ)) ψ₀) θ := by
  have : Fintype P' := Fintype.ofFinite P'
  let e : (ι → ℂ) ≃L[ℝ] EuclideanSpace ℂ ι :=
    ((EuclideanSpace.equiv ι ℂ).symm.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv
  have hpi : DifferentiableAt ℝ (fun φ a ↦ ((Matrix.toEuclideanLin (A φ)) ψ₀).ofLp a) θ := by
    rw [differentiableAt_pi]
    intro a
    have hfn : (fun φ ↦ ((Matrix.toEuclideanLin (A φ)) ψ₀).ofLp a) =
        fun φ ↦ ∑ b : ι, A φ a b * ψ₀.ofLp b := by
      ext φ
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hfn]
    exact DifferentiableAt.fun_sum fun b _ ↦ (hA a b).mul (differentiableAt_const _)
  exact e.differentiableAt.comp θ hpi

/-- Symmetry of mixed second `matCoordDeriv` for entrywise `C²` matrix families. -/
theorem matCoordDeriv_comm [Fintype P]
    {A : EuclideanSpace ℝ P → Matrix ι ι ℂ} {θ : EuclideanSpace ℝ P}
    (hA : ∀ a b, ContDiffAt ℝ 2 (fun φ ↦ A φ a b) θ) (i j : P) :
    matCoordDeriv (matCoordDeriv A j) i θ = matCoordDeriv (matCoordDeriv A i) j θ := by
  ext a b
  simp only [matCoordDeriv_apply]
  rw [← coordDeriv₂_eq_coordDeriv, ← coordDeriv₂_eq_coordDeriv]
  exact coordDeriv₂_comm (hA a b) i j

/-- Section 2.5, Eqs. (19)–(20): if a `C²` unitary layer `V(θ_l)` satisfies `∂_i V = -i K_i V` and
`∂_j V = -i K_j V` in a neighborhood of `θ_l` with `∂_i K_j = 0` and `∂_j K_i = 0`, then
commutativity of mixed partial derivatives and unitarity of `V` imply `[K_i, K_j] = 0`. -/
theorem commute_generators_of_layer_deriv [Fintype P] [Fintype ι] [DecidableEq ι]
    {V : EuclideanSpace ℝ P → Matrix ι ι ℂ}
    {Ki Kj : EuclideanSpace ℝ P → Matrix ι ι ℂ} {θl : EuclideanSpace ℝ P}
    (hV_C2 : ∀ a b, ContDiffAt ℝ 2 (fun φ ↦ V φ a b) θl)
    (hV_unit : V θl ∈ Matrix.unitaryGroup ι ℂ)
    (hKi_diff : ∀ a b, DifferentiableAt ℝ (fun φ ↦ Ki φ a b) θl)
    (hKj_diff : ∀ a b, DifferentiableAt ℝ (fun φ ↦ Kj φ a b) θl)
    (i j : P)
    (hdi : ∀ᶠ φ in 𝓝 θl, matCoordDeriv V i φ = ((-Complex.I) • Ki φ) * V φ)
    (hdj : ∀ᶠ φ in 𝓝 θl, matCoordDeriv V j φ = ((-Complex.I) • Kj φ) * V φ)
    (hdi_Kj : matCoordDeriv Kj i θl = 0)
    (hdj_Ki : matCoordDeriv Ki j θl = 0) :
    Ki θl * Kj θl = Kj θl * Ki θl := by
  have hV_diff : ∀ a b, DifferentiableAt ℝ (fun φ ↦ V φ a b) θl := fun a b ↦
    (hV_C2 a b).differentiableAt (by norm_num)
  have hdi0 : matCoordDeriv V i θl = ((-Complex.I) • Ki θl) * V θl := hdi.self_of_nhds
  have hdj0 : matCoordDeriv V j θl = ((-Complex.I) • Kj θl) * V θl := hdj.self_of_nhds
  have hcmul_zero : ∀ {K : EuclideanSpace ℝ P → Matrix ι ι ℂ} (k : P),
      (∀ a b, DifferentiableAt ℝ (fun φ ↦ K φ a b) θl) →
      matCoordDeriv K k θl = 0 →
      (∀ a b, DifferentiableAt ℝ (fun φ ↦ ((-Complex.I) • K φ) a b) θl) ∧
      matCoordDeriv (fun φ ↦ (-Complex.I) • K φ) k θl = 0 := fun {K} k hKd hK0 ↦ by
    refine ⟨fun a b ↦ (ContinuousLinearMap.mul ℝ ℂ (-Complex.I)).differentiableAt.comp θl
      (hKd a b), ?_⟩
    ext a b
    rw [matCoordDeriv_apply, Matrix.zero_apply, coordDeriv_eq_fderiv]
    have hcomp : HasFDerivAt (fun φ ↦ ContinuousLinearMap.mul ℝ ℂ (-Complex.I) (K φ a b))
        ((ContinuousLinearMap.mul ℝ ℂ (-Complex.I)).comp (fderiv ℝ (fun φ ↦ K φ a b) θl)) θl :=
      (ContinuousLinearMap.mul ℝ ℂ (-Complex.I)).hasFDerivAt.comp θl (hKd a b).hasFDerivAt
    have hfn : (fun φ ↦ ((-Complex.I) • K φ) a b) =
        fun φ ↦ ContinuousLinearMap.mul ℝ ℂ (-Complex.I) (K φ a b) := by
      ext φ; simp
    rw [hfn, hcomp.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', ← coordDeriv_eq_fderiv]
    have h0 : coordDeriv (fun φ ↦ K φ a b) k θl = 0 := by
      have := congrArg (fun M : Matrix ι ι ℂ ↦ M a b) hK0
      simpa [matCoordDeriv_apply] using this
    rw [h0, mul_zero]
  have heq_ij : matCoordDeriv (matCoordDeriv V j) i θl = -(Kj θl * Ki θl * V θl) := by
    have hloc : matCoordDeriv (matCoordDeriv V j) i θl =
        matCoordDeriv (fun φ ↦ ((-Complex.I) • Kj φ) * V φ) i θl := by
      ext a b
      rw [matCoordDeriv_apply, matCoordDeriv_apply, coordDeriv_eq_fderiv, coordDeriv_eq_fderiv]
      have hev : (fun φ ↦ matCoordDeriv V j φ a b) =ᶠ[𝓝 θl]
          fun φ ↦ (((-Complex.I) • Kj φ) * V φ) a b := by
        filter_upwards [hdj] with φ hφ; rw [hφ]
      rw [hev.fderiv_eq]
    obtain ⟨hsm_diff, hsm_deriv⟩ := hcmul_zero i hKj_diff hdi_Kj
    rw [hloc, matCoordDeriv_mul i hsm_diff hV_diff, hsm_deriv, Matrix.zero_mul, zero_add, hdi0]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul, mul_neg, neg_neg,
      Complex.I_mul_I, neg_one_smul, Matrix.mul_assoc]
  have heq_ji : matCoordDeriv (matCoordDeriv V i) j θl = -(Ki θl * Kj θl * V θl) := by
    have hloc : matCoordDeriv (matCoordDeriv V i) j θl =
        matCoordDeriv (fun φ ↦ ((-Complex.I) • Ki φ) * V φ) j θl := by
      ext a b
      rw [matCoordDeriv_apply, matCoordDeriv_apply, coordDeriv_eq_fderiv, coordDeriv_eq_fderiv]
      have hev : (fun φ ↦ matCoordDeriv V i φ a b) =ᶠ[𝓝 θl]
          fun φ ↦ (((-Complex.I) • Ki φ) * V φ) a b := by
        filter_upwards [hdi] with φ hφ; rw [hφ]
      rw [hev.fderiv_eq]
    obtain ⟨hsm_diff, hsm_deriv⟩ := hcmul_zero j hKi_diff hdj_Ki
    rw [hloc, matCoordDeriv_mul j hsm_diff hV_diff, hsm_deriv, Matrix.zero_mul, zero_add, hdj0]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul, mul_neg, neg_neg,
      Complex.I_mul_I, neg_one_smul, Matrix.mul_assoc]
  have hcomm_V : Ki θl * Kj θl * V θl = Kj θl * Ki θl * V θl := by
    have h := matCoordDeriv_comm hV_C2 i j
    rw [heq_ij, heq_ji] at h
    exact (neg_inj.mp h).symm
  have hVV : V θl * (V θl)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV_unit
  calc
    Ki θl * Kj θl = Ki θl * Kj θl * (V θl * (V θl)ᴴ) := by rw [hVV, Matrix.mul_one]
    _ = (Ki θl * Kj θl * V θl) * (V θl)ᴴ := by rw [← Matrix.mul_assoc]
    _ = (Kj θl * Ki θl * V θl) * (V θl)ᴴ := by rw [hcomm_V]
    _ = Kj θl * Ki θl * (V θl * (V θl)ᴴ) := by rw [Matrix.mul_assoc]
    _ = Kj θl * Ki θl := by rw [hVV, Matrix.mul_one]

end MatrixCalculus

/-! ### Section 2.4 & 2.5: Layered Quantum Circuits and Block-Diagonal QGT -/

section LayeredCircuits

/-- Parameter index type for an `L`-layer circuit with `m l` parameters in layer `l`:
`EuclideanSpace ℝ (LayerParam m)` is the direct sum `θ = θ₁ ⊕ ⋯ ⊕ θ_L` (§2.4). -/
abbrev LayerParam {L : ℕ} (m : Fin L → ℕ) : Type :=
  Σ l : Fin L, Fin (m l)

/-- A layered parametrized unitary quantum circuit with `L` layers on Hilbert space
`EuclideanSpace ℂ ι` (§2.4, Eq. (14)):
`U_L(θ) = V_L(θ_L) W_L ⋯ V_1(θ_1) W_1`. -/
structure LayeredCircuit (ι : Type*) [Fintype ι] [DecidableEq ι] (L : ℕ) where
  /-- Number of real variational parameters in each layer `l`. -/
  layerDim : Fin L → ℕ
  /-- Non-parametric unitary operator `W_l` in layer `l`. -/
  W : Fin L → Matrix ι ι ℂ
  /-- Unitarity of each `W_l`. -/
  hW : ∀ l, W l ∈ Matrix.unitaryGroup ι ℂ
  /-- Parametric unitary operator `V_l(θ_l)` in layer `l`. -/
  V : ∀ l : Fin L, EuclideanSpace ℝ (Fin (layerDim l)) → Matrix ι ι ℂ
  /-- Unitarity of each `V_l(θ_l)`. -/
  hV : ∀ l θl, V l θl ∈ Matrix.unitaryGroup ι ℂ

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}

/-- Continuous linear projection extracting the `l`-th layer parameter vector `θ_l` from
`θ = θ₁ ⊕ ⋯ ⊕ θ_L`. -/
noncomputable def layerSlice (C : LayeredCircuit ι L) (l : Fin L) :
    EuclideanSpace ℝ (LayerParam C.layerDim) →L[ℝ] EuclideanSpace ℝ (Fin (C.layerDim l)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ ↦ WithLp.toLp 2 fun i ↦ θ.ofLp ⟨l, i⟩
      map_add' := fun x y ↦ by ext i; rfl
      map_smul' := fun c x ↦ by ext i; rfl }

/-- Coordinate formula for `layerSlice`. -/
theorem layerSlice_ofLp (C : LayeredCircuit ι L) (l : Fin L)
    (θ : EuclideanSpace ℝ (LayerParam C.layerDim)) (i : Fin (C.layerDim l)) :
    (layerSlice C l θ).ofLp i = θ.ofLp ⟨l, i⟩ := by
  rfl

/-- `layerSlice` maps the standard basis vector `e_{⟨l, j⟩}` to `e_j`. -/
theorem layerSlice_single_same (C : LayeredCircuit ι L) (l : Fin L) (j : Fin (C.layerDim l)) :
    layerSlice C l (EuclideanSpace.single (⟨l, j⟩ : LayerParam C.layerDim) (1 : ℝ)) =
      EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp [layerSlice_ofLp]

/-- `layerSlice` annihilates basis vectors from other layers `l' ≠ l`. -/
theorem layerSlice_single_ne (C : LayeredCircuit ι L) {l l' : Fin L} (h : l' ≠ l)
    (j : Fin (C.layerDim l')) :
    layerSlice C l (EuclideanSpace.single (⟨l', j⟩ : LayerParam C.layerDim) (1 : ℝ)) = 0 := by
  ext i
  have hne : (⟨l, i⟩ : LayerParam C.layerDim) ≠ ⟨l', j⟩ := fun heq ↦ h (congrArg Sigma.fst heq).symm
  simp [layerSlice_ofLp, hne]

/-- The combined `l`-th layer unitary `V_l(θ_l) W_l`. -/
noncomputable def layerUnitary (C : LayeredCircuit ι L) (l : Fin L)
    (θ : EuclideanSpace ℝ (LayerParam C.layerDim)) : Matrix ι ι ℂ :=
  C.V l (layerSlice C l θ) * C.W l

/-- Each layer unitary `V_l(θ_l) W_l` is unitary. -/
theorem layerUnitary_mem_unitaryGroup (C : LayeredCircuit ι L) (l : Fin L)
    (θ : EuclideanSpace ℝ (LayerParam C.layerDim)) :
    layerUnitary C l θ ∈ Matrix.unitaryGroup ι ℂ :=
  Submonoid.mul_mem _ (C.hV l _) (C.hW l)

/-- Subcircuit unitary `U_{[a, b)} = V_{b-1} W_{b-1} ⋯ V_a W_a` covering 0-indexed layers
`a ≤ k < b` (§2.4, Eq. (15)). Returns `1` when `b ≤ a`. -/
noncomputable def subcircuit (C : LayeredCircuit ι L)
    (θ : EuclideanSpace ℝ (LayerParam C.layerDim)) (a : ℕ) : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | b + 1 =>
    if h : a ≤ b ∧ b < L then
      layerUnitary C ⟨b, h.2⟩ θ * subcircuit C θ a b
    else
      subcircuit C θ a b

/-- `subcircuit C θ a b = 1` whenever `b ≤ a`. -/
theorem subcircuit_eq_one_of_le (C : LayeredCircuit ι L)
    (θ : EuclideanSpace ℝ (LayerParam C.layerDim)) {a b : ℕ} (hab : b ≤ a) :
    subcircuit C θ a b = 1 := by
  induction b with
  | zero => rfl
  | succ k ih =>
    have hlt : ¬ a ≤ k := by omega
    simp [subcircuit, hlt, ih (by omega)]

/-- Every subcircuit unitary lies in `Matrix.unitaryGroup ι ℂ`. -/
theorem subcircuit_mem_unitaryGroup (C : LayeredCircuit ι L)
    (θ : EuclideanSpace ℝ (LayerParam C.layerDim)) (a b : ℕ) :
    subcircuit C θ a b ∈ Matrix.unitaryGroup ι ℂ := by
  induction b with
  | zero => exact Submonoid.one_mem _
  | succ k ih =>
    unfold subcircuit
    split_ifs with h
    · exact Submonoid.mul_mem _ (layerUnitary_mem_unitaryGroup C ⟨k, h.2⟩ θ) ih
    · exact ih

/-- Subcircuit composition law: for `a ≤ b ≤ c ≤ L`,
`subcircuit C θ a c = subcircuit C θ b c * subcircuit C θ a b`. -/
theorem subcircuit_split (C : LayeredCircuit ι L)
    (θ : EuclideanSpace ℝ (LayerParam C.layerDim)) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcL : c ≤ L) :
    subcircuit C θ a c = subcircuit C θ b c * subcircuit C θ a b := by
  induction c with
  | zero =>
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    simp [subcircuit]
  | succ k ih =>
    by_cases hbk : b ≤ k
    · have hak : a ≤ k := le_trans hab hbk
      have hkL : k < L := by omega
      have h1 : subcircuit C θ a (k + 1) = layerUnitary C ⟨k, hkL⟩ θ * subcircuit C θ a k := by
        simp [subcircuit, hak, hkL]
      have h2 : subcircuit C θ b (k + 1) = layerUnitary C ⟨k, hkL⟩ θ * subcircuit C θ b k := by
        simp [subcircuit, hbk, hkL]
      rw [h1, h2, ih hbk (by omega), Matrix.mul_assoc]
    · have hb_eq : b = k + 1 := by omega
      subst hb_eq
      rw [subcircuit_eq_one_of_le C θ le_rfl, Matrix.one_mul]

/-- The full `L`-layer circuit unitary `U_L(θ) = V_{L-1} W_{L-1} ⋯ V_0 W_0` (§2.4, Eq. (14)). -/
noncomputable def fullCircuit (C : LayeredCircuit ι L)
    (θ : EuclideanSpace ℝ (LayerParam C.layerDim)) : Matrix ι ι ℂ :=
  subcircuit C θ 0 L

/-- `fullCircuit C θ` is unitary. -/
theorem fullCircuit_mem_unitaryGroup (C : LayeredCircuit ι L)
    (θ : EuclideanSpace ℝ (LayerParam C.layerDim)) :
    fullCircuit C θ ∈ Matrix.unitaryGroup ι ℂ :=
  subcircuit_mem_unitaryGroup C θ 0 L

/-- Section 2.4, Eq. (16): exact subcircuit factorization around layer `l`:
`U_L(θ) = U_{(l:L]} V_l(θ_l) W_l U_{[1:l)}`. -/
theorem fullCircuit_eq_subcircuit_split (C : LayeredCircuit ι L)
    (θ : EuclideanSpace ℝ (LayerParam C.layerDim)) (l : Fin L) :
    fullCircuit C θ =
      subcircuit C θ (l.val + 1) L * C.V l (layerSlice C l θ) * C.W l *
        subcircuit C θ 0 l.val := by
  have h1 := subcircuit_split C θ (Nat.zero_le (l.val + 1)) l.isLt le_rfl
  have h2 : subcircuit C θ 0 (l.val + 1) =
      C.V l (layerSlice C l θ) * C.W l * subcircuit C θ 0 l.val := by
    simp [subcircuit, l.isLt, layerUnitary]
  rw [fullCircuit, h1, h2]
  simp only [Matrix.mul_assoc]

/-- The `l`-th layer-prepared quantum state `ψ_l = U_{[1:l]} |0⟩` (§2.4, Eq. (17)). -/
noncomputable def layerState (C : LayeredCircuit ι L) (ψ₀ : EuclideanSpace ℂ ι)
    (θ : EuclideanSpace ℝ (LayerParam C.layerDim)) (l : Fin L) : EuclideanSpace ℂ ι :=
  (Matrix.toEuclideanLin (subcircuit C θ 0 (l.val + 1))) ψ₀

/-- Layer-0 prepared state formula: `ψ_0 = V_0(θ_0) W_0 |ψ₀⟩`. -/
theorem layerState_zero (C : LayeredCircuit ι L) (ψ₀ : EuclideanSpace ℂ ι)
    (θ : EuclideanSpace ℝ (LayerParam C.layerDim)) (hL : 0 < L) :
    layerState C ψ₀ θ ⟨0, hL⟩ =
      (Matrix.toEuclideanLin (C.V ⟨0, hL⟩ (layerSlice C ⟨0, hL⟩ θ) * C.W ⟨0, hL⟩)) ψ₀ := by
  simp [layerState, subcircuit, layerUnitary, hL]

/-- The full circuit output state `ψ_θ = U_L(θ) |0⟩`. -/
noncomputable def fullCircuitState (C : LayeredCircuit ι L) (ψ₀ : EuclideanSpace ℂ ι)
    (θ : EuclideanSpace ℝ (LayerParam C.layerDim)) : EuclideanSpace ℂ ι :=
  (Matrix.toEuclideanLin (fullCircuit C θ)) ψ₀

/-- Unitary matrices preserve inner products on `EuclideanSpace ℂ ι`. -/
theorem inner_toEuclideanLin_unitary {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (u v : EuclideanSpace ℂ ι) :
    ⟪(Matrix.toEuclideanLin U) u, (Matrix.toEuclideanLin U) v⟫_ℂ = ⟪u, v⟫_ℂ := by
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  calc
    ⟪(Matrix.toEuclideanLin U) u, (Matrix.toEuclideanLin U) v⟫_ℂ
        = ⟪u, (Matrix.toEuclideanLin U).adjoint ((Matrix.toEuclideanLin U) v)⟫_ℂ :=
          (LinearMap.adjoint_inner_right _ _ _).symm
    _ = ⟪u, (Matrix.toEuclideanLin Uᴴ) ((Matrix.toEuclideanLin U) v)⟫_ℂ := by
          rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    _ = ⟪u, (Matrix.toEuclideanLin (Uᴴ * U)) v⟫_ℂ := by
          rw [toEuclideanLin_mul_apply]
    _ = ⟪u, v⟫_ℂ := by rw [hUU, toEuclideanLin_one_apply]

/-- Unitary matrices preserve norms on `EuclideanSpace ℂ ι`. -/
theorem norm_toEuclideanLin_unitary {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (u : EuclideanSpace ℂ ι) :
    ‖(Matrix.toEuclideanLin U) u‖ = ‖u‖ := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  exact (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU u

/-- `fullCircuitState` is normalized whenever `ψ₀` is a unit vector (§2.2). -/
theorem norm_fullCircuitState_eq_one (C : LayeredCircuit ι L) {ψ₀ : EuclideanSpace ℂ ι}
    (hψ₀ : ‖ψ₀‖ = 1) (θ : EuclideanSpace ℝ (LayerParam C.layerDim)) :
    ‖fullCircuitState C ψ₀ θ‖ = 1 := by
  rw [fullCircuitState, norm_toEuclideanLin_unitary (fullCircuit_mem_unitaryGroup C θ), hψ₀]

/-- `layerState` is normalized whenever `ψ₀` is a unit vector. -/
theorem norm_layerState_eq_one (C : LayeredCircuit ι L) {ψ₀ : EuclideanSpace ℂ ι}
    (hψ₀ : ‖ψ₀‖ = 1) (θ : EuclideanSpace ℝ (LayerParam C.layerDim)) (l : Fin L) :
    ‖layerState C ψ₀ θ l‖ = 1 := by
  rw [layerState, norm_toEuclideanLin_unitary (subcircuit_mem_unitaryGroup C θ 0 (l.val + 1)), hψ₀]

/-- Entrywise differentiability of `subcircuit C · a b` when each layer `V_k` is entrywise
differentiable, plus vanishing of its derivative along parameters outside `[a, b)`. -/
private theorem subcircuit_diff_and_deriv_outside (C : LayeredCircuit ι L)
    {θ : EuclideanSpace ℝ (LayerParam C.layerDim)}
    (hV_diff : ∀ k : Fin L, ∀ r s : ι,
      DifferentiableAt ℝ (fun φ ↦ C.V k φ r s) (layerSlice C k θ))
    (a b : ℕ) (l : Fin L) (j : Fin (C.layerDim l))
    (hout : l.val < a ∨ b ≤ l.val) :
    (∀ r s : ι, DifferentiableAt ℝ (fun φ ↦ subcircuit C φ a b r s) θ) ∧
    matCoordDeriv (fun φ ↦ subcircuit C φ a b) ⟨l, j⟩ θ = 0 := by
  induction b with
  | zero =>
    exact ⟨fun _ _ ↦ differentiableAt_const _, matCoordDeriv_const 1 ⟨l, j⟩ θ⟩
  | succ k ih =>
    have hout_k : l.val < a ∨ k ≤ l.val := by omega
    obtain ⟨ih_diff, ih_zero⟩ := ih hout_k
    unfold subcircuit
    split_ifs with h
    · have hlk : (⟨k, h.2⟩ : Fin L) ≠ l := by
        intro heq
        have hval : k = l.val := congrArg Fin.val heq
        omega
      have hVk_diff : ∀ r s : ι,
          DifferentiableAt ℝ (fun φ ↦ C.V ⟨k, h.2⟩ (layerSlice C ⟨k, h.2⟩ φ) r s) θ :=
        fun r s ↦ (hV_diff ⟨k, h.2⟩ r s).comp θ (layerSlice C ⟨k, h.2⟩).differentiableAt
      have hlayer_diff : ∀ r s : ι,
          DifferentiableAt ℝ (fun φ ↦ layerUnitary C ⟨k, h.2⟩ φ r s) θ := fun r s ↦ by
        have hfn : (fun φ ↦ layerUnitary C ⟨k, h.2⟩ φ r s) =
            fun φ ↦ ∑ t : ι, C.V ⟨k, h.2⟩ (layerSlice C ⟨k, h.2⟩ φ) r t * C.W ⟨k, h.2⟩ t s := by
          ext φ; exact Matrix.mul_apply
        rw [hfn]
        exact DifferentiableAt.fun_sum fun t _ ↦
          (hVk_diff r t).mul (differentiableAt_const _)
      have hVk_zero : matCoordDeriv (fun φ ↦ C.V ⟨k, h.2⟩ (layerSlice C ⟨k, h.2⟩ φ))
          ⟨l, j⟩ θ = 0 := by
        ext r s
        rw [matCoordDeriv_apply, Matrix.zero_apply, coordDeriv_eq_fderiv]
        have hcomp : HasFDerivAt (fun φ ↦ C.V ⟨k, h.2⟩ (layerSlice C ⟨k, h.2⟩ φ) r s)
            ((fderiv ℝ (fun φ ↦ C.V ⟨k, h.2⟩ φ r s) (layerSlice C ⟨k, h.2⟩ θ)).comp
              (layerSlice C ⟨k, h.2⟩)) θ :=
          (hV_diff ⟨k, h.2⟩ r s).hasFDerivAt.comp θ (layerSlice C ⟨k, h.2⟩).hasFDerivAt
        rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
          layerSlice_single_ne C hlk.symm j, map_zero]
      have hlayer_zero : matCoordDeriv (layerUnitary C ⟨k, h.2⟩) ⟨l, j⟩ θ = 0 := by
        have hfn : layerUnitary C ⟨k, h.2⟩ =
            fun φ ↦ C.V ⟨k, h.2⟩ (layerSlice C ⟨k, h.2⟩ φ) * C.W ⟨k, h.2⟩ := rfl
        rw [hfn, matCoordDeriv_mul_const _ ⟨l, j⟩ hVk_diff, hVk_zero, Matrix.zero_mul]
      refine ⟨fun r s ↦ ?_, ?_⟩
      · have hfn : (fun φ ↦ (layerUnitary C ⟨k, h.2⟩ φ * subcircuit C φ a k) r s) =
            fun φ ↦ ∑ t : ι, layerUnitary C ⟨k, h.2⟩ φ r t * subcircuit C φ a k t s := by
          ext φ; exact Matrix.mul_apply
        rw [hfn]
        exact DifferentiableAt.fun_sum fun t _ ↦ (hlayer_diff r t).mul (ih_diff t s)
      · rw [matCoordDeriv_mul ⟨l, j⟩ hlayer_diff ih_diff, hlayer_zero, ih_zero,
          Matrix.zero_mul, Matrix.mul_zero, add_zero]
    · exact ⟨ih_diff, ih_zero⟩

/-- Entrywise differentiability of `fullCircuit C` from layer differentiability. -/
private theorem fullCircuit_entry_diff (C : LayeredCircuit ι L)
    {θ : EuclideanSpace ℝ (LayerParam C.layerDim)}
    (hV_diff : ∀ k : Fin L, ∀ r s : ι,
      DifferentiableAt ℝ (fun φ ↦ C.V k φ r s) (layerSlice C k θ))
    (l : Fin L) (j : Fin (C.layerDim l)) :
    ∀ r s : ι, DifferentiableAt ℝ (fun φ ↦ fullCircuit C φ r s) θ := by
  have hL := (subcircuit_diff_and_deriv_outside C hV_diff 0 l.val l j (Or.inr le_rfl)).1
  have hR := (subcircuit_diff_and_deriv_outside C hV_diff (l.val + 1) L l j
    (Or.inl (Nat.lt_succ_self _))).1
  have hVl : ∀ r s : ι, DifferentiableAt ℝ (fun φ ↦ C.V l (layerSlice C l φ) r s) θ :=
    fun r s ↦ (hV_diff l r s).comp θ (layerSlice C l).differentiableAt
  intro r s
  have hfn : (fun φ ↦ fullCircuit C φ r s) = fun φ ↦
      ((subcircuit C φ (l.val + 1) L * C.V l (layerSlice C l φ)) *
        (C.W l * subcircuit C φ 0 l.val)) r s := by
    ext φ; rw [fullCircuit_eq_subcircuit_split C φ l]; simp only [Matrix.mul_assoc]
  rw [hfn]
  refine DifferentiableAt.fun_sum fun t _ ↦ ?_
  exact (DifferentiableAt.fun_sum fun u _ ↦ (hR r u).mul (hVl u t)).mul
    (DifferentiableAt.fun_sum fun u _ ↦ (differentiableAt_const _).mul (hL u s))

/-- Section 2.5, Eqs. (21)–(23): partial derivative of the full circuit unitary with respect to
parameter `j` in layer `l` with generator `K_j` (`∂_j V_l = -i K_j V_l`):
`∂_{l,j} U_L(θ) = U_{(l:L]} (-i K_j) U_{[1:l]}`. -/
theorem matCoordDeriv_fullCircuit (C : LayeredCircuit ι L)
    {θ : EuclideanSpace ℝ (LayerParam C.layerDim)}
    (hV_diff : ∀ k : Fin L, ∀ r s : ι,
      DifferentiableAt ℝ (fun φ ↦ C.V k φ r s) (layerSlice C k θ))
    (l : Fin L) (j : Fin (C.layerDim l)) (Kj : Matrix ι ι ℂ)
    (hKj : matCoordDeriv (C.V l) j (layerSlice C l θ) =
      ((-Complex.I) • Kj) * C.V l (layerSlice C l θ)) :
    matCoordDeriv (fullCircuit C) ⟨l, j⟩ θ =
      subcircuit C θ (l.val + 1) L * ((-Complex.I) • Kj) * subcircuit C θ 0 (l.val + 1) := by
  have ⟨hL_diff, hL_zero⟩ := subcircuit_diff_and_deriv_outside C hV_diff 0 l.val l j (Or.inr le_rfl)
  have ⟨hR_diff, hR_zero⟩ :=
    subcircuit_diff_and_deriv_outside C hV_diff (l.val + 1) L l j (Or.inl (Nat.lt_succ_self _))
  have hVl_diff : ∀ r s : ι,
      DifferentiableAt ℝ (fun φ ↦ C.V l (layerSlice C l φ) r s) θ := fun r s ↦
    (hV_diff l r s).comp θ (layerSlice C l).differentiableAt
  have hVl_deriv : matCoordDeriv (fun φ ↦ C.V l (layerSlice C l φ)) ⟨l, j⟩ θ =
      ((-Complex.I) • Kj) * C.V l (layerSlice C l θ) := by
    rw [← hKj]
    ext r s
    rw [matCoordDeriv_apply, matCoordDeriv_apply, coordDeriv_eq_fderiv, coordDeriv_eq_fderiv]
    have hcomp : HasFDerivAt (fun φ ↦ C.V l (layerSlice C l φ) r s)
        ((fderiv ℝ (fun φ ↦ C.V l φ r s) (layerSlice C l θ)).comp (layerSlice C l)) θ :=
      (hV_diff l r s).hasFDerivAt.comp θ (layerSlice C l).hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, layerSlice_single_same C l j]
  have hfn : fullCircuit C = fun φ ↦
      (subcircuit C φ (l.val + 1) L * C.V l (layerSlice C l φ)) *
        (C.W l * subcircuit C φ 0 l.val) := by
    ext φ r s
    rw [fullCircuit_eq_subcircuit_split C φ l]
    simp only [Matrix.mul_assoc]
  have hM1_diff : ∀ r s : ι,
      DifferentiableAt ℝ (fun φ ↦ (subcircuit C φ (l.val + 1) L *
        C.V l (layerSlice C l φ)) r s) θ := fun r s ↦
    DifferentiableAt.fun_sum fun t _ ↦ (hR_diff r t).mul (hVl_diff t s)
  have hM2_diff : ∀ r s : ι,
      DifferentiableAt ℝ (fun φ ↦ (C.W l * subcircuit C φ 0 l.val) r s) θ := fun r s ↦
    DifferentiableAt.fun_sum fun t _ ↦ (differentiableAt_const _).mul (hL_diff t s)
  have hM2_zero : matCoordDeriv (fun φ ↦ C.W l * subcircuit C φ 0 l.val) ⟨l, j⟩ θ = 0 := by
    rw [matCoordDeriv_const_mul (C.W l) ⟨l, j⟩ hL_diff, hL_zero, Matrix.mul_zero]
  rw [hfn, matCoordDeriv_mul ⟨l, j⟩ hM1_diff hM2_diff, hM2_zero, Matrix.mul_zero, add_zero,
    matCoordDeriv_mul ⟨l, j⟩ hR_diff hVl_diff, hR_zero, Matrix.zero_mul, zero_add, hVl_deriv]
  have hsub : subcircuit C θ 0 (l.val + 1) =
      C.V l (layerSlice C l θ) * C.W l * subcircuit C θ 0 l.val := by
    simp [subcircuit, l.isLt, layerUnitary]
  rw [hsub]
  simp only [Matrix.mul_assoc]

/-- Section 2.5, Eq. (24): partial derivative of the adjoint circuit unitary `U_L(θ)ᴴ`. -/
theorem matCoordDeriv_fullCircuit_conjTranspose (C : LayeredCircuit ι L)
    {θ : EuclideanSpace ℝ (LayerParam C.layerDim)}
    (hV_diff : ∀ k : Fin L, ∀ r s : ι,
      DifferentiableAt ℝ (fun φ ↦ C.V k φ r s) (layerSlice C k θ))
    (l : Fin L) (i : Fin (C.layerDim l)) (Ki : Matrix ι ι ℂ)
    (hKi : matCoordDeriv (C.V l) i (layerSlice C l θ) =
      ((-Complex.I) • Ki) * C.V l (layerSlice C l θ)) :
    matCoordDeriv (fun φ ↦ (fullCircuit C φ)ᴴ) ⟨l, i⟩ θ =
      (subcircuit C θ 0 (l.val + 1))ᴴ * (Complex.I • Kiᴴ) *
        (subcircuit C θ (l.val + 1) L)ᴴ := by
  have hU_diff := fullCircuit_entry_diff C hV_diff l i
  rw [matCoordDeriv_conjTranspose ⟨l, i⟩ hU_diff,
    matCoordDeriv_fullCircuit C hV_diff l i Ki hKi]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_neg, Complex.star_def,
    Complex.conj_I, neg_neg, Matrix.mul_assoc]

/-- Section 2.5, Eq. (25): `⟨∂_{l,i} ψ_θ, ∂_{l,j} ψ_θ⟩ = ⟨ψ_l, K_i K_j ψ_l⟩`. -/
theorem inner_coordDeriv_fullCircuitState (C : LayeredCircuit ι L) (ψ₀ : EuclideanSpace ℂ ι)
    {θ : EuclideanSpace ℝ (LayerParam C.layerDim)}
    (hV_diff : ∀ k : Fin L, ∀ r s : ι,
      DifferentiableAt ℝ (fun φ ↦ C.V k φ r s) (layerSlice C k θ))
    (l : Fin L) (i j : Fin (C.layerDim l)) (Ki Kj : Matrix ι ι ℂ)
    (hKi_herm : Ki.IsHermitian)
    (hKi : matCoordDeriv (C.V l) i (layerSlice C l θ) =
      ((-Complex.I) • Ki) * C.V l (layerSlice C l θ))
    (hKj : matCoordDeriv (C.V l) j (layerSlice C l θ) =
      ((-Complex.I) • Kj) * C.V l (layerSlice C l θ)) :
    ⟪coordDeriv (fullCircuitState C ψ₀) ⟨l, i⟩ θ,
        coordDeriv (fullCircuitState C ψ₀) ⟨l, j⟩ θ⟫_ℂ =
      ⟪layerState C ψ₀ θ l, (Matrix.toEuclideanLin (Ki * Kj)) (layerState C ψ₀ θ l)⟫_ℂ := by
  have hU_diff := fullCircuit_entry_diff C hV_diff l i
  have hst : fullCircuitState C ψ₀ = fun φ ↦ (Matrix.toEuclideanLin (fullCircuit C φ)) ψ₀ := rfl
  rw [hst, coordDeriv_toEuclideanLin_const hU_diff ψ₀ ⟨l, i⟩,
    coordDeriv_toEuclideanLin_const hU_diff ψ₀ ⟨l, j⟩,
    matCoordDeriv_fullCircuit C hV_diff l i Ki hKi,
    matCoordDeriv_fullCircuit C hV_diff l j Kj hKj]
  have hfact : ∀ K : Matrix ι ι ℂ,
      (Matrix.toEuclideanLin
        (subcircuit C θ (l.val + 1) L * ((-Complex.I) • K) * subcircuit C θ 0 (l.val + 1))) ψ₀ =
      (Matrix.toEuclideanLin (subcircuit C θ (l.val + 1) L))
        ((-Complex.I) • (Matrix.toEuclideanLin K) (layerState C ψ₀ θ l)) := fun K ↦ by
    rw [layerState, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, map_smul,
      LinearMap.smul_apply]
  rw [hfact Ki, hfact Kj,
    inner_toEuclideanLin_unitary (subcircuit_mem_unitaryGroup C θ (l.val + 1) L),
    inner_smul_left, inner_smul_right]
  have hI : (starRingEnd ℂ) (-Complex.I) * (-Complex.I) = 1 := by simp
  rw [← mul_assoc, hI, one_mul, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hKi_herm.eq, toEuclideanLin_mul_apply]

/-- Section 2.5, Eq. (26): Berry connection of a layered quantum circuit:
`A_{l,j}(θ) = i ⟨ψ_θ, ∂_{l,j} ψ_θ⟩ = ⟨ψ_l, K_j ψ_l⟩`. -/
theorem berryConnection_fullCircuitState (C : LayeredCircuit ι L) (ψ₀ : EuclideanSpace ℂ ι)
    {θ : EuclideanSpace ℝ (LayerParam C.layerDim)}
    (hV_diff : ∀ k : Fin L, ∀ r s : ι,
      DifferentiableAt ℝ (fun φ ↦ C.V k φ r s) (layerSlice C k θ))
    (l : Fin L) (j : Fin (C.layerDim l)) (Kj : Matrix ι ι ℂ)
    (hKj : matCoordDeriv (C.V l) j (layerSlice C l θ) =
      ((-Complex.I) • Kj) * C.V l (layerSlice C l θ)) :
    berryConnection (fullCircuitState C ψ₀) θ ⟨l, j⟩ =
      ⟪layerState C ψ₀ θ l, (Matrix.toEuclideanLin Kj) (layerState C ψ₀ θ l)⟫_ℂ := by
  have hU_diff := fullCircuit_entry_diff C hV_diff l j
  have hst : fullCircuitState C ψ₀ = fun φ ↦ (Matrix.toEuclideanLin (fullCircuit C φ)) ψ₀ := rfl
  rw [berryConnection_eq, hst, coordDeriv_toEuclideanLin_const hU_diff ψ₀ ⟨l, j⟩,
    matCoordDeriv_fullCircuit C hV_diff l j Kj hKj]
  have hU_split : fullCircuit C θ =
      subcircuit C θ (l.val + 1) L * subcircuit C θ 0 (l.val + 1) :=
    subcircuit_split C θ (Nat.zero_le (l.val + 1)) l.isLt le_rfl
  dsimp only
  rw [hU_split, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
    map_smul, LinearMap.smul_apply]
  change Complex.I *
    ⟪(Matrix.toEuclideanLin (subcircuit C θ (l.val + 1) L)) (layerState C ψ₀ θ l),
      (Matrix.toEuclideanLin (subcircuit C θ (l.val + 1) L))
        ((-Complex.I) • (Matrix.toEuclideanLin Kj) (layerState C ψ₀ θ l))⟫_ℂ = _
  rw [inner_toEuclideanLin_unitary (subcircuit_mem_unitaryGroup C θ (l.val + 1) L),
    inner_smul_right, ← mul_assoc]
  simp

/-- Section 2.5, Eq. (27): exact covariance formula for the `l`-th layer block of the QGT:
`G^{(l)}_{ij} = ⟨ψ_l, K_i K_j ψ_l⟩ - ⟨ψ_l, K_i ψ_l⟩ ⟨ψ_l, K_j ψ_l⟩`. -/
theorem qgt_layer_block (C : LayeredCircuit ι L) (ψ₀ : EuclideanSpace ℂ ι)
    {θ : EuclideanSpace ℝ (LayerParam C.layerDim)}
    (hV_diff : ∀ k : Fin L, ∀ r s : ι,
      DifferentiableAt ℝ (fun φ ↦ C.V k φ r s) (layerSlice C k θ))
    (l : Fin L) (i j : Fin (C.layerDim l)) (Ki Kj : Matrix ι ι ℂ)
    (hKi_herm : Ki.IsHermitian)
    (hKi : matCoordDeriv (C.V l) i (layerSlice C l θ) =
      ((-Complex.I) • Ki) * C.V l (layerSlice C l θ))
    (hKj : matCoordDeriv (C.V l) j (layerSlice C l θ) =
      ((-Complex.I) • Kj) * C.V l (layerSlice C l θ)) :
    qgt (fullCircuitState C ψ₀) θ ⟨l, i⟩ ⟨l, j⟩ =
      ⟪layerState C ψ₀ θ l, (Matrix.toEuclideanLin (Ki * Kj)) (layerState C ψ₀ θ l)⟫_ℂ -
        ⟪layerState C ψ₀ θ l, (Matrix.toEuclideanLin Ki) (layerState C ψ₀ θ l)⟫_ℂ *
          ⟪layerState C ψ₀ θ l, (Matrix.toEuclideanLin Kj) (layerState C ψ₀ θ l)⟫_ℂ := by
  rw [qgt_apply, inner_coordDeriv_fullCircuitState C ψ₀ hV_diff l i j Ki Kj hKi_herm hKi hKj]
  have hbi := berryConnection_fullCircuitState C ψ₀ hV_diff l i Ki hKi
  have hbj := berryConnection_fullCircuitState C ψ₀ hV_diff l j Kj hKj
  rw [berryConnection_eq] at hbi hbj
  have h1 : ⟪fullCircuitState C ψ₀ θ, coordDeriv (fullCircuitState C ψ₀) ⟨l, j⟩ θ⟫_ℂ =
      (-Complex.I) * ⟪layerState C ψ₀ θ l, (Matrix.toEuclideanLin Kj) (layerState C ψ₀ θ l)⟫_ℂ := by
    rw [← hbj, ← mul_assoc]
    simp
  have h2 : ⟪coordDeriv (fullCircuitState C ψ₀) ⟨l, i⟩ θ, fullCircuitState C ψ₀ θ⟫_ℂ =
      Complex.I * ⟪layerState C ψ₀ θ l, (Matrix.toEuclideanLin Ki) (layerState C ψ₀ θ l)⟫_ℂ := by
    rw [← inner_conj_symm]
    have hi_val : ⟪fullCircuitState C ψ₀ θ, coordDeriv (fullCircuitState C ψ₀) ⟨l, i⟩ θ⟫_ℂ =
        (-Complex.I) *
          ⟪layerState C ψ₀ θ l, (Matrix.toEuclideanLin Ki) (layerState C ψ₀ θ l)⟫_ℂ := by
      rw [← hbi, ← mul_assoc]; simp
    rw [hi_val, map_mul, map_neg, Complex.conj_I, neg_neg]
    have him := inner_hermitian_im_eq_zero hKi_herm (layerState C ψ₀ θ l)
    have hconj : (starRingEnd ℂ)
        ⟪layerState C ψ₀ θ l, (Matrix.toEuclideanLin Ki) (layerState C ψ₀ θ l)⟫_ℂ =
        ⟪layerState C ψ₀ θ l, (Matrix.toEuclideanLin Ki) (layerState C ψ₀ θ l)⟫_ℂ := by
      apply Complex.ext
      · exact Complex.conj_re _
      · rw [Complex.conj_im, him, neg_zero]
    rw [hconj]
  rw [h1, h2]
  have hI : Complex.I * (-Complex.I) = 1 := by simp [Complex.I_mul_I]
  linear_combination
    -⟪layerState C ψ₀ θ l, (Matrix.toEuclideanLin Ki) (layerState C ψ₀ θ l)⟫_ℂ *
      ⟪layerState C ψ₀ θ l, (Matrix.toEuclideanLin Kj) (layerState C ψ₀ θ l)⟫_ℂ * hI

/-- Section 2.5, Eq. (28): when the Hermitian layer generators `K_i, K_j` commute
(`[K_i, K_j] = 0`), `K_i K_j` is Hermitian, so the `l`-th block of the QGT is purely real and
coincides with the `l`-th block of the Fubini-Study metric tensor:
`g^{(l)}_{ij} = Re[G^{(l)}_{ij}] = G^{(l)}_{ij}`. -/
theorem fubiniStudyMetric_layer_block_eq_qgt (C : LayeredCircuit ι L) (ψ₀ : EuclideanSpace ℂ ι)
    {θ : EuclideanSpace ℝ (LayerParam C.layerDim)}
    (hV_diff : ∀ k : Fin L, ∀ r s : ι,
      DifferentiableAt ℝ (fun φ ↦ C.V k φ r s) (layerSlice C k θ))
    (l : Fin L) (i j : Fin (C.layerDim l)) (Ki Kj : Matrix ι ι ℂ)
    (hKi_herm : Ki.IsHermitian) (hKj_herm : Kj.IsHermitian) (hcomm : Ki * Kj = Kj * Ki)
    (hKi : matCoordDeriv (C.V l) i (layerSlice C l θ) =
      ((-Complex.I) • Ki) * C.V l (layerSlice C l θ))
    (hKj : matCoordDeriv (C.V l) j (layerSlice C l θ) =
      ((-Complex.I) • Kj) * C.V l (layerSlice C l θ)) :
    ((fubiniStudyMetric (fullCircuitState C ψ₀) θ ⟨l, i⟩ ⟨l, j⟩ : ℝ) : ℂ) =
      qgt (fullCircuitState C ψ₀) θ ⟨l, i⟩ ⟨l, j⟩ := by
  have hprod_herm : (Ki * Kj).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hKi_herm.eq, hKj_herm.eq, ← hcomm]
  rw [fubiniStudyMetric_apply, qgt_layer_block C ψ₀ hV_diff l i j Ki Kj hKi_herm hKi hKj]
  have h1 := inner_hermitian_im_eq_zero hprod_herm (layerState C ψ₀ θ l)
  have h2 := inner_hermitian_im_eq_zero hKi_herm (layerState C ψ₀ θ l)
  have h3 := inner_hermitian_im_eq_zero hKj_herm (layerState C ψ₀ θ l)
  apply Complex.ext
  · exact Complex.ofReal_re _
  · rw [Complex.ofReal_im, Complex.sub_im, Complex.mul_im, h1, h2, h3]
    ring

/-- Section 3, step 3b: diagonal entry of the Fubini-Study metric tensor equals the
quantum variance `g^{(l)}_{ii} = ⟨ψ_l | K_i² | ψ_l⟩ - ⟨ψ_l | K_i | ψ_l⟩²`. -/
theorem fubiniStudyMetric_layer_diag (C : LayeredCircuit ι L) (ψ₀ : EuclideanSpace ℂ ι)
    {θ : EuclideanSpace ℝ (LayerParam C.layerDim)}
    (hV_diff : ∀ k : Fin L, ∀ r s : ι,
      DifferentiableAt ℝ (fun φ ↦ C.V k φ r s) (layerSlice C k θ))
    (l : Fin L) (i : Fin (C.layerDim l)) (Ki : Matrix ι ι ℂ)
    (hKi_herm : Ki.IsHermitian)
    (hKi : matCoordDeriv (C.V l) i (layerSlice C l θ) =
      ((-Complex.I) • Ki) * C.V l (layerSlice C l θ)) :
    fubiniStudyMetric (fullCircuitState C ψ₀) θ ⟨l, i⟩ ⟨l, i⟩ =
      (⟪layerState C ψ₀ θ l, (Matrix.toEuclideanLin (Ki * Ki)) (layerState C ψ₀ θ l)⟫_ℂ).re -
        ((⟪layerState C ψ₀ θ l, (Matrix.toEuclideanLin Ki) (layerState C ψ₀ θ l)⟫_ℂ).re) ^ 2 := by
  rw [fubiniStudyMetric_apply, qgt_layer_block C ψ₀ hV_diff l i i Ki Ki hKi_herm hKi hKi]
  have him := inner_hermitian_im_eq_zero hKi_herm (layerState C ψ₀ θ l)
  simp [Complex.sub_re, Complex.mul_re, him, sq]

/-- Block-diagonal projection of a matrix indexed by `LayerParam m` (§2.5, Eq. (18)):
keeps entries within the same layer `p.1 = q.1` and zeros out cross-layer blocks. -/
def blockDiagMatrix {m : Fin L → ℕ} {R : Type*} [Zero R]
    (M : Matrix (LayerParam m) (LayerParam m) R) :
    Matrix (LayerParam m) (LayerParam m) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then M p q else 0

/-- Entry formula for `blockDiagMatrix`. -/
theorem blockDiagMatrix_apply {m : Fin L → ℕ} {R : Type*} [Zero R]
    (M : Matrix (LayerParam m) (LayerParam m) R) (p q : LayerParam m) :
    blockDiagMatrix M p q = if p.1 = q.1 then M p q else 0 := by
  rfl

/-- Positive semidefiniteness is preserved by the layer block-diagonal approximation
(§2.5, Eq. (18)). -/
theorem blockDiagMatrix_posSemidef {m : Fin L → ℕ}
    {M : Matrix (LayerParam m) (LayerParam m) ℝ} (hM : M.PosSemidef) :
    (blockDiagMatrix M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext p q
    simp only [Matrix.conjTranspose_apply, blockDiagMatrix_apply, star_trivial]
    split_ifs with h1 h2 h2
    · have hH := congrArg (fun N : Matrix _ _ ℝ ↦ N p q) hM.isHermitian.eq
      simpa only [Matrix.conjTranspose_apply, star_trivial] using hH
    · exact (h2 h1.symm).elim
    · exact (h1 h2.symm).elim
    · rfl
  · have hquad : dotProduct (star v) ((blockDiagMatrix M).mulVec v) =
        ∑ l : Fin L,
          dotProduct (star (fun p : LayerParam m ↦ if p.1 = l then v p else 0))
            (M.mulVec (fun p : LayerParam m ↦ if p.1 = l then v p else 0)) := by
      simp only [dotProduct, Matrix.mulVec, blockDiagMatrix_apply, star_trivial]
      have hlhs : ∀ p : LayerParam m,
          v p * ∑ q : LayerParam m, (if p.1 = q.1 then M p q else 0) * v q =
          ∑ l : Fin L, (if p.1 = l then v p else 0) *
            ∑ q : LayerParam m, M p q * (if q.1 = l then v q else 0) := fun p ↦ by
        rw [Finset.sum_eq_single p.1]
        · simp only [↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          split_ifs with h1 h2 h2
          · rfl
          · exact (h2 h1.symm).elim
          · exact (h1 h2.symm).elim
          · rw [zero_mul, mul_zero]
        · intro l _ hlp
          simp [Ne.symm hlp]
        · intro h; exact (h (Finset.mem_univ p.1)).elim
      simp_rw [hlhs]
      exact Finset.sum_comm
    rw [hquad]
    exact Finset.sum_nonneg fun l _ ↦ (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 _

/-- Positive semidefiniteness of the diagonal approximation `diag(g)` (§3, step 3b). -/
theorem diagMatrix_posSemidef {P : Type*} [DecidableEq P]
    {M : Matrix P P ℝ} (hM : M.PosSemidef) :
    (Matrix.diagonal fun p ↦ M p p).PosSemidef :=
  Matrix.PosSemidef.diagonal fun _ ↦ hM.diag_nonneg

end LayeredCircuits

end Papers.arxiv_1909_02108
