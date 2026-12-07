module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nigel Bean, Giang T. Nguyen, Malgorzata M.
   O'Reilly, Vikram Sunkara, "A discontinuous Galerkin method for approximating the stationary
   distribution of stochastic fluid-fluid processes", arXiv:1901.10635,
   https://arxiv.org/abs/1901.10635. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_10635.FluidFluidPrelims
public import Papers.arxiv_1901_10635.UpwindWeakForm

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discontinuous Galerkin Approximation of the Fluid-Fluid Operators

Formalizes the finite-dimensional matrix approximation constructed at the end of Section 3.1 of
Bean, Nguyen, O'Reilly, and Sunkara (`arXiv:1901.10635`, lines 962--1085):
* the single-phase DG generator `𝒬^i = c_i (G + F_i) M⁻¹` (Eq. (31)),
* mesh-to-sign assignments `γ_i^ℓ ⊆ {0, …, K - 2}` partitioning the meshes per phase `i`,
* the approximating operator blocks `ℬ_{ij}^{ℓ m}` (Cases 1--3),
* the diagonal approximating rate-inverse matrices `ℛ_i^ℓ` (Eq. (32)) with canonical quadrature
  rates `ρ_{i,(k,n)} = ∫_{𝒟_k} r_i(x) φ_n^k(x) dx`,
* the discrete Schur-complement matrix `𝒟_{ij}^{ℓ m}(s)`, and
* the discrete algebraic Riccati equation (Eq. (33)) for `ψ(s)`.

## Main declarations

* `MeshSignPartition`: disjoint cover `γ_i^+ ⊔ γ_i^- ⊔ γ_i^0 = Fin (K - 1)` for each phase `i`.
* `dgGeneratorQ`, `dgApproxBlockB`: DG generator `𝒬^i` (Eq. (31)) and three-case approximation
  `ℬ_{ij}^{ℓ m}`.
* `dgRateWeight`, `dgRateInvBlockR`, `dgBlockMatrixOf`: rate approximations `ρ_{i,(k,n)}`,
  diagonal matrix `ℛ_i^ℓ` (Eq. (32)), and phase-block matrix assembly.
* `dgSchurD`, `dgSchurDRect`, `satisfiesDiscreteRiccati`, `satisfiesDiscreteRiccatiRect`:
  discrete Schur complement `𝒟(s)` and Riccati equation (Eq. (33)).
* `dgApproxBlockB_case1_sum_eq`, `dgApproxBlockB_diag_sum_apply`,
  `dgApproxBlockB_diag_sameSign_eq_zero_of_ne`, `dgSchurD_eq_of_zero_empty`,
  `dgSchurDRect_eq_of_zero_empty`: block-partition identities and simplification of `𝒟^{ℓ m}(s)`
  when `𝒮_0 = ∅`.

## Source correspondence

* `BNOS-030718.tex` (Section 3.1, lines 962--1085):
  - `𝒬^i = c_i (G + F_i) M⁻¹` (Eq. (31), line 965): `dgGeneratorQ`.
  - Mesh index partition `γ_i^ℓ` (line 974): `MeshSignPartition`.
  - Matrix blocks `ℬ_{ij}^{ℓ m}`, Cases 1--3 (lines 1001--1043): `dgApproxBlockB`.
  - Rate inverse matrix `ℛ_i^ℓ` (Eq. (32), lines 1047--1056):
    `dgRateWeight`, `dgRateInvBlockR`.
  - Schur complement `𝒟_{ij}^{ℓ m}(s)` and Riccati equation (Eq. (33),
    lines 1061--1082): `dgSchurD`, `dgSchurDRect`, `satisfiesDiscreteRiccati`,
    `satisfiesDiscreteRiccatiRect`.

## Formalization notes

See `README.md` (`## Formalization Notes`) regarding the Case 2 index typo `γ_j^m` for `γ_i^m`
(lines 1023--1024) and the discrepancy between the literal Section 3.1 Case 3 diagonal-block
formula (line 1041, implemented in `dgApproxBlockB`) and the printed Section 3.2 matrix
`ℬ_{11}^{--}` (line 1357).
-/

public section

namespace Papers.arxiv_1901_10635

open MeasureTheory

/-- Disjoint partition of the mesh index set `Fin (K - 1)` into `γ_i^+`, `γ_i^-`, `γ_i^0`
for each phase `i ∈ ι`, given by assigning every mesh `k` a unique rate sign `signOf i k`. -/
structure MeshSignPartition (ι : Type*) (K : ℕ) where
  /-- Rate sign `ℓ ∈ {+, -, 0}` assigned to mesh `k` in phase `i`. -/
  signOf : ι → Fin (K - 1) → RateSign

namespace MeshSignPartition

variable {ι : Type*} {K : ℕ} (P : MeshSignPartition ι K)

/-- Index set `γ_i^ℓ = {k : Fin (K - 1) | P.signOf i k = ℓ}` of meshes in region `ℱ_i^ℓ`. -/
def meshSet (i : ι) (ℓ : RateSign) : Set (Fin (K - 1)) :=
  {k | P.signOf i k = ℓ}

@[simp]
theorem mem_meshSet_iff {i : ι} {ℓ : RateSign} {k : Fin (K - 1)} :
    k ∈ P.meshSet i ℓ ↔ P.signOf i k = ℓ :=
  Iff.rfl

/-- Disjointness `γ_i^ℓ ∩ γ_i^m = ∅` whenever `ℓ ≠ m`. -/
theorem disjoint_meshSet {i : ι} {ℓ m : RateSign} (hlm : ℓ ≠ m) :
    Disjoint (P.meshSet i ℓ) (P.meshSet i m) := by
  rw [Set.disjoint_left]
  intro k hk1 hk2
  exact hlm (hk1.symm.trans hk2)

/-- Exhaustiveness `γ_i^+ ∪ γ_i^- ∪ γ_i^0 = Set.univ`. -/
theorem union_meshSet_eq_univ (i : ι) :
    P.meshSet i .pos ∪ P.meshSet i .neg ∪ P.meshSet i .zero = Set.univ := by
  ext k
  simp only [Set.mem_union, mem_meshSet_iff, Set.mem_univ, iff_true]
  rcases RateSign.eq_pos_or_neg_or_zero (P.signOf i k) with h | h | h <;> simp [h]

end MeshSignPartition

section Helpers

/-- Finite set of all three `RateSign` values `{.pos, .neg, .zero}` for sign-block summation. -/
@[expose] def rateSignFinset : Finset RateSign := {.pos, .neg, .zero}

private theorem sum_rateSign {M : Type*} [AddCommMonoid M] (f : RateSign → M) :
    (∑ s ∈ rateSignFinset, f s) = f .pos + f .neg + f .zero := by
  simp [rateSignFinset, add_assoc]

end Helpers

section DGMatrixOperators

variable {ι : Type*}
variable {K : ℕ} {S : MeshStencil K} (B : DGBasis S)

/-- Discontinuous Galerkin infinitesimal operator `𝒬^i = c_i (G + F_i) M⁻¹` for phase `i`
(Section 3.1, Eq. (31), line 965). Here `M_inv` represents `M⁻¹`, and the derivative matrix
enters as `stiffMat` (allowing either `G` directly as written in Eq. (31) or `(stiffMatrix B)ᵀ`
from the weak-form integration by parts). -/
noncomputable def dgGeneratorQ (c : ι → ℝ)
    (stiffMat M_inv : Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) ℝ)
    (i : ι) : Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) ℝ :=
  c i • ((stiffMat + fluxMatrix B (c i)) * M_inv)

/-- Discontinuous Galerkin approximation matrix `ℬ_{ij}^{ℓ m}` (Section 3.1, Cases 1--3,
lines 1001--1043) of the operator `𝔹_{ij}^{ℓ m}`:
* Case 1 (`i ≠ j`): block-diagonal `T_{ij} I_{N_k}` on meshes `k ∈ γ_i^ℓ ∩ γ_j^m`.
* Case 2 (`i = j, ℓ ≠ m`): inter-mesh drift sub-blocks `𝒬^i_{k, k+1}` (for `c_i > 0` with
  `k ∈ γ_i^ℓ, k + 1 ∈ γ_i^m`) and `𝒬^i_{k, k-1}` (for `c_i < 0` with `k ∈ γ_i^ℓ, k - 1 ∈ γ_i^m`).
* Case 3 (`i = j, ℓ = m`): literal Section 3.1 diagonal sub-blocks `T_{ii} I_{N_k} + 𝒬^i_{kk}`
  on meshes `k ∈ γ_i^ℓ` (line 1041; note that the printed Section 3.2 matrix `ℬ_{11}^{--}` on
  line 1357 additionally includes intra-region off-diagonal drift `𝒬^1_{3,4}`—see `README.md`,
  `## Formalization Notes`). -/
noncomputable def dgApproxBlockB [Fintype ι] [DecidableEq ι]
    (M : FluidFluidModel ι) (P : MeshSignPartition ι K)
    (stiffMat M_inv : Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) ℝ)
    (i j : ι) (ℓ m : RateSign) :
    Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) ℝ :=
  let Q := dgGeneratorQ B M.driftX stiffMat M_inv i
  Matrix.of fun a b ↦
    if i ≠ j then
      if a = b ∧ P.signOf i a.1 = ℓ ∧ P.signOf j a.1 = m then M.generator i j else 0
    else if ℓ ≠ m then
      if 0 < M.driftX i then
        if a.1.1 + 1 = b.1.1 ∧ P.signOf i a.1 = ℓ ∧ P.signOf i b.1 = m then Q a b else 0
      else if M.driftX i < 0 then
        if a.1.1 = b.1.1 + 1 ∧ P.signOf i a.1 = ℓ ∧ P.signOf i b.1 = m then Q a b else 0
      else
        0
    else
      if a.1 = b.1 ∧ P.signOf i a.1 = ℓ then
        (if a = b then M.generator i i else 0) + Q a b
      else
        0

/-- Quadrature approximation `ρ_{i,(k,n)} = ∫_{𝒟_k} r_i(x) φ_n^k(x) dx` of the second-fluid rate
`r_i` against basis function `φ_n^k` (line 1055). -/
noncomputable def dgRateWeight (r : ι → ℝ → ℝ) (i : ι) (k : Fin (K - 1))
    (n : Fin (B.numBasis k)) : ℝ :=
  ∫ x in S.leftNode k..S.rightNode k, r i x * B.basis k n x

/-- Diagonal rate-inverse approximation matrix `ℛ_i^ℓ` (Eq. (32), `eqn:DG-R`,
`BNOS-030718.tex:1047-1050`) with diagonal entries `|ρ_{i,(k,n)}|⁻¹` on meshes `k ∈ γ_i^ℓ` and
`0` elsewhere. -/
noncomputable def dgRateInvBlockR (P : MeshSignPartition ι K)
    (ρ : ι → BasisIdx B.numBasis → ℝ) (i : ι) (ℓ : RateSign) :
    Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) ℝ :=
  Matrix.diagonal fun a ↦ if P.signOf i a.1 = ℓ then |ρ i a|⁻¹ else 0

/-- Assemble a phase-by-phase operator matrix block `A^{ℓ m} = [A_{ij}^{ℓ m}]_{i, j}` as a single
matrix over `ι × BasisIdx B.numBasis`, masked to phases `(i, j)` in active phase subsets
`S_ℓ × S_m` (or all of `ι` when working with full `|𝒮|`-padded blocks). -/
def dgBlockMatrixOf {R : Type*}
    (A : ι → ι → Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) R) :
    Matrix (ι × BasisIdx B.numBasis) (ι × BasisIdx B.numBasis) R :=
  Matrix.of fun p q ↦ A p.1 q.1 p.2 q.2

@[simp]
theorem dgBlockMatrixOf_apply {R : Type*}
    (A : ι → ι → Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) R)
    (i j : ι) (a b : BasisIdx B.numBasis) :
    dgBlockMatrixOf B A (i, a) (j, b) = A i j a b := by
  simp only [dgBlockMatrixOf, Matrix.of_apply]

/-- Block-diagonal phase assembly `diag(A_i)_{i ∈ ι}` (such as `ℛ^ℓ`). -/
def dgPhaseDiag {R : Type*} [Zero R] [DecidableEq ι]
    (A : ι → Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) R) :
    Matrix (ι × BasisIdx B.numBasis) (ι × BasisIdx B.numBasis) R :=
  dgBlockMatrixOf B fun i j ↦ if i = j then A i else 0

/-- Complex cast of a real matrix for Schur-complement spectral calculations at `s ∈ ℂ`. -/
def matrixToComplex {m n : Type*} (A : Matrix m n ℝ) : Matrix m n ℂ :=
  A.map (fun x : ℝ ↦ (x : ℂ))

/-- Rectangular discrete Schur-complement matrix
`𝒟^{ℓ m}(s) = ℛ^ℓ (ℬ^{ℓ m} - s I_{ℓ m} + ℬ^{ℓ 0}(s I - ℬ^{00})⁻¹ ℬ^{0 m})`
for `ℓ, m ∈ {+, -}` and `s ∈ ℂ` (`BNOS-030718.tex:1061-1066`), supporting distinct block sizes
`N × |𝒮_ℓ|` and `N × |𝒮_m|` and explicit `I_lm` (`1` when `ℓ = m`, `0` when `ℓ ≠ m`). -/
def dgSchurDRect {nL nM n0 : Type*} [Fintype nL] [Fintype n0]
    (R_l : Matrix nL nL ℂ) (B_lm I_lm : Matrix nL nM ℂ)
    (B_l0 : Matrix nL n0 ℂ) (inv_sI_B00 : Matrix n0 n0 ℂ) (B_0m : Matrix n0 nM ℂ)
    (s : ℂ) : Matrix nL nM ℂ :=
  R_l * (B_lm - s • I_lm + B_l0 * inv_sI_B00 * B_0m)

/-- Square-padded discrete Schur-complement matrix
`𝒟^{ℓ m}(s) = ℛ^ℓ (ℬ^{ℓ m} - s I + ℬ^{ℓ 0}(s I - ℬ^{00})⁻¹ ℬ^{0 m})`
for `ℓ, m ∈ {+, -}` and `s ∈ ℂ` (`BNOS-030718.tex:1061-1066`). -/
def dgSchurD {n : Type*} [Fintype n] [DecidableEq n]
    (R_l B_lm B_l0 inv_sI_B00 B_0m : Matrix n n ℂ) (s : ℂ) : Matrix n n ℂ :=
  R_l * (B_lm - s • (1 : Matrix n n ℂ) + B_l0 * inv_sI_B00 * B_0m)

/-- Rectangular discrete algebraic matrix Riccati equation (Eq. (33), `eqn:RiccatiPsi`,
`BNOS-030718.tex:1068-1082`) for the `(N |𝒮_+|) × (N |𝒮_-|)` matrix `ψ(s)`:
`𝒟^{+-}(s) + ψ(s) 𝒟^{-+}(s) ψ(s) + 𝒟^{++}(s) ψ(s) + ψ(s) 𝒟^{--}(s) = 0`. -/
def satisfiesDiscreteRiccatiRect {nPos nNeg : Type*} [Fintype nPos] [Fintype nNeg]
    (D_pp : Matrix nPos nPos ℂ) (D_pm : Matrix nPos nNeg ℂ)
    (D_mp : Matrix nNeg nPos ℂ) (D_mm : Matrix nNeg nNeg ℂ)
    (psi : Matrix nPos nNeg ℂ) : Prop :=
  D_pm + psi * D_mp * psi + D_pp * psi + psi * D_mm = 0

/-- Square-padded discrete algebraic matrix Riccati equation (Eq. (33), `eqn:RiccatiPsi`,
`BNOS-030718.tex:1079-1082`):
`𝒟^{+-}(s) + ψ(s) 𝒟^{-+}(s) ψ(s) + 𝒟^{++}(s) ψ(s) + ψ(s) 𝒟^{--}(s) = 0`. -/
def satisfiesDiscreteRiccati {n : Type*} [Fintype n]
    (D_pp D_pm D_mp D_mm psi : Matrix n n ℂ) : Prop :=
  D_pm + psi * D_mp * psi + D_pp * psi + psi * D_mm = 0

theorem dgGeneratorQ_def (c : ι → ℝ)
    (stiffMat M_inv : Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) ℝ) (i : ι) :
    dgGeneratorQ B c stiffMat M_inv i = c i • ((stiffMat + fluxMatrix B (c i)) * M_inv) := by
  simp only [dgGeneratorQ]

@[simp]
theorem dgGeneratorQ_apply (c : ι → ℝ)
    (stiffMat M_inv : Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) ℝ)
    (i : ι) (a b : BasisIdx B.numBasis) :
    dgGeneratorQ B c stiffMat M_inv i a b =
      c i * ((stiffMat + fluxMatrix B (c i)) * M_inv) a b := by
  simp only [dgGeneratorQ, Matrix.smul_apply, smul_eq_mul]

theorem dgApproxBlockB_apply [Fintype ι] [DecidableEq ι]
    (M : FluidFluidModel ι) (P : MeshSignPartition ι K)
    (stiffMat M_inv : Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) ℝ)
    (i j : ι) (ℓ m : RateSign) (a b : BasisIdx B.numBasis) :
    dgApproxBlockB B M P stiffMat M_inv i j ℓ m a b =
      if i ≠ j then
        if a = b ∧ P.signOf i a.1 = ℓ ∧ P.signOf j a.1 = m then M.generator i j else 0
      else if ℓ ≠ m then
        let Q := dgGeneratorQ B M.driftX stiffMat M_inv i
        if 0 < M.driftX i then
          if a.1.1 + 1 = b.1.1 ∧ P.signOf i a.1 = ℓ ∧ P.signOf i b.1 = m then Q a b else 0
        else if M.driftX i < 0 then
          if a.1.1 = b.1.1 + 1 ∧ P.signOf i a.1 = ℓ ∧ P.signOf i b.1 = m then Q a b else 0
        else
          0
      else
        if a.1 = b.1 ∧ P.signOf i a.1 = ℓ then
          (if a = b then M.generator i i else 0) +
            dgGeneratorQ B M.driftX stiffMat M_inv i a b
        else
          0 := by
  simp only [dgApproxBlockB, Matrix.of_apply]

theorem dgRateWeight_def (r : ι → ℝ → ℝ) (i : ι) (k : Fin (K - 1))
    (n : Fin (B.numBasis k)) :
    dgRateWeight B r i k n = ∫ x in S.leftNode k..S.rightNode k, r i x * B.basis k n x := by
  simp only [dgRateWeight]

@[simp]
theorem dgRateInvBlockR_apply (P : MeshSignPartition ι K)
    (ρ : ι → BasisIdx B.numBasis → ℝ) (i : ι) (ℓ : RateSign) (a b : BasisIdx B.numBasis) :
    dgRateInvBlockR B P ρ i ℓ a b =
      if a = b then (if P.signOf i a.1 = ℓ then |ρ i a|⁻¹ else 0) else 0 := by
  simp only [dgRateInvBlockR, Matrix.diagonal_apply]

@[simp]
theorem matrixToComplex_apply {m n : Type*} (A : Matrix m n ℝ) (i : m) (j : n) :
    matrixToComplex A i j = (A i j : ℂ) := by
  simp only [matrixToComplex, Matrix.map_apply]

/-- Summing Case 1 blocks `∑_{ℓ, m} ℬ_{ij}^{ℓ m}` over all 9 sign pairs `(ℓ, m)` recovers `T_{ij} I`
for `i ≠ j` because `{γ_i^ℓ}` and `{γ_j^m}` partition `Fin (K - 1)`. -/
theorem dgApproxBlockB_case1_sum_eq [Fintype ι] [DecidableEq ι]
    (M : FluidFluidModel ι) (P : MeshSignPartition ι K)
    (stiffMat M_inv : Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) ℝ)
    {i j : ι} (hij : i ≠ j) :
    (∑ ℓ ∈ rateSignFinset, ∑ m ∈ rateSignFinset,
        dgApproxBlockB B M P stiffMat M_inv i j ℓ m) =
      M.generator i j • (1 : Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) ℝ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    dgApproxBlockB_apply B M P stiffMat M_inv, hij, ne_eq, not_false_eq_true, ↓reduceIte]
  by_cases hab : a = b
  · subst hab
    simp only [true_and, ↓reduceIte, mul_one]
    simp_rw [sum_rateSign]
    rcases RateSign.eq_pos_or_neg_or_zero (P.signOf i a.1) with h1 | h1 | h1 <;>
      rcases RateSign.eq_pos_or_neg_or_zero (P.signOf j a.1) with h2 | h2 | h2 <;>
      simp [h1, h2]
  · simp [hab]

/-- Summing the diagonal-phase blocks `∑_{ℓ, m} ℬ_{ii}^{ℓ m}` over all sign pairs `(ℓ, m)`:
* within the same mesh (`a.1 = b.1`), the sum equals `(T_{ii} I + 𝒬^i)_{a, b}`;
* across adjacent meshes in different rate-sign regions (`signOf i a.1 ≠ signOf i b.1`) along
  the drift direction (`c_i > 0` with `a.1 + 1 = b.1` or `c_i < 0` with `a.1 = b.1 + 1`), the sum
  equals `𝒬^i_{a, b} = (T_{ii} I + 𝒬^i)_{a, b}`. -/
theorem dgApproxBlockB_diag_sum_apply [Fintype ι] [DecidableEq ι]
    (M : FluidFluidModel ι) (P : MeshSignPartition ι K)
    (stiffMat M_inv : Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) ℝ)
    (i : ι) (a b : BasisIdx B.numBasis)
    (hstep : a.1 = b.1 ∨
      (P.signOf i a.1 ≠ P.signOf i b.1 ∧
        ((0 < M.driftX i ∧ a.1.1 + 1 = b.1.1) ∨ (M.driftX i < 0 ∧ a.1.1 = b.1.1 + 1)))) :
    (∑ ℓ ∈ rateSignFinset, ∑ m ∈ rateSignFinset,
        dgApproxBlockB B M P stiffMat M_inv i i ℓ m a b) =
      (M.generator i i • (1 : Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) ℝ) +
        dgGeneratorQ B M.driftX stiffMat M_inv i) a b := by
  simp_rw [sum_rateSign]
  rcases hstep with hab | ⟨hsame, ⟨hcpos, hadj⟩ | ⟨hcneg, hadj⟩⟩
  · have hno1 : ¬ (a.1.1 + 1 = b.1.1) := by rw [hab]; omega
    have hno2 : ¬ (a.1.1 = b.1.1 + 1) := by rw [hab]; omega
    rcases RateSign.eq_pos_or_neg_or_zero (P.signOf i b.1) with hs | hs | hs <;>
      simp [dgApproxBlockB, hab, Matrix.one_apply, hs]
  · have hne_mesh : a.1 ≠ b.1 := by intro h; rw [h] at hadj; omega
    have hne_ab : a ≠ b := fun h ↦ hne_mesh (congrArg Sigma.fst h)
    rcases RateSign.eq_pos_or_neg_or_zero (P.signOf i a.1) with hs1 | hs1 | hs1 <;>
      rcases RateSign.eq_pos_or_neg_or_zero (P.signOf i b.1) with hs2 | hs2 | hs2 <;>
      simp_all [dgApproxBlockB]
  · have hne_mesh : a.1 ≠ b.1 := by intro h; rw [h] at hadj; omega
    have hne_ab : a ≠ b := fun h ↦ hne_mesh (congrArg Sigma.fst h)
    have hnpos : ¬ (0 < M.driftX i) := not_lt.mpr (le_of_lt hcneg)
    rcases RateSign.eq_pos_or_neg_or_zero (P.signOf i a.1) with hs1 | hs1 | hs1 <;>
      rcases RateSign.eq_pos_or_neg_or_zero (P.signOf i b.1) with hs2 | hs2 | hs2 <;>
      simp_all [dgApproxBlockB]

/-- When there are no zero-rate blocks (`ℬ^{ℓ 0} = 0` or `ℬ^{0 m} = 0`), the Schur complement
reduces directly to `ℛ^ℓ (ℬ^{ℓ m} - s I)`. -/
theorem dgSchurD_eq_of_zero_empty {n : Type*} [Fintype n] [DecidableEq n]
    (R_l B_lm inv_sI_B00 : Matrix n n ℂ) (s : ℂ) :
    dgSchurD R_l B_lm 0 inv_sI_B00 0 s = R_l * (B_lm - s • (1 : Matrix n n ℂ)) := by
  simp [dgSchurD]

/-- When there are no zero-rate blocks (`ℬ^{ℓ 0} = 0` or `ℬ^{0 m} = 0`), the rectangular Schur
complement reduces directly to `ℛ^ℓ (ℬ^{ℓ m} - s I_{ℓ m})`. -/
theorem dgSchurDRect_eq_of_zero_empty {nL nM n0 : Type*}
    [Fintype nL] [Fintype n0]
    (R_l : Matrix nL nL ℂ) (B_lm I_lm : Matrix nL nM ℂ)
    (inv_sI_B00 : Matrix n0 n0 ℂ) (s : ℂ) :
    dgSchurDRect R_l B_lm I_lm 0 inv_sI_B00 0 s = R_l * (B_lm - s • I_lm) := by
  simp [dgSchurDRect]

/-- On square-padded blocks with `I_{ℓ m} = 1`, `dgSchurDRect` specializes to `dgSchurD`. -/
theorem dgSchurDRect_eq_dgSchurD {n : Type*} [Fintype n] [DecidableEq n]
    (R_l B_lm B_l0 inv_sI_B00 B_0m : Matrix n n ℂ) (s : ℂ) :
    dgSchurDRect R_l B_lm (1 : Matrix n n ℂ) B_l0 inv_sI_B00 B_0m s =
      dgSchurD R_l B_lm B_l0 inv_sI_B00 B_0m s := by
  simp only [dgSchurDRect, dgSchurD]

/-- On square-padded blocks, `satisfiesDiscreteRiccatiRect` reduces to
`satisfiesDiscreteRiccati`. -/
theorem satisfiesDiscreteRiccatiRect_iff_square {n : Type*} [Fintype n]
    (D_pp D_pm D_mp D_mm psi : Matrix n n ℂ) :
    satisfiesDiscreteRiccatiRect D_pp D_pm D_mp D_mm psi ↔
      satisfiesDiscreteRiccati D_pp D_pm D_mp D_mm psi := by
  simp only [satisfiesDiscreteRiccatiRect, satisfiesDiscreteRiccati]

/-- Every block `ℬ_{ii}^{ℓ ℓ}` vanishes off the mesh diagonal `a.1 ≠ b.1`, and vanishes whenever
`P.signOf i a.1 ≠ ℓ`. -/
theorem dgApproxBlockB_diag_sameSign_eq_zero_of_ne [Fintype ι] [DecidableEq ι]
    (M : FluidFluidModel ι)
    (P : MeshSignPartition ι K)
    (stiffMat M_inv : Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) ℝ)
    (i : ι) (ℓ : RateSign) {a b : BasisIdx B.numBasis}
    (h : a.1 ≠ b.1 ∨ P.signOf i a.1 ≠ ℓ) :
    dgApproxBlockB B M P stiffMat M_inv i i ℓ ℓ a b = 0 := by
  rw [dgApproxBlockB_apply B M P stiffMat M_inv]
  rcases h with hne | hsign
  · simp [hne]
  · simp [hsign]

/-- Non-degenerate rectangular (`Fin 2 × Fin 1`) witness showing `dgSchurDRect` evaluates to
nonzero blocks and `satisfiesDiscreteRiccatiRect` is jointly inhabited with `ψ ≠ 0`. -/
theorem dgSchurDRect_riccati_witness :
    let R_p : Matrix (Fin 2) (Fin 2) ℂ := 1
    let R_m : Matrix (Fin 1) (Fin 1) ℂ := 1
    let B_pp : Matrix (Fin 2) (Fin 2) ℂ := (-2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let B_pm : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![3], ![0]]
    let B_mp : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, 0]]
    let B_mm : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![-2]]
    let D_pp := dgSchurDRect R_p B_pp (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (0 : Matrix (Fin 2) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
    let D_pm := dgSchurDRect R_p B_pm (0 : Matrix (Fin 2) (Fin 1) ℂ)
      (0 : Matrix (Fin 2) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
    let D_mp := dgSchurDRect R_m B_mp (0 : Matrix (Fin 1) (Fin 2) ℂ)
      (0 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
    let D_mm := dgSchurDRect R_m B_mm (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (0 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
    let psi : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
    D_pm 0 0 = 3 ∧ psi ≠ 0 ∧ satisfiesDiscreteRiccatiRect D_pp D_pm D_mp D_mm psi := by
  refine ⟨by simp [dgSchurDRect], ?_, ?_⟩
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp at h0
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dgSchurDRect]; norm_num

end DGMatrixOperators

end Papers.arxiv_1901_10635
end
