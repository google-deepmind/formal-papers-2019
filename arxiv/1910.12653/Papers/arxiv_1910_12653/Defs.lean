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

public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Core Definitions for Zander–Beyerer (arXiv:1910.12653v2)

Formalizes the foundational optical and matrix-analytic definitions of *The Mueller matrix cone
and its application to filtering* (`arXiv:1910.12653v2`):

- **Pauli basis**: `pauliBasis` built directly on `1` and `TauCeti.pauli`.
- **Stokes vectors & cone**: `stokesCone`, `stokesOfJones`, `SatisfiesStokesCriterion`.
- **Mueller–Jones & Mueller matrices**: `muellerOfJones`, `IsNonDepolarising`,
  `IsMuellerMatrix`, `muellerCone`, `normalizedMuellerSet`.
- **Canonical Cloude transform**: `cloudeTransformC`, `cloudeTransform`, `cloudeTransformHerm`,
  matching the corrected linear equations (1)–(4) of `pmetemplate03.tex`, together with the
  literal verbatim printed map `paperEquationsMap` (used in `ErrataCounterexamples`).
-/

noncomputable section

namespace Papers.arxiv_1910_12653

public section

open Matrix Complex
open scoped ComplexConjugate ComplexOrder

/-! ### 1. Pauli Basis for `M₂(ℂ)` -/

/-- The four Hermitian Pauli matrices `σ₀ = I, σ₁, σ₂, σ₃` built on `TauCeti.pauli`. -/
def pauliBasis : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => TauCeti.pauli (Pi.single 0 1)
  | 2 => TauCeti.pauli (Pi.single 1 1)
  | 3 => TauCeti.pauli (Pi.single 2 1)

@[simp]
theorem pauliBasis_zero : pauliBasis 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

@[simp]
theorem pauliBasis_one : pauliBasis 1 = !![(0 : ℂ), 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliBasis, TauCeti.pauli_apply]

@[simp]
theorem pauliBasis_two : pauliBasis 2 = !![(0 : ℂ), -I; I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliBasis, TauCeti.pauli_apply]

@[simp]
theorem pauliBasis_three : pauliBasis 3 = !![(1 : ℂ), 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliBasis, TauCeti.pauli_apply]

theorem isHermitian_pauliBasis (i : Fin 4) : (pauliBasis i).IsHermitian := by
  fin_cases i
  · exact isHermitian_one
  · exact TauCeti.isHermitian_pauli _
  · exact TauCeti.isHermitian_pauli _
  · exact TauCeti.isHermitian_pauli _

@[simp]
theorem conjTranspose_pauliBasis (i : Fin 4) : (pauliBasis i)ᴴ = pauliBasis i :=
  (isHermitian_pauliBasis i).eq

theorem trace_pauliBasis_mul_pauliBasis (i j : Fin 4) :
    (pauliBasis i * pauliBasis j).trace = if i = j then (2 : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [pauliBasis_one, pauliBasis_two, pauliBasis_three, Matrix.trace_fin_two] <;> norm_num

/-! ### 2. Stokes Vectors, Stokes Criterion, Mueller–Jones Matrices, and Mueller Cone -/

/-- The physical forward light cone of Stokes vectors `s ∈ ℝ⁴`: `0 ≤ s₀` and
`s₁² + s₂² + s₃² ≤ s₀²`. -/
def stokesCone : Set (Fin 4 → ℝ) :=
  {s : Fin 4 → ℝ | 0 ≤ s 0 ∧ s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2 ≤ s 0 ^ 2}

theorem mem_stokesCone_iff {s : Fin 4 → ℝ} :
    s ∈ stokesCone ↔ 0 ≤ s 0 ∧ s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2 ≤ s 0 ^ 2 := by
  rfl

/-- The Stokes vector associated to a complex Jones vector `e ∈ ℂ²`:
`s_i(e) = Re (eᴴ σ_i e)`. -/
def stokesOfJones (e : Fin 2 → ℂ) : Fin 4 → ℝ :=
  fun i ↦ (star e ⬝ᵥ pauliBasis i *ᵥ e).re

theorem stokesOfJones_apply (e : Fin 2 → ℂ) (i : Fin 4) :
    stokesOfJones e i = (star e ⬝ᵥ pauliBasis i *ᵥ e).re := by
  rfl

/-- The Stokes criterion for a real `4 × 4` matrix `M`: `M` maps `stokesCone` into `stokesCone`. -/
def SatisfiesStokesCriterion (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ s ∈ stokesCone, M *ᵥ s ∈ stokesCone

theorem satisfiesStokesCriterion_iff {M : Matrix (Fin 4) (Fin 4) ℝ} :
    SatisfiesStokesCriterion M ↔ ∀ s ∈ stokesCone, M *ᵥ s ∈ stokesCone := by
  rfl

/-- The non-depolarising (Mueller–Jones) matrix associated to a Jones matrix `J ∈ M₂(ℂ)`:
`M(J)_{ij} = (1 / 2) Re Tr (σ_i J σ_j Jᴴ)`. -/
def muellerOfJones (J : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ ((1 / 2 : ℂ) * (pauliBasis i * J * pauliBasis j * Jᴴ).trace).re

@[simp]
theorem muellerOfJones_apply (J : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 4) :
    muellerOfJones J i j = ((1 / 2 : ℂ) * (pauliBasis i * J * pauliBasis j * Jᴴ).trace).re := by
  rfl

/-- A real `4 × 4` matrix is non-depolarising (a Mueller–Jones / Stokes–Mueller matrix) if it is
realized by a single Jones matrix `J ∈ M₂(ℂ)`. -/
def IsNonDepolarising (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ J : Matrix (Fin 2) (Fin 2) ℂ, M = muellerOfJones J

theorem isNonDepolarising_iff {M : Matrix (Fin 4) (Fin 4) ℝ} :
    IsNonDepolarising M ↔ ∃ J : Matrix (Fin 2) (Fin 2) ℂ, M = muellerOfJones J := by
  rfl

/-- A real `4 × 4` matrix is a physical Mueller matrix if it is a finite ensemble sum of
non-depolarising Mueller–Jones matrices (parallel combination of pure optical media). -/
def IsMuellerMatrix (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ (k : ℕ) (J : Fin k → Matrix (Fin 2) (Fin 2) ℂ), M = ∑ r : Fin k, muellerOfJones (J r)

theorem isMuellerMatrix_iff {M : Matrix (Fin 4) (Fin 4) ℝ} :
    IsMuellerMatrix M ↔
      ∃ (k : ℕ) (J : Fin k → Matrix (Fin 2) (Fin 2) ℂ), M = ∑ r : Fin k, muellerOfJones (J r) := by
  rfl

/-- The cone of all physical `4 × 4` Mueller matrices. -/
def muellerCone : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {M | IsMuellerMatrix M}

@[simp]
theorem mem_muellerCone_iff {M : Matrix (Fin 4) (Fin 4) ℝ} :
    M ∈ muellerCone ↔ IsMuellerMatrix M := by
  rfl

/-- Normalized Mueller matrices with upper-left entry `m₀₀ = 1`. -/
def normalizedMuellerSet : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {M | IsMuellerMatrix M ∧ M 0 0 = 1}

@[simp]
theorem mem_normalizedMuellerSet_iff {M : Matrix (Fin 4) (Fin 4) ℝ} :
    M ∈ normalizedMuellerSet ↔ IsMuellerMatrix M ∧ M 0 0 = 1 := by
  rfl

/-! ### 3. Canonical Cloude Transform `T` and Literal Paper Equations Map -/

/-- The complex-linear Cloude transform `T : M₄(ℂ) →ₗ[ℂ] M₄(ℂ)`:
`T(M)_{ab} = (1/4) ∑_{i,j} M_{ij} Tr(σ_a σ_i σ_b σ_j)`.
This implements Equations (1)–(4) of `arXiv:1910.12653v2` with the missing `I` factors and
cyclic `(1, 3)` sign/indices corrected. -/
def cloudeTransformC : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun M := Matrix.of fun a b ↦
    (1 / 4 : ℂ) * ∑ i : Fin 4, ∑ j : Fin 4,
      M i j * (pauliBasis a * pauliBasis i * pauliBasis b * pauliBasis j).trace
  map_add' M N := by
    ext a b
    simp only [Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c M := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, mul_assoc, mul_left_comm c]

theorem cloudeTransformC_apply (M : Matrix (Fin 4) (Fin 4) ℂ) (a b : Fin 4) :
    cloudeTransformC M a b =
      (1 / 4 : ℂ) * ∑ i : Fin 4, ∑ j : Fin 4,
        M i j * (pauliBasis a * pauliBasis i * pauliBasis b * pauliBasis j).trace := by
  rfl

/-- Real-linear Cloude transform sending `M : M₄(ℝ)` to the complex matrix `T(M) : M₄(ℂ)`. -/
def cloudeTransform : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun M := cloudeTransformC (M.map Complex.ofReal)
  map_add' M N := by
    have h : (M + N).map Complex.ofReal = M.map Complex.ofReal + N.map Complex.ofReal := by
      ext i j; simp
    rw [h, map_add]
  map_smul' c M := by
    have h : (c • M).map Complex.ofReal = (c : ℂ) • M.map Complex.ofReal := by
      ext i j; simp
    rw [h, cloudeTransformC.map_smul]
    rfl

theorem cloudeTransform_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4) :
    cloudeTransform M a b = cloudeTransformC (M.map Complex.ofReal) a b := by
  rfl

theorem isHermitian_cloudeTransform (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (cloudeTransform M).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, cloudeTransform_apply, cloudeTransformC_apply,
    Matrix.map_apply, star_def, map_mul, map_div₀, map_one, map_ofNat, map_sum,
    Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have htr : star (pauliBasis b * pauliBasis i * pauliBasis a * pauliBasis j).trace =
      (pauliBasis a * pauliBasis i * pauliBasis b * pauliBasis j).trace := by
    rw [← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, conjTranspose_pauliBasis, mul_assoc]
    rw [Matrix.trace_mul_comm (pauliBasis j) _]
    simp only [mul_assoc]
  exact htr

/-- The Cloude transform viewed into the canonical real Frobenius Hilbert space
`Matrix.HermFrobenius (Fin 4)` of `4 × 4` Hermitian complex matrices. -/
def cloudeTransformHerm : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] Matrix.HermFrobenius (Fin 4) where
  toFun M :=
    Matrix.HermFrobenius.ofIsHermitian (cloudeTransform M) (isHermitian_cloudeTransform M)
  map_add' M N := by
    apply Matrix.HermFrobenius.toMatrix_injective
    simp [Matrix.HermFrobenius.toMatrix_ofIsHermitian, map_add]
  map_smul' c M := by
    apply Matrix.HermFrobenius.toMatrix_injective
    simp [Matrix.HermFrobenius.toMatrix_ofIsHermitian, map_smul]

@[simp]
theorem toMatrix_cloudeTransformHerm (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (cloudeTransformHerm M).toMatrix = cloudeTransform M := by
  simp only [cloudeTransformHerm, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.HermFrobenius.toMatrix_ofIsHermitian]

/-- Literal verbatim transcription of Equations (1)–(4) from `pmetemplate03.tex` (L137–174),
including the omitted imaginary unit `I` on `m₀₃, m₀₁, m₀₂` in the last two equations of each
block and the flipped imaginary signs in Equation (4). Exposed for errata witness verification. -/
def paperEquationsMap (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let m : Fin 4 → Fin 4 → ℂ := fun i j ↦ (M i j : ℂ)
  Matrix.of fun a b ↦ (1 / 2 : ℂ) * match a, b with
    | 0, 0 => m 0 0 + m 1 1 + m 2 2 + m 3 3
    | 1, 1 => m 0 0 + m 1 1 - m 2 2 - m 3 3
    | 2, 2 => m 0 0 - m 1 1 + m 2 2 - m 3 3
    | 3, 3 => m 0 0 - m 1 1 - m 2 2 + m 3 3
    | 0, 3 => m 0 3 + m 3 0 - I * m 1 2 + I * m 2 1
    | 3, 0 => m 0 3 + m 3 0 + I * m 1 2 - I * m 2 1
    | 1, 2 => m 0 3 - I * m 3 0 + m 1 2 + m 2 1
    | 2, 1 => -m 0 3 + I * m 3 0 + m 1 2 + m 2 1
    | 0, 1 => m 0 1 + m 1 0 - I * m 2 3 + I * m 3 2
    | 1, 0 => m 0 1 + m 1 0 + I * m 2 3 - I * m 3 2
    | 2, 3 => m 0 1 - I * m 1 0 + m 2 3 + m 3 2
    | 3, 2 => -m 0 1 + I * m 1 0 + m 2 3 + m 3 2
    | 0, 2 => m 0 2 + m 2 0 - I * m 1 3 + I * m 3 1
    | 2, 0 => m 0 2 + m 2 0 + I * m 1 3 - I * m 3 1
    | 1, 3 => m 0 2 - I * m 2 0 + m 1 3 + m 3 1
    | 3, 1 => -m 0 2 + I * m 2 0 + m 1 3 + m 3 1

theorem paperEquationsMap_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4) :
    paperEquationsMap M a b =
      (1 / 2 : ℂ) * match a, b with
        | 0, 0 => (M 0 0 : ℂ) + M 1 1 + M 2 2 + M 3 3
        | 1, 1 => (M 0 0 : ℂ) + M 1 1 - M 2 2 - M 3 3
        | 2, 2 => (M 0 0 : ℂ) - M 1 1 + M 2 2 - M 3 3
        | 3, 3 => (M 0 0 : ℂ) - M 1 1 - M 2 2 + M 3 3
        | 0, 3 => (M 0 3 : ℂ) + M 3 0 - I * M 1 2 + I * M 2 1
        | 3, 0 => (M 0 3 : ℂ) + M 3 0 + I * M 1 2 - I * M 2 1
        | 1, 2 => (M 0 3 : ℂ) - I * M 3 0 + M 1 2 + M 2 1
        | 2, 1 => -(M 0 3 : ℂ) + I * M 3 0 + M 1 2 + M 2 1
        | 0, 1 => (M 0 1 : ℂ) + M 1 0 - I * M 2 3 + I * M 3 2
        | 1, 0 => (M 0 1 : ℂ) + M 1 0 + I * M 2 3 - I * M 3 2
        | 2, 3 => (M 0 1 : ℂ) - I * M 1 0 + M 2 3 + M 3 2
        | 3, 2 => -(M 0 1 : ℂ) + I * M 1 0 + M 2 3 + M 3 2
        | 0, 2 => (M 0 2 : ℂ) + M 2 0 - I * M 1 3 + I * M 3 1
        | 2, 0 => (M 0 2 : ℂ) + M 2 0 + I * M 1 3 - I * M 3 1
        | 1, 3 => (M 0 2 : ℂ) - I * M 2 0 + M 1 3 + M 3 1
        | 3, 1 => -(M 0 2 : ℂ) + I * M 2 0 + M 1 3 + M 3 1 := by
  rfl

end

end Papers.arxiv_1910_12653

end
