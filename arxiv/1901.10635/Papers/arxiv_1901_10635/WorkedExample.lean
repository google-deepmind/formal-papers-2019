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

public import Papers.arxiv_1901_10635.DGOperators

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Four-Mesh Example (Section 3.2)

Formalizes the complete worked example of Section 3.2 of Bean, Nguyen, O'Reilly, and Sunkara
(`arXiv:1901.10635`, lines 1086--1365):
* the four-mesh stencil `x_1 = 0 < 1/4 < 5/4 < 9/4 < 11/4` (`0, 0.25, 1.25, 2.25, 2.75`),
* the constant boundary basis functions `φ_1^1 = 1`, `φ_1^4 = 1` and linear interior basis
  functions `φ_1^2(x) = 5/4 - x`, `φ_2^2(x) = x - 1/4`, `φ_1^3(x) = 9/4 - x`,
  `φ_2^3(x) = x - 5/4` (Eqs. (34)--(37), Figure 1),
* exact integral computation of the mass matrix `M`, derivative matrix `G`, mesh-adjustment ratios
  `η_{1,2} = 2`, `η_{2,3} = 1`, `η_{3,4} = 1`, upwind flux matrix `F`, and DG generator `𝒬`,
* exact two-phase block matrix entries `ℬ_{12}^{+-}`, `ℬ_{11}^{+-}`, and `ℬ_{11}^{--}` for the
  coupled two-phase system on `𝒮 = {1, 2}` with `γ_1^+ = γ_2^- = {1, 2}` and
  `γ_1^- = γ_2^+ = {3, 4}`.

## Main declarations

* `exStencil`, `exBasis`: explicit four-mesh `MeshStencil 5` and `DGBasis exStencil`.
* `exMassMatrix6`, `exStiffMatrix6`, `exMassInv6`, `exMassInv`: exact matrices `M`, `G`, `M⁻¹`.
* `exMassMatrix_eq`, `exStiffMatrix_eq`, `exMassMatrix6_mul_inv`, `exMassMatrix_mul_exMassInv`:
  verification of `M`, `G` against the Lebesgue integrals of `exBasis` and `M * M⁻¹ = 1`.
* `exEta_01`, `exEta_12`, `exEta_23`: verification of `η_{1,2} = 2`, `η_{2,3} = 1`,
  `η_{3,4} = 1`.
* `exFluxMatrix6`, `exFluxMatrix_eq`, `exGenQ6`, `exGenQ6_eq`, `exGenQ_eq`: verification of `F`
  and `𝒬` (with exact entry-by-entry comparison against the unnumbered Section 3.2 `𝒬` display,
  lines 1283--1293).
* `exTwoPhaseModel`, `exSignPart`, `exB12_pos_neg_eq`, `exB11_pos_neg_eq`, `exB11_neg_neg_eq`:
  explicit entries of `ℬ_{12}^{+-}`, `ℬ_{11}^{+-}`, and `ℬ_{11}^{--}`.

## Source correspondence

* `BNOS-030718.tex` (Section 3.2, lines 1086--1365):
  - Stencil and basis (Eqs. (34)--(37), Figure 1, lines 1094--1132): `exStencil`, `exBasis`.
  - Mass and derivative matrices `M`, `G` (unnumbered display, lines 1137--1157):
    `exMassMatrix_eq`, `exStiffMatrix_eq`.
  - Ratios `η_{1,2}, η_{2,3}, η_{3,4}` and flux matrix `F` (lines 1173--1278): `exEta_01`,
    `exEta_12`, `exEta_23`, `exFluxMatrix_eq`.
  - Generator `𝒬` (unnumbered display, lines 1283--1294): `exGenQ_eq`.
  - Two-phase blocks `ℬ_{12}^{+-}`, `ℬ_{11}^{+-}`, `ℬ_{11}^{--}` (lines 1296--1362):
    `exB12_pos_neg_eq`, `exB11_pos_neg_eq`, `exB11_neg_neg_eq`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the boundary entry `𝒬_{6,6}` (`-2` vs `0`), the
discrepancy between literal Section 3.1 Case 3 (line 1041) and printed Section 3.2 `ℬ_{11}^{--}`
(lines 1340--1360) at 0-indexed `(4, 5)` and `(5, 5)`, and the line 1217 index typo `φ_2^1(x_2)`.
-/

public section

namespace Papers.arxiv_1901_10635

open MeasureTheory

/-- Nodal points `![0, 1/4, 5/4, 9/4, 11/4]` for the Section 3.2 four-mesh example. -/
noncomputable def exNodes : Fin 5 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1 / 4
  | ⟨2, _⟩ => 5 / 4
  | ⟨3, _⟩ => 9 / 4
  | ⟨4, _⟩ => 11 / 4

theorem strictMono_exNodes : StrictMono exNodes := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [exNodes] <;> norm_num

/-- Four-mesh `MeshStencil 5` on `[0, 11/4]`. -/
noncomputable def exStencil : MeshStencil 5 where
  two_le := by decide
  nodes := exNodes
  strictMono := strictMono_exNodes
  nodes_zero := rfl

/-- Local basis counts `(N_1, N_2, N_3, N_4) = (1, 2, 2, 1)`. -/
@[expose] def exNumBasis : Fin 4 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 1

/-- Raw linear formula for `φ_n^k` on the four-mesh stencil before restricting to `𝒟_k`. -/
noncomputable def exBasisRaw (k : Fin 4) (n : Fin (exNumBasis k)) (x : ℝ) : ℝ :=
  match k, n with
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => -x + 5 / 4
  | ⟨1, _⟩, ⟨1, _⟩ => x - 1 / 4
  | ⟨2, _⟩, ⟨0, _⟩ => -x + 9 / 4
  | ⟨2, _⟩, ⟨1, _⟩ => x - 5 / 4
  | ⟨3, _⟩, _ => 1

/-- Derivative `∂_x φ_n^k` on `𝒟_k` for the four-mesh basis. -/
def exBasisDeriv (k : Fin 4) (n : Fin (exNumBasis k)) (_ : ℝ) : ℝ :=
  match k, n with
  | ⟨0, _⟩, _ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => -1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => -1
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨3, _⟩, _ => 0

/-- Basis function `φ_n^k` truncated to `0` outside `𝒟_k`. -/
noncomputable def exBasisFun (k : Fin 4) (n : Fin (exNumBasis k)) (x : ℝ) : ℝ := by
  classical
  exact if x ∈ exStencil.meshInterval k then exBasisRaw k n x else 0

private theorem exStencil_leftNode (k : Fin 4) :
    exStencil.leftNode k = exNodes ⟨k.1, by omega⟩ :=
  exStencil.leftNode_def k

private theorem exStencil_rightNode (k : Fin 4) :
    exStencil.rightNode k = exNodes ⟨k.1 + 1, by omega⟩ :=
  exStencil.rightNode_def k

private theorem exBasisRaw_nonneg (k : Fin 4) (n : Fin (exNumBasis k)) {x : ℝ}
    (hx : x ∈ exStencil.meshInterval k) : 0 ≤ exBasisRaw k n x := by
  rw [MeshStencil.mem_meshInterval_iff, exStencil_leftNode, exStencil_rightNode] at hx
  rcases hx with ⟨hx1, hx2⟩
  fin_cases k <;> fin_cases n <;> simp [exBasisRaw, exNodes] at hx1 hx2 ⊢ <;> linarith

private theorem exBasisRaw_hasDerivAt (k : Fin 4) (n : Fin (exNumBasis k)) (x : ℝ) :
    HasDerivAt (exBasisRaw k n) (exBasisDeriv k n x) x := by
  fin_cases k <;> fin_cases n
  · change HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 x
    exact hasDerivAt_const x (1 : ℝ)
  · convert (hasDerivAt_id x).neg.add_const (5 / 4 : ℝ) using 1
    · ext t; simp [exBasisRaw]
    · simp [exBasisDeriv]
  · convert (hasDerivAt_id x).sub_const (1 / 4 : ℝ) using 1
    · ext t; simp [exBasisRaw]
    · simp [exBasisDeriv]
  · convert (hasDerivAt_id x).neg.add_const (9 / 4 : ℝ) using 1
    · ext t; simp [exBasisRaw]
    · simp [exBasisDeriv]
  · convert (hasDerivAt_id x).sub_const (5 / 4 : ℝ) using 1
    · ext t; simp [exBasisRaw]
    · simp [exBasisDeriv]
  · change HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 x
    exact hasDerivAt_const x (1 : ℝ)

/-- Four-mesh `DGBasis exStencil` from Section 3.2 (Eqs. (34)--(37), Figure 1). -/
@[expose] noncomputable def exBasis : DGBasis exStencil where
  numBasis := exNumBasis
  numBasis_pos k := by fin_cases k <;> decide
  basis := exBasisFun
  basisDeriv := exBasisDeriv
  basis_nonneg k n x hx := by
    simp only [exBasisFun, hx, ↓reduceIte]
    exact exBasisRaw_nonneg k n hx
  support_subset k n x hx := by
    simp [exBasisFun, hx]
  hasDerivAt_within k n x hx := by
    refine ((exBasisRaw_hasDerivAt k n x).hasDerivWithinAt).congr ?_ ?_
    · intro y hy
      simp [exBasisFun, hy]
    · simp [exBasisFun, hx]
  continuousOn_basisDeriv k n := by
    fin_cases k <;> fin_cases n <;> exact continuousOn_const

@[simp]
theorem exBasis_basis_apply (k : Fin 4) (n : Fin (exBasis.numBasis k)) (x : ℝ) :
    exBasis.basis k n x = exBasisFun k n x :=
  rfl

@[simp]
theorem exBasis_basisDeriv_apply (k : Fin 4) (n : Fin (exBasis.numBasis k)) (x : ℝ) :
    exBasis.basisDeriv k n x = exBasisDeriv k n x :=
  rfl

theorem exBasis_numBasis_eq : exBasis.numBasis = exNumBasis :=
  rfl

theorem exStencil_nodes_eq : exStencil.nodes = exNodes := by
  simp only [exStencil]

/-- Endpoint evaluation of the Section 3.2 basis `exBasis` at `exStencil.leftNode k`. -/
theorem exBasis_leftNode_val (k : Fin 4) (n : Fin (exBasis.numBasis k)) :
    exBasis.basis k n (exStencil.leftNode k) = if n.1 = 0 then 1 else 0 := by
  have hmem : exStencil.leftNode k ∈ exStencil.meshInterval k :=
    exStencil.leftNode_mem_meshInterval k
  simp only [exBasis_basis_apply, exBasisFun, hmem, ↓reduceIte]
  rw [exStencil_leftNode]
  fin_cases k <;> fin_cases n <;> simp [exBasisRaw, exNodes] <;> norm_num

/-- Endpoint evaluation of the Section 3.2 basis `exBasis` at `exStencil.rightNode k`. -/
theorem exBasis_rightNode_val (k : Fin 4) (n : Fin (exBasis.numBasis k)) :
    exBasis.basis k n (exStencil.rightNode k) =
      if k.1 = 0 ∨ k.1 = 3 ∨ n.1 = 1 then 1 else 0 := by
  have hmem : exStencil.rightNode k ∈ exStencil.meshInterval k :=
    exStencil.rightNode_mem_meshInterval k
  simp only [exBasis_basis_apply, exBasisFun, hmem, ↓reduceIte]
  rw [exStencil_rightNode]
  fin_cases k <;> fin_cases n <;> simp [exBasisRaw, exNodes] <;> norm_num

/-- Equivalence `Fin 6 ≃ BasisIdx exBasis.numBasis` enumerating the 6 global basis functions
`(φ_1^1, φ_1^2, φ_2^2, φ_1^3, φ_2^3, φ_1^4)`. -/
def exIdxEquiv : Fin 6 ≃ BasisIdx (K := 5) exBasis.numBasis where
  toFun
    | 0 => ⟨0, ⟨0, by decide⟩⟩
    | 1 => ⟨1, ⟨0, by decide⟩⟩
    | 2 => ⟨1, ⟨1, by decide⟩⟩
    | 3 => ⟨2, ⟨0, by decide⟩⟩
    | 4 => ⟨2, ⟨1, by decide⟩⟩
    | 5 => ⟨3, ⟨0, by decide⟩⟩
  invFun
    | ⟨⟨0, _⟩, _⟩ => 0
    | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => 1
    | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => 2
    | ⟨⟨2, _⟩, ⟨0, _⟩⟩ => 3
    | ⟨⟨2, _⟩, ⟨1, _⟩⟩ => 4
    | ⟨⟨3, _⟩, _⟩ => 5
  left_inv i := by fin_cases i <;> rfl
  right_inv a := by
    rcases a with ⟨k, n⟩
    fin_cases k <;> fin_cases n <;> rfl

private theorem exIdxEquiv_0 : exIdxEquiv ⟨0, by decide⟩ = ⟨0, ⟨0, by decide⟩⟩ := rfl
private theorem exIdxEquiv_1 : exIdxEquiv ⟨1, by decide⟩ = ⟨1, ⟨0, by decide⟩⟩ := rfl
private theorem exIdxEquiv_2 : exIdxEquiv ⟨2, by decide⟩ = ⟨1, ⟨1, by decide⟩⟩ := rfl
private theorem exIdxEquiv_3 : exIdxEquiv ⟨3, by decide⟩ = ⟨2, ⟨0, by decide⟩⟩ := rfl
private theorem exIdxEquiv_4 : exIdxEquiv ⟨4, by decide⟩ = ⟨2, ⟨1, by decide⟩⟩ := rfl
private theorem exIdxEquiv_5 : exIdxEquiv ⟨5, by decide⟩ = ⟨3, ⟨0, by decide⟩⟩ := rfl

/-- Exact 6 × 6 mass matrix `M` from Section 3.2 (unnumbered display, lines 1137--1147). -/
noncomputable def exMassMatrix6 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / 4
    | 1, 1 => 1 / 3 | 1, 2 => 1 / 6
    | 2, 1 => 1 / 6 | 2, 2 => 1 / 3
    | 3, 3 => 1 / 3 | 3, 4 => 1 / 6
    | 4, 3 => 1 / 6 | 4, 4 => 1 / 3
    | 5, 5 => 1 / 2
    | _, _ => 0

/-- Exact 6 × 6 inverse mass matrix `M⁻¹`. -/
def exMassInv6 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 4
    | 1, 1 => 4  | 1, 2 => -2
    | 2, 1 => -2 | 2, 2 => 4
    | 3, 3 => 4  | 3, 4 => -2
    | 4, 3 => -2 | 4, 4 => 4
    | 5, 5 => 2
    | _, _ => 0

/-- Exact 6 × 6 derivative matrix `G` from Section 3.2 (unnumbered display, lines 1147--1157). -/
noncomputable def exStiffMatrix6 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 1, 1 => -1 / 2 | 1, 2 => 1 / 2
    | 2, 1 => -1 / 2 | 2, 2 => 1 / 2
    | 3, 3 => -1 / 2 | 3, 4 => 1 / 2
    | 4, 3 => -1 / 2 | 4, 4 => 1 / 2
    | _, _ => 0

/-- Exact 6 × 6 flux matrix `F` for `c = 1` from Section 3.2 (unnumbered display,
lines 1261--1271). -/
def exFluxMatrix6 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -1 | 0, 1 => 2
    | 2, 2 => -1 | 2, 3 => 1
    | 4, 4 => -1 | 4, 5 => 1
    | 5, 5 => -1
    | _, _ => 0

/-- Inverse mass matrix `M⁻¹` on `BasisIdx exBasis.numBasis`. -/
def exMassInv : Matrix (BasisIdx (K := 5) exBasis.numBasis)
    (BasisIdx (K := 5) exBasis.numBasis) ℝ :=
  Matrix.of fun a b ↦ exMassInv6 (exIdxEquiv.symm a) (exIdxEquiv.symm b)

/-- Helper for computing integrals of quadratic polynomials on `[a, b]` by antiderivative. -/
private theorem integral_poly_deg2 (c2 c1 c0 a b : ℝ) :
    (∫ x in a..b, c2 * x ^ 2 + c1 * x + c0) =
      c2 / 3 * (b ^ 3 - a ^ 3) + c1 / 2 * (b ^ 2 - a ^ 2) + c0 * (b - a) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ c2 / 3 * t ^ 3 + c1 / 2 * t ^ 2 + c0 * t)
        (c2 * x ^ 2 + c1 * x + c0) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ c2 / 3 * t ^ 3) (c2 / 3 * (3 * x ^ 2)) x := by
      simpa using ((hasDerivAt_id x).pow 3).const_mul (c2 / 3)
    have h2 : HasDerivAt (fun t : ℝ ↦ c1 / 2 * t ^ 2) (c1 / 2 * (2 * x ^ 1)) x := by
      simpa using ((hasDerivAt_id x).pow 2).const_mul (c1 / 2)
    have h3 : HasDerivAt (fun t : ℝ ↦ c0 * t) (c0 * 1) x :=
      (hasDerivAt_id x).const_mul c0
    convert (h1.add h2).add h3 using 1
    ring
  have hint : IntervalIntegrable (fun x ↦ c2 * x ^ 2 + c1 * x + c0) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Helper for computing integrals of linear combinations on `[a, b]` by antiderivative. -/
private theorem integral_poly_deg1 (c1 c0 a b : ℝ) :
    (∫ x in a..b, c1 * x + c0) =
      c1 / 2 * (b ^ 2 - a ^ 2) + c0 * (b - a) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ c1 / 2 * t ^ 2 + c0 * t) (c1 * x + c0) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ c1 / 2 * t ^ 2) (c1 / 2 * (2 * x ^ 1)) x := by
      simpa using ((hasDerivAt_id x).pow 2).const_mul (c1 / 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ c0 * t) (c0 * 1) x :=
      (hasDerivAt_id x).const_mul c0
    convert h1.add h2 using 1
    ring
  have hint : IntervalIntegrable (fun x ↦ c1 * x + c0) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private theorem integral_congr_deg2 {a b c2 c1 c0 v : ℝ} (f : ℝ → ℝ)
    (hf : ∀ x, f x = c2 * x ^ 2 + c1 * x + c0)
    (hval : c2 / 3 * (b ^ 3 - a ^ 3) + c1 / 2 * (b ^ 2 - a ^ 2) + c0 * (b - a) = v) :
    (∫ x in a..b, f x) = v := by
  rw [intervalIntegral.integral_congr fun x _ ↦ hf x, integral_poly_deg2, hval]

private theorem integral_congr_deg1 {a b c1 c0 v : ℝ} (f : ℝ → ℝ)
    (hf : ∀ x, f x = c1 * x + c0)
    (hval : c1 / 2 * (b ^ 2 - a ^ 2) + c0 * (b - a) = v) :
    (∫ x in a..b, f x) = v := by
  rw [intervalIntegral.integral_congr fun x _ ↦ hf x, integral_poly_deg1, hval]

private theorem exBasis_eq_raw_of_mem_uIcc {k : Fin 4} (m : Fin (exBasis.numBasis k)) {x : ℝ}
    (hx : x ∈ Set.uIcc (exStencil.leftNode k) (exStencil.rightNode k)) :
    exBasis.basis k m x = exBasisRaw k m x := by
  rw [Set.uIcc_of_le (le_of_lt (exStencil.leftNode_lt_rightNode k))] at hx
  have hmem : x ∈ exStencil.meshInterval k := (MeshStencil.mem_meshInterval_iff _ _ _).mpr hx
  simp only [exBasis_basis_apply, exBasisFun, hmem, ↓reduceIte]

private theorem intervalIntegral_basis_eq_raw {k : Fin 4} (m : Fin (exBasis.numBasis k))
    (f : ℝ → ℝ) :
    (∫ x in exStencil.leftNode k..exStencil.rightNode k, exBasis.basis k m x * f x) =
      ∫ x in exStencil.leftNode k..exStencil.rightNode k, exBasisRaw k m x * f x :=
  intervalIntegral.integral_congr fun _ hx ↦ by rw [exBasis_eq_raw_of_mem_uIcc m hx]

private theorem intervalIntegral_basis_mul_basis_eq_raw {k : Fin 4}
    (m n : Fin (exBasis.numBasis k)) :
    (∫ x in exStencil.leftNode k..exStencil.rightNode k,
        exBasis.basis k m x * exBasis.basis k n x) =
      ∫ x in exStencil.leftNode k..exStencil.rightNode k,
        exBasisRaw k m x * exBasisRaw k n x :=
  intervalIntegral.integral_congr fun _ hx ↦ by
    rw [exBasis_eq_raw_of_mem_uIcc m hx, exBasis_eq_raw_of_mem_uIcc n hx]

private theorem intervalIntegral_basis_single_eq_raw {k : Fin 4}
    (m : Fin (exBasis.numBasis k)) :
    (∫ x in exStencil.leftNode k..exStencil.rightNode k, exBasis.basis k m x) =
      ∫ x in exStencil.leftNode k..exStencil.rightNode k, exBasisRaw k m x :=
  intervalIntegral.integral_congr fun _ hx ↦ exBasis_eq_raw_of_mem_uIcc m hx

private theorem exBasisIntegral_00 :
    basisIntegral exBasis ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 / 4 := by
  rw [basisIntegral_def, intervalIntegral_basis_single_eq_raw]
  simp only [exBasisRaw, exStencil_leftNode, exStencil_rightNode, exNodes]
  norm_num

private theorem exBasisIntegral_10 :
    basisIntegral exBasis ⟨1, by decide⟩ ⟨0, by decide⟩ = 1 / 2 := by
  rw [basisIntegral_def, intervalIntegral_basis_single_eq_raw]
  simp only [exBasisRaw, exStencil_leftNode, exStencil_rightNode, exNodes]
  exact integral_congr_deg1 (c1 := -1) (c0 := 5 / 4) _ (fun x ↦ by ring) (by norm_num)

private theorem exBasisIntegral_11 :
    basisIntegral exBasis ⟨1, by decide⟩ ⟨1, by decide⟩ = 1 / 2 := by
  rw [basisIntegral_def, intervalIntegral_basis_single_eq_raw]
  simp only [exBasisRaw, exStencil_leftNode, exStencil_rightNode, exNodes]
  exact integral_congr_deg1 (c1 := 1) (c0 := -1 / 4) _ (fun x ↦ by ring) (by norm_num)

private theorem exBasisIntegral_20 :
    basisIntegral exBasis ⟨2, by decide⟩ ⟨0, by decide⟩ = 1 / 2 := by
  rw [basisIntegral_def, intervalIntegral_basis_single_eq_raw]
  simp only [exBasisRaw, exStencil_leftNode, exStencil_rightNode, exNodes]
  exact integral_congr_deg1 (c1 := -1) (c0 := 9 / 4) _ (fun x ↦ by ring) (by norm_num)

private theorem exBasisIntegral_21 :
    basisIntegral exBasis ⟨2, by decide⟩ ⟨1, by decide⟩ = 1 / 2 := by
  rw [basisIntegral_def, intervalIntegral_basis_single_eq_raw]
  simp only [exBasisRaw, exStencil_leftNode, exStencil_rightNode, exNodes]
  exact integral_congr_deg1 (c1 := 1) (c0 := -5 / 4) _ (fun x ↦ by ring) (by norm_num)

private theorem exBasisIntegral_30 :
    basisIntegral exBasis ⟨3, by decide⟩ ⟨0, by decide⟩ = 1 / 2 := by
  rw [basisIntegral_def, intervalIntegral_basis_single_eq_raw]
  simp only [exBasisRaw, exStencil_leftNode, exStencil_rightNode, exNodes]
  norm_num

/-- Explicit values of `∫_{𝒟_k} φ_n^k(x) dx` for all 6 basis functions of the Section 3.2
example: `(1/4, 1/2, 1/2, 1/2, 1/2, 1/2)`. -/
theorem exBasisIntegral_eq (i : Fin 6) :
    basisIntegral exBasis (exIdxEquiv i).1 (exIdxEquiv i).2 =
      if i = 0 then 1 / 4 else 1 / 2 := by
  fin_cases i
  · rw [exIdxEquiv_0]; exact exBasisIntegral_00
  · rw [exIdxEquiv_1]; exact exBasisIntegral_10
  · rw [exIdxEquiv_2]; exact exBasisIntegral_11
  · rw [exIdxEquiv_3]; exact exBasisIntegral_20
  · rw [exIdxEquiv_4]; exact exBasisIntegral_21
  · rw [exIdxEquiv_5]; exact exBasisIntegral_30

/-- Verification of `M * M⁻¹ = 1` for the Section 3.2 four-mesh mass matrix. -/
theorem exMassMatrix6_mul_inv : exMassMatrix6 * exMassInv6 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [exMassMatrix6, exMassInv6] <;> norm_num

/-- Verification of `M * M⁻¹ = 1` on `BasisIdx exBasis.numBasis`. -/
theorem exMassMatrix_mul_exMassInv :
    Matrix.of (fun a b ↦ exMassMatrix6 (exIdxEquiv.symm a) (exIdxEquiv.symm b)) * exMassInv =
      1 := by
  ext a b
  obtain ⟨i, rfl⟩ := exIdxEquiv.surjective a
  obtain ⟨j, rfl⟩ := exIdxEquiv.surjective b
  rw [Matrix.mul_apply, ← Equiv.sum_comp exIdxEquiv, Matrix.one_apply]
  have hentry := congrFun (congrFun exMassMatrix6_mul_inv i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry
  simpa [exMassInv, Equiv.apply_eq_iff_eq] using hentry

private theorem exBasisRaw_0 (x : ℝ) :
    exBasisRaw 0 (⟨0, by decide⟩ : Fin (exBasis.numBasis 0)) x = 1 := rfl
private theorem exBasisRaw_10 (x : ℝ) :
    exBasisRaw 1 (⟨0, by decide⟩ : Fin (exBasis.numBasis 1)) x = -x + 5 / 4 := rfl
private theorem exBasisRaw_11 (x : ℝ) :
    exBasisRaw 1 (⟨1, by decide⟩ : Fin (exBasis.numBasis 1)) x = x - 1 / 4 := rfl
private theorem exBasisRaw_20 (x : ℝ) :
    exBasisRaw 2 (⟨0, by decide⟩ : Fin (exBasis.numBasis 2)) x = -x + 9 / 4 := rfl
private theorem exBasisRaw_21 (x : ℝ) :
    exBasisRaw 2 (⟨1, by decide⟩ : Fin (exBasis.numBasis 2)) x = x - 5 / 4 := rfl
private theorem exBasisRaw_3 (x : ℝ) :
    exBasisRaw 3 (⟨0, by decide⟩ : Fin (exBasis.numBasis 3)) x = 1 := rfl
private theorem exBasisDeriv_0 (x : ℝ) :
    exBasisDeriv 0 (⟨0, by decide⟩ : Fin (exBasis.numBasis 0)) x = 0 := rfl
private theorem exBasisDeriv_10 (x : ℝ) :
    exBasisDeriv 1 (⟨0, by decide⟩ : Fin (exBasis.numBasis 1)) x = -1 := rfl
private theorem exBasisDeriv_11 (x : ℝ) :
    exBasisDeriv 1 (⟨1, by decide⟩ : Fin (exBasis.numBasis 1)) x = 1 := rfl
private theorem exBasisDeriv_20 (x : ℝ) :
    exBasisDeriv 2 (⟨0, by decide⟩ : Fin (exBasis.numBasis 2)) x = -1 := rfl
private theorem exBasisDeriv_21 (x : ℝ) :
    exBasisDeriv 2 (⟨1, by decide⟩ : Fin (exBasis.numBasis 2)) x = 1 := rfl
private theorem exBasisDeriv_3 (x : ℝ) :
    exBasisDeriv 3 (⟨0, by decide⟩ : Fin (exBasis.numBasis 3)) x = 0 := rfl

private theorem exMassMatrix_diag_block1 (m n : Fin (exBasis.numBasis 1)) :
    massBlock exBasis 1 m n =
      if m = n then 1 / 3 else 1 / 6 := by
  rw [massBlock_apply, intervalIntegral_basis_mul_basis_eq_raw]
  simp only [exStencil_leftNode, exStencil_rightNode, exNodes]
  fin_cases m <;> fin_cases n <;> simp only [exBasisRaw_10, exBasisRaw_11] <;>
    split_ifs <;> try contradiction
  · exact integral_congr_deg2 (c2 := 1) (c1 := -5 / 2) (c0 := 25 / 16) _
      (fun x ↦ by ring) (by norm_num)
  · exact integral_congr_deg2 (c2 := -1) (c1 := 3 / 2) (c0 := -5 / 16) _
      (fun x ↦ by ring) (by norm_num)
  · exact integral_congr_deg2 (c2 := -1) (c1 := 3 / 2) (c0 := -5 / 16) _
      (fun x ↦ by ring) (by norm_num)
  · exact integral_congr_deg2 (c2 := 1) (c1 := -1 / 2) (c0 := 1 / 16) _
      (fun x ↦ by ring) (by norm_num)

private theorem exMassMatrix_diag_block2 (m n : Fin (exBasis.numBasis 2)) :
    massBlock exBasis 2 m n =
      if m = n then 1 / 3 else 1 / 6 := by
  rw [massBlock_apply, intervalIntegral_basis_mul_basis_eq_raw]
  simp only [exStencil_leftNode, exStencil_rightNode, exNodes]
  fin_cases m <;> fin_cases n <;> simp only [exBasisRaw_20, exBasisRaw_21] <;>
    split_ifs <;> try contradiction
  · exact integral_congr_deg2 (c2 := 1) (c1 := -9 / 2) (c0 := 81 / 16) _
      (fun x ↦ by ring) (by norm_num)
  · exact integral_congr_deg2 (c2 := -1) (c1 := 7 / 2) (c0 := -45 / 16) _
      (fun x ↦ by ring) (by norm_num)
  · exact integral_congr_deg2 (c2 := -1) (c1 := 7 / 2) (c0 := -45 / 16) _
      (fun x ↦ by ring) (by norm_num)
  · exact integral_congr_deg2 (c2 := 1) (c1 := -5 / 2) (c0 := 25 / 16) _
      (fun x ↦ by ring) (by norm_num)

/-- Verification of every entry of the mass matrix `M` (Section 3.2, lines 1137--1147) by
explicit Lebesgue integration of `exBasis`. -/
theorem exMassMatrix_eq (i j : Fin 6) :
    massMatrix exBasis (exIdxEquiv i) (exIdxEquiv j) = exMassMatrix6 i j := by
  fin_cases i <;> fin_cases j <;> simp only [exIdxEquiv_0, exIdxEquiv_1, exIdxEquiv_2,
      exIdxEquiv_3, exIdxEquiv_4, exIdxEquiv_5, exMassMatrix6, Matrix.of_apply]
  all_goals
    first
    | (rw [massMatrix_offDiag_apply exBasis (by decide)])
    | (rw [massMatrix_diag_apply]
       first
       | (rw [exMassMatrix_diag_block1]; norm_num)
       | (rw [exMassMatrix_diag_block2]; norm_num))
    | (rw [massMatrix_diag_apply, massBlock_apply, intervalIntegral_basis_mul_basis_eq_raw]
       simp only [exBasisRaw_0, exBasisRaw_3, exStencil_leftNode, exStencil_rightNode, exNodes,
         intervalIntegral.integral_const, smul_eq_mul]
       norm_num)

private theorem exStiffMatrix_diag_block1 (m n : Fin (exBasis.numBasis 1)) :
    stiffBlock exBasis 1 m n =
      if n.1 = 0 then -1 / 2 else 1 / 2 := by
  rw [stiffBlock_apply, intervalIntegral_basis_eq_raw]
  simp only [exBasis_basisDeriv_apply, exStencil_leftNode, exStencil_rightNode, exNodes]
  fin_cases m <;> fin_cases n <;>
    simp only [exBasisRaw_10, exBasisRaw_11, exBasisDeriv_10, exBasisDeriv_11]
  · exact integral_congr_deg1 (c1 := 1) (c0 := -5 / 4) _ (fun x ↦ by ring) (by norm_num)
  · exact integral_congr_deg1 (c1 := -1) (c0 := 5 / 4) _ (fun x ↦ by ring) (by norm_num)
  · exact integral_congr_deg1 (c1 := -1) (c0 := 1 / 4) _ (fun x ↦ by ring) (by norm_num)
  · exact integral_congr_deg1 (c1 := 1) (c0 := -1 / 4) _ (fun x ↦ by ring) (by norm_num)

private theorem exStiffMatrix_diag_block2 (m n : Fin (exBasis.numBasis 2)) :
    stiffBlock exBasis 2 m n =
      if n.1 = 0 then -1 / 2 else 1 / 2 := by
  rw [stiffBlock_apply, intervalIntegral_basis_eq_raw]
  simp only [exBasis_basisDeriv_apply, exStencil_leftNode, exStencil_rightNode, exNodes]
  fin_cases m <;> fin_cases n <;>
    simp only [exBasisRaw_20, exBasisRaw_21, exBasisDeriv_20, exBasisDeriv_21]
  · exact integral_congr_deg1 (c1 := 1) (c0 := -9 / 4) _ (fun x ↦ by ring) (by norm_num)
  · exact integral_congr_deg1 (c1 := -1) (c0 := 9 / 4) _ (fun x ↦ by ring) (by norm_num)
  · exact integral_congr_deg1 (c1 := -1) (c0 := 5 / 4) _ (fun x ↦ by ring) (by norm_num)
  · exact integral_congr_deg1 (c1 := 1) (c0 := -5 / 4) _ (fun x ↦ by ring) (by norm_num)

/-- Verification of every entry of the derivative matrix `G` (Section 3.2, lines 1147--1157) by
explicit Lebesgue integration of `exBasis`. -/
theorem exStiffMatrix_eq (i j : Fin 6) :
    stiffMatrix exBasis (exIdxEquiv i) (exIdxEquiv j) = exStiffMatrix6 i j := by
  fin_cases i <;> fin_cases j <;> simp only [exIdxEquiv_0, exIdxEquiv_1, exIdxEquiv_2,
      exIdxEquiv_3, exIdxEquiv_4, exIdxEquiv_5, exStiffMatrix6, Matrix.of_apply]
  all_goals
    first
    | (rw [stiffMatrix_offDiag_apply exBasis (by decide)])
    | (rw [stiffMatrix_diag_apply]
       first
       | (rw [exStiffMatrix_diag_block1]; simp)
       | (rw [exStiffMatrix_diag_block2]; simp))
    | (rw [stiffMatrix_diag_apply, stiffBlock_apply, intervalIntegral_basis_eq_raw]
       simp [exBasis_basisDeriv_apply, exBasisDeriv_0, exBasisDeriv_3])

/-- Verification of `η_{1,2} = 2` (Section 3.2, line 1277). -/
theorem exEta_01 : etaRatio exBasis 0 1 = 2 := by
  rw [etaRatio_def]
  change basisIntegral exBasis ⟨1, by decide⟩ ⟨0, by decide⟩ /
      basisIntegral exBasis ⟨0, by decide⟩ ⟨0, by decide⟩ = 2
  rw [exBasisIntegral_10, exBasisIntegral_00]
  norm_num

/-- Verification of `η_{2,3} = 1` (Section 3.2, line 1277). -/
theorem exEta_12 : etaRatio exBasis 1 2 = 1 := by
  rw [etaRatio_def]
  change basisIntegral exBasis ⟨2, by decide⟩ ⟨0, by decide⟩ /
      basisIntegral exBasis ⟨1, by decide⟩ ⟨0, by decide⟩ = 1
  rw [exBasisIntegral_20, exBasisIntegral_10]
  norm_num

/-- Verification of `η_{3,4} = 1` (Section 3.2, line 1277). -/
theorem exEta_23 : etaRatio exBasis 2 3 = 1 := by
  rw [etaRatio_def]
  change basisIntegral exBasis ⟨3, by decide⟩ ⟨0, by decide⟩ /
      basisIntegral exBasis ⟨2, by decide⟩ ⟨0, by decide⟩ = 1
  rw [exBasisIntegral_30, exBasisIntegral_20]
  norm_num

private theorem exFluxBlock_pos_of_succ {j k : Fin 4} (hjk : j.1 + 1 = k.1) :
    fluxBlock exBasis 1 j k =
      Matrix.of fun n m ↦
        etaRatio exBasis j k * exBasis.basis j n (exStencil.rightNode j) *
          exBasis.basis k m (exStencil.leftNode k) := by
  have hk : 0 < k.1 := by omega
  have hj : j = ⟨k.1 - 1, by omega⟩ := by
    ext
    dsimp
    omega
  rw [hj]
  exact fluxBlock_pos_succ exBasis (by norm_num) hk

/-- Verification of every entry of the upwind flux matrix `F` for `c = 1` (Section 3.2,
lines 1261--1271) directly from `fluxMatrix exBasis 1`. -/
theorem exFluxMatrix_eq (i j : Fin 6) :
    fluxMatrix exBasis 1 (exIdxEquiv i) (exIdxEquiv j) = exFluxMatrix6 i j := by
  fin_cases i <;> fin_cases j <;> simp only [fluxMatrix_apply, exIdxEquiv_0, exIdxEquiv_1,
      exIdxEquiv_2, exIdxEquiv_3, exIdxEquiv_4, exIdxEquiv_5, exFluxMatrix6, Matrix.of_apply]
  all_goals
    first
    | (rw [fluxBlock_pos_diag exBasis (by norm_num)]
       simp [Matrix.of_apply, exBasis_basis_apply, exBasisFun,
         exBasisRaw_0, exBasisRaw_10, exBasisRaw_11, exBasisRaw_20, exBasisRaw_21, exBasisRaw_3,
         exStencil_leftNode, exStencil_rightNode, exNodes])
    | (rw [exFluxBlock_pos_of_succ (by decide)]
       simp [Matrix.of_apply, exEta_01, exEta_12, exEta_23, exBasis_basis_apply, exBasisFun,
         exBasisRaw_0, exBasisRaw_10, exBasisRaw_11, exBasisRaw_20, exBasisRaw_21, exBasisRaw_3,
         exStencil_leftNode, exStencil_rightNode, exNodes])
    | (rw [fluxBlock_pos_of_ne exBasis (by norm_num) (by decide) (by decide)]
       simp only [Matrix.zero_apply])
  all_goals norm_num

/-- Entry formula for the 6 × 6 DG generator `𝒬 = (G + F) M⁻¹` from the Section 3.2 matrices
(lines 1137--1157, 1261--1271) with literal `F^{44} = -1`. Note that entry `(5, 5)` is `-2`
rather than the reflecting-boundary `0` printed on line 1292 (see `README.md`,
`## Formalization Notes`). -/
def exGenQ6Entry (i j : Fin 6) : ℝ :=
  match i, j with
  | 0, 0 => -4 | 0, 1 => 8  | 0, 2 => -4
  | 1, 1 => -3 | 1, 2 => 3
  | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 4  | 2, 4 => -2
  | 3, 3 => -3 | 3, 4 => 3
  | 4, 3 => -1 | 4, 4 => -1 | 4, 5 => 2
  | 5, 5 => -2
  | _, _ => 0

/-- Explicit 6 × 6 DG generator `𝒬 = (G + F) M⁻¹` computed directly from the Section 3.2 matrices
(lines 1137--1157, 1261--1271) with literal `F^{44} = -1`. -/
def exGenQ6 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of exGenQ6Entry

@[simp]
theorem exGenQ6_apply (i j : Fin 6) :
    exGenQ6 i j = exGenQ6Entry i j := by
  simp only [exGenQ6, Matrix.of_apply]

theorem exGenQ6_row0 (j : Fin 6) :
    exGenQ6 0 j = match j with | 0 => -4 | 1 => 8 | 2 => -4 | _ => 0 := by
  fin_cases j <;> simp [exGenQ6, exGenQ6Entry]

theorem exGenQ6_row1 (j : Fin 6) :
    exGenQ6 1 j = match j with | 1 => -3 | 2 => 3 | _ => 0 := by
  fin_cases j <;> simp [exGenQ6, exGenQ6Entry]

theorem exGenQ6_row2 (j : Fin 6) :
    exGenQ6 2 j = match j with | 1 => -1 | 2 => -1 | 3 => 4 | 4 => -2 | _ => 0 := by
  fin_cases j <;> simp [exGenQ6, exGenQ6Entry]

theorem exGenQ6_row3 (j : Fin 6) :
    exGenQ6 3 j = match j with | 3 => -3 | 4 => 3 | _ => 0 := by
  fin_cases j <;> simp [exGenQ6, exGenQ6Entry]

theorem exGenQ6_row4 (j : Fin 6) :
    exGenQ6 4 j = match j with | 3 => -1 | 4 => -1 | 5 => 2 | _ => 0 := by
  fin_cases j <;> simp [exGenQ6, exGenQ6Entry]

theorem exGenQ6_row5 (j : Fin 6) :
    exGenQ6 5 j = match j with | 5 => -2 | _ => 0 := by
  fin_cases j <;> simp [exGenQ6, exGenQ6Entry]

private theorem exGenQ6_entry_row0 (j : Fin 6) :
    (∑ k : Fin 6, (exStiffMatrix6 0 k + exFluxMatrix6 0 k) * exMassInv6 k j) = exGenQ6 0 j := by
  rw [Fin.sum_univ_six]
  fin_cases j <;> simp [exStiffMatrix6, exFluxMatrix6, exMassInv6, exGenQ6, exGenQ6Entry] <;>
    norm_num

private theorem exGenQ6_entry_row1 (j : Fin 6) :
    (∑ k : Fin 6, (exStiffMatrix6 1 k + exFluxMatrix6 1 k) * exMassInv6 k j) = exGenQ6 1 j := by
  rw [Fin.sum_univ_six]
  fin_cases j <;> simp [exStiffMatrix6, exFluxMatrix6, exMassInv6, exGenQ6, exGenQ6Entry] <;>
    norm_num

private theorem exGenQ6_entry_row2 (j : Fin 6) :
    (∑ k : Fin 6, (exStiffMatrix6 2 k + exFluxMatrix6 2 k) * exMassInv6 k j) = exGenQ6 2 j := by
  rw [Fin.sum_univ_six]
  fin_cases j <;> simp [exStiffMatrix6, exFluxMatrix6, exMassInv6, exGenQ6, exGenQ6Entry] <;>
    norm_num

private theorem exGenQ6_entry_row3 (j : Fin 6) :
    (∑ k : Fin 6, (exStiffMatrix6 3 k + exFluxMatrix6 3 k) * exMassInv6 k j) = exGenQ6 3 j := by
  rw [Fin.sum_univ_six]
  fin_cases j <;> simp [exStiffMatrix6, exFluxMatrix6, exMassInv6, exGenQ6, exGenQ6Entry] <;>
    norm_num

private theorem exGenQ6_entry_row4 (j : Fin 6) :
    (∑ k : Fin 6, (exStiffMatrix6 4 k + exFluxMatrix6 4 k) * exMassInv6 k j) = exGenQ6 4 j := by
  rw [Fin.sum_univ_six]
  fin_cases j <;> simp [exStiffMatrix6, exFluxMatrix6, exMassInv6, exGenQ6, exGenQ6Entry] <;>
    norm_num

private theorem exGenQ6_entry_row5 (j : Fin 6) :
    (∑ k : Fin 6, (exStiffMatrix6 5 k + exFluxMatrix6 5 k) * exMassInv6 k j) = exGenQ6 5 j := by
  rw [Fin.sum_univ_six]
  fin_cases j <;> simp [exStiffMatrix6, exFluxMatrix6, exMassInv6, exGenQ6, exGenQ6Entry]

/-- Exact entrywise identity `𝒬 = (G + F) M⁻¹` verifying `(exStiffMatrix6 + exFluxMatrix6) *
exMassInv6 = exGenQ6`, matching every entry of the Section 3.2 display (lines 1283--1293) except
`𝒬_{6,6}` (`-2` from literal `F^{44} = -1` vs `0` on line 1292 with reflecting upper boundary
`F^{44} = 0`). -/
theorem exGenQ6_eq :
    (exStiffMatrix6 + exFluxMatrix6) * exMassInv6 = exGenQ6 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.add_apply]
  fin_cases i
  · exact exGenQ6_entry_row0 j
  · exact exGenQ6_entry_row1 j
  · exact exGenQ6_entry_row2 j
  · exact exGenQ6_entry_row3 j
  · exact exGenQ6_entry_row4 j
  · exact exGenQ6_entry_row5 j

/-- Lifting `exGenQ6_eq` to `dgGeneratorQ` on `BasisIdx exBasis.numBasis`: for `c = 1`,
`dgGeneratorQ exBasis (fun _ ↦ 1) (stiffMatrix exBasis) exMassInv` equals `exGenQ6` under
`exIdxEquiv`. -/
theorem exGenQ_eq (i j : Fin 6) :
    dgGeneratorQ exBasis (fun _ : Unit ↦ (1 : ℝ)) (stiffMatrix exBasis) exMassInv ()
      (exIdxEquiv i) (exIdxEquiv j) = exGenQ6 i j := by
  have hmat : ∀ a b : Fin 6,
      ((stiffMatrix exBasis + fluxMatrix exBasis 1) * exMassInv)
        (exIdxEquiv a) (exIdxEquiv b) =
        ((exStiffMatrix6 + exFluxMatrix6) * exMassInv6) a b := by
    intro a b
    rw [Matrix.mul_apply, ← Equiv.sum_comp exIdxEquiv, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.add_apply, exMassInv, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [exStiffMatrix_eq, exFluxMatrix_eq]
  rw [dgGeneratorQ_apply]
  simpa using (hmat i j).trans (congrFun (congrFun exGenQ6_eq i) j)

/-- Coupled two-phase model on `Fin 2` (`0` = phase `1`, `1` = phase `2`) with `c₁ = c₂ = 1`,
generic Q-matrix `T`, and opposite-sign rates `r_1 > 0` on `𝒟_1 ∪ 𝒟_2`, `r_1 < 0` on
`𝒟_3 ∪ 𝒟_4`, `r_2 < 0` on `𝒟_1 ∪ 𝒟_2`, `r_2 > 0` on `𝒟_3 ∪ 𝒟_4` (Section 3.2, lines 1296--1362). -/
noncomputable def exTwoPhaseModel (T : Matrix (Fin 2) (Fin 2) ℝ) : FluidFluidModel (Fin 2) where
  generator := T
  driftX := fun _ ↦ 1
  driftY := fun i x ↦
    if i = 0 then (if x ≤ 5 / 4 then 1 else -1)
    else (if x ≤ 5 / 4 then -1 else 1)

/-- Mesh sign partition from Section 3.2 (line 1299):
`γ_1^+ = γ_2^- = {0, 1}` (meshes `1, 2`) and `γ_1^- = γ_2^+ = {2, 3}` (meshes `3, 4`). -/
def exSignPart : MeshSignPartition (Fin 2) 5 where
  signOf i k :=
    if i = 0 then (if k.1 < 2 then .pos else .neg)
    else (if k.1 < 2 then .neg else .pos)

/-- Case 1 verification (Section 3.2, lines 1304--1315): every entry of `ℬ_{12}^{+-}` vanishes
on meshes `{3, 4}` and equals `T_{12} I` on meshes `{1, 2}` (indices `0, 1, 2`). -/
theorem exB12_pos_neg_eq (T : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 6) :
    dgApproxBlockB exBasis (exTwoPhaseModel T) exSignPart (stiffMatrix exBasis) exMassInv
      0 1 .pos .neg (exIdxEquiv i) (exIdxEquiv j) =
      if i = j ∧ i.1 < 3 then T 0 1 else 0 := by
  rw [dgApproxBlockB_apply]
  fin_cases i <;> fin_cases j <;>
    simp [exTwoPhaseModel, exSignPart, exIdxEquiv]

private theorem exTwoPhase_dgGenQ_eq (T : Matrix (Fin 2) (Fin 2) ℝ)
    (a b : BasisIdx exBasis.numBasis) :
    dgGeneratorQ exBasis (exTwoPhaseModel T).driftX (stiffMatrix exBasis) exMassInv 0 a b =
      dgGeneratorQ exBasis (fun _ : Unit ↦ (1 : ℝ)) (stiffMatrix exBasis) exMassInv () a b := by
  simp only [dgGeneratorQ_apply, exTwoPhaseModel]

/-- Case 2 verification (Section 3.2, lines 1321--1332): `ℬ_{11}^{+-}` has a single nonzero
off-diagonal coupling row from `(k=1, n=1)` (`2`) into `(k=2, m=0, 1)` (`3, 4`) with values
`(4, -2)`. -/
theorem exB11_pos_neg_eq (T : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 6) :
    dgApproxBlockB exBasis (exTwoPhaseModel T) exSignPart (stiffMatrix exBasis) exMassInv
      0 0 .pos .neg (exIdxEquiv i) (exIdxEquiv j) =
      if i = 2 ∧ j = 3 then 4 else if i = 2 ∧ j = 4 then -2 else 0 := by
  rw [dgApproxBlockB_apply]
  have h2 : RateSign.pos ≠ RateSign.neg := by decide
  have hc : (0 : ℝ) < (exTwoPhaseModel T).driftX 0 := by simp [exTwoPhaseModel]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, h2, not_false_eq_true, hc]
  rw [exTwoPhase_dgGenQ_eq T, exGenQ_eq]
  fin_cases i <;> fin_cases j <;>
    simp [exSignPart, exIdxEquiv, exGenQ6_apply, exGenQ6Entry]

/-- Case 3 verification under literal Section 3.1 Case 3 (line 1041) and literal `F^{44} = -1`:
`ℬ_{11}^{--}` vanishes on meshes `{1, 2}` and equals `T_{11} I + 𝒬_{kk}` on meshes `{3, 4}`
(indices `3, 4, 5`). Note that the printed Section 3.2 matrix (lines 1340--1360) additionally
includes the intra-region off-diagonal entry `(5, 6) = 2` (0-indexed `(4, 5)`) and reflecting
`(6, 6) = T_{11}` (0-indexed `(5, 5)`); see `README.md` (`## Formalization Notes`). -/
theorem exB11_neg_neg_eq (T : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 6) :
    dgApproxBlockB exBasis (exTwoPhaseModel T) exSignPart (stiffMatrix exBasis) exMassInv
      0 0 .neg .neg (exIdxEquiv i) (exIdxEquiv j) =
      if 3 ≤ i.1 ∧ (i = j ∨ (i.1 ≤ 4 ∧ j.1 ≤ 4 ∧ 3 ≤ j.1)) then
        (if i = j then T 0 0 else 0) + exGenQ6 i j
      else 0 := by
  rw [dgApproxBlockB_apply]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  rw [exTwoPhase_dgGenQ_eq T, exGenQ_eq]
  fin_cases i <;> fin_cases j <;>
    simp [exTwoPhaseModel, exSignPart, exIdxEquiv]

private theorem exTwoPhase_driftY_pos_of_le (T : Matrix (Fin 2) (Fin 2) ℝ) {x : ℝ}
    (hx : x ≤ 5 / 4) : (exTwoPhaseModel T).driftY 0 x = 1 := by
  simp [exTwoPhaseModel, hx]

/-- Nonzero evaluation of `dgRateWeight` on `exTwoPhaseModel` and `exBasis` mesh `0` (`𝒟_1`). -/
theorem exRateWeight_00 (T : Matrix (Fin 2) (Fin 2) ℝ) :
    dgRateWeight exBasis (exTwoPhaseModel T).driftY 0 ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 / 4 := by
  rw [dgRateWeight_def]
  have hcongr : (∫ x in exStencil.leftNode ⟨0, by decide⟩..exStencil.rightNode ⟨0, by decide⟩,
        (exTwoPhaseModel T).driftY 0 x * exBasis.basis ⟨0, by decide⟩ ⟨0, by decide⟩ x) =
      ∫ x in exStencil.leftNode ⟨0, by decide⟩..exStencil.rightNode ⟨0, by decide⟩,
        exBasis.basis ⟨0, by decide⟩ ⟨0, by decide⟩ x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have hxle : x ≤ 5 / 4 := by
      rw [Set.uIcc_of_le (le_of_lt (exStencil.leftNode_lt_rightNode ⟨0, by decide⟩))] at hx
      have hr : exStencil.rightNode ⟨0, by decide⟩ = 1 / 4 := by
        simp [exStencil_rightNode, exNodes]
      linarith [hx.2]
    rw [exTwoPhase_driftY_pos_of_le T hxle, one_mul]
  rw [hcongr, ← basisIntegral_def]
  exact exBasisIntegral_00

/-- Nonzero evaluation of `dgRateInvBlockR` on `exSignPart` mesh `0` (`γ_1^+`). -/
theorem exRateInvBlockR_00 (T : Matrix (Fin 2) (Fin 2) ℝ) :
    dgRateInvBlockR exBasis exSignPart
      (fun i a ↦ dgRateWeight exBasis (exTwoPhaseModel T).driftY i a.1 a.2)
      0 .pos (exIdxEquiv 0) (exIdxEquiv 0) = 4 := by
  rw [dgRateInvBlockR_apply]
  have hsign : exSignPart.signOf 0 (exIdxEquiv 0).1 = .pos := by
    simp [exSignPart, exIdxEquiv]
  simp only [↓reduceIte, hsign]
  change |(dgRateWeight exBasis (exTwoPhaseModel T).driftY 0 ⟨0, by decide⟩ ⟨0, by decide⟩)|⁻¹ = 4
  rw [exRateWeight_00 T]
  norm_num

end Papers.arxiv_1901_10635
end
