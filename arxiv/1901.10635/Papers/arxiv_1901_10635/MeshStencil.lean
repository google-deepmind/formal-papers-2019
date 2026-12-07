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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid

/-!
# Spatial Mesh Stencils, DG Basis Functions, and Block-Diagonal Matrices

Formalizes the spatial discretization on `[0, ℐ]` from Section 3.1 of Bean, Nguyen, O'Reilly,
and Sunkara (`arXiv:1901.10635`): the nodal stencil `x_1 < … < x_K`, meshes `𝒟_k = [x_k, x_{k+1}]`,
piecewise continuously differentiable basis functions `φ_n^k` supported on `𝒟_k`, one-sided limit
lemmas at mesh boundaries, the discontinuous Galerkin expansion `u_i(x, t)` (Eq. (15)), and the
block-diagonal mass matrix `M` and stiffness matrix `G` (Eqs. (16)--(17)), together with
invertibility of `M` from per-mesh linear independence.

## Main declarations

* `MeshStencil`: strictly increasing nodal points `0 = x_0 < … < x_{K-1} = ℐ` and meshes `𝒟_k`.
* `DGBasis`: per-mesh basis functions `φ_n^k` supported on `𝒟_k` with derivatives on `𝒟_k`.
* `tendsto_basis_nhdsLT_right`, `tendsto_basis_nhdsGT_left`,
  `tendsto_basis_nhdsLT_eq_zero_of_ne`, `tendsto_basis_nhdsGT_eq_zero_of_ne`: one-sided limits
  of basis functions at interior and exterior mesh nodes.
* `BasisIdx`, `dgApprox`, `dgApproxMesh`: global basis indexing and DG expansion (Eq. (15)).
* `massBlock`, `stiffBlock`, `massMatrix`, `stiffMatrix`, `isSymm_massMatrix`,
  `isUnit_massMatrix_of_blocks`: block-diagonal mass and derivative matrices and invertibility.

## Source correspondence

* `BNOS-030718.tex` (Section 3.1, lines 575--616, 682--686, 831--837):
  - Nodal stencil and meshes `𝒟_k = [x_k, x_{k+1}]`: `MeshStencil`.
  - Basis functions `φ_n^k` and DG expansion (Eq. (15), lines 579--582):
    `DGBasis`, `dgApprox`.
  - One-sided limits `g(x^+)` and `g(x^-)` (Eq. (21), Eq. (24)):
    `tendsto_basis_nhdsLT_right`, `tendsto_basis_nhdsGT_left`,
    `tendsto_basis_nhdsLT_eq_zero_of_ne`, `tendsto_basis_nhdsGT_eq_zero_of_ne`.
  - Block-diagonal matrices `M` and `G` (Eqs. (16)--(17), lines 612--615):
    `massBlock`, `stiffBlock`, `massMatrix`, `stiffMatrix`.
-/

public section

namespace Papers.arxiv_1901_10635

open scoped Topology
open Filter MeasureTheory

/-- A one-dimensional mesh stencil on `[0, ℐ]` with `K ≥ 2` strictly increasing nodal points
`0 = x_0 < x_1 < … < x_{K-1} = ℐ` partitioning `[0, ℐ]` into `K - 1` closed intervals. -/
structure MeshStencil (K : ℕ) where
  /-- At least two nodal points are required to form at least one mesh. -/
  two_le : 2 ≤ K
  /-- Strictly increasing sequence of nodal points `x_0, …, x_{K-1}`. -/
  nodes : Fin K → ℝ
  /-- Strict monotonicity of nodal points. -/
  strictMono : StrictMono nodes
  /-- Left boundary node `x_0 = 0`. -/
  nodes_zero : nodes ⟨0, Nat.lt_of_lt_of_le (by omega) two_le⟩ = 0

namespace MeshStencil

variable {K : ℕ} (S : MeshStencil K)

/-- Upper endpoint `ℐ = x_{K-1}` of the truncated approximation interval `[0, ℐ]`. -/
def domainUpper : ℝ :=
  S.nodes ⟨K - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by omega) S.two_le) Nat.one_pos⟩

/-- Left endpoint `x_k^L = x_k` of the `k`-th mesh `𝒟_k`. -/
def leftNode (k : Fin (K - 1)) : ℝ :=
  S.nodes ⟨k.1, by omega⟩

/-- Right endpoint `x_k^R = x_{k+1}` of the `k`-th mesh `𝒟_k`. -/
def rightNode (k : Fin (K - 1)) : ℝ :=
  S.nodes ⟨k.1 + 1, by omega⟩

/-- The `k`-th closed mesh interval `𝒟_k = [x_k, x_{k+1}]`. -/
def meshInterval (k : Fin (K - 1)) : Set ℝ :=
  Set.Icc (S.leftNode k) (S.rightNode k)

/-- Width `x_{k+1} - x_k` of the `k`-th mesh `𝒟_k`. -/
def meshWidth (k : Fin (K - 1)) : ℝ :=
  S.rightNode k - S.leftNode k

theorem domainUpper_def :
    S.domainUpper =
      S.nodes ⟨K - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by omega) S.two_le) Nat.one_pos⟩ := by
  simp only [domainUpper]

theorem leftNode_def (k : Fin (K - 1)) :
    S.leftNode k = S.nodes ⟨k.1, by omega⟩ := by
  simp only [leftNode]

theorem rightNode_def (k : Fin (K - 1)) :
    S.rightNode k = S.nodes ⟨k.1 + 1, by omega⟩ := by
  simp only [rightNode]

@[simp]
theorem mem_meshInterval_iff (k : Fin (K - 1)) (x : ℝ) :
    x ∈ S.meshInterval k ↔ S.leftNode k ≤ x ∧ x ≤ S.rightNode k :=
  Iff.rfl

theorem meshInterval_eq_Icc (k : Fin (K - 1)) :
    S.meshInterval k = Set.Icc (S.leftNode k) (S.rightNode k) := by
  ext x
  simp only [mem_meshInterval_iff, Set.mem_Icc]

theorem meshWidth_def (k : Fin (K - 1)) :
    S.meshWidth k = S.rightNode k - S.leftNode k := by
  simp only [meshWidth]

theorem leftNode_lt_rightNode (k : Fin (K - 1)) : S.leftNode k < S.rightNode k :=
  S.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1))

theorem meshWidth_pos (k : Fin (K - 1)) : 0 < S.meshWidth k :=
  sub_pos.mpr (S.leftNode_lt_rightNode k)

theorem leftNode_mem_meshInterval (k : Fin (K - 1)) : S.leftNode k ∈ S.meshInterval k :=
  Set.left_mem_Icc.mpr (le_of_lt (S.leftNode_lt_rightNode k))

theorem rightNode_mem_meshInterval (k : Fin (K - 1)) : S.rightNode k ∈ S.meshInterval k :=
  Set.right_mem_Icc.mpr (le_of_lt (S.leftNode_lt_rightNode k))

theorem leftNode_zero :
    S.leftNode ⟨0, Nat.sub_pos_of_lt S.two_le⟩ = 0 :=
  S.nodes_zero

theorem rightNode_last :
    S.rightNode ⟨K - 2, by have := S.two_le; omega⟩ = S.domainUpper := by
  simp only [rightNode, domainUpper]
  congr 1
  ext
  dsimp only
  have := S.two_le
  omega

theorem rightNode_eq_leftNode_succ {k : ℕ} (hk : k + 1 < K - 1) :
    S.rightNode ⟨k, by omega⟩ = S.leftNode ⟨k + 1, hk⟩ := by
  simp only [rightNode, leftNode]

theorem leftNode_nonneg (k : Fin (K - 1)) : 0 ≤ S.leftNode k := by
  have h0 : (⟨0, Nat.lt_of_lt_of_le (by omega) S.two_le⟩ : Fin K) ≤ ⟨k.1, by omega⟩ :=
    Fin.mk_le_mk.mpr (Nat.zero_le k.1)
  have hmono := S.strictMono.monotone h0
  rw [S.nodes_zero] at hmono
  exact hmono

theorem rightNode_le_domainUpper (k : Fin (K - 1)) : S.rightNode k ≤ S.domainUpper := by
  have hk : (⟨k.1 + 1, by omega⟩ : Fin K) ≤
      ⟨K - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by omega) S.two_le) Nat.one_pos⟩ :=
    Fin.mk_le_mk.mpr (by omega)
  exact S.strictMono.monotone hk

/-- Any point strictly inside `𝒟_k = (x_k, x_{k+1})` lies outside `𝒟_j = [x_j, x_{j+1}]`
whenever `j ≠ k`. -/
theorem notMem_meshInterval_of_mem_Ioo {j k : Fin (K - 1)} (hjk : j ≠ k) {x : ℝ}
    (hx : x ∈ Set.Ioo (S.leftNode k) (S.rightNode k)) : x ∉ S.meshInterval j := by
  intro hxj
  have hne : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (⟨j.1 + 1, by omega⟩ : Fin K) ≤ ⟨k.1, by omega⟩ :=
      Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt)
    have hnodes : S.rightNode j ≤ S.leftNode k := S.strictMono.monotone hle
    linarith [hx.1, hxj.2]
  · have hle : (⟨k.1 + 1, by omega⟩ : Fin K) ≤ ⟨j.1, by omega⟩ :=
      Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hgt)
    have hnodes : S.rightNode k ≤ S.leftNode j := S.strictMono.monotone hle
    linarith [hx.2, hxj.1]

/-- Any point `x < 0` lies outside every mesh `𝒟_j`. -/
theorem notMem_meshInterval_of_lt_zero (j : Fin (K - 1)) {x : ℝ} (hx : x < 0) :
    x ∉ S.meshInterval j := by
  intro hxj
  linarith [S.leftNode_nonneg j, hxj.1]

/-- Any point `x > ℐ` lies outside every mesh `𝒟_j`. -/
theorem notMem_meshInterval_of_domainUpper_lt (j : Fin (K - 1)) {x : ℝ} (hx : S.domainUpper < x) :
    x ∉ S.meshInterval j := by
  intro hxj
  linarith [S.rightNode_le_domainUpper j, hxj.2]

end MeshStencil

/-- Piecewise continuously differentiable discontinuous Galerkin basis on `MeshStencil K`,
with `N_k ≥ 1` nonnegative basis functions `φ_n^k` supported on `𝒟_k = [x_k, x_{k+1}]`. -/
structure DGBasis {K : ℕ} (S : MeshStencil K) where
  /-- Number `N_k` of basis functions on the `k`-th mesh. -/
  numBasis : Fin (K - 1) → ℕ
  /-- Each mesh carries at least one basis function. -/
  numBasis_pos : ∀ k, 1 ≤ numBasis k
  /-- Basis functions `φ_n^k : ℝ → ℝ`, extended by `0` outside `𝒟_k`. -/
  basis : (k : Fin (K - 1)) → Fin (numBasis k) → ℝ → ℝ
  /-- Spatial derivative `∂_x φ_n^k` on `𝒟_k`. -/
  basisDeriv : (k : Fin (K - 1)) → Fin (numBasis k) → ℝ → ℝ
  /-- Nonnegativity `φ_n^k(x) ≥ 0` on `𝒟_k`. -/
  basis_nonneg : ∀ k n x, x ∈ S.meshInterval k → 0 ≤ basis k n x
  /-- Vanishing outside the `k`-th mesh `𝒟_k`. -/
  support_subset : ∀ k n x, x ∉ S.meshInterval k → basis k n x = 0
  /-- Differentiability within `𝒟_k`. -/
  hasDerivAt_within : ∀ k n x, x ∈ S.meshInterval k →
    HasDerivWithinAt (basis k n) (basisDeriv k n x) (S.meshInterval k) x
  /-- Continuity of the derivative on `𝒟_k`. -/
  continuousOn_basisDeriv : ∀ k n, ContinuousOn (basisDeriv k n) (S.meshInterval k)

namespace DGBasis

variable {K : ℕ} {S : MeshStencil K} (B : DGBasis S)

theorem continuousOn_basis (k : Fin (K - 1)) (n : Fin (B.numBasis k)) :
    ContinuousOn (B.basis k n) (S.meshInterval k) :=
  fun x hx ↦ (B.hasDerivAt_within k n x hx).continuousWithinAt

/-- Left-hand limit `φ_n^k(x_{k+1}^-) = φ_n^k(x_{k+1})` at the right endpoint of `𝒟_k`. -/
theorem tendsto_basis_nhdsLT_right (k : Fin (K - 1)) (n : Fin (B.numBasis k)) :
    Tendsto (B.basis k n) (𝓝[<] S.rightNode k) (𝓝 (B.basis k n (S.rightNode k))) := by
  have hcont := B.continuousOn_basis k n (S.rightNode k) (S.rightNode_mem_meshInterval k)
  refine hcont.tendsto.mono_left ?_
  rw [nhdsWithin_le_iff]
  have hmem : Set.Ioo (S.leftNode k) (S.rightNode k) ∈ 𝓝[<] S.rightNode k :=
    Ioo_mem_nhdsLT (S.leftNode_lt_rightNode k)
  exact Filter.mem_of_superset hmem Set.Ioo_subset_Icc_self

/-- Right-hand limit `φ_n^k(x_k^+) = φ_n^k(x_k)` at the left endpoint of `𝒟_k`. -/
theorem tendsto_basis_nhdsGT_left (k : Fin (K - 1)) (n : Fin (B.numBasis k)) :
    Tendsto (B.basis k n) (𝓝[>] S.leftNode k) (𝓝 (B.basis k n (S.leftNode k))) := by
  have hcont := B.continuousOn_basis k n (S.leftNode k) (S.leftNode_mem_meshInterval k)
  refine hcont.tendsto.mono_left ?_
  rw [nhdsWithin_le_iff]
  have hmem : Set.Ioo (S.leftNode k) (S.rightNode k) ∈ 𝓝[>] S.leftNode k :=
    Ioo_mem_nhdsGT (S.leftNode_lt_rightNode k)
  exact Filter.mem_of_superset hmem Set.Ioo_subset_Icc_self

/-- For `j ≠ k`, `φ_n^j(x_{k+1}^-) = 0` because `φ_n^j` vanishes on `(x_k, x_{k+1})`. -/
theorem tendsto_basis_nhdsLT_eq_zero_of_ne {j k : Fin (K - 1)} (hjk : j ≠ k)
    (n : Fin (B.numBasis j)) :
    Tendsto (B.basis j n) (𝓝[<] S.rightNode k) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  have hmem : Set.Ioo (S.leftNode k) (S.rightNode k) ∈ 𝓝[<] S.rightNode k :=
    Ioo_mem_nhdsLT (S.leftNode_lt_rightNode k)
  exact Filter.mem_of_superset hmem fun x hx ↦
    (B.support_subset j n x (S.notMem_meshInterval_of_mem_Ioo hjk hx)).symm

/-- For `j ≠ k`, `φ_n^j(x_k^+) = 0` because `φ_n^j` vanishes on `(x_k, x_{k+1})`. -/
theorem tendsto_basis_nhdsGT_eq_zero_of_ne {j k : Fin (K - 1)} (hjk : j ≠ k)
    (n : Fin (B.numBasis j)) :
    Tendsto (B.basis j n) (𝓝[>] S.leftNode k) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  have hmem : Set.Ioo (S.leftNode k) (S.rightNode k) ∈ 𝓝[>] S.leftNode k :=
    Ioo_mem_nhdsGT (S.leftNode_lt_rightNode k)
  exact Filter.mem_of_superset hmem fun x hx ↦
    (B.support_subset j n x (S.notMem_meshInterval_of_mem_Ioo hjk hx)).symm

/-- Exterior left-hand limit `φ_n^j(0^-) = 0` at the left domain boundary. -/
theorem tendsto_basis_nhdsLT_zero (j : Fin (K - 1)) (n : Fin (B.numBasis j)) :
    Tendsto (B.basis j n) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  exact Filter.mem_of_superset self_mem_nhdsWithin fun x hx ↦
    (B.support_subset j n x (S.notMem_meshInterval_of_lt_zero j hx)).symm

/-- Exterior right-hand limit `φ_n^j(ℐ^+) = 0` at the right domain boundary. -/
theorem tendsto_basis_nhdsGT_domainUpper (j : Fin (K - 1)) (n : Fin (B.numBasis j)) :
    Tendsto (B.basis j n) (𝓝[>] S.domainUpper) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  exact Filter.mem_of_superset self_mem_nhdsWithin fun x hx ↦
    (B.support_subset j n x (S.notMem_meshInterval_of_domainUpper_lt j hx)).symm

end DGBasis

/-- Global basis index `(k, n)` pairing a mesh index `k : Fin (K - 1)` with a local basis
index `n : Fin (numBasis k)`. -/
abbrev BasisIdx {K : ℕ} (numBasis : Fin (K - 1) → ℕ) : Type :=
  (k : Fin (K - 1)) × Fin (numBasis k)

section ExpansionAndMatrices

variable {K : ℕ} {S : MeshStencil K} (B : DGBasis S)

/-- Discontinuous Galerkin expansion `u_i(x, t) = ∑_{k=1}^{K-1} ∑_{n=1}^{N_k} α_{i,n}^k(t) φ_n^k(x)`
(Eq. (15), `BNOS-030718.tex:579-582`). -/
def dgApprox (α : ℝ → BasisIdx B.numBasis → ℝ) (t x : ℝ) : ℝ :=
  ∑ k : Fin (K - 1), ∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * B.basis k n x

/-- Restriction `u_i^k(x, t) = ∑_{n=1}^{N_k} α_{i,n}^k(t) φ_n^k(x)` of `u_i` to mesh `𝒟_k`. -/
def dgApproxMesh (α : ℝ → BasisIdx B.numBasis → ℝ) (k : Fin (K - 1)) (t x : ℝ) : ℝ :=
  ∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * B.basis k n x

theorem dgApprox_def (α : ℝ → BasisIdx B.numBasis → ℝ) (t x : ℝ) :
    dgApprox B α t x = ∑ k : Fin (K - 1), ∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * B.basis k n x := by
  simp only [dgApprox]

theorem dgApproxMesh_def (α : ℝ → BasisIdx B.numBasis → ℝ) (k : Fin (K - 1)) (t x : ℝ) :
    dgApproxMesh B α k t x = ∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * B.basis k n x := by
  simp only [dgApproxMesh]

/-- On the open interior `(x_k, x_{k+1})`, `dgApprox` reduces to the single-mesh sum
`dgApproxMesh`. -/
theorem dgApprox_eq_dgApproxMesh_of_mem_Ioo (α : ℝ → BasisIdx B.numBasis → ℝ)
    {k : Fin (K - 1)} {x : ℝ} (hx : x ∈ Set.Ioo (S.leftNode k) (S.rightNode k)) (t : ℝ) :
    dgApprox B α t x = dgApproxMesh B α k t x := by
  rw [dgApprox_def, dgApproxMesh_def]
  refine Finset.sum_eq_single k ?_ ?_
  · intro j _ hjk
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [B.support_subset j n x (S.notMem_meshInterval_of_mem_Ioo hjk hx), mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Left-hand limit `u_i(x_{k+1}^-, t) = ∑_n α_{i,n}^k(t) φ_n^k(x_{k+1})` (Eq. (24)). -/
theorem tendsto_dgApprox_nhdsLT_right (α : ℝ → BasisIdx B.numBasis → ℝ)
    (k : Fin (K - 1)) (t : ℝ) :
    Tendsto (dgApprox B α t) (𝓝[<] S.rightNode k)
      (𝓝 (∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * B.basis k n (S.rightNode k))) := by
  have hlim : Tendsto (dgApprox B α t) (𝓝[<] S.rightNode k)
      (𝓝 (∑ j : Fin (K - 1), ∑ n : Fin (B.numBasis j),
        α t ⟨j, n⟩ * (if j = k then B.basis j n (S.rightNode j) else 0))) := by
    refine tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun n _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      exact tendsto_const_nhds.mul (B.tendsto_basis_nhdsLT_right j n)
    · simp only [hjk, ↓reduceIte, mul_zero]
      have h0 : Tendsto (fun x ↦ α t ⟨j, n⟩ * B.basis j n x) (𝓝[<] S.rightNode k)
          (𝓝 (α t ⟨j, n⟩ * 0)) :=
        tendsto_const_nhds.mul (B.tendsto_basis_nhdsLT_eq_zero_of_ne hjk n)
      simpa only [mul_zero] using h0
  have hsum : (∑ j : Fin (K - 1), ∑ n : Fin (B.numBasis j),
      α t ⟨j, n⟩ * (if j = k then B.basis j n (S.rightNode j) else 0)) =
      ∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * B.basis k n (S.rightNode k) := by
    trans (∑ j : Fin (K - 1),
        if j = k then ∑ n : Fin (B.numBasis j), α t ⟨j, n⟩ * B.basis j n (S.rightNode j) else 0)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = k
      · simp [hj]
      · simp [hj]
    · simp
  rw [hsum] at hlim
  exact hlim

/-- Right-hand limit `u_i(x_k^+, t) = ∑_n α_{i,n}^k(t) φ_n^k(x_k)`. -/
theorem tendsto_dgApprox_nhdsGT_left (α : ℝ → BasisIdx B.numBasis → ℝ)
    (k : Fin (K - 1)) (t : ℝ) :
    Tendsto (dgApprox B α t) (𝓝[>] S.leftNode k)
      (𝓝 (∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * B.basis k n (S.leftNode k))) := by
  have hlim : Tendsto (dgApprox B α t) (𝓝[>] S.leftNode k)
      (𝓝 (∑ j : Fin (K - 1), ∑ n : Fin (B.numBasis j),
        α t ⟨j, n⟩ * (if j = k then B.basis j n (S.leftNode j) else 0))) := by
    refine tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun n _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      exact tendsto_const_nhds.mul (B.tendsto_basis_nhdsGT_left j n)
    · simp only [hjk, ↓reduceIte, mul_zero]
      have h0 : Tendsto (fun x ↦ α t ⟨j, n⟩ * B.basis j n x) (𝓝[>] S.leftNode k)
          (𝓝 (α t ⟨j, n⟩ * 0)) :=
        tendsto_const_nhds.mul (B.tendsto_basis_nhdsGT_eq_zero_of_ne hjk n)
      simpa only [mul_zero] using h0
  have hsum : (∑ j : Fin (K - 1), ∑ n : Fin (B.numBasis j),
      α t ⟨j, n⟩ * (if j = k then B.basis j n (S.leftNode j) else 0)) =
      ∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * B.basis k n (S.leftNode k) := by
    trans (∑ j : Fin (K - 1),
        if j = k then ∑ n : Fin (B.numBasis j), α t ⟨j, n⟩ * B.basis j n (S.leftNode j) else 0)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = k
      · simp [hj]
      · simp [hj]
    · simp
  rw [hsum] at hlim
  exact hlim

/-- Exterior left-hand limit `u_i(0^-, t) = 0`. -/
theorem tendsto_dgApprox_nhdsLT_zero (α : ℝ → BasisIdx B.numBasis → ℝ) (t : ℝ) :
    Tendsto (dgApprox B α t) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
  have hlim : Tendsto (dgApprox B α t) (𝓝[<] (0 : ℝ))
      (𝓝 (∑ j : Fin (K - 1), ∑ n : Fin (B.numBasis j), α t ⟨j, n⟩ * 0)) :=
    tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun n _ ↦
      tendsto_const_nhds.mul (B.tendsto_basis_nhdsLT_zero j n)
  simpa using hlim

/-- Exterior right-hand limit `u_i(ℐ^+, t) = 0`. -/
theorem tendsto_dgApprox_nhdsGT_domainUpper (α : ℝ → BasisIdx B.numBasis → ℝ) (t : ℝ) :
    Tendsto (dgApprox B α t) (𝓝[>] S.domainUpper) (𝓝 0) := by
  have hlim : Tendsto (dgApprox B α t) (𝓝[>] S.domainUpper)
      (𝓝 (∑ j : Fin (K - 1), ∑ n : Fin (B.numBasis j), α t ⟨j, n⟩ * 0)) :=
    tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun n _ ↦
      tendsto_const_nhds.mul (B.tendsto_basis_nhdsGT_domainUpper j n)
  simpa using hlim

/-- Local `N_k × N_k` mass matrix block `[M^k]_{mn} = ∫_{𝒟_k} φ_m^k(x) φ_n^k(x) dx`. -/
noncomputable def massBlock (k : Fin (K - 1)) :
    Matrix (Fin (B.numBasis k)) (Fin (B.numBasis k)) ℝ :=
  Matrix.of fun m n ↦ ∫ x in S.leftNode k..S.rightNode k, B.basis k m x * B.basis k n x

/-- Local `N_k × N_k` derivative/stiffness block `[G^k]_{mn} = ∫_{𝒟_k} φ_m^k(x) ∂_x φ_n^k(x) dx`. -/
noncomputable def stiffBlock (k : Fin (K - 1)) :
    Matrix (Fin (B.numBasis k)) (Fin (B.numBasis k)) ℝ :=
  Matrix.of fun m n ↦ ∫ x in S.leftNode k..S.rightNode k, B.basis k m x * B.basisDeriv k n x

@[simp]
theorem massBlock_apply (k : Fin (K - 1)) (m n : Fin (B.numBasis k)) :
    massBlock B k m n = ∫ x in S.leftNode k..S.rightNode k, B.basis k m x * B.basis k n x := by
  simp only [massBlock, Matrix.of_apply]

@[simp]
theorem stiffBlock_apply (k : Fin (K - 1)) (m n : Fin (B.numBasis k)) :
    stiffBlock B k m n =
      ∫ x in S.leftNode k..S.rightNode k, B.basis k m x * B.basisDeriv k n x := by
  simp only [stiffBlock, Matrix.of_apply]

/-- Symmetry of each local mass matrix block `M^k`. -/
theorem isSymm_massBlock (k : Fin (K - 1)) : (massBlock B k).IsSymm := by
  ext m n
  simp only [Matrix.transpose_apply, massBlock_apply, mul_comm]

/-- Global `N × N` block-diagonal mass matrix `M = diag(M^1, …, M^{K-1})`. -/
noncomputable def massMatrix : Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) ℝ :=
  Matrix.of fun a b ↦
    if h : a.1 = b.1 then massBlock B a.1 a.2 (h ▸ b.2) else 0

/-- Global `N × N` block-diagonal derivative matrix `G = diag(G^1, …, G^{K-1})`. -/
noncomputable def stiffMatrix : Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) ℝ :=
  Matrix.of fun a b ↦
    if h : a.1 = b.1 then stiffBlock B a.1 a.2 (h ▸ b.2) else 0

@[simp]
theorem massMatrix_diag_apply (k : Fin (K - 1)) (m n : Fin (B.numBasis k)) :
    massMatrix B ⟨k, m⟩ ⟨k, n⟩ = massBlock B k m n := by
  simp [massMatrix]

theorem massMatrix_offDiag_apply {a b : BasisIdx B.numBasis} (hab : a.1 ≠ b.1) :
    massMatrix B a b = 0 := by
  simp [massMatrix, hab]

@[simp]
theorem stiffMatrix_diag_apply (k : Fin (K - 1)) (m n : Fin (B.numBasis k)) :
    stiffMatrix B ⟨k, m⟩ ⟨k, n⟩ = stiffBlock B k m n := by
  simp [stiffMatrix]

theorem stiffMatrix_offDiag_apply {a b : BasisIdx B.numBasis} (hab : a.1 ≠ b.1) :
    stiffMatrix B a b = 0 := by
  simp [stiffMatrix, hab]

/-- Symmetry of the global block-diagonal mass matrix `M`. -/
theorem isSymm_massMatrix : (massMatrix B).IsSymm := by
  ext ⟨k₁, m₁⟩ ⟨k₂, m₂⟩
  by_cases h : k₁ = k₂
  · subst h
    simp only [Matrix.transpose_apply, massMatrix_diag_apply, massBlock_apply, mul_comm]
  · have h' : k₂ ≠ k₁ := Ne.symm h
    simp [massMatrix, h, h']

/-- Block-diagonal assembly of per-mesh square matrices `A_k`. -/
def blockDiag {N : Fin (K - 1) → ℕ}
    (A : ∀ k : Fin (K - 1), Matrix (Fin (N k)) (Fin (N k)) ℝ) :
    Matrix (BasisIdx N) (BasisIdx N) ℝ :=
  Matrix.of fun a b ↦
    if h : a.1 = b.1 then A a.1 a.2 (h ▸ b.2) else 0

@[simp]
theorem blockDiag_diag_apply {N : Fin (K - 1) → ℕ}
    (A : ∀ k : Fin (K - 1), Matrix (Fin (N k)) (Fin (N k)) ℝ)
    (k : Fin (K - 1)) (m n : Fin (N k)) :
    blockDiag A ⟨k, m⟩ ⟨k, n⟩ = A k m n := by
  simp [blockDiag]

theorem blockDiag_offDiag_apply {N : Fin (K - 1) → ℕ}
    (A : ∀ k : Fin (K - 1), Matrix (Fin (N k)) (Fin (N k)) ℝ)
    {a b : BasisIdx N} (hab : a.1 ≠ b.1) :
    blockDiag A a b = 0 := by
  simp [blockDiag, hab]

/-- Product of two block-diagonal matrices is the block-diagonal assembly of block products. -/
theorem blockDiag_mul {N : Fin (K - 1) → ℕ}
    (A C : ∀ k : Fin (K - 1), Matrix (Fin (N k)) (Fin (N k)) ℝ) :
    blockDiag A * blockDiag C = blockDiag (fun k ↦ A k * C k) := by
  ext ⟨k₁, m₁⟩ ⟨k₂, m₂⟩
  simp only [Matrix.mul_apply, blockDiag, Matrix.of_apply]
  rw [Fintype.sum_sigma]
  by_cases h : k₁ = k₂
  · subst h
    simp only [↓reduceDIte]
    refine (Finset.sum_eq_single k₁ ?_ ?_).trans ?_
    · intro k _ hk
      have hk' : k₁ ≠ k := Ne.symm hk
      simp [hk, hk']
    · intro hk
      exact absurd (Finset.mem_univ k₁) hk
    · simp
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk1 : k₁ = k
    · subst hk1
      simp [h]
    · simp [hk1]

/-- The block-diagonal assembly of identity blocks is the identity matrix. -/
theorem blockDiag_one {N : Fin (K - 1) → ℕ} :
    blockDiag (fun k : Fin (K - 1) ↦ (1 : Matrix (Fin (N k)) (Fin (N k)) ℝ)) = 1 := by
  ext ⟨k₁, m₁⟩ ⟨k₂, m₂⟩
  by_cases h : k₁ = k₂
  · subst h
    simp [blockDiag, Matrix.one_apply]
  · have hne : (⟨k₁, m₁⟩ : BasisIdx N) ≠ ⟨k₂, m₂⟩ := by
      intro heq
      exact h (congrArg Sigma.fst heq)
    simp [blockDiag, Matrix.one_apply, h, hne]

/-- If every local mass block `M^k` is invertible (`IsUnit`), then the global mass matrix `M`
is invertible (`IsUnit`). -/
theorem isUnit_massMatrix_of_blocks
    (hinv : ∀ k : Fin (K - 1), IsUnit (massBlock B k)) :
    IsUnit (massMatrix B) := by
  have hmasseq : massMatrix B = blockDiag (massBlock B) := rfl
  rw [hmasseq]
  choose invs hinvs using fun k ↦ (isUnit_iff_exists_inv.mp (hinv k))
  rw [isUnit_iff_exists_inv]
  refine ⟨blockDiag invs, ?_⟩
  rw [blockDiag_mul]
  have heq : (fun k ↦ massBlock B k * invs k) =
      (fun k : Fin (K - 1) ↦ (1 : Matrix (Fin (B.numBasis k)) (Fin (B.numBasis k)) ℝ)) :=
    funext hinvs
  rw [heq, blockDiag_one]

end ExpansionAndMatrices

end Papers.arxiv_1901_10635
end
