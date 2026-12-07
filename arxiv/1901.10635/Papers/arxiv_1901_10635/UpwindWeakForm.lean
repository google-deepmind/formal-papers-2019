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

public import Papers.arxiv_1901_10635.MeshStencil

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring

/-!
# Upwind Flux, Block-Tridiagonal Flux Matrix, Weak Formulation, and Conservation

Formalizes Section 3.1 of Bean, Nguyen, O'Reilly, and Sunkara (`arXiv:1901.10635`): the basis
integral ratio `η_{ℓ,k}` (Eq. (19)), the upwind numerical flux `f_i^*(x, t)` (Eqs. (18), (20)),
the block-tridiagonal flux matrix `F_i` (for both `c_i > 0` and `c_i < 0`), Lemma 3.1 (Eq. (22))
expressing `[∑_j α_i^j(t) F_i^{jk}]_m = -[f_i^*(x, t) φ_m^k(x)]_{x_k^L}^{x_k^R}`, Theorem 3.2
(Eq. (26)) deriving the ODE system for the DG coefficient vectors `α_i(t)` from the weak form of
the advection-reaction PDE (Eq. (14)), and the repaired mass-conservation law for Remark 3.3.

## Main declarations

* `basisIntegral`, `etaRatio`: basis integrals and adjustment ratio `η_{ℓ,k}` (Eq. (19)).
* `upwindFluxLeft`, `upwindFluxRight`, `fluxJump`, `fluxBlock`, `fluxMatrix`: nodal upwind fluxes
  (Eq. (20)) and block-tridiagonal flux matrix `F_i`.
* `rowVec_mul_fluxMatrix_eq_neg_fluxJump`: Lemma 3.1 (Eq. (22)) for both `c_i > 0` and `c_i < 0`
  (including the boundary cases `k = 0` for `c_i > 0` and `k = K - 2` for `c_i < 0` with zero
  exterior upwind inflow).
* `dgWeakForm_to_ode_system`, `dgWeakForm_integral_to_ode_system`,
  `dgWeakForm_pde_to_ode_system`: Theorem 3.2 (Eq. (26)) deriving the ODE weak formulation
  `d/dt α_i(t) = ∑_j α_j(t) T_{ji} + c_i α_i(t) (G + F_i) M⁻¹` from PDE test projections and
  integration by parts.
* `dg_totalMass_deriv_eq_zero_of_weight_annihilated`, `dg_scalar_totalMass_conserved`,
  `dg_totalMass_conserved`: repaired conservation law for Remark 3.3 showing conservation of
  total probability mass `∑_i ∫_0^ℐ u_i(x, t) dx` under generator annihilation of basis-integral
  weights and row-sum-zero `T`.

## Source correspondence

* `BNOS-030718.tex` (Section 3.1, lines 617--961):
  - Eqs. (18)--(20) (lines 627--678): `etaRatio`, `upwindFluxLeft`, `upwindFluxRight`.
  - Block-tridiagonal matrix `F_i` (lines 717--797): `fluxBlock`, `fluxMatrix`.
  - Lemma 3.1 (Eq. (22), `eqn:lemma`, lines 799--848): `rowVec_mul_fluxMatrix_eq_neg_fluxJump`.
  - Theorem 3.2 (Eq. (26), `eqn:wf`, lines 850--936): `dgWeakForm_to_ode_system`,
    `dgWeakForm_integral_to_ode_system`, `dgWeakForm_pde_to_ode_system`.
  - Remark 3.3 (`rem:conserv`, lines 938--960): `dg_totalMass_deriv_eq_zero_of_weight_annihilated`,
    `dg_scalar_totalMass_conserved`, `dg_totalMass_conserved`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the analysis and counterexample concerning the
hypotheses of Remark 3.3 (lines 938--952).
-/

public section

namespace Papers.arxiv_1901_10635

open MeasureTheory

section FluxAndWeakForm

variable {K : ℕ} {S : MeshStencil K} (B : DGBasis S)

/-- Integral `∫_{𝒟_k} φ_n^k(x) dx` of the `n`-th basis function on mesh `𝒟_k`. -/
noncomputable def basisIntegral (k : Fin (K - 1)) (n : Fin (B.numBasis k)) : ℝ :=
  ∫ x in S.leftNode k..S.rightNode k, B.basis k n x

/-- Mesh-to-mesh adjustment ratio `η_{ℓ, k} = (∫_{𝒟_k} φ_m^k(x) dx) / (∫_{𝒟_ℓ} φ_n^ℓ(x) dx)`
for canonical index `0` on each mesh (Section 3.1, Eq. (19), `BNOS-030718.tex:650-655`; assumes
independence of choice of local basis index when multiple basis functions exist). -/
noncomputable def etaRatio (ℓ k : Fin (K - 1)) : ℝ :=
  let m0 : Fin (B.numBasis k) := ⟨0, B.numBasis_pos k⟩
  let n0 : Fin (B.numBasis ℓ) := ⟨0, B.numBasis_pos ℓ⟩
  basisIntegral B k m0 / basisIntegral B ℓ n0

/-- Upwind numerical flux `f_i^*(x_k^L, t)` at the left endpoint of mesh `𝒟_k` (Eqs. (18), (20),
`BNOS-030718.tex:627-678`).
For `c_i > 0` and `k ≥ 1`, `f_i^*(x_k^L, t) = η_{k-1, k} u_i(x_k^{L-}, t)`; for `c_i > 0` and
`k = 0` (`x_0 = 0`), the exterior upwind limit `u_i(0^-, t)` vanishes, giving `0`. For `c_i < 0`,
`f_i^*(x_k^L, t) = u_i(x_k^{L+}, t)`. -/
noncomputable def upwindFluxLeft (c : ℝ) (α : ℝ → BasisIdx B.numBasis → ℝ)
    (k : Fin (K - 1)) (t : ℝ) : ℝ :=
  if 0 < c then
    if hk : 0 < k.1 then
      let kPred : Fin (K - 1) := ⟨k.1 - 1, by omega⟩
      etaRatio B kPred k *
        ∑ n : Fin (B.numBasis kPred), α t ⟨kPred, n⟩ * B.basis kPred n (S.rightNode kPred)
    else
      0
  else if c < 0 then
    ∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * B.basis k n (S.leftNode k)
  else
    0

/-- Upwind numerical flux `f_i^*(x_k^R, t)` at the right endpoint of mesh `𝒟_k` (Eqs. (18), (20),
`BNOS-030718.tex:627-678`).
For `c_i > 0`, `f_i^*(x_k^R, t) = u_i(x_k^{R-}, t)`. For `c_i < 0` and
`k + 1 < K - 1`, `f_i^*(x_k^R, t) = η_{k+1, k} u_i(x_k^{R+}, t)`; at the upper boundary
`k = K - 2` (`x_{K-1} = ℐ`), the exterior upwind limit `u_i(ℐ^+, t)` vanishes, giving `0`. -/
noncomputable def upwindFluxRight (c : ℝ) (α : ℝ → BasisIdx B.numBasis → ℝ)
    (k : Fin (K - 1)) (t : ℝ) : ℝ :=
  if 0 < c then
    ∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * B.basis k n (S.rightNode k)
  else if c < 0 then
    if hk : k.1 + 1 < K - 1 then
      let kSucc : Fin (K - 1) := ⟨k.1 + 1, hk⟩
      etaRatio B kSucc k *
        ∑ n : Fin (B.numBasis kSucc), α t ⟨kSucc, n⟩ * B.basis kSucc n (S.leftNode kSucc)
    else
      0
  else
    0

/-- Boundary flux jump `[f_i^*(x, t) φ_m^k(x)]_{x_k^L}^{x_k^R} = f_i^*(x_k^R, t) φ_m^k(x_k^R) -
f_i^*(x_k^L, t) φ_m^k(x_k^L)`. -/
noncomputable def fluxJump (c : ℝ) (α : ℝ → BasisIdx B.numBasis → ℝ)
    (k : Fin (K - 1)) (m : Fin (B.numBasis k)) (t : ℝ) : ℝ :=
  upwindFluxRight B c α k t * B.basis k m (S.rightNode k) -
    upwindFluxLeft B c α k t * B.basis k m (S.leftNode k)

/-- Sub-block `F_i^{j, k}` of size `N_j × N_k` in the block-tridiagonal upwind flux matrix `F_i`
(Section 3.1, lines 739--797). -/
noncomputable def fluxBlock (c : ℝ) (j k : Fin (K - 1)) :
    Matrix (Fin (B.numBasis j)) (Fin (B.numBasis k)) ℝ :=
  if 0 < c then
    if j.1 + 1 = k.1 then
      Matrix.of fun n m ↦ etaRatio B j k * B.basis j n (S.rightNode j) * B.basis k m (S.leftNode k)
    else if j = k then
      Matrix.of fun n m ↦ -B.basis j n (S.rightNode j) * B.basis k m (S.rightNode k)
    else
      0
  else if c < 0 then
    if j.1 = k.1 + 1 then
      Matrix.of fun n m ↦ -etaRatio B j k * B.basis j n (S.leftNode j) * B.basis k m (S.rightNode k)
    else if j = k then
      Matrix.of fun n m ↦ B.basis j n (S.leftNode j) * B.basis k m (S.leftNode k)
    else
      0
  else
    0

/-- Global `N × N` block-tridiagonal flux matrix `F_i` assembled from `fluxBlock B c j k`. -/
noncomputable def fluxMatrix (c : ℝ) :
    Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) ℝ :=
  Matrix.of fun a b ↦ fluxBlock B c a.1 b.1 a.2 b.2

theorem basisIntegral_def (k : Fin (K - 1)) (n : Fin (B.numBasis k)) :
    basisIntegral B k n = ∫ x in S.leftNode k..S.rightNode k, B.basis k n x := by
  simp only [basisIntegral]

theorem etaRatio_def (ℓ k : Fin (K - 1)) :
    etaRatio B ℓ k =
      basisIntegral B k ⟨0, B.numBasis_pos k⟩ / basisIntegral B ℓ ⟨0, B.numBasis_pos ℓ⟩ := by
  simp only [etaRatio]

@[simp]
theorem fluxMatrix_apply (c : ℝ) (a b : BasisIdx B.numBasis) :
    fluxMatrix B c a b = fluxBlock B c a.1 b.1 a.2 b.2 := by
  simp only [fluxMatrix, Matrix.of_apply]

theorem fluxBlock_pos_succ {c : ℝ} (hc : 0 < c) {k : Fin (K - 1)} (hk : 0 < k.1) :
    let kPred : Fin (K - 1) := ⟨k.1 - 1, by omega⟩
    fluxBlock B c kPred k =
      Matrix.of fun n m ↦
        etaRatio B kPred k * B.basis kPred n (S.rightNode kPred) * B.basis k m (S.leftNode k) := by
  intro kPred
  have h1 : kPred.1 + 1 = k.1 := by dsimp [kPred]; omega
  simp [fluxBlock, hc, h1]

theorem fluxBlock_pos_diag {c : ℝ} (hc : 0 < c) (k : Fin (K - 1)) :
    fluxBlock B c k k =
      Matrix.of fun n m ↦ -B.basis k n (S.rightNode k) * B.basis k m (S.rightNode k) := by
  have hne : ¬ (k.1 + 1 = k.1) := by omega
  simp [fluxBlock, hc]

theorem fluxBlock_pos_of_ne {c : ℝ} (hc : 0 < c) {j k : Fin (K - 1)}
    (h1 : j.1 + 1 ≠ k.1) (h2 : j ≠ k) :
    fluxBlock B c j k = 0 := by
  simp [fluxBlock, hc, h1, h2]

theorem fluxBlock_neg_pred {c : ℝ} (hc : c < 0) {k : Fin (K - 1)} (hk : k.1 + 1 < K - 1) :
    let kSucc : Fin (K - 1) := ⟨k.1 + 1, hk⟩
    fluxBlock B c kSucc k =
      Matrix.of fun n m ↦
        -etaRatio B kSucc k * B.basis kSucc n (S.leftNode kSucc) * B.basis k m (S.rightNode k) := by
  intro kSucc
  have h1 : kSucc.1 = k.1 + 1 := rfl
  simp [fluxBlock, not_lt.mpr (le_of_lt hc), hc, h1]

theorem fluxBlock_neg_diag {c : ℝ} (hc : c < 0) (k : Fin (K - 1)) :
    fluxBlock B c k k =
      Matrix.of fun n m ↦ B.basis k n (S.leftNode k) * B.basis k m (S.leftNode k) := by
  have hne : ¬ (k.1 = k.1 + 1) := by omega
  simp [fluxBlock, not_lt.mpr (le_of_lt hc), hc]

theorem fluxBlock_neg_of_ne {c : ℝ} (hc : c < 0) {j k : Fin (K - 1)}
    (h1 : j.1 ≠ k.1 + 1) (h2 : j ≠ k) :
    fluxBlock B c j k = 0 := by
  simp [fluxBlock, not_lt.mpr (le_of_lt hc), hc, h1, h2]

/-- **Lemma 3.1 (Eq. (22), `eqn:lemma`, `BNOS-030718.tex:799-848`)**:
For every drift `c ≠ 0`, mesh `k`, and local basis index `m`, the `(k, m)` entry of `α(t) F_i`
equals `-[f_i^*(x, t) φ_m^k(x)]_{x_k^L}^{x_k^R}`. This holds on every mesh `k = 0, …, K - 2`,
with the boundary flux `f_i^*(0^L, t) = 0` for `c > 0` and `f_i^*(ℐ^R, t) = 0` for `c < 0`
determined by the exterior support vanishing of `φ_n^j`. -/
theorem rowVec_mul_fluxMatrix_eq_neg_fluxJump {c : ℝ} (hc : c ≠ 0)
    (α : ℝ → BasisIdx B.numBasis → ℝ) (k : Fin (K - 1)) (m : Fin (B.numBasis k)) (t : ℝ) :
    (∑ j : Fin (K - 1), ∑ n : Fin (B.numBasis j), α t ⟨j, n⟩ * fluxBlock B c j k n m) =
      -fluxJump B c α k m t := by
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hnpos : ¬ (0 < c) := not_lt.mpr (le_of_lt hc_neg)
    rw [fluxJump, upwindFluxRight, upwindFluxLeft]
    simp only [hnpos, hc_neg, ↓reduceIte]
    by_cases hk : k.1 + 1 < K - 1
    · let kSucc : Fin (K - 1) := ⟨k.1 + 1, hk⟩
      have hne : kSucc ≠ k := by
        intro heq
        have hval : kSucc.1 = k.1 := congrArg Fin.val heq
        dsimp [kSucc] at hval
        omega
      have hsplit : (∑ j : Fin (K - 1), ∑ n : Fin (B.numBasis j),
          α t ⟨j, n⟩ * fluxBlock B c j k n m) =
          (∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * fluxBlock B c k k n m) +
            (∑ n : Fin (B.numBasis kSucc), α t ⟨kSucc, n⟩ * fluxBlock B c kSucc k n m) := by
        rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin (K - 1))) _ (Finset.mem_univ k)]
        have hkSucc_mem : kSucc ∈ Finset.univ.erase k :=
          Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        rw [← Finset.sum_erase_add _ _ hkSucc_mem]
        have hzero : ∑ j ∈ (Finset.univ.erase k).erase kSucc,
            ∑ n : Fin (B.numBasis j), α t ⟨j, n⟩ * fluxBlock B c j k n m = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun n _ ↦ ?_
          have hj1 : j ≠ kSucc := (Finset.mem_erase.mp hj).1
          have hj2 : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hjne : j.1 ≠ k.1 + 1 := fun h ↦ hj1 (Fin.ext h)
          rw [fluxBlock_neg_of_ne B hc_neg hjne hj2, Matrix.zero_apply, mul_zero]
        rw [hzero, zero_add, add_comm]
      rw [hsplit, fluxBlock_neg_diag B hc_neg k, fluxBlock_neg_pred B hc_neg hk]
      simp only [Matrix.of_apply, hk, ↓reduceDIte]
      calc
        (∑ n : Fin (B.numBasis k),
            α t ⟨k, n⟩ * (B.basis k n (S.leftNode k) * B.basis k m (S.leftNode k))) +
            (∑ n : Fin (B.numBasis kSucc),
              α t ⟨kSucc, n⟩ *
                (-etaRatio B kSucc k * B.basis kSucc n (S.leftNode kSucc) *
                  B.basis k m (S.rightNode k)))
            = (∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * B.basis k n (S.leftNode k)) *
                  B.basis k m (S.leftNode k) -
                (etaRatio B kSucc k *
                  ∑ n : Fin (B.numBasis kSucc),
                    α t ⟨kSucc, n⟩ * B.basis kSucc n (S.leftNode kSucc)) *
                  B.basis k m (S.rightNode k) := by
              have h1 : (∑ n : Fin (B.numBasis k),
                  α t ⟨k, n⟩ * (B.basis k n (S.leftNode k) * B.basis k m (S.leftNode k))) =
                  (∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * B.basis k n (S.leftNode k)) *
                    B.basis k m (S.leftNode k) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun n _ ↦ by ring
              have h2 : (∑ n : Fin (B.numBasis kSucc),
                  α t ⟨kSucc, n⟩ * (-etaRatio B kSucc k * B.basis kSucc n (S.leftNode kSucc) *
                    B.basis k m (S.rightNode k))) =
                  -((etaRatio B kSucc k *
                    ∑ n : Fin (B.numBasis kSucc),
                      α t ⟨kSucc, n⟩ * B.basis kSucc n (S.leftNode kSucc)) *
                    B.basis k m (S.rightNode k)) := by
                rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun n _ ↦ by ring
              rw [h1, h2, sub_eq_add_neg]
        _ = -(etaRatio B kSucc k *
                (∑ n : Fin (B.numBasis kSucc),
                  α t ⟨kSucc, n⟩ * B.basis kSucc n (S.leftNode kSucc)) *
                B.basis k m (S.rightNode k) -
              (∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * B.basis k n (S.leftNode k)) *
                B.basis k m (S.leftNode k)) := by ring
    · have hsingle : (∑ j : Fin (K - 1), ∑ n : Fin (B.numBasis j),
          α t ⟨j, n⟩ * fluxBlock B c j k n m) =
          ∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * fluxBlock B c k k n m := by
        refine Finset.sum_eq_single k ?_ (fun hk' ↦ absurd (Finset.mem_univ k) hk')
        intro j _ hjk
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        have hjne : j.1 ≠ k.1 + 1 := by omega
        rw [fluxBlock_neg_of_ne B hc_neg hjne hjk, Matrix.zero_apply, mul_zero]
      rw [hsingle, fluxBlock_neg_diag B hc_neg k]
      simp only [Matrix.of_apply, hk, ↓reduceDIte, zero_mul, zero_sub, neg_neg]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
  · rw [fluxJump, upwindFluxRight, upwindFluxLeft]
    simp only [hc_pos, ↓reduceIte]
    by_cases hk : 0 < k.1
    · let kPred : Fin (K - 1) := ⟨k.1 - 1, by omega⟩
      have hne : kPred ≠ k := by
        intro heq
        have hval : kPred.1 = k.1 := congrArg Fin.val heq
        dsimp [kPred] at hval
        omega
      have hsplit : (∑ j : Fin (K - 1), ∑ n : Fin (B.numBasis j),
          α t ⟨j, n⟩ * fluxBlock B c j k n m) =
          (∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * fluxBlock B c k k n m) +
            (∑ n : Fin (B.numBasis kPred), α t ⟨kPred, n⟩ * fluxBlock B c kPred k n m) := by
        rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin (K - 1))) _ (Finset.mem_univ k)]
        have hkPred_mem : kPred ∈ Finset.univ.erase k :=
          Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        rw [← Finset.sum_erase_add _ _ hkPred_mem]
        have hzero : ∑ j ∈ (Finset.univ.erase k).erase kPred,
            ∑ n : Fin (B.numBasis j), α t ⟨j, n⟩ * fluxBlock B c j k n m = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun n _ ↦ ?_
          have hj1 : j ≠ kPred := (Finset.mem_erase.mp hj).1
          have hj2 : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hjne : j.1 + 1 ≠ k.1 := fun h ↦ hj1 (Fin.ext (by dsimp [kPred]; omega))
          rw [fluxBlock_pos_of_ne B hc_pos hjne hj2, Matrix.zero_apply, mul_zero]
        rw [hzero, zero_add, add_comm]
      rw [hsplit, fluxBlock_pos_diag B hc_pos k, fluxBlock_pos_succ B hc_pos hk]
      simp only [Matrix.of_apply, hk, ↓reduceDIte]
      calc
        (∑ n : Fin (B.numBasis k),
            α t ⟨k, n⟩ * (-B.basis k n (S.rightNode k) * B.basis k m (S.rightNode k))) +
            (∑ n : Fin (B.numBasis kPred),
              α t ⟨kPred, n⟩ *
                (etaRatio B kPred k * B.basis kPred n (S.rightNode kPred) *
                  B.basis k m (S.leftNode k)))
            = -((∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * B.basis k n (S.rightNode k)) *
                  B.basis k m (S.rightNode k)) +
                (etaRatio B kPred k *
                  ∑ n : Fin (B.numBasis kPred),
                    α t ⟨kPred, n⟩ * B.basis kPred n (S.rightNode kPred)) *
                  B.basis k m (S.leftNode k) := by
              have h1 : (∑ n : Fin (B.numBasis k),
                  α t ⟨k, n⟩ * (-B.basis k n (S.rightNode k) * B.basis k m (S.rightNode k))) =
                  -((∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * B.basis k n (S.rightNode k)) *
                    B.basis k m (S.rightNode k)) := by
                rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun n _ ↦ by ring
              have h2 : (∑ n : Fin (B.numBasis kPred),
                  α t ⟨kPred, n⟩ * (etaRatio B kPred k * B.basis kPred n (S.rightNode kPred) *
                    B.basis k m (S.leftNode k))) =
                  (etaRatio B kPred k *
                    ∑ n : Fin (B.numBasis kPred),
                      α t ⟨kPred, n⟩ * B.basis kPred n (S.rightNode kPred)) *
                    B.basis k m (S.leftNode k) := by
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun n _ ↦ by ring
              rw [h1, h2]
        _ = -((∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * B.basis k n (S.rightNode k)) *
                B.basis k m (S.rightNode k) -
              etaRatio B kPred k *
                (∑ n : Fin (B.numBasis kPred),
                  α t ⟨kPred, n⟩ * B.basis kPred n (S.rightNode kPred)) *
                B.basis k m (S.leftNode k)) := by ring
    · have hsingle : (∑ j : Fin (K - 1), ∑ n : Fin (B.numBasis j),
          α t ⟨j, n⟩ * fluxBlock B c j k n m) =
          ∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * fluxBlock B c k k n m := by
        refine Finset.sum_eq_single k ?_ (fun hk' ↦ absurd (Finset.mem_univ k) hk')
        intro j _ hjk
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        have hjne : j.1 + 1 ≠ k.1 := by omega
        rw [fluxBlock_pos_of_ne B hc_pos hjne hjk, Matrix.zero_apply, mul_zero]
      rw [hsingle, fluxBlock_pos_diag B hc_pos k]
      simp only [Matrix.of_apply, hk, ↓reduceDIte, zero_mul, sub_zero]
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ by ring

/-- Every basis function `φ_n^k` is globally integrable on `ℝ` because it is continuous on the
compact mesh `𝒟_k = [x_k, x_{k+1}]` and vanishes outside `𝒟_k`. -/
theorem integrable_basis (k : Fin (K - 1)) (n : Fin (B.numBasis k)) :
    Integrable (B.basis k n) volume := by
  have hind : B.basis k n = Set.indicator (S.meshInterval k) (B.basis k n) := by
    ext x
    by_cases hx : x ∈ S.meshInterval k
    · simp [hx]
    · simp [hx, B.support_subset k n x hx]
  rw [hind, S.meshInterval_eq_Icc k, integrable_indicator_iff measurableSet_Icc]
  exact (S.meshInterval_eq_Icc k ▸ B.continuousOn_basis k n).integrableOn_Icc

/-- Every basis function `φ_n^k` is interval-integrable on `[a, b]` for any `a, b : ℝ`. -/
theorem intervalIntegrable_basis (k : Fin (K - 1)) (n : Fin (B.numBasis k)) (a b : ℝ) :
    IntervalIntegrable (B.basis k n) volume a b :=
  (integrable_basis B k n).intervalIntegrable

/-- The integral of `φ_n^k` over the full domain `[0, ℐ]` equals `basisIntegral B k n`. -/
theorem integral_zero_domainUpper_eq_basisIntegral (k : Fin (K - 1)) (n : Fin (B.numBasis k)) :
    (∫ x in (0 : ℝ)..S.domainUpper, B.basis k n x) = basisIntegral B k n := by
  have h0D : (0 : ℝ) ≤ S.domainUpper :=
    le_trans (S.leftNode_nonneg k) ((le_of_lt (S.leftNode_lt_rightNode k)).trans
      (S.rightNode_le_domainUpper k))
  have hlt : S.leftNode k < S.rightNode k := S.leftNode_lt_rightNode k
  rw [basisIntegral, intervalIntegral.integral_of_le h0D, intervalIntegral.integral_of_le hlt.le]
  have hind : B.basis k n = Set.indicator (S.meshInterval k) (B.basis k n) := by
    ext x
    by_cases hx : x ∈ S.meshInterval k
    · simp [hx]
    · simp [hx, B.support_subset k n x hx]
  conv_lhs => rw [hind, S.meshInterval_eq_Icc k]
  rw [setIntegral_indicator measurableSet_Icc]
  have hsub1 : Set.Ioc (S.leftNode k) (S.rightNode k) ⊆
      Set.Ioc (0 : ℝ) S.domainUpper ∩ Set.Icc (S.leftNode k) (S.rightNode k) := by
    intro x hx
    exact ⟨⟨lt_of_le_of_lt (S.leftNode_nonneg k) hx.1,
      hx.2.trans (S.rightNode_le_domainUpper k)⟩, ⟨le_of_lt hx.1, hx.2⟩⟩
  have hsub2 : Set.Ioc (0 : ℝ) S.domainUpper ∩ Set.Icc (S.leftNode k) (S.rightNode k) ⊆
      Set.Icc (S.leftNode k) (S.rightNode k) :=
    Set.inter_subset_right
  have hae : (Set.Ioc (0 : ℝ) S.domainUpper ∩ Set.Icc (S.leftNode k) (S.rightNode k) :
      Set ℝ) =ᵐ[volume] Set.Ioc (S.leftNode k) (S.rightNode k) := by
    filter_upwards [Ioc_ae_eq_Icc (a := S.leftNode k) (b := S.rightNode k)] with x hx
    exact ⟨fun h ↦ hx.mpr (hsub2 h), fun h ↦ hsub1 h⟩
  exact setIntegral_congr_set hae

/-- On mesh `𝒟_k`, integrating `u_i^k(x, t) φ_m^k(x)` yields `∑_n α_{i,n}^k(t) [M^k]_{nm}`. -/
theorem integral_dgApproxMesh_mul_basis (α : ℝ → BasisIdx B.numBasis → ℝ)
    (k : Fin (K - 1)) (m : Fin (B.numBasis k)) (t : ℝ) :
    (∫ x in S.leftNode k..S.rightNode k, dgApproxMesh B α k t x * B.basis k m x) =
      ∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * massBlock B k n m := by
  have hint : ∀ n : Fin (B.numBasis k),
      IntervalIntegrable (fun x ↦ α t ⟨k, n⟩ * (B.basis k n x * B.basis k m x))
        volume (S.leftNode k) (S.rightNode k) := by
    intro n
    have hcont : ContinuousOn (fun x ↦ α t ⟨k, n⟩ * (B.basis k n x * B.basis k m x))
        (Set.uIcc (S.leftNode k) (S.rightNode k)) := by
      rw [Set.uIcc_of_le (le_of_lt (S.leftNode_lt_rightNode k)), ← S.meshInterval_eq_Icc k]
      intro x hx
      exact continuousWithinAt_const.mul
        ((B.continuousOn_basis k n x hx).mul (B.continuousOn_basis k m x hx))
    exact hcont.intervalIntegrable
  have heq : (fun x ↦ dgApproxMesh B α k t x * B.basis k m x) =
      fun x ↦ ∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * (B.basis k n x * B.basis k m x) := by
    ext x
    rw [dgApproxMesh_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [heq, intervalIntegral.integral_finsetSum fun n _ ↦ hint n]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, massBlock_apply]

/-- **Integration by parts on `𝒟_k`**: For `∂_x u_i^k(x, t) := ∑_n α_{i,n}^k(t) ∂_x φ_n^k(x)`,
`∫_{x_k}^{x_{k+1}} (∂_x u_i^k(x, t)) φ_m^k(x) dx =`
`[u_i^k(x, t) φ_m^k(x)]_{x_k}^{x_{k+1}} - ∫_{x_k}^{x_{k+1}} u_i^k(x, t) ∂_x φ_m^k(x) dx`
(`BNOS-030718.tex:888-893`). -/
theorem integral_dgApproxMeshDeriv_mul_basis (α : ℝ → BasisIdx B.numBasis → ℝ)
    (k : Fin (K - 1)) (m : Fin (B.numBasis k)) (t : ℝ) :
    (∫ x in S.leftNode k..S.rightNode k,
        (∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * B.basisDeriv k n x) * B.basis k m x) =
      (dgApproxMesh B α k t (S.rightNode k) * B.basis k m (S.rightNode k) -
        dgApproxMesh B α k t (S.leftNode k) * B.basis k m (S.leftNode k)) -
      (∫ x in S.leftNode k..S.rightNode k, dgApproxMesh B α k t x * B.basisDeriv k m x) := by
  let u : ℝ → ℝ := fun x ↦ dgApproxMesh B α k t x
  let u' : ℝ → ℝ := fun x ↦ ∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * B.basisDeriv k n x
  have hle : S.leftNode k ≤ S.rightNode k := le_of_lt (S.leftNode_lt_rightNode k)
  have hu : ∀ x ∈ Set.uIcc (S.leftNode k) (S.rightNode k),
      HasDerivWithinAt u (u' x) (Set.uIcc (S.leftNode k) (S.rightNode k)) x := by
    intro x hx
    rw [Set.uIcc_of_le hle, ← S.meshInterval_eq_Icc k] at hx ⊢
    have hu_eq : u = fun y ↦ ∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * B.basis k n y :=
      funext fun y ↦ dgApproxMesh_def B α k t y
    rw [hu_eq]
    exact HasDerivWithinAt.fun_sum fun n _ ↦ (B.hasDerivAt_within k n x hx).const_mul (α t ⟨k, n⟩)
  have hv : ∀ x ∈ Set.uIcc (S.leftNode k) (S.rightNode k),
      HasDerivWithinAt (B.basis k m) (B.basisDeriv k m x)
        (Set.uIcc (S.leftNode k) (S.rightNode k)) x := by
    intro x hx
    rw [Set.uIcc_of_le hle, ← S.meshInterval_eq_Icc k] at hx ⊢
    exact B.hasDerivAt_within k m x hx
  have hu' : IntervalIntegrable u' volume (S.leftNode k) (S.rightNode k) := by
    have hcont : ContinuousOn u' (Set.uIcc (S.leftNode k) (S.rightNode k)) := by
      rw [Set.uIcc_of_le hle, ← S.meshInterval_eq_Icc k]
      exact continuousOn_finsetSum Finset.univ fun n _ ↦
        fun x hx ↦ continuousWithinAt_const.mul (B.continuousOn_basisDeriv k n x hx)
    exact hcont.intervalIntegrable
  have hv' : IntervalIntegrable (B.basisDeriv k m) volume (S.leftNode k) (S.rightNode k) := by
    have hcont : ContinuousOn (B.basisDeriv k m) (Set.uIcc (S.leftNode k) (S.rightNode k)) := by
      rw [Set.uIcc_of_le hle, ← S.meshInterval_eq_Icc k]
      exact B.continuousOn_basisDeriv k m
    exact hcont.intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hv hu' hv'
  linarith

/-- **Matrix-vector weak-form integration by parts**: On mesh `𝒟_k`, integrating
`u_i^k(x, t) ∂_x φ_m^k(x)` yields `∑_n α_{i,n}^k(t) [G^k]_{nm}` (row-vector convention
`(α_i(t) G)_{k,m} = ∑_n α_{i,n}^k(t) [G^k]_{nm} = ∑_n α_{i,n}^k(t) ∫ φ_n^k ∂_x φ_m^k`,
matching `[G^k]_{mn} = ∫ φ_m^k ∂_x φ_n^k` of the paper directly without transposition). -/
theorem integral_dgApproxMesh_mul_deriv (α : ℝ → BasisIdx B.numBasis → ℝ)
    (k : Fin (K - 1)) (m : Fin (B.numBasis k)) (t : ℝ)
    (hint : ∀ n : Fin (B.numBasis k),
      IntervalIntegrable (fun x ↦ α t ⟨k, n⟩ * (B.basis k n x * B.basisDeriv k m x))
        volume (S.leftNode k) (S.rightNode k)) :
    (∫ x in S.leftNode k..S.rightNode k, dgApproxMesh B α k t x * B.basisDeriv k m x) =
      ∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * stiffBlock B k n m := by
  have heq : (fun x ↦ dgApproxMesh B α k t x * B.basisDeriv k m x) =
      fun x ↦ ∑ n : Fin (B.numBasis k), α t ⟨k, n⟩ * (B.basis k n x * B.basisDeriv k m x) := by
    ext x
    rw [dgApproxMesh_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [heq, intervalIntegral.integral_finsetSum fun n _ ↦ hint n]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, stiffBlock_apply]

/-- **Theorem 3.2 (Eq. (26), `eqn:wf`, `BNOS-030718.tex:850-936`)**:
From the projected weak formulation on every mesh `𝒟_k` and local test function `φ_m^k`, namely
`∑_n (α'_i)_{k,n}(t) [M^k]_{nm} - ∑_j ∑_n α_j(t)_{k,n} T_{ji} [M^k]_{nm} - c_i (α_i(t) F_i)_{km}
  - c_i ∑_n α_i(t)_{k,n} [G^k]_{nm} = 0`,
and invertibility of `M` (via `M * M_inv = 1`), the coefficient vectors satisfy the global matrix
ODE `α'_i(t) = ∑_j T_{ji} • α_j(t) + c_i • vecMul (α_i(t)) ((G + F_i) * M_inv)` identically as
in Eq. (26). -/
theorem dgWeakForm_to_ode_system {ι : Type*} [Fintype ι]
    (T : Matrix ι ι ℝ) (c : ι → ℝ)
    (α α' : ι → ℝ → BasisIdx B.numBasis → ℝ)
    (M_inv : Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) ℝ)
    (hM_inv : massMatrix B * M_inv = 1)
    (hweak : ∀ (i : ι) (t : ℝ) (k : Fin (K - 1)) (m : Fin (B.numBasis k)),
      (∑ n : Fin (B.numBasis k), α' i t ⟨k, n⟩ * massBlock B k n m) -
        (∑ j : ι, T j i * ∑ n : Fin (B.numBasis k), α j t ⟨k, n⟩ * massBlock B k n m) -
        c i * (∑ j : Fin (K - 1), ∑ n : Fin (B.numBasis j),
          α i t ⟨j, n⟩ * fluxBlock B (c i) j k n m) -
        c i * (∑ n : Fin (B.numBasis k), α i t ⟨k, n⟩ * stiffBlock B k n m) = 0) :
    ∀ (i : ι) (t : ℝ),
      α' i t =
        (fun idx ↦ ∑ j : ι, T j i * α j t idx) +
          c i • Matrix.vecMul (α i t) ((stiffMatrix B + fluxMatrix B (c i)) * M_inv) := by
  intro i t
  have hvecMul : Matrix.vecMul (α' i t) (massMatrix B) =
      Matrix.vecMul (fun idx ↦ ∑ j : ι, T j i * α j t idx) (massMatrix B) +
        c i • Matrix.vecMul (α i t) (stiffMatrix B + fluxMatrix B (c i)) := by
    ext ⟨k, m⟩
    have hweak_km := hweak i t k m
    have hM_col : ∀ v : BasisIdx B.numBasis → ℝ,
        Matrix.vecMul v (massMatrix B) ⟨k, m⟩ =
          ∑ n : Fin (B.numBasis k), v ⟨k, n⟩ * massBlock B k n m := by
      intro v
      simp only [Matrix.vecMul, dotProduct]
      rw [Fintype.sum_sigma]
      trans (∑ j : Fin (K - 1),
          if j = k then ∑ n : Fin (B.numBasis k), v ⟨k, n⟩ * massBlock B k n m else 0)
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [massMatrix_diag_apply]
        · simp only [hjk, ↓reduceIte]
          refine Finset.sum_eq_zero fun n _ ↦ ?_
          rw [massMatrix_offDiag_apply B hjk, mul_zero]
      · simp
    have hG_col : Matrix.vecMul (α i t) (stiffMatrix B) ⟨k, m⟩ =
        ∑ n : Fin (B.numBasis k), α i t ⟨k, n⟩ * stiffBlock B k n m := by
      simp only [Matrix.vecMul, dotProduct]
      rw [Fintype.sum_sigma]
      trans (∑ j : Fin (K - 1),
          if j = k then ∑ n : Fin (B.numBasis k), α i t ⟨k, n⟩ * stiffBlock B k n m else 0)
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [stiffMatrix_diag_apply]
        · simp only [hjk, ↓reduceIte]
          refine Finset.sum_eq_zero fun n _ ↦ ?_
          rw [stiffMatrix_offDiag_apply B hjk, mul_zero]
      · simp
    have hF_col : Matrix.vecMul (α i t) (fluxMatrix B (c i)) ⟨k, m⟩ =
        ∑ j : Fin (K - 1), ∑ n : Fin (B.numBasis j),
          α i t ⟨j, n⟩ * fluxBlock B (c i) j k n m := by
      simp only [Matrix.vecMul, dotProduct, fluxMatrix, Matrix.of_apply]
      rw [Fintype.sum_sigma]
    have hT_col : Matrix.vecMul (fun idx ↦ ∑ j : ι, T j i * α j t idx) (massMatrix B) ⟨k, m⟩ =
        ∑ j : ι, T j i * ∑ n : Fin (B.numBasis k), α j t ⟨k, n⟩ * massBlock B k n m := by
      rw [hM_col]
      calc
        ∑ n : Fin (B.numBasis k), (∑ j : ι, T j i * α j t ⟨k, n⟩) * massBlock B k n m
            = ∑ n : Fin (B.numBasis k), ∑ j : ι, T j i * (α j t ⟨k, n⟩ * massBlock B k n m) := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : ι, T j i * ∑ n : Fin (B.numBasis k), α j t ⟨k, n⟩ * massBlock B k n m := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul_add]
    rw [hM_col (α' i t), hT_col, hG_col, hF_col]
    linarith [hweak_km]
  have hmul := congrArg (fun v ↦ Matrix.vecMul v M_inv) hvecMul
  have hL : Matrix.vecMul (Matrix.vecMul (α' i t) (massMatrix B)) M_inv = α' i t := by
    rw [Matrix.vecMul_vecMul, hM_inv, Matrix.vecMul_one]
  have hR : Matrix.vecMul (Matrix.vecMul (fun idx ↦ ∑ j : ι, T j i * α j t idx) (massMatrix B) +
      c i • Matrix.vecMul (α i t) (stiffMatrix B + fluxMatrix B (c i))) M_inv =
      (fun idx ↦ ∑ j : ι, T j i * α j t idx) +
        c i • Matrix.vecMul (α i t) ((stiffMatrix B + fluxMatrix B (c i)) * M_inv) := by
    rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, hM_inv, Matrix.vecMul_one, Matrix.smul_vecMul,
      Matrix.vecMul_vecMul]
  rwa [hL, hR] at hmul

/-- **Theorem 3.2 (Eq. (26), `eqn:wf`, `BNOS-030718.tex:850-936`)**
from integral weak form (Eq. (29)): starting directly from the spatial
integral weak formulation on every mesh `𝒟_k` after integration by parts (Eqs. (29)--(30)),
substituting `integral_dgApproxMesh_mul_deriv` and `rowVec_mul_fluxMatrix_eq_neg_fluxJump`
(Lemma 3.1, Eq. (22)) yields the global matrix ODE
`α'_i(t) = ∑_j T_{ji} • α_j(t) + c_i • vecMul (α_i(t)) ((G + F_i) * M_inv)`. -/
theorem dgWeakForm_integral_to_ode_system {ι : Type*} [Fintype ι]
    (T : Matrix ι ι ℝ) (c : ι → ℝ) (hc : ∀ i : ι, c i ≠ 0)
    (α α' : ι → ℝ → BasisIdx B.numBasis → ℝ)
    (M_inv : Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) ℝ)
    (hM_inv : massMatrix B * M_inv = 1)
    (hint_deriv : ∀ (i : ι) (t : ℝ) (k : Fin (K - 1)) (m : Fin (B.numBasis k))
      (n : Fin (B.numBasis k)),
      IntervalIntegrable (fun x ↦ α i t ⟨k, n⟩ * (B.basis k n x * B.basisDeriv k m x))
        volume (S.leftNode k) (S.rightNode k))
    (hweak_int : ∀ (i : ι) (t : ℝ) (k : Fin (K - 1)) (m : Fin (B.numBasis k)),
      (∑ n : Fin (B.numBasis k), α' i t ⟨k, n⟩ * massBlock B k n m) -
        (∑ j : ι, T j i * ∑ n : Fin (B.numBasis k), α j t ⟨k, n⟩ * massBlock B k n m) +
        c i * fluxJump B (c i) (α i) k m t -
        c i * (∫ x in S.leftNode k..S.rightNode k,
          dgApproxMesh B (α i) k t x * B.basisDeriv k m x) = 0) :
    ∀ (i : ι) (t : ℝ),
      α' i t =
        (fun idx ↦ ∑ j : ι, T j i * α j t idx) +
          c i • Matrix.vecMul (α i t) ((stiffMatrix B + fluxMatrix B (c i)) * M_inv) := by
  refine dgWeakForm_to_ode_system B T c α α' M_inv hM_inv fun i t k m ↦ ?_
  have h1 := hweak_int i t k m
  rw [integral_dgApproxMesh_mul_deriv B (α i) k m t (hint_deriv i t k m)] at h1
  have hflux := rowVec_mul_fluxMatrix_eq_neg_fluxJump B (hc i) (α i) k m t
  rw [hflux]
  linarith [h1]

/-- **Theorem 3.2 (Eq. (26), `eqn:wf`, `BNOS-030718.tex:850-936`)**
from the unexpanded spatial-integral weak form (Eqs. (29)--(30))
with genuine time derivatives `deriv (fun s ↦ α i s idx) t`:
integrating `dgApproxMesh B α'` and `dgApproxMesh B (α j)` against `B.basis k m` on `𝒟_k`
(without pre-expanding `massBlock`, without extra `hint_deriv` hypotheses, and for arbitrary
`c : ι → ℝ`) yields the global matrix ODE (Eq. (26)). -/
theorem dgWeakForm_pde_to_ode_system {ι : Type*} [Fintype ι]
    (T : Matrix ι ι ℝ) (c : ι → ℝ)
    (α : ι → ℝ → BasisIdx B.numBasis → ℝ)
    (M_inv : Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) ℝ)
    (hM_inv : massMatrix B * M_inv = 1)
    (hweak_pde : ∀ (i : ι) (t : ℝ) (k : Fin (K - 1)) (m : Fin (B.numBasis k)),
      (∫ x in S.leftNode k..S.rightNode k,
        (dgApproxMesh B (fun s idx ↦ deriv (fun u ↦ α i u idx) s) k t x -
          ∑ j : ι, T j i * dgApproxMesh B (α j) k t x) * B.basis k m x) +
        c i * fluxJump B (c i) (α i) k m t -
        c i * (∫ x in S.leftNode k..S.rightNode k,
          dgApproxMesh B (α i) k t x * B.basisDeriv k m x) = 0) :
    ∀ (i : ι) (t : ℝ),
      (fun idx ↦ deriv (fun u ↦ α i u idx) t) =
        (fun idx ↦ ∑ j : ι, T j i * α j t idx) +
          c i • Matrix.vecMul (α i t) ((stiffMatrix B + fluxMatrix B (c i)) * M_inv) := by
  let α' : ι → ℝ → BasisIdx B.numBasis → ℝ := fun i s idx ↦ deriv (fun u ↦ α i u idx) s
  refine dgWeakForm_to_ode_system B T c α α' M_inv hM_inv fun i t k m ↦ ?_
  have hle : S.leftNode k ≤ S.rightNode k := le_of_lt (S.leftNode_lt_rightNode k)
  have hint_deriv : ∀ n : Fin (B.numBasis k),
      IntervalIntegrable (fun x ↦ α i t ⟨k, n⟩ * (B.basis k n x * B.basisDeriv k m x))
        volume (S.leftNode k) (S.rightNode k) := by
    intro n
    have hcont : ContinuousOn (fun x ↦ α i t ⟨k, n⟩ * (B.basis k n x * B.basisDeriv k m x))
        (Set.uIcc (S.leftNode k) (S.rightNode k)) := by
      rw [Set.uIcc_of_le hle, ← S.meshInterval_eq_Icc k]
      intro x hx
      exact continuousWithinAt_const.mul
        ((B.continuousOn_basis k n x hx).mul (B.continuousOn_basisDeriv k m x hx))
    exact hcont.intervalIntegrable
  have hint_mesh : ∀ (β : ℝ → BasisIdx B.numBasis → ℝ),
      IntervalIntegrable (fun x ↦ dgApproxMesh B β k t x * B.basis k m x)
        volume (S.leftNode k) (S.rightNode k) := by
    intro β
    have hcont : ContinuousOn (fun x ↦ dgApproxMesh B β k t x * B.basis k m x)
        (Set.uIcc (S.leftNode k) (S.rightNode k)) := by
      rw [Set.uIcc_of_le hle, ← S.meshInterval_eq_Icc k]
      have h_eq : (fun x ↦ dgApproxMesh B β k t x * B.basis k m x) =
          fun x ↦ (∑ n : Fin (B.numBasis k), β t ⟨k, n⟩ * B.basis k n x) * B.basis k m x := by
        ext x
        rw [dgApproxMesh_def]
      rw [h_eq]
      intro x hx
      refine ContinuousWithinAt.mul ?_ (B.continuousOn_basis k m x hx)
      exact (continuousOn_finsetSum Finset.univ
        (fun n _ y hy ↦ continuousWithinAt_const.mul (B.continuousOn_basis k n y hy))) x hx
    exact hcont.intervalIntegrable
  have hint_a' := hint_mesh (α' i)
  have hint_aj : ∀ j : ι,
      IntervalIntegrable (fun x ↦ T j i * (dgApproxMesh B (α j) k t x * B.basis k m x))
        volume (S.leftNode k) (S.rightNode k) :=
    fun j ↦ (hint_mesh (α j)).const_mul (T j i)
  have hint_sum :
      IntervalIntegrable (fun x ↦ ∑ j : ι, T j i * (dgApproxMesh B (α j) k t x * B.basis k m x))
        volume (S.leftNode k) (S.rightNode k) := by
    rw [show (fun x ↦ ∑ j : ι, T j i * (dgApproxMesh B (α j) k t x * B.basis k m x)) =
        ∑ j : ι, fun x ↦ T j i * (dgApproxMesh B (α j) k t x * B.basis k m x) by
      ext x; simp only [Finset.sum_apply]]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_aj j
  have hsub_int : (∫ x in S.leftNode k..S.rightNode k,
        (dgApproxMesh B (α' i) k t x - ∑ j : ι, T j i * dgApproxMesh B (α j) k t x) *
          B.basis k m x) =
      (∑ n : Fin (B.numBasis k), α' i t ⟨k, n⟩ * massBlock B k n m) -
        ∑ j : ι, T j i * ∑ n : Fin (B.numBasis k), α j t ⟨k, n⟩ * massBlock B k n m := by
    have hrew : (fun x ↦ (dgApproxMesh B (α' i) k t x -
          ∑ j : ι, T j i * dgApproxMesh B (α j) k t x) * B.basis k m x) =
        fun x ↦ dgApproxMesh B (α' i) k t x * B.basis k m x -
          ∑ j : ι, T j i * (dgApproxMesh B (α j) k t x * B.basis k m x) := by
      ext x
      rw [sub_mul, Finset.sum_mul]
      refine congrArg (_ - ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [hrew, intervalIntegral.integral_sub hint_a' hint_sum,
      intervalIntegral.integral_finsetSum fun j _ ↦ hint_aj j,
      integral_dgApproxMesh_mul_basis B (α' i) k m t]
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [intervalIntegral.integral_const_mul, integral_dgApproxMesh_mul_basis B (α j) k m t]
  have hpde := hweak_pde i t k m
  change (∫ x in S.leftNode k..S.rightNode k,
        (dgApproxMesh B (α' i) k t x - ∑ j : ι, T j i * dgApproxMesh B (α j) k t x) *
          B.basis k m x) +
      c i * fluxJump B (c i) (α i) k m t -
      c i * (∫ x in S.leftNode k..S.rightNode k,
        dgApproxMesh B (α i) k t x * B.basisDeriv k m x) = 0 at hpde
  rw [hsub_int, integral_dgApproxMesh_mul_deriv B (α i) k m t hint_deriv] at hpde
  have hc_term : c i * fluxJump B (c i) (α i) k m t =
      -c i * (∑ j : Fin (K - 1), ∑ n : Fin (B.numBasis j),
        α i t ⟨j, n⟩ * fluxBlock B (c i) j k n m) := by
    by_cases hci : c i = 0
    · simp [hci]
    · rw [rowVec_mul_fluxMatrix_eq_neg_fluxJump B hci (α i) k m t]
      ring
  rw [hc_term] at hpde
  linarith [hpde]

/-- Total integral `∫_0^ℐ u_i(x, t) dx` equals `∑_{k, n} α_{i,n}^k(t) ∫_{𝒟_k} φ_n^k(x) dx`. -/
theorem integral_dgApprox_eq_sum (α : ℝ → BasisIdx B.numBasis → ℝ) (t : ℝ)
    (hint : ∀ k : Fin (K - 1), ∀ n : Fin (B.numBasis k),
      IntervalIntegrable (B.basis k n) volume 0 S.domainUpper)
    (hsupp : ∀ k : Fin (K - 1), ∀ n : Fin (B.numBasis k),
      (∫ x in (0 : ℝ)..S.domainUpper, B.basis k n x) = basisIntegral B k n) :
    (∫ x in (0 : ℝ)..S.domainUpper, dgApprox B α t x) =
      ∑ idx : BasisIdx B.numBasis, α t idx * basisIntegral B idx.1 idx.2 := by
  have heq : dgApprox B α t =
      fun x ↦ ∑ idx : BasisIdx B.numBasis, α t idx * B.basis idx.1 idx.2 x := by
    ext x
    rw [dgApprox_def, Fintype.sum_sigma]
  rw [heq, intervalIntegral.integral_finsetSum fun idx _ ↦ (hint idx.1 idx.2).const_mul _]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, hsupp idx.1 idx.2]

/-- **Repaired conservation law (Remark 3.3, `rem:conserv`, `BNOS-030718.tex:938-960`)**:
When the phase generator satisfies `∑_i T_{ji} = 0` and each spatial operator
`𝒬^i = c_i (G + F_i) M⁻¹` annihilates the weight vector `w_{k,n} = ∫_{𝒟_k} φ_n^k(x) dx`
(i.e. `((G + F_i) M⁻¹) *ᵥ w = 0`, equivalently for a partition-of-unity basis with `M *ᵥ 1 = w`,
`(G + F_i) *ᵥ 1 = 0`), the time derivative of the total probability mass
`∑_{i, k, n} α_{i,n}^k(t) ∫_{𝒟_k} φ_n^k(x) dx` is zero, and hence total mass is conserved in time
(`BandwidthSharing.lean` gives the explicit counterexample showing why the original per-phase
formulation and eigenvalue-only hypothesis in Remark 3.3 fail without these conditions). -/
theorem dg_totalMass_deriv_eq_zero_of_weight_annihilated {ι : Type*} [Fintype ι]
    (T : Matrix ι ι ℝ) (hT : ∀ j : ι, ∑ i : ι, T j i = 0)
    (c : ι → ℝ)
    (α α' : ι → ℝ → BasisIdx B.numBasis → ℝ)
    (M_inv : Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) ℝ)
    (w : BasisIdx B.numBasis → ℝ)
    (hQ : ∀ i : ι, ∀ a : BasisIdx B.numBasis,
      ∑ b : BasisIdx B.numBasis, ((stiffMatrix B + fluxMatrix B (c i)) * M_inv) a b * w b = 0)
    (hode : ∀ (i : ι) (t : ℝ),
      α' i t =
        (fun idx ↦ ∑ j : ι, T j i * α j t idx) +
          c i • Matrix.vecMul (α i t) ((stiffMatrix B + fluxMatrix B (c i)) * M_inv)) :
    ∀ t : ℝ, ∑ i : ι, ∑ idx : BasisIdx B.numBasis, α' i t idx * w idx = 0 := by
  intro t
  have hphase : ∀ i : ι,
      ∑ idx : BasisIdx B.numBasis, α' i t idx * w idx =
        ∑ idx : BasisIdx B.numBasis, (∑ j : ι, T j i * α j t idx) * w idx := by
    intro i
    have hsum_step :
        ∑ idx : BasisIdx B.numBasis, α' i t idx * w idx =
          ∑ idx : BasisIdx B.numBasis,
            ((∑ j : ι, T j i * α j t idx) * w idx +
              c i * Matrix.vecMul (α i t) ((stiffMatrix B + fluxMatrix B (c i)) * M_inv) idx *
                w idx) := by
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [hode i t]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsum_step, Finset.sum_add_distrib]
    have hzero : (∑ idx : BasisIdx B.numBasis,
        c i * Matrix.vecMul (α i t) ((stiffMatrix B + fluxMatrix B (c i)) * M_inv) idx *
          w idx) = 0 := by
      have hpull : (∑ idx : BasisIdx B.numBasis,
          c i * Matrix.vecMul (α i t) ((stiffMatrix B + fluxMatrix B (c i)) * M_inv) idx *
            w idx) =
          c i * ∑ idx : BasisIdx B.numBasis,
            Matrix.vecMul (α i t) ((stiffMatrix B + fluxMatrix B (c i)) * M_inv) idx * w idx := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ by ring
      rw [hpull]
      suffices h : (∑ idx : BasisIdx B.numBasis,
          Matrix.vecMul (α i t) ((stiffMatrix B + fluxMatrix B (c i)) * M_inv) idx * w idx) = 0 by
        rw [h, mul_zero]
      simp only [Matrix.vecMul, dotProduct]
      calc
        ∑ idx : BasisIdx B.numBasis,
            (∑ a : BasisIdx B.numBasis,
              α i t a * ((stiffMatrix B + fluxMatrix B (c i)) * M_inv) a idx) * w idx
            = ∑ idx : BasisIdx B.numBasis, ∑ a : BasisIdx B.numBasis,
                α i t a * (((stiffMatrix B + fluxMatrix B (c i)) * M_inv) a idx * w idx) := by
              refine Finset.sum_congr rfl fun idx _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ = ∑ a : BasisIdx B.numBasis, α i t a *
              ∑ idx : BasisIdx B.numBasis,
                ((stiffMatrix B + fluxMatrix B (c i)) * M_inv) a idx * w idx := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.mul_sum]
        _ = 0 := by
              refine Finset.sum_eq_zero fun a _ ↦ ?_
              rw [hQ i a, mul_zero]
    rw [hzero, add_zero]
  simp_rw [hphase]
  rw [Finset.sum_comm]
  calc
    ∑ idx : BasisIdx B.numBasis, ∑ i : ι, (∑ j : ι, T j i * α j t idx) * w idx
        = ∑ idx : BasisIdx B.numBasis, ∑ j : ι, (∑ i : ι, T j i) * (α j t idx * w idx) := by
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          have h1 : (∑ i : ι, (∑ j : ι, T j i * α j t idx) * w idx) =
              ∑ i : ι, ∑ j : ι, T j i * (α j t idx * w idx) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
    _ = 0 := by
          refine Finset.sum_eq_zero fun idx _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          rw [hT j, zero_mul]

/-- Scalar-phase conservation corollary (`T = 0`, `w idx = basisIntegral B idx.1 idx.2`,
Remark 3.3, `rem:conserv`, `BNOS-030718.tex:938-960`): when `((G + F) M⁻¹) *ᵥ w = 0` and each
`α idx` is differentiable with derivative `α'`, the total integral `t ↦ ∫_0^ℐ u(x, t) dx` is
constant in time. -/
theorem dg_scalar_totalMass_conserved (c : ℝ)
    (α α' : ℝ → BasisIdx B.numBasis → ℝ)
    (M_inv : Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) ℝ)
    (hQ : ∀ a : BasisIdx B.numBasis,
      ∑ b : BasisIdx B.numBasis,
        ((stiffMatrix B + fluxMatrix B c) * M_inv) a b * basisIntegral B b.1 b.2 = 0)
    (hderiv : ∀ idx : BasisIdx B.numBasis, ∀ t : ℝ,
      HasDerivAt (fun s ↦ α s idx) (α' t idx) t)
    (hode : ∀ t : ℝ,
      α' t = c • Matrix.vecMul (α t) ((stiffMatrix B + fluxMatrix B c) * M_inv))
    (hint : ∀ _t : ℝ, ∀ k : Fin (K - 1), ∀ n : Fin (B.numBasis k),
      IntervalIntegrable (B.basis k n) volume 0 S.domainUpper)
    (hsupp : ∀ k : Fin (K - 1), ∀ n : Fin (B.numBasis k),
      (∫ x in (0 : ℝ)..S.domainUpper, B.basis k n x) = basisIntegral B k n) :
    ∀ t : ℝ,
      (∫ x in (0 : ℝ)..S.domainUpper, dgApprox B α t x) =
        ∫ x in (0 : ℝ)..S.domainUpper, dgApprox B α 0 x := by
  have hzero : ∀ t : ℝ,
      ∑ idx : BasisIdx B.numBasis, α' t idx * basisIntegral B idx.1 idx.2 = 0 := by
    have h := dg_totalMass_deriv_eq_zero_of_weight_annihilated B
      (ι := Unit) (0 : Matrix Unit Unit ℝ) (fun _ ↦ by simp) (fun _ ↦ c)
      (fun _ ↦ α) (fun _ ↦ α') M_inv (fun idx ↦ basisIntegral B idx.1 idx.2)
      (fun _ ↦ hQ) (fun _ t ↦ by
        ext idx
        simpa [Matrix.zero_apply] using congrFun (hode t) idx)
    intro t
    simpa using h t
  have hsum_deriv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ ∑ idx : BasisIdx B.numBasis, α s idx * basisIntegral B idx.1 idx.2)
        0 t := by
    intro t
    have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset (BasisIdx B.numBasis)))
      (A := fun idx s ↦ α s idx * basisIntegral B idx.1 idx.2)
      fun idx _ ↦ (hderiv idx t).mul_const (basisIntegral B idx.1 idx.2)
    simpa [hzero t] using hd
  have hconst := _root_.is_const_of_deriv_eq_zero (fun t ↦ (hsum_deriv t).differentiableAt)
    fun t ↦ (hsum_deriv t).deriv
  intro t
  rw [integral_dgApprox_eq_sum B α t (hint t) hsupp,
    integral_dgApprox_eq_sum B α 0 (hint 0) hsupp]
  exact hconst t 0

/-- **Multi-phase total probability conservation (repaired Remark 3.3, `rem:conserv`,
`BNOS-030718.tex:938-960`)**: when `∑_i T_{ji} = 0`, `((G + F_i) M⁻¹) *ᵥ w = 0` for
`w_{k,n} = ∫_{𝒟_k} φ_n^k(x) dx`, and `α` solves Eq. (26) (`hdiff`, `hode`), the total
probability mass summed over all phases `∑_i ∫_0^ℐ u_i(x, t) dx` is constant in time. -/
theorem dg_totalMass_conserved {ι : Type*} [Fintype ι]
    (T : Matrix ι ι ℝ) (hT : ∀ j : ι, ∑ i : ι, T j i = 0)
    (c : ι → ℝ) (α : ι → ℝ → BasisIdx B.numBasis → ℝ)
    (M_inv : Matrix (BasisIdx B.numBasis) (BasisIdx B.numBasis) ℝ)
    (hQ : ∀ i : ι, ∀ a : BasisIdx B.numBasis,
      ∑ b : BasisIdx B.numBasis,
        ((stiffMatrix B + fluxMatrix B (c i)) * M_inv) a b * basisIntegral B b.1 b.2 = 0)
    (hdiff : ∀ i : ι, ∀ idx : BasisIdx B.numBasis, Differentiable ℝ (fun s ↦ α i s idx))
    (hode : ∀ (i : ι) (t : ℝ),
      (fun idx ↦ deriv (fun s ↦ α i s idx) t) =
        (fun idx ↦ ∑ j : ι, T j i * α j t idx) +
          c i • Matrix.vecMul (α i t) ((stiffMatrix B + fluxMatrix B (c i)) * M_inv)) :
    ∀ t : ℝ,
      (∑ i : ι, ∫ x in (0 : ℝ)..S.domainUpper, dgApprox B (α i) t x) =
        ∑ i : ι, ∫ x in (0 : ℝ)..S.domainUpper, dgApprox B (α i) 0 x := by
  let α' : ι → ℝ → BasisIdx B.numBasis → ℝ := fun i s idx ↦ deriv (fun u ↦ α i u idx) s
  have hzero : ∀ t : ℝ,
      ∑ i : ι, ∑ idx : BasisIdx B.numBasis, α' i t idx * basisIntegral B idx.1 idx.2 = 0 :=
    dg_totalMass_deriv_eq_zero_of_weight_annihilated B T hT c α α' M_inv
      (fun idx ↦ basisIntegral B idx.1 idx.2) hQ hode
  have hsum_deriv : ∀ t : ℝ,
      HasDerivAt
        (fun s ↦ ∑ i : ι, ∑ idx : BasisIdx B.numBasis, α i s idx * basisIntegral B idx.1 idx.2)
        0 t := by
    intro t
    have hd : HasDerivAt
        (fun s ↦ ∑ i : ι, ∑ idx : BasisIdx B.numBasis, α i s idx * basisIntegral B idx.1 idx.2)
        (∑ i : ι, ∑ idx : BasisIdx B.numBasis, α' i t idx * basisIntegral B idx.1 idx.2) t :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun idx _ ↦
        ((hdiff i idx t).hasDerivAt).mul_const (basisIntegral B idx.1 idx.2)
    simpa [hzero t] using hd
  have hconst := _root_.is_const_of_deriv_eq_zero (fun t ↦ (hsum_deriv t).differentiableAt)
    fun t ↦ (hsum_deriv t).deriv
  intro t
  have hint : ∀ k : Fin (K - 1), ∀ n : Fin (B.numBasis k),
      IntervalIntegrable (B.basis k n) volume 0 S.domainUpper :=
    fun k n ↦ intervalIntegrable_basis B k n 0 S.domainUpper
  have hsupp : ∀ k : Fin (K - 1), ∀ n : Fin (B.numBasis k),
      (∫ x in (0 : ℝ)..S.domainUpper, B.basis k n x) = basisIntegral B k n :=
    integral_zero_domainUpper_eq_basisIntegral B
  simp_rw [integral_dgApprox_eq_sum B _ _ hint hsupp]
  exact hconst t 0

end FluxAndWeakForm

end Papers.arxiv_1901_10635
end
