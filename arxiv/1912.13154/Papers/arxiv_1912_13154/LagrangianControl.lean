module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicholas M. Boffi and Jean-Jacques E. Slotine, "Implicit Regularization and Momentum Algorithms in
Nonlinearly Parameterized Adaptive Control and Prediction", arXiv:1912.13154v7 (v7),
https://arxiv.org/abs/1912.13154; Neural Computation (2021) 33(3):590-673,
DOI: 10.1162/neco_a_01360 (https://doi.org/10.1162/neco_a_01360). Copyright (c) 2019-2023 Nicholas
M. Boffi and Jean-Jacques E. Slotine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties per Section 5
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1912_13154.BregmanAdaptation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_1912_13154.SlidingBootstrap
import Papers.arxiv_1912_13154.SlidingFilter

/-!
# Regularized Adaptive Control for Lagrangian Systems

This module formalizes Section 4.3 (Proposition 4.3, with proof in Appendix F.5) of Boffi and
Slotine, *Implicit Regularization and Momentum Algorithms in Nonlinearly Parameterized Adaptive
Control and Prediction* (`arXiv:1912.13154v7`):

1. **Euler–Lagrange mechanical operators**:
   - Linearly parameterized inertia matrix $\mathbf{H}(q) = \sum_l a_l^{(K)} \mathbf{M}^l(q)$
     (`lagrangianInertia`),
   - Christoffel Coriolis matrix $\mathbf{C}(q, \dot{q})$ (`coriolisMatrix`),
   - Kinetic regressor matrix $\mathbf{Y}^{(K)}(q, \dot{q}, \dot{q}_r, \ddot{q}_r)$
     (`lagrangianKineticRegressor`).
2. **Christoffel identities**:
   - Exact coordinatewise agreement of $\mathbf{C}(q, \dot{q})\dot{q}$ with the Euler–Lagrange
     centripetal and Coriolis force vector (`coriolis_eulerLagrange_eq`),
   - Skew-symmetry of $\dot{\mathbf{H}}(q) - 2\mathbf{C}(q, \dot{q})$ along trajectories and
     vanishing of its quadratic form (`skew_symmetric_inertia_deriv_sub_two_coriolis`).
3. **Closed-loop Lyapunov analysis and tracking convergence**:
   - Exact closed-loop Lyapunov derivative $-s^\top K s$ with skew-symmetry derived internally
     (`lagrangian_adaptive_control_lyapunov`),
   - Full tracking convergence $s(t) \to 0$, $q(t) - q_d(t) \to 0$, and
     $\dot{q}(t) - \dot{q}_d(t) \to 0$ together with uniform boundedness of
     $(s, q, \dot{q}, \hat{a}_K, \hat{a}_P)$ and $s \in L^2([0, \infty))$, proving skew-symmetry
     and sliding-derivative boundedness internally (`lagrangian_adaptive_control_convergence`),
   - Non-vacuity witness on a 2-DOF rigid mechanical system with nonzero parameter error
     (`lagrangian_adaptive_control_witness`).

All declarations live in `namespace Papers.arxiv_1912_13154`.

## Main declarations

- `lagrangianInertia`, `lagrangianInertia_def`,
  `lagrangianInertia_apply`.
- `coriolisMatrix`, `coriolisMatrix_def`,
  `coriolisMatrix_apply`.
- `lagrangianKineticRegressor`, `lagrangianKineticRegressor_def`,
  `lagrangianKineticRegressor_apply`.
- `coriolis_eulerLagrange_eq`,
  `skew_symmetric_inertia_deriv_sub_two_coriolis`,
  `lagrangian_adaptive_control_lyapunov`,
  `lagrangian_adaptive_control_convergence`,
  `lagrangian_adaptive_control_witness`.

## Source correspondence

All references are to `arXiv:1912.13154v7`:
- Section 4.3 & Appendix F.5 (Proposition 4.3): `lagrangianInertia`, `coriolisMatrix`,
  `lagrangianKineticRegressor`, `coriolis_eulerLagrange_eq`,
  `skew_symmetric_inertia_deriv_sub_two_coriolis`, `lagrangian_adaptive_control_lyapunov`,
  `lagrangian_adaptive_control_convergence`, `lagrangian_adaptive_control_witness`.

## Formalization notes

In Section 4.3 (Proposition 4.3), the reference acceleration display contains a typographical slip
writing $\ddot{q}_r = q_d - \Lambda(q - q_d)$ instead of
$\dot{q}_r = \dot{q}_d - \Lambda(q - q_d)$ and $\ddot{q}_r = \ddot{q}_d - \Lambda(\dot{q} -
\dot{q}_d)$. The formalization uses the intended reference velocity and acceleration definitions
and assumes uniform positive-definiteness (coercivity) of the inertia matrix $\mathbf{H}(q)$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_1912_13154

/-! ### 1. Matrix–Euclidean Adjoints, Compact-Ball Bounds, and Coordinate Helpers -/

section Helpers

private lemma inner_toEuclideanLin_eq_transpose_lc {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) (u : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin k)) :
    ⟪u, Matrix.toEuclideanLin A w⟫ = ⟪w, Matrix.toEuclideanLin Aᵀ u⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  have hL : ∀ i : Fin m, (Matrix.toEuclideanLin A w).ofLp i * u.ofLp i =
      ∑ j : Fin k, u.ofLp i * A i j * w.ofLp j := fun i ↦ by
    change (A *ᵥ w.ofLp) i * u.ofLp i = _; simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hR : ∀ j : Fin k, (Matrix.toEuclideanLin Aᵀ u).ofLp j * w.ofLp j =
      ∑ i : Fin m, u.ofLp i * A i j * w.ofLp j := fun j ↦ by
    change (Aᵀ *ᵥ u.ofLp) j * w.ofLp j = _
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hL, hR]; exact Finset.sum_comm

private lemma quadForm_eq_zero_of_skewSymm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : Sᵀ = -S) (v : EuclideanSpace ℝ (Fin n)) : quadForm S v = 0 := by
  have h1 : quadForm S v = -quadForm S v := by
    rw [quadForm_def]; change ⟪v, Matrix.toEuclideanLin S v⟫ = -⟪v, Matrix.toEuclideanLin S v⟫
    conv_lhs => rw [inner_toEuclideanLin_eq_transpose_lc, hS, map_neg, LinearMap.neg_apply,
      inner_neg_right]
  linarith

private lemma euclidean_norm_sq_eq_sum_coord_lc {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]

private lemma sum_sq_le_sq_sum_of_nonneg_lc {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_nn := hf a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi); nlinarith

private lemma norm_toEuclideanLin_le_sum_abs_lc {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    ‖Matrix.toEuclideanLin A w‖ ≤ (∑ i : Fin m, ∑ j : Fin k, |A i j|) * ‖w‖ := by
  have hcoord : ∀ i : Fin m,
      |(Matrix.toEuclideanLin A w) i| ≤ (∑ j : Fin k, |A i j|) * ‖w‖ := fun i ↦ by
    have hval : (Matrix.toEuclideanLin A w) i = ∑ j : Fin k, A i j * w j := by
      change (A *ᵥ w.ofLp) i = _; simp [Matrix.mulVec, dotProduct]
    rw [hval, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w j) (abs_nonneg _)
  have hsq : ‖Matrix.toEuclideanLin A w‖ ^ 2 ≤
      (∑ i : Fin m, |(Matrix.toEuclideanLin A w) i|) ^ 2 := by
    rw [euclidean_norm_sq_eq_sum_coord_lc,
      show (∑ i : Fin m, ((Matrix.toEuclideanLin A w) i) ^ 2) =
        ∑ i : Fin m, |(Matrix.toEuclideanLin A w) i| ^ 2 from
        Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm]
    exact sum_sq_le_sq_sum_of_nonneg_lc Finset.univ fun _ _ ↦ abs_nonneg _
  have hle : ‖Matrix.toEuclideanLin A w‖ ≤ ∑ i : Fin m, |(Matrix.toEuclideanLin A w) i| := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  exact hle.trans ((Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (Finset.sum_mul ..).symm)

private lemma exists_toEuclideanLin_norm_le_on_closedBall_lc {X : Type*}
    [SeminormedAddCommGroup X] [ProperSpace X] {m k : ℕ}
    {F : X → Matrix (Fin m) (Fin k) ℝ} (hF : Continuous F) (R : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ x : X, ‖x‖ ≤ R → ∀ w : EuclideanSpace ℝ (Fin k),
      ‖Matrix.toEuclideanLin (F x) w‖ ≤ C * ‖w‖ := by
  let φ : X → ℝ := fun x ↦ ∑ i : Fin m, ∑ j : Fin k, |F x i j|
  have hφ_cont : Continuous φ :=
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      continuous_abs.comp ((continuous_apply j).comp ((continuous_apply i).comp hF))
  obtain ⟨C₀, hC₀⟩ :=
    (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn hφ_cont.continuousOn
  refine ⟨max C₀ 0, le_max_right _ _, fun x hx w ↦ ?_⟩
  have hle : φ x ≤ max C₀ 0 := by
    have h1 := hC₀ x (by rwa [mem_closedBall_zero_iff]); rw [Real.norm_eq_abs] at h1
    exact ((le_abs_self _).trans h1).trans (le_max_left _ _)
  exact (norm_toEuclideanLin_le_sum_abs_lc (F x) w).trans
    (mul_le_mul_of_nonneg_right hle (norm_nonneg w))

private lemma bregmanDivergence_nonneg_of_convexOn_lc {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : E → ℝ} (hψ_conv : ConvexOn ℝ Set.univ ψ) {y : E}
    (hψ_diff : DifferentiableAt ℝ ψ y) (x : E) : 0 ≤ bregmanDivergence ψ x y := by
  simpa using bregmanDivergence_ge_strongConvex (l := 0)
    (by simpa [strongConvexOn_zero] using hψ_conv) hψ_diff x

private lemma bregmanDivergence_le_mul_of_inv_mul_le_lc {a b γ : ℝ} (hγ : 0 < γ)
    (hle : (1 / γ) * a ≤ b) : a ≤ γ * b := by
  have hmul := mul_le_mul_of_nonneg_left hle hγ.le
  have hsimp : γ * ((1 / γ) * a) = a := by field_simp [hγ.ne']
  linarith

private lemma tendsto_zero_euclidean_of_coords {n : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i : Fin n, Tendsto (fun t ↦ u t i) atTop (𝓝 (0 : ℝ))) : Tendsto u atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsum : Tendsto (fun t ↦ ∑ i : Fin n, (u t i) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    have h0 := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
      show Tendsto (fun t ↦ (u t i) ^ 2) atTop (𝓝 (0 : ℝ)) by simpa using (hu i).pow 2
    simpa [Finset.sum_const_zero] using h0
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
    (hsum.congr fun t ↦ (euclidean_norm_sq_eq_sum_coord_lc (u t)).symm)
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg (u t))

private lemma exists_norm_le_of_coord_le {n : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {C : Fin n → ℝ} (hu : ∀ i, ∀ t ≥ (0 : ℝ), |u t i| ≤ C i) :
    ∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖u t‖ ≤ B := by
  refine ⟨Real.sqrt (∑ i : Fin n, (C i) ^ 2), Real.sqrt_nonneg _, fun t ht ↦ ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg (u t)), euclidean_norm_sq_eq_sum_coord_lc]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  simpa [sq, sq_abs] using mul_self_le_mul_self (abs_nonneg _) (hu i t ht)

end Helpers

/-! ### 2. Euler–Lagrange Inertia, Coriolis Matrix, and Skew-Symmetry -/

section LagrangianOperators

variable {n p_K : ℕ}

/-- Linearly parameterized inertia matrix $\mathbf{H}(q) = \sum_l a_l^{(K)} \mathbf{M}^l(q)$
for a mechanical system with basis inertia matrices `M`. -/
@[expose]
def lagrangianInertia
    (M : Fin p_K → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (a_K : EuclideanSpace ℝ (Fin p_K)) (q : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ l : Fin p_K, a_K l • M l q

/-- Definitional unfolding of `lagrangianInertia`. -/
theorem lagrangianInertia_def
    (M : Fin p_K → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (a_K : EuclideanSpace ℝ (Fin p_K)) (q : EuclideanSpace ℝ (Fin n)) :
    lagrangianInertia M a_K q = ∑ l : Fin p_K, a_K l • M l q := rfl

@[simp, grind =]
theorem lagrangianInertia_apply
    (M : Fin p_K → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (a_K : EuclideanSpace ℝ (Fin p_K)) (q : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    lagrangianInertia M a_K q i j = ∑ l : Fin p_K, a_K l * M l q i j := by
  simp [lagrangianInertia_def, Matrix.sum_apply]

/-- Christoffel Coriolis matrix $\mathbf{C}(q, \dot{q})$ parameterized by `a_K`, where
`dM l q k i j = ∂_{q_k} M^l_{ij}(q)`:
`C_{ij}(q, q_dot) = (1/2) ∑_{l, k} a_l^{(K)} (dM l q k i j - dM l q i k j + dM l q j k i) q_dot_k`.
-/
@[expose]
noncomputable def coriolisMatrix
    (dM : Fin p_K → EuclideanSpace ℝ (Fin n) → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (a_K : EuclideanSpace ℝ (Fin p_K)) (q q_dot : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (1 / 2 : ℝ) * ∑ l : Fin p_K, ∑ k : Fin n,
      a_K l * (dM l q k i j - dM l q i k j + dM l q j k i) * q_dot k

/-- Definitional unfolding of `coriolisMatrix`. -/
theorem coriolisMatrix_def
    (dM : Fin p_K → EuclideanSpace ℝ (Fin n) → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (a_K : EuclideanSpace ℝ (Fin p_K)) (q q_dot : EuclideanSpace ℝ (Fin n)) :
    coriolisMatrix dM a_K q q_dot = Matrix.of fun i j ↦
      (1 / 2 : ℝ) * ∑ l : Fin p_K, ∑ k : Fin n,
        a_K l * (dM l q k i j - dM l q i k j + dM l q j k i) * q_dot k := rfl

@[simp, grind =]
theorem coriolisMatrix_apply
    (dM : Fin p_K → EuclideanSpace ℝ (Fin n) → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (a_K : EuclideanSpace ℝ (Fin p_K)) (q q_dot : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    coriolisMatrix dM a_K q q_dot i j =
      (1 / 2 : ℝ) * ∑ l : Fin p_K, ∑ k : Fin n,
        a_K l * (dM l q k i j - dM l q i k j + dM l q j k i) * q_dot k := rfl

/-- Kinetic regressor matrix $\mathbf{Y}^{(K)}(q, \dot{q}, \dot{q}_r, \ddot{q}_r)$ such that
`Y_K a_K = H(q) q_r_ddot + C(q, q_dot) q_r_dot`. -/
@[expose]
noncomputable def lagrangianKineticRegressor
    (M : Fin p_K → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (dM : Fin p_K → EuclideanSpace ℝ (Fin n) → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (q q_dot q_r_dot q_r_ddot : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin p_K) ℝ :=
  Matrix.of fun i l ↦
    (∑ k : Fin n, ∑ j : Fin n,
      (1 / 2 : ℝ) * (dM l q k i j - dM l q i k j + dM l q j k i) * q_dot k * q_r_dot j) +
      ∑ j : Fin n, M l q i j * q_r_ddot j

/-- Definitional unfolding of `lagrangianKineticRegressor`. -/
theorem lagrangianKineticRegressor_def
    (M : Fin p_K → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (dM : Fin p_K → EuclideanSpace ℝ (Fin n) → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (q q_dot q_r_dot q_r_ddot : EuclideanSpace ℝ (Fin n)) :
    lagrangianKineticRegressor M dM q q_dot q_r_dot q_r_ddot = Matrix.of fun i l ↦
      (∑ k : Fin n, ∑ j : Fin n,
        (1 / 2 : ℝ) * (dM l q k i j - dM l q i k j + dM l q j k i) * q_dot k * q_r_dot j) +
        ∑ j : Fin n, M l q i j * q_r_ddot j := rfl

@[simp, grind =]
theorem lagrangianKineticRegressor_apply
    (M : Fin p_K → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (dM : Fin p_K → EuclideanSpace ℝ (Fin n) → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (q q_dot q_r_dot q_r_ddot : EuclideanSpace ℝ (Fin n)) (i : Fin n) (l : Fin p_K) :
    lagrangianKineticRegressor M dM q q_dot q_r_dot q_r_ddot i l =
      (∑ k : Fin n, ∑ j : Fin n,
        (1 / 2 : ℝ) * (dM l q k i j - dM l q i k j + dM l q j k i) * q_dot k * q_r_dot j) +
        ∑ j : Fin n, M l q i j * q_r_ddot j := rfl

/-- **Euler–Lagrange Coriolis-force agreement**:
when each basis inertia derivative is symmetric (`dM l q k i j = dM l q k j i`), the vector
`C(q, q_dot) q_dot` agrees coordinatewise with the Euler–Lagrange centripetal/Coriolis force
$\dot{\mathbf{H}}(q)\dot{q} - \frac{1}{2}\nabla_q(\dot{q}^\top \mathbf{H}(q)\dot{q})$. -/
theorem coriolis_eulerLagrange_eq
    (dM : Fin p_K → EuclideanSpace ℝ (Fin n) → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (a_K : EuclideanSpace ℝ (Fin p_K)) (q q_dot : EuclideanSpace ℝ (Fin n))
    (hdM_sym : ∀ l k i j, dM l q k i j = dM l q k j i) (i : Fin n) :
    (Matrix.toEuclideanLin (coriolisMatrix dM a_K q q_dot) q_dot) i =
      (∑ l : Fin p_K, ∑ j : Fin n, ∑ k : Fin n, a_K l * dM l q k i j * q_dot k * q_dot j) -
        (1 / 2 : ℝ) * ∑ l : Fin p_K, ∑ j : Fin n, ∑ k : Fin n,
          a_K l * dM l q i j k * q_dot j * q_dot k := by
  change ((coriolisMatrix dM a_K q q_dot) *ᵥ q_dot.ofLp) i = _
  simp only [Matrix.mulVec, dotProduct, coriolisMatrix_apply]
  have h1 : ∑ j : Fin n,
      ((1 / 2 : ℝ) * ∑ l : Fin p_K, ∑ k : Fin n,
        a_K l * (dM l q k i j - dM l q i k j + dM l q j k i) * q_dot k) * q_dot.ofLp j =
      ∑ l : Fin p_K, ∑ j : Fin n, ∑ k : Fin n,
        (1 / 2 : ℝ) * a_K l * (dM l q k i j - dM l q i k j + dM l q j k i) *
          q_dot k * q_dot j := by
    have hinner : ∀ j : Fin n,
        ((1 / 2 : ℝ) * ∑ l : Fin p_K, ∑ k : Fin n,
          a_K l * (dM l q k i j - dM l q i k j + dM l q j k i) * q_dot k) * q_dot.ofLp j =
        ∑ l : Fin p_K, ∑ k : Fin n,
          (1 / 2 : ℝ) * a_K l * (dM l q k i j - dM l q i k j + dM l q j k i) *
            q_dot k * q_dot j := fun j ↦ by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hinner]; exact Finset.sum_comm
  rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hswap1 :
      ∑ j : Fin n, ∑ k : Fin n, (1 / 2 : ℝ) * a_K l * dM l q j k i * q_dot k * q_dot j =
      ∑ j : Fin n, ∑ k : Fin n, (1 / 2 : ℝ) * a_K l * dM l q k i j * q_dot k * q_dot j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [hdM_sym l k j i]; ring
  have hswap2 :
      ∑ j : Fin n, ∑ k : Fin n, (1 / 2 : ℝ) * a_K l * dM l q i k j * q_dot k * q_dot j =
      ∑ j : Fin n, ∑ k : Fin n, (1 / 2 : ℝ) * a_K l * dM l q i j k * q_dot j * q_dot k := by
    rw [Finset.sum_comm]
  have hdecomp :
      ∑ j : Fin n, ∑ k : Fin n,
        (1 / 2 : ℝ) * a_K l * (dM l q k i j - dM l q i k j + dM l q j k i) * q_dot k * q_dot j =
      (∑ j : Fin n, ∑ k : Fin n, (1 / 2 : ℝ) * a_K l * dM l q k i j * q_dot k * q_dot j) -
      (∑ j : Fin n, ∑ k : Fin n, (1 / 2 : ℝ) * a_K l * dM l q i k j * q_dot k * q_dot j) +
      (∑ j : Fin n, ∑ k : Fin n, (1 / 2 : ℝ) * a_K l * dM l q j k i * q_dot k * q_dot j) := by
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hhalf :
      (∑ j : Fin n, ∑ k : Fin n, (1 / 2 : ℝ) * a_K l * dM l q k i j * q_dot k * q_dot j) +
      (∑ j : Fin n, ∑ k : Fin n, (1 / 2 : ℝ) * a_K l * dM l q k i j * q_dot k * q_dot j) =
      ∑ j : Fin n, ∑ k : Fin n, a_K l * dM l q k i j * q_dot k * q_dot j := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hmul_half :
      (1 / 2 : ℝ) * ∑ j : Fin n, ∑ k : Fin n, a_K l * dM l q i j k * q_dot j * q_dot k =
      ∑ j : Fin n, ∑ k : Fin n, (1 / 2 : ℝ) * a_K l * dM l q i j k * q_dot j * q_dot k := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdecomp, hswap1, hswap2, hmul_half]; linarith

/-- **Christoffel skew-symmetry of $\dot{\mathbf{H}}(q) - 2\mathbf{C}(q, \dot{q})$**:
when each basis inertia matrix `M l (q τ)` differentiates via the chain rule
`d/dt M^l_{ij}(q(t)) = ∑_k dM l (q t) k i j * q_dot t k`, the inertia matrix
`H(τ) := lagrangianInertia M a_K (q τ)` has entrywise derivative `H' t` such that
`H' t - 2 • coriolisMatrix dM a_K (q t) (q_dot t)` is skew-symmetric and its quadratic form
vanishes identically on all `v : EuclideanSpace ℝ (Fin n)`. -/
theorem skew_symmetric_inertia_deriv_sub_two_coriolis
    {M : Fin p_K → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {dM : Fin p_K → EuclideanSpace ℝ (Fin n) → Fin n → Matrix (Fin n) (Fin n) ℝ}
    {a_K : EuclideanSpace ℝ (Fin p_K)}
    {q q_dot : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hM_deriv : ∀ l i j, HasDerivAt (fun τ ↦ M l (q τ) i j)
      (∑ k : Fin n, dM l (q t) k i j * q_dot t k) t) :
    let H' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
      ∑ l : Fin p_K, ∑ k : Fin n, a_K l * dM l (q t) k i j * q_dot t k
    (∀ i j, HasDerivAt (fun τ ↦ lagrangianInertia M a_K (q τ) i j) (H' i j) t) ∧
    (H' - (2 : ℝ) • coriolisMatrix dM a_K (q t) (q_dot t))ᵀ =
      -(H' - (2 : ℝ) • coriolisMatrix dM a_K (q t) (q_dot t)) ∧
    ∀ v : EuclideanSpace ℝ (Fin n),
      quadForm (H' - (2 : ℝ) • coriolisMatrix dM a_K (q t) (q_dot t)) v = 0 := by
  intro H'
  have hH_deriv : ∀ i j, HasDerivAt (fun τ ↦ lagrangianInertia M a_K (q τ) i j) (H' i j) t :=
    fun i j ↦ by
      rw [show (fun τ ↦ lagrangianInertia M a_K (q τ) i j) =
        fun τ ↦ ∑ l : Fin p_K, a_K l * M l (q τ) i j from
        funext fun τ ↦ lagrangianInertia_apply M a_K (q τ) i j]
      refine (HasDerivAt.fun_sum fun l _ ↦ (hM_deriv l i j).const_mul (a_K l)).congr_deriv ?_
      simp only [H', Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hskew : (H' - (2 : ℝ) • coriolisMatrix dM a_K (q t) (q_dot t))ᵀ =
      -(H' - (2 : ℝ) • coriolisMatrix dM a_K (q t) (q_dot t)) := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, H', Matrix.of_apply, coriolisMatrix_apply]
    have hmul : ∀ i' j' : Fin n,
        2 * ((1 / 2 : ℝ) * ∑ l : Fin p_K, ∑ k : Fin n,
          a_K l * (dM l (q t) k i' j' - dM l (q t) i' k j' + dM l (q t) j' k i') * q_dot t k) =
        ∑ l : Fin p_K, ∑ k : Fin n,
          a_K l * (dM l (q t) k i' j' - dM l (q t) i' k j' + dM l (q t) j' k i') * q_dot t k :=
      fun _ _ ↦ by ring
    rw [hmul j i, hmul i j, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  exact ⟨hH_deriv, hskew, fun v ↦ quadForm_eq_zero_of_skewSymm hskew v⟩

end LagrangianOperators

/-! ### 3. Regularized Adaptive Control for Lagrangian Systems -/

section LagrangianControl

variable {n p_K p_P : ℕ}

private lemma continuous_lagrangianKineticRegressor
    {M : Fin p_K → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {dM : Fin p_K → EuclideanSpace ℝ (Fin n) → Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hM_cont : ∀ l, Continuous (M l))
    (hdM_cont : ∀ l k, Continuous (fun q ↦ dM l q k)) :
    Continuous (fun z : ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ↦
      lagrangianKineticRegressor M dM z.1.1 z.1.2 z.2.1 z.2.2) := by
  refine continuous_matrix fun i l ↦ ?_
  rw [show (fun z : ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ↦
      lagrangianKineticRegressor M dM z.1.1 z.1.2 z.2.1 z.2.2 i l) =
      fun z ↦ (∑ k : Fin n, ∑ j : Fin n,
        (1 / 2 : ℝ) * (dM l z.1.1 k i j - dM l z.1.1 i k j + dM l z.1.1 j k i) *
          z.1.2 k * z.2.1 j) + ∑ j : Fin n, M l z.1.1 i j * z.2.2 j from
    funext fun z ↦ lagrangianKineticRegressor_apply M dM z.1.1 z.1.2 z.2.1 z.2.2 i l]
  have hq : Continuous (fun z : ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ↦ z.1.1) :=
    continuous_fst.comp continuous_fst
  refine (continuous_finsetSum Finset.univ fun k _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    ((continuous_const.mul
      (((((continuous_apply j).comp ((continuous_apply i).comp (hdM_cont l k))).comp hq).sub
        (((continuous_apply j).comp ((continuous_apply k).comp (hdM_cont l i))).comp hq)).add
        (((continuous_apply i).comp ((continuous_apply k).comp (hdM_cont l j))).comp hq))).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (continuous_snd.comp continuous_fst))).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (continuous_fst.comp continuous_snd))).add
    (continuous_finsetSum Finset.univ fun j _ ↦
      (((continuous_apply j).comp ((continuous_apply i).comp (hM_cont l))).comp hq).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (continuous_snd.comp continuous_snd)))

private lemma continuous_coriolisMatrix_prod
    {dM : Fin p_K → EuclideanSpace ℝ (Fin n) → Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hdM_cont : ∀ l k, Continuous (fun q ↦ dM l q k))
    (a_K : EuclideanSpace ℝ (Fin p_K)) :
    Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      coriolisMatrix dM a_K z.1 z.2) := by
  refine continuous_matrix fun i j ↦ ?_
  rw [show (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      coriolisMatrix dM a_K z.1 z.2 i j) =
      fun z ↦ (1 / 2 : ℝ) * ∑ l : Fin p_K, ∑ k : Fin n,
        a_K l * (dM l z.1 k i j - dM l z.1 i k j + dM l z.1 j k i) * z.2 k from
    funext fun z ↦ coriolisMatrix_apply dM a_K z.1 z.2 i j]
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun l _ ↦
    continuous_finsetSum Finset.univ fun k _ ↦ (continuous_const.mul
      (((((continuous_apply j).comp ((continuous_apply i).comp (hdM_cont l k))).comp
        continuous_fst).sub
        (((continuous_apply j).comp ((continuous_apply k).comp (hdM_cont l i))).comp
        continuous_fst)).add
        (((continuous_apply i).comp ((continuous_apply k).comp (hdM_cont l j))).comp
        continuous_fst))).mul ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd))

/-- **Lyapunov derivative for regularized adaptive control of Lagrangian systems** (Proposition 4.3,
label: `prop:lagr_est`): for `H(q) = lagrangianInertia M a_K q`, Christoffel Coriolis matrix
`C(q, q_dot) = coriolisMatrix dM a_K q q_dot`, closed-loop sliding dynamics
`H(q) s' + C(q, q_dot) s = -K s + Y_P(q) (a_hat_P - a_P) + Y_K (a_hat_K - a_K)`, and decoupled
mirror-descent laws `d/dt ∇ψ_K(a_hat_K) = -γ_K Y_Kᵀ s` and `d/dt ∇ψ_P(a_hat_P) = -γ_P Y_Pᵀ s`,
skew-symmetry of `H'(q) - 2 C(q, q_dot)` is derived internally from chain-rule differentiation of
`M`, yielding exact Lyapunov derivative `-quadForm K (s t)`. -/
theorem lagrangian_adaptive_control_lyapunov
    {ψ_K : EuclideanSpace ℝ (Fin p_K) → ℝ}
    {ψ_P : EuclideanSpace ℝ (Fin p_P) → ℝ}
    {M : Fin p_K → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {dM : Fin p_K → EuclideanSpace ℝ (Fin n) → Fin n → Matrix (Fin n) (Fin n) ℝ}
    {Y_P : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p_P) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ}
    {q q_dot q_r_dot q_r_ddot s s' : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat_K a_hat_K' : ℝ → EuclideanSpace ℝ (Fin p_K)}
    {a_hat_P a_hat_P' : ℝ → EuclideanSpace ℝ (Fin p_P)}
    {a_K : EuclideanSpace ℝ (Fin p_K)} {a_P : EuclideanSpace ℝ (Fin p_P)}
    {γ_K γ_P t : ℝ}
    (hγK : 0 < γ_K) (hγP : 0 < γ_P)
    (hM_sym : ∀ l, (M l (q t))ᵀ = M l (q t))
    (hM_deriv : ∀ l i j, HasDerivAt (fun τ ↦ M l (q τ) i j)
      (∑ k : Fin n, dM l (q t) k i j * q_dot t k) t)
    (hs_deriv : HasDerivAt s (s' t) t)
    (hlag : Matrix.toEuclideanLin (lagrangianInertia M a_K (q t)) (s' t) +
        Matrix.toEuclideanLin (coriolisMatrix dM a_K (q t) (q_dot t)) (s t) =
      -Matrix.toEuclideanLin K (s t) +
        Matrix.toEuclideanLin (Y_P (q t)) (a_hat_P t - a_P) +
        Matrix.toEuclideanLin
          (lagrangianKineticRegressor M dM (q t) (q_dot t) (q_r_dot t) (q_r_ddot t))
          (a_hat_K t - a_K))
    (hψK_diff : ∀ τ, DifferentiableAt ℝ ψ_K (a_hat_K τ))
    (hψP_diff : ∀ τ, DifferentiableAt ℝ ψ_P (a_hat_P τ))
    (haK_deriv : HasDerivAt a_hat_K (a_hat_K' t) t)
    (haP_deriv : HasDerivAt a_hat_P (a_hat_P' t) t)
    (hlaw_K : HasDerivAt (fun r ↦ gradient ψ_K (a_hat_K r))
      ((-γ_K) • Matrix.toEuclideanLin
        (lagrangianKineticRegressor M dM (q t) (q_dot t) (q_r_dot t) (q_r_ddot t))ᵀ (s t)) t)
    (hlaw_P : HasDerivAt (fun r ↦ gradient ψ_P (a_hat_P r))
      ((-γ_P) • Matrix.toEuclideanLin (Y_P (q t))ᵀ (s t)) t) :
    HasDerivAt
      (fun τ ↦ (1 / 2 : ℝ) * quadForm (lagrangianInertia M a_K (q τ)) (s τ) +
        (1 / γ_K) * bregmanDivergence ψ_K a_K (a_hat_K τ) +
        (1 / γ_P) * bregmanDivergence ψ_P a_P (a_hat_P τ))
      (-quadForm K (s t)) t := by
  have hH_sym : (lagrangianInertia M a_K (q t))ᵀ = lagrangianInertia M a_K (q t) := by
    ext i j; simp only [Matrix.transpose_apply, lagrangianInertia_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show M l (q t) j i = M l (q t) i j by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (hM_sym l) i) j]
  obtain ⟨hH_deriv, _, hskew_zero⟩ := skew_symmetric_inertia_deriv_sub_two_coriolis hM_deriv
  let H' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    ∑ l : Fin p_K, ∑ k : Fin n, a_K l * dM l (q t) k i j * q_dot t k
  have h1 := hasDerivAt_half_quadForm_timeVarying (A := fun τ ↦ lagrangianInertia M a_K (q τ))
    (A' := fun _ ↦ H') hH_sym hH_deriv hs_deriv
  have h2 := (hasDerivAt_bregmanDivergence_right (a := a_K) hψK_diff haK_deriv hlaw_K).const_mul
    (1 / γ_K)
  have h3 := (hasDerivAt_bregmanDivergence_right (a := a_P) hψP_diff haP_deriv hlaw_P).const_mul
    (1 / γ_P)
  refine ((h1.fun_add h2).fun_add h3).congr_deriv ?_
  have hq_cancel :
      quadForm H' (s t) = 2 * quadForm (coriolisMatrix dM a_K (q t) (q_dot t)) (s t) := by
    have h0 := hskew_zero (s t)
    have hsplit : quadForm (H' - (2 : ℝ) • coriolisMatrix dM a_K (q t) (q_dot t)) (s t) =
        quadForm H' (s t) - 2 * quadForm (coriolisMatrix dM a_K (q t) (q_dot t)) (s t) := by
      rw [quadForm_def, quadForm_def, quadForm_def]
      change ⟪s t, Matrix.toEuclideanLin (H' - (2 : ℝ) • coriolisMatrix dM a_K (q t) (q_dot t))
          (s t)⟫ = ⟪s t, Matrix.toEuclideanLin H' (s t)⟫ -
        2 * ⟪s t, Matrix.toEuclideanLin (coriolisMatrix dM a_K (q t) (q_dot t)) (s t)⟫
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
        inner_smul_right]
    linarith
  have hHs : Matrix.toEuclideanLin (lagrangianInertia M a_K (q t)) (s' t) =
      -Matrix.toEuclideanLin (coriolisMatrix dM a_K (q t) (q_dot t)) (s t) -
        Matrix.toEuclideanLin K (s t) + Matrix.toEuclideanLin (Y_P (q t)) (a_hat_P t - a_P) +
        Matrix.toEuclideanLin
          (lagrangianKineticRegressor M dM (q t) (q_dot t) (q_r_dot t) (q_r_ddot t))
          (a_hat_K t - a_K) := by rw [eq_sub_of_add_eq hlag]; abel
  have hinner_s : ⟪s t, (EuclideanSpace.equiv (Fin n) ℝ).symm
        ((lagrangianInertia M a_K (q t)).mulVec (s' t).ofLp)⟫ =
      -quadForm (coriolisMatrix dM a_K (q t) (q_dot t)) (s t) - quadForm K (s t) +
        ⟪a_hat_P t - a_P, Matrix.toEuclideanLin (Y_P (q t))ᵀ (s t)⟫ +
        ⟪a_hat_K t - a_K, Matrix.toEuclideanLin
          (lagrangianKineticRegressor M dM (q t) (q_dot t) (q_r_dot t) (q_r_ddot t))ᵀ (s t)⟫ := by
    change ⟪s t, Matrix.toEuclideanLin (lagrangianInertia M a_K (q t)) (s' t)⟫ = _
    rw [hHs, inner_add_right, inner_add_right, inner_sub_right, inner_neg_right,
      inner_toEuclideanLin_eq_transpose_lc (Y_P (q t)),
      inner_toEuclideanLin_eq_transpose_lc
        (lagrangianKineticRegressor M dM (q t) (q_dot t) (q_r_dot t) (q_r_ddot t)),
      quadForm_def, quadForm_def]; rfl
  rw [hinner_s, hq_cancel, inner_smul_right, inner_smul_right]
  field_simp [hγK.ne', hγP.ne']; ring

private lemma lagrangian_s'_norm_bound
    {M : Fin p_K → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {dM : Fin p_K → EuclideanSpace ℝ (Fin n) → Fin n → Matrix (Fin n) (Fin n) ℝ}
    {Y_P : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p_P) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ}
    {q q_dot q_r_dot q_r_ddot s s' : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat_K : ℝ → EuclideanSpace ℝ (Fin p_K)} {a_hat_P : ℝ → EuclideanSpace ℝ (Fin p_P)}
    {a_K : EuclideanSpace ℝ (Fin p_K)} {a_P : EuclideanSpace ℝ (Fin p_P)}
    {c_H B_s R_K R_P R_all : ℝ}
    (hcH : 0 < c_H) (hBs : 0 ≤ B_s) (hRK : 0 ≤ R_K) (hRP : 0 ≤ R_P)
    (hM_cont : ∀ l, Continuous (M l)) (hdM_cont : ∀ l k, Continuous (fun z ↦ dM l z k))
    (hYP_cont : Continuous Y_P)
    (hH_coerc : ∀ z (w : EuclideanSpace ℝ (Fin n)),
      c_H * ‖w‖ ^ 2 ≤ quadForm (lagrangianInertia M a_K z) w)
    (hs_bd : ∀ t ≥ (0 : ℝ), ‖s t‖ ≤ B_s)
    (haK_bd : ∀ t ≥ (0 : ℝ), ‖a_hat_K t - a_K‖ ≤ R_K + ‖a_K‖)
    (haP_bd : ∀ t ≥ (0 : ℝ), ‖a_hat_P t - a_P‖ ≤ R_P + ‖a_P‖)
    (hR_q : ∀ t ≥ (0 : ℝ), ‖q t‖ ≤ R_all)
    (hR_qd : ∀ t ≥ (0 : ℝ), ‖(q t, q_dot t)‖ ≤ R_all)
    (hR_4 : ∀ t ≥ (0 : ℝ), ‖((q t, q_dot t), (q_r_dot t, q_r_ddot t))‖ ≤ R_all)
    (hlag : ∀ t ≥ (0 : ℝ),
      Matrix.toEuclideanLin (lagrangianInertia M a_K (q t)) (s' t) +
          Matrix.toEuclideanLin (coriolisMatrix dM a_K (q t) (q_dot t)) (s t) =
        -Matrix.toEuclideanLin K (s t) + Matrix.toEuclideanLin (Y_P (q t)) (a_hat_P t - a_P) +
          Matrix.toEuclideanLin
            (lagrangianKineticRegressor M dM (q t) (q_dot t) (q_r_dot t) (q_r_ddot t))
            (a_hat_K t - a_K)) :
    ∃ M_s' ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖s' t‖ ≤ M_s' := by
  obtain ⟨C_C, hCC_nn, hCC⟩ := exists_toEuclideanLin_norm_le_on_closedBall_lc
    (continuous_coriolisMatrix_prod hdM_cont a_K) R_all
  obtain ⟨C_P, hCP_nn, hCP⟩ := exists_toEuclideanLin_norm_le_on_closedBall_lc hYP_cont R_all
  obtain ⟨C_K, hCK_nn, hCK⟩ := exists_toEuclideanLin_norm_le_on_closedBall_lc
    (continuous_lagrangianKineticRegressor hM_cont hdM_cont) R_all
  set C_gain : ℝ := ∑ i : Fin n, ∑ j : Fin n, |K i j|
  have hCg_nn : 0 ≤ C_gain :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set M_Hs : ℝ := (C_C + C_gain) * B_s + C_P * (R_P + ‖a_P‖) + C_K * (R_K + ‖a_K‖)
  have hM_Hs_nn : 0 ≤ M_Hs := by dsimp [M_Hs]; positivity
  refine ⟨M_Hs / c_H, div_nonneg hM_Hs_nn hcH.le, fun t ht ↦ ?_⟩
  have hHs_eq : Matrix.toEuclideanLin (lagrangianInertia M a_K (q t)) (s' t) =
      -Matrix.toEuclideanLin (coriolisMatrix dM a_K (q t) (q_dot t)) (s t) -
        Matrix.toEuclideanLin K (s t) + Matrix.toEuclideanLin (Y_P (q t)) (a_hat_P t - a_P) +
        Matrix.toEuclideanLin
          (lagrangianKineticRegressor M dM (q t) (q_dot t) (q_r_dot t) (q_r_ddot t))
          (a_hat_K t - a_K) := by rw [eq_sub_of_add_eq (hlag t ht)]; abel
  have hHs_norm : ‖Matrix.toEuclideanLin (lagrangianInertia M a_K (q t)) (s' t)‖ ≤ M_Hs := by
    rw [hHs_eq]
    have h1 := (hCC (q t, q_dot t) (hR_qd t ht) (s t)).trans
      (mul_le_mul_of_nonneg_left (hs_bd t ht) hCC_nn)
    have h2 := (norm_toEuclideanLin_le_sum_abs_lc K (s t)).trans
      (mul_le_mul_of_nonneg_left (hs_bd t ht) hCg_nn)
    have h3 := (hCP (q t) (hR_q t ht) (a_hat_P t - a_P)).trans
      (mul_le_mul_of_nonneg_left (haP_bd t ht) hCP_nn)
    have h4 := (hCK ((q t, q_dot t), (q_r_dot t, q_r_ddot t)) (hR_4 t ht)
      (a_hat_K t - a_K)).trans (mul_le_mul_of_nonneg_left (haK_bd t ht) hCK_nn)
    have ht1 := norm_add_le
      (-Matrix.toEuclideanLin (coriolisMatrix dM a_K (q t) (q_dot t)) (s t) -
        Matrix.toEuclideanLin K (s t) + Matrix.toEuclideanLin (Y_P (q t)) (a_hat_P t - a_P))
      (Matrix.toEuclideanLin
        (lagrangianKineticRegressor M dM (q t) (q_dot t) (q_r_dot t) (q_r_ddot t))
        (a_hat_K t - a_K))
    have ht2 := norm_add_le (-Matrix.toEuclideanLin (coriolisMatrix dM a_K (q t) (q_dot t)) (s t) -
      Matrix.toEuclideanLin K (s t)) (Matrix.toEuclideanLin (Y_P (q t)) (a_hat_P t - a_P))
    have ht3 := norm_sub_le (-Matrix.toEuclideanLin (coriolisMatrix dM a_K (q t) (q_dot t)) (s t))
      (Matrix.toEuclideanLin K (s t))
    rw [norm_neg] at ht3; dsimp [M_Hs, C_gain] at *; linarith
  have hqf_le : quadForm (lagrangianInertia M a_K (q t)) (s' t) ≤
      ‖s' t‖ * ‖Matrix.toEuclideanLin (lagrangianInertia M a_K (q t)) (s' t)‖ := by
    rw [quadForm_def]; exact real_inner_le_norm _ _
  have hprod : c_H * ‖s' t‖ ^ 2 ≤ ‖s' t‖ * M_Hs :=
    (hH_coerc (q t) (s' t)).trans (hqf_le.trans
      (mul_le_mul_of_nonneg_left hHs_norm (norm_nonneg _)))
  by_cases h0 : ‖s' t‖ = 0
  · rw [h0]; exact div_nonneg hM_Hs_nn hcH.le
  · have : 0 < ‖s' t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact (le_div_iff₀' hcH).mpr (by nlinarith)

/-- **Convergence of regularized adaptive control for Lagrangian systems** (Proposition 4.3,
label: `prop:lagr_est`): couples `s(t) = (q_dot(t) - q_d_dot(t)) + lam • (q(t) - q_d(t))`
(`lam > 0`), reference velocity and acceleration `q_r_dot(t) = q_d_dot(t) - lam • (q(t) - q_d(t))`
and `q_r_ddot(t) = q_d_ddot(t) - lam • (q_dot(t) - q_d_dot(t))`, uniformly positive-definite inertia
`c_H ‖w‖^2 ≤ quadForm (lagrangianInertia M a_K q) w`, positive-definite gain `K`, continuous
`(M, dM, Y_P)`, bounded desired trajectory `(q_d, q_d_dot, q_d_ddot)`, and radially coercive convex
potentials `(ψ_K, ψ_P)`. Proves internally (without assuming `hskew` or `hs'_bd`):
1. Uniform boundedness of `s`, `q`, `q_dot`, `a_hat_K`, and `a_hat_P`,
2. `s ∈ L²([0, ∞))`,
3. `Tendsto s atTop (𝓝 0)`,
4. `Tendsto (fun t ↦ q t - q_d t) atTop (𝓝 0)` and
   `Tendsto (fun t ↦ q_dot t - q_d_dot t) atTop (𝓝 0)`. -/
theorem lagrangian_adaptive_control_convergence
    {ψ_K : EuclideanSpace ℝ (Fin p_K) → ℝ}
    {ψ_P : EuclideanSpace ℝ (Fin p_P) → ℝ}
    {M : Fin p_K → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {dM : Fin p_K → EuclideanSpace ℝ (Fin n) → Fin n → Matrix (Fin n) (Fin n) ℝ}
    {Y_P : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p_P) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ}
    {q q_dot q_d q_d_dot q_d_ddot s s' : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat_K a_hat_K' : ℝ → EuclideanSpace ℝ (Fin p_K)}
    {a_hat_P a_hat_P' : ℝ → EuclideanSpace ℝ (Fin p_P)}
    {a_K : EuclideanSpace ℝ (Fin p_K)} {a_P : EuclideanSpace ℝ (Fin p_P)}
    {lam γ_K γ_P c_H B_d : ℝ}
    (hlam : 0 < lam) (hγK : 0 < γ_K) (hγP : 0 < γ_P) (hcH : 0 < c_H)
    (hK_pd : K.PosDef)
    (hM_cont : ∀ l, Continuous (M l))
    (hdM_cont : ∀ l k, Continuous (fun z ↦ dM l z k))
    (hYP_cont : Continuous Y_P)
    (hM_sym : ∀ l z, (M l z)ᵀ = M l z)
    (hH_coerc : ∀ z (w : EuclideanSpace ℝ (Fin n)),
      c_H * ‖w‖ ^ 2 ≤ quadForm (lagrangianInertia M a_K z) w)
    (hq_d_bd : ∀ t ≥ (0 : ℝ), ‖q_d t‖ ≤ B_d ∧ ‖q_d_dot t‖ ≤ B_d ∧ ‖q_d_ddot t‖ ≤ B_d)
    (hq_err_deriv : ∀ i : Fin n, ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun τ ↦ (q τ - q_d τ) i) ((q_dot t - q_d_dot t) i) t)
    (hs_def : ∀ t ≥ (0 : ℝ), s t = (q_dot t - q_d_dot t) + lam • (q t - q_d t))
    (hM_deriv : ∀ t ≥ (0 : ℝ), ∀ l i j, HasDerivAt (fun τ ↦ M l (q τ) i j)
      (∑ k : Fin n, dM l (q t) k i j * q_dot t k) t)
    (hs_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt s (s' t) t)
    (hlag : ∀ t ≥ (0 : ℝ),
      let q_r_dot := q_d_dot t - lam • (q t - q_d t)
      let q_r_ddot := q_d_ddot t - lam • (q_dot t - q_d_dot t)
      Matrix.toEuclideanLin (lagrangianInertia M a_K (q t)) (s' t) +
          Matrix.toEuclideanLin (coriolisMatrix dM a_K (q t) (q_dot t)) (s t) =
        -Matrix.toEuclideanLin K (s t) +
          Matrix.toEuclideanLin (Y_P (q t)) (a_hat_P t - a_P) +
          Matrix.toEuclideanLin
            (lagrangianKineticRegressor M dM (q t) (q_dot t) q_r_dot q_r_ddot)
            (a_hat_K t - a_K))
    (hψK_conv : ConvexOn ℝ Set.univ ψ_K) (hψP_conv : ConvexOn ℝ Set.univ ψ_P)
    (hψK_diff : ∀ τ, DifferentiableAt ℝ ψ_K (a_hat_K τ))
    (hψP_diff : ∀ τ, DifferentiableAt ℝ ψ_P (a_hat_P τ))
    (hψK_coerc : Tendsto (fun v ↦ bregmanDivergence ψ_K a_K v) (Bornology.cobounded _) atTop)
    (hψP_coerc : Tendsto (fun v ↦ bregmanDivergence ψ_P a_P v) (Bornology.cobounded _) atTop)
    (haK_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat_K (a_hat_K' t) t)
    (haP_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat_P (a_hat_P' t) t)
    (hlaw_K : ∀ t ≥ (0 : ℝ),
      let q_r_dot := q_d_dot t - lam • (q t - q_d t)
      let q_r_ddot := q_d_ddot t - lam • (q_dot t - q_d_dot t)
      HasDerivAt (fun r ↦ gradient ψ_K (a_hat_K r))
        ((-γ_K) • Matrix.toEuclideanLin
          (lagrangianKineticRegressor M dM (q t) (q_dot t) q_r_dot q_r_ddot)ᵀ (s t)) t)
    (hlaw_P : ∀ t ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ_P (a_hat_P r))
      ((-γ_P) • Matrix.toEuclideanLin (Y_P (q t))ᵀ (s t)) t) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      ‖s t‖ ≤ B ∧ ‖q t‖ ≤ B ∧ ‖q_dot t‖ ≤ B ∧ ‖a_hat_K t‖ ≤ B ∧ ‖a_hat_P t‖ ≤ B) ∧
    IntegrableOn (fun t ↦ ‖s t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) ∧
    Tendsto (fun t ↦ q t - q_d t) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ q_dot t - q_d_dot t) atTop (𝓝 0) := by
  obtain ⟨cK, hcK_pos, hcK⟩ := exists_pos_mul_norm_sq_le_quadForm hK_pd
  let q_r_dot : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ q_d_dot t - lam • (q t - q_d t)
  let q_r_ddot : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ q_d_ddot t - lam • (q_dot t - q_d_dot t)
  let V : ℝ → ℝ := fun τ ↦
    (1 / 2 : ℝ) * quadForm (lagrangianInertia M a_K (q τ)) (s τ) +
      (1 / γ_K) * bregmanDivergence ψ_K a_K (a_hat_K τ) +
      (1 / γ_P) * bregmanDivergence ψ_P a_P (a_hat_P τ)
  have hDK_nn : ∀ τ, 0 ≤ bregmanDivergence ψ_K a_K (a_hat_K τ) := fun τ ↦
    bregmanDivergence_nonneg_of_convexOn_lc hψK_conv (hψK_diff τ) a_K
  have hDP_nn : ∀ τ, 0 ≤ bregmanDivergence ψ_P a_P (a_hat_P τ) := fun τ ↦
    bregmanDivergence_nonneg_of_convexOn_lc hψP_conv (hψP_diff τ) a_P
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t _ ↦ by
    have : 0 ≤ quadForm (lagrangianInertia M a_K (q t)) (s t) :=
      (by positivity : 0 ≤ c_H * ‖s t‖ ^ 2).trans (hH_coerc _ _)
    have := hDK_nn t; have := hDP_nn t; dsimp [V]; positivity
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (-quadForm K (s t)) t := fun t ht ↦
    lagrangian_adaptive_control_lyapunov (q_r_dot := q_r_dot) (q_r_ddot := q_r_ddot)
      hγK hγP (fun l ↦ hM_sym l (q t)) (hM_deriv t ht) (hs_deriv t ht) (hlag t ht)
      hψK_diff hψP_diff (haK_deriv t ht) (haP_deriv t ht) (hlaw_K t ht) (hlaw_P t ht)
  have hs_cont : ContinuousOn s (Ici (0 : ℝ)) := fun t ht ↦
    (hs_deriv t ht).continuousAt.continuousWithinAt
  have hqK_cont : ContinuousOn (fun t ↦ quadForm K (s t)) (Ici (0 : ℝ)) :=
    continuousOn_quadForm K hs_cont
  obtain ⟨hV_le, hqK_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn hV_nn hV_deriv
    hqK_cont.neg hqK_cont (fun t _ ↦ quadForm_nonneg hK_pd.posSemidef _) (fun _ _ ↦ le_rfl)
  have hs_L2 := integrableOn_of_le_const_mul hcK_pos (hs_cont.norm.pow 2) (fun _ _ ↦ sq_nonneg _)
    (fun t _ ↦ hcK (s t)) hqK_int
  set B_s : ℝ := Real.sqrt (2 * V 0 / c_H)
  have hBs_nn : 0 ≤ B_s := Real.sqrt_nonneg _
  have hs_bd : ∀ t ≥ (0 : ℝ), ‖s t‖ ≤ B_s := fun t ht ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _)]; refine Real.sqrt_le_sqrt ((le_div_iff₀ hcH).mpr ?_)
    have hH := hH_coerc (q t) (s t); have hVt := hV_le t ht
    have := hDK_nn t; have := hDP_nn t
    have : 0 ≤ (1 / γ_K) * bregmanDivergence ψ_K a_K (a_hat_K t) := by positivity
    have : 0 ≤ (1 / γ_P) * bregmanDivergence ψ_P a_P (a_hat_P t) := by positivity
    change (1 / 2 : ℝ) * quadForm (lagrangianInertia M a_K (q t)) (s t) +
      (1 / γ_K) * bregmanDivergence ψ_K a_K (a_hat_K t) +
      (1 / γ_P) * bregmanDivergence ψ_P a_P (a_hat_P t) ≤ V 0 at hVt
    linarith
  obtain ⟨R_K, hRK_nn, hRK⟩ :=
    exists_norm_le_of_tendsto_bregmanDivergence_cobounded hψK_coerc (γ_K * V 0)
  obtain ⟨R_P, hRP_nn, hRP⟩ :=
    exists_norm_le_of_tendsto_bregmanDivergence_cobounded hψP_coerc (γ_P * V 0)
  have haK_bd : ∀ t ≥ (0 : ℝ), ‖a_hat_K t‖ ≤ R_K ∧ ‖a_hat_K t - a_K‖ ≤ R_K + ‖a_K‖ := fun t ht ↦
    hRK (a_hat_K t) <| bregmanDivergence_le_mul_of_inv_mul_le_lc hγK <| by
      have hVt := hV_le t ht; have := hDP_nn t
      have : 0 ≤ (1 / 2 : ℝ) * quadForm (lagrangianInertia M a_K (q t)) (s t) :=
        mul_nonneg (by norm_num) ((by positivity : 0 ≤ c_H * ‖s t‖ ^ 2).trans (hH_coerc _ _))
      have : 0 ≤ (1 / γ_P) * bregmanDivergence ψ_P a_P (a_hat_P t) := by positivity
      change (1 / 2 : ℝ) * quadForm (lagrangianInertia M a_K (q t)) (s t) +
        (1 / γ_K) * bregmanDivergence ψ_K a_K (a_hat_K t) +
        (1 / γ_P) * bregmanDivergence ψ_P a_P (a_hat_P t) ≤ V 0 at hVt
      linarith
  have haP_bd : ∀ t ≥ (0 : ℝ), ‖a_hat_P t‖ ≤ R_P ∧ ‖a_hat_P t - a_P‖ ≤ R_P + ‖a_P‖ := fun t ht ↦
    hRP (a_hat_P t) <| bregmanDivergence_le_mul_of_inv_mul_le_lc hγP <| by
      have hVt := hV_le t ht; have := hDK_nn t
      have : 0 ≤ (1 / 2 : ℝ) * quadForm (lagrangianInertia M a_K (q t)) (s t) :=
        mul_nonneg (by norm_num) ((by positivity : 0 ≤ c_H * ‖s t‖ ^ 2).trans (hH_coerc _ _))
      have : 0 ≤ (1 / γ_K) * bregmanDivergence ψ_K a_K (a_hat_K t) := by positivity
      change (1 / 2 : ℝ) * quadForm (lagrangianInertia M a_K (q t)) (s t) +
        (1 / γ_K) * bregmanDivergence ψ_K a_K (a_hat_K t) +
        (1 / γ_P) * bregmanDivergence ψ_P a_P (a_hat_P t) ≤ V 0 at hVt
      linarith
  have hfilter : ∀ i : Fin n, ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun τ ↦ (q τ - q_d τ) i) (-lam * (q t - q_d t) i + s t i) t := fun i t ht ↦ by
    refine (hq_err_deriv i t ht).congr_deriv ?_
    have hsi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) (hs_def t ht)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hsi; linarith
  have hs_coord_cont : ∀ i : Fin n, ContinuousOn (fun t ↦ s t i) (Ici (0 : ℝ)) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hs_cont
  have hs_coord_bd : ∀ i : Fin n, ∀ t ≥ (0 : ℝ), |s t i| ≤ B_s := fun i t ht ↦ by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (s t) i).trans (hs_bd t ht)
  obtain ⟨B_qe, _, hqe_bd⟩ := exists_norm_le_of_coord_le fun i ↦
    firstOrderFilter_bdd_of_bdd hlam hBs_nn (hfilter i) (hs_coord_cont i) (hs_coord_bd i)
  have hqde_bd : ∀ t ≥ (0 : ℝ), ‖q_dot t - q_d_dot t‖ ≤ B_s + lam * B_qe := fun t ht ↦ by
    rw [show q_dot t - q_d_dot t = s t - lam • (q t - q_d t) by rw [hs_def t ht]; abel]
    exact (norm_sub_le _ _).trans (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
      exact add_le_add (hs_bd t ht) (mul_le_mul_of_nonneg_left (hqe_bd t ht) hlam.le))
  have hq_bd : ∀ t ≥ (0 : ℝ), ‖q t‖ ≤ B_qe + B_d := fun t ht ↦ by
    rw [← sub_add_cancel (q t) (q_d t)]
    exact (norm_add_le _ _).trans (add_le_add (hqe_bd t ht) (hq_d_bd t ht).1)
  have hqd_bd : ∀ t ≥ (0 : ℝ), ‖q_dot t‖ ≤ B_s + lam * B_qe + B_d := fun t ht ↦ by
    rw [← sub_add_cancel (q_dot t) (q_d_dot t)]
    exact (norm_add_le _ _).trans (add_le_add (hqde_bd t ht) (hq_d_bd t ht).2.1)
  have hqrd_bd : ∀ t ≥ (0 : ℝ), ‖q_r_dot t‖ ≤ B_d + lam * B_qe := fun t ht ↦
    (norm_sub_le _ _).trans (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
      exact add_le_add (hq_d_bd t ht).2.1 (mul_le_mul_of_nonneg_left (hqe_bd t ht) hlam.le))
  have hqrdd_bd : ∀ t ≥ (0 : ℝ), ‖q_r_ddot t‖ ≤ B_d + lam * (B_s + lam * B_qe) := fun t ht ↦
    (norm_sub_le _ _).trans (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
      exact add_le_add (hq_d_bd t ht).2.2 (mul_le_mul_of_nonneg_left (hqde_bd t ht) hlam.le))
  set R_all : ℝ := max (B_qe + B_d)
    (max (B_s + lam * B_qe + B_d) (max (B_d + lam * B_qe) (B_d + lam * (B_s + lam * B_qe))))
  have hR_qd : ∀ t ≥ (0 : ℝ), ‖(q t, q_dot t)‖ ≤ R_all := fun t ht ↦ by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨(hq_bd t ht).trans (le_max_left _ _),
      (hqd_bd t ht).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  have hR_4 : ∀ t ≥ (0 : ℝ), ‖((q t, q_dot t), (q_r_dot t, q_r_ddot t))‖ ≤ R_all := fun t ht ↦ by
    rw [Prod.norm_def, max_le_iff]; refine ⟨hR_qd t ht, ?_⟩
    rw [Prod.norm_def, max_le_iff]
    exact ⟨(hqrd_bd t ht).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _))),
      (hqrdd_bd t ht).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))⟩
  obtain ⟨M_s', hMs'_nn, hs'_bd⟩ := lagrangian_s'_norm_bound hcH hBs_nn hRK_nn hRP_nn
    hM_cont hdM_cont hYP_cont hH_coerc hs_bd (fun t ht ↦ (haK_bd t ht).2)
    (fun t ht ↦ (haP_bd t ht).2) (fun t ht ↦ (hq_bd t ht).trans (le_max_left _ _)) hR_qd hR_4 hlag
  have hs_lim : Tendsto s atTop (𝓝 0) :=
    barbalat_sq_tendsto_zero hBs_nn hMs'_nn hs_L2 hs_deriv hs_bd hs'_bd
  have hq_err_lim : Tendsto (fun t ↦ q t - q_d t) atTop (𝓝 0) :=
    tendsto_zero_euclidean_of_coords fun i ↦ firstOrderFilter_tendsto_zero hlam hBs_nn
      (hfilter i) (hs_coord_cont i) (hs_coord_bd i)
      (by
        have h0 : Tendsto ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ s) atTop (𝓝 (0 : ℝ)) := by
          simpa using ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto 0).comp hs_lim
        exact h0)
  have hqd_err_lim : Tendsto (fun t ↦ q_dot t - q_d_dot t) atTop (𝓝 0) := by
    have hsub := hs_lim.sub (hq_err_lim.const_smul lam)
    rw [smul_zero, sub_zero] at hsub
    exact hsub.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by rw [hs_def t ht]; abel_nf)
  set B_out : ℝ := max (max B_s (max (B_qe + B_d) (B_s + lam * B_qe + B_d))) (max R_K R_P)
  refine ⟨⟨B_out, le_max_of_le_right (le_max_of_le_left hRK_nn), fun t ht ↦ ⟨
    (hs_bd t ht).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (hq_bd t ht).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))),
    (hqd_bd t ht).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))),
    (haK_bd t ht).1.trans ((le_max_left _ _).trans (le_max_right _ _)),
    (haP_bd t ht).1.trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩,
    hs_L2, hs_lim, hq_err_lim, hqd_err_lim⟩

end LagrangianControl

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section Witness

private lemma half_norm_sq_strongConvexOn_lc {p : ℕ} :
    StrongConvexOn Set.univ (1 : ℝ) (fun θ : EuclideanSpace ℝ (Fin p) ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ ↦ ?_⟩
  dsimp only; rw [smul_eq_mul, smul_eq_mul]
  have hβ_eq : β = 1 - α := by linarith
  have hexp1 : ‖α • u + β • v‖ ^ 2 = α ^ 2 * ‖u‖ ^ 2 + 2 * α * β * ⟪u, v⟫ + β ^ 2 * ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      RCLike.conj_to_real, RCLike.conj_to_real, real_inner_comm v u,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
  have hexp2 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm v u, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
  rw [hexp1, hexp2, hβ_eq]
  linarith [show α * ((1 / 2 : ℝ) * ‖u‖ ^ 2) + (1 - α) * ((1 / 2 : ℝ) * ‖v‖ ^ 2) -
    α * (1 - α) * ((1 / 2 : ℝ) * (1 : ℝ) * (‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2)) -
    (1 / 2 : ℝ) * (α ^ 2 * ‖u‖ ^ 2 + 2 * α * (1 - α) * ⟪u, v⟫ + (1 - α) ^ 2 * ‖v‖ ^ 2) = 0 by ring]

private lemma half_norm_sq_hasGradientAt_lc {p : ℕ} (θ : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin p) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) θ θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_half_norm_sq θ).congr_fderiv ?_
  ext w; rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

private lemma hasDerivAt_euclidean2_lc {g₀ g₁ : ℝ → ℝ} {d₀ d₁ t : ℝ}
    (h₀ : HasDerivAt g₀ d₀ t) (h₁ : HasDerivAt g₁ d₁ t) :
    HasDerivAt (fun τ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![g₀ τ, g₁ τ])
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![d₀, d₁]) t := by
  have hpi : HasDerivAt (fun τ ↦ (![g₀ τ, g₁ τ] : Fin 2 → ℝ)) ![d₀, d₁] t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa using h₀
    · simpa using h₁
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t hpi

private lemma hasDerivAt_exp_cos_sin_half {t : ℝ} :
    HasDerivAt (fun τ : ℝ ↦ Real.exp (-((1 / 2 : ℝ) * τ)) * Real.cos ((1 / 2 : ℝ) * τ))
      (-(1 / 2 : ℝ) * (Real.exp (-((1 / 2 : ℝ) * t)) * Real.cos ((1 / 2 : ℝ) * t)) -
        (1 / 2 : ℝ) * (Real.exp (-((1 / 2 : ℝ) * t)) * Real.sin ((1 / 2 : ℝ) * t))) t ∧
    HasDerivAt (fun τ : ℝ ↦ Real.exp (-((1 / 2 : ℝ) * τ)) * Real.sin ((1 / 2 : ℝ) * τ))
      (-(1 / 2 : ℝ) * (Real.exp (-((1 / 2 : ℝ) * t)) * Real.sin ((1 / 2 : ℝ) * t)) +
        (1 / 2 : ℝ) * (Real.exp (-((1 / 2 : ℝ) * t)) * Real.cos ((1 / 2 : ℝ) * t))) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * τ) (1 / 2 : ℝ) t := by
    simpa using (hasDerivAt_id t).const_mul (1 / 2 : ℝ)
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-((1 / 2 : ℝ) * τ)))
      (Real.exp (-((1 / 2 : ℝ) * t)) * -(1 / 2 : ℝ)) t := hlin.neg.exp
  have hcos : HasDerivAt (fun τ : ℝ ↦ Real.cos ((1 / 2 : ℝ) * τ))
      (-Real.sin ((1 / 2 : ℝ) * t) * (1 / 2 : ℝ)) t :=
    (Real.hasDerivAt_cos ((1 / 2 : ℝ) * t)).comp t hlin
  have hsin : HasDerivAt (fun τ : ℝ ↦ Real.sin ((1 / 2 : ℝ) * τ))
      (Real.cos ((1 / 2 : ℝ) * t) * (1 / 2 : ℝ)) t :=
    (Real.hasDerivAt_sin ((1 / 2 : ℝ) * t)).comp t hlin
  exact ⟨(hexp.fun_mul hcos).congr_deriv (by ring), (hexp.fun_mul hsin).congr_deriv (by ring)⟩

/-- **Intended-domain witness for regularized Lagrangian adaptive control
(`n = 2`, `p_K = p_P = 1`)**:
instantiates `lagrangian_adaptive_control_convergence` on a 2-DOF rigid mechanical system with
unit-mass inertia `M^0(q) = I_2`, zero Coriolis derivative `dM = 0`, gain `K = (1/2) I_2`, sliding
slope `lam = 1`, `q_d = 0`, true inertia weight `a_K = 1` with nonzero parameter error
`a_hat_K = 1/2`, and decaying spiral trajectory `q(t) = e^{-t/2} (cos(t/2), sin(t/2))` (for which
`s(t)` is orthogonal to `q_r_ddot(t) = -q_dot(t)`), confirming joint satisfiability and convergence
`s(t) → 0`, `q(t) - q_d(t) → 0`, and `q_dot(t) - q_d_dot(t) → 0`. -/
theorem lagrangian_adaptive_control_witness :
    ∃ (ψ_K ψ_P : EuclideanSpace ℝ (Fin 1) → ℝ)
      (M : Fin 1 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (dM : Fin 1 → EuclideanSpace ℝ (Fin 2) → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (Y_P : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ)
      (K : Matrix (Fin 2) (Fin 2) ℝ)
      (q q_dot q_d q_d_dot q_d_ddot s s' : ℝ → EuclideanSpace ℝ (Fin 2))
      (a_hat_K a_hat_P : ℝ → EuclideanSpace ℝ (Fin 1))
      (a_K a_P : EuclideanSpace ℝ (Fin 1)),
      K.PosDef ∧ a_hat_K 0 ≠ a_K ∧ q 0 ≠ q_d 0 ∧ s 0 ≠ 0 ∧
      (∀ t ≥ (0 : ℝ), s t = (q_dot t - q_d_dot t) + (1 : ℝ) • (q t - q_d t)) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt s (s' t) t) ∧
      (∀ t ≥ (0 : ℝ),
        let q_r_dot := q_d_dot t - (1 : ℝ) • (q t - q_d t)
        let q_r_ddot := q_d_ddot t - (1 : ℝ) • (q_dot t - q_d_dot t)
        Matrix.toEuclideanLin (lagrangianInertia M a_K (q t)) (s' t) +
            Matrix.toEuclideanLin (coriolisMatrix dM a_K (q t) (q_dot t)) (s t) =
          -Matrix.toEuclideanLin K (s t) +
            Matrix.toEuclideanLin (Y_P (q t)) (a_hat_P t - a_P) +
            Matrix.toEuclideanLin
              (lagrangianKineticRegressor M dM (q t) (q_dot t) q_r_dot q_r_ddot)
              (a_hat_K t - a_K)) ∧
      (∀ t ≥ (0 : ℝ),
        let q_r_dot := q_d_dot t - (1 : ℝ) • (q t - q_d t)
        let q_r_ddot := q_d_ddot t - (1 : ℝ) • (q_dot t - q_d_dot t)
        HasDerivAt (fun r ↦ gradient ψ_K (a_hat_K r))
          ((-1 : ℝ) • Matrix.toEuclideanLin
            (lagrangianKineticRegressor M dM (q t) (q_dot t) q_r_dot q_r_ddot)ᵀ (s t)) t ∧
        HasDerivAt (fun r ↦ gradient ψ_P (a_hat_P r))
          ((-1 : ℝ) • Matrix.toEuclideanLin (Y_P (q t))ᵀ (s t)) t) ∧
      Tendsto s atTop (𝓝 0) ∧
      Tendsto (fun t ↦ q t - q_d t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ q_dot t - q_d_dot t) atTop (𝓝 0) := by
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2
  let M : Fin 1 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
  let dM : Fin 1 → EuclideanSpace ℝ (Fin 2) → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ _ ↦ 0
  let q_d : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let f_c : ℝ → ℝ := fun t ↦ Real.exp (-((1 / 2 : ℝ) * t)) * Real.cos ((1 / 2 : ℝ) * t)
  let f_s : ℝ → ℝ := fun t ↦ Real.exp (-((1 / 2 : ℝ) * t)) * Real.sin ((1 / 2 : ℝ) * t)
  let q_w : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![f_c t, f_s t]
  let q_dot_w : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![-(1 / 2 : ℝ) * f_c t - (1 / 2 : ℝ) * f_s t,
        -(1 / 2 : ℝ) * f_s t + (1 / 2 : ℝ) * f_c t]
  let s_w : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![(1 / 2 : ℝ) * f_c t - (1 / 2 : ℝ) * f_s t,
        (1 / 2 : ℝ) * f_s t + (1 / 2 : ℝ) * f_c t]
  let s'_w : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(1 / 2 : ℝ) * f_c t, -(1 / 2 : ℝ) * f_s t]
  let Y_P_w : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ 0
  let K_w : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1 / 2]
  let a_K_w : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm ![1]
  let a_P_w : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm ![1]
  let a_hat_K_w : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦
    (EuclideanSpace.equiv (Fin 1) ℝ).symm ![1 / 2]
  let a_hat_P_w : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦
    (EuclideanSpace.equiv (Fin 1) ℝ).symm ![0]
  have hψ_grad : gradient ψ = id := funext fun θ ↦ (half_norm_sq_hasGradientAt_lc θ).gradient
  have hψ_sc : StrongConvexOn Set.univ (1 : ℝ) ψ := half_norm_sq_strongConvexOn_lc
  have hψ_diff : ∀ θ, DifferentiableAt ℝ ψ θ := fun θ ↦
    (half_norm_sq_hasGradientAt_lc θ).differentiableAt
  have hψ_conv : ConvexOn ℝ Set.univ ψ := strongConvexOn_zero.mp (hψ_sc.mono zero_le_one)
  have hψ_coerc : ∀ a₀, Tendsto (fun v ↦ bregmanDivergence ψ a₀ v) (Bornology.cobounded _) atTop :=
    fun a₀ ↦ tendsto_bregmanDivergence_cobounded_of_strongConvexOn zero_lt_one hψ_sc hψ_diff a₀
  have hK_pd : K_w.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hH_coerc : ∀ z (w : EuclideanSpace ℝ (Fin 2)),
      (1 : ℝ) * ‖w‖ ^ 2 ≤ quadForm (lagrangianInertia M a_K_w z) w := fun z w ↦ by
    have hH : lagrangianInertia M a_K_w z = 1 := by
      ext i j; simp [lagrangianInertia_apply, M, a_K_w, Matrix.one_apply]
    rw [hH, quadForm_def]
    change 1 * ‖w‖ ^ 2 ≤ ⟪w, Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ) w⟫
    rw [Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul]
  have hq_err_d : ∀ i : Fin 2, ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun τ ↦ (q_w τ - q_d τ) i) ((q_dot_w t - q_d t) i) t := fun i t _ ↦ by
    fin_cases i
    · simpa [q_w, q_d, q_dot_w, f_c, f_s] using (hasDerivAt_exp_cos_sin_half (t := t)).1
    · simpa [q_w, q_d, q_dot_w, f_c, f_s] using (hasDerivAt_exp_cos_sin_half (t := t)).2
  have hs_def_w : ∀ t ≥ (0 : ℝ), s_w t = (q_dot_w t - q_d t) + (1 : ℝ) • (q_w t - q_d t) :=
    fun t _ ↦ by ext i; fin_cases i <;> simp [s_w, q_dot_w, q_w, q_d] <;> ring
  have hs_d_w : ∀ t ≥ (0 : ℝ), HasDerivAt s_w (s'_w t) t := fun t _ ↦
    hasDerivAt_euclidean2_lc
      ((((hasDerivAt_exp_cos_sin_half (t := t)).1.const_mul (1 / 2 : ℝ)).sub
        ((hasDerivAt_exp_cos_sin_half (t := t)).2.const_mul (1 / 2 : ℝ))).congr_deriv
        (by dsimp [f_c, f_s]; ring))
      ((((hasDerivAt_exp_cos_sin_half (t := t)).2.const_mul (1 / 2 : ℝ)).add
        ((hasDerivAt_exp_cos_sin_half (t := t)).1.const_mul (1 / 2 : ℝ))).congr_deriv
        (by dsimp [f_c, f_s]; ring))
  have hlag_w : ∀ t ≥ (0 : ℝ),
      let q_r_dot := q_d t - (1 : ℝ) • (q_w t - q_d t)
      let q_r_ddot := q_d t - (1 : ℝ) • (q_dot_w t - q_d t)
      Matrix.toEuclideanLin (lagrangianInertia M a_K_w (q_w t)) (s'_w t) +
          Matrix.toEuclideanLin (coriolisMatrix dM a_K_w (q_w t) (q_dot_w t)) (s_w t) =
        -Matrix.toEuclideanLin K_w (s_w t) +
          Matrix.toEuclideanLin (Y_P_w (q_w t)) (a_hat_P_w t - a_P_w) +
          Matrix.toEuclideanLin
            (lagrangianKineticRegressor M dM (q_w t) (q_dot_w t) q_r_dot q_r_ddot)
            (a_hat_K_w t - a_K_w) := fun t _ ↦ by
    dsimp only; ext i
    change ((lagrangianInertia M a_K_w (q_w t)) *ᵥ (s'_w t).ofLp) i +
        ((coriolisMatrix dM a_K_w (q_w t) (q_dot_w t)) *ᵥ (s_w t).ofLp) i =
      -(K_w *ᵥ (s_w t).ofLp) i + (Y_P_w (q_w t) *ᵥ (a_hat_P_w t - a_P_w).ofLp) i +
        ((lagrangianKineticRegressor M dM (q_w t) (q_dot_w t)
          (q_d t - (1 : ℝ) • (q_w t - q_d t)) (q_d t - (1 : ℝ) • (q_dot_w t - q_d t))) *ᵥ
          (a_hat_K_w t - a_K_w).ofLp) i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, lagrangianInertia_apply, coriolisMatrix_apply,
        lagrangianKineticRegressor_apply, M, dM, Y_P_w, K_w, Matrix.diagonal_apply,
        Matrix.one_apply, q_w, q_dot_w, q_d, s_w, s'_w, a_K_w, a_hat_K_w] <;> ring
  have hlaw_K_w : ∀ t ≥ (0 : ℝ),
      let q_r_dot := q_d t - (1 : ℝ) • (q_w t - q_d t)
      let q_r_ddot := q_d t - (1 : ℝ) • (q_dot_w t - q_d t)
      HasDerivAt (fun r ↦ gradient ψ (a_hat_K_w r))
        ((-1 : ℝ) • Matrix.toEuclideanLin
          (lagrangianKineticRegressor M dM (q_w t) (q_dot_w t) q_r_dot q_r_ddot)ᵀ (s_w t)) t :=
    fun t _ ↦ by
      dsimp only; rw [hψ_grad]
      have h0 : Matrix.toEuclideanLin
          (lagrangianKineticRegressor M dM (q_w t) (q_dot_w t)
            (q_d t - (1 : ℝ) • (q_w t - q_d t)) (q_d t - (1 : ℝ) • (q_dot_w t - q_d t)))ᵀ
          (s_w t) = 0 := by
        ext l; fin_cases l
        change ((lagrangianKineticRegressor M dM (q_w t) (q_dot_w t)
          (q_d t - (1 : ℝ) • (q_w t - q_d t)) (q_d t - (1 : ℝ) • (q_dot_w t - q_d t)))ᵀ *ᵥ
          (s_w t).ofLp) 0 = 0
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lagrangianKineticRegressor_apply,
          M, dM, Matrix.one_apply, q_w, q_dot_w, q_d, s_w]; ring
      rw [h0, smul_zero]; exact hasDerivAt_const t (a_hat_K_w t)
  have hlaw_P_w : ∀ t ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ (a_hat_P_w r))
      ((-1 : ℝ) • Matrix.toEuclideanLin (Y_P_w (q_w t))ᵀ (s_w t)) t := fun t _ ↦ by
    rw [hψ_grad]
    simp only [Y_P_w, Matrix.transpose_zero, map_zero, LinearMap.zero_apply, smul_zero]
    exact hasDerivAt_const t (a_hat_P_w t)
  have hconv := lagrangian_adaptive_control_convergence
    (ψ_K := ψ) (ψ_P := ψ) (M := M) (dM := dM) (Y_P := Y_P_w) (K := K_w)
    (q := q_w) (q_dot := q_dot_w) (q_d := q_d) (q_d_dot := q_d) (q_d_ddot := q_d)
    (s := s_w) (s' := s'_w) (a_hat_K := a_hat_K_w) (a_hat_K' := fun _ ↦ 0)
    (a_hat_P := a_hat_P_w) (a_hat_P' := fun _ ↦ 0) (a_K := a_K_w) (a_P := a_P_w)
    (lam := 1) (γ_K := 1) (γ_P := 1) (c_H := 1) (B_d := 0)
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one hK_pd
    (fun _ ↦ continuous_const) (fun _ _ ↦ continuous_const) continuous_const
    (fun _ _ ↦ Matrix.transpose_one) hH_coerc (fun _ _ ↦ by simp [q_d]) hq_err_d hs_def_w
    (fun t _ l i j ↦ by
      rw [show (∑ k : Fin 2, dM l (q_w t) k i j * q_dot_w t k) = 0 by simp [dM]]
      exact hasDerivAt_const t (M l (q_w t) i j))
    hs_d_w hlag_w hψ_conv hψ_conv (fun _ ↦ hψ_diff _) (fun _ ↦ hψ_diff _)
    (hψ_coerc a_K_w) (hψ_coerc a_P_w)
    (fun t _ ↦ hasDerivAt_const t _) (fun t _ ↦ hasDerivAt_const t _) hlaw_K_w hlaw_P_w
  have haK_ne : a_hat_K_w 0 ≠ a_K_w := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp [a_hat_K_w, a_K_w] at h1
  have hq0_ne : q_w 0 ≠ q_d 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [q_w, q_d, f_c] at h1
  have hs0_ne : s_w 0 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [s_w, f_c, f_s] at h1
  exact ⟨ψ, ψ, M, dM, Y_P_w, K_w, q_w, q_dot_w, q_d, q_d, q_d, s_w, s'_w, a_hat_K_w, a_hat_P_w,
    a_K_w, a_P_w, hK_pd, haK_ne, hq0_ne, hs0_ne, hs_def_w, hs_d_w, hlag_w,
    fun t ht ↦ ⟨hlaw_K_w t ht, hlaw_P_w t ht⟩,
    hconv.2.2.1, hconv.2.2.2.1, hconv.2.2.2.2⟩

end Witness

end Papers.arxiv_1912_13154
