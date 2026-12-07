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
# Regularized Hamiltonian Dynamics Prediction

This module formalizes Section 4.2 (Proposition 4.2, Equation (30), with proof in Appendix F.4) and
Appendix G (further results on dynamics prediction for separable and robotic Hamiltonian systems)
of Boffi and Slotine, *Implicit Regularization and Momentum Algorithms in Nonlinearly Parameterized
Adaptive Control and Prediction* (`arXiv:1912.13154v7`):

1. **Block-Jacobian contraction algebra and counterexample**:
   - Coupled Schur-complement block contraction (`hamiltonian_block_contraction_ineq`) and
     two-point separable contraction (`separable_hamiltonian_contraction_ineq`) for distinct
     mean-value Hessians $(M_T, M_U)$ under the operator-norm bound $M^2 < 4 k_p k_q$.
   - Concrete counterexample (`separable_hamiltonian_contraction_counterexample`) refuting the
     signed $\lambda_{\max}$ condition in Section 4.2 (Equation (30)) on `Fin 2`.
2. **Lyapunov cancellation and asymptotic trajectory convergence without a priori derivative
   bounds**:
   - Robotic Hamiltonian $\mathcal{H}(p, q) = \langle Y_T(p, q), a_T \rangle +
     \langle Y_U(q), a_U \rangle$ with decoupled mirror potentials $(\psi_T, \psi_U)$
     (`robotic_hamiltonian_predictor_lyapunov`, `robotic_hamiltonian_predictor_convergence`),
   - Coupled Hamiltonian $\mathcal{H}(p, q) = \langle Y(p, q), a \rangle$
     (`hamiltonian_predictor_lyapunov`, `hamiltonian_predictor_convergence`),
   - Separable Hamiltonian $\mathcal{H}(p, q) = \langle Y_T(p), a_T \rangle +
     \langle Y_U(q), a_U \rangle$ (`separable_hamiltonian_predictor_lyapunov`,
     `separable_hamiltonian_predictor_convergence`),
   - Non-vacuity witness on a 2-DOF isotropic harmonic oscillator
     (`separable_hamiltonian_predictor_witness`).

All declarations live in `namespace Papers.arxiv_1912_13154`.

## Main declarations

- `hamiltonian_block_contraction_ineq`,
  `separable_hamiltonian_contraction_ineq`,
  `separable_hamiltonian_contraction_counterexample`.
- `robotic_hamiltonian_predictor_lyapunov`,
  `robotic_hamiltonian_predictor_convergence`,
  `hamiltonian_predictor_lyapunov`,
  `hamiltonian_predictor_convergence`,
  `separable_hamiltonian_predictor_lyapunov`,
  `separable_hamiltonian_predictor_convergence`,
  `separable_hamiltonian_predictor_witness`.

## Source correspondence

All references are to `arXiv:1912.13154v7`:
- Section 4.2 & Appendix F.4 (Proposition 4.2, Equation (30)): `hamiltonian_block_contraction_ineq`,
  `separable_hamiltonian_contraction_ineq`, `separable_hamiltonian_contraction_counterexample`,
  `hamiltonian_predictor_lyapunov`, `hamiltonian_predictor_convergence`.
- Appendix G (separable and robotic Hamiltonians): `robotic_hamiltonian_predictor_lyapunov`,
  `robotic_hamiltonian_predictor_convergence`, `separable_hamiltonian_predictor_lyapunov`,
  `separable_hamiltonian_predictor_convergence`, `separable_hamiltonian_predictor_witness`.

## Formalization notes

In Section 4.2 (Proposition 4.2 and Equation (30)) and Appendix G, Euclidean-metric contraction
(uniform negative definiteness of the symmetric part of the closed-loop error Jacobian
$\mathbf{J}$) for a separable Hamiltonian $\mathcal{H}(p, q) = T(p) + U(q)$ is written as
$k_q k_p > \frac{1}{4}\lambda_{\max}^2(\nabla_{\hat{p}}^2 T(\hat{p}) -
\nabla_{\hat{q}}^2 U(\hat{q}))$. Because $\lambda_{\min}$ and $\lambda_{\max}$ denote signed
extreme eigenvalues, the Schur complement of
$\frac{1}{2}(\mathbf{J} + \mathbf{J}^\top) = \begin{pmatrix} -k_p I & \frac{1}{2}(H_T - H_U) \\
\frac{1}{2}(H_T - H_U) & -k_q I \end{pmatrix}$ requires bounding the squared operator norm
$\|H_T - H_U\|_{\mathrm{op}}^2 = \max(\lambda_{\max}^2, \lambda_{\min}^2)$ rather than the
signed maximum eigenvalue alone (and across the two distinct mean-value evaluation points of
$\nabla_p^2 T$ and $\nabla_q^2 U$). When $H_T - H_U$ has a negative eigenvalue of magnitude larger
than $2\sqrt{k_p k_q}$, the printed inequality holds while $\mathbf{J} + \mathbf{J}^\top$ fails to
be negative definite (`separable_hamiltonian_contraction_counterexample`). Replacing
$\lambda_{\max}$ by an operator-norm bound $M$ satisfying $M^2 < 4 k_p k_q$ restores uniform
negative definiteness (`separable_hamiltonian_contraction_ineq`) and global prediction-error
convergence (`separable_hamiltonian_predictor_convergence`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_1912_13154

/-! ### 1. Matrix–Euclidean Adjoints, Compact-Ball Bounds, and Barbalat Helpers -/

section Helpers

private lemma inner_toEuclideanLin_eq_transpose {m k : ℕ}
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

private lemma euclidean_norm_sq_eq_sum_coord {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_nn := hf a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi); nlinarith

private lemma norm_toEuclideanLin_le_sum_abs {m k : ℕ}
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
    rw [euclidean_norm_sq_eq_sum_coord,
      show (∑ i : Fin m, ((Matrix.toEuclideanLin A w) i) ^ 2) =
        ∑ i : Fin m, |(Matrix.toEuclideanLin A w) i| ^ 2 from
        Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm]
    exact sum_sq_le_sq_sum_of_nonneg Finset.univ fun _ _ ↦ abs_nonneg _
  have hle : ‖Matrix.toEuclideanLin A w‖ ≤ ∑ i : Fin m, |(Matrix.toEuclideanLin A w) i| := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  exact hle.trans ((Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (Finset.sum_mul ..).symm)

private lemma exists_toEuclideanLin_norm_le_on_closedBall {X : Type*}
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
  exact (norm_toEuclideanLin_le_sum_abs (F x) w).trans
    (mul_le_mul_of_nonneg_right hle (norm_nonneg w))

private lemma continuousOn_toEuclideanLin {X : Type*} [TopologicalSpace X] {m k : ℕ}
    {F : X → Matrix (Fin m) (Fin k) ℝ} {z : ℝ → X} {w : ℝ → EuclideanSpace ℝ (Fin k)}
    {s : Set ℝ} (hF : Continuous F) (hz : ContinuousOn z s) (hw : ContinuousOn w s) :
    ContinuousOn (fun t ↦ Matrix.toEuclideanLin (F (z t)) (w t)) s := by
  rw [show (fun t ↦ Matrix.toEuclideanLin (F (z t)) (w t)) =
      fun t ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm
        (fun i ↦ ∑ j : Fin k, F (z t) i j * w t j) from by
    ext t i; change (F (z t) *ᵥ (w t).ofLp) i = _; simp [Matrix.mulVec, dotProduct]]
  refine (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp_continuousOn ?_
  rw [continuousOn_pi]; intro i
  refine continuousOn_finsetSum Finset.univ fun j _ ↦
    (((continuous_apply j).comp ((continuous_apply i).comp hF)).comp_continuousOn hz).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hw)

private lemma bregmanDivergence_nonneg_of_convexOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : E → ℝ} (hψ_conv : ConvexOn ℝ Set.univ ψ) {y : E}
    (hψ_diff : DifferentiableAt ℝ ψ y) (x : E) : 0 ≤ bregmanDivergence ψ x y := by
  simpa using bregmanDivergence_ge_strongConvex (l := 0)
    (by simpa [strongConvexOn_zero] using hψ_conv) hψ_diff x

private lemma bregmanDivergence_le_mul_of_inv_mul_le {a b γ : ℝ} (hγ : 0 < γ)
    (hle : (1 / γ) * a ≤ b) : a ≤ γ * b := by
  have hmul := mul_le_mul_of_nonneg_left hle hγ.le
  have hsimp : γ * ((1 / γ) * a) = a := by field_simp [hγ.ne']
  linarith

private lemma hamiltonian_phase_barbalat {n : ℕ}
    {p_tilde q_tilde p_tilde' q_tilde' : ℝ → EuclideanSpace ℝ (Fin n)}
    {V V' : ℝ → ℝ} {c M_p M_q : ℝ}
    (hc : 0 < c) (hMp : 0 ≤ M_p) (hMq : 0 ≤ M_q)
    (hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t)
    (hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t)
    (hV'_cont : ContinuousOn V' (Ici (0 : ℝ)))
    (hV'_le : ∀ t ≥ (0 : ℝ), V' t ≤ -c * (‖p_tilde t‖ ^ 2 + ‖q_tilde t‖ ^ 2))
    (hp_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt p_tilde (p_tilde' t) t)
    (hq_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt q_tilde (q_tilde' t) t)
    (hp_bd : ∀ t ≥ (0 : ℝ), ‖p_tilde t‖ ≤ Real.sqrt (2 * V 0))
    (hq_bd : ∀ t ≥ (0 : ℝ), ‖q_tilde t‖ ≤ Real.sqrt (2 * V 0))
    (hp'_bd : ∀ t ≥ (0 : ℝ), ‖p_tilde' t‖ ≤ M_p)
    (hq'_bd : ∀ t ≥ (0 : ℝ), ‖q_tilde' t‖ ≤ M_q) :
    IntegrableOn (fun t ↦ ‖p_tilde t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖q_tilde t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto p_tilde atTop (𝓝 0) ∧ Tendsto q_tilde atTop (𝓝 0) := by
  have hp_c : ContinuousOn p_tilde (Ici 0) := fun t ht ↦
    (hp_deriv t ht).continuousAt.continuousWithinAt
  have hq_c : ContinuousOn q_tilde (Ici 0) := fun t ht ↦
    (hq_deriv t ht).continuousAt.continuousWithinAt
  let g : ℝ → ℝ := fun t ↦ c * (‖p_tilde t‖ ^ 2 + ‖q_tilde t‖ ^ 2)
  obtain ⟨_, hg_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn hV_nn hV_deriv hV'_cont
    (continuousOn_const.mul ((hp_c.norm.pow 2).add (hq_c.norm.pow 2)))
    (fun t _ ↦ by dsimp [g]; positivity) (fun t ht ↦ by dsimp [g]; linarith [hV'_le t ht])
  have hp_int := integrableOn_of_le_const_mul hc (hp_c.norm.pow 2) (fun _ _ ↦ sq_nonneg _)
    (fun t _ ↦ by dsimp [g]; nlinarith [sq_nonneg ‖q_tilde t‖]) hg_int
  have hq_int := integrableOn_of_le_const_mul hc (hq_c.norm.pow 2) (fun _ _ ↦ sq_nonneg _)
    (fun t _ ↦ by dsimp [g]; nlinarith [sq_nonneg ‖p_tilde t‖]) hg_int
  exact ⟨hp_int, hq_int,
    barbalat_sq_tendsto_zero (Real.sqrt_nonneg _) hMp hp_int hp_deriv hp_bd hp'_bd,
    barbalat_sq_tendsto_zero (Real.sqrt_nonneg _) hMq hq_int hq_deriv hq_bd hq'_bd⟩

end Helpers

/-! ### 2. Block-Jacobian Contraction Algebra and Counterexample -/

section HamiltonianContraction

variable {n : ℕ}

/-- **Coupled block-Jacobian contraction inequality** (Proposition 4.2,
label: `prop:ham_estimate`):
for diagonal contraction rates `α_p > 0`, `α_q > 0` and coupling bound `M` satisfying
`M^2 < 4 * α_p * α_q`, there exists an explicit `c > 0` such that whenever symmetric `H_pp`
and off-diagonal blocks satisfy
`⟪p_tilde, (-k_p I - M_pq) p_tilde⟫ ≤ -α_p ‖p_tilde‖^2`,
`⟪q_tilde, (-k_q I + M_qp) q_tilde⟫ ≤ -α_q ‖q_tilde‖^2`, and
`∀ v, ‖Matrix.toEuclideanLin (H_pp - H_qq) v‖ ≤ M * ‖v‖`, the coupled phase-space quadratic form
decays at least as `-c * (‖p_tilde‖^2 + ‖q_tilde‖^2)`. -/
theorem hamiltonian_block_contraction_ineq {α_p α_q M : ℝ}
    (hαp : 0 < α_p) (hαq : 0 < α_q) (hschur : M ^ 2 < 4 * α_p * α_q) :
    ∃ c > (0 : ℝ), ∀ (p_tilde q_tilde : EuclideanSpace ℝ (Fin n))
      (M_pq M_qp H_pp H_qq : Matrix (Fin n) (Fin n) ℝ) (k_p k_q : ℝ),
      H_ppᵀ = H_pp →
      ⟪p_tilde, -k_p • p_tilde - Matrix.toEuclideanLin M_pq p_tilde⟫ ≤ -α_p * ‖p_tilde‖ ^ 2 →
      ⟪q_tilde, -k_q • q_tilde + Matrix.toEuclideanLin M_qp q_tilde⟫ ≤ -α_q * ‖q_tilde‖ ^ 2 →
      (∀ v : EuclideanSpace ℝ (Fin n), ‖Matrix.toEuclideanLin (H_pp - H_qq) v‖ ≤ M * ‖v‖) →
      ⟪p_tilde, -k_p • p_tilde - Matrix.toEuclideanLin M_pq p_tilde -
          Matrix.toEuclideanLin H_qq q_tilde⟫ +
        ⟪q_tilde, Matrix.toEuclideanLin H_pp p_tilde - k_q • q_tilde +
          Matrix.toEuclideanLin M_qp q_tilde⟫ ≤
        -c * (‖p_tilde‖ ^ 2 + ‖q_tilde‖ ^ 2) := by
  have hdisc : 0 < α_p * α_q - (1 / 4 : ℝ) * M ^ 2 := by linarith
  set c : ℝ := min (α_p / 2) (min (α_q / 2) ((α_p * α_q - (1 / 4 : ℝ) * M ^ 2) / (α_p + α_q)))
  have hc_pos : 0 < c :=
    lt_min (by positivity) (lt_min (by positivity) (div_pos hdisc (by positivity)))
  refine ⟨c, hc_pos,
    fun p_tilde q_tilde M_pq M_qp H_pp H_qq k_p k_q hHpp_sym hp_bd hq_bd hdiff ↦ ?_⟩
  have hc_p : c ≤ α_p / 2 := min_le_left _ _
  have hc_q : c ≤ α_q / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_prod : c * (α_p + α_q) ≤ α_p * α_q - (1 / 4 : ℝ) * M ^ 2 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hprod_ge : (1 / 4 : ℝ) * M ^ 2 ≤ (α_p - c) * (α_q - c) := by
    have : 0 ≤ c ^ 2 := sq_nonneg c; nlinarith
  have hαp' : 0 < α_p - c := by linarith
  have hcross_bound : M * ‖p_tilde‖ * ‖q_tilde‖ ≤
      (α_p - c) * ‖p_tilde‖ ^ 2 + (α_q - c) * ‖q_tilde‖ ^ 2 := by
    have hsq : 0 ≤ (2 * (α_p - c) * ‖p_tilde‖ - M * ‖q_tilde‖) ^ 2 := sq_nonneg _
    have hmul : 4 * (α_p - c) * (M * ‖p_tilde‖ * ‖q_tilde‖) ≤
        4 * (α_p - c) * ((α_p - c) * ‖p_tilde‖ ^ 2 + (α_q - c) * ‖q_tilde‖ ^ 2) := by
      have : 0 ≤ ‖q_tilde‖ ^ 2 := sq_nonneg _; nlinarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hcross_le :
      ⟪q_tilde, Matrix.toEuclideanLin H_pp p_tilde⟫ -
        ⟪p_tilde, Matrix.toEuclideanLin H_qq q_tilde⟫ ≤ M * ‖p_tilde‖ * ‖q_tilde‖ := by
    rw [inner_toEuclideanLin_eq_transpose, hHpp_sym, ← inner_sub_right, ← LinearMap.sub_apply,
      ← map_sub]
    calc ⟪p_tilde, Matrix.toEuclideanLin (H_pp - H_qq) q_tilde⟫
        ≤ ‖p_tilde‖ * ‖Matrix.toEuclideanLin (H_pp - H_qq) q_tilde‖ := real_inner_le_norm _ _
      _ ≤ ‖p_tilde‖ * (M * ‖q_tilde‖) :=
          mul_le_mul_of_nonneg_left (hdiff q_tilde) (norm_nonneg _)
      _ = M * ‖p_tilde‖ * ‖q_tilde‖ := by ring
  have hsplit_p :
      ⟪p_tilde, -k_p • p_tilde - Matrix.toEuclideanLin M_pq p_tilde -
          Matrix.toEuclideanLin H_qq q_tilde⟫ =
      ⟪p_tilde, -k_p • p_tilde - Matrix.toEuclideanLin M_pq p_tilde⟫ -
        ⟪p_tilde, Matrix.toEuclideanLin H_qq q_tilde⟫ := inner_sub_right _ _ _
  have hsplit_q :
      ⟪q_tilde, Matrix.toEuclideanLin H_pp p_tilde - k_q • q_tilde +
          Matrix.toEuclideanLin M_qp q_tilde⟫ =
      ⟪q_tilde, Matrix.toEuclideanLin H_pp p_tilde⟫ +
        ⟪q_tilde, -k_q • q_tilde + Matrix.toEuclideanLin M_qp q_tilde⟫ := by
    have hvec : Matrix.toEuclideanLin H_pp p_tilde - k_q • q_tilde +
          Matrix.toEuclideanLin M_qp q_tilde =
        Matrix.toEuclideanLin H_pp p_tilde +
          (-k_q • q_tilde + Matrix.toEuclideanLin M_qp q_tilde) := by rw [neg_smul]; abel
    rw [hvec, inner_add_right]
  linarith

/-- **Two-point separable Hamiltonian block-contraction inequality** (Equation (30),
label: `eqn:contr_sep`): for positive feedback gains `k_p, k_q > 0` and an operator-norm bound `M`
satisfying the repaired contraction condition `M^2 < 4 * k_p * k_q`, there exists `c > 0` such that
for any two distinct mean-value Hessians `M_T, M_U : Matrix (Fin n) (Fin n) ℝ` with `M_T` symmetric
and `∀ v, ‖Matrix.toEuclideanLin (M_T - M_U) v‖ ≤ M * ‖v‖`, the separable Hamiltonian
error-Jacobian quadratic form obeys
`⟪p_tilde, -k_p • p_tilde - Matrix.toEuclideanLin M_U q_tilde⟫ +
  ⟪q_tilde, Matrix.toEuclideanLin M_T p_tilde - k_q • q_tilde⟫ ≤
  -c * (‖p_tilde‖^2 + ‖q_tilde‖^2)`. -/
theorem separable_hamiltonian_contraction_ineq {k_p k_q M : ℝ}
    (hkp : 0 < k_p) (hkq : 0 < k_q) (hschur : M ^ 2 < 4 * k_p * k_q) :
    ∃ c > (0 : ℝ), ∀ (p_tilde q_tilde : EuclideanSpace ℝ (Fin n))
      (M_T M_U : Matrix (Fin n) (Fin n) ℝ),
      M_Tᵀ = M_T →
      (∀ v : EuclideanSpace ℝ (Fin n), ‖Matrix.toEuclideanLin (M_T - M_U) v‖ ≤ M * ‖v‖) →
      ⟪p_tilde, -k_p • p_tilde - Matrix.toEuclideanLin M_U q_tilde⟫ +
        ⟪q_tilde, Matrix.toEuclideanLin M_T p_tilde - k_q • q_tilde⟫ ≤
        -c * (‖p_tilde‖ ^ 2 + ‖q_tilde‖ ^ 2) := by
  obtain ⟨c, hc_pos, hc_spec⟩ := hamiltonian_block_contraction_ineq (n := n) hkp hkq hschur
  refine ⟨c, hc_pos, fun p_tilde q_tilde M_T M_U hMT_sym hdiff ↦ ?_⟩
  have hp_bd : ⟪p_tilde, -k_p • p_tilde - Matrix.toEuclideanLin (0 : Matrix (Fin n) (Fin n) ℝ)
      p_tilde⟫ ≤ -k_p * ‖p_tilde‖ ^ 2 := by simp [inner_neg_right, inner_smul_right]
  have hq_bd : ⟪q_tilde, -k_q • q_tilde + Matrix.toEuclideanLin (0 : Matrix (Fin n) (Fin n) ℝ)
      q_tilde⟫ ≤ -k_q * ‖q_tilde‖ ^ 2 := by simp [inner_neg_right, inner_smul_right]
  simpa using hc_spec p_tilde q_tilde 0 0 M_T M_U k_p k_q hMT_sym hp_bd hq_bd hdiff

/-- **Counterexample to the signed-eigenvalue condition for separable Hamiltonian contraction**
(Equation (30), label: `eqn:contr_sep`): on `EuclideanSpace ℝ (Fin 2)` with positive-definite
quadratic Hessians `H_T = I_2` and `H_U = diag(1/4, 11/2)` and gains `k_p = k_q = 1`:
1. Both `H_T` and `H_U` are symmetric positive definite (`Matrix.PosDef`),
2. The signed maximum eigenvalue of `H_T - H_U = diag(3/4, -9/2)` is `3/4`
   (`∀ w, ‖w‖ = 1 → quadForm (H_T - H_U) w ≤ 3/4`, attained at `e₀ = (1, 0)`), strictly satisfying
   `(1 / 4) * (3 / 4)^2 < k_q * k_p`,
3. Yet at the nonzero phase-space error `(p_tilde, q_tilde) = ((0, 1), (0, -1))`, the symmetric
   part of the separable error Jacobian evaluates to `+5 / 2 > 0`, refuting Euclidean-metric
   contraction. -/
theorem separable_hamiltonian_contraction_counterexample :
    ∃ (H_T H_U : Matrix (Fin 2) (Fin 2) ℝ) (k_p k_q lam_max : ℝ)
      (e₀ p_tilde q_tilde : EuclideanSpace ℝ (Fin 2)),
      0 < k_p ∧ 0 < k_q ∧ H_T.PosDef ∧ H_U.PosDef ∧
      ‖e₀‖ = 1 ∧ quadForm (H_T - H_U) e₀ = lam_max ∧
      (∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ = 1 → quadForm (H_T - H_U) w ≤ lam_max) ∧
      (1 / 4 : ℝ) * lam_max ^ 2 < k_q * k_p ∧
      (p_tilde ≠ 0 ∨ q_tilde ≠ 0) ∧
      0 < ⟪p_tilde, -k_p • p_tilde - Matrix.toEuclideanLin H_U q_tilde⟫ +
        ⟪q_tilde, Matrix.toEuclideanLin H_T p_tilde - k_q • q_tilde⟫ := by
  let H_T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
  let H_U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 4, 11 / 2]
  let e₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let p_tilde : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  let q_tilde : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, -1]
  have hHT_pd : H_T.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hHU_pd : H_U.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg e₀), euclidean_norm_sq_eq_sum_coord, Fin.sum_univ_two]
    simp [e₀]
  have hq_formula : ∀ w : EuclideanSpace ℝ (Fin 2),
      quadForm (H_T - H_U) w = (3 / 4 : ℝ) * (w 0) ^ 2 - (9 / 2 : ℝ) * (w 1) ^ 2 := fun w ↦ by
    rw [quadForm_eq_dotProduct]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, Matrix.sub_apply,
      H_T, H_U, Matrix.diagonal_apply]; norm_num; ring
  have hmax : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ = 1 → quadForm (H_T - H_U) w ≤ 3 / 4 := by
    intro w hw
    have hsum : (w 0) ^ 2 + (w 1) ^ 2 = 1 := by
      have h1 := euclidean_norm_sq_eq_sum_coord w
      rw [hw, one_pow, Fin.sum_univ_two] at h1; linarith
    rw [hq_formula]; nlinarith [sq_nonneg (w 1)]
  have hp_ne : p_tilde ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0; simp [p_tilde] at h1
  have hpos_val :
      ⟪p_tilde, -(1 : ℝ) • p_tilde - Matrix.toEuclideanLin H_U q_tilde⟫ +
        ⟪q_tilde, Matrix.toEuclideanLin H_T p_tilde - (1 : ℝ) • q_tilde⟫ = 5 / 2 := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, one_mul]
    change (-(1 : ℝ) * p_tilde 0 - (H_U *ᵥ q_tilde.ofLp) 0) * p_tilde 0 +
        (-(1 : ℝ) * p_tilde 1 - (H_U *ᵥ q_tilde.ofLp) 1) * p_tilde 1 +
      (((H_T *ᵥ p_tilde.ofLp) 0 - q_tilde 0) * q_tilde 0 +
        ((H_T *ᵥ p_tilde.ofLp) 1 - q_tilde 1) * q_tilde 1) = 5 / 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, H_T, H_U, Matrix.diagonal_apply,
      p_tilde, q_tilde]; norm_num
  refine ⟨H_T, H_U, 1, 1, 3 / 4, e₀, p_tilde, q_tilde, by norm_num, by norm_num, hHT_pd, hHU_pd,
    he₀_norm, by rw [hq_formula]; simp [e₀], hmax, by norm_num, Or.inl hp_ne, by linarith⟩

end HamiltonianContraction

/-! ### 3. Robotic, Coupled, and Separable Hamiltonian Dynamics Predictors -/

section HamiltonianPredictors

variable {n p p_T p_U : ℕ}

/-- **Lyapunov derivative for robotic Hamiltonian dynamics prediction (Appendix G,
label: `app2:ham`)**:
for $\mathcal{H}(p, q) = T(p, q) + U(q) = \langle Y_T(p, q), a_T \rangle +
\langle Y_U(q), a_U \rangle$ with kinetic partial-gradient matrices `Y_Tp, Y_Tq`, potential
gradient matrix `Y_Uq`, decoupled mirror potentials `(ψ_T, ψ_U)`, and adaptation laws
$\frac{d}{dt}\nabla\psi_T(\hat{a}_T) = \gamma_T (Y_{Tq}(\hat{p}, \hat{q})^\top \tilde{p} -
Y_{Tp}(\hat{p}, \hat{q})^\top \tilde{q})$ and
$\frac{d}{dt}\nabla\psi_U(\hat{a}_U) = \gamma_U Y_{Uq}(\hat{q})^\top \tilde{p}$, the Lyapunov
function
$V = \frac{1}{2}\|\tilde{p}\|^2 + \frac{1}{2}\|\tilde{q}\|^2 +
\gamma_T^{-1} D_{\psi_T}(a_T, \hat{a}_T) + \gamma_U^{-1} D_{\psi_U}(a_U, \hat{a}_U)$
cancels both kinetic and potential parameter-error terms identically. -/
theorem robotic_hamiltonian_predictor_lyapunov
    {ψ_T : EuclideanSpace ℝ (Fin p_T) → ℝ}
    {ψ_U : EuclideanSpace ℝ (Fin p_U) → ℝ}
    {Y_Tp Y_Tq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p_T) ℝ}
    {Y_Uq : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p_U) ℝ}
    {p_true q_true p_hat q_hat : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat_T a_hat_T' : ℝ → EuclideanSpace ℝ (Fin p_T)}
    {a_hat_U a_hat_U' : ℝ → EuclideanSpace ℝ (Fin p_U)}
    {a_T : EuclideanSpace ℝ (Fin p_T)} {a_U : EuclideanSpace ℝ (Fin p_U)}
    {k_p k_q γ_T γ_U t : ℝ}
    (hγT : 0 < γ_T) (hγU : 0 < γ_U)
    (hψT_diff : ∀ τ, DifferentiableAt ℝ ψ_T (a_hat_T τ))
    (hψU_diff : ∀ τ, DifferentiableAt ℝ ψ_U (a_hat_U τ))
    (hp_true : HasDerivAt p_true
      (-Matrix.toEuclideanLin (Y_Tq (p_true t) (q_true t)) a_T -
        Matrix.toEuclideanLin (Y_Uq (q_true t)) a_U) t)
    (hq_true : HasDerivAt q_true (Matrix.toEuclideanLin (Y_Tp (p_true t) (q_true t)) a_T) t)
    (hp_hat : HasDerivAt p_hat
      (-Matrix.toEuclideanLin (Y_Tq (p_hat t) (q_hat t)) (a_hat_T t) -
        Matrix.toEuclideanLin (Y_Uq (q_hat t)) (a_hat_U t) + k_p • (p_true t - p_hat t)) t)
    (hq_hat : HasDerivAt q_hat
      (Matrix.toEuclideanLin (Y_Tp (p_hat t) (q_hat t)) (a_hat_T t) +
        k_q • (q_true t - q_hat t)) t)
    (haT_deriv : HasDerivAt a_hat_T (a_hat_T' t) t)
    (haU_deriv : HasDerivAt a_hat_U (a_hat_U' t) t)
    (hlaw_T : HasDerivAt (fun r ↦ gradient ψ_T (a_hat_T r))
      (γ_T • (Matrix.toEuclideanLin (Y_Tq (p_hat t) (q_hat t))ᵀ (p_hat t - p_true t) -
        Matrix.toEuclideanLin (Y_Tp (p_hat t) (q_hat t))ᵀ (q_hat t - q_true t))) t)
    (hlaw_U : HasDerivAt (fun r ↦ gradient ψ_U (a_hat_U r))
      (γ_U • Matrix.toEuclideanLin (Y_Uq (q_hat t))ᵀ (p_hat t - p_true t)) t) :
    HasDerivAt
      (fun τ ↦ (1 / 2 : ℝ) * ‖p_hat τ - p_true τ‖ ^ 2 + (1 / 2 : ℝ) * ‖q_hat τ - q_true τ‖ ^ 2 +
        (1 / γ_T) * bregmanDivergence ψ_T a_T (a_hat_T τ) +
        (1 / γ_U) * bregmanDivergence ψ_U a_U (a_hat_U τ))
      (-k_p * ‖p_hat t - p_true t‖ ^ 2 - k_q * ‖q_hat t - q_true t‖ ^ 2 -
        ⟪p_hat t - p_true t,
          (Matrix.toEuclideanLin (Y_Tq (p_hat t) (q_hat t)) a_T -
            Matrix.toEuclideanLin (Y_Tq (p_true t) (q_true t)) a_T) +
          (Matrix.toEuclideanLin (Y_Uq (q_hat t)) a_U -
            Matrix.toEuclideanLin (Y_Uq (q_true t)) a_U)⟫ +
        ⟪q_hat t - q_true t, Matrix.toEuclideanLin (Y_Tp (p_hat t) (q_hat t)) a_T -
          Matrix.toEuclideanLin (Y_Tp (p_true t) (q_true t)) a_T⟫) t := by
  have hp_sq := hasDerivAt_half_norm_sq (hp_hat.fun_sub hp_true)
  have hq_sq := hasDerivAt_half_norm_sq (hq_hat.fun_sub hq_true)
  have hDT := (hasDerivAt_bregmanDivergence_right (a := a_T) hψT_diff haT_deriv hlaw_T).const_mul
    (1 / γ_T)
  have hDU := (hasDerivAt_bregmanDivergence_right (a := a_U) hψU_diff haU_deriv hlaw_U).const_mul
    (1 / γ_U)
  refine (((hp_sq.fun_add hq_sq).fun_add hDT).fun_add hDU).congr_deriv ?_
  set e_p := p_hat t - p_true t; set e_q := q_hat t - q_true t
  set d_pq := (Matrix.toEuclideanLin (Y_Tq (p_hat t) (q_hat t)) a_T -
      Matrix.toEuclideanLin (Y_Tq (p_true t) (q_true t)) a_T) +
    (Matrix.toEuclideanLin (Y_Uq (q_hat t)) a_U - Matrix.toEuclideanLin (Y_Uq (q_true t)) a_U)
  set d_Tp := Matrix.toEuclideanLin (Y_Tp (p_hat t) (q_hat t)) a_T -
    Matrix.toEuclideanLin (Y_Tp (p_true t) (q_true t)) a_T
  have hp_rhs :
      (-Matrix.toEuclideanLin (Y_Tq (p_hat t) (q_hat t)) (a_hat_T t) -
        Matrix.toEuclideanLin (Y_Uq (q_hat t)) (a_hat_U t) + k_p • (p_true t - p_hat t)) -
      (-Matrix.toEuclideanLin (Y_Tq (p_true t) (q_true t)) a_T -
        Matrix.toEuclideanLin (Y_Uq (q_true t)) a_U) =
      -Matrix.toEuclideanLin (Y_Tq (p_hat t) (q_hat t)) (a_hat_T t - a_T) -
        Matrix.toEuclideanLin (Y_Uq (q_hat t)) (a_hat_U t - a_U) - k_p • e_p - d_pq := by
    dsimp [e_p, d_pq]; rw [map_sub, map_sub, ← neg_sub (p_hat t) (p_true t), smul_neg]; abel
  have hq_rhs :
      (Matrix.toEuclideanLin (Y_Tp (p_hat t) (q_hat t)) (a_hat_T t) + k_q • (q_true t - q_hat t)) -
        Matrix.toEuclideanLin (Y_Tp (p_true t) (q_true t)) a_T =
      Matrix.toEuclideanLin (Y_Tp (p_hat t) (q_hat t)) (a_hat_T t - a_T) - k_q • e_q + d_Tp := by
    dsimp [e_q, d_Tp]; rw [map_sub, ← neg_sub (q_hat t) (q_true t), smul_neg]; abel
  have h1 : ⟪e_p, -Matrix.toEuclideanLin (Y_Tq (p_hat t) (q_hat t)) (a_hat_T t - a_T) -
        Matrix.toEuclideanLin (Y_Uq (q_hat t)) (a_hat_U t - a_U) - k_p • e_p - d_pq⟫ =
      -⟪a_hat_T t - a_T, Matrix.toEuclideanLin (Y_Tq (p_hat t) (q_hat t))ᵀ e_p⟫ -
        ⟪a_hat_U t - a_U, Matrix.toEuclideanLin (Y_Uq (q_hat t))ᵀ e_p⟫ -
        k_p * ‖e_p‖ ^ 2 - ⟪e_p, d_pq⟫ := by
    rw [inner_sub_right, inner_sub_right, inner_sub_right, inner_neg_right, inner_smul_right,
      real_inner_self_eq_norm_sq, inner_toEuclideanLin_eq_transpose (Y_Tq (p_hat t) (q_hat t)),
      inner_toEuclideanLin_eq_transpose (Y_Uq (q_hat t))]
  have h2 : ⟪e_q, Matrix.toEuclideanLin (Y_Tp (p_hat t) (q_hat t)) (a_hat_T t - a_T) -
        k_q • e_q + d_Tp⟫ =
      ⟪a_hat_T t - a_T, Matrix.toEuclideanLin (Y_Tp (p_hat t) (q_hat t))ᵀ e_q⟫ -
        k_q * ‖e_q‖ ^ 2 + ⟪e_q, d_Tp⟫ := by
    rw [inner_add_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      inner_toEuclideanLin_eq_transpose (Y_Tp (p_hat t) (q_hat t))]
  have h3 : (1 / γ_T) * ⟪a_hat_T t - a_T, γ_T •
        (Matrix.toEuclideanLin (Y_Tq (p_hat t) (q_hat t))ᵀ e_p -
          Matrix.toEuclideanLin (Y_Tp (p_hat t) (q_hat t))ᵀ e_q)⟫ =
      ⟪a_hat_T t - a_T, Matrix.toEuclideanLin (Y_Tq (p_hat t) (q_hat t))ᵀ e_p⟫ -
        ⟪a_hat_T t - a_T, Matrix.toEuclideanLin (Y_Tp (p_hat t) (q_hat t))ᵀ e_q⟫ := by
    rw [inner_smul_right, inner_sub_right]; field_simp [hγT.ne']
  have h4 : (1 / γ_U) * ⟪a_hat_U t - a_U, γ_U • Matrix.toEuclideanLin (Y_Uq (q_hat t))ᵀ e_p⟫ =
      ⟪a_hat_U t - a_U, Matrix.toEuclideanLin (Y_Uq (q_hat t))ᵀ e_p⟫ := by
    rw [inner_smul_right]; field_simp [hγU.ne']
  rw [hp_rhs, hq_rhs, h1, h2, h3, h4]; ring

private lemma robotic_hamiltonian_deriv_bounds
    {Y_Tp Y_Tq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p_T) ℝ}
    {Y_Uq : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p_U) ℝ}
    {p_true q_true p_hat q_hat : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat_T : ℝ → EuclideanSpace ℝ (Fin p_T)} {a_hat_U : ℝ → EuclideanSpace ℝ (Fin p_U)}
    {a_T : EuclideanSpace ℝ (Fin p_T)} {a_U : EuclideanSpace ℝ (Fin p_U)}
    {k_p k_q B_e B_pq R_T R_U : ℝ}
    (hBe : 0 ≤ B_e) (hRT : 0 ≤ R_T) (hRU : 0 ≤ R_U)
    (hYTp_cont : Continuous (Function.uncurry Y_Tp))
    (hYTq_cont : Continuous (Function.uncurry Y_Tq))
    (hYUq_cont : Continuous Y_Uq)
    (hp_e : ∀ t ≥ (0 : ℝ), ‖p_hat t - p_true t‖ ≤ B_e)
    (hq_e : ∀ t ≥ (0 : ℝ), ‖q_hat t - q_true t‖ ≤ B_e)
    (hp_t : ∀ t ≥ (0 : ℝ), ‖p_true t‖ ≤ B_pq) (hq_t : ∀ t ≥ (0 : ℝ), ‖q_true t‖ ≤ B_pq)
    (haT : ∀ t ≥ (0 : ℝ), ‖a_hat_T t‖ ≤ R_T) (haU : ∀ t ≥ (0 : ℝ), ‖a_hat_U t‖ ≤ R_U) :
    ∃ M_p ≥ (0 : ℝ), ∃ M_q ≥ (0 : ℝ),
      (∀ t ≥ (0 : ℝ),
        ‖(-Matrix.toEuclideanLin (Y_Tq (p_hat t) (q_hat t)) (a_hat_T t) -
            Matrix.toEuclideanLin (Y_Uq (q_hat t)) (a_hat_U t) + k_p • (p_true t - p_hat t)) -
          (-Matrix.toEuclideanLin (Y_Tq (p_true t) (q_true t)) a_T -
            Matrix.toEuclideanLin (Y_Uq (q_true t)) a_U)‖ ≤ M_p) ∧
      (∀ t ≥ (0 : ℝ),
        ‖(Matrix.toEuclideanLin (Y_Tp (p_hat t) (q_hat t)) (a_hat_T t) +
            k_q • (q_true t - q_hat t)) -
          Matrix.toEuclideanLin (Y_Tp (p_true t) (q_true t)) a_T‖ ≤ M_q) := by
  set R_pq : ℝ := B_e + B_pq
  have hph : ∀ t ≥ (0 : ℝ), ‖(p_hat t, q_hat t)‖ ≤ R_pq := fun t ht ↦ by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨by calc ‖p_hat t‖ = ‖(p_hat t - p_true t) + p_true t‖ := by rw [sub_add_cancel]
        _ ≤ B_e + B_pq := (norm_add_le _ _).trans (add_le_add (hp_e t ht) (hp_t t ht)),
      by calc ‖q_hat t‖ = ‖(q_hat t - q_true t) + q_true t‖ := by rw [sub_add_cancel]
        _ ≤ B_e + B_pq := (norm_add_le _ _).trans (add_le_add (hq_e t ht) (hq_t t ht))⟩
  have hpt : ∀ t ≥ (0 : ℝ), ‖(p_true t, q_true t)‖ ≤ R_pq := fun t ht ↦ by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨(hp_t t ht).trans (by dsimp [R_pq]; linarith),
      (hq_t t ht).trans (by dsimp [R_pq]; linarith)⟩
  obtain ⟨C_Tp, hCTp_nn, hCTp⟩ := exists_toEuclideanLin_norm_le_on_closedBall hYTp_cont R_pq
  obtain ⟨C_Tq, hCTq_nn, hCTq⟩ := exists_toEuclideanLin_norm_le_on_closedBall hYTq_cont R_pq
  obtain ⟨C_Uq, hCUq_nn, hCUq⟩ := exists_toEuclideanLin_norm_le_on_closedBall hYUq_cont R_pq
  set M_p : ℝ := C_Tq * R_T + C_Uq * R_U + |k_p| * B_e + C_Tq * ‖a_T‖ + C_Uq * ‖a_U‖
  set M_q : ℝ := C_Tp * R_T + |k_q| * B_e + C_Tp * ‖a_T‖
  refine ⟨M_p, by dsimp [M_p]; positivity, M_q, by dsimp [M_q]; positivity, fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · have hqh_n : ‖q_hat t‖ ≤ R_pq :=
      (le_max_right _ _).trans (by simpa [Prod.norm_def] using hph t ht)
    have hqt_n : ‖q_true t‖ ≤ R_pq := (hq_t t ht).trans (by dsimp [R_pq]; linarith)
    have h1 := (hCTq (p_hat t, q_hat t) (hph t ht) (a_hat_T t)).trans
      (mul_le_mul_of_nonneg_left (haT t ht) hCTq_nn)
    have h2 := (hCUq (q_hat t) hqh_n (a_hat_U t)).trans
      (mul_le_mul_of_nonneg_left (haU t ht) hCUq_nn)
    have h3 : ‖k_p • (p_true t - p_hat t)‖ ≤ |k_p| * B_e := by
      rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (hp_e t ht) (abs_nonneg _)
    have h4 := hCTq (p_true t, q_true t) (hpt t ht) a_T
    have h5 := hCUq (q_true t) hqt_n a_U
    dsimp only [Function.uncurry] at h1 h4
    have ht1 := norm_sub_le
      (-Matrix.toEuclideanLin (Y_Tq (p_hat t) (q_hat t)) (a_hat_T t) -
        Matrix.toEuclideanLin (Y_Uq (q_hat t)) (a_hat_U t) + k_p • (p_true t - p_hat t))
      (-Matrix.toEuclideanLin (Y_Tq (p_true t) (q_true t)) a_T -
        Matrix.toEuclideanLin (Y_Uq (q_true t)) a_U)
    have ht2 := norm_add_le (-Matrix.toEuclideanLin (Y_Tq (p_hat t) (q_hat t)) (a_hat_T t) -
      Matrix.toEuclideanLin (Y_Uq (q_hat t)) (a_hat_U t)) (k_p • (p_true t - p_hat t))
    have ht3 := norm_sub_le (-Matrix.toEuclideanLin (Y_Tq (p_hat t) (q_hat t)) (a_hat_T t))
      (Matrix.toEuclideanLin (Y_Uq (q_hat t)) (a_hat_U t))
    have ht4 := norm_sub_le (-Matrix.toEuclideanLin (Y_Tq (p_true t) (q_true t)) a_T)
      (Matrix.toEuclideanLin (Y_Uq (q_true t)) a_U)
    rw [norm_neg] at ht3 ht4; dsimp [M_p]; linarith
  · have h1 := (hCTp (p_hat t, q_hat t) (hph t ht) (a_hat_T t)).trans
      (mul_le_mul_of_nonneg_left (haT t ht) hCTp_nn)
    have h2 : ‖k_q • (q_true t - q_hat t)‖ ≤ |k_q| * B_e := by
      rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (hq_e t ht) (abs_nonneg _)
    have h3 := hCTp (p_true t, q_true t) (hpt t ht) a_T
    dsimp only [Function.uncurry] at h1 h3
    have ht1 := norm_sub_le
      (Matrix.toEuclideanLin (Y_Tp (p_hat t) (q_hat t)) (a_hat_T t) + k_q • (q_true t - q_hat t))
      (Matrix.toEuclideanLin (Y_Tp (p_true t) (q_true t)) a_T)
    have ht2 := norm_add_le (Matrix.toEuclideanLin (Y_Tp (p_hat t) (q_hat t)) (a_hat_T t))
      (k_q • (q_true t - q_hat t))
    dsimp [M_q]; linarith

private lemma continuousOn_toEuclideanLin2 {m k : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin k) ℝ}
    {z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → EuclideanSpace ℝ (Fin k)}
    {s : Set ℝ} (hF : Continuous (Function.uncurry F))
    (hz₁ : ContinuousOn z₁ s) (hz₂ : ContinuousOn z₂ s) (hw : ContinuousOn w s) :
    ContinuousOn (fun t ↦ Matrix.toEuclideanLin (F (z₁ t) (z₂ t)) (w t)) s := by
  rw [show (fun t ↦ Matrix.toEuclideanLin (F (z₁ t) (z₂ t)) (w t)) =
      fun t ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm
        (fun i ↦ ∑ j : Fin k, F (z₁ t) (z₂ t) i j * w t j) from by
    ext t i; change (F (z₁ t) (z₂ t) *ᵥ (w t).ofLp) i = _; simp [Matrix.mulVec, dotProduct]]
  refine (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp_continuousOn ?_
  rw [continuousOn_pi]; intro i
  refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
  have hij : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      F q.1 q.2 i j) := (continuous_apply j).comp ((continuous_apply i).comp hF)
  exact (hij.comp_continuousOn (hz₁.prodMk hz₂)).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hw)

private lemma robotic_hamiltonian_lyapunov_cont
    {Y_Tp Y_Tq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p_T) ℝ}
    {Y_Uq : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p_U) ℝ}
    {p_true q_true p_hat q_hat : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_T : EuclideanSpace ℝ (Fin p_T)} {a_U : EuclideanSpace ℝ (Fin p_U)} {k_p k_q : ℝ}
    (hYTp_cont : Continuous (Function.uncurry Y_Tp))
    (hYTq_cont : Continuous (Function.uncurry Y_Tq))
    (hYUq_cont : Continuous Y_Uq)
    (hpt_c : ContinuousOn p_true (Ici 0)) (hqt_c : ContinuousOn q_true (Ici 0))
    (hph_c : ContinuousOn p_hat (Ici 0)) (hqh_c : ContinuousOn q_hat (Ici 0)) :
    ContinuousOn
      (fun t ↦ -k_p * ‖p_hat t - p_true t‖ ^ 2 - k_q * ‖q_hat t - q_true t‖ ^ 2 -
        ⟪p_hat t - p_true t,
          (Matrix.toEuclideanLin (Y_Tq (p_hat t) (q_hat t)) a_T -
            Matrix.toEuclideanLin (Y_Tq (p_true t) (q_true t)) a_T) +
          (Matrix.toEuclideanLin (Y_Uq (q_hat t)) a_U -
            Matrix.toEuclideanLin (Y_Uq (q_true t)) a_U)⟫ +
        ⟪q_hat t - q_true t, Matrix.toEuclideanLin (Y_Tp (p_hat t) (q_hat t)) a_T -
          Matrix.toEuclideanLin (Y_Tp (p_true t) (q_true t)) a_T⟫)
      (Ici (0 : ℝ)) := by
  have hTq_diff_c : ContinuousOn
      (fun t ↦ Matrix.toEuclideanLin (Y_Tq (p_hat t) (q_hat t)) a_T -
        Matrix.toEuclideanLin (Y_Tq (p_true t) (q_true t)) a_T) (Ici (0 : ℝ)) :=
    (continuousOn_toEuclideanLin2 hYTq_cont hph_c hqh_c (continuousOn_const (c := a_T))).sub
      (continuousOn_toEuclideanLin2 hYTq_cont hpt_c hqt_c (continuousOn_const (c := a_T)))
  have hUq_diff_c : ContinuousOn
      (fun t ↦ Matrix.toEuclideanLin (Y_Uq (q_hat t)) a_U -
        Matrix.toEuclideanLin (Y_Uq (q_true t)) a_U) (Ici (0 : ℝ)) :=
    (continuousOn_toEuclideanLin (F := Y_Uq) hYUq_cont hqh_c (continuousOn_const (c := a_U))).sub
      (continuousOn_toEuclideanLin (F := Y_Uq) hYUq_cont hqt_c (continuousOn_const (c := a_U)))
  have hTp_diff_c : ContinuousOn
      (fun t ↦ Matrix.toEuclideanLin (Y_Tp (p_hat t) (q_hat t)) a_T -
        Matrix.toEuclideanLin (Y_Tp (p_true t) (q_true t)) a_T) (Ici (0 : ℝ)) :=
    (continuousOn_toEuclideanLin2 hYTp_cont hph_c hqh_c (continuousOn_const (c := a_T))).sub
      (continuousOn_toEuclideanLin2 hYTp_cont hpt_c hqt_c (continuousOn_const (c := a_T)))
  have hquad_c : ContinuousOn
      (fun t ↦ -k_p * ‖p_hat t - p_true t‖ ^ 2 - k_q * ‖q_hat t - q_true t‖ ^ 2) (Ici (0 : ℝ)) :=
    (continuousOn_const.mul ((hph_c.sub hpt_c).norm.pow 2)).sub
      (continuousOn_const.mul ((hqh_c.sub hqt_c).norm.pow 2))
  exact (hquad_c.sub ((hph_c.sub hpt_c).inner (hTq_diff_c.add hUq_diff_c))).add
    ((hqh_c.sub hqt_c).inner hTp_diff_c)

/-- **Convergence of robotic Hamiltonian dynamics prediction (Appendix G, label: `app2:ham`)**:
for $\mathcal{H}(p, q) = T(p, q) + U(q) = \langle Y_T(p, q), a_T \rangle +
\langle Y_U(q), a_U \rangle$ with continuous partial-gradient matrices `(Y_Tp, Y_Tq, Y_Uq)`,
bounded true trajectory `(p_true, q_true)`, radially coercive convex potentials `(ψ_T, ψ_U)`,
and uniform phase-space contraction rate `c > 0`, the errors `(p_hat - p_true, q_hat - q_true)`
and parameter estimates `(a_hat_T, a_hat_U)` remain uniformly bounded,
`p_hat - p_true, q_hat - q_true ∈ L²([0, ∞))`, and
`p_hat(t) - p_true(t) → 0` and `q_hat(t) - q_true(t) → 0` as `t → ∞`. -/
theorem robotic_hamiltonian_predictor_convergence
    {ψ_T : EuclideanSpace ℝ (Fin p_T) → ℝ}
    {ψ_U : EuclideanSpace ℝ (Fin p_U) → ℝ}
    {Y_Tp Y_Tq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p_T) ℝ}
    {Y_Uq : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p_U) ℝ}
    {p_true q_true p_hat q_hat : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat_T a_hat_T' : ℝ → EuclideanSpace ℝ (Fin p_T)}
    {a_hat_U a_hat_U' : ℝ → EuclideanSpace ℝ (Fin p_U)}
    {a_T : EuclideanSpace ℝ (Fin p_T)} {a_U : EuclideanSpace ℝ (Fin p_U)}
    {k_p k_q γ_T γ_U c B_pq : ℝ}
    (hγT : 0 < γ_T) (hγU : 0 < γ_U) (hc : 0 < c)
    (hψT_conv : ConvexOn ℝ Set.univ ψ_T) (hψU_conv : ConvexOn ℝ Set.univ ψ_U)
    (hψT_diff : ∀ τ, DifferentiableAt ℝ ψ_T (a_hat_T τ))
    (hψU_diff : ∀ τ, DifferentiableAt ℝ ψ_U (a_hat_U τ))
    (hψT_coerc : Tendsto (fun v ↦ bregmanDivergence ψ_T a_T v) (Bornology.cobounded _) atTop)
    (hψU_coerc : Tendsto (fun v ↦ bregmanDivergence ψ_U a_U v) (Bornology.cobounded _) atTop)
    (hYTp_cont : Continuous (Function.uncurry Y_Tp))
    (hYTq_cont : Continuous (Function.uncurry Y_Tq))
    (hYUq_cont : Continuous Y_Uq)
    (hp_bd_true : ∀ t ≥ (0 : ℝ), ‖p_true t‖ ≤ B_pq)
    (hq_bd_true : ∀ t ≥ (0 : ℝ), ‖q_true t‖ ≤ B_pq)
    (hcontr : ∀ p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin n),
      -k_p * ‖p₁ - p₂‖ ^ 2 - k_q * ‖q₁ - q₂‖ ^ 2 -
        ⟪p₁ - p₂,
          (Matrix.toEuclideanLin (Y_Tq p₁ q₁) a_T - Matrix.toEuclideanLin (Y_Tq p₂ q₂) a_T) +
          (Matrix.toEuclideanLin (Y_Uq q₁) a_U - Matrix.toEuclideanLin (Y_Uq q₂) a_U)⟫ +
        ⟪q₁ - q₂, Matrix.toEuclideanLin (Y_Tp p₁ q₁) a_T -
          Matrix.toEuclideanLin (Y_Tp p₂ q₂) a_T⟫ ≤
        -c * (‖p₁ - p₂‖ ^ 2 + ‖q₁ - q₂‖ ^ 2))
    (hp_true : ∀ t ≥ (0 : ℝ), HasDerivAt p_true
      (-Matrix.toEuclideanLin (Y_Tq (p_true t) (q_true t)) a_T -
        Matrix.toEuclideanLin (Y_Uq (q_true t)) a_U) t)
    (hq_true : ∀ t ≥ (0 : ℝ),
      HasDerivAt q_true (Matrix.toEuclideanLin (Y_Tp (p_true t) (q_true t)) a_T) t)
    (hp_hat : ∀ t ≥ (0 : ℝ), HasDerivAt p_hat
      (-Matrix.toEuclideanLin (Y_Tq (p_hat t) (q_hat t)) (a_hat_T t) -
        Matrix.toEuclideanLin (Y_Uq (q_hat t)) (a_hat_U t) + k_p • (p_true t - p_hat t)) t)
    (hq_hat : ∀ t ≥ (0 : ℝ), HasDerivAt q_hat
      (Matrix.toEuclideanLin (Y_Tp (p_hat t) (q_hat t)) (a_hat_T t) +
        k_q • (q_true t - q_hat t)) t)
    (haT_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat_T (a_hat_T' t) t)
    (haU_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat_U (a_hat_U' t) t)
    (hlaw_T : ∀ t ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ_T (a_hat_T r))
      (γ_T • (Matrix.toEuclideanLin (Y_Tq (p_hat t) (q_hat t))ᵀ (p_hat t - p_true t) -
        Matrix.toEuclideanLin (Y_Tp (p_hat t) (q_hat t))ᵀ (q_hat t - q_true t))) t)
    (hlaw_U : ∀ t ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ_U (a_hat_U r))
      (γ_U • Matrix.toEuclideanLin (Y_Uq (q_hat t))ᵀ (p_hat t - p_true t)) t) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      ‖p_hat t - p_true t‖ ≤ B ∧ ‖q_hat t - q_true t‖ ≤ B ∧
      ‖a_hat_T t‖ ≤ B ∧ ‖a_hat_U t‖ ≤ B) ∧
    IntegrableOn (fun t ↦ ‖p_hat t - p_true t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖q_hat t - q_true t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto (fun t ↦ p_hat t - p_true t) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ q_hat t - q_true t) atTop (𝓝 0) := by
  let V : ℝ → ℝ := fun τ ↦
    (1 / 2 : ℝ) * ‖p_hat τ - p_true τ‖ ^ 2 + (1 / 2 : ℝ) * ‖q_hat τ - q_true τ‖ ^ 2 +
      (1 / γ_T) * bregmanDivergence ψ_T a_T (a_hat_T τ) +
      (1 / γ_U) * bregmanDivergence ψ_U a_U (a_hat_U τ)
  let V' : ℝ → ℝ := fun t ↦
    -k_p * ‖p_hat t - p_true t‖ ^ 2 - k_q * ‖q_hat t - q_true t‖ ^ 2 -
      ⟪p_hat t - p_true t,
        (Matrix.toEuclideanLin (Y_Tq (p_hat t) (q_hat t)) a_T -
          Matrix.toEuclideanLin (Y_Tq (p_true t) (q_true t)) a_T) +
        (Matrix.toEuclideanLin (Y_Uq (q_hat t)) a_U -
          Matrix.toEuclideanLin (Y_Uq (q_true t)) a_U)⟫ +
      ⟪q_hat t - q_true t, Matrix.toEuclideanLin (Y_Tp (p_hat t) (q_hat t)) a_T -
        Matrix.toEuclideanLin (Y_Tp (p_true t) (q_true t)) a_T⟫
  have hDT_nn : ∀ τ, 0 ≤ (1 / γ_T) * bregmanDivergence ψ_T a_T (a_hat_T τ) := fun τ ↦
    mul_nonneg (one_div_nonneg.mpr hγT.le)
      (bregmanDivergence_nonneg_of_convexOn hψT_conv (hψT_diff τ) a_T)
  have hDU_nn : ∀ τ, 0 ≤ (1 / γ_U) * bregmanDivergence ψ_U a_U (a_hat_U τ) := fun τ ↦
    mul_nonneg (one_div_nonneg.mpr hγU.le)
      (bregmanDivergence_nonneg_of_convexOn hψU_conv (hψU_diff τ) a_U)
  have hp2_nn : ∀ τ, 0 ≤ (1 / 2 : ℝ) * ‖p_hat τ - p_true τ‖ ^ 2 := fun τ ↦
    mul_nonneg (by norm_num) (sq_nonneg _)
  have hq2_nn : ∀ τ, 0 ≤ (1 / 2 : ℝ) * ‖q_hat τ - q_true τ‖ ^ 2 := fun τ ↦
    mul_nonneg (by norm_num) (sq_nonneg _)
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t _ ↦
    add_nonneg (add_nonneg (add_nonneg (hp2_nn t) (hq2_nn t)) (hDT_nn t)) (hDU_nn t)
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t := fun t ht ↦
    robotic_hamiltonian_predictor_lyapunov hγT hγU hψT_diff hψU_diff (hp_true t ht)
      (hq_true t ht) (hp_hat t ht) (hq_hat t ht) (haT_deriv t ht) (haU_deriv t ht)
      (hlaw_T t ht) (hlaw_U t ht)
  have hpt_c : ContinuousOn p_true (Ici 0) := fun t ht ↦
    (hp_true t ht).continuousAt.continuousWithinAt
  have hqt_c : ContinuousOn q_true (Ici 0) := fun t ht ↦
    (hq_true t ht).continuousAt.continuousWithinAt
  have hph_c : ContinuousOn p_hat (Ici 0) := fun t ht ↦
    (hp_hat t ht).continuousAt.continuousWithinAt
  have hqh_c : ContinuousOn q_hat (Ici 0) := fun t ht ↦
    (hq_hat t ht).continuousAt.continuousWithinAt
  have hV'_cont : ContinuousOn V' (Ici (0 : ℝ)) :=
    robotic_hamiltonian_lyapunov_cont hYTp_cont hYTq_cont hYUq_cont hpt_c hqt_c hph_c hqh_c
  let g : ℝ → ℝ := fun t ↦ c * (‖p_hat t - p_true t‖ ^ 2 + ‖q_hat t - q_true t‖ ^ 2)
  have hg_cont : ContinuousOn g (Ici (0 : ℝ)) :=
    continuousOn_const.mul (((hph_c.sub hpt_c).norm.pow 2).add ((hqh_c.sub hqt_c).norm.pow 2))
  obtain ⟨hV_le, _, _⟩ := lyapunov_nonneg_antitone_and_integrableOn hV_nn hV_deriv hV'_cont hg_cont
    (fun t _ ↦ mul_nonneg hc.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (fun t _ ↦ by
      have hc0 := hcontr (p_hat t) (q_hat t) (p_true t) (q_true t)
      dsimp only [V', g]; linarith)
  have hp_err_bd : ∀ t ≥ (0 : ℝ), ‖p_hat t - p_true t‖ ≤ Real.sqrt (2 * V 0) := fun t ht ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _)]; refine Real.sqrt_le_sqrt ?_
    have hVt := hV_le t ht; have h1 := hq2_nn t; have h2 := hDT_nn t; have h3 := hDU_nn t
    change (1 / 2 : ℝ) * ‖p_hat t - p_true t‖ ^ 2 + (1 / 2 : ℝ) * ‖q_hat t - q_true t‖ ^ 2 +
      (1 / γ_T) * bregmanDivergence ψ_T a_T (a_hat_T t) +
      (1 / γ_U) * bregmanDivergence ψ_U a_U (a_hat_U t) ≤ V 0 at hVt
    linarith
  have hq_err_bd : ∀ t ≥ (0 : ℝ), ‖q_hat t - q_true t‖ ≤ Real.sqrt (2 * V 0) := fun t ht ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _)]; refine Real.sqrt_le_sqrt ?_
    have hVt := hV_le t ht; have h1 := hp2_nn t; have h2 := hDT_nn t; have h3 := hDU_nn t
    change (1 / 2 : ℝ) * ‖p_hat t - p_true t‖ ^ 2 + (1 / 2 : ℝ) * ‖q_hat t - q_true t‖ ^ 2 +
      (1 / γ_T) * bregmanDivergence ψ_T a_T (a_hat_T t) +
      (1 / γ_U) * bregmanDivergence ψ_U a_U (a_hat_U t) ≤ V 0 at hVt
    linarith
  obtain ⟨R_T, hRT_nn, hRT⟩ :=
    exists_norm_le_of_tendsto_bregmanDivergence_cobounded hψT_coerc (γ_T * V 0)
  obtain ⟨R_U, hRU_nn, hRU⟩ :=
    exists_norm_le_of_tendsto_bregmanDivergence_cobounded hψU_coerc (γ_U * V 0)
  have haT_bd : ∀ t ≥ (0 : ℝ), ‖a_hat_T t‖ ≤ R_T := fun t ht ↦ (hRT (a_hat_T t) <|
    bregmanDivergence_le_mul_of_inv_mul_le hγT <| by
      have hVt := hV_le t ht; have h1 := hp2_nn t; have h2 := hq2_nn t; have h3 := hDU_nn t
      change (1 / 2 : ℝ) * ‖p_hat t - p_true t‖ ^ 2 + (1 / 2 : ℝ) * ‖q_hat t - q_true t‖ ^ 2 +
        (1 / γ_T) * bregmanDivergence ψ_T a_T (a_hat_T t) +
        (1 / γ_U) * bregmanDivergence ψ_U a_U (a_hat_U t) ≤ V 0 at hVt
      linarith).1
  have haU_bd : ∀ t ≥ (0 : ℝ), ‖a_hat_U t‖ ≤ R_U := fun t ht ↦ (hRU (a_hat_U t) <|
    bregmanDivergence_le_mul_of_inv_mul_le hγU <| by
      have hVt := hV_le t ht; have h1 := hp2_nn t; have h2 := hq2_nn t; have h3 := hDT_nn t
      change (1 / 2 : ℝ) * ‖p_hat t - p_true t‖ ^ 2 + (1 / 2 : ℝ) * ‖q_hat t - q_true t‖ ^ 2 +
        (1 / γ_T) * bregmanDivergence ψ_T a_T (a_hat_T t) +
        (1 / γ_U) * bregmanDivergence ψ_U a_U (a_hat_U t) ≤ V 0 at hVt
      linarith).1
  obtain ⟨M_p, hMp_nn, M_q, hMq_nn, hp'_bd, hq'_bd⟩ := robotic_hamiltonian_deriv_bounds
    (Real.sqrt_nonneg _) hRT_nn hRU_nn hYTp_cont hYTq_cont hYUq_cont
    hp_err_bd hq_err_bd hp_bd_true hq_bd_true haT_bd haU_bd
  obtain ⟨hp_int, hq_int, hp_lim, hq_lim⟩ := hamiltonian_phase_barbalat hc hMp_nn hMq_nn
    hV_nn hV_deriv hV'_cont (fun t _ ↦ hcontr (p_hat t) (q_hat t) (p_true t) (q_true t))
    (fun t ht ↦ (hp_hat t ht).fun_sub (hp_true t ht))
    (fun t ht ↦ (hq_hat t ht).fun_sub (hq_true t ht)) hp_err_bd hq_err_bd hp'_bd hq'_bd
  refine ⟨⟨max (Real.sqrt (2 * V 0)) (max R_T R_U), le_max_of_le_left (Real.sqrt_nonneg _),
    fun t ht ↦ ⟨(hp_err_bd t ht).trans (le_max_left _ _), (hq_err_bd t ht).trans (le_max_left _ _),
      (haT_bd t ht).trans ((le_max_left R_T R_U).trans (le_max_right _ _)),
      (haU_bd t ht).trans ((le_max_right R_T R_U).trans (le_max_right _ _))⟩⟩,
    hp_int, hq_int, hp_lim, hq_lim⟩

/-- **Lyapunov derivative for coupled Hamiltonian dynamics prediction (Proposition 4.2,
label: `prop:ham_estimate`)**:
for $\mathcal{H}(p, q) = \langle Y(p, q), a \rangle$ with partial-gradient matrices
`Y_p, Y_q` and mirror adaptation law
$\frac{d}{dt}\nabla\psi(\hat{a}) = \gamma (Y_q(\hat{p}, \hat{q})^\top \tilde{p} -
Y_p(\hat{p}, \hat{q})^\top \tilde{q})$, the Lyapunov function
$V = \frac{1}{2}\|\tilde{p}\|^2 + \frac{1}{2}\|\tilde{q}\|^2 + \gamma^{-1} D_\psi(a, \hat{a})$
cancels all parameter-error terms identically. -/
theorem hamiltonian_predictor_lyapunov
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {Y_p Y_q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ}
    {p_true q_true p_hat q_hat : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat a_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {k_p k_q γ t : ℝ}
    (hγ : 0 < γ)
    (hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (a_hat τ))
    (hp_true : HasDerivAt p_true (-Matrix.toEuclideanLin (Y_q (p_true t) (q_true t)) a) t)
    (hq_true : HasDerivAt q_true (Matrix.toEuclideanLin (Y_p (p_true t) (q_true t)) a) t)
    (hp_hat : HasDerivAt p_hat
      (-Matrix.toEuclideanLin (Y_q (p_hat t) (q_hat t)) (a_hat t) + k_p • (p_true t - p_hat t)) t)
    (hq_hat : HasDerivAt q_hat
      (Matrix.toEuclideanLin (Y_p (p_hat t) (q_hat t)) (a_hat t) + k_q • (q_true t - q_hat t)) t)
    (ha_deriv : HasDerivAt a_hat (a_hat' t) t)
    (hlaw : HasDerivAt (fun r ↦ gradient ψ (a_hat r))
      (γ • (Matrix.toEuclideanLin (Y_q (p_hat t) (q_hat t))ᵀ (p_hat t - p_true t) -
        Matrix.toEuclideanLin (Y_p (p_hat t) (q_hat t))ᵀ (q_hat t - q_true t))) t) :
    HasDerivAt
      (fun τ ↦ (1 / 2 : ℝ) * ‖p_hat τ - p_true τ‖ ^ 2 + (1 / 2 : ℝ) * ‖q_hat τ - q_true τ‖ ^ 2 +
        (1 / γ) * bregmanDivergence ψ a (a_hat τ))
      (-k_p * ‖p_hat t - p_true t‖ ^ 2 - k_q * ‖q_hat t - q_true t‖ ^ 2 -
        ⟪p_hat t - p_true t, Matrix.toEuclideanLin (Y_q (p_hat t) (q_hat t)) a -
          Matrix.toEuclideanLin (Y_q (p_true t) (q_true t)) a⟫ +
        ⟪q_hat t - q_true t, Matrix.toEuclideanLin (Y_p (p_hat t) (q_hat t)) a -
          Matrix.toEuclideanLin (Y_p (p_true t) (q_true t)) a⟫) t := by
  have hmain := robotic_hamiltonian_predictor_lyapunov
    (p_U := 0) (ψ_T := ψ) (ψ_U := fun _ ↦ 0) (Y_Tp := Y_p) (Y_Tq := Y_q) (Y_Uq := fun _ ↦ 0)
    (a_hat_T := a_hat) (a_hat_T' := a_hat') (a_hat_U := fun _ ↦ 0) (a_hat_U' := fun _ ↦ 0)
    (a_T := a) (a_U := 0) (γ_U := 1) hγ zero_lt_one hψ_diff (fun _ ↦ differentiableAt_const _)
    (by simpa using hp_true) hq_true (by simpa using hp_hat) hq_hat ha_deriv (hasDerivAt_const t 0)
    hlaw (by simpa [gradient_const] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 0)))
  have hD0 : ∀ _τ : ℝ, bregmanDivergence (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (0 : ℝ)) 0 0 = 0 :=
    fun _ ↦ by simp
  simpa [hD0] using hmain

/-- **Convergence of coupled Hamiltonian dynamics prediction (Proposition 4.2,
label: `prop:ham_estimate`)**:
for $\mathcal{H}(p, q) = \langle Y(p, q), a \rangle$ with continuous partial-gradient matrices
`Y_p, Y_q`, bounded true trajectory `(p_true, q_true)`, radially coercive convex potential `ψ`,
and uniform phase-space contraction rate `c > 0`, the errors `(p_hat - p_true, q_hat - q_true)`
and `a_hat` remain uniformly bounded, `p_hat - p_true, q_hat - q_true ∈ L²([0, ∞))`, and
`p_hat(t) - p_true(t) → 0` and `q_hat(t) - q_true(t) → 0` as `t → ∞`. -/
theorem hamiltonian_predictor_convergence
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {Y_p Y_q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ}
    {p_true q_true p_hat q_hat : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat a_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {k_p k_q γ c B_pq : ℝ}
    (hγ : 0 < γ) (hc : 0 < c)
    (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (a_hat τ))
    (hψ_coerc : Tendsto (fun v ↦ bregmanDivergence ψ a v) (Bornology.cobounded _) atTop)
    (hYp_cont : Continuous (Function.uncurry Y_p))
    (hYq_cont : Continuous (Function.uncurry Y_q))
    (hp_bd_true : ∀ t ≥ (0 : ℝ), ‖p_true t‖ ≤ B_pq)
    (hq_bd_true : ∀ t ≥ (0 : ℝ), ‖q_true t‖ ≤ B_pq)
    (hcontr : ∀ p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin n),
      -k_p * ‖p₁ - p₂‖ ^ 2 - k_q * ‖q₁ - q₂‖ ^ 2 -
        ⟪p₁ - p₂, Matrix.toEuclideanLin (Y_q p₁ q₁) a - Matrix.toEuclideanLin (Y_q p₂ q₂) a⟫ +
        ⟪q₁ - q₂, Matrix.toEuclideanLin (Y_p p₁ q₁) a - Matrix.toEuclideanLin (Y_p p₂ q₂) a⟫ ≤
        -c * (‖p₁ - p₂‖ ^ 2 + ‖q₁ - q₂‖ ^ 2))
    (hp_true : ∀ t ≥ (0 : ℝ),
      HasDerivAt p_true (-Matrix.toEuclideanLin (Y_q (p_true t) (q_true t)) a) t)
    (hq_true : ∀ t ≥ (0 : ℝ),
      HasDerivAt q_true (Matrix.toEuclideanLin (Y_p (p_true t) (q_true t)) a) t)
    (hp_hat : ∀ t ≥ (0 : ℝ), HasDerivAt p_hat
      (-Matrix.toEuclideanLin (Y_q (p_hat t) (q_hat t)) (a_hat t) + k_p • (p_true t - p_hat t)) t)
    (hq_hat : ∀ t ≥ (0 : ℝ), HasDerivAt q_hat
      (Matrix.toEuclideanLin (Y_p (p_hat t) (q_hat t)) (a_hat t) + k_q • (q_true t - q_hat t)) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' t) t)
    (hlaw : ∀ t ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ (a_hat r))
      (γ • (Matrix.toEuclideanLin (Y_q (p_hat t) (q_hat t))ᵀ (p_hat t - p_true t) -
        Matrix.toEuclideanLin (Y_p (p_hat t) (q_hat t))ᵀ (q_hat t - q_true t))) t) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      ‖p_hat t - p_true t‖ ≤ B ∧ ‖q_hat t - q_true t‖ ≤ B ∧ ‖a_hat t‖ ≤ B) ∧
    IntegrableOn (fun t ↦ ‖p_hat t - p_true t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖q_hat t - q_true t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto (fun t ↦ p_hat t - p_true t) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ q_hat t - q_true t) atTop (𝓝 0) := by
  have hψ0_sc : StrongConvexOn Set.univ (1 : ℝ)
      (fun θ : EuclideanSpace ℝ (Fin 0) ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2) := by
    refine ⟨convex_univ, fun u _ v _ α β _ _ _ ↦ ?_⟩
    simp [Subsingleton.elim u 0, Subsingleton.elim v 0]
  have hψ0_diff : ∀ v : EuclideanSpace ℝ (Fin 0),
      DifferentiableAt ℝ (fun θ : EuclideanSpace ℝ (Fin 0) ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2) v := fun v ↦ by
    have heq : (fun θ : EuclideanSpace ℝ (Fin 0) ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2) = fun _ ↦ 0 := by
      ext θ; simp [Subsingleton.elim θ 0]
    rw [heq]; exact differentiableAt_const 0
  have hcoerc0 : Tendsto
      (fun v : EuclideanSpace ℝ (Fin 0) ↦
        bregmanDivergence (fun θ : EuclideanSpace ℝ (Fin 0) ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2) 0 v)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin 0))) atTop :=
    tendsto_bregmanDivergence_cobounded_of_strongConvexOn zero_lt_one hψ0_sc hψ0_diff 0
  have hψ0_eq : (fun θ : EuclideanSpace ℝ (Fin 0) ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2) = fun _ ↦ 0 := by
    ext θ; simp [Subsingleton.elim θ 0]
  rw [hψ0_eq] at hcoerc0
  have hlaw0 : ∀ t ≥ (0 : ℝ), HasDerivAt
      (fun r ↦ gradient (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (0 : ℝ))
        ((fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 0))) r))
      ((1 : ℝ) • Matrix.toEuclideanLin (0 : Matrix (Fin n) (Fin 0) ℝ)ᵀ
        (p_hat t - p_true t)) t := fun t _ ↦ by
    simpa [gradient_const] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 0))
  obtain ⟨⟨B, hB_nn, hB_bd⟩, hp_int, hq_int, hp_lim, hq_lim⟩ :=
    robotic_hamiltonian_predictor_convergence (p_U := 0) (ψ_T := ψ) (ψ_U := fun _ ↦ 0)
      (Y_Tp := Y_p) (Y_Tq := Y_q) (Y_Uq := fun _ ↦ 0)
      (a_hat_T := a_hat) (a_hat_T' := a_hat') (a_hat_U := fun _ ↦ 0) (a_hat_U' := fun _ ↦ 0)
      (a_T := a) (a_U := 0) (γ_U := 1) hγ zero_lt_one hc hψ_conv (convexOn_const 0 convex_univ)
      hψ_diff (fun _ ↦ differentiableAt_const _) hψ_coerc hcoerc0 hYp_cont hYq_cont continuous_const
      hp_bd_true hq_bd_true (fun p₁ q₁ p₂ q₂ ↦ by simpa using hcontr p₁ q₁ p₂ q₂)
      (fun t ht ↦ by simpa using hp_true t ht) hq_true
      (fun t ht ↦ by simpa using hp_hat t ht) hq_hat ha_deriv (fun t _ ↦ hasDerivAt_const t 0)
      hlaw hlaw0
  exact ⟨⟨B, hB_nn, fun t ht ↦ ⟨(hB_bd t ht).1, (hB_bd t ht).2.1, (hB_bd t ht).2.2.1⟩⟩,
    hp_int, hq_int, hp_lim, hq_lim⟩

/-- **Lyapunov derivative for separable Hamiltonian dynamics prediction (Equation (30),
label: `eqn:contr_sep`; Appendix G, label: `app2:ham`)**:
for $\mathcal{H}(p, q) = T(p) + U(q) = \langle Y_T(p), a_T \rangle + \langle Y_U(q), a_U \rangle$
with decoupled adaptation laws
$\frac{d}{dt}\nabla\psi_T(\hat{a}_T) = -\gamma_T Y_{Tp}(\hat{p})^\top \tilde{q}$ and
$\frac{d}{dt}\nabla\psi_U(\hat{a}_U) = \gamma_U Y_{Uq}(\hat{q})^\top \tilde{p}$, the Lyapunov
function cancels both parameter-error terms identically. -/
theorem separable_hamiltonian_predictor_lyapunov
    {ψ_T : EuclideanSpace ℝ (Fin p_T) → ℝ}
    {ψ_U : EuclideanSpace ℝ (Fin p_U) → ℝ}
    {Y_Tp : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p_T) ℝ}
    {Y_Uq : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p_U) ℝ}
    {p_true q_true p_hat q_hat : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat_T a_hat_T' : ℝ → EuclideanSpace ℝ (Fin p_T)}
    {a_hat_U a_hat_U' : ℝ → EuclideanSpace ℝ (Fin p_U)}
    {a_T : EuclideanSpace ℝ (Fin p_T)} {a_U : EuclideanSpace ℝ (Fin p_U)}
    {k_p k_q γ_T γ_U t : ℝ}
    (hγT : 0 < γ_T) (hγU : 0 < γ_U)
    (hψT_diff : ∀ τ, DifferentiableAt ℝ ψ_T (a_hat_T τ))
    (hψU_diff : ∀ τ, DifferentiableAt ℝ ψ_U (a_hat_U τ))
    (hp_true : HasDerivAt p_true (-Matrix.toEuclideanLin (Y_Uq (q_true t)) a_U) t)
    (hq_true : HasDerivAt q_true (Matrix.toEuclideanLin (Y_Tp (p_true t)) a_T) t)
    (hp_hat : HasDerivAt p_hat
      (-Matrix.toEuclideanLin (Y_Uq (q_hat t)) (a_hat_U t) + k_p • (p_true t - p_hat t)) t)
    (hq_hat : HasDerivAt q_hat
      (Matrix.toEuclideanLin (Y_Tp (p_hat t)) (a_hat_T t) + k_q • (q_true t - q_hat t)) t)
    (haT_deriv : HasDerivAt a_hat_T (a_hat_T' t) t)
    (haU_deriv : HasDerivAt a_hat_U (a_hat_U' t) t)
    (hlaw_T : HasDerivAt (fun r ↦ gradient ψ_T (a_hat_T r))
      ((-γ_T) • Matrix.toEuclideanLin (Y_Tp (p_hat t))ᵀ (q_hat t - q_true t)) t)
    (hlaw_U : HasDerivAt (fun r ↦ gradient ψ_U (a_hat_U r))
      (γ_U • Matrix.toEuclideanLin (Y_Uq (q_hat t))ᵀ (p_hat t - p_true t)) t) :
    HasDerivAt
      (fun τ ↦ (1 / 2 : ℝ) * ‖p_hat τ - p_true τ‖ ^ 2 + (1 / 2 : ℝ) * ‖q_hat τ - q_true τ‖ ^ 2 +
        (1 / γ_T) * bregmanDivergence ψ_T a_T (a_hat_T τ) +
        (1 / γ_U) * bregmanDivergence ψ_U a_U (a_hat_U τ))
      (-k_p * ‖p_hat t - p_true t‖ ^ 2 - k_q * ‖q_hat t - q_true t‖ ^ 2 -
        ⟪p_hat t - p_true t, Matrix.toEuclideanLin (Y_Uq (q_hat t)) a_U -
          Matrix.toEuclideanLin (Y_Uq (q_true t)) a_U⟫ +
        ⟪q_hat t - q_true t, Matrix.toEuclideanLin (Y_Tp (p_hat t)) a_T -
          Matrix.toEuclideanLin (Y_Tp (p_true t)) a_T⟫) t := by
  have hlaw_T' : HasDerivAt (fun r ↦ gradient ψ_T (a_hat_T r))
      (γ_T • (Matrix.toEuclideanLin (0 : Matrix (Fin n) (Fin p_T) ℝ)ᵀ (p_hat t - p_true t) -
        Matrix.toEuclideanLin (Y_Tp (p_hat t))ᵀ (q_hat t - q_true t))) t :=
    hlaw_T.congr_deriv (by simp only [Matrix.transpose_zero, map_zero, LinearMap.zero_apply,
      zero_sub, smul_neg, neg_smul])
  have hmain := robotic_hamiltonian_predictor_lyapunov
    (Y_Tp := fun p _ ↦ Y_Tp p) (Y_Tq := fun _ _ ↦ 0) (Y_Uq := Y_Uq)
    hγT hγU hψT_diff hψU_diff (by simpa using hp_true) hq_true (by simpa using hp_hat) hq_hat
    haT_deriv haU_deriv hlaw_T' hlaw_U
  simpa using hmain

/-- **Convergence of separable Hamiltonian dynamics prediction (repaired operator-norm bound;
Equation (30), label: `eqn:contr_sep`; Appendix G, label: `app2:ham`)**:
for $\mathcal{H}(p, q) = T(p) + U(q) = \langle Y_T(p), a_T \rangle + \langle Y_U(q), a_U \rangle$
with positive gains `k_p, k_q > 0`, mean-value representations
`Y_Tp(p₁) a_T - Y_Tp(p₂) a_T = M_T(p₁, p₂) (p₁ - p₂)` and
`Y_Uq(q₁) a_U - Y_Uq(q₂) a_U = M_U(q₁, q₂) (q₁ - q₂)` with symmetric `M_T`, uniform operator-norm
bound `‖M_T(p₁, p₂) - M_U(q₁, q₂)‖ ≤ M` satisfying `M^2 < 4 * k_p * k_q`, continuous
`(Y_Tp, Y_Uq)`, bounded true trajectory `(p_true, q_true)`, and radially coercive convex
potentials `(ψ_T, ψ_U)`, the prediction errors and parameter estimates are uniformly bounded,
`p_hat - p_true, q_hat - q_true ∈ L²([0, ∞))`, and
`p_hat(t) - p_true(t) → 0` and `q_hat(t) - q_true(t) → 0` as `t → ∞`. -/
theorem separable_hamiltonian_predictor_convergence
    {ψ_T : EuclideanSpace ℝ (Fin p_T) → ℝ}
    {ψ_U : EuclideanSpace ℝ (Fin p_U) → ℝ}
    {Y_Tp : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p_T) ℝ}
    {Y_Uq : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p_U) ℝ}
    {M_T M_U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {p_true q_true p_hat q_hat : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat_T a_hat_T' : ℝ → EuclideanSpace ℝ (Fin p_T)}
    {a_hat_U a_hat_U' : ℝ → EuclideanSpace ℝ (Fin p_U)}
    {a_T : EuclideanSpace ℝ (Fin p_T)} {a_U : EuclideanSpace ℝ (Fin p_U)}
    {k_p k_q γ_T γ_U M B_pq : ℝ}
    (hkp : 0 < k_p) (hkq : 0 < k_q) (hγT : 0 < γ_T) (hγU : 0 < γ_U)
    (hschur : M ^ 2 < 4 * k_p * k_q)
    (hψT_conv : ConvexOn ℝ Set.univ ψ_T) (hψU_conv : ConvexOn ℝ Set.univ ψ_U)
    (hψT_diff : ∀ τ, DifferentiableAt ℝ ψ_T (a_hat_T τ))
    (hψU_diff : ∀ τ, DifferentiableAt ℝ ψ_U (a_hat_U τ))
    (hψT_coerc : Tendsto (fun v ↦ bregmanDivergence ψ_T a_T v) (Bornology.cobounded _) atTop)
    (hψU_coerc : Tendsto (fun v ↦ bregmanDivergence ψ_U a_U v) (Bornology.cobounded _) atTop)
    (hYTp_cont : Continuous Y_Tp) (hYUq_cont : Continuous Y_Uq)
    (hp_bd_true : ∀ t ≥ (0 : ℝ), ‖p_true t‖ ≤ B_pq)
    (hq_bd_true : ∀ t ≥ (0 : ℝ), ‖q_true t‖ ≤ B_pq)
    (hMT_sym : ∀ p₁ p₂, (M_T p₁ p₂)ᵀ = M_T p₁ p₂)
    (hMT_mv : ∀ p₁ p₂, Matrix.toEuclideanLin (Y_Tp p₁) a_T - Matrix.toEuclideanLin (Y_Tp p₂) a_T =
      Matrix.toEuclideanLin (M_T p₁ p₂) (p₁ - p₂))
    (hMU_mv : ∀ q₁ q₂, Matrix.toEuclideanLin (Y_Uq q₁) a_U - Matrix.toEuclideanLin (Y_Uq q₂) a_U =
      Matrix.toEuclideanLin (M_U q₁ q₂) (q₁ - q₂))
    (hdiff_op : ∀ p₁ p₂ q₁ q₂ v,
      ‖Matrix.toEuclideanLin (M_T p₁ p₂ - M_U q₁ q₂) v‖ ≤ M * ‖v‖)
    (hp_true : ∀ t ≥ (0 : ℝ), HasDerivAt p_true (-Matrix.toEuclideanLin (Y_Uq (q_true t)) a_U) t)
    (hq_true : ∀ t ≥ (0 : ℝ), HasDerivAt q_true (Matrix.toEuclideanLin (Y_Tp (p_true t)) a_T) t)
    (hp_hat : ∀ t ≥ (0 : ℝ), HasDerivAt p_hat
      (-Matrix.toEuclideanLin (Y_Uq (q_hat t)) (a_hat_U t) + k_p • (p_true t - p_hat t)) t)
    (hq_hat : ∀ t ≥ (0 : ℝ), HasDerivAt q_hat
      (Matrix.toEuclideanLin (Y_Tp (p_hat t)) (a_hat_T t) + k_q • (q_true t - q_hat t)) t)
    (haT_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat_T (a_hat_T' t) t)
    (haU_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat_U (a_hat_U' t) t)
    (hlaw_T : ∀ t ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ_T (a_hat_T r))
      ((-γ_T) • Matrix.toEuclideanLin (Y_Tp (p_hat t))ᵀ (q_hat t - q_true t)) t)
    (hlaw_U : ∀ t ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ_U (a_hat_U r))
      (γ_U • Matrix.toEuclideanLin (Y_Uq (q_hat t))ᵀ (p_hat t - p_true t)) t) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      ‖p_hat t - p_true t‖ ≤ B ∧ ‖q_hat t - q_true t‖ ≤ B ∧
      ‖a_hat_T t‖ ≤ B ∧ ‖a_hat_U t‖ ≤ B) ∧
    IntegrableOn (fun t ↦ ‖p_hat t - p_true t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖q_hat t - q_true t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto (fun t ↦ p_hat t - p_true t) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ q_hat t - q_true t) atTop (𝓝 0) := by
  obtain ⟨c, hc_pos, hc_spec⟩ := separable_hamiltonian_contraction_ineq (n := n) hkp hkq hschur
  have hcontr : ∀ p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin n),
      -k_p * ‖p₁ - p₂‖ ^ 2 - k_q * ‖q₁ - q₂‖ ^ 2 -
        ⟪p₁ - p₂,
          (Matrix.toEuclideanLin (0 : Matrix (Fin n) (Fin p_T) ℝ) a_T -
            Matrix.toEuclideanLin (0 : Matrix (Fin n) (Fin p_T) ℝ) a_T) +
          (Matrix.toEuclideanLin (Y_Uq q₁) a_U - Matrix.toEuclideanLin (Y_Uq q₂) a_U)⟫ +
        ⟪q₁ - q₂, Matrix.toEuclideanLin (Y_Tp p₁) a_T - Matrix.toEuclideanLin (Y_Tp p₂) a_T⟫ ≤
        -c * (‖p₁ - p₂‖ ^ 2 + ‖q₁ - q₂‖ ^ 2) := fun p₁ q₁ p₂ q₂ ↦ by
    have h1 := hc_spec (p₁ - p₂) (q₁ - q₂) (M_T p₁ p₂) (M_U q₁ q₂) (hMT_sym p₁ p₂)
      (hdiff_op p₁ p₂ q₁ q₂)
    rw [hMT_mv p₁ p₂, hMU_mv q₁ q₂]
    simp only [map_zero, LinearMap.zero_apply, sub_self, zero_add]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1
    linarith
  exact robotic_hamiltonian_predictor_convergence
    (Y_Tp := fun p _ ↦ Y_Tp p) (Y_Tq := fun _ _ ↦ 0) (Y_Uq := Y_Uq)
    hγT hγU hc_pos hψT_conv hψU_conv hψT_diff hψU_diff hψT_coerc hψU_coerc
    (hYTp_cont.comp continuous_fst) continuous_const hYUq_cont
    hp_bd_true hq_bd_true hcontr (fun t ht ↦ by simpa using hp_true t ht) hq_true
    (fun t ht ↦ by simpa using hp_hat t ht) hq_hat haT_deriv haU_deriv
    (fun t ht ↦ (hlaw_T t ht).congr_deriv (by simp only [Matrix.transpose_zero, map_zero,
      LinearMap.zero_apply, zero_sub, smul_neg, neg_smul])) hlaw_U

end HamiltonianPredictors

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section Witness

private lemma half_norm_sq_strongConvexOn_hp {p : ℕ} :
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

private lemma half_norm_sq_hasGradientAt_hp {p : ℕ} (θ : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin p) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) θ θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_half_norm_sq θ).congr_fderiv ?_
  ext w; rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

private lemma hasDerivAt_euclidean2_hp {g₀ g₁ : ℝ → ℝ} {d₀ d₁ t : ℝ}
    (h₀ : HasDerivAt g₀ d₀ t) (h₁ : HasDerivAt g₁ d₁ t) :
    HasDerivAt (fun τ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![g₀ τ, g₁ τ])
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![d₀, d₁]) t := by
  have hpi : HasDerivAt (fun τ ↦ (![g₀ τ, g₁ τ] : Fin 2 → ℝ)) ![d₀, d₁] t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa using h₀
    · simpa using h₁
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t hpi

/-- **Intended-domain witness for separable Hamiltonian prediction (`n = 2`, `p_T = p_U = 1`)**:
instantiates `separable_hamiltonian_predictor_convergence` on a 2-DOF isotropic harmonic
oscillator $T(p) = \frac{1}{2}\|p\|^2$, $U(q) = \frac{1}{2}\|q\|^2$ ($H_T = H_U = I_2$,
$M = 0 < 2\sqrt{k_p k_q}$ for $k_p = k_q = 1$), with nonzero parameter errors
`a_hat_T = a_hat_U = 1/2 ≠ 1 = a_T = a_U` and nonzero rotating decaying prediction trajectory
`p_hat(t) = e^{-t}(cos(t/2), -sin(t/2))`, `q_hat(t) = e^{-t}(sin(t/2), cos(t/2))` confirming
joint satisfiability of the closed-loop ODEs and convergence to zero. -/
theorem separable_hamiltonian_predictor_witness :
    ∃ (ψ_T ψ_U : EuclideanSpace ℝ (Fin 1) → ℝ)
      (Y_Tp Y_Uq : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ)
      (p_true q_true p_hat q_hat : ℝ → EuclideanSpace ℝ (Fin 2))
      (a_hat_T a_hat_U : ℝ → EuclideanSpace ℝ (Fin 1))
      (a_T a_U : EuclideanSpace ℝ (Fin 1)),
      a_hat_T 0 ≠ a_T ∧ a_hat_U 0 ≠ a_U ∧ p_hat 0 ≠ p_true 0 ∧
      (∀ t ≥ (0 : ℝ),
        HasDerivAt p_true (-Matrix.toEuclideanLin (Y_Uq (q_true t)) a_U) t ∧
        HasDerivAt q_true (Matrix.toEuclideanLin (Y_Tp (p_true t)) a_T) t ∧
        HasDerivAt p_hat
          (-Matrix.toEuclideanLin (Y_Uq (q_hat t)) (a_hat_U t) +
            (1 : ℝ) • (p_true t - p_hat t)) t ∧
        HasDerivAt q_hat
          (Matrix.toEuclideanLin (Y_Tp (p_hat t)) (a_hat_T t) +
            (1 : ℝ) • (q_true t - q_hat t)) t ∧
        HasDerivAt (fun r ↦ gradient ψ_T (a_hat_T r))
          ((-1 : ℝ) • Matrix.toEuclideanLin (Y_Tp (p_hat t))ᵀ (q_hat t - q_true t)) t ∧
        HasDerivAt (fun r ↦ gradient ψ_U (a_hat_U r))
          ((1 : ℝ) • Matrix.toEuclideanLin (Y_Uq (q_hat t))ᵀ (p_hat t - p_true t)) t) ∧
      Tendsto (fun t ↦ p_hat t - p_true t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ q_hat t - q_true t) atTop (𝓝 0) := by
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2
  let Y : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ := fun v ↦ Matrix.of fun i _ ↦ v i
  let a : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm ![1]
  let a_hat : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm ![1 / 2]
  let p_true : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let q_true : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let f_c : ℝ → ℝ := fun t ↦ Real.exp (-t) * Real.cos ((1 / 2 : ℝ) * t)
  let f_s : ℝ → ℝ := fun t ↦ Real.exp (-t) * Real.sin ((1 / 2 : ℝ) * t)
  let p_hat : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![f_c t, -f_s t]
  let q_hat : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![f_s t, f_c t]
  have hψ_grad : gradient ψ = id := funext fun θ ↦ (half_norm_sq_hasGradientAt_hp θ).gradient
  have hψ_sc : StrongConvexOn Set.univ (1 : ℝ) ψ := half_norm_sq_strongConvexOn_hp
  have hψ_diff : ∀ θ, DifferentiableAt ℝ ψ θ := fun θ ↦
    (half_norm_sq_hasGradientAt_hp θ).differentiableAt
  have hψ_conv : ConvexOn ℝ Set.univ ψ := strongConvexOn_zero.mp (hψ_sc.mono zero_le_one)
  have hψ_coerc : Tendsto (fun v ↦ bregmanDivergence ψ a v) (Bornology.cobounded _) atTop :=
    tendsto_bregmanDivergence_cobounded_of_strongConvexOn zero_lt_one hψ_sc hψ_diff a
  have hY_cont : Continuous Y :=
    continuous_matrix fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hYa : ∀ v : EuclideanSpace ℝ (Fin 2), Matrix.toEuclideanLin (Y v) a = v := fun v ↦ by
    ext i; change (Y v *ᵥ a.ofLp) i = v i; simp [Matrix.mulVec, dotProduct, Y, a]
  have hYahat : ∀ v : EuclideanSpace ℝ (Fin 2),
      Matrix.toEuclideanLin (Y v) a_hat = (1 / 2 : ℝ) • v := fun v ↦ by
    ext i; change (Y v *ᵥ a_hat.ofLp) i = (1 / 2 : ℝ) * v i
    simp [Matrix.mulVec, dotProduct, Y, a_hat]; ring
  have hfc_d : ∀ t : ℝ, HasDerivAt f_c (-f_c t - (1 / 2 : ℝ) * f_s t) t := fun t ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * τ) (1 / 2 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (1 / 2 : ℝ)
    exact (((hasDerivAt_id t).neg.exp).mul
      ((Real.hasDerivAt_cos ((1 / 2 : ℝ) * t)).comp t hlin)).congr_deriv
      (by dsimp [f_c, f_s]; ring)
  have hfs_d : ∀ t : ℝ, HasDerivAt f_s (-f_s t + (1 / 2 : ℝ) * f_c t) t := fun t ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * τ) (1 / 2 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (1 / 2 : ℝ)
    exact (((hasDerivAt_id t).neg.exp).mul
      ((Real.hasDerivAt_sin ((1 / 2 : ℝ) * t)).comp t hlin)).congr_deriv
      (by dsimp [f_c, f_s]; ring)
  have hp_true_d : ∀ t ≥ (0 : ℝ), HasDerivAt p_true
      (-Matrix.toEuclideanLin (Y (q_true t)) a) t := fun t _ ↦ by
    rw [hYa]; simpa [p_true, q_true] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))
  have hq_true_d : ∀ t ≥ (0 : ℝ), HasDerivAt q_true
      (Matrix.toEuclideanLin (Y (p_true t)) a) t := fun t _ ↦ by
    rw [hYa]; simpa [p_true, q_true] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))
  have hp_hat_d : ∀ t ≥ (0 : ℝ), HasDerivAt p_hat
      (-Matrix.toEuclideanLin (Y (q_hat t)) a_hat + (1 : ℝ) • (p_true t - p_hat t)) t :=
    fun t _ ↦ by
      refine (hasDerivAt_euclidean2_hp (hfc_d t) (hfs_d t).neg).congr_deriv ?_
      rw [hYahat]; ext i; fin_cases i
      · simp [p_hat, q_hat, p_true, f_c, f_s]; ring
      · simp [p_hat, q_hat, p_true, f_c, f_s]
  have hq_hat_d : ∀ t ≥ (0 : ℝ), HasDerivAt q_hat
      (Matrix.toEuclideanLin (Y (p_hat t)) a_hat + (1 : ℝ) • (q_true t - q_hat t)) t :=
    fun t _ ↦ by
      refine (hasDerivAt_euclidean2_hp (hfs_d t) (hfc_d t)).congr_deriv ?_
      rw [hYahat]; ext i; fin_cases i
      · simp [p_hat, q_hat, q_true, f_c, f_s]; ring
      · simp [p_hat, q_hat, q_true, f_c, f_s]; ring
  have hlaw_T : ∀ t ≥ (0 : ℝ), HasDerivAt (fun _ ↦ gradient ψ a_hat)
      ((-1 : ℝ) • Matrix.toEuclideanLin (Y (p_hat t))ᵀ (q_hat t - q_true t)) t := fun t _ ↦ by
    have h0 : Matrix.toEuclideanLin (Y (p_hat t))ᵀ (q_hat t - q_true t) = 0 := by
      ext i; fin_cases i; change ((Y (p_hat t))ᵀ *ᵥ (q_hat t - q_true t).ofLp) 0 = 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Y, p_hat, q_hat, q_true]; ring
    rw [hψ_grad, h0, smul_zero]; exact hasDerivAt_const t a_hat
  have hlaw_U : ∀ t ≥ (0 : ℝ), HasDerivAt (fun _ ↦ gradient ψ a_hat)
      ((1 : ℝ) • Matrix.toEuclideanLin (Y (q_hat t))ᵀ (p_hat t - p_true t)) t := fun t _ ↦ by
    have h0 : Matrix.toEuclideanLin (Y (q_hat t))ᵀ (p_hat t - p_true t) = 0 := by
      ext i; fin_cases i; change ((Y (q_hat t))ᵀ *ᵥ (p_hat t - p_true t).ofLp) 0 = 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Y, p_hat, q_hat, p_true]; ring
    rw [hψ_grad, h0, smul_zero]; exact hasDerivAt_const t a_hat
  have hconv := separable_hamiltonian_predictor_convergence
    (ψ_T := ψ) (ψ_U := ψ) (Y_Tp := Y) (Y_Uq := Y)
    (M_T := fun _ _ ↦ 1) (M_U := fun _ _ ↦ 1)
    (p_true := p_true) (q_true := q_true) (p_hat := p_hat) (q_hat := q_hat)
    (a_hat_T := fun _ ↦ a_hat) (a_hat_T' := fun _ ↦ 0)
    (a_hat_U := fun _ ↦ a_hat) (a_hat_U' := fun _ ↦ 0)
    (a_T := a) (a_U := a) (k_p := 1) (k_q := 1) (γ_T := 1) (γ_U := 1) (M := 0) (B_pq := 0)
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one (by norm_num)
    hψ_conv hψ_conv (fun _ ↦ hψ_diff a_hat) (fun _ ↦ hψ_diff a_hat) hψ_coerc hψ_coerc
    hY_cont hY_cont (fun _ _ ↦ by simp [p_true]) (fun _ _ ↦ by simp [q_true])
    (fun _ _ ↦ Matrix.transpose_one)
    (fun p₁ p₂ ↦ by rw [hYa, hYa, Matrix.toLpLin_one]; rfl)
    (fun q₁ q₂ ↦ by rw [hYa, hYa, Matrix.toLpLin_one]; rfl)
    (fun _ _ _ _ _ ↦ by simp)
    hp_true_d hq_true_d hp_hat_d hq_hat_d
    (fun t _ ↦ hasDerivAt_const t a_hat) (fun t _ ↦ hasDerivAt_const t a_hat)
    hlaw_T hlaw_U
  have ha_ne : a_hat ≠ a := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp [a_hat, a] at h1
  have hp0_ne : p_hat 0 ≠ p_true 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [p_hat, p_true, f_c] at h1
  exact ⟨ψ, ψ, Y, Y, p_true, q_true, p_hat, q_hat, fun _ ↦ a_hat, fun _ ↦ a_hat, a, a,
    ha_ne, ha_ne, hp0_ne,
    fun t ht ↦ ⟨hp_true_d t ht, hq_true_d t ht, hp_hat_d t ht, hq_hat_d t ht,
      hlaw_T t ht, hlaw_U t ht⟩,
    hconv.2.2.2.1, hconv.2.2.2.2⟩

end Witness

end Papers.arxiv_1912_13154
