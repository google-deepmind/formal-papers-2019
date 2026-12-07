module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Cunhua Pan, Kezhi Wang,
   Mohammad Shikh-Bahaei, "Energy Efficient Resource Allocation in UAV-Enabled Mobile Edge
   Computing Networks", arXiv:1902.03158 (v2), https://arxiv.org/abs/1902.03158. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_03158.UserAssociation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Optimal User Association: Dual Decomposition, MM Convergence, and Boundary Counterexamples

This module formalizes the partial Lagrangian dual decomposition of the relaxed convex user
association and auxiliary capacity optimization subproblem (Problem (29)), its closed-form binary
user association and clamped auxiliary UAV capacity optimizers (Theorem 1, Eqs. (30)–(32)),
primal-dual saddle optimality under complementary slackness, the projected dual subgradient update
rules (Eqs. (34)–(37)), monotone convergence of the outer compressive sensing
majorization-minimization (MM) iteration (Algorithm 1), and genuine-carrier counterexamples
documenting boundary conditions in the closed-form dual solution from Zhaohui Yang, Cunhua Pan,
Kezhi Wang, and Mohammad Shikh-Bahaei, *"Energy Efficient Resource Allocation in UAV-Enabled Mobile
Edge Computing Networks"* (`arXiv:1902.03158v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1902_03158.DualMultipliers`, `MECNetwork.assocCostUav`,
  `MECNetwork.assocCostLocal`, `MECNetwork.assocCostExt`, `MECNetwork.lagrangian27`,
  `MECNetwork.lagrangianAssocObj`, `MECNetwork.lagrangianCapObj`,
  `MECNetwork.lagrangian27_eq_add`, and `MECNetwork.lagrangianAssocObj_eq_linear`: Partial
  Lagrangian for Problem (29) (legacy suffix `27`) and its exact additive decomposition into linear
  per-UE association and separable per-UAV auxiliary capacity subproblems.
- `Papers.arxiv_1902_03158.optimalUserAssoc`, `theorem1_optimal_user_association_subproblem`,
  and `exists_optimalUserAssoc_selector`: Closed-form binary user association optimizer $a_{ij}^*$
  (Eq. (30)) and global optimality over all relaxed associations supported on the candidate set.
- `Papers.arxiv_1902_03158.optimalAuxCapacity`, `auxCapDualObj`,
  `hasDerivAt_auxCapDualObj_stationary`, `auxCapDualObj_optimalAuxCapacity_le`, and
  `theorem1_optimal_aux_capacity_subproblem`: Closed-form clamped auxiliary UAV computing capacity
  optimizer $f_j^*$ (Eq. (31)), unconstrained stationarity, and global optimality on
  $[0, \bar{f}_{j,\max}^{\mathrm{uav}}]$.
- `Papers.arxiv_1902_03158.theorem1_joint_lagrangian_min`, `problem27_weak_duality`,
  `MECNetwork.IsComplementarySlack`, `lagrangian27_eq_problem27Obj_of_complementary_slackness`,
  `theorem1_problem27_global_optimal_of_complementary_slackness`, and `dualSubgradientUpdate`:
  Joint Lagrangian minimization, weak duality, zero-duality-gap primal-dual optimality under
  primal feasibility and complementary slackness, and dual feasibility preservation of the
  subgradient updates (Eqs. (34)–(37)).
- `Papers.arxiv_1902_03158.MECNetwork.mmLogSurrogateObj`,
  `mmSurrogate_le_of_problem27Obj_le`, and `MECNetwork.alg1_mm_converges`: Smoothed logarithmic
  $\ell_0$-surrogate objective, per-step MM descent, and monotone convergence of Algorithm 1.
- `Papers.arxiv_1902_03158.theorem1_eq29_neg_mu_counterexample`,
  `theorem1_eq29_neg_mu_optimal_dual_counterexample`, and
  `theorem1_tie_breaking_infeasible_counterexample`: Genuine-carrier counterexamples for the
  $\mu_j \le 0$ guard in Eq. (31) (legacy identifier `eq29`, including at a zero-duality-gap
  optimal dual multiplier) and primal feasibility under arbitrary tie-breaking in Theorem 1.

## Source correspondence

- Section III-A, Theorem 1 (Eqs. (30)–(32)) and Appendix A (Eqs. (A.1)–(A.3), (A.5)):
  `DualMultipliers`, `MECNetwork.assocCostUav`, `MECNetwork.assocCostLocal`,
  `MECNetwork.assocCostExt`, `MECNetwork.lagrangian27`, `MECNetwork.lagrangian27_eq_add`,
  `MECNetwork.lagrangianAssocObj_eq_linear`, `optimalUserAssoc`,
  `theorem1_optimal_user_association_subproblem`, `exists_optimalUserAssoc_selector`,
  `optimalAuxCapacity`, `auxCapDualObj`, `hasDerivAt_auxCapDualObj_stationary`,
  `auxCapDualObj_optimalAuxCapacity_le`, `theorem1_optimal_aux_capacity_subproblem`,
  `theorem1_joint_lagrangian_min`, `problem27_weak_duality`, `MECNetwork.IsComplementarySlack`,
  `lagrangian27_eq_problem27Obj_of_complementary_slackness`,
  `theorem1_problem27_global_optimal_of_complementary_slackness`.
- Section III-A, Eqs. (34)–(37) and Algorithm 1 (lines 528–632):
  `dualSubgradientUpdate`, `dualSubgradientUpdate_isDualFeasible`,
  `MECNetwork.mmLogSurrogateObj`, `MECNetwork.mmLogSurrogateObj_nonneg`,
  `mmSurrogate_le_of_problem27Obj_le`, `MECNetwork.alg1_mm_converges`.

## Formalization notes

- Theorem 1, Eq. (31) (lines 493–495) and Appendix A, Eqs. (A.3)–(A.5) (lines 1224–1276 of
  `arXiv:1902.03158v2`): The Lagrange multiplier $\mu_j \in \mathbb{R}$ associated with the
  equality constraint (29g), $f_j = \sum_{i=1}^N a_{ij} f_{ij}$, is unconstrained in sign. When
  $\mu_j \le 0$, the convex objective $W_2 s_j f_j^{w_j} - \mu_j f_j$ is strictly increasing on
  $[0, \infty)$ ($w_j > 1, W_2 > 0, s_j > 0$), so its unique minimizer on
  $[0, \bar{f}_{j,\max}^{\mathrm{uav}}]$ is $f_j^* = 0$. However, when $(w_j - 1)^{-1}$ is an even
  integer (e.g., $w_j = 3/2$ so $(w_j - 1)^{-1} = 2$) and $\mu_j < 0$, the unclamped-sign power
  formula $\left.\left(\frac{\mu_j}{W_2 w_j s_j}\right)^{1/(w_j - 1)}
  \right|_0^{\bar{f}_{j,\max}^{\mathrm{uav}}}$ evaluates to a strictly positive real value in
  $(0, \bar{f}_{j,\max}^{\mathrm{uav}}]$ that fails to minimize Problem (A.3)
  (`theorem1_eq29_neg_mu_counterexample`, and at a zero-duality-gap optimal dual multiplier in
  `theorem1_eq29_neg_mu_optimal_dual_counterexample`). Guarding $\mu_j \le 0 \mapsto 0$ in
  `optimalAuxCapacity` restores global optimality for all $\mu_j \in \mathbb{R}$
  (`theorem1_optimal_aux_capacity_subproblem`).
- Theorem 1, Eq. (30) and line 516 of `arXiv:1902.03158v2`: Line 516 states that if
  $\arg\min_{j \in \mathcal{M}_i} h_{ij}$ contains multiple minimal points, one may "choose any one
  of them", and lines 544–545 assert that Problem (29) is solved with zero duality gap via these
  closed-form primal updates. While every mode selector
  $j^*(i) \in \arg\min_{j \in \mathcal{M}_i} h_{ij}$ minimizes the dual subproblem Eq. (A.2)
  (`theorem1_optimal_user_association_subproblem`), independent arbitrary tie-breaking across UEs
  at optimal dual multipliers can violate the primal UAV user quota constraint (29f),
  $\sum_{i=1}^N a_{ij} \le U_j$, and equality constraint (29g), $f_j = \sum_{i=1}^N a_{ij} f_{ij}$
  (`theorem1_tie_breaking_infeasible_counterexample`), whereas primal-feasible complementary-slack
  tie-breaking achieves global primal optimality
  (`theorem1_problem27_global_optimal_of_complementary_slackness`).
-/

public section

open scoped BigOperators
open Filter

namespace Papers.arxiv_1902_03158

variable {N M : ℕ}

/-! ### Partial Lagrangian and Additive Subproblem Decomposition -/

/-- Lagrange multiplier bundle $(\pmb\beta, \pmb\gamma, \pmb\lambda, \pmb\mu)$ for the latency,
UE power, UAV user quota, and auxiliary computing capacity coupling constraints. -/
@[ext]
structure DualMultipliers (N M : ℕ) where
  /-- Latency constraint multipliers $\{\beta_i\}_{i \in \mathcal{N}}$. -/
  β : Fin N → ℝ
  /-- UE power budget constraint multipliers $\{\gamma_i\}_{i \in \mathcal{N}}$. -/
  γ : Fin N → ℝ
  /-- UAV user quota constraint multipliers $\{\lambda_j\}_{j \in \mathcal{M}}$. -/
  lam : Fin M → ℝ
  /-- Auxiliary UAV capacity equality constraint multipliers $\{\mu_j\}_{j \in \mathcal{M}}$. -/
  μ : Fin M → ℝ

/-- Dual feasibility predicate requiring non-negativity of the inequality constraint multipliers
$\beta_i \ge 0$, $\gamma_i \ge 0$, and $\lambda_j \ge 0$. -/
def DualMultipliers.IsDualFeasible (mult : DualMultipliers N M) : Prop :=
  (∀ i, 0 ≤ mult.β i) ∧ (∀ i, 0 ≤ mult.γ i) ∧ (∀ j, 0 ≤ mult.lam j)
theorem DualMultipliers.isDualFeasible_def (mult : DualMultipliers N M) :
    mult.IsDualFeasible = ((∀ i, 0 ≤ mult.β i) ∧ (∀ i, 0 ≤ mult.γ i) ∧ (∀ j, 0 ≤ mult.lam j)) := by
  rfl
@[simp] theorem DualMultipliers.isDualFeasible_iff (mult : DualMultipliers N M) :
    mult.IsDualFeasible ↔ (∀ i, 0 ≤ mult.β i) ∧ (∀ i, 0 ≤ mult.γ i) ∧ (∀ j, 0 ≤ mult.lam j) := by
  rfl

/-- Effective association cost coefficient
$h_{ij} = W_1 p_{ij} + W_2 Q_j \delta_j^{(n)} + \beta_i C_{ij} + \gamma_i p_{ij} + \lambda_j +
\mu_j f_{ij}$ for UE $i$ offloading to UAV $j \in \mathcal{M}_i \setminus \{0\}$. -/
noncomputable def MECNetwork.assocCostUav (net : MECNetwork N M) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) (Z : UAVPlacement M) (δ : Fin M → ℝ) (mult : DualMultipliers N M)
    (i : Fin N) (j : Fin M) : ℝ :=
  net.W1 * P i j + net.W2 * net.Q j * δ j + mult.β i * net.uavTaskLatency F P Z i j +
    mult.γ i * P i j + mult.lam j + mult.μ j * F.f i j
theorem MECNetwork.assocCostUav_def (net : MECNetwork N M) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) (Z : UAVPlacement M) (δ : Fin M → ℝ) (mult : DualMultipliers N M)
    (i : Fin N) (j : Fin M) : net.assocCostUav F P Z δ mult i j =
      net.W1 * P i j + net.W2 * net.Q j * δ j + mult.β i * net.uavTaskLatency F P Z i j +
        mult.γ i * P i j + mult.lam j + mult.μ j * F.f i j := by rfl

/-- Effective local execution cost coefficient
$h_{i0} = W_1 \kappa_i f_{i0}^{\nu_i} + \beta_i E_i + \gamma_i \kappa_i f_{i0}^{\nu_i}$ for UE $i$
executing locally ($j = 0$). -/
noncomputable def MECNetwork.assocCostLocal (net : MECNetwork N M) (F : ComputingAllocation N M)
    (mult : DualMultipliers N M) (i : Fin N) : ℝ :=
  net.W1 * net.localExecPower i (F.f0 i) + mult.β i * net.localTaskLatency F i +
    mult.γ i * net.localExecPower i (F.f0 i)
theorem MECNetwork.assocCostLocal_def (net : MECNetwork N M) (F : ComputingAllocation N M)
    (mult : DualMultipliers N M) (i : Fin N) : net.assocCostLocal F mult i =
      net.W1 * net.localExecPower i (F.f0 i) + mult.β i * net.localTaskLatency F i +
        mult.γ i * net.localExecPower i (F.f0 i) := by rfl

/-- Extended association cost coefficient $h_{ij}$ on $\mathcal{M}' = \{0\} \cup \mathcal{M}$,
mapping `none` to local execution cost $h_{i0}$ and `some j` to UAV offloading cost $h_{ij}$. -/
noncomputable def MECNetwork.assocCostExt (net : MECNetwork N M) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) (Z : UAVPlacement M) (δ : Fin M → ℝ) (mult : DualMultipliers N M)
    (i : Fin N) : Option (Fin M) → ℝ
  | none => net.assocCostLocal F mult i
  | some j => net.assocCostUav F P Z δ mult i j
@[simp] theorem MECNetwork.assocCostExt_none (net : MECNetwork N M) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) (Z : UAVPlacement M) (δ : Fin M → ℝ) (mult : DualMultipliers N M)
    (i : Fin N) : net.assocCostExt F P Z δ mult i none = net.assocCostLocal F mult i := by rfl
@[simp] theorem MECNetwork.assocCostExt_some (net : MECNetwork N M) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) (Z : UAVPlacement M) (δ : Fin M → ℝ) (mult : DualMultipliers N M)
    (i : Fin N) (j : Fin M) :
    net.assocCostExt F P Z δ mult i (some j) = net.assocCostUav F P Z δ mult i j := by rfl

/-- Partial Lagrangian of the relaxed convex user association problem obtained by dualizing the
latency, UE power, UAV user quota, and auxiliary computing capacity coupling constraints. -/
noncomputable def MECNetwork.lagrangian27 (net : MECNetwork N M) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) (Z : UAVPlacement M) (δ ρ : Fin M → ℝ) (mult : DualMultipliers N M)
    (A : UserAssociation N M) (fAux : Fin M → ℝ) : ℝ :=
  net.problem27Obj F P δ ρ A fAux +
    (∑ i : Fin N, mult.β i * (net.combinedLatency A F P Z i - net.T)) +
    (∑ i : Fin N, mult.γ i * (net.uePower A F P i - net.pUeMax i)) +
    (∑ j : Fin M, mult.lam j * ((∑ i : Fin N, A.a i j) - net.U j)) +
    (∑ j : Fin M, mult.μ j * (uavTotalCapacity A F j - fAux j))
theorem MECNetwork.lagrangian27_def (net : MECNetwork N M) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) (Z : UAVPlacement M) (δ ρ : Fin M → ℝ) (mult : DualMultipliers N M)
    (A : UserAssociation N M) (fAux : Fin M → ℝ) : net.lagrangian27 F P Z δ ρ mult A fAux =
      net.problem27Obj F P δ ρ A fAux +
        (∑ i : Fin N, mult.β i * (net.combinedLatency A F P Z i - net.T)) +
        (∑ i : Fin N, mult.γ i * (net.uePower A F P i - net.pUeMax i)) +
        (∑ j : Fin M, mult.lam j * ((∑ i : Fin N, A.a i j) - net.U j)) +
        (∑ j : Fin M, mult.μ j * (uavTotalCapacity A F j - fAux j)) := by rfl

/-- Objective function of the user association dual subproblem in $\pmb A$. -/
noncomputable def MECNetwork.lagrangianAssocObj (net : MECNetwork N M)
    (F : ComputingAllocation N M) (P : PowerAllocation N M) (Z : UAVPlacement M) (δ ρ : Fin M → ℝ)
    (mult : DualMultipliers N M) (A : UserAssociation N M) : ℝ :=
  net.W1 * (∑ i : Fin N, ∑ j : Fin M, A.a i j * P i j) +
    net.W1 * (∑ i : Fin N, A.a0 i * net.localExecPower i (F.f0 i)) +
    net.W2 * (∑ j : Fin M, net.Q j * (δ j * (∑ i : Fin N, A.a i j) + ρ j)) +
    (∑ i : Fin N, mult.β i * (net.combinedLatency A F P Z i - net.T)) +
    (∑ i : Fin N, mult.γ i * (net.uePower A F P i - net.pUeMax i)) +
    (∑ j : Fin M, mult.lam j * ((∑ i : Fin N, A.a i j) - net.U j)) +
    (∑ j : Fin M, mult.μ j * uavTotalCapacity A F j)
theorem MECNetwork.lagrangianAssocObj_def (net : MECNetwork N M) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) (Z : UAVPlacement M) (δ ρ : Fin M → ℝ) (mult : DualMultipliers N M)
    (A : UserAssociation N M) : net.lagrangianAssocObj F P Z δ ρ mult A =
      net.W1 * (∑ i : Fin N, ∑ j : Fin M, A.a i j * P i j) +
        net.W1 * (∑ i : Fin N, A.a0 i * net.localExecPower i (F.f0 i)) +
        net.W2 * (∑ j : Fin M, net.Q j * (δ j * (∑ i : Fin N, A.a i j) + ρ j)) +
        (∑ i : Fin N, mult.β i * (net.combinedLatency A F P Z i - net.T)) +
        (∑ i : Fin N, mult.γ i * (net.uePower A F P i - net.pUeMax i)) +
        (∑ j : Fin M, mult.lam j * ((∑ i : Fin N, A.a i j) - net.U j)) +
        (∑ j : Fin M, mult.μ j * uavTotalCapacity A F j) := by rfl

/-- Objective function of the auxiliary UAV computing capacity dual subproblem in $\pmb f$. -/
noncomputable def MECNetwork.lagrangianCapObj (net : MECNetwork N M)
    (mult : DualMultipliers N M) (fAux : Fin M → ℝ) : ℝ :=
  net.W2 * (∑ j : Fin M, net.uavCompPower j (fAux j)) - (∑ j : Fin M, mult.μ j * fAux j)
theorem MECNetwork.lagrangianCapObj_def (net : MECNetwork N M)
    (mult : DualMultipliers N M) (fAux : Fin M → ℝ) : net.lagrangianCapObj mult fAux =
      net.W2 * (∑ j : Fin M, net.uavCompPower j (fAux j)) - (∑ j : Fin M, mult.μ j * fAux j) := by
  rfl

/-- Exact additive decomposition of the partial Lagrangian into the user association subproblem
objective `lagrangianAssocObj` and the auxiliary capacity subproblem objective
`lagrangianCapObj`. -/
theorem MECNetwork.lagrangian27_eq_add (net : MECNetwork N M) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) (Z : UAVPlacement M) (δ ρ : Fin M → ℝ) (mult : DualMultipliers N M)
    (A : UserAssociation N M) (fAux : Fin M → ℝ) :
    net.lagrangian27 F P Z δ ρ mult A fAux =
      net.lagrangianAssocObj F P Z δ ρ mult A + net.lagrangianCapObj mult fAux := by
  simp only [MECNetwork.lagrangian27_def, MECNetwork.problem27Obj_def,
    MECNetwork.lagrangianAssocObj_def, MECNetwork.lagrangianCapObj_def,
    mul_sub, Finset.sum_sub_distrib]; ring

/-- Linear factorization of `lagrangianAssocObj` in terms of the per-mode association cost
coefficients `assocCostLocal` ($h_{i0}$) and `assocCostUav` ($h_{ij}$). -/
theorem MECNetwork.lagrangianAssocObj_eq_linear (net : MECNetwork N M)
    (F : ComputingAllocation N M) (P : PowerAllocation N M) (Z : UAVPlacement M) (δ ρ : Fin M → ℝ)
    (mult : DualMultipliers N M) (A : UserAssociation N M) :
    net.lagrangianAssocObj F P Z δ ρ mult A =
      (∑ i : Fin N, (A.a0 i * net.assocCostLocal F mult i +
        ∑ j : Fin M, A.a i j * net.assocCostUav F P Z δ mult i j)) +
      (net.W2 * (∑ j : Fin M, net.Q j * ρ j) - (∑ i : Fin N, mult.β i * net.T) -
        (∑ i : Fin N, mult.γ i * net.pUeMax i) - (∑ j : Fin M, mult.lam j * net.U j)) := by
  rw [MECNetwork.lagrangianAssocObj_def]
  have hQ : net.W2 * (∑ j : Fin M, net.Q j * (δ j * (∑ i : Fin N, A.a i j) + ρ j)) =
      (∑ i : Fin N, ∑ j : Fin M, A.a i j * (net.W2 * net.Q j * δ j)) +
        net.W2 * (∑ j : Fin M, net.Q j * ρ j) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]; congr 1
    exact Finset.sum_congr rfl (fun j _ ↦ Finset.sum_congr rfl (fun i _ ↦ by ring))
  have hlam : (∑ j : Fin M, mult.lam j * ((∑ i : Fin N, A.a i j) - net.U j)) =
      (∑ i : Fin N, ∑ j : Fin M, A.a i j * mult.lam j) - (∑ j : Fin M, mult.lam j * net.U j) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl (fun j _ ↦ Finset.sum_congr rfl (fun i _ ↦ by ring))
  have hμ : (∑ j : Fin M, mult.μ j * uavTotalCapacity A F j) =
      ∑ i : Fin N, ∑ j : Fin M, A.a i j * (mult.μ j * F.f i j) := by
    simp only [uavTotalCapacity_def]; rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ ↦ Finset.sum_congr rfl (fun i _ ↦ by ring))
  have hβ : (∑ i : Fin N, mult.β i * (net.combinedLatency A F P Z i - net.T)) =
      (∑ i : Fin N, mult.β i * net.combinedLatency A F P Z i) - (∑ i : Fin N, mult.β i * net.T) :=
    by simp only [mul_sub, Finset.sum_sub_distrib]
  have hγ : (∑ i : Fin N, mult.γ i * (net.uePower A F P i - net.pUeMax i)) =
      (∑ i : Fin N, mult.γ i * net.uePower A F P i) - (∑ i : Fin N, mult.γ i * net.pUeMax i) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hlin : (∑ i : Fin N, (A.a0 i * net.assocCostLocal F mult i +
        ∑ j : Fin M, A.a i j * net.assocCostUav F P Z δ mult i j)) =
      net.W1 * (∑ i : Fin N, ∑ j : Fin M, A.a i j * P i j) +
        net.W1 * (∑ i : Fin N, A.a0 i * net.localExecPower i (F.f0 i)) +
        (∑ i : Fin N, ∑ j : Fin M, A.a i j * (net.W2 * net.Q j * δ j)) +
        (∑ i : Fin N, mult.β i * net.combinedLatency A F P Z i) +
        (∑ i : Fin N, mult.γ i * net.uePower A F P i) +
        (∑ i : Fin N, ∑ j : Fin M, A.a i j * mult.lam j) +
        (∑ i : Fin N, ∑ j : Fin M, A.a i j * (mult.μ j * F.f i j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    simp only [MECNetwork.assocCostLocal_def, MECNetwork.assocCostUav_def,
      MECNetwork.combinedLatency_def, MECNetwork.uePower_def, mul_add, Finset.mul_sum,
      Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun j _ ↦ mul_left_comm (A.a i j) net.W1 (P i j)),
      Finset.sum_congr rfl (fun j _ ↦ mul_left_comm (A.a i j) (mult.β i) _),
      Finset.sum_congr rfl (fun j _ ↦ mul_left_comm (A.a i j) (mult.γ i) (P i j))]; ring
  rw [hQ, hlam, hμ, hβ, hγ, hlin]; ring

export MECNetwork
  (assocCostUav assocCostUav_def assocCostLocal assocCostLocal_def assocCostExt
   assocCostExt_none assocCostExt_some lagrangian27 lagrangian27_def
   lagrangianAssocObj lagrangianAssocObj_def lagrangianCapObj lagrangianCapObj_def
   lagrangian27_eq_add lagrangianAssocObj_eq_linear)

/-! ### Closed-Form Optimal User Association Subproblem Solution -/

/-- Candidate execution modes $\mathcal{M}_i = \{0\} \cup \mathrm{cand}(i)$ for UE $i$, where
`none` represents local execution ($j = 0$) and `some j` represents offloading to UAV
$j \in \mathrm{cand}(i)$. -/
def candidateModes (cand : Fin N → Finset (Fin M)) (i : Fin N) : Finset (Option (Fin M)) :=
  insert none ((cand i).map ⟨Option.some, Option.some_injective _⟩)
theorem candidateModes_def (cand : Fin N → Finset (Fin M)) (i : Fin N) :
    candidateModes cand i = insert none ((cand i).map ⟨Option.some, Option.some_injective _⟩) := by
  rfl
@[simp] theorem none_mem_candidateModes (cand : Fin N → Finset (Fin M)) (i : Fin N) :
    none ∈ candidateModes cand i := Finset.mem_insert_self _ _
@[simp] theorem some_mem_candidateModes (cand : Fin N → Finset (Fin M)) (i : Fin N) (j : Fin M) :
    some j ∈ candidateModes cand i ↔ j ∈ cand i := by simp [candidateModes_def]

/-- Closed-form optimal user association $a_{ij}^*$ setting $a_{i0}^* = 1$ when $j^*(i) =
\mathrm{none}$ (local execution) and $a_{ij}^* = 1$ when $j^*(i) = \mathrm{some}\ j$ (offloading
to UAV $j$). -/
noncomputable def optimalUserAssoc (jStar : Fin N → Option (Fin M)) : UserAssociation N M where
  a0 := fun i ↦ if jStar i = none then 1 else 0
  a := fun i j ↦ if jStar i = some j then 1 else 0
@[simp] theorem optimalUserAssoc_a0 (jStar : Fin N → Option (Fin M)) (i : Fin N) :
    (optimalUserAssoc jStar).a0 i = if jStar i = none then 1 else 0 := by rfl
@[simp] theorem optimalUserAssoc_a (jStar : Fin N → Option (Fin M)) (i : Fin N) (j : Fin M) :
    (optimalUserAssoc jStar).a i j = if jStar i = some j then 1 else 0 := by rfl

/-- The closed-form optimal user association `optimalUserAssoc` is binary
($a_{ij}^* \in \{0, 1\}$). -/
theorem optimalUserAssoc_isBinary (jStar : Fin N → Option (Fin M)) :
    (optimalUserAssoc jStar).IsBinary := by
  rw [UserAssociation.isBinary_iff]
  exact ⟨fun i ↦ by dsimp [optimalUserAssoc]; split_ifs <;> simp,
    fun i j ↦ by dsimp [optimalUserAssoc]; split_ifs <;> simp⟩

/-- The closed-form optimal user association `optimalUserAssoc` satisfies exclusive execution
($a_{i0}^* + \sum_{j=1}^M a_{ij}^* = 1$). -/
theorem optimalUserAssoc_isExclusive (jStar : Fin N → Option (Fin M)) :
    (optimalUserAssoc jStar).IsExclusive := by
  rw [UserAssociation.isExclusive_iff]; intro i; dsimp [optimalUserAssoc]
  cases h : jStar i with
  | none => simp
  | some j₀ =>
    have h0 : (if (some j₀ : Option (Fin M)) = none then (1 : ℝ) else 0) = 0 := by simp
    rw [h0, zero_add, Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hj₀; exact False.elim (hj₀ (Finset.mem_univ j₀))

/-- The closed-form optimal user association `optimalUserAssoc` satisfies the relaxed box bounds
$0 \le a_{ij}^* \le 1$. -/
theorem optimalUserAssoc_isRelaxed (jStar : Fin N → Option (Fin M)) :
    (optimalUserAssoc jStar).IsRelaxed :=
  (optimalUserAssoc_isBinary jStar).isRelaxed

/-- When $j^*(i) \in \mathcal{M}_i = \{0\} \cup \mathrm{cand}(i)$, `optimalUserAssoc` assigns zero
weight to every UAV outside $\mathrm{cand}(i)$. -/
theorem optimalUserAssoc_outside_cand_zero (cand : Fin N → Finset (Fin M))
    (jStar : Fin N → Option (Fin M))
    (hmem : ∀ i, jStar i ∈ insert none ((cand i).map ⟨Option.some, Option.some_injective _⟩))
    (i : Fin N) {j : Fin M} (hj : j ∉ cand i) : (optimalUserAssoc jStar).a i j = 0 := by
  rw [optimalUserAssoc_a, ite_eq_right_iff.mpr]; intro hEq
  have hm := hmem i; rw [hEq, ← candidateModes_def, some_mem_candidateModes] at hm
  exact False.elim (hj hm)

/-- When $j^*(i) \in \mathcal{M}_i = \{0\} \cup \mathrm{cand}(i)$, `optimalUserAssoc` satisfies
$a_{i0}^* + \sum_{j \in \mathrm{cand}(i)} a_{ij}^* = 1$. -/
theorem optimalUserAssoc_sum_cand (cand : Fin N → Finset (Fin M)) (jStar : Fin N → Option (Fin M))
    (hmem : ∀ i, jStar i ∈ insert none ((cand i).map ⟨Option.some, Option.some_injective _⟩))
    (i : Fin N) :
    (optimalUserAssoc jStar).a0 i + ∑ j ∈ cand i, (optimalUserAssoc jStar).a i j = 1 := by
  have hexc := optimalUserAssoc_isExclusive jStar i
  have hsum : ∑ j : Fin M, (optimalUserAssoc jStar).a i j =
      ∑ j ∈ cand i, (optimalUserAssoc jStar).a i j := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ ?_)
    exact optimalUserAssoc_outside_cand_zero cand jStar hmem i hj
  linarith

/-- Per-UE linear association cost evaluated at `optimalUserAssoc` equals `assocCostExt` at the
selected mode $j^*(i)$. -/
theorem optimalUserAssoc_per_ue_cost (net : MECNetwork N M) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) (Z : UAVPlacement M) (δ : Fin M → ℝ) (mult : DualMultipliers N M)
    (jStar : Fin N → Option (Fin M)) (i : Fin N) :
    (optimalUserAssoc jStar).a0 i * net.assocCostLocal F mult i +
      ∑ j : Fin M, (optimalUserAssoc jStar).a i j * net.assocCostUav F P Z δ mult i j =
      net.assocCostExt F P Z δ mult i (jStar i) := by
  dsimp [optimalUserAssoc]
  cases h : jStar i with
  | none => simp
  | some j₀ =>
    have h0 : (if (some j₀ : Option (Fin M)) = none then (1 : ℝ) else 0) = 0 := by simp
    rw [h0, zero_mul, zero_add, Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hj₀; exact False.elim (hj₀ (Finset.mem_univ j₀))

/-- Global optimality of `optimalUserAssoc` for the user association dual subproblem: if for each
UE $i$, $j^*(i) \in \mathcal{M}_i$ minimizes `assocCostExt` over $\mathcal{M}_i = \{0\} \cup
\mathrm{cand}(i)$, then `optimalUserAssoc jStar` globally minimizes `lagrangianAssocObj` over all
relaxed associations $A$ supported on $\mathrm{cand}(i)$ with
$a_{i0} + \sum_{j \in \mathrm{cand}(i)} a_{ij} = 1$. -/
theorem theorem1_optimal_user_association_subproblem (net : MECNetwork N M)
    (F : ComputingAllocation N M) (P : PowerAllocation N M) (Z : UAVPlacement M)
    (δ ρ : Fin M → ℝ) (mult : DualMultipliers N M) (cand : Fin N → Finset (Fin M))
    (jStar : Fin N → Option (Fin M))
    (hjStar_mem : ∀ i,
      jStar i ∈ insert none ((cand i).map ⟨Option.some, Option.some_injective _⟩))
    (hjStar_min : ∀ i, ∀ m ∈ insert none ((cand i).map ⟨Option.some, Option.some_injective _⟩),
      net.assocCostExt F P Z δ mult i (jStar i) ≤ net.assocCostExt F P Z δ mult i m)
    (A : UserAssociation N M) (hA_rel : A.IsRelaxed)
    (hA_supp : ∀ i j, j ∉ cand i → A.a i j = 0)
    (hA_sum : ∀ i, A.a0 i + ∑ j ∈ cand i, A.a i j = 1) :
    net.lagrangianAssocObj F P Z δ ρ mult (optimalUserAssoc jStar) ≤
      net.lagrangianAssocObj F P Z δ ρ mult A := by
  rw [net.lagrangianAssocObj_eq_linear, net.lagrangianAssocObj_eq_linear]
  refine add_le_add (Finset.sum_le_sum (fun i _ ↦ ?_)) le_rfl
  have hsum_star := optimalUserAssoc_sum_cand cand jStar hjStar_mem i
  rw [optimalUserAssoc_per_ue_cost]; set cStar := net.assocCostExt F P Z δ mult i (jStar i)
  have hsum_restrict : ∑ j : Fin M, A.a i j * net.assocCostUav F P Z δ mult i j =
      ∑ j ∈ cand i, A.a i j * net.assocCostUav F P Z δ mult i j := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ ?_)
    rw [hA_supp i j hj, zero_mul]
  rw [hsum_restrict]
  have hcomb : cStar = A.a0 i * cStar + ∑ j ∈ cand i, A.a i j * cStar := by
    calc cStar = ((optimalUserAssoc jStar).a0 i +
          ∑ j ∈ cand i, (optimalUserAssoc jStar).a i j) * cStar := by rw [hsum_star, one_mul]
      _ = A.a0 i * cStar + ∑ j ∈ cand i, A.a i j * cStar := by
            rw [hsum_star, ← Finset.sum_mul, ← add_mul, hA_sum i]
  have hterm0 : A.a0 i * cStar ≤ A.a0 i * net.assocCostLocal F mult i :=
    mul_le_mul_of_nonneg_left (hjStar_min i none (Finset.mem_insert_self _ _)) (hA_rel.1 i).1
  have hterms : ∑ j ∈ cand i, A.a i j * cStar ≤
      ∑ j ∈ cand i, A.a i j * net.assocCostUav F P Z δ mult i j := by
    refine Finset.sum_le_sum (fun j hj ↦ ?_)
    have hmem_some :
        some j ∈ insert none ((cand i).map ⟨Option.some, Option.some_injective _⟩) := by
      rw [← candidateModes_def, some_mem_candidateModes]; exact hj
    exact mul_le_mul_of_nonneg_left (hjStar_min i (some j) hmem_some) (hA_rel.2 i j).1
  linarith

/-- Existence of a mode selector $j^*(i) \in \mathcal{M}_i$ minimizing `assocCostExt` over
$\mathcal{M}_i = \{0\} \cup \mathrm{cand}(i)$ for every UE $i$. -/
theorem exists_optimalUserAssoc_selector (net : MECNetwork N M) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) (Z : UAVPlacement M) (δ : Fin M → ℝ) (mult : DualMultipliers N M)
    (cand : Fin N → Finset (Fin M)) :
    ∃ jStar : Fin N → Option (Fin M),
      (∀ i, jStar i ∈ insert none ((cand i).map ⟨Option.some, Option.some_injective _⟩)) ∧
      (∀ i, ∀ m ∈ insert none ((cand i).map ⟨Option.some, Option.some_injective _⟩),
        net.assocCostExt F P Z δ mult i (jStar i) ≤ net.assocCostExt F P Z δ mult i m) := by
  classical
  have hex : ∀ i : Fin N,
      ∃ m ∈ insert none ((cand i).map ⟨Option.some, Option.some_injective _⟩),
        ∀ m' ∈ insert none ((cand i).map ⟨Option.some, Option.some_injective _⟩),
          net.assocCostExt F P Z δ mult i m ≤ net.assocCostExt F P Z δ mult i m' :=
    fun i ↦ Finset.exists_min_image _ (net.assocCostExt F P Z δ mult i) ⟨none, by simp⟩
  exact ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec.1, fun i ↦ (hex i).choose_spec.2⟩

/-! ### Closed-Form Optimal Auxiliary UAV Capacity Subproblem Solution -/

/-- Unconstrained stationary point
$\tilde{f}_j = \left(\frac{\mu_j}{W_2 w_j s_j}\right)^{1/(w_j - 1)}$ of the per-UAV auxiliary
capacity dual objective $f_j \mapsto W_2 s_j f_j^{w_j} - \mu_j f_j$. -/
noncomputable def unconstrainedAuxCapacity (net : MECNetwork N M)
    (mult : DualMultipliers N M) (j : Fin M) : ℝ :=
  (mult.μ j / (net.W2 * net.w j * net.s j)) ^ (1 / (net.w j - 1))
theorem unconstrainedAuxCapacity_def (net : MECNetwork N M)
    (mult : DualMultipliers N M) (j : Fin M) : unconstrainedAuxCapacity net mult j =
      (mult.μ j / (net.W2 * net.w j * net.s j)) ^ (1 / (net.w j - 1)) := by rfl

/-- Closed-form optimal auxiliary UAV computing capacity
$f_j^* = \left.\left(\frac{\mu_j}{W_2 w_j s_j}\right)^{1/(w_j - 1)}
\right|_0^{\bar{f}_{j,\max}^{\mathrm{uav}}}$ for the auxiliary capacity dual subproblem, equal to
$0$ when $\mu_j \le 0$. -/
noncomputable def optimalAuxCapacity (net : MECNetwork N M)
    (mult : DualMultipliers N M) (j : Fin M) : ℝ :=
  if mult.μ j ≤ 0 then 0
  else clampInterval ((mult.μ j / (net.W2 * net.w j * net.s j)) ^ (1 / (net.w j - 1)))
    0 (net.barFUavMax j)
theorem optimalAuxCapacity_def (net : MECNetwork N M)
    (mult : DualMultipliers N M) (j : Fin M) : optimalAuxCapacity net mult j =
      if mult.μ j ≤ 0 then 0
      else clampInterval ((mult.μ j / (net.W2 * net.w j * net.s j)) ^ (1 / (net.w j - 1)))
        0 (net.barFUavMax j) := by rfl

/-- For $\mu_j \ge 0$ under well-formed network parameters, `optimalAuxCapacity` coincides with the
clamped power expression
$\left.\left(\frac{\mu_j}{W_2 w_j s_j}\right)^{1/(w_j - 1)}
\right|_0^{\bar{f}_{j,\max}^{\mathrm{uav}}}$. -/
theorem optimalAuxCapacity_eq_clampInterval {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (mult : DualMultipliers N M) (j : Fin M) (hμ : 0 ≤ mult.μ j) :
    optimalAuxCapacity net mult j =
      clampInterval ((mult.μ j / (net.W2 * net.w j * net.s j)) ^ (1 / (net.w j - 1)))
        0 (net.barFUavMax j) := by
  rw [optimalAuxCapacity_def]; split_ifs with hle
  · have h0 : mult.μ j = 0 := le_antisymm hle hμ
    have hw1_ne : 1 / (net.w j - 1) ≠ 0 :=
      one_div_ne_zero (sub_ne_zero.mpr (ne_of_gt (hwf.w_gt_one j)))
    rw [h0, zero_div, Real.zero_rpow hw1_ne, clampInterval_def, max_self,
      min_eq_left (le_of_lt (net.barFUavMax_pos hwf j))]
  · rfl

/-- Under well-formed network parameters, `optimalAuxCapacity` lies in the feasible interval
$[0, \bar{f}_{j,\max}^{\mathrm{uav}}]$. -/
theorem optimalAuxCapacity_mem_bounds {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (mult : DualMultipliers N M) (j : Fin M) :
    0 ≤ optimalAuxCapacity net mult j ∧ optimalAuxCapacity net mult j ≤ net.barFUavMax j := by
  rw [optimalAuxCapacity_def]; have hbar_pos := net.barFUavMax_pos hwf j
  split_ifs
  · exact ⟨le_rfl, le_of_lt hbar_pos⟩
  · rw [clampInterval_def]; exact ⟨le_min (le_max_right _ _) (le_of_lt hbar_pos), min_le_right _ _⟩

/-- Under well-formed network parameters, `optimalAuxCapacity` satisfies both constraints of the
auxiliary UAV capacity subproblem: $s_j (f_j^*)^{w_j} \le P_{j,\max}^{\mathrm{uav}} - Q_j$ and
$0 \le f_j^* \le f_{j,\max}^{\mathrm{uav}}$. -/
theorem optimalAuxCapacity_feasible {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (mult : DualMultipliers N M) (j : Fin M) :
    0 ≤ optimalAuxCapacity net mult j ∧
      net.uavCompPower j (optimalAuxCapacity net mult j) ≤ net.pUavMax j - net.Q j ∧
      optimalAuxCapacity net mult j ≤ net.fUavMax j := by
  rcases optimalAuxCapacity_mem_bounds hwf mult j with ⟨hnonneg, hle⟩
  exact ⟨hnonneg, (uavCompPower_le_and_le_fUavMax_iff_le_barFUavMax hwf j hnonneg).mpr hle⟩

/-- Per-UAV objective function $\phi_j(f_j) = W_2 s_j f_j^{w_j} - \mu_j f_j$ of the auxiliary UAV
computing capacity dual subproblem. -/
noncomputable def auxCapDualObj (net : MECNetwork N M)
    (mult : DualMultipliers N M) (j : Fin M) (f_j : ℝ) : ℝ :=
  net.W2 * net.uavCompPower j f_j - mult.μ j * f_j
theorem auxCapDualObj_def (net : MECNetwork N M)
    (mult : DualMultipliers N M) (j : Fin M) (f_j : ℝ) :
    auxCapDualObj net mult j f_j = net.W2 * net.uavCompPower j f_j - mult.μ j * f_j := by rfl

/-- Separable per-UAV decomposition of `lagrangianCapObj` as the sum of `auxCapDualObj`. -/
theorem lagrangianCapObj_eq_sum_auxCapDualObj (net : MECNetwork N M)
    (mult : DualMultipliers N M) (fAux : Fin M → ℝ) :
    net.lagrangianCapObj mult fAux = ∑ j : Fin M, auxCapDualObj net mult j (fAux j) := by
  simp only [MECNetwork.lagrangianCapObj_def, auxCapDualObj_def,
    Finset.sum_sub_distrib, Finset.mul_sum]

/-- First-order derivative of the per-UAV auxiliary capacity dual objective
$f_j \mapsto W_2 s_j f_j^{w_j} - \mu_j f_j$ for $f_j > 0$. -/
theorem hasDerivAt_auxCapDualObj (net : MECNetwork N M)
    (mult : DualMultipliers N M) (j : Fin M) {f_j : ℝ} (hf : 0 < f_j) :
    HasDerivAt (auxCapDualObj net mult j)
      (net.W2 * net.w j * net.s j * f_j ^ (net.w j - 1) - mult.μ j) f_j := by
  unfold auxCapDualObj
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ net.w j) (net.w j * f_j ^ (net.w j - 1)) f_j :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hf))
  have hcomp : HasDerivAt (fun x : ℝ ↦ net.W2 * net.uavCompPower j x)
      (net.W2 * (net.s j * (net.w j * f_j ^ (net.w j - 1)))) f_j := by
    simp only [MECNetwork.uavCompPower_def]; exact (hrpow.const_mul (net.s j)).const_mul net.W2
  have hlin : HasDerivAt (fun x : ℝ ↦ mult.μ j * x) (mult.μ j) f_j := by
    simpa using (hasDerivAt_id f_j).const_mul (mult.μ j)
  convert hcomp.sub hlin using 1; ring

private theorem unconstrainedAuxCapacity_pos {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (mult : DualMultipliers N M) (j : Fin M) (hμ : 0 < mult.μ j) :
    0 < unconstrainedAuxCapacity net mult j := by
  rw [unconstrainedAuxCapacity_def]
  have hW2 := hwf.W2_pos; have hs := hwf.s_pos j
  have hw : 0 < net.w j := lt_trans zero_lt_one (hwf.w_gt_one j)
  exact Real.rpow_pos_of_pos (div_pos hμ (by positivity)) _

private theorem unconstrainedAuxCapacity_rpow_sub_one {net : MECNetwork N M}
    (hwf : net.IsWellFormed) (mult : DualMultipliers N M) (j : Fin M) (hμ : 0 < mult.μ j) :
    net.W2 * net.w j * net.s j * (unconstrainedAuxCapacity net mult j) ^ (net.w j - 1) =
      mult.μ j := by
  have hW2 := hwf.W2_pos; have hs := hwf.s_pos j
  have hw1 : 0 < net.w j - 1 := sub_pos.mpr (hwf.w_gt_one j)
  have hw : 0 < net.w j := lt_trans zero_lt_one (hwf.w_gt_one j)
  have hden : 0 < net.W2 * net.w j * net.s j := by positivity
  have hquot : 0 < mult.μ j / (net.W2 * net.w j * net.s j) := div_pos hμ hden
  rw [unconstrainedAuxCapacity_def, ← Real.rpow_mul (le_of_lt hquot),
    one_div_mul_cancel (ne_of_gt hw1), Real.rpow_one, mul_div_cancel₀ _ (ne_of_gt hden)]

/-- Stationarity condition for the auxiliary capacity dual subproblem: for $\mu_j > 0$ under
well-formed network parameters, the derivative of $f_j \mapsto W_2 s_j f_j^{w_j} - \mu_j f_j$
vanishes at $\tilde{f}_j = \left(\frac{\mu_j}{W_2 w_j s_j}\right)^{1/(w_j - 1)}$. -/
theorem hasDerivAt_auxCapDualObj_stationary {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (mult : DualMultipliers N M) (j : Fin M) (hμ : 0 < mult.μ j) :
    HasDerivAt (auxCapDualObj net mult j) 0 (unconstrainedAuxCapacity net mult j) := by
  have hderiv := hasDerivAt_auxCapDualObj net mult j (unconstrainedAuxCapacity_pos hwf mult j hμ)
  convert hderiv using 1; rw [unconstrainedAuxCapacity_rpow_sub_one hwf mult j hμ, sub_self]

private theorem continuousOn_auxCapDualObj {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (mult : DualMultipliers N M) (j : Fin M) (s : Set ℝ) :
    ContinuousOn (auxCapDualObj net mult j) s := by
  have hw_nonneg : 0 ≤ net.w j := le_of_lt (lt_trans zero_lt_one (hwf.w_gt_one j))
  have hcont : Continuous (auxCapDualObj net mult j) := by
    unfold auxCapDualObj; simp only [MECNetwork.uavCompPower_def]
    exact (continuous_const.mul (continuous_const.mul (continuous_id.rpow_const
      (fun _ ↦ Or.inr hw_nonneg)))).sub (continuous_const.mul continuous_id)
  exact hcont.continuousOn

private theorem antitoneOn_auxCapDualObj_Icc {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (mult : DualMultipliers N M) (j : Fin M) (hμ : 0 < mult.μ j) :
    AntitoneOn (auxCapDualObj net mult j) (Set.Icc 0 (unconstrainedAuxCapacity net mult j)) := by
  have hden : 0 ≤ net.W2 * net.w j * net.s j :=
    mul_nonneg (mul_nonneg (le_of_lt hwf.W2_pos)
      (le_of_lt (lt_trans zero_lt_one (hwf.w_gt_one j)))) (le_of_lt (hwf.s_pos j))
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun x ↦ net.W2 * net.w j * net.s j * x ^ (net.w j - 1) - mult.μ j)
    (convex_Icc 0 (unconstrainedAuxCapacity net mult j))
    (continuousOn_auxCapDualObj hwf mult j _) ?_ ?_
  · intro x hx; rw [interior_Icc] at hx
    exact (hasDerivAt_auxCapDualObj net mult j hx.1).hasDerivWithinAt
  · intro x hx; rw [interior_Icc] at hx
    have hpow := Real.rpow_le_rpow (le_of_lt hx.1) (le_of_lt hx.2)
      (le_of_lt (sub_pos.mpr (hwf.w_gt_one j)))
    have hmul : net.W2 * net.w j * net.s j * x ^ (net.w j - 1) ≤ mult.μ j :=
      (mul_le_mul_of_nonneg_left hpow hden).trans_eq
        (unconstrainedAuxCapacity_rpow_sub_one hwf mult j hμ)
    linarith

private theorem monotoneOn_auxCapDualObj_Ici {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (mult : DualMultipliers N M) (j : Fin M) (hμ : 0 < mult.μ j) :
    MonotoneOn (auxCapDualObj net mult j) (Set.Ici (unconstrainedAuxCapacity net mult j)) := by
  have hden : 0 ≤ net.W2 * net.w j * net.s j :=
    mul_nonneg (mul_nonneg (le_of_lt hwf.W2_pos)
      (le_of_lt (lt_trans zero_lt_one (hwf.w_gt_one j)))) (le_of_lt (hwf.s_pos j))
  have hfTilde_pos := unconstrainedAuxCapacity_pos hwf mult j hμ
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun x ↦ net.W2 * net.w j * net.s j * x ^ (net.w j - 1) - mult.μ j)
    (convex_Ici (unconstrainedAuxCapacity net mult j))
    (continuousOn_auxCapDualObj hwf mult j _) ?_ ?_
  · intro x hx; rw [interior_Ici, Set.mem_Ioi] at hx
    exact (hasDerivAt_auxCapDualObj net mult j (lt_trans hfTilde_pos hx)).hasDerivWithinAt
  · intro x hx; rw [interior_Ici, Set.mem_Ioi] at hx
    have hpow := Real.rpow_le_rpow (le_of_lt hfTilde_pos) (le_of_lt hx)
      (le_of_lt (sub_pos.mpr (hwf.w_gt_one j)))
    have hmul : mult.μ j ≤ net.W2 * net.w j * net.s j * x ^ (net.w j - 1) :=
      (unconstrainedAuxCapacity_rpow_sub_one hwf mult j hμ).symm.trans_le
        (mul_le_mul_of_nonneg_left hpow hden)
    linarith

/-- Per-UAV optimality of `optimalAuxCapacity`: for every
$f_j \in [0, \bar{f}_{j,\max}^{\mathrm{uav}}]$, $\phi_j(f_j^*) \le \phi_j(f_j)$. -/
theorem auxCapDualObj_optimalAuxCapacity_le {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (mult : DualMultipliers N M) (j : Fin M) {f_j : ℝ} (hf_nonneg : 0 ≤ f_j)
    (hf_le : f_j ≤ net.barFUavMax j) :
    auxCapDualObj net mult j (optimalAuxCapacity net mult j) ≤ auxCapDualObj net mult j f_j := by
  by_cases hμ : mult.μ j ≤ 0
  · have hopt0 : optimalAuxCapacity net mult j = 0 := by
      rw [optimalAuxCapacity_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hμ))]
    rw [hopt0, auxCapDualObj_def, auxCapDualObj_def, MECNetwork.uavCompPower_def]
    have hw_ne : net.w j ≠ 0 := ne_of_gt (lt_trans zero_lt_one (hwf.w_gt_one j))
    rw [Real.zero_rpow hw_ne]
    have hcomp_nonneg : 0 ≤ net.W2 * net.uavCompPower j f_j :=
      mul_nonneg (le_of_lt hwf.W2_pos) (net.uavCompPower_nonneg hwf j hf_nonneg)
    have hlin_nonpos : mult.μ j * f_j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hμ hf_nonneg
    linarith
  · have hμ_pos : 0 < mult.μ j := not_le.mp hμ
    have hfTilde_pos := unconstrainedAuxCapacity_pos hwf mult j hμ_pos
    set fTilde := unconstrainedAuxCapacity net mult j
    have hopt_eq : optimalAuxCapacity net mult j = min fTilde (net.barFUavMax j) := by
      rw [optimalAuxCapacity_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hμ h)),
        clampInterval_def, ← unconstrainedAuxCapacity_def, max_eq_left (le_of_lt hfTilde_pos)]
    rw [hopt_eq]
    have hanti := antitoneOn_auxCapDualObj_Icc hwf mult j hμ_pos
    have hmono := monotoneOn_auxCapDualObj_Ici hwf mult j hμ_pos
    rcases le_total fTilde (net.barFUavMax j) with hle_bar | hbar_le
    · rw [min_eq_left hle_bar]
      rcases le_total f_j fTilde with h_left | h_right
      · exact hanti ⟨hf_nonneg, h_left⟩ ⟨le_of_lt hfTilde_pos, le_rfl⟩ h_left
      · exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h_right) h_right
    · rw [min_eq_right hbar_le]
      exact hanti ⟨hf_nonneg, hf_le.trans hbar_le⟩
        ⟨le_of_lt (net.barFUavMax_pos hwf j), hbar_le⟩ hf_le

/-- Global optimality of `optimalAuxCapacity` for the auxiliary UAV computing capacity dual
subproblem: for every vector `fAux` satisfying $0 \le f_j \le f_{j,\max}^{\mathrm{uav}}$ and
$s_j f_j^{w_j} \le P_{j,\max}^{\mathrm{uav}} - Q_j$, `optimalAuxCapacity net mult` achieves a
smaller or equal value of `lagrangianCapObj`. -/
theorem theorem1_optimal_aux_capacity_subproblem {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (mult : DualMultipliers N M) (fAux : Fin M → ℝ) (hf_nonneg : ∀ j, 0 ≤ fAux j)
    (hf_power : ∀ j, net.uavCompPower j (fAux j) ≤ net.pUavMax j - net.Q j)
    (hf_cap : ∀ j, fAux j ≤ net.fUavMax j) :
    net.lagrangianCapObj mult (optimalAuxCapacity net mult) ≤ net.lagrangianCapObj mult fAux := by
  rw [lagrangianCapObj_eq_sum_auxCapDualObj, lagrangianCapObj_eq_sum_auxCapDualObj]
  refine Finset.sum_le_sum (fun j _ ↦ ?_)
  have hbar := (uavCompPower_le_and_le_fUavMax_iff_le_barFUavMax hwf j (hf_nonneg j)).mp
    ⟨hf_power j, hf_cap j⟩
  exact auxCapDualObj_optimalAuxCapacity_le hwf mult j (hf_nonneg j) hbar

/-! ### Joint Lagrangian Minimization, Weak Duality, and Saddle Optimality -/

/-- Joint Lagrangian minimization: `(optimalUserAssoc jStar, optimalAuxCapacity net mult)` jointly
minimizes `lagrangian27` over all `(A, fAux)` in the decoupled subproblem domain. -/
theorem theorem1_joint_lagrangian_min {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (F : ComputingAllocation N M) (P : PowerAllocation N M) (Z : UAVPlacement M) (δ ρ : Fin M → ℝ)
    (mult : DualMultipliers N M) (cand : Fin N → Finset (Fin M)) (jStar : Fin N → Option (Fin M))
    (hjStar_mem : ∀ i,
      jStar i ∈ insert none ((cand i).map ⟨Option.some, Option.some_injective _⟩))
    (hjStar_min : ∀ i, ∀ m ∈ insert none ((cand i).map ⟨Option.some, Option.some_injective _⟩),
      net.assocCostExt F P Z δ mult i (jStar i) ≤ net.assocCostExt F P Z δ mult i m)
    (A : UserAssociation N M) (hA_rel : A.IsRelaxed) (hA_supp : ∀ i j, j ∉ cand i → A.a i j = 0)
    (hA_sum : ∀ i, A.a0 i + ∑ j ∈ cand i, A.a i j = 1) (fAux : Fin M → ℝ)
    (hf_nonneg : ∀ j, 0 ≤ fAux j)
    (hf_power : ∀ j, net.uavCompPower j (fAux j) ≤ net.pUavMax j - net.Q j)
    (hf_cap : ∀ j, fAux j ≤ net.fUavMax j) :
    net.lagrangian27 F P Z δ ρ mult (optimalUserAssoc jStar) (optimalAuxCapacity net mult) ≤
      net.lagrangian27 F P Z δ ρ mult A fAux := by
  rw [net.lagrangian27_eq_add, net.lagrangian27_eq_add]
  exact add_le_add
    (theorem1_optimal_user_association_subproblem net F P Z δ ρ mult cand jStar
      hjStar_mem hjStar_min A hA_rel hA_supp hA_sum)
    (theorem1_optimal_aux_capacity_subproblem hwf mult fAux hf_nonneg hf_power hf_cap)

/-- At any primal-feasible pair `(A, fAux)` and dual-feasible multipliers `mult`, the partial
Lagrangian `lagrangian27` is a lower bound on the primal objective `problem27Obj`. -/
theorem lagrangian27_le_problem27Obj_of_feasible (net : MECNetwork N M)
    (F : ComputingAllocation N M) (P : PowerAllocation N M) (Z : UAVPlacement M) (δ ρ : Fin M → ℝ)
    {mult : DualMultipliers N M} (hmult : mult.IsDualFeasible) {A : UserAssociation N M}
    {fAux : Fin M → ℝ} (hfeas : net.IsProblem27Feasible F P Z A fAux) :
    net.lagrangian27 F P Z δ ρ mult A fAux ≤ net.problem27Obj F P δ ρ A fAux := by
  rw [MECNetwork.lagrangian27_def]; rw [DualMultipliers.isDualFeasible_iff] at hmult
  have hβ : ∑ i : Fin N, mult.β i * (net.combinedLatency A F P Z i - net.T) ≤ 0 :=
    Finset.sum_nonpos (fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hmult.1 i) (sub_nonpos.mpr (hfeas.latency_le i)))
  have hγ : ∑ i : Fin N, mult.γ i * (net.uePower A F P i - net.pUeMax i) ≤ 0 :=
    Finset.sum_nonpos (fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hmult.2.1 i) (sub_nonpos.mpr (hfeas.ue_power_le i)))
  have hlam : ∑ j : Fin M, mult.lam j * ((∑ i : Fin N, A.a i j) - net.U j) ≤ 0 :=
    Finset.sum_nonpos (fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hmult.2.2 j) (sub_nonpos.mpr (hfeas.uav_users_le j)))
  have hμ : ∑ j : Fin M, mult.μ j * (uavTotalCapacity A F j - fAux j) = 0 :=
    Finset.sum_eq_zero (fun j _ ↦ by rw [hfeas.fAux_eq j, sub_self, mul_zero])
  linarith

/-- Weak duality for the relaxed convex user association problem: the dual function value achieved
by `(optimalUserAssoc jStar, optimalAuxCapacity net mult)` at any dual-feasible multipliers `mult`
lower-bounds `problem27Obj` at every primal-feasible `(A, fAux)`. -/
theorem problem27_weak_duality {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (F : ComputingAllocation N M) (P : PowerAllocation N M) (Z : UAVPlacement M) (δ ρ : Fin M → ℝ)
    {mult : DualMultipliers N M} (hmult : mult.IsDualFeasible) (jStar : Fin N → Option (Fin M))
    (hjStar_mem : ∀ i,
      jStar i ∈ insert none ((net.coverageSet Z i).map ⟨Option.some, Option.some_injective _⟩))
    (hjStar_min : ∀ i,
      ∀ m ∈ insert none ((net.coverageSet Z i).map ⟨Option.some, Option.some_injective _⟩),
        net.assocCostExt F P Z δ mult i (jStar i) ≤ net.assocCostExt F P Z δ mult i m)
    {A : UserAssociation N M} {fAux : Fin M → ℝ} (hfeas : net.IsProblem27Feasible F P Z A fAux) :
    net.lagrangian27 F P Z δ ρ mult (optimalUserAssoc jStar) (optimalAuxCapacity net mult) ≤
      net.problem27Obj F P δ ρ A fAux :=
  (theorem1_joint_lagrangian_min hwf F P Z δ ρ mult (net.coverageSet Z) jStar
    hjStar_mem hjStar_min A hfeas.relaxed hfeas.outside_coverage_zero hfeas.exclusive_coverage
    fAux hfeas.fAux_nonneg hfeas.uav_power_le hfeas.uav_cap_le).trans
    (lagrangian27_le_problem27Obj_of_feasible net F P Z δ ρ hmult hfeas)

/-- Complementary slackness conditions between dual multipliers `mult` and primal variables
`(A, fAux)` for the relaxed convex user association problem. -/
structure MECNetwork.IsComplementarySlack (net : MECNetwork N M) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) (Z : UAVPlacement M) (mult : DualMultipliers N M)
    (A : UserAssociation N M) (fAux : Fin M → ℝ) : Prop where
  /-- Latency complementary slackness $\beta_i (\mathrm{combinedLatency}_i - T) = 0$. -/
  β_compl : ∀ i, mult.β i * (net.combinedLatency A F P Z i - net.T) = 0
  /-- UE power complementary slackness
  $\gamma_i (p_i^{\mathrm{ue}} - P_{i,\max}^{\mathrm{ue}}) = 0$. -/
  γ_compl : ∀ i, mult.γ i * (net.uePower A F P i - net.pUeMax i) = 0
  /-- UAV user quota complementary slackness
  $\lambda_j \left(\sum_{i=1}^N a_{ij} - U_j\right) = 0$. -/
  lam_compl : ∀ j, mult.lam j * ((∑ i : Fin N, A.a i j) - net.U j) = 0
  /-- Auxiliary capacity coupling complementary slackness
  $\mu_j \left(\sum_{i=1}^N a_{ij} f_{ij} - f_j\right) = 0$. -/
  μ_compl : ∀ j, mult.μ j * (uavTotalCapacity A F j - fAux j) = 0

export MECNetwork (IsComplementarySlack)

/-- Under complementary slackness, the partial Lagrangian `lagrangian27` equals the primal
objective `problem27Obj` (zero duality gap). -/
theorem lagrangian27_eq_problem27Obj_of_complementary_slackness (net : MECNetwork N M)
    (F : ComputingAllocation N M) (P : PowerAllocation N M) (Z : UAVPlacement M) (δ ρ : Fin M → ℝ)
    (mult : DualMultipliers N M) (A : UserAssociation N M) (fAux : Fin M → ℝ)
    (hcs : net.IsComplementarySlack F P Z mult A fAux) :
    net.lagrangian27 F P Z δ ρ mult A fAux = net.problem27Obj F P δ ρ A fAux := by
  rw [MECNetwork.lagrangian27_def, Finset.sum_eq_zero (fun i _ ↦ hcs.β_compl i),
    Finset.sum_eq_zero (fun i _ ↦ hcs.γ_compl i), Finset.sum_eq_zero (fun j _ ↦ hcs.lam_compl j),
    Finset.sum_eq_zero (fun j _ ↦ hcs.μ_compl j)]; ring

/-- Global primal optimality and zero duality gap for the relaxed convex user association problem:
when the closed-form optimizers $A^* = \mathrm{optimalUserAssoc}\ j^*$ and
$f^* = \mathrm{optimalAuxCapacity}\ net\ mult$ are primal feasible (`IsProblem27Feasible`) and
satisfy complementary slackness (`IsComplementarySlack`) with dual-feasible multipliers `mult`,
$(A^*, f^*)$ is binary, exclusive, primal feasible, attains zero duality gap, and achieves an
objective value `problem27Obj` no larger than any primal-feasible $(A, f_{\mathrm{aux}})$. -/
theorem theorem1_problem27_global_optimal_of_complementary_slackness {net : MECNetwork N M}
    (hwf : net.IsWellFormed) (F : ComputingAllocation N M) (P : PowerAllocation N M)
    (Z : UAVPlacement M) (δ ρ : Fin M → ℝ) {mult : DualMultipliers N M}
    (hmult : mult.IsDualFeasible) (jStar : Fin N → Option (Fin M))
    (hjStar_mem : ∀ i,
      jStar i ∈ insert none ((net.coverageSet Z i).map ⟨Option.some, Option.some_injective _⟩))
    (hjStar_min : ∀ i,
      ∀ m ∈ insert none ((net.coverageSet Z i).map ⟨Option.some, Option.some_injective _⟩),
        net.assocCostExt F P Z δ mult i (jStar i) ≤ net.assocCostExt F P Z δ mult i m)
    (hfeas : net.IsProblem27Feasible F P Z (optimalUserAssoc jStar) (optimalAuxCapacity net mult))
    (hcs : net.IsComplementarySlack F P Z mult
      (optimalUserAssoc jStar) (optimalAuxCapacity net mult)) :
    (optimalUserAssoc jStar).IsBinary ∧
      (optimalUserAssoc jStar).IsExclusive ∧
      net.IsProblem27Feasible F P Z (optimalUserAssoc jStar) (optimalAuxCapacity net mult) ∧
      net.lagrangian27 F P Z δ ρ mult (optimalUserAssoc jStar) (optimalAuxCapacity net mult) =
        net.problem27Obj F P δ ρ (optimalUserAssoc jStar) (optimalAuxCapacity net mult) ∧
      ∀ A fAux, net.IsProblem27Feasible F P Z A fAux →
        net.problem27Obj F P δ ρ (optimalUserAssoc jStar) (optimalAuxCapacity net mult) ≤
          net.problem27Obj F P δ ρ A fAux := by
  have hgap := lagrangian27_eq_problem27Obj_of_complementary_slackness
    net F P Z δ ρ mult (optimalUserAssoc jStar) (optimalAuxCapacity net mult) hcs
  refine ⟨optimalUserAssoc_isBinary _, optimalUserAssoc_isExclusive _, hfeas, hgap,
    fun A fAux hA_feas ↦ ?_⟩
  rw [← hgap]
  exact problem27_weak_duality hwf F P Z δ ρ hmult jStar hjStar_mem hjStar_min hA_feas

/-! ### Dual Subgradient Update Rules and Compressive Sensing MM Convergence -/

/-- Projected subgradient update rules for the Lagrange multipliers
$(\pmb\beta, \pmb\gamma, \pmb\lambda, \pmb\mu)$ with step sizes $\phi, \psi$. -/
noncomputable def dualSubgradientUpdate (net : MECNetwork N M) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) (Z : UAVPlacement M) (φ ψ : ℝ) (A : UserAssociation N M)
    (fAux : Fin M → ℝ) (mult : DualMultipliers N M) : DualMultipliers N M where
  β := fun i ↦ max (mult.β i + φ * (net.combinedLatency A F P Z i - net.T)) 0
  γ := fun i ↦ max (mult.γ i + φ * (net.uePower A F P i - net.pUeMax i)) 0
  lam := fun j ↦ max (mult.lam j + φ * ((∑ i : Fin N, A.a i j) - net.U j)) 0
  μ := fun j ↦ mult.μ j + ψ * (uavTotalCapacity A F j - fAux j)
theorem dualSubgradientUpdate_def (net : MECNetwork N M) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) (Z : UAVPlacement M) (φ ψ : ℝ) (A : UserAssociation N M)
    (fAux : Fin M → ℝ) (mult : DualMultipliers N M) :
    dualSubgradientUpdate net F P Z φ ψ A fAux mult =
      { β := fun i ↦ max (mult.β i + φ * (net.combinedLatency A F P Z i - net.T)) 0
        γ := fun i ↦ max (mult.γ i + φ * (net.uePower A F P i - net.pUeMax i)) 0
        lam := fun j ↦ max (mult.lam j + φ * ((∑ i : Fin N, A.a i j) - net.U j)) 0
        μ := fun j ↦ mult.μ j + ψ * (uavTotalCapacity A F j - fAux j) } := by rfl

/-- The projected dual subgradient update preserves dual feasibility ($\beta_i \ge 0$,
$\gamma_i \ge 0$, $\lambda_j \ge 0$). -/
theorem dualSubgradientUpdate_isDualFeasible (net : MECNetwork N M) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) (Z : UAVPlacement M) (φ ψ : ℝ) (A : UserAssociation N M)
    (fAux : Fin M → ℝ) (mult : DualMultipliers N M) :
    (dualSubgradientUpdate net F P Z φ ψ A fAux mult).IsDualFeasible :=
  ⟨fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _⟩

/-- Smoothed sum power objective where the $\ell_0$-norm propulsion indicator is replaced by the
logarithmic surrogate `logL0Surrogate τ`. -/
noncomputable def MECNetwork.mmLogSurrogateObj (net : MECNetwork N M)
    (F : ComputingAllocation N M) (P : PowerAllocation N M) (τ : ℝ) (A : UserAssociation N M)
    (fAux : Fin M → ℝ) : ℝ :=
  net.W1 * (∑ i : Fin N, ∑ j : Fin M, A.a i j * P i j) +
    net.W1 * (∑ i : Fin N, A.a0 i * net.localExecPower i (F.f0 i)) +
    net.W2 * (∑ j : Fin M, net.uavCompPower j (fAux j)) +
    net.W2 * (∑ j : Fin M, net.Q j * logL0Surrogate τ (∑ i : Fin N, A.a i j))
theorem MECNetwork.mmLogSurrogateObj_def (net : MECNetwork N M) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) (τ : ℝ) (A : UserAssociation N M) (fAux : Fin M → ℝ) :
    net.mmLogSurrogateObj F P τ A fAux =
      net.W1 * (∑ i : Fin N, ∑ j : Fin M, A.a i j * P i j) +
        net.W1 * (∑ i : Fin N, A.a0 i * net.localExecPower i (F.f0 i)) +
        net.W2 * (∑ j : Fin M, net.uavCompPower j (fAux j)) +
        net.W2 * (∑ j : Fin M, net.Q j * logL0Surrogate τ (∑ i : Fin N, A.a i j)) := by rfl

/-- Under well-formed network parameters, $\tau > 0$, and non-negative association, auxiliary
capacity, local computing capacity, and transmit power variables, the smoothed MM objective
`mmLogSurrogateObj` is non-negative. -/
theorem MECNetwork.mmLogSurrogateObj_nonneg {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (F : ComputingAllocation N M) (P : PowerAllocation N M) {τ : ℝ} (hτ : 0 < τ)
    {A : UserAssociation N M} {fAux : Fin M → ℝ} (ha0 : ∀ i, 0 ≤ A.a0 i)
    (ha : ∀ i j, 0 ≤ A.a i j) (hf : ∀ j, 0 ≤ fAux j) (hf0 : ∀ i, 0 ≤ F.f0 i)
    (hp : ∀ i j, 0 ≤ P i j) : 0 ≤ net.mmLogSurrogateObj F P τ A fAux := by
  have hue : net.W1 * (∑ i : Fin N, ∑ j : Fin M, A.a i j * P i j) +
      net.W1 * (∑ i : Fin N, A.a0 i * net.localExecPower i (F.f0 i)) =
      net.W1 * (∑ i : Fin N, net.uePower A F P i) := by
    simp only [MECNetwork.uePower_def, Finset.sum_add_distrib, mul_add]
  rw [MECNetwork.mmLogSurrogateObj_def, hue]; refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact mul_nonneg (le_of_lt hwf.W1_pos)
      (Finset.sum_nonneg (fun i _ ↦ net.uePower_nonneg hwf ha0 ha hf0 hp i))
  · exact mul_nonneg (le_of_lt hwf.W2_pos)
      (Finset.sum_nonneg (fun j _ ↦ net.uavCompPower_nonneg hwf j (hf j)))
  · exact mul_nonneg (le_of_lt hwf.W2_pos) (Finset.sum_nonneg (fun j _ ↦
      mul_nonneg (hwf.Q_nonneg j)
        (logL0Surrogate_nonneg hτ (Finset.sum_nonneg (fun i _ ↦ ha i j)))))

/-- Majorization-minimization descent property for the outer compressive sensing iteration: if
$(A_{n+1}, f_{n+1})$ achieves a lower or equal linearized objective `problem27Obj` than
$(A_n, f_n)$ at weights $\delta_j^{(n)} = \mathrm{csWeightDelta}\ \tau\ A_n\ j$ and
$\rho_j^{(n)} = \mathrm{csOffsetRho}\ \tau\ A_n\ j$, then $(A_{n+1}, f_{n+1})$ monotonically
decreases the logarithmic surrogate objective `mmLogSurrogateObj`. -/
theorem mmSurrogate_le_of_problem27Obj_le {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (F : ComputingAllocation N M) (P : PowerAllocation N M) {τ : ℝ} (hτ : 0 < τ)
    {A_n A_next : UserAssociation N M} {f_n f_next : Fin M → ℝ}
    (hAn : ∀ j, 0 ≤ ∑ i : Fin N, A_n.a i j) (hAnext : ∀ j, 0 ≤ ∑ i : Fin N, A_next.a i j)
    (hstep : net.problem27Obj F P (csWeightDelta τ A_n) (csOffsetRho τ A_n) A_next f_next ≤
      net.problem27Obj F P (csWeightDelta τ A_n) (csOffsetRho τ A_n) A_n f_n) :
    net.mmLogSurrogateObj F P τ A_next f_next ≤ net.mmLogSurrogateObj F P τ A_n f_n := by
  have hupper : net.mmLogSurrogateObj F P τ A_next f_next ≤
      net.problem27Obj F P (csWeightDelta τ A_n) (csOffsetRho τ A_n) A_next f_next := by
    rw [MECNetwork.mmLogSurrogateObj_def, MECNetwork.problem27Obj_def]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ ↦ ?_))
      (le_of_lt hwf.W2_pos))
    exact mul_le_mul_of_nonneg_left
      ((logL0Surrogate_le_csLinearApprox hτ (hAn j) (hAnext j)).trans_eq
        (csLinearApprox_def τ A_n A_next j)) (hwf.Q_nonneg j)
  have htight : net.problem27Obj F P (csWeightDelta τ A_n) (csOffsetRho τ A_n) A_n f_n =
      net.mmLogSurrogateObj F P τ A_n f_n := by
    rw [MECNetwork.mmLogSurrogateObj_def, MECNetwork.problem27Obj_def]; congr 2
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [← csLinearApprox_def, csLinearApprox_self hτ (hAn j)]
  exact (hupper.trans hstep).trans_eq htight

/-- Monotone convergence of the outer compressive sensing majorization-minimization iteration:
for any sequence $(A_n, f_n)_{n \in \mathbb{N}}$ of non-negative associations and auxiliary UAV
capacities satisfying the linearized subproblem descent condition at each step under $\tau > 0$,
the smoothed objective sequence $n \mapsto \mathrm{mmLogSurrogateObj}(A_n, f_n)$ is antitone,
non-negative, and convergent to its infimum. -/
theorem MECNetwork.alg1_mm_converges {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (F : ComputingAllocation N M) (P : PowerAllocation N M) {τ : ℝ} (hτ : 0 < τ)
    {ASeq : ℕ → UserAssociation N M} {fSeq : ℕ → Fin M → ℝ}
    (ha0 : ∀ n i, 0 ≤ (ASeq n).a0 i) (ha : ∀ n i j, 0 ≤ (ASeq n).a i j)
    (hf : ∀ n j, 0 ≤ fSeq n j) (hf0 : ∀ i, 0 ≤ F.f0 i) (hp : ∀ i j, 0 ≤ P i j)
    (hstep : ∀ n,
      net.problem27Obj F P (csWeightDelta τ (ASeq n)) (csOffsetRho τ (ASeq n))
        (ASeq (n + 1)) (fSeq (n + 1)) ≤
      net.problem27Obj F P (csWeightDelta τ (ASeq n)) (csOffsetRho τ (ASeq n))
        (ASeq n) (fSeq n)) :
    Antitone (fun n ↦ net.mmLogSurrogateObj F P τ (ASeq n) (fSeq n)) ∧
      (∀ n, 0 ≤ net.mmLogSurrogateObj F P τ (ASeq n) (fSeq n)) ∧
      Tendsto (fun n ↦ net.mmLogSurrogateObj F P τ (ASeq n) (fSeq n)) atTop
        (nhds (⨅ n, net.mmLogSurrogateObj F P τ (ASeq n) (fSeq n))) := by
  have hant : Antitone (fun n ↦ net.mmLogSurrogateObj F P τ (ASeq n) (fSeq n)) :=
    antitone_nat_of_succ_le (fun n ↦ mmSurrogate_le_of_problem27Obj_le hwf F P hτ
      (fun j ↦ Finset.sum_nonneg (fun i _ ↦ ha n i j))
      (fun j ↦ Finset.sum_nonneg (fun i _ ↦ ha (n + 1) i j)) (hstep n))
  have hnonneg : ∀ n, 0 ≤ net.mmLogSurrogateObj F P τ (ASeq n) (fSeq n) := fun n ↦
    net.mmLogSurrogateObj_nonneg hwf F P hτ (ha0 n) (ha n) (hf n) hf0 hp
  have hbdd : BddBelow (Set.range (fun n ↦ net.mmLogSurrogateObj F P τ (ASeq n) (fSeq n))) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact hnonneg n⟩
  exact ⟨hant, hnonneg, tendsto_atTop_ciInf hant hbdd⟩

export MECNetwork (mmLogSurrogateObj mmLogSurrogateObj_def mmLogSurrogateObj_nonneg
  alg1_mm_converges)

/-! ### Genuine-Carrier Counterexamples for Dual Boundary and Tie-Breaking Conditions -/

/-- Genuine-carrier counterexample showing that when the unconstrained equality multiplier
satisfies $\mu_j < 0$ and $(w_j - 1)^{-1}$ is an even integer ($w_0 = 3 / 2$), the literal
unclamped-sign power expression
$\left.\left(\frac{\mu_j}{W_2 w_j s_j}\right)^{1/(w_j - 1)}
\right|_0^{\bar{f}_{j,\max}^{\mathrm{uav}}}$ is strictly positive inside
$[0, \bar{f}_{j,\max}^{\mathrm{uav}}]$ and strictly suboptimal for `auxCapDualObj` compared to
`optimalAuxCapacity`. -/
theorem theorem1_eq29_neg_mu_counterexample :
    ∃ (net : MECNetwork 1 1) (mult : DualMultipliers 1 1),
      net.IsWellFormed ∧ (∃ A F P Z, net.IsProblem22Feasible A F P Z) ∧
      net.w 0 = 3 / 2 ∧ mult.IsDualFeasible ∧ mult.μ 0 < 0 ∧
      let f_lit := clampInterval
        ((mult.μ 0 / (net.W2 * net.w 0 * net.s 0)) ^ (1 / (net.w 0 - 1)))
        0 (net.barFUavMax 0)
      0 < f_lit ∧ f_lit ≤ net.barFUavMax 0 ∧
      auxCapDualObj net mult 0 (optimalAuxCapacity net mult 0) <
        auxCapDualObj net mult 0 f_lit := by
  let net : MECNetwork 1 1 :=
    { F := fun _ ↦ 1, D := fun _ ↦ 1, T := 1, fUeMax := fun _ ↦ 2, κ := fun _ ↦ 1, ν := fun _ ↦ 2
      pUeMax := fun _ ↦ 2, s := fun _ ↦ 2 / 3, w := fun _ ↦ 3 / 2, fUavMax := fun _ ↦ 2
      x := fun _ ↦ 0, y := fun _ ↦ 0, G0 := 1, g0 := 1, σSq := 1, B := 1, U := fun _ ↦ 1
      W1 := 1, W2 := 1, Q := fun _ ↦ 1, pUavMax := fun _ ↦ 5 / 3, hMin := fun _ ↦ 1
      hMax := fun _ ↦ 2, θMin := fun _ ↦ Real.pi / 6, θMax := fun _ ↦ Real.pi / 3 }
  let mult : DualMultipliers 1 1 :=
    { β := fun _ ↦ 0, γ := fun _ ↦ 0, lam := fun _ ↦ 0, μ := fun _ ↦ -1 }
  have hwf : net.IsWellFormed := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩ <;>
      first | (norm_num [net]; done) | (intro _; norm_num [net]; done)
            | (intro _; dsimp [net]; linarith [Real.pi_pos])
  have hfeas22 : ∃ A F P Z, net.IsProblem22Feasible A F P Z := by
    let A : UserAssociation 1 1 := { a0 := fun _ ↦ 1, a := fun _ _ ↦ 0 }
    let F : ComputingAllocation 1 1 := { f0 := fun _ ↦ 1, f := fun _ _ ↦ 0 }
    let P : PowerAllocation 1 1 := fun _ _ ↦ 0
    let Z : UAVPlacement 1 :=
      { X := fun _ ↦ 0, Y := fun _ ↦ 0, H := fun _ ↦ 1, θ := fun _ ↦ Real.pi / 4 }
    refine ⟨A, F, P, Z,
      { binary := ⟨fun _ ↦ Or.inr rfl, fun _ _ ↦ Or.inl rfl⟩
        exclusive := fun _ ↦ by simp [A]
        uav_power_le := fun _ ↦ by
          simp only [MECNetwork.uavTotalPower_def, MECNetwork.uavCompPower_def,
            uavTotalCapacity_def, Fin.sum_univ_one, l0Norm_def, net, A, F]; norm_num
        latency_le := fun _ ↦ by
          simp [MECNetwork.combinedLatency_def, MECNetwork.localTaskLatency_def, net, A, F]
        coverage_le := fun _ _ ↦ by simp [A, Z, Real.tan_pi_div_four]
        ue_power_le := fun _ ↦ by
          simp only [MECNetwork.uePower_def, MECNetwork.localExecPower_def,
            Fin.sum_univ_one, net, A, F, P]; norm_num
        uav_cap_le := fun _ ↦ by simp [uavTotalCapacity_def, net, A, F]
        uav_users_le := fun _ ↦ by simp [net, A]
        ue_cap_le := fun _ ↦ by norm_num [net, F]
        f0_nonneg := fun _ ↦ by norm_num [F]
        f0_pos_of_local := fun _ _ ↦ by norm_num [F]
        f_nonneg := fun _ _ ↦ by norm_num [F]
        f_pos_of_assoc := fun _ _ h ↦ by simp [A] at h
        p_nonneg := fun _ _ ↦ by norm_num [P]
        p_pos_of_assoc := fun _ _ h ↦ by simp [A] at h
        placement_bounds := ⟨fun _ ↦ by norm_num [net, Z],
          fun _ ↦ by dsimp [net, Z]; constructor <;> linarith [Real.pi_pos]⟩ }⟩
  have hbar : net.barFUavMax 0 = 1 := by
    rw [MECNetwork.barFUavMax_def]; dsimp [net]
    have h1 : ((5 / 3 - 1 : ℝ) / (2 / 3)) = 1 := by norm_num
    rw [h1, Real.one_rpow]; norm_num
  have hpow_lit : ((mult.μ 0 / (net.W2 * net.w 0 * net.s 0)) ^ (1 / (net.w 0 - 1))) = 1 := by
    dsimp [net, mult]
    have hbase : (-1 : ℝ) / (1 * (3 / 2) * (2 / 3)) = -1 := by norm_num
    have hexp : (1 : ℝ) / (3 / 2 - 1) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hbase, hexp, Real.rpow_natCast]; norm_num
  have hopt0 : optimalAuxCapacity net mult 0 = 0 := by
    rw [optimalAuxCapacity_def]; dsimp [mult]; norm_num
  refine ⟨net, mult, hwf, hfeas22, rfl,
    ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩, by norm_num [mult], ?_⟩
  dsimp only
  rw [hpow_lit, hbar, clampInterval_def, hopt0, auxCapDualObj_def, auxCapDualObj_def,
    MECNetwork.uavCompPower_def, MECNetwork.uavCompPower_def]
  dsimp [net, mult]; norm_num

/-- Genuine-carrier counterexample showing that when multiple candidate modes achieve the minimum
effective association cost `assocCostExt` at optimal dual multipliers, arbitrary tie-breaking across
users ($j^*(i) = \mathrm{some}\ 0$ for both users) can violate the UAV user quota $U_j$ and fail
`IsProblem27Feasible`, whereas coordinated asymmetric tie-breaking satisfies both
`IsProblem27Feasible` and `IsComplementarySlack` and achieves global primal optimality. -/
theorem theorem1_tie_breaking_infeasible_counterexample :
    ∃ (net : MECNetwork 2 1) (F : ComputingAllocation 2 1) (P : PowerAllocation 2 1)
      (Z : UAVPlacement 1) (δ ρ : Fin 1 → ℝ) (mult : DualMultipliers 2 1)
      (A0 : UserAssociation 2 1) (A27 : UserAssociation 2 1) (f27 : Fin 1 → ℝ),
      net.IsWellFormed ∧ net.U 0 = 1 ∧ mult.IsDualFeasible ∧
      net.IsProblem22Feasible A0 F P Z ∧ net.IsProblem27Feasible F P Z A27 f27 ∧
      (∀ i : Fin 2, none ∈ candidateModes (net.coverageSet Z) i ∧
        some 0 ∈ candidateModes (net.coverageSet Z) i) ∧
      (∀ i : Fin 2, ∀ m ∈ candidateModes (net.coverageSet Z) i,
        net.assocCostExt F P Z δ mult i none ≤ net.assocCostExt F P Z δ mult i m ∧
        net.assocCostExt F P Z δ mult i (some 0) ≤ net.assocCostExt F P Z δ mult i m) ∧
      let jStar : Fin 2 → Option (Fin 1) := fun _ ↦ some 0
      let jStar' : Fin 2 → Option (Fin 1) := fun i ↦ if i = 0 then some 0 else none
      (∑ i : Fin 2, (optimalUserAssoc jStar).a i 0) = 2 ∧
      net.U 0 < ∑ i : Fin 2, (optimalUserAssoc jStar).a i 0 ∧
      ¬ net.IsProblem27Feasible F P Z (optimalUserAssoc jStar) (optimalAuxCapacity net mult) ∧
      net.IsProblem27Feasible F P Z (optimalUserAssoc jStar') (optimalAuxCapacity net mult) ∧
      net.IsComplementarySlack F P Z mult (optimalUserAssoc jStar')
        (optimalAuxCapacity net mult) ∧
      (∀ A fAux, net.IsProblem27Feasible F P Z A fAux →
        net.problem27Obj F P δ ρ (optimalUserAssoc jStar') (optimalAuxCapacity net mult) ≤
          net.problem27Obj F P δ ρ A fAux) := by
  let net : MECNetwork 2 1 :=
    { F := fun _ ↦ 1 / 2, D := fun _ ↦ 1 / 2, T := 1, fUeMax := fun _ ↦ 2, κ := fun _ ↦ 4
      ν := fun _ ↦ 2, pUeMax := fun _ ↦ 5, s := fun _ ↦ 1 / 2, w := fun _ ↦ 2
      fUavMax := fun _ ↦ 2, x := fun _ ↦ 0, y := fun _ ↦ 0, G0 := 1, g0 := 1, σSq := 1, B := 1
      U := fun _ ↦ 1, W1 := 1, W2 := 1, Q := fun _ ↦ 1, pUavMax := fun _ ↦ 3 / 2
      hMin := fun _ ↦ 1, hMax := fun _ ↦ 2, θMin := fun _ ↦ Real.pi / 6
      θMax := fun _ ↦ Real.pi / 3 }
  let F : ComputingAllocation 2 1 := { f0 := fun _ ↦ 1, f := fun _ _ ↦ 1 }
  let P : PowerAllocation 2 1 := fun _ _ ↦ (Real.pi / 4) ^ 2
  let Z : UAVPlacement 1 :=
    { X := fun _ ↦ 0, Y := fun _ ↦ 0, H := fun _ ↦ 1, θ := fun _ ↦ Real.pi / 4 }
  let jStar' : Fin 2 → Option (Fin 1) := fun i ↦ if i = 0 then some 0 else none
  let A0 : UserAssociation 2 1 := optimalUserAssoc jStar'
  let δ : Fin 1 → ℝ := csWeightDelta 1 A0
  let ρ : Fin 1 → ℝ := csOffsetRho 1 A0
  let mult : DualMultipliers 2 1 :=
    { β := fun _ ↦ 0, γ := fun _ ↦ 0, lam := fun _ ↦ 3 - (Real.pi / 4) ^ 2 - δ 0, μ := fun _ ↦ 1 }
  have hwf : net.IsWellFormed := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩ <;>
      first | (norm_num [net]; done) | (intro _; norm_num [net]; done)
            | (intro _; dsimp [net]; linarith [Real.pi_pos])
  have hpi_sq_le : (Real.pi / 4) ^ 2 ≤ 1 := by nlinarith [Real.pi_pos, Real.pi_le_four]
  have hsum_A0 : (∑ i : Fin 2, A0.a i 0) = 1 := by simp [A0, jStar']
  have hδ_le : δ 0 ≤ 1 := by
    have hlog_half : Real.log (1 / 2 : ℝ) ≤ 1 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by rw [one_div, Real.log_inv] at hlog_half; linarith
    have hden_ge : (1 : ℝ) ≤ ((∑ i : Fin 2, A0.a i 0) + 1) * Real.log (1 + 1 / 1) := by
      rw [hsum_A0]; norm_num; linarith
    dsimp [δ]; rw [csWeightDelta_def, div_le_one (by linarith)]; exact hden_ge
  have hmult : mult.IsDualFeasible := by
    rw [DualMultipliers.isDualFeasible_iff]
    refine ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun j ↦ ?_⟩
    rcases Fin.eq_zero j with rfl; dsimp [mult]; linarith
  have hrate : ∀ i : Fin 2, net.offloadRate Z P i 0 = 1 := fun i ↦ by
    have hθ_ne : (Real.pi / 4) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity [Real.pi_pos])
    rw [MECNetwork.offloadRate_def, MECNetwork.alphaParam_def, MECNetwork.horizDistSq_def]
    dsimp [net, Z, P]
    have harg : 1 + 1 * 1 / 1 * (Real.pi / 4) ^ 2 / ((Real.pi / 4) ^ 2 * (1 ^ 2 +
        ((0 - 0) ^ 2 + (0 - 0) ^ 2))) = 2 := by field_simp [hθ_ne]; ring
    rw [harg, Real.logb_self_eq_one (by norm_num), one_mul]
  have hcap_A0 : uavTotalCapacity A0 F = fun _ ↦ 1 := by
    ext j; rcases Fin.eq_zero j with rfl; simp [uavTotalCapacity_def, A0, jStar', F]
  have hA0_22 : net.IsProblem22Feasible A0 F P Z :=
    { binary := optimalUserAssoc_isBinary jStar'
      exclusive := optimalUserAssoc_isExclusive jStar'
      uav_power_le := fun j ↦ by
        rcases Fin.eq_zero j with rfl
        rw [MECNetwork.uavTotalPower_def, hcap_A0, hsum_A0, MECNetwork.uavCompPower_def,
          l0Norm_of_ne_zero one_ne_zero]; norm_num [net]
      latency_le := Fin.forall_fin_two.mpr ⟨by
        rw [MECNetwork.combinedLatency_def, Fin.sum_univ_one, MECNetwork.uavTaskLatency_def,
          hrate 0, MECNetwork.localTaskLatency_def]
        simp only [A0, jStar', optimalUserAssoc_a, optimalUserAssoc_a0, net, F]; norm_num, by
        rw [MECNetwork.combinedLatency_def, Fin.sum_univ_one, MECNetwork.uavTaskLatency_def,
          hrate 1, MECNetwork.localTaskLatency_def]
        simp only [A0, jStar', optimalUserAssoc_a, optimalUserAssoc_a0, net, F]; norm_num⟩
      coverage_le := fun i j ↦ by
        rcases Fin.eq_zero j with rfl
        rw [MECNetwork.horizDist_def, MECNetwork.horizDistSq_def]
        simp [net, Z, Real.tan_pi_div_four]
      ue_power_le := Fin.forall_fin_two.mpr ⟨by
        rw [MECNetwork.uePower_def, Fin.sum_univ_one, MECNetwork.localExecPower_def]
        simp [A0, jStar', net, F, P]; linarith, by
        rw [MECNetwork.uePower_def, Fin.sum_univ_one, MECNetwork.localExecPower_def]
        simp [A0, jStar', net, F, P]; norm_num⟩
      uav_cap_le := fun j ↦ by rcases Fin.eq_zero j with rfl; rw [hcap_A0]; norm_num [net]
      uav_users_le := fun j ↦ by rcases Fin.eq_zero j with rfl; rw [hsum_A0]
      ue_cap_le := fun _ ↦ by norm_num [net, F]
      f0_nonneg := fun _ ↦ by norm_num [F]
      f0_pos_of_local := fun _ _ ↦ by norm_num [F]
      f_nonneg := fun _ _ ↦ by norm_num [F]
      f_pos_of_assoc := fun _ _ _ ↦ by norm_num [F]
      p_nonneg := fun _ _ ↦ by dsimp [P]; positivity
      p_pos_of_assoc := fun _ _ _ ↦ by dsimp [P]; positivity [Real.pi_pos]
      placement_bounds := ⟨fun _ ↦ by norm_num [net, Z],
        fun _ ↦ by dsimp [net, Z]; constructor <;> linarith [Real.pi_pos]⟩ }
  have hopt_cap : optimalAuxCapacity net mult = fun _ ↦ 1 := by
    ext j; rcases Fin.eq_zero j with rfl
    have hbar : net.barFUavMax 0 = 1 := by
      rw [MECNetwork.barFUavMax_def]; dsimp [net]
      have h1 : ((3 / 2 - 1 : ℝ) / (1 / 2)) = 1 := by norm_num
      rw [h1, Real.one_rpow]; norm_num
    rw [optimalAuxCapacity_def, hbar]; dsimp [net, mult]; norm_num [clampInterval_def]
  have hA0_27 : net.IsProblem27Feasible F P Z A0 (optimalAuxCapacity net mult) := by
    rw [hopt_cap, ← hcap_A0]; exact hA0_22.isProblem27Feasible hwf
  have hcov0 : ∀ i : Fin 2, (0 : Fin 1) ∈ net.coverageSet Z i := fun i ↦ by
    rw [MECNetwork.mem_coverageSet, MECNetwork.horizDist_def, MECNetwork.horizDistSq_def]
    simp [net, Z, Real.tan_pi_div_four]
  have hcost_eq : ∀ i : Fin 2, ∀ m : Option (Fin 1),
      net.assocCostExt F P Z δ mult i m = 4 := fun i m ↦ by
    cases m with
    | none =>
      rw [MECNetwork.assocCostExt_none, MECNetwork.assocCostLocal_def,
        MECNetwork.localExecPower_def, MECNetwork.localTaskLatency_def]
      norm_num [net, F, mult]
    | some j =>
      rcases Fin.eq_zero j with rfl
      rw [MECNetwork.assocCostExt_some, MECNetwork.assocCostUav_def]; dsimp [net, F, P, mult]; ring
  let jStar : Fin 2 → Option (Fin 1) := fun _ ↦ some 0
  have hsum_jStar : (∑ i : Fin 2, (optimalUserAssoc jStar).a i 0) = 2 := by simp [jStar]
  have hinfeas :
      ¬ net.IsProblem27Feasible F P Z (optimalUserAssoc jStar) (optimalAuxCapacity net mult) := by
    intro hfeas; have hle := hfeas.uav_users_le 0; rw [hsum_jStar] at hle; norm_num [net] at hle
  have hcs : net.IsComplementarySlack F P Z mult A0 (optimalAuxCapacity net mult) :=
    { β_compl := fun _ ↦ by simp [mult]
      γ_compl := fun _ ↦ by simp [mult]
      lam_compl := fun j ↦ by rcases Fin.eq_zero j with rfl; rw [hsum_A0]; simp [net]
      μ_compl := fun j ↦ by rcases Fin.eq_zero j with rfl; rw [hcap_A0, hopt_cap]; simp }
  have hjStar'_mem : ∀ i : Fin 2, jStar' i ∈
      insert none ((net.coverageSet Z i).map ⟨Option.some, Option.some_injective _⟩) := fun i ↦ by
    rw [← candidateModes_def]
    by_cases hi : i = 0 <;> simp [jStar', hi, hcov0]
  have hjStar'_min : ∀ i : Fin 2,
      ∀ m ∈ insert none ((net.coverageSet Z i).map ⟨Option.some, Option.some_injective _⟩),
        net.assocCostExt F P Z δ mult i (jStar' i) ≤ net.assocCostExt F P Z δ mult i m :=
    fun i m _ ↦ by rw [hcost_eq i (jStar' i), hcost_eq i m]
  have hopt := (theorem1_problem27_global_optimal_of_complementary_slackness
    hwf F P Z δ ρ hmult jStar' hjStar'_mem hjStar'_min hA0_27 hcs).2.2.2.2
  exact ⟨net, F, P, Z, δ, ρ, mult, A0, A0, optimalAuxCapacity net mult,
    hwf, rfl, hmult, hA0_22, hA0_27,
    fun i ↦ ⟨none_mem_candidateModes _ i, (some_mem_candidateModes _ i 0).mpr (hcov0 i)⟩,
    fun i m _ ↦ by rw [hcost_eq i none, hcost_eq i (some 0), hcost_eq i m]; exact ⟨le_rfl, le_rfl⟩,
    hsum_jStar, by rw [hsum_jStar]; norm_num [net], hinfeas, hA0_27, hcs, hopt⟩

/-- Strengthened counterexample showing that $\mu_0 < 0$ arises even at a zero-duality-gap optimal
Lagrange multiplier tuple `mult` for Problem (29) with strictly positive computing and power
allocations ($f_{0,0} > 0$, $p_{0,0} > 0$), where the literal unclamped-sign expression in
Eq. (31) remains strictly suboptimal. -/
theorem theorem1_eq29_neg_mu_optimal_dual_counterexample :
    ∃ (net : MECNetwork 1 1) (F : ComputingAllocation 1 1) (P : PowerAllocation 1 1)
      (Z : UAVPlacement 1) (δ ρ : Fin 1 → ℝ) (mult : DualMultipliers 1 1)
      (A : UserAssociation 1 1),
      net.IsWellFormed ∧ net.w 0 = 3 / 2 ∧
      (∀ i, 0 < F.f0 i) ∧ (∀ i j, 0 < F.f i j) ∧ (∀ i j, 0 < P i j) ∧
      net.IsProblem22Feasible A F P Z ∧ mult.IsDualFeasible ∧ mult.μ 0 < 0 ∧
      net.IsProblem27Feasible F P Z A (optimalAuxCapacity net mult) ∧
      net.IsComplementarySlack F P Z mult A (optimalAuxCapacity net mult) ∧
      net.lagrangian27 F P Z δ ρ mult A (optimalAuxCapacity net mult) =
        net.problem27Obj F P δ ρ A (optimalAuxCapacity net mult) ∧
      (∀ A' fAux', net.IsProblem27Feasible F P Z A' fAux' →
        net.problem27Obj F P δ ρ A (optimalAuxCapacity net mult) ≤
          net.problem27Obj F P δ ρ A' fAux') ∧
      let f_lit := clampInterval
        ((mult.μ 0 / (net.W2 * net.w 0 * net.s 0)) ^ (1 / (net.w 0 - 1)))
        0 (net.barFUavMax 0)
      0 < f_lit ∧ f_lit ≤ net.barFUavMax 0 ∧
      auxCapDualObj net mult 0 (optimalAuxCapacity net mult 0) <
        auxCapDualObj net mult 0 f_lit := by
  let net : MECNetwork 1 1 :=
    { F := fun _ ↦ 1, D := fun _ ↦ 1, T := 1, fUeMax := fun _ ↦ 2, κ := fun _ ↦ 1, ν := fun _ ↦ 2
      pUeMax := fun _ ↦ 2, s := fun _ ↦ 2 / 3, w := fun _ ↦ 3 / 2, fUavMax := fun _ ↦ 2
      x := fun _ ↦ 0, y := fun _ ↦ 0, G0 := 1, g0 := 1, σSq := 1, B := 1, U := fun _ ↦ 1
      W1 := 1, W2 := 1, Q := fun _ ↦ 1, pUavMax := fun _ ↦ 5 / 3, hMin := fun _ ↦ 1
      hMax := fun _ ↦ 2, θMin := fun _ ↦ Real.pi / 6, θMax := fun _ ↦ Real.pi / 3 }
  let F : ComputingAllocation 1 1 := { f0 := fun _ ↦ 1, f := fun _ _ ↦ 1 }
  let P : PowerAllocation 1 1 := fun _ _ ↦ 1
  let Z : UAVPlacement 1 :=
    { X := fun _ ↦ 0, Y := fun _ ↦ 0, H := fun _ ↦ 1, θ := fun _ ↦ Real.pi / 4 }
  let jStar : Fin 1 → Option (Fin 1) := fun _ ↦ none
  let A : UserAssociation 1 1 := optimalUserAssoc jStar
  let δ : Fin 1 → ℝ := csWeightDelta 1 A
  let ρ : Fin 1 → ℝ := csOffsetRho 1 A
  let mult : DualMultipliers 1 1 :=
    { β := fun _ ↦ 0, γ := fun _ ↦ 0, lam := fun _ ↦ 0, μ := fun _ ↦ -1 }
  have hwf : net.IsWellFormed := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩ <;>
      first | (norm_num [net]; done) | (intro _; norm_num [net]; done)
            | (intro _; dsimp [net]; linarith [Real.pi_pos])
  have hmult : mult.IsDualFeasible := ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hA22 : net.IsProblem22Feasible A F P Z :=
    { binary := optimalUserAssoc_isBinary jStar
      exclusive := optimalUserAssoc_isExclusive jStar
      uav_power_le := fun _ ↦ by
        simp only [MECNetwork.uavTotalPower_def, MECNetwork.uavCompPower_def,
          uavTotalCapacity_def, Fin.sum_univ_one, l0Norm_def, net, A, jStar, F]; norm_num
      latency_le := fun _ ↦ by
        simp [MECNetwork.combinedLatency_def, MECNetwork.localTaskLatency_def, net, A, jStar, F]
      coverage_le := fun _ _ ↦ by simp [A, jStar, Z, Real.tan_pi_div_four]
      ue_power_le := fun _ ↦ by
        simp only [MECNetwork.uePower_def, MECNetwork.localExecPower_def,
          Fin.sum_univ_one, net, A, jStar, F, P]; norm_num
      uav_cap_le := fun _ ↦ by simp [uavTotalCapacity_def, net, A, jStar, F]
      uav_users_le := fun _ ↦ by simp [net, A, jStar]
      ue_cap_le := fun _ ↦ by norm_num [net, F]
      f0_nonneg := fun _ ↦ by norm_num [F]
      f0_pos_of_local := fun _ _ ↦ by norm_num [F]
      f_nonneg := fun _ _ ↦ by norm_num [F]
      f_pos_of_assoc := fun _ _ _ ↦ by norm_num [F]
      p_nonneg := fun _ _ ↦ by norm_num [P]
      p_pos_of_assoc := fun _ _ _ ↦ by norm_num [P]
      placement_bounds := ⟨fun _ ↦ by norm_num [net, Z],
        fun _ ↦ by dsimp [net, Z]; constructor <;> linarith [Real.pi_pos]⟩ }
  have hopt0 : optimalAuxCapacity net mult = fun _ ↦ 0 := by
    ext j; rw [optimalAuxCapacity_def]; dsimp [mult]; norm_num
  have hcap0 : uavTotalCapacity A F = fun _ ↦ 0 := by
    ext j; simp [uavTotalCapacity_def, A, jStar, F]
  have hA27 : net.IsProblem27Feasible F P Z A (optimalAuxCapacity net mult) := by
    rw [hopt0, ← hcap0]; exact hA22.isProblem27Feasible hwf
  have hcs : net.IsComplementarySlack F P Z mult A (optimalAuxCapacity net mult) :=
    { β_compl := fun _ ↦ by simp [mult]
      γ_compl := fun _ ↦ by simp [mult]
      lam_compl := fun _ ↦ by simp [mult]
      μ_compl := fun _ ↦ by rw [hopt0, hcap0]; simp }
  have hlog2_lt : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  have hδ_gt : 1 < δ 0 := by
    have hsumA : (∑ i : Fin 1, A.a i 0) = 0 := by simp [A, jStar]
    dsimp [δ]; rw [csWeightDelta_def, hsumA]
    norm_num; exact (one_lt_inv₀ (Real.log_pos (by norm_num))).mpr hlog2_lt
  have hjStar_mem : ∀ i : Fin 1, jStar i ∈
      insert none ((net.coverageSet Z i).map ⟨Option.some, Option.some_injective _⟩) :=
    fun i ↦ Finset.mem_insert_self _ _
  have hjStar_min : ∀ i : Fin 1,
      ∀ m ∈ insert none ((net.coverageSet Z i).map ⟨Option.some, Option.some_injective _⟩),
        net.assocCostExt F P Z δ mult i (jStar i) ≤ net.assocCostExt F P Z δ mult i m :=
    fun i m _ ↦ by
      rcases Fin.eq_zero i with rfl
      have hloc : net.assocCostExt F P Z δ mult 0 (jStar 0) = 1 := by
        simp [jStar, MECNetwork.assocCostLocal_def, MECNetwork.localExecPower_def,
          MECNetwork.localTaskLatency_def, net, F, mult]
      cases m with
      | none => rw [hloc]
      | some j =>
        rcases Fin.eq_zero j with rfl
        have huav : net.assocCostExt F P Z δ mult 0 (some 0) = δ 0 := by
          simp only [MECNetwork.assocCostExt_some, MECNetwork.assocCostUav_def]
          dsimp [net, F, P, mult]; ring
        rw [hloc, huav]; exact le_of_lt hδ_gt
  have hglob := theorem1_problem27_global_optimal_of_complementary_slackness
    hwf F P Z δ ρ hmult jStar hjStar_mem hjStar_min hA27 hcs
  have hbar : net.barFUavMax 0 = 1 := by
    rw [MECNetwork.barFUavMax_def]; dsimp [net]
    have h1 : ((5 / 3 - 1 : ℝ) / (2 / 3)) = 1 := by norm_num
    rw [h1, Real.one_rpow]; norm_num
  have hpow_lit : ((mult.μ 0 / (net.W2 * net.w 0 * net.s 0)) ^ (1 / (net.w 0 - 1))) = 1 := by
    dsimp [net, mult]
    have hbase : (-1 : ℝ) / (1 * (3 / 2) * (2 / 3)) = -1 := by norm_num
    have hexp : (1 : ℝ) / (3 / 2 - 1) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hbase, hexp, Real.rpow_natCast]; norm_num
  refine ⟨net, F, P, Z, δ, ρ, mult, A, hwf, rfl,
    fun _ ↦ by norm_num [F], fun _ _ ↦ by norm_num [F], fun _ _ ↦ by norm_num [P],
    hA22, hmult, by norm_num [mult], hA27, hcs, hglob.2.2.2.1, hglob.2.2.2.2, ?_⟩
  dsimp only
  rw [hpow_lit, hbar, clampInterval_def, hopt0, auxCapDualObj_def, auxCapDualObj_def,
    MECNetwork.uavCompPower_def, MECNetwork.uavCompPower_def]
  dsimp [net, mult]; norm_num

end Papers.arxiv_1902_03158
