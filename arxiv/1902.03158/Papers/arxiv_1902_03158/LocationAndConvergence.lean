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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_1902_03158.ComputingCapacity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact

/-!
# Optimal UAV Location Planning and Iterative Algorithm Convergence

This module formalizes UAV 3D location and antenna beamwidth planning (Problems (48)–(49)),
per-UAV decoupling, exact first and second partial derivatives and positive semidefinite Hessian
quadratic form of the 2D horizontal distance function (Appendix D), fixed-beamwidth convexity
(Lemma 2) and compact-domain minimizer existence, 1D beamwidth grid-search optimality
(Algorithm 2), and outer alternating convergence (Algorithm 3, Theorem 3, Appendix E Eq. (E.1))
from Zhaohui Yang, Cunhua Pan, Kezhi Wang, and Mohammad Shikh-Bahaei, *"Energy Efficient Resource
Allocation in UAV-Enabled Mobile Edge Computing Networks"* (`arXiv:1902.03158v2`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_1902_03158.MECNetwork.problem43Obj`, `MECNetwork.IsProblem43Feasible`,
  `MECNetwork.uavLocSubproblemObj`, `MECNetwork.uavLocFeasibleSet`: Location planning objective
  and feasibility for Problems (48)–(49) (legacy suffixes `43`, `44`), sum-power decomposition,
  and decoupled per-UAV subproblems.
- `Papers.arxiv_1902_03158.horizDistFun`, `deriv_deriv_horizDistFun_xx`,
  `deriv_deriv_horizDistFun_yy`, `deriv_deriv_horizDistFun_xy`, `horizDistHessianQuadForm`,
  `horizDistHessianQuadForm_eq_and_nonneg`, `appendixD_hessian_diag_swap_counterexample`,
  `convexOn_univ_horizDistFun`: Partial derivatives, PSD Hessian, counterexample, and convexity.
- `Papers.arxiv_1902_03158.MECNetwork.lemma2_location_subproblem_convex_of_f_gt`,
  `MECNetwork.problem43_optimal_iff_forall_uav_subproblem44_optimal`,
  `MECNetwork.exists_isMinOn_uavLocSubproblemObj`, `MECNetwork.alg2BeamwidthGrid`,
  `MECNetwork.alg2_grid_search_optimal`, `MECNetwork.alg2_exists_grid_optimal`: Fixed-beamwidth
  convexity (Lemma 2), compact minimizer existence, and 1D beamwidth grid search (Algorithm 2).
- `Papers.arxiv_1902_03158.MECNetwork.alg3ObjSeq`, `MECNetwork.IsAlg3UpdateStep`,
  `MECNetwork.IsProblem22Feasible.isProblem34Feasible`,
  `MECNetwork.isAlg3UpdateStep_of_subproblem_opt`, `MECNetwork.theorem3_alg3_converges`,
  `MECNetwork.theorem3_alg3_converges_of_subproblem_opt`: Subproblem-optimality descent
  verification wired to `MECNetwork.problem34Obj` (Problem (39)) and monotone convergence
  (Theorem 3).

## Source correspondence

- Section III-D, Problems (48)–(49), Lemma 2, Algorithm 2 (lines 805–855) and Appendix D
  (lines 1441–1468): `MECNetwork.problem43Obj`,
  `MECNetwork.IsProblem43Feasible`, `MECNetwork.sum_optimalTransmitPower_eq_problem43Obj`,
  `MECNetwork.sumPowerObj_optimalTransmitPower_eq_problem43Obj_add`, `horizDistFun`,
  `deriv_horizDistFun_x`, `deriv_horizDistFun_y`, `deriv_deriv_horizDistFun_xx`,
  `deriv_deriv_horizDistFun_yy`, `deriv_deriv_horizDistFun_xy`, `horizDistHessianQuadForm`,
  `horizDistHessianQuadForm_eq_and_nonneg`, `appendixD_hessian_diag_swap_counterexample`,
  `convexOn_univ_horizDistFun`, `MECNetwork.uavLocSubproblemObj`, `MECNetwork.uavLocFeasibleSet`,
  `MECNetwork.lemma2_convex_uavLocFeasibleSet`, `MECNetwork.lemma2_convexOn_uavLocSubproblemObj`,
  `MECNetwork.lemma2_location_subproblem_convex`,
  `MECNetwork.lemma2_location_subproblem_convex_of_f_gt`,
  `MECNetwork.problem43_optimal_iff_forall_uav_subproblem44_optimal`,
  `MECNetwork.exists_isMinOn_uavLocSubproblemObj`, `MECNetwork.alg2BeamwidthGrid`,
  `MECNetwork.alg2_grid_search_optimal`, `MECNetwork.alg2_exists_grid_optimal`.
- Section III-E, Algorithm 3, Theorem 3 (lines 876–914) and Appendix E, Eq. (E.1)
  (lines 1606–1641): `MECNetwork.alg3ObjSeq`,
  `MECNetwork.IsAlg3UpdateStep`, `MECNetwork.IsProblem22Feasible.isProblem34Feasible`,
  `MECNetwork.isAlg3UpdateStep_of_subproblem_opt`, `MECNetwork.alg3ObjSeq_succ_le`,
  `MECNetwork.antitone_alg3ObjSeq`, `MECNetwork.bddBelow_range_alg3ObjSeq`,
  `MECNetwork.theorem3_alg3_converges`, `MECNetwork.theorem3_alg3_converges_of_feasible`,
  `MECNetwork.theorem3_alg3_converges_of_subproblem_opt`.

## Formalization notes

- Appendix D (lines 1456–1465 of `arXiv:1902.03158v2`): In the displayed $2 \times 2$ Hessian of
  $\zeta(X_j, Y_j) = \sqrt{(X_j - x_i)^2 + (Y_j - y_i)^2}$ for $(X_j, Y_j) \ne (x_i, y_i)$, the
  diagonal numerators $(X_j - x_i)^2$ and $(Y_j - y_i)^2$ are transposed relative to the true
  $\partial^2 \zeta / \partial X_j^2 = (Y_j - y_i)^2 / r^3$ and
  $\partial^2 \zeta / \partial Y_j^2 = (X_j - x_i)^2 / r^3$ (`deriv_deriv_horizDistFun_xx`,
  `deriv_deriv_horizDistFun_yy`, `appendixD_hessian_diag_swap_counterexample`). The true Hessian
  equals $r^{-3} (Y_j - y_i, -(X_j - x_i))^T (Y_j - y_i, -(X_j - x_i)) \succeq 0$
  (`horizDistHessianQuadForm_eq_and_nonneg`), so positive semidefiniteness and Lemma 2 hold.
- Section III-D, Problem (48) (lines 807–816) and Section III-E, Theorem 3 (lines 879–913):
  Problem (48) omits the UE max-power constraint (24g) ($p_{ij}^* \le P_{i,\max}^{\mathrm{ue}}$),
  so solving Problem (48) alone can exit Problem (24) feasibility (repairable by retaining the
  convex quadratic ball constraint (24g)), and Algorithm 3 Step 5 uses Algorithm 1's relaxed
  log-surrogate. `MECNetwork.theorem3_alg3_converges_of_subproblem_opt` accordingly proves
  objective-value convergence under explicit step-feasibility/descent hypotheses (`hA_feas`,
  `hA_opt`) matching Appendix E Eq. (E.1).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1902_03158

variable {N M : ℕ}

/-! ### Optimal UAV Location Planning and Per-UAV Decoupling -/

/-- Joint UAV location and beamwidth planning objective
$\sum_{j=1}^M \sum_{i \in \mathcal{N}_j} L_{ij} (H_j^2 + (X_j - x_i)^2 + (Y_j - y_i)^2) \theta_j^2$
under fixed user association $\pmb A$ and computing capacity allocation $\pmb F$. -/
noncomputable def MECNetwork.problem43Obj (net : MECNetwork N M) (A : UserAssociation N M)
    (F : ComputingAllocation N M) (Z : UAVPlacement M) : ℝ :=
  ∑ j : Fin M, ∑ i ∈ A.assocSet j,
    net.locationFactorL F i j * (Z.H j ^ 2 + net.horizDistSq Z i j) * Z.θ j ^ 2
theorem MECNetwork.problem43Obj_def (net : MECNetwork N M) (A : UserAssociation N M)
    (F : ComputingAllocation N M) (Z : UAVPlacement M) :
    net.problem43Obj A F Z = ∑ j : Fin M, ∑ i ∈ A.assocSet j,
      net.locationFactorL F i j * (Z.H j ^ 2 + net.horizDistSq Z i j) * Z.θ j ^ 2 := by rfl

/-- Feasibility predicate for joint UAV location and beamwidth planning: every associated UE lies
within UAV $j$'s coverage cone and all altitudes and half-beamwidths lie in their box bounds. -/
def MECNetwork.IsProblem43Feasible (net : MECNetwork N M) (A : UserAssociation N M)
    (Z : UAVPlacement M) : Prop :=
  (∀ j : Fin M, ∀ i ∈ A.assocSet j, net.horizDist Z i j ≤ Z.H j * Real.tan (Z.θ j)) ∧
    Z.InBounds net
theorem MECNetwork.isProblem43Feasible_def (net : MECNetwork N M) (A : UserAssociation N M)
    (Z : UAVPlacement M) : net.IsProblem43Feasible A Z =
      ((∀ j : Fin M, ∀ i ∈ A.assocSet j, net.horizDist Z i j ≤ Z.H j * Real.tan (Z.θ j)) ∧
        Z.InBounds net) := by rfl
@[simp] theorem MECNetwork.isProblem43Feasible_iff (net : MECNetwork N M)
    (A : UserAssociation N M) (Z : UAVPlacement M) : net.IsProblem43Feasible A Z ↔
      (∀ j : Fin M, ∀ i ∈ A.assocSet j, net.horizDist Z i j ≤ Z.H j * Real.tan (Z.θ j)) ∧
        Z.InBounds net := by rfl

/-- Every jointly feasible allocation satisfies the location planning feasibility constraints. -/
theorem MECNetwork.IsProblem22Feasible.isProblem43Feasible {net : MECNetwork N M}
    {A : UserAssociation N M} {F : ComputingAllocation N M} {P : PowerAllocation N M}
    {Z : UAVPlacement M} (hfeas : net.IsProblem22Feasible A F P Z) :
    net.IsProblem43Feasible A Z := by
  refine ⟨fun j i hi ↦ ?_, hfeas.placement_bounds⟩
  have hcov := hfeas.coverage_le i j; rwa [(A.mem_assocSet j i).mp hi, one_mul] at hcov

/-- Under binary user association and optimal uplink transmission power, total uplink transmission
power across all UEs and UAVs equals `problem43Obj`. -/
theorem MECNetwork.sum_optimalTransmitPower_eq_problem43Obj (net : MECNetwork N M)
    {A : UserAssociation N M} (hbin : A.IsBinary) (F : ComputingAllocation N M)
    (Z : UAVPlacement M) :
    (∑ i : Fin N, ∑ j : Fin M, A.a i j * net.optimalTransmitPower F Z i j) =
      net.problem43Obj A F Z := by
  rw [Finset.sum_comm, MECNetwork.problem43Obj_def]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [A.sum_a_mul_eq_sum_assocSet hbin j]
  exact Finset.sum_congr rfl (fun i _ ↦ by rw [MECNetwork.optimalTransmitPower_def]; ring)

/-- Under binary user association and optimal uplink transmission power, `sumPowerObj` decomposes
into $W_1$ times `problem43Obj` plus local UE and UAV power terms independent of $\pmb Z$. -/
theorem MECNetwork.sumPowerObj_optimalTransmitPower_eq_problem43Obj_add (net : MECNetwork N M)
    {A : UserAssociation N M} (hbin : A.IsBinary) (F : ComputingAllocation N M)
    (Z : UAVPlacement M) :
    net.sumPowerObj A F (net.optimalTransmitPower F Z) Z =
      net.W1 * net.problem43Obj A F Z +
        net.W1 * (∑ i : Fin N, A.a0 i * net.localExecPower i (F.f0 i)) +
        net.W2 * (∑ j : Fin M, net.uavTotalPower A F j) := by
  rw [MECNetwork.sumPowerObj_def, net.sum_optimalTransmitPower_eq_problem43Obj hbin F Z]

/-- Decoupled per-UAV location subproblem objective
$\sum_{i \in \mathcal{N}_j} L_{ij} (H_j^2 + (X_j - x_i)^2 + (Y_j - y_i)^2) \theta_j^2$ for UAV $j$
at 3D coordinate triple $z = (X_j, Y_j, H_j)$ and half-beamwidth $\theta_j$. -/
noncomputable def MECNetwork.uavLocSubproblemObj (net : MECNetwork N M) (A : UserAssociation N M)
    (F : ComputingAllocation N M) (j : Fin M) (θ_j : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  ∑ i ∈ A.assocSet j, net.locationFactorL F i j *
    (z.2.2 ^ 2 + ((z.1 - net.x i) ^ 2 + (z.2.1 - net.y i) ^ 2)) * θ_j ^ 2
theorem MECNetwork.uavLocSubproblemObj_def (net : MECNetwork N M) (A : UserAssociation N M)
    (F : ComputingAllocation N M) (j : Fin M) (θ_j : ℝ) (z : ℝ × ℝ × ℝ) :
    net.uavLocSubproblemObj A F j θ_j z = ∑ i ∈ A.assocSet j, net.locationFactorL F i j *
      (z.2.2 ^ 2 + ((z.1 - net.x i) ^ 2 + (z.2.1 - net.y i) ^ 2)) * θ_j ^ 2 := by rfl

/-- Feasible 3D location set for UAV $j$ with fixed half-beamwidth $\theta_j$. -/
def MECNetwork.uavLocFeasibleSet (net : MECNetwork N M) (A : UserAssociation N M) (j : Fin M)
    (θ_j : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {z | (∀ i ∈ A.assocSet j,
        Real.sqrt ((z.1 - net.x i) ^ 2 + (z.2.1 - net.y i) ^ 2) ≤ z.2.2 * Real.tan θ_j) ∧
      net.hMin j ≤ z.2.2 ∧ z.2.2 ≤ net.hMax j}
theorem MECNetwork.uavLocFeasibleSet_def (net : MECNetwork N M) (A : UserAssociation N M)
    (j : Fin M) (θ_j : ℝ) : net.uavLocFeasibleSet A j θ_j =
      {z | (∀ i ∈ A.assocSet j, Real.sqrt ((z.1 - net.x i) ^ 2 + (z.2.1 - net.y i) ^ 2) ≤
            z.2.2 * Real.tan θ_j) ∧ net.hMin j ≤ z.2.2 ∧ z.2.2 ≤ net.hMax j} := by rfl
@[simp] theorem MECNetwork.mem_uavLocFeasibleSet (net : MECNetwork N M) (A : UserAssociation N M)
    (j : Fin M) (θ_j : ℝ) (z : ℝ × ℝ × ℝ) : z ∈ net.uavLocFeasibleSet A j θ_j ↔
      (∀ i ∈ A.assocSet j,
        Real.sqrt ((z.1 - net.x i) ^ 2 + (z.2.1 - net.y i) ^ 2) ≤ z.2.2 * Real.tan θ_j) ∧
      net.hMin j ≤ z.2.2 ∧ z.2.2 ≤ net.hMax j := by rfl

/-- `problem43Obj` equals the sum over all UAVs of `uavLocSubproblemObj`. -/
theorem MECNetwork.problem43Obj_eq_sum_uavLocSubproblemObj (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (Z : UAVPlacement M) :
    net.problem43Obj A F Z =
      ∑ j : Fin M, net.uavLocSubproblemObj A F j (Z.θ j) (Z.X j, Z.Y j, Z.H j) := by
  simp only [MECNetwork.problem43Obj_def, MECNetwork.uavLocSubproblemObj_def,
    MECNetwork.horizDistSq_def]

/-- Joint location feasibility holds iff each UAV's 3D coordinates lie in `uavLocFeasibleSet` and
each half-beamwidth lies in $[\theta_j^{\min}, \theta_j^{\max}]$. -/
theorem MECNetwork.isProblem43Feasible_iff_forall_uavLocFeasibleSet (net : MECNetwork N M)
    (A : UserAssociation N M) (Z : UAVPlacement M) :
    net.IsProblem43Feasible A Z ↔
      ∀ j : Fin M, (Z.X j, Z.Y j, Z.H j) ∈ net.uavLocFeasibleSet A j (Z.θ j) ∧
        (net.θMin j ≤ Z.θ j ∧ Z.θ j ≤ net.θMax j) := by
  rw [MECNetwork.isProblem43Feasible_iff, UAVPlacement.inBounds_iff]
  simp only [MECNetwork.mem_uavLocFeasibleSet, MECNetwork.horizDist_def,
    MECNetwork.horizDistSq_def]
  exact ⟨fun ⟨hcov, hH, hθ⟩ j ↦ ⟨⟨hcov j, hH j⟩, hθ j⟩,
    fun h ↦ ⟨fun j ↦ (h j).1.1, ⟨fun j ↦ (h j).1.2, fun j ↦ (h j).2⟩⟩⟩

/-! ### Exact Partial Derivatives and Hessian of 2D Horizontal Distance -/

/-- Horizontal Euclidean distance $\zeta(X, Y) = \sqrt{(X - x_i)^2 + (Y - y_i)^2}$. -/
noncomputable def horizDistFun (x_i y_i : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - x_i) ^ 2 + (p.2 - y_i) ^ 2)
theorem horizDistFun_def (x_i y_i : ℝ) (p : ℝ × ℝ) :
    horizDistFun x_i y_i p = Real.sqrt ((p.1 - x_i) ^ 2 + (p.2 - y_i) ^ 2) := by rfl
@[simp] theorem horizDistFun_apply (x_i y_i X Y : ℝ) :
    horizDistFun x_i y_i (X, Y) = Real.sqrt ((X - x_i) ^ 2 + (Y - y_i) ^ 2) := by rfl

private theorem rpow_three_halves_eq_mul_sqrt {rSq : ℝ} (hr : 0 < rSq) :
    rSq ^ ((3 : ℝ) / 2) = rSq * Real.sqrt rSq := by
  rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hr, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

private theorem hasDerivAt_horizDistFun_x (x_i y_i X Y : ℝ)
    (hr : (X - x_i) ^ 2 + (Y - y_i) ^ 2 ≠ 0) :
    HasDerivAt (fun X' ↦ horizDistFun x_i y_i (X', Y))
      ((X - x_i) / Real.sqrt ((X - x_i) ^ 2 + (Y - y_i) ^ 2)) X := by
  have hsq : HasDerivAt (fun X' : ℝ ↦ (X' - x_i) ^ 2) (2 * (X - x_i)) X := by
    simpa using ((hasDerivAt_id X).sub_const x_i).fun_pow 2
  have hval : (2 * (X - x_i)) / (2 * Real.sqrt ((X - x_i) ^ 2 + (Y - y_i) ^ 2)) =
      (X - x_i) / Real.sqrt ((X - x_i) ^ 2 + (Y - y_i) ^ 2) :=
    mul_div_mul_left (X - x_i) _ two_ne_zero
  simpa only [horizDistFun_apply, hval] using (hsq.add_const ((Y - y_i) ^ 2)).sqrt hr

private theorem hasDerivAt_horizDistFun_y (x_i y_i X Y : ℝ)
    (hr : (X - x_i) ^ 2 + (Y - y_i) ^ 2 ≠ 0) :
    HasDerivAt (fun Y' ↦ horizDistFun x_i y_i (X, Y'))
      ((Y - y_i) / Real.sqrt ((X - x_i) ^ 2 + (Y - y_i) ^ 2)) Y := by
  have h1 := hasDerivAt_horizDistFun_x y_i x_i Y X (by rwa [add_comm])
  have heq : (fun Y' ↦ horizDistFun y_i x_i (Y', X)) =
      (fun Y' ↦ horizDistFun x_i y_i (X, Y')) := by ext Y'; simp only [horizDistFun_apply, add_comm]
  rwa [heq, add_comm ((Y - y_i) ^ 2)] at h1

/-- First partial derivative $\partial \zeta / \partial X$ away from $(x_i, y_i)$. -/
theorem deriv_horizDistFun_x (x_i y_i X Y : ℝ) (hr : (X - x_i) ^ 2 + (Y - y_i) ^ 2 ≠ 0) :
    deriv (fun X' ↦ horizDistFun x_i y_i (X', Y)) X =
      (X - x_i) / Real.sqrt ((X - x_i) ^ 2 + (Y - y_i) ^ 2) :=
  (hasDerivAt_horizDistFun_x x_i y_i X Y hr).deriv

/-- First partial derivative $\partial \zeta / \partial Y$ away from $(x_i, y_i)$. -/
theorem deriv_horizDistFun_y (x_i y_i X Y : ℝ) (hr : (X - x_i) ^ 2 + (Y - y_i) ^ 2 ≠ 0) :
    deriv (fun Y' ↦ horizDistFun x_i y_i (X, Y')) Y =
      (Y - y_i) / Real.sqrt ((X - x_i) ^ 2 + (Y - y_i) ^ 2) :=
  (hasDerivAt_horizDistFun_y x_i y_i X Y hr).deriv

/-- Exact second partial derivative $\partial^2 \zeta / \partial X^2 = (Y - y_i)^2 / r^{3/2}$ away
from $(x_i, y_i)$, where $r = (X - x_i)^2 + (Y - y_i)^2$. -/
theorem deriv_deriv_horizDistFun_xx (x_i y_i X Y : ℝ) (hr : (X - x_i) ^ 2 + (Y - y_i) ^ 2 ≠ 0) :
    deriv (fun X' ↦ deriv (fun X'' ↦ horizDistFun x_i y_i (X'', Y)) X') X =
      (Y - y_i) ^ 2 / ((X - x_i) ^ 2 + (Y - y_i) ^ 2) ^ ((3 : ℝ) / 2) := by
  have hr_pos : 0 < (X - x_i) ^ 2 + (Y - y_i) ^ 2 := lt_of_le_of_ne (by positivity) hr.symm
  have hsqrt_ne : Real.sqrt ((X - x_i) ^ 2 + (Y - y_i) ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hr_pos)
  have hcont : Continuous (fun X' : ℝ ↦ (X' - x_i) ^ 2 + (Y - y_i) ^ 2) := by fun_prop
  have heq : (fun X' ↦ deriv (fun X'' ↦ horizDistFun x_i y_i (X'', Y)) X') =ᶠ[nhds X]
      (fun X' ↦ (X' - x_i) / Real.sqrt ((X' - x_i) ^ 2 + (Y - y_i) ^ 2)) :=
    Filter.mem_of_superset ((isOpen_ne.preimage hcont).mem_nhds hr) fun X' hX' ↦
      deriv_horizDistFun_x x_i y_i X' Y hX'
  have hnum : HasDerivAt (fun X' : ℝ ↦ X' - x_i) 1 X := (hasDerivAt_id X).sub_const x_i
  have hden : HasDerivAt (fun X' : ℝ ↦ Real.sqrt ((X' - x_i) ^ 2 + (Y - y_i) ^ 2))
      ((X - x_i) / Real.sqrt ((X - x_i) ^ 2 + (Y - y_i) ^ 2)) X := by
    simpa only [horizDistFun_apply] using hasDerivAt_horizDistFun_x x_i y_i X Y hr
  rw [((hnum.fun_div hden hsqrt_ne).congr_of_eventuallyEq heq).deriv,
    rpow_three_halves_eq_mul_sqrt hr_pos, Real.sq_sqrt (le_of_lt hr_pos)]
  field_simp [hsqrt_ne, ne_of_gt hr_pos]; nlinarith [Real.sq_sqrt (le_of_lt hr_pos)]

/-- Exact second partial derivative $\partial^2 \zeta / \partial Y^2 = (X - x_i)^2 / r^{3/2}$ away
from $(x_i, y_i)$, where $r = (X - x_i)^2 + (Y - y_i)^2$. -/
theorem deriv_deriv_horizDistFun_yy (x_i y_i X Y : ℝ) (hr : (X - x_i) ^ 2 + (Y - y_i) ^ 2 ≠ 0) :
    deriv (fun Y' ↦ deriv (fun Y'' ↦ horizDistFun x_i y_i (X, Y'')) Y') Y =
      (X - x_i) ^ 2 / ((X - x_i) ^ 2 + (Y - y_i) ^ 2) ^ ((3 : ℝ) / 2) := by
  have h1 := deriv_deriv_horizDistFun_xx y_i x_i Y X (by rwa [add_comm])
  have heq : (fun Y' ↦ deriv (fun Y'' ↦ horizDistFun x_i y_i (X, Y'')) Y') =
      (fun Y' ↦ deriv (fun Y'' ↦ horizDistFun y_i x_i (Y'', X)) Y') := by
    ext Y'; congr 1; ext Y''; simp only [horizDistFun_apply, add_comm]
  rw [heq, h1, add_comm ((Y - y_i) ^ 2)]

/-- Exact mixed second partial derivative
$\partial^2 \zeta / \partial X \partial Y = -(X - x_i)(Y - y_i) / r^{3/2}$ away from
$(x_i, y_i)$. -/
theorem deriv_deriv_horizDistFun_xy (x_i y_i X Y : ℝ) (hr : (X - x_i) ^ 2 + (Y - y_i) ^ 2 ≠ 0) :
    deriv (fun Y' ↦ deriv (fun X' ↦ horizDistFun x_i y_i (X', Y')) X) Y =
      -((X - x_i) * (Y - y_i)) / ((X - x_i) ^ 2 + (Y - y_i) ^ 2) ^ ((3 : ℝ) / 2) := by
  have hr_pos : 0 < (X - x_i) ^ 2 + (Y - y_i) ^ 2 := lt_of_le_of_ne (by positivity) hr.symm
  have hsqrt_ne : Real.sqrt ((X - x_i) ^ 2 + (Y - y_i) ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hr_pos)
  have hcont : Continuous (fun Y' : ℝ ↦ (X - x_i) ^ 2 + (Y' - y_i) ^ 2) := by fun_prop
  have heq : (fun Y' ↦ deriv (fun X' ↦ horizDistFun x_i y_i (X', Y')) X) =ᶠ[nhds Y]
      (fun Y' ↦ (X - x_i) / Real.sqrt ((X - x_i) ^ 2 + (Y' - y_i) ^ 2)) :=
    Filter.mem_of_superset ((isOpen_ne.preimage hcont).mem_nhds hr) fun Y' hY' ↦
      deriv_horizDistFun_x x_i y_i X Y' hY'
  have hnum : HasDerivAt (fun _ : ℝ ↦ X - x_i) 0 Y := hasDerivAt_const Y (X - x_i)
  have hden : HasDerivAt (fun Y' : ℝ ↦ Real.sqrt ((X - x_i) ^ 2 + (Y' - y_i) ^ 2))
      ((Y - y_i) / Real.sqrt ((X - x_i) ^ 2 + (Y - y_i) ^ 2)) Y := by
    simpa only [horizDistFun_apply] using hasDerivAt_horizDistFun_y x_i y_i X Y hr
  rw [((hnum.fun_div hden hsqrt_ne).congr_of_eventuallyEq heq).deriv,
    rpow_three_halves_eq_mul_sqrt hr_pos, Real.sq_sqrt (le_of_lt hr_pos)]
  field_simp [hsqrt_ne, ne_of_gt hr_pos]; nlinarith [Real.sq_sqrt (le_of_lt hr_pos)]

/-- Quadratic form $u^2 \zeta_{XX} + 2 u v \zeta_{XY} + v^2 \zeta_{YY}$ associated with the exact
second partial derivatives of `horizDistFun`. -/
noncomputable def horizDistHessianQuadForm (x_i y_i X Y u v : ℝ) : ℝ :=
  u ^ 2 * deriv (fun X' ↦ deriv (fun X'' ↦ horizDistFun x_i y_i (X'', Y)) X') X +
    2 * u * v * deriv (fun Y' ↦ deriv (fun X' ↦ horizDistFun x_i y_i (X', Y')) X) Y +
    v ^ 2 * deriv (fun Y' ↦ deriv (fun Y'' ↦ horizDistFun x_i y_i (X, Y'')) Y') Y
theorem horizDistHessianQuadForm_def (x_i y_i X Y u v : ℝ) :
    horizDistHessianQuadForm x_i y_i X Y u v =
      u ^ 2 * deriv (fun X' ↦ deriv (fun X'' ↦ horizDistFun x_i y_i (X'', Y)) X') X +
        2 * u * v * deriv (fun Y' ↦ deriv (fun X' ↦ horizDistFun x_i y_i (X', Y')) X) Y +
        v ^ 2 * deriv (fun Y' ↦ deriv (fun Y'' ↦ horizDistFun x_i y_i (X, Y'')) Y') Y := by rfl

/-- Away from $(x_i, y_i)$, `horizDistHessianQuadForm` equals the non-negative rank-one square
$((Y - y_i) u - (X - x_i) v)^2 / ((X - x_i)^2 + (Y - y_i)^2)^{3/2} \ge 0$. -/
theorem horizDistHessianQuadForm_eq_and_nonneg (x_i y_i X Y u v : ℝ)
    (hr : 0 < (X - x_i) ^ 2 + (Y - y_i) ^ 2) :
    horizDistHessianQuadForm x_i y_i X Y u v =
      ((Y - y_i) * u - (X - x_i) * v) ^ 2 / ((X - x_i) ^ 2 + (Y - y_i) ^ 2) ^ ((3 : ℝ) / 2) ∧
    0 ≤ horizDistHessianQuadForm x_i y_i X Y u v := by
  have hr_ne : (X - x_i) ^ 2 + (Y - y_i) ^ 2 ≠ 0 := ne_of_gt hr
  have hden_pos : 0 < ((X - x_i) ^ 2 + (Y - y_i) ^ 2) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hr _
  have heq : horizDistHessianQuadForm x_i y_i X Y u v =
      ((Y - y_i) * u - (X - x_i) * v) ^ 2 / ((X - x_i) ^ 2 + (Y - y_i) ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [horizDistHessianQuadForm_def, deriv_deriv_horizDistFun_xx x_i y_i X Y hr_ne,
      deriv_deriv_horizDistFun_xy x_i y_i X Y hr_ne,
      deriv_deriv_horizDistFun_yy x_i y_i X Y hr_ne]
    field_simp [ne_of_gt hden_pos]; ring
  exact ⟨heq, heq ▸ div_nonneg (sq_nonneg _) (le_of_lt hden_pos)⟩

/-- Counterexample witnessing transposed diagonal numerators in the Hessian of `horizDistFun`: on
a well-formed $1$-UE, $1$-UAV network admitting a jointly feasible offloading tuple at
$(x_0 + 1, y_0)$, the true $\partial^2 \zeta / \partial X^2$ is $0$ whereas $(X - x_0)^2 / r^3 =
1 \ne 0$, and symmetrically at $(x_0, y_0 + 1)$ for $\partial^2 \zeta / \partial Y^2$. -/
theorem appendixD_hessian_diag_swap_counterexample :
    ∃ (net : MECNetwork 1 1) (A : UserAssociation 1 1)
      (F : ComputingAllocation 1 1) (P : PowerAllocation 1 1) (Z : UAVPlacement 1),
      net.IsWellFormed ∧ net.IsProblem22Feasible A F P Z ∧
      Z.X 0 = net.x 0 + 1 ∧ Z.Y 0 = net.y 0 ∧
      0 < (Z.X 0 - net.x 0) ^ 2 + (Z.Y 0 - net.y 0) ^ 2 ∧
      deriv (fun X' ↦ deriv (fun X'' ↦ horizDistFun (net.x 0) (net.y 0) (X'', Z.Y 0)) X')
        (Z.X 0) = 0 ∧
      (Z.X 0 - net.x 0) ^ 2 /
        ((Z.X 0 - net.x 0) ^ 2 + (Z.Y 0 - net.y 0) ^ 2) ^ ((3 : ℝ) / 2) = 1 ∧
      deriv (fun Y' ↦ deriv (fun Y'' ↦ horizDistFun (net.x 0) (net.y 0) (net.x 0, Y'')) Y')
        (net.y 0 + 1) = 0 ∧
      ((net.y 0 + 1) - net.y 0) ^ 2 /
        ((net.x 0 - net.x 0) ^ 2 + ((net.y 0 + 1) - net.y 0) ^ 2) ^ ((3 : ℝ) / 2) = 1 := by
  let net : MECNetwork 1 1 :=
    { F := fun _ ↦ (10 : ℝ) ^ 7, D := fun _ ↦ (10 : ℝ) ^ 5, T := 1
      fUeMax := fun _ ↦ (10 : ℝ) ^ 8, κ := fun _ ↦ (10 : ℝ) ^ (-28 : ℤ), ν := fun _ ↦ 3
      pUeMax := fun _ ↦ 5 / 100, s := fun _ ↦ (10 : ℝ) ^ (-28 : ℤ), w := fun _ ↦ 3
      fUavMax := fun _ ↦ (10 : ℝ) ^ 9, x := fun _ ↦ 0, y := fun _ ↦ 0
      G0 := 22846 / 10000, g0 := 142 / (10 : ℝ) ^ 6, σSq := (10 : ℝ) ^ (-14 : ℤ)
      B := (10 : ℝ) ^ 6, U := fun _ ↦ 30, W1 := 10, W2 := 1
      Q := fun _ ↦ 100, pUavMax := fun _ ↦ 110, hMin := fun _ ↦ 10, hMax := fun _ ↦ 50
      θMin := fun _ ↦ Real.pi / 6, θMax := fun _ ↦ Real.pi / 3 }
  let A : UserAssociation 1 1 := { a0 := fun _ ↦ 0, a := fun _ _ ↦ 1 }
  let F : ComputingAllocation 1 1 := { f0 := fun _ ↦ 0, f := fun _ _ ↦ 2 * (10 : ℝ) ^ 7 }
  let P : PowerAllocation 1 1 := fun _ _ ↦ 5 / 100
  let Z : UAVPlacement 1 :=
    { X := fun _ ↦ 1, Y := fun _ ↦ 0, H := fun _ ↦ 10, θ := fun _ ↦ Real.pi / 4 }
  have hdist : net.horizDist Z 0 0 = 1 := by
    rw [MECNetwork.horizDist_def, MECNetwork.horizDistSq_def]; dsimp [net, Z]; norm_num
  have hfeas : net.IsProblem22Feasible A F P Z := by
    refine
      { binary := ⟨fun _ ↦ Or.inl rfl, fun _ _ ↦ Or.inr rfl⟩, exclusive := fun _ ↦ by simp [A]
        uav_power_le := fun _ ↦ by
          simp only [MECNetwork.uavTotalPower_def, MECNetwork.uavCompPower_def,
            uavTotalCapacity_def, Fin.sum_univ_one, l0Norm_def, net, A, F]; norm_num
        latency_le := fun i ↦ by
          rcases Subsingleton.elim i 0 with rfl
          rw [show net.combinedLatency A F P Z 0 = net.uavTaskLatency F P Z 0 0 by
            simp [MECNetwork.combinedLatency_def, A], MECNetwork.uavTaskLatency_def]
          have hsq : net.horizDistSq Z 0 0 = 1 := by
            simp only [MECNetwork.horizDistSq_def, net, Z]; norm_num
          have hrate : (10 : ℝ) ^ 6 ≤ net.offloadRate Z P 0 0 := by
            rw [MECNetwork.offloadRate_def, hsq]; simp only [MECNetwork.alphaParam_def, net, P, Z]
            have hden_pos : 0 < (Real.pi / 4) ^ 2 * (10 ^ 2 + (1 : ℝ)) := by positivity
            have hden_le : (Real.pi / 4) ^ 2 * (10 ^ 2 + (1 : ℝ)) ≤ 101 := by
              nlinarith [Real.pi_pos, Real.pi_le_four]
            have hsnr : 1 ≤ 142 / 10 ^ 6 * (22846 / 10000) / 10 ^ (-14 : ℤ) * (5 / 100) /
                ((Real.pi / 4) ^ 2 * (10 ^ 2 + 1)) := by rw [one_le_div hden_pos]; linarith
            have hlog : 1 ≤ Real.logb 2 (1 + 142 / 10 ^ 6 * (22846 / 10000) / 10 ^ (-14 : ℤ) *
                (5 / 100) / ((Real.pi / 4) ^ 2 * (10 ^ 2 + 1))) := by
              rw [Real.logb, one_le_div (Real.log_pos (by norm_num))]
              exact Real.log_le_log (by norm_num) (by linarith)
            linarith
          have hdiv : net.D 0 / net.offloadRate Z P 0 0 ≤ 1 / 10 := by
            change (10 : ℝ) ^ 5 / net.offloadRate Z P 0 0 ≤ 1 / 10
            exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hrate).trans (by norm_num)
          have hf00 : net.F 0 / F.f 0 0 = 1 / 2 := by
            change (10 : ℝ) ^ 7 / (2 * (10 : ℝ) ^ 7) = 1 / 2; norm_num
          have hT : net.T = 1 := rfl; linarith
        coverage_le := fun i j ↦ by
          rcases Subsingleton.elim i 0 with rfl; rcases Subsingleton.elim j 0 with rfl
          have htan : Z.H 0 * Real.tan (Z.θ 0) = 10 := by simp [Z, Real.tan_pi_div_four]
          have ha : A.a 0 0 = 1 := rfl; rw [htan, ha, one_mul, hdist]; norm_num
        ue_power_le := fun _ ↦ by
          simp only [MECNetwork.uePower_def, MECNetwork.localExecPower_def, Fin.sum_univ_one,
            net, A, F, P]; norm_num
        uav_cap_le := fun _ ↦ by
          simp only [uavTotalCapacity_def, Fin.sum_univ_one, net, A, F]; norm_num
        uav_users_le := fun _ ↦ by simp only [Fin.sum_univ_one, net, A]; norm_num
        ue_cap_le := fun _ ↦ by simp only [net, F]; norm_num
        f0_nonneg := fun _ ↦ le_rfl, f0_pos_of_local := fun _ h ↦ by simp [A] at h
        f_nonneg := fun _ _ ↦ by simp [F], f_pos_of_assoc := fun _ _ _ ↦ by simp [F]
        p_nonneg := fun _ _ ↦ by simp [P]; norm_num, p_pos_of_assoc := fun _ _ _ ↦ by simp [P]
        placement_bounds := ⟨fun _ ↦ by simp only [net, Z]; norm_num,
          fun _ ↦ by simp only [net, Z]; constructor <;> linarith [Real.pi_pos]⟩ }
  refine ⟨net, A, F, P, Z, benchmarkNetwork_isWellFormed 1 1 _ _, hfeas,
    by simp [net, Z], rfl, by simp [net, Z], ?_, ?_, ?_, ?_⟩
  · rw [deriv_deriv_horizDistFun_xx (net.x 0) (net.y 0) (Z.X 0) (Z.Y 0) (by simp [net, Z])]
    simp [net, Z]
  · simp [net, Z]
  · rw [deriv_deriv_horizDistFun_yy (net.x 0) (net.y 0) (net.x 0) (net.y 0 + 1) (by simp [net])]
    simp [net]
  · simp [net]

/-! ### Convexity of Euclidean Horizontal Distance and Fixed-Beamwidth Location Subproblem -/

private theorem sqrt_add_sq_add_le (u₁ v₁ u₂ v₂ : ℝ) :
    Real.sqrt ((u₁ + u₂) ^ 2 + (v₁ + v₂) ^ 2) ≤
      Real.sqrt (u₁ ^ 2 + v₁ ^ 2) + Real.sqrt (u₂ ^ 2 + v₂ ^ 2) := by
  have h1 : 0 ≤ u₁ ^ 2 + v₁ ^ 2 := by positivity
  have h2 : 0 ≤ u₂ ^ 2 + v₂ ^ 2 := by positivity
  have hsq : (u₁ * u₂ + v₁ * v₂) ^ 2 ≤ (u₁ ^ 2 + v₁ ^ 2) * (u₂ ^ 2 + v₂ ^ 2) := by
    nlinarith [sq_nonneg (u₁ * v₂ - v₁ * u₂)]
  have hcs : u₁ * u₂ + v₁ * v₂ ≤ Real.sqrt ((u₁ ^ 2 + v₁ ^ 2) * (u₂ ^ 2 + v₂ ^ 2)) :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hsq))
  rw [Real.sqrt_le_left (by positivity)]
  calc (u₁ + u₂) ^ 2 + (v₁ + v₂) ^ 2
      = (u₁ ^ 2 + v₁ ^ 2) + (u₂ ^ 2 + v₂ ^ 2) + 2 * (u₁ * u₂ + v₁ * v₂) := by ring
    _ ≤ (u₁ ^ 2 + v₁ ^ 2) + (u₂ ^ 2 + v₂ ^ 2) +
          2 * Real.sqrt ((u₁ ^ 2 + v₁ ^ 2) * (u₂ ^ 2 + v₂ ^ 2)) := by linarith
    _ = (Real.sqrt (u₁ ^ 2 + v₁ ^ 2) + Real.sqrt (u₂ ^ 2 + v₂ ^ 2)) ^ 2 := by
        rw [ add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sqrt_mul h1 ]; ring

private theorem sqrt_mul_sq_add_mul_sq {a : ℝ} (ha : 0 ≤ a) (u v : ℝ) :
    Real.sqrt ((a * u) ^ 2 + (a * v) ^ 2) = a * Real.sqrt (u ^ 2 + v ^ 2) := by
  rw [show (a * u) ^ 2 + (a * v) ^ 2 = a ^ 2 * (u ^ 2 + v ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

private theorem convex_sub_eq {u₁ u₂ c a b : ℝ} (hab : a + b = 1) :
    a * u₁ + b * u₂ - c = a * (u₁ - c) + b * (u₂ - c) := by
  calc a * u₁ + b * u₂ - c = a * u₁ + b * u₂ - (a + b) * c := by rw [hab, one_mul]
    _ = a * (u₁ - c) + b * (u₂ - c) := by ring

/-- The 2D horizontal distance $\zeta(X, Y) = \sqrt{(X - x_i)^2 + (Y - y_i)^2}$ is convex on
$\mathbb{R} \times \mathbb{R}$. -/
theorem convexOn_univ_horizDistFun (x_i y_i : ℝ) :
    ConvexOn ℝ Set.univ (horizDistFun x_i y_i) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  simp only [horizDistFun_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, convex_sub_eq hab]
  exact (sqrt_add_sq_add_le _ _ _ _).trans_eq
    (by rw [sqrt_mul_sq_add_mul_sq ha, sqrt_mul_sq_add_mul_sq hb])

/-- For fixed half-beamwidth $\theta_j$, UAV $j$'s feasible set `uavLocFeasibleSet` is convex. -/
theorem MECNetwork.lemma2_convex_uavLocFeasibleSet (net : MECNetwork N M)
    (A : UserAssociation N M) (j : Fin M) (θ_j : ℝ) :
    Convex ℝ (net.uavLocFeasibleSet A j θ_j) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [MECNetwork.mem_uavLocFeasibleSet] at hz₁ hz₂ ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨fun i hi ↦ ?_,
    by rw [← one_mul (net.hMin j), ← hab]; nlinarith [hz₁.2.1, hz₂.2.1],
    by rw [← one_mul (net.hMax j), ← hab]; nlinarith [hz₁.2.2, hz₂.2.2]⟩
  have hconv := (convexOn_univ_horizDistFun (net.x i) (net.y i)).2
    (Set.mem_univ (z₁.1, z₁.2.1)) (Set.mem_univ (z₂.1, z₂.2.1)) ha hb hab
  simp only [horizDistFun_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hconv
  exact hconv.trans ((add_le_add (mul_le_mul_of_nonneg_left (hz₁.1 i hi) ha)
    (mul_le_mul_of_nonneg_left (hz₂.1 i hi) hb)).trans_eq (by ring))

private theorem sq_combo_le {t₁ t₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * t₁ + b * t₂) ^ 2 ≤ a * t₁ ^ 2 + b * t₂ ^ 2 := by
  have hdiff : (a * t₁ ^ 2 + b * t₂ ^ 2) - (a * t₁ + b * t₂) ^ 2 = a * b * (t₁ - t₂) ^ 2 := by
    calc (a * t₁ ^ 2 + b * t₂ ^ 2) - (a * t₁ + b * t₂) ^ 2
        = (a * t₁ ^ 2 + b * t₂ ^ 2) * (a + b) - (a * t₁ + b * t₂) ^ 2 := by rw [hab, mul_one]
      _ = a * b * (t₁ - t₂) ^ 2 := by ring
  linarith [show 0 ≤ a * b * (t₁ - t₂) ^ 2 by positivity]

/-- Under well-formed network parameters, $L_{ij} > 0$ whenever $T f_{ij} > F_i$. -/
theorem MECNetwork.locationFactorL_pos {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (F : ComputingAllocation N M) (i : Fin N) (j : Fin M) (hf : net.F i < net.T * F.f i j) :
    0 < net.locationFactorL F i j := by
  rw [MECNetwork.locationFactorL_def]
  have hf_pos : 0 < F.f i j := by
    by_contra hle; push Not at hle
    linarith [hwf.F_pos i, mul_nonpos_of_nonneg_of_nonpos (le_of_lt hwf.T_pos) hle]
  have hexp_pos : 0 < net.D i * F.f i j / (net.B * (net.T * F.f i j - net.F i)) :=
    div_pos (mul_pos (hwf.D_pos i) hf_pos) (mul_pos hwf.B_pos (sub_pos.mpr hf))
  exact mul_pos (one_div_pos.mpr (net.alphaParam_pos hwf))
    (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hexp_pos))

/-- Under well-formed network parameters, $L_{ij} \ge 0$ whenever $T f_{ij} > F_i$. -/
theorem MECNetwork.locationFactorL_nonneg {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (F : ComputingAllocation N M) (i : Fin N) (j : Fin M) (hf : net.F i < net.T * F.f i j) :
    0 ≤ net.locationFactorL F i j := le_of_lt (net.locationFactorL_pos hwf F i j hf)

/-- When $L_{ij} \ge 0$ for all $i \in \mathcal{N}_j$, `uavLocSubproblemObj` is convex on
$\mathbb{R} \times \mathbb{R} \times \mathbb{R}$. -/
theorem MECNetwork.lemma2_convexOn_uavLocSubproblemObj (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (j : Fin M) (θ_j : ℝ)
    (hL : ∀ i ∈ A.assocSet j, 0 ≤ net.locationFactorL F i j) :
    ConvexOn ℝ Set.univ (net.uavLocSubproblemObj A F j θ_j) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [MECNetwork.uavLocSubproblemObj_def, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, convex_sub_eq hab]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i hi ↦ ?_)
  have hH := sq_combo_le (t₁ := z₁.2.2) (t₂ := z₂.2.2) ha hb hab
  have hX := sq_combo_le (t₁ := z₁.1 - net.x i) (t₂ := z₂.1 - net.x i) ha hb hab
  have hY := sq_combo_le (t₁ := z₁.2.1 - net.y i) (t₂ := z₂.2.1 - net.y i) ha hb hab
  have hsum : (a * z₁.2.2 + b * z₂.2.2) ^ 2 +
      ((a * (z₁.1 - net.x i) + b * (z₂.1 - net.x i)) ^ 2 +
        (a * (z₁.2.1 - net.y i) + b * (z₂.2.1 - net.y i)) ^ 2) ≤
      a * (z₁.2.2 ^ 2 + ((z₁.1 - net.x i) ^ 2 + (z₁.2.1 - net.y i) ^ 2)) +
        b * (z₂.2.2 ^ 2 + ((z₂.1 - net.x i) ^ 2 + (z₂.2.1 - net.y i) ^ 2)) := by linarith
  linarith [mul_le_mul_of_nonneg_left hsum (mul_nonneg (hL i hi) (sq_nonneg θ_j))]

/-- With fixed half-beamwidth $\theta_j$ and $L_{ij} \ge 0$ on $\mathcal{N}_j$, UAV $j$'s 3D
location planning subproblem is convex. -/
theorem MECNetwork.lemma2_location_subproblem_convex (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (j : Fin M) (θ_j : ℝ)
    (hL : ∀ i ∈ A.assocSet j, 0 ≤ net.locationFactorL F i j) :
    Convex ℝ (net.uavLocFeasibleSet A j θ_j) ∧
      ConvexOn ℝ (net.uavLocFeasibleSet A j θ_j) (net.uavLocSubproblemObj A F j θ_j) :=
  ⟨net.lemma2_convex_uavLocFeasibleSet A j θ_j,
    (net.lemma2_convexOn_uavLocSubproblemObj A F j θ_j hL).subset
      (Set.subset_univ _) (net.lemma2_convex_uavLocFeasibleSet A j θ_j)⟩

/-- Under well-formed network parameters and $T f_{ij} > F_i$ on $\mathcal{N}_j$, UAV $j$'s
fixed-beamwidth 3D location planning subproblem is convex. -/
theorem MECNetwork.lemma2_location_subproblem_convex_of_f_gt {net : MECNetwork N M}
    (hwf : net.IsWellFormed) (A : UserAssociation N M) (F : ComputingAllocation N M)
    (j : Fin M) (θ_j : ℝ) (hf : ∀ i ∈ A.assocSet j, net.F i < net.T * F.f i j) :
    Convex ℝ (net.uavLocFeasibleSet A j θ_j) ∧
      ConvexOn ℝ (net.uavLocFeasibleSet A j θ_j) (net.uavLocSubproblemObj A F j θ_j) :=
  net.lemma2_location_subproblem_convex A F j θ_j
    (fun i hi ↦ net.locationFactorL_nonneg hwf F i j (hf i hi))

/-- Decoupling equivalence for UAV location and beamwidth planning: a feasible placement
$\pmb Z^*$ globally minimizes `problem43Obj` iff each UAV's coordinates and half-beamwidth minimize
its decoupled subproblem. -/
theorem MECNetwork.problem43_optimal_iff_forall_uav_subproblem44_optimal (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) {Zstar : UAVPlacement M}
    (hFeas : net.IsProblem43Feasible A Zstar) :
    (∀ Z : UAVPlacement M, net.IsProblem43Feasible A Z →
      net.problem43Obj A F Zstar ≤ net.problem43Obj A F Z) ↔
      ∀ j : Fin M, ∀ (z : ℝ × ℝ × ℝ) (θ_j : ℝ),
        z ∈ net.uavLocFeasibleSet A j θ_j → (net.θMin j ≤ θ_j ∧ θ_j ≤ net.θMax j) →
        net.uavLocSubproblemObj A F j (Zstar.θ j) (Zstar.X j, Zstar.Y j, Zstar.H j) ≤
          net.uavLocSubproblemObj A F j θ_j z := by
  classical
  constructor
  · intro hOpt j z θ_j hz hθ
    let Z' : UAVPlacement M :=
      { X := fun l ↦ if l = j then z.1 else Zstar.X l
        Y := fun l ↦ if l = j then z.2.1 else Zstar.Y l
        H := fun l ↦ if l = j then z.2.2 else Zstar.H l
        θ := fun l ↦ if l = j then θ_j else Zstar.θ l }
    have hFeas' : net.IsProblem43Feasible A Z' := by
      rw [net.isProblem43Feasible_iff_forall_uavLocFeasibleSet] at hFeas ⊢
      intro l; dsimp only [Z']; by_cases hlj : l = j
      · subst hlj; simp only [↓reduceIte]; exact ⟨hz, hθ⟩
      · simp only [hlj, ↓reduceIte]; exact hFeas l
    have hle := hOpt Z' hFeas'
    rw [net.problem43Obj_eq_sum_uavLocSubproblemObj,
      net.problem43Obj_eq_sum_uavLocSubproblemObj] at hle
    have hsplit1 := Finset.add_sum_erase Finset.univ
      (fun l ↦ net.uavLocSubproblemObj A F l (Zstar.θ l) (Zstar.X l, Zstar.Y l, Zstar.H l))
      (Finset.mem_univ j)
    have hsplit2 := Finset.add_sum_erase Finset.univ
      (fun l ↦ net.uavLocSubproblemObj A F l (Z'.θ l) (Z'.X l, Z'.Y l, Z'.H l))
      (Finset.mem_univ j)
    have herase : ∑ l ∈ Finset.univ.erase j,
        net.uavLocSubproblemObj A F l (Z'.θ l) (Z'.X l, Z'.Y l, Z'.H l) =
      ∑ l ∈ Finset.univ.erase j,
        net.uavLocSubproblemObj A F l (Zstar.θ l) (Zstar.X l, Zstar.Y l, Zstar.H l) :=
      Finset.sum_congr rfl (fun l hl ↦ by simp [Z', (Finset.mem_erase.mp hl).1])
    have hj' : net.uavLocSubproblemObj A F j (Z'.θ j) (Z'.X j, Z'.Y j, Z'.H j) =
        net.uavLocSubproblemObj A F j θ_j z := by simp [Z']
    linarith
  · intro hSub Z hZ
    rw [net.problem43Obj_eq_sum_uavLocSubproblemObj, net.problem43Obj_eq_sum_uavLocSubproblemObj]
    rw [net.isProblem43Feasible_iff_forall_uavLocFeasibleSet] at hZ
    exact Finset.sum_le_sum (fun j _ ↦ hSub j (Z.X j, Z.Y j, Z.H j) (Z.θ j) (hZ j).1 (hZ j).2)

/-! ### Existence of Optimal 3D Locations and One-Dimensional Beamwidth Grid Search -/

/-- The fixed-beamwidth 3D location feasible set `uavLocFeasibleSet` is closed. -/
theorem MECNetwork.isClosed_uavLocFeasibleSet (net : MECNetwork N M) (A : UserAssociation N M)
    (j : Fin M) (θ_j : ℝ) : IsClosed (net.uavLocFeasibleSet A j θ_j) := by
  have hcov : IsClosed {z : ℝ × ℝ × ℝ | ∀ i ∈ A.assocSet j,
      Real.sqrt ((z.1 - net.x i) ^ 2 + (z.2.1 - net.y i) ^ 2) ≤ z.2.2 * Real.tan θ_j} := by
    rw [show {z : ℝ × ℝ × ℝ | ∀ i ∈ A.assocSet j,
        Real.sqrt ((z.1 - net.x i) ^ 2 + (z.2.1 - net.y i) ^ 2) ≤ z.2.2 * Real.tan θ_j} =
        ⋂ i ∈ A.assocSet j, {z : ℝ × ℝ × ℝ |
          Real.sqrt ((z.1 - net.x i) ^ 2 + (z.2.1 - net.y i) ^ 2) ≤ z.2.2 * Real.tan θ_j}
      by ext z; simp]
    exact isClosed_biInter fun i _ ↦ isClosed_le (by fun_prop) (by fun_prop)
  have hH1 : IsClosed {z : ℝ × ℝ × ℝ | net.hMin j ≤ z.2.2} :=
    isClosed_le continuous_const (by fun_prop)
  have hH2 : IsClosed {z : ℝ × ℝ × ℝ | z.2.2 ≤ net.hMax j} :=
    isClosed_le (by fun_prop) continuous_const
  exact hcov.inter (hH1.inter hH2)

/-- Whenever UAV $j$ has at least one associated user, `uavLocFeasibleSet` is compact. -/
theorem MECNetwork.isCompact_uavLocFeasibleSet_of_nonempty_assocSet (net : MECNetwork N M)
    (A : UserAssociation N M) (j : Fin M) (θ_j : ℝ) (hassoc : (A.assocSet j).Nonempty) :
    IsCompact (net.uavLocFeasibleSet A j θ_j) := by
  rcases hassoc with ⟨i₀, hi₀⟩
  let R : ℝ := max |net.hMin j| |net.hMax j| * |Real.tan θ_j|
  refine (isCompact_Icc (a := net.x i₀ - R) (b := net.x i₀ + R) |>.prod
    ((isCompact_Icc (a := net.y i₀ - R) (b := net.y i₀ + R)).prod
      (isCompact_Icc (a := net.hMin j) (b := net.hMax j)))).of_isClosed_subset
    (net.isClosed_uavLocFeasibleSet A j θ_j) (fun z hz ↦ ?_)
  rw [MECNetwork.mem_uavLocFeasibleSet] at hz
  have hzH_abs : |z.2.2| ≤ max |net.hMin j| |net.hMax j| := abs_le.mpr
    ⟨by linarith [neg_abs_le (net.hMin j), le_max_left |net.hMin j| |net.hMax j|, hz.2.1],
     by linarith [le_abs_self (net.hMax j), le_max_right |net.hMin j| |net.hMax j|, hz.2.2]⟩
  have hR_bound : Real.sqrt ((z.1 - net.x i₀) ^ 2 + (z.2.1 - net.y i₀) ^ 2) ≤ R :=
    (hz.1 i₀ hi₀).trans ((le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right hzH_abs (abs_nonneg _))))
  have hx_abs : |z.1 - net.x i₀| ≤ R := (Real.sqrt_sq_eq_abs _).symm.le.trans
    ((Real.sqrt_le_sqrt (by linarith [sq_nonneg (z.2.1 - net.y i₀)])).trans hR_bound)
  have hy_abs : |z.2.1 - net.y i₀| ≤ R := (Real.sqrt_sq_eq_abs _).symm.le.trans
    ((Real.sqrt_le_sqrt (by linarith [sq_nonneg (z.1 - net.x i₀)])).trans hR_bound)
  rw [abs_le] at hx_abs hy_abs
  exact ⟨⟨by linarith, by linarith⟩, ⟨⟨by linarith, by linarith⟩, hz.2⟩⟩

/-- Existence of an optimal 3D UAV location for fixed half-beamwidth $\theta_j$. -/
theorem MECNetwork.exists_isMinOn_uavLocSubproblemObj (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (j : Fin M) (θ_j : ℝ)
    (hne : (net.uavLocFeasibleSet A j θ_j).Nonempty) :
    ∃ zStar ∈ net.uavLocFeasibleSet A j θ_j, ∀ z ∈ net.uavLocFeasibleSet A j θ_j,
      net.uavLocSubproblemObj A F j θ_j zStar ≤ net.uavLocSubproblemObj A F j θ_j z := by
  by_cases hassoc : (A.assocSet j).Nonempty
  · have hcont : Continuous (net.uavLocSubproblemObj A F j θ_j) := by
      rw [show net.uavLocSubproblemObj A F j θ_j = fun z : ℝ × ℝ × ℝ ↦ ∑ i ∈ A.assocSet j,
        net.locationFactorL F i j * (z.2.2 ^ 2 + ((z.1 - net.x i) ^ 2 + (z.2.1 - net.y i) ^ 2)) *
          θ_j ^ 2 from rfl]; fun_prop
    rcases (net.isCompact_uavLocFeasibleSet_of_nonempty_assocSet A j θ_j hassoc).exists_isMinOn
      hne hcont.continuousOn with ⟨zStar, hzStar, hmin⟩
    exact ⟨zStar, hzStar, hmin⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hassoc; rcases hne with ⟨z₀, hz₀⟩
    exact ⟨z₀, hz₀, fun z _ ↦ by simp [MECNetwork.uavLocSubproblemObj_def, hassoc]⟩

/-- Uniform 1D beamwidth search grid $\{\theta_j^{\min} + k \xi \mid k \in \{0, \dots, K\}\}$. -/
noncomputable def MECNetwork.alg2BeamwidthGrid (net : MECNetwork N M) (j : Fin M) (ξ : ℝ)
    (K : ℕ) : Finset ℝ := (Finset.range (K + 1)).image (fun k : ℕ ↦ net.θMin j + (k : ℝ) * ξ)
theorem MECNetwork.alg2BeamwidthGrid_def (net : MECNetwork N M) (j : Fin M) (ξ : ℝ) (K : ℕ) :
    net.alg2BeamwidthGrid j ξ K =
      (Finset.range (K + 1)).image (fun k : ℕ ↦ net.θMin j + (k : ℝ) * ξ) := by rfl
@[simp] theorem MECNetwork.mem_alg2BeamwidthGrid (net : MECNetwork N M) (j : Fin M) (ξ : ℝ)
    (K : ℕ) (θ : ℝ) : θ ∈ net.alg2BeamwidthGrid j ξ K ↔
      ∃ k < K + 1, net.θMin j + (k : ℝ) * ξ = θ := by simp [MECNetwork.alg2BeamwidthGrid]

/-- Optimality of 1D beamwidth grid search combined with exact fixed-beamwidth 3D minimization. -/
theorem MECNetwork.alg2_grid_search_optimal (net : MECNetwork N M) (A : UserAssociation N M)
    (F : ComputingAllocation N M) (j : Fin M) (ξ : ℝ) (K : ℕ) {zOpt : ℝ → ℝ × ℝ × ℝ}
    (hzOpt : ∀ θ ∈ net.alg2BeamwidthGrid j ξ K,
      (net.θMin j ≤ θ ∧ θ ≤ net.θMax j) → (net.uavLocFeasibleSet A j θ).Nonempty →
      zOpt θ ∈ net.uavLocFeasibleSet A j θ ∧ ∀ z ∈ net.uavLocFeasibleSet A j θ,
        net.uavLocSubproblemObj A F j θ (zOpt θ) ≤ net.uavLocSubproblemObj A F j θ z)
    {θStar : ℝ} (hθ_mem : θStar ∈ net.alg2BeamwidthGrid j ξ K)
    (hθ_bounds : net.θMin j ≤ θStar ∧ θStar ≤ net.θMax j)
    (hθ_ne : (net.uavLocFeasibleSet A j θStar).Nonempty)
    (hθ_min : ∀ θ ∈ net.alg2BeamwidthGrid j ξ K,
      (net.θMin j ≤ θ ∧ θ ≤ net.θMax j) → (net.uavLocFeasibleSet A j θ).Nonempty →
      net.uavLocSubproblemObj A F j θStar (zOpt θStar) ≤
        net.uavLocSubproblemObj A F j θ (zOpt θ)) :
    zOpt θStar ∈ net.uavLocFeasibleSet A j θStar ∧
      ∀ θ ∈ net.alg2BeamwidthGrid j ξ K, (net.θMin j ≤ θ ∧ θ ≤ net.θMax j) →
        ∀ z ∈ net.uavLocFeasibleSet A j θ,
          net.uavLocSubproblemObj A F j θStar (zOpt θStar) ≤
            net.uavLocSubproblemObj A F j θ z :=
  ⟨(hzOpt θStar hθ_mem hθ_bounds hθ_ne).1, fun θ hmem hbnd z hz ↦
    (hθ_min θ hmem hbnd ⟨z, hz⟩).trans ((hzOpt θ hmem hbnd ⟨z, hz⟩).2 z hz)⟩

/-- Existence of a joint grid-optimal pair $(z^*, \theta^*)$ when a grid point is feasible. -/
theorem MECNetwork.alg2_exists_grid_optimal (net : MECNetwork N M) (A : UserAssociation N M)
    (F : ComputingAllocation N M) (j : Fin M) (ξ : ℝ) (K : ℕ)
    (hfeas_grid : ∃ θ₀ ∈ net.alg2BeamwidthGrid j ξ K,
      (net.θMin j ≤ θ₀ ∧ θ₀ ≤ net.θMax j) ∧ (net.uavLocFeasibleSet A j θ₀).Nonempty) :
    ∃ (zStar : ℝ × ℝ × ℝ) (θStar : ℝ),
      θStar ∈ net.alg2BeamwidthGrid j ξ K ∧ (net.θMin j ≤ θStar ∧ θStar ≤ net.θMax j) ∧
      zStar ∈ net.uavLocFeasibleSet A j θStar ∧
      ∀ θ ∈ net.alg2BeamwidthGrid j ξ K, (net.θMin j ≤ θ ∧ θ ≤ net.θMax j) →
        ∀ z ∈ net.uavLocFeasibleSet A j θ,
          net.uavLocSubproblemObj A F j θStar zStar ≤ net.uavLocSubproblemObj A F j θ z := by
  classical
  let zOpt : ℝ → ℝ × ℝ × ℝ := fun θ ↦ if h : (net.uavLocFeasibleSet A j θ).Nonempty then
    (net.exists_isMinOn_uavLocSubproblemObj A F j θ h).choose else (0, 0, 0)
  have hzOpt : ∀ θ ∈ net.alg2BeamwidthGrid j ξ K,
      (net.θMin j ≤ θ ∧ θ ≤ net.θMax j) → (net.uavLocFeasibleSet A j θ).Nonempty →
      zOpt θ ∈ net.uavLocFeasibleSet A j θ ∧ ∀ z ∈ net.uavLocFeasibleSet A j θ,
        net.uavLocSubproblemObj A F j θ (zOpt θ) ≤ net.uavLocSubproblemObj A F j θ z :=
    fun θ _ _ hne ↦ by
      simpa only [zOpt, hne, ↓reduceDIte] using
        (net.exists_isMinOn_uavLocSubproblemObj A F j θ hne).choose_spec
  let feasGrid := (net.alg2BeamwidthGrid j ξ K).filter (fun θ ↦
    (net.θMin j ≤ θ ∧ θ ≤ net.θMax j) ∧ (net.uavLocFeasibleSet A j θ).Nonempty)
  rcases hfeas_grid with ⟨θ₀, hθ₀_mem, hθ₀_bnd, hθ₀_ne⟩
  rcases feasGrid.exists_min_image (fun θ ↦ net.uavLocSubproblemObj A F j θ (zOpt θ))
      ⟨θ₀, Finset.mem_filter.mpr ⟨hθ₀_mem, hθ₀_bnd, hθ₀_ne⟩⟩ with ⟨θStar, hθStar_fg, hθStar_min⟩
  rcases Finset.mem_filter.mp hθStar_fg with ⟨hθ_mem, hθ_bnd, hθ_ne⟩
  have hopt := net.alg2_grid_search_optimal A F j ξ K hzOpt hθ_mem hθ_bnd hθ_ne
    (fun θ hm hb hn ↦ hθStar_min θ (Finset.mem_filter.mpr ⟨hm, hb, hn⟩))
  exact ⟨zOpt θStar, θStar, hθ_mem, hθ_bnd, hopt.1, hopt.2⟩

/-! ### Alternating Block-Coordinate Descent Chain and Monotone Convergence -/

/-- Objective value sequence across outer iterations $t \in \mathbb{N}$. -/
noncomputable def MECNetwork.alg3ObjSeq (net : MECNetwork N M) (ASeq : ℕ → UserAssociation N M)
    (FSeq : ℕ → ComputingAllocation N M) (PSeq : ℕ → PowerAllocation N M)
    (ZSeq : ℕ → UAVPlacement M) (t : ℕ) : ℝ := net.sumPowerObj (ASeq t) (FSeq t) (PSeq t) (ZSeq t)
theorem MECNetwork.alg3ObjSeq_def (net : MECNetwork N M) (ASeq : ℕ → UserAssociation N M)
    (FSeq : ℕ → ComputingAllocation N M) (PSeq : ℕ → PowerAllocation N M)
    (ZSeq : ℕ → UAVPlacement M) (t : ℕ) :
    net.alg3ObjSeq ASeq FSeq PSeq ZSeq t =
      net.sumPowerObj (ASeq t) (FSeq t) (PSeq t) (ZSeq t) := by rfl

/-- Block-coordinate descent conditions for step $t \to t + 1$ of the alternating procedure. -/
structure MECNetwork.IsAlg3UpdateStep (net : MECNetwork N M) (ASeq : ℕ → UserAssociation N M)
    (FSeq : ℕ → ComputingAllocation N M) (PSeq : ℕ → PowerAllocation N M)
    (ZSeq : ℕ → UAVPlacement M) (t : ℕ) : Prop where
  /-- Association update monotonically decreases (or preserves) `sumPowerObj`. -/
  assoc_step : net.sumPowerObj (ASeq (t + 1)) (FSeq t) (PSeq t) (ZSeq t) ≤
    net.sumPowerObj (ASeq t) (FSeq t) (PSeq t) (ZSeq t)
  /-- Computing capacity update under optimal transmit power decreases `sumPowerObj`. -/
  cap_step : net.sumPowerObj (ASeq (t + 1)) (FSeq (t + 1))
      (net.optimalTransmitPower (FSeq (t + 1)) (ZSeq t)) (ZSeq t) ≤
    net.sumPowerObj (ASeq (t + 1)) (FSeq t) (PSeq t) (ZSeq t)
  /-- Location planning update under optimal transmit power decreases `sumPowerObj`. -/
  loc_step : net.sumPowerObj (ASeq (t + 1)) (FSeq (t + 1))
      (net.optimalTransmitPower (FSeq (t + 1)) (ZSeq (t + 1))) (ZSeq (t + 1)) ≤
    net.sumPowerObj (ASeq (t + 1)) (FSeq (t + 1))
      (net.optimalTransmitPower (FSeq (t + 1)) (ZSeq t)) (ZSeq t)
  /-- Power allocation agrees with `optimalTransmitPower` on all active links. -/
  power_step : ∀ i : Fin N, ∀ j : Fin M, (ASeq (t + 1)).a i j * PSeq (t + 1) i j =
    (ASeq (t + 1)).a i j * net.optimalTransmitPower (FSeq (t + 1)) (ZSeq (t + 1)) i j

/-- Single-step objective descent $V_{\mathrm{obj}}^{(t+1)} \le V_{\mathrm{obj}}^{(t)}$. -/
theorem MECNetwork.alg3ObjSeq_succ_le (net : MECNetwork N M) {ASeq : ℕ → UserAssociation N M}
    {FSeq : ℕ → ComputingAllocation N M} {PSeq : ℕ → PowerAllocation N M}
    {ZSeq : ℕ → UAVPlacement M} {t : ℕ}
    (hstep : net.IsAlg3UpdateStep ASeq FSeq PSeq ZSeq t) :
    net.alg3ObjSeq ASeq FSeq PSeq ZSeq (t + 1) ≤ net.alg3ObjSeq ASeq FSeq PSeq ZSeq t := by
  simp only [MECNetwork.alg3ObjSeq_def]
  have hpow : net.sumPowerObj (ASeq (t + 1)) (FSeq (t + 1)) (PSeq (t + 1)) (ZSeq (t + 1)) =
      net.sumPowerObj (ASeq (t + 1)) (FSeq (t + 1))
        (net.optimalTransmitPower (FSeq (t + 1)) (ZSeq (t + 1))) (ZSeq (t + 1)) := by
    rw [MECNetwork.sumPowerObj_def, MECNetwork.sumPowerObj_def,
      Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ hstep.power_step i j))]
  rw [hpow]; exact hstep.loc_step.trans (hstep.cap_step.trans hstep.assoc_step)

/-- The outer objective sequence $V_{\mathrm{obj}}^{(t)}$ is non-increasing (`Antitone`). -/
theorem MECNetwork.antitone_alg3ObjSeq (net : MECNetwork N M) {ASeq : ℕ → UserAssociation N M}
    {FSeq : ℕ → ComputingAllocation N M} {PSeq : ℕ → PowerAllocation N M}
    {ZSeq : ℕ → UAVPlacement M} (hsteps : ∀ t, net.IsAlg3UpdateStep ASeq FSeq PSeq ZSeq t) :
    Antitone (net.alg3ObjSeq ASeq FSeq PSeq ZSeq) :=
  antitone_nat_of_succ_le (fun t ↦ net.alg3ObjSeq_succ_le (hsteps t))

/-- Under well-formed parameters and non-negative iterates, `alg3ObjSeq` is bounded below by $0$. -/
theorem MECNetwork.bddBelow_range_alg3ObjSeq {net : MECNetwork N M} (hwf : net.IsWellFormed)
    {ASeq : ℕ → UserAssociation N M} {FSeq : ℕ → ComputingAllocation N M}
    {PSeq : ℕ → PowerAllocation N M} (ZSeq : ℕ → UAVPlacement M)
    (ha0 : ∀ t i, 0 ≤ (ASeq t).a0 i) (ha : ∀ t i j, 0 ≤ (ASeq t).a i j)
    (hf0 : ∀ t i, 0 ≤ (FSeq t).f0 i) (hf : ∀ t i j, 0 ≤ (FSeq t).f i j)
    (hp : ∀ t i j, 0 ≤ PSeq t i j) :
    BddBelow (Set.range (net.alg3ObjSeq ASeq FSeq PSeq ZSeq)) :=
  ⟨0, by
    rintro _ ⟨t, rfl⟩
    exact net.sumPowerObj_nonneg hwf (ZSeq t) (ha0 t) (ha t) (hf0 t) (hf t) (hp t)⟩

/-- Monotone convergence of the alternating resource allocation procedure to
$\inf_{t \in \mathbb{N}} V_{\mathrm{obj}}^{(t)}$. -/
theorem MECNetwork.theorem3_alg3_converges {net : MECNetwork N M} (hwf : net.IsWellFormed)
    {ASeq : ℕ → UserAssociation N M} {FSeq : ℕ → ComputingAllocation N M}
    {PSeq : ℕ → PowerAllocation N M} {ZSeq : ℕ → UAVPlacement M}
    (hsteps : ∀ t, net.IsAlg3UpdateStep ASeq FSeq PSeq ZSeq t)
    (ha0 : ∀ t i, 0 ≤ (ASeq t).a0 i) (ha : ∀ t i j, 0 ≤ (ASeq t).a i j)
    (hf0 : ∀ t i, 0 ≤ (FSeq t).f0 i) (hf : ∀ t i j, 0 ≤ (FSeq t).f i j)
    (hp : ∀ t i j, 0 ≤ PSeq t i j) :
    Antitone (net.alg3ObjSeq ASeq FSeq PSeq ZSeq) ∧
      (∀ t, 0 ≤ net.alg3ObjSeq ASeq FSeq PSeq ZSeq t) ∧
      Filter.Tendsto (net.alg3ObjSeq ASeq FSeq PSeq ZSeq) Filter.atTop
        (nhds (⨅ t, net.alg3ObjSeq ASeq FSeq PSeq ZSeq t)) := by
  have hant := net.antitone_alg3ObjSeq hsteps
  exact ⟨hant, fun t ↦ net.sumPowerObj_nonneg hwf (ZSeq t) (ha0 t) (ha t) (hf0 t) (hf t) (hp t),
    tendsto_atTop_ciInf hant (net.bddBelow_range_alg3ObjSeq hwf ZSeq ha0 ha hf0 hf hp)⟩

/-- Monotone convergence of the alternating procedure along any sequence of feasible iterates. -/
theorem MECNetwork.theorem3_alg3_converges_of_feasible {net : MECNetwork N M}
    (hwf : net.IsWellFormed) {ASeq : ℕ → UserAssociation N M}
    {FSeq : ℕ → ComputingAllocation N M} {PSeq : ℕ → PowerAllocation N M}
    {ZSeq : ℕ → UAVPlacement M} (hsteps : ∀ t, net.IsAlg3UpdateStep ASeq FSeq PSeq ZSeq t)
    (hfeas : ∀ t, net.IsProblem22Feasible (ASeq t) (FSeq t) (PSeq t) (ZSeq t)) :
    Filter.Tendsto (net.alg3ObjSeq ASeq FSeq PSeq ZSeq) Filter.atTop
      (nhds (⨅ t, net.alg3ObjSeq ASeq FSeq PSeq ZSeq t)) :=
  (net.theorem3_alg3_converges hwf hsteps (fun t ↦ (hfeas t).binary.a0_nonneg)
    (fun t ↦ (hfeas t).binary.a_nonneg) (fun t ↦ (hfeas t).f0_nonneg)
    (fun t ↦ (hfeas t).f_nonneg) (fun t ↦ (hfeas t).p_nonneg)).2.2

/-- Every feasible solution of the joint sum power minimization problem satisfies the computing
capacity subproblem feasibility constraints. -/
theorem MECNetwork.IsProblem22Feasible.isProblem34Feasible {net : MECNetwork N M}
    (hwf : net.IsWellFormed) {A : UserAssociation N M} {F : ComputingAllocation N M}
    {P : PowerAllocation N M} {Z : UAVPlacement M}
    (hfeas : net.IsProblem22Feasible A F P Z) : net.IsProblem34Feasible A F Z := by
  have hbin := hfeas.binary; have hexc := hfeas.exclusive; have hZ := hfeas.placement_bounds
  rcases net.lemma1_optimal_power_control hwf hfeas with ⟨_, _, hfeas_opt, _, _⟩
  refine (net.isProblem22Feasible_optimalPowerAlloc_iff_isProblem34Feasible hwf hbin hexc
    hfeas.coverage_le hfeas.uav_users_le hZ hfeas.f0_nonneg
    (fun i _ ↦ hfeas.ue_cap_le i) hfeas.f_nonneg (fun j i hi ↦ ?_)).mp hfeas_opt
  have hj : A.a i j = 1 := (A.mem_assocSet j i).mp hi
  have hP_pos : 0 < P i j := hfeas.p_pos_of_assoc i j hj
  have hP_le : P i j ≤ net.pUeMax i := by
    have hp := hfeas.ue_power_le i
    rwa [net.uePower_eq_transmitPower A F P hj (A.a0_eq_zero_of_a_eq_one hbin hexc hj)
      (fun l hlj ↦ A.a_eq_zero_of_a_eq_one_of_ne hbin hexc hj hlj)] at hp
  have hlat : net.uavTaskLatency F P Z i j ≤ net.T := by
    have hl := hfeas.latency_le i
    rwa [net.combinedLatency_eq_uavTaskLatency A F P Z hj (A.a0_eq_zero_of_a_eq_one hbin hexc hj)
      (fun l hlj ↦ A.a_eq_zero_of_a_eq_one_of_ne hbin hexc hj hlj)] at hl
  rw [MECNetwork.uavTaskLatency_def] at hlat
  have hexec_pos : 0 < net.F i / F.f i j := div_pos (hwf.F_pos i) (hfeas.f_pos_of_assoc i j hj)
  have hG_pos : 0 < net.channelFactorG Z i j := net.channelFactorG_pos hwf hZ i j
  have hr_pos : 0 < net.offloadRate Z P i j := net.offloadRate_pos hwf hZ hP_pos
  have hr_le : net.offloadRate Z P i j ≤
      net.B * Real.logb 2 (1 + net.pUeMax i / net.channelFactorG Z i j) := by
    rw [net.offloadRate_eq_B_mul_logb_channelFactorG]
    refine mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) ?_ ?_)
      (le_of_lt hwf.B_pos)
    · linarith [div_pos hP_pos hG_pos]
    · exact add_le_add_right (div_le_div_of_nonneg_right hP_le (le_of_lt hG_pos)) 1
  have hdiv_le := div_le_div_of_nonneg_left (le_of_lt (hwf.D_pos i)) hr_pos hr_le
  linarith

/-- Subproblem-optimality wiring for a single outer iteration of the alternating procedure: when
$\pmb A^{(t+1)}$ improves or preserves `sumPowerObj`, $\pmb F^{(t+1)}$ optimizes `problem34Obj` over
`IsProblem34Feasible`, $\pmb Z^{(t+1)}$ optimizes `problem43Obj` over `IsProblem43Feasible`, and
$\pmb P^{(t+1)}$ sets active-link powers to `optimalTransmitPower`, `IsAlg3UpdateStep` holds. -/
theorem MECNetwork.isAlg3UpdateStep_of_subproblem_opt {net : MECNetwork N M}
    (hwf : net.IsWellFormed) {ASeq : ℕ → UserAssociation N M}
    {FSeq : ℕ → ComputingAllocation N M} {PSeq : ℕ → PowerAllocation N M}
    {ZSeq : ℕ → UAVPlacement M} {t : ℕ}
    (hA_feas : net.IsProblem22Feasible (ASeq (t + 1)) (FSeq t) (PSeq t) (ZSeq t))
    (hA_opt : net.sumPowerObj (ASeq (t + 1)) (FSeq t) (PSeq t) (ZSeq t) ≤
      net.sumPowerObj (ASeq t) (FSeq t) (PSeq t) (ZSeq t))
    (hF_opt : ∀ F : ComputingAllocation N M,
      net.IsProblem34Feasible (ASeq (t + 1)) F (ZSeq t) →
      net.problem34Obj (ASeq (t + 1)) (FSeq (t + 1)) (ZSeq t) ≤
        net.problem34Obj (ASeq (t + 1)) F (ZSeq t))
    (hZ_opt : ∀ Z : UAVPlacement M, net.IsProblem43Feasible (ASeq (t + 1)) Z →
      net.problem43Obj (ASeq (t + 1)) (FSeq (t + 1)) (ZSeq (t + 1)) ≤
        net.problem43Obj (ASeq (t + 1)) (FSeq (t + 1)) Z)
    (hP_opt : ∀ j : Fin M, ∀ i ∈ (ASeq (t + 1)).assocSet j,
      PSeq (t + 1) i j = net.optimalTransmitPower (FSeq (t + 1)) (ZSeq (t + 1)) i j) :
    net.IsAlg3UpdateStep ASeq FSeq PSeq ZSeq t := by
  have hbin : (ASeq (t + 1)).IsBinary := hA_feas.binary
  rcases net.lemma1_optimal_power_control hwf hA_feas with ⟨_, _, _, hFt_pow_le, _⟩
  refine ⟨hA_opt, ?_, ?_, fun i j ↦ ?_⟩
  · have h1 := net.sumPowerObj_optimalTransmitPower_eq_problem34Obj_add hbin (FSeq (t + 1))
      (ZSeq t)
    have h2 := net.sumPowerObj_optimalTransmitPower_eq_problem34Obj_add hbin (FSeq t) (ZSeq t)
    linarith [hF_opt (FSeq t) (hA_feas.isProblem34Feasible hwf),
      net.sumPowerObj_optimalPowerAlloc_eq hbin (FSeq t) (ZSeq t)]
  · have h1 := net.sumPowerObj_optimalTransmitPower_eq_problem43Obj_add hbin (FSeq (t + 1))
      (ZSeq (t + 1))
    have h2 := net.sumPowerObj_optimalTransmitPower_eq_problem43Obj_add hbin (FSeq (t + 1)) (ZSeq t)
    linarith [mul_le_mul_of_nonneg_left (hZ_opt (ZSeq t) hA_feas.isProblem43Feasible)
      (le_of_lt hwf.W1_pos)]
  · rcases hbin.2 i j with h0 | h1
    · simp [h0]
    · rw [h1, one_mul, one_mul, hP_opt j i (((ASeq (t + 1)).mem_assocSet j i).mpr h1)]

/-- End-to-end monotone convergence from initial feasibility and subproblem optimality across
association, `problem34Obj` computing capacity allocation, `problem43Obj` location planning, and
closed-form `optimalTransmitPower` power control. -/
theorem MECNetwork.theorem3_alg3_converges_of_subproblem_opt {net : MECNetwork N M}
    (hwf : net.IsWellFormed) {ASeq : ℕ → UserAssociation N M}
    {FSeq : ℕ → ComputingAllocation N M} {PSeq : ℕ → PowerAllocation N M}
    {ZSeq : ℕ → UAVPlacement M}
    (hfeas0 : net.IsProblem22Feasible (ASeq 0) (FSeq 0) (PSeq 0) (ZSeq 0))
    (hA_feas : ∀ t, net.IsProblem22Feasible (ASeq (t + 1)) (FSeq t) (PSeq t) (ZSeq t))
    (hA_opt : ∀ t, net.sumPowerObj (ASeq (t + 1)) (FSeq t) (PSeq t) (ZSeq t) ≤
      net.sumPowerObj (ASeq t) (FSeq t) (PSeq t) (ZSeq t))
    (hF_opt : ∀ t (F : ComputingAllocation N M),
      net.IsProblem34Feasible (ASeq (t + 1)) F (ZSeq t) →
      net.problem34Obj (ASeq (t + 1)) (FSeq (t + 1)) (ZSeq t) ≤
        net.problem34Obj (ASeq (t + 1)) F (ZSeq t))
    (hZ_opt : ∀ t (Z : UAVPlacement M), net.IsProblem43Feasible (ASeq (t + 1)) Z →
      net.problem43Obj (ASeq (t + 1)) (FSeq (t + 1)) (ZSeq (t + 1)) ≤
        net.problem43Obj (ASeq (t + 1)) (FSeq (t + 1)) Z)
    (hP_opt : ∀ t (j : Fin M), ∀ i ∈ (ASeq (t + 1)).assocSet j,
      PSeq (t + 1) i j = net.optimalTransmitPower (FSeq (t + 1)) (ZSeq (t + 1)) i j) :
    Antitone (net.alg3ObjSeq ASeq FSeq PSeq ZSeq) ∧
      (∀ t, 0 ≤ net.alg3ObjSeq ASeq FSeq PSeq ZSeq t) ∧
      Filter.Tendsto (net.alg3ObjSeq ASeq FSeq PSeq ZSeq) Filter.atTop
        (nhds (⨅ t, net.alg3ObjSeq ASeq FSeq PSeq ZSeq t)) := by
  have hsteps : ∀ t, net.IsAlg3UpdateStep ASeq FSeq PSeq ZSeq t := fun t ↦
    net.isAlg3UpdateStep_of_subproblem_opt hwf (hA_feas t) (hA_opt t) (hF_opt t) (hZ_opt t)
      (hP_opt t)
  have ha0 : ∀ t i, 0 ≤ (ASeq t).a0 i := by
    rintro (_ | t) i; exacts [hfeas0.binary.a0_nonneg i, (hA_feas t).binary.a0_nonneg i]
  have ha : ∀ t i j, 0 ≤ (ASeq t).a i j := by
    rintro (_ | t) i j; exacts [hfeas0.binary.a_nonneg i j, (hA_feas t).binary.a_nonneg i j]
  exact net.theorem3_alg3_converges hwf hsteps ha0 ha (fun t ↦ (hA_feas t).f0_nonneg)
    (fun t ↦ (hA_feas t).f_nonneg) (fun t ↦ (hA_feas t).p_nonneg)

export MECNetwork
  (problem43Obj problem43Obj_def IsProblem43Feasible isProblem43Feasible_def
   isProblem43Feasible_iff sum_optimalTransmitPower_eq_problem43Obj
   sumPowerObj_optimalTransmitPower_eq_problem43Obj_add uavLocSubproblemObj
   uavLocSubproblemObj_def uavLocFeasibleSet uavLocFeasibleSet_def mem_uavLocFeasibleSet
   problem43Obj_eq_sum_uavLocSubproblemObj isProblem43Feasible_iff_forall_uavLocFeasibleSet
   lemma2_convex_uavLocFeasibleSet locationFactorL_pos locationFactorL_nonneg
   lemma2_convexOn_uavLocSubproblemObj lemma2_location_subproblem_convex
   lemma2_location_subproblem_convex_of_f_gt problem43_optimal_iff_forall_uav_subproblem44_optimal
   isClosed_uavLocFeasibleSet isCompact_uavLocFeasibleSet_of_nonempty_assocSet
   exists_isMinOn_uavLocSubproblemObj alg2BeamwidthGrid alg2BeamwidthGrid_def
   mem_alg2BeamwidthGrid alg2_grid_search_optimal alg2_exists_grid_optimal
   alg3ObjSeq alg3ObjSeq_def IsAlg3UpdateStep alg3ObjSeq_succ_le antitone_alg3ObjSeq
   bddBelow_range_alg3ObjSeq theorem3_alg3_converges theorem3_alg3_converges_of_feasible
   isAlg3UpdateStep_of_subproblem_opt theorem3_alg3_converges_of_subproblem_opt)

end Papers.arxiv_1902_03158
