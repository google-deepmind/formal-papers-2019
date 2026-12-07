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
public import Papers.arxiv_1902_03158.PowerControl
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Computing Capacity Allocation: Reformulation, Convexity, and Marginal Analysis

This module formalizes the computing capacity allocation subproblem reformulation (Problem (39)),
equivalence with the joint sum power minimization constraints (Problem (24)) under optimal uplink
power control, convexity analysis, global per-UAV decoupling (Problem (42)), and marginal transmit
power function $h_{ij}$ (Eq. (44)) together with its inverse $h_{ij}^{-1}$ (Section III-C and
Appendix C) from Zhaohui Yang, Cunhua Pan, Kezhi Wang, and Mohammad Shikh-Bahaei, *"Energy
Efficient Resource Allocation in UAV-Enabled Mobile Edge Computing Networks"*
(`arXiv:1902.03158v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1902_03158.MECNetwork.fUeLocalMin_lt_fUavAllocMin`,
  `MECNetwork.optimalTransmitPower_le_pUeMax_iff_fUavAllocMin_le`, `MECNetwork.problem34Obj`,
  `MECNetwork.IsProblem34Feasible`, `MECNetwork.problem34FeasibleSet`,
  `MECNetwork.uav_power_and_cap_le_iff_sum_le_barFUavMax`,
  `MECNetwork.isProblem22Feasible_optimalPowerAlloc_iff_isProblem34Feasible`, and
  `MECNetwork.sumPowerObj_optimalTransmitPower_eq_problem34Obj_add`: Computing capacity
  allocation reformulation (Problem (39); legacy suffix `problem34`), joint feasibility equivalence
  under `optimalPowerAlloc`, and objective identity up to fixed active UAV propulsion power.
- `Papers.arxiv_1902_03158.hasDerivAt_exp_inv`, `hasSecondDerivAt_exp_inv`,
  `convexOn_exp_inv`, `MECNetwork.offloadExponent_eq_add`,
  `MECNetwork.convexOn_two_rpow_offload_sub_one`, `MECNetwork.uavCapSubproblemObj`,
  `MECNetwork.IsUavCapSubproblemFeasible`, `MECNetwork.uavCapSubproblemFeasibleSet`,
  `MECNetwork.convex_uavCapSubproblemFeasibleSet`, `MECNetwork.convexOn_uavCapSubproblemObj`,
  `MECNetwork.problem37_isConvex`, `MECNetwork.convex_problem34FeasibleSet`,
  `MECNetwork.problem34Obj_eq_sum_uavCapSubproblemObj_add`, `MECNetwork.convexOn_problem34Obj`,
  `MECNetwork.problem34_isConvex`, `MECNetwork.optimal_local_computing_capacity`, and
  `MECNetwork.problem34_optimal_iff_local_and_uav_optimal`: Convexity of $g(x) = e^{1/x}$
  (Eq. (41)), convexity of Problems (39) and (42) (legacy suffixes `34`, `37`), optimal local
  capacity $f_{i0}^* = f_{i0,\min}$, and global decoupling into $M$ per-UAV subproblems.
- `Papers.arxiv_1902_03158.MECNetwork.marginalTxPowerH`,
  `MECNetwork.hasDerivAt_uavTxTerm_eq_marginalTxPowerH`, `MECNetwork.marginalTxPowerH_lt_zero`,
  `MECNetwork.strictMonoOn_marginalTxPowerH`, `MECNetwork.marginalTxPowerHInv`,
  `MECNetwork.fUeLocalMin_lt_marginalTxPowerHInv`,
  `MECNetwork.marginalTxPowerH_marginalTxPowerHInv`,
  `MECNetwork.marginalTxPowerHInv_marginalTxPowerH`,
  `MECNetwork.strictMonoOn_marginalTxPowerHInv`, and
  `MECNetwork.continuousOn_marginalTxPowerHInv`: Marginal transmit power function $h_{ij}$
  (Eq. (44)), its exact offloading-power derivative characterization, negativity, strict
  monotonicity, and continuous strictly increasing inverse $h_{ij}^{-1} : (-\infty, 0) \to
  (F_i / T, \infty)$.

## Source correspondence

- Section III-C, Problem (39) and Eqs. (40)–(41) (`uav_association_computing_location0213-v3.tex`,
  lines 674–719):
  `MECNetwork.optimalTransmitPower_le_pUeMax_iff_fUavAllocMin_le`, `MECNetwork.problem34Obj`,
  `MECNetwork.IsProblem34Feasible`, `MECNetwork.problem34FeasibleSet`,
  `MECNetwork.isProblem22Feasible_optimalPowerAlloc_iff_isProblem34Feasible`,
  `MECNetwork.sumPowerObj_optimalTransmitPower_eq_problem34Obj_add`, `convexOn_exp_inv`,
  `MECNetwork.offloadExponent_eq_add`, `MECNetwork.convexOn_two_rpow_offload_sub_one`,
  `MECNetwork.problem34_isConvex`, `MECNetwork.optimal_local_computing_capacity`,
  `MECNetwork.problem34_optimal_iff_local_and_uav_optimal`.
- Section III-C, Problem (42), Eq. (44) (lines 720–745), and Appendix C (lines 1365–1420):
  `MECNetwork.uavCapSubproblemObj`, `MECNetwork.IsUavCapSubproblemFeasible`,
  `MECNetwork.uavCapSubproblemFeasibleSet`, `MECNetwork.problem37_isConvex`,
  `MECNetwork.marginalTxPowerH`, `MECNetwork.hasDerivAt_uavTxTerm_eq_marginalTxPowerH`,
  `MECNetwork.strictMonoOn_marginalTxPowerH`, `MECNetwork.marginalTxPowerHInv`,
  `MECNetwork.strictMonoOn_marginalTxPowerHInv`, `MECNetwork.continuousOn_marginalTxPowerHInv`.

## Formalization notes

- Section III-C, Eq. (40) (lines 703–708): Ensuring $F_i / T < f_{ij,\min}$ requires the
  maximal-power transmission time bound $D_i / (B \log_2(1 + P_{i,\max}^{\mathrm{ue}} / G_{ij}))
  < T$ (`MECNetwork.fUeLocalMin_lt_fUavAllocMin`). Boundary and threshold notes for Theorem 2 are
  documented and formalized in `Papers.arxiv_1902_03158.ComputingCapacityOptimality`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1902_03158

variable {N M : ℕ}

/-! ### Computing Capacity Allocation Reformulation and Feasibility Equivalence -/

/-- When the maximal-power transmission time
$D_i / (B \log_2(1 + P_{i,\max}^{\mathrm{ue}} / G_{ij}))$ is strictly less than the deadline $T$,
the minimum UAV computing capacity $f_{ij,\min}$ strictly exceeds $F_i / T$. -/
theorem MECNetwork.fUeLocalMin_lt_fUavAllocMin {net : MECNetwork N M}
    {Z : UAVPlacement M} (hwf : net.IsWellFormed) (hZ : Z.InBounds net) {i : Fin N} {j : Fin M}
    (hT : net.D i / (net.B * Real.logb 2 (1 + net.pUeMax i / net.channelFactorG Z i j)) < net.T) :
    net.F i / net.T < net.fUavAllocMin Z i j := by
  rw [MECNetwork.fUavAllocMin_def]
  have hG : 0 < net.channelFactorG Z i j := net.channelFactorG_pos hwf hZ i j
  have hlog : 0 < Real.logb 2 (1 + net.pUeMax i / net.channelFactorG Z i j) :=
    Real.logb_pos (by norm_num) (by linarith [div_pos (hwf.pUeMax_pos i) hG])
  have hd_pos := div_pos (hwf.D_pos i) (mul_pos hwf.B_pos hlog)
  exact div_lt_div_of_pos_left (hwf.F_pos i) (sub_pos.mpr hT) (by linarith)

/-- Equivalence between the UE transmit power budget constraint
$p_{ij}^* \le P_{i,\max}^{\mathrm{ue}}$ (together with $f_{ij} > F_i / T$) and the minimum UAV
computing capacity bound $f_{ij,\min} \le f_{ij}$. -/
theorem MECNetwork.optimalTransmitPower_le_pUeMax_iff_fUavAllocMin_le
    {net : MECNetwork N M} {Z : UAVPlacement M}
    (hwf : net.IsWellFormed) (hZ : Z.InBounds net)
    (F : ComputingAllocation N M) {i : Fin N} {j : Fin M}
    (hT : net.D i / (net.B * Real.logb 2 (1 + net.pUeMax i / net.channelFactorG Z i j)) < net.T) :
    (net.F i / net.T < F.f i j ∧ net.optimalTransmitPower F Z i j ≤ net.pUeMax i) ↔
      net.fUavAllocMin Z i j ≤ F.f i j := by
  have hG : 0 < net.channelFactorG Z i j := net.channelFactorG_pos hwf hZ i j
  have hB : 0 < net.B := hwf.B_pos; have hF : 0 < net.F i := hwf.F_pos i
  have hT_pos : 0 < net.T := hwf.T_pos
  have h1p : 0 < 1 + net.pUeMax i / net.channelFactorG Z i j :=
    by linarith [div_pos (hwf.pUeMax_pos i) hG]
  have hBlog : 0 < net.B * Real.logb 2 (1 + net.pUeMax i / net.channelFactorG Z i j) :=
    mul_pos hB (Real.logb_pos (by norm_num) (by linarith [div_pos (hwf.pUeMax_pos i) hG]))
  have hden := sub_pos.mpr hT
  have hfmin_gt := net.fUeLocalMin_lt_fUavAllocMin hwf hZ hT
  constructor
  · rintro ⟨hf, hp⟩
    have hf_pos : 0 < F.f i j := lt_trans (div_pos hF hT_pos) hf
    have hsub : 0 < net.T * F.f i j - net.F i := by
      have h1 := (div_lt_iff₀ hT_pos).mp hf; linarith
    rw [net.optimalTransmitPower_eq_channelFactorG_mul] at hp
    have h2 : (2 : ℝ) ^ (net.D i * F.f i j / (net.B * (net.T * F.f i j - net.F i))) - 1 ≤
        net.pUeMax i / net.channelFactorG Z i j := by rw [le_div_iff₀ hG, mul_comm]; exact hp
    have hp1 : (2 : ℝ) ^ (net.D i * F.f i j / (net.B * (net.T * F.f i j - net.F i))) ≤
        1 + net.pUeMax i / net.channelFactorG Z i j := by linarith
    have hp2 := (Real.le_logb_iff_rpow_le (by norm_num) h1p).mpr hp1
    have h3 := (div_le_iff₀ (mul_pos hB hsub)).mp hp2
    have hp3 : net.D i * F.f i j ≤ (net.T * F.f i j - net.F i) *
        (net.B * Real.logb 2 (1 + net.pUeMax i / net.channelFactorG Z i j)) := by linarith
    have hp4 := (div_le_div_iff₀ hBlog hf_pos).mpr hp3
    have hsub_div : (net.T * F.f i j - net.F i) / F.f i j = net.T - net.F i / F.f i j := by
      field_simp [ne_of_gt hf_pos]
    rw [hsub_div] at hp4; rw [MECNetwork.fUavAllocMin_def, div_le_iff₀ hden]
    have hp6 := (div_le_iff₀ hf_pos).mp (by linarith : net.F i / F.f i j ≤
      net.T - net.D i / (net.B * Real.logb 2 (1 + net.pUeMax i / net.channelFactorG Z i j)))
    linarith
  · intro hfmin
    have hf : net.F i / net.T < F.f i j := lt_of_lt_of_le hfmin_gt hfmin
    refine ⟨hf, ?_⟩
    have hf_pos : 0 < F.f i j := lt_trans (div_pos hF hT_pos) hf
    have hsub : 0 < net.T * F.f i j - net.F i := by
      have h1 := (div_lt_iff₀ hT_pos).mp hf; linarith
    rw [MECNetwork.fUavAllocMin_def, div_le_iff₀ hden] at hfmin
    have hp5 : net.F i / F.f i j ≤
        net.T - net.D i / (net.B * Real.logb 2 (1 + net.pUeMax i / net.channelFactorG Z i j)) := by
      rw [div_le_iff₀ hf_pos]; linarith
    have hsub_div : net.T - net.F i / F.f i j = (net.T * F.f i j - net.F i) / F.f i j := by
      field_simp [ne_of_gt hf_pos]
    have hp3 := (div_le_div_iff₀ hBlog hf_pos).mp (by linarith :
      net.D i / (net.B * Real.logb 2 (1 + net.pUeMax i / net.channelFactorG Z i j)) ≤
        (net.T * F.f i j - net.F i) / F.f i j)
    have hp2 : net.D i * F.f i j / (net.B * (net.T * F.f i j - net.F i)) ≤
        Real.logb 2 (1 + net.pUeMax i / net.channelFactorG Z i j) := by
      rw [div_le_iff₀ (mul_pos hB hsub)]; linarith
    have hp1 := (Real.le_logb_iff_rpow_le (by norm_num) h1p).mp hp2
    rw [net.optimalTransmitPower_eq_channelFactorG_mul, ← le_div_iff₀' hG]; linarith

/-- Objective function of the joint computing capacity allocation subproblem for fixed user
association $A$ and UAV placement $Z$ after substituting the optimal transmit power $p_{ij}^*$
and omitting the constant active UAV propulsion power. -/
noncomputable def MECNetwork.problem34Obj (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (Z : UAVPlacement M) : ℝ :=
  net.W1 * (∑ j : Fin M, ∑ i ∈ A.assocSet j, net.channelFactorG Z i j *
      ((2 : ℝ) ^ (net.D i * F.f i j / (net.B * (net.T * F.f i j - net.F i))) - 1)) +
    net.W1 * (∑ i ∈ A.localSet, net.localExecPower i (F.f0 i)) +
    net.W2 * (∑ j : Fin M, net.uavCompPower j (∑ i ∈ A.assocSet j, F.f i j))

theorem MECNetwork.problem34Obj_def (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (Z : UAVPlacement M) :
    net.problem34Obj A F Z =
      net.W1 * (∑ j : Fin M, ∑ i ∈ A.assocSet j, net.channelFactorG Z i j *
          ((2 : ℝ) ^ (net.D i * F.f i j / (net.B * (net.T * F.f i j - net.F i))) - 1)) +
        net.W1 * (∑ i ∈ A.localSet, net.localExecPower i (F.f0 i)) +
        net.W2 * (∑ j : Fin M, net.uavCompPower j (∑ i ∈ A.assocSet j, F.f i j)) := by rfl

/-- Feasibility predicate for the computing capacity allocation subproblem with fixed user
association $A$ and UAV placement $Z$. -/
structure MECNetwork.IsProblem34Feasible (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (Z : UAVPlacement M) : Prop where
  /-- Each UAV's total allocated computing capacity is within $\bar{f}_{j,\max}^{\mathrm{uav}}$. -/
  uav_cap_le : ∀ j : Fin M, (∑ i ∈ A.assocSet j, F.f i j) ≤ net.barFUavMax j
  /-- Each locally executing UE's capacity lies in $[f_{i0,\min}, f_{i0,\max}^{\mathrm{ue}}]$. -/
  local_cap_bounds : ∀ i ∈ A.localSet,
    net.fUeLocalMin i ≤ F.f0 i ∧ F.f0 i ≤ net.fUeLocalMax i
  /-- Each associated UE's UAV computing allocation satisfies $f_{ij} \ge f_{ij,\min}$. -/
  uav_alloc_ge : ∀ j : Fin M, ∀ i ∈ A.assocSet j, net.fUavAllocMin Z i j ≤ F.f i j

theorem MECNetwork.isProblem34Feasible_iff (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (Z : UAVPlacement M) :
    net.IsProblem34Feasible A F Z ↔
      (∀ j : Fin M, (∑ i ∈ A.assocSet j, F.f i j) ≤ net.barFUavMax j) ∧
      (∀ i ∈ A.localSet, net.fUeLocalMin i ≤ F.f0 i ∧ F.f0 i ≤ net.fUeLocalMax i) ∧
      (∀ j : Fin M, ∀ i ∈ A.assocSet j, net.fUavAllocMin Z i j ≤ F.f i j) :=
  ⟨fun h ↦ ⟨h.uav_cap_le, h.local_cap_bounds, h.uav_alloc_ge⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Feasible set of computing capacity allocations for fixed user association $A$ and UAV
placement $Z$. -/
def MECNetwork.problem34FeasibleSet (net : MECNetwork N M)
    (A : UserAssociation N M) (Z : UAVPlacement M) : Set (ComputingAllocation N M) :=
  {F | net.IsProblem34Feasible A F Z}

theorem MECNetwork.problem34FeasibleSet_def (net : MECNetwork N M)
    (A : UserAssociation N M) (Z : UAVPlacement M) :
    net.problem34FeasibleSet A Z = {F | net.IsProblem34Feasible A F Z} := by rfl

@[simp] theorem MECNetwork.mem_problem34FeasibleSet (net : MECNetwork N M)
    (A : UserAssociation N M) (Z : UAVPlacement M) (F : ComputingAllocation N M) :
    F ∈ net.problem34FeasibleSet A Z ↔ net.IsProblem34Feasible A F Z := by rfl

private theorem rpow_le_iff_le_rpow_inv {x B w : ℝ} (hx : 0 ≤ x) (hB : 0 < B) (hw : 0 < w) :
    x ^ w ≤ B ↔ x ≤ B ^ (1 / w) := by
  have hinv : 0 < 1 / w := one_div_pos.mpr hw
  constructor
  · intro h
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hx w) h (le_of_lt hinv)
    rwa [← Real.rpow_mul hx, mul_one_div_cancel (ne_of_gt hw), Real.rpow_one] at h1
  · intro h
    have h1 := Real.rpow_le_rpow hx h (le_of_lt hw)
    rwa [← Real.rpow_mul (le_of_lt hB), one_div_mul_cancel (ne_of_gt hw), Real.rpow_one] at h1

/-- Under binary association and non-negative UAV computing allocations, UAV $j$ satisfies both its
battery budget and its CPU capacity limit if and only if
$\sum_{i \in \mathcal{N}_j} f_{ij} \le \bar{f}_{j,\max}^{\mathrm{uav}}$. -/
theorem MECNetwork.uav_power_and_cap_le_iff_sum_le_barFUavMax {net : MECNetwork N M}
    (hwf : net.IsWellFormed) {A : UserAssociation N M} (hbin : A.IsBinary)
    (F : ComputingAllocation N M) (hf_nonneg : ∀ i j, 0 ≤ F.f i j) (j : Fin M) :
    (net.uavTotalPower A F j ≤ net.pUavMax j ∧ uavTotalCapacity A F j ≤ net.fUavMax j) ↔
      (∑ i ∈ A.assocSet j, F.f i j) ≤ net.barFUavMax j := by
  let S : ℝ := ∑ i ∈ A.assocSet j, F.f i j
  have hcap_eq : uavTotalCapacity A F j = S := uavTotalCapacity_eq_sum_assocSet hbin F j
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg (fun i _ ↦ hf_nonneg i j)
  have hs : 0 < net.s j := hwf.s_pos j
  have hw : 0 < net.w j := lt_trans zero_lt_one (hwf.w_gt_one j)
  let B : ℝ := (net.pUavMax j - net.Q j) / net.s j
  have hB_pos : 0 < B := div_pos (sub_pos.mpr (hwf.Q_lt_pUavMax j)) hs
  rw [MECNetwork.uavTotalPower_def, hcap_eq, MECNetwork.uavCompPower_def,
    MECNetwork.barFUavMax_def, le_min_iff]
  refine and_congr_left (fun _ ↦ ?_)
  by_cases hne : (A.assocSet j).Nonempty
  · rcases hne with ⟨i₀, hi₀⟩
    have ha_i₀ : A.a i₀ j = 1 := (A.mem_assocSet j i₀).mp hi₀
    have hsum_pos : 0 < ∑ i : Fin N, A.a i j :=
      Finset.sum_pos' (fun i _ ↦ hbin.a_nonneg i j) ⟨i₀, Finset.mem_univ i₀, by linarith⟩
    rw [l0Norm_of_ne_zero (ne_of_gt hsum_pos), mul_one, ← le_sub_iff_add_le,
      ← le_div_iff₀' hs]
    exact rpow_le_iff_le_rpow_inv hS_nonneg hB_pos hw
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hS0 : S = 0 := by simp [S, hne]
    have ha0 : ∀ i : Fin N, A.a i j = 0 := fun i ↦
      (hbin.2 i j).resolve_right (fun h1 ↦ by
        have hm : i ∈ A.assocSet j := (A.mem_assocSet j i).mpr h1; simp [hne] at hm)
    have hsum0 : (∑ i : Fin N, A.a i j) = 0 := Finset.sum_eq_zero (fun i _ ↦ ha0 i)
    rw [hS0, hne, Finset.sum_empty, hsum0, l0Norm_zero, mul_zero, add_zero,
      Real.zero_rpow (ne_of_gt hw), mul_zero]
    exact ⟨fun _ ↦ Real.rpow_nonneg (le_of_lt hB_pos) _,
      fun _ ↦ le_of_lt (lt_of_le_of_lt (hwf.Q_nonneg j) (hwf.Q_lt_pUavMax j))⟩

/-- Equivalence between full joint feasibility under `optimalPowerAlloc` and feasibility in the
computing capacity allocation subproblem for fixed binary exclusive user association $A$ and
in-bounds UAV placement $Z$ satisfying coverage, user quota, non-negativity, and maximal-power
transmission time bounds. -/
theorem MECNetwork.isProblem22Feasible_optimalPowerAlloc_iff_isProblem34Feasible
    {net : MECNetwork N M} (hwf : net.IsWellFormed)
    {A : UserAssociation N M} {F : ComputingAllocation N M} {Z : UAVPlacement M}
    (hbin : A.IsBinary) (hexc : A.IsExclusive)
    (hcov : ∀ i j, A.a i j * net.horizDist Z i j ≤ Z.H j * Real.tan (Z.θ j))
    (husers : ∀ j, (∑ i : Fin N, A.a i j) ≤ net.U j)
    (hZ : Z.InBounds net)
    (hf0_nonneg : ∀ i, 0 ≤ F.f0 i)
    (hf0_unassoc : ∀ i, A.a0 i = 0 → F.f0 i ≤ net.fUeMax i)
    (hf_nonneg : ∀ i j, 0 ≤ F.f i j)
    (hT : ∀ j : Fin M, ∀ i ∈ A.assocSet j,
      net.D i / (net.B * Real.logb 2 (1 + net.pUeMax i / net.channelFactorG Z i j)) < net.T) :
    net.IsProblem22Feasible A F (net.optimalPowerAlloc A F Z) Z ↔
      net.IsProblem34Feasible A F Z := by
  constructor
  · intro hfeas
    rcases net.lemma1_optimal_power_control hwf hfeas with ⟨hbound, _, _, _, _⟩
    refine
      { uav_cap_le := fun j ↦
          (net.uav_power_and_cap_le_iff_sum_le_barFUavMax hwf hbin F hf_nonneg j).mp
            ⟨hfeas.uav_power_le j, hfeas.uav_cap_le j⟩
        local_cap_bounds := fun i hi ↦ by
          have h0 : A.a0 i = 1 := (A.mem_localSet i).mp hi
          have ha : ∀ j, A.a i j = 0 := A.a_eq_zero_of_a0_eq_one hbin hexc h0
          have hf0_pos : 0 < F.f0 i := hfeas.f0_pos_of_local i h0
          have hlat : net.F i / F.f0 i ≤ net.T := by
            have hl := hfeas.latency_le i
            rwa [net.combinedLatency_eq_localTaskLatency A F _ Z h0 ha,
              MECNetwork.localTaskLatency_def] at hl
          have hmin_le : net.fUeLocalMin i ≤ F.f0 i := by
            rw [MECNetwork.fUeLocalMin_def, div_le_iff₀ hwf.T_pos]
            have h1 := (div_le_iff₀ hf0_pos).mp hlat; linarith
          have hp_loc : net.localExecPower i (F.f0 i) ≤ net.pUeMax i := by
            have hp := hfeas.ue_power_le i
            rwa [net.uePower_eq_localExecPower A F _ h0 ha] at hp
          rw [MECNetwork.localExecPower_def, ← le_div_iff₀' (hwf.κ_pos i)] at hp_loc
          have hν_pos : 0 < net.ν i := lt_of_lt_of_le zero_lt_one (hwf.ν_ge_one i)
          have hpow_le := (rpow_le_iff_le_rpow_inv (hf0_nonneg i)
            (div_pos (hwf.pUeMax_pos i) (hwf.κ_pos i)) hν_pos).mp hp_loc
          exact ⟨hmin_le,
            by rw [MECNetwork.fUeLocalMax_def]; exact le_min hpow_le (hfeas.ue_cap_le i)⟩
        uav_alloc_ge := fun j i hi ↦ by
          have hj : A.a i j = 1 := (A.mem_assocSet j i).mp hi
          have hp_le : net.optimalTransmitPower F Z i j ≤ net.pUeMax i := by
            have hp := hfeas.ue_power_le i
            rw [net.uePower_eq_transmitPower A F _ hj (A.a0_eq_zero_of_a_eq_one hbin hexc hj)
              (fun l hlj ↦ A.a_eq_zero_of_a_eq_one_of_ne hbin hexc hj hlj),
              net.optimalPowerAlloc_of_mem_assocSet A F Z hi] at hp
            exact hp
          exact (net.optimalTransmitPower_le_pUeMax_iff_fUavAllocMin_le hwf hZ F
            (hT j i hi)).mp ⟨(hbound j i hi).1, hp_le⟩ }
  · intro h34
    have huav_both : ∀ j,
        net.uavTotalPower A F j ≤ net.pUavMax j ∧ uavTotalCapacity A F j ≤ net.fUavMax j :=
      fun j ↦ (net.uav_power_and_cap_le_iff_sum_le_barFUavMax hwf hbin F hf_nonneg j).mpr
        (h34.uav_cap_le j)
    have hoff : ∀ j : Fin M, ∀ i ∈ A.assocSet j,
        net.F i / net.T < F.f i j ∧ net.optimalTransmitPower F Z i j ≤ net.pUeMax i :=
      fun j i hi ↦ (net.optimalTransmitPower_le_pUeMax_iff_fUavAllocMin_le hwf hZ F
        (hT j i hi)).mpr (h34.uav_alloc_ge j i hi)
    refine
      { binary := hbin, exclusive := hexc
        uav_power_le := fun j ↦ (huav_both j).1
        latency_le := fun i ↦ by
          rcases A.local_or_unique_uav_of_isBinary_of_isExclusive hbin hexc i with
            ⟨h0, ha⟩ | ⟨h0, j, hj, hne⟩
          · rw [net.combinedLatency_eq_localTaskLatency A F _ Z h0 ha,
              MECNetwork.localTaskLatency_def]
            have hi : i ∈ A.localSet := (A.mem_localSet i).mpr h0
            have hmin_le := (h34.local_cap_bounds i hi).1
            have hf0_pos : 0 < F.f0 i := lt_of_lt_of_le (net.fUeLocalMin_pos hwf i) hmin_le
            rw [MECNetwork.fUeLocalMin_def, div_le_iff₀ hwf.T_pos] at hmin_le
            rw [div_le_iff₀ hf0_pos]; linarith
          · have hi : i ∈ A.assocSet j := (A.mem_assocSet j i).mpr hj
            have hf_gt := (hoff j i hi).1
            have hp_pos : 0 < net.optimalPowerAlloc A F Z i j := by
              rw [net.optimalPowerAlloc_of_mem_assocSet A F Z hi]
              exact net.optimalTransmitPower_pos hwf hZ F hf_gt
            exact le_of_eq ((net.combinedLatency_eq_iff_eq_optimalTransmitPower hwf hZ hbin hexc
              F (net.optimalPowerAlloc A F Z) hi hf_gt hp_pos).mpr
              (net.optimalPowerAlloc_of_mem_assocSet A F Z hi))
        coverage_le := hcov
        ue_power_le := fun i ↦ by
          rcases A.local_or_unique_uav_of_isBinary_of_isExclusive hbin hexc i with
            ⟨h0, ha⟩ | ⟨h0, j, hj, hne⟩
          · rw [net.uePower_eq_localExecPower A F _ h0 ha, MECNetwork.localExecPower_def,
              ← le_div_iff₀' (hwf.κ_pos i)]
            have hi : i ∈ A.localSet := (A.mem_localSet i).mpr h0
            have hmax_le := (h34.local_cap_bounds i hi).2
            rw [MECNetwork.fUeLocalMax_def] at hmax_le
            exact (rpow_le_iff_le_rpow_inv (hf0_nonneg i)
              (div_pos (hwf.pUeMax_pos i) (hwf.κ_pos i))
              (lt_of_lt_of_le zero_lt_one (hwf.ν_ge_one i))).mpr
              (le_trans hmax_le (min_le_left _ _))
          · have hi : i ∈ A.assocSet j := (A.mem_assocSet j i).mpr hj
            rw [net.uePower_eq_transmitPower A F _ hj h0 hne,
              net.optimalPowerAlloc_of_mem_assocSet A F Z hi]
            exact (hoff j i hi).2
        uav_cap_le := fun j ↦ (huav_both j).2
        uav_users_le := husers
        ue_cap_le := fun i ↦ by
          rcases hbin.1 i with h0 | h1
          · exact hf0_unassoc i h0
          · have hmax_le := (h34.local_cap_bounds i ((A.mem_localSet i).mpr h1)).2
            rw [MECNetwork.fUeLocalMax_def] at hmax_le
            exact le_trans hmax_le (min_le_right _ _)
        f0_nonneg := hf0_nonneg
        f0_pos_of_local := fun i h0 ↦
          lt_of_lt_of_le (net.fUeLocalMin_pos hwf i)
            (h34.local_cap_bounds i ((A.mem_localSet i).mpr h0)).1
        f_nonneg := hf_nonneg
        f_pos_of_assoc := fun i j hj ↦
          lt_trans (div_pos (hwf.F_pos i) hwf.T_pos) (hoff j i ((A.mem_assocSet j i).mpr hj)).1
        p_nonneg := fun i j ↦ by
          rw [MECNetwork.optimalPowerAlloc_def]; split_ifs with h1
          · exact le_of_lt (net.optimalTransmitPower_pos hwf hZ F
              (hoff j i ((A.mem_assocSet j i).mpr h1)).1)
          · exact le_rfl
        p_pos_of_assoc := fun i j h1 ↦ by
          have hi : i ∈ A.assocSet j := (A.mem_assocSet j i).mpr h1
          rw [net.optimalPowerAlloc_of_mem_assocSet A F Z hi]
          exact net.optimalTransmitPower_pos hwf hZ F (hoff j i hi).1
        placement_bounds := hZ }

/-- Under binary association, substituting `optimalTransmitPower` into `sumPowerObj` equals
`problem34Obj` plus the fixed UAV propulsion power term
$W_2 \sum_{j=1}^M Q_j \left\|\sum_{i=1}^N a_{ij}\right\|_0$. -/
theorem MECNetwork.sumPowerObj_optimalTransmitPower_eq_problem34Obj_add
    (net : MECNetwork N M) {A : UserAssociation N M} (hbin : A.IsBinary)
    (F : ComputingAllocation N M) (Z : UAVPlacement M) :
    net.sumPowerObj A F (net.optimalTransmitPower F Z) Z =
      net.problem34Obj A F Z +
        net.W2 * (∑ j : Fin M, net.Q j * l0Norm (∑ i : Fin N, A.a i j)) := by
  rw [MECNetwork.sumPowerObj_def, MECNetwork.problem34Obj_def]
  have h1 : ∑ i : Fin N, ∑ j : Fin M, A.a i j * net.optimalTransmitPower F Z i j =
      ∑ j : Fin M, ∑ i ∈ A.assocSet j, net.channelFactorG Z i j *
        ((2 : ℝ) ^ (net.D i * F.f i j / (net.B * (net.T * F.f i j - net.F i))) - 1) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [A.sum_a_mul_eq_sum_assocSet hbin j (fun i ↦ net.optimalTransmitPower F Z i j)]
    exact Finset.sum_congr rfl (fun i _ ↦ net.optimalTransmitPower_eq_channelFactorG_mul F Z i j)
  have h2 := A.sum_a0_mul_eq_sum_localSet hbin (fun i ↦ net.localExecPower i (F.f0 i))
  have h3 : ∑ j : Fin M, net.uavTotalPower A F j =
      (∑ j : Fin M, net.uavCompPower j (∑ i ∈ A.assocSet j, F.f i j)) +
        ∑ j : Fin M, net.Q j * l0Norm (∑ i : Fin N, A.a i j) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [MECNetwork.uavTotalPower_def, uavTotalCapacity_eq_sum_assocSet hbin F j]
  rw [h1, h2, h3]; ring

/-! ### Convexity Analysis and Per-UAV Subproblem Decoupling -/

/-- First derivative of $g(x) = e^{1/x}$ for $x \ne 0$: $g'(x) = -x^{-2} e^{1/x}$. -/
theorem hasDerivAt_exp_inv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (1 / t)) (-(1 / x ^ 2) * Real.exp (1 / x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(1 / x ^ 2)) x := by
    simpa only [one_div] using hasDerivAt_inv hx
  simpa only [mul_comm (Real.exp (1 / x))] using h1.exp

/-- Second derivative of $g(x) = e^{1/x}$ for $x \ne 0$:
$g''(x) = \frac{1}{x^4}(2x + 1)e^{1/x}$. -/
theorem hasSecondDerivAt_exp_inv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -(1 / t ^ 2) * Real.exp (1 / t))
      ((1 / x ^ 4) * (2 * x + 1) * Real.exp (1 / x)) x := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t * t) (1 * x + x * 1) x :=
    (hasDerivAt_id x).mul (hasDerivAt_id x)
  have hinv2 : HasDerivAt (fun t : ℝ ↦ -(1 / t ^ 2)) ((2 * x) / (x ^ 2) ^ 2) x := by
    have hdiv := (hasDerivAt_const x (-1 : ℝ)).div hsq (mul_ne_zero hx hx)
    refine (hdiv.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun t ↦ by dsimp; ring))).congr_deriv ?_
    field_simp [hx]; ring
  refine (hinv2.mul (hasDerivAt_exp_inv hx)).congr_deriv ?_; field_simp [hx]

private theorem secondDeriv_exp_inv_pos {x : ℝ} (hx : 0 < x) :
    0 < (1 / x ^ 4) * (2 * x + 1) * Real.exp (1 / x) := by positivity

/-- The function $g(x) = e^{1/x}$ is convex on $(0, \infty)$. -/
theorem convexOn_exp_inv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ Real.exp (1 / x)) :=
  convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
    (fun _ hx ↦ (hasDerivAt_exp_inv (ne_of_gt hx)).continuousAt.continuousWithinAt)
    (fun _ hx ↦ (hasDerivAt_exp_inv (ne_of_gt (interior_subset hx))).hasDerivWithinAt)
    (fun _ hx ↦ (hasSecondDerivAt_exp_inv (ne_of_gt (interior_subset hx))).hasDerivWithinAt)
    (fun _ hx ↦ le_of_lt (secondDeriv_exp_inv_pos (interior_subset hx)))

/-- Partial-fraction identity
$\frac{D_i f_{ij}}{B(T f_{ij} - F_i)} = \frac{D_i}{BT} + \frac{D_i F_i}{BT(T f_{ij} - F_i)}$. -/
theorem MECNetwork.offloadExponent_eq_add {net : MECNetwork N M}
    (hwf : net.IsWellFormed) (i : Fin N) {x : ℝ} (hx : net.F i / net.T < x) :
    net.D i * x / (net.B * (net.T * x - net.F i)) =
      net.D i / (net.B * net.T) +
        net.D i * net.F i / (net.B * net.T * (net.T * x - net.F i)) := by
  have hB := ne_of_gt hwf.B_pos; have hT := ne_of_gt hwf.T_pos
  have hsub : net.T * x - net.F i ≠ 0 := by have := (div_lt_iff₀ hwf.T_pos).mp hx; linarith
  have hsub' : x * net.T - net.F i ≠ 0 := by rw [mul_comm]; exact hsub
  field_simp [hB, hT, hsub, hsub']; ring

/-- The offloading power factor
$f_{ij} \mapsto 2^{\frac{D_i f_{ij}}{B(T f_{ij} - F_i)}} - 1$ is convex on $(F_i / T, \infty)$,
proved by decomposing the exponent and composing with `convexOn_exp_inv`. -/
theorem MECNetwork.convexOn_two_rpow_offload_sub_one
    {net : MECNetwork N M} (hwf : net.IsWellFormed) (i : Fin N) :
    ConvexOn ℝ (Set.Ioi (net.F i / net.T))
      (fun x : ℝ ↦ (2 : ℝ) ^ (net.D i * x / (net.B * (net.T * x - net.F i))) - 1) := by
  refine ⟨convex_Ioi _, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  change net.F i / net.T < x₁ at hx₁; change net.F i / net.T < x₂ at hx₂
  have hx_comb : net.F i / net.T < a * x₁ + b * x₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hx₂
    · have := mul_lt_mul_of_pos_left hx₁ ha'
      have := mul_le_mul_of_nonneg_left (le_of_lt hx₂) hb
      have : (a + b) * (net.F i / net.T) = net.F i / net.T := by rw [hab, one_mul]
      linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD := hwf.D_pos i; have hF := hwf.F_pos i; have hB := hwf.B_pos; have hT := hwf.T_pos
  let α : ℝ → ℝ := fun x ↦ net.B * net.T * (net.T * x - net.F i) /
    (net.D i * net.F i * Real.log 2)
  have hα_pos : ∀ x, net.F i / net.T < x → 0 < α x := fun x hx ↦ by
    have hsub : 0 < net.T * x - net.F i := by have := (div_lt_iff₀ hT).mp hx; linarith
    dsimp [α]; positivity
  have hα_aff : α (a * x₁ + b * x₂) = a * α x₁ + b * α x₂ := by
    dsimp [α]
    have hT' : net.T * (a * x₁ + b * x₂) - net.F i =
        a * (net.T * x₁ - net.F i) + b * (net.T * x₂ - net.F i) := by
      calc net.T * (a * x₁ + b * x₂) - net.F i
          = net.T * (a * x₁ + b * x₂) - (a + b) * net.F i := by rw [hab, one_mul]
        _ = a * (net.T * x₁ - net.F i) + b * (net.T * x₂ - net.F i) := by ring
    rw [hT']; ring
  have hconv := convexOn_exp_inv.2 (hα_pos x₁ hx₁) (hα_pos x₂ hx₂) ha hb hab
  simp only [smul_eq_mul] at hconv; rw [← hα_aff] at hconv
  have hrew : ∀ x, net.F i / net.T < x →
      (2 : ℝ) ^ (net.D i * x / (net.B * (net.T * x - net.F i))) =
        (2 : ℝ) ^ (net.D i / (net.B * net.T)) * Real.exp (1 / α x) := fun x hx ↦ by
    rw [net.offloadExponent_eq_add hwf i hx, Real.rpow_add (by norm_num)]
    congr 1; rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; dsimp [α]
    have hc_ne : net.D i * net.F i * Real.log 2 ≠ 0 := by positivity
    have hsub_ne : net.T * x - net.F i ≠ 0 := by have := (div_lt_iff₀ hT).mp hx; linarith
    field_simp [ne_of_gt hB, ne_of_gt hT, hsub_ne, hc_ne]
  dsimp only; simp only [smul_eq_mul]; rw [hrew _ hx_comb, hrew _ hx₁, hrew _ hx₂]
  have hmul := mul_le_mul_of_nonneg_left hconv
    (by positivity : 0 ≤ (2 : ℝ) ^ (net.D i / (net.B * net.T)))
  linarith

/-- Objective function of the decoupled per-UAV computing capacity allocation subproblem for
UAV $j \in \mathcal{M}$. -/
noncomputable def MECNetwork.uavCapSubproblemObj (net : MECNetwork N M)
    (A : UserAssociation N M) (Z : UAVPlacement M) (j : Fin M) (f_j : Fin N → ℝ) : ℝ :=
  net.W1 * (∑ i ∈ A.assocSet j, net.channelFactorG Z i j *
      ((2 : ℝ) ^ (net.D i * f_j i / (net.B * (net.T * f_j i - net.F i))) - 1)) +
    net.W2 * net.s j * (∑ i ∈ A.assocSet j, f_j i) ^ (net.w j)

theorem MECNetwork.uavCapSubproblemObj_def (net : MECNetwork N M)
    (A : UserAssociation N M) (Z : UAVPlacement M) (j : Fin M) (f_j : Fin N → ℝ) :
    net.uavCapSubproblemObj A Z j f_j =
      net.W1 * (∑ i ∈ A.assocSet j, net.channelFactorG Z i j *
          ((2 : ℝ) ^ (net.D i * f_j i / (net.B * (net.T * f_j i - net.F i))) - 1)) +
        net.W2 * net.s j * (∑ i ∈ A.assocSet j, f_j i) ^ (net.w j) := by rfl

/-- Feasibility predicate for the decoupled per-UAV computing capacity allocation subproblem for
UAV $j \in \mathcal{M}$. -/
def MECNetwork.IsUavCapSubproblemFeasible (net : MECNetwork N M)
    (A : UserAssociation N M) (Z : UAVPlacement M) (j : Fin M) (f_j : Fin N → ℝ) : Prop :=
  (∑ i ∈ A.assocSet j, f_j i) ≤ net.barFUavMax j ∧
    ∀ i ∈ A.assocSet j, net.fUavAllocMin Z i j ≤ f_j i

theorem MECNetwork.isUavCapSubproblemFeasible_def (net : MECNetwork N M)
    (A : UserAssociation N M) (Z : UAVPlacement M) (j : Fin M) (f_j : Fin N → ℝ) :
    net.IsUavCapSubproblemFeasible A Z j f_j =
      ((∑ i ∈ A.assocSet j, f_j i) ≤ net.barFUavMax j ∧
        ∀ i ∈ A.assocSet j, net.fUavAllocMin Z i j ≤ f_j i) := by rfl

theorem MECNetwork.isUavCapSubproblemFeasible_iff (net : MECNetwork N M)
    (A : UserAssociation N M) (Z : UAVPlacement M) (j : Fin M) (f_j : Fin N → ℝ) :
    net.IsUavCapSubproblemFeasible A Z j f_j ↔
      (∑ i ∈ A.assocSet j, f_j i) ≤ net.barFUavMax j ∧
        ∀ i ∈ A.assocSet j, net.fUavAllocMin Z i j ≤ f_j i := by rfl

/-- Feasible set of per-UAV computing capacity allocations for UAV $j \in \mathcal{M}$. -/
def MECNetwork.uavCapSubproblemFeasibleSet (net : MECNetwork N M)
    (A : UserAssociation N M) (Z : UAVPlacement M) (j : Fin M) : Set (Fin N → ℝ) :=
  {f_j | net.IsUavCapSubproblemFeasible A Z j f_j}

theorem MECNetwork.uavCapSubproblemFeasibleSet_def (net : MECNetwork N M)
    (A : UserAssociation N M) (Z : UAVPlacement M) (j : Fin M) :
    net.uavCapSubproblemFeasibleSet A Z j = {f_j | net.IsUavCapSubproblemFeasible A Z j f_j} := by
  rfl

@[simp] theorem MECNetwork.mem_uavCapSubproblemFeasibleSet (net : MECNetwork N M)
    (A : UserAssociation N M) (Z : UAVPlacement M) (j : Fin M) (f_j : Fin N → ℝ) :
    f_j ∈ net.uavCapSubproblemFeasibleSet A Z j ↔ net.IsUavCapSubproblemFeasible A Z j f_j := by
  rfl

/-- The feasible set of each per-UAV computing capacity allocation subproblem is convex. -/
theorem MECNetwork.convex_uavCapSubproblemFeasibleSet (net : MECNetwork N M)
    (A : UserAssociation N M) (Z : UAVPlacement M) (j : Fin M) :
    Convex ℝ (net.uavCapSubproblemFeasibleSet A Z j) := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab
  rw [MECNetwork.mem_uavCapSubproblemFeasibleSet,
    MECNetwork.isUavCapSubproblemFeasible_iff] at hf₁ hf₂ ⊢
  refine ⟨?_, fun i hi ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := add_le_add (mul_le_mul_of_nonneg_left hf₁.1 ha) (mul_le_mul_of_nonneg_left hf₂.1 hb)
    have h2 : a * net.barFUavMax j + b * net.barFUavMax j = net.barFUavMax j := by
      rw [← add_mul, hab, one_mul]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := add_le_add (mul_le_mul_of_nonneg_left (hf₁.2 i hi) ha)
      (mul_le_mul_of_nonneg_left (hf₂.2 i hi) hb)
    have h2 : a * net.fUavAllocMin Z i j + b * net.fUavAllocMin Z i j =
        net.fUavAllocMin Z i j := by rw [← add_mul, hab, one_mul]
    linarith

/-- The per-UAV computing capacity allocation subproblem objective `uavCapSubproblemObj` is
convex on `uavCapSubproblemFeasibleSet` whenever $f_{ij,\min} > F_i / T$ for all
$i \in \mathcal{N}_j$. -/
theorem MECNetwork.convexOn_uavCapSubproblemObj {net : MECNetwork N M}
    {Z : UAVPlacement M} (hwf : net.IsWellFormed) (hZ : Z.InBounds net)
    (A : UserAssociation N M) (j : Fin M)
    (hfmin : ∀ i ∈ A.assocSet j, net.F i / net.T < net.fUavAllocMin Z i j) :
    ConvexOn ℝ (net.uavCapSubproblemFeasibleSet A Z j) (net.uavCapSubproblemObj A Z j) := by
  refine ⟨net.convex_uavCapSubproblemFeasibleSet A Z j, fun f₁ hf₁ f₂ hf₂ a b ha hb hab ↦ ?_⟩
  rw [MECNetwork.mem_uavCapSubproblemFeasibleSet,
    MECNetwork.isUavCapSubproblemFeasible_iff] at hf₁ hf₂
  simp only [MECNetwork.uavCapSubproblemObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have htx : ∑ i ∈ A.assocSet j, net.channelFactorG Z i j *
      ((2 : ℝ) ^ (net.D i * (a * f₁ i + b * f₂ i) /
        (net.B * (net.T * (a * f₁ i + b * f₂ i) - net.F i))) - 1) ≤
      a * (∑ i ∈ A.assocSet j, net.channelFactorG Z i j *
        ((2 : ℝ) ^ (net.D i * f₁ i / (net.B * (net.T * f₁ i - net.F i))) - 1)) +
      b * (∑ i ∈ A.assocSet j, net.channelFactorG Z i j *
        ((2 : ℝ) ^ (net.D i * f₂ i / (net.B * (net.T * f₂ i - net.F i))) - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i hi ↦ ?_)
    have hconv := (net.convexOn_two_rpow_offload_sub_one hwf i).2
      (lt_of_lt_of_le (hfmin i hi) (hf₁.2 i hi)) (lt_of_lt_of_le (hfmin i hi) (hf₂.2 i hi))
      ha hb hab
    simp only [smul_eq_mul] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv
      (le_of_lt (net.channelFactorG_pos hwf hZ i j))
    linarith
  have hS₁ : 0 ≤ ∑ i ∈ A.assocSet j, f₁ i := Finset.sum_nonneg (fun i hi ↦ le_trans
    (le_of_lt (lt_trans (div_pos (hwf.F_pos i) hwf.T_pos) (hfmin i hi))) (hf₁.2 i hi))
  have hS₂ : 0 ≤ ∑ i ∈ A.assocSet j, f₂ i := Finset.sum_nonneg (fun i hi ↦ le_trans
    (le_of_lt (lt_trans (div_pos (hwf.F_pos i) hwf.T_pos) (hfmin i hi))) (hf₂.2 i hi))
  have hrpow := (convexOn_rpow (le_of_lt (hwf.w_gt_one j))).2 hS₁ hS₂ ha hb hab
  simp only [smul_eq_mul] at hrpow
  rw [show ∑ i ∈ A.assocSet j, (a * f₁ i + b * f₂ i) =
      a * (∑ i ∈ A.assocSet j, f₁ i) + b * (∑ i ∈ A.assocSet j, f₂ i) by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]]
  have hW1 : 0 ≤ net.W1 := le_of_lt hwf.W1_pos
  have hWs : 0 ≤ net.W2 * net.s j := mul_nonneg (le_of_lt hwf.W2_pos) (le_of_lt (hwf.s_pos j))
  nlinarith

/-- Convexity of each decoupled per-UAV computing capacity allocation subproblem: both its
feasible set and its objective function are convex. -/
theorem MECNetwork.problem37_isConvex {net : MECNetwork N M}
    {Z : UAVPlacement M} (hwf : net.IsWellFormed) (hZ : Z.InBounds net)
    (A : UserAssociation N M) (j : Fin M)
    (hfmin : ∀ i ∈ A.assocSet j, net.F i / net.T < net.fUavAllocMin Z i j) :
    Convex ℝ (net.uavCapSubproblemFeasibleSet A Z j) ∧
      ConvexOn ℝ (net.uavCapSubproblemFeasibleSet A Z j) (net.uavCapSubproblemObj A Z j) :=
  ⟨net.convex_uavCapSubproblemFeasibleSet A Z j, net.convexOn_uavCapSubproblemObj hwf hZ A j hfmin⟩

/-- The feasible set `problem34FeasibleSet net A Z` of the joint computing capacity allocation
subproblem is convex. -/
theorem MECNetwork.convex_problem34FeasibleSet (net : MECNetwork N M)
    (A : UserAssociation N M) (Z : UAVPlacement M) :
    Convex ℝ (net.problem34FeasibleSet A Z) := by
  intro F₁ hF₁ F₂ hF₂ a b ha hb hab
  rw [MECNetwork.mem_problem34FeasibleSet, MECNetwork.isProblem34Feasible_iff] at hF₁ hF₂ ⊢
  refine ⟨fun j ↦ ?_, fun i hi ↦ ?_, fun j i hi ↦ ?_⟩
  · have hsub := (net.convex_uavCapSubproblemFeasibleSet A Z j)
      (show (fun i ↦ F₁.f i j) ∈ net.uavCapSubproblemFeasibleSet A Z j from ⟨hF₁.1 j, hF₁.2.2 j⟩)
      (show (fun i ↦ F₂.f i j) ∈ net.uavCapSubproblemFeasibleSet A Z j from ⟨hF₂.1 j, hF₂.2.2 j⟩)
      ha hb hab
    rw [MECNetwork.mem_uavCapSubproblemFeasibleSet,
      MECNetwork.isUavCapSubproblemFeasible_iff] at hsub
    simpa only [ComputingAllocation.add_f, ComputingAllocation.smul_f,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hsub.1
  · simp only [ComputingAllocation.add_f0, ComputingAllocation.smul_f0, smul_eq_mul]
    have h1 := add_le_add (mul_le_mul_of_nonneg_left (hF₁.2.1 i hi).1 ha)
      (mul_le_mul_of_nonneg_left (hF₂.2.1 i hi).1 hb)
    have h2 := add_le_add (mul_le_mul_of_nonneg_left (hF₁.2.1 i hi).2 ha)
      (mul_le_mul_of_nonneg_left (hF₂.2.1 i hi).2 hb)
    have hlo : (a + b) * net.fUeLocalMin i = net.fUeLocalMin i := by rw [hab, one_mul]
    have hhi : (a + b) * net.fUeLocalMax i = net.fUeLocalMax i := by rw [hab, one_mul]
    exact ⟨by linarith, by linarith⟩
  · simp only [ComputingAllocation.add_f, ComputingAllocation.smul_f, smul_eq_mul]
    have h1 := add_le_add (mul_le_mul_of_nonneg_left (hF₁.2.2 j i hi) ha)
      (mul_le_mul_of_nonneg_left (hF₂.2.2 j i hi) hb)
    have h2 : (a + b) * net.fUavAllocMin Z i j = net.fUavAllocMin Z i j := by rw [hab, one_mul]
    linarith

/-- Decomposition of `problem34Obj` into the sum of decoupled per-UAV subproblem objectives plus
the local execution power sum over $\mathcal{N}_0$. -/
theorem MECNetwork.problem34Obj_eq_sum_uavCapSubproblemObj_add
    (net : MECNetwork N M) (A : UserAssociation N M) (F : ComputingAllocation N M)
    (Z : UAVPlacement M) :
    net.problem34Obj A F Z =
      (∑ j : Fin M, net.uavCapSubproblemObj A Z j (fun i ↦ F.f i j)) +
        net.W1 * (∑ i ∈ A.localSet, net.localExecPower i (F.f0 i)) := by
  simp only [MECNetwork.problem34Obj_def, MECNetwork.uavCapSubproblemObj_def,
    MECNetwork.uavCompPower_def, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]; ring

/-- The joint computing capacity allocation objective `problem34Obj` is convex on
`problem34FeasibleSet` whenever $f_{ij,\min} > F_i / T$ for all $j \in \mathcal{M}$ and
$i \in \mathcal{N}_j$. -/
theorem MECNetwork.convexOn_problem34Obj {net : MECNetwork N M}
    {Z : UAVPlacement M} (hwf : net.IsWellFormed) (hZ : Z.InBounds net)
    (A : UserAssociation N M)
    (hfmin : ∀ j : Fin M, ∀ i ∈ A.assocSet j, net.F i / net.T < net.fUavAllocMin Z i j) :
    ConvexOn ℝ (net.problem34FeasibleSet A Z) (fun F ↦ net.problem34Obj A F Z) := by
  refine ⟨net.convex_problem34FeasibleSet A Z, fun F₁ hF₁ F₂ hF₂ a b ha hb hab ↦ ?_⟩
  rw [MECNetwork.mem_problem34FeasibleSet, MECNetwork.isProblem34Feasible_iff] at hF₁ hF₂
  dsimp only
  rw [net.problem34Obj_eq_sum_uavCapSubproblemObj_add,
    net.problem34Obj_eq_sum_uavCapSubproblemObj_add,
    net.problem34Obj_eq_sum_uavCapSubproblemObj_add]
  have huav : ∑ j : Fin M, net.uavCapSubproblemObj A Z j (fun i ↦ (a • F₁ + b • F₂).f i j) ≤
      a * (∑ j : Fin M, net.uavCapSubproblemObj A Z j (fun i ↦ F₁.f i j)) +
      b * (∑ j : Fin M, net.uavCapSubproblemObj A Z j (fun i ↦ F₂.f i j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun j _ ↦ ?_)
    have hconv := (net.convexOn_uavCapSubproblemObj hwf hZ A j (hfmin j)).2
      (show (fun i ↦ F₁.f i j) ∈ net.uavCapSubproblemFeasibleSet A Z j from ⟨hF₁.1 j, hF₁.2.2 j⟩)
      (show (fun i ↦ F₂.f i j) ∈ net.uavCapSubproblemFeasibleSet A Z j from ⟨hF₂.1 j, hF₂.2.2 j⟩)
      ha hb hab
    have harg : (fun i ↦ (a • F₁ + b • F₂).f i j) =
        a • (fun i ↦ F₁.f i j) + b • (fun i ↦ F₂.f i j) := by
      ext i; simp [ComputingAllocation.add_f, ComputingAllocation.smul_f]
    rw [harg]; simp only [smul_eq_mul] at hconv; linarith
  have hloc : ∑ i ∈ A.localSet, net.localExecPower i ((a • F₁ + b • F₂).f0 i) ≤
      a * (∑ i ∈ A.localSet, net.localExecPower i (F₁.f0 i)) +
      b * (∑ i ∈ A.localSet, net.localExecPower i (F₂.f0 i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i hi ↦ ?_)
    have h0₁ := le_trans (le_of_lt (net.fUeLocalMin_pos hwf i)) (hF₁.2.1 i hi).1
    have h0₂ := le_trans (le_of_lt (net.fUeLocalMin_pos hwf i)) (hF₂.2.1 i hi).1
    have hrpow := (convexOn_rpow (hwf.ν_ge_one i)).2 h0₁ h0₂ ha hb hab
    simp only [MECNetwork.localExecPower_def, ComputingAllocation.add_f0,
      ComputingAllocation.smul_f0, smul_eq_mul] at hrpow ⊢
    have hmul := mul_le_mul_of_nonneg_left hrpow (le_of_lt (hwf.κ_pos i)); linarith
  have hW1 : 0 ≤ net.W1 := le_of_lt hwf.W1_pos
  simp only [smul_eq_mul]; nlinarith

/-- Full convexity of the joint computing capacity allocation subproblem: both its feasible set
and its objective function are convex. -/
theorem MECNetwork.problem34_isConvex {net : MECNetwork N M}
    {Z : UAVPlacement M} (hwf : net.IsWellFormed) (hZ : Z.InBounds net)
    (A : UserAssociation N M)
    (hfmin : ∀ j : Fin M, ∀ i ∈ A.assocSet j, net.F i / net.T < net.fUavAllocMin Z i j) :
    Convex ℝ (net.problem34FeasibleSet A Z) ∧
      ConvexOn ℝ (net.problem34FeasibleSet A Z) (fun F ↦ net.problem34Obj A F Z) :=
  ⟨net.convex_problem34FeasibleSet A Z, net.convexOn_problem34Obj hwf hZ A hfmin⟩

/-- Optimal local computing capacity for any locally executing UE $i \in \mathcal{N}_0$:
$f_{i0}^* = f_{i0,\min} = F_i / T$ minimizes $W_1 \kappa_i f_{i0}^{\nu_i}$ over all
$f_{i0} \ge f_{i0,\min}$ (and strictly minimizes it over $f_{i0} > f_{i0,\min}$). -/
theorem MECNetwork.optimal_local_computing_capacity {net : MECNetwork N M}
    (hwf : net.IsWellFormed) (i : Fin N) {f_i0 : ℝ} (hf : net.fUeLocalMin i ≤ f_i0) :
    net.W1 * net.localExecPower i (net.fUeLocalMin i) ≤ net.W1 * net.localExecPower i f_i0 ∧
      (net.fUeLocalMin i < f_i0 →
        net.W1 * net.localExecPower i (net.fUeLocalMin i) <
          net.W1 * net.localExecPower i f_i0) := by
  simp only [MECNetwork.localExecPower_def]
  have hfmin_pos : 0 < net.fUeLocalMin i := net.fUeLocalMin_pos hwf i
  have hν_pos : 0 < net.ν i := lt_of_lt_of_le zero_lt_one (hwf.ν_ge_one i)
  have hWκ_pos : 0 < net.W1 * net.κ i := mul_pos hwf.W1_pos (hwf.κ_pos i)
  refine ⟨?_, fun hlt ↦ ?_⟩
  · have hrpow := Real.rpow_le_rpow (le_of_lt hfmin_pos) hf (le_of_lt hν_pos); nlinarith
  · have hrpow := Real.rpow_lt_rpow (le_of_lt hfmin_pos) hlt hν_pos; nlinarith

/-- Global decoupling equivalence for computing capacity allocation: a feasible allocation `Fstar`
minimizes `problem34Obj` over all feasible allocations if and only if $f_{i0}^* = f_{i0,\min}$ for
every locally executing UE $i \in \mathcal{N}_0$ and `(fun i ↦ Fstar.f i j)` minimizes each
decoupled per-UAV subproblem `uavCapSubproblemObj` over `IsUavCapSubproblemFeasible`. -/
theorem MECNetwork.problem34_optimal_iff_local_and_uav_optimal
    {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (A : UserAssociation N M) (Z : UAVPlacement M) {Fstar : ComputingAllocation N M}
    (hFeas : net.IsProblem34Feasible A Fstar Z) :
    (∀ F : ComputingAllocation N M, net.IsProblem34Feasible A F Z →
      net.problem34Obj A Fstar Z ≤ net.problem34Obj A F Z) ↔
      (∀ i ∈ A.localSet, Fstar.f0 i = net.fUeLocalMin i) ∧
        (∀ j : Fin M, ∀ f_j : Fin N → ℝ, net.IsUavCapSubproblemFeasible A Z j f_j →
          net.uavCapSubproblemObj A Z j (fun i ↦ Fstar.f i j) ≤
            net.uavCapSubproblemObj A Z j f_j) := by
  classical
  constructor
  · intro hOpt
    refine ⟨fun i₀ hi₀ ↦ ?_, fun j₀ f_j hf_j ↦ ?_⟩
    · by_contra hne
      have hlt := lt_of_le_of_ne (hFeas.local_cap_bounds i₀ hi₀).1 (Ne.symm hne)
      let F' : ComputingAllocation N M :=
        { f0 := fun i ↦ if i = i₀ then net.fUeLocalMin i₀ else Fstar.f0 i, f := Fstar.f }
      have hFeas' : net.IsProblem34Feasible A F' Z :=
        { uav_cap_le := hFeas.uav_cap_le
          local_cap_bounds := fun i hi ↦ by
            dsimp only [F']; split_ifs with hii
            · subst hii; exact ⟨le_rfl,
                le_trans (hFeas.local_cap_bounds i hi).1 (hFeas.local_cap_bounds i hi).2⟩
            · exact hFeas.local_cap_bounds i hi
          uav_alloc_ge := hFeas.uav_alloc_ge }
      have hle := hOpt F' hFeas'
      rw [net.problem34Obj_eq_sum_uavCapSubproblemObj_add,
        net.problem34Obj_eq_sum_uavCapSubproblemObj_add] at hle
      have hloc_le : ∑ i ∈ A.localSet, net.localExecPower i (Fstar.f0 i) ≤
          ∑ i ∈ A.localSet, net.localExecPower i (F'.f0 i) :=
        (mul_le_mul_iff_of_pos_left hwf.W1_pos).mp (by linarith)
      have hsplit1 := Finset.add_sum_erase A.localSet
        (fun i ↦ net.localExecPower i (Fstar.f0 i)) hi₀
      have hsplit2 := Finset.add_sum_erase A.localSet
        (fun i ↦ net.localExecPower i (F'.f0 i)) hi₀
      have herase : ∑ i ∈ A.localSet.erase i₀, net.localExecPower i (F'.f0 i) =
          ∑ i ∈ A.localSet.erase i₀, net.localExecPower i (Fstar.f0 i) :=
        Finset.sum_congr rfl (fun i hi ↦ by simp [F', (Finset.mem_erase.mp hi).1])
      have hi₀' : F'.f0 i₀ = net.fUeLocalMin i₀ := by simp [F']
      have hstrict : net.localExecPower i₀ (net.fUeLocalMin i₀) <
          net.localExecPower i₀ (Fstar.f0 i₀) :=
        (mul_lt_mul_iff_of_pos_left hwf.W1_pos).mp
          ((net.optimal_local_computing_capacity hwf i₀
            (hFeas.local_cap_bounds i₀ hi₀).1).2 hlt)
      rw [← hsplit1, ← hsplit2, herase, hi₀'] at hloc_le; linarith
    · let F' : ComputingAllocation N M :=
        { f0 := Fstar.f0, f := fun i j ↦ if j = j₀ then f_j i else Fstar.f i j }
      have hFeas' : net.IsProblem34Feasible A F' Z :=
        { uav_cap_le := fun j ↦ by
            dsimp only [F']; split_ifs with hjj
            · subst hjj; exact hf_j.1
            · exact hFeas.uav_cap_le j
          local_cap_bounds := hFeas.local_cap_bounds
          uav_alloc_ge := fun j i hi ↦ by
            dsimp only [F']; split_ifs with hjj
            · subst hjj; exact hf_j.2 i hi
            · exact hFeas.uav_alloc_ge j i hi }
      have hle := hOpt F' hFeas'
      rw [net.problem34Obj_eq_sum_uavCapSubproblemObj_add,
        net.problem34Obj_eq_sum_uavCapSubproblemObj_add] at hle
      have hsplit1 := Finset.add_sum_erase Finset.univ
        (fun j ↦ net.uavCapSubproblemObj A Z j (fun i ↦ Fstar.f i j)) (Finset.mem_univ j₀)
      have hsplit2 := Finset.add_sum_erase Finset.univ
        (fun j ↦ net.uavCapSubproblemObj A Z j (fun i ↦ F'.f i j)) (Finset.mem_univ j₀)
      have herase : ∑ j ∈ Finset.univ.erase j₀,
          net.uavCapSubproblemObj A Z j (fun i ↦ F'.f i j) =
          ∑ j ∈ Finset.univ.erase j₀,
            net.uavCapSubproblemObj A Z j (fun i ↦ Fstar.f i j) :=
        Finset.sum_congr rfl (fun j hj ↦ by dsimp only [F']; simp [(Finset.mem_erase.mp hj).1])
      have hj₀' : (fun i ↦ F'.f i j₀) = f_j := by ext i; simp [F']
      rw [← hsplit1, ← hsplit2, herase, hj₀'] at hle; linarith
  · rintro ⟨hloc, huav⟩ F hF
    rw [net.problem34Obj_eq_sum_uavCapSubproblemObj_add,
      net.problem34Obj_eq_sum_uavCapSubproblemObj_add]
    have hsum_uav := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦
      huav j (fun i ↦ F.f i j) ⟨hF.uav_cap_le j, hF.uav_alloc_ge j⟩)
    have hsum_loc : net.W1 * (∑ i ∈ A.localSet, net.localExecPower i (Fstar.f0 i)) ≤
        net.W1 * (∑ i ∈ A.localSet, net.localExecPower i (F.f0 i)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i hi ↦ ?_); rw [hloc i hi]
      exact (net.optimal_local_computing_capacity hwf i (hF.local_cap_bounds i hi).1).1
    linarith

/-! ### Marginal Transmit Power Function $h_{ij}$ and Inverse Function $h_{ij}^{-1}$ -/

/-- Marginal transmit power function
$h_{ij}(f_{ij}) = -\frac{(\ln 2) W_1 G_{ij} D_i F_i}{B(T f_{ij} - F_i)^2}
2^{\frac{D_i f_{ij}}{B(T f_{ij} - F_i)}}$. -/
noncomputable def MECNetwork.marginalTxPowerH (net : MECNetwork N M)
    (Z : UAVPlacement M) (i : Fin N) (j : Fin M) (f_ij : ℝ) : ℝ :=
  -(Real.log 2 * net.W1 * net.channelFactorG Z i j * net.D i * net.F i) /
    (net.B * (net.T * f_ij - net.F i) ^ 2) *
    (2 : ℝ) ^ (net.D i * f_ij / (net.B * (net.T * f_ij - net.F i)))

theorem MECNetwork.marginalTxPowerH_def (net : MECNetwork N M)
    (Z : UAVPlacement M) (i : Fin N) (j : Fin M) (f_ij : ℝ) :
    net.marginalTxPowerH Z i j f_ij =
      -(Real.log 2 * net.W1 * net.channelFactorG Z i j * net.D i * net.F i) /
        (net.B * (net.T * f_ij - net.F i) ^ 2) *
        (2 : ℝ) ^ (net.D i * f_ij / (net.B * (net.T * f_ij - net.F i))) := by rfl

/-- Exact derivative of the offloading power term
$f_{ij} \mapsto W_1 G_{ij} \left(2^{\frac{D_i f_{ij}}{B(T f_{ij} - F_i)}} - 1\right)$ on
$f_{ij} > F_i / T$ equals `marginalTxPowerH`. -/
theorem MECNetwork.hasDerivAt_uavTxTerm_eq_marginalTxPowerH
    {net : MECNetwork N M} (hwf : net.IsWellFormed) (Z : UAVPlacement M)
    (i : Fin N) (j : Fin M) {f_ij : ℝ} (hf : net.F i / net.T < f_ij) :
    HasDerivAt
      (fun x : ℝ ↦ net.W1 * net.channelFactorG Z i j *
        ((2 : ℝ) ^ (net.D i * x / (net.B * (net.T * x - net.F i))) - 1))
      (net.marginalTxPowerH Z i j f_ij) f_ij := by
  have hB : net.B ≠ 0 := ne_of_gt hwf.B_pos
  have hsub : net.T * f_ij - net.F i ≠ 0 := by have h1 := (div_lt_iff₀ hwf.T_pos).mp hf; linarith
  have hnum_deriv : HasDerivAt (fun x : ℝ ↦ net.D i * x) (net.D i) f_ij := by
    simpa using (hasDerivAt_id f_ij).const_mul (net.D i)
  have hden_deriv :
      HasDerivAt (fun x : ℝ ↦ net.B * (net.T * x - net.F i)) (net.B * net.T) f_ij := by
    have h1 : HasDerivAt (fun x : ℝ ↦ net.T * x - net.F i) net.T f_ij := by
      simpa using ((hasDerivAt_id f_ij).const_mul net.T).sub_const (net.F i)
    exact h1.const_mul net.B
  have hquot : HasDerivAt (fun x : ℝ ↦ net.D i * x / (net.B * (net.T * x - net.F i)))
      (-(net.D i * net.F i) / (net.B * (net.T * f_ij - net.F i) ^ 2)) f_ij := by
    refine (hnum_deriv.div hden_deriv (mul_ne_zero hB hsub)).congr_deriv ?_
    field_simp [hB, hsub]; ring
  have hrpow := ((hquot.const_rpow (by norm_num : (0 : ℝ) < 2)).sub_const 1).const_mul
    (net.W1 * net.channelFactorG Z i j)
  refine hrpow.congr_deriv ?_; rw [MECNetwork.marginalTxPowerH_def]; ring

/-- For every $f_{ij} > F_i / T$, the marginal transmit power $h_{ij}(f_{ij})$ is strictly
negative. -/
theorem MECNetwork.marginalTxPowerH_lt_zero {net : MECNetwork N M}
    {Z : UAVPlacement M} (hwf : net.IsWellFormed) (hZ : Z.InBounds net)
    (i : Fin N) (j : Fin M) {f_ij : ℝ} (hf : net.F i / net.T < f_ij) :
    net.marginalTxPowerH Z i j f_ij < 0 := by
  rw [MECNetwork.marginalTxPowerH_def]
  have hsub : 0 < net.T * f_ij - net.F i := by have h1 := (div_lt_iff₀ hwf.T_pos).mp hf; linarith
  have hnum : 0 < Real.log 2 * net.W1 * net.channelFactorG Z i j * net.D i * net.F i :=
    mul_pos (mul_pos (mul_pos (mul_pos (Real.log_pos (by norm_num)) hwf.W1_pos)
      (net.channelFactorG_pos hwf hZ i j)) (hwf.D_pos i)) (hwf.F_pos i)
  exact mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (neg_neg_of_pos hnum) (mul_pos hwf.B_pos (sq_pos_of_pos hsub)))
    (Real.rpow_pos_of_pos (by norm_num) _)

/-- The marginal transmit power function $h_{ij}$ is strictly increasing on $(F_i / T, \infty)$. -/
theorem MECNetwork.strictMonoOn_marginalTxPowerH {net : MECNetwork N M}
    {Z : UAVPlacement M} (hwf : net.IsWellFormed) (hZ : Z.InBounds net)
    (i : Fin N) (j : Fin M) :
    StrictMonoOn (net.marginalTxPowerH Z i j) (Set.Ioi (net.F i / net.T)) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  change net.F i / net.T < x₁ at hx₁; change net.F i / net.T < x₂ at hx₂
  have hT := hwf.T_pos; have hF := hwf.F_pos i; have hD := hwf.D_pos i; have hB := hwf.B_pos
  have hsub₁ : 0 < net.T * x₁ - net.F i := by have h1 := (div_lt_iff₀ hT).mp hx₁; linarith
  have hsub₂ : 0 < net.T * x₂ - net.F i := by have h1 := (div_lt_iff₀ hT).mp hx₂; linarith
  have hsub_lt : net.T * x₁ - net.F i < net.T * x₂ - net.F i := by nlinarith
  have hC : 0 < Real.log 2 * net.W1 * net.channelFactorG Z i j * net.D i * net.F i :=
    mul_pos (mul_pos (mul_pos (mul_pos (Real.log_pos (by norm_num)) hwf.W1_pos)
      (net.channelFactorG_pos hwf hZ i j)) hD) hF
  have hfac1 := div_lt_div_of_pos_left hC (mul_pos hB (sq_pos_of_pos hsub₁))
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hsub_lt (le_of_lt hsub₁) (by norm_num)) hB)
  have hexp_lt : net.D i * x₂ / (net.B * (net.T * x₂ - net.F i)) <
      net.D i * x₁ / (net.B * (net.T * x₁ - net.F i)) := by
    rw [div_lt_div_iff₀ (mul_pos hB hsub₂) (mul_pos hB hsub₁)]
    have hdiff : net.D i * x₁ * (net.B * (net.T * x₂ - net.F i)) -
        net.D i * x₂ * (net.B * (net.T * x₁ - net.F i)) =
        net.B * net.D i * net.F i * (x₂ - x₁) := by ring
    have := mul_pos (mul_pos (mul_pos hB hD) hF) (sub_pos.mpr hlt); linarith
  have hfac2 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp_lt
  have hprod := mul_lt_mul hfac1 (le_of_lt hfac2) (Real.rpow_pos_of_pos (by norm_num) _)
    (le_of_lt (div_pos hC (mul_pos hB (sq_pos_of_pos hsub₁))))
  simp only [MECNetwork.marginalTxPowerH_def, neg_div]; linarith

private theorem exists_marginalTxPowerH_eq_of_neg {net : MECNetwork N M}
    {Z : UAVPlacement M} (hwf : net.IsWellFormed) (hZ : Z.InBounds net)
    (i : Fin N) (j : Fin M) {y : ℝ} (hy : y < 0) :
    ∃ x > net.F i / net.T, net.marginalTxPowerH Z i j x = y := by
  have hT := hwf.T_pos; have hF := hwf.F_pos i; have hD := hwf.D_pos i; have hB := hwf.B_pos
  have hnegy : 0 < -y := neg_pos.mpr hy
  let C : ℝ := Real.log 2 * net.W1 * net.channelFactorG Z i j * net.D i * net.F i
  have hC : 0 < C := mul_pos (mul_pos (mul_pos (mul_pos (Real.log_pos (by norm_num)) hwf.W1_pos)
    (net.channelFactorG_pos hwf hZ i j)) hD) hF
  let δ₁ : ℝ := Real.sqrt (C / (net.B * (-y)))
  have hδ₁ : 0 < δ₁ := Real.sqrt_pos.mpr (div_pos hC (mul_pos hB hnegy))
  let x₁ : ℝ := net.F i / net.T + δ₁ / net.T
  have hx₁_gt : net.F i / net.T < x₁ := by dsimp [x₁]; linarith [div_pos hδ₁ hT]
  have hsub₁ : net.T * x₁ - net.F i = δ₁ := by dsimp [x₁]; field_simp [ne_of_gt hT]; ring
  have hden₁ : net.B * (net.T * x₁ - net.F i) ^ 2 = C / (-y) := by
    rw [hsub₁]; dsimp [δ₁]; rw [Real.sq_sqrt (le_of_lt (div_pos hC (mul_pos hB hnegy)))]
    field_simp [ne_of_gt hB, ne_of_gt hnegy]
  have hexp₁ : 0 < net.D i * x₁ / (net.B * (net.T * x₁ - net.F i)) := by
    rw [hsub₁]; exact div_pos (mul_pos hD (lt_trans (div_pos hF hT) hx₁_gt)) (mul_pos hB hδ₁)
  have hrpow₁ := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hexp₁
  have hh₁ : net.marginalTxPowerH Z i j x₁ < y := by
    rw [MECNetwork.marginalTxPowerH_def]
    change -C / (net.B * (net.T * x₁ - net.F i) ^ 2) *
      (2 : ℝ) ^ (net.D i * x₁ / (net.B * (net.T * x₁ - net.F i))) < y
    rw [hden₁]; have hdiv : -C / (C / -y) = y := by field_simp [ne_of_gt hC, ne_of_gt hnegy]
    rw [hdiv]; nlinarith
  let M₀ : ℝ := (2 : ℝ) ^ (2 * net.D i / (net.B * net.T))
  have hM₀ : 0 < M₀ := Real.rpow_pos_of_pos (by norm_num) _
  let δ₂ : ℝ := Real.sqrt (2 * C * M₀ / (net.B * (-y)))
  have hδ₂ : 0 < δ₂ :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos two_pos hC) hM₀) (mul_pos hB hnegy))
  let x₂ : ℝ := max x₁ (2 * net.F i / net.T + δ₂ / net.T)
  have hx₁_le_x₂ : x₁ ≤ x₂ := le_max_left _ _
  have hx₂_ge_base : 2 * net.F i / net.T + δ₂ / net.T ≤ x₂ := le_max_right _ _
  have hx₂_ge_2F : 2 * net.F i / net.T ≤ x₂ := by linarith [div_pos hδ₂ hT]
  have hsub₂_ge_δ₂ : δ₂ ≤ net.T * x₂ - net.F i := by
    have h1 : net.T * (2 * net.F i / net.T + δ₂ / net.T) - net.F i = net.F i + δ₂ := by
      field_simp [ne_of_gt hT]; ring
    have := mul_le_mul_of_nonneg_left hx₂_ge_base (le_of_lt hT); linarith
  have hsub₂_pos : 0 < net.T * x₂ - net.F i := lt_of_lt_of_le hδ₂ hsub₂_ge_δ₂
  have hexp₂_le : net.D i * x₂ / (net.B * (net.T * x₂ - net.F i)) ≤
      2 * net.D i / (net.B * net.T) := by
    rw [div_le_div_iff₀ (mul_pos hB hsub₂_pos) (mul_pos hB hT)]
    have h2F := (div_le_iff₀ hT).mp hx₂_ge_2F; have hDB := mul_pos hD hB; nlinarith
  have hrpow₂_le := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp₂_le
  have hden₂_ge : 2 * C * M₀ / (-y) ≤ net.B * (net.T * x₂ - net.F i) ^ 2 := by
    have := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_of_lt hδ₂) hsub₂_ge_δ₂ 2) (le_of_lt hB)
    have hδ₂_sq : net.B * δ₂ ^ 2 = 2 * C * M₀ / (-y) := by
      dsimp [δ₂]; rw [Real.sq_sqrt (by positivity)]; field_simp [ne_of_gt hB, ne_of_gt hnegy]
    linarith
  have hh₂ : y < net.marginalTxPowerH Z i j x₂ := by
    rw [MECNetwork.marginalTxPowerH_def]
    change y < -C / (net.B * (net.T * x₂ - net.F i) ^ 2) *
      (2 : ℝ) ^ (net.D i * x₂ / (net.B * (net.T * x₂ - net.F i)))
    have hfrac_le : C / (net.B * (net.T * x₂ - net.F i) ^ 2) ≤ (-y) / (2 * M₀) := by
      rw [div_le_div_iff₀ (mul_pos hB (sq_pos_of_pos hsub₂_pos)) (mul_pos two_pos hM₀)]
      have h1 := (div_le_iff₀ hnegy).mp hden₂_ge; linarith
    have hprod_le := mul_le_mul hfrac_le hrpow₂_le
      (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
      (le_of_lt (div_pos hnegy (mul_pos two_pos hM₀)))
    have hsimp : ((-y) / (2 * M₀)) * M₀ = (-y) / 2 := by field_simp [ne_of_gt hM₀]
    rw [hsimp] at hprod_le; rw [neg_div, neg_mul]; linarith
  have hcont : ContinuousOn (net.marginalTxPowerH Z i j) (Set.Icc x₁ x₂) := fun x hx ↦ by
    have hx_gt : net.F i / net.T < x := lt_of_lt_of_le hx₁_gt hx.1
    have hsub_ne : net.T * x - net.F i ≠ 0 := by have h1 := (div_lt_iff₀ hT).mp hx_gt; linarith
    have hfun : net.marginalTxPowerH Z i j = fun t ↦
        -(Real.log 2 * net.W1 * net.channelFactorG Z i j * net.D i * net.F i) /
          (net.B * (net.T * t - net.F i) ^ 2) *
          (2 : ℝ) ^ (net.D i * t / (net.B * (net.T * t - net.F i))) := by
      ext t; exact net.marginalTxPowerH_def Z i j t
    rw [hfun]
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ ?_)
    · exact ContinuousAt.div continuousAt_const
        (continuousAt_const.mul
          ((continuousAt_const.mul continuousAt_id).sub continuousAt_const |>.pow 2))
        (mul_ne_zero (ne_of_gt hB) (pow_ne_zero 2 hsub_ne))
    · exact ContinuousAt.rpow continuousAt_const
        (ContinuousAt.div (continuousAt_const.mul continuousAt_id)
          (continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).sub continuousAt_const))
          (mul_ne_zero (ne_of_gt hB) hsub_ne)) (Or.inl (by norm_num))
  rcases intermediate_value_Icc hx₁_le_x₂ hcont ⟨le_of_lt hh₁, le_of_lt hh₂⟩ with ⟨x, hx_mem, hxy⟩
  exact ⟨x, lt_of_lt_of_le hx₁_gt hx_mem.1, hxy⟩

/-- Inverse function $h_{ij}^{-1} : (-\infty, 0) \to (F_i / T, \infty)$ of `marginalTxPowerH`. -/
noncomputable def MECNetwork.marginalTxPowerHInv (net : MECNetwork N M)
    (Z : UAVPlacement M) (i : Fin N) (j : Fin M) (y : ℝ) : ℝ := by
  classical
  exact if h : ∃ x > net.F i / net.T, net.marginalTxPowerH Z i j x = y then
    Classical.choose h else net.F i / net.T + 1

theorem MECNetwork.marginalTxPowerHInv_def (net : MECNetwork N M)
    (Z : UAVPlacement M) (i : Fin N) (j : Fin M) (y : ℝ) :
    net.marginalTxPowerHInv Z i j y = by
      classical
      exact if h : ∃ x > net.F i / net.T, net.marginalTxPowerH Z i j x = y then
        Classical.choose h else net.F i / net.T + 1 := by rfl

/-- For every $y \in \mathbb{R}$, the inverse value $h_{ij}^{-1}(y)$ strictly exceeds
$f_{i0,\min} = F_i / T$. -/
theorem MECNetwork.fUeLocalMin_lt_marginalTxPowerHInv
    (net : MECNetwork N M) (Z : UAVPlacement M) (i : Fin N) (j : Fin M) (y : ℝ) :
    net.F i / net.T < net.marginalTxPowerHInv Z i j y := by
  classical
  rw [MECNetwork.marginalTxPowerHInv_def]
  by_cases h : ∃ x > net.F i / net.T, net.marginalTxPowerH Z i j x = y
  · simp only [h, ↓reduceDIte]; exact (Classical.choose_spec h).1
  · simp only [h, ↓reduceDIte]; linarith

/-- Right-inverse identity $h_{ij}(h_{ij}^{-1}(y)) = y$ for all $y < 0$. -/
theorem MECNetwork.marginalTxPowerH_marginalTxPowerHInv
    {net : MECNetwork N M} {Z : UAVPlacement M} (hwf : net.IsWellFormed) (hZ : Z.InBounds net)
    (i : Fin N) (j : Fin M) {y : ℝ} (hy : y < 0) :
    net.marginalTxPowerH Z i j (net.marginalTxPowerHInv Z i j y) = y := by
  classical
  have hex := exists_marginalTxPowerH_eq_of_neg hwf hZ i j hy
  rw [MECNetwork.marginalTxPowerHInv_def]
  simp only [hex, ↓reduceDIte]; exact (Classical.choose_spec hex).2

/-- Left-inverse identity $h_{ij}^{-1}(h_{ij}(f_{ij})) = f_{ij}$ for all $f_{ij} > F_i / T$. -/
theorem MECNetwork.marginalTxPowerHInv_marginalTxPowerH
    {net : MECNetwork N M} {Z : UAVPlacement M} (hwf : net.IsWellFormed) (hZ : Z.InBounds net)
    (i : Fin N) (j : Fin M) {f_ij : ℝ} (hf : net.F i / net.T < f_ij) :
    net.marginalTxPowerHInv Z i j (net.marginalTxPowerH Z i j f_ij) = f_ij :=
  (net.strictMonoOn_marginalTxPowerH hwf hZ i j).injOn
    (net.fUeLocalMin_lt_marginalTxPowerHInv Z i j _) hf
    (net.marginalTxPowerH_marginalTxPowerHInv hwf hZ i j
      (net.marginalTxPowerH_lt_zero hwf hZ i j hf))

/-- The inverse marginal function $h_{ij}^{-1}$ is strictly increasing on $(-\infty, 0)$. -/
theorem MECNetwork.strictMonoOn_marginalTxPowerHInv
    {net : MECNetwork N M} {Z : UAVPlacement M}
    (hwf : net.IsWellFormed) (hZ : Z.InBounds net) (i : Fin N) (j : Fin M) :
    StrictMonoOn (net.marginalTxPowerHInv Z i j) (Set.Iio 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt; change y₁ < 0 at hy₁; change y₂ < 0 at hy₂
  by_contra hnot; push Not at hnot
  have hle := (net.strictMonoOn_marginalTxPowerH hwf hZ i j).monotoneOn
    (net.fUeLocalMin_lt_marginalTxPowerHInv Z i j y₂)
    (net.fUeLocalMin_lt_marginalTxPowerHInv Z i j y₁) hnot
  rw [net.marginalTxPowerH_marginalTxPowerHInv hwf hZ i j hy₁,
    net.marginalTxPowerH_marginalTxPowerHInv hwf hZ i j hy₂] at hle; linarith

/-- The inverse marginal function $h_{ij}^{-1}$ is continuous on $(-\infty, 0)$. -/
theorem MECNetwork.continuousOn_marginalTxPowerHInv
    {net : MECNetwork N M} {Z : UAVPlacement M}
    (hwf : net.IsWellFormed) (hZ : Z.InBounds net) (i : Fin N) (j : Fin M) :
    ContinuousOn (net.marginalTxPowerHInv Z i j) (Set.Iio 0) := by
  rw [Metric.continuousOn_iff]; intro y₀ hy₀ ε hε; change y₀ < 0 at hy₀
  let x₀ := net.marginalTxPowerHInv Z i j y₀
  have hx₀ := net.fUeLocalMin_lt_marginalTxPowerHInv Z i j y₀
  have hy₀_eq := net.marginalTxPowerH_marginalTxPowerHInv hwf hZ i j hy₀
  let x_low := max ((net.F i / net.T + x₀) / 2) (x₀ - ε / 2)
  let x_high := x₀ + ε / 2
  have hx_low_gt : net.F i / net.T < x_low := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hx_low_lt : x_low < x₀ := max_lt (by linarith) (by linarith)
  have hx_high_gt : x₀ < x_high := by dsimp [x_high]; linarith
  have hx_high_gt_F : net.F i / net.T < x_high := lt_trans hx₀ hx_high_gt
  have hh_low : net.marginalTxPowerH Z i j x_low < y₀ := by
    rw [← hy₀_eq]; exact net.strictMonoOn_marginalTxPowerH hwf hZ i j hx_low_gt hx₀ hx_low_lt
  have hh_high : y₀ < net.marginalTxPowerH Z i j x_high := by
    rw [← hy₀_eq]; exact net.strictMonoOn_marginalTxPowerH hwf hZ i j hx₀ hx_high_gt_F hx_high_gt
  let δ := min (y₀ - net.marginalTxPowerH Z i j x_low) (net.marginalTxPowerH Z i j x_high - y₀)
  refine ⟨δ, lt_min (sub_pos.mpr hh_low) (sub_pos.mpr hh_high), fun y hy hdist ↦ ?_⟩
  change y < 0 at hy; rw [Real.dist_eq] at hdist ⊢
  have hy_gt : net.marginalTxPowerH Z i j x_low < y := by
    have := min_le_left (y₀ - net.marginalTxPowerH Z i j x_low)
      (net.marginalTxPowerH Z i j x_high - y₀)
    have := lt_of_le_of_lt (le_abs_self (y₀ - y)) (by rwa [abs_sub_comm]); linarith
  have hy_lt : y < net.marginalTxPowerH Z i j x_high := by
    have := min_le_right (y₀ - net.marginalTxPowerH Z i j x_low)
      (net.marginalTxPowerH Z i j x_high - y₀)
    have := lt_of_le_of_lt (le_abs_self (y - y₀)) hdist; linarith
  have hinv_gt : x_low < net.marginalTxPowerHInv Z i j y := by
    rw [← net.marginalTxPowerHInv_marginalTxPowerH hwf hZ i j hx_low_gt]
    exact net.strictMonoOn_marginalTxPowerHInv hwf hZ i j
      (net.marginalTxPowerH_lt_zero hwf hZ i j hx_low_gt) hy hy_gt
  have hinv_lt : net.marginalTxPowerHInv Z i j y < x_high := by
    rw [← net.marginalTxPowerHInv_marginalTxPowerH hwf hZ i j hx_high_gt_F]
    exact net.strictMonoOn_marginalTxPowerHInv hwf hZ i j hy
      (net.marginalTxPowerH_lt_zero hwf hZ i j hx_high_gt_F) hy_lt
  have hx_low_ge : x₀ - ε / 2 ≤ x_low := le_max_right _ _
  dsimp [x₀, x_high] at hinv_lt hx_low_ge; rw [abs_lt]; constructor <;> linarith


export MECNetwork
  (fUeLocalMin_lt_fUavAllocMin optimalTransmitPower_le_pUeMax_iff_fUavAllocMin_le
   problem34Obj problem34Obj_def IsProblem34Feasible isProblem34Feasible_iff
   problem34FeasibleSet problem34FeasibleSet_def mem_problem34FeasibleSet
   uav_power_and_cap_le_iff_sum_le_barFUavMax
   isProblem22Feasible_optimalPowerAlloc_iff_isProblem34Feasible
   sumPowerObj_optimalTransmitPower_eq_problem34Obj_add offloadExponent_eq_add
   convexOn_two_rpow_offload_sub_one uavCapSubproblemObj uavCapSubproblemObj_def
   IsUavCapSubproblemFeasible isUavCapSubproblemFeasible_def isUavCapSubproblemFeasible_iff
   uavCapSubproblemFeasibleSet uavCapSubproblemFeasibleSet_def mem_uavCapSubproblemFeasibleSet
   convex_uavCapSubproblemFeasibleSet convexOn_uavCapSubproblemObj problem37_isConvex
   convex_problem34FeasibleSet problem34Obj_eq_sum_uavCapSubproblemObj_add
   convexOn_problem34Obj problem34_isConvex optimal_local_computing_capacity
   problem34_optimal_iff_local_and_uav_optimal marginalTxPowerH marginalTxPowerH_def
   hasDerivAt_uavTxTerm_eq_marginalTxPowerH marginalTxPowerH_lt_zero strictMonoOn_marginalTxPowerH
   marginalTxPowerHInv marginalTxPowerHInv_def fUeLocalMin_lt_marginalTxPowerHInv
   marginalTxPowerH_marginalTxPowerHInv marginalTxPowerHInv_marginalTxPowerH
   strictMonoOn_marginalTxPowerHInv continuousOn_marginalTxPowerHInv)

end Papers.arxiv_1902_03158
