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

public import Papers.arxiv_1902_03158.SystemModel

/-!
# Optimal Power Control for UAV-Enabled MEC Networks

This module formalizes the optimal uplink power control subproblem (Section III-B, Lemma 1, Eq.
(38), and Appendix B, Eq. (B.1)) from Zhaohui Yang, Cunhua Pan, Kezhi Wang, and Mohammad
Shikh-Bahaei, *"Energy Efficient Resource Allocation in UAV-Enabled Mobile Edge Computing
Networks"* (`arXiv:1902.03158v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1902_03158.MECNetwork.offloadRate_eq_B_mul_logb_channelFactorG`,
  `MECNetwork.offloadRate_pos`, `MECNetwork.optimalTransmitPower_pos`, and
  `MECNetwork.fUeLocalMin_lt_of_uavTaskLatency_le`: Rate identity in terms of the geometric
  channel factor $G_{ij}$, positivity of the offloading data rate and optimal transmit power, and
  the strict computing capacity lower bound $f_{ij} > F_i / T$ implied by latency feasibility.
- `Papers.arxiv_1902_03158.MECNetwork.uavTaskLatency_le_iff_optimalTransmitPower_le`,
  `MECNetwork.uavTaskLatency_eq_iff_eq_optimalTransmitPower`,
  `MECNetwork.combinedLatency_le_iff_optimalTransmitPower_le`, and
  `MECNetwork.combinedLatency_eq_iff_eq_optimalTransmitPower`: Equivalence of the per-link and
  combined latency constraints (and latency tightness) with the closed-form transmit power bound
  $p_{ij}^* \le p_{ij}$ (and $p_{ij} = p_{ij}^*$).
- `Papers.arxiv_1902_03158.MECNetwork.optimalPowerAlloc`,
  `MECNetwork.sumPowerObj_optimalPowerAlloc_eq`,
  `MECNetwork.lemma1_optimal_power_control`,
  `MECNetwork.lemma1_eq_optimalTransmitPower_of_isMin`, and
  `MECNetwork.lemma1_eq_optimalTransmitPower_of_joint_isMin`: Closed-form optimal power allocation
  matrix, feasibility preservation, strict objective dominance, and necessity of latency equality
  and $p_{ij} = p_{ij}^*$ at any power-minimizing feasible solution (Lemma 1).

## Source correspondence

- Section III-B, Lemma 1, Eq. (38) (`uav_association_computing_location0213-v3.tex`, lines 635–673)
  and Appendix B, Eq. (B.1) (lines 1279–1291):
  `MECNetwork.uavTaskLatency_le_iff_optimalTransmitPower_le`,
  `MECNetwork.combinedLatency_le_iff_optimalTransmitPower_le`,
  `MECNetwork.combinedLatency_eq_iff_eq_optimalTransmitPower`,
  `MECNetwork.optimalPowerAlloc`, `MECNetwork.lemma1_optimal_power_control`,
  `MECNetwork.lemma1_eq_optimalTransmitPower_of_isMin`,
  `MECNetwork.lemma1_eq_optimalTransmitPower_of_joint_isMin`.

## Formalization notes

- Lemma 1 (line 657) and Appendix B (line 1283) refer to constraints `(24b)` where the latency
  constraints `(24d)` of Problem (24) are intended.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1902_03158

variable {N M : ℕ}

/-! ### Offloading Data Rate and Latency-Power Equivalence -/

/-- Expression of the uplink offloading data rate $r_{ij}$ in terms of the geometric channel factor
$G_{ij}$. -/
theorem MECNetwork.offloadRate_eq_B_mul_logb_channelFactorG
    (net : MECNetwork N M) (Z : UAVPlacement M) (P : PowerAllocation N M)
    (i : Fin N) (j : Fin M) :
    net.offloadRate Z P i j = net.B * Real.logb 2 (1 + P i j / net.channelFactorG Z i j) := by
  rw [MECNetwork.offloadRate_def, MECNetwork.channelFactorG_def, one_div,
    inv_mul_eq_div, div_div_eq_mul_div, mul_comm (P i j)]

/-- For an active offloading link with $P_{ij} > 0$, the uplink offloading data rate $r_{ij}$ is
strictly positive. -/
theorem MECNetwork.offloadRate_pos {net : MECNetwork N M} {Z : UAVPlacement M}
    (hwf : net.IsWellFormed) (hZ : Z.InBounds net) {P : PowerAllocation N M}
    {i : Fin N} {j : Fin M} (hP : 0 < P i j) : 0 < net.offloadRate Z P i j := by
  rw [net.offloadRate_eq_B_mul_logb_channelFactorG]
  have hdiv := div_pos hP (net.channelFactorG_pos hwf hZ i j)
  exact mul_pos hwf.B_pos (Real.logb_pos (by norm_num) (by linarith))

/-- When the allocated UAV computing capacity satisfies $f_{ij} > F_i / T$, the closed-form optimal
transmit power $p_{ij}^*$ is strictly positive. -/
theorem MECNetwork.optimalTransmitPower_pos {net : MECNetwork N M}
    {Z : UAVPlacement M} (hwf : net.IsWellFormed) (hZ : Z.InBounds net)
    (F : ComputingAllocation N M) {i : Fin N} {j : Fin M}
    (hf : net.F i / net.T < F.f i j) : 0 < net.optimalTransmitPower F Z i j := by
  rw [net.optimalTransmitPower_eq_channelFactorG_mul]
  have hf_pos : 0 < F.f i j := lt_trans (div_pos (hwf.F_pos i) hwf.T_pos) hf
  have hsub : 0 < net.T * F.f i j - net.F i := by
    have h1 := (div_lt_iff₀ hwf.T_pos).mp hf; linarith
  exact mul_pos (net.channelFactorG_pos hwf hZ i j)
    (sub_pos.mpr (Real.one_lt_rpow (by norm_num)
      (div_pos (mul_pos (hwf.D_pos i) hf_pos) (mul_pos hwf.B_pos hsub))))

/-- Any offloading pair $(i, j)$ with $f_{ij} > 0$, $p_{ij} > 0$, and offloading latency
$C_{ij} \le T$ necessarily satisfies $f_{ij} > F_i / T$. -/
theorem MECNetwork.fUeLocalMin_lt_of_uavTaskLatency_le {net : MECNetwork N M}
    {Z : UAVPlacement M} (hwf : net.IsWellFormed) (hZ : Z.InBounds net)
    {F : ComputingAllocation N M} {P : PowerAllocation N M} {i : Fin N} {j : Fin M}
    (hf : 0 < F.f i j) (hP : 0 < P i j) (hlat : net.uavTaskLatency F P Z i j ≤ net.T) :
    net.F i / net.T < F.f i j := by
  rw [MECNetwork.uavTaskLatency_def] at hlat
  have htr := div_pos (hwf.D_pos i) (net.offloadRate_pos hwf hZ hP)
  have h1 := (div_lt_iff₀ hf).mp (by linarith : net.F i / F.f i j < net.T)
  rw [div_lt_iff₀ hwf.T_pos]; linarith

/-- Equivalence between the per-link UAV task latency bound $C_{ij} \le T$ and the closed-form
transmit power lower bound $p_{ij}^* \le p_{ij}$ when $f_{ij} > F_i / T$ and $p_{ij} > 0$. -/
theorem MECNetwork.uavTaskLatency_le_iff_optimalTransmitPower_le
    {net : MECNetwork N M} {Z : UAVPlacement M}
    (hwf : net.IsWellFormed) (hZ : Z.InBounds net) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) {i : Fin N} {j : Fin M}
    (hf : net.F i / net.T < F.f i j) (hP : 0 < P i j) :
    net.uavTaskLatency F P Z i j ≤ net.T ↔ net.optimalTransmitPower F Z i j ≤ P i j := by
  have hG : 0 < net.channelFactorG Z i j := net.channelFactorG_pos hwf hZ i j
  have hf_pos : 0 < F.f i j := lt_trans (div_pos (hwf.F_pos i) hwf.T_pos) hf
  have hsub : 0 < net.T * F.f i j - net.F i := by
    have h1 := (div_lt_iff₀ hwf.T_pos).mp hf; linarith
  have hr : 0 < net.offloadRate Z P i j := net.offloadRate_pos hwf hZ hP
  have h1p : 0 < 1 + P i j / net.channelFactorG Z i j := by positivity
  rw [MECNetwork.uavTaskLatency_def, net.optimalTransmitPower_eq_channelFactorG_mul]
  have hsub_div : net.T - net.F i / F.f i j = (net.T * F.f i j - net.F i) / F.f i j := by
    field_simp [ne_of_gt hf_pos]
  rw [← le_sub_iff_add_le, hsub_div, div_le_div_iff₀ hr hf_pos,
    net.offloadRate_eq_B_mul_logb_channelFactorG]
  have hstep2 : net.D i * F.f i j ≤ (net.T * F.f i j - net.F i) *
        (net.B * Real.logb 2 (1 + P i j / net.channelFactorG Z i j)) ↔
      net.D i * F.f i j / (net.B * (net.T * F.f i j - net.F i)) ≤
        Real.logb 2 (1 + P i j / net.channelFactorG Z i j) := by
    rw [div_le_iff₀ (mul_pos hwf.B_pos hsub)]; constructor <;> intro h <;> linarith
  rw [hstep2, Real.le_logb_iff_rpow_le (by norm_num) h1p, ← sub_le_iff_le_add',
    le_div_iff₀ hG, mul_comm]

/-- Equivalence between per-link UAV task latency equality $C_{ij} = T$ and optimal transmit power
equality $p_{ij} = p_{ij}^*$ when $f_{ij} > F_i / T$ and $p_{ij} > 0$. -/
theorem MECNetwork.uavTaskLatency_eq_iff_eq_optimalTransmitPower
    {net : MECNetwork N M} {Z : UAVPlacement M}
    (hwf : net.IsWellFormed) (hZ : Z.InBounds net) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) {i : Fin N} {j : Fin M}
    (hf : net.F i / net.T < F.f i j) (hP : 0 < P i j) :
    net.uavTaskLatency F P Z i j = net.T ↔ P i j = net.optimalTransmitPower F Z i j := by
  have hG : 0 < net.channelFactorG Z i j := net.channelFactorG_pos hwf hZ i j
  have hf_pos : 0 < F.f i j := lt_trans (div_pos (hwf.F_pos i) hwf.T_pos) hf
  have hsub : 0 < net.T * F.f i j - net.F i := by
    have h1 := (div_lt_iff₀ hwf.T_pos).mp hf; linarith
  have hr : 0 < net.offloadRate Z P i j := net.offloadRate_pos hwf hZ hP
  have h1p : 0 < 1 + P i j / net.channelFactorG Z i j := by positivity
  rw [MECNetwork.uavTaskLatency_def, net.optimalTransmitPower_eq_channelFactorG_mul]
  have hsub_div : net.T - net.F i / F.f i j = (net.T * F.f i j - net.F i) / F.f i j := by
    field_simp [ne_of_gt hf_pos]
  rw [← eq_sub_iff_add_eq, hsub_div, div_eq_div_iff (ne_of_gt hr) (ne_of_gt hf_pos),
    net.offloadRate_eq_B_mul_logb_channelFactorG]
  have hstep2 : net.D i * F.f i j = (net.T * F.f i j - net.F i) *
        (net.B * Real.logb 2 (1 + P i j / net.channelFactorG Z i j)) ↔
      Real.logb 2 (1 + P i j / net.channelFactorG Z i j) =
        net.D i * F.f i j / (net.B * (net.T * F.f i j - net.F i)) := by
    rw [eq_div_iff (ne_of_gt (mul_pos hwf.B_pos hsub))]; constructor <;> intro h <;> linarith
  rw [hstep2, Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) h1p,
    ← sub_eq_iff_eq_add', eq_comm, div_eq_iff (ne_of_gt hG), mul_comm]

/-- For an associated UE $i \in \mathcal{N}_j$ under binary and exclusive association, the combined
latency constraint holds if and only if $p_{ij}^* \le p_{ij}$. -/
theorem MECNetwork.combinedLatency_le_iff_optimalTransmitPower_le
    {net : MECNetwork N M} {Z : UAVPlacement M}
    (hwf : net.IsWellFormed) (hZ : Z.InBounds net)
    {A : UserAssociation N M} (hbin : A.IsBinary) (hexc : A.IsExclusive)
    (F : ComputingAllocation N M) (P : PowerAllocation N M)
    {i : Fin N} {j : Fin M} (hi : i ∈ A.assocSet j)
    (hf : net.F i / net.T < F.f i j) (hP : 0 < P i j) :
    net.combinedLatency A F P Z i ≤ net.T ↔ net.optimalTransmitPower F Z i j ≤ P i j := by
  have hj : A.a i j = 1 := (A.mem_assocSet j i).mp hi
  rw [net.combinedLatency_eq_uavTaskLatency A F P Z hj (A.a0_eq_zero_of_a_eq_one hbin hexc hj)
    (fun l hlj ↦ A.a_eq_zero_of_a_eq_one_of_ne hbin hexc hj hlj)]
  exact net.uavTaskLatency_le_iff_optimalTransmitPower_le hwf hZ F P hf hP

/-- For an associated UE $i \in \mathcal{N}_j$ under binary and exclusive association, the combined
latency equals the deadline $T$ if and only if $p_{ij} = p_{ij}^*$. -/
theorem MECNetwork.combinedLatency_eq_iff_eq_optimalTransmitPower
    {net : MECNetwork N M} {Z : UAVPlacement M}
    (hwf : net.IsWellFormed) (hZ : Z.InBounds net)
    {A : UserAssociation N M} (hbin : A.IsBinary) (hexc : A.IsExclusive)
    (F : ComputingAllocation N M) (P : PowerAllocation N M)
    {i : Fin N} {j : Fin M} (hi : i ∈ A.assocSet j)
    (hf : net.F i / net.T < F.f i j) (hP : 0 < P i j) :
    net.combinedLatency A F P Z i = net.T ↔ P i j = net.optimalTransmitPower F Z i j := by
  have hj : A.a i j = 1 := (A.mem_assocSet j i).mp hi
  rw [net.combinedLatency_eq_uavTaskLatency A F P Z hj (A.a0_eq_zero_of_a_eq_one hbin hexc hj)
    (fun l hlj ↦ A.a_eq_zero_of_a_eq_one_of_ne hbin hexc hj hlj)]
  exact net.uavTaskLatency_eq_iff_eq_optimalTransmitPower hwf hZ F P hf hP

/-! ### Closed-Form Optimal Power Allocation and Optimality Characterization -/

/-- Optimal power allocation matrix $P^*$ assigning $p_{ij}^*$ to every active associated link
$(i, j)$ with $a_{ij} = 1$ and $0$ to inactive links. -/
noncomputable def MECNetwork.optimalPowerAlloc (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (Z : UAVPlacement M) :
    PowerAllocation N M :=
  fun i j ↦ if A.a i j = 1 then net.optimalTransmitPower F Z i j else 0

theorem MECNetwork.optimalPowerAlloc_def (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (Z : UAVPlacement M)
    (i : Fin N) (j : Fin M) :
    net.optimalPowerAlloc A F Z i j =
      if A.a i j = 1 then net.optimalTransmitPower F Z i j else 0 := by rfl

@[simp] theorem MECNetwork.optimalPowerAlloc_of_mem_assocSet
    (net : MECNetwork N M) (A : UserAssociation N M) (F : ComputingAllocation N M)
    (Z : UAVPlacement M) {i : Fin N} {j : Fin M} (hi : i ∈ A.assocSet j) :
    net.optimalPowerAlloc A F Z i j = net.optimalTransmitPower F Z i j := by
  have hj : A.a i j = 1 := (A.mem_assocSet j i).mp hi
  simp [MECNetwork.optimalPowerAlloc_def, hj]

/-- For an unassociated pair $i \notin \mathcal{N}_j$, `optimalPowerAlloc` assigns zero power. -/
theorem MECNetwork.optimalPowerAlloc_of_notMem_assocSet
    (net : MECNetwork N M) (A : UserAssociation N M) (F : ComputingAllocation N M)
    (Z : UAVPlacement M) {i : Fin N} {j : Fin M} (hi : i ∉ A.assocSet j) :
    net.optimalPowerAlloc A F Z i j = 0 := by
  have hj : A.a i j ≠ 1 := mt (A.mem_assocSet j i).mpr hi
  simp [MECNetwork.optimalPowerAlloc_def, hj]

/-- Under binary association, `optimalPowerAlloc` and `optimalTransmitPower` produce identical
values in the sum power objective. -/
theorem MECNetwork.sumPowerObj_optimalPowerAlloc_eq (net : MECNetwork N M)
    {A : UserAssociation N M} (hbin : A.IsBinary) (F : ComputingAllocation N M)
    (Z : UAVPlacement M) :
    net.sumPowerObj A F (net.optimalPowerAlloc A F Z) Z =
      net.sumPowerObj A F (net.optimalTransmitPower F Z) Z := by
  rw [MECNetwork.sumPowerObj_def, MECNetwork.sumPowerObj_def]
  have hsum : ∑ i : Fin N, ∑ j : Fin M, A.a i j * net.optimalPowerAlloc A F Z i j =
      ∑ i : Fin N, ∑ j : Fin M, A.a i j * net.optimalTransmitPower F Z i j :=
    Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ by
      rw [MECNetwork.optimalPowerAlloc_def]; rcases hbin.2 i j with h | h <;> simp [h]))
  rw [hsum]

/-- Optimal power control theorem: for any fixed binary and exclusive association $A$, computing
allocation $F$, and placement $Z$ that admit a feasible power allocation $P$, the closed-form power
allocation $P^*$ from `optimalPowerAlloc` satisfies $f_{ij} > F_i / T$, $p_{ij}^* \le p_{ij}$,
latency equality, full joint feasibility, and sum power objective dominance (with strict inequality
whenever $p_{ij} > p_{ij}^*$ for some active link). -/
theorem MECNetwork.lemma1_optimal_power_control {net : MECNetwork N M}
    (hwf : net.IsWellFormed) {A : UserAssociation N M} {F : ComputingAllocation N M}
    {P : PowerAllocation N M} {Z : UAVPlacement M} (hfeas : net.IsProblem22Feasible A F P Z) :
    (∀ j : Fin M, ∀ i ∈ A.assocSet j,
      net.F i / net.T < F.f i j ∧ net.optimalTransmitPower F Z i j ≤ P i j) ∧
    (∀ j : Fin M, ∀ i ∈ A.assocSet j,
      net.combinedLatency A F (net.optimalPowerAlloc A F Z) Z i = net.T) ∧
    net.IsProblem22Feasible A F (net.optimalPowerAlloc A F Z) Z ∧
    net.sumPowerObj A F (net.optimalPowerAlloc A F Z) Z ≤ net.sumPowerObj A F P Z ∧
    ((∃ j : Fin M, ∃ i ∈ A.assocSet j, net.optimalTransmitPower F Z i j < P i j) →
      net.sumPowerObj A F (net.optimalPowerAlloc A F Z) Z < net.sumPowerObj A F P Z) := by
  have hbin := hfeas.binary; have hexc := hfeas.exclusive; have hZ := hfeas.placement_bounds
  have hbound : ∀ j : Fin M, ∀ i ∈ A.assocSet j,
      net.F i / net.T < F.f i j ∧ net.optimalTransmitPower F Z i j ≤ P i j := fun j i hi ↦ by
    have hj : A.a i j = 1 := (A.mem_assocSet j i).mp hi
    have hlat : net.uavTaskLatency F P Z i j ≤ net.T := by
      have h1 := hfeas.latency_le i
      rwa [net.combinedLatency_eq_uavTaskLatency A F P Z hj
        (A.a0_eq_zero_of_a_eq_one hbin hexc hj)
        (fun l hlj ↦ A.a_eq_zero_of_a_eq_one_of_ne hbin hexc hj hlj)] at h1
    have hf := net.fUeLocalMin_lt_of_uavTaskLatency_le hwf hZ
      (hfeas.f_pos_of_assoc i j hj) (hfeas.p_pos_of_assoc i j hj) hlat
    exact ⟨hf, (net.uavTaskLatency_le_iff_optimalTransmitPower_le hwf hZ F P hf
      (hfeas.p_pos_of_assoc i j hj)).mp hlat⟩
  have hlat_eq : ∀ j : Fin M, ∀ i ∈ A.assocSet j,
      net.combinedLatency A F (net.optimalPowerAlloc A F Z) Z i = net.T := fun j i hi ↦ by
    have hf := (hbound j i hi).1
    have hp_pos : 0 < net.optimalPowerAlloc A F Z i j := by
      rw [net.optimalPowerAlloc_of_mem_assocSet A F Z hi]
      exact net.optimalTransmitPower_pos hwf hZ F hf
    rw [net.combinedLatency_eq_iff_eq_optimalTransmitPower hwf hZ hbin hexc F
      (net.optimalPowerAlloc A F Z) hi hf hp_pos]
    exact net.optimalPowerAlloc_of_mem_assocSet A F Z hi
  have hterm_le : ∀ i j, A.a i j * net.optimalPowerAlloc A F Z i j ≤ A.a i j * P i j := fun i j ↦ by
    rcases hbin.2 i j with h0 | h1
    · simp [h0]
    · have hi : i ∈ A.assocSet j := (A.mem_assocSet j i).mpr h1
      rw [h1, one_mul, one_mul, net.optimalPowerAlloc_of_mem_assocSet A F Z hi]
      exact (hbound j i hi).2
  have hfeas_opt : net.IsProblem22Feasible A F (net.optimalPowerAlloc A F Z) Z :=
    { binary := hbin, exclusive := hexc, uav_power_le := hfeas.uav_power_le
      latency_le := fun i ↦ by
        rcases A.local_or_unique_uav_of_isBinary_of_isExclusive hbin hexc i with
          ⟨h0, ha⟩ | ⟨h0, j, hj, hne⟩
        · rw [net.combinedLatency_eq_localTaskLatency A F (net.optimalPowerAlloc A F Z) Z h0 ha]
          have h1 := hfeas.latency_le i
          rwa [net.combinedLatency_eq_localTaskLatency A F P Z h0 ha] at h1
        · exact le_of_eq (hlat_eq j i ((A.mem_assocSet j i).mpr hj))
      coverage_le := hfeas.coverage_le
      ue_power_le := fun i ↦ by
        refine le_trans ?_ (hfeas.ue_power_le i)
        rw [MECNetwork.uePower_def, MECNetwork.uePower_def]
        exact add_le_add_left (Finset.sum_le_sum (fun j _ ↦ hterm_le i j)) _
      uav_cap_le := hfeas.uav_cap_le, uav_users_le := hfeas.uav_users_le
      ue_cap_le := hfeas.ue_cap_le, f0_nonneg := hfeas.f0_nonneg
      f0_pos_of_local := hfeas.f0_pos_of_local, f_nonneg := hfeas.f_nonneg
      f_pos_of_assoc := hfeas.f_pos_of_assoc
      p_nonneg := fun i j ↦ by
        rw [MECNetwork.optimalPowerAlloc_def]; split_ifs with h1
        · exact le_of_lt (net.optimalTransmitPower_pos hwf hZ F
            (hbound j i ((A.mem_assocSet j i).mpr h1)).1)
        · exact le_rfl
      p_pos_of_assoc := fun i j h1 ↦ by
        have hi : i ∈ A.assocSet j := (A.mem_assocSet j i).mpr h1
        rw [net.optimalPowerAlloc_of_mem_assocSet A F Z hi]
        exact net.optimalTransmitPower_pos hwf hZ F (hbound j i hi).1
      placement_bounds := hZ }
  have hobj_le :
      net.sumPowerObj A F (net.optimalPowerAlloc A F Z) Z ≤ net.sumPowerObj A F P Z := by
    rw [MECNetwork.sumPowerObj_def, MECNetwork.sumPowerObj_def]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
      Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hterm_le i j))
    have hW1 : 0 ≤ net.W1 := le_of_lt hwf.W1_pos; nlinarith
  have hobj_lt :
      (∃ j : Fin M, ∃ i ∈ A.assocSet j, net.optimalTransmitPower F Z i j < P i j) →
      net.sumPowerObj A F (net.optimalPowerAlloc A F Z) Z < net.sumPowerObj A F P Z := by
    rintro ⟨j₀, i₀, hi₀, hlt₀⟩
    rw [MECNetwork.sumPowerObj_def, MECNetwork.sumPowerObj_def]
    have hj₀ : A.a i₀ j₀ = 1 := (A.mem_assocSet j₀ i₀).mp hi₀
    have hinner_lt : ∑ j : Fin M, A.a i₀ j * net.optimalPowerAlloc A F Z i₀ j <
        ∑ j : Fin M, A.a i₀ j * P i₀ j := by
      refine Finset.sum_lt_sum (fun j _ ↦ hterm_le i₀ j) ⟨j₀, Finset.mem_univ j₀, ?_⟩
      rw [hj₀, one_mul, one_mul, net.optimalPowerAlloc_of_mem_assocSet A F Z hi₀]; exact hlt₀
    have houter_lt := Finset.sum_lt_sum
      (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ hterm_le i j))
      ⟨i₀, Finset.mem_univ i₀, hinner_lt⟩
    have hW1 : 0 < net.W1 := hwf.W1_pos; nlinarith
  exact ⟨hbound, hlat_eq, hfeas_opt, hobj_le, hobj_lt⟩

/-- Any feasible power allocation $P$ that minimizes `sumPowerObj` for fixed $(A, F, Z)$ coincides
with `optimalTransmitPower` on every active link $i \in \mathcal{N}_j$ and satisfies the latency
constraint with equality. -/
theorem MECNetwork.lemma1_eq_optimalTransmitPower_of_isMin {net : MECNetwork N M}
    (hwf : net.IsWellFormed) {A : UserAssociation N M} {F : ComputingAllocation N M}
    {P : PowerAllocation N M} {Z : UAVPlacement M} (hfeas : net.IsProblem22Feasible A F P Z)
    (hmin : ∀ P' : PowerAllocation N M,
      net.IsProblem22Feasible A F P' Z → net.sumPowerObj A F P Z ≤ net.sumPowerObj A F P' Z)
    (j : Fin M) {i : Fin N} (hi : i ∈ A.assocSet j) :
    P i j = net.optimalTransmitPower F Z i j ∧ net.combinedLatency A F P Z i = net.T := by
  rcases net.lemma1_optimal_power_control hwf hfeas with ⟨hbound, _, hfeas_opt, _, hstrict⟩
  have hp_eq : P i j = net.optimalTransmitPower F Z i j := by
    by_contra hne
    have h1 := hstrict ⟨j, i, hi, lt_of_le_of_ne (hbound j i hi).2 (Ne.symm hne)⟩
    have h2 := hmin (net.optimalPowerAlloc A F Z) hfeas_opt; linarith
  have hj : A.a i j = 1 := (A.mem_assocSet j i).mp hi
  exact ⟨hp_eq, (net.combinedLatency_eq_iff_eq_optimalTransmitPower hwf hfeas.placement_bounds
    hfeas.binary hfeas.exclusive F P hi (hbound j i hi).1
    (hfeas.p_pos_of_assoc i j hj)).mpr hp_eq⟩

/-- For any joint optimal solution $(F, P, Z)$ of the sum power minimization problem with given user
association $A$, every active link $i \in \mathcal{N}_j$ satisfies $P_{ij} = p_{ij}^*$ and meets the
latency constraint with equality. -/
theorem MECNetwork.lemma1_eq_optimalTransmitPower_of_joint_isMin {net : MECNetwork N M}
    (hwf : net.IsWellFormed) {A : UserAssociation N M} {F : ComputingAllocation N M}
    {P : PowerAllocation N M} {Z : UAVPlacement M} (hfeas : net.IsProblem22Feasible A F P Z)
    (hmin : ∀ (F' : ComputingAllocation N M) (P' : PowerAllocation N M) (Z' : UAVPlacement M),
      net.IsProblem22Feasible A F' P' Z' → net.sumPowerObj A F P Z ≤ net.sumPowerObj A F' P' Z')
    (j : Fin M) {i : Fin N} (hi : i ∈ A.assocSet j) :
    P i j = net.optimalTransmitPower F Z i j ∧ net.combinedLatency A F P Z i = net.T :=
  net.lemma1_eq_optimalTransmitPower_of_isMin hwf hfeas (fun P' hP' ↦ hmin F P' Z hP') j hi

export MECNetwork
  (offloadRate_eq_B_mul_logb_channelFactorG offloadRate_pos optimalTransmitPower_pos
   fUeLocalMin_lt_of_uavTaskLatency_le uavTaskLatency_le_iff_optimalTransmitPower_le
   uavTaskLatency_eq_iff_eq_optimalTransmitPower combinedLatency_le_iff_optimalTransmitPower_le
   combinedLatency_eq_iff_eq_optimalTransmitPower optimalPowerAlloc optimalPowerAlloc_def
   optimalPowerAlloc_of_mem_assocSet optimalPowerAlloc_of_notMem_assocSet
   sumPowerObj_optimalPowerAlloc_eq lemma1_optimal_power_control
   lemma1_eq_optimalTransmitPower_of_isMin lemma1_eq_optimalTransmitPower_of_joint_isMin)

end Papers.arxiv_1902_03158
