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

public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_1902_03158.PowerControl
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Fuzzy C-Means Clustering Initialization and Comparative Statics

Formalizes Fuzzy C-Means (FCM) clustering initialization (Section III-F, Eqs. (50)–(57),
Problem (53), Algorithm 4), the greedy UAV assignment invariant and feasibility-preservation
guarantees, the off-by-one user-quota guard counterexample, and comparative statics (Section IV,
Figures 3–6) from Zhaohui Yang, Cunhua Pan, Kezhi Wang, and Mohammad Shikh-Bahaei, *"Energy
Efficient Resource Allocation in UAV-Enabled Mobile Edge Computing Networks"*
(`arXiv:1902.03158v2`), under standard Lean axioms.

## Main declarations

- Local partition & channel bound: `MECNetwork.locallyFeasibleUESet`, `offloadRequiredUESet`,
  `exists_feasible_local_capacity_iff_mem_locallyFeasibleUESet`,
  `channelFactorG_min_alt_beamwidth_le`, `offloadRate_le_min_alt_beamwidth`.
- FCM clustering: `MECNetwork.fcmDistSq`, `fcmObj`, `IsFcmAssocFeasible`, `fcmOptimalAssoc`,
  `fcmOptimalX`, `fcmOptimalY`, `fcmOptimalAssoc_isMinOn`, `fcmOptimalXY_isMin`, `fcmAlg4ObjSeq`,
  `fcm_alternating_converges`.
- Greedy assignment: `MECNetwork.exists_uavCap_feasible_iff_sum_fUavAllocMin_le`,
  `fUavAllocMin_pos_iff`, `optimalTransmitPower_and_latency_of_eq_fUavAllocMin`,
  `IsPartialProblem22Feasible`, `alg4_init_localSet_isPartialFeasible`,
  `alg4_greedy_assign_preserves_feasible`, `isProblem22Feasible_of_isPartialProblem22Feasible_univ`,
  `alg4_step10_quota_off_by_one_counterexample`.
- Comparative statics: `MECNetwork.locationFactorL_antitone_T`, `optimalTransmitPower_antitone_T`,
  `isProblem22Feasible_of_T_le`, `barFUavMax_mono_fUavMax`, `isProblem22Feasible_of_fUavMax_le`,
  `locationFactorL_mono_F`, `optimalTransmitPower_mono_F`, `combinedLatency_mono_F`,
  `isProblem22Feasible_of_F_ge`, `locationFactorL_mono_D`, `optimalTransmitPower_mono_D`,
  `combinedLatency_mono_D`, `isProblem22Feasible_of_D_ge`.

## Source correspondence

- Section III-F, Eqs. (50)–(57), Problem (53), and Algorithm 4 (lines 945–1065): local partition,
  minimum altitude/beamwidth bound, FCM coordinate updates, greedy assignment, and Step 10
  user-quota counterexample.
- Section IV, Figures 3–6 (lines 1108–1163): comparative statics.

## Formalization notes

- Section III-F, Algorithm 4, Step 10 (line 1034 of `arXiv:1902.03158v2`): Step 10 tests $n_j \le
  N_j$ ($U_j$) before setting $n_j = n_j + 1$ in Step 11 (line 1037); at $n_j = U_j$ this yields
  $\sum_i a'_{ij} = U_j + 1 > U_j$, violating constraint (24i) of Problem (24)
  (`IsProblem22Feasible`; witnessed in `alg4_step10_quota_off_by_one_counterexample`), whereas
  $n_j + 1 \le U_j$ preserves feasibility (`MECNetwork.alg4_greedy_assign_preserves_feasible`).
  Eq. (57) on line 1058 also prints $\bar{f}_{ij,\max}^{\mathrm{uav}}$ in place of
  $\bar{f}_{j,\max}^{\mathrm{uav}}$.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_1902_03158
variable {N M : ℕ}

/-! ### Local Execution Classification and Minimum Altitude/Beamwidth Channel Bound -/

/-- Set $\mathcal{N}_0$ of UEs feasible for local execution. -/
noncomputable def MECNetwork.locallyFeasibleUESet (net : MECNetwork N M) : Finset (Fin N) :=
  Finset.univ.filter (fun i ↦ net.fUeLocalMin i ≤ net.fUeLocalMax i)
theorem MECNetwork.locallyFeasibleUESet_def (net : MECNetwork N M) : net.locallyFeasibleUESet =
    Finset.univ.filter (fun i ↦ net.fUeLocalMin i ≤ net.fUeLocalMax i) := by rfl
@[simp] theorem MECNetwork.mem_locallyFeasibleUESet (net : MECNetwork N M) (i : Fin N) :
    i ∈ net.locallyFeasibleUESet ↔ net.fUeLocalMin i ≤ net.fUeLocalMax i := by
  simp [MECNetwork.locallyFeasibleUESet]
/-- Set $\mathcal{N}_1 = \mathcal{N} \setminus \mathcal{N}_0$ of UEs requiring UAV offload. -/
noncomputable def MECNetwork.offloadRequiredUESet (net : MECNetwork N M) : Finset (Fin N) :=
  Finset.univ \ net.locallyFeasibleUESet
theorem MECNetwork.offloadRequiredUESet_def (net : MECNetwork N M) :
    net.offloadRequiredUESet = Finset.univ \ net.locallyFeasibleUESet := by rfl
@[simp] theorem MECNetwork.mem_offloadRequiredUESet (net : MECNetwork N M) (i : Fin N) :
    i ∈ net.offloadRequiredUESet ↔ net.fUeLocalMax i < net.fUeLocalMin i := by
  simp [MECNetwork.offloadRequiredUESet, not_le]
/-- `locallyFeasibleUESet` and `offloadRequiredUESet` are disjoint and partition `Finset.univ`. -/
theorem MECNetwork.disjoint_locallyFeasibleUESet_offloadRequiredUESet (net : MECNetwork N M) :
    Disjoint net.locallyFeasibleUESet net.offloadRequiredUESet := Finset.disjoint_sdiff
@[simp] theorem MECNetwork.locallyFeasibleUESet_union_offloadRequiredUESet (net : MECNetwork N M) :
    net.locallyFeasibleUESet ∪ net.offloadRequiredUESet = Finset.univ :=
  Finset.union_sdiff_of_subset (Finset.subset_univ _)
/-- UE $i$ admits a locally feasible CPU frequency iff $i \in \mathrm{locallyFeasibleUESet}$. -/
theorem MECNetwork.exists_feasible_local_capacity_iff_mem_locallyFeasibleUESet
    {net : MECNetwork N M} (hwf : net.IsWellFormed) (i : Fin N) :
    (∃ f_i0 : ℝ, 0 < f_i0 ∧ net.F i / f_i0 ≤ net.T ∧
      net.localExecPower i f_i0 ≤ net.pUeMax i ∧ f_i0 ≤ net.fUeMax i) ↔
      i ∈ net.locallyFeasibleUESet := by
  rw [net.mem_locallyFeasibleUESet, MECNetwork.fUeLocalMin_def, MECNetwork.fUeLocalMax_def]
  have hT := hwf.T_pos; have hκ := hwf.κ_pos i; have hB := div_pos (hwf.pUeMax_pos i) hκ
  have hν : 0 < net.ν i := lt_of_lt_of_le zero_lt_one (hwf.ν_ge_one i)
  constructor
  · rintro ⟨f_i0, hf0, hlat, hpow, hcap⟩; rw [le_min_iff]
    have hmin_le : net.F i / net.T ≤ f_i0 :=
      (div_le_iff₀ hT).mpr (by linarith [(div_le_iff₀ hf0).mp hlat])
    refine ⟨hmin_le.trans ?_, hmin_le.trans hcap⟩; rw [MECNetwork.localExecPower_def] at hpow
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hf0) _)
      ((le_div_iff₀' hκ).mpr hpow) (le_of_lt (one_div_pos.mpr hν))
    rwa [← Real.rpow_mul (le_of_lt hf0), mul_one_div_cancel (ne_of_gt hν), Real.rpow_one] at hrpow
  · intro hle; rw [le_min_iff] at hle
    refine ⟨net.F i / net.T, div_pos (hwf.F_pos i) hT,
      by rw [div_div_cancel₀ (ne_of_gt (hwf.F_pos i))], ?_, hle.2⟩
    rw [MECNetwork.localExecPower_def]
    have hrpow := Real.rpow_le_rpow (le_of_lt (div_pos (hwf.F_pos i) hT)) hle.1 (le_of_lt hν)
    rwa [← Real.rpow_mul (le_of_lt hB), one_div_mul_cancel (ne_of_gt hν),
      Real.rpow_one, le_div_iff₀' hκ] at hrpow
/-- Minimum altitude and beamwidth minimize `channelFactorG` for fixed horizontal coordinates. -/
theorem MECNetwork.channelFactorG_min_alt_beamwidth_le {net : MECNetwork N M}
    {Z : UAVPlacement M} (hwf : net.IsWellFormed) (hZ : Z.InBounds net) (i : Fin N) (j : Fin M) :
    net.channelFactorG { X := Z.X, Y := Z.Y, H := net.hMin, θ := net.θMin } i j ≤
      net.channelFactorG Z i j := by
  simp only [MECNetwork.channelFactorG_def, MECNetwork.horizDistSq_def]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ (le_of_lt (hwf.θMin_pos j)) (hZ.2 j).1 2)
      (add_le_add (pow_le_pow_left₀ (le_of_lt (hwf.hMin_pos j)) (hZ.1 j).1 2) le_rfl)
      (by positivity) (sq_nonneg _)) (le_of_lt (one_div_pos.mpr (net.alphaParam_pos hwf)))
/-- Minimum altitude and beamwidth maximize `offloadRate` for non-negative transmit power. -/
theorem MECNetwork.offloadRate_le_min_alt_beamwidth {net : MECNetwork N M} {Z : UAVPlacement M}
    (hwf : net.IsWellFormed) (hZ : Z.InBounds net) (P : PowerAllocation N M) {i : Fin N}
    {j : Fin M} (hP : 0 ≤ P i j) : net.offloadRate Z P i j ≤
      net.offloadRate { X := Z.X, Y := Z.Y, H := net.hMin, θ := net.θMin } P i j := by
  let Zmin : UAVPlacement M := { X := Z.X, Y := Z.Y, H := net.hMin, θ := net.θMin }
  have hZmin : Zmin.InBounds net :=
    ⟨fun l ↦ ⟨le_rfl, hwf.hMin_le_hMax l⟩, fun l ↦ ⟨le_rfl, hwf.θMin_le_θMax l⟩⟩
  have hG_pos := net.channelFactorG_pos hwf hZ i j
  have hGmin_pos := net.channelFactorG_pos hwf hZmin i j
  rw [net.offloadRate_eq_B_mul_logb_channelFactorG, net.offloadRate_eq_B_mul_logb_channelFactorG]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hwf.B_pos); rw [Real.logb, Real.logb]
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hP (le_of_lt hG_pos)))
      (add_le_add le_rfl (div_le_div_of_nonneg_left hP hGmin_pos
        (net.channelFactorG_min_alt_beamwidth_le hwf hZ i j))))
    (le_of_lt (Real.log_pos (by norm_num)))

/-! ### Fuzzy C-Means (FCM) Clustering Optimization and Alternating Convergence -/

/-- Squared 3D distance $(X_j - x_i)^2 + (Y_j - y_i)^2 + (H_j^{\min})^2$ in FCM clustering. -/
noncomputable def MECNetwork.fcmDistSq (net : MECNetwork N M) (X Y : Fin M → ℝ) (i : Fin N)
    (j : Fin M) : ℝ := (X j - net.x i) ^ 2 + (Y j - net.y i) ^ 2 + (net.hMin j) ^ 2
theorem MECNetwork.fcmDistSq_def (net : MECNetwork N M) (X Y : Fin M → ℝ) (i : Fin N) (j : Fin M) :
    net.fcmDistSq X Y i j = (X j - net.x i) ^ 2 + (Y j - net.y i) ^ 2 + (net.hMin j) ^ 2 := by rfl
/-- Under well-formed network parameters, `fcmDistSq` is strictly positive. -/
theorem MECNetwork.fcmDistSq_pos {net : MECNetwork N M} (hwf : net.IsWellFormed) (X Y : Fin M → ℝ)
    (i : Fin N) (j : Fin M) : 0 < net.fcmDistSq X Y i j := by
  rw [MECNetwork.fcmDistSq_def]; have hH := hwf.hMin_pos j; positivity
/-- Fuzzy C-Means clustering objective over user subset `N1` with fuzziness exponent $m$. -/
noncomputable def MECNetwork.fcmObj (net : MECNetwork N M) (N1 : Finset (Fin N)) (m : ℝ)
    (a : Fin N → Fin M → ℝ) (X Y : Fin M → ℝ) : ℝ :=
  ∑ i ∈ N1, ∑ j : Fin M, (a i j) ^ m * net.fcmDistSq X Y i j
theorem MECNetwork.fcmObj_def (net : MECNetwork N M) (N1 : Finset (Fin N)) (m : ℝ)
    (a : Fin N → Fin M → ℝ) (X Y : Fin M → ℝ) :
    net.fcmObj N1 m a X Y = ∑ i ∈ N1, ∑ j : Fin M, (a i j) ^ m * net.fcmDistSq X Y i j := by rfl
/-- Relaxed FCM user association feasibility constraints on user subset `N1`. -/
def IsFcmAssocFeasible (N1 : Finset (Fin N)) (a : Fin N → Fin M → ℝ) : Prop :=
  (∀ i ∈ N1, ∑ j : Fin M, a i j = 1) ∧ (∀ i ∈ N1, ∀ j : Fin M, 0 ≤ a i j)
theorem isFcmAssocFeasible_def (N1 : Finset (Fin N)) (a : Fin N → Fin M → ℝ) :
    IsFcmAssocFeasible N1 a =
      ((∀ i ∈ N1, ∑ j : Fin M, a i j = 1) ∧ (∀ i ∈ N1, ∀ j : Fin M, 0 ≤ a i j)) := by rfl
@[simp] theorem isFcmAssocFeasible_iff (N1 : Finset (Fin N)) (a : Fin N → Fin M → ℝ) :
    IsFcmAssocFeasible N1 a ↔
      (∀ i ∈ N1, ∑ j : Fin M, a i j = 1) ∧ (∀ i ∈ N1, ∀ j : Fin M, 0 ≤ a i j) := by rfl
/-- Under well-formed parameters and non-negative associations, `fcmObj` is non-negative. -/
theorem MECNetwork.fcmObj_nonneg {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (N1 : Finset (Fin N)) (m : ℝ) {a : Fin N → Fin M → ℝ}
    (ha : ∀ i ∈ N1, ∀ j : Fin M, 0 ≤ a i j) (X Y : Fin M → ℝ) : 0 ≤ net.fcmObj N1 m a X Y :=
  Finset.sum_nonneg (fun i hi ↦ Finset.sum_nonneg (fun j _ ↦
    mul_nonneg (Real.rpow_nonneg (ha i hi j) m) (le_of_lt (net.fcmDistSq_pos hwf X Y i j))))
/-- Closed-form optimal FCM fractional association update for fixed $(X, Y)$. -/
noncomputable def MECNetwork.fcmOptimalAssoc (net : MECNetwork N M) (m : ℝ) (X Y : Fin M → ℝ)
    (i : Fin N) (j : Fin M) : ℝ :=
  (net.fcmDistSq X Y i j) ^ (-1 / (m - 1)) / ∑ l : Fin M, (net.fcmDistSq X Y i l) ^ (-1 / (m - 1))
theorem MECNetwork.fcmOptimalAssoc_def (net : MECNetwork N M) (m : ℝ) (X Y : Fin M → ℝ)
    (i : Fin N) (j : Fin M) : net.fcmOptimalAssoc m X Y i j =
      (net.fcmDistSq X Y i j) ^ (-1 / (m - 1)) /
        ∑ l : Fin M, (net.fcmDistSq X Y i l) ^ (-1 / (m - 1)) := by rfl
private theorem fcmOptimalAssoc_denom_pos {net : MECNetwork N M} [NeZero M]
    (hwf : net.IsWellFormed) (m : ℝ) (X Y : Fin M → ℝ) (i : Fin N) :
    0 < ∑ l : Fin M, (net.fcmDistSq X Y i l) ^ (-1 / (m - 1)) :=
  Finset.sum_pos (fun l _ ↦ Real.rpow_pos_of_pos (net.fcmDistSq_pos hwf X Y i l) _)
    Finset.univ_nonempty
/-- Under well-formed network parameters with `[NeZero M]`, `fcmOptimalAssoc` is positive. -/
theorem MECNetwork.fcmOptimalAssoc_pos {net : MECNetwork N M} [NeZero M] (hwf : net.IsWellFormed)
    (m : ℝ) (X Y : Fin M → ℝ) (i : Fin N) (j : Fin M) : 0 < net.fcmOptimalAssoc m X Y i j :=
  div_pos (Real.rpow_pos_of_pos (net.fcmDistSq_pos hwf X Y i j) _)
    (fcmOptimalAssoc_denom_pos hwf m X Y i)
/-- Under well-formed network parameters with `[NeZero M]`, `fcmOptimalAssoc` sums to $1$. -/
theorem MECNetwork.sum_fcmOptimalAssoc {net : MECNetwork N M} [NeZero M] (hwf : net.IsWellFormed)
    (m : ℝ) (X Y : Fin M → ℝ) (i : Fin N) : ∑ j : Fin M, net.fcmOptimalAssoc m X Y i j = 1 := by
  simp only [MECNetwork.fcmOptimalAssoc_def, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt (fcmOptimalAssoc_denom_pos hwf m X Y i))
/-- Under well-formed network parameters with `[NeZero M]`, `fcmOptimalAssoc` is feasible. -/
theorem MECNetwork.isFcmAssocFeasible_fcmOptimalAssoc {net : MECNetwork N M} [NeZero M]
    (hwf : net.IsWellFormed) (N1 : Finset (Fin N)) (m : ℝ) (X Y : Fin M → ℝ) :
    IsFcmAssocFeasible N1 (net.fcmOptimalAssoc m X Y) :=
  ⟨fun i _ ↦ net.sum_fcmOptimalAssoc hwf m X Y i,
    fun i _ j ↦ le_of_lt (net.fcmOptimalAssoc_pos hwf m X Y i j)⟩
private theorem fcmOptimalAssoc_term_identity {net : MECNetwork N M} [NeZero M]
    (hwf : net.IsWellFormed) {m : ℝ} (hm : 1 < m) (X Y : Fin M → ℝ) (i : Fin N) (j : Fin M) :
    (net.fcmOptimalAssoc m X Y i j) ^ m * net.fcmDistSq X Y i j =
      (1 / (∑ l : Fin M, (net.fcmDistSq X Y i l) ^ (-1 / (m - 1))) ^ (m - 1)) *
        net.fcmOptimalAssoc m X Y i j := by
  set d := net.fcmDistSq X Y i j; set S := ∑ l : Fin M, (net.fcmDistSq X Y i l) ^ (-1 / (m - 1))
  set w := net.fcmOptimalAssoc m X Y i j
  have hd := net.fcmDistSq_pos hwf X Y i j; have hS := fcmOptimalAssoc_denom_pos hwf m X Y i
  have hw := net.fcmOptimalAssoc_pos hwf m X Y i j
  have hwm : w ^ m = w ^ (m - 1) * w := by
    conv_lhs => rw [show m = (m - 1) + 1 by ring, Real.rpow_add hw, Real.rpow_one]
  have hwm1 : w ^ (m - 1) * d = 1 / S ^ (m - 1) := by
    rw [show w = d ^ (-1 / (m - 1)) / S from net.fcmOptimalAssoc_def m X Y i j,
      Real.div_rpow (Real.rpow_nonneg (le_of_lt hd) _) (le_of_lt hS), ← Real.rpow_mul (le_of_lt hd),
      div_mul_cancel₀ (-1) (ne_of_gt (sub_pos.mpr hm)), Real.rpow_neg_one, div_mul_eq_mul_div,
      inv_mul_cancel₀ (ne_of_gt hd)]
  rw [hwm, mul_right_comm, hwm1]
/-- Global optimality of `fcmOptimalAssoc` over `IsFcmAssocFeasible` for $m > 1$. -/
theorem MECNetwork.fcmOptimalAssoc_isMinOn {net : MECNetwork N M} [NeZero M]
    (hwf : net.IsWellFormed) (N1 : Finset (Fin N)) {m : ℝ} (hm : 1 < m) (X Y : Fin M → ℝ)
    {a : Fin N → Fin M → ℝ} (hfeas : IsFcmAssocFeasible N1 a) :
    net.fcmObj N1 m (net.fcmOptimalAssoc m X Y) X Y ≤ net.fcmObj N1 m a X Y := by
  rw [MECNetwork.fcmObj_def, MECNetwork.fcmObj_def]; refine Finset.sum_le_sum (fun i hi ↦ ?_)
  set S := ∑ l : Fin M, (net.fcmDistSq X Y i l) ^ (-1 / (m - 1))
  set w := fun j ↦ net.fcmOptimalAssoc m X Y i j; set z := fun j ↦ a i j / w j
  have hS := fcmOptimalAssoc_denom_pos hwf m X Y i
  have hw_pos : ∀ j, 0 < w j := fun j ↦ net.fcmOptimalAssoc_pos hwf m X Y i j
  have hw_sum : ∑ j : Fin M, w j = 1 := net.sum_fcmOptimalAssoc hwf m X Y i
  have hz_nn : ∀ j ∈ (Finset.univ : Finset (Fin M)), 0 ≤ z j :=
    fun j _ ↦ div_nonneg (hfeas.2 i hi j) (le_of_lt (hw_pos j))
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w z
    (fun j _ ↦ le_of_lt (hw_pos j)) hw_sum hz_nn (le_of_lt hm)
  rw [Finset.sum_congr rfl (fun j _ ↦ mul_div_cancel₀ (a i j) (ne_of_gt (hw_pos j))),
    hfeas.1 i hi, Real.one_rpow] at hmean
  have hL : ∑ j : Fin M, (w j) ^ m * net.fcmDistSq X Y i j = (1 / S ^ (m - 1)) * 1 := by
    rw [Finset.sum_congr rfl (fun j _ ↦ fcmOptimalAssoc_term_identity hwf hm X Y i j),
      ← Finset.mul_sum, hw_sum]
  have hR : ∑ j : Fin M, (a i j) ^ m * net.fcmDistSq X Y i j =
      (1 / S ^ (m - 1)) * ∑ j : Fin M, w j * (z j) ^ m := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    have hpow : (a i j) ^ m = (w j) ^ m * (z j) ^ m := by
      conv_lhs => rw [← mul_div_cancel₀ (a i j) (ne_of_gt (hw_pos j))]
      exact Real.mul_rpow (le_of_lt (hw_pos j)) (hz_nn j (Finset.mem_univ j))
    rw [hpow, mul_right_comm, fcmOptimalAssoc_term_identity hwf hm X Y i j, mul_assoc]
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_left hmean (one_div_nonneg.mpr (Real.rpow_nonneg (le_of_lt hS) _))
/-- Closed-form optimal FCM horizontal $x$-coordinate update. -/
noncomputable def MECNetwork.fcmOptimalX (net : MECNetwork N M) (N1 : Finset (Fin N)) (m : ℝ)
    (a : Fin N → Fin M → ℝ) (j : Fin M) : ℝ :=
  (∑ i ∈ N1, (a i j) ^ m * net.x i) / (∑ i ∈ N1, (a i j) ^ m)
theorem MECNetwork.fcmOptimalX_def (net : MECNetwork N M) (N1 : Finset (Fin N)) (m : ℝ)
    (a : Fin N → Fin M → ℝ) (j : Fin M) :
    net.fcmOptimalX N1 m a j = (∑ i ∈ N1, (a i j) ^ m * net.x i) / (∑ i ∈ N1, (a i j) ^ m) := by rfl
/-- Closed-form optimal FCM horizontal $y$-coordinate update. -/
noncomputable def MECNetwork.fcmOptimalY (net : MECNetwork N M) (N1 : Finset (Fin N)) (m : ℝ)
    (a : Fin N → Fin M → ℝ) (j : Fin M) : ℝ :=
  (∑ i ∈ N1, (a i j) ^ m * net.y i) / (∑ i ∈ N1, (a i j) ^ m)
theorem MECNetwork.fcmOptimalY_def (net : MECNetwork N M) (N1 : Finset (Fin N)) (m : ℝ)
    (a : Fin N → Fin M → ℝ) (j : Fin M) :
    net.fcmOptimalY N1 m a j = (∑ i ∈ N1, (a i j) ^ m * net.y i) / (∑ i ∈ N1, (a i j) ^ m) := by rfl
private theorem weighted_sq_sum_ge_centroid {ι : Type*} (s : Finset ι) (w coord : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (c : ℝ) :
    ∑ i ∈ s, w i * ((∑ i ∈ s, w i * coord i) / (∑ i ∈ s, w i) - coord i) ^ 2 ≤
      ∑ i ∈ s, w i * (c - coord i) ^ 2 := by
  set W := ∑ i ∈ s, w i; set cStar := (∑ i ∈ s, w i * coord i) / W
  by_cases hW : W = 0
  · have hw0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW
    rw [Finset.sum_eq_zero (fun i hi ↦ by simp [hw0 i hi]),
      Finset.sum_eq_zero (fun i hi ↦ by simp [hw0 i hi])]
  · have hcross : ∑ i ∈ s, w i * (cStar - coord i) = 0 := by
      rw [show ∑ i ∈ s, w i * (cStar - coord i) = (∑ i ∈ s, w i * cStar) - ∑ i ∈ s, w i * coord i by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring),
        ← Finset.sum_mul, mul_div_cancel₀ _ hW, sub_self]
    have hdecomp : ∑ i ∈ s, w i * (c - coord i) ^ 2 =
        W * (c - cStar) ^ 2 + ∑ i ∈ s, w i * (cStar - coord i) ^ 2 := by
      rw [show ∑ i ∈ s, w i * (c - coord i) ^ 2 = (∑ i ∈ s, w i * (c - cStar) ^ 2) +
          (∑ i ∈ s, 2 * (c - cStar) * (w i * (cStar - coord i))) +
          ∑ i ∈ s, w i * (cStar - coord i) ^ 2 by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun _ _ ↦ by ring),
        ← Finset.sum_mul, ← Finset.mul_sum, hcross, mul_zero, add_zero]
    linarith [mul_nonneg (Finset.sum_nonneg hw) (sq_nonneg (c - cStar))]
/-- Global optimality of `(fcmOptimalX, fcmOptimalY)` for fixed non-negative associations. -/
theorem MECNetwork.fcmOptimalXY_isMin (net : MECNetwork N M) (N1 : Finset (Fin N)) (m : ℝ)
    {a : Fin N → Fin M → ℝ} (ha : ∀ i ∈ N1, ∀ j : Fin M, 0 ≤ a i j) (X Y : Fin M → ℝ) :
    net.fcmObj N1 m a (net.fcmOptimalX N1 m a) (net.fcmOptimalY N1 m a) ≤
      net.fcmObj N1 m a X Y := by
  rw [MECNetwork.fcmObj_def, MECNetwork.fcmObj_def, Finset.sum_comm, Finset.sum_comm (s := N1)]
  refine Finset.sum_le_sum (fun j _ ↦ ?_); simp only [MECNetwork.fcmDistSq_def]
  have hw : ∀ i ∈ N1, 0 ≤ (a i j) ^ m := fun i hi ↦ Real.rpow_nonneg (ha i hi j) m
  have hX := weighted_sq_sum_ge_centroid N1 (fun i ↦ (a i j) ^ m) net.x hw (X j)
  have hY := weighted_sq_sum_ge_centroid N1 (fun i ↦ (a i j) ^ m) net.y hw (Y j)
  have hsplit (X' Y' : Fin M → ℝ) :
      ∑ i ∈ N1, (a i j) ^ m * ((X' j - net.x i) ^ 2 + (Y' j - net.y i) ^ 2 + (net.hMin j) ^ 2) =
        (∑ i ∈ N1, (a i j) ^ m * (X' j - net.x i) ^ 2) +
          (∑ i ∈ N1, (a i j) ^ m * (Y' j - net.y i) ^ 2) +
          ∑ i ∈ N1, (a i j) ^ m * (net.hMin j) ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  rw [hsplit (net.fcmOptimalX N1 m a) (net.fcmOptimalY N1 m a), hsplit X Y]
  simp only [MECNetwork.fcmOptimalX_def, MECNetwork.fcmOptimalY_def]; linarith
/-- Objective sequence of alternating FCM clustering updates along $(X^{(t)}, Y^{(t)})$. -/
noncomputable def MECNetwork.fcmAlg4ObjSeq (net : MECNetwork N M) (N1 : Finset (Fin N)) (m : ℝ)
    (XSeq YSeq : ℕ → Fin M → ℝ) (t : ℕ) : ℝ :=
  net.fcmObj N1 m (net.fcmOptimalAssoc m (XSeq t) (YSeq t)) (XSeq t) (YSeq t)
theorem MECNetwork.fcmAlg4ObjSeq_def (net : MECNetwork N M) (N1 : Finset (Fin N)) (m : ℝ)
    (XSeq YSeq : ℕ → Fin M → ℝ) (t : ℕ) : net.fcmAlg4ObjSeq N1 m XSeq YSeq t =
      net.fcmObj N1 m (net.fcmOptimalAssoc m (XSeq t) (YSeq t)) (XSeq t) (YSeq t) := by rfl
/-- Monotone descent and convergence of the alternating Fuzzy C-Means clustering loop. -/
theorem MECNetwork.fcm_alternating_converges {net : MECNetwork N M} [NeZero M]
    (hwf : net.IsWellFormed) (N1 : Finset (Fin N)) {m : ℝ} (hm : 1 < m)
    {XSeq YSeq : ℕ → Fin M → ℝ}
    (hX : ∀ t, XSeq (t + 1) = net.fcmOptimalX N1 m (net.fcmOptimalAssoc m (XSeq t) (YSeq t)))
    (hY : ∀ t, YSeq (t + 1) = net.fcmOptimalY N1 m (net.fcmOptimalAssoc m (XSeq t) (YSeq t))) :
    Antitone (net.fcmAlg4ObjSeq N1 m XSeq YSeq) ∧
      (∀ t, 0 ≤ net.fcmAlg4ObjSeq N1 m XSeq YSeq t) ∧
      Filter.Tendsto (net.fcmAlg4ObjSeq N1 m XSeq YSeq) Filter.atTop
        (nhds (⨅ t, net.fcmAlg4ObjSeq N1 m XSeq YSeq t)) := by
  have hstep : ∀ t, net.fcmAlg4ObjSeq N1 m XSeq YSeq (t + 1) ≤
      net.fcmAlg4ObjSeq N1 m XSeq YSeq t := fun t ↦ by
    simp only [MECNetwork.fcmAlg4ObjSeq_def]
    have hfeas := net.isFcmAssocFeasible_fcmOptimalAssoc hwf N1 m (XSeq t) (YSeq t)
    exact (net.fcmOptimalAssoc_isMinOn hwf N1 hm (XSeq (t + 1)) (YSeq (t + 1)) hfeas).trans
      (by rw [hX t, hY t]; exact net.fcmOptimalXY_isMin N1 m hfeas.2 (XSeq t) (YSeq t))
  have hant := antitone_nat_of_succ_le hstep
  have hnonneg : ∀ t, 0 ≤ net.fcmAlg4ObjSeq N1 m XSeq YSeq t := fun t ↦
    net.fcmObj_nonneg hwf N1 m
      (net.isFcmAssocFeasible_fcmOptimalAssoc hwf N1 m (XSeq t) (YSeq t)).2 (XSeq t) (YSeq t)
  exact ⟨hant, hnonneg, tendsto_atTop_ciInf hant ⟨0, by rintro _ ⟨t, rfl⟩; exact hnonneg t⟩⟩

/-! ### Greedy UAV Offloading Assignment and Feasibility Preservation -/

/-- Necessary and sufficient condition for UAV $j$'s capacity constraints to admit a feasible
allocation over $\mathcal{N}_j$. -/
theorem MECNetwork.exists_uavCap_feasible_iff_sum_fUavAllocMin_le (net : MECNetwork N M)
    (A : UserAssociation N M) (Z : UAVPlacement M) (j : Fin M) :
    (∃ f_j : Fin N → ℝ, (∑ i ∈ A.assocSet j, f_j i ≤ net.barFUavMax j) ∧
      (∀ i ∈ A.assocSet j, net.fUavAllocMin Z i j ≤ f_j i)) ↔
      ∑ i ∈ A.assocSet j, net.fUavAllocMin Z i j ≤ net.barFUavMax j :=
  ⟨fun ⟨_, hsum, hmin⟩ ↦ (Finset.sum_le_sum hmin).trans hsum,
    fun hsum ↦ ⟨fun i ↦ net.fUavAllocMin Z i j, hsum, fun _ _ ↦ le_rfl⟩⟩
/-- Positivity characterization of `fUavAllocMin` and strict lower bound $F_i / T < f_{ij,\min}$. -/
theorem MECNetwork.fUavAllocMin_pos_iff {net : MECNetwork N M} {Z : UAVPlacement M}
    (hwf : net.IsWellFormed) (hZ : Z.InBounds net) (i : Fin N) (j : Fin M) :
    (0 < net.fUavAllocMin Z i j ↔
      net.D i / (net.B * Real.logb 2 (1 + net.pUeMax i / net.channelFactorG Z i j)) < net.T) ∧
    (0 < net.fUavAllocMin Z i j → net.F i / net.T < net.fUavAllocMin Z i j) := by
  have hF := hwf.F_pos i
  set rMax := net.B * Real.logb 2 (1 + net.pUeMax i / net.channelFactorG Z i j)
  have hpos_iff : 0 < net.fUavAllocMin Z i j ↔ net.D i / rMax < net.T := by
    rw [MECNetwork.fUavAllocMin_def]; refine ⟨fun hpos ↦ ?_, fun hlt ↦ div_pos hF (sub_pos.mpr hlt)⟩
    by_contra hge; push Not at hge
    linarith [div_nonpos_of_nonneg_of_nonpos (le_of_lt hF)
      (show net.T - net.D i / rMax ≤ 0 by linarith)]
  refine ⟨hpos_iff, fun hpos ↦ ?_⟩; have hlt := hpos_iff.mp hpos
  have hdivG := div_pos (hwf.pUeMax_pos i) (net.channelFactorG_pos hwf hZ i j)
  have htTr : 0 < net.D i / rMax := div_pos (hwf.D_pos i)
    (mul_pos hwf.B_pos (Real.logb_pos (by norm_num : (1 : ℝ) < 2) (lt_add_of_pos_right 1 hdivG)))
  rw [MECNetwork.fUavAllocMin_def]
  exact div_lt_div_of_pos_left hF (sub_pos.mpr hlt) (sub_lt_self net.T htTr)
/-- When $f_{ij,\min} > 0$ and $f_{ij} = f_{ij,\min}$, `optimalTransmitPower` equals
$P_{i,\max}^{\mathrm{ue}}$ and `uavTaskLatency` equals $T$. -/
theorem MECNetwork.optimalTransmitPower_and_latency_of_eq_fUavAllocMin {net : MECNetwork N M}
    {Z : UAVPlacement M} (hwf : net.IsWellFormed) (hZ : Z.InBounds net)
    {F : ComputingAllocation N M} {i : Fin N} {j : Fin M} (hf_pos : 0 < net.fUavAllocMin Z i j)
    (hF : F.f i j = net.fUavAllocMin Z i j) :
    net.optimalTransmitPower F Z i j = net.pUeMax i ∧
      net.uavTaskLatency F (net.optimalTransmitPower F Z) Z i j = net.T := by
  have hiff := net.fUavAllocMin_pos_iff hwf hZ i j; have hf_gt := hF ▸ hiff.2 hf_pos
  have hG := net.channelFactorG_pos hwf hZ i j; have hdivG := div_pos (hwf.pUeMax_pos i) hG
  set L := Real.logb 2 (1 + net.pUeMax i / net.channelFactorG Z i j)
  have hL_pos : 0 < L := Real.logb_pos (by norm_num : (1 : ℝ) < 2) (lt_add_of_pos_right 1 hdivG)
  set tTr := net.D i / (net.B * L)
  have hsub_pos : 0 < net.T - tTr := sub_pos.mpr (hiff.1.mp hf_pos)
  have hf_eq : F.f i j = net.F i / (net.T - tTr) := by rw [hF, MECNetwork.fUavAllocMin_def]
  have hTf_sub : net.T * F.f i j - net.F i = tTr * F.f i j := by
    rw [hf_eq]; field_simp [ne_of_gt hsub_pos]; ring
  have hexp : net.D i * F.f i j / (net.B * (net.T * F.f i j - net.F i)) = L := by
    rw [hTf_sub]; dsimp [tTr]
    field_simp [ne_of_gt (hF ▸ hf_pos), ne_of_gt (hwf.D_pos i), ne_of_gt hwf.B_pos, ne_of_gt hL_pos]
  have hpow_eq : net.optimalTransmitPower F Z i j = net.pUeMax i := by
    rw [net.optimalTransmitPower_eq_channelFactorG_mul, hexp]; dsimp [L]
    rw [Real.rpow_logb (by norm_num) (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (le_of_lt hdivG))]
    field_simp [ne_of_gt hG]; ring
  exact ⟨hpow_eq, (net.uavTaskLatency_eq_iff_eq_optimalTransmitPower hwf hZ F
    (net.optimalTransmitPower F Z) hf_gt (hpow_eq ▸ hwf.pUeMax_pos i)).mpr rfl⟩
/-- Non-negative total UAV computing load within `barFUavMax` satisfies both UAV power and CPU
capacity bounds. -/
theorem MECNetwork.uavTotalPower_and_cap_le_of_le_barFUavMax {net : MECNetwork N M}
    (hwf : net.IsWellFormed) {A : UserAssociation N M} {F : ComputingAllocation N M} (j : Fin M)
    (hnonneg : 0 ≤ uavTotalCapacity A F j) (hbar : uavTotalCapacity A F j ≤ net.barFUavMax j) :
    net.uavTotalPower A F j ≤ net.pUavMax j ∧ uavTotalCapacity A F j ≤ net.fUavMax j := by
  rw [MECNetwork.barFUavMax_def, le_min_iff] at hbar; refine ⟨?_, hbar.2⟩
  rw [MECNetwork.uavTotalPower_def, MECNetwork.uavCompPower_def]
  have hw_pos : 0 < net.w j := lt_trans zero_lt_one (hwf.w_gt_one j); have hs_pos := hwf.s_pos j
  have hB_pos := div_pos (sub_pos.mpr (hwf.Q_lt_pUavMax j)) hs_pos
  have hrpow := Real.rpow_le_rpow hnonneg hbar.1 (le_of_lt hw_pos)
  rw [← Real.rpow_mul (le_of_lt hB_pos), one_div_mul_cancel (ne_of_gt hw_pos),
    Real.rpow_one, le_div_iff₀' hs_pos] at hrpow
  linarith [(mul_le_mul_of_nonneg_left (l0Norm_le_one (∑ i : Fin N, A.a i j))
    (hwf.Q_nonneg j)).trans_eq (mul_one _)]
/-- Partial feasibility invariant maintained across the greedy UAV assignment loop. -/
structure MECNetwork.IsPartialProblem22Feasible (net : MECNetwork N M)
    (handled : Finset (Fin N)) (A : UserAssociation N M) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) (Z : UAVPlacement M) : Prop where
  /-- Locally feasible UEs are handled. -/ local_subset : net.locallyFeasibleUESet ⊆ handled
  /-- Association indicators are binary. -/ binary : A.IsBinary
  /-- Unhandled UEs have zero associations. -/
  unhandled_zero : ∀ i, i ∉ handled → A.a0 i = 0 ∧ ∀ j, A.a i j = 0
  /-- Handled UEs have exclusive association. -/
  handled_exclusive : ∀ i ∈ handled, A.a0 i + ∑ j : Fin M, A.a i j = 1
  /-- Latency bound. -/ latency_le : ∀ i ∈ handled, net.combinedLatency A F P Z i ≤ net.T
  /-- Cone bound. -/ coverage_le : ∀ i j, A.a i j * net.horizDist Z i j ≤ Z.H j * Real.tan (Z.θ j)
  /-- UE power bound. -/ ue_power_le : ∀ i ∈ handled, net.uePower A F P i ≤ net.pUeMax i
  /-- UAV load bound. -/ uav_bar_cap_le : ∀ j, uavTotalCapacity A F j ≤ net.barFUavMax j
  /-- UAV user count within quota. -/ uav_users_le : ∀ j, (∑ i : Fin N, A.a i j) ≤ net.U j
  /-- Local CPU within budget. -/ ue_cap_le : ∀ i, F.f0 i ≤ net.fUeMax i
  /-- Non-negative local CPU. -/ f0_nonneg : ∀ i, 0 ≤ F.f0 i
  /-- Positive active local CPU. -/ f0_pos_of_local : ∀ i, A.a0 i = 1 → 0 < F.f0 i
  /-- Non-negative UAV CPU. -/ f_nonneg : ∀ i j, 0 ≤ F.f i j
  /-- Positive active UAV CPU. -/ f_pos_of_assoc : ∀ i j, A.a i j = 1 → 0 < F.f i j
  /-- Non-negative uplink power. -/ p_nonneg : ∀ i j, 0 ≤ P i j
  /-- Positive active uplink power. -/ p_pos_of_assoc : ∀ i j, A.a i j = 1 → 0 < P i j
  /-- UAV placement box bounds. -/ placement_bounds : Z.InBounds net
/-- Initial user association assigning local execution to `locallyFeasibleUESet`. -/
noncomputable def MECNetwork.alg4InitAssoc (net : MECNetwork N M) : UserAssociation N M :=
  { a0 := fun i ↦ if i ∈ net.locallyFeasibleUESet then 1 else 0, a := fun _ _ ↦ 0 }
theorem MECNetwork.alg4InitAssoc_def (net : MECNetwork N M) : net.alg4InitAssoc =
    { a0 := fun i ↦ if i ∈ net.locallyFeasibleUESet then 1 else 0, a := fun _ _ ↦ 0 } := by rfl
@[simp] theorem MECNetwork.alg4InitAssoc_a0 (net : MECNetwork N M) (i : Fin N) :
    net.alg4InitAssoc.a0 i = if i ∈ net.locallyFeasibleUESet then 1 else 0 := by rfl
@[simp] theorem MECNetwork.alg4InitAssoc_a (net : MECNetwork N M) (i : Fin N) (j : Fin M) :
    net.alg4InitAssoc.a i j = 0 := by rfl
/-- Initial computing allocation assigning $f_{i0,\min}$ on `locallyFeasibleUESet`. -/
noncomputable def MECNetwork.alg4InitCap (net : MECNetwork N M) : ComputingAllocation N M :=
  { f0 := fun i ↦ if i ∈ net.locallyFeasibleUESet then net.fUeLocalMin i else 0, f := fun _ _ ↦ 0 }
theorem MECNetwork.alg4InitCap_def (net : MECNetwork N M) : net.alg4InitCap =
    { f0 := fun i ↦ if i ∈ net.locallyFeasibleUESet then net.fUeLocalMin i else 0
      f := fun _ _ ↦ 0 } := by rfl
@[simp] theorem MECNetwork.alg4InitCap_f0 (net : MECNetwork N M) (i : Fin N) :
    net.alg4InitCap.f0 i = if i ∈ net.locallyFeasibleUESet then net.fUeLocalMin i else 0 := by rfl
@[simp] theorem MECNetwork.alg4InitCap_f (net : MECNetwork N M) (i : Fin N) (j : Fin M) :
    net.alg4InitCap.f i j = 0 := by rfl
/-- Initial zero uplink power allocation prior to greedy UAV assignment. -/
def MECNetwork.alg4InitPower (_net : MECNetwork N M) : PowerAllocation N M := fun _ _ ↦ 0
theorem MECNetwork.alg4InitPower_def (net : MECNetwork N M) :
    net.alg4InitPower = fun _ _ ↦ 0 := by rfl
@[simp] theorem MECNetwork.alg4InitPower_apply (net : MECNetwork N M) (i : Fin N) (j : Fin M) :
    net.alg4InitPower i j = 0 := by rfl
/-- Initial UAV placement with horizontal coordinates $(X, Y)$ and minimum altitude/beamwidth. -/
def MECNetwork.alg4InitPlacement (net : MECNetwork N M) (X Y : Fin M → ℝ) : UAVPlacement M :=
  { X := X, Y := Y, H := net.hMin, θ := net.θMin }
theorem MECNetwork.alg4InitPlacement_def (net : MECNetwork N M) (X Y : Fin M → ℝ) :
    net.alg4InitPlacement X Y = { X := X, Y := Y, H := net.hMin, θ := net.θMin } := by rfl
@[simp] theorem MECNetwork.alg4InitPlacement_X (net : MECNetwork N M) (X Y : Fin M → ℝ) :
    (net.alg4InitPlacement X Y).X = X := by rfl
@[simp] theorem MECNetwork.alg4InitPlacement_Y (net : MECNetwork N M) (X Y : Fin M → ℝ) :
    (net.alg4InitPlacement X Y).Y = Y := by rfl
@[simp] theorem MECNetwork.alg4InitPlacement_H (net : MECNetwork N M) (X Y : Fin M → ℝ) :
    (net.alg4InitPlacement X Y).H = net.hMin := by rfl
@[simp] theorem MECNetwork.alg4InitPlacement_θ (net : MECNetwork N M) (X Y : Fin M → ℝ) :
    (net.alg4InitPlacement X Y).θ = net.θMin := by rfl
private theorem H_mul_tan_θ_nonneg {net : MECNetwork N M} {Z : UAVPlacement M}
    (hwf : net.IsWellFormed) (hZ : Z.InBounds net) (j : Fin M) : 0 ≤ Z.H j * Real.tan (Z.θ j) := by
  have hθ0 := Z.θ_pos_of_inBounds hwf hZ j; have hθpi2 := Z.θ_lt_pi_div_two_of_inBounds hwf hZ j
  rw [Real.tan_eq_sin_div_cos]; exact le_of_lt (mul_pos (Z.H_pos_of_inBounds hwf hZ j)
    (div_pos (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi2⟩)))
/-- Initializing local execution on `locallyFeasibleUESet` is partially feasible. -/
theorem MECNetwork.alg4_init_localSet_isPartialFeasible {net : MECNetwork N M}
    (hwf : net.IsWellFormed) (X Y : Fin M → ℝ) :
    net.IsPartialProblem22Feasible net.locallyFeasibleUESet net.alg4InitAssoc net.alg4InitCap
      net.alg4InitPower (net.alg4InitPlacement X Y) := by
  have hZ : (net.alg4InitPlacement X Y).InBounds net :=
    ⟨fun j ↦ by simp [hwf.hMin_le_hMax j], fun j ↦ by simp [hwf.θMin_le_θMax j]⟩
  refine
    { local_subset := Finset.Subset.refl _, uav_users_le := fun j ↦ by simp [hwf.U_nonneg j]
      binary := ⟨fun i ↦ by simp only [MECNetwork.alg4InitAssoc_a0]; split_ifs <;> simp,
        fun _ _ ↦ Or.inl (by simp)⟩
      unhandled_zero := fun i hi ↦
        ⟨by simp only [MECNetwork.alg4InitAssoc_a0, hi, ↓reduceIte], fun _ ↦ by simp⟩
      handled_exclusive := fun i hi ↦ by
        simp only [MECNetwork.alg4InitAssoc_a0, MECNetwork.alg4InitAssoc_a, hi, ↓reduceIte,
          Finset.sum_const_zero, add_zero]
      latency_le := fun i hi ↦ by
        rw [net.combinedLatency_eq_localTaskLatency _ _ _ _
          (by simp only [MECNetwork.alg4InitAssoc_a0, hi, ↓reduceIte]) (fun _ ↦ by simp)]
        simp only [MECNetwork.localTaskLatency_def, MECNetwork.alg4InitCap_f0, hi, ↓reduceIte,
          MECNetwork.fUeLocalMin_def, div_div_cancel₀ (ne_of_gt (hwf.F_pos i)), le_rfl]
      coverage_le := fun _ j ↦ by
        simp only [MECNetwork.alg4InitAssoc_a, zero_mul]; exact H_mul_tan_θ_nonneg hwf hZ j
      ue_power_le := fun i hi ↦ by
        rw [net.uePower_eq_localExecPower _ _ _
          (by simp only [MECNetwork.alg4InitAssoc_a0, hi, ↓reduceIte]) (fun _ ↦ by simp)]
        simp only [MECNetwork.alg4InitCap_f0, hi, ↓reduceIte, MECNetwork.fUeLocalMin_def,
          MECNetwork.localExecPower_def]
        have hle := (net.mem_locallyFeasibleUESet i).mp hi
        rw [MECNetwork.fUeLocalMin_def, MECNetwork.fUeLocalMax_def, le_min_iff] at hle
        have hκ := hwf.κ_pos i; have hν := lt_of_lt_of_le zero_lt_one (hwf.ν_ge_one i)
        have hrpow := Real.rpow_le_rpow (le_of_lt (div_pos (hwf.F_pos i) hwf.T_pos)) hle.1
          (le_of_lt hν)
        rwa [← Real.rpow_mul (le_of_lt (div_pos (hwf.pUeMax_pos i) hκ)),
          one_div_mul_cancel (ne_of_gt hν), Real.rpow_one, le_div_iff₀' hκ] at hrpow
      uav_bar_cap_le := fun j ↦ by simp [uavTotalCapacity_def, le_of_lt (net.barFUavMax_pos hwf j)]
      ue_cap_le := fun i ↦ by
        simp only [MECNetwork.alg4InitCap_f0]; split_ifs with hi
        exacts [((net.mem_locallyFeasibleUESet i).mp hi).trans
          (by rw [MECNetwork.fUeLocalMax_def]; exact min_le_right _ _), le_of_lt (hwf.fUeMax_pos i)]
      f0_nonneg := fun i ↦ by
        simp only [MECNetwork.alg4InitCap_f0]; split_ifs
        exacts [le_of_lt (net.fUeLocalMin_pos hwf i), le_rfl]
      f0_pos_of_local := fun i h1 ↦ by
        simp only [MECNetwork.alg4InitAssoc_a0] at h1; split_ifs at h1 with hi
        · simp [hi, net.fUeLocalMin_pos hwf i]
        · norm_num at h1
      f_nonneg := fun _ _ ↦ by simp, f_pos_of_assoc := fun _ _ h ↦ by simp at h
      p_nonneg := fun _ _ ↦ by simp, p_pos_of_assoc := fun _ _ h ↦ by simp at h
      placement_bounds := hZ }
/-- Greedy single-UE association update assigning UE $i_0$ exclusively to UAV $j_0$. -/
def alg4AssignAssoc (A : UserAssociation N M) (i₀ : Fin N) (j₀ : Fin M) : UserAssociation N M :=
  { a0 := fun i ↦ if i = i₀ then 0 else A.a0 i
    a := fun i j ↦ if i = i₀ then (if j = j₀ then 1 else 0) else A.a i j }
theorem alg4AssignAssoc_def (A : UserAssociation N M) (i₀ : Fin N) (j₀ : Fin M) :
    alg4AssignAssoc A i₀ j₀ =
      { a0 := fun i ↦ if i = i₀ then 0 else A.a0 i
        a := fun i j ↦ if i = i₀ then (if j = j₀ then 1 else 0) else A.a i j } := by rfl
@[simp] theorem alg4AssignAssoc_a0 (A : UserAssociation N M) (i₀ : Fin N) (j₀ : Fin M)
    (i : Fin N) : (alg4AssignAssoc A i₀ j₀).a0 i = if i = i₀ then 0 else A.a0 i := by rfl
@[simp] theorem alg4AssignAssoc_a (A : UserAssociation N M) (i₀ : Fin N) (j₀ : Fin M)
    (i : Fin N) (j : Fin M) : (alg4AssignAssoc A i₀ j₀).a i j =
      if i = i₀ then (if j = j₀ then 1 else 0) else A.a i j := by rfl
/-- Greedy single-UE computing allocation update setting $f_{i_0, j_0} = f_{i_0, j_0, \min}$. -/
noncomputable def MECNetwork.alg4AssignCap (net : MECNetwork N M) (F : ComputingAllocation N M)
    (Z : UAVPlacement M) (i₀ : Fin N) (j₀ : Fin M) : ComputingAllocation N M :=
  { f0 := F.f0, f := fun i j ↦ if i = i₀ ∧ j = j₀ then net.fUavAllocMin Z i₀ j₀ else F.f i j }
theorem MECNetwork.alg4AssignCap_def (net : MECNetwork N M) (F : ComputingAllocation N M)
    (Z : UAVPlacement M) (i₀ : Fin N) (j₀ : Fin M) : net.alg4AssignCap F Z i₀ j₀ =
      { f0 := F.f0
        f := fun i j ↦ if i = i₀ ∧ j = j₀ then net.fUavAllocMin Z i₀ j₀ else F.f i j } := by rfl
@[simp] theorem MECNetwork.alg4AssignCap_f0 (net : MECNetwork N M) (F : ComputingAllocation N M)
    (Z : UAVPlacement M) (i₀ : Fin N) (j₀ : Fin M) (i : Fin N) :
    (net.alg4AssignCap F Z i₀ j₀).f0 i = F.f0 i := by rfl
@[simp] theorem MECNetwork.alg4AssignCap_f (net : MECNetwork N M) (F : ComputingAllocation N M)
    (Z : UAVPlacement M) (i₀ : Fin N) (j₀ : Fin M) (i : Fin N) (j : Fin M) :
    (net.alg4AssignCap F Z i₀ j₀).f i j =
      if i = i₀ ∧ j = j₀ then net.fUavAllocMin Z i₀ j₀ else F.f i j := by rfl
/-- Greedy single-UE transmit power update setting $p_{i_0, j_0}$ to `optimalTransmitPower`. -/
noncomputable def MECNetwork.alg4AssignPower (net : MECNetwork N M) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) (Z : UAVPlacement M) (i₀ : Fin N) (j₀ : Fin M) :
    PowerAllocation N M := fun i j ↦
  if i = i₀ ∧ j = j₀ then net.optimalTransmitPower (net.alg4AssignCap F Z i₀ j₀) Z i₀ j₀ else P i j
theorem MECNetwork.alg4AssignPower_def (net : MECNetwork N M) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) (Z : UAVPlacement M) (i₀ : Fin N) (j₀ : Fin M) :
    net.alg4AssignPower F P Z i₀ j₀ = fun i j ↦ if i = i₀ ∧ j = j₀ then
      net.optimalTransmitPower (net.alg4AssignCap F Z i₀ j₀) Z i₀ j₀ else P i j := by rfl
@[simp] theorem MECNetwork.alg4AssignPower_apply (net : MECNetwork N M)
    (F : ComputingAllocation N M) (P : PowerAllocation N M) (Z : UAVPlacement M)
    (i₀ : Fin N) (j₀ : Fin M) (i : Fin N) (j : Fin M) :
    net.alg4AssignPower F P Z i₀ j₀ i j = if i = i₀ ∧ j = j₀ then
      net.optimalTransmitPower (net.alg4AssignCap F Z i₀ j₀) Z i₀ j₀ else P i j := by rfl
/-- Feasibility preservation of a single greedy UE-to-UAV offloading assignment step. -/
theorem MECNetwork.alg4_greedy_assign_preserves_feasible {net : MECNetwork N M}
    (hwf : net.IsWellFormed) {handled : Finset (Fin N)} {A : UserAssociation N M}
    {F : ComputingAllocation N M} {P : PowerAllocation N M} {Z : UAVPlacement M}
    (hpart : net.IsPartialProblem22Feasible handled A F P Z) {i₀ : Fin N} {j₀ : Fin M}
    (hi₀ : i₀ ∉ handled) (hquota : (∑ i : Fin N, A.a i j₀) + 1 ≤ net.U j₀)
    (hcov : net.horizDist Z i₀ j₀ ≤ Z.H j₀ * Real.tan (Z.θ j₀))
    (hfmin_pos : 0 < net.fUavAllocMin Z i₀ j₀)
    (hcap : (∑ i ∈ A.assocSet j₀, F.f i j₀) + net.fUavAllocMin Z i₀ j₀ ≤ net.barFUavMax j₀) :
    net.IsPartialProblem22Feasible (insert i₀ handled) (alg4AssignAssoc A i₀ j₀)
      (net.alg4AssignCap F Z i₀ j₀) (net.alg4AssignPower F P Z i₀ j₀) Z := by
  have hZ := hpart.placement_bounds; have hi₀_zero := hpart.unhandled_zero i₀ hi₀
  have hF'i₀ : (net.alg4AssignCap F Z i₀ j₀).f i₀ j₀ = net.fUavAllocMin Z i₀ j₀ := by simp
  rcases net.optimalTransmitPower_and_latency_of_eq_fUavAllocMin hwf hZ hfmin_pos hF'i₀ with
    ⟨hpow_max, hlat_T⟩
  have hbin' : (alg4AssignAssoc A i₀ j₀).IsBinary :=
    ⟨fun i ↦ by simp only [alg4AssignAssoc_a0]; split_ifs; exacts [Or.inl rfl, hpart.binary.1 i],
     fun i j ↦ by
       simp only [alg4AssignAssoc_a]; split_ifs
       exacts [Or.inr rfl, Or.inl rfl, hpart.binary.2 i j]⟩
  have ha_old {i : Fin N} {j : Fin M} (hij : ¬ (i = i₀ ∧ j = j₀))
      (h1 : (alg4AssignAssoc A i₀ j₀).a i j = 1) : A.a i j = 1 := by
    simp only [alg4AssignAssoc_a] at h1; by_cases hi : i = i₀
    · rw [hi] at h1; simp [show j ≠ j₀ from fun h ↦ hij ⟨hi, h⟩] at h1
    · simpa [hi] using h1
  refine
    { local_subset := hpart.local_subset.trans (Finset.subset_insert i₀ handled), binary := hbin'
      ue_cap_le := hpart.ue_cap_le, f0_nonneg := hpart.f0_nonneg, placement_bounds := hZ
      unhandled_zero := fun i hi ↦ by
        rcases not_or.mp (Finset.mem_insert.not.mp hi) with ⟨hne, hnh⟩
        exact ⟨by simp [hne, (hpart.unhandled_zero i hnh).1],
          fun j ↦ by simp [hne, (hpart.unhandled_zero i hnh).2 j]⟩
      handled_exclusive := fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with hi_eq | hmem
        · rw [hi_eq]; simp
        · simp [show i ≠ i₀ from fun h ↦ hi₀ (h ▸ hmem), hpart.handled_exclusive i hmem]
      latency_le := fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with hi_eq | hmem
        · rw [hi_eq, net.combinedLatency_eq_uavTaskLatency _ _ _ _ (j := j₀) (by simp) (by simp)
            (fun l hlj ↦ by simp [hlj]), MECNetwork.uavTaskLatency_def,
            show net.offloadRate Z (net.alg4AssignPower F P Z i₀ j₀) i₀ j₀ =
              net.offloadRate Z (net.optimalTransmitPower (net.alg4AssignCap F Z i₀ j₀) Z) i₀ j₀ by
              simp only [MECNetwork.offloadRate_def, MECNetwork.alg4AssignPower_apply, and_self,
                ↓reduceIte], ← MECNetwork.uavTaskLatency_def, hlat_T]
        · have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hmem)
          rw [show net.combinedLatency (alg4AssignAssoc A i₀ j₀) (net.alg4AssignCap F Z i₀ j₀)
              (net.alg4AssignPower F P Z i₀ j₀) Z i = net.combinedLatency A F P Z i by
            simp only [MECNetwork.combinedLatency_def, MECNetwork.uavTaskLatency_def,
              MECNetwork.localTaskLatency_def, MECNetwork.offloadRate_def, alg4AssignAssoc_a0,
              alg4AssignAssoc_a, MECNetwork.alg4AssignCap_f0, MECNetwork.alg4AssignCap_f,
              MECNetwork.alg4AssignPower_apply, hne, false_and, ↓reduceIte]]
          exact hpart.latency_le i hmem
      coverage_le := fun i j ↦ by
        by_cases hi : i = i₀
        · rw [hi]; by_cases hj : j = j₀
          · rw [hj]; simpa using hcov
          · simp [hj, H_mul_tan_θ_nonneg hwf hZ j]
        · simpa [hi] using hpart.coverage_le i j
      ue_power_le := fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with hi_eq | hmem
        · rw [hi_eq, net.uePower_eq_transmitPower _ _ _ (j := j₀) (by simp) (by simp)
            (fun l hlj ↦ by simp [hlj])]; simp [hpow_max]
        · have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hmem)
          rw [show net.uePower (alg4AssignAssoc A i₀ j₀) (net.alg4AssignCap F Z i₀ j₀)
              (net.alg4AssignPower F P Z i₀ j₀) i = net.uePower A F P i by
            simp only [MECNetwork.uePower_def, alg4AssignAssoc_a0, alg4AssignAssoc_a,
              MECNetwork.alg4AssignCap_f0, MECNetwork.alg4AssignPower_apply, hne, false_and,
              ↓reduceIte]]
          exact hpart.ue_power_le i hmem
      uav_bar_cap_le := fun j ↦ by
        by_cases hj : j = j₀
        · rw [hj, uavTotalCapacity_eq_sum_assocSet hbin']
          have hassoc_eq : (alg4AssignAssoc A i₀ j₀).assocSet j₀ = insert i₀ (A.assocSet j₀) := by
            ext i; simp only [UserAssociation.mem_assocSet, Finset.mem_insert, alg4AssignAssoc_a]
            by_cases h : i = i₀ <;> simp [h, hi₀_zero.2 j₀]
          have hnot_mem : i₀ ∉ A.assocSet j₀ := by simp [hi₀_zero.2 j₀]
          have hsum_eq : ∑ i ∈ A.assocSet j₀, (net.alg4AssignCap F Z i₀ j₀).f i j₀ =
              ∑ i ∈ A.assocSet j₀, F.f i j₀ :=
            Finset.sum_congr rfl (fun i hi ↦ by simp [show i ≠ i₀ from fun h ↦ hnot_mem (h ▸ hi)])
          rw [hassoc_eq, Finset.sum_insert hnot_mem, hF'i₀, hsum_eq]; linarith
        · rw [show uavTotalCapacity (alg4AssignAssoc A i₀ j₀) (net.alg4AssignCap F Z i₀ j₀) j =
              uavTotalCapacity A F j by
            rw [uavTotalCapacity_def, uavTotalCapacity_def]
            refine Finset.sum_congr rfl (fun i _ ↦ ?_); by_cases hi : i = i₀
            · rw [hi]; simp [hj, hi₀_zero.2 j]
            · simp [hi]]
          exact hpart.uav_bar_cap_le j
      uav_users_le := fun j ↦ by
        by_cases hj : j = j₀
        · rw [hj]
          have hsplit1 := Finset.add_sum_erase Finset.univ
            (fun i ↦ (alg4AssignAssoc A i₀ j₀).a i j₀) (Finset.mem_univ i₀)
          have hsplit2 := Finset.add_sum_erase Finset.univ (fun i ↦ A.a i j₀) (Finset.mem_univ i₀)
          have herase : ∑ i ∈ Finset.univ.erase i₀, (alg4AssignAssoc A i₀ j₀).a i j₀ =
              ∑ i ∈ Finset.univ.erase i₀, A.a i j₀ :=
            Finset.sum_congr rfl (fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1])
          have ha' : (alg4AssignAssoc A i₀ j₀).a i₀ j₀ = 1 := by simp
          linarith [hi₀_zero.2 j₀]
        · have hsum_eq : (∑ i : Fin N, (alg4AssignAssoc A i₀ j₀).a i j) = ∑ i : Fin N, A.a i j := by
            refine Finset.sum_congr rfl (fun i _ ↦ ?_); by_cases hi : i = i₀
            · rw [hi]; simp [hj, hi₀_zero.2 j]
            · simp [hi]
          rw [hsum_eq]; exact hpart.uav_users_le j
      f0_pos_of_local := fun i h1 ↦ by
        simp only [alg4AssignAssoc_a0] at h1; split_ifs at h1
        · norm_num at h1
        · exact hpart.f0_pos_of_local i h1
      f_nonneg := fun i j ↦ by
        simp only [MECNetwork.alg4AssignCap_f]; split_ifs
        exacts [le_of_lt hfmin_pos, hpart.f_nonneg i j]
      f_pos_of_assoc := fun i j h1 ↦ by
        by_cases hij : i = i₀ ∧ j = j₀
        · rw [hij.1, hij.2]; simp [hfmin_pos]
        · simpa [hij] using hpart.f_pos_of_assoc i j (ha_old hij h1)
      p_nonneg := fun i j ↦ by
        simp only [MECNetwork.alg4AssignPower_apply]; split_ifs
        exacts [le_of_lt (hpow_max ▸ hwf.pUeMax_pos i₀), hpart.p_nonneg i j]
      p_pos_of_assoc := fun i j h1 ↦ by
        by_cases hij : i = i₀ ∧ j = j₀
        · rw [hij.1, hij.2]; simp [hpow_max, hwf.pUeMax_pos i₀]
        · simpa [hij] using hpart.p_pos_of_assoc i j (ha_old hij h1) }
/-- When `handled = Finset.univ`, `IsPartialProblem22Feasible` yields `IsProblem22Feasible`. -/
theorem MECNetwork.isProblem22Feasible_of_isPartialProblem22Feasible_univ {net : MECNetwork N M}
    (hwf : net.IsWellFormed) {A : UserAssociation N M} {F : ComputingAllocation N M}
    {P : PowerAllocation N M} {Z : UAVPlacement M}
    (hpart : net.IsPartialProblem22Feasible Finset.univ A F P Z) :
    net.IsProblem22Feasible A F P Z := by
  have huav := fun j ↦ net.uavTotalPower_and_cap_le_of_le_barFUavMax hwf j
    (uavTotalCapacity_nonneg hpart.binary.a_nonneg hpart.f_nonneg j) (hpart.uav_bar_cap_le j)
  exact { binary := hpart.binary, exclusive := fun i ↦ hpart.handled_exclusive i (Finset.mem_univ i)
          uav_power_le := fun j ↦ (huav j).1, coverage_le := hpart.coverage_le
          latency_le := fun i ↦ hpart.latency_le i (Finset.mem_univ i)
          ue_power_le := fun i ↦ hpart.ue_power_le i (Finset.mem_univ i)
          uav_cap_le := fun j ↦ (huav j).2, uav_users_le := hpart.uav_users_le
          ue_cap_le := hpart.ue_cap_le, f0_nonneg := hpart.f0_nonneg
          f0_pos_of_local := hpart.f0_pos_of_local, f_nonneg := hpart.f_nonneg
          f_pos_of_assoc := hpart.f_pos_of_assoc, p_nonneg := hpart.p_nonneg
          p_pos_of_assoc := hpart.p_pos_of_assoc, placement_bounds := hpart.placement_bounds }
/-- Off-by-one user-quota counterexample on a well-formed $2$-UE, $1$-UAV network ($U_0 = 1$). -/
theorem alg4_step10_quota_off_by_one_counterexample :
    ∃ (net : MECNetwork 2 1) (A : UserAssociation 2 1)
      (F : ComputingAllocation 2 1) (P : PowerAllocation 2 1) (Z : UAVPlacement 1),
      net.IsWellFormed ∧ net.U 0 = 1 ∧ 0 ∈ net.offloadRequiredUESet ∧
      1 ∈ net.offloadRequiredUESet ∧ net.IsPartialProblem22Feasible {0} A F P Z ∧
      (∑ i : Fin 2, A.a i 0) = 1 ∧ (∑ i : Fin 2, A.a i 0) ≤ net.U 0 ∧
      net.horizDist Z 1 0 ≤ Z.H 0 * Real.tan (Z.θ 0) ∧ 0 < net.fUavAllocMin Z 1 0 ∧
      (∑ i ∈ A.assocSet 0, F.f i 0) + net.fUavAllocMin Z 1 0 ≤ net.barFUavMax 0 ∧
      (∑ i : Fin 2, (alg4AssignAssoc A 1 0).a i 0) = 2 ∧
      ∀ (F' : ComputingAllocation 2 1) (P' : PowerAllocation 2 1) (Z' : UAVPlacement 1),
        ¬ net.IsProblem22Feasible (alg4AssignAssoc A 1 0) F' P' Z' := by
  let net : MECNetwork 2 1 :=
    { F := fun _ ↦ (10 : ℝ) ^ 7, D := fun _ ↦ (10 : ℝ) ^ 5, T := 1, fUeMax := fun _ ↦ (10 : ℝ) ^ 6
      κ := fun _ ↦ (10 : ℝ) ^ (-28 : ℤ), ν := fun _ ↦ 3, pUeMax := fun _ ↦ 5 / 100
      s := fun _ ↦ (10 : ℝ) ^ (-28 : ℤ), w := fun _ ↦ 3, fUavMax := fun _ ↦ (10 : ℝ) ^ 9
      x := fun _ ↦ 0, y := fun _ ↦ 0, G0 := 22846 / 10000, g0 := 142 / (10 : ℝ) ^ 6
      σSq := (10 : ℝ) ^ (-14 : ℤ), B := (10 : ℝ) ^ 6, U := fun _ ↦ 1, W1 := 10, W2 := 1
      Q := fun _ ↦ 100, pUavMax := fun _ ↦ 110, hMin := fun _ ↦ 10, hMax := fun _ ↦ 50
      θMin := fun _ ↦ Real.pi / 6, θMax := fun _ ↦ Real.pi / 3 }
  have hwf : net.IsWellFormed := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩ <;>
      first | (norm_num [net]; done) | (intro _; norm_num [net]; done)
            | (intro _; dsimp [net]; linarith [Real.pi_pos])
  have hloc_empty : net.locallyFeasibleUESet = ∅ := by
    ext i; simp only [MECNetwork.mem_locallyFeasibleUESet, Finset.notMem_empty, iff_false, not_le,
      MECNetwork.fUeLocalMin_def, MECNetwork.fUeLocalMax_def]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num [net])
  have hoff : ∀ i : Fin 2, i ∈ net.offloadRequiredUESet := fun i ↦ by
    rw [MECNetwork.offloadRequiredUESet_def, hloc_empty]; simp
  let Z := net.alg4InitPlacement (fun _ ↦ 0) (fun _ ↦ 0)
  have hZ : Z.InBounds net := ⟨fun _ ↦ by simp [Z]; norm_num [net],
    fun _ ↦ by simp [Z]; dsimp [net]; linarith [Real.pi_pos]⟩
  have hfmin_bound : ∀ i : Fin 2,
      0 < net.fUavAllocMin Z i 0 ∧ net.fUavAllocMin Z i 0 ≤ 2 * (10 : ℝ) ^ 7 := fun i ↦ by
    rw [MECNetwork.fUavAllocMin_def]
    set r0 := net.B * Real.logb 2 (1 + net.pUeMax i / net.channelFactorG Z i 0)
    have hG_le : net.channelFactorG Z i 0 ≤ 5 / 100 := by
      simp [MECNetwork.channelFactorG_def, MECNetwork.horizDistSq_def, MECNetwork.alphaParam_def,
        Z]; dsimp [net]; nlinarith [Real.pi_pos, Real.pi_le_four]
    have hsnr : 1 ≤ net.pUeMax i / net.channelFactorG Z i 0 := by
      rw [one_le_div (net.channelFactorG_pos hwf hZ i 0)]; simpa [net] using hG_le
    have hlog : 1 ≤ Real.logb 2 (1 + net.pUeMax i / net.channelFactorG Z i 0) :=
      (one_le_div (Real.log_pos (by norm_num))).mpr (Real.log_le_log (by norm_num) (by linarith))
    have hrate : (10 : ℝ) ^ 6 ≤ r0 := by dsimp [r0]; have : net.B = (10 : ℝ) ^ 6 := rfl; nlinarith
    have htTr : net.D i / r0 ≤ 1 / 10 := (div_le_div_of_nonneg_left
      (show (0 : ℝ) ≤ net.D i by norm_num [net]) (by norm_num) hrate).trans (by norm_num [net])
    have hden_ge : 9 / 10 ≤ net.T - net.D i / r0 := by have : net.T = 1 := rfl; linarith
    exact ⟨div_pos (by norm_num [net]) (by linarith), (div_le_div_of_nonneg_left
      (by norm_num [net]) (by norm_num) hden_ge).trans (by norm_num [net])⟩
  have hbar_ge : (10 : ℝ) ^ 9 ≤ net.barFUavMax 0 := by
    rw [MECNetwork.barFUavMax_def, le_min_iff]; refine ⟨?_, by norm_num [net]⟩
    have hr := Real.rpow_le_rpow (by positivity)
      (show ((10 : ℝ) ^ 9) ^ (3 : ℝ) ≤ (110 - 100) / (10 : ℝ) ^ (-28 : ℤ) by norm_num)
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
      Real.rpow_one] at hr; simpa [net] using hr
  have hinit := hloc_empty ▸ net.alg4_init_localSet_isPartialFeasible hwf (fun _ ↦ 0) (fun _ ↦ 0)
  have hcov_all : ∀ i : Fin 2, net.horizDist Z i 0 ≤ Z.H 0 * Real.tan (Z.θ 0) := fun i ↦ by
    rw [show net.horizDist Z i 0 = 0 by simp [MECNetwork.horizDist_def, MECNetwork.horizDistSq_def,
      net, Z]]; exact H_mul_tan_θ_nonneg hwf hZ 0
  let A := alg4AssignAssoc net.alg4InitAssoc 0 0; let F := net.alg4AssignCap net.alg4InitCap Z 0 0
  let P := net.alg4AssignPower net.alg4InitCap net.alg4InitPower Z 0 0
  have hpart1 : net.IsPartialProblem22Feasible {0} A F P Z := by
    simpa using net.alg4_greedy_assign_preserves_feasible hwf hinit (Finset.notMem_empty 0)
      (by simp [net]) (hcov_all 0) (hfmin_bound 0).1 (by
        rw [show net.alg4InitAssoc.assocSet 0 = ∅ by ext i; simp, Finset.sum_empty, zero_add]
        linarith [(hfmin_bound 0).2])
  have hsum1 : (∑ i : Fin 2, A.a i 0) = 1 := by simp [A]
  have hsum2 : (∑ i : Fin 2, (alg4AssignAssoc A 1 0).a i 0) = 2 := by simp [A]; norm_num
  have hcap2 : (∑ i ∈ A.assocSet 0, F.f i 0) + net.fUavAllocMin Z 1 0 ≤ net.barFUavMax 0 := by
    rw [show A.assocSet 0 = {0} by ext i; fin_cases i <;> simp [A], Finset.sum_singleton,
      show F.f 0 0 = net.fUavAllocMin Z 0 0 by simp [F]]
    linarith [(hfmin_bound 0).2, (hfmin_bound 1).2]
  refine ⟨net, A, F, P, Z, hwf, rfl, hoff 0, hoff 1, hpart1, hsum1, by rw [hsum1], hcov_all 1,
    (hfmin_bound 1).1, hcap2, hsum2, fun _ _ _ hfeas2 ↦ ?_⟩
  have hq := hfeas2.uav_users_le 0; rw [hsum2] at hq; norm_num [net] at hq

/-! ### Comparative Statics with Respect to Latency, UAV Capacity, CPU Cycles, and Data Size -/

private theorem f_pos_of_lt_T_mul {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (F : ComputingAllocation N M) (i : Fin N) (j : Fin M) {F_i : ℝ} (hFi : 0 < F_i)
    (hf : F_i < net.T * F.f i j) : 0 < F.f i j := by
  by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hwf.T_pos) hle]
private theorem locationFactorL_le_of_exp_le (net1 net2 : MECNetwork N M)
    (hg0 : net2.g0 = net1.g0) (hG0 : net2.G0 = net1.G0) (hσ : net2.σSq = net1.σSq)
    (hα_pos : 0 < net1.alphaParam) (F : ComputingAllocation N M) (i : Fin N) (j : Fin M)
    (hexp : net1.D i * F.f i j / (net1.B * (net1.T * F.f i j - net1.F i)) ≤
      net2.D i * F.f i j / (net2.B * (net2.T * F.f i j - net2.F i))) :
    net1.locationFactorL F i j ≤ net2.locationFactorL F i j := by
  rw [MECNetwork.locationFactorL_def, MECNetwork.locationFactorL_def,
    show net2.alphaParam = net1.alphaParam by simp only [MECNetwork.alphaParam_def, hg0, hG0, hσ]]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) 1)
    (le_of_lt (one_div_pos.mpr hα_pos))
private theorem optimalTransmitPower_le_of_locationFactorL_le (net1 net2 : MECNetwork N M)
    (hx : net2.x = net1.x) (hy : net2.y = net1.y) (F : ComputingAllocation N M)
    (Z : UAVPlacement M) (i : Fin N) (j : Fin M)
    (hL : net1.locationFactorL F i j ≤ net2.locationFactorL F i j) :
    net1.optimalTransmitPower F Z i j ≤ net2.optimalTransmitPower F Z i j := by
  simp only [MECNetwork.optimalTransmitPower_def, MECNetwork.horizDistSq_def, hx, hy]
  exact mul_le_mul_of_nonneg_right hL (by positivity)
/-- Increasing the latency deadline from $T$ to $T' \ge T$ decreases `locationFactorL`. -/
theorem MECNetwork.locationFactorL_antitone_T {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (F : ComputingAllocation N M) (i : Fin N) (j : Fin M) {T' : ℝ} (hT : net.T ≤ T')
    (hf : net.F i < net.T * F.f i j) :
    ({ net with T := T' } : MECNetwork N M).locationFactorL F i j ≤ net.locationFactorL F i j := by
  have hf_pos := f_pos_of_lt_T_mul hwf F i j (hwf.F_pos i) hf
  exact locationFactorL_le_of_exp_le { net with T := T' } net rfl rfl rfl (net.alphaParam_pos hwf)
    F i j (div_le_div_of_nonneg_left (mul_nonneg (le_of_lt (hwf.D_pos i)) (le_of_lt hf_pos))
      (mul_pos hwf.B_pos (sub_pos.mpr hf)) (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (mul_le_mul_of_nonneg_right hT (le_of_lt hf_pos)) _)
        (le_of_lt hwf.B_pos)))
/-- Increasing the latency deadline from $T$ to $T' \ge T$ decreases `optimalTransmitPower`. -/
theorem MECNetwork.optimalTransmitPower_antitone_T {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (F : ComputingAllocation N M) (Z : UAVPlacement M) (i : Fin N) (j : Fin M) {T' : ℝ}
    (hT : net.T ≤ T') (hf : net.F i < net.T * F.f i j) :
    ({ net with T := T' } : MECNetwork N M).optimalTransmitPower F Z i j ≤
      net.optimalTransmitPower F Z i j :=
  optimalTransmitPower_le_of_locationFactorL_le { net with T := T' } net rfl rfl F Z i j
    (net.locationFactorL_antitone_T hwf F i j hT hf)
/-- Relaxing the latency deadline from $T$ to $T' \ge T$ preserves `IsProblem22Feasible`. -/
theorem MECNetwork.isProblem22Feasible_of_T_le {net : MECNetwork N M} {A : UserAssociation N M}
    {F : ComputingAllocation N M} {P : PowerAllocation N M} {Z : UAVPlacement M} {T' : ℝ}
    (hT : net.T ≤ T') (hfeas : net.IsProblem22Feasible A F P Z) :
    ({ net with T := T' } : MECNetwork N M).IsProblem22Feasible A F P Z :=
  { hfeas with latency_le := fun i ↦ (hfeas.latency_le i).trans hT }
/-- Increasing $f_{j,\max}^{\mathrm{uav}}$ increases `barFUavMax`. -/
theorem MECNetwork.barFUavMax_mono_fUavMax (net : MECNetwork N M) {fUavMax' : Fin M → ℝ}
    (j : Fin M) (hf : net.fUavMax j ≤ fUavMax' j) :
    net.barFUavMax j ≤ ({ net with fUavMax := fUavMax' } : MECNetwork N M).barFUavMax j := by
  simp only [MECNetwork.barFUavMax_def]; exact min_le_min_left _ hf
/-- Increasing $f_{j,\max}^{\mathrm{uav}}$ preserves `IsProblem22Feasible`. -/
theorem MECNetwork.isProblem22Feasible_of_fUavMax_le {net : MECNetwork N M}
    {A : UserAssociation N M} {F : ComputingAllocation N M} {P : PowerAllocation N M}
    {Z : UAVPlacement M} {fUavMax' : Fin M → ℝ} (hf : ∀ j, net.fUavMax j ≤ fUavMax' j)
    (hfeas : net.IsProblem22Feasible A F P Z) :
    ({ net with fUavMax := fUavMax' } : MECNetwork N M).IsProblem22Feasible A F P Z :=
  { hfeas with uav_cap_le := fun j ↦ (hfeas.uav_cap_le j).trans (hf j) }
/-- Increasing required task CPU cycles from $F_i$ to $F'_i \ge F_i$ increases `locationFactorL`. -/
theorem MECNetwork.locationFactorL_mono_F {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (F : ComputingAllocation N M) (i : Fin N) (j : Fin M) {F' : Fin N → ℝ} (hF : net.F i ≤ F' i)
    (hf : F' i < net.T * F.f i j) :
    net.locationFactorL F i j ≤ ({ net with F := F' } : MECNetwork N M).locationFactorL F i j := by
  have hf_pos := f_pos_of_lt_T_mul hwf F i j (lt_of_lt_of_le (hwf.F_pos i) hF) hf
  exact locationFactorL_le_of_exp_le net { net with F := F' } rfl rfl rfl (net.alphaParam_pos hwf)
    F i j (div_le_div_of_nonneg_left (mul_nonneg (le_of_lt (hwf.D_pos i)) (le_of_lt hf_pos))
      (mul_pos hwf.B_pos (sub_pos.mpr hf))
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hF _) (le_of_lt hwf.B_pos)))
/-- Increasing required task CPU cycles increases `optimalTransmitPower`. -/
theorem MECNetwork.optimalTransmitPower_mono_F {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (F : ComputingAllocation N M) (Z : UAVPlacement M) (i : Fin N) (j : Fin M) {F' : Fin N → ℝ}
    (hF : net.F i ≤ F' i) (hf : F' i < net.T * F.f i j) :
    net.optimalTransmitPower F Z i j ≤
      ({ net with F := F' } : MECNetwork N M).optimalTransmitPower F Z i j :=
  optimalTransmitPower_le_of_locationFactorL_le net { net with F := F' } rfl rfl F Z i j
    (net.locationFactorL_mono_F hwf F i j hF hf)
/-- Increasing required task CPU cycles increases `combinedLatency`. -/
theorem MECNetwork.combinedLatency_mono_F (net : MECNetwork N M) {A : UserAssociation N M}
    {F : ComputingAllocation N M} (P : PowerAllocation N M) (Z : UAVPlacement M) (i : Fin N)
    {F' : Fin N → ℝ} (hF : net.F i ≤ F' i) (ha0 : 0 ≤ A.a0 i) (ha : ∀ j, 0 ≤ A.a i j)
    (hf0 : 0 ≤ F.f0 i) (hf : ∀ j, 0 ≤ F.f i j) : net.combinedLatency A F P Z i ≤
      ({ net with F := F' } : MECNetwork N M).combinedLatency A F P Z i := by
  simp only [MECNetwork.combinedLatency_def, MECNetwork.uavTaskLatency_def,
    MECNetwork.localTaskLatency_def, MECNetwork.offloadRate_def,
    MECNetwork.alphaParam_def, MECNetwork.horizDistSq_def]
  exact add_le_add (Finset.sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (div_le_div_of_nonneg_right hF (hf j))) (ha j)))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hF hf0) ha0)
/-- Decreasing required task CPU cycles preserves `IsProblem22Feasible`. -/
theorem MECNetwork.isProblem22Feasible_of_F_ge {net : MECNetwork N M} {A : UserAssociation N M}
    {F : ComputingAllocation N M} {P : PowerAllocation N M} {Z : UAVPlacement M} {F' : Fin N → ℝ}
    (hF : ∀ i, F' i ≤ net.F i) (hfeas : net.IsProblem22Feasible A F P Z) :
    ({ net with F := F' } : MECNetwork N M).IsProblem22Feasible A F P Z :=
  { hfeas with latency_le := fun i ↦
      (({ net with F := F' } : MECNetwork N M).combinedLatency_mono_F P Z i (hF i)
        (hfeas.binary.a0_nonneg i) (hfeas.binary.a_nonneg i) (hfeas.f0_nonneg i)
        (hfeas.f_nonneg i)).trans (hfeas.latency_le i) }
/-- Increasing offloaded task data size from $D_i$ to $D'_i \ge D_i$ increases `locationFactorL`. -/
theorem MECNetwork.locationFactorL_mono_D {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (F : ComputingAllocation N M) (i : Fin N) (j : Fin M) {D' : Fin N → ℝ} (hD : net.D i ≤ D' i)
    (hf : net.F i < net.T * F.f i j) :
    net.locationFactorL F i j ≤ ({ net with D := D' } : MECNetwork N M).locationFactorL F i j := by
  have hf_pos := f_pos_of_lt_T_mul hwf F i j (hwf.F_pos i) hf
  exact locationFactorL_le_of_exp_le net { net with D := D' } rfl rfl rfl (net.alphaParam_pos hwf)
    F i j (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD (le_of_lt hf_pos))
      (le_of_lt (mul_pos hwf.B_pos (sub_pos.mpr hf))))
/-- Increasing offloaded task data size increases `optimalTransmitPower`. -/
theorem MECNetwork.optimalTransmitPower_mono_D {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (F : ComputingAllocation N M) (Z : UAVPlacement M) (i : Fin N) (j : Fin M) {D' : Fin N → ℝ}
    (hD : net.D i ≤ D' i) (hf : net.F i < net.T * F.f i j) :
    net.optimalTransmitPower F Z i j ≤
      ({ net with D := D' } : MECNetwork N M).optimalTransmitPower F Z i j :=
  optimalTransmitPower_le_of_locationFactorL_le net { net with D := D' } rfl rfl F Z i j
    (net.locationFactorL_mono_D hwf F i j hD hf)
/-- Increasing offloaded task data size increases `combinedLatency`. -/
theorem MECNetwork.combinedLatency_mono_D (net : MECNetwork N M) {A : UserAssociation N M}
    (F : ComputingAllocation N M) (P : PowerAllocation N M) (Z : UAVPlacement M) (i : Fin N)
    {D' : Fin N → ℝ} (hD : net.D i ≤ D' i) (ha : ∀ j, 0 ≤ A.a i j)
    (hr : ∀ j, 0 ≤ net.offloadRate Z P i j) : net.combinedLatency A F P Z i ≤
      ({ net with D := D' } : MECNetwork N M).combinedLatency A F P Z i := by
  have hrate : ∀ j, ({ net with D := D' } : MECNetwork N M).offloadRate Z P i j =
      net.offloadRate Z P i j := fun j ↦ by
    simp only [MECNetwork.offloadRate_def, MECNetwork.alphaParam_def, MECNetwork.horizDistSq_def]
  simp only [MECNetwork.combinedLatency_def, MECNetwork.uavTaskLatency_def,
    MECNetwork.localTaskLatency_def, hrate]
  exact add_le_add (Finset.sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right hD (hr j)) le_rfl) (ha j))) le_rfl
/-- Decreasing offloaded task data sizes preserves `IsProblem22Feasible`. -/
theorem MECNetwork.isProblem22Feasible_of_D_ge {net : MECNetwork N M} (hwf : net.IsWellFormed)
    {A : UserAssociation N M} {F : ComputingAllocation N M} {P : PowerAllocation N M}
    {Z : UAVPlacement M} {D' : Fin N → ℝ} (hD : ∀ i, D' i ≤ net.D i)
    (hfeas : net.IsProblem22Feasible A F P Z) :
    ({ net with D := D' } : MECNetwork N M).IsProblem22Feasible A F P Z := by
  have hr : ∀ i j, 0 ≤ ({ net with D := D' } : MECNetwork N M).offloadRate Z P i j := fun i j ↦ by
    rw [show ({ net with D := D' } : MECNetwork N M).offloadRate Z P i j = net.offloadRate Z P i j
      by simp only [MECNetwork.offloadRate_def, MECNetwork.alphaParam_def,
        MECNetwork.horizDistSq_def]]
    rcases eq_or_lt_of_le (hfeas.p_nonneg i j) with hp0 | hp_pos
    · rw [net.offloadRate_eq_B_mul_logb_channelFactorG, ← hp0, zero_div, add_zero, Real.logb_one,
        mul_zero]
    · exact le_of_lt (net.offloadRate_pos hwf hfeas.placement_bounds hp_pos)
  exact { hfeas with latency_le := fun i ↦
    (({ net with D := D' } : MECNetwork N M).combinedLatency_mono_D F P Z i (hD i)
      (hfeas.binary.a_nonneg i) (hr i)).trans (hfeas.latency_le i) }

export MECNetwork
  (locallyFeasibleUESet mem_locallyFeasibleUESet offloadRequiredUESet mem_offloadRequiredUESet
   disjoint_locallyFeasibleUESet_offloadRequiredUESet
   locallyFeasibleUESet_union_offloadRequiredUESet
   exists_feasible_local_capacity_iff_mem_locallyFeasibleUESet channelFactorG_min_alt_beamwidth_le
   offloadRate_le_min_alt_beamwidth fcmDistSq fcmDistSq_pos fcmObj fcmObj_nonneg fcmOptimalAssoc
   fcmOptimalAssoc_pos sum_fcmOptimalAssoc isFcmAssocFeasible_fcmOptimalAssoc
   fcmOptimalAssoc_isMinOn fcmOptimalX fcmOptimalY fcmOptimalXY_isMin fcmAlg4ObjSeq
   fcm_alternating_converges exists_uavCap_feasible_iff_sum_fUavAllocMin_le fUavAllocMin_pos_iff
   optimalTransmitPower_and_latency_of_eq_fUavAllocMin uavTotalPower_and_cap_le_of_le_barFUavMax
   IsPartialProblem22Feasible alg4InitAssoc alg4InitCap alg4InitPower alg4InitPlacement
   alg4_init_localSet_isPartialFeasible alg4AssignCap alg4AssignPower
   alg4_greedy_assign_preserves_feasible isProblem22Feasible_of_isPartialProblem22Feasible_univ
   locationFactorL_antitone_T optimalTransmitPower_antitone_T isProblem22Feasible_of_T_le
   barFUavMax_mono_fUavMax isProblem22Feasible_of_fUavMax_le locationFactorL_mono_F
   optimalTransmitPower_mono_F combinedLatency_mono_F isProblem22Feasible_of_F_ge
   locationFactorL_mono_D optimalTransmitPower_mono_D combinedLatency_mono_D
   isProblem22Feasible_of_D_ge)

end Papers.arxiv_1902_03158
