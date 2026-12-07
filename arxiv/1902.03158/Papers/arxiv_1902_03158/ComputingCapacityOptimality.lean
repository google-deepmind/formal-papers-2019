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

public import Papers.arxiv_1902_03158.ComputingCapacity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Per-UAV Computing Capacity Allocation: KKT System, Case Analysis, and Counterexamples

This module formalizes the Karush-Kuhn-Tucker (KKT) optimality analysis, closed-form clamped
water-filling solutions, multiplier root existence and uniqueness, boundary case characterization,
and boundary/threshold counterexamples for the per-UAV computing capacity allocation subproblem
(Problem (42), Section III-C, Theorem 2, Eqs. (43)–(47), and Appendix C, Eqs. (C.1)–(C.7)) from
Zhaohui Yang, Cunhua Pan, Kezhi Wang, and Mohammad Shikh-Bahaei, *"Energy Efficient Resource
Allocation in UAV-Enabled Mobile Edge Computing Networks"* (`arXiv:1902.03158v2`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_1902_03158.MECNetwork.uavCapLagrangian`,
  `MECNetwork.hasDerivAt_uavCapLagrangian_coord`, `MECNetwork.IsUavCapKKT`, and
  `MECNetwork.uavCapSubproblem_optimal_of_isUavCapKKT`: Partial Lagrangian function
  $\mathcal{L}_1$ (Eq. (C.1)), coordinate partial derivative formula, KKT optimality conditions
  (Eq. (C.2)) with lower-bound and capacity complementary slackness, and global KKT sufficiency.
- `Papers.arxiv_1902_03158.MECNetwork.uavCase1Alloc`, `MECNetwork.uavCase2Alloc`,
  `MECNetwork.uavCase1Alloc_zero_eq_uavCase2Alloc_barFUavMax`,
  `MECNetwork.isUavCapKKT_uavCase1Alloc`, `MECNetwork.theorem2_case1_optimal_computing_allocation`,
  `MECNetwork.theorem2_case1_exists_pos_root_tau_of_le`,
  `MECNetwork.theorem2_case1_exists_root_tau`, `MECNetwork.isUavCapKKT_uavCase2Alloc`,
  `MECNetwork.theorem2_case2_optimal_computing_allocation`,
  `MECNetwork.theorem2_case2_existsUnique_root_nu`,
  `MECNetwork.uavCapSubproblem_eq_fUavAllocMin_of_sum_eq`, and
  `MECNetwork.theorem2_optimal_computing_allocation`: Clamped Case 1 and Case 2 primal
  allocations (Eqs. (43)–(47)), KKT verification, global optimality, existence and uniqueness of
  the multipliers $\tau_j > 0$ and $\nu_j \in [\sum_{i \in \mathcal{N}_j} f_{ij,\min},
  \bar{f}_{j,\max}^{\mathrm{uav}}]$, tight-boundary collapse, and unified optimality dichotomy.
- `Papers.arxiv_1902_03158.theorem2_unclamped_eq38_infeasible_counterexample` and
  `Papers.arxiv_1902_03158.theorem2_unbarred_threshold_infeasible_counterexample`: Concrete
  jointly feasible counterexamples demonstrating the necessity of clamping Eq. (43) (legacy suffix
  `eq38`) at $f_{ij,\min}$ and using the effective capacity $\bar{f}_{j,\max}^{\mathrm{uav}}$ in
  the case-split threshold.

## Source correspondence

- Appendix C, Eqs. (C.1)–(C.2) (`uav_association_computing_location0213-v3.tex`, lines 1365–1392):
  `MECNetwork.uavCapLagrangian`, `MECNetwork.hasDerivAt_uavCapLagrangian_coord`,
  `MECNetwork.IsUavCapKKT`, `MECNetwork.uavCapSubproblem_optimal_of_isUavCapKKT`.
- Section III-C, Theorem 2, Eqs. (43)–(47) (lines 734–762) and Appendix C, Eqs. (C.3)–(C.7)
  (lines 1394–1438):
  `MECNetwork.uavCase1Alloc`, `MECNetwork.uavCase2Alloc`,
  `MECNetwork.uavCase1Alloc_zero_eq_uavCase2Alloc_barFUavMax`,
  `MECNetwork.isUavCapKKT_uavCase1Alloc`, `MECNetwork.theorem2_case1_optimal_computing_allocation`,
  `MECNetwork.theorem2_case1_exists_pos_root_tau_of_le`,
  `MECNetwork.theorem2_case1_exists_root_tau`, `MECNetwork.isUavCapKKT_uavCase2Alloc`,
  `MECNetwork.theorem2_case2_optimal_computing_allocation`,
  `MECNetwork.theorem2_case2_existsUnique_root_nu`,
  `MECNetwork.uavCapSubproblem_eq_fUavAllocMin_of_sum_eq`,
  `MECNetwork.theorem2_optimal_computing_allocation`.

## Formalization notes

- In Theorem 2 (`arXiv:1902.03158v2`, Section III-C, `uav_association_computing_location0213-v3.tex`
  line 738), Eq. (43) is printed without the lower-bound projection `|_{f_{ij,\min}}`, whereas
  Eq. (45) (line 747) and Appendix C (line 1405, invoking Eq. (C.2d)) require clamping at
  $f_{ij,\min}$; see `theorem2_unclamped_eq38_infeasible_counterexample`.
- In Theorem 2 (`arXiv:1902.03158v2`, Section III-C, `uav_association_computing_location0213-v3.tex`
  lines 735 and 750), the case-split threshold is printed with the unbarred CPU limit
  $(f_{j,\max}^{\mathrm{uav}})^{w_j - 1}$ instead of the effective limit
  $(\bar{f}_{j,\max}^{\mathrm{uav}})^{w_j - 1}$ established in Appendix C (Eq. (C.5), line 1418,
  and Eq. (C.7), line 1436); see `theorem2_unbarred_threshold_infeasible_counterexample`.
- At the tight boundary $\sum_{i \in \mathcal{N}_j} f_{ij,\min} = \bar{f}_{j,\max}^{\mathrm{uav}}$,
  $f_{ij}^* = f_{ij,\min}$ is the unique feasible allocation while $\tau_j$ in Eq. (45) is
  non-unique; `MECNetwork.theorem2_optimal_computing_allocation` separates this case cleanly and
  records the Eq. (40) domain guard $F_i / T < f_{ij,\min}$.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1902_03158

variable {N M : ℕ}

/-! ### Lagrangian Function, Coordinate Partial Derivative, and KKT Optimality -/

/-- Partial Lagrangian function
$\mathcal{L}_1(\pmb f_j, \tau_j) = W_1 \sum_{i \in \mathcal{N}_j} G_{ij}
\left(2^{\frac{D_i f_{ij}}{B(T f_{ij} - F_i)}} - 1\right) +
W_2 s_j \left(\sum_{i \in \mathcal{N}_j} f_{ij}\right)^{w_j} +
\tau_j \left(\sum_{i \in \mathcal{N}_j} f_{ij} - \bar{f}_{j,\max}^{\mathrm{uav}}\right)$
of the per-UAV computing capacity allocation subproblem with capacity multiplier $\tau_j$. -/
noncomputable def MECNetwork.uavCapLagrangian (net : MECNetwork N M)
    (A : UserAssociation N M) (Z : UAVPlacement M) (j : Fin M)
    (f_j : Fin N → ℝ) (τ_j : ℝ) : ℝ :=
  net.uavCapSubproblemObj A Z j f_j +
    τ_j * ((∑ i ∈ A.assocSet j, f_j i) - net.barFUavMax j)

theorem MECNetwork.uavCapLagrangian_def (net : MECNetwork N M)
    (A : UserAssociation N M) (Z : UAVPlacement M) (j : Fin M)
    (f_j : Fin N → ℝ) (τ_j : ℝ) :
    net.uavCapLagrangian A Z j f_j τ_j =
      net.uavCapSubproblemObj A Z j f_j +
        τ_j * ((∑ i ∈ A.assocSet j, f_j i) - net.barFUavMax j) := by rfl

/-- Coordinate partial derivative of the per-UAV Lagrangian `uavCapLagrangian` with respect to
$f_{ij}$ for an associated user $i \in \mathcal{N}_j$ with $f_{ij} > F_i / T$ and non-negative
associated allocations:
$\frac{\partial \mathcal{L}_1}{\partial f_{ij}} = h_{ij}(f_{ij}) +
W_2 s_j w_j \left(\sum_{l \in \mathcal{N}_j} f_{lj}\right)^{w_j - 1} + \tau_j$. -/
theorem MECNetwork.hasDerivAt_uavCapLagrangian_coord
    {net : MECNetwork N M} (hwf : net.IsWellFormed)
    (A : UserAssociation N M) (Z : UAVPlacement M) {j : Fin M}
    {f_j : Fin N → ℝ} (τ_j : ℝ) {i : Fin N} (hi : i ∈ A.assocSet j)
    (hf_i : net.F i / net.T < f_j i) (hf_nonneg : ∀ l ∈ A.assocSet j, 0 ≤ f_j l) :
    HasDerivAt (fun t ↦ net.uavCapLagrangian A Z j (Function.update f_j i t) τ_j)
      (net.marginalTxPowerH Z i j (f_j i) +
        net.W2 * net.s j * net.w j * (∑ l ∈ A.assocSet j, f_j l) ^ (net.w j - 1) + τ_j)
      (f_j i) := by
  let S_rest : ℝ := ∑ l ∈ (A.assocSet j).erase i, f_j l
  let Tx_rest : ℝ := ∑ l ∈ (A.assocSet j).erase i, net.channelFactorG Z l j *
    ((2 : ℝ) ^ (net.D l * f_j l / (net.B * (net.T * f_j l - net.F l))) - 1)
  let S : ℝ := ∑ l ∈ A.assocSet j, f_j l
  have hS_eq : f_j i + S_rest = S := Finset.add_sum_erase (A.assocSet j) f_j hi
  have hS_pos : 0 < S := Finset.sum_pos' hf_nonneg
    ⟨i, hi, lt_trans (div_pos (hwf.F_pos i) hwf.T_pos) hf_i⟩
  have hrew : ∀ t : ℝ, net.uavCapLagrangian A Z j (Function.update f_j i t) τ_j =
      (net.W1 * net.channelFactorG Z i j *
        ((2 : ℝ) ^ (net.D i * t / (net.B * (net.T * t - net.F i))) - 1) + net.W1 * Tx_rest) +
      net.W2 * net.s j * (t + S_rest) ^ (net.w j) +
      τ_j * ((t + S_rest) - net.barFUavMax j) := fun t ↦ by
    have hsum_upd : ∑ l ∈ A.assocSet j, Function.update f_j i t l = t + S_rest := by
      rw [← Finset.add_sum_erase (A.assocSet j) _ hi, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl
        (fun l hl ↦ Function.update_of_ne (Finset.mem_erase.mp hl).1 _ _)
    have htx_upd : ∑ l ∈ A.assocSet j, net.channelFactorG Z l j *
          ((2 : ℝ) ^ (net.D l * Function.update f_j i t l /
            (net.B * (net.T * Function.update f_j i t l - net.F l))) - 1) =
        net.channelFactorG Z i j *
          ((2 : ℝ) ^ (net.D i * t / (net.B * (net.T * t - net.F i))) - 1) + Tx_rest := by
      rw [← Finset.add_sum_erase (A.assocSet j) _ hi, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl (fun l hl ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hl).1])
    rw [MECNetwork.uavCapLagrangian_def, MECNetwork.uavCapSubproblemObj_def, hsum_upd, htx_upd]
    ring
  have hd1 : HasDerivAt
      (fun t : ℝ ↦ net.W1 * net.channelFactorG Z i j *
        ((2 : ℝ) ^ (net.D i * t / (net.B * (net.T * t - net.F i))) - 1) + net.W1 * Tx_rest)
      (net.marginalTxPowerH Z i j (f_j i)) (f_j i) :=
    (net.hasDerivAt_uavTxTerm_eq_marginalTxPowerH hwf Z i j hf_i).add_const (net.W1 * Tx_rest)
  have hd_sum : HasDerivAt (fun t : ℝ ↦ t + S_rest) 1 (f_j i) := by
    simpa using (hasDerivAt_id (f_j i)).add_const S_rest
  have hd_rpow : HasDerivAt (fun u : ℝ ↦ u ^ (net.w j))
      (net.w j * S ^ (net.w j - 1)) (f_j i + S_rest) := by
    rw [hS_eq]
    simpa using Real.hasDerivAt_rpow_const (p := net.w j) (Or.inl (ne_of_gt hS_pos))
  have hd2 : HasDerivAt (fun t : ℝ ↦ net.W2 * net.s j * (t + S_rest) ^ (net.w j))
      (net.W2 * net.s j * net.w j * S ^ (net.w j - 1)) (f_j i) :=
    ((hd_rpow.comp (f_j i) hd_sum).const_mul (net.W2 * net.s j)).congr_deriv (by ring)
  have hd3 : HasDerivAt (fun t : ℝ ↦ τ_j * ((t + S_rest) - net.barFUavMax j)) τ_j (f_j i) :=
    ((hd_sum.sub_const (net.barFUavMax j)).const_mul τ_j).congr_deriv (mul_one τ_j)
  exact ((hd1.add hd2).add hd3).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun t ↦ by simp only [Pi.add_apply]; exact hrew t))

/-- Karush-Kuhn-Tucker (KKT) optimality conditions for the per-UAV computing capacity allocation
subproblem at primal allocation `f_j` and capacity Lagrange multiplier `τ_j`. -/
structure MECNetwork.IsUavCapKKT (net : MECNetwork N M)
    (A : UserAssociation N M) (Z : UAVPlacement M) (j : Fin M)
    (f_j : Fin N → ℝ) (τ_j : ℝ) : Prop where
  /-- Total allocated capacity does not exceed $\bar{f}_{j,\max}^{\mathrm{uav}}$. -/
  uav_cap_le : (∑ i ∈ A.assocSet j, f_j i) ≤ net.barFUavMax j
  /-- Each associated user receives at least $f_{ij,\min}$. -/
  alloc_ge_min : ∀ i ∈ A.assocSet j, net.fUavAllocMin Z i j ≤ f_j i
  /-- Capacity Lagrange multiplier is non-negative. -/
  tau_nonneg : 0 ≤ τ_j
  /-- Complementary slackness holds on the total capacity constraint. -/
  comp_slackness : τ_j * ((∑ i ∈ A.assocSet j, f_j i) - net.barFUavMax j) = 0
  /-- Coordinate Lagrangian partial derivatives are non-negative on $\mathcal{N}_j$. -/
  grad_nonneg : ∀ i ∈ A.assocSet j,
    0 ≤ net.marginalTxPowerH Z i j (f_j i) +
      net.W2 * net.s j * net.w j * (∑ l ∈ A.assocSet j, f_j l) ^ (net.w j - 1) + τ_j
  /-- Lower-bound complementary slackness holds at $f_{ij} \ge f_{ij,\min}$ for all
  $i \in \mathcal{N}_j$. -/
  lower_comp_slackness : ∀ i ∈ A.assocSet j,
    (f_j i - net.fUavAllocMin Z i j) *
      (net.marginalTxPowerH Z i j (f_j i) +
        net.W2 * net.s j * net.w j * (∑ l ∈ A.assocSet j, f_j l) ^ (net.w j - 1) + τ_j) = 0

theorem MECNetwork.isUavCapKKT_iff (net : MECNetwork N M)
    (A : UserAssociation N M) (Z : UAVPlacement M) (j : Fin M)
    (f_j : Fin N → ℝ) (τ_j : ℝ) :
    net.IsUavCapKKT A Z j f_j τ_j ↔
      (∑ i ∈ A.assocSet j, f_j i) ≤ net.barFUavMax j ∧
      (∀ i ∈ A.assocSet j, net.fUavAllocMin Z i j ≤ f_j i) ∧
      0 ≤ τ_j ∧
      τ_j * ((∑ i ∈ A.assocSet j, f_j i) - net.barFUavMax j) = 0 ∧
      (∀ i ∈ A.assocSet j,
        0 ≤ net.marginalTxPowerH Z i j (f_j i) +
          net.W2 * net.s j * net.w j * (∑ l ∈ A.assocSet j, f_j l) ^ (net.w j - 1) + τ_j) ∧
      (∀ i ∈ A.assocSet j,
        (f_j i - net.fUavAllocMin Z i j) *
          (net.marginalTxPowerH Z i j (f_j i) +
            net.W2 * net.s j * net.w j * (∑ l ∈ A.assocSet j, f_j l) ^ (net.w j - 1) + τ_j) =
          0) :=
  ⟨fun h ↦ ⟨h.uav_cap_le, h.alloc_ge_min, h.tau_nonneg, h.comp_slackness,
      h.grad_nonneg, h.lower_comp_slackness⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

private theorem continuousOn_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {D : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) D) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem sub_ge_deriv_mul_of_strictMonoOn_Ioi {a : ℝ} {f f' : ℝ → ℝ}
    (hf' : ∀ t > a, HasDerivAt f (f' t) t) (hmono : StrictMonoOn f' (Set.Ioi a))
    {x₀ x : ℝ} (hx₀ : a < x₀) (hx : a < x) : f' x₀ * (x - x₀) ≤ f x - f x₀ := by
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · have hcont : ContinuousOn f (Set.Icc x x₀) := fun t ht ↦
      (hf' t (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_slope f f' hlt hcont
      (fun t ht ↦ hf' t (lt_trans hx ht.1)) with ⟨c, hc, hslope⟩
    have hlt' := hmono (lt_trans hx hc.1) hx₀ hc.2
    rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
    have := mul_pos (sub_pos.mpr hlt') (sub_pos.mpr hlt); linarith
  · simp
  · have hcont : ContinuousOn f (Set.Icc x₀ x) := fun t ht ↦
      (hf' t (lt_of_lt_of_le hx₀ ht.1)).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_slope f f' hgt hcont
      (fun t ht ↦ hf' t (lt_trans hx₀ ht.1)) with ⟨c, hc, hslope⟩
    have hlt' := hmono hx₀ (lt_trans hx₀ hc.1) hc.1
    rw [eq_div_iff (ne_of_gt (sub_pos.mpr hgt))] at hslope
    have := mul_pos (sub_pos.mpr hlt') (sub_pos.mpr hgt); linarith

private theorem uavTxTerm_sub_ge_marginalTxPowerH_mul {net : MECNetwork N M}
    {Z : UAVPlacement M} (hwf : net.IsWellFormed) (hZ : Z.InBounds net)
    (i : Fin N) (j : Fin M) {x₀ x : ℝ} (hx₀ : net.F i / net.T < x₀) (hx : net.F i / net.T < x) :
    net.marginalTxPowerH Z i j x₀ * (x - x₀) ≤
      net.W1 * net.channelFactorG Z i j *
        ((2 : ℝ) ^ (net.D i * x / (net.B * (net.T * x - net.F i))) - 1) -
      net.W1 * net.channelFactorG Z i j *
        ((2 : ℝ) ^ (net.D i * x₀ / (net.B * (net.T * x₀ - net.F i))) - 1) :=
  sub_ge_deriv_mul_of_strictMonoOn_Ioi
    (fun _ ht ↦ net.hasDerivAt_uavTxTerm_eq_marginalTxPowerH hwf Z i j ht)
    (net.strictMonoOn_marginalTxPowerH hwf hZ i j) hx₀ hx

private theorem uavCompTerm_sub_ge_deriv_mul {net : MECNetwork N M}
    (hwf : net.IsWellFormed) (j : Fin M) {S₀ S : ℝ} (hS₀ : 0 < S₀) (hS : 0 < S) :
    net.W2 * net.s j * net.w j * S₀ ^ (net.w j - 1) * (S - S₀) ≤
      net.W2 * net.s j * S ^ (net.w j) - net.W2 * net.s j * S₀ ^ (net.w j) := by
  have hw_sub : 0 < net.w j - 1 := sub_pos.mpr (hwf.w_gt_one j)
  have hWs : 0 < net.W2 * net.s j * net.w j :=
    mul_pos (mul_pos hwf.W2_pos (hwf.s_pos j)) (lt_trans zero_lt_one (hwf.w_gt_one j))
  refine sub_ge_deriv_mul_of_strictMonoOn_Ioi (a := 0)
    (f := fun t ↦ net.W2 * net.s j * t ^ (net.w j))
    (f' := fun t ↦ net.W2 * net.s j * net.w j * t ^ (net.w j - 1)) (fun t ht ↦ ?_)
    (fun a ha b _ hab ↦ mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt ha) hab hw_sub) hWs)
    hS₀ hS
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ (net.w j)) (net.w j * t ^ (net.w j - 1)) t := by
    simpa using Real.hasDerivAt_rpow_const (p := net.w j) (Or.inl (ne_of_gt ht))
  exact (h1.const_mul (net.W2 * net.s j)).congr_deriv (by ring)

/-- Sufficiency of the KKT conditions for the convex per-UAV computing capacity allocation
subproblem: any primal-dual pair `(f_star, τ_j)` satisfying `IsUavCapKKT` is primal feasible and
globally minimizes `uavCapSubproblemObj` over all feasible allocations. -/
theorem MECNetwork.uavCapSubproblem_optimal_of_isUavCapKKT
    {net : MECNetwork N M} {Z : UAVPlacement M}
    (hwf : net.IsWellFormed) (hZ : Z.InBounds net) (A : UserAssociation N M) (j : Fin M)
    (hfmin : ∀ i ∈ A.assocSet j, net.F i / net.T < net.fUavAllocMin Z i j)
    {f_star : Fin N → ℝ} {τ_j : ℝ} (hkkt : net.IsUavCapKKT A Z j f_star τ_j) :
    net.IsUavCapSubproblemFeasible A Z j f_star ∧
      ∀ f_j : Fin N → ℝ, net.IsUavCapSubproblemFeasible A Z j f_j →
        net.uavCapSubproblemObj A Z j f_star ≤ net.uavCapSubproblemObj A Z j f_j := by
  refine ⟨(net.isUavCapSubproblemFeasible_iff A Z j f_star).mpr
      ⟨hkkt.uav_cap_le, hkkt.alloc_ge_min⟩,
    fun f_j hfeas ↦ ?_⟩
  rw [MECNetwork.isUavCapSubproblemFeasible_iff] at hfeas
  by_cases hne : (A.assocSet j).Nonempty
  · let S₀ : ℝ := ∑ l ∈ A.assocSet j, f_star l
    let S : ℝ := ∑ l ∈ A.assocSet j, f_j l
    rcases hne with ⟨i₀, hi₀⟩
    have hS₀_pos : 0 < S₀ := Finset.sum_pos'
      (fun i hi ↦ le_of_lt (lt_trans (div_pos (hwf.F_pos i) hwf.T_pos)
        (lt_of_lt_of_le (hfmin i hi) (hkkt.alloc_ge_min i hi))))
      ⟨i₀, hi₀, lt_trans (div_pos (hwf.F_pos i₀) hwf.T_pos)
        (lt_of_lt_of_le (hfmin i₀ hi₀) (hkkt.alloc_ge_min i₀ hi₀))⟩
    have hS_pos : 0 < S := Finset.sum_pos'
      (fun i hi ↦ le_of_lt (lt_trans (div_pos (hwf.F_pos i) hwf.T_pos)
        (lt_of_lt_of_le (hfmin i hi) (hfeas.2 i hi))))
      ⟨i₀, hi₀, lt_trans (div_pos (hwf.F_pos i₀) hwf.T_pos)
        (lt_of_lt_of_le (hfmin i₀ hi₀) (hfeas.2 i₀ hi₀))⟩
    have htx_sum : ∑ i ∈ A.assocSet j, net.marginalTxPowerH Z i j (f_star i) * (f_j i - f_star i) ≤
        net.W1 * (∑ i ∈ A.assocSet j, net.channelFactorG Z i j *
          ((2 : ℝ) ^ (net.D i * f_j i / (net.B * (net.T * f_j i - net.F i))) - 1)) -
        net.W1 * (∑ i ∈ A.assocSet j, net.channelFactorG Z i j *
          ((2 : ℝ) ^ (net.D i * f_star i / (net.B * (net.T * f_star i - net.F i))) - 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum (fun i hi ↦ ?_)
      have h := uavTxTerm_sub_ge_marginalTxPowerH_mul hwf hZ i j
        (lt_of_lt_of_le (hfmin i hi) (hkkt.alloc_ge_min i hi))
        (lt_of_lt_of_le (hfmin i hi) (hfeas.2 i hi))
      linarith
    have hcomp := uavCompTerm_sub_ge_deriv_mul hwf j hS₀_pos hS_pos
    have hvar_sum : -τ_j * (S - S₀) ≤
        (∑ i ∈ A.assocSet j, net.marginalTxPowerH Z i j (f_star i) * (f_j i - f_star i)) +
          net.W2 * net.s j * net.w j * S₀ ^ (net.w j - 1) * (S - S₀) := by
      have hlin : -τ_j * (S - S₀) = ∑ i ∈ A.assocSet j, (-τ_j) * (f_j i - f_star i) := by
        dsimp [S, S₀]; rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      have hclin : net.W2 * net.s j * net.w j * S₀ ^ (net.w j - 1) * (S - S₀) =
          ∑ i ∈ A.assocSet j,
            (net.W2 * net.s j * net.w j * S₀ ^ (net.w j - 1)) * (f_j i - f_star i) := by
        dsimp [S, S₀]; rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [hlin, hclin, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun i hi ↦ ?_)
      let g : ℝ := net.marginalTxPowerH Z i j (f_star i) +
        net.W2 * net.s j * net.w j * S₀ ^ (net.w j - 1) + τ_j
      have hg_nonneg : 0 ≤ g := hkkt.grad_nonneg i hi
      have hg_comp : (f_star i - net.fUavAllocMin Z i j) * g = 0 :=
        hkkt.lower_comp_slackness i hi
      have hfj_ge : 0 ≤ f_j i - net.fUavAllocMin Z i j := sub_nonneg.mpr (hfeas.2 i hi)
      have hg_prod : 0 ≤ g * (f_j i - f_star i) := by
        have hid : g * (f_j i - f_star i) =
            g * (f_j i - net.fUavAllocMin Z i j) - (f_star i - net.fUavAllocMin Z i j) * g := by
          ring
        rw [hid, hg_comp, sub_zero]; exact mul_nonneg hg_nonneg hfj_ge
      have hsplit_g : net.marginalTxPowerH Z i j (f_star i) * (f_j i - f_star i) +
          net.W2 * net.s j * net.w j * S₀ ^ (net.w j - 1) * (f_j i - f_star i) =
          g * (f_j i - f_star i) + (-τ_j) * (f_j i - f_star i) := by dsimp [g]; ring
      linarith
    have hslack_nonneg : 0 ≤ -τ_j * (S - S₀) := by
      have hid : -τ_j * (S - S₀) =
          τ_j * (net.barFUavMax j - S) + τ_j * (S₀ - net.barFUavMax j) := by ring
      have hcs : τ_j * (S₀ - net.barFUavMax j) = 0 := hkkt.comp_slackness
      rw [hid, hcs, add_zero]
      exact mul_nonneg hkkt.tau_nonneg (sub_nonneg.mpr hfeas.1)
    rw [MECNetwork.uavCapSubproblemObj_def, MECNetwork.uavCapSubproblemObj_def]
    change _ ≤ net.W1 * _ + net.W2 * net.s j * S ^ (net.w j)
    change net.W1 * _ + net.W2 * net.s j * S₀ ^ (net.w j) ≤ _
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [MECNetwork.uavCapSubproblemObj_def, hne]

/-! ### Clamped Primal Allocations, Case Analysis, and Multiplier Existence and Uniqueness -/

private theorem clampBelow_marginalTxPowerHInv_kkt_coord
    {net : MECNetwork N M} {Z : UAVPlacement M}
    (hwf : net.IsWellFormed) (hZ : Z.InBounds net)
    (i : Fin N) (j : Fin M) {μ : ℝ} (hμ : μ < 0) :
    let x₀ := clampBelow (net.marginalTxPowerHInv Z i j μ) (net.fUavAllocMin Z i j)
    0 ≤ net.marginalTxPowerH Z i j x₀ - μ ∧
      (x₀ - net.fUavAllocMin Z i j) * (net.marginalTxPowerH Z i j x₀ - μ) = 0 := by
  intro x₀
  have hinv_gt := net.fUeLocalMin_lt_marginalTxPowerHInv Z i j μ
  have hx₀_ge_inv : net.marginalTxPowerHInv Z i j μ ≤ x₀ := le_max_left _ _
  have hx₀_gt : net.F i / net.T < x₀ := lt_of_lt_of_le hinv_gt hx₀_ge_inv
  rcases le_total (net.fUavAllocMin Z i j) (net.marginalTxPowerHInv Z i j μ) with hle | hle
  · have hx₀_eq : x₀ = net.marginalTxPowerHInv Z i j μ := max_eq_left hle
    have hh : net.marginalTxPowerH Z i j x₀ - μ = 0 := by
      rw [hx₀_eq, net.marginalTxPowerH_marginalTxPowerHInv hwf hZ i j hμ, sub_self]
    exact ⟨le_of_eq hh.symm, by rw [hh, mul_zero]⟩
  · have hx₀_eq : x₀ = net.fUavAllocMin Z i j := max_eq_right hle
    have hh_ge : μ ≤ net.marginalTxPowerH Z i j x₀ := by
      rw [← net.marginalTxPowerH_marginalTxPowerHInv hwf hZ i j hμ]
      exact (net.strictMonoOn_marginalTxPowerH hwf hZ i j).monotoneOn hinv_gt hx₀_gt hx₀_ge_inv
    exact ⟨sub_nonneg.mpr hh_ge, by rw [hx₀_eq, sub_self, zero_mul]⟩

/-- Clamped Case 1 per-UAV computing capacity allocation:
$f_{ij}^*(\tau_j) = \max\left\{h_{ij}^{-1}\left(-W_2 s_j w_j
(\bar{f}_{j,\max}^{\mathrm{uav}})^{w_j - 1} - \tau_j\right), f_{ij,\min}\right\}$. -/
noncomputable def MECNetwork.uavCase1Alloc (net : MECNetwork N M)
    (Z : UAVPlacement M) (j : Fin M) (τ_j : ℝ) (i : Fin N) : ℝ :=
  clampBelow (net.marginalTxPowerHInv Z i j
    (-net.W2 * net.s j * net.w j * (net.barFUavMax j) ^ (net.w j - 1) - τ_j))
    (net.fUavAllocMin Z i j)

theorem MECNetwork.uavCase1Alloc_def (net : MECNetwork N M)
    (Z : UAVPlacement M) (j : Fin M) (τ_j : ℝ) (i : Fin N) :
    net.uavCase1Alloc Z j τ_j i = clampBelow (net.marginalTxPowerHInv Z i j
      (-net.W2 * net.s j * net.w j * (net.barFUavMax j) ^ (net.w j - 1) - τ_j))
      (net.fUavAllocMin Z i j) := by rfl

/-- Clamped Case 2 per-UAV computing capacity allocation:
$f_{ij}^*(\nu_j) = \max\left\{h_{ij}^{-1}\left(-W_2 s_j w_j \nu_j^{w_j - 1}\right),
f_{ij,\min}\right\}$. -/
noncomputable def MECNetwork.uavCase2Alloc (net : MECNetwork N M)
    (Z : UAVPlacement M) (j : Fin M) (ν_j : ℝ) (i : Fin N) : ℝ :=
  clampBelow (net.marginalTxPowerHInv Z i j (-net.W2 * net.s j * net.w j * ν_j ^ (net.w j - 1)))
    (net.fUavAllocMin Z i j)

theorem MECNetwork.uavCase2Alloc_def (net : MECNetwork N M)
    (Z : UAVPlacement M) (j : Fin M) (ν_j : ℝ) (i : Fin N) :
    net.uavCase2Alloc Z j ν_j i =
      clampBelow (net.marginalTxPowerHInv Z i j (-net.W2 * net.s j * net.w j * ν_j ^ (net.w j - 1)))
        (net.fUavAllocMin Z i j) := by rfl

/-- At $\tau_j = 0$ and $\nu_j = \bar{f}_{j,\max}^{\mathrm{uav}}$, the Case 1 and Case 2
clamped computing capacity allocations coincide. -/
theorem MECNetwork.uavCase1Alloc_zero_eq_uavCase2Alloc_barFUavMax
    (net : MECNetwork N M) (Z : UAVPlacement M) (j : Fin M) (i : Fin N) :
    net.uavCase1Alloc Z j 0 i = net.uavCase2Alloc Z j (net.barFUavMax j) i := by
  rw [MECNetwork.uavCase1Alloc_def, MECNetwork.uavCase2Alloc_def, sub_zero]

/-- For any $\tau_j \ge 0$ solving
$\sum_{i \in \mathcal{N}_j} f_{ij}^*(\tau_j) = \bar{f}_{j,\max}^{\mathrm{uav}}$, the clamped
Case 1 allocation `uavCase1Alloc` together with $\tau_j$ satisfies `IsUavCapKKT`. -/
theorem MECNetwork.isUavCapKKT_uavCase1Alloc
    {net : MECNetwork N M} {Z : UAVPlacement M}
    (hwf : net.IsWellFormed) (hZ : Z.InBounds net) (A : UserAssociation N M) (j : Fin M)
    {τ_j : ℝ} (hτ_nonneg : 0 ≤ τ_j)
    (hτ_eq : ∑ i ∈ A.assocSet j, net.uavCase1Alloc Z j τ_j i = net.barFUavMax j) :
    net.IsUavCapKKT A Z j (net.uavCase1Alloc Z j τ_j) τ_j := by
  let μ : ℝ := -net.W2 * net.s j * net.w j * (net.barFUavMax j) ^ (net.w j - 1) - τ_j
  have hbase_pos := mul_pos (mul_pos (mul_pos hwf.W2_pos (hwf.s_pos j))
    (lt_trans zero_lt_one (hwf.w_gt_one j)))
    (Real.rpow_pos_of_pos (net.barFUavMax_pos hwf j) (net.w j - 1))
  have hμ_neg : μ < 0 := by dsimp [μ]; linarith
  refine
    { uav_cap_le := le_of_eq hτ_eq
      alloc_ge_min := fun i _ ↦ by
        rw [MECNetwork.uavCase1Alloc_def, clampBelow_def]; exact le_max_right _ _
      tau_nonneg := hτ_nonneg
      comp_slackness := by rw [hτ_eq, sub_self, mul_zero]
      grad_nonneg := fun i _ ↦ by
        rcases clampBelow_marginalTxPowerHInv_kkt_coord hwf hZ i j hμ_neg with ⟨hge, _⟩
        rw [hτ_eq, MECNetwork.uavCase1Alloc_def]
        dsimp [μ] at hge ⊢; linarith
      lower_comp_slackness := fun i _ ↦ by
        rcases clampBelow_marginalTxPowerHInv_kkt_coord hwf hZ i j hμ_neg with ⟨_, hcs⟩
        have hid : net.marginalTxPowerH Z i j
            (clampBelow (net.marginalTxPowerHInv Z i j μ) (net.fUavAllocMin Z i j)) +
            net.W2 * net.s j * net.w j * (net.barFUavMax j) ^ (net.w j - 1) + τ_j =
            net.marginalTxPowerH Z i j
              (clampBelow (net.marginalTxPowerHInv Z i j μ) (net.fUavAllocMin Z i j)) - μ := by
          dsimp [μ]; ring
        rw [hτ_eq, MECNetwork.uavCase1Alloc_def]
        change (clampBelow (net.marginalTxPowerHInv Z i j μ) (net.fUavAllocMin Z i j) -
            net.fUavAllocMin Z i j) * _ = 0
        rw [hid]; exact hcs }

/-- In Case 1 of the per-UAV computing capacity allocation subproblem, for any multiplier
$\tau_j \ge 0$ solving
$\sum_{i \in \mathcal{N}_j} f_{ij}^*(\tau_j) = \bar{f}_{j,\max}^{\mathrm{uav}}$, the clamped
allocation `net.uavCase1Alloc Z j τ_j` is feasible and globally minimizes
`uavCapSubproblemObj` over all feasible allocations. -/
theorem MECNetwork.theorem2_case1_optimal_computing_allocation
    {net : MECNetwork N M} {Z : UAVPlacement M}
    (hwf : net.IsWellFormed) (hZ : Z.InBounds net) (A : UserAssociation N M) (j : Fin M)
    (hfmin : ∀ i ∈ A.assocSet j, net.F i / net.T < net.fUavAllocMin Z i j)
    {τ_j : ℝ} (hτ_nonneg : 0 ≤ τ_j)
    (hτ_eq : ∑ i ∈ A.assocSet j, net.uavCase1Alloc Z j τ_j i = net.barFUavMax j) :
    net.IsUavCapSubproblemFeasible A Z j (net.uavCase1Alloc Z j τ_j) ∧
      ∀ f_j : Fin N → ℝ, net.IsUavCapSubproblemFeasible A Z j f_j →
        net.uavCapSubproblemObj A Z j (net.uavCase1Alloc Z j τ_j) ≤
          net.uavCapSubproblemObj A Z j f_j :=
  net.uavCapSubproblem_optimal_of_isUavCapKKT hwf hZ A j hfmin
    (net.isUavCapKKT_uavCase1Alloc hwf hZ A j hτ_nonneg hτ_eq)

/-- Existence of a strictly positive Lagrange multiplier $\tau_j > 0$ solving the clamped Case 1
capacity equation $\sum_{i \in \mathcal{N}_j} f_{ij}^*(\tau_j) = \bar{f}_{j,\max}^{\mathrm{uav}}$
under the weak lower-bound sum inequality
$\sum_{i \in \mathcal{N}_j} f_{ij,\min} \le \bar{f}_{j,\max}^{\mathrm{uav}} <
\sum_{i \in \mathcal{N}_j} f_{ij}^*(0)$. -/
theorem MECNetwork.theorem2_case1_exists_pos_root_tau_of_le
    {net : MECNetwork N M} {Z : UAVPlacement M}
    (hwf : net.IsWellFormed) (hZ : Z.InBounds net) (A : UserAssociation N M) (j : Fin M)
    (hfmin : ∀ i ∈ A.assocSet j, net.F i / net.T < net.fUavAllocMin Z i j)
    (hmin_le : (∑ i ∈ A.assocSet j, net.fUavAllocMin Z i j) ≤ net.barFUavMax j)
    (hcase1 : net.barFUavMax j < ∑ i ∈ A.assocSet j, net.uavCase1Alloc Z j 0 i) :
    ∃ τ_j : ℝ, 0 < τ_j ∧
      ∑ i ∈ A.assocSet j, net.uavCase1Alloc Z j τ_j i = net.barFUavMax j := by
  let μ₀ : ℝ := -net.W2 * net.s j * net.w j * (net.barFUavMax j) ^ (net.w j - 1)
  have hμ₀_neg : μ₀ < 0 := by
    dsimp [μ₀]
    have := mul_pos (mul_pos (mul_pos hwf.W2_pos (hwf.s_pos j))
      (lt_trans zero_lt_one (hwf.w_gt_one j)))
      (Real.rpow_pos_of_pos (net.barFUavMax_pos hwf j) (net.w j - 1))
    linarith
  let τ_i : Fin N → ℝ := fun i ↦ max 0 (μ₀ - net.marginalTxPowerH Z i j (net.fUavAllocMin Z i j))
  let τ_max : ℝ := ∑ i ∈ A.assocSet j, τ_i i
  have hτ_max_nonneg : 0 ≤ τ_max := Finset.sum_nonneg (fun i _ ↦ le_max_left _ _)
  have hclamp_at_max : ∀ i ∈ A.assocSet j,
      net.uavCase1Alloc Z j τ_max i = net.fUavAllocMin Z i j := fun i hi ↦ by
    have hle_diff : μ₀ - net.marginalTxPowerH Z i j (net.fUavAllocMin Z i j) ≤ τ_max :=
      le_trans (le_max_right _ _) (Finset.single_le_sum (f := τ_i) (fun l _ ↦ le_max_left 0 _) hi)
    have hinv_le : net.marginalTxPowerHInv Z i j (μ₀ - τ_max) ≤ net.fUavAllocMin Z i j := by
      rw [← net.marginalTxPowerHInv_marginalTxPowerH hwf hZ i j (hfmin i hi)]
      exact (net.strictMonoOn_marginalTxPowerHInv hwf hZ i j).monotoneOn
        (by linarith : μ₀ - τ_max < 0)
        (net.marginalTxPowerH_lt_zero hwf hZ i j (hfmin i hi)) (by linarith)
    rw [MECNetwork.uavCase1Alloc_def, clampBelow_def]; exact max_eq_right hinv_le
  let Φ : ℝ → ℝ := fun τ ↦ ∑ i ∈ A.assocSet j, net.uavCase1Alloc Z j τ i
  have hcont : ContinuousOn Φ (Set.Icc 0 τ_max) :=
    continuousOn_finset_sum_real (A.assocSet j) (fun i _ ↦ by
      have hfun : (fun t ↦ net.uavCase1Alloc Z j t i) =
          (fun t ↦ net.marginalTxPowerHInv Z i j (μ₀ - t)) ⊔
            (fun _ ↦ net.fUavAllocMin Z i j) := by
        ext t; rw [MECNetwork.uavCase1Alloc_def, clampBelow_def]; rfl
      rw [hfun]
      exact ContinuousOn.sup ((net.continuousOn_marginalTxPowerHInv hwf hZ i j).comp
        (continuousOn_const.sub continuousOn_id)
        (fun t ht ↦ by change μ₀ - t < 0; linarith [ht.1])) continuousOn_const)
  have hbar_mem : net.barFUavMax j ∈ Set.Icc (Φ τ_max) (Φ 0) := by
    dsimp [Φ]; rw [Finset.sum_congr rfl hclamp_at_max]; exact ⟨hmin_le, le_of_lt hcase1⟩
  rcases intermediate_value_Icc' hτ_max_nonneg hcont hbar_mem with ⟨τ_j, hτ_mem, hτ_eq⟩
  have hτ_pos : 0 < τ_j := by
    refine lt_of_le_of_ne hτ_mem.1 ?_; rintro rfl; dsimp [Φ] at hτ_eq; linarith
  exact ⟨τ_j, hτ_pos, hτ_eq⟩

/-- Existence and uniqueness of the positive Lagrange multiplier $\tau_j > 0$ solving Case 1 when
$\sum_{i \in \mathcal{N}_j} f_{ij,\min} < \bar{f}_{j,\max}^{\mathrm{uav}} <
\sum_{i \in \mathcal{N}_j} f_{ij}^*(0)$. -/
theorem MECNetwork.theorem2_case1_exists_root_tau
    {net : MECNetwork N M} {Z : UAVPlacement M}
    (hwf : net.IsWellFormed) (hZ : Z.InBounds net) (A : UserAssociation N M) (j : Fin M)
    (hfmin : ∀ i ∈ A.assocSet j, net.F i / net.T < net.fUavAllocMin Z i j)
    (hmin_lt : (∑ i ∈ A.assocSet j, net.fUavAllocMin Z i j) < net.barFUavMax j)
    (hcase1 : net.barFUavMax j < ∑ i ∈ A.assocSet j, net.uavCase1Alloc Z j 0 i) :
    ∃! τ_j : ℝ, 0 < τ_j ∧
      ∑ i ∈ A.assocSet j, net.uavCase1Alloc Z j τ_j i = net.barFUavMax j := by
  rcases net.theorem2_case1_exists_pos_root_tau_of_le hwf hZ A j hfmin (le_of_lt hmin_lt)
    hcase1 with ⟨τ_j, hτ_pos, hτ_eq⟩
  refine ⟨τ_j, ⟨hτ_pos, hτ_eq⟩, fun τ' ⟨hτ'_pos, hτ'_eq⟩ ↦ ?_⟩
  let μ₀ : ℝ := -net.W2 * net.s j * net.w j * (net.barFUavMax j) ^ (net.w j - 1)
  have hμ₀_neg : μ₀ < 0 := by
    dsimp [μ₀]
    have := mul_pos (mul_pos (mul_pos hwf.W2_pos (hwf.s_pos j))
      (lt_trans zero_lt_one (hwf.w_gt_one j)))
      (Real.rpow_pos_of_pos (net.barFUavMax_pos hwf j) (net.w j - 1))
    linarith
  let Φ : ℝ → ℝ := fun τ ↦ ∑ i ∈ A.assocSet j, net.uavCase1Alloc Z j τ i
  have hstrict_antitone : ∀ a b : ℝ, 0 ≤ a → a < b →
      Φ a = net.barFUavMax j → Φ b < net.barFUavMax j := fun a b ha hab hΦa ↦ by
    have hle_each : ∀ i ∈ A.assocSet j,
        net.uavCase1Alloc Z j b i ≤ net.uavCase1Alloc Z j a i := fun i _ ↦ by
      rw [MECNetwork.uavCase1Alloc_def, MECNetwork.uavCase1Alloc_def,
        clampBelow_def, clampBelow_def]
      exact max_le_max_right _ ((net.strictMonoOn_marginalTxPowerHInv hwf hZ i j).monotoneOn
        (by linarith : μ₀ - b < 0) (by linarith : μ₀ - a < 0) (by linarith))
    have hex_gt : ∃ i ∈ A.assocSet j, net.fUavAllocMin Z i j < net.uavCase1Alloc Z j a i := by
      by_contra hno; push Not at hno; have := Finset.sum_le_sum hno; dsimp [Φ] at hΦa; linarith
    rcases hex_gt with ⟨i₀, hi₀, hgt₀⟩
    have hinv_gt₀ : net.fUavAllocMin Z i₀ j < net.marginalTxPowerHInv Z i₀ j (μ₀ - a) := by
      rw [MECNetwork.uavCase1Alloc_def, clampBelow_def] at hgt₀
      rcases le_total (net.marginalTxPowerHInv Z i₀ j (μ₀ - a))
          (net.fUavAllocMin Z i₀ j) with h | h
      · rw [max_eq_right h] at hgt₀; exact False.elim (lt_irrefl _ hgt₀)
      · rwa [max_eq_left h] at hgt₀
    have hinv_lt₀ := net.strictMonoOn_marginalTxPowerHInv hwf hZ i₀ j
      (by linarith : μ₀ - b < 0) (by linarith : μ₀ - a < 0) (by linarith)
    have hstrict₀ : net.uavCase1Alloc Z j b i₀ < net.uavCase1Alloc Z j a i₀ := by
      rw [MECNetwork.uavCase1Alloc_def, MECNetwork.uavCase1Alloc_def,
        clampBelow_def, clampBelow_def, max_eq_left (le_of_lt hinv_gt₀)]
      exact max_lt hinv_lt₀ hinv_gt₀
    rw [← hΦa]; exact Finset.sum_lt_sum hle_each ⟨i₀, hi₀, hstrict₀⟩
  rcases lt_trichotomy τ' τ_j with hlt | rfl | hgt
  · have := hstrict_antitone τ' τ_j (le_of_lt hτ'_pos) hlt hτ'_eq; dsimp [Φ] at this; linarith
  · rfl
  · have := hstrict_antitone τ_j τ' (le_of_lt hτ_pos) hgt hτ_eq; dsimp [Φ] at this; linarith

/-- For any total capacity $\nu_j \in (0, \bar{f}_{j,\max}^{\mathrm{uav}}]$ solving
$\sum_{i \in \mathcal{N}_j} f_{ij}^*(\nu_j) - \nu_j = 0$, the clamped Case 2 allocation
`uavCase2Alloc` together with zero capacity multiplier $\tau_j = 0$ satisfies `IsUavCapKKT`. -/
theorem MECNetwork.isUavCapKKT_uavCase2Alloc
    {net : MECNetwork N M} {Z : UAVPlacement M}
    (hwf : net.IsWellFormed) (hZ : Z.InBounds net) (A : UserAssociation N M) (j : Fin M)
    {ν_j : ℝ} (hν_pos : 0 < ν_j) (hν_le : ν_j ≤ net.barFUavMax j)
    (hν_eq : (∑ i ∈ A.assocSet j, net.uavCase2Alloc Z j ν_j i) - ν_j = 0) :
    net.IsUavCapKKT A Z j (net.uavCase2Alloc Z j ν_j) 0 := by
  have hsum_eq : ∑ i ∈ A.assocSet j, net.uavCase2Alloc Z j ν_j i = ν_j := sub_eq_zero.mp hν_eq
  let μ : ℝ := -net.W2 * net.s j * net.w j * ν_j ^ (net.w j - 1)
  have hpos := mul_pos (mul_pos (mul_pos hwf.W2_pos (hwf.s_pos j))
    (lt_trans zero_lt_one (hwf.w_gt_one j))) (Real.rpow_pos_of_pos hν_pos (net.w j - 1))
  have hμ_neg : μ < 0 := by dsimp [μ]; linarith
  refine
    { uav_cap_le := by linarith
      alloc_ge_min := fun i _ ↦ by
        rw [MECNetwork.uavCase2Alloc_def, clampBelow_def]; exact le_max_right _ _
      tau_nonneg := le_rfl
      comp_slackness := by simp
      grad_nonneg := fun i _ ↦ by
        rcases clampBelow_marginalTxPowerHInv_kkt_coord hwf hZ i j hμ_neg with ⟨hge, _⟩
        rw [hsum_eq, MECNetwork.uavCase2Alloc_def]
        dsimp [μ] at hge ⊢; linarith
      lower_comp_slackness := fun i _ ↦ by
        rcases clampBelow_marginalTxPowerHInv_kkt_coord hwf hZ i j hμ_neg with ⟨_, hcs⟩
        have hid : net.marginalTxPowerH Z i j
            (clampBelow (net.marginalTxPowerHInv Z i j μ) (net.fUavAllocMin Z i j)) +
            net.W2 * net.s j * net.w j * ν_j ^ (net.w j - 1) + 0 =
            net.marginalTxPowerH Z i j
              (clampBelow (net.marginalTxPowerHInv Z i j μ) (net.fUavAllocMin Z i j)) - μ := by
          dsimp [μ]; ring
        rw [hsum_eq, MECNetwork.uavCase2Alloc_def]
        change (clampBelow (net.marginalTxPowerHInv Z i j μ) (net.fUavAllocMin Z i j) -
            net.fUavAllocMin Z i j) * _ = 0
        rw [hid]; exact hcs }

/-- In Case 2 of the per-UAV computing capacity allocation subproblem, for any total capacity
$\nu_j \in (0, \bar{f}_{j,\max}^{\mathrm{uav}}]$ solving
$\sum_{i \in \mathcal{N}_j} f_{ij}^*(\nu_j) - \nu_j = 0$, the clamped allocation
`net.uavCase2Alloc Z j ν_j` is feasible and globally minimizes `uavCapSubproblemObj` over all
feasible allocations. -/
theorem MECNetwork.theorem2_case2_optimal_computing_allocation
    {net : MECNetwork N M} {Z : UAVPlacement M}
    (hwf : net.IsWellFormed) (hZ : Z.InBounds net) (A : UserAssociation N M) (j : Fin M)
    (hfmin : ∀ i ∈ A.assocSet j, net.F i / net.T < net.fUavAllocMin Z i j)
    {ν_j : ℝ} (hν_pos : 0 < ν_j) (hν_le : ν_j ≤ net.barFUavMax j)
    (hν_eq : (∑ i ∈ A.assocSet j, net.uavCase2Alloc Z j ν_j i) - ν_j = 0) :
    net.IsUavCapSubproblemFeasible A Z j (net.uavCase2Alloc Z j ν_j) ∧
      ∀ f_j : Fin N → ℝ, net.IsUavCapSubproblemFeasible A Z j f_j →
        net.uavCapSubproblemObj A Z j (net.uavCase2Alloc Z j ν_j) ≤
          net.uavCapSubproblemObj A Z j f_j :=
  net.uavCapSubproblem_optimal_of_isUavCapKKT hwf hZ A j hfmin
    (net.isUavCapKKT_uavCase2Alloc hwf hZ A j hν_pos hν_le hν_eq)

/-- Existence and uniqueness of the root
$\nu_j \in \left[\sum_{i \in \mathcal{N}_j} f_{ij,\min}, \bar{f}_{j,\max}^{\mathrm{uav}}\right]$
solving Case 2 when
$\sum_{i \in \mathcal{N}_j} f_{ij}^*(\bar{f}_{j,\max}^{\mathrm{uav}}) \le
\bar{f}_{j,\max}^{\mathrm{uav}}$. -/
theorem MECNetwork.theorem2_case2_existsUnique_root_nu
    {net : MECNetwork N M} {Z : UAVPlacement M}
    (hwf : net.IsWellFormed) (hZ : Z.InBounds net) (A : UserAssociation N M) (j : Fin M)
    (hne : (A.assocSet j).Nonempty)
    (hfmin : ∀ i ∈ A.assocSet j, net.F i / net.T < net.fUavAllocMin Z i j)
    (hmin_le : (∑ i ∈ A.assocSet j, net.fUavAllocMin Z i j) ≤ net.barFUavMax j)
    (hcase2 : (∑ i ∈ A.assocSet j, net.uavCase2Alloc Z j (net.barFUavMax j) i) ≤
      net.barFUavMax j) :
    ∃! ν_j : ℝ, (∑ i ∈ A.assocSet j, net.fUavAllocMin Z i j) ≤ ν_j ∧
      ν_j ≤ net.barFUavMax j ∧ (∑ i ∈ A.assocSet j, net.uavCase2Alloc Z j ν_j i) - ν_j = 0 := by
  let S_min : ℝ := ∑ i ∈ A.assocSet j, net.fUavAllocMin Z i j
  rcases hne with ⟨i₀, hi₀⟩
  have hS_min_pos : 0 < S_min := Finset.sum_pos'
    (fun i hi ↦ le_of_lt (lt_trans (div_pos (hwf.F_pos i) hwf.T_pos) (hfmin i hi)))
    ⟨i₀, hi₀, lt_trans (div_pos (hwf.F_pos i₀) hwf.T_pos) (hfmin i₀ hi₀)⟩
  let Γ : ℝ → ℝ := fun ν ↦ (∑ i ∈ A.assocSet j, net.uavCase2Alloc Z j ν i) - ν
  have hΓ_min : 0 ≤ Γ S_min := sub_nonneg.mpr (Finset.sum_le_sum (fun i _ ↦ by
    rw [MECNetwork.uavCase2Alloc_def, clampBelow_def]; exact le_max_right _ _))
  have hΓ_max : Γ (net.barFUavMax j) ≤ 0 := sub_nonpos.mpr hcase2
  have hw_sub : 0 < net.w j - 1 := sub_pos.mpr (hwf.w_gt_one j)
  have hWs : 0 < net.W2 * net.s j * net.w j :=
    mul_pos (mul_pos hwf.W2_pos (hwf.s_pos j)) (lt_trans zero_lt_one (hwf.w_gt_one j))
  have hcont : ContinuousOn Γ (Set.Icc S_min (net.barFUavMax j)) := by
    refine ContinuousOn.sub (continuousOn_finset_sum_real (A.assocSet j) (fun i _ ↦ ?_))
      continuousOn_id
    have hfun : (fun t ↦ net.uavCase2Alloc Z j t i) =
        (fun t ↦ net.marginalTxPowerHInv Z i j
          (-net.W2 * net.s j * net.w j * t ^ (net.w j - 1))) ⊔
          (fun _ ↦ net.fUavAllocMin Z i j) := by
      ext t; rw [MECNetwork.uavCase2Alloc_def, clampBelow_def]; rfl
    rw [hfun]; refine ContinuousOn.sup ?_ continuousOn_const
    have h2 : ContinuousOn (fun t : ℝ ↦ -net.W2 * net.s j * net.w j * t ^ (net.w j - 1))
        (Set.Icc S_min (net.barFUavMax j)) := fun t ht ↦
      (continuousAt_const.mul (continuousAt_id.rpow continuousAt_const
        (Or.inl (ne_of_gt (lt_of_lt_of_le hS_min_pos ht.1))))).continuousWithinAt
    exact (net.continuousOn_marginalTxPowerHInv hwf hZ i j).comp h2 (fun t ht ↦ by
      change -net.W2 * net.s j * net.w j * t ^ (net.w j - 1) < 0
      have := mul_pos hWs (Real.rpow_pos_of_pos (lt_of_lt_of_le hS_min_pos ht.1) (net.w j - 1))
      linarith)
  rcases intermediate_value_Icc' hmin_le hcont ⟨hΓ_max, hΓ_min⟩ with ⟨ν_j, hν_mem, hν_eq⟩
  refine ⟨ν_j, ⟨hν_mem.1, hν_mem.2, hν_eq⟩, fun ν' ⟨hν'_ge, _, hν'_eq⟩ ↦ ?_⟩
  have hstrict_antitone : ∀ a b : ℝ, 0 < a → a < b → Γ b < Γ a := fun a b ha hab ↦ by
    have hb := lt_trans ha hab
    have hrpow := Real.rpow_lt_rpow (le_of_lt ha) hab hw_sub
    have hy_le : -net.W2 * net.s j * net.w j * b ^ (net.w j - 1) ≤
        -net.W2 * net.s j * net.w j * a ^ (net.w j - 1) := by nlinarith
    have hya_neg : -net.W2 * net.s j * net.w j * a ^ (net.w j - 1) < 0 := by
      have := mul_pos hWs (Real.rpow_pos_of_pos ha (net.w j - 1)); linarith
    have hyb_neg : -net.W2 * net.s j * net.w j * b ^ (net.w j - 1) < 0 := by
      have := mul_pos hWs (Real.rpow_pos_of_pos hb (net.w j - 1)); linarith
    have hsum_le : ∑ i ∈ A.assocSet j, net.uavCase2Alloc Z j b i ≤
        ∑ i ∈ A.assocSet j, net.uavCase2Alloc Z j a i :=
      Finset.sum_le_sum (fun i _ ↦ by
        rw [MECNetwork.uavCase2Alloc_def, MECNetwork.uavCase2Alloc_def,
          clampBelow_def, clampBelow_def]
        exact max_le_max_right _
          ((net.strictMonoOn_marginalTxPowerHInv hwf hZ i j).monotoneOn hyb_neg hya_neg hy_le))
    dsimp [Γ]; linarith
  have hν_pos : 0 < ν_j := lt_of_lt_of_le hS_min_pos hν_mem.1
  have hν'_pos : 0 < ν' := lt_of_lt_of_le hS_min_pos hν'_ge
  rcases lt_trichotomy ν' ν_j with hlt | rfl | hgt
  · have := hstrict_antitone ν' ν_j hν'_pos hlt; dsimp [Γ] at this; linarith
  · rfl
  · have := hstrict_antitone ν_j ν' hν_pos hgt; dsimp [Γ] at this; linarith

/-- Boundary case for the per-UAV computing capacity allocation subproblem: when
$\sum_{i \in \mathcal{N}_j} f_{ij,\min} = \bar{f}_{j,\max}^{\mathrm{uav}}$, every feasible
allocation equals $f_{ij,\min}$ on $\mathcal{N}_j$, and $f_{ij,\min}$ is feasible and globally
optimal. -/
theorem MECNetwork.uavCapSubproblem_eq_fUavAllocMin_of_sum_eq
    (net : MECNetwork N M) (A : UserAssociation N M) (Z : UAVPlacement M) (j : Fin M)
    (heq : (∑ i ∈ A.assocSet j, net.fUavAllocMin Z i j) = net.barFUavMax j) :
    net.IsUavCapSubproblemFeasible A Z j (fun i ↦ net.fUavAllocMin Z i j) ∧
      ∀ f_j : Fin N → ℝ, net.IsUavCapSubproblemFeasible A Z j f_j →
        (∀ i ∈ A.assocSet j, f_j i = net.fUavAllocMin Z i j) ∧
        net.uavCapSubproblemObj A Z j (fun i ↦ net.fUavAllocMin Z i j) =
          net.uavCapSubproblemObj A Z j f_j := by
  refine ⟨(net.isUavCapSubproblemFeasible_iff A Z j _).mpr ⟨le_of_eq heq, fun i _ ↦ le_rfl⟩,
    fun f_j hfeas ↦ ?_⟩
  rw [MECNetwork.isUavCapSubproblemFeasible_iff] at hfeas
  have hle : net.barFUavMax j ≤ ∑ i ∈ A.assocSet j, f_j i := heq ▸ Finset.sum_le_sum hfeas.2
  have hsum_zero : ∑ i ∈ A.assocSet j, (f_j i - net.fUavAllocMin Z i j) = 0 := by
    rw [Finset.sum_sub_distrib, heq]; linarith [hfeas.1, hle]
  have hdiff : ∀ i ∈ A.assocSet j, f_j i = net.fUavAllocMin Z i j := fun i hi ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l hl ↦ sub_nonneg.mpr (hfeas.2 l hl))).mp hsum_zero i hi
    linarith
  have h1 : ∑ i ∈ A.assocSet j, f_j i = ∑ i ∈ A.assocSet j, net.fUavAllocMin Z i j :=
    Finset.sum_congr rfl hdiff
  have h2 : ∑ i ∈ A.assocSet j, net.channelFactorG Z i j *
        ((2 : ℝ) ^ (net.D i * f_j i / (net.B * (net.T * f_j i - net.F i))) - 1) =
      ∑ i ∈ A.assocSet j, net.channelFactorG Z i j *
        ((2 : ℝ) ^ (net.D i * net.fUavAllocMin Z i j /
          (net.B * (net.T * net.fUavAllocMin Z i j - net.F i))) - 1) :=
    Finset.sum_congr rfl (fun i hi ↦ by rw [hdiff i hi])
  refine ⟨hdiff, ?_⟩
  simp only [MECNetwork.uavCapSubproblemObj_def, h1, h2]

/-- Unified per-UAV computing capacity allocation theorem: whenever $\mathcal{N}_j$ is nonempty,
$f_{ij,\min} > F_i / T$ for all $i \in \mathcal{N}_j$, and
$\sum_{i \in \mathcal{N}_j} f_{ij,\min} \le \bar{f}_{j,\max}^{\mathrm{uav}}$, the subproblem
admits a globally optimal feasible solution given either by the boundary singleton
$f_{ij,\min}$ when $\sum_{i \in \mathcal{N}_j} f_{ij,\min} = \bar{f}_{j,\max}^{\mathrm{uav}}$,
or—when $\sum_{i \in \mathcal{N}_j} f_{ij,\min} < \bar{f}_{j,\max}^{\mathrm{uav}}$—by the sharp
dichotomy between Case 1 ($\bar{f}_{j,\max}^{\mathrm{uav}} < \sum f_{ij}^*(0)$, unique
$\tau_j > 0$) and Case 2 ($\sum f_{ij}^*(\bar{f}_{j,\max}^{\mathrm{uav}}) \le
\bar{f}_{j,\max}^{\mathrm{uav}}$, unique $\nu_j \in [\sum f_{ij,\min},
\bar{f}_{j,\max}^{\mathrm{uav}}]$). -/
theorem MECNetwork.theorem2_optimal_computing_allocation
    {net : MECNetwork N M} {Z : UAVPlacement M}
    (hwf : net.IsWellFormed) (hZ : Z.InBounds net) (A : UserAssociation N M) (j : Fin M)
    (hne : (A.assocSet j).Nonempty)
    (hfmin : ∀ i ∈ A.assocSet j, net.F i / net.T < net.fUavAllocMin Z i j)
    (hmin_le : (∑ i ∈ A.assocSet j, net.fUavAllocMin Z i j) ≤ net.barFUavMax j) :
    ((∑ i ∈ A.assocSet j, net.fUavAllocMin Z i j) = net.barFUavMax j →
      net.IsUavCapSubproblemFeasible A Z j (fun i ↦ net.fUavAllocMin Z i j) ∧
        ∀ f_j : Fin N → ℝ, net.IsUavCapSubproblemFeasible A Z j f_j →
          (∀ i ∈ A.assocSet j, f_j i = net.fUavAllocMin Z i j) ∧
          net.uavCapSubproblemObj A Z j (fun i ↦ net.fUavAllocMin Z i j) ≤
            net.uavCapSubproblemObj A Z j f_j) ∧
    ((∑ i ∈ A.assocSet j, net.fUavAllocMin Z i j) < net.barFUavMax j →
      (net.barFUavMax j < ∑ i ∈ A.assocSet j, net.uavCase1Alloc Z j 0 i →
        ∃! τ_j : ℝ, 0 < τ_j ∧
          (∑ i ∈ A.assocSet j, net.uavCase1Alloc Z j τ_j i = net.barFUavMax j) ∧
          net.IsUavCapSubproblemFeasible A Z j (net.uavCase1Alloc Z j τ_j) ∧
          ∀ f_j : Fin N → ℝ, net.IsUavCapSubproblemFeasible A Z j f_j →
            net.uavCapSubproblemObj A Z j (net.uavCase1Alloc Z j τ_j) ≤
              net.uavCapSubproblemObj A Z j f_j) ∧
      ((∑ i ∈ A.assocSet j, net.uavCase2Alloc Z j (net.barFUavMax j) i) ≤ net.barFUavMax j →
        ∃! ν_j : ℝ, (∑ i ∈ A.assocSet j, net.fUavAllocMin Z i j) ≤ ν_j ∧
          ν_j ≤ net.barFUavMax j ∧
          (∑ i ∈ A.assocSet j, net.uavCase2Alloc Z j ν_j i) - ν_j = 0 ∧
          net.IsUavCapSubproblemFeasible A Z j (net.uavCase2Alloc Z j ν_j) ∧
          ∀ f_j : Fin N → ℝ, net.IsUavCapSubproblemFeasible A Z j f_j →
            net.uavCapSubproblemObj A Z j (net.uavCase2Alloc Z j ν_j) ≤
              net.uavCapSubproblemObj A Z j f_j)) := by
  constructor
  · intro heq
    rcases net.uavCapSubproblem_eq_fUavAllocMin_of_sum_eq A Z j heq with ⟨hfeas, hrest⟩
    exact ⟨hfeas, fun f_j hf ↦ ⟨(hrest f_j hf).1, le_of_eq (hrest f_j hf).2⟩⟩
  · intro hmin_lt
    refine ⟨fun hcase1 ↦ ?_, fun hcase2 ↦ ?_⟩
    · rcases net.theorem2_case1_exists_root_tau hwf hZ A j hfmin hmin_lt hcase1 with
        ⟨τ_j, ⟨hτ_pos, hτ_eq⟩, huniq⟩
      rcases net.theorem2_case1_optimal_computing_allocation hwf hZ A j hfmin
        (le_of_lt hτ_pos) hτ_eq with ⟨hfeas, hopt⟩
      exact ⟨τ_j, ⟨hτ_pos, hτ_eq, hfeas, hopt⟩,
        fun τ' ⟨hτ'_pos, hτ'_eq, _, _⟩ ↦ huniq τ' ⟨hτ'_pos, hτ'_eq⟩⟩
    · rcases net.theorem2_case2_existsUnique_root_nu hwf hZ A j hne hfmin hmin_le hcase2 with
        ⟨ν_j, ⟨hν_ge, hν_le, hν_eq⟩, huniq⟩
      rcases hne with ⟨i₀, hi₀⟩
      have hS_min_pos : 0 < ∑ i ∈ A.assocSet j, net.fUavAllocMin Z i j :=
        Finset.sum_pos'
          (fun i hi ↦ le_of_lt (lt_trans (div_pos (hwf.F_pos i) hwf.T_pos) (hfmin i hi)))
          ⟨i₀, hi₀, lt_trans (div_pos (hwf.F_pos i₀) hwf.T_pos) (hfmin i₀ hi₀)⟩
      rcases net.theorem2_case2_optimal_computing_allocation hwf hZ A j hfmin
        (lt_of_lt_of_le hS_min_pos hν_ge) hν_le hν_eq with ⟨hfeas, hopt⟩
      exact ⟨ν_j, ⟨hν_ge, hν_le, hν_eq, hfeas, hopt⟩,
        fun ν' ⟨hν'_ge, hν'_le, hν'_eq, _, _⟩ ↦ huniq ν' ⟨hν'_ge, hν'_le, hν'_eq⟩⟩

/-! ### Counterexamples for Boundary and Threshold Conditions in the Per-UAV Theorem -/

private noncomputable def errataTestNet (N : ℕ) (pUe : Fin N → ℝ) (fUav w2 pUav : ℝ) :
    MECNetwork N 1 :=
  { F := fun _ ↦ 1, D := fun _ ↦ 1, T := 1, fUeMax := fun _ ↦ 10, κ := fun _ ↦ 1, ν := fun _ ↦ 2
    pUeMax := pUe, s := fun _ ↦ 1, w := fun _ ↦ 2, fUavMax := fun _ ↦ fUav
    x := fun _ ↦ 0, y := fun _ ↦ 0, G0 := (Real.pi / 4) ^ 2, g0 := 1, σSq := 1, B := 1
    U := fun _ ↦ 10, W1 := 1, W2 := w2, Q := fun _ ↦ 1, pUavMax := fun _ ↦ pUav
    hMin := fun _ ↦ 1, hMax := fun _ ↦ 2,
    θMin := fun _ ↦ Real.pi / 6, θMax := fun _ ↦ Real.pi / 3 }

private def errataTestAssoc (N : ℕ) : UserAssociation N 1 :=
  { a0 := fun _ ↦ 0, a := fun _ _ ↦ 1 }

private noncomputable def errataTestPlacement : UAVPlacement 1 :=
  { X := fun _ ↦ 0, Y := fun _ ↦ 0, H := fun _ ↦ 1, θ := fun _ ↦ Real.pi / 4 }

private theorem errataTestNet_props {N : ℕ} (hN : (N : ℝ) ≤ 10)
    {pUe : Fin N → ℝ} {fUav w2 pUav : ℝ}
    (hpUe : ∀ i, 0 < pUe i) (hfUav : 0 < fUav) (hw2 : 0 < w2) (hpUav : 1 < pUav) :
    let net := errataTestNet N pUe fUav w2 pUav
    let A := errataTestAssoc N; let Z := errataTestPlacement
    net.IsWellFormed ∧ Z.InBounds net ∧ A.IsBinary ∧ A.IsExclusive ∧
      (∀ i j, A.a i j * net.horizDist Z i j ≤ Z.H j * Real.tan (Z.θ j)) ∧
      (∀ j, (∑ i : Fin N, A.a i j) ≤ net.U j) ∧
      A.assocSet 0 = Finset.univ ∧ (∀ i, net.channelFactorG Z i 0 = 1) ∧
      (∀ i x, net.marginalTxPowerH Z i 0 x =
        -(Real.log 2) / (x - 1) ^ 2 * (2 : ℝ) ^ (x / (x - 1))) ∧
      (∀ i, net.marginalTxPowerH Z i 0 2 = -4 * Real.log 2) ∧
      (∀ i, pUe i = 7 → net.fUavAllocMin Z i 0 = 3 / 2) := by
  intro net A Z
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hwf : net.IsWellFormed := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpUe, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hw2, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩ <;>
      first
      | (norm_num [net, errataTestNet]; done)
      | (intro _; norm_num [net, errataTestNet]; done)
      | (intro _; exact hfUav)
      | (dsimp [net, errataTestNet]; positivity)
      | (intro _; dsimp [net, errataTestNet]; linarith [Real.pi_pos, hpUav])
  have hZ : Z.InBounds net :=
    ⟨fun _ ↦ by norm_num [net, Z, errataTestNet, errataTestPlacement],
     fun _ ↦ by dsimp [net, Z, errataTestNet, errataTestPlacement]; constructor <;> linarith⟩
  have hbin : A.IsBinary := ⟨fun _ ↦ Or.inl rfl, fun _ _ ↦ Or.inr rfl⟩
  have hexc : A.IsExclusive := fun _ ↦ by simp [A, errataTestAssoc]
  have hcov : ∀ i j, A.a i j * net.horizDist Z i j ≤ Z.H j * Real.tan (Z.θ j) := fun i j ↦ by
    have hd : net.horizDist Z i j = 0 := by
      rw [MECNetwork.horizDist_def, MECNetwork.horizDistSq_def]
      norm_num [net, Z, errataTestNet, errataTestPlacement]
    rw [hd, mul_zero]; dsimp [Z, errataTestPlacement]; rw [Real.tan_pi_div_four]; norm_num
  have husers : ∀ j, (∑ i : Fin N, A.a i j) ≤ net.U j := fun _ ↦ by
    dsimp [net, A, errataTestNet, errataTestAssoc]; simp [hN]
  have hassoc : A.assocSet 0 = Finset.univ := by
    ext i; simp [UserAssociation.assocSet_def, A, errataTestAssoc]
  have hG : ∀ i, net.channelFactorG Z i 0 = 1 := fun i ↦ by
    rw [MECNetwork.channelFactorG_def, MECNetwork.alphaParam_def, MECNetwork.horizDistSq_def]
    dsimp [net, Z, errataTestNet, errataTestPlacement]; field_simp [ne_of_gt hpi_pos]; ring
  have hh_eq : ∀ i x, net.marginalTxPowerH Z i 0 x =
      -(Real.log 2) / (x - 1) ^ 2 * (2 : ℝ) ^ (x / (x - 1)) := fun i x ↦ by
    rw [MECNetwork.marginalTxPowerH_def, hG i]
    dsimp [net, errataTestNet]; simp only [one_mul]; ring
  have hh_2 : ∀ i, net.marginalTxPowerH Z i 0 2 = -4 * Real.log 2 := fun i ↦ by
    rw [hh_eq i 2, show (2 / (2 - 1) : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring
  have hf7 : ∀ i, pUe i = 7 → net.fUavAllocMin Z i 0 = 3 / 2 := fun i hi ↦ by
    rw [MECNetwork.fUavAllocMin_def, hG i]
    have hlog8 : Real.logb 2 (1 + 7 / 1) = 3 := by
      rw [show (1 + 7 / 1 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    dsimp [net, errataTestNet]; rw [hi, hlog8]; norm_num
  exact ⟨hwf, hZ, hbin, hexc, hcov, husers, hassoc, hG, hh_eq, hh_2, hf7⟩

/-- Counterexample on a well-formed, jointly feasible 2-UE, 1-UAV network demonstrating that in
Case 1 of the per-UAV computing capacity allocation subproblem, the unclamped formula
$f_{ij}^{\mathrm{unclamped}} = h_{ij}^{-1}\left(-W_2 s_j w_j
(\bar{f}_{j,\max}^{\mathrm{uav}})^{w_j - 1} - \tau_j\right)$ evaluated at the unique positive root
$\tau_j > 0$ of the clamped capacity equation violates $f_{ij} \ge f_{ij,\min}$ for one user and
fails to sum to $\bar{f}_{j,\max}^{\mathrm{uav}}$, whereas `uavCase1Alloc` is feasible and
globally optimal. -/
theorem theorem2_unclamped_eq38_infeasible_counterexample :
    ∃ (net : MECNetwork 2 1) (A : UserAssociation 2 1) (Z : UAVPlacement 1) (τ₀ : ℝ),
      net.IsWellFormed ∧ Z.InBounds net ∧ A.IsBinary ∧ A.IsExclusive ∧
      (∃ (F : ComputingAllocation 2 1) (P : PowerAllocation 2 1),
        net.IsProblem22Feasible A F P Z) ∧
      (∀ i ∈ A.assocSet 0, net.F i / net.T < net.fUavAllocMin Z i 0) ∧
      (∑ i ∈ A.assocSet 0, net.fUavAllocMin Z i 0) < net.barFUavMax 0 ∧
      net.barFUavMax 0 < ∑ i ∈ A.assocSet 0, net.uavCase1Alloc Z 0 0 i ∧ 0 < τ₀ ∧
      (∑ i ∈ A.assocSet 0, net.uavCase1Alloc Z 0 τ₀ i = net.barFUavMax 0) ∧
      net.marginalTxPowerHInv Z 0 0
        (-net.W2 * net.s 0 * net.w 0 * (net.barFUavMax 0) ^ (net.w 0 - 1) - τ₀) <
        net.fUavAllocMin Z 0 0 ∧
      (∑ i ∈ A.assocSet 0, net.marginalTxPowerHInv Z i 0
        (-net.W2 * net.s 0 * net.w 0 * (net.barFUavMax 0) ^ (net.w 0 - 1) - τ₀)) ≠
        net.barFUavMax 0 ∧
      ¬ net.IsUavCapSubproblemFeasible A Z 0 (fun i ↦ net.marginalTxPowerHInv Z i 0
        (-net.W2 * net.s 0 * net.w 0 * (net.barFUavMax 0) ^ (net.w 0 - 1) - τ₀)) ∧
      net.IsUavCapSubproblemFeasible A Z 0 (net.uavCase1Alloc Z 0 τ₀) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let net := errataTestNet 2 (fun i ↦ if i = 0 then 3 else 7) (15 / 4) (Real.log 2 / 15) 17
  let A := errataTestAssoc 2; let Z := errataTestPlacement
  rcases errataTestNet_props (N := 2) (by norm_num) (pUe := fun i ↦ if i = 0 then 3 else 7)
    (fUav := 15 / 4) (w2 := Real.log 2 / 15) (pUav := 17)
    (fun i ↦ by split_ifs <;> norm_num) (by norm_num) (div_pos hlog2_pos (by norm_num))
    (by norm_num) with ⟨hwf, hZ, hbin, hexc, hcov, husers, hassoc, hG, hh_eq, hh_2, hf7⟩
  have hlog4 : Real.logb 2 (1 + 3 / 1) = 2 := by
    rw [show (1 + 3 / 1 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  have hlog8 : Real.logb 2 (1 + 7 / 1) = 3 := by
    rw [show (1 + 7 / 1 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  have hfmin0 : net.fUavAllocMin Z 0 0 = 2 := by
    rw [MECNetwork.fUavAllocMin_def, hG 0]; dsimp [net, errataTestNet]; rw [hlog4]; norm_num
  have hfmin1 : net.fUavAllocMin Z 1 0 = 3 / 2 := hf7 1 (by norm_num)
  have hbar : net.barFUavMax 0 = 15 / 4 := by
    rw [MECNetwork.barFUavMax_def]; dsimp [net, errataTestNet]
    have h16 : ((17 - 1) / 1 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
      rw [← Real.sqrt_eq_rpow, show ((17 - 1) / 1 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h16]; norm_num
  have hμ₀ : -net.W2 * net.s 0 * net.w 0 * (net.barFUavMax 0) ^ (net.w 0 - 1) =
      -(Real.log 2 / 2) := by
    rw [hbar]; dsimp [net, errataTestNet]
    rw [show (15 / 4 : ℝ) ^ (2 - 1 : ℝ) = 15 / 4 by norm_num]; ring
  have hμ₀_gt_h2 : ∀ i : Fin 2, net.marginalTxPowerH Z i 0 2 < -(Real.log 2 / 2) := fun i ↦ by
    rw [hh_2 i]; linarith
  have hinv_μ₀_gt_2 : ∀ i : Fin 2, 2 < net.marginalTxPowerHInv Z i 0 (-(Real.log 2 / 2)) :=
    fun i ↦ by
      have h2_gt : net.F i / net.T < 2 := by dsimp [net, errataTestNet]; norm_num
      have hneg_half : -(Real.log 2 / 2) ∈ Set.Iio (0 : ℝ) := by
        change -(Real.log 2 / 2) < 0; linarith
      conv_lhs => rw [← net.marginalTxPowerHInv_marginalTxPowerH hwf hZ i 0 h2_gt]
      exact net.strictMonoOn_marginalTxPowerHInv hwf hZ i 0
        (net.marginalTxPowerH_lt_zero hwf hZ i 0 h2_gt) hneg_half (hμ₀_gt_h2 i)
  let τ₀ : ℝ := -(Real.log 2 / 2) - net.marginalTxPowerH Z 1 0 (7 / 4)
  have h74_gt : ∀ i : Fin 2, net.F i / net.T < 7 / 4 := fun _ ↦ by
    dsimp [net, errataTestNet]; norm_num
  have hh_74_lt_2 := net.strictMonoOn_marginalTxPowerH hwf hZ 1 0 (h74_gt 1)
    (by dsimp [net, errataTestNet]; norm_num) (by norm_num : (7 / 4 : ℝ) < 2)
  have hτ₀_pos : 0 < τ₀ := by dsimp [τ₀]; linarith [hμ₀_gt_h2 1]
  have hinv_τ₀ : ∀ i : Fin 2, net.marginalTxPowerHInv Z i 0
      (-net.W2 * net.s 0 * net.w 0 * (net.barFUavMax 0) ^ (net.w 0 - 1) - τ₀) = 7 / 4 :=
    fun i ↦ by
      have harg : -net.W2 * net.s 0 * net.w 0 * (net.barFUavMax 0) ^ (net.w 0 - 1) - τ₀ =
          net.marginalTxPowerH Z i 0 (7 / 4) := by
        rw [hμ₀]; dsimp [τ₀]; rw [hh_eq i (7 / 4), hh_eq 1 (7 / 4)]; ring
      rw [harg]; exact net.marginalTxPowerHInv_marginalTxPowerH hwf hZ i 0 (h74_gt i)
  have halloc0_τ₀ : net.uavCase1Alloc Z 0 τ₀ 0 = 2 := by
    rw [MECNetwork.uavCase1Alloc_def, hinv_τ₀ 0, hfmin0, clampBelow_def]; norm_num
  have halloc1_τ₀ : net.uavCase1Alloc Z 0 τ₀ 1 = 7 / 4 := by
    rw [MECNetwork.uavCase1Alloc_def, hinv_τ₀ 1, hfmin1, clampBelow_def]; norm_num
  have hsum_τ₀ : ∑ i ∈ A.assocSet 0, net.uavCase1Alloc Z 0 τ₀ i = net.barFUavMax 0 := by
    rw [hassoc, Fin.sum_univ_two, halloc0_τ₀, halloc1_τ₀, hbar]; norm_num
  have hfmin_gt : ∀ i ∈ A.assocSet 0, net.F i / net.T < net.fUavAllocMin Z i 0 := fun i _ ↦ by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      [rw [hfmin0]; rw [hfmin1]] <;> dsimp [net, errataTestNet] <;> norm_num
  have hmin_lt : (∑ i ∈ A.assocSet 0, net.fUavAllocMin Z i 0) < net.barFUavMax 0 := by
    rw [hassoc, Fin.sum_univ_two, hfmin0, hfmin1, hbar]; norm_num
  have hcase1 : net.barFUavMax 0 < ∑ i ∈ A.assocSet 0, net.uavCase1Alloc Z 0 0 i := by
    rw [hassoc, Fin.sum_univ_two, hbar]
    have h0 : 2 < net.uavCase1Alloc Z 0 0 0 := by
      rw [MECNetwork.uavCase1Alloc_def, sub_zero, hμ₀, clampBelow_def]
      exact lt_max_of_lt_left (hinv_μ₀_gt_2 0)
    have h1 : 2 < net.uavCase1Alloc Z 0 0 1 := by
      rw [MECNetwork.uavCase1Alloc_def, sub_zero, hμ₀, clampBelow_def]
      exact lt_max_of_lt_left (hinv_μ₀_gt_2 1)
    linarith
  have hunclamped_lt : net.marginalTxPowerHInv Z 0 0
      (-net.W2 * net.s 0 * net.w 0 * (net.barFUavMax 0) ^ (net.w 0 - 1) - τ₀) <
      net.fUavAllocMin Z 0 0 := by rw [hinv_τ₀ 0, hfmin0]; norm_num
  have hunclamped_sum_ne : (∑ i ∈ A.assocSet 0, net.marginalTxPowerHInv Z i 0
      (-net.W2 * net.s 0 * net.w 0 * (net.barFUavMax 0) ^ (net.w 0 - 1) - τ₀)) ≠
      net.barFUavMax 0 := by rw [hassoc, Fin.sum_univ_two, hinv_τ₀ 0, hinv_τ₀ 1, hbar]; norm_num
  have hunclamped_infeas : ¬ net.IsUavCapSubproblemFeasible A Z 0
      (fun i ↦ net.marginalTxPowerHInv Z i 0
        (-net.W2 * net.s 0 * net.w 0 * (net.barFUavMax 0) ^ (net.w 0 - 1) - τ₀)) := by
    intro hfeas; rw [MECNetwork.isUavCapSubproblemFeasible_iff] at hfeas
    have hle := hfeas.2 0 (by rw [hassoc]; exact Finset.mem_univ 0); linarith
  have hfeas_sub := (net.theorem2_case1_optimal_computing_allocation hwf hZ A 0 hfmin_gt
    (le_of_lt hτ₀_pos) hsum_τ₀).1
  have hfeas_sub' := (net.isUavCapSubproblemFeasible_iff A Z 0 _).mp hfeas_sub
  let F₀ : ComputingAllocation 2 1 :=
    { f0 := fun _ ↦ 0, f := fun i _ ↦ net.uavCase1Alloc Z 0 τ₀ i }
  have hprob22 : ∃ F P, net.IsProblem22Feasible A F P Z := by
    refine ⟨F₀, net.optimalPowerAlloc A F₀ Z,
      (net.isProblem22Feasible_optimalPowerAlloc_iff_isProblem34Feasible hwf hbin hexc hcov husers
        hZ (fun _ ↦ le_rfl) (fun _ _ ↦ by dsimp [net, errataTestNet, F₀]; norm_num) ?_ ?_).mpr ?_⟩
    · intro i j; dsimp [F₀]
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        [rw [halloc0_τ₀]; rw [halloc1_τ₀]] <;> norm_num
    · intro j i _; rw [Subsingleton.elim j 0, hG i]
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · dsimp [net, errataTestNet]; rw [hlog4]; norm_num
      · dsimp [net, errataTestNet]; rw [hlog8]; norm_num
    · refine ⟨fun j ↦ by rw [Subsingleton.elim j 0]; exact hfeas_sub'.1,
        fun i hi ↦ by
          have h0 := (A.mem_localSet i).mp hi; dsimp [A, errataTestAssoc] at h0; norm_num at h0,
        fun j i hi ↦ by rw [Subsingleton.elim j 0] at hi ⊢; exact hfeas_sub'.2 i hi⟩
  exact ⟨net, A, Z, τ₀, hwf, hZ, hbin, hexc, hprob22, hfmin_gt, hmin_lt, hcase1, hτ₀_pos,
    hsum_τ₀, hunclamped_lt, hunclamped_sum_ne, hunclamped_infeas, hfeas_sub⟩

/-- Counterexample on a well-formed, jointly feasible 1-UE, 1-UAV network with
$\bar{f}_{0,\max}^{\mathrm{uav}} < f_{0,\max}^{\mathrm{uav}}$ demonstrating that the literal
unbarred threshold
$\sum_{i \in \mathcal{N}_0} h_{i0}^{-1}\left(-W_2 s_0 w_0
(f_{0,\max}^{\mathrm{uav}})^{w_0 - 1}\right)|_{f_{i0,\min}} \le \bar{f}_{0,\max}^{\mathrm{uav}}$
can hold simultaneously with the barred Case 1 condition
$\sum_{i \in \mathcal{N}_0} h_{i0}^{-1}\left(-W_2 s_0 w_0
(\bar{f}_{0,\max}^{\mathrm{uav}})^{w_0 - 1}\right)|_{f_{i0,\min}} >
\bar{f}_{0,\max}^{\mathrm{uav}}$, causing the unique Case 2 root $\nu_0 >
\bar{f}_{0,\max}^{\mathrm{uav}}$ to violate the capacity bound. -/
theorem theorem2_unbarred_threshold_infeasible_counterexample :
    ∃ (net : MECNetwork 1 1) (A : UserAssociation 1 1) (Z : UAVPlacement 1) (ν₀ : ℝ),
      net.IsWellFormed ∧ Z.InBounds net ∧ A.IsBinary ∧ A.IsExclusive ∧
      (∃ (F : ComputingAllocation 1 1) (P : PowerAllocation 1 1),
        net.IsProblem22Feasible A F P Z) ∧
      net.barFUavMax 0 < net.fUavMax 0 ∧
      (∀ i ∈ A.assocSet 0, net.F i / net.T < net.fUavAllocMin Z i 0) ∧
      (∑ i ∈ A.assocSet 0, net.fUavAllocMin Z i 0) < net.barFUavMax 0 ∧
      (∑ i ∈ A.assocSet 0, clampBelow (net.marginalTxPowerHInv Z i 0
        (-net.W2 * net.s 0 * net.w 0 * (net.fUavMax 0) ^ (net.w 0 - 1)))
        (net.fUavAllocMin Z i 0)) ≤ net.barFUavMax 0 ∧
      net.barFUavMax 0 < (∑ i ∈ A.assocSet 0, clampBelow (net.marginalTxPowerHInv Z i 0
        (-net.W2 * net.s 0 * net.w 0 * (net.barFUavMax 0) ^ (net.w 0 - 1)))
        (net.fUavAllocMin Z i 0)) ∧
      0 < ν₀ ∧ (∑ i ∈ A.assocSet 0, net.uavCase2Alloc Z 0 ν₀ i) - ν₀ = 0 ∧
      net.barFUavMax 0 < ν₀ ∧
      ¬ net.IsUavCapSubproblemFeasible A Z 0 (net.uavCase2Alloc Z 0 ν₀) := by
  let w2_val : ℝ := (Real.log 2 / 24) * (2 : ℝ) ^ (3 / 2 : ℝ)
  have hw2_pos : 0 < w2_val := mul_pos (div_pos (Real.log_pos (by norm_num)) (by norm_num))
    (Real.rpow_pos_of_pos (by norm_num) _)
  let net := errataTestNet 1 (fun _ ↦ 7) 24 w2_val 5
  let A := errataTestAssoc 1; let Z := errataTestPlacement
  rcases errataTestNet_props (N := 1) (by norm_num) (pUe := fun _ ↦ 7) (fUav := 24)
    (w2 := w2_val) (pUav := 5) (fun _ ↦ by norm_num) (by norm_num) hw2_pos (by norm_num) with
    ⟨hwf, hZ, hbin, hexc, hcov, husers, hassoc, hG, hh_eq, hh_2, hf7⟩
  have hfmin0 : net.fUavAllocMin Z 0 0 = 3 / 2 := hf7 0 rfl
  have hbar : net.barFUavMax 0 = 2 := by
    rw [MECNetwork.barFUavMax_def]; dsimp [net, errataTestNet]
    have h4 : ((5 - 1) / 1 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow, show ((5 - 1) / 1 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h4]; norm_num
  have hh_3 : net.marginalTxPowerH Z 0 0 3 = -6 * w2_val := by
    rw [hh_eq 0 3]; dsimp [w2_val]; norm_num; ring
  have hrp3 : (3 : ℝ) ^ (2 - 1 : ℝ) = 3 := by norm_num
  have hrp2 : (2 : ℝ) ^ (2 - 1 : ℝ) = 2 := by norm_num
  have hrp24 : (24 : ℝ) ^ (2 - 1 : ℝ) = 24 := by norm_num
  have harg_3 : -net.W2 * net.s 0 * net.w 0 * (3 : ℝ) ^ (net.w 0 - 1) =
      net.marginalTxPowerH Z 0 0 3 := by rw [hh_3]; dsimp [net, errataTestNet]; rw [hrp3]; ring
  have h3_gt : net.F 0 / net.T < 3 := by dsimp [net, errataTestNet]; norm_num
  have h2_gt : net.F 0 / net.T < 2 := by dsimp [net, errataTestNet]; norm_num
  have hinv_at_3 : net.marginalTxPowerHInv Z 0 0
      (-net.W2 * net.s 0 * net.w 0 * (3 : ℝ) ^ (net.w 0 - 1)) = 3 := by
    rw [harg_3]; exact net.marginalTxPowerHInv_marginalTxPowerH hwf hZ 0 0 h3_gt
  have halloc_3 : net.uavCase2Alloc Z 0 3 0 = 3 := by
    rw [MECNetwork.uavCase2Alloc_def, hinv_at_3, hfmin0, clampBelow_def]; norm_num
  have hroot_3 : (∑ i ∈ A.assocSet 0, net.uavCase2Alloc Z 0 3 i) - 3 = 0 := by
    rw [hassoc, Fin.sum_univ_one, halloc_3]; ring
  have hbarred_gt : net.barFUavMax 0 < ∑ i ∈ A.assocSet 0,
      clampBelow (net.marginalTxPowerHInv Z i 0
        (-net.W2 * net.s 0 * net.w 0 * (net.barFUavMax 0) ^ (net.w 0 - 1)))
        (net.fUavAllocMin Z i 0) := by
    rw [hassoc, Fin.sum_univ_one, hbar]
    have hlt_arg : -net.W2 * net.s 0 * net.w 0 * (3 : ℝ) ^ (net.w 0 - 1) <
        -net.W2 * net.s 0 * net.w 0 * (2 : ℝ) ^ (net.w 0 - 1) := by
      dsimp [net, errataTestNet]; rw [hrp3, hrp2]; linarith
    have hneg_2 : -net.W2 * net.s 0 * net.w 0 * (2 : ℝ) ^ (net.w 0 - 1) ∈ Set.Iio (0 : ℝ) := by
      change -net.W2 * net.s 0 * net.w 0 * (2 : ℝ) ^ (net.w 0 - 1) < 0
      dsimp [net, errataTestNet]; rw [hrp2]; linarith
    have hneg_3 : -net.W2 * net.s 0 * net.w 0 * (3 : ℝ) ^ (net.w 0 - 1) ∈ Set.Iio (0 : ℝ) := by
      change -net.W2 * net.s 0 * net.w 0 * (3 : ℝ) ^ (net.w 0 - 1) < 0
      dsimp [net, errataTestNet]; rw [hrp3]; linarith
    have hinv_gt_3 : 3 < net.marginalTxPowerHInv Z 0 0
        (-net.W2 * net.s 0 * net.w 0 * (2 : ℝ) ^ (net.w 0 - 1)) := by
      conv_lhs => rw [← hinv_at_3]
      exact net.strictMonoOn_marginalTxPowerHInv hwf hZ 0 0 hneg_3 hneg_2 hlt_arg
    rw [clampBelow_def]; exact lt_trans (by norm_num) (lt_max_of_lt_left hinv_gt_3)
  have hunbarred_le : (∑ i ∈ A.assocSet 0,
      clampBelow (net.marginalTxPowerHInv Z i 0
        (-net.W2 * net.s 0 * net.w 0 * (net.fUavMax 0) ^ (net.w 0 - 1)))
        (net.fUavAllocMin Z i 0)) ≤ net.barFUavMax 0 := by
    rw [hassoc, Fin.sum_univ_one, hbar, clampBelow_def, hfmin0]; refine max_le ?_ (by norm_num)
    have hrpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
      conv_lhs => rw [(Real.rpow_one 2).symm]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have harg_le : -net.W2 * net.s 0 * net.w 0 * (net.fUavMax 0) ^ (net.w 0 - 1) ≤
        net.marginalTxPowerH Z 0 0 2 := by
      rw [hh_2 0]; dsimp [net, errataTestNet, w2_val]; rw [hrp24]; nlinarith
    have hneg_24 :
        -net.W2 * net.s 0 * net.w 0 * (net.fUavMax 0) ^ (net.w 0 - 1) ∈ Set.Iio (0 : ℝ) := by
      change -net.W2 * net.s 0 * net.w 0 * (net.fUavMax 0) ^ (net.w 0 - 1) < 0
      dsimp [net, errataTestNet]; rw [hrp24]; linarith
    conv_rhs => rw [← net.marginalTxPowerHInv_marginalTxPowerH hwf hZ 0 0 h2_gt]
    exact (net.strictMonoOn_marginalTxPowerHInv hwf hZ 0 0).monotoneOn
      hneg_24 (net.marginalTxPowerH_lt_zero hwf hZ 0 0 h2_gt) harg_le
  have hfmin_gt : ∀ i ∈ A.assocSet 0, net.F i / net.T < net.fUavAllocMin Z i 0 := fun i _ ↦ by
    rw [Subsingleton.elim i 0, hfmin0]; dsimp [net, errataTestNet]; norm_num
  have hmin_lt : (∑ i ∈ A.assocSet 0, net.fUavAllocMin Z i 0) < net.barFUavMax 0 := by
    rw [hassoc, Fin.sum_univ_one, hfmin0, hbar]; norm_num
  have hinfeas_3 : ¬ net.IsUavCapSubproblemFeasible A Z 0 (net.uavCase2Alloc Z 0 3) := by
    intro hfeas; rw [MECNetwork.isUavCapSubproblemFeasible_iff] at hfeas
    have h1 := hfeas.1; rw [hassoc, Fin.sum_univ_one, halloc_3, hbar] at h1; linarith
  let F₀ : ComputingAllocation 1 1 :=
    { f0 := fun _ ↦ 0, f := fun i j ↦ net.fUavAllocMin Z i j }
  have hprob22 : ∃ F P, net.IsProblem22Feasible A F P Z := by
    refine ⟨F₀, net.optimalPowerAlloc A F₀ Z,
      (net.isProblem22Feasible_optimalPowerAlloc_iff_isProblem34Feasible hwf hbin hexc hcov husers
        hZ (fun _ ↦ le_rfl) (fun _ _ ↦ by dsimp [net, errataTestNet, F₀]; norm_num) ?_ ?_).mpr ?_⟩
    · intro i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; dsimp [F₀]; rw [hfmin0]; norm_num
    · intro j i _; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hG 0]
      have hlog8 : Real.logb 2 (1 + 7 / 1) = 3 := by
        rw [show (1 + 7 / 1 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
          Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      dsimp [net, errataTestNet]; rw [hlog8]; norm_num
    · refine ⟨fun j ↦ by rw [Subsingleton.elim j 0]; exact le_of_lt hmin_lt,
        fun i hi ↦ by
          have h0 := (A.mem_localSet i).mp hi; dsimp [A, errataTestAssoc] at h0; norm_num at h0,
        fun _ _ _ ↦ le_rfl⟩
  exact ⟨net, A, Z, 3, hwf, hZ, hbin, hexc, hprob22,
    by rw [hbar]; dsimp [net, errataTestNet]; norm_num,
    hfmin_gt, hmin_lt, hunbarred_le, hbarred_gt, by norm_num, hroot_3,
    by rw [hbar]; norm_num, hinfeas_3⟩

export MECNetwork
  (uavCapLagrangian uavCapLagrangian_def hasDerivAt_uavCapLagrangian_coord
   IsUavCapKKT isUavCapKKT_iff uavCapSubproblem_optimal_of_isUavCapKKT
   uavCase1Alloc uavCase1Alloc_def uavCase2Alloc uavCase2Alloc_def
   uavCase1Alloc_zero_eq_uavCase2Alloc_barFUavMax
   isUavCapKKT_uavCase1Alloc theorem2_case1_optimal_computing_allocation
   theorem2_case1_exists_pos_root_tau_of_le theorem2_case1_exists_root_tau
   isUavCapKKT_uavCase2Alloc theorem2_case2_optimal_computing_allocation
   theorem2_case2_existsUnique_root_nu uavCapSubproblem_eq_fUavAllocMin_of_sum_eq
   theorem2_optimal_computing_allocation)

end Papers.arxiv_1902_03158
