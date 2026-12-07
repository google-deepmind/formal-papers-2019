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
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Optimal User Association: Compressive Sensing Surrogate and Convex Relaxation

This module formalizes the compressive sensing logarithmic $\ell_0$-norm surrogate and
majorization-minimization (MM) linear majorizer, the equivalence of the reduced UAV battery power
constraint under binary association, the coverage-filtered candidate UAV set, the effective UAV
computing capacity upper bound, and the relaxed convex user association and auxiliary capacity
optimization subproblem (Problem (29), including its relaxation bridge and joint convexity in
$(\pmb A, \pmb f)$) from Zhaohui Yang, Cunhua Pan, Kezhi Wang, and Mohammad Shikh-Bahaei, *"Energy
Efficient Resource Allocation in UAV-Enabled Mobile Edge Computing Networks"*
(`arXiv:1902.03158v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1902_03158.logL0Surrogate`, `csWeightDelta`, `csOffsetRho`, and
  `csLinearApprox`: Compressive sensing logarithmic $\ell_0$-norm surrogate and iterative
  first-order Taylor majorizer with non-negativity (`logL0Surrogate_nonneg`), tightness
  (`csLinearApprox_self`), global majorization (`logL0Surrogate_le_csLinearApprox`), first-order
  derivative matching (`hasDerivAt_logL0Surrogate`), and exact $\ell_0$-norm limit as
  $\tau \to 0^+$ (`tendsto_logL0Surrogate_nhdsWithin_zero`, `tendsto_logL0Surrogate_of_nonneg`).
- `Papers.arxiv_1902_03158.uavTotalPower_le_iff_uavCompPower_le_sub`: Equivalence between the
  $\ell_0$-norm UAV battery power constraint (24c) and the reduced computing power constraint (28)
  under binary association.
- `Papers.arxiv_1902_03158.MECNetwork.coverageSet`, `MECNetwork.mem_coverageSet`,
  `MECNetwork.mem_coverageSet_iff_div_ge_one`, `a_eq_zero_of_not_mem_coverageSet`, and
  `uavCompPower_le_and_le_fUavMax_iff_le_barFUavMax`: Coverage-filtered candidate UAV set
  $\mathcal{M}_i \setminus \{0\}$, ratio characterization $(H_j \tan \theta_j) / R_{ij} \ge 1$ for
  $R_{ij} > 0$, support restriction under binary association, and equivalence of the combined UAV
  battery and CPU frequency bounds with $f_j \le \bar{f}_{j,\max}^{\mathrm{uav}}$.
- `Papers.arxiv_1902_03158.MECNetwork.problem27Obj`, `MECNetwork.IsProblem27Feasible`,
  `MECNetwork.IsProblem22Feasible.isProblem27Feasible`, `MECNetwork.problem27FeasibleSet`,
  `MECNetwork.convex_problem27FeasibleSet`, `MECNetwork.convexOn_problem27Obj`, and
  `MECNetwork.problem27_isConvex`: Relaxed user association and auxiliary capacity problem
  formulation (Problem (29); legacy identifier suffix `problem27`), feasibility of relaxed binary
  allocations, and proof of joint convexity in $(\pmb A, \pmb f)$.

## Source correspondence

- Section III-A, Eqs. (25)–(27):
  `logL0Surrogate`, `logL0Surrogate_nonneg`, `csWeightDelta`, `csOffsetRho`, `csLinearApprox`,
  `csLinearApprox_self`, `logL0Surrogate_le_csLinearApprox`, `hasDerivAt_logL0Surrogate`,
  `tendsto_logL0Surrogate_nhdsWithin_zero`, `tendsto_logL0Surrogate_of_nonneg`.
- Section III-A, Eq. (28):
  `uavCompPower_le_sub_of_forall_a_eq_zero`, `uavTotalPower_eq_add_Q_of_exists_a_eq_one`,
  `uavTotalPower_le_iff_uavCompPower_le_sub`.
- Section III-A, line 453 ($\mathcal{M}_i$), Eq. (33), and Appendix A Eq. (A.4):
  `MECNetwork.coverageSet`, `MECNetwork.mem_coverageSet`,
  `MECNetwork.mem_coverageSet_iff_div_ge_one`, `a_eq_zero_of_not_mem_coverageSet`,
  `uavCompPower_le_and_le_fUavMax_iff_le_barFUavMax`.
- Section III-A, Problem (29) and line 481 (convexity with respect to $(\pmb A, \pmb f)$):
  `MECNetwork.problem27Obj`, `MECNetwork.IsProblem27Feasible`,
  `MECNetwork.IsProblem22Feasible.isProblem27Feasible`, `MECNetwork.problem27FeasibleSet`,
  `MECNetwork.convexOn_uavCompPower`, `MECNetwork.convex_problem27FeasibleSet`,
  `MECNetwork.convexOn_problem27Obj`, `MECNetwork.problem27_isConvex`.

## Formalization notes

- Section III-A, line 453 and Problem (29b) (`arXiv:1902.03158v2`): Line 453 defines
  $\mathcal{M}_i \subseteq \mathcal{M}$ without local execution $0$, while Problem (29b) writes
  $\sum_{j \in \mathcal{M}_i} a_{ij} = 1$ and Eq. (32) writes $j \in \mathcal{M}_i \setminus \{0\}$
  alongside $j = 0$. `MECNetwork.coverageSet` represents the UAV subset $\mathcal{M}_i \setminus
  \{0\} \subseteq \mathcal{M}$ and `IsProblem27Feasible.exclusive_coverage` writes
  $a_{i0} + \sum_{j \in \mathrm{coverageSet}(Z, i)} a_{ij} = 1$.
-/

public section

open scoped BigOperators
open Filter

namespace Papers.arxiv_1902_03158

variable {N M : ℕ}

/-! ### Compressive Sensing Logarithmic $\ell_0$-Norm Surrogate and MM Majorizer -/

/-- Logarithmic $\ell_0$-norm surrogate $\frac{\ln(1 + x / \tau)}{\ln(1 + 1 / \tau)}$ with
regularization parameter $\tau > 0$. -/
noncomputable def logL0Surrogate (τ x : ℝ) : ℝ :=
  Real.log (1 + x / τ) / Real.log (1 + 1 / τ)

theorem logL0Surrogate_def (τ x : ℝ) :
    logL0Surrogate τ x = Real.log (1 + x / τ) / Real.log (1 + 1 / τ) := by rfl

/-- Iterative compressive sensing linear weight
$\delta_j^{(n)} = \frac{1}{\left(\sum_{i=1}^N a_{ij}^{(n)} + \tau\right)\ln(1 + \tau^{-1})}$
for UAV $j$ at reference association $A_n$. -/
noncomputable def csWeightDelta (τ : ℝ) (A_n : UserAssociation N M) (j : Fin M) : ℝ :=
  1 / (((∑ i : Fin N, A_n.a i j) + τ) * Real.log (1 + 1 / τ))

theorem csWeightDelta_def (τ : ℝ) (A_n : UserAssociation N M) (j : Fin M) :
    csWeightDelta τ A_n j = 1 / (((∑ i : Fin N, A_n.a i j) + τ) * Real.log (1 + 1 / τ)) := by rfl

/-- Iterative compressive sensing linear offset
$\rho_j^{(n)} = \frac{\left(\sum_{i=1}^N a_{ij}^{(n)} + \tau\right)
\ln\left(1 + \tau^{-1}\sum_{i=1}^N a_{ij}^{(n)}\right) - \sum_{i=1}^N a_{ij}^{(n)}}
{\left(\sum_{i=1}^N a_{ij}^{(n)} + \tau\right)\ln(1 + \tau^{-1})}$ for UAV $j$ at reference
association $A_n$. -/
noncomputable def csOffsetRho (τ : ℝ) (A_n : UserAssociation N M) (j : Fin M) : ℝ :=
  (((∑ i : Fin N, A_n.a i j) + τ) * Real.log (1 + (∑ i : Fin N, A_n.a i j) / τ) -
      (∑ i : Fin N, A_n.a i j)) /
    (((∑ i : Fin N, A_n.a i j) + τ) * Real.log (1 + 1 / τ))

theorem csOffsetRho_def (τ : ℝ) (A_n : UserAssociation N M) (j : Fin M) :
    csOffsetRho τ A_n j =
      (((∑ i : Fin N, A_n.a i j) + τ) * Real.log (1 + (∑ i : Fin N, A_n.a i j) / τ) -
          (∑ i : Fin N, A_n.a i j)) /
        (((∑ i : Fin N, A_n.a i j) + τ) * Real.log (1 + 1 / τ)) := by rfl

/-- First-order Taylor majorizer $\delta_j^{(n)} \sum_{i=1}^N a_{ij} + \rho_j^{(n)}$ of the
logarithmic $\ell_0$-norm surrogate for UAV $j$ around reference association $A_n$. -/
noncomputable def csLinearApprox (τ : ℝ) (A_n A : UserAssociation N M) (j : Fin M) : ℝ :=
  csWeightDelta τ A_n j * (∑ i : Fin N, A.a i j) + csOffsetRho τ A_n j

theorem csLinearApprox_def (τ : ℝ) (A_n A : UserAssociation N M) (j : Fin M) :
    csLinearApprox τ A_n A j =
      csWeightDelta τ A_n j * (∑ i : Fin N, A.a i j) + csOffsetRho τ A_n j := by rfl

private theorem log_one_add_inv_pos {τ : ℝ} (hτ : 0 < τ) : 0 < Real.log (1 + 1 / τ) := by
  apply Real.log_pos
  have hinv : 0 < 1 / τ := div_pos zero_lt_one hτ
  linarith

/-- For $\tau > 0$ and $x \ge 0$, the logarithmic $\ell_0$-norm surrogate is non-negative. -/
theorem logL0Surrogate_nonneg {τ x : ℝ} (hτ : 0 < τ) (hx : 0 ≤ x) :
    0 ≤ logL0Surrogate τ x := by
  rw [logL0Surrogate_def]
  exact div_nonneg (Real.log_nonneg (by linarith [div_nonneg hx (le_of_lt hτ)]))
    (le_of_lt (log_one_add_inv_pos hτ))

/-- For $\tau > 0$ and non-negative reference load $\sum_{i=1}^N a_{ij}^{(n)} \ge 0$, the
compressive sensing weight $\delta_j^{(n)}$ is strictly positive. -/
theorem csWeightDelta_pos {τ : ℝ} (hτ : 0 < τ) {A_n : UserAssociation N M} {j : Fin M}
    (hAn : 0 ≤ ∑ i : Fin N, A_n.a i j) : 0 < csWeightDelta τ A_n j := by
  rw [csWeightDelta_def]
  have hlog : 0 < Real.log (1 + 1 / τ) := log_one_add_inv_pos hτ
  have hsum : 0 < (∑ i : Fin N, A_n.a i j) + τ := by linarith
  positivity

/-- Majorization-minimization tightness: at $A = A_n$, the linear approximation
$\delta_j^{(n)} \sum_{i=1}^N a_{ij}^{(n)} + \rho_j^{(n)}$ coincides with the logarithmic
$\ell_0$-norm surrogate $\mathrm{logL0Surrogate}\ \tau\ \left(\sum_{i=1}^N a_{ij}^{(n)}\right)$. -/
theorem csLinearApprox_self {τ : ℝ} (hτ : 0 < τ) {A_n : UserAssociation N M} {j : Fin M}
    (hAn : 0 ≤ ∑ i : Fin N, A_n.a i j) :
    csLinearApprox τ A_n A_n j = logL0Surrogate τ (∑ i : Fin N, A_n.a i j) := by
  rw [csLinearApprox_def, csWeightDelta_def, csOffsetRho_def, logL0Surrogate_def]
  have hsum_ne : (∑ i : Fin N, A_n.a i j) + τ ≠ 0 := by linarith
  have hlog_ne : Real.log (1 + 1 / τ) ≠ 0 := ne_of_gt (log_one_add_inv_pos hτ)
  field_simp [hsum_ne, hlog_ne]
  ring

/-- Concavity majorization inequality for the unnormalized logarithmic surrogate: for $\tau > 0$,
$x \ge 0$, and $x_0 \ge 0$,
$\ln(1 + x / \tau) \le \ln(1 + x_0 / \tau) + \frac{x - x_0}{x_0 + \tau}$. -/
theorem log_one_add_div_le_tangent {τ x x₀ : ℝ} (hτ : 0 < τ) (hx : 0 ≤ x) (hx₀ : 0 ≤ x₀) :
    Real.log (1 + x / τ) ≤ Real.log (1 + x₀ / τ) + (x - x₀) / (x₀ + τ) := by
  have h1 : 1 + x / τ = (x + τ) / τ := by field_simp [ne_of_gt hτ]; ring
  have h2 : 1 + x₀ / τ = (x₀ + τ) / τ := by field_simp [ne_of_gt hτ]; ring
  have hxτ : 0 < x + τ := by linarith
  have hx₀τ : 0 < x₀ + τ := by linarith
  have hlog_diff : Real.log (1 + x / τ) - Real.log (1 + x₀ / τ) =
      Real.log ((x + τ) / (x₀ + τ)) := by
    rw [h1, h2, Real.log_div (ne_of_gt hxτ) (ne_of_gt hτ),
      Real.log_div (ne_of_gt hx₀τ) (ne_of_gt hτ),
      Real.log_div (ne_of_gt hxτ) (ne_of_gt hx₀τ)]
    ring
  have hbound : Real.log ((x + τ) / (x₀ + τ)) ≤ (x + τ) / (x₀ + τ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hxτ hx₀τ)
  have hrat : (x + τ) / (x₀ + τ) - 1 = (x - x₀) / (x₀ + τ) := by
    field_simp [ne_of_gt hx₀τ]
    ring
  linarith

/-- Majorization-minimization global upper bound: for $\tau > 0$ and non-negative user loads
$\sum_{i=1}^N a_{ij} \ge 0$ and $\sum_{i=1}^N a_{ij}^{(n)} \ge 0$, the linear approximation
$\mathrm{csLinearApprox}\ \tau\ A_n\ A\ j$ upper-bounds the logarithmic surrogate
$\mathrm{logL0Surrogate}\ \tau\ \left(\sum_{i=1}^N a_{ij}\right)$. -/
theorem logL0Surrogate_le_csLinearApprox {τ : ℝ} (hτ : 0 < τ)
    {A_n A : UserAssociation N M} {j : Fin M}
    (hAn : 0 ≤ ∑ i : Fin N, A_n.a i j) (hA : 0 ≤ ∑ i : Fin N, A.a i j) :
    logL0Surrogate τ (∑ i : Fin N, A.a i j) ≤ csLinearApprox τ A_n A j := by
  rw [logL0Surrogate_def, csLinearApprox_def, csWeightDelta_def, csOffsetRho_def]
  set x₀ := ∑ i : Fin N, A_n.a i j
  set x := ∑ i : Fin N, A.a i j
  have hlog_pos : 0 < Real.log (1 + 1 / τ) := log_one_add_inv_pos hτ
  have hx₀τ : 0 < x₀ + τ := by linarith
  have htan := log_one_add_div_le_tangent hτ hA hAn
  have hnum : Real.log (1 + x₀ / τ) + (x - x₀) / (x₀ + τ) =
      (x + ((x₀ + τ) * Real.log (1 + x₀ / τ) - x₀)) / (x₀ + τ) := by
    field_simp [ne_of_gt hx₀τ]
    ring
  have hdiv : Real.log (1 + x / τ) / Real.log (1 + 1 / τ) ≤
      ((x + ((x₀ + τ) * Real.log (1 + x₀ / τ) - x₀)) / (x₀ + τ)) / Real.log (1 + 1 / τ) :=
    div_le_div_of_nonneg_right (htan.trans_eq hnum) (le_of_lt hlog_pos)
  refine hdiv.trans_eq ?_
  field_simp [ne_of_gt hx₀τ, ne_of_gt hlog_pos]

/-- First-order derivative of the logarithmic $\ell_0$-norm surrogate $x \mapsto
\mathrm{logL0Surrogate}\ \tau\ x$ at any $x > -\tau$. -/
theorem hasDerivAt_logL0Surrogate_At {τ x : ℝ} (hτ : 0 < τ) (hx : -τ < x) :
    HasDerivAt (logL0Surrogate τ) (1 / ((x + τ) * Real.log (1 + 1 / τ))) x := by
  unfold logL0Surrogate
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have hxτ : 0 < x + τ := by linarith
  have h1x : 1 + x / τ = (x + τ) / τ := by field_simp [hτ_ne]; ring
  have hpos : 0 < 1 + x / τ := by rw [h1x]; exact div_pos hxτ hτ
  have hinner : HasDerivAt (fun y : ℝ ↦ 1 + y / τ) (1 / τ) x := by
    simpa using (hasDerivAt_id x).div_const τ |>.const_add 1
  have hdiv := (hinner.log (ne_of_gt hpos)).div_const (Real.log (1 + 1 / τ))
  convert hdiv using 1
  rw [h1x]
  field_simp [hτ_ne, ne_of_gt hxτ]

/-- First-order derivative matching for the MM surrogate: at the reference point
$x_0 = \sum_{i=1}^N a_{ij}^{(n)} \ge 0$, the derivative of `logL0Surrogate τ` equals the linear
majorizer slope `csWeightDelta τ A_n j`. -/
theorem hasDerivAt_logL0Surrogate {τ : ℝ} (hτ : 0 < τ) (A_n : UserAssociation N M) (j : Fin M)
    (hAn : 0 ≤ ∑ i : Fin N, A_n.a i j) :
    HasDerivAt (logL0Surrogate τ) (csWeightDelta τ A_n j) (∑ i : Fin N, A_n.a i j) := by
  rw [csWeightDelta_def]
  exact hasDerivAt_logL0Surrogate_At hτ (by linarith)

/-- At $x = 0$, the logarithmic $\ell_0$-norm surrogate vanishes identically for every $\tau$,
matching $\|0\|_0 = 0$. -/
@[simp] theorem logL0Surrogate_zero (τ : ℝ) : logL0Surrogate τ 0 = l0Norm 0 := by
  simp [logL0Surrogate_def, l0Norm_zero]

/-- Algebraic decomposition of the logarithmic $\ell_0$-norm surrogate for $\tau > 0$ and $x > 0$:
$\frac{\ln(1 + x / \tau)}{\ln(1 + 1 / \tau)} = 1 + \frac{\ln((\tau + x) / (\tau + 1))}
{\ln(1 + 1 / \tau)}$. -/
theorem logL0Surrogate_eq_one_add {τ x : ℝ} (hτ : 0 < τ) (hx : 0 < x) :
    logL0Surrogate τ x = 1 + Real.log ((τ + x) / (τ + 1)) / Real.log (1 + 1 / τ) := by
  rw [logL0Surrogate_def]
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have hτ1 : 0 < τ + 1 := by linarith
  have hτx : 0 < τ + x := by linarith
  have h1 : 1 + 1 / τ = (τ + 1) / τ := by field_simp [hτ_ne]
  have hlog_ne : Real.log (1 + 1 / τ) ≠ 0 := ne_of_gt (log_one_add_inv_pos hτ)
  have hprod : 1 + x / τ = (1 + 1 / τ) * ((τ + x) / (τ + 1)) := by
    rw [h1]
    field_simp [hτ_ne, ne_of_gt hτ1]
  rw [hprod, Real.log_mul (by rw [h1]; exact ne_of_gt (div_pos hτ1 hτ))
    (ne_of_gt (div_pos hτx hτ1)), add_div, div_self hlog_ne]

/-- For every strictly positive $x > 0$, the logarithmic $\ell_0$-norm surrogate converges to
$\|x\|_0 = 1$ as $\tau \to 0^+$. -/
theorem tendsto_logL0Surrogate_nhdsWithin_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun τ ↦ logL0Surrogate τ x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (l0Norm x)) := by
  rw [l0Norm_of_ne_zero (ne_of_gt hx)]
  have h_eq : (fun τ : ℝ ↦ logL0Surrogate τ x) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun τ : ℝ ↦ 1 + Real.log ((τ + x) / (τ + 1)) * (Real.log (1 + 1 / τ))⁻¹) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [Set.mem_Ioi] at hτ
    rw [logL0Surrogate_eq_one_add hτ hx, div_eq_mul_inv]
  rw [tendsto_congr' h_eq]
  have h_num : Tendsto (fun τ : ℝ ↦ Real.log ((τ + x) / (τ + 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log ((0 + x) / (0 + 1)))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have h_rat : ContinuousAt (fun τ : ℝ ↦ (τ + x) / (τ + 1)) 0 :=
      (continuousAt_id.add continuousAt_const).div
        (continuousAt_id.add continuousAt_const) (by norm_num)
    exact (Real.continuousAt_log (by positivity)).comp h_rat
  have h_inv_atTop : Tendsto (fun τ : ℝ ↦ 1 / τ) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have h_log_atTop : Tendsto (fun τ : ℝ ↦ Real.log (1 + 1 / τ))
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 h_inv_atTop)
  have h_den : Tendsto (fun τ : ℝ ↦ (Real.log (1 + 1 / τ))⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_inv_atTop_zero.comp h_log_atTop
  simpa using (h_num.mul h_den).const_add 1

/-- For every non-negative $x \ge 0$, the logarithmic $\ell_0$-norm surrogate converges to
$\|x\|_0$ as $\tau \to 0^+$. -/
theorem tendsto_logL0Surrogate_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun τ ↦ logL0Surrogate τ x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (l0Norm x)) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · exact tendsto_logL0Surrogate_nhdsWithin_zero hx_pos

/-! ### Equivalence of the Reduced UAV Battery Power Constraint -/

/-- When no UE is associated with UAV $j$ ($\forall i, a_{ij} = 0$), the reduced UAV computing
power constraint $s_j \left(\sum_{i=1}^N a_{ij} f_{ij}\right)^{w_j} \le P_{j,\max}^{\mathrm{uav}}
- Q_j$ holds automatically under well-formed network parameters. -/
theorem uavCompPower_le_sub_of_forall_a_eq_zero {net : MECNetwork N M}
    (hwf : net.IsWellFormed) (A : UserAssociation N M) (F : ComputingAllocation N M) (j : Fin M)
    (hzero : ∀ i, A.a i j = 0) :
    net.uavCompPower j (uavTotalCapacity A F j) ≤ net.pUavMax j - net.Q j := by
  have hcap : uavTotalCapacity A F j = 0 := by
    rw [uavTotalCapacity_def]
    exact Finset.sum_eq_zero (fun i _ ↦ by simp [hzero i])
  have hw_ne : net.w j ≠ 0 := ne_of_gt (lt_trans zero_lt_one (hwf.w_gt_one j))
  rw [hcap, MECNetwork.uavCompPower_def, Real.zero_rpow hw_ne, mul_zero]
  linarith [hwf.Q_lt_pUavMax j]

/-- Under a binary user association, if at least one UE $i$ is associated with UAV $j$
($a_{ij} = 1$), then the total UAV power consumption equals
$s_j \left(\sum_{i=1}^N a_{ij} f_{ij}\right)^{w_j} + Q_j$. -/
theorem uavTotalPower_eq_add_Q_of_exists_a_eq_one (net : MECNetwork N M)
    {A : UserAssociation N M} (hbin : A.IsBinary) (F : ComputingAllocation N M) (j : Fin M)
    (hex : ∃ i, A.a i j = 1) :
    net.uavTotalPower A F j = net.uavCompPower j (uavTotalCapacity A F j) + net.Q j := by
  rcases hex with ⟨i₀, hi₀⟩
  have hsum_pos : 0 < ∑ i : Fin N, A.a i j := by
    have hle := Finset.single_le_sum (fun i _ ↦ hbin.a_nonneg i j) (Finset.mem_univ i₀)
    linarith
  rw [MECNetwork.uavTotalPower_def, l0Norm_of_ne_zero (ne_of_gt hsum_pos), mul_one]

/-- Under well-formed network parameters and binary user association, the UAV battery power
constraint $s_j \left(\sum_{i=1}^N a_{ij} f_{ij}\right)^{w_j} + Q_j \left\|\sum_{i=1}^N a_{ij}
\right\|_0 \le P_{j,\max}^{\mathrm{uav}}$ is equivalent to the reduced constraint
$s_j \left(\sum_{i=1}^N a_{ij} f_{ij}\right)^{w_j} \le P_{j,\max}^{\mathrm{uav}} - Q_j$. -/
theorem uavTotalPower_le_iff_uavCompPower_le_sub {net : MECNetwork N M}
    (hwf : net.IsWellFormed) {A : UserAssociation N M} (hbin : A.IsBinary)
    (F : ComputingAllocation N M) (j : Fin M) :
    net.uavTotalPower A F j ≤ net.pUavMax j ↔
      net.uavCompPower j (uavTotalCapacity A F j) ≤ net.pUavMax j - net.Q j := by
  by_cases hex : ∃ i, A.a i j = 1
  · rw [uavTotalPower_eq_add_Q_of_exists_a_eq_one net hbin F j hex]
    constructor <;> intro h <;> linarith
  · push Not at hex
    have hzero : ∀ i, A.a i j = 0 := fun i ↦ (hbin.2 i j).resolve_right (hex i)
    have hcomp := uavCompPower_le_sub_of_forall_a_eq_zero hwf A F j hzero
    have hsum0 : ∑ i : Fin N, A.a i j = 0 := Finset.sum_eq_zero (fun i _ ↦ hzero i)
    have htot : net.uavTotalPower A F j ≤ net.pUavMax j := by
      rw [MECNetwork.uavTotalPower_def, hsum0, l0Norm_zero, mul_zero, add_zero]
      linarith [hwf.Q_nonneg j]
    exact ⟨fun _ ↦ hcomp, fun _ ↦ htot⟩

/-! ### Coverage-Filtered Candidate Set and Effective UAV Capacity Bound -/

/-- Coverage-filtered candidate UAV set
$\mathcal{M}_i \setminus \{0\} = \{j \in \mathcal{M} \mid R_{ij} \le H_j \tan \theta_j\}$ of UAVs
whose directional antenna coverage cone contains UE $i$. -/
noncomputable def MECNetwork.coverageSet (net : MECNetwork N M)
    (Z : UAVPlacement M) (i : Fin N) : Finset (Fin M) :=
  Finset.univ.filter (fun j ↦ net.horizDist Z i j ≤ Z.H j * Real.tan (Z.θ j))

theorem MECNetwork.coverageSet_def (net : MECNetwork N M)
    (Z : UAVPlacement M) (i : Fin N) :
    net.coverageSet Z i =
      Finset.univ.filter (fun j ↦ net.horizDist Z i j ≤ Z.H j * Real.tan (Z.θ j)) := by rfl

@[simp] theorem MECNetwork.mem_coverageSet (net : MECNetwork N M)
    (Z : UAVPlacement M) (i : Fin N) (j : Fin M) :
    j ∈ net.coverageSet Z i ↔ net.horizDist Z i j ≤ Z.H j * Real.tan (Z.θ j) := by
  simp [MECNetwork.coverageSet_def]

/-- For strictly positive horizontal distance $R_{ij} > 0$, membership in `coverageSet` is
equivalent to the normalized antenna coverage ratio condition
$\frac{H_j \tan \theta_j}{R_{ij}} \ge 1$. -/
theorem MECNetwork.mem_coverageSet_iff_div_ge_one (net : MECNetwork N M)
    (Z : UAVPlacement M) (i : Fin N) (j : Fin M) (hR : 0 < net.horizDist Z i j) :
    j ∈ net.coverageSet Z i ↔ 1 ≤ Z.H j * Real.tan (Z.θ j) / net.horizDist Z i j := by
  rw [MECNetwork.mem_coverageSet, one_le_div hR]

export MECNetwork (coverageSet coverageSet_def mem_coverageSet mem_coverageSet_iff_div_ge_one)

/-- Under binary association and the antenna coverage constraint
$a_{ij} R_{ij} \le H_j \tan \theta_j$, any UAV $j \notin \mathrm{coverageSet}(Z, i)$ has
association indicator $a_{ij} = 0$. -/
theorem a_eq_zero_of_not_mem_coverageSet {net : MECNetwork N M}
    {A : UserAssociation N M} (hbin : A.IsBinary) {Z : UAVPlacement M} {i : Fin N} {j : Fin M}
    (hcov : A.a i j * net.horizDist Z i j ≤ Z.H j * Real.tan (Z.θ j))
    (hj : j ∉ net.coverageSet Z i) : A.a i j = 0 := by
  rw [MECNetwork.mem_coverageSet] at hj
  rcases hbin.2 i j with h0 | h1
  · exact h0
  · exfalso
    rw [h1, one_mul] at hcov
    exact hj hcov

/-- Whenever $a_{ij} = 0$ for all $j \notin \mathrm{coverageSet}(Z, i)$, summing $a_{ij} g(j)$
over all UAVs $j \in \mathcal{M}$ reduces to summing over $\mathrm{coverageSet}(Z, i)$. -/
theorem sum_a_mul_eq_sum_coverageSet {net : MECNetwork N M}
    {A : UserAssociation N M} {Z : UAVPlacement M} {i : Fin N}
    (hsupp : ∀ j, j ∉ net.coverageSet Z i → A.a i j = 0) (g : Fin M → ℝ) :
    ∑ j : Fin M, A.a i j * g j = ∑ j ∈ net.coverageSet Z i, A.a i j * g j := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ ?_)
  rw [hsupp j hj, zero_mul]

/-- Whenever $a_{ij} = 0$ for all $j \notin \mathrm{coverageSet}(Z, i)$, the total offloading
indicator sum $\sum_{j=1}^M a_{ij}$ equals $\sum_{j \in \mathrm{coverageSet}(Z, i)} a_{ij}$. -/
theorem sum_a_eq_sum_coverageSet {net : MECNetwork N M}
    {A : UserAssociation N M} {Z : UAVPlacement M} {i : Fin N}
    (hsupp : ∀ j, j ∉ net.coverageSet Z i → A.a i j = 0) :
    ∑ j : Fin M, A.a i j = ∑ j ∈ net.coverageSet Z i, A.a i j := by
  simpa using sum_a_mul_eq_sum_coverageSet hsupp (fun _ ↦ 1)

/-- Under well-formed network parameters and non-negative auxiliary UAV computing capacity
$f_j \ge 0$, the joint UAV battery power bound $s_j f_j^{w_j} \le P_{j,\max}^{\mathrm{uav}} - Q_j$
and CPU capacity bound $f_j \le f_{j,\max}^{\mathrm{uav}}$ are equivalent to the single box upper
bound $f_j \le \bar{f}_{j,\max}^{\mathrm{uav}}$. -/
theorem uavCompPower_le_and_le_fUavMax_iff_le_barFUavMax {net : MECNetwork N M}
    (hwf : net.IsWellFormed) (j : Fin M) {f_j : ℝ} (hf : 0 ≤ f_j) :
    (net.uavCompPower j f_j ≤ net.pUavMax j - net.Q j ∧ f_j ≤ net.fUavMax j) ↔
      f_j ≤ net.barFUavMax j := by
  rw [MECNetwork.barFUavMax_def, MECNetwork.uavCompPower_def, le_min_iff]
  refine and_congr_left' ?_
  have hs_pos : 0 < net.s j := hwf.s_pos j
  have hQ_pos : 0 < net.pUavMax j - net.Q j := sub_pos.mpr (hwf.Q_lt_pUavMax j)
  have hC_pos : 0 < (net.pUavMax j - net.Q j) / net.s j := div_pos hQ_pos hs_pos
  have hw_pos : 0 < net.w j := lt_trans zero_lt_one (hwf.w_gt_one j)
  have hw_ne : net.w j ≠ 0 := ne_of_gt hw_pos
  rw [mul_comm (net.s j), ← le_div_iff₀ hs_pos]
  constructor
  · intro hpow
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hf _) hpow (by positivity : 0 ≤ 1 / net.w j)
    rwa [← Real.rpow_mul hf, mul_one_div_cancel hw_ne, Real.rpow_one] at h1
  · intro hle
    have h1 := Real.rpow_le_rpow hf hle (le_of_lt hw_pos)
    rwa [← Real.rpow_mul (le_of_lt hC_pos), one_div_mul_cancel hw_ne, Real.rpow_one] at h1

/-! ### Relaxed Convex User Association and Auxiliary Capacity Problem -/

/-- Objective function of the relaxed convex user association and auxiliary capacity optimization
problem with compressive sensing weights $\delta_j$ and offsets $\rho_j$. -/
noncomputable def MECNetwork.problem27Obj (net : MECNetwork N M)
    (F : ComputingAllocation N M) (P : PowerAllocation N M)
    (δ ρ : Fin M → ℝ) (A : UserAssociation N M) (fAux : Fin M → ℝ) : ℝ :=
  net.W1 * (∑ i : Fin N, ∑ j : Fin M, A.a i j * P i j) +
    net.W1 * (∑ i : Fin N, A.a0 i * net.localExecPower i (F.f0 i)) +
    net.W2 * (∑ j : Fin M, net.uavCompPower j (fAux j)) +
    net.W2 * (∑ j : Fin M, net.Q j * (δ j * (∑ i : Fin N, A.a i j) + ρ j))

theorem MECNetwork.problem27Obj_def (net : MECNetwork N M)
    (F : ComputingAllocation N M) (P : PowerAllocation N M)
    (δ ρ : Fin M → ℝ) (A : UserAssociation N M) (fAux : Fin M → ℝ) :
    net.problem27Obj F P δ ρ A fAux =
      net.W1 * (∑ i : Fin N, ∑ j : Fin M, A.a i j * P i j) +
        net.W1 * (∑ i : Fin N, A.a0 i * net.localExecPower i (F.f0 i)) +
        net.W2 * (∑ j : Fin M, net.uavCompPower j (fAux j)) +
        net.W2 * (∑ j : Fin M, net.Q j * (δ j * (∑ i : Fin N, A.a i j) + ρ j)) := by rfl

/-- When the user association is supported on `net.coverageSet Z i`, the first sum in
`problem27Obj` restricts to `net.coverageSet Z i`. -/
theorem MECNetwork.problem27Obj_eq_sum_coverageSet (net : MECNetwork N M)
    (F : ComputingAllocation N M) (P : PowerAllocation N M) (Z : UAVPlacement M)
    (δ ρ : Fin M → ℝ) (A : UserAssociation N M) (fAux : Fin M → ℝ)
    (hsupp : ∀ i j, j ∉ net.coverageSet Z i → A.a i j = 0) :
    net.problem27Obj F P δ ρ A fAux =
      net.W1 * (∑ i : Fin N, ∑ j ∈ net.coverageSet Z i, A.a i j * P i j) +
        net.W1 * (∑ i : Fin N, A.a0 i * net.localExecPower i (F.f0 i)) +
        net.W2 * (∑ j : Fin M, net.uavCompPower j (fAux j)) +
        net.W2 * (∑ j : Fin M, net.Q j * (δ j * (∑ i : Fin N, A.a i j) + ρ j)) := by
  rw [MECNetwork.problem27Obj_def]
  congr 3
  congr 1
  exact Finset.sum_congr rfl (fun i _ ↦ sum_a_mul_eq_sum_coverageSet (hsupp i) (fun j ↦ P i j))

/-- Feasibility predicate for the relaxed convex user association and auxiliary capacity
optimization problem with fixed computing allocation $F$, transmit power $P$, and UAV placement
$Z$. -/
structure MECNetwork.IsProblem27Feasible (net : MECNetwork N M)
    (F : ComputingAllocation N M) (P : PowerAllocation N M) (Z : UAVPlacement M)
    (A : UserAssociation N M) (fAux : Fin M → ℝ) : Prop where
  /-- Association indicators vanish outside the directional antenna coverage set $\mathcal{M}_i$. -/
  outside_coverage_zero : ∀ i j, j ∉ net.coverageSet Z i → A.a i j = 0
  /-- Each UE's association weights over $\mathcal{M}_i = \{0\} \cup \mathrm{coverageSet}(Z, i)$
  sum to $1$. -/
  exclusive_coverage : ∀ i, A.a0 i + ∑ j ∈ net.coverageSet Z i, A.a i j = 1
  /-- Each UAV's computing power at auxiliary load $f_j$ is within $P_{j,\max}^{\mathrm{uav}} -
  Q_j$. -/
  uav_power_le : ∀ j, net.uavCompPower j (fAux j) ≤ net.pUavMax j - net.Q j
  /-- Each UE's combined task latency is within $T$. -/
  latency_le : ∀ i, net.combinedLatency A F P Z i ≤ net.T
  /-- Each UE's total power consumption is within $P_{i,\max}^{\mathrm{ue}}$. -/
  ue_power_le : ∀ i, net.uePower A F P i ≤ net.pUeMax i
  /-- Each UAV's total associated user weight is within its user quota $U_j$. -/
  uav_users_le : ∀ j, (∑ i : Fin N, A.a i j) ≤ net.U j
  /-- Each auxiliary capacity variable $f_j$ equals the total allocated capacity
  $\sum_{i=1}^N a_{ij} f_{ij}$. -/
  fAux_eq : ∀ j, fAux j = uavTotalCapacity A F j
  /-- Auxiliary capacity variables are non-negative. -/
  fAux_nonneg : ∀ j, 0 ≤ fAux j
  /-- Each UAV's auxiliary capacity is within $f_{j,\max}^{\mathrm{uav}}$. -/
  uav_cap_le : ∀ j, fAux j ≤ net.fUavMax j
  /-- Association indicators satisfy the relaxed box bounds $0 \le a_{ij} \le 1$. -/
  relaxed : A.IsRelaxed

/-- Every feasible association of the relaxed convex user association problem satisfies
$\sum_{j=0}^M a_{ij} = 1$. -/
theorem MECNetwork.IsProblem27Feasible.isExclusive {net : MECNetwork N M}
    {F : ComputingAllocation N M} {P : PowerAllocation N M} {Z : UAVPlacement M}
    {A : UserAssociation N M} {fAux : Fin M → ℝ}
    (hfeas : net.IsProblem27Feasible F P Z A fAux) : A.IsExclusive := by
  rw [UserAssociation.isExclusive_iff]
  intro i
  rw [sum_a_eq_sum_coverageSet (hfeas.outside_coverage_zero i)]
  exact hfeas.exclusive_coverage i

/-- Every feasible allocation $(A, F, P, Z)$ of the joint sum power minimization problem induces a
feasible pair $(A, \mathrm{uavTotalCapacity}\ A\ F)$ of the relaxed user association problem under
well-formed network parameters. -/
theorem MECNetwork.IsProblem22Feasible.isProblem27Feasible {net : MECNetwork N M}
    (hwf : net.IsWellFormed) {A : UserAssociation N M} {F : ComputingAllocation N M}
    {P : PowerAllocation N M} {Z : UAVPlacement M}
    (hfeas : net.IsProblem22Feasible A F P Z) :
    net.IsProblem27Feasible F P Z A (uavTotalCapacity A F) := by
  have hsupp : ∀ i j, j ∉ net.coverageSet Z i → A.a i j = 0 := fun i j hj ↦
    a_eq_zero_of_not_mem_coverageSet hfeas.binary (hfeas.coverage_le i j) hj
  exact
    { outside_coverage_zero := hsupp
      exclusive_coverage := fun i ↦ by
        rw [← sum_a_eq_sum_coverageSet (hsupp i)]
        exact hfeas.exclusive i
      uav_power_le := fun j ↦
        (uavTotalPower_le_iff_uavCompPower_le_sub hwf hfeas.binary F j).mp (hfeas.uav_power_le j)
      latency_le := hfeas.latency_le
      ue_power_le := hfeas.ue_power_le
      uav_users_le := hfeas.uav_users_le
      fAux_eq := fun _ ↦ rfl
      fAux_nonneg := uavTotalCapacity_nonneg hfeas.binary.a_nonneg hfeas.f_nonneg
      uav_cap_le := hfeas.uav_cap_le
      relaxed := hfeas.binary.isRelaxed }

/-- Feasible set of pairs $(A, f_{\mathrm{aux}})$ for the relaxed user association and auxiliary
capacity optimization problem with fixed computing allocation $F$, transmit power $P$, and UAV
placement $Z$. -/
def MECNetwork.problem27FeasibleSet (net : MECNetwork N M)
    (F : ComputingAllocation N M) (P : PowerAllocation N M) (Z : UAVPlacement M) :
    Set (UserAssociation N M × (Fin M → ℝ)) :=
  {p | net.IsProblem27Feasible F P Z p.1 p.2}

theorem MECNetwork.problem27FeasibleSet_def (net : MECNetwork N M)
    (F : ComputingAllocation N M) (P : PowerAllocation N M) (Z : UAVPlacement M) :
    net.problem27FeasibleSet F P Z = {p | net.IsProblem27Feasible F P Z p.1 p.2} := by rfl

@[simp] theorem MECNetwork.mem_problem27FeasibleSet (net : MECNetwork N M)
    (F : ComputingAllocation N M) (P : PowerAllocation N M) (Z : UAVPlacement M)
    (p : UserAssociation N M × (Fin M → ℝ)) :
    p ∈ net.problem27FeasibleSet F P Z ↔ net.IsProblem27Feasible F P Z p.1 p.2 := by rfl

/-- Under well-formed network parameters, the UAV computing power consumption
$f_j \mapsto s_j f_j^{w_j}$ is convex on $[0, \infty)$. -/
theorem MECNetwork.convexOn_uavCompPower {net : MECNetwork N M}
    (hwf : net.IsWellFormed) (j : Fin M) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (net.uavCompPower j) := by
  have heq : net.uavCompPower j = fun x : ℝ ↦ net.s j • x ^ net.w j := by
    ext x
    rw [MECNetwork.uavCompPower_def, smul_eq_mul]
  rw [heq]
  exact (convexOn_rpow (le_of_lt (hwf.w_gt_one j))).smul (le_of_lt (hwf.s_pos j))

private theorem convex_le_bound {x₁ x₂ u a b : ℝ} (h₁ : x₁ ≤ u) (h₂ : x₂ ≤ u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : a * x₁ + b * x₂ ≤ u := by
  calc a * x₁ + b * x₂ ≤ a * u + b * u :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
    _ = (a + b) * u := by ring
    _ = u := by rw [hab, one_mul]

private theorem combinedLatency_combo (net : MECNetwork N M) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) (Z : UAVPlacement M) (a b : ℝ) (A₁ A₂ : UserAssociation N M)
    (i : Fin N) : net.combinedLatency (a • A₁ + b • A₂) F P Z i =
      a * net.combinedLatency A₁ F P Z i + b * net.combinedLatency A₂ F P Z i := by
  simp only [MECNetwork.combinedLatency_def, UserAssociation.add_a, UserAssociation.add_a0,
    UserAssociation.smul_a, UserAssociation.smul_a0, smul_eq_mul, add_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun j _ ↦ mul_assoc a (A₁.a i j) _),
    Finset.sum_congr rfl (fun j _ ↦ mul_assoc b (A₂.a i j) _)]
  ring

private theorem uePower_combo (net : MECNetwork N M) (F : ComputingAllocation N M)
    (P : PowerAllocation N M) (a b : ℝ) (A₁ A₂ : UserAssociation N M) (i : Fin N) :
    net.uePower (a • A₁ + b • A₂) F P i =
      a * net.uePower A₁ F P i + b * net.uePower A₂ F P i := by
  simp only [MECNetwork.uePower_def, UserAssociation.add_a, UserAssociation.add_a0,
    UserAssociation.smul_a, UserAssociation.smul_a0, smul_eq_mul, add_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun j _ ↦ mul_assoc a (A₁.a i j) _),
    Finset.sum_congr rfl (fun j _ ↦ mul_assoc b (A₂.a i j) _)]
  ring

private theorem uavTotalCapacity_combo (F : ComputingAllocation N M)
    (a b : ℝ) (A₁ A₂ : UserAssociation N M) (j : Fin M) :
    uavTotalCapacity (a • A₁ + b • A₂) F j =
      a * uavTotalCapacity A₁ F j + b * uavTotalCapacity A₂ F j := by
  simp only [uavTotalCapacity_def, UserAssociation.add_a, UserAssociation.smul_a,
    smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i _ ↦ mul_assoc a (A₁.a i j) _),
    Finset.sum_congr rfl (fun i _ ↦ mul_assoc b (A₂.a i j) _)]

private theorem sum_a_combo (a b : ℝ) (A₁ A₂ : UserAssociation N M) (j : Fin M) :
    (∑ i : Fin N, (a • A₁ + b • A₂).a i j) =
      a * (∑ i : Fin N, A₁.a i j) + b * (∑ i : Fin N, A₂.a i j) := by
  simp only [UserAssociation.add_a, UserAssociation.smul_a, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]

/-- Under well-formed network parameters, the feasible set `problem27FeasibleSet` of the relaxed
user association and auxiliary capacity subproblem is convex. -/
theorem MECNetwork.convex_problem27FeasibleSet {net : MECNetwork N M}
    (hwf : net.IsWellFormed) (F : ComputingAllocation N M) (P : PowerAllocation N M)
    (Z : UAVPlacement M) : Convex ℝ (net.problem27FeasibleSet F P Z) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [MECNetwork.mem_problem27FeasibleSet] at hp₁ hp₂ ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  refine
    { outside_coverage_zero := fun i j hj ↦ by
        simp [hp₁.outside_coverage_zero i j hj, hp₂.outside_coverage_zero i j hj]
      exclusive_coverage := fun i ↦ ?_
      uav_power_le := fun j ↦ ?_
      latency_le := fun i ↦ ?_
      ue_power_le := fun i ↦ ?_
      uav_users_le := fun j ↦ ?_
      fAux_eq := fun j ↦ by rw [uavTotalCapacity_combo, ← hp₁.fAux_eq j, ← hp₂.fAux_eq j]; rfl
      fAux_nonneg := fun j ↦
        add_nonneg (mul_nonneg ha (hp₁.fAux_nonneg j)) (mul_nonneg hb (hp₂.fAux_nonneg j))
      uav_cap_le := fun j ↦ convex_le_bound (hp₁.uav_cap_le j) (hp₂.uav_cap_le j) ha hb hab
      relaxed := ?_ }
  · have hsum : ∑ j ∈ net.coverageSet Z i, (a • p₁.1 + b • p₂.1).a i j =
        a * (∑ j ∈ net.coverageSet Z i, p₁.1.a i j) +
          b * (∑ j ∈ net.coverageSet Z i, p₂.1.a i j) := by
      simp only [UserAssociation.add_a, UserAssociation.smul_a, smul_eq_mul,
        Finset.sum_add_distrib, Finset.mul_sum]
    rw [UserAssociation.add_a0, UserAssociation.smul_a0, UserAssociation.smul_a0,
      smul_eq_mul, smul_eq_mul, hsum]
    linear_combination a * hp₁.exclusive_coverage i + b * hp₂.exclusive_coverage i + hab
  · have hconv := (net.convexOn_uavCompPower hwf j).2
      (Set.mem_Ici.mpr (hp₁.fAux_nonneg j)) (Set.mem_Ici.mpr (hp₂.fAux_nonneg j)) ha hb hab
    simp only [smul_eq_mul] at hconv
    exact hconv.trans (convex_le_bound (hp₁.uav_power_le j) (hp₂.uav_power_le j) ha hb hab)
  · rw [combinedLatency_combo]
    exact convex_le_bound (hp₁.latency_le i) (hp₂.latency_le i) ha hb hab
  · rw [uePower_combo]
    exact convex_le_bound (hp₁.ue_power_le i) (hp₂.ue_power_le i) ha hb hab
  · rw [sum_a_combo]
    exact convex_le_bound (hp₁.uav_users_le j) (hp₂.uav_users_le j) ha hb hab
  · rw [UserAssociation.isRelaxed_iff]
    refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j ↦ ⟨?_, ?_⟩⟩
    · simp only [UserAssociation.add_a0, UserAssociation.smul_a0, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hp₁.relaxed.1 i).1) (mul_nonneg hb (hp₂.relaxed.1 i).1)
    · simp only [UserAssociation.add_a0, UserAssociation.smul_a0, smul_eq_mul]
      exact convex_le_bound (hp₁.relaxed.1 i).2 (hp₂.relaxed.1 i).2 ha hb hab
    · simp only [UserAssociation.add_a, UserAssociation.smul_a, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hp₁.relaxed.2 i j).1) (mul_nonneg hb (hp₂.relaxed.2 i j).1)
    · simp only [UserAssociation.add_a, UserAssociation.smul_a, smul_eq_mul]
      exact convex_le_bound (hp₁.relaxed.2 i j).2 (hp₂.relaxed.2 i j).2 ha hb hab

/-- Under well-formed network parameters, the objective function `problem27Obj` of the relaxed
user association and auxiliary capacity subproblem is jointly convex on `problem27FeasibleSet`. -/
theorem MECNetwork.convexOn_problem27Obj {net : MECNetwork N M}
    (hwf : net.IsWellFormed) (F : ComputingAllocation N M) (P : PowerAllocation N M)
    (Z : UAVPlacement M) (δ ρ : Fin M → ℝ) :
    ConvexOn ℝ (net.problem27FeasibleSet F P Z)
      (fun p ↦ net.problem27Obj F P δ ρ p.1 p.2) := by
  refine ⟨net.convex_problem27FeasibleSet hwf F P Z, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  rw [MECNetwork.mem_problem27FeasibleSet] at hp₁ hp₂
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hue : ∀ A : UserAssociation N M,
      net.W1 * (∑ i : Fin N, ∑ j : Fin M, A.a i j * P i j) +
        net.W1 * (∑ i : Fin N, A.a0 i * net.localExecPower i (F.f0 i)) =
        net.W1 * (∑ i : Fin N, net.uePower A F P i) := fun A ↦ by
    simp only [MECNetwork.uePower_def, Finset.sum_add_distrib, mul_add]
  have ht12 : net.W1 * (∑ i : Fin N, net.uePower (a • p₁.1 + b • p₂.1) F P i) =
      a * (net.W1 * (∑ i : Fin N, net.uePower p₁.1 F P i)) +
        b * (net.W1 * (∑ i : Fin N, net.uePower p₂.1 F P i)) := by
    simp only [uePower_combo, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have ht3 : net.W2 * (∑ j : Fin M, net.uavCompPower j ((a • p₁.2 + b • p₂.2) j)) ≤
      a * (net.W2 * (∑ j : Fin M, net.uavCompPower j (p₁.2 j))) +
        b * (net.W2 * (∑ j : Fin M, net.uavCompPower j (p₂.2 j))) := by
    have hsum : (∑ j : Fin M, net.uavCompPower j ((a • p₁.2 + b • p₂.2) j)) ≤
        ∑ j : Fin M, (a * net.uavCompPower j (p₁.2 j) + b * net.uavCompPower j (p₂.2 j)) :=
      Finset.sum_le_sum (fun j _ ↦ by
        have hc := (net.convexOn_uavCompPower hwf j).2
          (Set.mem_Ici.mpr (hp₁.fAux_nonneg j)) (Set.mem_Ici.mpr (hp₂.fAux_nonneg j)) ha hb hab
        simp only [smul_eq_mul] at hc
        exact hc)
    have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt hwf.W2_pos)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hmul
    linarith
  have ht4 : net.W2 * (∑ j : Fin M,
        net.Q j * (δ j * (∑ i : Fin N, (a • p₁.1 + b • p₂.1).a i j) + ρ j)) =
      a * (net.W2 * (∑ j : Fin M, net.Q j * (δ j * (∑ i : Fin N, p₁.1.a i j) + ρ j))) +
        b * (net.W2 * (∑ j : Fin M, net.Q j * (δ j * (∑ i : Fin N, p₂.1.a i j) + ρ j))) := by
    have hinner : ∀ j : Fin M,
        net.Q j * (δ j * (∑ i : Fin N, (a • p₁.1 + b • p₂.1).a i j) + ρ j) =
          a * (net.Q j * (δ j * (∑ i : Fin N, p₁.1.a i j) + ρ j)) +
            b * (net.Q j * (δ j * (∑ i : Fin N, p₂.1.a i j) + ρ j)) := fun j ↦ by
      calc net.Q j * (δ j * (∑ i : Fin N, (a • p₁.1 + b • p₂.1).a i j) + ρ j)
          = net.Q j * (δ j * (a * (∑ i : Fin N, p₁.1.a i j) + b * (∑ i : Fin N, p₂.1.a i j)) +
              (a + b) * ρ j) := by rw [sum_a_combo, hab, one_mul]
        _ = a * (net.Q j * (δ j * (∑ i : Fin N, p₁.1.a i j) + ρ j)) +
              b * (net.Q j * (δ j * (∑ i : Fin N, p₂.1.a i j) + ρ j)) := by ring
    simp only [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  simp only [MECNetwork.problem27Obj_def, hue]
  linarith

/-- Under well-formed network parameters, the relaxed user association and auxiliary capacity
subproblem is a convex optimization problem with respect to $(\pmb A, \pmb f)$: its feasible set
`problem27FeasibleSet` is convex and its objective `problem27Obj` is jointly convex on
`problem27FeasibleSet`. -/
theorem MECNetwork.problem27_isConvex {net : MECNetwork N M}
    (hwf : net.IsWellFormed) (F : ComputingAllocation N M) (P : PowerAllocation N M)
    (Z : UAVPlacement M) (δ ρ : Fin M → ℝ) :
    Convex ℝ (net.problem27FeasibleSet F P Z) ∧
      ConvexOn ℝ (net.problem27FeasibleSet F P Z)
        (fun p ↦ net.problem27Obj F P δ ρ p.1 p.2) :=
  ⟨net.convex_problem27FeasibleSet hwf F P Z, net.convexOn_problem27Obj hwf F P Z δ ρ⟩

export MECNetwork
  (problem27Obj problem27Obj_def problem27Obj_eq_sum_coverageSet IsProblem27Feasible
   problem27FeasibleSet problem27FeasibleSet_def mem_problem27FeasibleSet
   convexOn_uavCompPower convex_problem27FeasibleSet convexOn_problem27Obj problem27_isConvex)

end Papers.arxiv_1902_03158
