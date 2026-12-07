module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Como, Rosario Maggistro,
   "Distributed Dynamic Pricing of Multiscale Transportation Networks", arXiv:1902.00946,
   https://arxiv.org/abs/1902.00946. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_00946.BarrierPerturbation
public import Papers.arxiv_1902_00946.MarginalCost

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Sequences

/-!
# Perturbed Equilibrium Flows, Bregman Dissipation, and Zero-Noise Wardrop Convergence

This module formalizes the perturbed Beckmann potential minimizer, the induced perturbed
equilibrium link flow, projected-gradient stationarity and perturbed best-response fixed-point
characterizations, strong-convexity quadratic growth, compact sublevel shrinking under vanishing
Bregman dissipation, and convergence of perturbed equilibrium flows to the generalized Wardrop
equilibrium and social optimum as the noise parameter tends to infinity on arbitrary (possibly
cyclic) multigraph traffic networks for Giacomo Como and Rosario Maggistro, *Distributed Dynamic
Pricing of Multiscale Transportation Networks* (`arXiv:1902.00946v3`), under standard Lean axioms.

## Main declarations

* **Perturbed equilibrium path preference and link flow**:
  `convexOn_beckmannTerm_of_monotoneOn`, `convexOn_pathPotential_of_monotoneOn`, `perturbedEqPref`,
  `perturbedEqFlow`, `perturbedEqPref_mem_dom`, `isMinOn_perturbedEqPref`, `perturbedEqPref_unique`,
  `perturbedEqPref_mem_intDom`, `perturbedEqFlow_mem_feasibleFlows`, `perturbedEqFlow_isEqFlow`,
  `projGrad_perturbedEqPref`, `perturbedBR_perturbedEqFlow`, `eq_perturbedEqPref_iff_projGrad_eq`,
  `eq_perturbedEqPref_iff_perturbedBR_eq`.
* **Bregman dissipation, quadratic growth, and compact sublevel shrinking**:
  `bregmanDissip`, `bregmanDissip_nonneg`, `bregmanDissip_eq_zero_iff`,
  `continuousOn_bregmanDissip`, `quadratic_growth_perturbedEqPref`, `sublevelGap`,
  `sublevelGap_nonneg`, `monotone_sublevelGap`, `sub_perturbedEqPref_le_sublevelGap`,
  `norm_sub_perturbedEqPref_sq_le_sublevelGap`, `tendsto_sublevelGap_nhds_zero`,
  `tendsto_sublevelGap_nhdsGT_zero`.
* **Zero-noise convergence to generalized Wardrop equilibrium and social optimum**:
  `tendsto_perturbedEqFlow_wardropEq_of_family`, `tendsto_perturbedEqFlow_wardropEq_of_le_div`,
  `perturbedEqFlowBarrier`, `perturbedEqFlowNegEntropy`,
  `tendsto_perturbedEqFlow_barrier_wardropEq`,
  `tendsto_perturbedEqFlowBarrier_wardropEq`, `tendsto_perturbedEqFlow_negEntropy_wardropEq`,
  `tendsto_perturbedEqFlowNegEntropy_wardropEq`,
  `tendsto_perturbedEqFlow_barrier_marginalCost_socialOptimum`,
  `tendsto_perturbedEqFlowBarrier_marginalCost_socialOptimum`,
  `tendsto_perturbedEqFlow_negEntropy_marginalCost_socialOptimum`,
  `tendsto_perturbedEqFlowNegEntropy_marginalCost_socialOptimum`,
  `tendsto_perturbedEqFlow_barrier_constMarginal_socialOptimum`,
  `tendsto_perturbedEqFlowBarrier_constMarginal_socialOptimum`,
  `tendsto_perturbedEqFlow_negEntropy_constMarginal_socialOptimum`,
  `tendsto_perturbedEqFlowNegEntropy_constMarginal_socialOptimum`.

## Source correspondence

`tolls_TAC_rev_2_submitted_Arxiv.tex` (`arXiv:1902.00946v3`):
* Section IV, Eq. (49) and interior stationarity (lines 1530–1542, 1568–1571):
  `perturbedEqPref`, `perturbedEqFlow`, `perturbedEqPref_mem_intDom`, `projGrad_perturbedEqPref`,
  `perturbedBR_perturbedEqFlow`.
* Section IV, Lemma 9 (Eq. (50), lines 1554–1584), Section III (Eqs. (27), (29)), and Remark 4:
  `tendsto_perturbedEqFlow_wardropEq_of_family`, `tendsto_perturbedEqFlow_barrier_wardropEq`,
  `tendsto_perturbedEqFlow_negEntropy_wardropEq`, and marginal-cost / constant-marginal-cost limits.
* Section IV.1, Eqs. (54)–(55), and sublevel shrinking (lines 1626–1655):
  `bregmanDissip`, `bregmanDissip_nonneg`, `bregmanDissip_eq_zero_iff`,
  `quadratic_growth_perturbedEqPref`, `sublevelGap`, `tendsto_sublevelGap_nhds_zero`.

## Formalization Notes

In Lemma 9 (Section IV, lines 1566–1583), passing to the limit along a convergent
subsequence `A z^{β_k} → ŷ ∈ A \overline{\mathcal{Z}}` requires ruling out accumulation on the
capacity boundary `ŷ_i = C_i` (where `τ_i(C_i) = +∞`, even when `∫_0^{C_i} τ_i(s) ds < +∞` as in
`expFlowDensity`). Evaluating Eq. (50) against an exhaustion sequence approximating an
interior feasible preference `z_0 ∈ \mathcal{Z}` rules out `ŷ_i = C_i` unconditionally via
`tendsto_latencyReal_atTop`, ensuring `ŷ ∈ \mathcal{F}` before taking the variational-inequality
limit. For `min_e C_e ≤ λ < C^{min cut}_{o, d}`, `barrierEntropyPerturbation` supplies the
capacity-safe admissible perturbation family exhausting `\overline{\mathcal{Z}}`.
-/

public section

namespace Papers.arxiv_1902_00946

open Filter Finset Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Perturbed Equilibrium Path Preference and Link Flow -/

section PerturbedEquilibrium

variable {V : Type*}

/-- `beckmannTerm φ ωLink e` is convex on `subCapacity (linkCapacity (φ e))` when `ωLink e` is
continuous and `latencyReal (φ e) + ωLink e` is monotone. -/
theorem convexOn_beckmannTerm_of_monotoneOn {Q : V → V → Type*} {φ ωLink : Link Q → ℝ → ℝ}
    {e : Link Q} [IsFlowDensity (φ e)]
    (hcont : ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e)))) :
    ConvexOn ℝ (subCapacity (linkCapacity (φ e))) (beckmannTerm φ ωLink e) := by
  have hpos_int : ∀ u ∈ interior (subCapacity (linkCapacity (φ e))), 0 < u := fun u hu_int ↦ by
    obtain ⟨ε, _, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu_int)
    have hmem : u - ε / 2 ∈ subCapacity (linkCapacity (φ e)) := hball (by
      rw [Metric.mem_ball, Real.dist_eq]; ring_nf; rw [abs_of_neg (by linarith)]; linarith)
    linarith [(mem_subCapacity.mp hmem).1]
  refine MonotoneOn.convexOn_of_deriv (subCapacity_convex _) (continuousOn_beckmannTerm hcont)
    (fun u hu_int ↦ (hasDerivAt_beckmannTerm hcont (interior_subset hu_int)
      (hpos_int u hu_int)).differentiableAt.differentiableWithinAt) fun u₁ hu₁ u₂ hu₂ hu12 ↦ ?_
  rw [(hasDerivAt_beckmannTerm hcont (interior_subset hu₁) (hpos_int u₁ hu₁)).deriv,
    (hasDerivAt_beckmannTerm hcont (interior_subset hu₂) (hpos_int u₂ hu₂)).deriv]
  exact hmono (interior_subset hu₁) (interior_subset hu₂) hu12

/-- `pathPotential Q φ ωLink o d` is convex on `feasiblePathPrefs Q (netCap φ) o d lam` when each
link's perceived cost `latencyReal (φ e) + ωLink e` is continuous and monotone. -/
theorem convexOn_pathPotential_of_monotoneOn [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {φ ωLink : Link Q → ℝ → ℝ}
    [∀ e, IsFlowDensity (φ e)] (o d : V) (lam : ℝ)
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e)))) :
    ConvexOn ℝ (feasiblePathPrefs Q (netCap φ) o d lam) (pathPotential Q φ ωLink o d) := by
  refine ⟨convex_feasiblePathPrefs Q (netCap φ) o d lam, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  simp only [pathPotential_apply, beckmannPotential_apply, map_add, map_smul, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ ↦ (convexOn_beckmannTerm_of_monotoneOn (hcont e) (hmono e)).2
    ((mem_feasibleFlows_netCap_iff φ _).mp
      ((mem_feasiblePathPrefs_iff Q (netCap φ) o d lam z₁).mp hz₁).2 e)
    ((mem_feasibleFlows_netCap_iff φ _).mp
      ((mem_feasiblePathPrefs_iff Q (netCap φ) o d lam z₂).mp hz₂).2 e) ha hb hab

/-- Coordinatewise continuity of `decentralizedPolicy ωLink` on `feasibleFlows (netCap φ)`. -/
theorem continuousOn_decentralizedPolicy [Finite V] {Q : V → V → Type*} [∀ u v, Finite (Q u v)]
    {φ ωLink : Link Q → ℝ → ℝ}
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e)))) :
    ContinuousOn (decentralizedPolicy ωLink) (feasibleFlows (netCap φ)) := by
  let _ := Fintype.ofFinite V; let _ := fun u v ↦ Fintype.ofFinite (Q u v)
  rw [show decentralizedPolicy ωLink = (fun y ↦ WithLp.toLp 2 fun e ↦ ωLink e (y e)) from
    funext (decentralizedPolicy_def ωLink)]
  exact (PiLp.continuous_toLp 2 (fun _ : Link Q ↦ ℝ)).comp_continuousOn
    (continuousOn_pi.mpr fun e ↦ (hcont e).comp (EuclideanSpace.proj e).continuous.continuousOn
      fun y hy ↦ (mem_feasibleFlows_netCap_iff φ y).mp hy e)

private lemma inner_perceivedCost_sub_nonneg [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] {φ ωLink : Link Q → ℝ → ℝ}
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    {y₁ y₂ : EuclideanSpace ℝ (Link Q)}
    (hy₁ : y₁ ∈ feasibleFlows (netCap φ)) (hy₂ : y₂ ∈ feasibleFlows (netCap φ)) :
    0 ≤ ⟪(latencyVec φ y₁ + decentralizedPolicy ωLink y₁) -
        (latencyVec φ y₂ + decentralizedPolicy ωLink y₂), y₁ - y₂⟫ := by
  simp only [PiLp.inner_apply, PiLp.sub_apply, PiLp.add_apply, RCLike.inner_apply, conj_trivial,
    latencyVec_apply, decentralizedPolicy_apply]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  have hy₁e := (mem_feasibleFlows_netCap_iff φ y₁).mp hy₁ e
  have hy₂e := (mem_feasibleFlows_netCap_iff φ y₂).mp hy₂ e
  rcases le_total (y₂ e) (y₁ e) with hle | hle
  · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (hmono e hy₂e hy₁e hle))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
      (sub_nonpos.mpr (hmono e hy₁e hy₂e hle))

section MinimizerAPI

variable [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]

/-- Perturbed equilibrium path-preference vector minimizing `pathPotential + h.toFun` on `h.dom`
(returning `0` if no minimizer exists). -/
noncomputable def perturbedEqPref (φ ωLink : Link Q → ℝ → ℝ) {o d : V} {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    EuclideanSpace ℝ (TauCeti.SimplePath Q o d) := by
  classical
  exact if hex : ∃ z ∈ h.dom,
      IsMinOn (fun α ↦ pathPotential Q φ ωLink o d α + h.toFun α) h.dom z
    then hex.choose else 0

/-- Perturbed equilibrium link-flow vector `eqFlow Q o d (perturbedEqPref φ ωLink h)`. -/
noncomputable def perturbedEqFlow (φ ωLink : Link Q → ℝ → ℝ) {o d : V} {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) : EuclideanSpace ℝ (Link Q) :=
  eqFlow Q o d (perturbedEqPref φ ωLink h)

/-- Definitional expansion of `perturbedEqFlow`. -/
theorem perturbedEqFlow_def (φ ωLink : Link Q → ℝ → ℝ) {o d : V} {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    perturbedEqFlow φ ωLink h = eqFlow Q o d (perturbedEqPref φ ωLink h) := by rfl

/-- Coordinate evaluation of `perturbedEqFlow`. -/
theorem perturbedEqFlow_apply (φ ωLink : Link Q → ℝ → ℝ) {o d : V} {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) (e : Link Q) :
    perturbedEqFlow φ ωLink h e = eqFlow Q o d (perturbedEqPref φ ωLink h) e := by rfl

variable {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)] {o d : V} {lam : ℝ}

private lemma exists_isMinOn_pathPotential_add
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    ∃ z ∈ h.dom, IsMinOn (fun α ↦ pathPotential Q φ ωLink o d α + h.toFun α) h.dom z :=
  h.isCompact_dom.exists_isMinOn h.dom_nonempty
    (((continuousOn_pathPotential o d lam hcont).mono h.dom_subset).add h.continuousOn_toFun)

/-- Existence and uniqueness of the minimizer of `pathPotential + h.toFun` on `h.dom`. -/
theorem existsUnique_isMinOn_pathPotential_add
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    ∃! z, z ∈ h.dom ∧ IsMinOn (fun α ↦ pathPotential Q φ ωLink o d α + h.toFun α) h.dom z :=
  h.existsUnique_isMinOn_add
    ((convexOn_pathPotential_of_monotoneOn o d lam hcont hmono).subset h.dom_subset h.convex_dom)
    ((continuousOn_pathPotential o d lam hcont).mono h.dom_subset)

/-- `perturbedEqPref φ ωLink h` belongs to `h.dom`. -/
theorem perturbedEqPref_mem_dom
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) : perturbedEqPref φ ωLink h ∈ h.dom := by
  classical
  have hex := exists_isMinOn_pathPotential_add hcont h
  rw [perturbedEqPref, dite_eq_left hex]; exact hex.choose_spec.1

/-- `perturbedEqPref φ ωLink h` minimizes `pathPotential + h.toFun` on `h.dom`. -/
theorem isMinOn_perturbedEqPref
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    IsMinOn (fun α ↦ pathPotential Q φ ωLink o d α + h.toFun α) h.dom
      (perturbedEqPref φ ωLink h) := by
  classical
  have hex := exists_isMinOn_pathPotential_add hcont h
  rw [perturbedEqPref, dite_eq_left hex]; exact hex.choose_spec.2

/-- Variational optimality inequality of `perturbedEqPref φ ωLink h` on `h.dom`. -/
theorem perturbedEqPref_le (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {α : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hα : α ∈ h.dom) :
    pathPotential Q φ ωLink o d (perturbedEqPref φ ωLink h) +
        h.toFun (perturbedEqPref φ ωLink h) ≤ pathPotential Q φ ωLink o d α + h.toFun α :=
  isMinOn_perturbedEqPref hcont h hα

/-- Uniqueness of the perturbed potential minimizer `perturbedEqPref φ ωLink h` on `h.dom`. -/
theorem perturbedEqPref_unique
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ h.dom)
    (hmin : IsMinOn (fun α ↦ pathPotential Q φ ωLink o d α + h.toFun α) h.dom z) :
    z = perturbedEqPref φ ωLink h := by
  obtain ⟨_, _, huniq⟩ := existsUnique_isMinOn_pathPotential_add hcont hmono h
  exact (huniq z ⟨hz, hmin⟩).trans (huniq (perturbedEqPref φ ωLink h)
    ⟨perturbedEqPref_mem_dom hcont h, isMinOn_perturbedEqPref hcont h⟩).symm

/-- `perturbedEqPref φ ωLink h` lies in the relative interior `h.intDom`. -/
theorem perturbedEqPref_mem_intDom
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) : perturbedEqPref φ ωLink h ∈ h.intDom :=
  h.mem_intDom_of_isMinOn_add
    ((convexOn_pathPotential_of_monotoneOn o d lam hcont hmono).subset h.dom_subset h.convex_dom)
    (perturbedEqPref_mem_dom hcont h) (isMinOn_perturbedEqPref hcont h)

/-- `perturbedEqPref φ ωLink h` belongs to `openPathPrefs Q (netCap φ) o d lam`. -/
theorem perturbedEqPref_mem_openPathPrefs
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    perturbedEqPref φ ωLink h ∈ openPathPrefs Q (netCap φ) o d lam :=
  h.intDom_subset_open (perturbedEqPref_mem_intDom hcont hmono h)

/-- `perturbedEqPref φ ωLink h` belongs to `feasiblePathPrefs Q (netCap φ) o d lam`. -/
theorem perturbedEqPref_mem_feasiblePathPrefs
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    perturbedEqPref φ ωLink h ∈ feasiblePathPrefs Q (netCap φ) o d lam :=
  h.dom_subset (perturbedEqPref_mem_dom hcont h)

/-- `perturbedEqPref φ ωLink h` belongs to `pathSimplex Q o d lam`. -/
theorem perturbedEqPref_mem_pathSimplex
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    perturbedEqPref φ ωLink h ∈ pathSimplex Q o d lam :=
  h.dom_subset_pathSimplex (perturbedEqPref_mem_dom hcont h)

/-- `perturbedEqFlow φ ωLink h` is capacity-feasible (`∈ feasibleFlows (netCap φ)`). -/
theorem perturbedEqFlow_mem_feasibleFlows
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    perturbedEqFlow φ ωLink h ∈ feasibleFlows (netCap φ) :=
  ((mem_feasiblePathPrefs_iff Q (netCap φ) o d lam _).mp
    (perturbedEqPref_mem_feasiblePathPrefs hcont h)).2

variable [DecidableEq V] in
/-- `perturbedEqFlow φ ωLink h` is an `o`–`d` equilibrium flow of throughput `lam`. -/
theorem perturbedEqFlow_isEqFlow
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    IsEqFlow Q o d lam (perturbedEqFlow φ ωLink h) :=
  isEqFlow_eqFlow (perturbedEqPref_mem_pathSimplex hcont h)

/-- Projected-gradient stationarity of `perturbedEqPref φ ωLink h`. -/
theorem projGrad_perturbedEqPref [IsTrafficNetwork Q o d]
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    h.projGrad (perturbedEqPref φ ωLink h) =
      -simplexProj (TauCeti.SimplePath Q o d) (pathCost Q o d
        (latencyVec φ (perturbedEqFlow φ ωLink h) +
          decentralizedPolicy ωLink (perturbedEqFlow φ ωLink h))) := by
  have hz_int := perturbedEqPref_mem_intDom hcont hmono h
  exact h.projGrad_eq_neg_of_isMinOn_add_of_hasFDerivAt hz_int (isMinOn_perturbedEqPref hcont h)
    ((hasFDerivAt_pathPotential hcont (h.intDom_subset_open hz_int)).congr_fderiv
      (by ext v; simp [perturbedEqFlow_def]))

/-- Perturbed best-response fixed-point identity at `perturbedEqFlow φ ωLink h`. -/
theorem perturbedBR_perturbedEqFlow [IsTrafficNetwork Q o d]
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    perturbedBR h (latencyVec φ (perturbedEqFlow φ ωLink h))
        (decentralizedPolicy ωLink (perturbedEqFlow φ ωLink h)) =
      perturbedEqPref φ ωLink h :=
  ((eq_perturbedBR_iff_projGrad_eq h _ _ (perturbedEqPref_mem_intDom hcont hmono h)).mpr
    (projGrad_perturbedEqPref hcont hmono h)).symm

/-- On `h.intDom`, projected-gradient stationarity uniquely characterizes `perturbedEqPref`. -/
theorem eq_perturbedEqPref_iff_projGrad_eq [IsTrafficNetwork Q o d]
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ h.intDom) :
    z = perturbedEqPref φ ωLink h ↔
      h.projGrad z = -simplexProj (TauCeti.SimplePath Q o d) (pathCost Q o d
        (latencyVec φ (eqFlow Q o d z) + decentralizedPolicy ωLink (eqFlow Q o d z))) := by
  refine ⟨by rintro rfl; exact projGrad_perturbedEqPref hcont hmono h, fun hgrad ↦ ?_⟩
  let zStar := perturbedEqPref φ ωLink h
  have hsum : ∑ γ, z γ = ∑ γ, zStar γ :=
    ((mem_pathSimplex_iff Q o d lam z).mp (h.dom_subset_pathSimplex (h.intDom_subset_dom hz))).2
      |>.trans ((mem_pathSimplex_iff Q o d lam zStar).mp
        (perturbedEqPref_mem_pathSimplex hcont h)).2.symm
  have hgradStar : h.projGrad zStar =
      -simplexProj (TauCeti.SimplePath Q o d) (pathCost Q o d
        (latencyVec φ (eqFlow Q o d zStar) + decentralizedPolicy ωLink (eqFlow Q o d zStar))) := by
    simpa only [zStar, perturbedEqFlow_def] using projGrad_perturbedEqPref hcont hmono h
  have hdiff : h.projGrad z - h.projGrad zStar =
      -simplexProj (TauCeti.SimplePath Q o d) (pathCost Q o d
        ((latencyVec φ (eqFlow Q o d z) + decentralizedPolicy ωLink (eqFlow Q o d z)) -
          (latencyVec φ (eqFlow Q o d zStar) +
            decentralizedPolicy ωLink (eqFlow Q o d zStar)))) := by
    rw [hgrad, hgradStar, map_sub, map_sub, neg_sub_neg, neg_sub]
  have hnonpos : ⟪h.projGrad z - h.projGrad zStar, z - zStar⟫ ≤ 0 := by
    rw [hdiff, inner_neg_left, inner_simplexProj_eq_inner_of_sum_eq _ _ z zStar hsum,
      inner_pathCost_left, map_sub]
    exact neg_nonpos.mpr (inner_perceivedCost_sub_nonneg hmono
      (((mem_feasiblePathPrefs_iff Q (netCap φ) o d lam z).mp
        (h.dom_subset (h.intDom_subset_dom hz))).2) (perturbedEqFlow_mem_feasibleFlows hcont h))
  have hsq : ‖z - zStar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right
    ((h.strongMono_projGrad z hz zStar (perturbedEqPref_mem_intDom hcont hmono h)).trans hnonpos)
    h.strongConvex_pos
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- On `h.intDom`, perturbed best-response fixed points coincide with `perturbedEqPref`. -/
theorem eq_perturbedEqPref_iff_perturbedBR_eq [IsTrafficNetwork Q o d]
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ h.intDom) :
    z = perturbedEqPref φ ωLink h ↔
      perturbedBR h (latencyVec φ (eqFlow Q o d z))
        (decentralizedPolicy ωLink (eqFlow Q o d z)) = z := by
  rw [eq_perturbedEqPref_iff_projGrad_eq hcont hmono h hz,
    ← eq_perturbedBR_iff_projGrad_eq h _ _ hz, eq_comm]

end MinimizerAPI

/-! ### 2. Bregman Dissipation, Quadratic Growth, and Compact Sublevel Shrinking -/

section BregmanAndQuadraticGrowth

variable [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]

/-- Symmetrized Bregman dissipation `⟪h.projGrad F(z) - h.projGrad z, F(z) - z⟫` at `z`. -/
noncomputable def bregmanDissip (φ ωLink : Link Q → ℝ → ℝ) {o d : V} {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) : ℝ :=
  let yz := eqFlow Q o d z
  let Fz := perturbedBR h (latencyVec φ yz) (decentralizedPolicy ωLink yz)
  ⟪h.projGrad Fz - h.projGrad z, Fz - z⟫

/-- Pointwise evaluation formula for `bregmanDissip`. -/
theorem bregmanDissip_apply (φ ωLink : Link Q → ℝ → ℝ) {o d : V} {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    bregmanDissip φ ωLink h z =
      ⟪h.projGrad (perturbedBR h (latencyVec φ (eqFlow Q o d z))
          (decentralizedPolicy ωLink (eqFlow Q o d z))) - h.projGrad z,
        perturbedBR h (latencyVec φ (eqFlow Q o d z))
          (decentralizedPolicy ωLink (eqFlow Q o d z)) - z⟫ := by rfl

/-- Equilibrium best-response directional pairing equals `-bregmanDissip φ ωLink h z`. -/
theorem inner_psi_perturbedBR_sub_eq_neg_bregmanDissip (φ ωLink : Link Q → ℝ → ℝ)
    {o d : V} {lam : ℝ} (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    ⟪simplexProj (TauCeti.SimplePath Q o d) (pathCost Q o d
        (latencyVec φ (eqFlow Q o d z) + decentralizedPolicy ωLink (eqFlow Q o d z))) +
        h.projGrad z,
      perturbedBR h (latencyVec φ (eqFlow Q o d z))
          (decentralizedPolicy ωLink (eqFlow Q o d z)) - z⟫ = -bregmanDissip φ ωLink h z :=
  inner_add_projGrad_perturbedBR_sub h _ _ z

/-- Strong-monotonicity lower bound on `bregmanDissip φ ωLink h z` for `z ∈ h.intDom`. -/
theorem bregmanDissip_ge_norm_sq (φ ωLink : Link Q → ℝ → ℝ) {o d : V} {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ h.intDom) :
    h.strongConvexModulus * ‖perturbedBR h (latencyVec φ (eqFlow Q o d z))
        (decentralizedPolicy ωLink (eqFlow Q o d z)) - z‖ ^ 2 ≤ bregmanDissip φ ωLink h z :=
  h.strongMono_projGrad _ (perturbedBR_mem_intDom h _ _) z hz

/-- `bregmanDissip φ ωLink h z` is nonnegative for every `z ∈ h.intDom`. -/
theorem bregmanDissip_nonneg (φ ωLink : Link Q → ℝ → ℝ) {o d : V} {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ h.intDom) :
    0 ≤ bregmanDissip φ ωLink h z :=
  h.inner_projGrad_sub_nonneg (perturbedBR_mem_intDom h _ _) hz

variable {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)] {o d : V} {lam : ℝ}

/-- On `h.intDom`, `bregmanDissip φ ωLink h z` vanishes iff `z = perturbedEqPref φ ωLink h`. -/
theorem bregmanDissip_eq_zero_iff [IsTrafficNetwork Q o d]
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ h.intDom) :
    bregmanDissip φ ωLink h z = 0 ↔ z = perturbedEqPref φ ωLink h := by
  rw [bregmanDissip_apply, h.inner_projGrad_sub_eq_zero_iff (perturbedBR_mem_intDom h _ _) hz,
    ← eq_perturbedEqPref_iff_perturbedBR_eq hcont hmono h hz, eq_comm]

@[simp]
theorem bregmanDissip_perturbedEqPref [IsTrafficNetwork Q o d]
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    bregmanDissip φ ωLink h (perturbedEqPref φ ωLink h) = 0 :=
  (bregmanDissip_eq_zero_iff hcont hmono h (perturbedEqPref_mem_intDom hcont hmono h)).mpr rfl

/-- `bregmanDissip φ ωLink h` is continuous on `h.intDom`. -/
theorem continuousOn_bregmanDissip
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    ContinuousOn (bregmanDissip φ ωLink h) h.intDom := by
  have hm : Set.MapsTo (eqFlow Q o d) h.intDom (feasibleFlows (netCap φ)) := fun z hz ↦
    ((mem_feasiblePathPrefs_iff Q (netCap φ) o d lam z).mp
      (h.dom_subset (h.intDom_subset_dom hz))).2
  have hF : ContinuousOn (fun z ↦ perturbedBR h (latencyVec φ (eqFlow Q o d z))
      (decentralizedPolicy ωLink (eqFlow Q o d z))) h.intDom :=
    (continuous_perturbedBR h).comp_continuousOn
      (((continuousOn_latencyVec φ).comp (eqFlow Q o d).continuous.continuousOn hm).prodMk
        ((continuousOn_decentralizedPolicy hcont).comp (eqFlow Q o d).continuous.continuousOn hm))
  exact ContinuousOn.inner
    ((h.continuousOn_projGrad.comp hF fun _ _ ↦ perturbedBR_mem_intDom h _ _).sub
      h.continuousOn_projGrad) (hF.sub continuousOn_id)

/-- **Quadratic growth of `pathPotential + h.toFun` around `perturbedEqPref`** on `h.dom`. -/
theorem quadratic_growth_perturbedEqPref [IsTrafficNetwork Q o d]
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ h.dom) :
    (h.strongConvexModulus / 2) * ‖z - perturbedEqPref φ ωLink h‖ ^ 2 ≤
      (pathPotential Q φ ωLink o d z + h.toFun z) -
        (pathPotential Q φ ωLink o d (perturbedEqPref φ ωLink h) +
          h.toFun (perturbedEqPref φ ωLink h)) := by
  let zStar := perturbedEqPref φ ωLink h
  have hzStar_int : zStar ∈ h.intDom := perturbedEqPref_mem_intDom hcont hmono h
  have hzStar_dom : zStar ∈ h.dom := h.intDom_subset_dom hzStar_int
  let w : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d) := fun s ↦ (1 - s) • zStar + s • z
  have hw_cont : Continuous w :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hw_dom : ∀ s ∈ Set.Icc (0 : ℝ) 1, w s ∈ h.dom := fun s hs ↦
    h.convex_dom hzStar_dom hz (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hw_int : ∀ s ∈ Set.Ioo (0 : ℝ) 1, w s ∈ h.intDom := fun s hs ↦ by
    have heq : w s = (1 - (1 - s)) • z + (1 - s) • zStar := by
      ext γ; simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    exact heq ▸ h.segment_mem_intDom z hz zStar hzStar_int (1 - s)
      ⟨sub_pos.mpr hs.2, sub_lt_self 1 hs.1⟩
  let f : ℝ → ℝ := fun s ↦ (pathPotential Q φ ωLink o d (w s) + h.toFun (w s)) -
    (h.strongConvexModulus / 2) * s ^ 2 * ‖z - zStar‖ ^ 2
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    ((((continuousOn_pathPotential o d lam hcont).mono h.dom_subset).comp
      hw_cont.continuousOn hw_dom).add (h.continuousOn_toFun.comp hw_cont.continuousOn hw_dom)).sub
      (by fun_prop : Continuous fun s : ℝ ↦
        (h.strongConvexModulus / 2) * s ^ 2 * ‖z - zStar‖ ^ 2).continuousOn
  have hf_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f
      ((⟪pathCost Q o d (latencyVec φ (eqFlow Q o d (w s)) +
             decentralizedPolicy ωLink (eqFlow Q o d (w s))), z - zStar⟫ +
           ⟪h.projGrad (w s), z - zStar⟫) -
         h.strongConvexModulus * s * ‖z - zStar‖ ^ 2) s := fun s hs ↦ by
    have hw_deriv : HasDerivAt w (z - zStar) s := by
      have hd := (((hasDerivAt_id' s).smul_const (z - zStar)).const_add zStar).congr_deriv
        (one_smul ℝ (z - zStar))
      refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
      ext γ; simp only [w, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hw_nhds : ∀ᶠ q in 𝓝 s, w q ∈ h.dom := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with q hq; exact h.intDom_subset_dom (hw_int q hq)
    have hdq : HasDerivAt (fun q : ℝ ↦ (h.strongConvexModulus / 2) * q ^ 2 * ‖z - zStar‖ ^ 2)
        (h.strongConvexModulus * s * ‖z - zStar‖ ^ 2) s :=
      ((((hasDerivAt_pow 2 s).congr_deriv (by ring : (2 : ℝ) * s ^ (2 - 1) = 2 * s)).const_mul
        (h.strongConvexModulus / 2)).mul_const (‖z - zStar‖ ^ 2)).congr_deriv (by ring)
    exact ((hasDerivAt_comp_pathPotential hcont (h.intDom_subset_open (hw_int s hs)) hw_deriv).add
      (h.hasDerivAt_comp (hw_int s hs) hw_nhds hw_deriv)).sub hdq
  obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope f zero_lt_one hf_cont
    fun q hq ↦ (hf_deriv q hq).differentiableAt.differentiableWithinAt
  rw [(hf_deriv s hs).deriv, sub_zero, div_one] at hslope
  have hw_sub : w s - zStar = s • (z - zStar) := by
    ext γ; simp only [w, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hsum : ∑ γ, z γ = ∑ γ, zStar γ :=
    ((mem_pathSimplex_iff Q o d lam z).mp (h.dom_subset_pathSimplex hz)).2.trans
      ((mem_pathSimplex_iff Q o d lam zStar).mp (h.dom_subset_pathSimplex hzStar_dom)).2.symm
  have hgradStar : h.projGrad zStar =
      -simplexProj (TauCeti.SimplePath Q o d) (pathCost Q o d
        (latencyVec φ (eqFlow Q o d zStar) + decentralizedPolicy ωLink (eqFlow Q o d zStar))) := by
    simpa only [zStar, perturbedEqFlow_def] using projGrad_perturbedEqPref hcont hmono h
  have hzero_star : ⟪pathCost Q o d (latencyVec φ (eqFlow Q o d zStar) +
      decentralizedPolicy ωLink (eqFlow Q o d zStar)) + h.projGrad zStar, z - zStar⟫ = 0 := by
    rw [inner_add_left, hgradStar, inner_neg_left,
      inner_simplexProj_eq_inner_of_sum_eq _ _ z zStar hsum, add_neg_cancel]
  have hcost_nn : 0 ≤ ⟪pathCost Q o d
      ((latencyVec φ (eqFlow Q o d (w s)) + decentralizedPolicy ωLink (eqFlow Q o d (w s))) -
        (latencyVec φ (eqFlow Q o d zStar) + decentralizedPolicy ωLink (eqFlow Q o d zStar))),
      w s - zStar⟫ := by
    rw [inner_pathCost_left, map_sub]
    exact inner_perceivedCost_sub_nonneg hmono
      (((mem_feasiblePathPrefs_iff Q (netCap φ) o d lam (w s)).mp
        (h.dom_subset (h.intDom_subset_dom (hw_int s hs)))).2)
      (perturbedEqFlow_mem_feasibleFlows hcont h)
  have hstrong := h.strongMono_projGrad (w s) (hw_int s hs) zStar hzStar_int
  have hnorm_ws : h.strongConvexModulus * ‖w s - zStar‖ ^ 2 =
      s * (h.strongConvexModulus * s * ‖z - zStar‖ ^ 2) := by
    rw [hw_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [hnorm_ws] at hstrong
  have hmul : s * (h.strongConvexModulus * s * ‖z - zStar‖ ^ 2) ≤
      s * (⟪pathCost Q o d (latencyVec φ (eqFlow Q o d (w s)) +
          decentralizedPolicy ωLink (eqFlow Q o d (w s))), z - zStar⟫ +
        ⟪h.projGrad (w s), z - zStar⟫) := by
    have hsplit : s * (⟪pathCost Q o d (latencyVec φ (eqFlow Q o d (w s)) +
            decentralizedPolicy ωLink (eqFlow Q o d (w s))), z - zStar⟫ +
          ⟪h.projGrad (w s), z - zStar⟫) =
        ⟪pathCost Q o d ((latencyVec φ (eqFlow Q o d (w s)) +
              decentralizedPolicy ωLink (eqFlow Q o d (w s))) -
            (latencyVec φ (eqFlow Q o d zStar) + decentralizedPolicy ωLink (eqFlow Q o d zStar))),
          w s - zStar⟫ + ⟪h.projGrad (w s) - h.projGrad zStar, w s - zStar⟫ := by
      rw [hw_sub, real_inner_smul_right, real_inner_smul_right, ← mul_add]; congr 1
      calc _ = ⟪pathCost Q o d (latencyVec φ (eqFlow Q o d (w s)) +
                decentralizedPolicy ωLink (eqFlow Q o d (w s))) + h.projGrad (w s), z - zStar⟫ -
            ⟪pathCost Q o d (latencyVec φ (eqFlow Q o d zStar) +
                decentralizedPolicy ωLink (eqFlow Q o d zStar)) + h.projGrad zStar,
              z - zStar⟫ := by rw [hzero_star, sub_zero, inner_add_left]
        _ = _ := by rw [← inner_sub_left, add_sub_add_comm, map_sub, inner_add_left]
    rw [hsplit]; linarith
  have hf01 : f 0 ≤ f 1 := by linarith [le_of_mul_le_mul_left hmul hs.1]
  dsimp only [f] at hf01
  rw [show w 0 = zStar by simp [w], show w 1 = z by simp [w]] at hf01
  change (h.strongConvexModulus / 2) * ‖z - zStar‖ ^ 2 ≤
    (pathPotential Q φ ωLink o d z + h.toFun z) -
      (pathPotential Q φ ωLink o d zStar + h.toFun zStar)
  linarith

/-- Interior-domain specialization of `quadratic_growth_perturbedEqPref` for `z ∈ h.intDom`. -/
theorem quadratic_growth_perturbedEqPref_of_mem_intDom [IsTrafficNetwork Q o d]
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ h.intDom) :
    (h.strongConvexModulus / 2) * ‖z - perturbedEqPref φ ωLink h‖ ^ 2 ≤
      (pathPotential Q φ ωLink o d z + h.toFun z) -
        (pathPotential Q φ ωLink o d (perturbedEqPref φ ωLink h) +
          h.toFun (perturbedEqPref φ ωLink h)) :=
  quadratic_growth_perturbedEqPref hcont hmono h (h.intDom_subset_dom hz)

/-- Supremum of the perturbed-potential optimality gap over `{z ∈ K₁ | bregmanDissip ≤ r}`
(clamped below at `0`). -/
noncomputable def sublevelGap (φ ωLink : Link Q → ℝ → ℝ) {o d : V} {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    (K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))) (r : ℝ) : ℝ :=
  sSup (insert 0 ((fun z ↦ (pathPotential Q φ ωLink o d z + h.toFun z) -
    (pathPotential Q φ ωLink o d (perturbedEqPref φ ωLink h) +
      h.toFun (perturbedEqPref φ ωLink h))) '' {z ∈ K₁ | bregmanDissip φ ωLink h z ≤ r}))

/-- Definitional expansion of `sublevelGap`. -/
theorem sublevelGap_def (φ ωLink : Link Q → ℝ → ℝ) {o d : V} {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    (K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))) (r : ℝ) :
    sublevelGap φ ωLink h K₁ r = sSup (insert 0
      ((fun z ↦ (pathPotential Q φ ωLink o d z + h.toFun z) -
        (pathPotential Q φ ωLink o d (perturbedEqPref φ ωLink h) +
          h.toFun (perturbedEqPref φ ωLink h))) ''
        {z ∈ K₁ | bregmanDissip φ ωLink h z ≤ r})) := by rfl

private lemma bddAbove_sublevelGap_set
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))}
    (hK₁ : IsCompact K₁) (hK₁_sub : K₁ ⊆ h.dom) (r : ℝ) :
    BddAbove (insert 0 ((fun z ↦ (pathPotential Q φ ωLink o d z + h.toFun z) -
      (pathPotential Q φ ωLink o d (perturbedEqPref φ ωLink h) +
        h.toFun (perturbedEqPref φ ωLink h))) '' {z ∈ K₁ | bregmanDissip φ ωLink h z ≤ r})) :=
  BddAbove.insert 0 ((hK₁.image_of_continuousOn
    (((((continuousOn_pathPotential o d lam hcont).mono h.dom_subset).add
      h.continuousOn_toFun).sub continuousOn_const).mono hK₁_sub)).bddAbove.mono
    (Set.image_mono fun _ hz ↦ hz.1))

/-- For any compact `K₁ ⊆ h.intDom` and `r : ℝ`, `0 ≤ sublevelGap φ ωLink h K₁ r`. -/
theorem sublevelGap_nonneg
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))}
    (hK₁ : IsCompact K₁) (hK₁_sub : K₁ ⊆ h.intDom) (r : ℝ) :
    0 ≤ sublevelGap φ ωLink h K₁ r :=
  le_csSup (bddAbove_sublevelGap_set hcont h hK₁ (hK₁_sub.trans h.intDom_subset_dom) r)
    (Set.mem_insert 0 _)

/-- `sublevelGap φ ωLink h K₁` is monotone on `ℝ` for every compact `K₁ ⊆ h.intDom`. -/
theorem monotone_sublevelGap
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))}
    (hK₁ : IsCompact K₁) (hK₁_sub : K₁ ⊆ h.intDom) : Monotone (sublevelGap φ ωLink h K₁) :=
  fun _ r₂ hr ↦ csSup_le_csSup
    (bddAbove_sublevelGap_set hcont h hK₁ (hK₁_sub.trans h.intDom_subset_dom) r₂)
    (Set.insert_nonempty 0 _) (Set.insert_subset_insert (Set.image_mono fun _ hz ↦
      ⟨hz.1, hz.2.trans hr⟩))

/-- Pointwise optimality-gap upper bound by `sublevelGap φ ωLink h K₁ r`. -/
theorem sub_perturbedEqPref_le_sublevelGap
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))}
    (hK₁ : IsCompact K₁) (hK₁_sub : K₁ ⊆ h.intDom) {r : ℝ}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ K₁)
    (hr : bregmanDissip φ ωLink h z ≤ r) :
    (pathPotential Q φ ωLink o d z + h.toFun z) -
        (pathPotential Q φ ωLink o d (perturbedEqPref φ ωLink h) +
          h.toFun (perturbedEqPref φ ωLink h)) ≤ sublevelGap φ ωLink h K₁ r :=
  le_csSup (bddAbove_sublevelGap_set hcont h hK₁ (hK₁_sub.trans h.intDom_subset_dom) r)
    (Set.mem_insert_of_mem 0 ⟨z, ⟨hz, hr⟩, rfl⟩)

/-- Quadratic norm-squared bound by `sublevelGap φ ωLink h K₁ r` on `{z ∈ K₁ | bregmanDissip ≤ r}`.
-/
theorem norm_sub_perturbedEqPref_sq_le_sublevelGap [IsTrafficNetwork Q o d]
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))}
    (hK₁ : IsCompact K₁) (hK₁_sub : K₁ ⊆ h.intDom) {r : ℝ}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ K₁)
    (hr : bregmanDissip φ ωLink h z ≤ r) :
    (h.strongConvexModulus / 2) * ‖z - perturbedEqPref φ ωLink h‖ ^ 2 ≤
      sublevelGap φ ωLink h K₁ r :=
  (quadratic_growth_perturbedEqPref_of_mem_intDom hcont hmono h (hK₁_sub hz)).trans
    (sub_perturbedEqPref_le_sublevelGap hcont h hK₁ hK₁_sub hz hr)

/-- For all `r ≤ 0`, `sublevelGap φ ωLink h K₁ r = 0`. -/
theorem sublevelGap_eq_zero_of_nonpos [IsTrafficNetwork Q o d]
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))}
    (hK₁ : IsCompact K₁) (hK₁_sub : K₁ ⊆ h.intDom) {r : ℝ} (hr : r ≤ 0) :
    sublevelGap φ ωLink h K₁ r = 0 := by
  refine le_antisymm (csSup_le (Set.insert_nonempty 0 _) ?_)
    (sublevelGap_nonneg hcont h hK₁ hK₁_sub r)
  rintro x (rfl | ⟨z, ⟨hzK, hzr⟩, rfl⟩)
  · exact le_rfl
  · have hz0 := le_antisymm (hzr.trans hr) (bregmanDissip_nonneg φ ωLink h (hK₁_sub hzK))
    dsimp only; rw [(bregmanDissip_eq_zero_iff hcont hmono h (hK₁_sub hzK)).mp hz0, sub_self]

@[simp]
theorem sublevelGap_zero [IsTrafficNetwork Q o d]
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))}
    (hK₁ : IsCompact K₁) (hK₁_sub : K₁ ⊆ h.intDom) : sublevelGap φ ωLink h K₁ 0 = 0 :=
  sublevelGap_eq_zero_of_nonpos hcont hmono h hK₁ hK₁_sub le_rfl

/-- As `r → 0`, `sublevelGap φ ωLink h K₁ r → 0` on any compact subset `K₁ ⊆ h.intDom`. -/
theorem tendsto_sublevelGap_nhds_zero [IsTrafficNetwork Q o d]
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))}
    (hK₁ : IsCompact K₁) (hK₁_sub : K₁ ⊆ h.intDom) :
    Filter.Tendsto (sublevelGap φ ωLink h K₁) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds_nhds]; intro ε hε
  suffices hex : ∃ n : ℕ, sublevelGap φ ωLink h K₁ ((n : ℝ) + 1)⁻¹ ≤ ε / 2 by
    obtain ⟨n, hn⟩ := hex
    refine ⟨((n : ℝ) + 1)⁻¹, by positivity, fun r hr ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hr ⊢
    rw [abs_of_nonneg (sublevelGap_nonneg hcont h hK₁ hK₁_sub r)]
    linarith [(monotone_sublevelGap hcont h hK₁ hK₁_sub ((le_abs_self r).trans hr.le)).trans hn]
  by_contra hnot; push Not at hnot
  let gap : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) → ℝ := fun z ↦
    (pathPotential Q φ ωLink o d z + h.toFun z) -
      (pathPotential Q φ ωLink o d (perturbedEqPref φ ωLink h) +
        h.toFun (perturbedEqPref φ ωLink h))
  have hex_seq : ∀ n : ℕ, ∃ z ∈ K₁,
      bregmanDissip φ ωLink h z ≤ ((n : ℝ) + 1)⁻¹ ∧ ε / 2 < gap z := fun n ↦ by
    obtain ⟨x, rfl | ⟨z, ⟨hzK, hzr⟩, rfl⟩, hx_gt⟩ :=
      exists_lt_of_lt_csSup (Set.insert_nonempty 0 _) (hnot n)
    · linarith
    · exact ⟨z, hzK, hzr, hx_gt⟩
  choose zseq hzK hzr hgap_gt using hex_seq
  obtain ⟨zLim, hzLim_K, ns, hns_mono, hns_tend⟩ := hK₁.tendsto_subseq hzK
  have hns_inv : Filter.Tendsto (fun k : ℕ ↦ ((ns k : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop.comp hns_mono.tendsto_atTop))
  have hdissip_tend :=
    ((continuousOn_bregmanDissip hcont h).continuousWithinAt (hK₁_sub hzLim_K)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hns_tend,
        Filter.Eventually.of_forall fun k ↦ hK₁_sub (hzK (ns k))⟩)
  have hzLim_eq : zLim = perturbedEqPref φ ωLink h :=
    (bregmanDissip_eq_zero_iff hcont hmono h (hK₁_sub hzLim_K)).mp
      (le_antisymm (le_of_tendsto_of_tendsto' hdissip_tend hns_inv fun k ↦ hzr (ns k))
        (bregmanDissip_nonneg φ ωLink h (hK₁_sub hzLim_K)))
  have hgap_cont : ContinuousOn gap h.dom :=
    (((continuousOn_pathPotential o d lam hcont).mono h.dom_subset).add h.continuousOn_toFun).sub
      continuousOn_const
  have hgap_tend : Filter.Tendsto (fun k ↦ gap (zseq (ns k))) Filter.atTop (𝓝 (gap zLim)) :=
    (hgap_cont.continuousWithinAt (h.intDom_subset_dom (hK₁_sub hzLim_K))).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hns_tend,
        Filter.Eventually.of_forall fun k ↦ h.intDom_subset_dom (hK₁_sub (hzK (ns k)))⟩)
  rw [show gap zLim = 0 by simp [gap, hzLim_eq]] at hgap_tend
  linarith [ge_of_tendsto' hgap_tend fun k ↦ (hgap_gt (ns k)).le]

/-- Right-hand limit specialization `Tendsto (sublevelGap φ ωLink h K₁) (𝓝[>] 0) (𝓝 0)`. -/
theorem tendsto_sublevelGap_nhdsGT_zero [IsTrafficNetwork Q o d]
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))}
    (hK₁ : IsCompact K₁) (hK₁_sub : K₁ ⊆ h.intDom) :
    Filter.Tendsto (sublevelGap φ ωLink h K₁) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_sublevelGap_nhds_zero hcont hmono h hK₁ hK₁_sub).mono_left nhdsWithin_le_nhds

end BregmanAndQuadraticGrowth

/-! ### 3. Vanishing-Perturbation Convergence to Wardrop Equilibrium and Social Optimum -/

section ZeroNoiseNoDecidable

variable [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]

/-- At zero throughput `lam = 0`, `0` is the unique generalized Wardrop equilibrium. -/
theorem wardropEq_zero_lam (φ ωLink : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] (o d : V) :
    wardropEq Q φ ωLink o d 0 = 0 := by
  classical
  have h0S : (0 : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) ∈ pathSimplex Q o d 0 :=
    (mem_pathSimplex_iff Q o d 0 0).mpr ⟨fun _ ↦ le_rfl, by simp⟩
  have hex : ∃ y, IsGenWardropEq φ (decentralizedPolicy ωLink) o d 0 y :=
    ⟨0, (isGenWardropEq_iff φ _ o d 0 0).mpr ⟨zero_mem_feasibleFlows (netCap_pos φ), 0, h0S,
      by simp, fun _ hγ ↦ by simp at hγ⟩⟩
  rw [wardropEq_def, dite_eq_left hex]
  obtain ⟨_, z, hz, hyeq, -⟩ := (isGenWardropEq_iff φ _ o d 0 hex.choose).mp hex.choose_spec
  have hz0 : z = 0 := by
    ext γ; exact le_antisymm (coord_le_of_mem_pathSimplex hz γ)
      (((mem_pathSimplex_iff Q o d 0 z).mp hz).1 γ)
  simp [hyeq, hz0]

/-- Totalized negative-entropy (logit) perturbed equilibrium link flow on `pathSimplex`. -/
noncomputable def perturbedEqFlowNegEntropy (φ ωLink : Link Q → ℝ → ℝ)
    (o d : V) [IsTrafficNetwork Q o d] (lam β : ℝ) : EuclideanSpace ℝ (Link Q) := by
  classical
  exact if h : 0 < lam ∧ 0 < β ∧ (∀ e, ENNReal.ofReal lam < netCap φ e) then
    perturbedEqFlow φ ωLink (negEntropyPerturbation o d h.1 h.2.1 h.2.2)
  else 0

/-- Evaluation of `perturbedEqFlowNegEntropy` for `0 < lam`, `0 < β`, and sub-capacity `lam`. -/
theorem perturbedEqFlowNegEntropy_of_pos {φ ωLink : Link Q → ℝ → ℝ}
    {o d : V} [IsTrafficNetwork Q o d] {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (hC : ∀ e, ENNReal.ofReal lam < netCap φ e) :
    perturbedEqFlowNegEntropy φ ωLink o d lam β =
      perturbedEqFlow φ ωLink (negEntropyPerturbation o d hlam hβ hC) := by
  classical
  rw [perturbedEqFlowNegEntropy, dite_eq_left ⟨hlam, hβ, hC⟩]

@[simp]
theorem perturbedEqFlowNegEntropy_zero_lam (φ ωLink : Link Q → ℝ → ℝ)
    (o d : V) [IsTrafficNetwork Q o d] (β : ℝ) :
    perturbedEqFlowNegEntropy φ ωLink o d 0 β = 0 := by
  classical
  simp [perturbedEqFlowNegEntropy]

end ZeroNoiseNoDecidable

section ZeroNoiseCutHelpers

variable [Fintype V] [DecidableEq V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]

private lemma ofReal_lt_minCutCapacity_of_lt_netCap {φ : Link Q → ℝ → ℝ}
    [∀ e, IsFlowDensity (φ e)] (o d : V) [IsTrafficNetwork Q o d] {lam : ℝ}
    (hlam : 0 ≤ lam) (hC : ∀ e, ENNReal.ofReal lam < netCap φ e) :
    ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d := by
  classical
  refine (nonempty_feasiblePathPrefs_iff_lt_minCutCapacity hlam (netCap_pos φ)).mp ?_
  rw [(feasiblePathPrefs_eq_pathSimplex_iff (netCap φ) o d hlam).mpr hC]
  exact nonempty_pathSimplex o d hlam

private lemma constMarginalTollLink_props (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)]
    {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ} (hlam : 0 ≤ lam)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d) :
    (∀ e, ContinuousOn (constMarginalTollLink Q φ o d lam e)
      (subCapacity (linkCapacity (φ e)))) ∧
    (∀ e, ∀ s ∈ subCapacity (linkCapacity (φ e)), 0 ≤ constMarginalTollLink Q φ o d lam e s) ∧
    (∀ e, StrictMonoOn (fun s ↦ latencyReal (φ e) s + constMarginalTollLink Q φ o d lam e s)
      (subCapacity (linkCapacity (φ e)))) := by
  have hy_sub : ∀ e, socialOptimum Q φ o d lam e ∈ subCapacity (linkCapacity (φ e)) :=
    (mem_feasibleFlows_netCap_iff φ _).mp (socialOptimum_mem_feasibleFlows φ hlam hlt)
  have heq : ∀ e, constMarginalTollLink Q φ o d lam e =
      fun _ ↦ marginalCostTollLink (φ e) (socialOptimum Q φ o d lam e) :=
    fun e ↦ funext (constMarginalTollLink_apply Q φ o d lam e)
  refine ⟨fun e ↦ by rw [heq e]; exact continuousOn_const,
    fun e s _ ↦ by rw [constMarginalTollLink_apply]; exact marginalCostTollLink_nonneg (hy_sub e),
    fun e ↦ by rw [heq e]; exact strictMonoOn_latencyReal_add monotoneOn_const⟩

end ZeroNoiseCutHelpers

section ZeroNoiseMaster

variable [Fintype V] [DecidableEq V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
  [∀ u v, DecidableEq (Q u v)]

/-- **Lemma 9 (label: `Dim1parteTeorema`, general vanishing-perturbation convergence to the
generalized Wardrop equilibrium)** on arbitrary (possibly cyclic) multigraph traffic networks. -/
theorem tendsto_perturbedEqFlow_wardropEq_of_family {φ ωLink : Link Q → ℝ → ℝ}
    [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hlam : 0 < lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d)
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hnonneg : ∀ e, ∀ s ∈ subCapacity (linkCapacity (φ e)), 0 ≤ ωLink e s)
    (hstrict : ∀ e, StrictMonoOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (hFam : ∀ β : ℝ, 0 < β → AdmissiblePerturbation Q (netCap φ) o d lam)
    (hvanish : Filter.Tendsto (fun β : ℝ ↦ if hβ : 0 < β then
        sSup (insert 0 ((fun z ↦ |(hFam β hβ).toFun z|) '' (hFam β hβ).dom)) else 0)
      Filter.atTop (𝓝 0))
    (hexhaust : ∀ z ∈ feasiblePathPrefs Q (netCap φ) o d lam,
      ∃ z_approx : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d),
        (∀ β (hβ : 0 < β), z_approx β ∈ (hFam β hβ).dom) ∧
          Filter.Tendsto z_approx Filter.atTop (𝓝 z)) :
    Filter.Tendsto
      (fun β : ℝ ↦ if hβ : 0 < β then perturbedEqFlow φ ωLink (hFam β hβ) else 0)
      Filter.atTop (𝓝 (wardropEq Q φ ωLink o d lam)) := by
  classical
  have hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))) := fun e ↦ (hstrict e).monotoneOn
  let supNorm : ℝ → ℝ := fun β ↦ if hβ : 0 < β then
    sSup (insert 0 ((fun z ↦ |(hFam β hβ).toFun z|) '' (hFam β hβ).dom)) else 0
  change Filter.Tendsto supNorm Filter.atTop (𝓝 0) at hvanish
  have hsup_ge : ∀ {β : ℝ} (hβ : 0 < β) {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)},
      z ∈ (hFam β hβ).dom → |(hFam β hβ).toFun z| ≤ supNorm β := fun {β} hβ {z} hz ↦ by
    dsimp only [supNorm]; rw [dite_eq_left hβ]
    exact le_csSup (BddAbove.insert 0 (((hFam β hβ).isCompact_dom.image_of_continuousOn
      (continuous_abs.comp_continuousOn (hFam β hβ).continuousOn_toFun)).bddAbove))
      (Set.mem_insert_of_mem 0 ⟨z, hz, rfl⟩)
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  rw [Filter.frequently_atTop] at hfreq
  choose βseq hβ_ge hdist_ge using fun k : ℕ ↦ hfreq ((k : ℝ) + 1)
  have hβ_pos : ∀ k : ℕ, 0 < βseq k := fun k ↦ by linarith [hβ_ge k, Nat.cast_nonneg (α := ℝ) k]
  have hβ_top : Filter.Tendsto βseq Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hβ_ge
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hne : (feasiblePathPrefs Q (netCap φ) o d lam).Nonempty :=
    (nonempty_feasiblePathPrefs_iff_lt_minCutCapacity hlam.le (netCap_pos φ)).mpr hlt
  obtain ⟨z₀, hz₀⟩ := id hne
  let K := closure (feasiblePathPrefs Q (netCap φ) o d lam)
  have hK_compact : IsCompact K := (isCompact_pathSimplex Q o d lam).of_isClosed_subset
    isClosed_closure (by dsimp only [K]; rw [closure_feasiblePathPrefs_eq hne]; exact fun _ h ↦ h.1)
  obtain ⟨zHat, hzHat_K, ns, hns_mono, hzsub_tend⟩ := hK_compact.tendsto_subseq
    (x := fun k ↦ perturbedEqPref φ ωLink (hFam (βseq k) (hβ_pos k))) fun k ↦
      subset_closure (perturbedEqPref_mem_feasiblePathPrefs hcont (hFam (βseq k) (hβ_pos k)))
  let βsub : ℕ → ℝ := fun j ↦ βseq (ns j)
  have hβsub_pos : ∀ j : ℕ, 0 < βsub j := fun j ↦ hβ_pos (ns j)
  have hβsub_top : Filter.Tendsto βsub Filter.atTop Filter.atTop :=
    hβ_top.comp hns_mono.tendsto_atTop
  let zsub : ℕ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d) :=
    fun j ↦ perturbedEqPref φ ωLink (hFam (βsub j) (hβsub_pos j))
  let ysub : ℕ → EuclideanSpace ℝ (Link Q) := fun j ↦ eqFlow Q o d (zsub j)
  let yHat := eqFlow Q o d zHat
  have hysub_tend : Filter.Tendsto ysub Filter.atTop (𝓝 yHat) :=
    ((eqFlow Q o d).continuous.tendsto zHat).comp hzsub_tend
  have hysub_feas : ∀ j : ℕ, ysub j ∈ feasibleFlows (netCap φ) := fun j ↦
    perturbedEqFlow_mem_feasibleFlows hcont (hFam (βsub j) (hβsub_pos j))
  have hchain : ∀ (j : ℕ) {α : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)},
      α ∈ (hFam (βsub j) (hβsub_pos j)).dom →
        ⟪latencyVec φ (ysub j) + decentralizedPolicy ωLink (ysub j),
            ysub j - eqFlow Q o d α⟫ ≤ 2 * supNorm (βsub j) := fun j {α} hα ↦ by
    let hj := hFam (βsub j) (hβsub_pos j)
    have hle := perturbedBR_le hj (latencyVec φ (ysub j)) (decentralizedPolicy ωLink (ysub j)) hα
    rw [show perturbedBR hj (latencyVec φ (ysub j)) (decentralizedPolicy ωLink (ysub j)) = zsub j
      from perturbedBR_perturbedEqFlow hcont hmono hj, inner_pathCost_left, inner_pathCost_left,
      ← show ysub j = eqFlow Q o d (zsub j) from rfl] at hle
    have h1 := hsup_ge (hβsub_pos j) hα
    have h2 := hsup_ge (hβsub_pos j) (perturbedEqPref_mem_dom hcont hj)
    rw [inner_sub_right]
    linarith [le_abs_self (hj.toFun α), neg_abs_le (hj.toFun (zsub j))]
  have hsup_sub : Filter.Tendsto (fun j ↦ 2 * supNorm (βsub j)) Filter.atTop (𝓝 0) := by
    have hv : Filter.Tendsto (fun j ↦ supNorm (βsub j)) Filter.atTop (𝓝 0) :=
      hvanish.comp hβsub_top
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hv
  have hzHat_feas : zHat ∈ feasiblePathPrefs Q (netCap φ) o d lam := by
    by_contra hnot_feas
    have hzHat_cl : zHat ∈ pathSimplex Q o d lam ∧
        ∀ e, ENNReal.ofReal (yHat e) ≤ netCap φ e := by
      dsimp only [K] at hzHat_K; rwa [closure_feasiblePathPrefs_eq hne] at hzHat_K
    have hyHat_not : yHat ∉ feasibleFlows (netCap φ) := fun hyF ↦
      hnot_feas ((mem_feasiblePathPrefs_iff Q (netCap φ) o d lam zHat).mpr ⟨hzHat_cl.1, hyF⟩)
    rw [mem_feasibleFlows_netCap_iff] at hyHat_not; push Not at hyHat_not
    obtain ⟨e₀, he₀_not⟩ := hyHat_not
    have hyHat_nn : 0 ≤ yHat e₀ :=
      eqFlow_nonneg ((mem_pathSimplex_iff Q o d lam zHat).mp hzHat_cl.1).1 e₀
    have heq_cap : ENNReal.ofReal (yHat e₀) = linkCapacity (φ e₀) :=
      le_antisymm (by simpa [netCap_apply] using hzHat_cl.2 e₀)
        (by by_contra hlt_e; exact he₀_not (mem_subCapacity.mpr ⟨hyHat_nn, not_le.mp hlt_e⟩))
    have hfin₀ : linkCapacity (φ e₀) < ⊤ := heq_cap ▸ ENNReal.ofReal_lt_top
    have hyHat_e₀ : yHat e₀ = (linkCapacity (φ e₀)).toReal := by
      rw [← heq_cap, ENNReal.toReal_ofReal hyHat_nn]
    obtain ⟨z_approx₀, hz_approx₀_dom, hz_approx₀_tend⟩ := hexhaust z₀ hz₀
    let y₀ := eqFlow Q o d z₀
    have hy₀_feas : y₀ ∈ feasibleFlows (netCap φ) :=
      ((mem_feasiblePathPrefs_iff Q (netCap φ) o d lam z₀).mp hz₀).2
    let yApprox₀ : ℕ → EuclideanSpace ℝ (Link Q) := fun j ↦ eqFlow Q o d (z_approx₀ (βsub j))
    have hyApprox₀_tend : Filter.Tendsto yApprox₀ Filter.atTop (𝓝 y₀) :=
      ((eqFlow Q o d).continuous.tendsto z₀).comp (hz_approx₀_tend.comp hβsub_top)
    have hex_ce : ∀ e : Link Q, ∃ c ∈ subCapacity (linkCapacity (φ e)), y₀ e < c := fun e ↦ by
      have hy₀e := (mem_feasibleFlows_netCap_iff φ y₀).mp hy₀_feas e
      have hy₀_nn := (mem_subCapacity.mp hy₀e).1
      rcases eq_or_ne (linkCapacity (φ e)) ⊤ with htop | hfin
      · exact ⟨y₀ e + 1, by rw [htop, subCapacity_top]; exact Set.mem_Ici.mpr (by linarith),
          lt_add_one _⟩
      · rw [subCapacity_eq_Ico hfin] at hy₀e; obtain ⟨h0, hlt_e⟩ := hy₀e
        exact ⟨(y₀ e + (linkCapacity (φ e)).toReal) / 2, by
          rw [subCapacity_eq_Ico hfin]; exact Set.mem_Ico.mpr ⟨by linarith, by linarith⟩,
          by linarith⟩
    choose c hc_sub hc_gt using hex_ce
    have hev_le_c : ∀ᶠ j in Filter.atTop, ∀ e : Link Q, yApprox₀ j e ≤ c e :=
      Filter.eventually_all.mpr fun e ↦ ((((EuclideanSpace.proj e).continuous.tendsto y₀).comp
        hyApprox₀_tend).eventually (eventually_lt_nhds (hc_gt e))).mono fun _ hj ↦ hj.le
    have hc_e₀_lt : c e₀ < (linkCapacity (φ e₀)).toReal := by
      have h := hc_sub e₀; rw [subCapacity_eq_Ico hfin₀.ne] at h; exact h.2
    let δ₀ : ℝ := ((linkCapacity (φ e₀)).toReal - c e₀) / 2
    have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; linarith
    have ht_e₀ : Filter.Tendsto (fun j ↦ ysub j e₀) Filter.atTop
        (𝓝 ((linkCapacity (φ e₀)).toReal)) := by
      rw [← hyHat_e₀]; exact ((EuclideanSpace.proj e₀).continuous.tendsto yHat).comp hysub_tend
    have hlat_top : Filter.Tendsto (fun j ↦ latencyReal (φ e₀) (ysub j e₀))
        Filter.atTop Filter.atTop :=
      (tendsto_latencyReal_atTop (φ := φ e₀) hfin₀).comp (tendsto_nhdsWithin_iff.mpr ⟨ht_e₀,
        Filter.Eventually.of_forall fun j ↦ by
          have hsub_j := (mem_feasibleFlows_netCap_iff φ (ysub j)).mp (hysub_feas j) e₀
          rw [subCapacity_eq_Ico hfin₀.ne] at hsub_j; exact hsub_j.2⟩)
    let Blow : Link Q → ℝ := fun e ↦ (latencyReal (φ e) (c e) + ωLink e (c e)) * c e
    let Brest : ℝ := ∑ e ∈ Finset.univ.erase e₀, Blow e
    obtain ⟨j, hj_c, hj_gap₀, hj_lat, hj_sup⟩ :=
      (hev_le_c.and (((ht_e₀.eventually (eventually_gt_nhds (by linarith :
          (linkCapacity (φ e₀)).toReal - δ₀ < (linkCapacity (φ e₀)).toReal))).mono fun _ h ↦ h.le)
        |>.and ((hlat_top.eventually (Filter.eventually_ge_atTop ((Brest + 2) / δ₀))).and
          (hsup_sub.eventually (eventually_lt_nhds zero_lt_one))))).exists
    have hupper := (hchain j (hz_approx₀_dom (βsub j) (hβsub_pos j))).trans_lt hj_sup
    have hterm_low : ∀ e ∈ Finset.univ.erase e₀,
        -Blow e ≤ (latencyReal (φ e) (ysub j e) + ωLink e (ysub j e)) *
          (ysub j e - yApprox₀ j e) := fun e _ ↦ by
      have hysub_e_sub := (mem_feasibleFlows_netCap_iff φ (ysub j)).mp (hysub_feas j) e
      have hcost_nn := add_nonneg (latencyReal_pos hysub_e_sub).le (hnonneg e _ hysub_e_sub)
      have hc_nn := (mem_subCapacity.mp (hc_sub e)).1
      have hcost_c_nn := add_nonneg (latencyReal_pos (hc_sub e)).le (hnonneg e _ (hc_sub e))
      rcases le_or_gt (yApprox₀ j e) (ysub j e) with hge | hlt_y
      · linarith [mul_nonneg hcost_nn (sub_nonneg.mpr hge), mul_nonneg hcost_c_nn hc_nn]
      · have hcost_le := hmono e hysub_e_sub (hc_sub e) (hlt_y.le.trans (hj_c e))
        have hdiff_ge : -c e ≤ ysub j e - yApprox₀ j e := by
          linarith [(mem_subCapacity.mp hysub_e_sub).1, hj_c e]
        dsimp [Blow]; nlinarith
    have hterm_e₀ : Brest + 2 ≤
        (latencyReal (φ e₀) (ysub j e₀) + ωLink e₀ (ysub j e₀)) * (ysub j e₀ - yApprox₀ j e₀) := by
      have hdiff₀ : δ₀ ≤ ysub j e₀ - yApprox₀ j e₀ := by dsimp [δ₀] at hj_gap₀ ⊢; linarith [hj_c e₀]
      have hysub_e₀_sub := (mem_feasibleFlows_netCap_iff φ (ysub j)).mp (hysub_feas j) e₀
      have hω_nn := hnonneg e₀ _ hysub_e₀_sub
      have hlat_nn := (latencyReal_pos hysub_e₀_sub).le
      have hmul1 := mul_le_mul_of_nonneg_right hj_lat hδ₀_pos.le
      rw [div_mul_cancel₀ _ hδ₀_pos.ne'] at hmul1; nlinarith
    have hsum_ge : 2 ≤ ⟪latencyVec φ (ysub j) + decentralizedPolicy ωLink (ysub j),
        ysub j - yApprox₀ j⟫ := by
      simp only [PiLp.inner_apply, PiLp.add_apply, PiLp.sub_apply, RCLike.inner_apply,
        conj_trivial, latencyVec_apply, decentralizedPolicy_apply]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀)]
      have hrest : -Brest ≤ ∑ e ∈ Finset.univ.erase e₀,
          (ysub j e - yApprox₀ j e) * (latencyReal (φ e) (ysub j e) + ωLink e (ysub j e)) := by
        rw [show -Brest = ∑ e ∈ Finset.univ.erase e₀, (-Blow e) by
          simp [Brest, Finset.sum_neg_distrib]]
        exact Finset.sum_le_sum fun e he ↦ by simpa [mul_comm] using hterm_low e he
      linarith [show Brest + 2 ≤ (ysub j e₀ - yApprox₀ j e₀) *
        (latencyReal (φ e₀) (ysub j e₀) + ωLink e₀ (ysub j e₀)) by
          simpa [mul_comm] using hterm_e₀]
    linarith
  have hyHat_feas : yHat ∈ feasibleFlows (netCap φ) :=
    ((mem_feasiblePathPrefs_iff Q (netCap φ) o d lam zHat).mp hzHat_feas).2
  have hvi : ∀ z ∈ feasiblePathPrefs Q (netCap φ) o d lam,
      ⟪pathCost Q o d (latencyVec φ yHat + decentralizedPolicy ωLink yHat), zHat⟫ ≤
        ⟪pathCost Q o d (latencyVec φ yHat + decentralizedPolicy ωLink yHat), z⟫ := fun z hz ↦ by
    obtain ⟨z_approx, hz_approx_dom, hz_approx_tend⟩ := hexhaust z hz
    have hcost_tend := (((continuousOn_latencyVec φ).add
      (continuousOn_decentralizedPolicy hcont)).continuousWithinAt hyHat_feas).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hysub_tend, Filter.Eventually.of_forall hysub_feas⟩)
    have hdiff_tend :=
      hysub_tend.sub (((eqFlow Q o d).continuous.tendsto z).comp (hz_approx_tend.comp hβsub_top))
    have hlim_le : ⟪latencyVec φ yHat + decentralizedPolicy ωLink yHat,
        yHat - eqFlow Q o d z⟫ ≤ 0 :=
      le_of_tendsto_of_tendsto' (Filter.Tendsto.inner hcost_tend hdiff_tend) hsup_sub fun j ↦
        hchain j (hz_approx_dom (βsub j) (hβsub_pos j))
    rw [inner_pathCost_left, inner_pathCost_left]
    rw [inner_sub_right] at hlim_le; dsimp [yHat] at hlim_le; linarith
  have hyHat_eq : yHat = wardropEq Q φ ωLink o d lam :=
    ((wardropEq_eq_iff hlam.le hlt hcont hnonneg hstrict yHat).mpr
      ((isGenWardropEq_iff_vi_feasible φ _ o d lam yHat).mpr ⟨zHat, hzHat_feas, rfl, hvi⟩)).symm
  have hdist_tend : Filter.Tendsto (fun j ↦ dist (ysub j) (wardropEq Q φ ωLink o d lam))
      Filter.atTop (𝓝 0) := by
    simpa only [hyHat_eq, dist_self] using
      hysub_tend.dist (tendsto_const_nhds (x := wardropEq Q φ ωLink o d lam))
  have hdist_ge_sub : ∀ j : ℕ, ε ≤ dist (ysub j) (wardropEq Q φ ωLink o d lam) := fun j ↦ by
    have hd := hdist_ge (ns j)
    rwa [dite_eq_left (hβsub_pos j), perturbedEqFlow_def] at hd
  linarith [ge_of_tendsto' hdist_tend hdist_ge_sub]

/-- Quantitative `O(β⁻¹)` specialization of `tendsto_perturbedEqFlow_wardropEq_of_family`. -/
theorem tendsto_perturbedEqFlow_wardropEq_of_le_div {φ ωLink : Link Q → ℝ → ℝ}
    [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hlam : 0 < lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d)
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hnonneg : ∀ e, ∀ s ∈ subCapacity (linkCapacity (φ e)), 0 ≤ ωLink e s)
    (hstrict : ∀ e, StrictMonoOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (hFam : ∀ β : ℝ, 0 < β → AdmissiblePerturbation Q (netCap φ) o d lam)
    (hbound : ∃ M ≥ 0, ∀ β (hβ : 0 < β), ∀ z ∈ (hFam β hβ).dom, |(hFam β hβ).toFun z| ≤ M / β)
    (hexhaust : ∀ z ∈ feasiblePathPrefs Q (netCap φ) o d lam,
      ∃ z_approx : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d),
        (∀ β (hβ : 0 < β), z_approx β ∈ (hFam β hβ).dom) ∧
          Filter.Tendsto z_approx Filter.atTop (𝓝 z)) :
    Filter.Tendsto
      (fun β : ℝ ↦ if hβ : 0 < β then perturbedEqFlow φ ωLink (hFam β hβ) else 0)
      Filter.atTop (𝓝 (wardropEq Q φ ωLink o d lam)) := by
  obtain ⟨M, hM_nn, hM⟩ := hbound
  refine tendsto_perturbedEqFlow_wardropEq_of_family hlam hlt hcont hnonneg hstrict hFam
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := M)).div_atTop Filter.tendsto_id) ?_ ?_) hexhaust
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [dite_eq_left hβ]
    exact le_csSup (BddAbove.insert 0 ⟨M / β, by rintro _ ⟨w, hw, rfl⟩; exact hM β hβ w hw⟩)
      (Set.mem_insert 0 _)
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [dite_eq_left hβ]; refine csSup_le (Set.insert_nonempty 0 _) ?_
    rintro _ (rfl | ⟨w, hw, rfl⟩)
    · exact div_nonneg hM_nn hβ.le
    · simpa using hM β hβ w hw

/-- Totalized slack-entropy barrier perturbed equilibrium link flow (returning `0` at `lam = 0`). -/
noncomputable def perturbedEqFlowBarrier (φ ωLink : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)]
    (o d : V) [IsTrafficNetwork Q o d] (lam β : ℝ) : EuclideanSpace ℝ (Link Q) := by
  classical
  exact if h : 0 < lam ∧ ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d ∧ 0 < β then
    perturbedEqFlow φ ωLink (barrierEntropyPerturbation h.1 (netCap_pos φ) h.2.1 h.2.2)
  else 0

@[simp]
theorem perturbedEqFlowBarrier_of_pos {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)]
    {o d : V} [IsTrafficNetwork Q o d] {lam β : ℝ} (hlam : 0 < lam)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d) (hβ : 0 < β) :
    perturbedEqFlowBarrier φ ωLink o d lam β =
      perturbedEqFlow φ ωLink (barrierEntropyPerturbation hlam (netCap_pos φ) hlt hβ) := by
  classical
  rw [perturbedEqFlowBarrier, dite_eq_left ⟨hlam, hlt, hβ⟩]

@[simp]
theorem perturbedEqFlowBarrier_zero_lam (φ ωLink : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)]
    (o d : V) [IsTrafficNetwork Q o d] (β : ℝ) : perturbedEqFlowBarrier φ ωLink o d 0 β = 0 := by
  classical
  simp [perturbedEqFlowBarrier]

/-- **Lemma 9 (label: `Dim1parteTeorema`, barrier-entropy form)**: zero-noise Wardrop convergence
under `barrierEntropyPerturbation` (`0 < lam < minCutCapacity`). -/
theorem tendsto_perturbedEqFlow_barrier_wardropEq {φ ωLink : Link Q → ℝ → ℝ}
    [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hlam : 0 < lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d)
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hnonneg : ∀ e, ∀ s ∈ subCapacity (linkCapacity (φ e)), 0 ≤ ωLink e s)
    (hstrict : ∀ e, StrictMonoOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e)))) :
    Filter.Tendsto (fun β : ℝ ↦ if hβ : 0 < β then
        perturbedEqFlow φ ωLink (barrierEntropyPerturbation hlam (netCap_pos φ) hlt hβ) else 0)
      Filter.atTop (𝓝 (wardropEq Q φ ωLink o d lam)) := by
  obtain ⟨M, hM_nn, hM⟩ := exists_abs_barrierEntropy_le_div hlam (netCap_pos φ) hlt
  refine tendsto_perturbedEqFlow_wardropEq_of_le_div hlam hlt hcont hnonneg hstrict
    (fun β hβ ↦ barrierEntropyPerturbation hlam (netCap_pos φ) hlt hβ)
    ⟨M, hM_nn, fun β hβ z hz ↦ ?_⟩ fun z hz ↦ ⟨fun β ↦ barrierApprox Q (netCap φ) o d lam β z,
      fun β hβ ↦ ?_, tendsto_barrierApprox_atTop Q (netCap φ) o d lam z⟩
  · rw [barrierEntropyPerturbation_dom] at hz
    rw [barrierEntropyPerturbation_toFun]; exact hM β hβ z hz
  · rw [barrierEntropyPerturbation_dom]
    exact barrierApprox_mem_barrierDom hlam (netCap_pos φ) hlt hβ (subset_closure hz)

/-- **Lemma 9 (label: `Dim1parteTeorema`, uniform barrier-entropy form)**: uniform
`0 ≤ lam < minCutCapacity` Wardrop convergence of `perturbedEqFlowBarrier`. -/
theorem tendsto_perturbedEqFlowBarrier_wardropEq {φ ωLink : Link Q → ℝ → ℝ}
    [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hlam : 0 ≤ lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d)
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hnonneg : ∀ e, ∀ s ∈ subCapacity (linkCapacity (φ e)), 0 ≤ ωLink e s)
    (hstrict : ∀ e, StrictMonoOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e)))) :
    Filter.Tendsto (perturbedEqFlowBarrier φ ωLink o d lam)
      Filter.atTop (𝓝 (wardropEq Q φ ωLink o d lam)) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · rw [wardropEq_zero_lam]
    exact tendsto_const_nhds.congr fun β ↦ (perturbedEqFlowBarrier_zero_lam φ ωLink o d β).symm
  · refine (tendsto_perturbedEqFlow_barrier_wardropEq hlam_pos hlt hcont hnonneg
      hstrict).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [dite_eq_left hβ, perturbedEqFlowBarrier_of_pos hlam_pos hlt hβ]

end ZeroNoiseMaster

section ZeroNoiseNegEntropy

variable [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]

/-- **Lemma 9 (label: `Dim1parteTeorema`, negative-entropy form)**: zero-noise Wardrop
convergence under `negEntropyPerturbation` (`∀ e, ofReal lam < netCap φ e`). -/
theorem tendsto_perturbedEqFlow_negEntropy_wardropEq {φ ωLink : Link Q → ℝ → ℝ}
    [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hlam : 0 < lam) (hC : ∀ e, ENNReal.ofReal lam < netCap φ e)
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hnonneg : ∀ e, ∀ s ∈ subCapacity (linkCapacity (φ e)), 0 ≤ ωLink e s)
    (hstrict : ∀ e, StrictMonoOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e)))) :
    Filter.Tendsto (fun β : ℝ ↦ if hβ : 0 < β then
        perturbedEqFlow φ ωLink (negEntropyPerturbation o d hlam hβ hC) else 0)
      Filter.atTop (𝓝 (wardropEq Q φ ωLink o d lam)) := by
  classical
  have hlt := ofReal_lt_minCutCapacity_of_lt_netCap o d hlam.le hC
  let M : ℝ := (Fintype.card (TauCeti.SimplePath Q o d) : ℝ) * max 1 (lam * |Real.log lam|)
  have hM_nn : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (le_max_left _ _))
  refine tendsto_perturbedEqFlow_wardropEq_of_le_div hlam hlt hcont hnonneg hstrict
    (fun β hβ ↦ negEntropyPerturbation o d hlam hβ hC) ⟨M, hM_nn, fun β hβ z hz ↦ ?_⟩
    fun z hz ↦ ⟨fun _ ↦ z, fun β hβ ↦ ?_, tendsto_const_nhds⟩
  · rw [negEntropyPerturbation_dom] at hz
    rw [negEntropyPerturbation_toFun]; simpa [M, abs_of_pos hβ] using abs_negEntropy_le β hz
  · rw [negEntropyPerturbation_dom]
    exact ((mem_feasiblePathPrefs_iff Q (netCap φ) o d lam z).mp hz).1

/-- **Lemma 9 (label: `Dim1parteTeorema`, uniform negative-entropy form)**: uniform `0 ≤ lam`
Wardrop convergence of `perturbedEqFlowNegEntropy`. -/
theorem tendsto_perturbedEqFlowNegEntropy_wardropEq {φ ωLink : Link Q → ℝ → ℝ}
    [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hlam : 0 ≤ lam) (hC : ∀ e, ENNReal.ofReal lam < netCap φ e)
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hnonneg : ∀ e, ∀ s ∈ subCapacity (linkCapacity (φ e)), 0 ≤ ωLink e s)
    (hstrict : ∀ e, StrictMonoOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e)))) :
    Filter.Tendsto (perturbedEqFlowNegEntropy φ ωLink o d lam)
      Filter.atTop (𝓝 (wardropEq Q φ ωLink o d lam)) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · rw [wardropEq_zero_lam]
    exact tendsto_const_nhds.congr fun β ↦ (perturbedEqFlowNegEntropy_zero_lam φ ωLink o d β).symm
  · refine (tendsto_perturbedEqFlow_negEntropy_wardropEq hlam_pos hC hcont hnonneg
      hstrict).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [dite_eq_left hβ, perturbedEqFlowNegEntropy_of_pos hlam_pos hβ hC]

end ZeroNoiseNegEntropy

section SocialOptimumLimits

variable [Fintype V] [DecidableEq V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
  [∀ u v, DecidableEq (Q u v)]

/-- Zero-noise convergence to `socialOptimum` under dynamic marginal cost tolls and barrier entropy.
-/
theorem tendsto_perturbedEqFlow_barrier_marginalCost_socialOptimum
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (hlam : 0 < lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d) :
    Filter.Tendsto (fun β : ℝ ↦ if hβ : 0 < β then
        perturbedEqFlow φ (fun e ↦ marginalCostTollLink (φ e))
          (barrierEntropyPerturbation hlam (netCap_pos φ) hlt hβ) else 0)
      Filter.atTop (𝓝 (socialOptimum Q φ o d lam)) := by
  rw [← wardropEq_marginalCostTollLink_eq_socialOptimum φ hlam.le hlt]
  exact tendsto_perturbedEqFlow_barrier_wardropEq hlam hlt
    (fun _ ↦ continuousOn_marginalCostTollLink) (fun _ _ hs ↦ marginalCostTollLink_nonneg hs)
    (fun _ ↦ strictMonoOn_latencyReal_add_marginalCostTollLink)

/-- Uniform `0 ≤ lam < minCutCapacity` convergence of `perturbedEqFlowBarrier` under dynamic
marginal cost tolls to `socialOptimum Q φ o d lam`. -/
theorem tendsto_perturbedEqFlowBarrier_marginalCost_socialOptimum
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (hlam : 0 ≤ lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d) :
    Filter.Tendsto (perturbedEqFlowBarrier φ (fun e ↦ marginalCostTollLink (φ e)) o d lam)
      Filter.atTop (𝓝 (socialOptimum Q φ o d lam)) := by
  rw [← wardropEq_marginalCostTollLink_eq_socialOptimum φ hlam hlt]
  exact tendsto_perturbedEqFlowBarrier_wardropEq hlam hlt
    (fun _ ↦ continuousOn_marginalCostTollLink) (fun _ _ hs ↦ marginalCostTollLink_nonneg hs)
    (fun _ ↦ strictMonoOn_latencyReal_add_marginalCostTollLink)

/-- Zero-noise convergence to `socialOptimum` under dynamic marginal cost tolls and logit entropy.
-/
theorem tendsto_perturbedEqFlow_negEntropy_marginalCost_socialOptimum
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (hlam : 0 < lam) (hC : ∀ e, ENNReal.ofReal lam < netCap φ e) :
    Filter.Tendsto (fun β : ℝ ↦ if hβ : 0 < β then
        perturbedEqFlow φ (fun e ↦ marginalCostTollLink (φ e))
          (negEntropyPerturbation o d hlam hβ hC) else 0)
      Filter.atTop (𝓝 (socialOptimum Q φ o d lam)) := by
  rw [← wardropEq_marginalCostTollLink_eq_socialOptimum φ hlam.le
    (ofReal_lt_minCutCapacity_of_lt_netCap o d hlam.le hC)]
  exact tendsto_perturbedEqFlow_negEntropy_wardropEq hlam hC
    (fun _ ↦ continuousOn_marginalCostTollLink) (fun _ _ hs ↦ marginalCostTollLink_nonneg hs)
    (fun _ ↦ strictMonoOn_latencyReal_add_marginalCostTollLink)

/-- Uniform `0 ≤ lam` convergence of `perturbedEqFlowNegEntropy` under dynamic marginal cost tolls
to `socialOptimum Q φ o d lam`. -/
theorem tendsto_perturbedEqFlowNegEntropy_marginalCost_socialOptimum
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (hlam : 0 ≤ lam) (hC : ∀ e, ENNReal.ofReal lam < netCap φ e) :
    Filter.Tendsto (perturbedEqFlowNegEntropy φ (fun e ↦ marginalCostTollLink (φ e)) o d lam)
      Filter.atTop (𝓝 (socialOptimum Q φ o d lam)) := by
  rw [← wardropEq_marginalCostTollLink_eq_socialOptimum φ hlam
    (ofReal_lt_minCutCapacity_of_lt_netCap o d hlam hC)]
  exact tendsto_perturbedEqFlowNegEntropy_wardropEq hlam hC
    (fun _ ↦ continuousOn_marginalCostTollLink) (fun _ _ hs ↦ marginalCostTollLink_nonneg hs)
    (fun _ ↦ strictMonoOn_latencyReal_add_marginalCostTollLink)

/-- Zero-noise convergence to `socialOptimum` under constant marginal cost tolls and barrier
entropy. -/
theorem tendsto_perturbedEqFlow_barrier_constMarginal_socialOptimum
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (hlam : 0 < lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d) :
    Filter.Tendsto (fun β : ℝ ↦ if hβ : 0 < β then
        perturbedEqFlow φ (constMarginalTollLink Q φ o d lam)
          (barrierEntropyPerturbation hlam (netCap_pos φ) hlt hβ) else 0)
      Filter.atTop (𝓝 (socialOptimum Q φ o d lam)) := by
  obtain ⟨hc, hn, hs⟩ := constMarginalTollLink_props φ hlam.le hlt
  rw [← wardropEq_constMarginalTollLink_eq_socialOptimum φ hlam.le hlt]
  exact tendsto_perturbedEqFlow_barrier_wardropEq hlam hlt hc hn hs

/-- Uniform `0 ≤ lam < minCutCapacity` convergence of `perturbedEqFlowBarrier` under constant
marginal cost tolls to `socialOptimum Q φ o d lam`. -/
theorem tendsto_perturbedEqFlowBarrier_constMarginal_socialOptimum
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (hlam : 0 ≤ lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d) :
    Filter.Tendsto (perturbedEqFlowBarrier φ (constMarginalTollLink Q φ o d lam) o d lam)
      Filter.atTop (𝓝 (socialOptimum Q φ o d lam)) := by
  obtain ⟨hc, hn, hs⟩ := constMarginalTollLink_props φ hlam hlt
  rw [← wardropEq_constMarginalTollLink_eq_socialOptimum φ hlam hlt]
  exact tendsto_perturbedEqFlowBarrier_wardropEq hlam hlt hc hn hs

/-- Zero-noise convergence to `socialOptimum` under constant marginal cost tolls and logit entropy.
-/
theorem tendsto_perturbedEqFlow_negEntropy_constMarginal_socialOptimum
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (hlam : 0 < lam) (hC : ∀ e, ENNReal.ofReal lam < netCap φ e) :
    Filter.Tendsto (fun β : ℝ ↦ if hβ : 0 < β then
        perturbedEqFlow φ (constMarginalTollLink Q φ o d lam)
          (negEntropyPerturbation o d hlam hβ hC) else 0)
      Filter.atTop (𝓝 (socialOptimum Q φ o d lam)) := by
  have hlt := ofReal_lt_minCutCapacity_of_lt_netCap o d hlam.le hC
  obtain ⟨hc, hn, hs⟩ := constMarginalTollLink_props φ hlam.le hlt
  rw [← wardropEq_constMarginalTollLink_eq_socialOptimum φ hlam.le hlt]
  exact tendsto_perturbedEqFlow_negEntropy_wardropEq hlam hC hc hn hs

/-- Uniform `0 ≤ lam` convergence of `perturbedEqFlowNegEntropy` under constant marginal cost tolls
to `socialOptimum Q φ o d lam`. -/
theorem tendsto_perturbedEqFlowNegEntropy_constMarginal_socialOptimum
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (hlam : 0 ≤ lam) (hC : ∀ e, ENNReal.ofReal lam < netCap φ e) :
    Filter.Tendsto (perturbedEqFlowNegEntropy φ (constMarginalTollLink Q φ o d lam) o d lam)
      Filter.atTop (𝓝 (socialOptimum Q φ o d lam)) := by
  have hlt := ofReal_lt_minCutCapacity_of_lt_netCap o d hlam hC
  obtain ⟨hc, hn, hs⟩ := constMarginalTollLink_props φ hlam hlt
  rw [← wardropEq_constMarginalTollLink_eq_socialOptimum φ hlam hlt]
  exact tendsto_perturbedEqFlowNegEntropy_wardropEq hlam hC hc hn hs

end SocialOptimumLimits

end PerturbedEquilibrium

end Papers.arxiv_1902_00946
