module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Como, Rosario Maggistro,
   "Distributed Dynamic Pricing of Multiscale Transportation Networks", arXiv:1902.00946 (v3),
   https://arxiv.org/abs/1902.00946. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1902_00946.BestResponse
public import Papers.arxiv_1902_00946.FastLyapunov
public import Papers.arxiv_1902_00946.MarginalCost

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Multiscale Closed-Loop Traffic Dynamics, Global Well-Posedness, and Equilibrium Flow Bounds

This module formalizes the coupled multiscale closed-loop network traffic dynamics, local Lipschitz
regularity of decentralized feedback pricing policies, global forward existence, uniqueness,
positivity, and relative-interior domain invariance on `[0, ∞)` for arbitrary (possibly cyclic)
multigraph traffic networks, variation of constants for the slow path-preference trajectory, and
the uniform eventual sub-capacity bound for equilibrium link flows induced by the evolving path
preferences from Giacomo Como and Rosario Maggistro, *Distributed Dynamic Pricing of Multiscale
Transportation Networks* (`arXiv:1902.00946v3`), under standard Lean axioms.

## Main declarations

* **Local Lipschitz pricing regularity**:
  `Papers.arxiv_1902_00946.IsLocallyLipschitzLink`,
  `Papers.arxiv_1902_00946.IsLocallyLipschitzLink.continuousOn`,
  `Papers.arxiv_1902_00946.IsLocallyLipschitzLink.continuousOn_decentralizedPolicy`,
  `Papers.arxiv_1902_00946.IsLocallyLipschitzLink.exists_lipschitzOnWith_decentralizedPolicy`,
  `Papers.arxiv_1902_00946.isLocallyLipschitzLink_of_lipschitzOnWith_decentralizedPolicy`,
  `Papers.arxiv_1902_00946.isLocallyLipschitzLink_marginalCostTollLink`,
  `Papers.arxiv_1902_00946.isLocallyLipschitzLink_constMarginalTollLink`.
* **Coupled vector field, closed-loop trajectories, and variation of constants**:
  `Papers.arxiv_1902_00946.closedLoopFlowDrift`,
  `Papers.arxiv_1902_00946.closedLoopPrefDrift`,
  `Papers.arxiv_1902_00946.IsClosedLoopTraj`,
  `Papers.arxiv_1902_00946.weighted_average_mem_of_convex_isClosed`,
  `Papers.arxiv_1902_00946.IsClosedLoopTraj.variation_of_constants`.
* **Global forward well-posedness on general traffic networks**:
  `Papers.arxiv_1902_00946.exists_closedLoopTraj`,
  `Papers.arxiv_1902_00946.closedLoopTraj_eqOn_Ici`.
* **Eventual sub-capacity bound on equilibrium link flows**:
  `Papers.arxiv_1902_00946.overlineC`,
  `Papers.arxiv_1902_00946.overlineC_pos`,
  `Papers.arxiv_1902_00946.overlineC_mem_subCapacity`,
  `Papers.arxiv_1902_00946.eqFlow_lt_overlineC_of_mem_dom`,
  `Papers.arxiv_1902_00946.lemma_limitatezzafpi`.

## Source correspondence

`tolls_TAC_rev_2_submitted_Arxiv.tex` (`arXiv:1902.00946v3`):

* Section II.3 and Section III (Eqs. (19)–(22), lines 881–943) and Section IV (initial-value
  problem well-posedness, lines 1219–1221): `IsLocallyLipschitzLink`, `closedLoopFlowDrift`,
  `closedLoopPrefDrift`, `IsClosedLoopTraj`, `exists_closedLoopTraj`, `closedLoopTraj_eqOn_Ici`.
* Section IV, Lemma 4 (Eq. (42), lines 1376–1402):
  `overlineC`, `overlineC_pos`, `overlineC_mem_subCapacity`, `eqFlow_lt_overlineC_of_mem_dom`,
  `lemma_limitatezzafpi`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1902_00946

open Filter Finset MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### 1. Euclidean Norm, Calculus, and Local Lipschitz Pricing Helpers -/

section HelpersAndPricing

private lemma abs_apply_le_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (e : ι) :
    |x e| ≤ ‖x‖ := by
  have hsq : |x e| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sq_abs]
    exact Finset.single_le_sum (f := fun j ↦ (x j) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e)
  nlinarith [abs_nonneg (x e), norm_nonneg x]

private lemma norm_le_sum_abs_euclideanSpace {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ ∑ i : ι, |x i| := by
  have hsum_nn : 0 ≤ ∑ i : ι, |x i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsq : ‖x‖ ^ 2 ≤ (∑ i : ι, |x i|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j ↦ |x j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
      (abs_nonneg _)
  nlinarith [norm_nonneg x]

private lemma hasDerivAt_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ → E × F} {d : E × F} {s : ℝ}
    (hp : HasDerivAt p d s) : HasDerivAt (fun r ↦ (p r).1) d.1 s := by
  simpa [Function.comp_def] using
    (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt s hp

private lemma hasDerivAt_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ → E × F} {d : E × F} {s : ℝ}
    (hp : HasDerivAt p d s) : HasDerivAt (fun r ↦ (p r).2) d.2 s := by
  simpa [Function.comp_def] using
    (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt s hp

private lemma hasDerivAt_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {g : ℝ → E} {g' : E} {s : ℝ}
    (hg : HasDerivAt g g' s) : HasDerivAt (fun r ↦ L (g r)) (L g') s := by
  simpa [Function.comp_def] using HasFDerivAt.hasDerivAt (L.hasFDerivAt.comp s hg.hasFDerivAt)

private lemma hasDerivAt_exp_const_mul_sub (η u s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (η * (r - u))) (η * Real.exp (η * (s - u))) s := by
  simpa only [mul_one, mul_comm (Real.exp _)] using
    (((hasDerivAt_id' s).sub_const u).const_mul η).exp

private lemma hasDerivAt_exp_const_mul (η s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (η * r)) (η * Real.exp (η * s)) s := by
  simpa only [sub_zero] using hasDerivAt_exp_const_mul_sub η 0 s

private lemma voc_smul_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {η u t : ℝ} (hut : u ≤ t) {z F : ℝ → E}
    (hz_cont : ContinuousOn z (Set.Icc u t)) (hF_cont : ContinuousOn F (Set.Icc u t))
    (hz_deriv : ∀ s ∈ Set.Ioo u t, HasDerivAt z (η • (F s - z s)) s) :
    Real.exp (η * (t - u)) • z t - z u =
      ∫ s in u..t, (η * Real.exp (η * (s - u))) • F s := by
  let g : ℝ → E := fun s ↦ Real.exp (η * (s - u)) • z s
  have hexp_c : Continuous fun s : ℝ ↦ Real.exp (η * (s - u)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hg_cont : ContinuousOn g (Set.Icc u t) := hexp_c.continuousOn.smul hz_cont
  have hg_deriv : ∀ s ∈ Set.Ioo u t, HasDerivAt g ((η * Real.exp (η * (s - u))) • F s) s := by
    intro s hs
    refine ((hasDerivAt_exp_const_mul_sub η u s).smul (hz_deriv s hs)).congr_deriv ?_
    simp only [smul_sub, smul_smul, mul_comm (Real.exp _), sub_add_cancel]
  have hint : IntervalIntegrable (fun s ↦ (η * Real.exp (η * (s - u))) • F s) volume u t :=
    ((continuous_const.mul hexp_c).continuousOn.smul hF_cont).intervalIntegrable_of_Icc hut
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hut hg_cont hg_deriv hint
  simpa [g] using hftc.symm

variable {V : Type*}

private lemma continuousOn_decentralizedPolicy_of_continuousOn [Finite V]
    {Q : V → V → Type*} [∀ u v, Finite (Q u v)] {φ ωLink : Link Q → ℝ → ℝ}
    (hω : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e)))) :
    ContinuousOn (decentralizedPolicy ωLink) (feasibleFlows (netCap φ)) := by
  let _ := Fintype.ofFinite V
  let _ := fun u v ↦ Fintype.ofFinite (Q u v)
  have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Link Q) ↦
      WithLp.toLp 2 fun e ↦ ωLink e (y e)) (feasibleFlows (netCap φ)) :=
    (PiLp.continuous_toLp 2 (fun _ : Link Q ↦ ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun e ↦ (hω e).comp (EuclideanSpace.proj e).continuous.continuousOn
        fun y hy ↦ (mem_feasibleFlows_netCap_iff φ y).mp hy e)
  exact hcont.congr fun y _ ↦ decentralizedPolicy_def ωLink y

/-- Coordinatewise local Lipschitz condition on decentralized link toll functions `ωLink`: on every
link `e` and every compact sub-capacity interval `[0, c]` with
`c ∈ subCapacity (linkCapacity (φ e))`, `ωLink e` is Lipschitz. -/
def IsLocallyLipschitzLink {Q : V → V → Type*} (φ ωLink : Link Q → ℝ → ℝ) : Prop :=
  ∀ e, ∀ c ∈ subCapacity (linkCapacity (φ e)),
    ∃ K : ℝ≥0, LipschitzOnWith K (ωLink e) (Set.Icc 0 c)

/-- Definitional expansion of `IsLocallyLipschitzLink`. -/
theorem isLocallyLipschitzLink_def {Q : V → V → Type*} (φ ωLink : Link Q → ℝ → ℝ) :
    IsLocallyLipschitzLink φ ωLink =
      (∀ e, ∀ c ∈ subCapacity (linkCapacity (φ e)),
        ∃ K : ℝ≥0, LipschitzOnWith K (ωLink e) (Set.Icc 0 c)) := by rfl

@[simp, grind =]
theorem isLocallyLipschitzLink_iff {Q : V → V → Type*} {φ ωLink : Link Q → ℝ → ℝ} :
    IsLocallyLipschitzLink φ ωLink ↔
      ∀ e, ∀ c ∈ subCapacity (linkCapacity (φ e)),
        ∃ K : ℝ≥0, LipschitzOnWith K (ωLink e) (Set.Icc 0 c) := by rfl

/-- Every `IsLocallyLipschitzLink` policy is continuous on `subCapacity (linkCapacity (φ e))`
for every link `e`. -/
theorem IsLocallyLipschitzLink.continuousOn {Q : V → V → Type*} {φ ωLink : Link Q → ℝ → ℝ}
    (hLip : IsLocallyLipschitzLink φ ωLink) (e : Link Q) :
    ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))) := by
  let S := subCapacity (linkCapacity (φ e))
  intro y hy
  obtain ⟨hy0, _⟩ := mem_subCapacity.mp hy
  have hex_c : ∃ c ∈ S, y < c := by
    rcases eq_or_ne (linkCapacity (φ e)) ⊤ with htop | hfin
    · refine ⟨y + 1, mem_subCapacity.mpr ⟨by linarith, ?_⟩, by linarith⟩
      rw [htop]; exact ENNReal.ofReal_lt_top
    · have hy_toReal : y < (linkCapacity (φ e)).toReal := by
        have hy' := hy; rw [subCapacity_eq_Ico hfin] at hy'; exact hy'.2
      refine ⟨(y + (linkCapacity (φ e)).toReal) / 2, ?_, by linarith⟩
      dsimp only [S]; rw [subCapacity_eq_Ico hfin]
      exact ⟨by linarith, by linarith⟩
  obtain ⟨c, hcS, hyc⟩ := hex_c
  obtain ⟨K, hK⟩ := hLip e c hcS
  have hmem : Set.Icc 0 c ∈ 𝓝[S] y :=
    Filter.mem_of_superset (inter_mem_nhdsWithin S (Iio_mem_nhds hyc))
      fun u hu ↦ ⟨(mem_subCapacity.mp hu.1).1, hu.2.le⟩
  exact (hK.continuousOn y ⟨hy0, hyc.le⟩).mono_of_mem_nhdsWithin hmem

/-- On every compact sub-capacity flow box `{y | ∀ e, y e ∈ Set.Icc 0 (c e)}`, the decentralized
policy induced by an `IsLocallyLipschitzLink` toll family is Lipschitz. -/
theorem IsLocallyLipschitzLink.exists_lipschitzOnWith_decentralizedPolicy [Fintype V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] {φ ωLink : Link Q → ℝ → ℝ}
    (hLip : IsLocallyLipschitzLink φ ωLink) {c : Link Q → ℝ}
    (hc : ∀ e, c e ∈ subCapacity (linkCapacity (φ e))) :
    ∃ K : ℝ≥0, LipschitzOnWith K (decentralizedPolicy ωLink)
      {y : EuclideanSpace ℝ (Link Q) | ∀ e, y e ∈ Set.Icc 0 (c e)} := by
  classical
  choose K hK using fun e ↦ hLip e (c e) (hc e)
  exact ⟨Finset.univ.sup K, lipschitzOnWith_decentralizedPolicy hK⟩

/-- Under `IsLocallyLipschitzLink φ ωLink`, `decentralizedPolicy ωLink` is continuous on
`feasibleFlows (netCap φ)`. -/
theorem IsLocallyLipschitzLink.continuousOn_decentralizedPolicy [Finite V]
    {Q : V → V → Type*} [∀ u v, Finite (Q u v)] {φ ωLink : Link Q → ℝ → ℝ}
    (hLip : IsLocallyLipschitzLink φ ωLink) :
    ContinuousOn (decentralizedPolicy ωLink) (feasibleFlows (netCap φ)) :=
  continuousOn_decentralizedPolicy_of_continuousOn hLip.continuousOn

/-- Any linkwise Lipschitz policy on `subCapacity (linkCapacity (φ e))` satisfies
`IsLocallyLipschitzLink`. -/
theorem isLocallyLipschitzLink_of_lipschitzOnWith_subCapacity {Q : V → V → Type*}
    {φ ωLink : Link Q → ℝ → ℝ} {K : Link Q → ℝ≥0}
    (hK : ∀ e, LipschitzOnWith (K e) (ωLink e) (subCapacity (linkCapacity (φ e)))) :
    IsLocallyLipschitzLink φ ωLink := fun e _ hc ↦
  ⟨K e, (hK e).mono fun _ hy ↦
    mem_subCapacity.mpr ⟨hy.1, (ENNReal.ofReal_le_ofReal hy.2).trans_lt (mem_subCapacity.mp hc).2⟩⟩

/-- Any decentralized policy that is globally Lipschitz on `feasibleFlows (netCap φ)` satisfies
`IsLocallyLipschitzLink φ ωLink`. -/
theorem isLocallyLipschitzLink_of_lipschitzOnWith_decentralizedPolicy [Fintype V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] {φ ωLink : Link Q → ℝ → ℝ}
    [∀ e, IsFlowDensity (φ e)] {K : ℝ≥0}
    (hK : LipschitzOnWith K (decentralizedPolicy ωLink) (feasibleFlows (netCap φ))) :
    IsLocallyLipschitzLink φ ωLink := by
  classical
  intro e c hc
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  let embed : ℝ → EuclideanSpace ℝ (Link Q) :=
    fun s ↦ WithLp.toLp 2 fun j ↦ if j = e then s else 0
  have hembed_mem : ∀ {s : ℝ}, s ∈ Set.Icc 0 c → embed s ∈ feasibleFlows (netCap φ) := by
    intro s hs
    rw [mem_feasibleFlows_netCap_iff]; intro j; dsimp [embed]
    split_ifs with hje
    · subst hje
      exact mem_subCapacity.mpr
        ⟨hs.1, (ENNReal.ofReal_le_ofReal hs.2).trans_lt (mem_subCapacity.mp hc).2⟩
    · exact zero_mem_subCapacity linkCapacity_pos
  have hdist_embed : dist (embed s₁) (embed s₂) = dist s₁ s₂ := by
    rw [dist_eq_norm, Real.dist_eq]
    have hsq : ‖embed s₁ - embed s₂‖ ^ 2 = |s₁ - s₂| ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hsum : (∑ j : Link Q, (embed s₁ - embed s₂) j ^ 2) =
          ∑ j : Link Q, if j = e then |s₁ - s₂| ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [embed]; split_ifs <;> simp [sq_abs]
      rw [hsum, Finset.sum_ite_eq' Finset.univ e]; simp
    nlinarith [norm_nonneg (embed s₁ - embed s₂), abs_nonneg (s₁ - s₂)]
  have hproj : dist (ωLink e s₁) (ωLink e s₂) ≤
      dist (decentralizedPolicy ωLink (embed s₁)) (decentralizedPolicy ωLink (embed s₂)) := by
    have heq₁ : ωLink e s₁ = decentralizedPolicy ωLink (embed s₁) e := by
      rw [decentralizedPolicy_apply]; simp [embed]
    have heq₂ : ωLink e s₂ = decentralizedPolicy ωLink (embed s₂) e := by
      rw [decentralizedPolicy_apply]; simp [embed]
    rw [heq₁, heq₂, Real.dist_eq, dist_eq_norm]
    exact abs_apply_le_norm
      (decentralizedPolicy ωLink (embed s₁) - decentralizedPolicy ωLink (embed s₂)) e
  exact hproj.trans ((hK.dist_le_mul _ (hembed_mem hs₁) _ (hembed_mem hs₂)).trans_eq
    (by rw [hdist_embed]))

/-- Constant link tolls satisfy `IsLocallyLipschitzLink`. -/
theorem isLocallyLipschitzLink_const {Q : V → V → Type*} (φ : Link Q → ℝ → ℝ)
    (w₀ : Link Q → ℝ) : IsLocallyLipschitzLink φ (fun e _ ↦ w₀ e) :=
  fun _ _ _ ↦ ⟨0, (LipschitzWith.const _).lipschitzOnWith⟩

/-- Dynamic marginal cost tolls `fun e ↦ marginalCostTollLink (φ e)` satisfy
`IsLocallyLipschitzLink`. -/
theorem isLocallyLipschitzLink_marginalCostTollLink {Q : V → V → Type*} (φ : Link Q → ℝ → ℝ)
    [∀ e, IsFlowDensity (φ e)] :
    IsLocallyLipschitzLink φ (fun e ↦ marginalCostTollLink (φ e)) :=
  fun _ _ hc ↦ exists_lipschitzOnWith_marginalCostTollLink_Icc hc

/-- Constant marginal cost tolls `constMarginalTollLink Q φ o d lam` satisfy
`IsLocallyLipschitzLink`. -/
theorem isLocallyLipschitzLink_constMarginalTollLink [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] (φ : Link Q → ℝ → ℝ) (o d : V) (lam : ℝ) :
    IsLocallyLipschitzLink φ (constMarginalTollLink Q φ o d lam) := by
  rw [constMarginalTollLink_def]
  exact isLocallyLipschitzLink_const φ _

end HelpersAndPricing

/-! ### 2. Coupled Closed-Loop Vector Field, Trajectories, and Variation of Constants -/

section ClosedLoopTrajectory

/-- Weighted Bochner interval average of a continuous curve `F : ℝ → E` valued in a closed convex
set `K` lies in `K`. -/
theorem weighted_average_mem_of_convex_isClosed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : Set E} (hK_conv : Convex ℝ K)
    (hK_closed : IsClosed K) {u t : ℝ} (hut : u ≤ t) {w : ℝ → ℝ} {F : ℝ → E}
    (hw_cont : ContinuousOn w (Set.Icc u t)) (hw_nn : ∀ s ∈ Set.Icc u t, 0 ≤ w s)
    (hw_pos : 0 < ∫ s in u..t, w s) (hF_cont : ContinuousOn F (Set.Icc u t))
    (hF_mem : ∀ s ∈ Set.Icc u t, F s ∈ K) :
    (∫ s in u..t, w s)⁻¹ • (∫ s in u..t, w s • F s) ∈ K := by
  set W := ∫ s in u..t, w s
  set p := W⁻¹ • ∫ s in u..t, w s • F s
  by_contra hp_not
  obtain ⟨L, c, hLp, hcK⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hp_not
  have h_int_vec : IntervalIntegrable (fun s ↦ w s • F s) volume u t :=
    (hw_cont.smul hF_cont).intervalIntegrable_of_Icc hut
  have hLp_eq : L p = W⁻¹ * ∫ s in u..t, w s * L (F s) := by
    simp only [p, map_smul, smul_eq_mul]
    rw [← L.intervalIntegral_comp_comm h_int_vec]
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by simp
  have h_int_lhs : IntervalIntegrable (fun s ↦ w s * c) volume u t :=
    (hw_cont.mul continuousOn_const).intervalIntegrable_of_Icc hut
  have h_int_rhs : IntervalIntegrable (fun s ↦ w s * L (F s)) volume u t :=
    (hw_cont.mul (L.continuous.comp_continuousOn hF_cont)).intervalIntegrable_of_Icc hut
  have hmono : (∫ s in u..t, w s * c) ≤ ∫ s in u..t, w s * L (F s) :=
    intervalIntegral.integral_mono_on hut h_int_lhs h_int_rhs fun s hs ↦
      mul_le_mul_of_nonneg_left (hcK (F s) (hF_mem s hs)).le (hw_nn s hs)
  have hconst : (∫ s in u..t, w s * c) = W * c := by
    simp only [intervalIntegral.integral_mul_const, W]
  have hc_le : c ≤ L p := by
    rw [hLp_eq]
    have hmul := mul_le_mul_of_nonneg_left (hconst ▸ hmono) (inv_pos.mpr hw_pos).le
    rwa [inv_mul_cancel_left₀ hw_pos.ne'] at hmul
  linarith

variable {V : Type*}

/-- Fast-scale closed-loop link-density drift `H(φ(x), z)` on `EuclideanSpace ℝ (Link Q)`. -/
noncomputable def closedLoopFlowDrift (Q : V → V → Type*) [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (φ : Link Q → ℝ → ℝ) (o d : V)
    (lam : ℝ) (x : EuclideanSpace ℝ (Link Q))
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) : EuclideanSpace ℝ (Link Q) :=
  flowDrift Q o d lam (flowVec φ x) z

/-- Definitional expansion of `closedLoopFlowDrift`. -/
theorem closedLoopFlowDrift_def (Q : V → V → Type*) [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (φ : Link Q → ℝ → ℝ) (o d : V)
    (lam : ℝ) :
    closedLoopFlowDrift Q φ o d lam = fun x z ↦ flowDrift Q o d lam (flowVec φ x) z := by rfl

@[simp, grind =]
theorem closedLoopFlowDrift_apply (Q : V → V → Type*) [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (φ : Link Q → ℝ → ℝ) (o d : V)
    (lam : ℝ) (x : EuclideanSpace ℝ (Link Q))
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    closedLoopFlowDrift Q φ o d lam x z = flowDrift Q o d lam (flowVec φ x) z := by rfl

/-- Slow-scale closed-loop path-preference drift `η (F^{(h)}(τ(φ(x)), ω(φ(x))) - z)`. -/
noncomputable def closedLoopPrefDrift {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (φ ωLink : Link Q → ℝ → ℝ)
    {o d : V} {lam : ℝ} (h : AdmissiblePerturbation Q (netCap φ) o d lam) (η : ℝ)
    (x : EuclideanSpace ℝ (Link Q)) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    EuclideanSpace ℝ (TauCeti.SimplePath Q o d) :=
  η • (perturbedBR h (latencyVec φ (flowVec φ x)) (decentralizedPolicy ωLink (flowVec φ x)) - z)

/-- Definitional expansion of `closedLoopPrefDrift`. -/
theorem closedLoopPrefDrift_def {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (φ ωLink : Link Q → ℝ → ℝ)
    {o d : V} {lam : ℝ} (h : AdmissiblePerturbation Q (netCap φ) o d lam) (η : ℝ) :
    closedLoopPrefDrift φ ωLink h η = fun x z ↦ η • (perturbedBR h (latencyVec φ (flowVec φ x))
      (decentralizedPolicy ωLink (flowVec φ x)) - z) := by rfl

@[simp, grind =]
theorem closedLoopPrefDrift_apply {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (φ ωLink : Link Q → ℝ → ℝ)
    {o d : V} {lam : ℝ} (h : AdmissiblePerturbation Q (netCap φ) o d lam) (η : ℝ)
    (x : EuclideanSpace ℝ (Link Q)) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    closedLoopPrefDrift φ ωLink h η x z = η • (perturbedBR h (latencyVec φ (flowVec φ x))
      (decentralizedPolicy ωLink (flowVec φ x)) - z) := by rfl

/-- Global forward trajectory predicate on `[0, ∞)` for the coupled multiscale closed-loop network
traffic dynamics with initial density `x₀` and initial path preference `z₀`. -/
def IsClosedLoopTraj {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (φ ωLink : Link Q → ℝ → ℝ)
    {o d : V} {lam : ℝ} (h : AdmissiblePerturbation Q (netCap φ) o d lam) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Link Q)) (z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d))
    (x : ℝ → EuclideanSpace ℝ (Link Q))
    (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) : Prop :=
  x 0 = x₀ ∧ z 0 = z₀ ∧ (∀ t ≥ 0, ∀ e, 0 ≤ x t e) ∧
    (∀ t ≥ 0, z t ∈ openPathPrefs Q (netCap φ) o d lam) ∧
    (∀ t ≥ 0, HasDerivWithinAt x (flowDrift Q o d lam (flowVec φ (x t)) (z t)) (Set.Ici 0) t) ∧
    (∀ t ≥ 0, HasDerivWithinAt z (η • (perturbedBR h (latencyVec φ (flowVec φ (x t)))
      (decentralizedPolicy ωLink (flowVec φ (x t))) - z t)) (Set.Ici 0) t)

/-- Definitional expansion of `IsClosedLoopTraj`. -/
theorem isClosedLoopTraj_def {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (φ ωLink : Link Q → ℝ → ℝ)
    {o d : V} {lam : ℝ} (h : AdmissiblePerturbation Q (netCap φ) o d lam) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Link Q)) (z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d))
    (x : ℝ → EuclideanSpace ℝ (Link Q))
    (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    IsClosedLoopTraj φ ωLink h η x₀ z₀ x z =
      (x 0 = x₀ ∧ z 0 = z₀ ∧ (∀ t ≥ 0, ∀ e, 0 ≤ x t e) ∧
        (∀ t ≥ 0, z t ∈ openPathPrefs Q (netCap φ) o d lam) ∧
        (∀ t ≥ 0, HasDerivWithinAt x
          (flowDrift Q o d lam (flowVec φ (x t)) (z t)) (Set.Ici 0) t) ∧
        (∀ t ≥ 0, HasDerivWithinAt z (η • (perturbedBR h (latencyVec φ (flowVec φ (x t)))
          (decentralizedPolicy ωLink (flowVec φ (x t))) - z t)) (Set.Ici 0) t)) := by rfl

@[simp, grind =]
theorem isClosedLoopTraj_iff {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {φ ωLink : Link Q → ℝ → ℝ}
    {o d : V} {lam : ℝ} {h : AdmissiblePerturbation Q (netCap φ) o d lam} {η : ℝ}
    {x₀ : EuclideanSpace ℝ (Link Q)} {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    {x : ℝ → EuclideanSpace ℝ (Link Q)}
    {z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} :
    IsClosedLoopTraj φ ωLink h η x₀ z₀ x z ↔
      x 0 = x₀ ∧ z 0 = z₀ ∧ (∀ t ≥ 0, ∀ e, 0 ≤ x t e) ∧
        (∀ t ≥ 0, z t ∈ openPathPrefs Q (netCap φ) o d lam) ∧
        (∀ t ≥ 0, HasDerivWithinAt x
          (flowDrift Q o d lam (flowVec φ (x t)) (z t)) (Set.Ici 0) t) ∧
        (∀ t ≥ 0, HasDerivWithinAt z (η • (perturbedBR h (latencyVec φ (flowVec φ (x t)))
          (decentralizedPolicy ωLink (flowVec φ (x t))) - z t)) (Set.Ici 0) t) := by rfl

namespace IsClosedLoopTraj

variable {Q : V → V → Type*} [Fintype V] [DecidableEq V]
  [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {φ ωLink : Link Q → ℝ → ℝ}
  {o d : V} {lam : ℝ} {h : AdmissiblePerturbation Q (netCap φ) o d lam} {η : ℝ}
  {x₀ : EuclideanSpace ℝ (Link Q)} {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
  {x : ℝ → EuclideanSpace ℝ (Link Q)} {z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}

/-- Initial link density `x 0 = x₀`. -/
theorem x_zero (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z) : x 0 = x₀ := htraj.1

/-- Initial path preference `z 0 = z₀`. -/
theorem z_zero (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z) : z 0 = z₀ := htraj.2.1

/-- Nonnegativity `0 ≤ x t e` along a closed-loop trajectory for `t ≥ 0`. -/
theorem x_nonneg (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z) {t : ℝ} (ht : 0 ≤ t)
    (e : Link Q) : 0 ≤ x t e := htraj.2.2.1 t ht e

/-- Positive feasible path-preference membership `z t ∈ openPathPrefs` for `t ≥ 0`. -/
theorem z_mem_openPathPrefs (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z) {t : ℝ}
    (ht : 0 ≤ t) : z t ∈ openPathPrefs Q (netCap φ) o d lam :=
  htraj.2.2.2.1 t ht

/-- Feasible path-preference membership `z t ∈ feasiblePathPrefs` for `t ≥ 0`. -/
theorem z_mem_feasiblePathPrefs (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z) {t : ℝ}
    (ht : 0 ≤ t) : z t ∈ feasiblePathPrefs Q (netCap φ) o d lam :=
  ((mem_openPathPrefs_iff Q (netCap φ) o d lam (z t)).mp (htraj.z_mem_openPathPrefs ht)).1

/-- Simplex membership `z t ∈ pathSimplex` for `t ≥ 0`. -/
theorem z_mem_pathSimplex (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z) {t : ℝ}
    (ht : 0 ≤ t) : z t ∈ pathSimplex Q o d lam :=
  ((mem_feasiblePathPrefs_iff Q (netCap φ) o d lam (z t)).mp
    (htraj.z_mem_feasiblePathPrefs ht)).1

/-- Strict positivity `0 < z t γ` of every path coordinate for `t ≥ 0`. -/
theorem z_pos (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z) {t : ℝ} (ht : 0 ≤ t)
    (γ : TauCeti.SimplePath Q o d) : 0 < z t γ :=
  ((mem_openPathPrefs_iff Q (netCap φ) o d lam (z t)).mp (htraj.z_mem_openPathPrefs ht)).2 γ

/-- Induced link flows `flowVec φ (x t)` belong to `feasibleFlows (netCap φ)` for all `t ≥ 0`. -/
theorem flowVec_mem_feasibleFlows [∀ e, IsFlowDensity (φ e)]
    (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z) {t : ℝ} (ht : 0 ≤ t) :
    flowVec φ (x t) ∈ feasibleFlows (netCap φ) :=
  Papers.arxiv_1902_00946.flowVec_mem_feasibleFlows φ (htraj.x_nonneg ht)

/-- Coordinatewise sub-capacity membership for `flowVec φ (x t) e` when `t ≥ 0`. -/
theorem flowVec_mem_subCapacity [∀ e, IsFlowDensity (φ e)]
    (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z) {t : ℝ} (ht : 0 ≤ t) (e : Link Q) :
    flowVec φ (x t) e ∈ subCapacity (linkCapacity (φ e)) := by
  rw [flowVec_apply]; exact mem_subCapacity_of_nonneg (htraj.x_nonneg ht e)

/-- Within-`[0, ∞)` derivative of `x` at `t ≥ 0`. -/
theorem hasDerivWithinAt_x (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt x (flowDrift Q o d lam (flowVec φ (x t)) (z t)) (Set.Ici 0) t :=
  htraj.2.2.2.2.1 t ht

/-- Within-`[0, ∞)` derivative of `z` at `t ≥ 0`. -/
theorem hasDerivWithinAt_z (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt z (η • (perturbedBR h (latencyVec φ (flowVec φ (x t)))
      (decentralizedPolicy ωLink (flowVec φ (x t))) - z t)) (Set.Ici 0) t :=
  htraj.2.2.2.2.2 t ht

/-- Two-sided derivative `HasDerivAt` of `x` at every interior time `t > 0`. -/
theorem hasDerivAt_x (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (flowDrift Q o d lam (flowVec φ (x t)) (z t)) t :=
  (htraj.hasDerivWithinAt_x ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Two-sided derivative `HasDerivAt` of `z` at every interior time `t > 0`. -/
theorem hasDerivAt_z (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z) {t : ℝ} (ht : 0 < t) :
    HasDerivAt z (η • (perturbedBR h (latencyVec φ (flowVec φ (x t)))
      (decentralizedPolicy ωLink (flowVec φ (x t))) - z t)) t :=
  (htraj.hasDerivWithinAt_z ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Restriction of the derivative of `x` and `z` to any compact subinterval `[u, t] ⊆ [0, ∞)`. -/
theorem hasDerivWithinAt_Icc (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z)
    {u t s : ℝ} (hu : 0 ≤ u) (hs : s ∈ Set.Icc u t) :
    HasDerivWithinAt x (flowDrift Q o d lam (flowVec φ (x s)) (z s)) (Set.Icc u t) s ∧
      HasDerivWithinAt z (η • (perturbedBR h (latencyVec φ (flowVec φ (x s)))
        (decentralizedPolicy ωLink (flowVec φ (x s))) - z s)) (Set.Icc u t) s :=
  have hsub : Set.Icc u t ⊆ Set.Ici 0 := fun _ hr ↦ hu.trans hr.1
  ⟨(htraj.hasDerivWithinAt_x (hsub hs)).mono hsub,
    (htraj.hasDerivWithinAt_z (hsub hs)).mono hsub⟩

/-- Continuity of `x` on `[0, ∞)`. -/
theorem continuousOn_x (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z) :
    ContinuousOn x (Set.Ici 0) := fun _ ht ↦ (htraj.hasDerivWithinAt_x ht).continuousWithinAt

/-- Continuity of `z` on `[0, ∞)`. -/
theorem continuousOn_z (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z) :
    ContinuousOn z (Set.Ici 0) := fun _ ht ↦ (htraj.hasDerivWithinAt_z ht).continuousWithinAt

/-- Continuity of `t ↦ flowVec φ (x t)` on `[0, ∞)`. -/
theorem continuousOn_flowVec [∀ e, IsFlowDensity (φ e)]
    (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z) :
    ContinuousOn (fun t ↦ flowVec φ (x t)) (Set.Ici 0) :=
  (Papers.arxiv_1902_00946.continuousOn_flowVec φ).comp htraj.continuousOn_x
    fun _ ht ↦ htraj.x_nonneg ht

/-- Continuity of the fast density derivative `t ↦ flowDrift Q o d lam (flowVec φ (x t)) (z t)`
on `[0, ∞)`. -/
theorem continuousOn_deriv_x [IsTrafficNetwork Q o d] [∀ e, IsFlowDensity (φ e)]
    (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z) :
    ContinuousOn (fun t ↦ flowDrift Q o d lam (flowVec φ (x t)) (z t)) (Set.Ici 0) :=
  (contDiffOn_flowDrift o d lam).continuousOn.comp
    (htraj.continuousOn_flowVec.prodMk htraj.continuousOn_z)
    fun _ ht ↦ ⟨trivial, htraj.z_pos ht⟩

/-- Continuity of `t ↦ perturbedBR h (latencyVec φ (flowVec φ (x t))) ...` on `[0, ∞)` when
`ωLink` is linkwise continuous on `subCapacity`. -/
theorem continuousOn_perturbedBR [∀ e, IsFlowDensity (φ e)]
    (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z)
    (hω : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e)))) :
    ContinuousOn
      (fun t ↦ perturbedBR h (latencyVec φ (flowVec φ (x t)))
        (decentralizedPolicy ωLink (flowVec φ (x t))))
      (Set.Ici 0) :=
  have hlat : ContinuousOn (fun t ↦ latencyVec φ (flowVec φ (x t))) (Set.Ici 0) :=
    (continuousOn_latencyVec φ).comp htraj.continuousOn_flowVec
      fun _ ht ↦ htraj.flowVec_mem_feasibleFlows ht
  have hpol : ContinuousOn (fun t ↦ decentralizedPolicy ωLink (flowVec φ (x t))) (Set.Ici 0) :=
    (continuousOn_decentralizedPolicy_of_continuousOn hω).comp htraj.continuousOn_flowVec
      fun _ ht ↦ htraj.flowVec_mem_feasibleFlows ht
  (continuous_perturbedBR h).comp_continuousOn (hlat.prodMk hpol)

/-- Continuity of the slow path-preference derivative on `[0, ∞)` when `ωLink` is linkwise
continuous on `subCapacity`. -/
theorem continuousOn_deriv_z_of_continuousOn [∀ e, IsFlowDensity (φ e)]
    (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z)
    (hω : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e)))) :
    ContinuousOn
      (fun t ↦ η • (perturbedBR h (latencyVec φ (flowVec φ (x t)))
        (decentralizedPolicy ωLink (flowVec φ (x t))) - z t))
      (Set.Ici 0) :=
  (continuous_const_smul η).comp_continuousOn
    ((htraj.continuousOn_perturbedBR hω).sub htraj.continuousOn_z)

/-- Continuity of the slow path-preference derivative on `[0, ∞)` under
`IsLocallyLipschitzLink φ ωLink`. -/
theorem continuousOn_deriv_z [∀ e, IsFlowDensity (φ e)]
    (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z)
    (hLip : IsLocallyLipschitzLink φ ωLink) :
    ContinuousOn
      (fun t ↦ η • (perturbedBR h (latencyVec φ (flowVec φ (x t)))
        (decentralizedPolicy ωLink (flowVec φ (x t))) - z t))
      (Set.Ici 0) :=
  htraj.continuousOn_deriv_z_of_continuousOn hLip.continuousOn

/-- Variation-of-constants identity on `[u, t] ⊆ [0, ∞)` for the slow path-preference equation
when `ωLink` is linkwise continuous on `subCapacity`. -/
theorem variation_of_constants [∀ e, IsFlowDensity (φ e)]
    (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z)
    (hω : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    Real.exp (η * (t - u)) • z t - z u =
      ∫ s in u..t, (η * Real.exp (η * (s - u))) •
        perturbedBR h (latencyVec φ (flowVec φ (x s)))
          (decentralizedPolicy ωLink (flowVec φ (x s))) :=
  voc_smul_integral hut (htraj.continuousOn_z.mono fun _ hs ↦ hu.trans hs.1)
    ((htraj.continuousOn_perturbedBR hω).mono fun _ hs ↦ hu.trans hs.1)
    fun _ hs ↦ htraj.hasDerivAt_z (lt_of_le_of_lt hu hs.1)

end IsClosedLoopTraj

end ClosedLoopTrajectory

/-! ### 3. Global Forward Existence and Uniqueness on Arbitrary Traffic Networks -/

section GlobalWellPosedness

/-- Coordinatewise nonnegative clamping `x ↦ (max (x_e) 0)_{e ∈ ι}` on `EuclideanSpace ℝ ι`. -/
private def clampNonneg {ι : Type*} (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun e ↦ max (x e) 0

@[simp]
private lemma clampNonneg_apply {ι : Type*} (x : EuclideanSpace ℝ ι) (e : ι) :
    clampNonneg x e = max (x e) 0 := rfl

private lemma clampNonneg_nonneg {ι : Type*} (x : EuclideanSpace ℝ ι) (e : ι) :
    0 ≤ clampNonneg x e := le_max_right _ _

private lemma clampNonneg_of_nonneg {ι : Type*} {x : EuclideanSpace ℝ ι} (hx : ∀ e, 0 ≤ x e) :
    clampNonneg x = x := by
  ext e; exact max_eq_left (hx e)

private lemma lipschitzWith_clampNonneg {ι : Type*} [Fintype ι] :
    LipschitzWith 1 (clampNonneg (ι := ι)) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq : ‖clampNonneg x₁ - clampNonneg x₂‖ ^ 2 ≤ ‖x₁ - x₂‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hle : |max (x₁ e) 0 - max (x₂ e) 0| ≤ |x₁ e - x₂ e| := by
      cases le_total (x₁ e) 0 <;> cases le_total (x₂ e) 0 <;>
        simp only [max_eq_left, max_eq_right, *] <;>
        exact abs_le.mpr ⟨by linarith [le_abs_self (x₁ e - x₂ e), neg_abs_le (x₁ e - x₂ e)],
          by linarith [le_abs_self (x₁ e - x₂ e), neg_abs_le (x₁ e - x₂ e)]⟩
    simpa only [PiLp.sub_apply, clampNonneg_apply, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) hle 2
  nlinarith [norm_nonneg (clampNonneg x₁ - clampNonneg x₂), norm_nonneg (x₁ - x₂)]

variable {V : Type*}

section AmbientVectorField

variable {Q : V → V → Type*} [Fintype V] [DecidableEq V]
  [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]

private noncomputable def clampedClosedLoopField (φ ωLink : Link Q → ℝ → ℝ)
    {o d : V} {lam : ℝ} (h : AdmissiblePerturbation Q (netCap φ) o d lam) (η : ℝ)
    (p : EuclideanSpace ℝ (Link Q) × EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    EuclideanSpace ℝ (Link Q) × EuclideanSpace ℝ (TauCeti.SimplePath Q o d) :=
  (flowDrift Q o d lam (flowVec φ (clampNonneg p.1)) p.2,
    η • (perturbedBR h (latencyVec φ (flowVec φ (clampNonneg p.1)))
      (decentralizedPolicy ωLink (flowVec φ (clampNonneg p.1))) - p.2))

private theorem locallyLipschitzOn_clampedClosedLoopField {o d : V} [IsTrafficNetwork Q o d]
    {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)] {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) (η : ℝ)
    (hLip : IsLocallyLipschitzLink φ ωLink)
    {U : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))}
    (hU_open : IsOpen U) (hU_pos : ∀ z ∈ U, ∀ γ, 0 < z γ) :
    LocallyLipschitzOn
      ((Set.univ : Set (EuclideanSpace ℝ (Link Q))) ×ˢ U)
      (clampedClosedLoopField φ ωLink h η) := by
  let Ω : Set (EuclideanSpace ℝ (Link Q) × EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :=
    Set.univ ×ˢ U
  intro p₀ hp₀
  obtain ⟨r, hr_pos, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU_open.mem_nhds hp₀.2)
  let B : Set (EuclideanSpace ℝ (Link Q) × EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :=
    Metric.closedBall p₀ r
  have hB_nhds : B ∈ 𝓝[Ω] p₀ := nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p₀ hr_pos)
  have hB_prod : B = Metric.closedBall p₀.1 r ×ˢ Metric.closedBall p₀.2 r :=
    (closedBall_prod_same p₀.1 p₀.2 r).symm
  let R : ℝ := ‖p₀.1‖ + r
  have hR_nn : 0 ≤ R := add_nonneg (norm_nonneg _) hr_pos.le
  let c : Link Q → ℝ := fun e ↦ φ e R
  have hc_sub : ∀ e, c e ∈ subCapacity (linkCapacity (φ e)) :=
    fun _ ↦ mem_subCapacity_of_nonneg hR_nn
  obtain ⟨K_φ, hyMap_lip⟩ : ∃ K_φ : ℝ≥0,
      LipschitzWith K_φ (fun x : EuclideanSpace ℝ (Link Q) ↦ flowVec φ (clampNonneg x)) := by
    refine ⟨Finset.univ.sup fun e ↦ Real.toNNReal (derivWithin (φ e) (Set.Ici 0) 0),
      LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
    exact ((lipschitzOnWith_flowVec φ).dist_le_mul (clampNonneg x₁) (clampNonneg_nonneg x₁)
      (clampNonneg x₂) (clampNonneg_nonneg x₂)).trans
      (mul_le_mul_of_nonneg_left
        (by simpa using lipschitzWith_clampNonneg.dist_le_mul x₁ x₂)
        (NNReal.coe_nonneg _))
  let yMap : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q) :=
    fun x ↦ flowVec φ (clampNonneg x)
  let Box : Set (EuclideanSpace ℝ (Link Q)) := {y | ∀ e, y e ∈ Set.Icc 0 (c e)}
  have hy_mem_Box : ∀ x ∈ Metric.closedBall p₀.1 r, yMap x ∈ Box := by
    intro x hx e
    have hxe : clampNonneg x e ≤ R := by
      have habs : |x e| ≤ R := by
        linarith [abs_apply_le_norm x e, norm_le_norm_sub_add x p₀.1,
          mem_closedBall_iff_norm.mp hx]
      exact max_le ((le_abs_self _).trans habs) hR_nn
    dsimp only [yMap, c, Box]
    rw [mem_ofPred_eq, flowVec_apply]
    exact ⟨flowDensity_nonneg (clampNonneg_nonneg x e),
      (IsFlowDensity.strictMonoOn (φ := φ e)).monotoneOn
        (clampNonneg_nonneg x e) hR_nn hxe⟩
  let Ky : Set (EuclideanSpace ℝ (Link Q)) := yMap '' Metric.closedBall p₀.1 r
  let Kz : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) := Metric.closedBall p₀.2 r
  have hK_prod : IsCompact (Ky ×ˢ Kz) :=
    ((isCompact_closedBall p₀.1 r).image hyMap_lip.continuous).prod
      (isCompact_closedBall p₀.2 r)
  have hK_sub : Ky ×ˢ Kz ⊆ Set.univ ×ˢ {z | ∀ γ, 0 < z γ} :=
    fun q hq ↦ ⟨trivial, hU_pos q.2 (hrU hq.2)⟩
  obtain ⟨L_drift, hL_drift⟩ :=
    exists_lipschitzOnWith_flowDrift_of_isCompact o d lam hK_prod hK_sub
  obtain ⟨K_lat, hK_lat⟩ := exists_lipschitzOnWith_latencyVec φ hc_sub
  obtain ⟨K_ω, hK_ω⟩ := hLip.exists_lipschitzOnWith_decentralizedPolicy hc_sub
  let C_BR : ℝ := ‖pathCost Q o d‖ / h.strongConvexModulus
  have hC_BR_nn : 0 ≤ C_BR := div_nonneg (norm_nonneg _) h.strongConvex_pos.le
  let K₁_r : ℝ := (L_drift : ℝ) * ((K_φ : ℝ) + 1)
  let K₂_r : ℝ := |η| * (C_BR * ((K_lat : ℝ) + (K_ω : ℝ)) * (K_φ : ℝ) + 1)
  let K_tot : ℝ := max K₁_r K₂_r
  have hK_tot_nn : 0 ≤ K_tot := le_max_of_le_left (by positivity)
  refine ⟨Real.toNNReal K_tot, B, hB_nhds,
    LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  rw [Real.coe_toNNReal K_tot hK_tot_nn, Prod.dist_eq, max_le_iff]
  let d_p : ℝ := dist p₁ p₂
  have hd_nn : 0 ≤ d_p := dist_nonneg
  have hd1 : dist p₁.1 p₂.1 ≤ d_p := by dsimp [d_p]; rw [Prod.dist_eq]; exact le_max_left _ _
  have hd2 : dist p₁.2 p₂.2 ≤ d_p := by dsimp [d_p]; rw [Prod.dist_eq]; exact le_max_right _ _
  have hdy : dist (yMap p₁.1) (yMap p₂.1) ≤ (K_φ : ℝ) * d_p :=
    (hyMap_lip.dist_le_mul p₁.1 p₂.1).trans
      (mul_le_mul_of_nonneg_left hd1 (NNReal.coe_nonneg _))
  have hp₁' : p₁.1 ∈ Metric.closedBall p₀.1 r ∧ p₁.2 ∈ Metric.closedBall p₀.2 r := by
    rwa [hB_prod] at hp₁
  have hp₂' : p₂.1 ∈ Metric.closedBall p₀.1 r ∧ p₂.2 ∈ Metric.closedBall p₀.2 r := by
    rwa [hB_prod] at hp₂
  refine ⟨?_, ?_⟩
  · have hpair_d : dist (yMap p₁.1, p₁.2) (yMap p₂.1, p₂.2) ≤ ((K_φ : ℝ) + 1) * d_p := by
      rw [Prod.dist_eq]
      exact max_le (hdy.trans (by nlinarith [NNReal.coe_nonneg K_φ]))
        (hd2.trans (by nlinarith [NNReal.coe_nonneg K_φ]))
    calc dist (flowDrift Q o d lam (yMap p₁.1) p₁.2) (flowDrift Q o d lam (yMap p₂.1) p₂.2)
        ≤ (L_drift : ℝ) * dist (yMap p₁.1, p₁.2) (yMap p₂.1, p₂.2) :=
          hL_drift.dist_le_mul (yMap p₁.1, p₁.2) ⟨Set.mem_image_of_mem yMap hp₁'.1, hp₁'.2⟩
            (yMap p₂.1, p₂.2) ⟨Set.mem_image_of_mem yMap hp₂'.1, hp₂'.2⟩
      _ ≤ (L_drift : ℝ) * (((K_φ : ℝ) + 1) * d_p) :=
          mul_le_mul_of_nonneg_left hpair_d (NNReal.coe_nonneg _)
      _ = K₁_r * d_p := by ring
      _ ≤ K_tot * d_p := mul_le_mul_of_nonneg_right (le_max_left _ _) hd_nn
  · let F₁ := perturbedBR h (latencyVec φ (yMap p₁.1)) (decentralizedPolicy ωLink (yMap p₁.1))
    let F₂ := perturbedBR h (latencyVec φ (yMap p₂.1)) (decentralizedPolicy ωLink (yMap p₂.1))
    have hlat_d : ‖latencyVec φ (yMap p₁.1) - latencyVec φ (yMap p₂.1)‖ ≤
        (K_lat : ℝ) * ((K_φ : ℝ) * d_p) := by
      rw [← dist_eq_norm]
      exact (hK_lat.dist_le_mul _ (hy_mem_Box _ hp₁'.1) _ (hy_mem_Box _ hp₂'.1)).trans
        (mul_le_mul_of_nonneg_left hdy (NNReal.coe_nonneg _))
    have hω_d : ‖decentralizedPolicy ωLink (yMap p₁.1) -
        decentralizedPolicy ωLink (yMap p₂.1)‖ ≤ (K_ω : ℝ) * ((K_φ : ℝ) * d_p) := by
      rw [← dist_eq_norm]
      exact (hK_ω.dist_le_mul _ (hy_mem_Box _ hp₁'.1) _ (hy_mem_Box _ hp₂'.1)).trans
        (mul_le_mul_of_nonneg_left hdy (NNReal.coe_nonneg _))
    have hF_d : ‖F₁ - F₂‖ ≤ C_BR * ((K_lat : ℝ) + (K_ω : ℝ)) * (K_φ : ℝ) * d_p :=
      (norm_perturbedBR_sub_le h _ _ _ _).trans <| by
        calc C_BR * (‖latencyVec φ (yMap p₁.1) - latencyVec φ (yMap p₂.1)‖ +
              ‖decentralizedPolicy ωLink (yMap p₁.1) - decentralizedPolicy ωLink (yMap p₂.1)‖)
            ≤ C_BR * ((K_lat : ℝ) * ((K_φ : ℝ) * d_p) + (K_ω : ℝ) * ((K_φ : ℝ) * d_p)) :=
              mul_le_mul_of_nonneg_left (add_le_add hlat_d hω_d) hC_BR_nn
          _ = C_BR * ((K_lat : ℝ) + (K_ω : ℝ)) * (K_φ : ℝ) * d_p := by ring
    change dist (η • (F₁ - p₁.2)) (η • (F₂ - p₂.2)) ≤ K_tot * d_p
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, sub_sub_sub_comm]
    have hdiff_d : ‖(F₁ - F₂) - (p₁.2 - p₂.2)‖ ≤
        (C_BR * ((K_lat : ℝ) + (K_ω : ℝ)) * (K_φ : ℝ) + 1) * d_p := by
      have h2 : ‖p₁.2 - p₂.2‖ ≤ d_p := dist_eq_norm p₁.2 p₂.2 ▸ hd2
      linarith [norm_sub_le (F₁ - F₂) (p₁.2 - p₂.2)]
    calc |η| * ‖(F₁ - F₂) - (p₁.2 - p₂.2)‖
        ≤ |η| * ((C_BR * ((K_lat : ℝ) + (K_ω : ℝ)) * (K_φ : ℝ) + 1) * d_p) :=
          mul_le_mul_of_nonneg_left hdiff_d (abs_nonneg η)
      _ = K₂_r * d_p := by ring
      _ ≤ K_tot * d_p := mul_le_mul_of_nonneg_right (le_max_right _ _) hd_nn

end AmbientVectorField

private def ambientOpenPathSet {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (φ : Link Q → ℝ → ℝ) (o d : V) :
    Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :=
  {z | ∀ γ, 0 < z γ} ∩ {z | ∀ e, ENNReal.ofReal (eqFlow Q o d z e) < netCap φ e}

private lemma isOpen_ambientOpenPathSet {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (φ : Link Q → ℝ → ℝ)
    [∀ e, IsFlowDensity (φ e)] (o d : V) :
    IsOpen (ambientOpenPathSet φ o d) := by
  refine (isOpen_posPathPrefs Q o d).inter ?_
  have heq : {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) |
      ∀ e, ENNReal.ofReal (eqFlow Q o d z e) < netCap φ e} =
      ⋂ e : Link Q, {z | ENNReal.ofReal (eqFlow Q o d z e) < netCap φ e} := by
    ext z; simp
  rw [heq]
  refine isOpen_iInter_of_finite fun e ↦ ?_
  by_cases htop : netCap φ e = ⊤
  · have huniv : {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) |
        ENNReal.ofReal (eqFlow Q o d z e) < netCap φ e} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun z ↦ htop ▸ ENNReal.ofReal_lt_top
    rw [huniv]
    exact isOpen_univ
  · have hpos : 0 < (netCap φ e).toReal := ENNReal.toReal_pos (netCap_pos φ e).ne' htop
    have heq_e : {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) |
        ENNReal.ofReal (eqFlow Q o d z e) < netCap φ e} =
        (fun z ↦ eqFlow Q o d z e) ⁻¹' Set.Iio (netCap φ e).toReal := by
      ext z
      by_cases hnn : 0 ≤ eqFlow Q o d z e
      · exact ENNReal.ofReal_lt_iff_lt_toReal hnn htop
      · have hneg : eqFlow Q o d z e < 0 := not_le.mp hnn
        change ENNReal.ofReal (eqFlow Q o d z e) < netCap φ e ↔
          eqFlow Q o d z e < (netCap φ e).toReal
        rw [ENNReal.ofReal_eq_zero.mpr hneg.le]
        exact iff_of_true (netCap_pos φ e) (hneg.trans hpos)
    rw [heq_e]
    exact isOpen_Iio.preimage ((EuclideanSpace.proj (𝕜 := ℝ) e).continuous.comp
      (eqFlow Q o d).continuous)

private lemma openPathPrefs_eq_ambient_inter_sum {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (φ : Link Q → ℝ → ℝ)
    (o d : V) (lam : ℝ) :
    openPathPrefs Q (netCap φ) o d lam =
      ambientOpenPathSet φ o d ∩ {z | ∑ γ, z γ = lam} := by
  ext z
  rw [Set.mem_inter_iff, mem_openPathPrefs_iff, mem_feasiblePathPrefs_iff,
    mem_pathSimplex_iff, mem_feasibleFlows_iff]
  change (((∀ γ, 0 ≤ z γ) ∧ ∑ γ, z γ = lam) ∧
      ∀ e, 0 ≤ eqFlow Q o d z e ∧ ENNReal.ofReal (eqFlow Q o d z e) < netCap φ e) ∧
      (∀ γ, 0 < z γ) ↔
    ((∀ γ, 0 < z γ) ∧ ∀ e, ENNReal.ofReal (eqFlow Q o d z e) < netCap φ e) ∧ ∑ γ, z γ = lam
  refine ⟨fun ⟨⟨⟨_, hsum⟩, hlt⟩, hpos⟩ ↦ ⟨⟨hpos, fun e ↦ (hlt e).2⟩, hsum⟩,
    fun ⟨⟨hpos, hlt⟩, hsum⟩ ↦ ?_⟩
  have hnn : ∀ γ, 0 ≤ z γ := fun γ ↦ (hpos γ).le
  exact ⟨⟨⟨hnn, hsum⟩, fun e ↦ ⟨eqFlow_nonneg hnn e, hlt e⟩⟩, hpos⟩

/-- **Global forward existence of closed-loop trajectories**: on any (possibly cyclic) multigraph
traffic network with throughput `0 ≤ lam`, slow rate `0 < η`, locally Lipschitz link tolls
`ωLink`, initial link densities `x₀ ≥ 0`, and initial path preference
`z₀ ∈ openPathPrefs Q (netCap φ) o d lam`, there exists a global forward trajectory `(x, z)` on
`[0, ∞)` satisfying `IsClosedLoopTraj φ ωLink h η x₀ z₀ x z`. -/
theorem exists_closedLoopTraj {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)] {lam η : ℝ}
    (hlam : 0 ≤ lam) (hη : 0 < η) (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    (hLip : IsLocallyLipschitzLink φ ωLink)
    {x₀ : EuclideanSpace ℝ (Link Q)} (hx₀ : ∀ e, 0 ≤ x₀ e)
    {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz₀ : z₀ ∈ openPathPrefs Q (netCap φ) o d lam) :
    ∃ (x : ℝ → EuclideanSpace ℝ (Link Q))
      (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
      IsClosedLoopTraj φ ωLink h η x₀ z₀ x z := by
  let U : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) := ambientOpenPathSet φ o d
  have hU_open : IsOpen U := isOpen_ambientOpenPathSet φ o d
  have hopen_U : openPathPrefs Q (netCap φ) o d lam = U ∩ {z | ∑ γ, z γ = lam} :=
    openPathPrefs_eq_ambient_inter_sum φ o d lam
  let Ω : Set (EuclideanSpace ℝ (Link Q) × EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :=
    Set.univ ×ˢ U
  have hΩ_open : IsOpen Ω := isOpen_univ.prod hU_open
  let v := clampedClosedLoopField φ ωLink h η
  have hv_lip : LocallyLipschitzOn Ω v :=
    locallyLipschitzOn_clampedClosedLoopField h η hLip hU_open fun _ hz ↦ hz.1
  have hz₀_U : z₀ ∈ U := by have hz₀' := hz₀; rw [hopen_U] at hz₀'; exact hz₀'.1
  have hz₀_sum : ∑ γ, z₀ γ = lam := by have hz₀' := hz₀; rw [hopen_U] at hz₀'; exact hz₀'.2
  have hinv_Ico : ∀ {T : ℝ} {p : ℝ →
      EuclideanSpace ℝ (Link Q) × EuclideanSpace ℝ (TauCeti.SimplePath Q o d)},
      ODE.IsForwardODESolIco v Ω (x₀, z₀) T p →
      ∀ t ∈ Set.Ico 0 T,
        (∀ e, 0 ≤ (p t).1 e) ∧ (p t).2 ∈ openPathPrefs Q (netCap φ) o d lam := by
    intro T p hp
    have hp0_x : (p 0).1 = x₀ := congrArg Prod.fst hp.apply_zero
    have hp0_z : (p 0).2 = z₀ := congrArg Prod.snd hp.apply_zero
    have hz_open : ∀ t ∈ Set.Ico 0 T, (p t).2 ∈ openPathPrefs Q (netCap φ) o d lam := by
      intro t ht
      rw [hopen_U]; refine ⟨(hp.mem_domain ht).2, ?_⟩
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · rw [hp0_z]; exact hz₀_sum
      · let sumL : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) →L[ℝ] ℝ :=
          ∑ γ : TauCeti.SimplePath Q o d, EuclideanSpace.proj γ
        let g : ℝ → ℝ := fun s ↦ Real.exp (η * s) * (sumL (p s).2 - lam)
        have hp_cont : ContinuousOn p (Set.Icc 0 t) :=
          hp.continuousOn.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
        have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
            (((sumL.continuous.comp continuous_snd).comp_continuousOn hp_cont).sub
              continuousOn_const)
        have hg_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g 0 s := by
          intro s hs
          have hs_Ioo : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
          have hdz : HasDerivAt (fun r ↦ (p r).2) (v (p s)).2 s :=
            hasDerivAt_snd (hp.hasDerivAt hs_Ioo)
          have hd_sum : HasDerivAt (fun r ↦ sumL (p r).2 - lam) (sumL (v (p s)).2) s :=
            (hasDerivAt_clm_comp sumL hdz).sub_const lam
          let F_s := perturbedBR h (latencyVec φ (flowVec φ (clampNonneg (p s).1)))
            (decentralizedPolicy ωLink (flowVec φ (clampNonneg (p s).1)))
          have hsum_F : sumL F_s = lam := by
            have hF_sim := h.dom_subset_pathSimplex (perturbedBR_mem_dom h
              (latencyVec φ (flowVec φ (clampNonneg (p s).1)))
              (decentralizedPolicy ωLink (flowVec φ (clampNonneg (p s).1))))
            simpa [sumL, F_s] using ((mem_pathSimplex_iff Q o d lam _).mp hF_sim).2
          have hsum_v : sumL (v (p s)).2 = -η * (sumL (p s).2 - lam) := by
            change sumL (η • (F_s - (p s).2)) = _
            rw [map_smul, map_sub, smul_eq_mul, hsum_F]; ring
          refine ((hasDerivAt_exp_const_mul η s).mul hd_sum).congr_deriv ?_
          rw [hsum_v]; ring
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g ht_pos hg_cont
          fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt
        rw [(hg_deriv c hc).deriv, eq_div_iff (sub_pos.mpr ht_pos).ne', zero_mul] at hslope
        have hg0 : g 0 = 0 := by dsimp [g, sumL]; rw [hp0_z]; simp [hz₀_sum]
        have hgt : g t = 0 := by linarith
        have hsub0 : sumL (p t).2 - lam = 0 :=
          (mul_eq_zero.mp hgt).resolve_left (Real.exp_ne_zero _)
        simpa [sumL] using sub_eq_zero.mp hsub0
    have hx_nn : ∀ t ∈ Set.Ico 0 T, ∀ e, 0 ≤ (p t).1 e := by
      intro t ht e
      by_contra hneg_not
      have hxt_neg : (p t).1 e < 0 := not_le.mp hneg_not
      have ht_pos : 0 < t := by
        rcases ht.1.eq_or_lt with rfl | hpos
        · rw [hp0_x] at hxt_neg; exact absurd hxt_neg (not_lt.mpr (hx₀ e))
        · exact hpos
      let f : ℝ → ℝ := fun s ↦ (p s).1 e
      have hf_cont : ContinuousOn f (Set.Icc 0 t) :=
        ((EuclideanSpace.proj e).continuous.comp continuous_fst).comp_continuousOn
          (hp.continuousOn.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩)
      let S : Set ℝ := Set.Icc 0 t ∩ f ⁻¹' Set.Ici 0
      have hS_closed : IsClosed S :=
        hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have h0S : (0 : ℝ) ∈ S :=
        ⟨⟨le_rfl, ht_pos.le⟩, show 0 ≤ (p 0).1 e by rw [hp0_x]; exact hx₀ e⟩
      have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
      let tStar : ℝ := sSup S
      have htStar_mem : tStar ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
      have hftStar_nn : 0 ≤ f tStar := htStar_mem.2
      have htStar_lt : tStar < t := lt_of_le_of_ne htStar_mem.1.2 fun heq ↦ by
        rw [heq] at hftStar_nn; exact hxt_neg.not_ge hftStar_nn
      have hf_neg_Ioo : ∀ s ∈ Set.Ioo tStar t, f s < 0 := by
        intro s hs; by_contra hs_nn
        exact hs.1.not_ge (le_csSup hS_bdd ⟨⟨htStar_mem.1.1.trans hs.1.le, hs.2.le⟩,
          not_lt.mp hs_nn⟩)
      have hf_deriv_nn : ∀ s ∈ Set.Ioo tStar t,
          ∃ d_s : ℝ, 0 ≤ d_s ∧ HasDerivAt f d_s s := by
        intro s hs
        have hs_Ioo : s ∈ Set.Ioo 0 T := ⟨lt_of_le_of_lt htStar_mem.1.1 hs.1, hs.2.trans ht.2⟩
        have hdf : HasDerivAt f ((v (p s)).1 e) s :=
          hasDerivAt_clm_comp (EuclideanSpace.proj e) (hasDerivAt_fst (hp.hasDerivAt hs_Ioo))
        refine ⟨(v (p s)).1 e, ?_, hdf⟩
        let y_s := flowVec φ (clampNonneg (p s).1)
        have hy_nn : ∀ j, 0 ≤ y_s j := fun j ↦ by
          dsimp [y_s]; rw [flowVec_apply]; exact flowDensity_nonneg (clampNonneg_nonneg _ j)
        have hy_zero : y_s e = 0 := by
          dsimp [y_s]
          rw [flowVec_apply, clampNonneg_apply, max_eq_right (hf_neg_Ioo s hs).le,
            IsFlowDensity.map_zero (φ := φ e)]
        have hz_nn : ∀ γ, 0 ≤ (p s).2 γ := fun γ ↦
          ((hp.mem_domain (Set.Ioo_subset_Ico_self hs_Ioo)).2.1 γ).le
        exact flowDrift_nonneg_of_eq_zero hlam hy_nn hz_nn hy_zero
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f htStar_lt
        (hf_cont.mono (Set.Icc_subset_Icc_left htStar_mem.1.1))
        fun s hs ↦ let ⟨_, _, hd⟩ := hf_deriv_nn s hs; hd.differentiableAt.differentiableWithinAt
      obtain ⟨d_c, hd_nn, hdc⟩ := hf_deriv_nn c hc
      rw [hdc.deriv] at hslope
      have hneg_slope : (f t - f tStar) / (t - tStar) < 0 :=
        div_neg_of_neg_of_pos (by linarith [hftStar_nn, show f t < 0 from hxt_neg])
          (sub_pos.mpr htStar_lt)
      linarith
    exact fun t ht ↦ ⟨hx_nn t ht, hz_open t ht⟩
  have hinit_Ω : (x₀, z₀) ∈ Ω := ⟨trivial, hz₀_U⟩
  rcases ODE.exists_globalForwardODESol_or_compact_exit hΩ_open hv_lip hinit_Ω with
    ⟨p, hp_glob, _⟩ | ⟨T_max, hT_pos, p, _, hp_max, _, hexit⟩
  · let x : ℝ → EuclideanSpace ℝ (Link Q) := fun t ↦ (p t).1
    let z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d) := fun t ↦ (p t).2
    have hinv_glob : ∀ t ≥ 0, (∀ e, 0 ≤ x t e) ∧ z t ∈ openPathPrefs Q (netCap φ) o d lam :=
      fun t ht ↦ hinv_Ico (hp_glob.restrict_Ico (by linarith : 0 < t + 1)) t ⟨ht, by linarith⟩
    refine ⟨x, z, congrArg Prod.fst hp_glob.apply_zero, congrArg Prod.snd hp_glob.apply_zero,
      fun t ht ↦ (hinv_glob t ht).1, fun t ht ↦ (hinv_glob t ht).2,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hdx := ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt).comp_hasDerivWithinAt t
        (hp_glob.hasDerivWithinAt ht)
      have hclamp : clampNonneg (x t) = x t := clampNonneg_of_nonneg (hinv_glob t ht).1
      simpa [Function.comp_def, x, z, v, clampedClosedLoopField, hclamp] using hdx
    · have hdz := ((ContinuousLinearMap.snd ℝ _ _).hasFDerivAt).comp_hasDerivWithinAt t
        (hp_glob.hasDerivWithinAt ht)
      have hclamp : clampNonneg (x t) = x t := clampNonneg_of_nonneg (hinv_glob t ht).1
      simpa [Function.comp_def, x, z, v, clampedClosedLoopField, hclamp] using hdz
  · exfalso
    let x : ℝ → EuclideanSpace ℝ (Link Q) := fun t ↦ (p t).1
    let z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d) := fun t ↦ (p t).2
    have hinv := hinv_Ico hp_max
    have hx0 : x 0 = x₀ := congrArg Prod.fst hp_max.apply_zero
    have hz0 : z 0 = z₀ := congrArg Prod.snd hp_max.apply_zero
    let X_max : ℝ := (∑ e : Link Q, x₀ e) + lam * T_max
    have hX_max_nn : 0 ≤ X_max :=
      add_nonneg (Finset.sum_nonneg fun e _ ↦ hx₀ e) (mul_nonneg hlam hT_pos.le)
    have hx_le : ∀ t ∈ Set.Ico 0 T_max, ∀ e, x t e ≤ X_max := by
      intro t ht e
      have hsum_le : ∑ j : Link Q, x t j ≤ (∑ j : Link Q, x₀ j) + lam * t := by
        rcases ht.1.eq_or_lt with rfl | ht_pos
        · simp [hx0]
        · let sumX : EuclideanSpace ℝ (Link Q) →L[ℝ] ℝ := ∑ j : Link Q, EuclideanSpace.proj j
          let q : ℝ → ℝ := fun s ↦ sumX (x s) - lam * s
          have hp_cont : ContinuousOn p (Set.Icc 0 t) :=
            hp_max.continuousOn.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
          have hq_cont : ContinuousOn q (Set.Icc 0 t) :=
            ((sumX.continuous.comp continuous_fst).comp_continuousOn hp_cont).sub
              (continuousOn_const.mul continuousOn_id)
          have hq_deriv : ∀ s ∈ Set.Ioo 0 t, ∃ d_s : ℝ, d_s ≤ 0 ∧ HasDerivAt q d_s s := by
            intro s hs
            have hs_Ioo : s ∈ Set.Ioo 0 T_max := ⟨hs.1, hs.2.trans ht.2⟩
            have hdx : HasDerivAt x (v (p s)).1 s := hasDerivAt_fst (hp_max.hasDerivAt hs_Ioo)
            have hdq : HasDerivAt q (sumX (v (p s)).1 - lam) s :=
              (((hasDerivAt_clm_comp sumX hdx).sub
                ((hasDerivAt_id' s).const_mul lam)).congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
            have hsum_v : sumX (v (p s)).1 ≤ lam := by
              have hval : sumX (v (p s)).1 = ∑ j : Link Q,
                  flowDrift Q o d lam (flowVec φ (clampNonneg (p s).1)) (z s) j := by
                simp [sumX, v, clampedClosedLoopField, z]
              rw [hval]; exact sum_flowDrift_le_lam lam (fun j ↦ by
                rw [flowVec_apply]; exact flowDensity_nonneg (clampNonneg_nonneg _ j)) (z s)
            exact ⟨sumX (v (p s)).1 - lam, sub_nonpos.mpr hsum_v, hdq⟩
          obtain ⟨s₀, hs₀, hslope⟩ := exists_deriv_eq_slope q ht_pos hq_cont
            fun s hs ↦ let ⟨_, _, hd⟩ := hq_deriv s hs; hd.differentiableAt.differentiableWithinAt
          obtain ⟨d_s₀, hd_np, hds₀⟩ := hq_deriv s₀ hs₀
          rw [hds₀.deriv, eq_div_iff (sub_pos.mpr ht_pos).ne', sub_zero] at hslope
          have hq_t : q t = (∑ j : Link Q, x t j) - lam * t := by simp [q, sumX]
          have hq_0 : q 0 = ∑ j : Link Q, x₀ j := by simp [q, sumX, hx0]
          nlinarith [ht_pos]
      calc x t e ≤ ∑ j : Link Q, x t j :=
            Finset.single_le_sum (fun j _ ↦ (hinv t ht).1 j) (Finset.mem_univ e)
        _ ≤ (∑ j : Link Q, x₀ j) + lam * t := hsum_le
        _ ≤ X_max := by dsimp [X_max]; linarith [mul_le_mul_of_nonneg_left ht.2.le hlam]
    let R_x : ℝ := (Fintype.card (Link Q) : ℝ) * X_max
    let K_x : Set (EuclideanSpace ℝ (Link Q)) := Metric.closedBall 0 R_x
    have hx_mem_Kx : ∀ t ∈ Set.Ico 0 T_max, x t ∈ K_x := fun t ht ↦ by
      rw [mem_closedBall_zero_iff]
      calc ‖x t‖ ≤ ∑ e : Link Q, |x t e| := norm_le_sum_abs_euclideanSpace (x t)
        _ ≤ ∑ _ : Link Q, X_max := Finset.sum_le_sum fun e _ ↦ by
            rw [abs_of_nonneg ((hinv t ht).1 e)]; exact hx_le t ht e
        _ = R_x := by simp [R_x, Finset.sum_const, nsmul_eq_mul]
    let c_max : Link Q → ℝ := fun e ↦ φ e X_max
    have hc_max : ∀ e, c_max e ∈ subCapacity (linkCapacity (φ e)) :=
      fun _ ↦ mem_subCapacity_of_nonneg hX_max_nn
    obtain ⟨K_lat, hK_lat⟩ := exists_lipschitzOnWith_latencyVec φ hc_max
    obtain ⟨K_ω, hK_ω⟩ := hLip.exists_lipschitzOnWith_decentralizedPolicy hc_max
    let Y_max : ℝ := ∑ e : Link Q, c_max e
    let S_max : ℝ := ‖latencyVec φ 0‖ + ‖decentralizedPolicy ωLink 0‖ +
      ((K_lat : ℝ) + (K_ω : ℝ)) * Y_max
    let R_max : ℝ := ‖pathCost Q o d‖ * S_max
    obtain ⟨K_F, hKF_int, hKF_comp, hKF_conv, hKF_sub⟩ :=
      h.exists_compact_convex_sublevel_projGrad R_max
    let F : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d) := fun s ↦
      perturbedBR h (latencyVec φ (flowVec φ (x s))) (decentralizedPolicy ωLink (flowVec φ (x s)))
    have hF_mem_KF : ∀ s ∈ Set.Ico 0 T_max, F s ∈ K_F := by
      intro s hs; apply hKF_sub; refine ⟨perturbedBR_mem_intDom h _ _, ?_⟩
      let y_s := flowVec φ (x s)
      have hy_box : ∀ e, y_s e ∈ Set.Icc 0 (c_max e) := fun e ↦ by
        dsimp [y_s, c_max]; rw [flowVec_apply]
        exact ⟨flowDensity_nonneg ((hinv s hs).1 e),
          (IsFlowDensity.strictMonoOn (φ := φ e)).monotoneOn ((hinv s hs).1 e) hX_max_nn
            (hx_le s hs e)⟩
      have h0_box : ∀ e, (0 : EuclideanSpace ℝ (Link Q)) e ∈ Set.Icc 0 (c_max e) :=
        fun e ↦ ⟨le_rfl, flowDensity_nonneg hX_max_nn⟩
      have hy_norm : ‖y_s‖ ≤ Y_max :=
        (norm_le_sum_abs_euclideanSpace y_s).trans <| Finset.sum_le_sum fun e _ ↦ by
          rw [abs_of_nonneg (hy_box e).1]; exact (hy_box e).2
      have hlat_le : ‖latencyVec φ y_s‖ ≤ ‖latencyVec φ 0‖ + (K_lat : ℝ) * Y_max := by
        have hd := hK_lat.dist_le_mul y_s hy_box 0 h0_box
        rw [dist_eq_norm, dist_zero_right] at hd
        linarith [norm_le_norm_sub_add (latencyVec φ y_s) (latencyVec φ 0),
          mul_le_mul_of_nonneg_left hy_norm (NNReal.coe_nonneg K_lat)]
      have hω_le : ‖decentralizedPolicy ωLink y_s‖ ≤
          ‖decentralizedPolicy ωLink 0‖ + (K_ω : ℝ) * Y_max := by
        have hd := hK_ω.dist_le_mul y_s hy_box 0 h0_box
        rw [dist_eq_norm, dist_zero_right] at hd
        linarith [norm_le_norm_sub_add (decentralizedPolicy ωLink y_s)
          (decentralizedPolicy ωLink 0),
          mul_le_mul_of_nonneg_left hy_norm (NNReal.coe_nonneg K_ω)]
      have hl_w : ‖latencyVec φ y_s + decentralizedPolicy ωLink y_s‖ ≤ S_max :=
        (norm_add_le _ _).trans (by dsimp [S_max]; linarith)
      rw [projGrad_perturbedBR, norm_neg]
      exact (norm_simplexProj_le _ _).trans (((pathCost Q o d).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hl_w (norm_nonneg _)))
    let K_z : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) := convexHull ℝ (insert z₀ K_F)
    have hKz_comp : IsCompact K_z := (hKF_comp.insert z₀).convexHull
    have hKz_conv : Convex ℝ K_z := convex_convexHull ℝ _
    have hKz_open : K_z ⊆ openPathPrefs Q (netCap φ) o d lam :=
      convexHull_min (Set.insert_subset hz₀ fun _ hw ↦ h.intDom_subset_open (hKF_int hw))
        (convex_openPathPrefs Q (netCap φ) o d lam)
    have hz_mem_Kz : ∀ t ∈ Set.Ico 0 T_max, z t ∈ K_z := by
      intro t ht
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · rw [hz0]; exact subset_convexHull ℝ _ (Set.mem_insert z₀ K_F)
      · have hp_cont : ContinuousOn p (Set.Icc 0 t) :=
          hp_max.continuousOn.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
        have hy_cont : ContinuousOn (fun s ↦ flowVec φ (x s)) (Set.Icc 0 t) :=
          (continuousOn_flowVec φ).comp (continuous_fst.comp_continuousOn hp_cont)
            fun s hs ↦ (hinv s ⟨hs.1, hs.2.trans_lt ht.2⟩).1
        have hy_feas : ∀ s ∈ Set.Icc 0 t, flowVec φ (x s) ∈ feasibleFlows (netCap φ) :=
          fun s hs ↦ flowVec_mem_feasibleFlows φ (hinv s ⟨hs.1, hs.2.trans_lt ht.2⟩).1
        have hF_cont : ContinuousOn F (Set.Icc 0 t) :=
          (continuous_perturbedBR h).comp_continuousOn
            (((continuousOn_latencyVec φ).comp hy_cont hy_feas).prodMk
              (hLip.continuousOn_decentralizedPolicy.comp hy_cont hy_feas))
        have hz_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt z (η • (F s - z s)) s := fun s hs ↦ by
          have hs_Ioo : s ∈ Set.Ioo 0 T_max := ⟨hs.1, hs.2.trans ht.2⟩
          have hclamp : clampNonneg (x s) = x s :=
            clampNonneg_of_nonneg (hinv s (Set.Ioo_subset_Ico_self hs_Ioo)).1
          exact (hasDerivAt_snd (hp_max.hasDerivAt hs_Ioo)).congr_deriv
            (by dsimp [v, clampedClosedLoopField, F]; rw [hclamp])
        have hz_cont : ContinuousOn z (Set.Icc 0 t) := continuous_snd.comp_continuousOn hp_cont
        have hvoc := voc_smul_integral (z := z) ht_pos.le hz_cont hF_cont hz_deriv
        simp only [sub_zero, hz0] at hvoc
        let w : ℝ → ℝ := fun s ↦ η * Real.exp (η * s)
        have hexp_cont : ContinuousOn (fun s ↦ Real.exp (η * s)) (Set.Icc 0 t) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        have hw_cont : ContinuousOn w (Set.Icc 0 t) := continuous_const.continuousOn.mul hexp_cont
        have hw_int_eq : (∫ s in (0 : ℝ)..t, w s) = Real.exp (η * t) - 1 := by simp [w]
        have hW_pos : 0 < ∫ s in (0 : ℝ)..t, w s := by
          rw [hw_int_eq, sub_pos, Real.one_lt_exp_iff]; exact mul_pos hη ht_pos
        let Δ := (∫ s in (0 : ℝ)..t, w s)⁻¹ • ∫ s in (0 : ℝ)..t, w s • F s
        have hΔ_KF : Δ ∈ K_F := weighted_average_mem_of_convex_isClosed hKF_conv
          hKF_comp.isClosed ht_pos.le hw_cont (fun _ _ ↦ mul_nonneg hη.le (Real.exp_pos _).le)
          hW_pos hF_cont fun s hs ↦ hF_mem_KF s ⟨hs.1, hs.2.trans_lt ht.2⟩
        have hzt_eq : z t = Real.exp (-η * t) • z₀ + (1 - Real.exp (-η * t)) • Δ := by
          have h1 : Real.exp (η * t) • z t = z₀ + (Real.exp (η * t) - 1) • Δ := by
            have hmul : (Real.exp (η * t) - 1) • Δ = ∫ s in (0 : ℝ)..t, w s • F s := by
              dsimp [Δ]; rw [hw_int_eq, smul_smul,
                mul_inv_cancel₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hη ht_pos))).ne',
                one_smul]
            rw [hmul, ← hvoc, add_sub_cancel]
          have h2 := congrArg (fun u ↦ Real.exp (-η * t) • u) h1
          simp only [smul_smul, ← Real.exp_add, show -η * t + η * t = 0 by ring, Real.exp_zero,
            one_smul, smul_add] at h2
          rw [h2]; congr 2
          rw [mul_sub, mul_one, ← Real.exp_add, show -η * t + η * t = 0 by ring, Real.exp_zero]
        rw [hzt_eq]
        exact hKz_conv (subset_convexHull ℝ _ (Set.mem_insert z₀ K_F))
          (subset_convexHull ℝ _ (Set.mem_insert_of_mem z₀ hΔ_KF)) (Real.exp_pos _).le
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) (by ring)
    have hK_sub_Ω : K_x ×ˢ K_z ⊆ Ω := fun q hq ↦
      ⟨trivial, by have hq' := hKz_open hq.2; rw [hopen_U] at hq'; exact hq'.1⟩
    obtain ⟨t₀, ht₀, hout⟩ :=
      hexit (K_x ×ˢ K_z) ((isCompact_closedBall 0 R_x).prod hKz_comp) hK_sub_Ω
    exact hout t₀ ⟨le_rfl, ht₀.2⟩ ⟨hx_mem_Kx t₀ ht₀, hz_mem_Kz t₀ ht₀⟩

/-- **Global forward uniqueness of closed-loop trajectories**: under
`IsLocallyLipschitzLink φ ωLink`, any two closed-loop trajectories with the same initial state
`(x₀, z₀)` coincide on `[0, ∞)`. -/
theorem closedLoopTraj_eqOn_Ici {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)] {lam η : ℝ}
    {h : AdmissiblePerturbation Q (netCap φ) o d lam}
    (hLip : IsLocallyLipschitzLink φ ωLink)
    {x₀ : EuclideanSpace ℝ (Link Q)} {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Link Q)}
    {z₁ z₂ : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (h₁ : IsClosedLoopTraj φ ωLink h η x₀ z₀ x₁ z₁)
    (h₂ : IsClosedLoopTraj φ ωLink h η x₀ z₀ x₂ z₂) :
    EqOn x₁ x₂ (Set.Ici 0) ∧ EqOn z₁ z₂ (Set.Ici 0) := by
  let U : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) := ambientOpenPathSet φ o d
  have hU_open : IsOpen U := isOpen_ambientOpenPathSet φ o d
  let Ω : Set (EuclideanSpace ℝ (Link Q) × EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :=
    Set.univ ×ˢ U
  let v := clampedClosedLoopField φ ωLink h η
  have hv_lip : LocallyLipschitzOn Ω v :=
    locallyLipschitzOn_clampedClosedLoopField h η hLip hU_open fun _ hz ↦ hz.1
  have to_sol : ∀ {x : ℝ → EuclideanSpace ℝ (Link Q)}
      {z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)},
      IsClosedLoopTraj φ ωLink h η x₀ z₀ x z →
      ODE.IsGlobalForwardODESol v Ω (x₀, z₀) (fun t ↦ (x t, z t)) := by
    intro x z htraj
    refine ⟨Prod.ext htraj.x_zero htraj.z_zero, fun t ht ↦ ⟨trivial, ?_⟩, fun t ht ↦ ?_⟩
    · have hz := htraj.z_mem_openPathPrefs ht
      rw [openPathPrefs_eq_ambient_inter_sum] at hz
      exact hz.1
    · have hclamp : clampNonneg (x t) = x t := clampNonneg_of_nonneg (htraj.x_nonneg ht)
      have hv_eq : v (x t, z t) =
          (flowDrift Q o d lam (flowVec φ (x t)) (z t),
            η • (perturbedBR h (latencyVec φ (flowVec φ (x t)))
              (decentralizedPolicy ωLink (flowVec φ (x t))) - z t)) := by
        simp [v, clampedClosedLoopField, hclamp]
      rw [hv_eq]
      exact (htraj.hasDerivWithinAt_x ht).prodMk (htraj.hasDerivWithinAt_z ht)
  have heq := ODE.eqOn_Ici_of_locallyLipschitzOn hv_lip (to_sol h₁) (to_sol h₂)
  exact ⟨fun t ht ↦ congrArg Prod.fst (heq ht), fun t ht ↦ congrArg Prod.snd (heq ht)⟩

end GlobalWellPosedness

/-! ### 4. Eventual Sub-Capacity Bound for Equilibrium Link Flows -/

section EquilibriumFlowBound

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
  [∀ u v, DecidableEq (Q u v)]

/-- Uniform strictly positive sub-capacity flow threshold `\overline{C}_e` associated with `(φ, h)`
(independent of `η`, `ωLink`, `x₀`, `z₀`). -/
noncomputable def overlineC (φ : Link Q → ℝ → ℝ) {o d : V} {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) (e : Link Q) : ℝ :=
  if netCap φ e = ⊤ then max lam 0 + 1
  else (sSup ((fun α ↦ eqFlow Q o d α e) '' h.dom) + (netCap φ e).toReal) / 2

/-- Definitional expansion of `overlineC`. -/
theorem overlineC_def (φ : Link Q → ℝ → ℝ) {o d : V} {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) (e : Link Q) :
    overlineC φ h e = if netCap φ e = ⊤ then max lam 0 + 1
      else (sSup ((fun α ↦ eqFlow Q o d α e) '' h.dom) + (netCap φ e).toReal) / 2 := by rfl

private theorem sSup_eqFlow_dom_mem {φ : Link Q → ℝ → ℝ} {o d : V} {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) (e : Link Q) :
    sSup ((fun α ↦ eqFlow Q o d α e) '' h.dom) ∈ (fun α ↦ eqFlow Q o d α e) '' h.dom := by
  have hcont : Continuous (fun α ↦ eqFlow Q o d α e) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) e).comp (eqFlow Q o d)).continuous
  exact (h.isCompact_dom.image hcont).sSup_mem (h.dom_nonempty.image _)

private theorem sSup_eqFlow_dom_mem_subCapacity {φ : Link Q → ℝ → ℝ} {o d : V} {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) (e : Link Q) :
    sSup ((fun α ↦ eqFlow Q o d α e) '' h.dom) ∈ subCapacity (linkCapacity (φ e)) := by
  obtain ⟨α₀, hα₀, heq⟩ := sSup_eqFlow_dom_mem h e
  rw [← heq]; have hfeas := h.dom_subset hα₀; rw [netCap_def] at hfeas
  exact eqFlow_mem_subCapacity_of_mem_feasiblePathPrefs hfeas e

/-- `overlineC φ h e` is strictly positive on every link `e`. -/
theorem overlineC_pos (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V} {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) (e : Link Q) : 0 < overlineC φ h e := by
  rw [overlineC_def]; split_ifs with htop
  · positivity
  · linarith [(mem_subCapacity.mp (sSup_eqFlow_dom_mem_subCapacity h e)).1,
      ENNReal.toReal_pos (netCap_pos φ e).ne' htop]

/-- `overlineC φ h e` belongs to `subCapacity (linkCapacity (φ e))` on every link `e`. -/
theorem overlineC_mem_subCapacity (φ : Link Q → ℝ → ℝ) {o d : V}
    {lam : ℝ} (h : AdmissiblePerturbation Q (netCap φ) o d lam) (e : Link Q) :
    overlineC φ h e ∈ subCapacity (linkCapacity (φ e)) := by
  rw [overlineC_def]; split_ifs with htop
  · rw [netCap_apply] at htop; rw [htop, subCapacity_top]; exact Set.mem_Ici.mpr (by positivity)
  · rw [netCap_apply] at htop ⊢
    have hm_sub := sSup_eqFlow_dom_mem_subCapacity h e
    rw [subCapacity_eq_Ico htop, Set.mem_Ico] at hm_sub ⊢
    exact ⟨by linarith [hm_sub.1], by linarith [hm_sub.2]⟩

/-- The supremum of `eqFlow Q o d α e` over `α ∈ h.dom` is strictly below `overlineC φ h e`. -/
theorem sSup_eqFlow_dom_lt_overlineC (φ : Link Q → ℝ → ℝ) {o d : V} {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) (e : Link Q) :
    sSup ((fun α ↦ eqFlow Q o d α e) '' h.dom) < overlineC φ h e := by
  obtain ⟨α₀, hα₀, heq⟩ := sSup_eqFlow_dom_mem h e
  rw [overlineC_def]; split_ifs with htop
  · linarith [eqFlow_le_lam (h.dom_subset_pathSimplex hα₀) e, le_max_left lam 0]
  · rw [netCap_apply] at htop ⊢
    have hm_sub := sSup_eqFlow_dom_mem_subCapacity h e
    rw [subCapacity_eq_Ico htop, Set.mem_Ico] at hm_sub
    linarith [hm_sub.2]

/-- Every `α ∈ h.dom` induces link flow strictly below `overlineC φ h e`. -/
theorem eqFlow_lt_overlineC_of_mem_dom (φ : Link Q → ℝ → ℝ) {o d : V} {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {α : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hα : α ∈ h.dom) (e : Link Q) :
    eqFlow Q o d α e < overlineC φ h e := by
  have hcont : Continuous (fun w ↦ eqFlow Q o d w e) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) e).comp (eqFlow Q o d)).continuous
  exact (le_csSup (h.isCompact_dom.image hcont).bddAbove (Set.mem_image_of_mem _ hα)).trans_lt
    (sSup_eqFlow_dom_lt_overlineC φ h e)

/-- **Lemma 4 (label: `limitatezzafpi`, uniform eventual sub-capacity bound on equilibrium link
flows)**: for any `0 ≤ lam` and `0 < η`, there exists `t₀ ≥ 0` (depending only on `φ`, `lam`, `h`,
`η`, and independent of `ωLink`, `x₀`, `z₀`) such that along every closed-loop trajectory `(x, z)`,
`eqFlow Q o d (z t) e ≤ overlineC φ h e` for all `t ≥ t₀` and all links `e`. -/
theorem lemma_limitatezzafpi [DecidableEq V] {o d : V} [IsTrafficNetwork Q o d]
    (φ : Link Q → ℝ → ℝ) {lam η : ℝ}
    (_hlam : 0 ≤ lam) (hη : 0 < η) (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    ∃ t₀ ≥ (0 : ℝ), ∀ (ωLink : Link Q → ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Link Q))
      (z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d))
      (x : ℝ → EuclideanSpace ℝ (Link Q))
      (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
      IsClosedLoopTraj φ ωLink h η x₀ z₀ x z →
      ∀ t ≥ t₀, ∀ e : Link Q, eqFlow Q o d (z t) e ≤ overlineC φ h e := by
  have hL_ne : (Finset.univ : Finset (Link Q)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (IsTrafficNetwork.nonempty_link (o := o) (d := d))
  let m : Link Q → ℝ := fun e ↦ sSup ((fun α ↦ eqFlow Q o d α e) '' h.dom)
  let ξ : Link Q → ℝ := fun e ↦ overlineC φ h e - m e
  have hξ_pos : ∀ e, 0 < ξ e := fun e ↦ sub_pos.mpr (sSup_eqFlow_dom_lt_overlineC φ h e)
  let ξ_min : ℝ := Finset.univ.inf' hL_ne ξ
  have hξ_min_pos : 0 < ξ_min := (Finset.lt_inf'_iff hL_ne).mpr fun e _ ↦ hξ_pos e
  let t₀ : ℝ := max 0 (η⁻¹ * Real.log ((lam + 1) / ξ_min))
  refine ⟨t₀, le_max_left _ _, fun ωLink x₀ z₀ x z htraj t ht e ↦ ?_⟩
  have ht_nn : 0 ≤ t := (le_max_left 0 _).trans ht
  have hm_nn : 0 ≤ m e := (mem_subCapacity.mp (sSup_eqFlow_dom_mem_subCapacity h e)).1
  have hrelax : Real.exp (η * t) * (eqFlow Q o d (z t) e - m e) ≤ lam + 1 := by
    rcases ht_nn.eq_or_lt with rfl | ht_pos
    · rw [mul_zero, Real.exp_zero, one_mul]
      have hz0_le : eqFlow Q o d (z 0) e ≤ lam := eqFlow_le_lam (htraj.z_mem_pathSimplex le_rfl) e
      linarith
    · let L_e : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) e).comp (eqFlow Q o d)
      let q : ℝ → ℝ := fun s ↦ Real.exp (η * s) * (L_e (z s) - m e)
      have hq_cont : ContinuousOn q (Set.Icc 0 t) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          ((L_e.continuous.comp_continuousOn (htraj.continuousOn_z.mono Icc_subset_Ici_self)).sub
            continuousOn_const)
      have hq_deriv : ∀ s ∈ Set.Ioo 0 t, ∃ d_s : ℝ, d_s ≤ 0 ∧ HasDerivAt q d_s s := by
        intro s hs
        let F_s := perturbedBR h (latencyVec φ (flowVec φ (x s)))
          (decentralizedPolicy ωLink (flowVec φ (x s)))
        have hdL : HasDerivAt (fun r ↦ L_e (z r) - m e) (η * (L_e F_s - L_e (z s))) s := by
          have hdz := (L_e.hasFDerivAt.comp_hasDerivAt s (htraj.hasDerivAt_z hs.1)).sub_const (m e)
          simpa only [Function.comp_def, map_smul, map_sub, smul_eq_mul] using hdz
        have hF_le : L_e F_s ≤ m e := by
          have hbdd : BddAbove ((fun α ↦ eqFlow Q o d α e) '' h.dom) :=
            (h.isCompact_dom.image L_e.continuous).bddAbove
          exact le_csSup hbdd (Set.mem_image_of_mem _ (perturbedBR_mem_dom h _ _))
        refine ⟨η * Real.exp (η * s) * (L_e F_s - m e),
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hη.le (Real.exp_pos _).le)
            (sub_nonpos.mpr hF_le), ?_⟩
        refine ((hasDerivAt_exp_const_mul η s).mul hdL).congr_deriv ?_
        ring
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope q ht_pos hq_cont
        fun s hs ↦ let ⟨_, _, hd⟩ := hq_deriv s hs; hd.differentiableAt.differentiableWithinAt
      obtain ⟨d_c, hd_np, hdc⟩ := hq_deriv c hc
      rw [hdc.deriv, eq_div_iff (sub_pos.mpr ht_pos).ne', sub_zero] at hslope
      have hqt_le : q t ≤ q 0 := by nlinarith [ht_pos]
      have hq0_le : q 0 ≤ lam + 1 := by
        dsimp [q, L_e]; rw [mul_zero, Real.exp_zero, one_mul]
        have hz0_le : eqFlow Q o d (z 0) e ≤ lam :=
          eqFlow_le_lam (htraj.z_mem_pathSimplex le_rfl) e
        linarith
      exact hqt_le.trans hq0_le
  have hexp_bound : eqFlow Q o d (z t) e - m e ≤ (lam + 1) * Real.exp (-η * t) := by
    have hmul := mul_le_mul_of_nonneg_left hrelax (Real.exp_pos (-η * t)).le
    rwa [← mul_assoc, ← Real.exp_add, show -η * t + η * t = 0 by ring, Real.exp_zero,
      one_mul, mul_comm] at hmul
  have ht_log : η⁻¹ * Real.log ((lam + 1) / ξ_min) ≤ t := (le_max_right _ _).trans ht
  have hηt : Real.log ((lam + 1) / ξ_min) ≤ η * t := by
    have hmul := mul_le_mul_of_nonneg_left ht_log hη.le
    rwa [mul_inv_cancel_left₀ hη.ne'] at hmul
  have hlam1_pos : 0 < lam + 1 := by linarith
  have hexp_le : (lam + 1) * Real.exp (-η * t) ≤ ξ_min := by
    have hneg : -η * t ≤ Real.log (ξ_min / (lam + 1)) := by
      rw [Real.log_div hξ_min_pos.ne' hlam1_pos.ne']
      have hlog := Real.log_div hlam1_pos.ne' hξ_min_pos.ne'
      linarith
    have hexp_div : Real.exp (-η * t) ≤ ξ_min / (lam + 1) :=
      (Real.exp_le_exp.mpr hneg).trans_eq (Real.exp_log (div_pos hξ_min_pos hlam1_pos))
    calc (lam + 1) * Real.exp (-η * t)
        ≤ (lam + 1) * (ξ_min / (lam + 1)) := mul_le_mul_of_nonneg_left hexp_div hlam1_pos.le
      _ = ξ_min := mul_div_cancel₀ ξ_min hlam1_pos.ne'
  have hξ_le : ξ_min ≤ overlineC φ h e - m e := Finset.inf'_le ξ (Finset.mem_univ e)
  linarith

end EquilibriumFlowBound

end Papers.arxiv_1902_00946
