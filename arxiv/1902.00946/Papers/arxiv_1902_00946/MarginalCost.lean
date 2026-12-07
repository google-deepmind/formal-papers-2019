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

public import Papers.arxiv_1902_00946.Beckmann

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dynamic and Constant Marginal Cost Tolls

This module formalizes single-link and network-level dynamic marginal cost tolls and constant
marginal cost tolls, their density-space evaluation formula, continuous differentiability and
Lipschitz bounds on compact sub-capacity intervals and flow boxes, strict monotonicity of the
induced perceived link cost, coincidence of the Beckmann potential with total network latency,
and alignment of the generalized Wardrop equilibrium with the social optimum for Giacomo Como and
Rosario Maggistro, *Distributed Dynamic Pricing of Multiscale Transportation Networks*
(`arXiv:1902.00946v3`), under standard Lean axioms.

## Main declarations

* **Single-link dynamic marginal cost tolls and regularity**:
  `Papers.arxiv_1902_00946.marginalCostTollLink`,
  `Papers.arxiv_1902_00946.marginalCostTollLink_eq_sub`,
  `Papers.arxiv_1902_00946.marginalCostTollLink_apply_flow`,
  `Papers.arxiv_1902_00946.marginalCostTollLink_pos`,
  `Papers.arxiv_1902_00946.marginalCostTollLink_nonneg`,
  `Papers.arxiv_1902_00946.contDiffOn_one_marginalCostTollLink`,
  `Papers.arxiv_1902_00946.continuousOn_marginalCostTollLink`,
  `Papers.arxiv_1902_00946.lipschitzOnWith_marginalCostTollLink_Icc`,
  `Papers.arxiv_1902_00946.exists_lipschitzOnWith_marginalCostTollLink_Icc`,
  `Papers.arxiv_1902_00946.exists_lipschitzOnWith_latencyReal_add_marginalCostTollLink_Icc`,
  `Papers.arxiv_1902_00946.latencyReal_add_marginalCostTollLink`,
  `Papers.arxiv_1902_00946.strictMonoOn_latencyReal_add_marginalCostTollLink`,
  `Papers.arxiv_1902_00946.integral_latencyReal_add_marginalCostTollLink`.
* **Network-level Beckmann alignment and constant marginal cost tolls**:
  `Papers.arxiv_1902_00946.lipschitzOnWith_decentralizedPolicy_marginalCostTollLink`,
  `Papers.arxiv_1902_00946.exists_lipschitzOnWith_decentralizedPolicy_marginalCostTollLink`,
  `Papers.arxiv_1902_00946.beckmannTerm_marginalCostTollLink`,
  `Papers.arxiv_1902_00946.beckmannPotential_marginalCostTollLink`,
  `Papers.arxiv_1902_00946.isGenWardropEq_marginalCost_socialOptimum`,
  `Papers.arxiv_1902_00946.wardropEq_marginalCostTollLink_eq_socialOptimum`,
  `Papers.arxiv_1902_00946.constMarginalTollLink`,
  `Papers.arxiv_1902_00946.isGenWardropEq_constMarginal_socialOptimum`,
  `Papers.arxiv_1902_00946.wardropEq_constMarginalTollLink_eq_socialOptimum`.

## Source correspondence

`tolls_TAC_rev_2_submitted_Arxiv.tex` (`arXiv:1902.00946v3`):

* Section III, Eq. (28) and Corollary 1 (lines 1153–1193):
  `marginalCostTollLink`, `contDiffOn_one_marginalCostTollLink`,
  `exists_lipschitzOnWith_marginalCostTollLink_Icc`,
  `strictMonoOn_latencyReal_add_marginalCostTollLink`,
  `beckmannPotential_marginalCostTollLink`,
  `isGenWardropEq_marginalCost_socialOptimum`,
  `wardropEq_marginalCostTollLink_eq_socialOptimum`.
* Section III, Remark 4 (Eq. (30), lines 1194–1204):
  `constMarginalTollLink`, `isGenWardropEq_constMarginal_socialOptimum`,
  `wardropEq_constMarginalTollLink_eq_socialOptimum`.
* Section 3, Remark 5 (lines 1205–1217): `marginalCostTollLink_apply_flow`.

## Formalization Notes

In Section 3 (line 1158), Assumption 1 (`C^2` strict concavity of `φ_i`) guarantees that the
perceived link cost `τ_i(y_i) + y_i τ'_i(y_i) = (φ'_i(φ_i⁻¹(y_i)))⁻¹` is strictly increasing on
`[0, C_i)` (`strictMonoOn_latencyReal_add_marginalCostTollLink`), which suffices directly for
strict convexity of `D_i` and existence and uniqueness of the generalized Wardrop equilibrium
without requiring `y_i ↦ y_i τ'_i(y_i)` itself to be monotone or `φ_i` to be `C^3`.
-/

public section

namespace Papers.arxiv_1902_00946

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Single-Link Dynamic Marginal Cost Tolls and Regularity -/

section SingleLinkMarginalCost

/-- Single-link dynamic marginal cost toll `ω_i(y_i) = y_i τ'_i(y_i)`. -/
noncomputable def marginalCostTollLink (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  y * derivWithin (latencyReal φ) (subCapacity (linkCapacity φ)) y

/-- Definitional expansion of `marginalCostTollLink`. -/
theorem marginalCostTollLink_def (φ : ℝ → ℝ) :
    marginalCostTollLink φ =
      fun y ↦ y * derivWithin (latencyReal φ) (subCapacity (linkCapacity φ)) y := by rfl

/-- Evaluation formula for `marginalCostTollLink`. -/
theorem marginalCostTollLink_apply (φ : ℝ → ℝ) (y : ℝ) :
    marginalCostTollLink φ y =
      y * derivWithin (latencyReal φ) (subCapacity (linkCapacity φ)) y := by rfl

@[simp, grind =]
theorem marginalCostTollLink_zero (φ : ℝ → ℝ) : marginalCostTollLink φ 0 = 0 := by
  simp [marginalCostTollLink_apply]

variable {φ : ℝ → ℝ} [IsFlowDensity φ]

/-- On `subCapacity (linkCapacity φ)`, `y * τ'(y) = (φ⁻¹)'(y) - τ(y)` unconditionally under
`[IsFlowDensity φ]`. -/
theorem marginalCostTollLink_eq_sub {y : ℝ} (hy : y ∈ subCapacity (linkCapacity φ)) :
    marginalCostTollLink φ y =
      derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)) y - latencyReal φ y := by
  rcases (mem_subCapacity.mp hy).1.eq_or_lt with rfl | hy_pos
  · rw [marginalCostTollLink_zero, derivWithin_invFlowDensity_eq hy, invFlowDensity_zero,
      latencyReal_zero, sub_self]
  · rw [marginalCostTollLink_apply, derivWithin_latencyReal_eq hy hy_pos,
      derivWithin_invFlowDensity_eq hy, latencyReal_of_ne_zero φ hy_pos.ne']
    have hd_pos : 0 < derivWithin φ (Set.Ici 0) (invFlowDensity φ y) :=
      derivWithin_pos_of_isFlowDensity (invFlowDensity_nonneg hy)
    field_simp [hy_pos.ne', hd_pos.ne']

/-- Density-space formula for the marginal cost toll at positive density `x > 0`:
`marginalCostTollLink φ (φ x) = (φ'(x))⁻¹ - x / φ(x)`. -/
theorem marginalCostTollLink_apply_flow {x : ℝ} (hx : 0 < x) :
    marginalCostTollLink φ (φ x) =
      (derivWithin φ (Set.Ici 0) x)⁻¹ - x / φ x := by
  have hy : φ x ∈ subCapacity (linkCapacity φ) := mem_subCapacity_of_nonneg hx.le
  have hy_pos : 0 < φ x :=
    IsFlowDensity.map_zero (φ := φ) ▸ IsFlowDensity.strictMonoOn Set.self_mem_Ici hx.le hx
  rw [marginalCostTollLink_eq_sub hy, derivWithin_invFlowDensity_eq hy,
    invFlowDensity_apply_flow hx.le, latencyReal_of_ne_zero φ hy_pos.ne',
    invFlowDensity_apply_flow hx.le]

/-- At positive sub-capacity flows `0 < y < C`, `marginalCostTollLink φ y` is strictly positive. -/
theorem marginalCostTollLink_pos {y : ℝ} (hy : y ∈ subCapacity (linkCapacity φ)) (hy0 : 0 < y) :
    0 < marginalCostTollLink φ y :=
  mul_pos hy0 (derivWithin_latencyReal_pos hy hy0)

/-- `marginalCostTollLink φ` is nonnegative on `subCapacity (linkCapacity φ)`. -/
theorem marginalCostTollLink_nonneg {y : ℝ} (hy : y ∈ subCapacity (linkCapacity φ)) :
    0 ≤ marginalCostTollLink φ y := by
  rcases (mem_subCapacity.mp hy).1.eq_or_lt with rfl | hy0
  · simp
  · exact (marginalCostTollLink_pos hy hy0).le

/-- `marginalCostTollLink φ` is continuously differentiable (`C^1`) on
`subCapacity (linkCapacity φ)`. -/
theorem contDiffOn_one_marginalCostTollLink :
    ContDiffOn ℝ 1 (marginalCostTollLink φ) (subCapacity (linkCapacity φ)) := by
  have hd_inv : ContDiffOn ℝ 1 (derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)))
      (subCapacity (linkCapacity φ)) :=
    contDiffOn_invFlowDensity.derivWithin (uniqueDiffOn_subCapacity linkCapacity_pos) (by norm_num)
  exact (hd_inv.sub contDiffOn_one_latencyReal).congr fun _ hy ↦ marginalCostTollLink_eq_sub hy

/-- `marginalCostTollLink φ` is continuous on `subCapacity (linkCapacity φ)`. -/
theorem continuousOn_marginalCostTollLink :
    ContinuousOn (marginalCostTollLink φ) (subCapacity (linkCapacity φ)) :=
  contDiffOn_one_marginalCostTollLink.continuousOn

/-- On every compact sub-capacity interval `[0, c]` with `c ∈ subCapacity (linkCapacity φ)`,
`marginalCostTollLink φ` is Lipschitz with constant equal to the supremum of its derivative norm
on `[0, c]`. -/
theorem lipschitzOnWith_marginalCostTollLink_Icc {c : ℝ}
    (hc : c ∈ subCapacity (linkCapacity φ)) :
    LipschitzOnWith
      (sSup ((fun y ↦
        ‖derivWithin (marginalCostTollLink φ) (subCapacity (linkCapacity φ)) y‖₊) '' Set.Icc 0 c))
      (marginalCostTollLink φ) (Set.Icc 0 c) := by
  obtain ⟨_, hc_lt⟩ := mem_subCapacity.mp hc
  let S := subCapacity (linkCapacity φ)
  have hsub : Set.Icc 0 c ⊆ S := fun y hy ↦
    mem_subCapacity.mpr ⟨hy.1, (ENNReal.ofReal_le_ofReal hy.2).trans_lt hc_lt⟩
  have hc1 := contDiffOn_one_marginalCostTollLink (φ := φ)
  have hd_cont : ContinuousOn (fun y ↦ ‖derivWithin (marginalCostTollLink φ) S y‖₊) (Set.Icc 0 c) :=
    continuous_nnNorm.comp_continuousOn
      ((hc1.continuousOn_derivWithin (uniqueDiffOn_subCapacity linkCapacity_pos) le_rfl).mono hsub)
  have hbdd : BddAbove ((fun y ↦ ‖derivWithin (marginalCostTollLink φ) S y‖₊) '' Set.Icc 0 c) :=
    (isCompact_Icc.image_of_continuousOn hd_cont).bddAbove
  exact (convex_Icc 0 c).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun y hy ↦ (((hc1.differentiableOn one_ne_zero) y (hsub hy)).hasDerivWithinAt).mono hsub)
    fun y hy ↦ le_csSup hbdd (Set.mem_image_of_mem _ hy)

/-- On every compact sub-capacity interval `[0, c]` with `c ∈ subCapacity (linkCapacity φ)`,
`marginalCostTollLink φ` is Lipschitz. -/
theorem exists_lipschitzOnWith_marginalCostTollLink_Icc {c : ℝ}
    (hc : c ∈ subCapacity (linkCapacity φ)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (marginalCostTollLink φ) (Set.Icc 0 c) :=
  ⟨_, lipschitzOnWith_marginalCostTollLink_Icc hc⟩

/-- On every compact sub-capacity interval `[0, c]` with `c ∈ subCapacity (linkCapacity φ)`, the
perceived link cost `y ↦ latencyReal φ y + marginalCostTollLink φ y` is Lipschitz. -/
theorem exists_lipschitzOnWith_latencyReal_add_marginalCostTollLink_Icc {c : ℝ}
    (hc : c ∈ subCapacity (linkCapacity φ)) :
    ∃ K : ℝ≥0,
      LipschitzOnWith K (fun y ↦ latencyReal φ y + marginalCostTollLink φ y) (Set.Icc 0 c) := by
  obtain ⟨K₁, hK₁⟩ := exists_lipschitzOnWith_latencyReal_Icc hc
  obtain ⟨K₂, hK₂⟩ := exists_lipschitzOnWith_marginalCostTollLink_Icc hc
  exact ⟨K₁ + K₂, hK₁.add hK₂⟩

/-- Perceived link cost under dynamic marginal cost tolls equals `(φ⁻¹)'(y) = (φ'(φ⁻¹(y)))⁻¹`. -/
theorem latencyReal_add_marginalCostTollLink {y : ℝ} (hy : y ∈ subCapacity (linkCapacity φ)) :
    latencyReal φ y + marginalCostTollLink φ y =
      (derivWithin φ (Set.Ici 0) (invFlowDensity φ y))⁻¹ := by
  rw [marginalCostTollLink_eq_sub hy, add_sub_cancel, derivWithin_invFlowDensity_eq hy]

/-- Perceived link cost `latencyReal φ + marginalCostTollLink φ` is strictly increasing on
`subCapacity (linkCapacity φ)`. -/
theorem strictMonoOn_latencyReal_add_marginalCostTollLink :
    StrictMonoOn (fun y ↦ latencyReal φ y + marginalCostTollLink φ y)
      (subCapacity (linkCapacity φ)) := by
  intro y₁ hy₁ y₂ hy₂ hy12
  dsimp only
  rw [latencyReal_add_marginalCostTollLink hy₁, latencyReal_add_marginalCostTollLink hy₂]
  have hx12 : invFlowDensity φ y₁ < invFlowDensity φ y₂ :=
    strictMonoOn_invFlowDensity hy₁ hy₂ hy12
  have hd_lt : derivWithin φ (Set.Ici 0) (invFlowDensity φ y₂) <
      derivWithin φ (Set.Ici 0) (invFlowDensity φ y₁) :=
    strictAntiOn_derivWithin_of_isFlowDensity (invFlowDensity_nonneg hy₁)
      (invFlowDensity_nonneg hy₂) hx12
  have hd₂_pos : 0 < derivWithin φ (Set.Ici 0) (invFlowDensity φ y₂) :=
    derivWithin_pos_of_isFlowDensity (invFlowDensity_nonneg hy₂)
  exact inv_strictAnti₀ hd₂_pos hd_lt

/-- Primitive identity for dynamic marginal cost tolls:
`∫ s in 0..y, (latencyReal φ s + marginalCostTollLink φ s) = y * latencyReal φ y`. -/
theorem integral_latencyReal_add_marginalCostTollLink {y : ℝ}
    (hy : y ∈ subCapacity (linkCapacity φ)) :
    (∫ s in (0 : ℝ)..y, (latencyReal φ s + marginalCostTollLink φ s)) =
      y * latencyReal φ y := by
  obtain ⟨hy0, hy_lt⟩ := mem_subCapacity.mp hy
  rw [mul_latencyReal_eq_invFlowDensity hy]
  rcases hy0.eq_or_lt with rfl | _
  · simp
  · have hsub : Set.Icc 0 y ⊆ subCapacity (linkCapacity φ) := fun s hs ↦
      mem_subCapacity.mpr ⟨hs.1, (ENNReal.ofReal_le_ofReal hs.2).trans_lt hy_lt⟩
    have hcont_g : ContinuousOn (fun s ↦ latencyReal φ s + marginalCostTollLink φ s)
        (Set.Icc 0 y) :=
      (contDiffOn_one_latencyReal.continuousOn.add continuousOn_marginalCostTollLink).mono hsub
    have hderiv : ∀ s ∈ Set.Ioo 0 y,
        HasDerivAt (invFlowDensity φ) (latencyReal φ s + marginalCostTollLink φ s) s := by
      intro s hs
      have hs_sub : s ∈ subCapacity (linkCapacity φ) := hsub (Set.Ioo_subset_Icc_self hs)
      have hs_nhds : subCapacity (linkCapacity φ) ∈ 𝓝 s :=
        Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) fun _ hz ↦ hsub (Set.Ioo_subset_Icc_self hz)
      rw [latencyReal_add_marginalCostTollLink hs_sub]
      exact (hasDerivWithinAt_invFlowDensity hs_sub).hasDerivAt hs_nhds
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy0
      (continuousOn_invFlowDensity.mono hsub) hderiv
      (hcont_g.intervalIntegrable_of_Icc hy0)
    simpa [invFlowDensity_zero] using hftc

end SingleLinkMarginalCost

/-! ### 2. Network-Level Beckmann Alignment and Constant Marginal Cost Tolls -/

section NetworkMarginalCost

variable {V : Type*}

/-- Network-level dynamic marginal cost pricing `decentralizedPolicy (fun e ↦ ...)` is a
nonnegative feedback pricing policy on `feasibleFlows (netCap φ)`. -/
theorem isPricingPolicy_marginalCostTollLink {Q : V → V → Type*} (φ : Link Q → ℝ → ℝ)
    [∀ e, IsFlowDensity (φ e)] :
    IsPricingPolicy (netCap φ) (decentralizedPolicy fun e ↦ marginalCostTollLink (φ e)) :=
  isPricingPolicy_decentralizedPolicy fun e _ hs ↦ by
    rw [netCap_apply] at hs
    exact marginalCostTollLink_nonneg hs

/-- On every compact sub-capacity flow box `{y | ∀ e, y e ∈ Set.Icc 0 (c e)}` with
`∀ e, c e ∈ subCapacity (linkCapacity (φ e))`, the decentralized dynamic marginal cost policy is
Lipschitz. -/
theorem lipschitzOnWith_decentralizedPolicy_marginalCostTollLink [Fintype V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] (φ : Link Q → ℝ → ℝ)
    [∀ e, IsFlowDensity (φ e)] {c : Link Q → ℝ}
    (hc : ∀ e, c e ∈ subCapacity (linkCapacity (φ e))) :
    LipschitzOnWith
      (Finset.univ.sup fun e ↦
        sSup ((fun s ↦
          ‖derivWithin (marginalCostTollLink (φ e)) (subCapacity (linkCapacity (φ e))) s‖₊) ''
          Set.Icc 0 (c e)))
      (decentralizedPolicy fun e ↦ marginalCostTollLink (φ e))
      {y : EuclideanSpace ℝ (Link Q) | ∀ e, y e ∈ Set.Icc 0 (c e)} :=
  lipschitzOnWith_decentralizedPolicy fun e ↦ lipschitzOnWith_marginalCostTollLink_Icc (hc e)

/-- Existential form of `lipschitzOnWith_decentralizedPolicy_marginalCostTollLink` on a compact
sub-capacity flow box. -/
theorem exists_lipschitzOnWith_decentralizedPolicy_marginalCostTollLink [Fintype V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] (φ : Link Q → ℝ → ℝ)
    [∀ e, IsFlowDensity (φ e)] {c : Link Q → ℝ}
    (hc : ∀ e, c e ∈ subCapacity (linkCapacity (φ e))) :
    ∃ K : ℝ≥0, LipschitzOnWith K (decentralizedPolicy fun e ↦ marginalCostTollLink (φ e))
      {y : EuclideanSpace ℝ (Link Q) | ∀ e, y e ∈ Set.Icc 0 (c e)} :=
  ⟨_, lipschitzOnWith_decentralizedPolicy_marginalCostTollLink φ hc⟩

/-- Single-link Beckmann primitive under dynamic marginal cost tolls equals `u * τ_e(u)` on
`subCapacity (linkCapacity (φ e))`. -/
theorem beckmannTerm_marginalCostTollLink {Q : V → V → Type*} (φ : Link Q → ℝ → ℝ)
    [∀ e, IsFlowDensity (φ e)] (e : Link Q) {u : ℝ} (hu : u ∈ subCapacity (linkCapacity (φ e))) :
    beckmannTerm φ (fun i ↦ marginalCostTollLink (φ i)) e u = u * latencyReal (φ e) u := by
  rw [beckmannTerm_apply]
  exact integral_latencyReal_add_marginalCostTollLink hu

/-- Network Beckmann potential under dynamic marginal cost tolls agrees with `totalLatencyReal φ`
on `feasibleFlows (netCap φ)`. -/
theorem beckmannPotential_marginalCostTollLink [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)]
    {y : EuclideanSpace ℝ (Link Q)} (hy : y ∈ feasibleFlows (netCap φ)) :
    beckmannPotential φ (fun e ↦ marginalCostTollLink (φ e)) y = totalLatencyReal φ y := by
  rw [beckmannPotential_apply, totalLatencyReal_apply]
  exact Finset.sum_congr rfl fun e _ ↦
    beckmannTerm_marginalCostTollLink φ e ((mem_feasibleFlows_netCap_iff φ y).mp hy e)

/-- `socialOptimum Q φ o d lam` is a generalized Wardrop equilibrium under dynamic marginal cost
tolls. -/
theorem isGenWardropEq_marginalCost_socialOptimum [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d) :
    IsGenWardropEq φ (decentralizedPolicy fun e ↦ marginalCostTollLink (φ e)) o d lam
      (socialOptimum Q φ o d lam) := by
  have hspec := socialOptimum_spec φ hlam hlt
  refine (isGenWardropEq_iff_isMinOn_beckmannPotential hlam
    (fun _ ↦ continuousOn_marginalCostTollLink)
    (fun _ _ hs ↦ marginalCostTollLink_nonneg hs)
    (fun _ ↦ strictMonoOn_latencyReal_add_marginalCostTollLink.monotoneOn) _).mpr
    ⟨hspec.1, hspec.2.1, fun y hy ↦ ?_⟩
  change beckmannPotential φ (fun e ↦ marginalCostTollLink (φ e)) (socialOptimum Q φ o d lam) ≤
    beckmannPotential φ (fun e ↦ marginalCostTollLink (φ e)) y
  rw [beckmannPotential_marginalCostTollLink φ hspec.1,
    beckmannPotential_marginalCostTollLink φ hy.1]
  exact hspec.2.2.1 hy

/-- **Corollary 1 (label: `Corollary`, Eq. (29))**: **Alignment of Wardrop equilibrium and social
optimum under dynamic marginal cost tolls**:
`wardropEq Q φ (fun e ↦ marginalCostTollLink (φ e)) o d lam = socialOptimum Q φ o d lam`. -/
theorem wardropEq_marginalCostTollLink_eq_socialOptimum [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d) :
    wardropEq Q φ (fun e ↦ marginalCostTollLink (φ e)) o d lam = socialOptimum Q φ o d lam :=
  (wardropEq_eq_iff hlam hlt (fun _ ↦ continuousOn_marginalCostTollLink)
    (fun _ _ hs ↦ marginalCostTollLink_nonneg hs)
    (fun _ ↦ strictMonoOn_latencyReal_add_marginalCostTollLink) _).mpr
    (isGenWardropEq_marginalCost_socialOptimum φ hlam hlt)

/-- Constant marginal cost tolls `w_e^* = y_e^*(λ) τ_e'(y_e^*(λ))` evaluated at the social optimum
equilibrium flow. -/
noncomputable def constMarginalTollLink (Q : V → V → Type*) [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] (φ : Link Q → ℝ → ℝ) (o d : V) (lam : ℝ)
    (e : Link Q) (_ : ℝ) : ℝ :=
  marginalCostTollLink (φ e) (socialOptimum Q φ o d lam e)

/-- Definitional expansion of `constMarginalTollLink`. -/
theorem constMarginalTollLink_def (Q : V → V → Type*) [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] (φ : Link Q → ℝ → ℝ) (o d : V) (lam : ℝ) :
    constMarginalTollLink Q φ o d lam =
      fun e _ ↦ marginalCostTollLink (φ e) (socialOptimum Q φ o d lam e) := by rfl

@[simp, grind =]
theorem constMarginalTollLink_apply (Q : V → V → Type*) [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] (φ : Link Q → ℝ → ℝ) (o d : V) (lam : ℝ) (e : Link Q) (s : ℝ) :
    constMarginalTollLink Q φ o d lam e s =
      marginalCostTollLink (φ e) (socialOptimum Q φ o d lam e) := by rfl

/-- `socialOptimum Q φ o d lam` is a generalized Wardrop equilibrium under constant marginal cost
tolls `constMarginalTollLink Q φ o d lam`. -/
theorem isGenWardropEq_constMarginal_socialOptimum [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d) :
    IsGenWardropEq φ (decentralizedPolicy (constMarginalTollLink Q φ o d lam)) o d lam
      (socialOptimum Q φ o d lam) := by
  have hd := isGenWardropEq_marginalCost_socialOptimum φ hlam hlt
  have heq : decentralizedPolicy (constMarginalTollLink Q φ o d lam) (socialOptimum Q φ o d lam) =
      decentralizedPolicy (fun e ↦ marginalCostTollLink (φ e)) (socialOptimum Q φ o d lam) := by
    ext e; simp
  simpa only [isGenWardropEq_iff, heq] using hd

/-- **Remark 4 (label: `rem`, label: `constolls`, Eq. (30))**: **Alignment of Wardrop equilibrium
and social optimum under constant marginal cost tolls**:
`wardropEq Q φ (constMarginalTollLink Q φ o d lam) o d lam = socialOptimum Q φ o d lam`. -/
theorem wardropEq_constMarginalTollLink_eq_socialOptimum [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d) :
    wardropEq Q φ (constMarginalTollLink Q φ o d lam) o d lam = socialOptimum Q φ o d lam := by
  have hy_sub : ∀ e, socialOptimum Q φ o d lam e ∈ subCapacity (linkCapacity (φ e)) :=
    (mem_feasibleFlows_netCap_iff φ _).mp (socialOptimum_mem_feasibleFlows φ hlam hlt)
  exact (wardropEq_eq_iff hlam hlt (fun _ ↦ continuousOn_const)
    (fun e _ _ ↦ marginalCostTollLink_nonneg (hy_sub e))
    (fun _ ↦ strictMonoOn_latencyReal_add monotoneOn_const) _).mpr
    (isGenWardropEq_constMarginal_socialOptimum φ hlam hlt)

end NetworkMarginalCost

end Papers.arxiv_1902_00946
