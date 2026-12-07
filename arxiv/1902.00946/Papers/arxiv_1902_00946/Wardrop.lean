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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1902_00946.Latency
public import Papers.arxiv_1902_00946.Network

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Social Optimum, Feedback Pricing Policies, and Generalized Wardrop Equilibria

This module formalizes network capacity profiles, coordinatewise flow and latency maps together
with Lipschitz bounds on compact flow boxes, total network latency, existence and uniqueness of
the social optimum equilibrium flow, feedback pricing policies, generalized Wardrop equilibria,
and their variational inequality characterizations for Giacomo Como and Rosario Maggistro,
*Distributed Dynamic Pricing of Multiscale Transportation Networks* (`arXiv:1902.00946v3`),
under standard Lean axioms.

## Main declarations

* **Network capacities, coordinatewise maps, and compact-box Lipschitz bounds**:
  `Papers.arxiv_1902_00946.netCap`, `Papers.arxiv_1902_00946.flowVec`,
  `Papers.arxiv_1902_00946.latencyVec`,
  `Papers.arxiv_1902_00946.lipschitzOnWith_flowVec`,
  `Papers.arxiv_1902_00946.lipschitzOnWith_latencyReal_Icc`,
  `Papers.arxiv_1902_00946.exists_lipschitzOnWith_latencyReal_Icc`,
  `Papers.arxiv_1902_00946.lipschitzOnWith_latencyVec`,
  `Papers.arxiv_1902_00946.exists_lipschitzOnWith_latencyVec`.
* **Total latency and social optimum**:
  `Papers.arxiv_1902_00946.totalLatency`, `Papers.arxiv_1902_00946.totalLatencyReal`,
  `Papers.arxiv_1902_00946.totalLatency_lt_top_iff`,
  `Papers.arxiv_1902_00946.strictConvexOn_totalLatencyReal`,
  `Papers.arxiv_1902_00946.existsUnique_socialOptimum`,
  `Papers.arxiv_1902_00946.socialOptimum`,
  `Papers.arxiv_1902_00946.socialOptimum_spec`,
  `Papers.arxiv_1902_00946.socialOptimum_mem_feasibleFlows`,
  `Papers.arxiv_1902_00946.exists_feasiblePathPrefs_socialOptimum`.
* **Feedback pricing policies and generalized Wardrop equilibria**:
  `Papers.arxiv_1902_00946.IsPricingPolicy`, `Papers.arxiv_1902_00946.IsMonotonePricing`,
  `Papers.arxiv_1902_00946.decentralizedPolicy`,
  `Papers.arxiv_1902_00946.IsDecentralizedPricing`,
  `Papers.arxiv_1902_00946.lipschitzOnWith_decentralizedPolicy`,
  `Papers.arxiv_1902_00946.latencyVecOf`,
  `Papers.arxiv_1902_00946.IsGenWardropEqOf`, `Papers.arxiv_1902_00946.IsGenWardropEq`,
  `Papers.arxiv_1902_00946.isGenWardropEq_iff_isGenWardropEqOf`,
  `Papers.arxiv_1902_00946.wardrop_variational_iff`,
  `Papers.arxiv_1902_00946.isGenWardropEqOf_iff_vi_feasible`,
  `Papers.arxiv_1902_00946.isGenWardropEqOf_iff_vi_simplex`,
  `Papers.arxiv_1902_00946.isGenWardropEq_iff_vi_feasible`,
  `Papers.arxiv_1902_00946.isGenWardropEq_iff_vi_simplex`,
  `Papers.arxiv_1902_00946.weighted_wardrop_iff`.

## Source correspondence

`tolls_TAC_rev_2_submitted_Arxiv.tex` (`arXiv:1902.00946v3`):

* Section II.2, Eqs. (7)–(8) (lines 726–736):
  `totalLatency`, `totalLatencyReal`, `totalLatency_lt_top_iff`,
  `strictConvexOn_totalLatencyReal`, `existsUnique_socialOptimum`, `socialOptimum`.
* Section III, Definitions 1–2 (Eqs. (21), (23), lines 938–968):
  `IsPricingPolicy`, `IsMonotonePricing`, `decentralizedPolicy`, `IsDecentralizedPricing`,
  `latencyVecOf`, `IsGenWardropEqOf`, `IsGenWardropEq`, `wardrop_variational_iff`,
  `isGenWardropEqOf_iff_vi_feasible`, `isGenWardropEqOf_iff_vi_simplex`,
  `isGenWardropEq_iff_vi_feasible`, `isGenWardropEq_iff_vi_simplex`.
* Section III, Remark 2 (lines 989–990): `weighted_wardrop_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1902_00946

open Filter Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. Network Capacities, Coordinatewise Maps, and Lipschitz Bounds -/

section NetworkVectors

variable {V : Type*}

/-- Coordinatewise `L^2` Lipschitz lift: if each scalar component `f i` is `(K i)`-Lipschitz on
`S i`, then `y ↦ (f i (y i))_i` is `(Finset.univ.sup K)`-Lipschitz on `{y | ∀ i, y i ∈ S i}`. -/
private theorem lipschitzOnWith_coord_euclideanSpace {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    {K : ι → ℝ≥0} {S : ι → Set ℝ} (hf : ∀ i, LipschitzOnWith (K i) (f i) (S i)) :
    LipschitzOnWith (Finset.univ.sup K)
      (fun y : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 fun i ↦ f i (y i))
      {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ S i} := by
  set M : ℝ := ((Finset.univ.sup K : ℝ≥0) : ℝ)
  have hM_nn : 0 ≤ M := NNReal.coe_nonneg _
  refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖(WithLp.toLp 2 fun i ↦ f i (y₁ i) : EuclideanSpace ℝ ι) -
      WithLp.toLp 2 fun i ↦ f i (y₂ i)‖ ^ 2 ≤ (M * ‖y₁ - y₂‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : dist (f i (y₁ i)) (f i (y₂ i)) ≤ (K i : ℝ) * dist (y₁ i) (y₂ i) :=
      (hf i).dist_le_mul (y₁ i) (hy₁ i) (y₂ i) (hy₂ i)
    have hKi : (K i : ℝ) ≤ M := by
      exact_mod_cast Finset.le_sup (f := K) (Finset.mem_univ i)
    have hle : |f i (y₁ i) - f i (y₂ i)| ≤ M * |y₁ i - y₂ i| := by
      simpa only [Real.dist_eq] using
        hi.trans (mul_le_mul_of_nonneg_right hKi dist_nonneg)
    have hpow : |f i (y₁ i) - f i (y₂ i)| ^ 2 ≤ (M * |y₁ i - y₂ i|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hle 2
    simpa only [PiLp.sub_apply, sq_abs, mul_pow] using hpow
  nlinarith [norm_nonneg ((WithLp.toLp 2 fun i ↦ f i (y₁ i) : EuclideanSpace ℝ ι) -
      WithLp.toLp 2 fun i ↦ f i (y₂ i)), mul_nonneg hM_nn (norm_nonneg (y₁ - y₂))]

/-- Network link capacity profile `e ↦ linkCapacity (φ e)` induced by single-link flow-density
functions `φ`. -/
noncomputable def netCap {Q : V → V → Type*} (φ : Link Q → ℝ → ℝ) (e : Link Q) : ℝ≥0∞ :=
  linkCapacity (φ e)

/-- Definitional expansion of `netCap`. -/
theorem netCap_def {Q : V → V → Type*} (φ : Link Q → ℝ → ℝ) :
    netCap φ = fun e ↦ linkCapacity (φ e) := by rfl

@[simp, grind =]
theorem netCap_apply {Q : V → V → Type*} (φ : Link Q → ℝ → ℝ) (e : Link Q) :
    netCap φ e = linkCapacity (φ e) := by rfl

/-- Every link in a network of flow-density functions has strictly positive capacity. -/
theorem netCap_pos {Q : V → V → Type*} (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)]
    (e : Link Q) : 0 < netCap φ e :=
  linkCapacity_pos

/-- Membership in `feasibleFlows C` is coordinatewise membership in `subCapacity (C e)`. -/
theorem mem_feasibleFlows_iff_subCapacity {Q : V → V → Type*} (C : Link Q → ℝ≥0∞)
    (y : EuclideanSpace ℝ (Link Q)) :
    y ∈ feasibleFlows C ↔ ∀ e, y e ∈ subCapacity (C e) := by
  simp only [mem_feasibleFlows_iff, mem_subCapacity]

/-- Membership in `feasibleFlows (netCap φ)` is coordinatewise membership in
`subCapacity (linkCapacity (φ e))`. -/
theorem mem_feasibleFlows_netCap_iff {Q : V → V → Type*} (φ : Link Q → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Link Q)) :
    y ∈ feasibleFlows (netCap φ) ↔ ∀ e, y e ∈ subCapacity (linkCapacity (φ e)) :=
  mem_feasibleFlows_iff_subCapacity (netCap φ) y

/-- The zero link-flow vector is capacity-feasible whenever every link capacity is positive. -/
theorem zero_mem_feasibleFlows {Q : V → V → Type*} {C : Link Q → ℝ≥0∞} (hC : ∀ e, 0 < C e) :
    (0 : EuclideanSpace ℝ (Link Q)) ∈ feasibleFlows C := by
  rw [mem_feasibleFlows_iff_subCapacity]
  intro e
  simpa using zero_mem_subCapacity (hC e)

/-- Coordinatewise evaluation `x ↦ (φ_e(x_e))_{e ∈ E}` of link flow-density functions on
`EuclideanSpace ℝ (Link Q)`. -/
def flowVec {Q : V → V → Type*} (φ : Link Q → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Link Q)) : EuclideanSpace ℝ (Link Q) :=
  WithLp.toLp 2 fun e ↦ φ e (x e)

/-- Definitional expansion of `flowVec`. -/
theorem flowVec_def {Q : V → V → Type*} (φ : Link Q → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Link Q)) :
    flowVec φ x = WithLp.toLp 2 fun e ↦ φ e (x e) := by rfl

@[simp, grind =]
theorem flowVec_apply {Q : V → V → Type*} (φ : Link Q → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Link Q)) (e : Link Q) :
    flowVec φ x e = φ e (x e) := by rfl

/-- Any nonnegative density vector maps into `feasibleFlows (netCap φ)` under `flowVec φ`. -/
theorem flowVec_mem_feasibleFlows {Q : V → V → Type*} (φ : Link Q → ℝ → ℝ)
    [∀ e, IsFlowDensity (φ e)] {x : EuclideanSpace ℝ (Link Q)} (hx : ∀ e, 0 ≤ x e) :
    flowVec φ x ∈ feasibleFlows (netCap φ) := by
  rw [mem_feasibleFlows_netCap_iff]
  intro e
  exact mem_subCapacity_of_nonneg (hx e)

/-- `flowVec φ` is globally Lipschitz on the nonnegative orthant `{x | ∀ e, 0 ≤ x e}`. -/
theorem lipschitzOnWith_flowVec {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] :
    LipschitzOnWith
      (Finset.univ.sup fun e ↦ Real.toNNReal (derivWithin (φ e) (Set.Ici 0) 0))
      (flowVec φ) {x : EuclideanSpace ℝ (Link Q) | ∀ e, 0 ≤ x e} :=
  lipschitzOnWith_coord_euclideanSpace fun e ↦ lipschitzOnWith_of_isFlowDensity (φ := φ e)

/-- `flowVec φ` is continuous on the nonnegative orthant `{x | ∀ e, 0 ≤ x e}`. -/
theorem continuousOn_flowVec {Q : V → V → Type*} [Finite V] [∀ u v, Finite (Q u v)]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] :
    ContinuousOn (flowVec φ) {x : EuclideanSpace ℝ (Link Q) | ∀ e, 0 ≤ x e} := by
  let _ := Fintype.ofFinite V
  let _ := fun u v ↦ Fintype.ofFinite (Q u v)
  exact (lipschitzOnWith_flowVec φ).continuousOn

/-- On every compact sub-capacity interval `[0, c]` with `c ∈ subCapacity (linkCapacity φ)`,
`latencyReal φ` is Lipschitz with constant equal to the supremum of its derivative norm on
`[0, c]`. -/
theorem lipschitzOnWith_latencyReal_Icc {φ : ℝ → ℝ} [IsFlowDensity φ] {c : ℝ}
    (hc : c ∈ subCapacity (linkCapacity φ)) :
    LipschitzOnWith
      (sSup ((fun y ↦ ‖derivWithin (latencyReal φ) (subCapacity (linkCapacity φ)) y‖₊) ''
        Set.Icc 0 c))
      (latencyReal φ) (Set.Icc 0 c) := by
  obtain ⟨_, hc_lt⟩ := mem_subCapacity.mp hc
  let S := subCapacity (linkCapacity φ)
  have hsub : Set.Icc 0 c ⊆ S := fun y hy ↦
    mem_subCapacity.mpr ⟨hy.1, (ENNReal.ofReal_le_ofReal hy.2).trans_lt hc_lt⟩
  have hc1 := contDiffOn_one_latencyReal (φ := φ)
  have hd_cont : ContinuousOn (fun y ↦ ‖derivWithin (latencyReal φ) S y‖₊) (Set.Icc 0 c) :=
    continuous_nnNorm.comp_continuousOn
      ((hc1.continuousOn_derivWithin (uniqueDiffOn_subCapacity linkCapacity_pos) le_rfl).mono hsub)
  have hbdd : BddAbove ((fun y ↦ ‖derivWithin (latencyReal φ) S y‖₊) '' Set.Icc 0 c) :=
    (isCompact_Icc.image_of_continuousOn hd_cont).bddAbove
  exact (convex_Icc 0 c).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun y hy ↦ (((hc1.differentiableOn one_ne_zero) y (hsub hy)).hasDerivWithinAt).mono hsub)
    fun y hy ↦ le_csSup hbdd (Set.mem_image_of_mem _ hy)

/-- Existential form of `lipschitzOnWith_latencyReal_Icc` on `[0, c]`. -/
theorem exists_lipschitzOnWith_latencyReal_Icc {φ : ℝ → ℝ} [IsFlowDensity φ] {c : ℝ}
    (hc : c ∈ subCapacity (linkCapacity φ)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (latencyReal φ) (Set.Icc 0 c) :=
  ⟨_, lipschitzOnWith_latencyReal_Icc hc⟩

/-- Coordinatewise real latency evaluation `y ↦ (τ_e(y_e))_{e ∈ E}` on
`EuclideanSpace ℝ (Link Q)`. -/
noncomputable def latencyVec {Q : V → V → Type*} (φ : Link Q → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Link Q)) : EuclideanSpace ℝ (Link Q) :=
  WithLp.toLp 2 fun e ↦ latencyReal (φ e) (y e)

/-- Definitional expansion of `latencyVec`. -/
theorem latencyVec_def {Q : V → V → Type*} (φ : Link Q → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Link Q)) :
    latencyVec φ y = WithLp.toLp 2 fun e ↦ latencyReal (φ e) (y e) := by rfl

@[simp, grind =]
theorem latencyVec_apply {Q : V → V → Type*} (φ : Link Q → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Link Q)) (e : Link Q) :
    latencyVec φ y e = latencyReal (φ e) (y e) := by rfl

/-- `latencyVec φ` is continuous on `feasibleFlows (netCap φ)`. -/
theorem continuousOn_latencyVec {Q : V → V → Type*} [Finite V] [∀ u v, Finite (Q u v)]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] :
    ContinuousOn (latencyVec φ) (feasibleFlows (netCap φ)) := by
  let _ := Fintype.ofFinite V
  let _ := fun u v ↦ Fintype.ofFinite (Q u v)
  refine (PiLp.continuous_toLp 2 (fun _ : Link Q ↦ ℝ)).comp_continuousOn
    (continuousOn_pi.mpr fun e ↦ ?_)
  exact contDiffOn_one_latencyReal.continuousOn.comp
    (EuclideanSpace.proj e).continuous.continuousOn fun y hy ↦
      (mem_feasibleFlows_netCap_iff φ y).mp hy e

/-- On every compact sub-capacity flow box `{y | ∀ e, y e ∈ Set.Icc 0 (c e)}` with
`∀ e, c e ∈ subCapacity (linkCapacity (φ e))`, `latencyVec φ` is Lipschitz. -/
theorem lipschitzOnWith_latencyVec {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {c : Link Q → ℝ}
    (hc : ∀ e, c e ∈ subCapacity (linkCapacity (φ e))) :
    LipschitzOnWith
      (Finset.univ.sup fun e ↦
        sSup ((fun s ↦ ‖derivWithin (latencyReal (φ e)) (subCapacity (linkCapacity (φ e))) s‖₊) ''
          Set.Icc 0 (c e)))
      (latencyVec φ) {y : EuclideanSpace ℝ (Link Q) | ∀ e, y e ∈ Set.Icc 0 (c e)} :=
  lipschitzOnWith_coord_euclideanSpace fun e ↦ lipschitzOnWith_latencyReal_Icc (hc e)

/-- Existential form of `lipschitzOnWith_latencyVec` on a compact sub-capacity flow box. -/
theorem exists_lipschitzOnWith_latencyVec {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {c : Link Q → ℝ}
    (hc : ∀ e, c e ∈ subCapacity (linkCapacity (φ e))) :
    ∃ K : ℝ≥0, LipschitzOnWith K (latencyVec φ)
      {y : EuclideanSpace ℝ (Link Q) | ∀ e, y e ∈ Set.Icc 0 (c e)} :=
  ⟨_, lipschitzOnWith_latencyVec φ hc⟩

/-- A coordinatewise sum of strictly convex link functions is strictly convex on
`feasibleFlows C`. -/
theorem strictConvexOn_sum_feasibleFlows {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    {C : Link Q → ℝ≥0∞} {f : Link Q → ℝ → ℝ}
    (hf : ∀ e, StrictConvexOn ℝ (subCapacity (C e)) (f e)) :
    StrictConvexOn ℝ (feasibleFlows C) (fun y : EuclideanSpace ℝ (Link Q) ↦ ∑ e, f e (y e)) := by
  refine ⟨convex_feasibleFlows C, fun y₁ hy₁ y₂ hy₂ hne a b ha hb hab ↦ ?_⟩
  have hex : ∃ e : Link Q, y₁ e ≠ y₂ e := by
    by_contra hall
    push Not at hall
    apply hne
    ext e
    exact hall e
  obtain ⟨e₀, he₀⟩ := hex
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc ∑ e, f e (a * y₁ e + b * y₂ e)
      < ∑ e, (a * f e (y₁ e) + b * f e (y₂ e)) := by
        refine Finset.sum_lt_sum (fun e _ ↦ ?_) ⟨e₀, Finset.mem_univ e₀, ?_⟩
        · exact (hf e).convexOn.2 ((mem_feasibleFlows_iff_subCapacity C y₁).mp hy₁ e)
            ((mem_feasibleFlows_iff_subCapacity C y₂).mp hy₂ e) ha.le hb.le hab
        · exact (hf e₀).2 ((mem_feasibleFlows_iff_subCapacity C y₁).mp hy₁ e₀)
            ((mem_feasibleFlows_iff_subCapacity C y₂).mp hy₂ e₀) he₀ ha hb hab
    _ = a * ∑ e, f e (y₁ e) + b * ∑ e, f e (y₂ e) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

end NetworkVectors

/-! ### 2. Total Latency and Social Optimum -/

section SocialOptimum

variable {V : Type*} [Fintype V]

/-- Extended-nonnegative total network latency `L(y) = ∑_e y_e τ_e(y_e)` taking values in
`ℝ≥0∞`. -/
noncomputable def totalLatency {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (φ : Link Q → ℝ → ℝ) (y : EuclideanSpace ℝ (Link Q)) : ℝ≥0∞ :=
  ∑ e : Link Q, ENNReal.ofReal (y e) * latency (φ e) (y e)

/-- Definitional expansion of `totalLatency`. -/
theorem totalLatency_def {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] (φ : Link Q → ℝ → ℝ) :
    totalLatency φ = fun y ↦ ∑ e : Link Q, ENNReal.ofReal (y e) * latency (φ e) (y e) := by rfl

/-- Evaluation formula for `totalLatency`. -/
theorem totalLatency_apply {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] (φ : Link Q → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Link Q)) :
    totalLatency φ y = ∑ e : Link Q, ENNReal.ofReal (y e) * latency (φ e) (y e) := by rfl

@[simp, grind =]
theorem totalLatency_zero {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] (φ : Link Q → ℝ → ℝ) :
    totalLatency φ 0 = 0 := by
  simp [totalLatency_apply]

/-- Real-valued total network latency `∑_e y_e τ_e(y_e)`. -/
noncomputable def totalLatencyReal {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (φ : Link Q → ℝ → ℝ) (y : EuclideanSpace ℝ (Link Q)) : ℝ :=
  ∑ e : Link Q, y e * latencyReal (φ e) (y e)

/-- Definitional expansion of `totalLatencyReal`. -/
theorem totalLatencyReal_def {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] (φ : Link Q → ℝ → ℝ) :
    totalLatencyReal φ = fun y ↦ ∑ e : Link Q, y e * latencyReal (φ e) (y e) := by rfl

/-- Evaluation formula for `totalLatencyReal`. -/
theorem totalLatencyReal_apply {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (φ : Link Q → ℝ → ℝ) (y : EuclideanSpace ℝ (Link Q)) :
    totalLatencyReal φ y = ∑ e : Link Q, y e * latencyReal (φ e) (y e) := by rfl

@[simp, grind =]
theorem totalLatencyReal_zero {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (φ : Link Q → ℝ → ℝ) : totalLatencyReal φ 0 = 0 := by
  simp [totalLatencyReal_apply]

/-- On `feasibleFlows (netCap φ)`, `totalLatencyReal φ y` equals the sum of link equilibrium
densities `∑_e invFlowDensity (φ e) (y e)`. -/
theorem totalLatencyReal_eq_sum_invFlowDensity {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {y : EuclideanSpace ℝ (Link Q)}
    (hy : y ∈ feasibleFlows (netCap φ)) :
    totalLatencyReal φ y = ∑ e : Link Q, invFlowDensity (φ e) (y e) := by
  rw [totalLatencyReal_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  exact mul_latencyReal_eq_invFlowDensity ((mem_feasibleFlows_netCap_iff φ y).mp hy e)

/-- On `feasibleFlows (netCap φ)`, `totalLatencyReal φ y` is nonnegative. -/
theorem totalLatencyReal_nonneg {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {y : EuclideanSpace ℝ (Link Q)}
    (hy : y ∈ feasibleFlows (netCap φ)) :
    0 ≤ totalLatencyReal φ y := by
  rw [totalLatencyReal_eq_sum_invFlowDensity φ hy]
  exact Finset.sum_nonneg fun e _ ↦
    invFlowDensity_nonneg ((mem_feasibleFlows_netCap_iff φ y).mp hy e)

/-- On `feasibleFlows (netCap φ)`, `totalLatency φ y = ENNReal.ofReal (totalLatencyReal φ y)`. -/
theorem totalLatency_eq_ofReal {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {y : EuclideanSpace ℝ (Link Q)}
    (hy : y ∈ feasibleFlows (netCap φ)) :
    totalLatency φ y = ENNReal.ofReal (totalLatencyReal φ y) := by
  rw [totalLatency_apply, totalLatencyReal_apply, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hye : y e ∈ subCapacity (linkCapacity (φ e)) :=
      (mem_feasibleFlows_netCap_iff φ y).mp hy e
    rw [latency_of_mem_subCapacity _ hye, ENNReal.ofReal_mul (mem_subCapacity.mp hye).1]
  · intro e _
    have hye : y e ∈ subCapacity (linkCapacity (φ e)) :=
      (mem_feasibleFlows_netCap_iff φ y).mp hy e
    exact mul_nonneg (mem_subCapacity.mp hye).1 (latencyReal_pos hye).le

/-- For any nonnegative link-flow vector `y`, `totalLatency φ y < ⊤` if and only if
`y ∈ feasibleFlows (netCap φ)`. -/
theorem totalLatency_lt_top_iff {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {y : EuclideanSpace ℝ (Link Q)}
    (hy : ∀ e, 0 ≤ y e) :
    totalLatency φ y < ⊤ ↔ y ∈ feasibleFlows (netCap φ) := by
  constructor
  · intro hlt
    rw [mem_feasibleFlows_netCap_iff]
    intro e
    rcases (hy e).eq_or_lt with he0 | he_pos
    · rw [← he0]
      exact zero_mem_subCapacity linkCapacity_pos
    · by_contra hnot
      have hterm_lt : ENNReal.ofReal (y e) * latency (φ e) (y e) < ⊤ :=
        (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ e)).trans_lt hlt
      have hne0 : ENNReal.ofReal (y e) ≠ 0 := (ENNReal.ofReal_pos.mpr he_pos).ne'
      rw [latency_of_notMem_subCapacity _ hnot, ENNReal.mul_top hne0] at hterm_lt
      exact lt_irrefl ⊤ hterm_lt
  · intro hyF
    rw [totalLatency_eq_ofReal φ hyF]
    exact ENNReal.ofReal_lt_top

/-- `totalLatencyReal φ` is strictly convex on `feasibleFlows (netCap φ)`. -/
theorem strictConvexOn_totalLatencyReal {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] :
    StrictConvexOn ℝ (feasibleFlows (netCap φ)) (totalLatencyReal φ) :=
  strictConvexOn_sum_feasibleFlows fun e ↦ strictConvexOn_mul_latencyReal (φ := φ e)

/-- The set of capacity-feasible `o`–`d` equilibrium flows of throughput `lam` is convex. -/
theorem convex_feasibleFlows_inter_isEqFlow [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) (lam : ℝ) :
    Convex ℝ {y ∈ feasibleFlows C | IsEqFlow Q o d lam y} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  refine ⟨convex_feasibleFlows C hy₁.1 hy₂.1 ha hb hab, ?_⟩
  rw [isEqFlow_iff]
  refine ⟨fun e ↦ add_nonneg (mul_nonneg ha (hy₁.2.nonneg e))
    (mul_nonneg hb (hy₂.2.nonneg e)), fun v ↦ ?_⟩
  have hv : (nodeLinkMatrix Q *ᵥ ⇑(a • y₁ + b • y₂)) v =
      a * (nodeLinkMatrix Q *ᵥ ⇑y₁) v + b * (nodeLinkMatrix Q *ᵥ ⇑y₂) v := by
    simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [hv, hy₁.2.mulVec_eq v, hy₂.2.mulVec_eq v, ← add_mul, hab, one_mul]

/-- Single-link extended total latency `u ↦ ENNReal.ofReal u * latency ψ u` is continuous on
`[0, ∞)`. -/
private theorem continuousOn_mul_latency_Ici {ψ : ℝ → ℝ} [IsFlowDensity ψ] :
    ContinuousOn (fun u : ℝ ↦ ENNReal.ofReal u * latency ψ u) (Set.Ici 0) := by
  have heq_sub : ∀ u ∈ subCapacity (linkCapacity ψ),
      ENNReal.ofReal u * latency ψ u = ENNReal.ofReal (invFlowDensity ψ u) := by
    intro u hu
    rw [latency_of_mem_subCapacity ψ hu, ← ENNReal.ofReal_mul (mem_subCapacity.mp hu).1,
      mul_latencyReal_eq_invFlowDensity hu]
  rcases eq_or_ne (linkCapacity ψ) ⊤ with htop | hfin
  · have hS : subCapacity (linkCapacity ψ) = Set.Ici 0 := by rw [htop, subCapacity_top]
    refine (ENNReal.continuous_ofReal.comp_continuousOn ?_).congr fun u hu ↦
      heq_sub u (hS ▸ hu)
    exact hS ▸ continuousOn_invFlowDensity
  · set c := (linkCapacity ψ).toReal
    have hc_pos : 0 < c := ENNReal.toReal_pos linkCapacity_pos.ne' hfin
    intro u hu
    rcases lt_trichotomy u c with huc | rfl | hcu
    · have hu_sub : u ∈ subCapacity (linkCapacity ψ) := by
        rw [subCapacity_eq_Ico hfin]; exact ⟨hu, huc⟩
      have hnhds : subCapacity (linkCapacity ψ) ∈ 𝓝[Set.Ici 0] u := by
        rw [subCapacity_eq_Ico hfin]
        exact mem_nhdsWithin.mpr ⟨Set.Iio c, isOpen_Iio, huc, fun z hz ↦ ⟨hz.2, hz.1⟩⟩
      have hcont_sub : ContinuousWithinAt (fun z ↦ ENNReal.ofReal (invFlowDensity ψ z))
          (subCapacity (linkCapacity ψ)) u :=
        ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
          (continuousOn_invFlowDensity u hu_sub)
      exact (hcont_sub.congr (fun z hz ↦ heq_sub z hz) (heq_sub u hu_sub)).mono_of_mem_nhdsWithin
        hnhds
    · have hval_ge : ∀ z, c ≤ z → ENNReal.ofReal z * latency ψ z = ⊤ := by
        intro z hcz
        have hz_not : z ∉ subCapacity (linkCapacity ψ) := by
          rw [subCapacity_eq_Ico hfin]; intro hz; exact hz.2.not_ge hcz
        have hzne : ENNReal.ofReal z ≠ 0 := (ENNReal.ofReal_pos.mpr (hc_pos.trans_le hcz)).ne'
        rw [latency_of_notMem_subCapacity ψ hz_not, ENNReal.mul_top hzne]
      rw [ContinuousWithinAt, hval_ge c le_rfl, ENNReal.tendsto_nhds_top_iff_nnreal]
      intro M
      have htend := (tendsto_invFlowDensity_atTop (φ := ψ) hfin.lt_top).eventually
        (eventually_gt_atTop (M : ℝ))
      rw [eventually_nhdsWithin_iff] at htend ⊢
      filter_upwards [htend, eventually_gt_nhds hc_pos] with z hz_lt _ hz_nn
      rcases lt_or_ge z c with hzc | hcz
      · have hz_sub : z ∈ subCapacity (linkCapacity ψ) := by
          rw [subCapacity_eq_Ico hfin]; exact ⟨hz_nn, hzc⟩
        rw [heq_sub z hz_sub]
        exact ENNReal.coe_lt_ofReal.mpr (hz_lt hzc)
      · rw [hval_ge z hcz]
        exact ENNReal.coe_lt_top
    · have hmem : Set.Ioi c ∈ 𝓝[Set.Ici 0] u := nhdsWithin_le_nhds (Ioi_mem_nhds hcu)
      refine (continuousWithinAt_const (b := (⊤ : ℝ≥0∞))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hmem] with z hz
        have hz_not : z ∉ subCapacity (linkCapacity ψ) := by
          rw [subCapacity_eq_Ico hfin]; intro h; exact h.2.not_ge (Set.mem_Ioi.mp hz).le
        rw [latency_of_notMem_subCapacity ψ hz_not,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hc_pos.trans (Set.mem_Ioi.mp hz))).ne']
      · have hu_not : u ∉ subCapacity (linkCapacity ψ) := by
          rw [subCapacity_eq_Ico hfin]; intro h; exact h.2.not_ge hcu.le
        rw [latency_of_notMem_subCapacity ψ hu_not,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hc_pos.trans hcu)).ne']

/-- **Existence and uniqueness of the social optimum equilibrium flow**: for every throughput
`0 ≤ lam` strictly below `minCutCapacity Q (netCap φ) o d`, there exists a unique capacity-feasible
equilibrium flow `yStar` minimizing `totalLatencyReal φ` on feasible equilibrium flows and
minimizing `totalLatency φ` over all equilibrium flows of throughput `lam`. -/
theorem existsUnique_socialOptimum [DecidableEq V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (hlam : 0 ≤ lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d) :
    ∃! yStar, yStar ∈ feasibleFlows (netCap φ) ∧ IsEqFlow Q o d lam yStar ∧
      IsMinOn (totalLatencyReal φ) {y ∈ feasibleFlows (netCap φ) | IsEqFlow Q o d lam y} yStar ∧
      IsMinOn (totalLatency φ) {y | IsEqFlow Q o d lam y} yStar := by
  classical
  have hC : ∀ e, 0 < netCap φ e := netCap_pos φ
  obtain ⟨z₀, hz₀⟩ := (nonempty_feasiblePathPrefs_iff_lt_minCutCapacity hlam hC).mpr hlt
  obtain ⟨hz₀_S, hz₀_F⟩ := (mem_feasiblePathPrefs_iff Q (netCap φ) o d lam z₀).mp hz₀
  obtain ⟨hz₀_nn, _⟩ := (mem_pathSimplex_iff Q o d lam z₀).mp hz₀_S
  have hcont : ContinuousOn (fun z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) ↦
      totalLatency φ (eqFlow Q o d z)) (pathSimplex Q o d lam) := by
    refine continuousOn_finsetSum Finset.univ fun e _ ↦ ?_
    exact continuousOn_mul_latency_Ici.comp
      ((EuclideanSpace.proj e).continuous.comp (eqFlow Q o d).continuous).continuousOn
      fun z hz ↦ eqFlow_nonneg ((mem_pathSimplex_iff Q o d lam z).mp hz).1 e
  obtain ⟨zStar, hzStar_S, hzStar_min⟩ := hcont.lowerSemicontinuousOn.exists_isMinOn
    (nonempty_pathSimplex o d hlam) (isCompact_pathSimplex Q o d lam)
  let yStar := eqFlow Q o d zStar
  have hyStar_eq : IsEqFlow Q o d lam yStar := isEqFlow_eqFlow hzStar_S
  have hyStar_lt : totalLatency φ yStar < ⊤ :=
    (hzStar_min hz₀_S).trans_lt ((totalLatency_lt_top_iff φ (eqFlow_nonneg hz₀_nn)).mpr hz₀_F)
  have hyStar_F : yStar ∈ feasibleFlows (netCap φ) :=
    (totalLatency_lt_top_iff φ hyStar_eq.nonneg).mp hyStar_lt
  have hmin_ext : IsMinOn (totalLatency φ) {y | IsEqFlow Q o d lam y} yStar := by
    intro y hy
    change totalLatency φ yStar ≤ totalLatency φ y
    by_cases hyF : y ∈ feasibleFlows (netCap φ)
    · obtain ⟨z, _, hz_S, _, hle, _, _, hz_F⟩ :=
        exists_pathFlow_and_circulation_of_isEqFlow hlam hy
      have hz_feas : z ∈ feasiblePathPrefs Q (netCap φ) o d lam := hz_F (netCap φ) hyF
      have hzf_F : eqFlow Q o d z ∈ feasibleFlows (netCap φ) :=
        ((mem_feasiblePathPrefs_iff Q (netCap φ) o d lam z).mp hz_feas).2
      have hmono_real : totalLatencyReal φ (eqFlow Q o d z) ≤ totalLatencyReal φ y := by
        rw [totalLatencyReal_eq_sum_invFlowDensity φ hzf_F,
          totalLatencyReal_eq_sum_invFlowDensity φ hyF]
        exact Finset.sum_le_sum fun e _ ↦ strictMonoOn_invFlowDensity.monotoneOn
          ((mem_feasibleFlows_netCap_iff φ _).mp hzf_F e)
          ((mem_feasibleFlows_netCap_iff φ _).mp hyF e) (hle e)
      calc totalLatency φ yStar ≤ totalLatency φ (eqFlow Q o d z) := hzStar_min hz_S
        _ = ENNReal.ofReal (totalLatencyReal φ (eqFlow Q o d z)) :=
            totalLatency_eq_ofReal φ hzf_F
        _ ≤ ENNReal.ofReal (totalLatencyReal φ y) := ENNReal.ofReal_le_ofReal hmono_real
        _ = totalLatency φ y := (totalLatency_eq_ofReal φ hyF).symm
    · have htop : totalLatency φ y = ⊤ :=
        not_lt_top_iff.mp fun h ↦ hyF ((totalLatency_lt_top_iff φ hy.nonneg).mp h)
      rw [htop]
      exact le_top
  have hmin_real : IsMinOn (totalLatencyReal φ)
      {y ∈ feasibleFlows (netCap φ) | IsEqFlow Q o d lam y} yStar := by
    intro y hy
    change totalLatencyReal φ yStar ≤ totalLatencyReal φ y
    have hle_enn : ENNReal.ofReal (totalLatencyReal φ yStar) ≤
        ENNReal.ofReal (totalLatencyReal φ y) := by
      rw [← totalLatency_eq_ofReal φ hyStar_F, ← totalLatency_eq_ofReal φ hy.1]
      exact hmin_ext hy.2
    exact (ENNReal.ofReal_le_ofReal_iff (totalLatencyReal_nonneg φ hy.1)).mp hle_enn
  refine ⟨yStar, ⟨hyStar_F, hyStar_eq, hmin_real, hmin_ext⟩, fun y' hy' ↦ ?_⟩
  exact ((strictConvexOn_totalLatencyReal φ).subset
    (Set.sep_subset (feasibleFlows (netCap φ)) (IsEqFlow Q o d lam))
    (convex_feasibleFlows_inter_isEqFlow (netCap φ) o d lam)).eq_of_isMinOn
    hy'.2.2.1 hmin_real ⟨hy'.1, hy'.2.1⟩ ⟨hyStar_F, hyStar_eq⟩

/-- The social optimum equilibrium flow `y*(λ)`, defined as the unique minimizer of
`totalLatencyReal φ` over capacity-feasible `o`–`d` equilibrium flows of throughput `lam` when one
exists, and `0` otherwise. -/
noncomputable def socialOptimum (Q : V → V → Type*) [DecidableEq V] [∀ u v, Fintype (Q u v)]
    (φ : Link Q → ℝ → ℝ) (o d : V) (lam : ℝ) : EuclideanSpace ℝ (Link Q) := by
  classical
  exact if h : ∃ y ∈ {y ∈ feasibleFlows (netCap φ) | IsEqFlow Q o d lam y},
      IsMinOn (totalLatencyReal φ) {y ∈ feasibleFlows (netCap φ) | IsEqFlow Q o d lam y} y
    then h.choose else 0

/-- Definitional expansion of `socialOptimum`. -/
theorem socialOptimum_def (Q : V → V → Type*) [DecidableEq V] [∀ u v, Fintype (Q u v)]
    (φ : Link Q → ℝ → ℝ) (o d : V) (lam : ℝ) :
    socialOptimum Q φ o d lam =
      (by
        classical
        exact if h : ∃ y ∈ {y ∈ feasibleFlows (netCap φ) | IsEqFlow Q o d lam y},
            IsMinOn (totalLatencyReal φ) {y ∈ feasibleFlows (netCap φ) | IsEqFlow Q o d lam y} y
          then h.choose else 0) := by rfl

/-- Core specification of `socialOptimum` for throughput `0 ≤ lam < minCutCapacity`: it is a
capacity-feasible equilibrium flow minimizing both `totalLatencyReal φ` and `totalLatency φ`. -/
theorem socialOptimum_spec [DecidableEq V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (hlam : 0 ≤ lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d) :
    socialOptimum Q φ o d lam ∈ feasibleFlows (netCap φ) ∧
      IsEqFlow Q o d lam (socialOptimum Q φ o d lam) ∧
      IsMinOn (totalLatencyReal φ) {y ∈ feasibleFlows (netCap φ) | IsEqFlow Q o d lam y}
        (socialOptimum Q φ o d lam) ∧
      IsMinOn (totalLatency φ) {y | IsEqFlow Q o d lam y} (socialOptimum Q φ o d lam) := by
  classical
  obtain ⟨yStar, hyStar, _⟩ := existsUnique_socialOptimum φ hlam hlt
  have hex : ∃ y ∈ {y ∈ feasibleFlows (netCap φ) | IsEqFlow Q o d lam y},
      IsMinOn (totalLatencyReal φ) {y ∈ feasibleFlows (netCap φ) | IsEqFlow Q o d lam y} y :=
    ⟨yStar, ⟨hyStar.1, hyStar.2.1⟩, hyStar.2.2.1⟩
  have hchoose := hex.choose_spec
  have heq_opt : socialOptimum Q φ o d lam = hex.choose := by
    rw [socialOptimum_def, dite_eq_left_of_eq_true (eq_true hex)]
  have heq : hex.choose = yStar :=
    ((strictConvexOn_totalLatencyReal φ).subset
      (Set.sep_subset (feasibleFlows (netCap φ)) (IsEqFlow Q o d lam))
      (convex_feasibleFlows_inter_isEqFlow (netCap φ) o d lam)).eq_of_isMinOn
      hchoose.2 hyStar.2.2.1 hchoose.1 ⟨hyStar.1, hyStar.2.1⟩
  rwa [heq_opt, heq]

/-- For throughput `0 ≤ lam < minCutCapacity`, `socialOptimum Q φ o d lam` is capacity-feasible. -/
theorem socialOptimum_mem_feasibleFlows [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V}
    [IsTrafficNetwork Q o d] {lam : ℝ} (hlam : 0 ≤ lam)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d) :
    socialOptimum Q φ o d lam ∈ feasibleFlows (netCap φ) :=
  (socialOptimum_spec φ hlam hlt).1

/-- `socialOptimum Q φ o d lam` is an `o`–`d` equilibrium flow of throughput `lam`. -/
theorem socialOptimum_isEqFlow [DecidableEq V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (hlam : 0 ≤ lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d) :
    IsEqFlow Q o d lam (socialOptimum Q φ o d lam) :=
  (socialOptimum_spec φ hlam hlt).2.1

/-- Uniqueness characterization of `socialOptimum Q φ o d lam` as the unique minimizer of
`totalLatencyReal φ` on feasible equilibrium flows. -/
theorem socialOptimum_eq_iff [DecidableEq V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (hlam : 0 ≤ lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d)
    (y : EuclideanSpace ℝ (Link Q)) :
    socialOptimum Q φ o d lam = y ↔
      y ∈ feasibleFlows (netCap φ) ∧ IsEqFlow Q o d lam y ∧
        IsMinOn (totalLatencyReal φ)
          {y' ∈ feasibleFlows (netCap φ) | IsEqFlow Q o d lam y'} y := by
  have hspec := socialOptimum_spec φ hlam hlt
  constructor
  · rintro rfl
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
  · rintro ⟨hyF, hyEq, hyMin⟩
    exact ((strictConvexOn_totalLatencyReal φ).subset
      (Set.sep_subset (feasibleFlows (netCap φ)) (IsEqFlow Q o d lam))
      (convex_feasibleFlows_inter_isEqFlow (netCap φ) o d lam)).eq_of_isMinOn
      hspec.2.2.1 hyMin ⟨hspec.1, hspec.2.1⟩ ⟨hyF, hyEq⟩

/-- The social optimum equilibrium flow carries zero cycle circulation: it is induced by a feasible
path preference vector `z ∈ feasiblePathPrefs Q (netCap φ) o d lam`. -/
theorem exists_feasiblePathPrefs_socialOptimum [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (φ : Link Q → ℝ → ℝ)
    [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hlam : 0 ≤ lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d) :
    ∃ z ∈ feasiblePathPrefs Q (netCap φ) o d lam,
      socialOptimum Q φ o d lam = eqFlow Q o d z := by
  have hspec := socialOptimum_spec φ hlam hlt
  obtain ⟨z, _, hz_S, _, hle, _, _, hz_F⟩ :=
    exists_pathFlow_and_circulation_of_isEqFlow hlam hspec.2.1
  have hz_feas : z ∈ feasiblePathPrefs Q (netCap φ) o d lam := hz_F (netCap φ) hspec.1
  have hzf_F : eqFlow Q o d z ∈ feasibleFlows (netCap φ) :=
    ((mem_feasiblePathPrefs_iff Q (netCap φ) o d lam z).mp hz_feas).2
  refine ⟨z, hz_feas, ?_⟩
  ext e
  by_contra hne
  have hlt_e : eqFlow Q o d z e < socialOptimum Q φ o d lam e :=
    (hle e).lt_of_ne (Ne.symm hne)
  have hmin_le : totalLatencyReal φ (socialOptimum Q φ o d lam) ≤
      totalLatencyReal φ (eqFlow Q o d z) :=
    hspec.2.2.1 ⟨hzf_F, isEqFlow_eqFlow hz_S⟩
  rw [totalLatencyReal_eq_sum_invFlowDensity φ hspec.1,
    totalLatencyReal_eq_sum_invFlowDensity φ hzf_F] at hmin_le
  have hsum_lt : ∑ e', invFlowDensity (φ e') (eqFlow Q o d z e') <
      ∑ e', invFlowDensity (φ e') (socialOptimum Q φ o d lam e') := by
    refine Finset.sum_lt_sum (fun e' _ ↦ strictMonoOn_invFlowDensity.monotoneOn
      ((mem_feasibleFlows_netCap_iff φ _).mp hzf_F e')
      ((mem_feasibleFlows_netCap_iff φ _).mp hspec.1 e') (hle e'))
      ⟨e, Finset.mem_univ e, strictMonoOn_invFlowDensity
        ((mem_feasibleFlows_netCap_iff φ _).mp hzf_F e)
        ((mem_feasibleFlows_netCap_iff φ _).mp hspec.1 e) hlt_e⟩
  exact hsum_lt.not_ge hmin_le

end SocialOptimum

/-! ### 3. Feedback Pricing Policies and Generalized Wardrop Equilibria -/

section PricingAndWardrop

variable {V : Type*}

/-- **Definition 1**: a feedback pricing policy `ω : F → ℝ_+^E` assigns nonnegative link tolls to
every capacity-feasible link flow. -/
def IsPricingPolicy {Q : V → V → Type*} (C : Link Q → ℝ≥0∞)
    (ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)) : Prop :=
  ∀ y ∈ feasibleFlows C, ∀ e, 0 ≤ ω y e

/-- Definitional expansion of `IsPricingPolicy`. -/
theorem isPricingPolicy_def {Q : V → V → Type*} (C : Link Q → ℝ≥0∞)
    (ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)) :
    IsPricingPolicy C ω = (∀ y ∈ feasibleFlows C, ∀ e, 0 ≤ ω y e) := by rfl

@[simp, grind =]
theorem isPricingPolicy_iff {Q : V → V → Type*} (C : Link Q → ℝ≥0∞)
    (ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)) :
    IsPricingPolicy C ω ↔ ∀ y ∈ feasibleFlows C, ∀ e, 0 ≤ ω y e := by rfl

/-- **Definition 1 (i)**: entrywise monotonicity of a feedback pricing policy on
`feasibleFlows C`. -/
def IsMonotonePricing {Q : V → V → Type*} (C : Link Q → ℝ≥0∞)
    (ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)) : Prop :=
  ∀ y ∈ feasibleFlows C, ∀ y' ∈ feasibleFlows C, (∀ e, y' e ≤ y e) → ∀ e, ω y' e ≤ ω y e

/-- Definitional expansion of `IsMonotonePricing`. -/
theorem isMonotonePricing_def {Q : V → V → Type*} (C : Link Q → ℝ≥0∞)
    (ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)) :
    IsMonotonePricing C ω =
      (∀ y ∈ feasibleFlows C, ∀ y' ∈ feasibleFlows C,
        (∀ e, y' e ≤ y e) → ∀ e, ω y' e ≤ ω y e) := by rfl

@[simp, grind =]
theorem isMonotonePricing_iff {Q : V → V → Type*} (C : Link Q → ℝ≥0∞)
    (ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)) :
    IsMonotonePricing C ω ↔
      ∀ y ∈ feasibleFlows C, ∀ y' ∈ feasibleFlows C,
        (∀ e, y' e ≤ y e) → ∀ e, ω y' e ≤ ω y e := by rfl

/-- Decentralized feedback pricing policy `y ↦ (ω_e(y_e))_{e ∈ E}` constructed from single-link
toll functions `ωLink : Link Q → ℝ → ℝ`. -/
def decentralizedPolicy {Q : V → V → Type*} (ωLink : Link Q → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Link Q)) : EuclideanSpace ℝ (Link Q) :=
  WithLp.toLp 2 fun e ↦ ωLink e (y e)

/-- Definitional expansion of `decentralizedPolicy`. -/
theorem decentralizedPolicy_def {Q : V → V → Type*} (ωLink : Link Q → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Link Q)) :
    decentralizedPolicy ωLink y = WithLp.toLp 2 fun e ↦ ωLink e (y e) := by rfl

@[simp, grind =]
theorem decentralizedPolicy_apply {Q : V → V → Type*} (ωLink : Link Q → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Link Q)) (e : Link Q) :
    decentralizedPolicy ωLink y e = ωLink e (y e) := by rfl

/-- If each link toll `ωLink e` is `(K e)`-Lipschitz on `S e`, then `decentralizedPolicy ωLink`
is `(Finset.univ.sup K)`-Lipschitz on `{y | ∀ e, y e ∈ S e}`. -/
theorem lipschitzOnWith_decentralizedPolicy [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] {ωLink : Link Q → ℝ → ℝ} {K : Link Q → ℝ≥0}
    {S : Link Q → Set ℝ} (hK : ∀ e, LipschitzOnWith (K e) (ωLink e) (S e)) :
    LipschitzOnWith (Finset.univ.sup K) (decentralizedPolicy ωLink)
      {y : EuclideanSpace ℝ (Link Q) | ∀ e, y e ∈ S e} :=
  lipschitzOnWith_coord_euclideanSpace hK

/-- **Definition 1 (ii)**: a feedback pricing policy `ω` is decentralized on `feasibleFlows C` if
the toll on each link `e` depends only on the flow `y e` on link `e`. -/
def IsDecentralizedPricing {Q : V → V → Type*} (C : Link Q → ℝ≥0∞)
    (ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)) : Prop :=
  ∃ ωLink : Link Q → ℝ → ℝ, ∀ y ∈ feasibleFlows C, ∀ e, ω y e = ωLink e (y e)

/-- Definitional expansion of `IsDecentralizedPricing`. -/
theorem isDecentralizedPricing_def {Q : V → V → Type*} (C : Link Q → ℝ≥0∞)
    (ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)) :
    IsDecentralizedPricing C ω =
      (∃ ωLink : Link Q → ℝ → ℝ, ∀ y ∈ feasibleFlows C, ∀ e, ω y e = ωLink e (y e)) := by rfl

@[simp, grind =]
theorem isDecentralizedPricing_iff {Q : V → V → Type*} (C : Link Q → ℝ≥0∞)
    (ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)) :
    IsDecentralizedPricing C ω ↔
      ∃ ωLink : Link Q → ℝ → ℝ, ∀ y ∈ feasibleFlows C, ∀ e, ω y e = ωLink e (y e) := by rfl

/-- Every `decentralizedPolicy ωLink` satisfies `IsDecentralizedPricing`. -/
theorem isDecentralizedPricing_decentralizedPolicy {Q : V → V → Type*} (C : Link Q → ℝ≥0∞)
    (ωLink : Link Q → ℝ → ℝ) :
    IsDecentralizedPricing C (decentralizedPolicy ωLink) :=
  ⟨ωLink, fun _ _ _ ↦ rfl⟩

/-- `decentralizedPolicy ωLink` is a nonnegative pricing policy whenever each `ωLink e` is
nonnegative on `subCapacity (C e)`. -/
theorem isPricingPolicy_decentralizedPolicy {Q : V → V → Type*} {C : Link Q → ℝ≥0∞}
    {ωLink : Link Q → ℝ → ℝ} (h : ∀ e, ∀ s ∈ subCapacity (C e), 0 ≤ ωLink e s) :
    IsPricingPolicy C (decentralizedPolicy ωLink) :=
  fun y hy e ↦ h e (y e) ((mem_feasibleFlows_iff_subCapacity C y).mp hy e)

/-- `decentralizedPolicy ωLink` is entrywise monotone whenever each `ωLink e` is monotone on
`subCapacity (C e)`. -/
theorem isMonotonePricing_decentralizedPolicy {Q : V → V → Type*} {C : Link Q → ℝ≥0∞}
    {ωLink : Link Q → ℝ → ℝ} (h : ∀ e, MonotoneOn (ωLink e) (subCapacity (C e))) :
    IsMonotonePricing C (decentralizedPolicy ωLink) :=
  fun y hy y' hy' hle e ↦ h e ((mem_feasibleFlows_iff_subCapacity C y').mp hy' e)
    ((mem_feasibleFlows_iff_subCapacity C y).mp hy e) (hle e)

/-- Coordinatewise evaluation `y ↦ (τ_e(y_e))_{e ∈ E}` of arbitrary link latency functions on
`EuclideanSpace ℝ (Link Q)`. -/
def latencyVecOf {Q : V → V → Type*} (τ : Link Q → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Link Q)) : EuclideanSpace ℝ (Link Q) :=
  WithLp.toLp 2 fun e ↦ τ e (y e)

/-- Definitional expansion of `latencyVecOf`. -/
theorem latencyVecOf_def {Q : V → V → Type*} (τ : Link Q → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Link Q)) :
    latencyVecOf τ y = WithLp.toLp 2 fun e ↦ τ e (y e) := by rfl

@[simp, grind =]
theorem latencyVecOf_apply {Q : V → V → Type*} (τ : Link Q → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Link Q)) (e : Link Q) :
    latencyVecOf τ y e = τ e (y e) := by rfl

/-- **Definition 2 (label: `WED`, label: `Wardrop`, Eq. (23), general latency form)**:
generalized Wardrop equilibrium with feedback pricing `ω` for an arbitrary capacity profile `C`
and link latency functions `τ`: a capacity-feasible link flow `y ∈ feasibleFlows C` represented
as `y = eqFlow Q o d z` for some `z ∈ pathSimplex Q o d lam` supported on paths of minimum
perceived cost `pathCost Q o d (latencyVecOf τ y + ω y)`. -/
def IsGenWardropEqOf [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (τ : Link Q → ℝ → ℝ)
    (ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q))
    (o d : V) (lam : ℝ) (y : EuclideanSpace ℝ (Link Q)) : Prop :=
  y ∈ feasibleFlows C ∧
    ∃ z ∈ pathSimplex Q o d lam, y = eqFlow Q o d z ∧
      ∀ γ, 0 < z γ → ∀ γ',
        pathCost Q o d (latencyVecOf τ y + ω y) γ ≤ pathCost Q o d (latencyVecOf τ y + ω y) γ'

/-- Definitional expansion of `IsGenWardropEqOf`. -/
theorem isGenWardropEqOf_def [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (τ : Link Q → ℝ → ℝ)
    (ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q))
    (o d : V) (lam : ℝ) (y : EuclideanSpace ℝ (Link Q)) :
    IsGenWardropEqOf C τ ω o d lam y =
      (y ∈ feasibleFlows C ∧
        ∃ z ∈ pathSimplex Q o d lam, y = eqFlow Q o d z ∧
          ∀ γ, 0 < z γ → ∀ γ',
            pathCost Q o d (latencyVecOf τ y + ω y) γ ≤
              pathCost Q o d (latencyVecOf τ y + ω y) γ') := by rfl

@[simp, grind =]
theorem isGenWardropEqOf_iff [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (τ : Link Q → ℝ → ℝ)
    (ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q))
    (o d : V) (lam : ℝ) (y : EuclideanSpace ℝ (Link Q)) :
    IsGenWardropEqOf C τ ω o d lam y ↔
      y ∈ feasibleFlows C ∧
        ∃ z ∈ pathSimplex Q o d lam, y = eqFlow Q o d z ∧
          ∀ γ, 0 < z γ → ∀ γ',
            pathCost Q o d (latencyVecOf τ y + ω y) γ ≤
              pathCost Q o d (latencyVecOf τ y + ω y) γ' := by rfl

/-- Every general-latency generalized Wardrop equilibrium is an `o`–`d` equilibrium flow of
throughput `lam`. -/
theorem IsGenWardropEqOf.isEqFlow [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {C : Link Q → ℝ≥0∞}
    {τ : Link Q → ℝ → ℝ} {ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)}
    {o d : V} {lam : ℝ} {y : EuclideanSpace ℝ (Link Q)} (hy : IsGenWardropEqOf C τ ω o d lam y) :
    IsEqFlow Q o d lam y := by
  obtain ⟨_, z, hz, rfl, _⟩ := hy
  exact isEqFlow_eqFlow hz

/-- `IsGenWardropEqOf C τ ω o d lam y` depends on `ω` only through its values on
`feasibleFlows C`. -/
theorem isGenWardropEqOf_congr_policy [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] {C : Link Q → ℝ≥0∞} {τ : Link Q → ℝ → ℝ}
    {ω₁ ω₂ : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)}
    (hω : ∀ y ∈ feasibleFlows C, ω₁ y = ω₂ y) {o d : V} {lam : ℝ}
    {y : EuclideanSpace ℝ (Link Q)} :
    IsGenWardropEqOf C τ ω₁ o d lam y ↔ IsGenWardropEqOf C τ ω₂ o d lam y := by
  simp only [isGenWardropEqOf_iff]
  exact and_congr_right fun hy ↦ by rw [hω y hy]

/-- **Definition 2 (label: `WED`, label: `Wardrop`, Eq. (23))**: generalized Wardrop
equilibrium with feedback pricing `ω`: a capacity-feasible link flow `y ∈ feasibleFlows (netCap φ)`
represented as `y = eqFlow Q o d z` for some `z ∈ pathSimplex Q o d lam` supported on paths of
minimum perceived cost `pathCost Q o d (latencyVec φ y + ω y)`. -/
def IsGenWardropEq [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (φ : Link Q → ℝ → ℝ)
    (ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q))
    (o d : V) (lam : ℝ) (y : EuclideanSpace ℝ (Link Q)) : Prop :=
  y ∈ feasibleFlows (netCap φ) ∧
    ∃ z ∈ pathSimplex Q o d lam, y = eqFlow Q o d z ∧
      ∀ γ, 0 < z γ → ∀ γ',
        pathCost Q o d (latencyVec φ y + ω y) γ ≤ pathCost Q o d (latencyVec φ y + ω y) γ'

/-- `IsGenWardropEq` coincides with `IsGenWardropEqOf` specialized to `(netCap φ)` and
`fun e ↦ latencyReal (φ e)`. -/
theorem isGenWardropEq_iff_isGenWardropEqOf [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (φ : Link Q → ℝ → ℝ)
    (ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q))
    (o d : V) (lam : ℝ) (y : EuclideanSpace ℝ (Link Q)) :
    IsGenWardropEq φ ω o d lam y ↔
      IsGenWardropEqOf (netCap φ) (fun e ↦ latencyReal (φ e)) ω o d lam y := by
  rfl

/-- Definitional expansion of `IsGenWardropEq`. -/
theorem isGenWardropEq_def [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (φ : Link Q → ℝ → ℝ)
    (ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q))
    (o d : V) (lam : ℝ) (y : EuclideanSpace ℝ (Link Q)) :
    IsGenWardropEq φ ω o d lam y =
      (y ∈ feasibleFlows (netCap φ) ∧
        ∃ z ∈ pathSimplex Q o d lam, y = eqFlow Q o d z ∧
          ∀ γ, 0 < z γ → ∀ γ',
            pathCost Q o d (latencyVec φ y + ω y) γ ≤
              pathCost Q o d (latencyVec φ y + ω y) γ') := by rfl

@[simp, grind =]
theorem isGenWardropEq_iff [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (φ : Link Q → ℝ → ℝ)
    (ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q))
    (o d : V) (lam : ℝ) (y : EuclideanSpace ℝ (Link Q)) :
    IsGenWardropEq φ ω o d lam y ↔
      y ∈ feasibleFlows (netCap φ) ∧
        ∃ z ∈ pathSimplex Q o d lam, y = eqFlow Q o d z ∧
          ∀ γ, 0 < z γ → ∀ γ',
            pathCost Q o d (latencyVec φ y + ω y) γ ≤
              pathCost Q o d (latencyVec φ y + ω y) γ' := by rfl

/-- Every generalized Wardrop equilibrium is a capacity-feasible `o`–`d` equilibrium flow of
throughput `lam`. -/
theorem IsGenWardropEq.isEqFlow [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {φ : Link Q → ℝ → ℝ}
    {ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)} {o d : V} {lam : ℝ}
    {y : EuclideanSpace ℝ (Link Q)} (hy : IsGenWardropEq φ ω o d lam y) :
    IsEqFlow Q o d lam y := by
  obtain ⟨_, z, hz, rfl, _⟩ := hy
  exact isEqFlow_eqFlow hz

/-- `IsGenWardropEq φ ω o d lam y` depends on `ω` only through its values on `feasibleFlows`. -/
theorem isGenWardropEq_congr_policy [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] {φ : Link Q → ℝ → ℝ}
    {ω₁ ω₂ : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)}
    (hω : ∀ y ∈ feasibleFlows (netCap φ), ω₁ y = ω₂ y) {o d : V} {lam : ℝ}
    {y : EuclideanSpace ℝ (Link Q)} :
    IsGenWardropEq φ ω₁ o d lam y ↔ IsGenWardropEq φ ω₂ o d lam y := by
  simp only [isGenWardropEq_iff]
  exact and_congr_right fun hy ↦ by rw [hω y hy]

/-- Equivalence between the pathwise Wardrop minimum-cost support condition and variational
inequalities over `feasiblePathPrefs`: because `feasibleFlows C` imposes strict capacity bounds
`< C_e`, pairwise path transfers `z + δ (e_{γ'} - e_γ)` from active paths stay inside
`feasiblePathPrefs` for sufficiently small `δ > 0`. -/
theorem wardrop_variational_iff [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] {C : Link Q → ℝ≥0∞} {o d : V} {lam : ℝ}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ feasiblePathPrefs Q C o d lam)
    (c : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    (∀ γ, 0 < z γ → ∀ γ', c γ ≤ c γ') ↔
      (∀ z' ∈ feasiblePathPrefs Q C o d lam, ⟪c, z⟫ ≤ ⟪c, z'⟫) := by
  classical
  obtain ⟨hzS, hzF⟩ := (mem_feasiblePathPrefs_iff Q C o d lam z).mp hz
  obtain ⟨hz_nn, hz_sum⟩ := (mem_pathSimplex_iff Q o d lam z).mp hzS
  constructor
  · intro hward z' hz'
    obtain ⟨hz'S, _⟩ := (mem_feasiblePathPrefs_iff Q C o d lam z').mp hz'
    obtain ⟨hz'_nn, hz'_sum⟩ := (mem_pathSimplex_iff Q o d lam z').mp hz'S
    have hlam_nn : 0 ≤ lam := hz_sum ▸ Finset.sum_nonneg fun γ _ ↦ hz_nn γ
    rcases hlam_nn.eq_or_lt with rfl | hlam_pos
    · have hz0 : ∀ γ, z γ = 0 := fun γ ↦
        le_antisymm (coord_le_of_mem_pathSimplex hzS γ) (hz_nn γ)
      have hz'0 : ∀ γ, z' γ = 0 := fun γ ↦
        le_antisymm (coord_le_of_mem_pathSimplex hz'S γ) (hz'_nn γ)
      simp [PiLp.inner_apply, hz0, hz'0]
    · have hmul : lam * ⟪c, z⟫ ≤ lam * ⟪c, z'⟫ := by
        calc lam * ⟪c, z⟫
            = (∑ γ', z' γ') * (∑ γ, z γ * c γ) := by
              simp [← hz'_sum, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          _ = ∑ γ', ∑ γ, z' γ' * (z γ * c γ) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
          _ = ∑ γ, ∑ γ', z γ * z' γ' * c γ := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ ∑ γ, ∑ γ', z γ * z' γ' * c γ' := by
              refine Finset.sum_le_sum fun γ _ ↦ Finset.sum_le_sum fun γ' _ ↦ ?_
              rcases (hz_nn γ).eq_or_lt with h0 | hpos
              · simp [← h0]
              · exact mul_le_mul_of_nonneg_left (hward γ hpos γ')
                  (mul_nonneg hpos.le (hz'_nn γ'))
          _ = (∑ γ, z γ) * (∑ γ', z' γ' * c γ') := by
              rw [Finset.sum_mul]
              exact (Finset.sum_congr rfl fun _ _ ↦ by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring).symm
          _ = lam * ⟪c, z'⟫ := by
              simp [hz_sum, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact le_of_mul_le_mul_left hmul hlam_pos
  · intro hvi γ hγ_pos γ'
    by_cases hγγ' : γ' = γ
    · subst hγγ'; exact le_rfl
    let slack : Link Q → ℝ := fun e ↦
      if C e = ⊤ then 1 else ((C e).toReal - eqFlow Q o d z e) / 2
    have hslack_pos : ∀ e, 0 < slack e := by
      intro e
      dsimp only [slack]
      split_ifs with htop
      · exact zero_lt_one
      · have hzFe := (mem_feasibleFlows_iff C (eqFlow Q o d z)).mp hzF e
        have hlt_e : eqFlow Q o d z e < (C e).toReal :=
          (ENNReal.ofReal_lt_iff_lt_toReal hzFe.1 htop).mp hzFe.2
        linarith
    let δ : ℝ :=
      if hE : (Finset.univ : Finset (Link Q)).Nonempty
      then min (z γ) (Finset.univ.inf' hE slack) else z γ
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      split_ifs with hE
      · exact lt_min hγ_pos ((Finset.lt_inf'_iff hE).mpr fun e _ ↦ hslack_pos e)
      · exact hγ_pos
    have hδ_le_z : δ ≤ z γ := by
      dsimp only [δ]
      split_ifs with hE
      · exact min_le_left _ _
      · exact le_rfl
    let z' : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) :=
      z + δ • (EuclideanSpace.single γ' 1 - EuclideanSpace.single γ 1)
    have hz'_S : z' ∈ pathSimplex Q o d lam := by
      rw [mem_pathSimplex_iff]
      refine ⟨fun p ↦ ?_, ?_⟩
      · simp only [z', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply,
          smul_eq_mul]
        by_cases hp' : p = γ'
        · subst hp'; simp [hγγ']; linarith [hz_nn p]
        · by_cases hp : p = γ
          · subst hp; simp [Ne.symm hγγ']; linarith
          · simp [hp', hp, hz_nn p]
      · simp only [z', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply,
          smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        simp [hz_sum]
    have hz'_nn : ∀ p, 0 ≤ z' p := ((mem_pathSimplex_iff Q o d lam z').mp hz'_S).1
    have hz'_F : eqFlow Q o d z' ∈ feasibleFlows C := by
      rw [mem_feasibleFlows_iff]
      intro e
      have hnn : 0 ≤ eqFlow Q o d z' e := eqFlow_nonneg hz'_nn e
      refine ⟨hnn, ?_⟩
      by_cases htop : C e = ⊤
      · rw [htop]; exact ENNReal.ofReal_lt_top
      · have hE : (Finset.univ : Finset (Link Q)).Nonempty := ⟨e, Finset.mem_univ e⟩
        have hδ_slack : δ ≤ ((C e).toReal - eqFlow Q o d z e) / 2 := by
          have h1 : δ ≤ Finset.univ.inf' hE slack := by
            dsimp only [δ]
            rw [dite_eq_left_of_eq_true (eq_true hE)]
            exact min_le_right _ _
          have h2 : Finset.univ.inf' hE slack ≤ slack e :=
            Finset.inf'_le slack (Finset.mem_univ e)
          simpa [slack, htop] using h1.trans h2
        have hstep : eqFlow Q o d z' e ≤ eqFlow Q o d z e + δ := by
          have hlin : eqFlow Q o d z' e = eqFlow Q o d z e +
              δ * (linkPathMatrix Q o d e γ' - linkPathMatrix Q o d e γ) := by
            simp only [z', map_add, map_smul, map_sub, PiLp.add_apply, PiLp.smul_apply,
              PiLp.sub_apply, smul_eq_mul, eqFlow_apply, Matrix.mulVec, dotProduct]
            congr 2
            rw [← Finset.sum_sub_distrib]
            simp [PiLp.single_apply]
          rw [hlin]
          have hmat : linkPathMatrix Q o d e γ' - linkPathMatrix Q o d e γ ≤ 1 := by
            linarith [linkPathMatrix_le_one o d e γ', linkPathMatrix_nonneg o d e γ]
          nlinarith
        have hlt_real : eqFlow Q o d z' e < (C e).toReal := by
          have hzFe := (mem_feasibleFlows_iff C (eqFlow Q o d z)).mp hzF e
          have hlt0 : eqFlow Q o d z e < (C e).toReal :=
            (ENNReal.ofReal_lt_iff_lt_toReal hzFe.1 htop).mp hzFe.2
          linarith
        rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnn).mpr hlt_real
    have hineq := hvi z' ((mem_feasiblePathPrefs_iff Q C o d lam z').mpr ⟨hz'_S, hz'_F⟩)
    have hdiff : ⟪c, z'⟫ - ⟪c, z⟫ = δ * (c γ' - c γ) := by
      rw [← inner_sub_right]
      have hsub : z' - z = δ • (EuclideanSpace.single γ' 1 - EuclideanSpace.single γ 1) :=
        add_sub_cancel_left _ _
      rw [hsub, inner_smul_right, inner_sub_right]
      simp [PiLp.inner_apply, PiLp.single_apply, RCLike.inner_apply]
    have hmul_nn : 0 ≤ δ * (c γ' - c γ) := by linarith
    have hsub_nn : 0 ≤ c γ' - c γ := nonneg_of_mul_nonneg_right hmul_nn hδ_pos
    linarith

/-- Variational inequality characterization of `IsGenWardropEqOf` over `feasiblePathPrefs`. -/
theorem isGenWardropEqOf_iff_vi_feasible [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (τ : Link Q → ℝ → ℝ)
    (ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q))
    (o d : V) (lam : ℝ) (y : EuclideanSpace ℝ (Link Q)) :
    IsGenWardropEqOf C τ ω o d lam y ↔
      ∃ z ∈ feasiblePathPrefs Q C o d lam, y = eqFlow Q o d z ∧
        ∀ z' ∈ feasiblePathPrefs Q C o d lam,
          ⟪pathCost Q o d (latencyVecOf τ y + ω y), z⟫ ≤
            ⟪pathCost Q o d (latencyVecOf τ y + ω y), z'⟫ := by
  constructor
  · rintro ⟨hyF, z, hzS, rfl, hward⟩
    have hz : z ∈ feasiblePathPrefs Q C o d lam :=
      (mem_feasiblePathPrefs_iff Q C o d lam z).mpr ⟨hzS, hyF⟩
    exact ⟨z, hz, rfl, (wardrop_variational_iff hz _).mp hward⟩
  · rintro ⟨z, hz, rfl, hvi⟩
    obtain ⟨hzS, hzF⟩ := (mem_feasiblePathPrefs_iff Q C o d lam z).mp hz
    exact ⟨hzF, z, hzS, rfl, (wardrop_variational_iff hz _).mpr hvi⟩

/-- Variational inequality characterization of `IsGenWardropEqOf` over the full simplex
`pathSimplex Q o d lam`. -/
theorem isGenWardropEqOf_iff_vi_simplex [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (τ : Link Q → ℝ → ℝ)
    (ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q))
    (o d : V) (lam : ℝ) (y : EuclideanSpace ℝ (Link Q)) :
    IsGenWardropEqOf C τ ω o d lam y ↔
      y ∈ feasibleFlows C ∧
        ∃ z ∈ pathSimplex Q o d lam, y = eqFlow Q o d z ∧
          ∀ z' ∈ pathSimplex Q o d lam,
            ⟪pathCost Q o d (latencyVecOf τ y + ω y), z⟫ ≤
              ⟪pathCost Q o d (latencyVecOf τ y + ω y), z'⟫ := by
  rw [isGenWardropEqOf_iff_vi_feasible]
  constructor
  · rintro ⟨z, hz, rfl, hvi⟩
    obtain ⟨hzS, hzF⟩ := (mem_feasiblePathPrefs_iff Q C o d lam z).mp hz
    have hward := (wardrop_variational_iff hz _).mpr hvi
    have htop : z ∈ feasiblePathPrefs Q (fun _ ↦ ⊤) o d lam :=
      (mem_feasiblePathPrefs_iff Q (fun _ ↦ ⊤) o d lam z).mpr
        ⟨hzS, (mem_feasibleFlows_iff _ _).mpr fun e ↦
          ⟨((mem_feasibleFlows_iff _ _).mp hzF e).1, ENNReal.ofReal_lt_top⟩⟩
    have hvi_top := (wardrop_variational_iff htop _).mp hward
    refine ⟨hzF, z, hzS, rfl, fun z' hz' ↦ hvi_top z' ?_⟩
    exact (mem_feasiblePathPrefs_iff Q (fun _ ↦ ⊤) o d lam z').mpr
      ⟨hz', (mem_feasibleFlows_iff _ _).mpr fun e ↦
        ⟨eqFlow_nonneg ((mem_pathSimplex_iff Q o d lam z').mp hz').1 e, ENNReal.ofReal_lt_top⟩⟩
  · rintro ⟨hyF, z, hzS, rfl, hvi⟩
    exact ⟨z, (mem_feasiblePathPrefs_iff Q C o d lam z).mpr ⟨hzS, hyF⟩, rfl,
      fun z' hz' ↦ hvi z' ((mem_feasiblePathPrefs_iff Q C o d lam z').mp hz').1⟩

/-- Variational inequality characterization of `IsGenWardropEq` over `feasiblePathPrefs`. -/
theorem isGenWardropEq_iff_vi_feasible [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (φ : Link Q → ℝ → ℝ)
    (ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q))
    (o d : V) (lam : ℝ) (y : EuclideanSpace ℝ (Link Q)) :
    IsGenWardropEq φ ω o d lam y ↔
      ∃ z ∈ feasiblePathPrefs Q (netCap φ) o d lam, y = eqFlow Q o d z ∧
        ∀ z' ∈ feasiblePathPrefs Q (netCap φ) o d lam,
          ⟪pathCost Q o d (latencyVec φ y + ω y), z⟫ ≤
            ⟪pathCost Q o d (latencyVec φ y + ω y), z'⟫ := by
  constructor
  · rintro ⟨hyF, z, hzS, rfl, hward⟩
    have hz : z ∈ feasiblePathPrefs Q (netCap φ) o d lam :=
      (mem_feasiblePathPrefs_iff Q (netCap φ) o d lam z).mpr ⟨hzS, hyF⟩
    exact ⟨z, hz, rfl, (wardrop_variational_iff hz _).mp hward⟩
  · rintro ⟨z, hz, rfl, hvi⟩
    obtain ⟨hzS, hzF⟩ := (mem_feasiblePathPrefs_iff Q (netCap φ) o d lam z).mp hz
    exact ⟨hzF, z, hzS, rfl, (wardrop_variational_iff hz _).mpr hvi⟩

/-- Variational inequality characterization of `IsGenWardropEq` over the full simplex
`pathSimplex Q o d lam`. -/
theorem isGenWardropEq_iff_vi_simplex [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (φ : Link Q → ℝ → ℝ)
    (ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q))
    (o d : V) (lam : ℝ) (y : EuclideanSpace ℝ (Link Q)) :
    IsGenWardropEq φ ω o d lam y ↔
      y ∈ feasibleFlows (netCap φ) ∧
        ∃ z ∈ pathSimplex Q o d lam, y = eqFlow Q o d z ∧
          ∀ z' ∈ pathSimplex Q o d lam,
            ⟪pathCost Q o d (latencyVec φ y + ω y), z⟫ ≤
              ⟪pathCost Q o d (latencyVec φ y + ω y), z'⟫ := by
  rw [isGenWardropEq_iff_vi_feasible]
  constructor
  · rintro ⟨z, hz, rfl, hvi⟩
    obtain ⟨hzS, hzF⟩ := (mem_feasiblePathPrefs_iff Q (netCap φ) o d lam z).mp hz
    have hward := (wardrop_variational_iff hz _).mpr hvi
    have htop : z ∈ feasiblePathPrefs Q (fun _ ↦ ⊤) o d lam :=
      (mem_feasiblePathPrefs_iff Q (fun _ ↦ ⊤) o d lam z).mpr
        ⟨hzS, (mem_feasibleFlows_iff _ _).mpr fun e ↦
          ⟨((mem_feasibleFlows_iff _ _).mp hzF e).1, ENNReal.ofReal_lt_top⟩⟩
    have hvi_top := (wardrop_variational_iff htop _).mp hward
    refine ⟨hzF, z, hzS, rfl, fun z' hz' ↦ hvi_top z' ?_⟩
    exact (mem_feasiblePathPrefs_iff Q (fun _ ↦ ⊤) o d lam z').mpr
      ⟨hz', (mem_feasibleFlows_iff _ _).mpr fun e ↦
        ⟨eqFlow_nonneg ((mem_pathSimplex_iff Q o d lam z').mp hz').1 e, ENNReal.ofReal_lt_top⟩⟩
  · rintro ⟨hyF, z, hzS, rfl, hvi⟩
    exact ⟨z, (mem_feasiblePathPrefs_iff Q (netCap φ) o d lam z).mpr ⟨hzS, hyF⟩, rfl,
      fun z' hz' ↦ hvi z' ((mem_feasiblePathPrefs_iff Q (netCap φ) o d lam z').mp hz').1⟩

/-- Weighing link latencies by `α > 0` and tolls by `β ≥ 0` in perceived path costs is equivalent
to `IsGenWardropEq` with `(β / α)`-scaled tolls. -/
theorem weighted_wardrop_iff [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (φ : Link Q → ℝ → ℝ)
    (ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)) (o d : V) (lam : ℝ)
    {α β : ℝ} (hα : 0 < α) (y : EuclideanSpace ℝ (Link Q)) :
    (y ∈ feasibleFlows (netCap φ) ∧
      ∃ z ∈ pathSimplex Q o d lam, y = eqFlow Q o d z ∧
        ∀ γ, 0 < z γ → ∀ γ',
          pathCost Q o d (α • latencyVec φ y + β • ω y) γ ≤
            pathCost Q o d (α • latencyVec φ y + β • ω y) γ') ↔
      IsGenWardropEq φ (fun y' ↦ (β / α) • ω y') o d lam y := by
  simp only [isGenWardropEq_iff]
  refine and_congr_right fun _ ↦ exists_congr fun z ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun γ ↦ imp_congr_right fun _ ↦
      forall_congr' fun γ' ↦ ?_
  have hscale : α • latencyVec φ y + β • ω y =
      α • (latencyVec φ y + (β / α) • ω y) := by
    ext e
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hα.ne']
  rw [hscale, map_smul, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_iff_of_pos_left hα

end PricingAndWardrop

end Papers.arxiv_1902_00946
