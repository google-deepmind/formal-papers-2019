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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Flow-Density Functions, Link Capacities, and Latency Functions

This module formalizes the single-link flow-density relationship, link capacities, inverse
flow-density functions, link latency functions, regularity and convexity properties, and the
exponential flow-density family from Giacomo Como and Rosario Maggistro,
*Distributed Dynamic Pricing of Multiscale Transportation Networks* (`arXiv:1902.00946v3`),
under standard Lean axioms.

## Main declarations

* **Flow-density functions and link capacities**:
  `Papers.arxiv_1902_00946.IsFlowDensity`, `Papers.arxiv_1902_00946.isFlowDensity_iff`,
  `Papers.arxiv_1902_00946.linkCapacity`, `Papers.arxiv_1902_00946.subCapacity`,
  `Papers.arxiv_1902_00946.subCapacity_convex`, `Papers.arxiv_1902_00946.linkCapacity_pos`,
  `Papers.arxiv_1902_00946.mem_subCapacity_of_nonneg`,
  `Papers.arxiv_1902_00946.image_Ici_eq_subCapacity`,
  `Papers.arxiv_1902_00946.hasDerivWithinAt_of_isFlowDensity`,
  `Papers.arxiv_1902_00946.strictAntiOn_derivWithin_of_isFlowDensity`,
  `Papers.arxiv_1902_00946.derivWithin_pos_of_isFlowDensity`,
  `Papers.arxiv_1902_00946.lipschitzOnWith_of_isFlowDensity`,
  `Papers.arxiv_1902_00946.tendsto_atTop_linkCapacity`.
* **Inverse flow-density functions**:
  `Papers.arxiv_1902_00946.invFlowDensity`, `Papers.arxiv_1902_00946.invFlowDensity_zero`,
  `Papers.arxiv_1902_00946.invFlowDensity_apply_flow`,
  `Papers.arxiv_1902_00946.flow_apply_invFlowDensity`,
  `Papers.arxiv_1902_00946.invFlowDensity_nonneg`,
  `Papers.arxiv_1902_00946.strictMonoOn_invFlowDensity`,
  `Papers.arxiv_1902_00946.strictConvexOn_invFlowDensity`,
  `Papers.arxiv_1902_00946.lipschitzOnWith_invFlowDensity_Icc`,
  `Papers.arxiv_1902_00946.hasDerivWithinAt_invFlowDensity`,
  `Papers.arxiv_1902_00946.derivWithin_invFlowDensity_eq`,
  `Papers.arxiv_1902_00946.contDiffOn_invFlowDensity`,
  `Papers.arxiv_1902_00946.tendsto_invFlowDensity_atTop`.
* **Latency functions and repaired regularity/convexity results**:
  `Papers.arxiv_1902_00946.latencyReal`, `Papers.arxiv_1902_00946.latency`,
  `Papers.arxiv_1902_00946.latencyReal_zero`, `Papers.arxiv_1902_00946.latencyReal_zero_pos`,
  `Papers.arxiv_1902_00946.mul_latencyReal_eq_invFlowDensity`,
  `Papers.arxiv_1902_00946.strictMonoOn_latencyReal`,
  `Papers.arxiv_1902_00946.tendsto_latencyReal_atTop`,
  `Papers.arxiv_1902_00946.latencyReal_eq_integral`,
  `Papers.arxiv_1902_00946.contDiffOn_one_latencyReal`,
  `Papers.arxiv_1902_00946.contDiffOn_two_latencyReal_pos`,
  `Papers.arxiv_1902_00946.contDiffOn_two_latencyReal_of_contDiffOn_three`,
  `Papers.arxiv_1902_00946.derivWithin_latencyReal_eq`,
  `Papers.arxiv_1902_00946.derivWithin_latencyReal_pos`,
  `Papers.arxiv_1902_00946.derivWithin_latencyReal_zero`,
  `Papers.arxiv_1902_00946.derivWithin_latencyReal_zero_pos`,
  `Papers.arxiv_1902_00946.strictConvexOn_mul_latencyReal`,
  `Papers.arxiv_1902_00946.contDiffOn_two_mul_latencyReal`,
  `Papers.arxiv_1902_00946.secondDeriv_mul_latencyReal_eq`,
  `Papers.arxiv_1902_00946.secondDeriv_mul_latencyReal_pos`.
* **Concrete exponential flow-density example**:
  `Papers.arxiv_1902_00946.expFlowDensity`,
  `Papers.arxiv_1902_00946.isFlowDensity_expFlowDensity`,
  `Papers.arxiv_1902_00946.contDiffOn_three_expFlowDensity`,
  `Papers.arxiv_1902_00946.linkCapacity_expFlowDensity`,
  `Papers.arxiv_1902_00946.invFlowDensity_expFlowDensity`,
  `Papers.arxiv_1902_00946.latencyReal_expFlowDensity_zero`,
  `Papers.arxiv_1902_00946.latencyReal_expFlowDensity_pos`.

## Source correspondence

`tolls_TAC_rev_2_submitted_Arxiv.tex` (`arXiv:1902.00946v3`):

* Section II.2, Assumption 1 (lines 687–698):
  `IsFlowDensity`, `linkCapacity`, `subCapacity`, and derivative/monotonicity/Lipschitz APIs.
* Section II.2, Eq. (5) (lines 703–713): `latencyReal`, `latency`.
* Section II.2, Lemma 1 (Eq. (6), lines 715–720) and Appendix A (lines 1852–1876):
  `strictMonoOn_latencyReal`, `latencyReal_zero_pos`, `contDiffOn_one_latencyReal`,
  `contDiffOn_two_latencyReal_pos`, `contDiffOn_two_latencyReal_of_contDiffOn_three`,
  `derivWithin_latencyReal_eq`, `derivWithin_latencyReal_pos`, `derivWithin_latencyReal_zero`,
  `strictConvexOn_mul_latencyReal`, `secondDeriv_mul_latencyReal_eq`,
  `secondDeriv_mul_latencyReal_pos`.
* Section II.2, Example 1 (Eqs. (9)–(10), lines 769–783):
  `expFlowDensity`, `isFlowDensity_expFlowDensity`, `linkCapacity_expFlowDensity`,
  `invFlowDensity_expFlowDensity`, `latencyReal_expFlowDensity_zero`,
  `latencyReal_expFlowDensity_pos`.

## Formalization notes

In `tolls_TAC_rev_2_submitted_Arxiv.tex` (`arXiv:1902.00946v3`, Section II.2, Lemma 1 and
Appendix A):

1. Assumption 1 imposes `C^2` regularity on `[0, \infty)`, which implies
   `ContDiffOn ℝ 1 (latencyReal φ) (subCapacity (linkCapacity φ))` (`contDiffOn_one_latencyReal`)
   and `ContDiffOn ℝ 2 (latencyReal φ) (subCapacity (linkCapacity φ) \ {0})`
   (`contDiffOn_two_latencyReal_pos`), whereas twice differentiability of `latencyReal φ` at `0`
   need not hold without higher regularity near `0`
   (`contDiffOn_two_latencyReal_of_contDiffOn_three`).
2. Equation (6) applies to positive flows `0 < y < C_i`; at `y = 0`, the right-hand
   derivative is `-φ''(0) / (2 * φ'(0)^3)` (`derivWithin_latencyReal_zero`), which is `≥ 0` in
   general and strictly positive whenever `φ''(0) < 0` (`derivWithin_latencyReal_zero_pos`).
3. Strict concavity of a `C^2` function guarantees `φ''(x) ≤ 0` rather than `φ''(x) < 0`
   everywhere, so Appendix A's inequality `(y * τ(y))'' > 0` holds at points where `φ''(x) < 0`
   (`secondDeriv_mul_latencyReal_pos`), while strict convexity of `y ↦ y * τ(y)` on `[0, C_i)`
   (`strictConvexOn_mul_latencyReal`) holds unconditionally via
   `y * latencyReal φ y = invFlowDensity φ y`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology unitInterval

namespace Papers.arxiv_1902_00946

/-! ### 1. Flow-Density Functions and Link Capacities -/

/-- **Assumption 1 (label: `assumption:flow-function`, Section II.2)**: a flow-density
function `φ : ℝ → ℝ` on `[0, ∞)` is twice continuously differentiable on `[0, ∞)`, strictly
increasing on `[0, ∞)`, strictly concave on `[0, ∞)`, and satisfies `φ 0 = 0`. -/
@[mk_iff]
class IsFlowDensity (φ : ℝ → ℝ) : Prop where
  /-- `φ` is twice continuously differentiable on `[0, ∞)`. -/
  contDiffOn : ContDiffOn ℝ 2 φ (Set.Ici 0)
  /-- `φ` is strictly increasing on `[0, ∞)`. -/
  strictMonoOn : StrictMonoOn φ (Set.Ici 0)
  /-- `φ` is strictly concave on `[0, ∞)`. -/
  strictConcaveOn : StrictConcaveOn ℝ (Set.Ici 0) φ
  /-- Zero traffic density produces zero outflow. -/
  map_zero : φ 0 = 0

attribute [local simp, local grind =] isFlowDensity_iff

/-- Maximum flow capacity `C_i = sup {φ x : x ≥ 0}` as an extended nonnegative real number. -/
noncomputable def linkCapacity (φ : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ x : Set.Ici (0 : ℝ), ENNReal.ofReal (φ x.1)

/-- Definitional expansion of `linkCapacity`. -/
theorem linkCapacity_def (φ : ℝ → ℝ) :
    linkCapacity φ = ⨆ x : Set.Ici (0 : ℝ), ENNReal.ofReal (φ x.1) := by rfl

/-- The sub-capacity flow interval `[0, C) ⊆ ℝ` associated with a capacity `C : ℝ≥0∞`. -/
def subCapacity (C : ℝ≥0∞) : Set ℝ :=
  {y | 0 ≤ y ∧ ENNReal.ofReal y < C}

/-- Definitional expansion of `subCapacity`. -/
theorem subCapacity_def (C : ℝ≥0∞) :
    subCapacity C = {y | 0 ≤ y ∧ ENNReal.ofReal y < C} := by rfl

@[simp, grind =]
theorem mem_subCapacity {C : ℝ≥0∞} {y : ℝ} :
    y ∈ subCapacity C ↔ 0 ≤ y ∧ ENNReal.ofReal y < C := by rfl

@[simp]
theorem subCapacity_zero : subCapacity 0 = ∅ := by
  ext y
  simp

@[simp]
theorem subCapacity_top : subCapacity ⊤ = Set.Ici 0 := by
  ext y
  simp [ENNReal.ofReal_lt_top]

/-- When `C ≠ ⊤`, `subCapacity C` is the half-open interval `[0, C.toReal)`. -/
theorem subCapacity_eq_Ico {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    subCapacity C = Set.Ico 0 C.toReal := by
  ext y
  simp only [mem_subCapacity, Set.mem_Ico]
  exact and_congr_right fun hy ↦ ENNReal.ofReal_lt_iff_lt_toReal hy hC

/-- Every sub-capacity interval `subCapacity C` is convex. -/
theorem subCapacity_convex (C : ℝ≥0∞) : Convex ℝ (subCapacity C) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  refine ⟨by change 0 ≤ a * y₁ + b * y₂; nlinarith [hy₁.1, hy₂.1], ?_⟩
  have hle : a • y₁ + b • y₂ ≤ max y₁ y₂ := by
    change a * y₁ + b * y₂ ≤ max y₁ y₂
    have h1 : a * y₁ ≤ a * max y₁ y₂ := mul_le_mul_of_nonneg_left (le_max_left _ _) ha
    have h2 : b * y₂ ≤ b * max y₁ y₂ := mul_le_mul_of_nonneg_left (le_max_right _ _) hb
    calc a * y₁ + b * y₂ ≤ a * max y₁ y₂ + b * max y₁ y₂ := add_le_add h1 h2
      _ = (a + b) * max y₁ y₂ := (add_mul a b (max y₁ y₂)).symm
      _ = max y₁ y₂ := by rw [hab, one_mul]
  refine (ENNReal.ofReal_le_ofReal hle).trans_lt ?_
  rcases le_total y₁ y₂ with h | h
  · simpa [max_eq_right h] using hy₂.2
  · simpa [max_eq_left h] using hy₁.2

/-- Every positive capacity `0 < C` makes `subCapacity C` a domain with unique derivatives. -/
theorem uniqueDiffOn_subCapacity {C : ℝ≥0∞} (hC : 0 < C) :
    UniqueDiffOn ℝ (subCapacity C) := by
  rcases eq_or_ne C ⊤ with rfl | hCtop
  · simpa using uniqueDiffOn_Ici (0 : ℝ)
  · rw [subCapacity_eq_Ico hCtop]
    exact uniqueDiffOn_Ico (0 : ℝ) C.toReal

/-- `0` lies in `subCapacity C` whenever `0 < C`. -/
theorem zero_mem_subCapacity {C : ℝ≥0∞} (hC : 0 < C) : (0 : ℝ) ∈ subCapacity C :=
  ⟨le_rfl, by simpa using hC⟩

section FlowDensityAPI

variable {φ : ℝ → ℝ} [hφ : IsFlowDensity φ]

/-- A flow-density function maps `[0, ∞)` into `[0, ∞)`. -/
theorem flowDensity_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ φ x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp [hφ.map_zero]
  · exact (hφ.map_zero ▸ hφ.strictMonoOn Set.self_mem_Ici hx hxpos).le

/-- The link capacity `linkCapacity φ` of a flow-density function is strictly positive. -/
theorem linkCapacity_pos : 0 < linkCapacity φ := by
  have h01 : φ 0 < φ 1 := hφ.strictMonoOn Set.self_mem_Ici zero_le_one zero_lt_one
  rw [hφ.map_zero] at h01
  exact (ENNReal.ofReal_pos.mpr h01).trans_le (le_iSup (fun x : Set.Ici (0 : ℝ) ↦
    ENNReal.ofReal (φ x.1)) ⟨1, zero_le_one⟩)

/-- Every nonnegative density `x ≥ 0` produces a flow `φ x` strictly below `linkCapacity φ`. -/
theorem mem_subCapacity_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    φ x ∈ subCapacity (linkCapacity φ) := by
  refine ⟨flowDensity_nonneg hx, ?_⟩
  have hx1 : (0 : ℝ) ≤ x + 1 := by linarith
  have hlt : φ x < φ (x + 1) := hφ.strictMonoOn hx hx1 (lt_add_one x)
  have hnn : 0 ≤ φ x := flowDensity_nonneg hx
  have hpos : 0 < φ (x + 1) := hnn.trans_lt hlt
  have hof : ENNReal.ofReal (φ x) < ENNReal.ofReal (φ (x + 1)) :=
    (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt
  exact hof.trans_le (le_iSup (fun z : Set.Ici (0 : ℝ) ↦ ENNReal.ofReal (φ z.1))
    ⟨x + 1, hx1⟩)

/-- The image of `[0, ∞)` under a flow-density function `φ` is `subCapacity (linkCapacity φ)`. -/
theorem image_Ici_eq_subCapacity :
    φ '' Set.Ici 0 = subCapacity (linkCapacity φ) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mem_subCapacity_of_nonneg hx
  · intro hy
    rcases eq_or_lt_of_le hy.1 with rfl | hypos
    · exact ⟨0, Set.self_mem_Ici, hφ.map_zero⟩
    · have hsup : ENNReal.ofReal y < ⨆ x : Set.Ici (0 : ℝ), ENNReal.ofReal (φ x.1) := hy.2
      obtain ⟨⟨b, hb⟩, hby⟩ := lt_iSup_iff.mp hsup
      have hb_pos : 0 < φ b := by
        by_contra hle
        rw [not_lt] at hle
        have hzero : ENNReal.ofReal (φ b) = 0 := ENNReal.ofReal_eq_zero.mpr hle
        simp [hzero] at hby
      have hy_lt : y < φ b := (ENNReal.ofReal_lt_ofReal_iff hb_pos).mp hby
      have hcont : ContinuousOn φ (Set.Icc 0 b) :=
        hφ.contDiffOn.continuousOn.mono fun _ hz ↦ hz.1
      have hmem : y ∈ Set.Icc (φ 0) (φ b) := by
        rw [hφ.map_zero]
        exact ⟨hy.1, hy_lt.le⟩
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hb hcont hmem
      exact ⟨x, hx.1, hfx⟩

/-- At every `x ≥ 0`, a flow-density function has a within-`[0, ∞)` derivative equal to
`derivWithin φ (Set.Ici 0) x`. -/
theorem hasDerivWithinAt_of_isFlowDensity {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt φ (derivWithin φ (Set.Ici 0) x) (Set.Ici 0) x :=
  ((hφ.contDiffOn.differentiableOn (by norm_num)) x hx).hasDerivWithinAt

/-- The derivative `derivWithin φ (Set.Ici 0)` of a flow-density function is strictly antitone
on `[0, ∞)`. -/
theorem strictAntiOn_derivWithin_of_isFlowDensity :
    StrictAntiOn (derivWithin φ (Set.Ici 0)) (Set.Ici 0) :=
  hφ.strictConcaveOn.strictAntiOn_derivWithin (hφ.contDiffOn.differentiableOn (by norm_num))

/-- The derivative `derivWithin φ (Set.Ici 0) x` of a flow-density function is strictly positive
at every `x ≥ 0`. -/
theorem derivWithin_pos_of_isFlowDensity {x : ℝ} (hx : 0 ≤ x) :
    0 < derivWithin φ (Set.Ici 0) x := by
  have hx1 : (0 : ℝ) ≤ x + 1 := add_nonneg hx zero_le_one
  have hanti := strictAntiOn_derivWithin_of_isFlowDensity (φ := φ) hx hx1 (lt_add_one x)
  have hnonneg : 0 ≤ derivWithin φ (Set.Ici 0) (x + 1) := by
    have hd : HasDerivWithinAt φ (derivWithin φ (Set.Ici 0) (x + 1)) (Set.Ici 0) (x + 1) :=
      hasDerivWithinAt_of_isFlowDensity hx1
    have hsub : Set.Ioi (x + 1) ⊆ Set.Ici (0 : ℝ) \ {x + 1} := fun z hz ↦
      ⟨hx1.trans (Set.mem_Ioi.mp hz).le, ne_of_gt hz⟩
    have htend := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono (x + 1) hsub)
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz1 : x + 1 < z := Set.mem_Ioi.mp hz
    have hlt : φ (x + 1) < φ z := hφ.strictMonoOn hx1 (hx1.trans hz1.le) hz1
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr hz1.le)
  exact hnonneg.trans_lt hanti

/-- A flow-density function is globally Lipschitz on `[0, ∞)` with Lipschitz constant
`derivWithin φ (Set.Ici 0) 0`. -/
theorem lipschitzOnWith_of_isFlowDensity :
    LipschitzOnWith (Real.toNNReal (derivWithin φ (Set.Ici 0) 0)) φ (Set.Ici 0) := by
  refine (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun x hx ↦ hasDerivWithinAt_of_isFlowDensity hx) fun x hx ↦ ?_
  have hxpos : 0 < derivWithin φ (Set.Ici 0) x := derivWithin_pos_of_isFlowDensity hx
  have hxle : derivWithin φ (Set.Ici 0) x ≤ derivWithin φ (Set.Ici 0) 0 :=
    (strictAntiOn_derivWithin_of_isFlowDensity (φ := φ)).antitoneOn Set.self_mem_Ici hx hx
  have h0pos : 0 < derivWithin φ (Set.Ici 0) 0 := derivWithin_pos_of_isFlowDensity (φ := φ) le_rfl
  rw [Real.nnNorm_of_nonneg hxpos.le, ← NNReal.coe_le_coe, Real.coe_toNNReal _ h0pos.le]
  exact hxle

/-- Explicit Lipschitz inequality `|φ x₁ - φ x₂| ≤ derivWithin φ (Set.Ici 0) 0 * |x₁ - x₂|`
on `[0, ∞)`. -/
theorem abs_sub_le_derivWithin_zero_mul_abs_sub {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    |φ x₁ - φ x₂| ≤ derivWithin φ (Set.Ici 0) 0 * |x₁ - x₂| := by
  have hlip := (lipschitzOnWith_of_isFlowDensity (φ := φ)).dist_le_mul x₁ hx₁ x₂ hx₂
  have h0pos : 0 ≤ derivWithin φ (Set.Ici 0) 0 :=
    (derivWithin_pos_of_isFlowDensity le_rfl).le
  simpa [Real.dist_eq, Real.coe_toNNReal _ h0pos] using hlip

/-- As `x → +∞`, `ENNReal.ofReal (φ x)` converges to `linkCapacity φ`. -/
theorem tendsto_atTop_linkCapacity :
    Tendsto (fun x ↦ ENNReal.ofReal (φ x)) atTop (𝓝 (linkCapacity φ)) := by
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨⟨x₀, hx₀⟩, hx₀b⟩ := lt_iSup_iff.mp hb
    filter_upwards [eventually_ge_atTop x₀] with x hx
    exact hx₀b.trans_le (ENNReal.ofReal_le_ofReal
      (hφ.strictMonoOn.monotoneOn hx₀ (hx₀.trans hx) hx))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact (le_iSup (fun z : Set.Ici (0 : ℝ) ↦ ENNReal.ofReal (φ z.1)) ⟨x, hx⟩).trans_lt hc

end FlowDensityAPI

/-! ### 2. Inverse Flow-Density Functions -/

/-- Inverse flow-density function `φ⁻¹` on `[0, C_i)`, defined via `Function.invFunOn` on
`Set.Ici 0`. -/
noncomputable def invFlowDensity (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  Function.invFunOn φ (Set.Ici 0) y

/-- Definitional expansion of `invFlowDensity`. -/
theorem invFlowDensity_def (φ : ℝ → ℝ) (y : ℝ) :
    invFlowDensity φ y = Function.invFunOn φ (Set.Ici 0) y := by rfl

section InvFlowDensityAPI

variable {φ : ℝ → ℝ} [hφ : IsFlowDensity φ]

/-- A flow-density function `φ` maps `[0, ∞)` bijectively onto `subCapacity (linkCapacity φ)`. -/
theorem bijOn_flowDensity :
    Set.BijOn φ (Set.Ici 0) (subCapacity (linkCapacity φ)) :=
  ⟨fun _ hx ↦ mem_subCapacity_of_nonneg hx, hφ.strictMonoOn.injOn,
    image_Ici_eq_subCapacity.symm.subset⟩

/-- For every nonnegative density `x ≥ 0`, `invFlowDensity φ (φ x) = x`. -/
theorem invFlowDensity_apply_flow {x : ℝ} (hx : 0 ≤ x) :
    invFlowDensity φ (φ x) = x :=
  (bijOn_flowDensity (φ := φ)).invOn_invFunOn.1 hx

/-- For every sub-capacity flow `y ∈ subCapacity (linkCapacity φ)`, `φ (invFlowDensity φ y) = y`. -/
theorem flow_apply_invFlowDensity {y : ℝ} (hy : y ∈ subCapacity (linkCapacity φ)) :
    φ (invFlowDensity φ y) = y :=
  (bijOn_flowDensity (φ := φ)).invOn_invFunOn.2 hy

/-- The inverse flow-density maps `0` to `0`. -/
@[simp]
theorem invFlowDensity_zero : invFlowDensity φ 0 = 0 := by
  calc invFlowDensity φ 0 = invFlowDensity φ (φ 0) := by rw [hφ.map_zero]
    _ = 0 := invFlowDensity_apply_flow le_rfl

/-- For every sub-capacity flow `y`, `0 ≤ invFlowDensity φ y`. -/
theorem invFlowDensity_nonneg {y : ℝ} (hy : y ∈ subCapacity (linkCapacity φ)) :
    0 ≤ invFlowDensity φ y :=
  (bijOn_flowDensity (φ := φ)).surjOn.mapsTo_invFunOn hy

/-- `invFlowDensity φ` is strictly increasing on `subCapacity (linkCapacity φ)`. -/
theorem strictMonoOn_invFlowDensity :
    StrictMonoOn (invFlowDensity φ) (subCapacity (linkCapacity φ)) := by
  intro y₁ hy₁ y₂ hy₂ hy
  by_contra hle
  rw [not_lt] at hle
  have hmono := hφ.strictMonoOn.monotoneOn (invFlowDensity_nonneg hy₂) (invFlowDensity_nonneg hy₁)
    hle
  rw [flow_apply_invFlowDensity hy₂, flow_apply_invFlowDensity hy₁] at hmono
  exact hy.not_ge hmono

/-- `invFlowDensity φ` is strictly convex on `subCapacity (linkCapacity φ)`. -/
theorem strictConvexOn_invFlowDensity :
    StrictConvexOn ℝ (subCapacity (linkCapacity φ)) (invFlowDensity φ) := by
  refine ⟨subCapacity_convex _, fun y₁ hy₁ y₂ hy₂ hne a b ha hb hab ↦ ?_⟩
  set x₁ := invFlowDensity φ y₁
  set x₂ := invFlowDensity φ y₂
  have hx₁ : 0 ≤ x₁ := invFlowDensity_nonneg hy₁
  have hx₂ : 0 ≤ x₂ := invFlowDensity_nonneg hy₂
  have hxne : x₁ ≠ x₂ := fun heq ↦ hne (by
    change invFlowDensity φ y₁ = invFlowDensity φ y₂ at heq
    rw [← flow_apply_invFlowDensity hy₁, ← flow_apply_invFlowDensity hy₂, heq])
  have hconc : a * y₁ + b * y₂ < φ (a * x₁ + b * x₂) := by
    have h := hφ.strictConcaveOn.2 hx₁ hx₂ hxne ha hb hab
    simp only [smul_eq_mul] at h
    rwa [flow_apply_invFlowDensity hy₁, flow_apply_invFlowDensity hy₂] at h
  have hcomb_mem : a * y₁ + b * y₂ ∈ subCapacity (linkCapacity φ) :=
    subCapacity_convex _ hy₁ hy₂ ha.le hb.le hab
  have hxcomb : 0 ≤ a * x₁ + b * x₂ := by positivity
  have hφ_mem : φ (a * x₁ + b * x₂) ∈ subCapacity (linkCapacity φ) :=
    mem_subCapacity_of_nonneg hxcomb
  calc invFlowDensity φ (a • y₁ + b • y₂)
      = invFlowDensity φ (a * y₁ + b * y₂) := by rfl
    _ < invFlowDensity φ (φ (a * x₁ + b * x₂)) :=
        strictMonoOn_invFlowDensity hcomb_mem hφ_mem hconc
    _ = a * x₁ + b * x₂ := invFlowDensity_apply_flow hxcomb

/-- For every `c ∈ subCapacity (linkCapacity φ)`, `invFlowDensity φ` is Lipschitz on `[0, c]` with
Lipschitz constant `(derivWithin φ (Set.Ici 0) (invFlowDensity φ c))⁻¹`. -/
theorem lipschitzOnWith_invFlowDensity_Icc {c : ℝ} (hc : c ∈ subCapacity (linkCapacity φ)) :
    LipschitzOnWith (Real.toNNReal (derivWithin φ (Set.Ici 0) (invFlowDensity φ c))⁻¹)
      (invFlowDensity φ) (Set.Icc 0 c) := by
  have hc_pos : 0 < derivWithin φ (Set.Ici 0) (invFlowDensity φ c) :=
    derivWithin_pos_of_isFlowDensity (invFlowDensity_nonneg hc)
  have hinv_nn : 0 ≤ (derivWithin φ (Set.Ici 0) (invFlowDensity φ c))⁻¹ :=
    (inv_pos.mpr hc_pos).le
  refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
  wlog hy12 : y₁ ≤ y₂ generalizing y₁ y₂
  · rw [dist_comm, dist_comm y₁ y₂]
    exact this y₂ hy₂ y₁ hy₁ (le_of_not_ge hy12)
  have hy₁_sub : y₁ ∈ subCapacity (linkCapacity φ) :=
    ⟨hy₁.1, (ENNReal.ofReal_le_ofReal hy₁.2).trans_lt hc.2⟩
  have hy₂_sub : y₂ ∈ subCapacity (linkCapacity φ) :=
    ⟨hy₂.1, (ENNReal.ofReal_le_ofReal hy₂.2).trans_lt hc.2⟩
  rcases eq_or_lt_of_le hy12 with rfl | hlt
  · simp
  set x₁ := invFlowDensity φ y₁
  set x₂ := invFlowDensity φ y₂
  have hx12 : x₁ < x₂ := strictMonoOn_invFlowDensity hy₁_sub hy₂_sub hlt
  have hx₁ : 0 ≤ x₁ := invFlowDensity_nonneg hy₁_sub
  have hx₂c : x₂ ≤ invFlowDensity φ c :=
    strictMonoOn_invFlowDensity.monotoneOn hy₂_sub hc hy₂.2
  have hcont : ContinuousOn φ (Set.Icc x₁ x₂) :=
    hφ.contDiffOn.continuousOn.mono fun _ hx ↦ hx₁.trans hx.1
  have hdiff : DifferentiableOn ℝ φ (Set.Ioo x₁ x₂) := fun t ht ↦
    ((hφ.contDiffOn.differentiableOn (by norm_num)) t (hx₁.trans ht.1.le)).differentiableAt
      (Ici_mem_nhds (hx₁.trans_lt ht.1)) |>.differentiableWithinAt
  obtain ⟨t, ht, hdt⟩ := exists_deriv_eq_slope φ hx12 hcont hdiff
  have ht0 : 0 < t := hx₁.trans_lt ht.1
  have hdt_within : deriv φ t = derivWithin φ (Set.Ici 0) t :=
    (derivWithin_of_mem_nhds (Ici_mem_nhds ht0)).symm
  have hlow : derivWithin φ (Set.Ici 0) (invFlowDensity φ c) ≤ deriv φ t := by
    rw [hdt_within]
    exact (strictAntiOn_derivWithin_of_isFlowDensity (φ := φ)).antitoneOn
      ht0.le (invFlowDensity_nonneg hc) (ht.2.le.trans hx₂c)
  rw [hdt, flow_apply_invFlowDensity hy₁_sub, flow_apply_invFlowDensity hy₂_sub,
    le_div_iff₀ (sub_pos.mpr hx12)] at hlow
  have hmul : x₂ - x₁ ≤ (derivWithin φ (Set.Ici 0) (invFlowDensity φ c))⁻¹ * (y₂ - y₁) := by
    rw [inv_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]
    exact hlow
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm x₁ x₂, abs_sub_comm y₁ y₂,
    abs_of_nonneg (sub_nonneg.mpr hx12.le), abs_of_nonneg (sub_nonneg.mpr hlt.le),
    Real.coe_toNNReal _ hinv_nn]
  exact hmul

omit hφ in
private lemma nhdsWithin_subCapacity_mem_Icc {y : ℝ}
    (hy : y ∈ subCapacity (linkCapacity φ)) :
    ∃ c ∈ subCapacity (linkCapacity φ), y < c ∧
      Set.Icc 0 c ∈ 𝓝[subCapacity (linkCapacity φ)] y := by
  rcases eq_or_ne (linkCapacity φ) ⊤ with htop | hfin
  · refine ⟨y + 1, ?_, lt_add_one y, ?_⟩
    · rw [htop, subCapacity_top]
      exact add_nonneg hy.1 zero_le_one
    · refine mem_nhdsWithin.mpr ⟨Set.Iio (y + 1), isOpen_Iio, lt_add_one y, fun z hz ↦ ?_⟩
      exact ⟨hz.2.1, hz.1.le⟩
  · have hy_lt : y < (linkCapacity φ).toReal := by
      rw [subCapacity_eq_Ico hfin] at hy
      exact hy.2
    let c := (y + (linkCapacity φ).toReal) / 2
    have hcy : y < c := by dsimp [c]; linarith
    have hc_lt : c < (linkCapacity φ).toReal := by dsimp [c]; linarith
    refine ⟨c, ?_, hcy, ?_⟩
    · rw [subCapacity_eq_Ico hfin]
      exact ⟨hy.1.trans hcy.le, hc_lt⟩
    · refine mem_nhdsWithin.mpr ⟨Set.Iio c, isOpen_Iio, hcy, fun z hz ↦ ?_⟩
      exact ⟨hz.2.1, hz.1.le⟩

/-- `invFlowDensity φ` is continuous on `subCapacity (linkCapacity φ)`. -/
theorem continuousOn_invFlowDensity :
    ContinuousOn (invFlowDensity φ) (subCapacity (linkCapacity φ)) := by
  intro y hy
  obtain ⟨c, hc, hcy, hmem⟩ := nhdsWithin_subCapacity_mem_Icc hy
  exact ((lipschitzOnWith_invFlowDensity_Icc hc).continuousOn.continuousWithinAt
    ⟨hy.1, hcy.le⟩).mono_of_mem_nhdsWithin hmem

/-- For every `y ∈ subCapacity (linkCapacity φ)`, `invFlowDensity φ` is differentiable within
`subCapacity (linkCapacity φ)` at `y` with derivative
`(derivWithin φ (Set.Ici 0) (invFlowDensity φ y))⁻¹`. -/
theorem hasDerivWithinAt_invFlowDensity {y : ℝ} (hy : y ∈ subCapacity (linkCapacity φ)) :
    HasDerivWithinAt (invFlowDensity φ)
      (derivWithin φ (Set.Ici 0) (invFlowDensity φ y))⁻¹ (subCapacity (linkCapacity φ)) y := by
  set x := invFlowDensity φ y
  have hx : 0 ≤ x := invFlowDensity_nonneg hy
  have hφx_pos : 0 < derivWithin φ (Set.Ici 0) x := derivWithin_pos_of_isFlowDensity hx
  let e : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (derivWithin φ (Set.Ici 0) x) hφx_pos.ne')
  have he_coe : (e : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (derivWithin φ (Set.Ici 0) x) := by
    ext
    simp [e]
  have he_symm : (e.symm : ℝ →L[ℝ] ℝ) 1 = (derivWithin φ (Set.Ici 0) x)⁻¹ := by
    simp [e]
  have hφ_fderiv : HasFDerivWithinAt φ (e : ℝ →L[ℝ] ℝ) (Set.Ici 0) x := by
    rw [he_coe]
    exact (hasDerivWithinAt_of_isFlowDensity hx).hasFDerivWithinAt
  have hg_tend : Tendsto (invFlowDensity φ) (𝓝[subCapacity (linkCapacity φ)] y)
      (𝓝[Set.Ici 0] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuousOn_invFlowDensity y hy, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact invFlowDensity_nonneg hz
  have hinv_fderiv : HasFDerivWithinAt (invFlowDensity φ) (e.symm : ℝ →L[ℝ] ℝ)
      (subCapacity (linkCapacity φ)) y :=
    hφ_fderiv.of_local_left_inverse hg_tend hy
      (eventually_nhdsWithin_of_forall fun z hz ↦ flow_apply_invFlowDensity hz)
  simpa only [he_symm] using hinv_fderiv.hasDerivWithinAt

/-- Derivative formula for the inverse flow-density on `subCapacity (linkCapacity φ)`. -/
theorem derivWithin_invFlowDensity_eq {y : ℝ} (hy : y ∈ subCapacity (linkCapacity φ)) :
    derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)) y =
      (derivWithin φ (Set.Ici 0) (invFlowDensity φ y))⁻¹ :=
  (hasDerivWithinAt_invFlowDensity hy).derivWithin
    (uniqueDiffOn_subCapacity linkCapacity_pos y hy)

/-- If `φ` is `C^n` on `[0, ∞)` with `1 ≤ n`, then `invFlowDensity φ` is `C^n` on
`subCapacity (linkCapacity φ)`. -/
theorem contDiffOn_invFlowDensity_of_contDiffOn {n : ℕ} (hn : 1 ≤ n)
    (hφn : ContDiffOn ℝ n φ (Set.Ici 0)) :
    ContDiffOn ℝ n (invFlowDensity φ) (subCapacity (linkCapacity φ)) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · rw [Nat.cast_one, contDiffOn_one_iff_derivWithin (uniqueDiffOn_subCapacity linkCapacity_pos)]
      refine ⟨fun y hy ↦ (hasDerivWithinAt_invFlowDensity hy).differentiableWithinAt, ?_⟩
      refine ContinuousOn.congr ?_ fun y hy ↦ derivWithin_invFlowDensity_eq hy
      have hcont_d : ContinuousOn (derivWithin φ (Set.Ici 0)) (Set.Ici 0) :=
        hφn.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
      exact (hcont_d.comp continuousOn_invFlowDensity fun _ hy ↦
        invFlowDensity_nonneg hy).inv₀ fun y hy ↦
          (derivWithin_pos_of_isFlowDensity (invFlowDensity_nonneg hy)).ne'
    · have hm1 : 1 ≤ m + 1 := by omega
      have hφm1 : ContDiffOn ℝ (m + 1 : ℕ) φ (Set.Ici 0) :=
        hφn.of_le (by exact_mod_cast Nat.le_succ (m + 1))
      have ih_g : ContDiffOn ℝ (m + 1 : ℕ) (invFlowDensity φ)
          (subCapacity (linkCapacity φ)) := ih hm1 hφm1
      have hφd : ContDiffOn ℝ (m + 1 : ℕ) (derivWithin φ (Set.Ici 0)) (Set.Ici 0) := by
        have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) + 1 ≤ ((m + 2 : ℕ) : WithTop ℕ∞) := by
          norm_cast
        exact hφn.derivWithin (uniqueDiffOn_Ici 0) hcast
      have hgd : ContDiffOn ℝ (m + 1 : ℕ)
          (derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)))
          (subCapacity (linkCapacity φ)) := by
        refine ContDiffOn.congr ?_ fun y hy ↦ derivWithin_invFlowDensity_eq hy
        exact (hφd.comp ih_g fun _ hy ↦ invFlowDensity_nonneg hy).inv fun y hy ↦
          (derivWithin_pos_of_isFlowDensity (invFlowDensity_nonneg hy)).ne'
      have hsucc := contDiffOn_succ_iff_derivWithin (𝕜 := ℝ)
        (n := ((m + 1 : ℕ) : WithTop ℕ∞)) (uniqueDiffOn_subCapacity (linkCapacity_pos (φ := φ)))
        (f := invFlowDensity φ)
      have hcast2 : ((m + 2 : ℕ) : WithTop ℕ∞) = ((m + 1 : ℕ) : WithTop ℕ∞) + 1 := by
        norm_cast
      rw [hcast2]
      exact hsucc.mpr ⟨fun y hy ↦ (hasDerivWithinAt_invFlowDensity hy).differentiableWithinAt,
        fun h ↦ by simp at h, hgd⟩

/-- `invFlowDensity φ` is twice continuously differentiable on `subCapacity (linkCapacity φ)`. -/
theorem contDiffOn_invFlowDensity :
    ContDiffOn ℝ 2 (invFlowDensity φ) (subCapacity (linkCapacity φ)) :=
  contDiffOn_invFlowDensity_of_contDiffOn (by norm_num) hφ.contDiffOn

/-- When `linkCapacity φ < ⊤`, `invFlowDensity φ y → +∞` as `y → (linkCapacity φ).toReal⁻`. -/
theorem tendsto_invFlowDensity_atTop (hC : linkCapacity φ < ⊤) :
    Tendsto (invFlowDensity φ) (𝓝[<] (linkCapacity φ).toReal) atTop := by
  rw [tendsto_atTop]
  intro M
  set x₀ := max M 0
  have hx₀ : 0 ≤ x₀ := le_max_right M 0
  have hφx₀ : φ x₀ ∈ subCapacity (linkCapacity φ) := mem_subCapacity_of_nonneg hx₀
  have hlt : φ x₀ < (linkCapacity φ).toReal := by
    rw [subCapacity_eq_Ico hC.ne] at hφx₀
    exact hφx₀.2
  filter_upwards [Ioo_mem_nhdsLT hlt] with y hy
  have hy_sub : y ∈ subCapacity (linkCapacity φ) := by
    rw [subCapacity_eq_Ico hC.ne]
    exact ⟨(flowDensity_nonneg hx₀).trans hy.1.le, hy.2⟩
  have hmono : invFlowDensity φ (φ x₀) ≤ invFlowDensity φ y :=
    strictMonoOn_invFlowDensity.monotoneOn hφx₀ hy_sub hy.1.le
  rw [invFlowDensity_apply_flow hx₀] at hmono
  exact (le_max_left M 0).trans hmono

end InvFlowDensityAPI

/-! ### 3. Latency Functions and Repaired Regularity / Convexity -/

/-- Real-valued latency function `τ_i(y)` on `[0, C_i)`, defined by `(φ'(0))⁻¹` at `y = 0` and
`φ⁻¹(y) / y` for `y ≠ 0`. -/
noncomputable def latencyReal (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y = 0 then (derivWithin φ (Set.Ici 0) 0)⁻¹ else invFlowDensity φ y / y

/-- Definitional expansion of `latencyReal`. -/
theorem latencyReal_def (φ : ℝ → ℝ) (y : ℝ) :
    latencyReal φ y =
      if y = 0 then (derivWithin φ (Set.Ici 0) 0)⁻¹ else invFlowDensity φ y / y := by rfl

@[simp]
theorem latencyReal_zero (φ : ℝ → ℝ) :
    latencyReal φ 0 = (derivWithin φ (Set.Ici 0) 0)⁻¹ :=
  ite_eq_left rfl

@[simp]
theorem latencyReal_of_ne_zero (φ : ℝ → ℝ) {y : ℝ} (hy : y ≠ 0) :
    latencyReal φ y = invFlowDensity φ y / y :=
  ite_eq_right hy

/-- Extended-nonnegative latency function `τ_i : ℝ → [0, +∞]`, taking
`ENNReal.ofReal (latencyReal φ y)` on `[0, C_i)` and `⊤` outside `[0, C_i)`. -/
noncomputable def latency (φ : ℝ → ℝ) (y : ℝ) : ℝ≥0∞ := by
  classical
  exact if y ∈ subCapacity (linkCapacity φ) then ENNReal.ofReal (latencyReal φ y) else ⊤

/-- Definitional expansion of `latency`. -/
theorem latency_def (φ : ℝ → ℝ) (y : ℝ) :
    latency φ y = by
      classical
      exact if y ∈ subCapacity (linkCapacity φ) then ENNReal.ofReal (latencyReal φ y) else ⊤ := by
  rfl

@[simp]
theorem latency_of_mem_subCapacity (φ : ℝ → ℝ) {y : ℝ}
    (hy : y ∈ subCapacity (linkCapacity φ)) :
    latency φ y = ENNReal.ofReal (latencyReal φ y) := by
  classical
  exact ite_eq_left hy

@[simp]
theorem latency_of_notMem_subCapacity (φ : ℝ → ℝ) {y : ℝ}
    (hy : y ∉ subCapacity (linkCapacity φ)) :
    latency φ y = ⊤ := by
  classical
  exact ite_eq_right hy

section LatencyAPI

variable {φ : ℝ → ℝ} [hφ : IsFlowDensity φ]

/-- **Lemma 1 (label: `lemma:convexity`)**: the zero-flow latency
`latencyReal φ 0 = (derivWithin φ (Set.Ici 0) 0)⁻¹` is strictly positive. -/
theorem latencyReal_zero_pos : 0 < latencyReal φ 0 := by
  rw [latencyReal_zero]
  exact inv_pos.mpr (derivWithin_pos_of_isFlowDensity le_rfl)

/-- `y * latencyReal φ y = invFlowDensity φ y` for every sub-capacity flow `y`. -/
theorem mul_latencyReal_eq_invFlowDensity {y : ℝ} (hy : y ∈ subCapacity (linkCapacity φ)) :
    y * latencyReal φ y = invFlowDensity φ y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  · rw [latencyReal_of_ne_zero φ hy0, mul_div_cancel₀ _ hy0]

/-- `latencyReal φ` is strictly positive on `subCapacity (linkCapacity φ)`. -/
theorem latencyReal_pos {y : ℝ} (hy : y ∈ subCapacity (linkCapacity φ)) :
    0 < latencyReal φ y := by
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · exact latencyReal_zero_pos
  · rw [latencyReal_of_ne_zero φ hy0.ne']
    have hinv_pos : 0 < invFlowDensity φ y := by
      simpa only [invFlowDensity_zero] using
        strictMonoOn_invFlowDensity (zero_mem_subCapacity linkCapacity_pos) hy hy0
    exact div_pos hinv_pos hy0

/-- **Lemma 1 (label: `lemma:convexity`, Section II.2)**: `latencyReal φ` is strictly increasing on
`subCapacity (linkCapacity φ)`. -/
theorem strictMonoOn_latencyReal :
    StrictMonoOn (latencyReal φ) (subCapacity (linkCapacity φ)) := by
  intro y₁ hy₁ y₂ hy₂ hy12
  rcases eq_or_lt_of_le hy₁.1 with rfl | hy₁pos
  · rw [latencyReal_zero, latencyReal_of_ne_zero φ hy12.ne']
    have hd0 : HasDerivWithinAt (invFlowDensity φ) (derivWithin φ (Set.Ici 0) 0)⁻¹
        (subCapacity (linkCapacity φ)) 0 := by
      simpa only [invFlowDensity_zero] using
        hasDerivWithinAt_invFlowDensity (zero_mem_subCapacity (linkCapacity_pos (φ := φ)))
    have hlt := strictConvexOn_invFlowDensity.lt_slope_of_hasDerivWithinAt
      (zero_mem_subCapacity linkCapacity_pos) hy₂ hy12 hd0
    simpa only [slope_def_field, invFlowDensity_zero, sub_zero] using hlt
  · have hy₂pos : 0 < y₂ := hy₁pos.trans hy12
    rw [latencyReal_of_ne_zero φ hy₁pos.ne', latencyReal_of_ne_zero φ hy₂pos.ne']
    have hsec := strictConvexOn_invFlowDensity.secant_strict_mono
      (zero_mem_subCapacity linkCapacity_pos) hy₁ hy₂ hy₁pos.ne' hy₂pos.ne' hy12
    simpa only [invFlowDensity_zero, sub_zero] using hsec

/-- Integral representation of the latency function on `subCapacity (linkCapacity φ)`:
`latencyReal φ y = ∫ t in 0..1, derivWithin (invFlowDensity φ) (subCapacity _) (t * y)`. -/
theorem latencyReal_eq_integral {y : ℝ} (hy : y ∈ subCapacity (linkCapacity φ)) :
    latencyReal φ y =
      ∫ t in (0 : ℝ)..1,
        derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)) (t * y) := by
  let s := subCapacity (linkCapacity φ)
  let g := invFlowDensity φ
  let g' := derivWithin g s
  rcases eq_or_ne y 0 with rfl | hy0
  · simp only [mul_zero, intervalIntegral.integral_const, sub_zero, one_smul]
    rw [latencyReal_zero, derivWithin_invFlowDensity_eq hy, invFlowDensity_zero]
  · have hypos : 0 < y := hy.1.lt_of_ne' hy0
    have hsub : ∀ t ∈ Set.Icc (0 : ℝ) 1, t * y ∈ subCapacity (linkCapacity φ) := fun t ht ↦
      ⟨mul_nonneg ht.1 hy.1, (ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_left hy.1 ht.2)).trans_lt hy.2⟩
    have hg'_cont : ContinuousOn (derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)))
        (subCapacity (linkCapacity φ)) :=
      (contDiffOn_invFlowDensity (φ := φ)).continuousOn_derivWithin
        (uniqueDiffOn_subCapacity linkCapacity_pos) (by norm_num)
    have hcont_t : ContinuousOn
        (fun t : ℝ ↦ derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)) (t * y))
        (Set.Icc 0 1) :=
      hg'_cont.comp (continuous_id.mul continuous_const).continuousOn hsub
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)) (t * y) * y)
        volume 0 1 :=
      (hcont_t.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
    have hcomp_cont : ContinuousOn (fun t : ℝ ↦ invFlowDensity φ (t * y)) (Set.Icc 0 1) :=
      continuousOn_invFlowDensity.comp (continuous_id.mul continuous_const).continuousOn hsub
    have hcomp_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ invFlowDensity φ (t * y))
          (derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)) (t * y) * y) t := by
      intro t ht
      have hty_pos : 0 < t * y := mul_pos ht.1 hypos
      have hty_lt : t * y < y := mul_lt_of_lt_one_left hypos ht.2
      have hty_int : t * y ∈ interior (subCapacity (linkCapacity φ)) := by
        have hIoo : Set.Ioo 0 y ⊆ subCapacity (linkCapacity φ) := fun z hz ↦
          ⟨hz.1.le, (ENNReal.ofReal_le_ofReal hz.2.le).trans_lt hy.2⟩
        exact interior_maximal hIoo isOpen_Ioo ⟨hty_pos, hty_lt⟩
      have hgd : HasDerivWithinAt (invFlowDensity φ)
          (derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)) (t * y))
          (subCapacity (linkCapacity φ)) (t * y) :=
        (hasDerivWithinAt_invFlowDensity
          (hsub t (Set.Ioo_subset_Icc_self ht))).differentiableWithinAt.hasDerivWithinAt
      have hgdAt : HasDerivAt (invFlowDensity φ)
          (derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)) (t * y)) (t * y) :=
        hgd.hasDerivAt (mem_interior_iff_mem_nhds.mp hty_int)
      simpa only [Function.comp_def, id_eq, one_mul] using
        hgdAt.comp t ((hasDerivAt_id t).mul_const y)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      hcomp_cont hcomp_deriv hint
    simp only [one_mul, zero_mul, invFlowDensity_zero, sub_zero] at hftc
    rw [intervalIntegral.integral_mul_const] at hftc
    rw [latencyReal_of_ne_zero φ hy0, ← hftc, mul_div_cancel_right₀ _ hy0]

private lemma contDiffOn_latencyReal_of_contDiffOn {m : ℕ}
    (hφm : ContDiffOn ℝ (m + 1 : ℕ) φ (Set.Ici 0)) :
    ContDiffOn ℝ m (latencyReal φ) (subCapacity (linkCapacity φ)) := by
  have hgm : ContDiffOn ℝ (m + 1 : ℕ) (invFlowDensity φ) (subCapacity (linkCapacity φ)) :=
    contDiffOn_invFlowDensity_of_contDiffOn (by omega) hφm
  have hg'm : ContDiffOn ℝ m
      (derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)))
      (subCapacity (linkCapacity φ)) := by
    have hcast : (m : WithTop ℕ∞) + 1 ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by norm_cast
    exact hgm.derivWithin (uniqueDiffOn_subCapacity linkCapacity_pos) hcast
  let W : Set (ℝ × ℝ) := subCapacity (linkCapacity φ) ×ˢ Set.Icc (0 : ℝ) 1
  have hW : UniqueDiffOn ℝ W :=
    (uniqueDiffOn_subCapacity linkCapacity_pos).prod (uniqueDiffOn_Icc zero_lt_one)
  have hF : ContDiffOn ℝ m
      (fun p : ℝ × ℝ ↦
        derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)) (p.2 * p.1)) W := by
    refine hg'm.comp ((contDiff_snd.mul contDiff_fst).contDiffOn) fun p hp ↦ ?_
    exact ⟨mul_nonneg hp.2.1 hp.1.1,
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hp.1.1 hp.2.2)).trans_lt hp.1.2⟩
  have hint := (subCapacity_convex (linkCapacity φ)).contDiffOn_integral_smul_of_contDiffOn
    (μ := (volume : Measure I)) (g := fun _ : I ↦ (1 : ℝ)) (ι := Subtype.val)
    (integrable_const (1 : ℝ)) continuous_subtype_val (uniqueDiffOn_subCapacity linkCapacity_pos)
    hW (hF.of_le (by norm_cast)) fun x hx t ↦ ⟨hx, t.2⟩
  refine hint.congr fun y hy ↦ ?_
  rw [latencyReal_eq_integral hy, TauCeti.intervalIntegral_eq_integral_unitInterval]
  simp only [one_smul]

/-- **Lemma 1 (label: `lemma:convexity`, Section II.2)**: `latencyReal φ` is continuously
differentiable on `subCapacity (linkCapacity φ)`. -/
theorem contDiffOn_one_latencyReal :
    ContDiffOn ℝ 1 (latencyReal φ) (subCapacity (linkCapacity φ)) :=
  contDiffOn_latencyReal_of_contDiffOn (m := 1) hφ.contDiffOn

/-- **Lemma 1 (label: `lemma:convexity`, Section II.2)**: `latencyReal φ` is twice
continuously differentiable on `subCapacity (linkCapacity φ) \ {0}`. -/
theorem contDiffOn_two_latencyReal_pos :
    ContDiffOn ℝ 2 (latencyReal φ) (subCapacity (linkCapacity φ) \ {0}) := by
  refine ContDiffOn.congr ?_ fun y hy ↦ latencyReal_of_ne_zero φ hy.2
  exact (contDiffOn_invFlowDensity.mono Set.sdiff_subset).div
    contDiffOn_id fun _ hy ↦ hy.2

/-- **Lemma 1 (label: `lemma:convexity`, Section II.2)**: if `φ` is additionally `C³` on
`[0, ∞)`, then `latencyReal φ` is twice continuously differentiable on all of
`subCapacity (linkCapacity φ)` (including at `0`). -/
theorem contDiffOn_two_latencyReal_of_contDiffOn_three
    (hφ3 : ContDiffOn ℝ 3 φ (Set.Ici 0)) :
    ContDiffOn ℝ 2 (latencyReal φ) (subCapacity (linkCapacity φ)) :=
  contDiffOn_latencyReal_of_contDiffOn (m := 2) (by exact_mod_cast hφ3)

private lemma hasDerivWithinAt_derivWithin_invFlowDensity {y : ℝ}
    (hy : y ∈ subCapacity (linkCapacity φ)) :
    HasDerivWithinAt (derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)))
      (- derivWithin (derivWithin φ (Set.Ici 0)) (Set.Ici 0) (invFlowDensity φ y) /
        (derivWithin φ (Set.Ici 0) (invFlowDensity φ y)) ^ 3)
      (subCapacity (linkCapacity φ)) y := by
  have hx : 0 ≤ invFlowDensity φ y := invFlowDensity_nonneg hy
  have hφd_cont : ContDiffOn ℝ 1 (derivWithin φ (Set.Ici 0)) (Set.Ici 0) :=
    hφ.contDiffOn.derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  have hφd_deriv : HasDerivWithinAt (derivWithin φ (Set.Ici 0))
      (derivWithin (derivWithin φ (Set.Ici 0)) (Set.Ici 0) (invFlowDensity φ y))
      (Set.Ici 0) (invFlowDensity φ y) :=
    ((hφd_cont.differentiableOn one_ne_zero) (invFlowDensity φ y) hx).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (fun z ↦ derivWithin φ (Set.Ici 0) (invFlowDensity φ z))
      (derivWithin (derivWithin φ (Set.Ici 0)) (Set.Ici 0) (invFlowDensity φ y) *
        (derivWithin φ (Set.Ici 0) (invFlowDensity φ y))⁻¹)
      (subCapacity (linkCapacity φ)) y := by
    simpa only [Function.comp_def] using
      hφd_deriv.comp y (hasDerivWithinAt_invFlowDensity hy) fun _ hz ↦ invFlowDensity_nonneg hz
  have hφx_pos : 0 < derivWithin φ (Set.Ici 0) (invFlowDensity φ y) :=
    derivWithin_pos_of_isFlowDensity hx
  have hinv := hcomp.inv hφx_pos.ne'
  have hval : - (derivWithin (derivWithin φ (Set.Ici 0)) (Set.Ici 0) (invFlowDensity φ y) *
      (derivWithin φ (Set.Ici 0) (invFlowDensity φ y))⁻¹) /
        (derivWithin φ (Set.Ici 0) (invFlowDensity φ y)) ^ 2 =
      - derivWithin (derivWithin φ (Set.Ici 0)) (Set.Ici 0) (invFlowDensity φ y) /
        (derivWithin φ (Set.Ici 0) (invFlowDensity φ y)) ^ 3 := by
    field_simp
  rw [hval] at hinv
  exact hinv.congr (fun z hz ↦ derivWithin_invFlowDensity_eq hz)
    (derivWithin_invFlowDensity_eq hy)

/-- **Lemma 1 (label: `lemma:convexity`, label: `tau'`)**: first derivative formula for
`latencyReal φ` at positive sub-capacity flows `0 < y < C_i`. -/
theorem derivWithin_latencyReal_eq {y : ℝ} (hy : y ∈ subCapacity (linkCapacity φ)) (hy0 : 0 < y) :
    derivWithin (latencyReal φ) (subCapacity (linkCapacity φ)) y =
      (y - invFlowDensity φ y * derivWithin φ (Set.Ici 0) (invFlowDensity φ y)) /
        (derivWithin φ (Set.Ici 0) (invFlowDensity φ y) * y ^ 2) := by
  have hx : 0 ≤ invFlowDensity φ y := invFlowDensity_nonneg hy
  have hφx_pos : 0 < derivWithin φ (Set.Ici 0) (invFlowDensity φ y) :=
    derivWithin_pos_of_isFlowDensity hx
  have hdiv : HasDerivWithinAt (fun z ↦ invFlowDensity φ z / z)
      (((derivWithin φ (Set.Ici 0) (invFlowDensity φ y))⁻¹ * y - invFlowDensity φ y * 1) / y ^ 2)
      (subCapacity (linkCapacity φ)) y :=
    (hasDerivWithinAt_invFlowDensity hy).div (hasDerivWithinAt_id y (subCapacity (linkCapacity φ)))
      hy0.ne'
  have hdiv' : HasDerivWithinAt (latencyReal φ)
      (((derivWithin φ (Set.Ici 0) (invFlowDensity φ y))⁻¹ * y - invFlowDensity φ y * 1) / y ^ 2)
      (subCapacity (linkCapacity φ)) y := by
    refine hdiv.congr_of_eventuallyEq_of_mem ?_ hy
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hy0)] with z hz
    exact latencyReal_of_ne_zero φ hz.ne'
  rw [hdiv'.derivWithin (uniqueDiffOn_subCapacity linkCapacity_pos y hy)]
  field_simp

/-- At every positive sub-capacity flow `y ∈ subCapacity (linkCapacity φ)` with `0 < y`,
`0 < derivWithin (latencyReal φ) (subCapacity (linkCapacity φ)) y`. -/
theorem derivWithin_latencyReal_pos {y : ℝ} (hy : y ∈ subCapacity (linkCapacity φ))
    (hy0 : 0 < y) :
    0 < derivWithin (latencyReal φ) (subCapacity (linkCapacity φ)) y := by
  rw [derivWithin_latencyReal_eq hy hy0]
  set x := invFlowDensity φ y
  have hx : 0 < x := by
    simpa only [invFlowDensity_zero] using
      strictMonoOn_invFlowDensity (zero_mem_subCapacity linkCapacity_pos) hy hy0
  have hφx_pos : 0 < derivWithin φ (Set.Ici 0) x := derivWithin_pos_of_isFlowDensity hx.le
  have hslope : derivWithin φ (Set.Ici 0) x < slope φ 0 x :=
    hφ.strictConcaveOn.lt_slope_of_hasDerivWithinAt Set.self_mem_Ici hx.le hx
      (hasDerivWithinAt_of_isFlowDensity hx.le)
  rw [slope_def_field, hφ.map_zero, sub_zero, sub_zero, flow_apply_invFlowDensity hy,
    lt_div_iff₀ hx] at hslope
  have hnum : 0 < y - x * derivWithin φ (Set.Ici 0) x := sub_pos.mpr (by linarith)
  exact div_pos hnum (mul_pos hφx_pos (sq_pos_of_pos hy0))

/-- Right-hand derivative of `latencyReal φ` at `0` within `subCapacity (linkCapacity φ)`:
`derivWithin (latencyReal φ) (subCapacity (linkCapacity φ)) 0 = -φ''(0) / (2 * φ'(0)^3)`. -/
theorem derivWithin_latencyReal_zero :
    derivWithin (latencyReal φ) (subCapacity (linkCapacity φ)) 0 =
      - derivWithin (derivWithin φ (Set.Ici 0)) (Set.Ici 0) 0 /
        (2 * (derivWithin φ (Set.Ici 0) 0) ^ 3) := by
  have hg'1 : ContDiffOn ℝ 1
      (derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)))
      (subCapacity (linkCapacity φ)) :=
    contDiffOn_invFlowDensity.derivWithin (uniqueDiffOn_subCapacity linkCapacity_pos) (by norm_num)
  let W : Set (ℝ × ℝ) := subCapacity (linkCapacity φ) ×ˢ Set.Icc (0 : ℝ) 1
  have hW : UniqueDiffOn ℝ W :=
    (uniqueDiffOn_subCapacity linkCapacity_pos).prod (uniqueDiffOn_Icc zero_lt_one)
  let F : ℝ × ℝ → ℝ := fun p ↦
    derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)) (p.1 * p.2)
  have hF : ContDiffOn ℝ 1 F W := by
    refine hg'1.comp ((contDiff_fst.mul contDiff_snd).contDiffOn) fun p hp ↦ ?_
    exact ⟨mul_nonneg hp.1.1 hp.2.1,
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hp.1.1 hp.2.2)).trans_lt hp.1.2⟩
  have h0 : (0 : ℝ) ∈ subCapacity (linkCapacity φ) :=
    zero_mem_subCapacity (linkCapacity_pos (φ := φ))
  have hfderiv :=
    (subCapacity_convex (linkCapacity φ)).hasFDerivWithinAt_integral_smul_of_contDiffOn
      (μ := (volume : Measure I)) (g := fun _ : I ↦ (1 : ℝ)) (ι := Subtype.val)
      (integrable_const (1 : ℝ)) continuous_subtype_val hW hF (fun x hx t ↦ ⟨hx, t.2⟩) h0
      (uniqueDiffOn_subCapacity linkCapacity_pos 0 h0)
  have hlat_int : ∀ y ∈ subCapacity (linkCapacity φ),
      latencyReal φ y = ∫ t : I, (1 : ℝ) • F (y, (t : ℝ)) := by
    intro y hy
    rw [latencyReal_eq_integral hy, TauCeti.intervalIntegral_eq_integral_unitInterval]
    congr 1
    ext t
    simp [F, mul_comm]
  have hderiv : HasDerivWithinAt (latencyReal φ)
      ((∫ t : I, (1 : ℝ) •
        fderivWithin ℝ (fun y ↦
          derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)) (y * (t : ℝ)))
          (subCapacity (linkCapacity φ)) 0) 1)
      (subCapacity (linkCapacity φ)) 0 :=
    hfderiv.hasDerivWithinAt.congr hlat_int (hlat_int 0 h0)
  rw [hderiv.derivWithin (uniqueDiffOn_subCapacity linkCapacity_pos 0 h0)]
  have hint_clm : Integrable
      (fun t : I ↦ (1 : ℝ) •
        fderivWithin ℝ (fun y ↦
          derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)) (y * (t : ℝ)))
          (subCapacity (linkCapacity φ)) 0) volume := by
    let D : ℝ × ℝ → ℝ →L[ℝ] ℝ := fun p ↦ (fderivWithin ℝ F W p).comp (.inl ℝ ℝ ℝ)
    have hD_cont : ContinuousOn D W :=
      (ContinuousLinearMap.precomp ℝ (.inl ℝ ℝ ℝ)).continuous.comp_continuousOn
        (hF.continuousOn_fderivWithin hW le_rfl)
    have hint_D : Integrable (fun t : I ↦ (1 : ℝ) • D (0, (t : ℝ))) volume :=
      TauCeti.integrable_smul_of_continuousOn (integrable_const (1 : ℝ)) continuous_subtype_val
        hD_cont (fun t ↦ ⟨h0, t.2⟩)
    refine hint_D.congr (Eventually.of_forall fun t ↦ ?_)
    have hcomp : HasFDerivWithinAt (fun y ↦ F (y, (t : ℝ)))
        (D (0, (t : ℝ))) (subCapacity (linkCapacity φ)) 0 :=
      ((hF.differentiableOn one_ne_zero _ ⟨h0, t.2⟩).hasFDerivWithinAt).comp (0 : ℝ)
        (hasFDerivAt_prodMk_left (0 : ℝ) (t : ℝ)).hasFDerivWithinAt
        (fun z hz ↦ ⟨hz, t.2⟩)
    have heq : fderivWithin ℝ (fun y ↦
        derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)) (y * (t : ℝ)))
        (subCapacity (linkCapacity φ)) 0 = D (0, (t : ℝ)) :=
      hcomp.fderivWithin (uniqueDiffOn_subCapacity linkCapacity_pos 0 h0)
    dsimp only
    rw [heq]
  rw [ContinuousLinearMap.integral_apply hint_clm]
  have hg'0 : HasDerivWithinAt (derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)))
      (- derivWithin (derivWithin φ (Set.Ici 0)) (Set.Ici 0) 0 /
        (derivWithin φ (Set.Ici 0) 0) ^ 3) (subCapacity (linkCapacity φ)) 0 := by
    simpa only [invFlowDensity_zero] using hasDerivWithinAt_derivWithin_invFlowDensity h0
  have heval (t : I) :
      ((1 : ℝ) • fderivWithin ℝ (fun y ↦
        derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)) (y * (t : ℝ)))
        (subCapacity (linkCapacity φ)) 0) 1 =
        (t : ℝ) * (- derivWithin (derivWithin φ (Set.Ici 0)) (Set.Ici 0) 0 /
          (derivWithin φ (Set.Ici 0) 0) ^ 3) := by
    have ht_deriv : HasDerivWithinAt (fun y ↦
        derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)) (y * (t : ℝ)))
        ((- derivWithin (derivWithin φ (Set.Ici 0)) (Set.Ici 0) 0 /
          (derivWithin φ (Set.Ici 0) 0) ^ 3) * (t : ℝ))
        (subCapacity (linkCapacity φ)) 0 := by
      have hmaps : Set.MapsTo (fun y : ℝ ↦ y * (t : ℝ))
          (subCapacity (linkCapacity φ)) (subCapacity (linkCapacity φ)) := fun y hy ↦
        ⟨mul_nonneg hy.1 t.2.1,
          (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hy.1 t.2.2)).trans_lt hy.2⟩
      have hlin : HasDerivWithinAt (fun y ↦ y * (t : ℝ)) (t : ℝ)
          (subCapacity (linkCapacity φ)) 0 := by
        simpa only [id_eq, one_mul] using
          ((hasDerivAt_id (0 : ℝ)).mul_const (t : ℝ)).hasDerivWithinAt
      simpa only [Function.comp_def] using hg'0.comp_of_eq 0 hlin hmaps (zero_mul (t : ℝ)).symm
    have h1 : (fderivWithin ℝ (fun y ↦
        derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)) (y * (t : ℝ)))
        (subCapacity (linkCapacity φ)) 0) 1 =
        derivWithin (fun y ↦
          derivWithin (invFlowDensity φ) (subCapacity (linkCapacity φ)) (y * (t : ℝ)))
          (subCapacity (linkCapacity φ)) 0 := by rfl
    rw [one_smul, h1, ht_deriv.derivWithin (uniqueDiffOn_subCapacity linkCapacity_pos 0 h0),
      mul_comm]
  simp_rw [heval]
  rw [← TauCeti.intervalIntegral_eq_integral_unitInterval (f := fun t : ℝ ↦
    t * (- derivWithin (derivWithin φ (Set.Ici 0)) (Set.Ici 0) 0 /
      (derivWithin φ (Set.Ici 0) 0) ^ 3)),
    intervalIntegral.integral_mul_const]
  have hint_id : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
    have hsq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun t : ℝ ↦ t * t / 2)
      (fun t _ ↦ by
        convert (((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2) using 1
        · ext u; simp
        · simp)
      (continuous_id.intervalIntegrable 0 1)
    simpa using hsq
  rw [hint_id]
  ring

/-- The right-hand derivative of `latencyReal φ` at `0` is nonnegative. -/
theorem derivWithin_latencyReal_zero_nonneg :
    0 ≤ derivWithin (latencyReal φ) (subCapacity (linkCapacity φ)) 0 := by
  rw [derivWithin_latencyReal_zero]
  have hanti : AntitoneOn (derivWithin φ (Set.Ici 0)) (Set.Ici 0) :=
    (strictAntiOn_derivWithin_of_isFlowDensity (φ := φ)).antitoneOn
  have hnonpos : derivWithin (derivWithin φ (Set.Ici 0)) (Set.Ici 0) 0 ≤ 0 := by
    have hd : HasDerivWithinAt (derivWithin φ (Set.Ici 0))
        (derivWithin (derivWithin φ (Set.Ici 0)) (Set.Ici 0) 0) (Set.Ici 0) 0 :=
      ((hφ.contDiffOn.derivWithin (uniqueDiffOn_Ici 0) (by norm_num)).differentiableOn
        one_ne_zero 0 Set.self_mem_Ici).hasDerivWithinAt
    have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ici (0 : ℝ) \ {0} := fun z hz ↦
      ⟨(Set.mem_Ioi.mp hz).le, ne_of_gt hz⟩
    have htend := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono 0 hsub)
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [slope_def_field, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hanti Set.self_mem_Ici (Set.mem_Ioi.mp hz).le (Set.mem_Ioi.mp hz).le))
      (Set.mem_Ioi.mp hz).le
  have h0pos : 0 < derivWithin φ (Set.Ici 0) 0 := derivWithin_pos_of_isFlowDensity le_rfl
  exact div_nonneg (neg_nonneg.mpr hnonpos) (by positivity)

/-- Whenever `φ''(0) < 0`, the right-hand derivative of `latencyReal φ` at `0` is strictly
positive. -/
theorem derivWithin_latencyReal_zero_pos
    (h0 : derivWithin (derivWithin φ (Set.Ici 0)) (Set.Ici 0) 0 < 0) :
    0 < derivWithin (latencyReal φ) (subCapacity (linkCapacity φ)) 0 := by
  rw [derivWithin_latencyReal_zero]
  have h0pos : 0 < derivWithin φ (Set.Ici 0) 0 := derivWithin_pos_of_isFlowDensity le_rfl
  exact div_pos (neg_pos.mpr h0) (by positivity)

/-- **Lemma 1 (label: `lemma:convexity`, Section II.2)**: the function `y ↦ y * latencyReal φ y`
is strictly convex on `subCapacity (linkCapacity φ)`. -/
theorem strictConvexOn_mul_latencyReal :
    StrictConvexOn ℝ (subCapacity (linkCapacity φ)) (fun y ↦ y * latencyReal φ y) := by
  refine StrictConvexOn.congr strictConvexOn_invFlowDensity fun y hy ↦ ?_
  exact (mul_latencyReal_eq_invFlowDensity hy).symm

/-- The function `y ↦ y * latencyReal φ y` is twice continuously differentiable on
`subCapacity (linkCapacity φ)`. -/
theorem contDiffOn_two_mul_latencyReal :
    ContDiffOn ℝ 2 (fun y ↦ y * latencyReal φ y) (subCapacity (linkCapacity φ)) :=
  contDiffOn_invFlowDensity.congr fun _ hy ↦ mul_latencyReal_eq_invFlowDensity hy

/-- Second derivative formula for `y ↦ y * latencyReal φ y` on `subCapacity (linkCapacity φ)`:
`(y * τ(y))'' = -φ''(x) / φ'(x)^3` where `x = invFlowDensity φ y`. -/
theorem secondDeriv_mul_latencyReal_eq {y : ℝ} (hy : y ∈ subCapacity (linkCapacity φ)) :
    derivWithin (derivWithin (fun s ↦ s * latencyReal φ s) (subCapacity (linkCapacity φ)))
        (subCapacity (linkCapacity φ)) y =
      - derivWithin (derivWithin φ (Set.Ici 0)) (Set.Ici 0) (invFlowDensity φ y) /
        (derivWithin φ (Set.Ici 0) (invFlowDensity φ y)) ^ 3 := by
  set s := subCapacity (linkCapacity φ)
  have heq : Set.EqOn (derivWithin (fun u ↦ u * latencyReal φ u) s)
      (derivWithin (invFlowDensity φ) s) s := fun z hz ↦
    derivWithin_congr (fun u hu ↦ mul_latencyReal_eq_invFlowDensity hu)
      (mul_latencyReal_eq_invFlowDensity hz)
  rw [derivWithin_congr heq (heq hy)]
  exact (hasDerivWithinAt_derivWithin_invFlowDensity hy).derivWithin
    (uniqueDiffOn_subCapacity (linkCapacity_pos (φ := φ)) y hy)

/-- Wherever `φ''(invFlowDensity φ y) < 0`, the second derivative of `y ↦ y * latencyReal φ y`
within `subCapacity (linkCapacity φ)` is strictly positive. -/
theorem secondDeriv_mul_latencyReal_pos {y : ℝ} (hy : y ∈ subCapacity (linkCapacity φ))
    (hx : derivWithin (derivWithin φ (Set.Ici 0)) (Set.Ici 0) (invFlowDensity φ y) < 0) :
    0 < derivWithin (derivWithin (fun s ↦ s * latencyReal φ s) (subCapacity (linkCapacity φ)))
      (subCapacity (linkCapacity φ)) y := by
  rw [secondDeriv_mul_latencyReal_eq hy]
  exact div_pos (neg_pos.mpr hx)
    (pow_pos (derivWithin_pos_of_isFlowDensity (φ := φ) (invFlowDensity_nonneg hy)) 3)

/-- When `linkCapacity φ < ⊤`, `latencyReal φ y → +∞` as `y → (linkCapacity φ).toReal⁻`. -/
theorem tendsto_latencyReal_atTop (hC : linkCapacity φ < ⊤) :
    Tendsto (latencyReal φ) (𝓝[<] (linkCapacity φ).toReal) atTop := by
  have hCpos : 0 < (linkCapacity φ).toReal :=
    ENNReal.toReal_pos linkCapacity_pos.ne' hC.ne
  rw [tendsto_atTop]
  intro M
  have hinv := (tendsto_invFlowDensity_atTop (φ := φ) hC).eventually
    (eventually_ge_atTop (max M 0 * (linkCapacity φ).toReal))
  filter_upwards [hinv, Ioo_mem_nhdsLT hCpos] with y hy hy_Ioo
  rw [latencyReal_of_ne_zero φ hy_Ioo.1.ne', le_div_iff₀ hy_Ioo.1]
  calc M * y ≤ max M 0 * y := mul_le_mul_of_nonneg_right (le_max_left M 0) hy_Ioo.1.le
    _ ≤ max M 0 * (linkCapacity φ).toReal :=
      mul_le_mul_of_nonneg_left hy_Ioo.2.le (le_max_right M 0)
    _ ≤ invFlowDensity φ y := hy

end LatencyAPI

/-! ### 4. Concrete Exponential Flow-Density Example -/

/-- Exponential flow-density function `φ(x) = C * (1 - exp (-x))` (label: `ex:phi`, Eq. (9))
with capacity parameter `C`. -/
noncomputable def expFlowDensity (C x : ℝ) : ℝ :=
  C * (1 - Real.exp (-x))

/-- Definitional expansion of `expFlowDensity`. -/
theorem expFlowDensity_def (C x : ℝ) :
    expFlowDensity C x = C * (1 - Real.exp (-x)) := by rfl

@[simp, grind =]
theorem expFlowDensity_zero (C : ℝ) : expFlowDensity C 0 = 0 := by
  simp [expFlowDensity]

/-- `expFlowDensity C` is globally smooth on `ℝ`. -/
theorem contDiff_expFlowDensity (C : ℝ) :
    ContDiff ℝ ∞ (expFlowDensity C) := by
  unfold expFlowDensity
  exact contDiff_const.mul (contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg))

/-- `expFlowDensity C` is three times continuously differentiable on `[0, ∞)`. -/
theorem contDiffOn_three_expFlowDensity (C : ℝ) :
    ContDiffOn ℝ 3 (expFlowDensity C) (Set.Ici 0) :=
  (contDiff_expFlowDensity C).contDiffOn.of_le (by norm_num)

/-- For every `C > 0`, `expFlowDensity C` is a valid flow-density function. -/
theorem isFlowDensity_expFlowDensity {C : ℝ} (hC : 0 < C) :
    IsFlowDensity (expFlowDensity C) where
  contDiffOn := (contDiff_expFlowDensity C).contDiffOn.of_le (by norm_num)
  strictMonoOn := by
    intro x₁ _ x₂ _ hx12
    simp only [expFlowDensity]
    gcongr
  strictConcaveOn := by
    refine strictConcaveOn_of_deriv2_neg' (convex_Ici 0)
      (contDiff_expFlowDensity C).continuous.continuousOn fun x _ ↦ ?_
    have hd1 : deriv (expFlowDensity C) = fun t ↦ C * Real.exp (-t) := by
      funext t
      have h : HasDerivAt (expFlowDensity C) (C * (0 - (Real.exp (-t) * (-1)))) t :=
        ((hasDerivAt_const t 1).sub ((Real.hasDerivAt_exp (-t)).comp t
          (hasDerivAt_neg t))).const_mul C
      simpa using h.deriv
    have hd2 : HasDerivAt (fun t ↦ C * Real.exp (-t)) (C * (Real.exp (-x) * (-1))) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul C
    rw [Function.iterate_succ_apply', Function.iterate_one, hd1, hd2.deriv]
    have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
    nlinarith
  map_zero := expFlowDensity_zero C

/-- The link capacity of `expFlowDensity C` for `C > 0` equals `ENNReal.ofReal C`. -/
theorem linkCapacity_expFlowDensity {C : ℝ} (hC : 0 < C) :
    linkCapacity (expFlowDensity C) = ENNReal.ofReal C := by
  have : IsFlowDensity (expFlowDensity C) := isFlowDensity_expFlowDensity hC
  have h1 : Tendsto (fun x : ℝ ↦ ENNReal.ofReal (expFlowDensity C x)) atTop
      (𝓝 (linkCapacity (expFlowDensity C))) := tendsto_atTop_linkCapacity
  have h2 : Tendsto (fun x : ℝ ↦ ENNReal.ofReal (expFlowDensity C x)) atTop
      (𝓝 (ENNReal.ofReal C)) := by
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hreal : Tendsto (fun x : ℝ ↦ C * (1 - Real.exp (-x))) atTop (𝓝 C) := by
      simpa only [sub_zero, mul_one] using
        (tendsto_const_nhds (x := C)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  exact tendsto_nhds_unique h1 h2

/-- Inverse flow-density of `expFlowDensity C` on `[0, C)`:
`invFlowDensity (expFlowDensity C) y = Real.log (C / (C - y))`. -/
theorem invFlowDensity_expFlowDensity {C : ℝ} (hC : 0 < C) {y : ℝ} (hy0 : 0 ≤ y) (hyC : y < C) :
    invFlowDensity (expFlowDensity C) y = Real.log (C / (C - y)) := by
  have : IsFlowDensity (expFlowDensity C) := isFlowDensity_expFlowDensity hC
  have hCy : 0 < C - y := sub_pos.mpr hyC
  have hge1 : 1 ≤ C / (C - y) := (one_le_div hCy).mpr (by linarith)
  have hx0 : 0 ≤ Real.log (C / (C - y)) := Real.log_nonneg hge1
  have hval : expFlowDensity C (Real.log (C / (C - y))) = y := by
    rw [expFlowDensity_def, Real.exp_neg, Real.exp_log (div_pos hC hCy)]
    field_simp [hC.ne', hCy.ne']
    ring
  calc invFlowDensity (expFlowDensity C) y
      = invFlowDensity (expFlowDensity C) (expFlowDensity C (Real.log (C / (C - y)))) := by
        rw [hval]
    _ = Real.log (C / (C - y)) := invFlowDensity_apply_flow hx0

/-- Zero-flow latency of `expFlowDensity C` equals `1 / C`. -/
theorem latencyReal_expFlowDensity_zero (C : ℝ) :
    latencyReal (expFlowDensity C) 0 = 1 / C := by
  have hderivAt : HasDerivAt (expFlowDensity C) C 0 := by
    have h : HasDerivAt (expFlowDensity C) (C * (0 - (Real.exp (-0) * (-1)))) 0 :=
      ((hasDerivAt_const (0 : ℝ) 1).sub ((Real.hasDerivAt_exp (-0)).comp 0
        (hasDerivAt_neg 0))).const_mul C
    simpa only [neg_zero, Real.exp_zero, mul_neg, mul_one, sub_neg_eq_add, zero_add] using h
  have hd : derivWithin (expFlowDensity C) (Set.Ici 0) 0 = C :=
    hderivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
  rw [latencyReal_zero, hd, one_div]

/-- Latency of `expFlowDensity C` at positive flow `0 < y < C` (label: `ex:tau`, Eq. (10)) equals
`(1 / y) * Real.log (C / (C - y))`. -/
theorem latencyReal_expFlowDensity_pos {C : ℝ} (hC : 0 < C) {y : ℝ} (hy0 : 0 < y) (hyC : y < C) :
    latencyReal (expFlowDensity C) y = (1 / y) * Real.log (C / (C - y)) := by
  rw [latencyReal_of_ne_zero _ hy0.ne', invFlowDensity_expFlowDensity hC hy0.le hyC,
    one_div, inv_mul_eq_div]

/-- Extended latency of `expFlowDensity C` at `0` equals `ENNReal.ofReal (1 / C)` for `C > 0`. -/
theorem latency_expFlowDensity_zero {C : ℝ} (hC : 0 < C) :
    latency (expFlowDensity C) 0 = ENNReal.ofReal (1 / C) := by
  have h0 : (0 : ℝ) ∈ subCapacity (linkCapacity (expFlowDensity C)) := by
    rw [linkCapacity_expFlowDensity hC]
    exact zero_mem_subCapacity (ENNReal.ofReal_pos.mpr hC)
  rw [latency_of_mem_subCapacity _ h0, latencyReal_expFlowDensity_zero C]

/-- Extended latency of `expFlowDensity C` at positive flow `0 < y < C` equals
`ENNReal.ofReal ((1 / y) * Real.log (C / (C - y)))`. -/
theorem latency_expFlowDensity_pos {C : ℝ} (hC : 0 < C) {y : ℝ} (hy0 : 0 < y) (hyC : y < C) :
    latency (expFlowDensity C) y = ENNReal.ofReal ((1 / y) * Real.log (C / (C - y))) := by
  have hy : y ∈ subCapacity (linkCapacity (expFlowDensity C)) := by
    rw [linkCapacity_expFlowDensity hC, subCapacity_eq_Ico ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hC.le]
    exact ⟨hy0.le, hyC⟩
  rw [latency_of_mem_subCapacity _ hy, latencyReal_expFlowDensity_pos hC hy0 hyC]

end Papers.arxiv_1902_00946
