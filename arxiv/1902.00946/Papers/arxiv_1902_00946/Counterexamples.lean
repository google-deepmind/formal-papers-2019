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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_1902_00946.Benchmarks
public import Papers.arxiv_1902_00946.BestResponse
public import Papers.arxiv_1902_00946.FastLyapunov

import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharpness Witnesses and Statement-Discrepancy Counterexamples

This module formalizes concrete sharpness witnesses and statement-discrepancy counterexamples on
genuine flow-density functions and transportation networks satisfying every standing hypothesis of
Giacomo Como and Rosario Maggistro, *Distributed Dynamic Pricing of Multiscale Transportation
Networks* (`arXiv:1902.00946v3`), under standard Lean axioms.

## Main declarations

* **Vanishing second derivative under strict concavity**:
  `Papers.arxiv_1902_00946.isFlowDensity_arctan`,
  `Papers.arxiv_1902_00946.secondDerivWithin_arctan_zero`,
  `Papers.arxiv_1902_00946.secondDerivWithin_mul_latencyReal_arctan_zero`.
* **Sharpness of `C^1` vs `C^2` latency regularity at zero flow**:
  `Papers.arxiv_1902_00946.c2OnlyFlowDensity`,
  `Papers.arxiv_1902_00946.isFlowDensity_c2OnlyFlowDensity`,
  `Papers.arxiv_1902_00946.not_contDiffOn_two_latencyReal_c2OnlyFlowDensity`.
* **Necessity of continuity and finite-capacity blow-up for generalized Wardrop existence**:
  `Papers.arxiv_1902_00946.discMonoTollLink`,
  `Papers.arxiv_1902_00946.isPricingPolicy_discMonoTollLink`,
  `Papers.arxiv_1902_00946.isMonotonePricing_discMonoTollLink`,
  `Papers.arxiv_1902_00946.isDecentralizedPricing_discMonoTollLink`,
  `Papers.arxiv_1902_00946.not_exists_isGenWardropEq_discMonoTollLink`,
  `Papers.arxiv_1902_00946.not_exists_isGenWardropEqOf_boundedLatency`.
* **Logit best-response capacity violation between bottleneck and min-cut throughput**:
  `Papers.arxiv_1902_00946.exists_logitBR_notMem_feasiblePathPrefs_ex1Q`,
  `Papers.arxiv_1902_00946.feasiblePathPrefs_ex1Q_ne_pathSimplex`,
  `Papers.arxiv_1902_00946.not_isClosed_feasiblePathPrefs_ex1Q`.
* **Boundary blow-up and non-monotonicity of single-link dynamic marginal cost tolls**:
  `Papers.arxiv_1902_00946.not_exists_lipschitzOnWith_marginalCostTollLink_expFlowDensity`,
  `Papers.arxiv_1902_00946.nonMonoTollFlowDensity`,
  `Papers.arxiv_1902_00946.isFlowDensity_nonMonoTollFlowDensity`,
  `Papers.arxiv_1902_00946.not_monotoneOn_marginalCostTollLink_nonMonoTollFlowDensity`.
* **Impossibility of path-independent weighted $\ell_1$ Lyapunov weights on cyclic networks and
  arbitrarily close-to-capacity initial densities**:
  `Papers.arxiv_1902_00946.not_exists_pos_weight_gradWeightedW_le_neg_pos_mul_lyapV_ex1Q`,
  `Papers.arxiv_1902_00946.not_exists_uniform_subCapacity_bound_initial_density_braessQ`.

## Source correspondence

Formalized from `tolls_TAC_rev_2_submitted_Arxiv.tex`
(`arXiv:1902.00946v3`), accompanying `Papers/arxiv_1902_00946/README.md` (`## Formalization Notes`):
* Section II, Lemma 1 (lines 717–720) and Appendix A (lines 1853–1876):
  `isFlowDensity_arctan`, `secondDerivWithin_mul_latencyReal_arctan_zero`,
  `c2OnlyFlowDensity`, `not_contDiffOn_two_latencyReal_c2OnlyFlowDensity`.
* Section II (Eq. (18), line 889) and Section IV (Eq. (32), lines 1240–1248):
  `exists_logitBR_notMem_feasiblePathPrefs_ex1Q`,
  `feasiblePathPrefs_ex1Q_ne_pathSimplex`, `not_isClosed_feasiblePathPrefs_ex1Q`.
* Section III, Proposition 1 (lines 977–987): `discMonoTollLink`,
  `not_exists_isGenWardropEq_discMonoTollLink`,
  `not_exists_isGenWardropEqOf_boundedLatency`.
* Section III, Theorem 1 & Corollary 1 (Eq. (28), lines 1124, 1158):
  `not_exists_lipschitzOnWith_marginalCostTollLink_expFlowDensity`, `nonMonoTollFlowDensity`,
  `not_monotoneOn_marginalCostTollLink_nonMonoTollFlowDensity`.
* Section IV, Lemma 3 (lines 1342–1348) and Lemma 5 (lines 1403–1409):
  `not_exists_pos_weight_gradWeightedW_le_neg_pos_mul_lyapV_ex1Q`,
  `not_exists_uniform_subCapacity_bound_initial_density_braessQ`.

## Formalization notes

See `Papers/arxiv_1902_00946/README.md` (`## Formalization Notes`) for full mathematical context
and repaired statements.
-/

public section

namespace Papers.arxiv_1902_00946

open Filter Finset MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Vanishing Second Derivative Under Strict Concavity (`Real.arctan`) -/

section ArctanFlowDensity

/-- `Real.arctan` is a valid `C^2` strictly increasing, strictly concave flow-density function on
`[0, ∞)` with `Real.arctan 0 = 0`. -/
theorem isFlowDensity_arctan : IsFlowDensity Real.arctan where
  contDiffOn := Real.contDiff_arctan.contDiffOn
  strictMonoOn := Real.arctan_strictMono.strictMonoOn _
  strictConcaveOn := by
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
      Real.continuous_arctan.continuousOn ?_
    rw [interior_Ici]
    intro x₁ hx₁ x₂ hx₂ hx12
    rw [(Real.hasDerivAt_arctan' x₁).deriv, (Real.hasDerivAt_arctan' x₂).deriv]
    have hsq : x₁ ^ 2 < x₂ ^ 2 := sq_lt_sq.2 (by rwa [abs_of_pos hx₁, abs_of_pos hx₂])
    exact inv_strictAnti₀ (by positivity) (by linarith)
  map_zero := Real.arctan_zero

/-- Although `Real.arctan` is strictly concave on `[0, ∞)`, its second right-hand derivative at
`0` vanishes. -/
theorem secondDerivWithin_arctan_zero :
    derivWithin (derivWithin Real.arctan (Set.Ici 0)) (Set.Ici 0) 0 = 0 := by
  have hd1 : Set.EqOn (derivWithin Real.arctan (Set.Ici 0)) (fun x : ℝ ↦ (1 + x ^ 2)⁻¹)
      (Set.Ici 0) := fun x hx ↦
    ((Real.hasDerivAt_arctan' x).hasDerivWithinAt (s := Set.Ici 0)).derivWithin
      (uniqueDiffOn_Ici 0 x hx)
  rw [derivWithin_congr hd1 (hd1 Set.self_mem_Ici)]
  have hpow : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) 0 (0 : ℝ) := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_add 1)
  have hinv := (hpow.inv (by norm_num)).congr_deriv
    (by norm_num : -(0 : ℝ) / (1 + (0 : ℝ) ^ 2) ^ 2 = 0)
  exact (hinv.hasDerivWithinAt (s := Set.Ici 0)).derivWithin (uniqueDiffWithinAt_Ici 0)

/-- Under `Real.arctan`, the second right-hand derivative of `y ↦ y * latencyReal Real.arctan y`
at `y = 0` equals `0` rather than being strictly positive, even though `y ↦ y * latencyReal φ y`
remains strictly convex on `[0, C)`. -/
theorem secondDerivWithin_mul_latencyReal_arctan_zero :
    derivWithin
        (derivWithin (fun y ↦ y * latencyReal Real.arctan y)
          (subCapacity (linkCapacity Real.arctan)))
        (subCapacity (linkCapacity Real.arctan)) 0 = 0 := by
  have : IsFlowDensity Real.arctan := isFlowDensity_arctan
  have h0 : (0 : ℝ) ∈ subCapacity (linkCapacity Real.arctan) :=
    zero_mem_subCapacity linkCapacity_pos
  rw [secondDeriv_mul_latencyReal_eq h0, invFlowDensity_zero, secondDerivWithin_arctan_zero]
  simp

end ArctanFlowDensity

/-! ### 2. `C^2` Flow-Density Function Whose Latency Fails to Be `C^2` at Zero Flow -/

section C2OnlyFlowDensity

private noncomputable def c2OnlyDeriv (s : ℝ) : ℝ :=
  (1 + max s 0 * Real.sqrt (max s 0))⁻¹

private lemma c2OnlyDeriv_pos (s : ℝ) : 0 < c2OnlyDeriv s := by
  dsimp only [c2OnlyDeriv]
  have hnn : 0 ≤ max s 0 * Real.sqrt (max s 0) :=
    mul_nonneg (le_max_right s 0) (Real.sqrt_nonneg _)
  exact inv_pos.2 (by linarith)

private lemma c2OnlyDeriv_le_one (s : ℝ) : c2OnlyDeriv s ≤ 1 := by
  dsimp only [c2OnlyDeriv]
  have hnn : 0 ≤ max s 0 * Real.sqrt (max s 0) :=
    mul_nonneg (le_max_right s 0) (Real.sqrt_nonneg _)
  exact inv_le_one_of_one_le₀ (by linarith)

private lemma continuous_c2OnlyDeriv : Continuous c2OnlyDeriv := by
  have hmax : Continuous fun s : ℝ ↦ max s 0 := continuous_id.max continuous_const
  exact Continuous.inv₀ (continuous_const.add (hmax.mul (Real.continuous_sqrt.comp hmax)))
    fun s ↦ (inv_pos.1 (c2OnlyDeriv_pos s)).ne'

/-- Twice continuously differentiable flow-density function
`φ(x) = ∫ s in 0..x, (1 + max s 0 * √(max s 0))⁻¹`, which is `C^2` on `[0, ∞)` with a `C^{2, 1/2}`
cusp at `x = 0` so that `latencyReal φ` fails to be `C^2` at `y = 0`. -/
noncomputable def c2OnlyFlowDensity (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, c2OnlyDeriv s

/-- Definitional expansion of `c2OnlyFlowDensity`. -/
theorem c2OnlyFlowDensity_def (x : ℝ) :
    c2OnlyFlowDensity x = ∫ s in (0 : ℝ)..x, (1 + max s 0 * Real.sqrt (max s 0))⁻¹ := by rfl

private lemma hasDerivAt_c2OnlyFlowDensity (x : ℝ) :
    HasDerivAt c2OnlyFlowDensity (c2OnlyDeriv x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (continuous_c2OnlyDeriv.intervalIntegrable 0 x)
    (continuous_c2OnlyDeriv.stronglyMeasurableAtFilter volume (𝓝 x))
    continuous_c2OnlyDeriv.continuousAt

private lemma hasDerivWithinAt_c2OnlyDeriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt c2OnlyDeriv
      (-(3 / 2) * Real.sqrt x / (1 + x * Real.sqrt x) ^ 2) (Set.Ici 0) x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [Real.sqrt_zero, mul_zero, zero_div]
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hcont : ContinuousAt (fun z : ℝ ↦ -Real.sqrt z / (1 + z * Real.sqrt z)) 0 := by
      refine ContinuousAt.div (Real.continuous_sqrt.continuousAt.neg)
        (continuousAt_const.add (continuousAt_id.mul Real.continuous_sqrt.continuousAt)) ?_
      simp
    have htend : Tendsto (fun z : ℝ ↦ -Real.sqrt z / (1 + z * Real.sqrt z))
        (𝓝[Set.Ici (0 : ℝ) \ {0}] 0) (𝓝 0) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz_pos : 0 < z := lt_of_le_of_ne hz.1 (Ne.symm hz.2)
    rw [slope_def_field]
    dsimp only [c2OnlyDeriv]
    rw [max_eq_left hz_pos.le, max_self, Real.sqrt_zero, mul_zero, add_zero, inv_one, sub_zero]
    have hden : 1 + z * Real.sqrt z ≠ 0 := by positivity
    field_simp [hz_pos.ne', hden]
    ring
  · have hmul : HasDerivAt (fun z : ℝ ↦ z * Real.sqrt z) ((3 / 2) * Real.sqrt x) x := by
      have hd := (hasDerivAt_id x).mul (Real.hasDerivAt_sqrt hx_pos.ne')
      have hsq : x / (2 * Real.sqrt x) = Real.sqrt x / 2 := by
        have hpos : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx_pos).ne'
        field_simp [hpos]
        rw [sq, Real.mul_self_sqrt hx_pos.le]
      refine hd.congr_deriv ?_
      dsimp only [id_eq]
      rw [one_mul, mul_one_div, hsq]
      ring
    have hinv : HasDerivAt (fun z : ℝ ↦ (1 + z * Real.sqrt z)⁻¹)
        (-(3 / 2) * Real.sqrt x / (1 + x * Real.sqrt x) ^ 2) x := by
      convert (hmul.const_add 1).inv (by positivity : 1 + x * Real.sqrt x ≠ 0) using 1
      ring
    refine (hinv.congr_of_eventuallyEq ?_).hasDerivWithinAt
    filter_upwards [Ioi_mem_nhds hx_pos] with z hz
    dsimp only [c2OnlyDeriv]
    rw [max_eq_left hz.le]

/-- `c2OnlyFlowDensity` satisfies all conditions of `IsFlowDensity` (`C^2` on `[0, ∞)`, strictly
increasing, strictly concave, and `0` at `0`). -/
theorem isFlowDensity_c2OnlyFlowDensity : IsFlowDensity c2OnlyFlowDensity where
  contDiffOn := by
    have hu : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
    have hd_phi : DifferentiableOn ℝ c2OnlyFlowDensity (Set.Ici 0) :=
      fun x _ ↦ (hasDerivAt_c2OnlyFlowDensity x).differentiableAt.differentiableWithinAt
    have hderiv_phi : Set.EqOn (derivWithin c2OnlyFlowDensity (Set.Ici 0)) c2OnlyDeriv
        (Set.Ici 0) := fun x hx ↦
      ((hasDerivAt_c2OnlyFlowDensity x).hasDerivWithinAt (s := Set.Ici 0)).derivWithin
        (hu x hx)
    have hd_g : DifferentiableOn ℝ c2OnlyDeriv (Set.Ici 0) :=
      fun x hx ↦ (hasDerivWithinAt_c2OnlyDeriv hx).differentiableWithinAt
    have hderiv_g : Set.EqOn (derivWithin c2OnlyDeriv (Set.Ici 0))
        (fun x ↦ -(3 / 2) * Real.sqrt x / (1 + x * Real.sqrt x) ^ 2) (Set.Ici 0) :=
      fun x hx ↦ (hasDerivWithinAt_c2OnlyDeriv hx).derivWithin (hu x hx)
    have hcont_g' : ContinuousOn (fun x : ℝ ↦ -(3 / 2) * Real.sqrt x / (1 + x * Real.sqrt x) ^ 2)
        (Set.Ici 0) := by
      refine ContinuousOn.div (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
        ((continuousOn_const.add (continuousOn_id.mul Real.continuous_sqrt.continuousOn)).pow 2)
        fun x hx ↦ ?_
      have hnn : 0 ≤ x * Real.sqrt x := mul_nonneg hx (Real.sqrt_nonneg x)
      positivity
    have hc1_g : ContDiffOn ℝ 1 c2OnlyDeriv (Set.Ici 0) := by
      rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num,
        contDiffOn_succ_iff_derivWithin hu]
      exact ⟨hd_g, by simp, contDiffOn_zero.2 (hcont_g'.congr fun x hx ↦ hderiv_g hx)⟩
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin hu]
    exact ⟨hd_phi, by simp, hc1_g.congr fun x hx ↦ hderiv_phi hx⟩
  strictMonoOn := (strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_c2OnlyFlowDensity x).deriv]; exact c2OnlyDeriv_pos x).strictMonoOn _
  strictConcaveOn := by
    have hcont : Continuous c2OnlyFlowDensity :=
      continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_c2OnlyFlowDensity x).continuousAt
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) hcont.continuousOn ?_
    rw [interior_Ici]
    intro x₁ hx₁ x₂ hx₂ hx12
    rw [(hasDerivAt_c2OnlyFlowDensity x₁).deriv, (hasDerivAt_c2OnlyFlowDensity x₂).deriv]
    dsimp only [c2OnlyDeriv]
    rw [max_eq_left hx₁.le, max_eq_left hx₂.le]
    have hmul_lt : x₁ * Real.sqrt x₁ < x₂ * Real.sqrt x₂ :=
      mul_lt_mul'' hx12 (Real.sqrt_lt_sqrt hx₁.le hx12) hx₁.le (Real.sqrt_nonneg x₁)
    have hnn1 : 0 ≤ x₁ * Real.sqrt x₁ := mul_nonneg hx₁.le (Real.sqrt_nonneg x₁)
    exact inv_strictAnti₀ (by linarith) (by linarith)
  map_zero := by simp [c2OnlyFlowDensity]

private lemma c2OnlyFlowDensity_lower_bound {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    7 / 128 ≤
      (derivWithin (latencyReal c2OnlyFlowDensity)
          (subCapacity (linkCapacity c2OnlyFlowDensity)) (c2OnlyFlowDensity x) /
        c2OnlyFlowDensity x) * Real.sqrt x := by
  have : IsFlowDensity c2OnlyFlowDensity := isFlowDensity_c2OnlyFlowDensity
  set φ := c2OnlyFlowDensity
  set S := subCapacity (linkCapacity φ)
  set y := φ x
  have hyS : y ∈ S := mem_subCapacity_of_nonneg hx0.le
  have hy0 : 0 < y :=
    IsFlowDensity.map_zero (φ := φ) ▸ IsFlowDensity.strictMonoOn Set.self_mem_Ici hx0.le hx0
  have hy_le_x : y ≤ x := by
    have hint := intervalIntegral.integral_mono_on hx0.le
      (continuous_c2OnlyDeriv.intervalIntegrable (μ := volume) 0 x)
      ((continuous_const (y := (1 : ℝ))).intervalIntegrable (μ := volume) 0 x)
      fun s _ ↦ c2OnlyDeriv_le_one s
    simpa [y, φ, c2OnlyFlowDensity] using hint
  have hdiff_eq : y - x * c2OnlyDeriv x =
      ∫ s in (0 : ℝ)..x, (c2OnlyDeriv s - c2OnlyDeriv x) := by
    rw [intervalIntegral.integral_sub
      (continuous_c2OnlyDeriv.intervalIntegrable (μ := volume) 0 x)
      (continuous_const.intervalIntegrable (μ := volume) 0 x)]
    simp [y, φ, c2OnlyFlowDensity]
  have hanti : ∀ {s : ℝ}, 0 ≤ s → s ≤ x → c2OnlyDeriv x ≤ c2OnlyDeriv s := fun {s} hs0 hsx ↦ by
    dsimp only [c2OnlyDeriv]
    rw [max_eq_left hs0, max_eq_left hx0.le]
    have hle : s * Real.sqrt s ≤ x * Real.sqrt x :=
      mul_le_mul hsx (Real.sqrt_le_sqrt hsx) (Real.sqrt_nonneg s) hx0.le
    exact inv_anti₀ (by positivity) (by linarith)
  let g : ℝ → ℝ := fun s ↦ c2OnlyDeriv s - c2OnlyDeriv x
  have hg_cont : Continuous g := continuous_c2OnlyDeriv.sub continuous_const
  have hsplit : (∫ s in (0 : ℝ)..(x / 4), g s) ≤ ∫ s in (0 : ℝ)..x, g s := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 (x / 4))
      (hg_cont.intervalIntegrable (μ := volume) (x / 4) x)
    have hnn_tail : 0 ≤ ∫ s in (x / 4)..x, g s :=
      intervalIntegral.integral_nonneg (by linarith) fun s hs ↦
        sub_nonneg.2 (hanti (by linarith [hs.1]) hs.2)
    linarith
  have hquarter : (7 / 128) * x ^ 2 * Real.sqrt x ≤ ∫ s in (0 : ℝ)..(x / 4), g s := by
    have hlow : ∀ s ∈ Set.Icc 0 (x / 4), (7 / 32) * (x * Real.sqrt x) ≤ g s := fun s hs ↦ by
      have hs_sqrt : Real.sqrt s ≤ Real.sqrt x / 2 := by
        calc Real.sqrt s ≤ Real.sqrt (x / 4) := Real.sqrt_le_sqrt hs.2
          _ = Real.sqrt x / Real.sqrt 4 := Real.sqrt_div hx0.le 4
          _ = Real.sqrt x / 2 := by
            rw [show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hss : s * Real.sqrt s ≤ (1 / 8) * (x * Real.sqrt x) := by
        calc s * Real.sqrt s ≤ (x / 4) * (Real.sqrt x / 2) :=
              mul_le_mul hs.2 hs_sqrt (Real.sqrt_nonneg s) (by positivity)
          _ = (1 / 8) * (x * Real.sqrt x) := by ring
      have hxx_le1 : x * Real.sqrt x ≤ 1 := by
        calc x * Real.sqrt x ≤ 1 * Real.sqrt 1 :=
              mul_le_mul hx1.le (Real.sqrt_le_sqrt hx1.le) (Real.sqrt_nonneg x) zero_le_one
          _ = 1 := by simp
      have hss_le1 : s * Real.sqrt s ≤ 1 := by linarith [Real.sqrt_nonneg x]
      have hden_pos : 0 < (1 + s * Real.sqrt s) * (1 + x * Real.sqrt x) := by
        have h1 : 0 ≤ s * Real.sqrt s := mul_nonneg hs.1 (Real.sqrt_nonneg s)
        positivity
      have hden_le4 : (1 + s * Real.sqrt s) * (1 + x * Real.sqrt x) ≤ 4 := by
        have h1 : 0 ≤ s * Real.sqrt s := mul_nonneg hs.1 (Real.sqrt_nonneg s)
        have h2 : 0 ≤ x * Real.sqrt x := mul_nonneg hx0.le (Real.sqrt_nonneg x)
        nlinarith
      dsimp only [g, c2OnlyDeriv]
      rw [max_eq_left hs.1, max_eq_left hx0.le]
      have hsub_eq : (1 + s * Real.sqrt s)⁻¹ - (1 + x * Real.sqrt x)⁻¹ =
          (x * Real.sqrt x - s * Real.sqrt s) /
            ((1 + s * Real.sqrt s) * (1 + x * Real.sqrt x)) := by
        have ha : 1 + s * Real.sqrt s ≠ 0 := by
          have h1 : 0 ≤ s * Real.sqrt s := mul_nonneg hs.1 (Real.sqrt_nonneg s)
          positivity
        have hb : 1 + x * Real.sqrt x ≠ 0 := by positivity
        field_simp [ha, hb]
        ring
      rw [hsub_eq, le_div_iff₀ hden_pos]
      have hmul4 : (7 / 32) * (x * Real.sqrt x) * ((1 + s * Real.sqrt s) * (1 + x * Real.sqrt x)) ≤
          (7 / 32) * (x * Real.sqrt x) * 4 :=
        mul_le_mul_of_nonneg_left hden_le4
          (mul_nonneg (by norm_num) (mul_nonneg hx0.le (Real.sqrt_nonneg x)))
      linarith
    let c0 : ℝ := (7 / 32) * (x * Real.sqrt x)
    have hint := intervalIntegral.integral_mono_on (by linarith : (0 : ℝ) ≤ x / 4)
      ((continuous_const (y := c0)).intervalIntegrable (μ := volume) 0 (x / 4))
      (hg_cont.intervalIntegrable (μ := volume) 0 (x / 4))
      hlow
    have hconst : (∫ _s in (0 : ℝ)..(x / 4), c0) = (7 / 128) * x ^ 2 * Real.sqrt x := by
      dsimp [c0]; simp; ring
    linarith
  have hnum_ge : (7 / 128) * x ^ 2 * Real.sqrt x ≤ y - x * c2OnlyDeriv x := by
    dsimp only [g] at hsplit hquarter
    linarith
  have hd_eq : derivWithin (latencyReal φ) S y =
      (y - x * c2OnlyDeriv x) / (c2OnlyDeriv x * y ^ 2) := by
    have hd_phi : derivWithin φ (Set.Ici 0) x = c2OnlyDeriv x :=
      ((hasDerivAt_c2OnlyFlowDensity x).hasDerivWithinAt (s := Set.Ici 0)).derivWithin
        (uniqueDiffOn_Ici 0 x hx0.le)
    rw [derivWithin_latencyReal_eq hyS hy0, invFlowDensity_apply_flow hx0.le, hd_phi]
  rw [hd_eq]
  have hden_pos : 0 < c2OnlyDeriv x * y ^ 3 :=
    mul_pos (c2OnlyDeriv_pos x) (pow_pos hy0 3)
  have hden_le : c2OnlyDeriv x * y ^ 3 ≤ x ^ 3 := by
    calc c2OnlyDeriv x * y ^ 3 ≤ 1 * x ^ 3 :=
          mul_le_mul (c2OnlyDeriv_le_one x) (pow_le_pow_left₀ hy0.le hy_le_x 3)
            (pow_nonneg hy0.le 3) zero_le_one
      _ = x ^ 3 := one_mul _
  have hrew : ((y - x * c2OnlyDeriv x) / (c2OnlyDeriv x * y ^ 2) / y) * Real.sqrt x =
      ((y - x * c2OnlyDeriv x) * Real.sqrt x) / (c2OnlyDeriv x * y ^ 3) := by
    field_simp [(c2OnlyDeriv_pos x).ne', hy0.ne']
  rw [hrew, le_div_iff₀ hden_pos]
  have hnum_x3 : (7 / 128) * x ^ 3 ≤ (y - x * c2OnlyDeriv x) * Real.sqrt x := by
    calc (7 / 128) * x ^ 3
        = ((7 / 128) * x ^ 2 * Real.sqrt x) * Real.sqrt x := by
          rw [mul_assoc ((7 / 128) * x ^ 2), Real.mul_self_sqrt hx0.le]; ring
      _ ≤ (y - x * c2OnlyDeriv x) * Real.sqrt x :=
          mul_le_mul_of_nonneg_right hnum_ge (Real.sqrt_nonneg x)
  nlinarith

/-- Although `c2OnlyFlowDensity` satisfies `IsFlowDensity` (`C^2` on `[0, ∞)`), its induced link
latency `latencyReal c2OnlyFlowDensity` is not `C^2` on `subCapacity (linkCapacity φ)`. -/
theorem not_contDiffOn_two_latencyReal_c2OnlyFlowDensity :
    ¬ ContDiffOn ℝ 2 (latencyReal c2OnlyFlowDensity)
      (subCapacity (linkCapacity c2OnlyFlowDensity)) := by
  have : IsFlowDensity c2OnlyFlowDensity := isFlowDensity_c2OnlyFlowDensity
  set φ := c2OnlyFlowDensity
  set S := subCapacity (linkCapacity φ)
  intro hc2
  have hU : UniqueDiffOn ℝ S := uniqueDiffOn_subCapacity linkCapacity_pos
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_derivWithin hU] at hc2
  set d := derivWithin (latencyReal φ) S
  have h0S : (0 : ℝ) ∈ S := zero_mem_subCapacity linkCapacity_pos
  have hd_diff : HasDerivWithinAt d (derivWithin d S 0) S 0 :=
    (hc2.2.2.differentiableOn one_ne_zero 0 h0S).hasDerivWithinAt
  have hd0 : d 0 = 0 := by
    have hd_phi : Set.EqOn (derivWithin φ (Set.Ici 0)) c2OnlyDeriv (Set.Ici 0) := fun x hx ↦
      ((hasDerivAt_c2OnlyFlowDensity x).hasDerivWithinAt (s := Set.Ici 0)).derivWithin
        (uniqueDiffOn_Ici 0 x hx)
    have hd2_0 : derivWithin (derivWithin φ (Set.Ici 0)) (Set.Ici 0) 0 = 0 := by
      rw [derivWithin_congr hd_phi (hd_phi Set.self_mem_Ici)]
      simpa using (hasDerivWithinAt_c2OnlyDeriv le_rfl).derivWithin (uniqueDiffWithinAt_Ici 0)
    dsimp only [d]
    rw [derivWithin_latencyReal_zero, hd2_0]
    simp
  set L := derivWithin d S 0
  have hφ_tend : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝[S \ {0}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 : φ 0 = 0 := IsFlowDensity.map_zero
      have hc0 : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 (φ 0)) :=
        (hasDerivAt_c2OnlyFlowDensity 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rwa [h0] at hc0
    · filter_upwards [self_mem_nhdsWithin] with x hx
      refine ⟨mem_subCapacity_of_nonneg hx.le, ne_of_gt ?_⟩
      exact IsFlowDensity.map_zero (φ := φ) ▸
        IsFlowDensity.strictMonoOn Set.self_mem_Ici hx.le hx
  have hquot_tend : Tendsto (fun x ↦ d (φ x) / φ x) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.1 hd_diff).comp hφ_tend
    refine hslope.congr fun x ↦ ?_
    simp [slope_def_field, hd0]
  let M : ℝ := max L 0 + 1
  have hM_pos : 0 < M := by positivity
  have hev : {x : ℝ | d (φ x) / φ x < M} ∈ 𝓝[>] (0 : ℝ) :=
    hquot_tend (Iio_mem_nhds (by linarith [le_max_left L 0] : L < M))
  obtain ⟨V, hV_open, h0V, hV_sub⟩ := mem_nhdsWithin.1 hev
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hV_open 0 h0V
  let x₀ : ℝ := min (r / 2) (min (1 / 2) ((7 / (256 * M)) ^ 2))
  have hx₀_pos : 0 < x₀ := lt_min (half_pos hr_pos) (lt_min (by norm_num) (by positivity))
  have hx₀_lt_r : x₀ < r := (min_le_left _ _).trans_lt (by linarith)
  have hx₀_lt_1 : x₀ < 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hx₀_sq : x₀ ≤ (7 / (256 * M)) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsqrt_le : Real.sqrt x₀ ≤ 7 / (256 * M) :=
    (Real.sqrt_le_sqrt hx₀_sq).trans_eq (Real.sqrt_sq (by positivity))
  have hx₀_ball : x₀ ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]
    exact hx₀_lt_r
  have hlt_M : d (φ x₀) / φ x₀ < M := hV_sub ⟨hr_sub hx₀_ball, hx₀_pos⟩
  have hlow := c2OnlyFlowDensity_lower_bound hx₀_pos hx₀_lt_1
  have hup : (d (φ x₀) / φ x₀) * Real.sqrt x₀ ≤ 7 / 256 := by
    calc (d (φ x₀) / φ x₀) * Real.sqrt x₀
        ≤ M * Real.sqrt x₀ := mul_le_mul_of_nonneg_right hlt_M.le (Real.sqrt_nonneg x₀)
      _ ≤ M * (7 / (256 * M)) := mul_le_mul_of_nonneg_left hsqrt_le hM_pos.le
      _ = 7 / 256 := by field_simp [hM_pos.ne']
  linarith

end C2OnlyFlowDensity

/-! ### 3. Discontinuous Monotone Decentralized Pricing Without a Generalized Wardrop Equilibrium -/

section DiscontinuousMonotonePricing

/-- Discontinuous nonnegative monotone single-link toll profile on `Parallel2Q`: step toll
`if y < 1 / 2 then 0 else 10` on `parLink0` and constant toll `2` on `parLink1`. -/
noncomputable def discMonoTollLink (e : Link Parallel2Q) (y : ℝ) : ℝ :=
  if e.2.2.2 = 0 then (if y < 1 / 2 then 0 else 10) else 2

/-- Definitional expansion of `discMonoTollLink`. -/
theorem discMonoTollLink_def (e : Link Parallel2Q) (y : ℝ) :
    discMonoTollLink e y = if e.2.2.2 = 0 then (if y < 1 / 2 then 0 else 10) else 2 := by rfl

@[simp]
theorem discMonoTollLink_parLink0 (y : ℝ) :
    discMonoTollLink parLink0 y = if y < 1 / 2 then 0 else 10 := by
  rw [discMonoTollLink_def, parLink0_idx]; simp

@[simp]
theorem discMonoTollLink_parLink1 (y : ℝ) :
    discMonoTollLink parLink1 y = 2 := by
  rw [discMonoTollLink_def, parLink1_idx]; simp

/-- `decentralizedPolicy discMonoTollLink` is a nonnegative pricing policy. -/
theorem isPricingPolicy_discMonoTollLink :
    IsPricingPolicy (netCap fun _ : Link Parallel2Q ↦ expFlowDensity 3)
      (decentralizedPolicy discMonoTollLink) :=
  isPricingPolicy_decentralizedPolicy fun e y _ ↦ by
    rcases parallel2Q_link_cases e with rfl | rfl <;> simp only [discMonoTollLink_parLink0,
      discMonoTollLink_parLink1]
    · split_ifs <;> norm_num
    · norm_num

/-- `decentralizedPolicy discMonoTollLink` is entrywise monotone on feasible flows. -/
theorem isMonotonePricing_discMonoTollLink :
    IsMonotonePricing (netCap fun _ : Link Parallel2Q ↦ expFlowDensity 3)
      (decentralizedPolicy discMonoTollLink) :=
  isMonotonePricing_decentralizedPolicy fun e y₁ _ y₂ _ hy12 ↦ by
    rcases parallel2Q_link_cases e with rfl | rfl <;>
      simp only [discMonoTollLink_parLink0, discMonoTollLink_parLink1]
    · split_ifs <;> linarith
    · exact le_rfl

/-- `decentralizedPolicy discMonoTollLink` is decentralized. -/
theorem isDecentralizedPricing_discMonoTollLink :
    IsDecentralizedPricing (netCap fun _ : Link Parallel2Q ↦ expFlowDensity 3)
      (decentralizedPolicy discMonoTollLink) :=
  isDecentralizedPricing_decentralizedPolicy _ _

/-- Without continuity of the decentralized pricing policy, a nonnegative monotone decentralized
policy on `(Parallel2Q, fun _ ↦ expFlowDensity 3)` at unit throughput (`1 < minCutCapacity = 6`)
need not admit any generalized Wardrop equilibrium. -/
theorem not_exists_isGenWardropEq_discMonoTollLink :
    ¬ ∃ y, IsGenWardropEq (fun _ : Link Parallel2Q ↦ expFlowDensity 3)
      (decentralizedPolicy discMonoTollLink) 0 1 1 y := by
  classical
  have hφ : IsFlowDensity (expFlowDensity 3) := isFlowDensity_expFlowDensity (by norm_num)
  rintro ⟨y, hy_ward⟩
  obtain ⟨hy_feas, z, hz_S, rfl, hmin⟩ := (isGenWardropEq_iff _ _ _ _ _ _).1 hy_ward
  obtain ⟨hz_nn, hz_sum⟩ := (mem_pathSimplex_iff Parallel2Q 0 1 1 z).1 hz_S
  have huniv : (Finset.univ : Finset (TauCeti.SimplePath Parallel2Q 0 1)) =
      {parPath0, parPath1} := by ext γ; simpa using parallel2Q_simplePath_cases γ
  rw [huniv, Finset.sum_pair parPath0_ne_parPath1] at hz_sum
  set z₀ := z parPath0
  set z₁ := z parPath1
  have hcap3 : linkCapacity (expFlowDensity 3) = ENNReal.ofReal 3 :=
    linkCapacity_expFlowDensity (by norm_num)
  have h0_mem : (0 : ℝ) ∈ subCapacity (linkCapacity (expFlowDensity 3)) :=
    zero_mem_subCapacity linkCapacity_pos
  have h1_mem : (1 : ℝ) ∈ subCapacity (linkCapacity (expFlowDensity 3)) := by
    rw [hcap3, mem_subCapacity]
    exact ⟨zero_le_one, (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)⟩
  have hlat1_le : latencyReal (expFlowDensity 3) 1 ≤ 1 / 2 := by
    rw [latencyReal_expFlowDensity_pos (by norm_num) zero_lt_one (by norm_num), div_one, one_mul]
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / (3 - 1))
    linarith
  have hz₀_mem : z₀ ∈ subCapacity (linkCapacity (expFlowDensity 3)) := by
    have hm := (mem_feasibleFlows_netCap_iff (fun _ : Link Parallel2Q ↦ expFlowDensity 3) _).1
      hy_feas parLink0
    rwa [eqFlow_parallel2Q_parLink0] at hm
  have hz₁_mem : z₁ ∈ subCapacity (linkCapacity (expFlowDensity 3)) := by
    have hm := (mem_feasibleFlows_netCap_iff (fun _ : Link Parallel2Q ↦ expFlowDensity 3) _).1
      hy_feas parLink1
    rwa [eqFlow_parallel2Q_parLink1] at hm
  by_cases hlt : z₀ < 1 / 2
  · have hz₁_pos : 0 < z₁ := by linarith
    have hle := hmin parPath1 hz₁_pos parPath0
    simp only [pathCost_parallel2Q_parPath0, pathCost_parallel2Q_parPath1, PiLp.add_apply,
      latencyVec_apply, decentralizedPolicy_apply, eqFlow_parallel2Q_parLink0,
      eqFlow_parallel2Q_parLink1, discMonoTollLink_parLink0, discMonoTollLink_parLink1] at hle
    change latencyReal (expFlowDensity 3) z₁ + 2 ≤
      latencyReal (expFlowDensity 3) z₀ + if z₀ < 1 / 2 then 0 else 10 at hle
    simp only [hlt, ↓reduceIte, add_zero] at hle
    have hlat_z₀ : latencyReal (expFlowDensity 3) z₀ < 1 / 2 :=
      (strictMonoOn_latencyReal hz₀_mem h1_mem (by linarith)).trans_le hlat1_le
    have hlat_z₁ : 1 / 3 ≤ latencyReal (expFlowDensity 3) z₁ := by
      rw [← latencyReal_expFlowDensity_zero 3]
      exact strictMonoOn_latencyReal.monotoneOn h0_mem hz₁_mem (hz_nn parPath1)
    linarith
  · have hz₀_ge : 1 / 2 ≤ z₀ := not_lt.1 hlt
    have hz₀_pos : 0 < z₀ := by linarith
    have hle := hmin parPath0 hz₀_pos parPath1
    simp only [pathCost_parallel2Q_parPath0, pathCost_parallel2Q_parPath1, PiLp.add_apply,
      latencyVec_apply, decentralizedPolicy_apply, eqFlow_parallel2Q_parLink0,
      eqFlow_parallel2Q_parLink1, discMonoTollLink_parLink0, discMonoTollLink_parLink1] at hle
    change latencyReal (expFlowDensity 3) z₀ + (if z₀ < 1 / 2 then 0 else 10) ≤
      latencyReal (expFlowDensity 3) z₁ + 2 at hle
    simp only [hlt, ↓reduceIte] at hle
    have hlat_z₀ : 1 / 3 ≤ latencyReal (expFlowDensity 3) z₀ := by
      rw [← latencyReal_expFlowDensity_zero 3]
      exact strictMonoOn_latencyReal.monotoneOn h0_mem hz₀_mem (hz_nn parPath0)
    have hlat_z₁ : latencyReal (expFlowDensity 3) z₁ ≤ 1 / 2 :=
      (strictMonoOn_latencyReal.monotoneOn hz₁_mem h1_mem (by linarith)).trans hlat1_le
    linarith

/-- Without boundary blow-up `τ_e(y) → +∞` as `y → C_e⁻`, a finite-capacity network (`C_e = 2`)
with continuous, nonnegative, strictly increasing affine latencies (`τ_0(s) = 1 + s`,
`τ_1(s) = 10 + s`) and zero tolls (`ω = 0`) at sub-min-cut throughput `λ = 3 < 4` admits no
capacity-feasible generalized Wardrop equilibrium. -/
theorem not_exists_isGenWardropEqOf_boundedLatency :
    let C : Link Parallel2Q → ℝ≥0∞ := fun _ ↦ ENNReal.ofReal 2
    let τ : Link Parallel2Q → ℝ → ℝ := fun e s ↦ if e.2.2.2 = 0 then 1 + s else 10 + s
    let ω₀ : EuclideanSpace ℝ (Link Parallel2Q) → EuclideanSpace ℝ (Link Parallel2Q) := 0
    (∀ e, 0 < C e) ∧ ENNReal.ofReal 3 < minCutCapacity Parallel2Q C 0 1 ∧
      (∀ e, ContinuousOn (τ e) (subCapacity (C e))) ∧ (∀ e, 0 ≤ τ e 0) ∧
      (∀ e, StrictMonoOn (τ e) (subCapacity (C e))) ∧ IsPricingPolicy C ω₀ ∧
      IsMonotonePricing C ω₀ ∧ IsDecentralizedPricing C ω₀ ∧ ContinuousOn ω₀ (feasibleFlows C) ∧
      ¬ ∃ y, IsGenWardropEqOf C τ ω₀ 0 1 3 y := by
  classical
  intro C τ ω₀
  have hC : ∀ e, 0 < C e := fun _ ↦ ENNReal.ofReal_pos.mpr (by norm_num)
  have hlam : (0 : ℝ) ≤ 3 := by norm_num
  let zMid : EuclideanSpace ℝ (TauCeti.SimplePath Parallel2Q 0 1) :=
    WithLp.toLp 2 fun _ ↦ (3 / 2 : ℝ)
  have hzMid_S : zMid ∈ pathSimplex Parallel2Q 0 1 3 := by
    rw [mem_pathSimplex_iff]
    refine ⟨fun _ ↦ by norm_num [zMid], ?_⟩
    have huniv : (Finset.univ : Finset (TauCeti.SimplePath Parallel2Q 0 1)) =
        {parPath0, parPath1} := by ext γ; simpa using parallel2Q_simplePath_cases γ
    rw [huniv, Finset.sum_pair parPath0_ne_parPath1]
    norm_num [zMid]
  have hzMid_F : eqFlow Parallel2Q 0 1 zMid ∈ feasibleFlows C := by
    rw [mem_feasibleFlows_iff]
    intro e
    rcases parallel2Q_link_cases e with rfl | rfl <;>
      simp only [eqFlow_parallel2Q_parLink0, eqFlow_parallel2Q_parLink1, zMid, C]
    · exact ⟨by norm_num, (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)⟩
    · exact ⟨by norm_num, (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)⟩
  have hlt : ENNReal.ofReal 3 < minCutCapacity Parallel2Q C 0 1 :=
    (nonempty_feasiblePathPrefs_iff_lt_minCutCapacity hlam hC).mp
      ⟨zMid, (mem_feasiblePathPrefs_iff Parallel2Q C 0 1 3 zMid).mpr ⟨hzMid_S, hzMid_F⟩⟩
  refine ⟨hC, hlt, ?_, ?_, ?_, ?_, ?_, ?_, continuousOn_const, ?_⟩
  · intro e
    dsimp [τ]
    split_ifs <;> exact (continuous_const.add continuous_id).continuousOn
  · intro e
    dsimp [τ]
    split_ifs <;> norm_num
  · intro e a _ b _ hab
    dsimp [τ]
    split_ifs <;> linarith
  · exact (isPricingPolicy_iff C ω₀).mpr fun _ _ _ ↦ le_rfl
  · exact (isMonotonePricing_iff C ω₀).mpr fun _ _ _ _ _ _ ↦ le_rfl
  · exact (isDecentralizedPricing_iff C ω₀).mpr ⟨fun _ _ ↦ 0, fun _ _ _ ↦ rfl⟩
  · rintro ⟨y, hy_ward⟩
    obtain ⟨hy_feas, z, hz_S, rfl, hmin⟩ := (isGenWardropEqOf_iff C τ ω₀ 0 1 3 y).1 hy_ward
    obtain ⟨hz_nn, hz_sum⟩ := (mem_pathSimplex_iff Parallel2Q 0 1 3 z).1 hz_S
    have huniv : (Finset.univ : Finset (TauCeti.SimplePath Parallel2Q 0 1)) =
        {parPath0, parPath1} := by ext γ; simpa using parallel2Q_simplePath_cases γ
    rw [huniv, Finset.sum_pair parPath0_ne_parPath1] at hz_sum
    have h0_lt : z parPath0 < 2 := by
      have hm := (mem_feasibleFlows_iff C _).1 hy_feas parLink0
      rw [eqFlow_parallel2Q_parLink0] at hm
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 hm.2
    have h1_lt : z parPath1 < 2 := by
      have hm := (mem_feasibleFlows_iff C _).1 hy_feas parLink1
      rw [eqFlow_parallel2Q_parLink1] at hm
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 hm.2
    have h1_pos : 0 < z parPath1 := by linarith
    have hle := hmin parPath1 h1_pos parPath0
    simp only [ω₀, Pi.zero_apply, add_zero, pathCost_parallel2Q_parPath0,
      pathCost_parallel2Q_parPath1, latencyVecOf_apply, eqFlow_parallel2Q_parLink0,
      eqFlow_parallel2Q_parLink1, τ, parLink0_idx, parLink1_idx] at hle
    norm_num at hle
    linarith

end DiscontinuousMonotonePricing

/-! ### 4. Explicit Logit Best-Response Capacity Violation on `(Ex1Q, ex1Cap)` -/

section LogitCapacityViolation

/-- On `(Ex1Q, ex1Cap)` at throughput `lam = 2` (`2 < minCutCapacity Ex1Q ex1Cap 0 3 = 3`, while
`ex1Cap ⟨0, 2, ex1Link02⟩ = 1 < 2`) and noise parameter `β = 1`, there exists a nonnegative link
cost vector `l ≥ 0` whose explicit logit best response violates link capacity. -/
theorem exists_logitBR_notMem_feasiblePathPrefs_ex1Q :
    ∃ l : EuclideanSpace ℝ (Link Ex1Q),
      (∀ e, 0 ≤ l e) ∧ logitBR Ex1Q 0 3 2 1 l 0 ∉ feasiblePathPrefs Ex1Q ex1Cap 0 3 2 :=
  exists_logitBR_notMem_feasiblePathPrefs_of_lt_lam (by norm_num) zero_lt_one
    ⟨⟨0, 2, ex1Link02⟩, by simp⟩

/-- On `(Ex1Q, ex1Cap)` at sub-min-cut throughput `lam = 2`, the feasible path-preference set is a
strict subset of the path simplex `pathSimplex Ex1Q 0 3 2`. -/
theorem feasiblePathPrefs_ex1Q_ne_pathSimplex :
    feasiblePathPrefs Ex1Q ex1Cap 0 3 2 ≠ pathSimplex Ex1Q 0 3 2 := by
  intro heq
  have hall := (feasiblePathPrefs_eq_pathSimplex_iff ex1Cap 0 3 (by norm_num : (0 : ℝ) ≤ 2)).1 heq
  have h02 := hall ⟨0, 2, ex1Link02⟩
  simp at h02

/-- On `(Ex1Q, ex1Cap)` at sub-min-cut throughput `lam = 2`, the feasible path-preference set
`feasiblePathPrefs Ex1Q ex1Cap 0 3 2` is not closed in Euclidean path space. -/
theorem not_isClosed_feasiblePathPrefs_ex1Q :
    ¬ IsClosed (feasiblePathPrefs Ex1Q ex1Cap 0 3 2) := by
  classical
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := ex1_paths_ne
  have huniv : (Finset.univ : Finset (TauCeti.SimplePath Ex1Q 0 3)) =
      {ex1Path1, ex1Path2, ex1Path3, ex1Path4} := by
    ext γ; simpa using ex1_simplePath_cases γ
  intro hclosed
  let zt : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Ex1Q 0 3) := fun t ↦
    WithLp.toLp 2 fun γ ↦
      if γ = ex1Path1 then 1 - t
      else if γ = ex1Path2 then 2 * t
      else if γ = ex1Path3 then 1 - t
      else 0
  have hzt_cont : Continuous zt :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : TauCeti.SimplePath Ex1Q 0 3 ↦ ℝ)).symm.continuous
      |>.comp (continuous_pi fun γ ↦ by
        dsimp only
        split_ifs
        · exact continuous_const.sub continuous_id
        · exact continuous_const.mul continuous_id
        · exact continuous_const.sub continuous_id
        · exact continuous_const)
  have hzt_mem : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), zt t ∈ feasiblePathPrefs Ex1Q ex1Cap 0 3 2 := by
    intro t ht
    rw [mem_feasiblePathPrefs_iff, mem_pathSimplex_iff, mem_feasibleFlows_iff]
    have hnn : ∀ γ, 0 ≤ zt t γ := fun γ ↦ by
      dsimp [zt]; split_ifs <;> linarith [ht.1, ht.2]
    have hsum : ∑ γ, zt t γ = 2 := by
      rw [huniv, Finset.sum_insert (by simp [h12, h13, h14]),
        Finset.sum_insert (by simp [h23, h24]), Finset.sum_insert (by simp [h34]),
        Finset.sum_singleton]
      simp [zt, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
      ring
    refine ⟨⟨hnn, hsum⟩, fun ⟨u, v, a⟩ ↦ ?_⟩
    have hp : zt t ex1Path1 = 1 - t ∧ zt t ex1Path2 = 2 * t ∧ zt t ex1Path3 = 1 - t ∧
        zt t ex1Path4 = 0 := by
      simp [zt, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
    rcases a.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [eqFlow_ex1Q_link01, ex1Cap_link01, hp.1, hp.2.2.1]
      exact ⟨by linarith [ht.2],
        (ENNReal.ofReal_lt_iff_lt_toReal (by linarith [ht.2]) (by simp)).2
          (by simp; linarith [ht.1])⟩
    · rw [eqFlow_ex1Q_link02, ex1Cap_link02, hp.2.1, hp.2.2.2]
      exact ⟨by linarith [ht.1], ENNReal.ofReal_lt_one.2 (by linarith [ht.2])⟩
    · rw [eqFlow_ex1Q_link12, ex1Cap_link12, hp.2.2.1]
      exact ⟨by linarith [ht.2], ENNReal.ofReal_lt_one.2 (by linarith [ht.1])⟩
    · rw [eqFlow_ex1Q_link21, ex1Cap_link21, hp.2.2.2]; simp
    · rw [eqFlow_ex1Q_link13, ex1Cap_link13, hp.1, hp.2.2.2]
      exact ⟨by linarith [ht.2], ENNReal.ofReal_lt_one.2 (by linarith [ht.1])⟩
    · rw [eqFlow_ex1Q_link23, ex1Cap_link23, hp.2.1, hp.2.2.1]
      exact ⟨by linarith [ht.1, ht.2],
        (ENNReal.ofReal_lt_iff_lt_toReal (by linarith [ht.1, ht.2]) (by simp)).2
          (by simp; linarith [ht.2])⟩
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hz0_mem : zt 0 ∈ feasiblePathPrefs Ex1Q ex1Cap 0 3 2 := by
    refine hclosed.mem_of_tendsto
      (hzt_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    exact hzt_mem t ht
  have h13_feas := (mem_feasibleFlows_iff ex1Cap _).1
    (((mem_feasiblePathPrefs_iff Ex1Q ex1Cap 0 3 2 (zt 0)).1 hz0_mem).2) ⟨1, 3, ex1Link13⟩
  rw [eqFlow_ex1Q_link13, ex1Cap_link13] at h13_feas
  have hzt0_1 : zt 0 ex1Path1 = 1 := by simp [zt]
  have hzt0_4 : zt 0 ex1Path4 = 0 := by simp [zt, h14.symm, h24.symm, h34.symm]
  rw [hzt0_1, hzt0_4, add_zero] at h13_feas
  exact absurd h13_feas.2 (by simp)

end LogitCapacityViolation

/-! ### 5. Boundary Blow-Up and Non-Monotonicity of Single-Link Dynamic Marginal Cost Tolls -/

section MarginalCostNonLipschitzAndNonMonotone

/-- For `expFlowDensity 2`, the dynamic marginal cost toll
`marginalCostTollLink (expFlowDensity 2)` is unbounded as `y → 2⁻` and therefore fails to be
globally Lipschitz on `[0, 2)`. -/
theorem not_exists_lipschitzOnWith_marginalCostTollLink_expFlowDensity :
    ¬ ∃ K : ℝ≥0, LipschitzOnWith K (marginalCostTollLink (expFlowDensity 2))
      (subCapacity (linkCapacity (expFlowDensity 2))) := by
  have : IsFlowDensity (expFlowDensity 2) := isFlowDensity_expFlowDensity (by norm_num)
  rintro ⟨K, hlip⟩
  set S := subCapacity (linkCapacity (expFlowDensity 2))
  have hcap : linkCapacity (expFlowDensity 2) = ENNReal.ofReal 2 :=
    linkCapacity_expFlowDensity (by norm_num)
  have h0S : (0 : ℝ) ∈ S := zero_mem_subCapacity linkCapacity_pos
  let M : ℝ := (K : ℝ) + 3
  have hM_ge3 : 3 ≤ M := by linarith [NNReal.coe_nonneg K]
  have hM_pos : 0 < M := by linarith
  let y : ℝ := 2 - (2 * M ^ 2)⁻¹
  have hinv_le : (2 * M ^ 2)⁻¹ ≤ 1 / 18 :=
    (inv_anti₀ (by norm_num : (0 : ℝ) < 18) (by nlinarith)).trans_eq (by norm_num)
  have hy_gt1 : 1 < y := by dsimp [y]; linarith
  have hy_lt2 : y < 2 := by
    dsimp [y]
    have hpos : 0 < (2 * M ^ 2)⁻¹ := by positivity
    linarith
  have hyS : y ∈ S := by
    dsimp only [S]
    rw [hcap, mem_subCapacity]
    exact ⟨by linarith, (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hy_lt2⟩
  have hdist := hlip.dist_le_mul y hyS 0 h0S
  rw [Real.dist_eq, Real.dist_eq, marginalCostTollLink_zero, sub_zero, sub_zero,
    abs_of_pos (by linarith : 0 < y)] at hdist
  have hup : marginalCostTollLink (expFlowDensity 2) y ≤ 2 * (K : ℝ) :=
    (le_abs_self _).trans ((hdist.trans
      (mul_le_mul_of_nonneg_left hy_lt2.le (NNReal.coe_nonneg K))).trans_eq (mul_comm _ _))
  have hval := marginalCostTollLink_expFlowDensity_eq_sub (by norm_num) (by linarith) hy_lt2
  have hrec : (2 - y)⁻¹ = 2 * M ^ 2 := by
    dsimp [y]
    rw [sub_sub_cancel, inv_inv]
  have hlat_le : latencyReal (expFlowDensity 2) y ≤ 4 * M := by
    rw [latencyReal_expFlowDensity_pos (by norm_num) (by linarith) hy_lt2]
    have hquot : 2 / (2 - y) = (2 * M) ^ (2 : ℕ) := by
      rw [div_eq_mul_inv, hrec]; ring
    have hlog_le : Real.log (2 / (2 - y)) ≤ 4 * M := by
      rw [hquot, Real.log_pow]
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * M)
      norm_num
      linarith
    have hlog_nn : 0 ≤ Real.log (2 / (2 - y)) :=
      Real.log_nonneg (by rw [hquot]; nlinarith)
    have hinv_y : 1 / y ≤ 1 := div_le_one_of_le₀ hy_gt1.le (by linarith)
    calc (1 / y) * Real.log (2 / (2 - y))
        ≤ 1 * (4 * M) := mul_le_mul hinv_y hlog_le hlog_nn zero_le_one
      _ = 4 * M := one_mul _
  have hlow : 2 * M ^ 2 - 4 * M ≤ marginalCostTollLink (expFlowDensity 2) y := by
    linarith [hval, hrec]
  have hM_def : M = (K : ℝ) + 3 := rfl
  nlinarith [NNReal.coe_nonneg K]

private noncomputable def nonMonoDeriv (s : ℝ) : ℝ :=
  2 - Real.arctan ((s - 1) ^ 3)

private lemma nonMonoDeriv_pos (s : ℝ) : 0 < nonMonoDeriv s := by
  dsimp only [nonMonoDeriv]
  linarith [Real.arctan_lt_pi_div_two ((s - 1) ^ 3), Real.pi_lt_four]

private lemma contDiff_nonMonoDeriv : ContDiff ℝ ∞ nonMonoDeriv :=
  contDiff_const.sub (Real.contDiff_arctan.comp ((contDiff_id.sub contDiff_const).pow 3))

private lemma strictAnti_nonMonoDeriv : StrictAnti nonMonoDeriv := by
  intro s₁ s₂ hs12
  dsimp only [nonMonoDeriv]
  have hpow : (s₁ - 1) ^ 3 < (s₂ - 1) ^ 3 :=
    Odd.strictMono_pow (by decide : Odd 3) (by linarith)
  linarith [Real.arctan_strictMono hpow]

/-- Smooth flow-density function `φ(x) = ∫ s in 0..x, (2 - arctan ((s - 1)^3))`, which satisfies
`IsFlowDensity` (`C^∞`, strictly increasing, strictly concave on `[0, ∞)`) with a vanishing second
derivative `φ''(1) = 0` at `x = 1` where `marginalCostTollLink φ` has strictly negative slope. -/
noncomputable def nonMonoTollFlowDensity (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, nonMonoDeriv s

/-- Definitional expansion of `nonMonoTollFlowDensity`. -/
theorem nonMonoTollFlowDensity_def (x : ℝ) :
    nonMonoTollFlowDensity x = ∫ s in (0 : ℝ)..x, (2 - Real.arctan ((s - 1) ^ 3)) := by rfl

private lemma hasDerivAt_nonMonoTollFlowDensity (x : ℝ) :
    HasDerivAt nonMonoTollFlowDensity (nonMonoDeriv x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (contDiff_nonMonoDeriv.continuous.intervalIntegrable (μ := volume) 0 x)
    (contDiff_nonMonoDeriv.continuous.stronglyMeasurableAtFilter volume (𝓝 x))
    contDiff_nonMonoDeriv.continuous.continuousAt

/-- `nonMonoTollFlowDensity` is a valid `C^2` strictly increasing, strictly concave flow-density
function on `[0, ∞)`. -/
theorem isFlowDensity_nonMonoTollFlowDensity : IsFlowDensity nonMonoTollFlowDensity where
  contDiffOn := by
    have hu : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
    have hd : DifferentiableOn ℝ nonMonoTollFlowDensity (Set.Ici 0) :=
      fun x _ ↦ (hasDerivAt_nonMonoTollFlowDensity x).differentiableAt.differentiableWithinAt
    have hderiv : Set.EqOn (derivWithin nonMonoTollFlowDensity (Set.Ici 0)) nonMonoDeriv
        (Set.Ici 0) := fun x hx ↦
      ((hasDerivAt_nonMonoTollFlowDensity x).hasDerivWithinAt (s := Set.Ici 0)).derivWithin
        (hu x hx)
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin hu]
    exact ⟨hd, by simp,
      (contDiff_nonMonoDeriv.contDiffOn.of_le (by norm_num)).congr fun x hx ↦ hderiv hx⟩
  strictMonoOn := (strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_nonMonoTollFlowDensity x).deriv]; exact nonMonoDeriv_pos x).strictMonoOn _
  strictConcaveOn := by
    have hcont : Continuous nonMonoTollFlowDensity :=
      continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_nonMonoTollFlowDensity x).continuousAt
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) hcont.continuousOn ?_
    rw [interior_Ici]
    intro x₁ _ x₂ _ hx12
    rw [(hasDerivAt_nonMonoTollFlowDensity x₁).deriv, (hasDerivAt_nonMonoTollFlowDensity x₂).deriv]
    exact strictAnti_nonMonoDeriv hx12
  map_zero := by simp [nonMonoTollFlowDensity]

/-- Even though `latencyReal φ + marginalCostTollLink φ` is always strictly increasing under
`IsFlowDensity φ`, the isolated marginal cost toll `marginalCostTollLink nonMonoTollFlowDensity`
is not monotone on `subCapacity (linkCapacity nonMonoTollFlowDensity)`. -/
theorem not_monotoneOn_marginalCostTollLink_nonMonoTollFlowDensity :
    ¬ MonotoneOn (marginalCostTollLink nonMonoTollFlowDensity)
      (subCapacity (linkCapacity nonMonoTollFlowDensity)) := by
  have : IsFlowDensity nonMonoTollFlowDensity := isFlowDensity_nonMonoTollFlowDensity
  set φ := nonMonoTollFlowDensity
  set S := subCapacity (linkCapacity φ)
  intro hmono
  let y₁ : ℝ := φ 1
  let y₂ : ℝ := φ 2
  have hy₁_pos : 0 < y₁ :=
    IsFlowDensity.map_zero (φ := φ) ▸
      IsFlowDensity.strictMonoOn Set.self_mem_Ici zero_le_one zero_lt_one
  have hy₁_lt_y₂ : y₁ < y₂ :=
    IsFlowDensity.strictMonoOn (φ := φ) zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (1 : ℝ) < 2)
  have hy₁S : y₁ ∈ S := mem_subCapacity_of_nonneg zero_le_one
  have hy₂S : y₂ ∈ S := mem_subCapacity_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
  have hIoo_sub : Set.Ioo 0 y₂ ⊆ S := fun y hy ↦
    mem_subCapacity.2
      ⟨hy.1.le, (ENNReal.ofReal_le_ofReal hy.2.le).trans_lt (mem_subCapacity.1 hy₂S).2⟩
  have hS_nhds : S ∈ 𝓝 y₁ :=
    Filter.mem_of_superset (Ioo_mem_nhds hy₁_pos hy₁_lt_y₂) hIoo_sub
  have hd_g1 : HasDerivAt nonMonoDeriv 0 1 := by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 1 := (hasDerivAt_id 1).sub_const 1
    have hpow : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 3) 0 1 :=
      ((hsub.pow 3).congr_deriv (by norm_num)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have harctan : HasDerivAt (fun s : ℝ ↦ Real.arctan ((s - 1) ^ 3)) 0 1 :=
      (((Real.hasDerivAt_arctan' ((1 - 1 : ℝ) ^ 3)).comp 1 hpow).congr_deriv
        (by norm_num)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact (((hasDerivAt_const (1 : ℝ) (2 : ℝ)).sub harctan).congr_deriv
      (by norm_num)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hd_ginv : HasDerivAt (fun s : ℝ ↦ (nonMonoDeriv s)⁻¹) 0 1 :=
    ((hd_g1.inv (nonMonoDeriv_pos 1).ne').congr_deriv (by norm_num)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hinv_y₁ : invFlowDensity φ y₁ = 1 := invFlowDensity_apply_flow zero_le_one
  let d_inv : ℝ := (derivWithin φ (Set.Ici 0) (invFlowDensity φ y₁))⁻¹
  have hd_inv : HasDerivAt (invFlowDensity φ) d_inv y₁ :=
    (hasDerivWithinAt_invFlowDensity hy₁S).hasDerivAt hS_nhds
  have hd_comp : HasDerivAt (fun y : ℝ ↦ (nonMonoDeriv (invFlowDensity φ y))⁻¹) 0 y₁ :=
    (((hinv_y₁ ▸ hd_ginv).comp y₁ hd_inv).congr_deriv (zero_mul d_inv)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hd_lat : HasDerivAt (latencyReal φ) (derivWithin (latencyReal φ) S y₁) y₁ :=
    ((contDiffOn_one_latencyReal (φ := φ).differentiableOn one_ne_zero y₁ hy₁S).hasDerivWithinAt
      ).hasDerivAt hS_nhds
  have hd_mc : HasDerivAt (marginalCostTollLink φ) (-derivWithin (latencyReal φ) S y₁) y₁ := by
    have hsub := (hd_comp.sub hd_lat).congr_deriv (zero_sub _)
    refine hsub.congr_of_eventuallyEq ?_
    filter_upwards [hS_nhds] with y hy
    have hd_phi : derivWithin φ (Set.Ici 0) (invFlowDensity φ y) =
        nonMonoDeriv (invFlowDensity φ y) :=
      ((hasDerivAt_nonMonoTollFlowDensity _).hasDerivWithinAt (s := Set.Ici 0)).derivWithin
        (uniqueDiffOn_Ici 0 _ (invFlowDensity_nonneg hy))
    simp only [Pi.sub_apply, marginalCostTollLink_eq_sub hy, derivWithin_invFlowDensity_eq hy,
      hd_phi]
  have hd_lat_pos : 0 < derivWithin (latencyReal φ) S y₁ :=
    derivWithin_latencyReal_pos hy₁S hy₁_pos
  have htend : Tendsto (slope (marginalCostTollLink φ) y₁) (𝓝[>] y₁)
      (𝓝 (-derivWithin (latencyReal φ) S y₁)) :=
    (hasDerivWithinAt_iff_tendsto_slope.1 (hd_mc.hasDerivWithinAt (s := Set.Ici y₁))).mono_left
      (nhdsWithin_mono y₁ fun y hy ↦ ⟨(Set.mem_Ioi.1 hy).le, ne_of_gt hy⟩)
  have hne : (𝓝[>] y₁).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hge0 : 0 ≤ -derivWithin (latencyReal φ) S y₁ := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioo_mem_nhds hy₁_pos hy₁_lt_y₂)] with y hy_gt hy_Ioo
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.2 (hmono hy₁S (hIoo_sub hy_Ioo) (Set.mem_Ioi.1 hy_gt).le))
      (sub_pos.2 (Set.mem_Ioi.1 hy_gt)).le
  linarith

end MarginalCostNonLipschitzAndNonMonotone

/-! ### 6. Impossibility of Path-Independent Weighted $\ell_1$ Weights on Cyclic Networks and
Unbounded Initial Sub-Capacity Flows -/

section CyclicLyapunovWeightsAndInitialDensities

private lemma ex1_inLinks_outLinks_swap (z : EuclideanSpace ℝ (TauCeti.SimplePath Ex1Q 0 3))
    (w dvec : Link Ex1Q → ℝ) :
    (∑ i : Link Ex1Q, w i * localChoice Ex1Q 0 3 z i * ∑ j ∈ inLinks Ex1Q i.1, dvec j) =
      ∑ j : Link Ex1Q, dvec j * ∑ i ∈ outLinks Ex1Q j.2.1, localChoice Ex1Q 0 3 z i * w i := by
  simp_rw [inLinks_def, outLinks_def, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h1 h2 h3
  · ring
  · exact (h2 h1.symm).elim
  · exact (h1 h3.symm).elim
  · rfl

/-- On the cyclic benchmark `(Ex1Q, fun _ ↦ expFlowDensity 3)` at unit throughput (`1 < 6`), no
single positive link-weight vector `w : Link Ex1Q → ℝ` (`∀ e, 0 < w e`) and uniform rate `ς > 0`
can satisfy `gradWeightedWXDot w φ 0 3 x (flowDrift Ex1Q 0 3 1 (flowVec φ x) z) z ≤ - ς * lyapV`
simultaneously across all nonnegative densities `x` and all `z ∈ openPathPrefs`. -/
theorem not_exists_pos_weight_gradWeightedW_le_neg_pos_mul_lyapV_ex1Q :
    ¬ ∃ (w : Link Ex1Q → ℝ) (ς : ℝ), (∀ e, 0 < w e) ∧ 0 < ς ∧
      ∀ x : EuclideanSpace ℝ (Link Ex1Q), (∀ e, 0 ≤ x e) →
        ∀ z ∈ openPathPrefs Ex1Q (netCap fun _ ↦ expFlowDensity 3) 0 3 1,
          gradWeightedWXDot w (fun _ ↦ expFlowDensity 3) 0 3 x
            (flowDrift Ex1Q 0 3 1 (flowVec (fun _ ↦ expFlowDensity 3) x) z) z ≤
            - ς * lyapV Ex1Q 0 3 (flowVec (fun _ ↦ expFlowDensity 3) x) z := by
  classical
  have hφ : IsFlowDensity (expFlowDensity 3) := isFlowDensity_expFlowDensity (by norm_num)
  have hφ_all : ∀ _ : Link Ex1Q, IsFlowDensity (expFlowDensity 3) := fun _ ↦ hφ
  have hcap3 : linkCapacity (expFlowDensity 3) = ENNReal.ofReal 3 :=
    linkCapacity_expFlowDensity (by norm_num)
  rintro ⟨w, ς, hw_pos, hς_pos, hbound⟩
  let e12 : Link Ex1Q := ⟨1, 2, ex1Link12⟩
  let e21 : Link Ex1Q := ⟨2, 1, ex1Link21⟩
  let Wsum : ℝ := ∑ e : Link Ex1Q, w e
  have hWsum_pos : 0 < Wsum :=
    (hw_pos e12).trans_le (Finset.single_le_sum (fun e _ ↦ (hw_pos e).le) (Finset.mem_univ e12))
  let δ : ℝ := min (1 / 4) (ς / (4 * Wsum))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_Wsum : δ * Wsum ≤ ς / 4 := by
    calc δ * Wsum ≤ (ς / (4 * Wsum)) * Wsum :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hWsum_pos.le
      _ = ς / 4 := by field_simp [hWsum_pos.ne']
  have hmargin : ∀ z ∈ openPathPrefs Ex1Q (netCap fun _ ↦ expFlowDensity 3) 0 3 1,
      ∀ j₀ : Link Ex1Q,
        (3 / 4) * ς ≤ w j₀ - ∑ i ∈ outLinks Ex1Q j₀.2.1, localChoice Ex1Q 0 3 z i * w i := by
    intro z hz_open j₀
    have hz_feas := ((mem_openPathPrefs_iff Ex1Q _ 0 3 1 z).1 hz_open).1
    have hz_S := ((mem_feasiblePathPrefs_iff Ex1Q _ 0 3 1 z).1 hz_feas).1
    have hz_nn := ((mem_pathSimplex_iff Ex1Q 0 3 1 z).1 hz_S).1
    let dvec : Link Ex1Q → ℝ := fun e ↦ if e = j₀ then 1 else δ
    have hd_pos : ∀ e, 0 < dvec e := fun e ↦ by dsimp [dvec]; split_ifs <;> linarith
    have hy_mem :
        ∀ e, eqFlow Ex1Q 0 3 z e + dvec e ∈ subCapacity (linkCapacity (expFlowDensity 3)) :=
      fun e ↦ by
        rw [hcap3, mem_subCapacity]
        have h0 : 0 ≤ eqFlow Ex1Q 0 3 z e := eqFlow_nonneg hz_nn e
        have h1 : eqFlow Ex1Q 0 3 z e ≤ 1 := eqFlow_le_lam hz_S e
        have hd_le1 : dvec e ≤ 1 := by dsimp [dvec]; split_ifs <;> linarith
        exact ⟨by linarith [hd_pos e],
          (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)⟩
    let x : EuclideanSpace ℝ (Link Ex1Q) :=
      WithLp.toLp 2 fun e ↦ invFlowDensity (expFlowDensity 3) (eqFlow Ex1Q 0 3 z e + dvec e)
    have hx_nn : ∀ e, 0 ≤ x e := fun e ↦ invFlowDensity_nonneg (hy_mem e)
    have hy_eq : ∀ e, flowVec (fun _ : Link Ex1Q ↦ expFlowDensity 3) x e =
        eqFlow Ex1Q 0 3 z e + dvec e := fun e ↦ by
      rw [flowVec_apply]
      exact flow_apply_invFlowDensity (hy_mem e)
    have hy_raw : ∀ e, expFlowDensity 3 (x e) = eqFlow Ex1Q 0 3 z e + dvec e := fun e ↦ by
      simpa only [flowVec_apply] using hy_eq e
    have hV_ge1 : 1 ≤ lyapV Ex1Q 0 3 (flowVec (fun _ ↦ expFlowDensity 3) x) z := by
      rw [lyapV_def]
      have hterm : ∀ e : Link Ex1Q,
          |flowVec (fun _ ↦ expFlowDensity 3) x e - eqFlow Ex1Q 0 3 z e| = dvec e := fun e ↦ by
        rw [hy_eq e, add_sub_cancel_left, abs_of_pos (hd_pos e)]
      simp_rw [hterm]
      calc (1 : ℝ) = dvec j₀ := by simp [dvec]
        _ ≤ ∑ e : Link Ex1Q, dvec e :=
            Finset.single_le_sum (fun e _ ↦ (hd_pos e).le) (Finset.mem_univ j₀)
    have hsign1 : ∀ i : Link Ex1Q,
        Real.sign (x i - eqDensity (fun _ ↦ expFlowDensity 3) 0 3 z i) = 1 := fun i ↦ by
      have hz_sub : eqFlow Ex1Q 0 3 z i ∈ subCapacity (linkCapacity (expFlowDensity 3)) :=
        eqFlow_mem_subCapacity_of_mem_feasiblePathPrefs
          (by simpa [netCap_def] using hz_feas) i
      rw [sign_sub_eqDensity_eq_sign_flow_sub (hx_nn i) hz_sub, hy_raw i,
        add_sub_cancel_left, Real.sign_of_pos (hd_pos i)]
    have hdrift : ∀ i : Link Ex1Q,
        flowDrift Ex1Q 0 3 1 (flowVec (fun _ ↦ expFlowDensity 3) x) z i =
          localChoice Ex1Q 0 3 z i * (∑ j ∈ inLinks Ex1Q i.1, dvec j) - dvec i := fun i ↦ by
      have hfix := localChoice_mul_inflow_eq_eqFlow hz_S i
      rw [flowDrift_apply]
      simp_rw [hy_eq]
      rw [Finset.sum_add_distrib]
      linear_combination hfix
    have hgrad_eq : gradWeightedWXDot w (fun _ ↦ expFlowDensity 3) 0 3 x
        (flowDrift Ex1Q 0 3 1 (flowVec (fun _ ↦ expFlowDensity 3) x) z) z =
        - ∑ j : Link Ex1Q,
            dvec j * (w j - ∑ i ∈ outLinks Ex1Q j.2.1, localChoice Ex1Q 0 3 z i * w i) := by
      rw [gradWeightedW_x_dot_def]
      simp_rw [hsign1, mul_one, hdrift, mul_sub]
      rw [Finset.sum_sub_distrib,
        show (∑ x_1 : Link Ex1Q, w x_1 * (localChoice Ex1Q 0 3 z x_1 *
          ∑ j ∈ inLinks Ex1Q x_1.1, dvec j)) =
          ∑ i : Link Ex1Q, w i * localChoice Ex1Q 0 3 z i *
            ∑ j ∈ inLinks Ex1Q i.1, dvec j by
          exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm,
        ex1_inLinks_outLinks_swap, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_up : (∑ j : Link Ex1Q,
          dvec j * (w j - ∑ i ∈ outLinks Ex1Q j.2.1, localChoice Ex1Q 0 3 z i * w i)) ≤
        (w j₀ - ∑ i ∈ outLinks Ex1Q j₀.2.1, localChoice Ex1Q 0 3 z i * w i) + δ * Wsum := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hj₀_term : dvec j₀ *
          (w j₀ - ∑ i ∈ outLinks Ex1Q j₀.2.1, localChoice Ex1Q 0 3 z i * w i) =
          w j₀ - ∑ i ∈ outLinks Ex1Q j₀.2.1, localChoice Ex1Q 0 3 z i * w i := by
        simp [dvec]
      rw [hj₀_term]
      have hrest : (∑ j ∈ Finset.univ.erase j₀,
            dvec j * (w j - ∑ i ∈ outLinks Ex1Q j.2.1, localChoice Ex1Q 0 3 z i * w i)) ≤
          ∑ j ∈ Finset.univ.erase j₀, δ * w j :=
        Finset.sum_le_sum fun j hj ↦ by
          have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
          have hd_j : dvec j = δ := by simp [dvec, hne]
          rw [hd_j]
          refine mul_le_mul_of_nonneg_left (sub_le_self _ ?_) hδ_pos.le
          exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (localChoice_nonneg hz_nn i) (hw_pos i).le
      have herase_le : (∑ j ∈ Finset.univ.erase j₀, δ * w j) ≤ δ * Wsum := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j₀ Finset.univ)
            fun e _ _ ↦ (hw_pos e).le) hδ_pos.le
      linarith
    have hb := hbound x hx_nn z hz_open
    rw [hgrad_eq] at hb
    have hς_V : - ς * lyapV Ex1Q 0 3 (flowVec (fun _ ↦ expFlowDensity 3) x) z ≤ - ς := by
      nlinarith
    linarith
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := ex1_paths_ne
  have huniv : (Finset.univ : Finset (TauCeti.SimplePath Ex1Q 0 3)) =
      {ex1Path1, ex1Path2, ex1Path3, ex1Path4} := by
    ext γ; simpa using ex1_simplePath_cases γ
  let M12 : ℝ := w e12 + w e21
  have hM12_pos : 0 < M12 := add_pos (hw_pos e12) (hw_pos e21)
  let ε : ℝ := min (1 / 6) (ς / (8 * M12))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le : ε ≤ 1 / 6 := min_le_left _ _
  have hε_M12 : ε * M12 ≤ ς / 8 := by
    calc ε * M12 ≤ (ς / (8 * M12)) * M12 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hM12_pos.le
      _ = ς / 8 := by field_simp [hM12_pos.ne']
  have hmk_open : ∀ γ₀ : TauCeti.SimplePath Ex1Q 0 3,
      let z := WithLp.toLp 2 (fun γ ↦ if γ = γ₀ then 1 - 3 * ε else ε)
      z ∈ openPathPrefs Ex1Q (netCap fun _ ↦ expFlowDensity 3) 0 3 1 := fun γ₀ ↦ by
    intro z
    have hpos : ∀ γ, 0 < z γ := fun γ ↦ by dsimp [z]; split_ifs <;> linarith
    have hsum : ∑ γ, z γ = 1 := by
      rw [huniv, Finset.sum_insert (by simp [h12, h13, h14]),
        Finset.sum_insert (by simp [h23, h24]), Finset.sum_insert (by simp [h34]),
        Finset.sum_singleton]
      rcases ex1_simplePath_cases γ₀ with rfl | rfl | rfl | rfl <;>
        simp [z, h12, h12.symm, h13, h13.symm, h14, h14.symm, h23, h23.symm, h24, h24.symm,
          h34, h34.symm] <;> ring
    have hS : z ∈ pathSimplex Ex1Q 0 3 1 :=
      (mem_pathSimplex_iff Ex1Q 0 3 1 z).2 ⟨fun γ ↦ (hpos γ).le, hsum⟩
    rw [mem_openPathPrefs_iff, mem_feasiblePathPrefs_iff, mem_feasibleFlows_iff]
    refine ⟨⟨hS, fun e ↦ ⟨eqFlow_nonneg (fun γ ↦ (hpos γ).le) e, ?_⟩⟩, hpos⟩
    rw [netCap_apply, hcap3]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2
      ((eqFlow_le_lam hS e).trans_lt (by norm_num))
  let zA : EuclideanSpace ℝ (TauCeti.SimplePath Ex1Q 0 3) :=
    WithLp.toLp 2 fun γ ↦ if γ = ex1Path3 then 1 - 3 * ε else ε
  let zB : EuclideanSpace ℝ (TauCeti.SimplePath Ex1Q 0 3) :=
    WithLp.toLp 2 fun γ ↦ if γ = ex1Path4 then 1 - 3 * ε else ε
  have hmA := hmargin zA (hmk_open ex1Path3) e21
  have hmB := hmargin zB (hmk_open ex1Path4) e12
  have hout1 : outLinks Ex1Q 1 = {e12, ⟨1, 3, ex1Link13⟩} := by
    ext ⟨u, v, a⟩
    rw [mem_outLinks_iff, Finset.mem_insert, Finset.mem_singleton]
    rcases a.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [e12]
    · simp [e12]
    · rw [Subsingleton.elim a ex1Link12]; simp [e12]
    · simp [e12]
    · rw [Subsingleton.elim a ex1Link13]; simp [e12]
    · simp [e12]
  have hout2 : outLinks Ex1Q 2 = {e21, ⟨2, 3, ex1Link23⟩} := by
    ext ⟨u, v, a⟩
    rw [mem_outLinks_iff, Finset.mem_insert, Finset.mem_singleton]
    rcases a.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [e21]
    · simp [e21]
    · simp [e21]
    · rw [Subsingleton.elim a ex1Link21]; simp [e21]
    · simp [e21]
    · rw [Subsingleton.elim a ex1Link23]; simp [e21]
  have hzA_vals : zA ex1Path1 = ε ∧ zA ex1Path3 = 1 - 3 * ε ∧ zA ex1Path4 = ε := by
    simp [zA, h13, h34.symm]
  have hne_out1 : e12 ≠ (⟨1, 3, ex1Link13⟩ : Link Ex1Q) :=
    fun h ↦ absurd (congrArg (fun e : Link Ex1Q ↦ e.2.1.val) h) (by dsimp [e12]; norm_num)
  have hG_A12 : localChoice Ex1Q 0 3 zA e12 = (1 - 3 * ε) / (1 - ε) := by
    have hsum1 : ∑ i ∈ outLinks Ex1Q e12.1, eqFlow Ex1Q 0 3 zA i = 1 - ε := by
      change ∑ i ∈ outLinks Ex1Q 1, eqFlow Ex1Q 0 3 zA i = 1 - ε
      rw [hout1, Finset.sum_pair hne_out1]
      dsimp only [e12]
      rw [eqFlow_ex1Q_link12, eqFlow_ex1Q_link13, hzA_vals.1, hzA_vals.2.1, hzA_vals.2.2]
      ring
    rw [localChoice_of_pos (by linarith : 0 < ∑ i ∈ outLinks Ex1Q e12.1, eqFlow Ex1Q 0 3 zA i),
      hsum1]
    change eqFlow Ex1Q 0 3 zA ⟨1, 2, ex1Link12⟩ / (1 - ε) = _
    rw [eqFlow_ex1Q_link12, hzA_vals.2.1]
  have hsumA_ge : ((1 - 3 * ε) / (1 - ε)) * w e12 ≤
      ∑ i ∈ outLinks Ex1Q e21.2.1, localChoice Ex1Q 0 3 zA i * w i := by
    have hnnA : ∀ γ, 0 ≤ zA γ := fun γ ↦ by dsimp [zA]; split_ifs <;> linarith
    rw [← hG_A12]
    exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (localChoice_nonneg hnnA i) (hw_pos i).le)
      (mem_outLinks_iff.2 rfl)
  have hzB_vals : zB ex1Path2 = ε ∧ zB ex1Path3 = ε ∧ zB ex1Path4 = 1 - 3 * ε := by
    simp [zB, h24, h34]
  have hne_out2 : e21 ≠ (⟨2, 3, ex1Link23⟩ : Link Ex1Q) :=
    fun h ↦ absurd (congrArg (fun e : Link Ex1Q ↦ e.2.1.val) h) (by dsimp [e21]; norm_num)
  have hG_B21 : localChoice Ex1Q 0 3 zB e21 = (1 - 3 * ε) / (1 - ε) := by
    have hsum2 : ∑ i ∈ outLinks Ex1Q e21.1, eqFlow Ex1Q 0 3 zB i = 1 - ε := by
      change ∑ i ∈ outLinks Ex1Q 2, eqFlow Ex1Q 0 3 zB i = 1 - ε
      rw [hout2, Finset.sum_pair hne_out2]
      dsimp only [e21]
      rw [eqFlow_ex1Q_link21, eqFlow_ex1Q_link23, hzB_vals.1, hzB_vals.2.1, hzB_vals.2.2]
      ring
    rw [localChoice_of_pos (by linarith : 0 < ∑ i ∈ outLinks Ex1Q e21.1, eqFlow Ex1Q 0 3 zB i),
      hsum2]
    change eqFlow Ex1Q 0 3 zB ⟨2, 1, ex1Link21⟩ / (1 - ε) = _
    rw [eqFlow_ex1Q_link21, hzB_vals.2.2]
  have hsumB_ge : ((1 - 3 * ε) / (1 - ε)) * w e21 ≤
      ∑ i ∈ outLinks Ex1Q e12.2.1, localChoice Ex1Q 0 3 zB i * w i := by
    have hnnB : ∀ γ, 0 ≤ zB γ := fun γ ↦ by dsimp [zB]; split_ifs <;> linarith
    rw [← hG_B21]
    exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (localChoice_nonneg hnnB i) (hw_pos i).le)
      (mem_outLinks_iff.2 rfl)
  have hadd : (3 / 2) * ς ≤ (2 * ε / (1 - ε)) * M12 := by
    have h1 : (3 / 4) * ς ≤ w e21 - ((1 - 3 * ε) / (1 - ε)) * w e12 := by linarith
    have h2 : (3 / 4) * ς ≤ w e12 - ((1 - 3 * ε) / (1 - ε)) * w e21 := by linarith
    have hsum12 : (3 / 2) * ς ≤
        (w e21 - ((1 - 3 * ε) / (1 - ε)) * w e12) +
          (w e12 - ((1 - 3 * ε) / (1 - ε)) * w e21) := by linarith
    have hid : (w e21 - ((1 - 3 * ε) / (1 - ε)) * w e12) +
        (w e12 - ((1 - 3 * ε) / (1 - ε)) * w e21) = (2 * ε / (1 - ε)) * M12 := by
      dsimp [M12]
      have hne1 : 1 - ε ≠ 0 := by linarith
      field_simp [hne1]
      ring
    linarith
  have hfrac_le : 2 * ε / (1 - ε) ≤ 4 * ε := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - ε)]
    nlinarith
  have hup : (2 * ε / (1 - ε)) * M12 ≤ ς / 2 := by
    calc (2 * ε / (1 - ε)) * M12 ≤ (4 * ε) * M12 :=
          mul_le_mul_of_nonneg_right hfrac_le hM12_pos.le
      _ = 4 * (ε * M12) := by ring
      _ ≤ 4 * (ς / 8) := by linarith
      _ = ς / 2 := by ring
  linarith

/-- On `(BraessQ, fun _ ↦ expFlowDensity 2)`, no sub-capacity threshold vector `tildeC` (`tildeC e
< 2`) can uniformly bound the initial link-flow vector `flowVec φ x₀` across all nonnegative
initial link-density vectors `x₀ ≥ 0` at `t = 0`. -/
theorem not_exists_uniform_subCapacity_bound_initial_density_braessQ :
    ¬ ∃ tildeC : Link BraessQ → ℝ,
      (∀ e, tildeC e ∈ subCapacity (linkCapacity (expFlowDensity 2))) ∧
        ∀ x₀ : EuclideanSpace ℝ (Link BraessQ), (∀ e, 0 ≤ x₀ e) →
          ∀ e, flowVec (fun _ ↦ expFlowDensity 2) x₀ e ≤ tildeC e := by
  have : IsFlowDensity (expFlowDensity 2) := isFlowDensity_expFlowDensity (by norm_num)
  rintro ⟨tildeC, hsub, hle⟩
  let e₀ : Link BraessQ := ⟨0, 1, braessLink01⟩
  have hcap2 : linkCapacity (expFlowDensity 2) = ENNReal.ofReal 2 :=
    linkCapacity_expFlowDensity (by norm_num)
  obtain ⟨hc0, hc_lt⟩ := mem_subCapacity.1 (hsub e₀)
  rw [hcap2] at hc_lt
  have hc_lt2 : tildeC e₀ < 2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 hc_lt
  let y_mid : ℝ := (tildeC e₀ + 2) / 2
  have hymid_mem : y_mid ∈ subCapacity (linkCapacity (expFlowDensity 2)) := by
    rw [hcap2, mem_subCapacity]
    exact ⟨by dsimp [y_mid]; linarith,
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by dsimp [y_mid]; linarith)⟩
  let x₀ : EuclideanSpace ℝ (Link BraessQ) :=
    WithLp.toLp 2 fun _ ↦ invFlowDensity (expFlowDensity 2) y_mid
  have hx₀_nn : ∀ e, 0 ≤ x₀ e := fun _ ↦ invFlowDensity_nonneg hymid_mem
  have hval : flowVec (fun _ : Link BraessQ ↦ expFlowDensity 2) x₀ e₀ = y_mid := by
    rw [flowVec_apply]
    exact flow_apply_invFlowDensity hymid_mem
  have hbound := hle x₀ hx₀_nn e₀
  rw [hval] at hbound
  dsimp [y_mid] at hbound
  linarith

end CyclicLyapunovWeightsAndInitialDensities

end Papers.arxiv_1902_00946
