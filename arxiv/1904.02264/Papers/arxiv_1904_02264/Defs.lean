module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "Some Results on the
   Additivity and Multiplication Order Preserving Properties of Stochastic Orders" (manuscript
   title: "Some Results On the Primary Order Preserving Properties of Stochastic Orders"),
   arXiv:1904.02264 (v5), https://arxiv.org/abs/1904.02264, DOI:
   https://doi.org/10.3390/math10224362. Original paper copyright (c) 2019-2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.ConvexOrder.Increasing
public import PaperLib.Probability.Coupling.StochasticOrder
public import PaperLib.Statistics.Survival.HazardAging
public import PaperLib.Statistics.Survival.LikelihoodRatio
public import PaperLib.Statistics.Survival.Orderings
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Definitions and Canonical Bridges for Ten Stochastic Orders

Formalizes the Section 2 definitions and preliminary remarks of Mohsen Soltanifar,
*Some Results On the Primary Order Preserving Properties of Stochastic Orders*
(`arXiv:1904.02264v5`, *Mathematics* 2022, 10(22), 4362).

Three of the paper's ten stochastic orders are represented directly by canonical upstream carriers:
* Usual stochastic order `≤_st`: `ProbabilityTheory.StochOrderLe` (equivalent on probability
  measures to `ProbabilityTheory.IsStochasticallyDominated` and pointwise reversed `cdf`).
* Convolution order `≤_conv`: `ProbabilityTheory.IsConvolutionDominated`.
* Increasing convex order `≤_icx`: `ProbabilityTheory.IsIncreasingConvexOrder`.

This module defines the remaining seven orders on Borel measures `Measure ℝ` with bridges to
upstream `Mathlib`, `TauCeti`, and `PaperLib` carriers:
* `HazardRateOrder` (`≤_hr`): division-free full-line hazard-rate order bridging to
  `ProbabilityTheory.HazardRateLe` and pointwise `ProbabilityTheory.hazardRate`.
* `MomentOrder` (`≤_m`): nonnegative-support moment order formulated via `lintegral`, with exact
  Bochner equivalence when all moments are integrable.
* `LaplaceOrder` (`≤_Lt`) and `MgfOrder` (`≤_mgf`): Laplace-transform and moment-generating-function
  orders expressed via `ProbabilityTheory.mgf` and bridged to `TauCeti.laplaceTransform`, together
  with their negation duality (`mgfOrder_iff_laplaceOrder_neg`). Note that `MgfOrder` is defined on
  nonpositive laws (`μ (Ioi 0) = 0`) so that Lemma 2.6(iv) (`X ≤_mgf Y ↔ -Y ≤_Lt -X`) holds
  coherently with `LaplaceOrder` on nonnegative laws; see `README.md` (`## Formalization Notes`).
* `StarshapedOrder` (`≤_ss`): nonnegative-support starshaped order defined via `IsStarshapedOnIci`
  and `lintegral`.
* `LikelihoodRatioOrder` (`≤_lr`): general set-level likelihood-ratio order bridging to
  `ProbabilityTheory.IsLikelihoodRatioDominated` and antitone continuous density ratios.
* `MrlOrder` (`≤_mrl`): full-line mean residual life order bridging to
  `ProbabilityTheory.MrlOrderLe` and `ProbabilityTheory.meanResidualLife`, together with the
  integrated survival tail `mrlTailIntegral` and ratio `mrlTailRatio`.
* `laplaceRatio`: the ratio `L_ν(s) / L_μ(s)` used in the convolution-order characterization.
* Constant-random-variable characterizations and non-degenerate exponential-distribution witnesses.

## Main declarations

* `Papers.arxiv_1904_02264.HazardRateOrder`,
  `Papers.arxiv_1904_02264.hazardRateOrder_iff_hazardRate_le`,
  `Papers.arxiv_1904_02264.hazardRate_eq_deriv_cdf_div`
* `Papers.arxiv_1904_02264.MomentOrder`,
  `Papers.arxiv_1904_02264.momentOrder_iff_integral_pow_le`
* `Papers.arxiv_1904_02264.LaplaceOrder`,
  `Papers.arxiv_1904_02264.laplaceOrder_iff_tauCeti_laplaceTransform`
* `Papers.arxiv_1904_02264.MgfOrder`,
  `Papers.arxiv_1904_02264.mgfOrder_iff_laplaceOrder_neg`,
  `Papers.arxiv_1904_02264.mgfOrder_dirac_iff`
* `Papers.arxiv_1904_02264.IsStarshapedOnIci`,
  `Papers.arxiv_1904_02264.StarshapedOrder`
* `Papers.arxiv_1904_02264.LikelihoodRatioOrder`,
  `Papers.arxiv_1904_02264.likelihoodRatioOrder_withDensity_iff_isLikelihoodRatioDominated`,
  `Papers.arxiv_1904_02264.likelihoodRatioOrder_withDensity_iff_antitone_div`
* `Papers.arxiv_1904_02264.MrlOrder`,
  `Papers.arxiv_1904_02264.mrlTailIntegral`,
  `Papers.arxiv_1904_02264.mrlTailRatio`
* `Papers.arxiv_1904_02264.laplaceRatio`,
  `Papers.arxiv_1904_02264.indepFun_const_rv`,
  `Papers.arxiv_1904_02264.expMeasure_satisfies_all_nine_nonneg_orders`

## Source correspondence

Compiled source: `ManuscriptFile.tex` (`arXiv:1904.02264v5`):
* Section 2, Definition 2.1 (lines 79–83): Mathlib `Monotone`; additivity/multiplicativity on `ℝ`
  (`real_add_monotone`, `real_mul_monotone`).
* Section 2, Definition 2.2 (lines 84–86): `ProbabilityTheory.StochOrderLe`
  (`stochOrderLe_iff_cdf_le`, `stochOrderLe_iff_isStochasticallyDominated`).
* Section 2, Definition 2.4 (lines 93–108): `MomentOrder` (i), `LaplaceOrder` (ii),
  `ProbabilityTheory.IsIncreasingConvexOrder` (iii), `StarshapedOrder` (iv), `MgfOrder` (v),
  `ProbabilityTheory.IsConvolutionDominated` (vi), `HazardRateOrder` (vii),
  `LikelihoodRatioOrder` (viii), `MrlOrder` (ix).
* Section 2, Lemma 2.6(iv) (line 124): `mgfOrder_iff_laplaceOrder_neg`,
  `mgfOrder_map_iff_laplaceOrder_neg`.
* Section 2, constant random variables (line 115): `*_dirac_iff` for all ten orders.
* Section 2, Remark 2.7 (lines 130–133): `indepFun_const_rv`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Papers/arxiv_1904_02264/NonnegMgfOrder.lean` for the
support-domain sign clarification between `MgfOrder` (`X, Y ≤ 0`, reconciling Definition 2.4(v)
with Lemma 2.6(iv)) and `NonnegMgfOrder` (the literal `0 ≤ X, Y` side condition in Definition
2.4(v)).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1904_02264

/-! ### Preliminary Order Properties on `ℝ` and Usual Stochastic Order Bridge -/

section PreliminaryBridges

private lemma ae_nonneg_of_Iio_zero {μ : Measure ℝ} (hμ0 : μ (Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  have hset : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by ext x; simp
  rw [ae_iff, hset]
  exact hμ0

/-- Translation `x ↦ x + z` is order-preserving on `ℝ` (additivity of `≤` on `ℝ`). -/
theorem real_add_monotone (z : ℝ) : Monotone (fun x : ℝ ↦ x + z) :=
  fun _ _ hxy ↦ by linarith

/-- Scaling `x ↦ x * z` by `0 < z` is order-preserving on `ℝ` (multiplicativity of `≤` on `ℝ`). -/
theorem real_mul_monotone {z : ℝ} (hz : 0 < z) : Monotone (fun x : ℝ ↦ x * z) :=
  fun _ _ hxy ↦ mul_le_mul_of_nonneg_right hxy hz.le

/-- On Borel probability measures on `ℝ`, `StochOrderLe` coincides with
`IsStochasticallyDominated`. -/
theorem stochOrderLe_iff_isStochasticallyDominated {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    StochOrderLe μ ν ↔ IsStochasticallyDominated μ ν := by
  rw [stochOrderLe_iff_cdf_le, isStochasticallyDominated_iff_cdf_le]

/-- A real probability measure `μ` dominates `Measure.dirac 0` in the usual stochastic order if
and only if `μ` is supported on `[0, ∞)` (`μ (Iio 0) = 0`). -/
theorem stochOrderLe_dirac_zero_iff {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    StochOrderLe (Measure.dirac 0) μ ↔ μ (Iio 0) = 0 := by
  rw [stochOrderLe_iff_cdf_le]
  constructor
  · intro h
    have hU : Iio (0 : ℝ) = ⋃ n : ℕ, Iic (-(1 / ((n : ℝ) + 1))) := by
      ext x
      simp only [mem_Iio, mem_iUnion, mem_Iic]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hx)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hlim : Tendsto (fun n : ℕ ↦ μ (Iic (-(1 / ((n : ℝ) + 1))))) atTop (𝓝 (μ (Iio 0))) := by
      rw [hU]
      refine tendsto_measure_iUnion_atTop fun m n hmn ↦ Iic_subset_Iic.mpr ?_
      have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le hpos (by gcongr)
      linarith
    have hzero : ∀ n : ℕ, μ (Iic (-(1 / ((n : ℝ) + 1)))) = 0 := fun n ↦ by
      have hneg : -(1 / ((n : ℝ) + 1)) < 0 := by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      have hle := h (-(1 / ((n : ℝ) + 1)))
      have hdirac : cdf (Measure.dirac (0 : ℝ)) (-(1 / ((n : ℝ) + 1))) = 0 := by
        have hS := survivalFun_dirac (0 : ℝ) (-(1 / ((n : ℝ) + 1)))
        rw [survivalFun_def, ite_eq_left hneg] at hS
        linarith
      have hcdf0 : cdf μ (-(1 / ((n : ℝ) + 1))) = 0 :=
        le_antisymm (hle.trans_eq hdirac) (cdf_nonneg μ _)
      rw [cdf_eq_real, measureReal_def, ENNReal.toReal_eq_zero_iff] at hcdf0
      exact hcdf0.resolve_right (measure_ne_top μ _)
    have hconst : Tendsto (fun n : ℕ ↦ μ (Iic (-(1 / ((n : ℝ) + 1))))) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr fun n ↦ (hzero n).symm
    exact tendsto_nhds_unique hlim hconst
  · intro h0
    rw [← stochOrderLe_iff_cdf_le, stochOrderLe_iff_isStochasticallyDominated]
    exact isStochasticallyDominated_dirac_zero_of_Iio_zero h0

/-- For a measurable real random variable `Z`, `0 ≤_st Z` holds if and only if `0 ≤ Z` almost
surely. -/
theorem stochOrderLe_dirac_zero_map_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) :
    StochOrderLe (Measure.dirac 0) (P.map Z) ↔ ∀ᵐ ω ∂P, 0 ≤ Z ω := by
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  rw [stochOrderLe_dirac_zero_iff, Measure.map_apply_of_aemeasurable hZ measurableSet_Iio, ae_iff]
  have hset : Z ⁻¹' Iio 0 = {a : Ω | ¬ 0 ≤ Z a} := by ext ω; simp
  rw [hset]

/-- A constant real random variable is independent of any random variable on a probability
space. -/
theorem indepFun_const_rv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Ω → ℝ) (c : ℝ) :
    IndepFun X (fun _ : Ω ↦ c) P :=
  indepFun_const_right X c

end PreliminaryBridges

/-! ### Full-Line Hazard Rate Order (`≤_hr`) -/

section HazardRateOrderSection

/-- Full-line hazard rate order on Borel measures on `ℝ`: `μ ≤_hr ν` iff
`S_μ(t) * S_ν(s) ≤ S_μ(s) * S_ν(t)` for all `s ≤ t` in `ℝ`. On smooth distributions with strictly
positive survival functions, this coincides with pointwise `hazardRate ν t ≤ hazardRate μ t`. -/
def HazardRateOrder (μ ν : Measure ℝ) : Prop :=
  ∀ ⦃s t : ℝ⦄, s ≤ t → survivalFun μ t * survivalFun ν s ≤ survivalFun μ s * survivalFun ν t

/-- Definitional unfolding of `HazardRateOrder`. -/
theorem hazardRateOrder_def (μ ν : Measure ℝ) :
    HazardRateOrder μ ν =
      (∀ ⦃s t : ℝ⦄, s ≤ t →
        survivalFun μ t * survivalFun ν s ≤ survivalFun μ s * survivalFun ν t) := by
  rfl

/-- Characterization of `HazardRateOrder`. -/
@[simp, grind =]
theorem hazardRateOrder_iff {μ ν : Measure ℝ} :
    HazardRateOrder μ ν ↔
      ∀ ⦃s t : ℝ⦄, s ≤ t →
        survivalFun μ t * survivalFun ν s ≤ survivalFun μ s * survivalFun ν t := by
  rfl

/-- Full-line `HazardRateOrder` implies the half-line `ProbabilityTheory.HazardRateLe`. -/
theorem HazardRateOrder.hazardRateLe {μ ν : Measure ℝ} (h : HazardRateOrder μ ν) :
    HazardRateLe μ ν :=
  hazardRateLe_iff.mpr fun _ _ _ hst ↦ (hazardRateOrder_iff.mp h) hst

/-- Full-line `HazardRateOrder` implies usual stochastic dominance `StochOrderLe`. -/
theorem HazardRateOrder.stochOrderLe {μ ν : Measure ℝ} (h : HazardRateOrder μ ν) :
    StochOrderLe μ ν := by
  rw [stochOrderLe_iff]
  intro t
  have hlim_l : Tendsto (fun s : ℝ ↦ survivalFun μ t * survivalFun ν s) atBot
      (𝓝 (survivalFun μ t * 1)) :=
    tendsto_const_nhds.mul (tendsto_survivalFun_atBot ν)
  have hlim_r : Tendsto (fun s : ℝ ↦ survivalFun μ s * survivalFun ν t) atBot
      (𝓝 (1 * survivalFun ν t)) :=
    (tendsto_survivalFun_atBot μ).mul tendsto_const_nhds
  have hle : survivalFun μ t * 1 ≤ 1 * survivalFun ν t :=
    le_of_tendsto_of_tendsto hlim_l hlim_r
      ((eventually_le_atBot t).mono fun s hst ↦ (hazardRateOrder_iff.mp h) hst)
  simpa using hle

/-- Survival-ratio monotonicity characterization of full-line `HazardRateOrder`. -/
theorem hazardRateOrder_iff_monotoneOn_div {μ ν : Measure ℝ} :
    HazardRateOrder μ ν ↔
      (∀ t : ℝ, 0 < survivalFun μ t → 0 < survivalFun ν t) ∧
        MonotoneOn (fun t ↦ survivalFun ν t / survivalFun μ t)
          {t : ℝ | 0 < survivalFun μ t} := by
  constructor
  · intro h
    have hst := stochOrderLe_iff.mp h.stochOrderLe
    refine ⟨fun t hμt ↦ hμt.trans_le (hst t), fun s hs t ht hle ↦ ?_⟩
    rw [div_le_div_iff₀ hs ht]
    simpa [mul_comm] using (hazardRateOrder_iff.mp h) hle
  · rintro ⟨_, hmono⟩
    rw [hazardRateOrder_iff]
    intro s t hst
    rcases (survivalFun_nonneg μ t).eq_or_lt with hμt0 | hμt_pos
    · rw [← hμt0, zero_mul]
      exact mul_nonneg (survivalFun_nonneg μ s) (survivalFun_nonneg ν t)
    · have hμs : 0 < survivalFun μ s := hμt_pos.trans_le (antitone_survivalFun μ hst)
      have hdiv := hmono hμs hμt_pos hst
      rw [div_le_div_iff₀ hμs hμt_pos] at hdiv
      linarith

/-- On distributions with locally absolutely continuous, right-differentiable CDFs and everywhere
positive survival functions, `HazardRateOrder μ ν` holds if and only if
`hazardRate ν t ≤ hazardRate μ t` for all `t : ℝ`. -/
theorem hazardRateOrder_iff_hazardRate_le {μ ν : Measure ℝ}
    (hμ_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval (cdf μ) a b)
    (hν_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval (cdf ν) a b)
    (hμ_diff : ∀ t : ℝ, DifferentiableWithinAt ℝ (cdf μ) (Set.Ici t) t)
    (hν_diff : ∀ t : ℝ, DifferentiableWithinAt ℝ (cdf ν) (Set.Ici t) t)
    (hμ_pos : ∀ t : ℝ, 0 < survivalFun μ t) (hν_pos : ∀ t : ℝ, 0 < survivalFun ν t) :
    HazardRateOrder μ ν ↔ ∀ t : ℝ, hazardRate ν t ≤ hazardRate μ t := by
  constructor
  · intro h t
    have hdμ := hasDerivWithinAt_cumHazardFun_Ici (hμ_diff t).hasDerivWithinAt (hμ_pos t)
    have hdν := hasDerivWithinAt_cumHazardFun_Ici (hν_diff t).hasDerivWithinAt (hν_pos t)
    have hIoi : Ioi t \ {t} = Ioi t := by ext u; simp
    have hlimμ : Tendsto (fun u ↦ (cumHazardFun μ u - cumHazardFun μ t) / (u - t))
        (𝓝[>] t) (𝓝 (hazardRate μ t)) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp (hdμ.mono Ioi_subset_Ici_self)
      rw [hIoi] at h1
      rw [hazardRate_eq_div_of_hasDerivWithinAt (hμ_diff t).hasDerivWithinAt (hμ_pos t)]
      exact h1.congr fun u ↦ by rw [slope_def_field]
    have hlimν : Tendsto (fun u ↦ (cumHazardFun ν u - cumHazardFun ν t) / (u - t))
        (𝓝[>] t) (𝓝 (hazardRate ν t)) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp (hdν.mono Ioi_subset_Ici_self)
      rw [hIoi] at h1
      rw [hazardRate_eq_div_of_hasDerivWithinAt (hν_diff t).hasDerivWithinAt (hν_pos t)]
      exact h1.congr fun u ↦ by rw [slope_def_field]
    refine le_of_tendsto_of_tendsto hlimν hlimμ (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
    have htu : t ≤ u := le_of_lt hu
    have hmul := (hazardRateOrder_iff.mp h) htu
    have hlog := Real.log_le_log (mul_pos (hμ_pos u) (hν_pos t)) hmul
    rw [Real.log_mul (hμ_pos u).ne' (hν_pos t).ne',
      Real.log_mul (hμ_pos t).ne' (hν_pos u).ne'] at hlog
    refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hu).le
    rw [cumHazardFun_def, cumHazardFun_def, cumHazardFun_def, cumHazardFun_def]
    linarith
  · intro h
    rw [hazardRateOrder_iff]
    intro s t hst
    have hμ_int := integral_hazardRate_eq_sub_cumHazardFun (hμ_ac s t) (fun u _ ↦ hμ_pos u)
    have hν_int := integral_hazardRate_eq_sub_cumHazardFun (hν_ac s t) (fun u _ ↦ hν_pos u)
    have hint_le : ∫ u in s..t, hazardRate ν u ≤ ∫ u in s..t, hazardRate μ u :=
      intervalIntegral.integral_mono_on hst
        (intervalIntegrable_hazardRate (hν_ac s t) (fun u _ ↦ hν_pos u))
        (intervalIntegrable_hazardRate (hμ_ac s t) (fun u _ ↦ hμ_pos u))
        (fun u _ ↦ h u)
    rw [hμ_int, hν_int] at hint_le
    have hlog : Real.log (survivalFun μ t * survivalFun ν s) ≤
        Real.log (survivalFun μ s * survivalFun ν t) := by
      rw [Real.log_mul (hμ_pos t).ne' (hν_pos s).ne',
        Real.log_mul (hμ_pos s).ne' (hν_pos t).ne']
      rw [cumHazardFun_def, cumHazardFun_def, cumHazardFun_def, cumHazardFun_def] at hint_le
      linarith
    exact (Real.log_le_log_iff (mul_pos (hμ_pos t) (hν_pos s))
      (mul_pos (hμ_pos s) (hν_pos t))).mp hlog

/-- For a differentiable CDF with `0 < survivalFun μ t`, `hazardRate μ t` equals the classical
hazard ratio `deriv (cdf μ) t / (1 - cdf μ t)`. -/
theorem hazardRate_eq_deriv_cdf_div {μ : Measure ℝ} {t : ℝ}
    (hd : DifferentiableAt ℝ (cdf μ) t) (hS : 0 < survivalFun μ t) :
    hazardRate μ t = deriv (cdf μ) t / (1 - cdf μ t) := by
  rw [hazardRate_eq_div_of_hasDerivAt hd.hasDerivAt hS, survivalFun_def]

end HazardRateOrderSection

/-! ### Moment Order (`≤_m`) -/

section MomentOrderSection

/-- Moment order on nonnegative-support Borel measures on `ℝ`: `μ ≤_m ν` holds iff both `μ` and
`ν` are supported on `[0, ∞)` and
`∫⁻ x, ENNReal.ofReal (x ^ m) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (y ^ m) ∂ν` for every `m : ℕ`.
Using the extended-real Lebesgue integral avoids Bochner default-zero values when higher moments
diverge and coincides with Bochner expectations whenever all moments are integrable. -/
def MomentOrder (μ ν : Measure ℝ) : Prop :=
  μ (Iio 0) = 0 ∧ ν (Iio 0) = 0 ∧
    ∀ m : ℕ, ∫⁻ x, ENNReal.ofReal (x ^ m) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (y ^ m) ∂ν

/-- Definitional unfolding of `MomentOrder`. -/
theorem momentOrder_def (μ ν : Measure ℝ) :
    MomentOrder μ ν =
      (μ (Iio 0) = 0 ∧ ν (Iio 0) = 0 ∧
        ∀ m : ℕ, ∫⁻ x, ENNReal.ofReal (x ^ m) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (y ^ m) ∂ν) := by
  rfl

/-- Characterization of `MomentOrder`. -/
@[simp, grind =]
theorem momentOrder_iff {μ ν : Measure ℝ} :
    MomentOrder μ ν ↔
      μ (Iio 0) = 0 ∧ ν (Iio 0) = 0 ∧
        ∀ m : ℕ, ∫⁻ x, ENNReal.ofReal (x ^ m) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (y ^ m) ∂ν := by
  rfl

/-- Left support projection of `MomentOrder`. -/
theorem MomentOrder.measure_Iio_zero_left {μ ν : Measure ℝ} (h : MomentOrder μ ν) :
    μ (Iio 0) = 0 := (momentOrder_iff.mp h).1

/-- Right support projection of `MomentOrder`. -/
theorem MomentOrder.measure_Iio_zero_right {μ ν : Measure ℝ} (h : MomentOrder μ ν) :
    ν (Iio 0) = 0 := (momentOrder_iff.mp h).2.1

/-- Moment inequality projection of `MomentOrder`. -/
theorem MomentOrder.lintegral_pow_le {μ ν : Measure ℝ} (h : MomentOrder μ ν) (m : ℕ) :
    ∫⁻ x, ENNReal.ofReal (x ^ m) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (y ^ m) ∂ν :=
  (momentOrder_iff.mp h).2.2 m

/-- When all polynomial moments of `μ` and `ν` are integrable and both measures are supported on
`[0, ∞)`, `MomentOrder μ ν` is equivalent to the Bochner expectation inequality
`∀ m : ℕ, ∫ x, x ^ m ∂μ ≤ ∫ y, y ^ m ∂ν`. -/
theorem momentOrder_iff_integral_pow_le {μ ν : Measure ℝ}
    (hμ0 : μ (Iio 0) = 0) (hν0 : ν (Iio 0) = 0)
    (hμ_int : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) μ)
    (hν_int : ∀ m : ℕ, Integrable (fun y : ℝ ↦ y ^ m) ν) :
    MomentOrder μ ν ↔ ∀ m : ℕ, ∫ x, x ^ m ∂μ ≤ ∫ y, y ^ m ∂ν := by
  have hμ_ae : ∀ᵐ x ∂μ, 0 ≤ x := ae_nonneg_of_Iio_zero hμ0
  have hν_ae : ∀ᵐ y ∂ν, 0 ≤ y := ae_nonneg_of_Iio_zero hν0
  have heq : ∀ m : ℕ,
      (∫⁻ x, ENNReal.ofReal (x ^ m) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (y ^ m) ∂ν) ↔
        ∫ x, x ^ m ∂μ ≤ ∫ y, y ^ m ∂ν := fun m ↦ by
    have h1 := ofReal_integral_eq_lintegral_ofReal (hμ_int m)
      (hμ_ae.mono fun x hx ↦ pow_nonneg hx m)
    have h2 := ofReal_integral_eq_lintegral_ofReal (hν_int m)
      (hν_ae.mono fun y hy ↦ pow_nonneg hy m)
    rw [← h1, ← h2]
    exact ENNReal.ofReal_le_ofReal_iff
      (integral_nonneg_of_ae (hν_ae.mono fun y hy ↦ pow_nonneg hy m))
  simp only [momentOrder_iff, hμ0, hν0, true_and, heq]

/-- A real probability measure `μ` dominates `Measure.dirac 0` in the moment order if and only if
`μ` is supported on `[0, ∞)`. -/
theorem momentOrder_dirac_zero_iff {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    MomentOrder (Measure.dirac 0) μ ↔ μ (Iio 0) = 0 := by
  rw [momentOrder_iff]
  constructor
  · exact fun h ↦ h.2.1
  · intro hμ0
    refine ⟨by simp [Measure.dirac_apply'], hμ0, fun m ↦ ?_⟩
    cases m with
    | zero => simp
    | succ k =>
      rw [lintegral_dirac' _ (by fun_prop), zero_pow (Nat.succ_ne_zero k), ENNReal.ofReal_zero]
      exact zero_le

end MomentOrderSection

/-! ### Laplace Transform Order (`≤_Lt`), Laplace Ratio, and MGF Order (`≤_mgf`) -/

section LaplaceAndMgfOrderSection

/-- Laplace transform order on nonnegative-support Borel measures on `ℝ`: `μ ≤_Lt ν` holds iff
both `μ` and `ν` are supported on `[0, ∞)` and `L_ν(s) ≤ L_μ(s)` for all `s > 0`, where
`L_μ(s) = mgf id μ (-s) = ∫ x, exp (-s * x) ∂μ`. -/
def LaplaceOrder (μ ν : Measure ℝ) : Prop :=
  μ (Iio 0) = 0 ∧ ν (Iio 0) = 0 ∧ ∀ s : ℝ, 0 < s → mgf id ν (-s) ≤ mgf id μ (-s)

/-- Definitional unfolding of `LaplaceOrder`. -/
theorem laplaceOrder_def (μ ν : Measure ℝ) :
    LaplaceOrder μ ν =
      (μ (Iio 0) = 0 ∧ ν (Iio 0) = 0 ∧ ∀ s : ℝ, 0 < s → mgf id ν (-s) ≤ mgf id μ (-s)) := by
  rfl

/-- Characterization of `LaplaceOrder`. -/
@[simp, grind =]
theorem laplaceOrder_iff {μ ν : Measure ℝ} :
    LaplaceOrder μ ν ↔
      μ (Iio 0) = 0 ∧ ν (Iio 0) = 0 ∧ ∀ s : ℝ, 0 < s → mgf id ν (-s) ≤ mgf id μ (-s) := by
  rfl

/-- Left support projection of `LaplaceOrder`. -/
theorem LaplaceOrder.measure_Iio_zero_left {μ ν : Measure ℝ} (h : LaplaceOrder μ ν) :
    μ (Iio 0) = 0 := (laplaceOrder_iff.mp h).1

/-- Right support projection of `LaplaceOrder`. -/
theorem LaplaceOrder.measure_Iio_zero_right {μ ν : Measure ℝ} (h : LaplaceOrder μ ν) :
    ν (Iio 0) = 0 := (laplaceOrder_iff.mp h).2.1

/-- Pointwise Laplace-transform inequality projection of `LaplaceOrder`. -/
theorem LaplaceOrder.mgf_neg_le {μ ν : Measure ℝ} (h : LaplaceOrder μ ν) {s : ℝ} (hs : 0 < s) :
    mgf id ν (-s) ≤ mgf id μ (-s) := (laplaceOrder_iff.mp h).2.2 s hs

/-- A real probability measure `μ` dominates `Measure.dirac 0` in the Laplace transform order if and
only if `μ` is supported on `[0, ∞)`. -/
theorem laplaceOrder_dirac_zero_iff {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    LaplaceOrder (Measure.dirac 0) μ ↔ μ (Iio 0) = 0 := by
  rw [laplaceOrder_iff]
  constructor
  · exact fun h ↦ h.2.1
  · intro hμ0
    refine ⟨by simp [Measure.dirac_apply'], hμ0, fun s hs ↦ ?_⟩
    simp only [mgf, id_eq, integral_dirac, mul_zero, Real.exp_zero]
    have hint : Integrable (fun x : ℝ ↦ Real.exp (-s * x)) μ := by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
      filter_upwards [ae_nonneg_of_Iio_zero hμ0] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith
    have hle : ∫ x, Real.exp (-s * x) ∂μ ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ := by
      refine integral_mono_ae hint (integrable_const (1 : ℝ)) ?_
      filter_upwards [ae_nonneg_of_Iio_zero hμ0] with x hx
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    simpa [integral_const, probReal_univ] using hle

/-- Bridge between `TauCeti.laplaceTransform` on `ℝ≥0` and `ProbabilityTheory.mgf id μ (-s)` for
a Borel measure `μ` on `ℝ` supported on `[0, ∞)`. -/
theorem laplaceTransform_map_toNNReal_eq_mgf {μ : Measure ℝ} (hμ0 : μ (Iio 0) = 0) (s : ℝ) :
    TauCeti.laplaceTransform (μ.map Real.toNNReal) s = mgf id μ (-s) := by
  rw [TauCeti.laplaceTransform_apply, mgf]
  have hmeas : AEStronglyMeasurable (fun x : ℝ≥0 ↦ Real.exp (-(s * (x : ℝ))))
      (μ.map Real.toNNReal) :=
    (Real.continuous_exp.comp
      (continuous_const.mul continuous_subtype_val).neg).aestronglyMeasurable
  rw [integral_map continuous_real_toNNReal.measurable.aemeasurable hmeas]
  refine integral_congr_ae ?_
  filter_upwards [ae_nonneg_of_Iio_zero hμ0] with x hx
  simp [Real.coe_toNNReal x hx, neg_mul]

/-- `LaplaceOrder μ ν` expressed directly via `TauCeti.laplaceTransform` on `ℝ≥0`. -/
theorem laplaceOrder_iff_tauCeti_laplaceTransform {μ ν : Measure ℝ}
    (hμ0 : μ (Iio 0) = 0) (hν0 : ν (Iio 0) = 0) :
    LaplaceOrder μ ν ↔
      ∀ s : ℝ, 0 < s →
        TauCeti.laplaceTransform (ν.map Real.toNNReal) s ≤
          TauCeti.laplaceTransform (μ.map Real.toNNReal) s := by
  simp only [laplaceOrder_iff, hμ0, hν0, true_and,
    laplaceTransform_map_toNNReal_eq_mgf hμ0, laplaceTransform_map_toNNReal_eq_mgf hν0]

/-- Laplace-transform ratio `φ_{μ,ν}(s) = L_ν(s) / L_μ(s) = mgf id ν (-s) / mgf id μ (-s)`. -/
noncomputable def laplaceRatio (μ ν : Measure ℝ) (s : ℝ) : ℝ :=
  mgf id ν (-s) / mgf id μ (-s)

/-- Definitional unfolding of `laplaceRatio`. -/
theorem laplaceRatio_def (μ ν : Measure ℝ) :
    laplaceRatio μ ν = fun s : ℝ ↦ mgf id ν (-s) / mgf id μ (-s) := by
  rfl

/-- Pointwise evaluation of `laplaceRatio`. -/
@[simp, grind =]
theorem laplaceRatio_apply (μ ν : Measure ℝ) (s : ℝ) :
    laplaceRatio μ ν s = mgf id ν (-s) / mgf id μ (-s) := by
  rfl

/-- Moment generating function order on nonpositive-support Borel measures on `ℝ`: `μ ≤_mgf ν`
iff both `μ` and `ν` are supported on `(-∞, 0]` and `mgf id μ s ≤ mgf id ν s` for all `s > 0`. -/
def MgfOrder (μ ν : Measure ℝ) : Prop :=
  μ (Ioi 0) = 0 ∧ ν (Ioi 0) = 0 ∧ ∀ s : ℝ, 0 < s → mgf id μ s ≤ mgf id ν s

/-- Definitional unfolding of `MgfOrder`. -/
theorem mgfOrder_def (μ ν : Measure ℝ) :
    MgfOrder μ ν =
      (μ (Ioi 0) = 0 ∧ ν (Ioi 0) = 0 ∧ ∀ s : ℝ, 0 < s → mgf id μ s ≤ mgf id ν s) := by
  rfl

/-- Characterization of `MgfOrder`. -/
@[simp, grind =]
theorem mgfOrder_iff {μ ν : Measure ℝ} :
    MgfOrder μ ν ↔
      μ (Ioi 0) = 0 ∧ ν (Ioi 0) = 0 ∧ ∀ s : ℝ, 0 < s → mgf id μ s ≤ mgf id ν s := by
  rfl

/-- Left support projection of `MgfOrder`. -/
theorem MgfOrder.measure_Ioi_zero_left {μ ν : Measure ℝ} (h : MgfOrder μ ν) :
    μ (Ioi 0) = 0 := (mgfOrder_iff.mp h).1

/-- Right support projection of `MgfOrder`. -/
theorem MgfOrder.measure_Ioi_zero_right {μ ν : Measure ℝ} (h : MgfOrder μ ν) :
    ν (Ioi 0) = 0 := (mgfOrder_iff.mp h).2.1

/-- Pointwise MGF inequality projection of `MgfOrder`. -/
theorem MgfOrder.mgf_le {μ ν : Measure ℝ} (h : MgfOrder μ ν) {s : ℝ} (hs : 0 < s) :
    mgf id μ s ≤ mgf id ν s := (mgfOrder_iff.mp h).2.2 s hs

private lemma map_neg_Iio_zero (μ : Measure ℝ) : (μ.map Neg.neg) (Iio 0) = μ (Ioi 0) := by
  rw [Measure.map_apply measurable_neg measurableSet_Iio]
  congr 1
  ext x
  simp

private lemma mgf_id_map_neg (μ : Measure ℝ) (s : ℝ) :
    mgf id (μ.map Neg.neg) (-s) = mgf id μ s := by
  rw [mgf, mgf]
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-s * id x)) (μ.map Neg.neg) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  rw [integral_map measurable_neg.aemeasurable hmeas]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [mul_neg, neg_mul]

/-- The moment generating function order `μ ≤_mgf ν` is equivalent to the reversed Laplace
transform order `ν.map (-·) ≤_Lt μ.map (-·)`. -/
theorem mgfOrder_iff_laplaceOrder_neg {μ ν : Measure ℝ} :
    MgfOrder μ ν ↔ LaplaceOrder (ν.map Neg.neg) (μ.map Neg.neg) := by
  simp only [mgfOrder_iff, laplaceOrder_iff, map_neg_Iio_zero, mgf_id_map_neg]
  tauto

/-- Random-variable duality between the moment generating function order and the Laplace transform
order: `X ≤_mgf Y` iff `-Y ≤_Lt -X`. -/
theorem mgfOrder_map_iff_laplaceOrder_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    MgfOrder (P.map X) (P.map Y) ↔ LaplaceOrder (P.map (-Y)) (P.map (-X)) := by
  rw [mgfOrder_iff_laplaceOrder_neg,
    AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hX,
    AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hY]
  rfl

end LaplaceAndMgfOrderSection

/-! ### Constant Random Variables (Dirac Masses) and Exponential Witnesses -/

section ConstantAndWitnesses

/-- Usual stochastic order on constant random variables coincides with `≤` on `ℝ`. -/
theorem stochOrderLe_dirac_iff {a b : ℝ} :
    StochOrderLe (Measure.dirac a) (Measure.dirac b) ↔ a ≤ b := by
  rw [stochOrderLe_iff]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have h1 := h b
    rw [survivalFun_dirac, survivalFun_dirac, ite_eq_left hlt, ite_eq_right (lt_irrefl b)] at h1
    linarith
  · intro hab t
    rw [survivalFun_dirac, survivalFun_dirac]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hab) h2
    · norm_num
    · exact le_rfl

/-- Hazard rate order on constant random variables coincides with `≤` on `ℝ`. -/
theorem hazardRateOrder_dirac_iff {a b : ℝ} :
    HazardRateOrder (Measure.dirac a) (Measure.dirac b) ↔ a ≤ b := by
  constructor
  · intro h
    exact stochOrderLe_dirac_iff.mp h.stochOrderLe
  · intro hab
    rw [hazardRateOrder_iff]
    intro s t hst
    rw [survivalFun_dirac, survivalFun_dirac, survivalFun_dirac, survivalFun_dirac]
    split_ifs <;> (try simp only [not_lt] at *) <;> linarith

private lemma dirac_Iio_zero_eq_zero_iff (c : ℝ) :
    Measure.dirac c (Iio 0) = 0 ↔ 0 ≤ c := by
  rw [Measure.dirac_apply' c measurableSet_Iio]
  by_cases hc : c < 0
  · simp [hc, not_le.mpr hc]
  · simp [hc, le_of_not_gt hc]

/-- Moment order on nonnegative constant random variables coincides with `≤` on `[0, ∞)`. -/
theorem momentOrder_dirac_iff {a b : ℝ} :
    MomentOrder (Measure.dirac a) (Measure.dirac b) ↔ 0 ≤ a ∧ a ≤ b := by
  rw [momentOrder_iff, dirac_Iio_zero_eq_zero_iff a, dirac_Iio_zero_eq_zero_iff b]
  constructor
  · rintro ⟨ha, hb, hm⟩
    refine ⟨ha, ?_⟩
    have h1 := hm 1
    rw [lintegral_dirac' _ (by fun_prop), lintegral_dirac' _ (by fun_prop), pow_one, pow_one] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hb).mp h1
  · rintro ⟨ha, hab⟩
    refine ⟨ha, ha.trans hab, fun m ↦ ?_⟩
    rw [lintegral_dirac' _ (by fun_prop), lintegral_dirac' _ (by fun_prop)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha hab m)

/-- Laplace transform order on nonnegative constant random variables coincides with `≤` on
`[0, ∞)`. -/
theorem laplaceOrder_dirac_iff {a b : ℝ} :
    LaplaceOrder (Measure.dirac a) (Measure.dirac b) ↔ 0 ≤ a ∧ a ≤ b := by
  rw [laplaceOrder_iff, dirac_Iio_zero_eq_zero_iff a, dirac_Iio_zero_eq_zero_iff b]
  constructor
  · rintro ⟨ha, _, hL⟩
    refine ⟨ha, ?_⟩
    have h1 := hL 1 one_pos
    simp only [mgf, integral_dirac, id_eq, neg_mul, one_mul, Real.exp_le_exp, neg_le_neg_iff] at h1
    exact h1
  · rintro ⟨ha, hab⟩
    refine ⟨ha, ha.trans hab, fun s hs ↦ ?_⟩
    simp only [mgf, integral_dirac, id_eq, neg_mul, Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hab hs.le

private lemma dirac_Ioi_zero_eq_zero_iff (c : ℝ) :
    Measure.dirac c (Ioi 0) = 0 ↔ c ≤ 0 := by
  rw [Measure.dirac_apply' c measurableSet_Ioi]
  by_cases hc : 0 < c
  · simp [hc, not_le.mpr hc]
  · simp [hc, le_of_not_gt hc]

/-- Moment generating function order on nonpositive constant random variables coincides with `≤`
on `(-∞, 0]`. -/
theorem mgfOrder_dirac_iff {a b : ℝ} :
    MgfOrder (Measure.dirac a) (Measure.dirac b) ↔ a ≤ b ∧ b ≤ 0 := by
  rw [mgfOrder_iff, dirac_Ioi_zero_eq_zero_iff a, dirac_Ioi_zero_eq_zero_iff b]
  constructor
  · rintro ⟨_, hb, hM⟩
    have h1 := hM 1 one_pos
    simp only [mgf, integral_dirac, id_eq, one_mul, Real.exp_le_exp] at h1
    exact ⟨h1, hb⟩
  · rintro ⟨hab, hb⟩
    refine ⟨hab.trans hb, hb, fun s hs ↦ ?_⟩
    simp only [mgf, integral_dirac, id_eq, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left hab hs.le

/-- Convolution order on constant random variables coincides with `≤` on `ℝ`. -/
theorem isConvolutionDominated_dirac_iff {a b : ℝ} :
    IsConvolutionDominated (Measure.dirac a) (Measure.dirac b) ↔ a ≤ b := by
  constructor
  · intro h
    exact stochOrderLe_dirac_iff.mp
      (stochOrderLe_iff_isStochasticallyDominated.mpr h.isStochasticallyDominated)
  · intro hab
    have h := isConvolutionDominated_dirac_add (μ := Measure.dirac a) (c := b - a)
      (sub_nonneg.mpr hab)
    simpa [Measure.map_dirac, measurable_add_const, add_sub_cancel] using h

/-- Increasing convex order on constant random variables coincides with `≤` on `ℝ`. -/
theorem isIncreasingConvexOrder_dirac_iff {a b : ℝ} :
    IsIncreasingConvexOrder (Measure.dirac a) (Measure.dirac b) ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    exact not_isIncreasingConvexOrder_dirac_of_lt hlt h
  · exact isIncreasingConvexOrder_dirac_of_le

private lemma expMeasure_Iio_zero (r : ℝ) : expMeasure r (Iio 0) = 0 := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iio]
  refine setLIntegral_eq_zero measurableSet_Iio fun x hx ↦ ?_
  simp [exponentialPDF_eq, not_le.mpr (mem_Iio.mp hx)]

private lemma expMeasure_conv_mixture {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (h12 : r₂ ≤ r₁) :
    IsConvolutionDominated (expMeasure r₁) (expMeasure r₂) := by
  have hr₁ : 0 < r₁ := lt_of_lt_of_le hr₂ h12
  have : IsProbabilityMeasure (expMeasure r₁) := isProbabilityMeasure_expMeasure hr₁
  have : IsProbabilityMeasure (expMeasure r₂) := isProbabilityMeasure_expMeasure hr₂
  let p : ℝ := r₂ / r₁
  have hp0 : 0 ≤ p := div_nonneg hr₂.le hr₁.le
  have hp1 : p ≤ 1 := (div_le_one hr₁).mpr h12
  let η : Measure ℝ := ENNReal.ofReal p • Measure.dirac 0 +
    ENNReal.ofReal (1 - p) • expMeasure r₂
  have hη_prob : IsProbabilityMeasure η := by
    refine ⟨?_⟩
    simp only [η, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]
  have hη0 : η (Iio 0) = 0 := by
    simp only [η, add_apply, smul_apply, smul_eq_mul, expMeasure_Iio_zero, mul_zero, add_zero]
    simp
  refine isConvolutionDominated_iff.mpr ⟨η, hη_prob, hη0, ?_⟩
  have hconv0 : (expMeasure r₁ ∗ η) (Iio 0) = 0 := by
    rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Iio]
    have hsub : (fun q : ℝ × ℝ ↦ q.1 + q.2) ⁻¹' Iio 0 ⊆
        (Iio 0 ×ˢ univ) ∪ (univ ×ˢ Iio 0) := by
      intro q hq
      simp only [mem_preimage, mem_Iio, mem_union, mem_prod, mem_univ, and_true, true_and]
        at hq ⊢
      by_contra! hge
      linarith [hge.1, hge.2]
    exact measure_mono_null hsub <| measure_union_null
      (by simp [Measure.prod_prod, expMeasure_Iio_zero])
      (by simp [Measure.prod_prod, hη0])
  have hL_eq : ∀ s : ℝ, 0 ≤ s →
      TauCeti.laplaceTransform ((expMeasure r₂).map Real.toNNReal) s =
        TauCeti.laplaceTransform ((expMeasure r₁ ∗ η).map Real.toNNReal) s := by
    intro s hs
    rw [laplaceTransform_map_toNNReal_eq_mgf (expMeasure_Iio_zero r₂),
      laplaceTransform_map_toNNReal_eq_mgf hconv0]
    have hneg_lt₁ : -s < r₁ := by linarith
    have hneg_lt₂ : -s < r₂ := by linarith
    rw [TauCeti.Probability.mgf_id_expMeasure hr₂ hneg_lt₂]
    have hconv_mgf : mgf id (expMeasure r₁ ∗ η) (-s) =
        mgf id (expMeasure r₁) (-s) * mgf id η (-s) := by
      have hmeas : Measurable (fun x : ℝ ↦ Real.exp (-s * x)) :=
        Real.continuous_exp.measurable.comp (measurable_const_mul (-s))
      rw [mgf, Measure.conv]
      simp only [id_eq]
      rw [integral_map measurable_add.aemeasurable hmeas.aestronglyMeasurable]
      simp only [mul_add, Real.exp_add]
      rw [integral_prod_mul (f := fun x : ℝ ↦ Real.exp (-s * x))
        (g := fun y : ℝ ↦ Real.exp (-s * y))]
      rfl
    rw [hconv_mgf, TauCeti.Probability.mgf_id_expMeasure hr₁ hneg_lt₁]
    have hη_mgf : mgf id η (-s) = p + (1 - p) * (r₂ / (r₂ - (-s))) := by
      have hint_d0 : Integrable (fun y : ℝ ↦ Real.exp (-s * y)) (Measure.dirac 0) :=
        ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable,
          by simp [HasFiniteIntegral]⟩
      have hint_d : Integrable (fun y : ℝ ↦ Real.exp (-s * y))
          (ENNReal.ofReal p • Measure.dirac 0) :=
        hint_d0.smul_measure ENNReal.ofReal_ne_top
      have hint_e : Integrable (fun y : ℝ ↦ Real.exp (-s * y))
          (ENNReal.ofReal (1 - p) • expMeasure r₂) :=
        ((TauCeti.Probability.integrable_exp_mul_expMeasure_iff hr₂).mpr hneg_lt₂).smul_measure
          ENNReal.ofReal_ne_top
      rw [mgf]
      simp only [id_eq]
      dsimp only [η]
      rw [integral_add_measure hint_d hint_e, integral_smul_measure, integral_smul_measure]
      simp only [ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
        smul_eq_mul, integral_dirac, mul_zero, Real.exp_zero, mul_one]
      have hmgf2 := TauCeti.Probability.mgf_id_expMeasure hr₂ hneg_lt₂
      rw [mgf] at hmgf2
      simpa only [id_eq] using congrArg (fun z ↦ p + (1 - p) * z) hmgf2
    rw [hη_mgf]
    have hden₁ : r₁ + s ≠ 0 := by linarith
    have hden₂ : r₂ + s ≠ 0 := by linarith
    simp only [p, sub_neg_eq_add]
    field_simp [hr₁.ne', hden₁, hden₂]
    ring
  have hmap_eq : (expMeasure r₂).map Real.toNNReal = (expMeasure r₁ ∗ η).map Real.toNNReal := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun s hs ↦ ?_
    have h := hL_eq s hs
    simp only [TauCeti.laplaceTransform_apply] at h
    simpa only [← neg_mul] using h
  have hback : ∀ m : Measure ℝ, m (Iio 0) = 0 →
      (m.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = m := fun m hm0 ↦ by
    rw [Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable]
    have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[m] id := by
      filter_upwards [ae_nonneg_of_Iio_zero hm0] with x hx
      exact Real.coe_toNNReal x hx
    rw [Measure.map_congr hae, Measure.map_id]
  rw [← hback (expMeasure r₂) (expMeasure_Iio_zero r₂),
    ← hback (expMeasure r₁ ∗ η) hconv0, hmap_eq]

/-- Non-degenerate intended-domain witness: for rates `0 < r₂ ≤ r₁`, the continuous exponential
distributions `expMeasure r₁` and `expMeasure r₂` simultaneously satisfy all six stochastic orders
(`≤_st`, `≤_hr`, `≤_m`, `≤_Lt`, `≤_conv`, `≤_icx`). -/
theorem expMeasure_satisfies_all_six_orders {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (h12 : r₂ ≤ r₁) :
    StochOrderLe (expMeasure r₁) (expMeasure r₂) ∧
      HazardRateOrder (expMeasure r₁) (expMeasure r₂) ∧
      MomentOrder (expMeasure r₁) (expMeasure r₂) ∧
      LaplaceOrder (expMeasure r₁) (expMeasure r₂) ∧
      IsConvolutionDominated (expMeasure r₁) (expMeasure r₂) ∧
      IsIncreasingConvexOrder (expMeasure r₁) (expMeasure r₂) := by
  have hr₁ : 0 < r₁ := lt_of_lt_of_le hr₂ h12
  have : IsProbabilityMeasure (expMeasure r₁) := isProbabilityMeasure_expMeasure hr₁
  have : IsProbabilityMeasure (expMeasure r₂) := isProbabilityMeasure_expMeasure hr₂
  have hst : StochOrderLe (expMeasure r₁) (expMeasure r₂) :=
    (stochOrderLe_expMeasure_iff hr₁ hr₂).mpr h12
  have hhr : HazardRateOrder (expMeasure r₁) (expMeasure r₂) := by
    rw [hazardRateOrder_iff]
    intro s t hst_le
    rcases le_or_gt 0 s with hs | hs
    · exact (hazardRateLe_iff.mp ((hazardRateLe_expMeasure_iff hr₁ hr₂).mpr h12)) hs hst_le
    · have hS1 : survivalFun (expMeasure r₁) s = 1 :=
        survivalFun_eq_one_of_measure_Iic_eq_zero
          (measure_mono_null (fun _ hx ↦ lt_of_le_of_lt hx hs) (expMeasure_Iio_zero r₁))
      have hS2 : survivalFun (expMeasure r₂) s = 1 :=
        survivalFun_eq_one_of_measure_Iic_eq_zero
          (measure_mono_null (fun _ hx ↦ lt_of_le_of_lt hx hs) (expMeasure_Iio_zero r₂))
      rw [hS1, hS2, mul_one, one_mul]
      exact (stochOrderLe_iff.mp hst) t
  have hm : MomentOrder (expMeasure r₁) (expMeasure r₂) := by
    rw [momentOrder_iff_integral_pow_le (expMeasure_Iio_zero r₁) (expMeasure_Iio_zero r₂)
      (TauCeti.Probability.integrable_pow_expMeasure hr₁)
      (TauCeti.Probability.integrable_pow_expMeasure hr₂)]
    intro m
    rw [TauCeti.Probability.integral_pow_expMeasure hr₁,
      TauCeti.Probability.integral_pow_expMeasure hr₂]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hr₂ m)
      (pow_le_pow_left₀ hr₂.le h12 m)
  have hLt : LaplaceOrder (expMeasure r₁) (expMeasure r₂) := by
    refine laplaceOrder_iff.mpr ⟨expMeasure_Iio_zero r₁, expMeasure_Iio_zero r₂, fun s hs ↦ ?_⟩
    rw [TauCeti.Probability.mgf_id_expMeasure hr₁ (by linarith),
      TauCeti.Probability.mgf_id_expMeasure hr₂ (by linarith)]
    simp only [sub_neg_eq_add]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hconv : IsConvolutionDominated (expMeasure r₁) (expMeasure r₂) :=
    expMeasure_conv_mixture hr₂ h12
  have hicx : IsIncreasingConvexOrder (expMeasure r₁) (expMeasure r₂) := by
    refine (stochOrderLe_iff_isStochasticallyDominated.mp hst).isIncreasingConvexOrder ?_ ?_
    · refine hasFiniteFirstMoment_iff.mpr ⟨inferInstance, ?_⟩
      change Integrable (fun x : ℝ ↦ x) (expMeasure r₁)
      simpa [pow_one] using TauCeti.Probability.integrable_pow_expMeasure (n := 1) hr₁
    · refine hasFiniteFirstMoment_iff.mpr ⟨inferInstance, ?_⟩
      change Integrable (fun x : ℝ ↦ x) (expMeasure r₂)
      simpa [pow_one] using TauCeti.Probability.integrable_pow_expMeasure (n := 1) hr₂
  exact ⟨hst, hhr, hm, hLt, hconv, hicx⟩

end ConstantAndWitnesses

/-! ### Starshaped Order (`≤_ss`) -/

section StarshapedOrderSection

/-- A function `g : ℝ → ℝ` is nonnegative starshaped on `[0, ∞)` if `g x ≥ 0` for all `x ≥ 0` and
`g (a * x) ≤ a * g x` for all `x ≥ 0` and `a ∈ [0, 1]`. Equivalently, `g 0 = 0`, `g ≥ 0` on
`[0, ∞)`, and `x ↦ g x / x` is nondecreasing on `(0, ∞)`. -/
def IsStarshapedOnIci (g : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 ≤ x → 0 ≤ g x) ∧ ∀ ⦃x a : ℝ⦄, 0 ≤ x → 0 ≤ a → a ≤ 1 → g (a * x) ≤ a * g x

/-- Definitional unfolding of `IsStarshapedOnIci`. -/
theorem isStarshapedOnIci_def (g : ℝ → ℝ) :
    IsStarshapedOnIci g =
      ((∀ x : ℝ, 0 ≤ x → 0 ≤ g x) ∧
        ∀ ⦃x a : ℝ⦄, 0 ≤ x → 0 ≤ a → a ≤ 1 → g (a * x) ≤ a * g x) := by
  rfl

/-- Characterization of `IsStarshapedOnIci`. -/
@[simp, grind =]
theorem isStarshapedOnIci_iff {g : ℝ → ℝ} :
    IsStarshapedOnIci g ↔
      (∀ x : ℝ, 0 ≤ x → 0 ≤ g x) ∧
        ∀ ⦃x a : ℝ⦄, 0 ≤ x → 0 ≤ a → a ≤ 1 → g (a * x) ≤ a * g x := by
  rfl

/-- Any nonnegative starshaped function on `[0, ∞)` vanishes at `0`. -/
theorem IsStarshapedOnIci.map_zero {g : ℝ → ℝ} (hg : IsStarshapedOnIci g) : g 0 = 0 := by
  have hle : g 0 ≤ 0 := by
    have h := hg.2 le_rfl le_rfl zero_le_one
    simpa using h
  exact le_antisymm hle (hg.1 0 le_rfl)

/-- Nonnegativity on `[0, ∞)` of a starshaped function. -/
theorem IsStarshapedOnIci.nonneg {g : ℝ → ℝ} (hg : IsStarshapedOnIci g) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ g x :=
  hg.1 x hx

/-- For a nonnegative starshaped function `g` on `[0, ∞)`, the slope `x ↦ g x / x` is monotone
nondecreasing on `(0, ∞)`. -/
theorem IsStarshapedOnIci.monotoneOn_div {g : ℝ → ℝ} (hg : IsStarshapedOnIci g) :
    MonotoneOn (fun x : ℝ ↦ g x / x) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have ha0 : 0 ≤ x / y := div_nonneg hx'.le hy'.le
  have ha1 : x / y ≤ 1 := (div_le_one hy').mpr hxy
  have hstar := hg.2 hy'.le ha0 ha1
  rw [div_mul_cancel₀ _ hy'.ne'] at hstar
  rw [div_le_div_iff₀ hx' hy']
  have hmul := mul_le_mul_of_nonneg_right hstar hy'.le
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hy'.ne'] at hmul
  linarith

/-- Any nonnegative starshaped function on `[0, ∞)` is monotone nondecreasing on `[0, ∞)`. -/
theorem IsStarshapedOnIci.monotoneOn_Ici {g : ℝ → ℝ} (hg : IsStarshapedOnIci g) :
    MonotoneOn g (Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [hg.map_zero]
    exact hg.nonneg hy
  · have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    have hdiv := hg.monotoneOn_div hx_pos hy_pos hxy
    calc g x = x * (g x / x) := by field_simp [hx_pos.ne']
      _ ≤ y * (g y / y) :=
          mul_le_mul hxy hdiv (div_nonneg (hg.nonneg hx_pos.le) hx_pos.le) hy_pos.le
      _ = g y := by field_simp [hy_pos.ne']

/-- Slope-monotonicity equivalence for `IsStarshapedOnIci`. -/
theorem isStarshapedOnIci_iff_monotoneOn_div {g : ℝ → ℝ} :
    IsStarshapedOnIci g ↔
      g 0 = 0 ∧ (∀ x : ℝ, 0 ≤ x → 0 ≤ g x) ∧ MonotoneOn (fun x : ℝ ↦ g x / x) (Ioi 0) := by
  constructor
  · intro hg
    exact ⟨hg.map_zero, hg.1, hg.monotoneOn_div⟩
  · rintro ⟨hg0, hnn, hmono⟩
    refine ⟨hnn, fun x a hx ha ha1 ↦ ?_⟩
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp [hg0]
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp [hg0]
      · have hax_pos : 0 < a * x := mul_pos ha_pos hx_pos
        have hax_le : a * x ≤ x := by nlinarith
        have hdiv := hmono hax_pos hx_pos hax_le
        have hmul := mul_le_mul_of_nonneg_left hdiv hax_pos.le
        rw [mul_div_cancel₀ _ hax_pos.ne'] at hmul
        have hEq : a * x * (g x / x) = a * g x := by field_simp [hx_pos.ne']
        linarith

/-- The identity function `id : ℝ → ℝ` is starshaped on `[0, ∞)`. -/
theorem isStarshapedOnIci_id : IsStarshapedOnIci (fun x : ℝ ↦ x) :=
  ⟨fun _ hx ↦ hx, fun _ _ _ _ _ ↦ le_rfl⟩

/-- For any threshold `c ≥ 0`, the truncated identity `t ↦ if c ≤ t then t else 0` is
nonnegative starshaped on `[0, ∞)`. -/
theorem isStarshapedOnIci_ite_Ici {c : ℝ} :
    IsStarshapedOnIci (fun t : ℝ ↦ if c ≤ t then t else 0) := by
  refine ⟨fun x hx ↦ ?_, fun x a hx ha ha1 ↦ ?_⟩
  · dsimp only
    split_ifs <;> linarith
  · dsimp only
    by_cases hax : c ≤ a * x
    · have hx_ge : c ≤ x := le_trans hax (by nlinarith)
      simp [hax, hx_ge]
    · simp only [hax, ↓reduceIte]
      split_ifs <;> positivity

/-- Scaling the argument by any `z ≥ 0` preserves `IsStarshapedOnIci`. -/
theorem IsStarshapedOnIci.comp_mul_right {g : ℝ → ℝ} (hg : IsStarshapedOnIci g) {z : ℝ}
    (hz : 0 ≤ z) :
    IsStarshapedOnIci (fun x : ℝ ↦ g (x * z)) := by
  refine ⟨fun x hx ↦ hg.1 (x * z) (mul_nonneg hx hz), fun x a hx ha ha1 ↦ ?_⟩
  simpa only [mul_assoc] using hg.2 (mul_nonneg hx hz) ha ha1

/-- Starshaped order on nonnegative-support Borel measures on `ℝ`: `μ ≤_ss ν` holds iff both `μ`
and `ν` are supported on `[0, ∞)` and
`∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (g y) ∂ν` for every nonnegative starshaped
function `g` on `[0, ∞)`. -/
def StarshapedOrder (μ ν : Measure ℝ) : Prop :=
  μ (Iio 0) = 0 ∧ ν (Iio 0) = 0 ∧
    ∀ g : ℝ → ℝ, IsStarshapedOnIci g →
      ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (g y) ∂ν

/-- Definitional unfolding of `StarshapedOrder`. -/
theorem starshapedOrder_def (μ ν : Measure ℝ) :
    StarshapedOrder μ ν =
      (μ (Iio 0) = 0 ∧ ν (Iio 0) = 0 ∧
        ∀ g : ℝ → ℝ, IsStarshapedOnIci g →
          ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (g y) ∂ν) := by
  rfl

/-- Characterization of `StarshapedOrder`. -/
@[simp, grind =]
theorem starshapedOrder_iff {μ ν : Measure ℝ} :
    StarshapedOrder μ ν ↔
      μ (Iio 0) = 0 ∧ ν (Iio 0) = 0 ∧
        ∀ g : ℝ → ℝ, IsStarshapedOnIci g →
          ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (g y) ∂ν := by
  rfl

/-- Left support projection of `StarshapedOrder`. -/
theorem StarshapedOrder.measure_Iio_zero_left {μ ν : Measure ℝ} (h : StarshapedOrder μ ν) :
    μ (Iio 0) = 0 := (starshapedOrder_iff.mp h).1

/-- Right support projection of `StarshapedOrder`. -/
theorem StarshapedOrder.measure_Iio_zero_right {μ ν : Measure ℝ} (h : StarshapedOrder μ ν) :
    ν (Iio 0) = 0 := (starshapedOrder_iff.mp h).2.1

/-- Test-function inequality projection of `StarshapedOrder`. -/
theorem StarshapedOrder.lintegral_le {μ ν : Measure ℝ} (h : StarshapedOrder μ ν)
    {g : ℝ → ℝ} (hg : IsStarshapedOnIci g) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (g y) ∂ν :=
  (starshapedOrder_iff.mp h).2.2 g hg

/-- Bochner expectation form of `StarshapedOrder`: if `μ ≤_ss ν` and `g` is starshaped on `[0, ∞)`
and integrable under both `μ` and `ν`, then `∫ x, g x ∂μ ≤ ∫ y, g y ∂ν`. -/
theorem StarshapedOrder.integral_le {μ ν : Measure ℝ} (h : StarshapedOrder μ ν)
    {g : ℝ → ℝ} (hg : IsStarshapedOnIci g) (hμ_int : Integrable g μ) (hν_int : Integrable g ν) :
    ∫ x, g x ∂μ ≤ ∫ y, g y ∂ν := by
  have hμ_ae : ∀ᵐ x ∂μ, 0 ≤ g x :=
    (ae_nonneg_of_Iio_zero h.measure_Iio_zero_left).mono fun _ hx ↦ hg.nonneg hx
  have hν_ae : ∀ᵐ y ∂ν, 0 ≤ g y :=
    (ae_nonneg_of_Iio_zero h.measure_Iio_zero_right).mono fun _ hy ↦ hg.nonneg hy
  have h1 := ofReal_integral_eq_lintegral_ofReal hμ_int hμ_ae
  have h2 := ofReal_integral_eq_lintegral_ofReal hν_int hν_ae
  have hle := h.lintegral_le hg
  rw [← h1, ← h2] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hν_ae)).mp hle

/-- Usual stochastic dominance on nonnegative probability laws implies `StarshapedOrder`. -/
theorem starshapedOrder_of_stochOrderLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : μ (Iio 0) = 0) (hν0 : ν (Iio 0) = 0) (hst : StochOrderLe μ ν) :
    StarshapedOrder μ ν := by
  refine ⟨hμ0, hν0, fun g hg ↦ ?_⟩
  let g0 : ℝ → ℝ := fun x ↦ if 0 ≤ x then g x else 0
  have hg0_mono : Monotone g0 := by
    intro x y hxy
    dsimp only [g0]
    by_cases hx : 0 ≤ x
    · have hy : 0 ≤ y := hx.trans hxy
      simp only [hx, hy, ↓reduceIte]
      exact hg.monotoneOn_Ici hx hy hxy
    · simp only [hx, ↓reduceIte]
      split_ifs with hy
      · exact hg.nonneg hy
      · exact le_rfl
  have hg0_nn : ∀ x : ℝ, 0 ≤ g0 x := fun x ↦ by
    dsimp only [g0]
    split_ifs with hx
    · exact hg.nonneg hx
    · exact le_rfl
  have hμ_eq : ∫⁻ x, ENNReal.ofReal (g x) ∂μ = ∫⁻ x, ENNReal.ofReal (g0 x) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_nonneg_of_Iio_zero hμ0] with x hx
    simp [g0, hx]
  have hν_eq : ∫⁻ y, ENNReal.ofReal (g y) ∂ν = ∫⁻ y, ENNReal.ofReal (g0 y) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_nonneg_of_Iio_zero hν0] with y hy
    simp [g0, hy]
  rw [hμ_eq, hν_eq]
  obtain ⟨γ, hγ_coup, hγ_ae⟩ := stochOrderLe_iff_exists_isCoupling.mp hst
  have hmeas_g0 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (g0 x)) :=
    hg0_mono.measurable.ennreal_ofReal
  have h1 : ∫⁻ x, ENNReal.ofReal (g0 x) ∂μ =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g0 p.1) ∂γ := by
    rw [← hγ_coup.fst_eq, Measure.fst, lintegral_map hmeas_g0 measurable_fst]
  have h2 : ∫⁻ y, ENNReal.ofReal (g0 y) ∂ν =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g0 p.2) ∂γ := by
    rw [← hγ_coup.snd_eq, Measure.snd, lintegral_map hmeas_g0 measurable_snd]
  rw [h1, h2]
  exact lintegral_mono_ae (hγ_ae.mono fun p hp ↦ ENNReal.ofReal_le_ofReal (hg0_mono hp))

/-- Starshaped order on nonnegative constant random variables coincides with `≤` on `[0, ∞)`. -/
theorem starshapedOrder_dirac_iff {a b : ℝ} :
    StarshapedOrder (Measure.dirac a) (Measure.dirac b) ↔ 0 ≤ a ∧ a ≤ b := by
  rw [starshapedOrder_iff, dirac_Iio_zero_eq_zero_iff a, dirac_Iio_zero_eq_zero_iff b]
  constructor
  · rintro ⟨ha, hb, hss⟩
    refine ⟨ha, ?_⟩
    have hid := hss id isStarshapedOnIci_id
    rw [lintegral_dirac' _ measurable_id.ennreal_ofReal,
      lintegral_dirac' _ measurable_id.ennreal_ofReal] at hid
    exact (ENNReal.ofReal_le_ofReal_iff hb).mp hid
  · rintro ⟨ha, hab⟩
    have hb : 0 ≤ b := ha.trans hab
    have hst : StochOrderLe (Measure.dirac a) (Measure.dirac b) :=
      stochOrderLe_dirac_iff.mpr hab
    exact ⟨ha, hb, (starshapedOrder_of_stochOrderLe
        ((dirac_Iio_zero_eq_zero_iff a).mpr ha)
        ((dirac_Iio_zero_eq_zero_iff b).mpr hb) hst).2.2⟩

end StarshapedOrderSection

/-! ### Likelihood Ratio Order (`≤_lr`) -/

section LikelihoodRatioOrderSection

/-- General measure-theoretic likelihood ratio order on Borel measures on `ℝ`: `μ ≤_lr ν` iff
`μ B * ν A ≤ μ A * ν B` for all measurable sets `A, B ⊆ ℝ` with `∀ a ∈ A, ∀ b ∈ B, a ≤ b`.
On absolutely continuous distributions with continuous positive densities, this coincides with
`ProbabilityTheory.IsLikelihoodRatioDominated f g` and antitonicity of `f / g`. -/
def LikelihoodRatioOrder (μ ν : Measure ℝ) : Prop :=
  ∀ ⦃A B : Set ℝ⦄, MeasurableSet A → MeasurableSet B →
    (∀ a ∈ A, ∀ b ∈ B, a ≤ b) → μ B * ν A ≤ μ A * ν B

/-- Definitional unfolding of `LikelihoodRatioOrder`. -/
theorem likelihoodRatioOrder_def (μ ν : Measure ℝ) :
    LikelihoodRatioOrder μ ν =
      (∀ ⦃A B : Set ℝ⦄, MeasurableSet A → MeasurableSet B →
        (∀ a ∈ A, ∀ b ∈ B, a ≤ b) → μ B * ν A ≤ μ A * ν B) := by
  rfl

/-- Characterization of `LikelihoodRatioOrder`. -/
@[simp, grind =]
theorem likelihoodRatioOrder_iff {μ ν : Measure ℝ} :
    LikelihoodRatioOrder μ ν ↔
      ∀ ⦃A B : Set ℝ⦄, MeasurableSet A → MeasurableSet B →
        (∀ a ∈ A, ∀ b ∈ B, a ≤ b) → μ B * ν A ≤ μ A * ν B := by
  rfl

/-- `LikelihoodRatioOrder` implies full-line `HazardRateOrder` on Borel probability measures. -/
theorem LikelihoodRatioOrder.hazardRateOrder {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : LikelihoodRatioOrder μ ν) :
    HazardRateOrder μ ν := by
  rw [hazardRateOrder_iff]
  intro s t hst
  have hcross : μ (Ioi t) * ν (Ioc s t) ≤ μ (Ioc s t) * ν (Ioi t) :=
    h measurableSet_Ioc measurableSet_Ioi fun a ha b hb ↦ ha.2.trans (le_of_lt hb)
  have hsplit_μ : μ (Ioi s) = μ (Ioc s t) + μ (Ioi t) := by
    rw [← Ioc_union_Ioi_eq_Ioi hst, measure_union Ioc_disjoint_Ioi_same measurableSet_Ioi]
  have hsplit_ν : ν (Ioi s) = ν (Ioc s t) + ν (Ioi t) := by
    rw [← Ioc_union_Ioi_eq_Ioi hst, measure_union Ioc_disjoint_Ioi_same measurableSet_Ioi]
  have henn : μ (Ioi t) * ν (Ioi s) ≤ μ (Ioi s) * ν (Ioi t) := by
    calc μ (Ioi t) * ν (Ioi s)
        = μ (Ioi t) * (ν (Ioc s t) + ν (Ioi t)) := by rw [hsplit_ν]
      _ = μ (Ioi t) * ν (Ioc s t) + μ (Ioi t) * ν (Ioi t) := mul_add _ _ _
      _ ≤ μ (Ioc s t) * ν (Ioi t) + μ (Ioi t) * ν (Ioi t) := add_le_add hcross le_rfl
      _ = (μ (Ioc s t) + μ (Ioi t)) * ν (Ioi t) := (add_mul _ _ _).symm
      _ = μ (Ioi s) * ν (Ioi t) := by rw [hsplit_μ]
  rw [survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi,
    survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi,
    measureReal_def, measureReal_def, measureReal_def, measureReal_def,
    ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top ν _)) henn

/-- `LikelihoodRatioOrder` implies usual stochastic dominance `StochOrderLe`. -/
theorem LikelihoodRatioOrder.stochOrderLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : LikelihoodRatioOrder μ ν) :
    StochOrderLe μ ν :=
  h.hazardRateOrder.stochOrderLe

/-- Upstream bridge: `ProbabilityTheory.IsLikelihoodRatioDominated f g` implies
`LikelihoodRatioOrder` for the corresponding Lebesgue weighted measures. -/
theorem likelihoodRatioOrder_of_isLikelihoodRatioDominated {f g : ℝ → ℝ}
    (hlr : IsLikelihoodRatioDominated f g) (hf : Measurable f) (hg : Measurable g) :
    LikelihoodRatioOrder (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
  intro A B hA hB hAB
  have hf_enn : Measurable fun x ↦ ENNReal.ofReal (f x) := hf.ennreal_ofReal
  have hg_enn : Measurable fun x ↦ ENNReal.ofReal (g x) := hg.ennreal_ofReal
  rw [withDensity_apply _ hB, withDensity_apply _ hA,
    withDensity_apply _ hA, withDensity_apply _ hB]
  calc (∫⁻ y in B, ENNReal.ofReal (f y)) * ∫⁻ x in A, ENNReal.ofReal (g x)
      = ∫⁻ x in A, (∫⁻ y in B, ENNReal.ofReal (f y)) * ENNReal.ofReal (g x) :=
          (lintegral_const_mul _ hg_enn).symm
    _ = ∫⁻ x in A, ∫⁻ y in B, ENNReal.ofReal (f y) * ENNReal.ofReal (g x) :=
          lintegral_congr fun _ ↦ (lintegral_mul_const _ hf_enn).symm
    _ ≤ ∫⁻ x in A, ∫⁻ y in B, ENNReal.ofReal (f x) * ENNReal.ofReal (g y) := by
          refine setLIntegral_mono' hA fun x hx ↦ setLIntegral_mono' hB fun y hy ↦ ?_
          rw [← ENNReal.ofReal_mul (hlr.nonneg_left y),
            ← ENNReal.ofReal_mul (hlr.nonneg_left x)]
          exact ENNReal.ofReal_le_ofReal (hlr.mul_le_mul (hAB x hx y hy))
    _ = ∫⁻ x in A, ENNReal.ofReal (f x) * ∫⁻ y in B, ENNReal.ofReal (g y) :=
          lintegral_congr fun _ ↦ lintegral_const_mul _ hg_enn
    _ = (∫⁻ x in A, ENNReal.ofReal (f x)) * ∫⁻ y in B, ENNReal.ofReal (g y) :=
          lintegral_mul_const _ hf_enn

private lemma tendsto_withDensity_Ioo_div_two_mul {h : ℝ → ℝ}
    (hh_meas : Measurable h) (hh_nn : ∀ x, 0 ≤ h x)
    [IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (h x))]
    {x : ℝ} (hh_cont : ContinuousAt h x) {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_lim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n ↦ (volume.withDensity fun u ↦ ENNReal.ofReal (h u)).real
        (Ioo (x - r n) (x + r n)) / (2 * r n))
      atTop (𝓝 (h x)) := by
  have hint : Integrable h volume := by
    refine (lintegral_ofReal_ne_top_iff_integrable hh_meas.aestronglyMeasurable
      (ae_of_all _ hh_nn)).mp ?_
    have hfin := measure_lt_top (volume.withDensity fun u ↦ ENNReal.ofReal (h u)) univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hfin
    exact hfin.ne
  have hreal_eq : ∀ n,
      (volume.withDensity fun u ↦ ENNReal.ofReal (h u)).real (Ioo (x - r n) (x + r n)) =
        ∫ u in Ioo (x - r n) (x + r n), h u := fun n ↦ by
    rw [measureReal_def, withDensity_apply _ measurableSet_Ioo,
      ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_of_all _ hh_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun u _ ↦ hh_nn u)]
  simp_rw [hreal_eq]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hh_cont (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr_lim δ hδ_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  have hrn_lt : r n < δ := by
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos n)] at this
    exact this
  have hvol : volume.real (Ioo (x - r n) (x + r n)) = 2 * r n := by
    rw [Real.volume_real_Ioo_of_le (by linarith [hr_pos n])]
    ring
  have h2r_pos : 0 < 2 * r n := by linarith [hr_pos n]
  have hconst_int : ∫ _ in Ioo (x - r n) (x + r n), h x = (2 * r n) * h x := by
    rw [setIntegral_const, hvol, smul_eq_mul]
  have hsub : (∫ u in Ioo (x - r n) (x + r n), h u) / (2 * r n) - h x =
      (∫ u in Ioo (x - r n) (x + r n), (h u - h x)) / (2 * r n) := by
    rw [integral_sub hint.integrableOn (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
      hconst_int, sub_div, mul_div_cancel_left₀ _ h2r_pos.ne']
  rw [Real.dist_eq, hsub, abs_div, abs_of_pos h2r_pos]
  have hbound : ‖∫ u in Ioo (x - r n) (x + r n), (h u - h x)‖ ≤ (2 * r n) * (ε / 2) := by
    calc ‖∫ u in Ioo (x - r n) (x + r n), (h u - h x)‖
        ≤ ∫ u in Ioo (x - r n) (x + r n), ‖h u - h x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioo (x - r n) (x + r n), (ε / 2) := by
          refine setIntegral_mono_on
            (hint.integrableOn.sub (integrableOn_const (hs := measure_Ioo_lt_top.ne))).norm
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun u hu ↦ ?_
          have hdu : dist u x < δ := by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [hu.1, hu.2]
          exact le_of_lt (hδ hdu)
      _ = (2 * r n) * (ε / 2) := by rw [setIntegral_const, hvol, smul_eq_mul]
  rw [← Real.norm_eq_abs]
  calc ‖∫ u in Ioo (x - r n) (x + r n), (h u - h x)‖ / (2 * r n)
      ≤ ((2 * r n) * (ε / 2)) / (2 * r n) := div_le_div_of_nonneg_right hbound h2r_pos.le
    _ = ε / 2 := mul_div_cancel_left₀ _ h2r_pos.ne'
    _ < ε := half_lt_self hε

/-- Converse bridge: if `LikelihoodRatioOrder` holds for finite Lebesgue weighted measures with
nonnegative densities `f, g` continuous at `x` and `y` (`x ≤ y`), then `f y * g x ≤ f x * g y`. -/
theorem mul_le_mul_of_likelihoodRatioOrder_withDensity {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    [IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))]
    [IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x))]
    (hlr : LikelihoodRatioOrder (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (g x)))
    {x y : ℝ} (hxy : x ≤ y) (hfx : ContinuousAt f x) (hfy : ContinuousAt f y)
    (hgx : ContinuousAt g x) (hgy : ContinuousAt g y) :
    f y * g x ≤ f x * g y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · set μ := volume.withDensity fun u ↦ ENNReal.ofReal (f u)
    set ν := volume.withDensity fun u ↦ ENNReal.ofReal (g u)
    set δ : ℝ := (y - x) / 3 with hδ_def
    have hδ : 0 < δ := by rw [hδ_def]; linarith
    let r : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 1)
    have hr_pos : ∀ n, 0 < r n := fun n ↦ div_pos hδ (by positivity)
    have hr_lim : Tendsto r atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [r, div_eq_mul_inv, mul_comm] using h1.const_mul δ
    have hlim_fy := tendsto_withDensity_Ioo_div_two_mul hf_meas hf_nn hfy hr_pos hr_lim
    have hlim_gx := tendsto_withDensity_Ioo_div_two_mul hg_meas hg_nn hgx hr_pos hr_lim
    have hlim_fx := tendsto_withDensity_Ioo_div_two_mul hf_meas hf_nn hfx hr_pos hr_lim
    have hlim_gy := tendsto_withDensity_Ioo_div_two_mul hg_meas hg_nn hgy hr_pos hr_lim
    refine le_of_tendsto_of_tendsto (hlim_fy.mul hlim_gx) (hlim_fx.mul hlim_gy)
      (Eventually.of_forall fun n ↦ ?_)
    have hr_le : r n ≤ δ := div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hAB : ∀ a ∈ Ioo (x - r n) (x + r n), ∀ b ∈ Ioo (y - r n) (y + r n), a ≤ b := by
      intro a ha b hb
      linarith [ha.2, hb.1, hδ_def]
    have hmul_enn := hlr measurableSet_Ioo measurableSet_Ioo hAB
    have hmul_real : μ.real (Ioo (y - r n) (y + r n)) * ν.real (Ioo (x - r n) (x + r n)) ≤
        μ.real (Ioo (x - r n) (x + r n)) * ν.real (Ioo (y - r n) (y + r n)) := by
      simp only [measureReal_def, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top ν _))
        hmul_enn
    have h2r_pos : 0 < 2 * r n := by linarith [hr_pos n]
    have hdiv := div_le_div_of_nonneg_right hmul_real (sq_nonneg (2 * r n))
    simpa only [sq, mul_div_mul_comm] using hdiv

/-- Exact equivalence between `LikelihoodRatioOrder` and `IsLikelihoodRatioDominated` for
finite Lebesgue weighted measures with continuous nonnegative densities. -/
theorem likelihoodRatioOrder_withDensity_iff_isLikelihoodRatioDominated {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    [IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))]
    [IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x))] :
    LikelihoodRatioOrder (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) ↔
      IsLikelihoodRatioDominated f g := by
  constructor
  · intro hlr
    refine isLikelihoodRatioDominated_iff.mpr ⟨hf_nn, hg_nn, fun x y hxy ↦ ?_⟩
    exact mul_le_mul_of_likelihoodRatioOrder_withDensity hf_cont.measurable hg_cont.measurable
      hf_nn hg_nn hlr hxy hf_cont.continuousAt hf_cont.continuousAt
      hg_cont.continuousAt hg_cont.continuousAt
  · intro hlr
    exact likelihoodRatioOrder_of_isLikelihoodRatioDominated hlr hf_cont.measurable
      hg_cont.measurable

/-- Exact equivalence between `LikelihoodRatioOrder` and antitonicity of the density ratio
`t ↦ f t / g t` (Definition 2.4(viii)) for continuous nonnegative densities with `0 < g t`. -/
theorem likelihoodRatioOrder_withDensity_iff_antitone_div {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_pos : ∀ x, 0 < g x)
    [IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))]
    [IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x))] :
    LikelihoodRatioOrder (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) ↔
      Antitone (fun t : ℝ ↦ f t / g t) := by
  rw [likelihoodRatioOrder_withDensity_iff_isLikelihoodRatioDominated hf_cont hg_cont hf_nn
      (fun x ↦ (hg_pos x).le), isLikelihoodRatioDominated_iff]
  constructor
  · rintro ⟨_, _, hmul⟩ x y hxy
    exact (div_le_div_iff₀ (hg_pos y) (hg_pos x)).mpr (hmul hxy)
  · intro hanti
    refine ⟨hf_nn, fun x ↦ (hg_pos x).le, fun x y hxy ↦ ?_⟩
    exact (div_le_div_iff₀ (hg_pos y) (hg_pos x)).mp (hanti hxy)

/-- Likelihood ratio order on constant random variables coincides with `≤` on `ℝ`. -/
theorem likelihoodRatioOrder_dirac_iff {a b : ℝ} :
    LikelihoodRatioOrder (Measure.dirac a) (Measure.dirac b) ↔ a ≤ b := by
  constructor
  · intro h
    exact stochOrderLe_dirac_iff.mp h.stochOrderLe
  · intro hab A B hA hB hAB
    rw [Measure.dirac_apply' a hB, Measure.dirac_apply' b hA,
      Measure.dirac_apply' a hA, Measure.dirac_apply' b hB]
    by_cases haB : a ∈ B
    · by_cases hbA : b ∈ A
      · have hba : b ≤ a := hAB b hbA a haB
        have heq : a = b := le_antisymm hab hba
        subst heq
        simp [haB, hbA]
      · simp [hbA]
    · simp [haB]

end LikelihoodRatioOrderSection

/-! ### Full-Line Mean Residual Life Order (`≤_mrl`) -/

section MrlOrderSection

/-- Integrated survival tail `I_μ(t) = ∫ u in Ioi t, (1 - F_μ(u)) du`. -/
noncomputable def mrlTailIntegral (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ u in Ioi t, survivalFun μ u

/-- Definitional unfolding of `mrlTailIntegral`. -/
theorem mrlTailIntegral_def (μ : Measure ℝ) (t : ℝ) :
    mrlTailIntegral μ t = ∫ u in Ioi t, survivalFun μ u := by
  rfl

/-- Ratio of integrated survival tails `g_{ratio}(t) = I_μ(t) / I_ν(t)` appearing in Lemma 2.6(v)
and Counterexamples 4.7–4.8. -/
noncomputable def mrlTailRatio (μ ν : Measure ℝ) (t : ℝ) : ℝ :=
  mrlTailIntegral μ t / mrlTailIntegral ν t

/-- Definitional unfolding of `mrlTailRatio`. -/
theorem mrlTailRatio_def (μ ν : Measure ℝ) (t : ℝ) :
    mrlTailRatio μ ν t = mrlTailIntegral μ t / mrlTailIntegral ν t := by
  rfl

/-- Full-line mean residual life order on Borel measures on `ℝ`: `μ ≤_mrl ν` holds iff at every
`t : ℝ` with `0 < survivalFun μ t`, one has `0 < survivalFun ν t` and
`meanResidualLife μ t ≤ meanResidualLife ν t`. -/
def MrlOrder (μ ν : Measure ℝ) : Prop :=
  ∀ t : ℝ, 0 < survivalFun μ t →
    0 < survivalFun ν t ∧ meanResidualLife μ t ≤ meanResidualLife ν t

/-- Definitional unfolding of `MrlOrder`. -/
theorem mrlOrder_def (μ ν : Measure ℝ) :
    MrlOrder μ ν =
      (∀ t : ℝ, 0 < survivalFun μ t →
        0 < survivalFun ν t ∧ meanResidualLife μ t ≤ meanResidualLife ν t) := by
  rfl

/-- Characterization of `MrlOrder`. -/
@[simp, grind =]
theorem mrlOrder_iff {μ ν : Measure ℝ} :
    MrlOrder μ ν ↔
      ∀ t : ℝ, 0 < survivalFun μ t →
        0 < survivalFun ν t ∧ meanResidualLife μ t ≤ meanResidualLife ν t := by
  rfl

/-- Full-line `MrlOrder` implies half-line `ProbabilityTheory.MrlOrderLe`. -/
theorem MrlOrder.mrlOrderLe {μ ν : Measure ℝ} (h : MrlOrder μ ν) :
    MrlOrderLe μ ν :=
  mrlOrderLe_iff.mpr fun t _ hμ ↦ h t hμ

/-- When both survival functions are strictly positive everywhere on `ℝ`, `MrlOrder μ ν` reduces to
pointwise `∀ t : ℝ, meanResidualLife μ t ≤ meanResidualLife ν t`. -/
theorem mrlOrder_iff_forall_le {μ ν : Measure ℝ}
    (hμ_pos : ∀ t : ℝ, 0 < survivalFun μ t) (hν_pos : ∀ t : ℝ, 0 < survivalFun ν t) :
    MrlOrder μ ν ↔ ∀ t : ℝ, meanResidualLife μ t ≤ meanResidualLife ν t := by
  simp only [mrlOrder_iff, hμ_pos, hν_pos, true_and, true_implies]

/-- Full-line `HazardRateOrder` implies full-line `MrlOrder` for integrable probability measures. -/
theorem mrlOrder_of_hazardRateOrder {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_int : Integrable id μ) (hν_int : Integrable id ν)
    (hhr : HazardRateOrder μ ν) :
    MrlOrder μ ν := by
  intro t hμt
  have hst := stochOrderLe_iff.mp hhr.stochOrderLe
  have hνt : 0 < survivalFun ν t := hμt.trans_le (hst t)
  refine ⟨hνt, ?_⟩
  rw [meanResidualLife_def, meanResidualLife_def, div_le_div_iff₀ hμt hνt,
    ← integral_mul_const, ← integral_mul_const]
  refine setIntegral_mono_on
    ((integrableOn_survivalFun_Ioi hμ_int t).mul_const _)
    ((integrableOn_survivalFun_Ioi hν_int t).mul_const _)
    measurableSet_Ioi fun u hu ↦ ?_
  have hle := (hazardRateOrder_iff.mp hhr) (le_of_lt hu)
  linarith

/-- Mean residual life order on constant random variables coincides with `≤` on `ℝ`. -/
theorem mrlOrder_dirac_iff {a b : ℝ} :
    MrlOrder (Measure.dirac a) (Measure.dirac b) ↔ a ≤ b := by
  have hmrl_dirac : ∀ (c t : ℝ), t < c → meanResidualLife (Measure.dirac c) t = c - t := by
    intro c t htc
    have hS : survivalFun (Measure.dirac c) t = 1 := by
      rw [survivalFun_dirac, ite_eq_left htc]
    have hzero : ∫ u in Ioi c, survivalFun (Measure.dirac c) u = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        rw [survivalFun_dirac, ite_eq_right (not_lt.mpr (le_of_lt (mem_Ioi.mp hu)))]
    have hsplit : ∫ u in Ioi t, survivalFun (Measure.dirac c) u =
        ∫ u in Ioc t c, survivalFun (Measure.dirac c) u := by
      rw [← Ioc_union_Ioi_eq_Ioi htc.le,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (integrableOn_survivalFun_Ioc _ t c)
          (integrableOn_survivalFun_Ioi (integrable_dirac (by simp)) c),
        hzero, add_zero]
    have hcongr : ∫ u in Ioc t c, survivalFun (Measure.dirac c) u = c - t := by
      rw [← setIntegral_congr_set Ioo_ae_eq_Ioc,
        setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
          rw [survivalFun_dirac, ite_eq_left hu.2],
        setIntegral_const, Real.volume_real_Ioo_of_le htc.le, smul_eq_mul, mul_one]
    rw [meanResidualLife_def, hS, div_one, hsplit, hcongr]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hmid : (a + b) / 2 < a := by linarith
    have hS_a : 0 < survivalFun (Measure.dirac a) ((a + b) / 2) := by
      rw [survivalFun_dirac, ite_eq_left hmid]; exact zero_lt_one
    have hS_b : 0 < survivalFun (Measure.dirac b) ((a + b) / 2) := (h _ hS_a).1
    rw [survivalFun_dirac, ite_eq_right (by linarith)] at hS_b
    exact lt_irrefl 0 hS_b
  · intro hab t hta
    have ht_lt_a : t < a := by
      by_contra hge
      rw [survivalFun_dirac, ite_eq_right hge] at hta
      exact lt_irrefl 0 hta
    have ht_lt_b : t < b := lt_of_lt_of_le ht_lt_a hab
    refine ⟨by rw [survivalFun_dirac, ite_eq_left ht_lt_b]; exact zero_lt_one, ?_⟩
    rw [hmrl_dirac a t ht_lt_a, hmrl_dirac b t ht_lt_b]
    linarith

/-- Non-degenerate intended-domain witness: for rates `0 < r₂ ≤ r₁`, the continuous exponential
distributions `expMeasure r₁` and `expMeasure r₂` simultaneously satisfy all nine nonnegative-law
stochastic orders (`≤_st`, `≤_hr`, `≤_m`, `≤_Lt`, `≤_conv`, `≤_icx`, `≤_ss`, `≤_lr`, `≤_mrl`). -/
theorem expMeasure_satisfies_all_nine_nonneg_orders {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (h12 : r₂ ≤ r₁) :
    StochOrderLe (expMeasure r₁) (expMeasure r₂) ∧
      HazardRateOrder (expMeasure r₁) (expMeasure r₂) ∧
      MomentOrder (expMeasure r₁) (expMeasure r₂) ∧
      LaplaceOrder (expMeasure r₁) (expMeasure r₂) ∧
      IsConvolutionDominated (expMeasure r₁) (expMeasure r₂) ∧
      IsIncreasingConvexOrder (expMeasure r₁) (expMeasure r₂) ∧
      StarshapedOrder (expMeasure r₁) (expMeasure r₂) ∧
      LikelihoodRatioOrder (expMeasure r₁) (expMeasure r₂) ∧
      MrlOrder (expMeasure r₁) (expMeasure r₂) := by
  have hr₁ : 0 < r₁ := lt_of_lt_of_le hr₂ h12
  have : IsProbabilityMeasure (expMeasure r₁) := isProbabilityMeasure_expMeasure hr₁
  have : IsProbabilityMeasure (expMeasure r₂) := isProbabilityMeasure_expMeasure hr₂
  obtain ⟨hst, hhr, hm, hLt, hconv, hicx⟩ := expMeasure_satisfies_all_six_orders hr₂ h12
  have hss : StarshapedOrder (expMeasure r₁) (expMeasure r₂) :=
    starshapedOrder_of_stochOrderLe (expMeasure_Iio_zero r₁) (expMeasure_Iio_zero r₂) hst
  have hlr : LikelihoodRatioOrder (expMeasure r₁) (expMeasure r₂) := by
    have hdom : IsLikelihoodRatioDominated (exponentialPDFReal r₁) (exponentialPDFReal r₂) :=
      (isLikelihoodRatioDominated_exponentialPDFReal_iff hr₁ hr₂).mpr h12
    exact likelihoodRatioOrder_of_isLikelihoodRatioDominated hdom
      (measurable_exponentialPDFReal r₁) (measurable_exponentialPDFReal r₂)
  have hint₁ : Integrable id (expMeasure r₁) :=
    (TauCeti.Probability.integrable_pow_expMeasure hr₁ 1).congr (ae_of_all _ fun x ↦ pow_one x)
  have hint₂ : Integrable id (expMeasure r₂) :=
    (TauCeti.Probability.integrable_pow_expMeasure hr₂ 1).congr (ae_of_all _ fun x ↦ pow_one x)
  have hmrl : MrlOrder (expMeasure r₁) (expMeasure r₂) :=
    mrlOrder_of_hazardRateOrder hint₁ hint₂ hhr
  exact ⟨hst, hhr, hm, hLt, hconv, hicx, hss, hlr, hmrl⟩

end MrlOrderSection

end Papers.arxiv_1904_02264
