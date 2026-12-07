module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "Some Results on the
   Additivity and Multiplication Order Preserving Properties of Stochastic Orders",
   arXiv:1904.02264 (v5), https://arxiv.org/abs/1904.02264, DOI:
   https://doi.org/10.3390/math10224362. Original paper copyright (c) 2019–2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1904_02264.Defs
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.LogLogistic.Basic

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import PaperLib.Statistics.Survival.LikelihoodRatio
import Papers.arxiv_1904_02264.Characterizations
import Papers.arxiv_1904_02264.UsualOrder

/-!
# Counterexamples for Hazard Rate and Likelihood Ratio Orders

Formalizes Section 4, Counterexamples 4.4–4.6 (and the multiplicative likelihood-ratio corollary)
from Mohsen Soltanifar, *Some Results on the Additivity and Multiplication Order Preserving
Properties of Stochastic Orders* (`arXiv:1904.02264v5`, *Mathematics* 2022, 10(22), 4362):

* **Counterexample 4.4** (`ManuscriptFile.tex:239-242`): `≤_hr` is not additive, witnessed by
  `X ~ Exp(5/2)`, `Y ~ Exp(3/2)`, and independent `Z ~ LogLogistic(scale = 1, shape = 3)`.
* **Counterexample 4.5** (`ManuscriptFile.tex:244-246`): `≤_hr` is not multiplicative, obtained
  by exponentiating Counterexample 4.4 via Theorem 2.5 (`Real.exp` and `Real.log`).
* **Counterexample 4.6** (`ManuscriptFile.tex:248-252`): `≤_lr` is neither additive nor
  multiplicative, witnessed by `X ~ N(0, 1)`, `Y ~ N(1, 1)`, and independent `Z ~ Cauchy(0, 1)`
  (and their exponentials via Theorem 2.5).

Mean residual life counterexamples (Counterexamples 4.7–4.8) are formalized in
`Papers.arxiv_1904_02264.MrlCounterexamples`.

All results are proved under standard Lean axioms.

## Source correspondence

Compiled source: `ManuscriptFile.tex` (`arXiv:1904.02264v5`):
* Section 4, Counterexample 4.4 (lines 239–242): `not_hazardRateOrder_add_of_indepFun`.
* Section 4, Counterexample 4.5 (lines 244–246): `not_hazardRateOrder_mul_of_indepFun`.
* Section 4, Counterexample 4.6 & line 252 (lines 248–252):
  `not_likelihoodRatioOrder_add_of_indepFun`, `not_likelihoodRatioOrder_mul_of_indepFun`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1904_02264

/-! ### Private Measure-Theoretic Helpers -/

private lemma survivalFun_eq_measureReal_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ] (t : ℝ) :
    survivalFun μ t = μ.real (Ioi t) := by
  rw [survivalFun_def, cdf_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

private lemma survivalFun_conv {μ η : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] (t : ℝ) :
    survivalFun (μ ∗ η) t = ∫ z, survivalFun μ (t - z) ∂η := by
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def, Measure.conv,
    Measure.map_apply measurable_add measurableSet_Ioi,
    Measure.prod_apply (measurable_add measurableSet_Ioi)]
  have hswap : ∫⁻ x, η (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Ioi t)) ∂μ =
      ∫⁻ z, μ (Ioi (t - z)) ∂η := by
    have hprod_eq :
        ∫⁻ x, η (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Ioi t)) ∂μ =
          (μ.prod η) ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Ioi t) :=
      (Measure.prod_apply (measurable_add measurableSet_Ioi)).symm
    rw [hprod_eq, Measure.prod_apply_symm (measurable_add measurableSet_Ioi)]
    refine lintegral_congr fun z ↦ ?_
    congr 1; ext x; simp [sub_lt_iff_lt_add]
  rw [hswap]
  have hmeas : Measurable (fun z : ℝ ↦ survivalFun μ (t - z)) :=
    ((antitone_survivalFun μ).measurable).comp (measurable_const.sub measurable_id)
  have hconv : ∀ z : ℝ, ENNReal.ofReal (survivalFun μ (t - z)) = μ (Ioi (t - z)) := by
    intro z
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z ↦ survivalFun_nonneg μ (t - z))
    hmeas.aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun z ↦ (hconv z).symm

private lemma survivalFun_expMeasure {r : ℝ} (hr : 0 < r) (x : ℝ) :
    survivalFun (expMeasure r) x = if x ≤ 0 then 1 else Real.exp (-r * x) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [survivalFun_eq_measureReal_Ioi, measureReal_Ioi_expMeasure hr x]
  split_ifs with h1 h2
  · have hx0 : x = 0 := le_antisymm h2 h1
    subst hx0; simp
  · rw [neg_mul]
  · rfl
  · linarith

private lemma hazardRateOrder_expMeasure {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hle : r₂ ≤ r₁) : HazardRateOrder (expMeasure r₁) (expMeasure r₂) := by
  have := isProbabilityMeasure_expMeasure hr₁
  have := isProbabilityMeasure_expMeasure hr₂
  rw [hazardRateOrder_iff]
  intro s t hst
  rw [survivalFun_expMeasure hr₁ s, survivalFun_expMeasure hr₁ t,
    survivalFun_expMeasure hr₂ s, survivalFun_expMeasure hr₂ t]
  split_ifs with ht hs hs
  · norm_num
  · linarith
  · have ht_pos : 0 < t := lt_of_not_ge ht
    simp only [one_mul, mul_one]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)

private lemma map_add_eq_conv_surv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hXZ : IndepFun X Z P) :
    P.map (X + Z) = P.map X ∗ P.map Z := by
  rw [Measure.conv, ← hXZ.map_prod_eq_prod_map_map hX hZ,
    AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable (hX.prodMk hZ)]
  rfl

private lemma map_mul_eq_prod_map_surv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hXZ : IndepFun X Z P) :
    P.map (X * Z) = ((P.map X).prod (P.map Z)).map (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
  rw [← hXZ.map_prod_eq_prod_map_map hX hZ,
    AEMeasurable.map_map_of_aemeasurable measurable_mul.aemeasurable (hX.prodMk hZ)]
  rfl

/-! ### Counterexamples 4.4 and 4.5: Hazard Rate Order (`≤_hr`) -/

section HazardRateCounterexamples

private lemma survivalFun_logLogistic_one_three {x : ℝ} (hx : 0 ≤ x) :
    survivalFun (logLogisticMeasure 1 3) x = (1 + x ^ (3 : ℕ))⁻¹ := by
  rw [survivalFun_def, one_sub_cdf_logLogisticMeasure zero_lt_one (by norm_num) hx, div_one]
  congr 2
  exact Real.rpow_natCast x 3

private lemma survivalFun_logLogistic_one_three_pos (x : ℝ) :
    0 < survivalFun (logLogisticMeasure 1 3) x := by
  by_cases hx : 0 ≤ x
  · rw [survivalFun_logLogistic_one_three hx]
    positivity
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [survivalFun_def, cdf_logLogisticMeasure_eq zero_lt_one (by norm_num),
      ite_eq_left hx', sub_zero]
    exact zero_lt_one

private lemma survivalFun_conv_exp_logLogistic_ge {r : ℝ} (hr : 0 < r) (t : ℝ) :
    survivalFun (logLogisticMeasure 1 3) t ≤
      survivalFun (expMeasure r ∗ logLogisticMeasure 1 3) t := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_logLogisticMeasure zero_lt_one (by norm_num : (0 : ℝ) < 3)
  rw [survivalFun_conv]
  have h1 : survivalFun (logLogisticMeasure 1 3) t =
      ∫ z, (Ioi t).indicator (fun _ ↦ (1 : ℝ)) z ∂logLogisticMeasure 1 3 := by
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
      survivalFun_eq_measureReal_Ioi]
  rw [h1]
  have hint1 : Integrable ((Ioi t).indicator (fun _ ↦ (1 : ℝ))) (logLogisticMeasure 1 3) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hint2 : Integrable (fun z ↦ survivalFun (expMeasure r) (t - z))
      (logLogisticMeasure 1 3) := by
    refine Integrable.of_bound
      (((antitone_survivalFun (expMeasure r)).measurable.comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable) 1 (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (survivalFun_nonneg _ _)]
    exact survivalFun_le_one _ _
  refine integral_mono hint1 hint2 fun z ↦ ?_
  by_cases hz : t < z
  · rw [Set.indicator_of_mem hz, survivalFun_expMeasure hr, ite_eq_left (by linarith)]
  · rw [Set.indicator_of_notMem hz]
    exact survivalFun_nonneg _ _

private lemma tendsto_survivalFun_conv_exp_logLogistic_div {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ survivalFun (expMeasure r ∗ logLogisticMeasure 1 3) t /
        survivalFun (logLogisticMeasure 1 3) t) atTop (𝓝 1) := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_logLogisticMeasure zero_lt_one (by norm_num : (0 : ℝ) < 3)
  set μZ := logLogisticMeasure 1 3
  have hupper : ∀ᶠ t : ℝ in atTop,
      survivalFun (expMeasure r ∗ μZ) t / survivalFun μZ t ≤
        (1 + t ^ (3 : ℕ)) / (1 + (t - √t) ^ (3 : ℕ)) +
          (1 + t ^ (3 : ℕ)) * Real.exp (-r * √t) := by
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with t ht
    have ht_pos : 0 < t := by linarith
    have hsqrt_le : √t ≤ t / 2 := by
      have h1 : (√t) ^ 2 ≤ (t / 2) ^ 2 := by
        rw [Real.sq_sqrt ht_pos.le]; nlinarith
      nlinarith [Real.sqrt_nonneg t]
    have hts_nn : 0 ≤ t - √t := by linarith
    have hconv_le : survivalFun (expMeasure r ∗ μZ) t ≤
        survivalFun μZ (t - √t) + Real.exp (-r * √t) := by
      rw [survivalFun_conv]
      have hint_lhs : Integrable (fun z ↦ survivalFun (expMeasure r) (t - z)) μZ := by
        refine Integrable.of_bound
          (((antitone_survivalFun (expMeasure r)).measurable.comp
            (measurable_const.sub measurable_id)).aestronglyMeasurable) 1 (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_of_nonneg (survivalFun_nonneg _ _)]
        exact survivalFun_le_one _ _
      have hint_rhs : Integrable (fun z : ℝ ↦
          (Ioi (t - √t)).indicator (fun _ ↦ (1 : ℝ)) z + Real.exp (-r * √t)) μZ :=
        ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).add (integrable_const _)
      have hpoint : ∀ z : ℝ, survivalFun (expMeasure r) (t - z) ≤
          (Ioi (t - √t)).indicator (fun _ ↦ (1 : ℝ)) z + Real.exp (-r * √t) := by
        intro z
        by_cases hz : t - √t < z
        · rw [Set.indicator_of_mem hz]
          linarith [survivalFun_le_one (expMeasure r) (t - z), Real.exp_pos (-r * √t)]
        · rw [Set.indicator_of_notMem hz, zero_add, survivalFun_expMeasure hr]
          have htz : √t ≤ t - z := by linarith [not_lt.mp hz]
          have htz_pos : 0 < t - z := lt_of_lt_of_le (Real.sqrt_pos.mpr ht_pos) htz
          rw [ite_eq_right htz_pos.not_ge]
          exact Real.exp_le_exp.mpr (by nlinarith)
      calc ∫ z, survivalFun (expMeasure r) (t - z) ∂μZ
          ≤ ∫ z, ((Ioi (t - √t)).indicator (fun _ ↦ (1 : ℝ)) z + Real.exp (-r * √t)) ∂μZ :=
            integral_mono hint_lhs hint_rhs hpoint
        _ = (∫ z, (Ioi (t - √t)).indicator (fun _ ↦ (1 : ℝ)) z ∂μZ) + Real.exp (-r * √t) := by
            rw [integral_add ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
              (integrable_const _), integral_const, probReal_univ, one_smul]
        _ = survivalFun μZ (t - √t) + Real.exp (-r * √t) := by
            rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
              survivalFun_eq_measureReal_Ioi]
    have hSZ_pos : 0 < survivalFun μZ t := survivalFun_logLogistic_one_three_pos t
    calc survivalFun (expMeasure r ∗ μZ) t / survivalFun μZ t
        ≤ (survivalFun μZ (t - √t) + Real.exp (-r * √t)) / survivalFun μZ t :=
          div_le_div_of_nonneg_right hconv_le hSZ_pos.le
      _ = survivalFun μZ (t - √t) / survivalFun μZ t + Real.exp (-r * √t) / survivalFun μZ t :=
          add_div _ _ _
      _ = (1 + t ^ (3 : ℕ)) / (1 + (t - √t) ^ (3 : ℕ)) +
            (1 + t ^ (3 : ℕ)) * Real.exp (-r * √t) := by
          rw [survivalFun_logLogistic_one_three ht_pos.le,
            survivalFun_logLogistic_one_three hts_nn, inv_div_inv, div_inv_eq_mul,
            mul_comm (Real.exp _)]
  have hlower : ∀ᶠ t : ℝ in atTop,
      (1 : ℝ) ≤ survivalFun (expMeasure r ∗ μZ) t / survivalFun μZ t :=
    Eventually.of_forall fun t ↦
      (one_le_div (survivalFun_logLogistic_one_three_pos t)).mpr
        (survivalFun_conv_exp_logLogistic_ge hr t)
  have hlim_poly : Tendsto (fun t : ℝ ↦ (1 + t ^ (3 : ℕ)) / (1 + (t - √t) ^ (3 : ℕ)))
      atTop (𝓝 1) := by
    have ht_inv : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hsqrt_inv : Tendsto (fun t : ℝ ↦ (√t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    have hnum : Tendsto (fun t : ℝ ↦ (t⁻¹) ^ (3 : ℕ) + 1) atTop (𝓝 ((0 : ℝ) ^ (3 : ℕ) + 1)) :=
      (ht_inv.pow 3).add tendsto_const_nhds
    have hden : Tendsto (fun t : ℝ ↦ (t⁻¹) ^ (3 : ℕ) + (1 - (√t)⁻¹) ^ (3 : ℕ))
        atTop (𝓝 ((0 : ℝ) ^ (3 : ℕ) + (1 - 0) ^ (3 : ℕ))) :=
      (ht_inv.pow 3).add ((tendsto_const_nhds.sub hsqrt_inv).pow 3)
    have hquot := hnum.div hden (by norm_num)
    have hval : ((0 : ℝ) ^ (3 : ℕ) + 1) / ((0 : ℝ) ^ (3 : ℕ) + (1 - 0) ^ (3 : ℕ)) = 1 := by
      norm_num
    rw [hval] at hquot
    refine hquot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [Pi.div_apply]
    have ht_ne : t ≠ 0 := ht.ne'
    have hsq : (√t) ^ 2 = t := Real.sq_sqrt ht.le
    have hsqrt_ne : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hsub : (t - √t) / t = 1 - (√t)⁻¹ := by
      rw [sub_div, div_self ht_ne]
      congr 1
      field_simp [hsqrt_ne, ht_ne]
      exact hsq
    have h1 : (1 + t ^ (3 : ℕ)) / t ^ (3 : ℕ) = (t⁻¹) ^ (3 : ℕ) + 1 := by
      rw [add_div, div_self (pow_ne_zero 3 ht_ne), one_div, inv_pow]
    have h2 : (1 + (t - √t) ^ (3 : ℕ)) / t ^ (3 : ℕ) =
        (t⁻¹) ^ (3 : ℕ) + (1 - (√t)⁻¹) ^ (3 : ℕ) := by
      rw [add_div, ← div_pow, hsub, one_div, inv_pow]
    rw [← h1, ← h2, div_div_div_cancel_right₀ (pow_ne_zero 3 ht_ne)]
  have hlim_exp : Tendsto (fun t : ℝ ↦ (1 + t ^ (3 : ℕ)) * Real.exp (-r * √t))
      atTop (𝓝 0) := by
    have hbase : Tendsto (fun u : ℝ ↦ u ^ 6 * Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6
    have hcomp : Tendsto (fun t : ℝ ↦ (r * √t) ^ 6 * Real.exp (-(r * √t))) atTop (𝓝 0) :=
      hbase.comp (Tendsto.const_mul_atTop hr Real.tendsto_sqrt_atTop)
    have hlim0 : Tendsto (fun t : ℝ ↦ Real.exp (-r * √t)) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Tendsto.const_mul_atTop hr Real.tendsto_sqrt_atTop)
      exact h.congr fun t ↦ by dsimp only [Function.comp_def]; rw [neg_mul]
    have hlim6 : Tendsto (fun t : ℝ ↦ t ^ (3 : ℕ) * Real.exp (-r * √t)) atTop (𝓝 0) := by
      have hscale : Tendsto (fun t : ℝ ↦ r⁻¹ ^ 6 * ((r * √t) ^ 6 * Real.exp (-(r * √t))))
          atTop (𝓝 (r⁻¹ ^ 6 * 0)) := hcomp.const_mul (r⁻¹ ^ 6)
      rw [mul_zero] at hscale
      refine hscale.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hsq : (√t) ^ 2 = t := Real.sq_sqrt ht
      have hr_ne : r ≠ 0 := hr.ne'
      have hpow6 : (√t) ^ 6 = t ^ (3 : ℕ) := by
        calc (√t) ^ 6 = ((√t) ^ 2) ^ 3 := by ring
          _ = t ^ (3 : ℕ) := by rw [hsq]
      rw [mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr_ne, one_pow, one_mul,
        hpow6, neg_mul]
    have hsum := hlim0.add hlim6
    rw [add_zero] at hsum
    exact hsum.congr fun t ↦ by ring
  have hlim_rhs : Tendsto (fun t : ℝ ↦ (1 + t ^ (3 : ℕ)) / (1 + (t - √t) ^ (3 : ℕ)) +
      (1 + t ^ (3 : ℕ)) * Real.exp (-r * √t)) atTop (𝓝 1) := by
    simpa [add_zero] using hlim_poly.add hlim_exp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs hlower hupper

/-- **Counterexample 4.4 (measure form)**: `Exp(5/2) ≤_hr Exp(3/2)`, yet convolving both with
`LogLogistic(scale = 1, shape = 3)` destroys the hazard rate order. -/
theorem not_hazardRateOrder_conv_exp_logLogistic :
    ¬ HazardRateOrder (expMeasure (5 / 2) ∗ logLogisticMeasure 1 3)
        (expMeasure (3 / 2) ∗ logLogisticMeasure 1 3) := by
  have hr₁ : (0 : ℝ) < 5 / 2 := by norm_num
  have hr₂ : (0 : ℝ) < 3 / 2 := by norm_num
  have := isProbabilityMeasure_expMeasure hr₁
  have := isProbabilityMeasure_expMeasure hr₂
  have := isProbabilityMeasure_logLogisticMeasure zero_lt_one (by norm_num : (0 : ℝ) < 3)
  set μZ := logLogisticMeasure 1 3
  set μX := expMeasure (5 / 2) ∗ μZ
  set μY := expMeasure (3 / 2) ∗ μZ
  intro hhr
  have hposX : ∀ t : ℝ, 0 < survivalFun μX t := fun t ↦
    lt_of_lt_of_le (survivalFun_logLogistic_one_three_pos t)
      (survivalFun_conv_exp_logLogistic_ge hr₁ t)
  have hmono : Monotone (fun t : ℝ ↦ survivalFun μY t / survivalFun μX t) := by
    have hmo := (hazardRateOrder_iff_monotoneOn_div.mp hhr).2
    intro s t hst
    exact hmo (hposX s) (hposX t) hst
  have hlt_one : survivalFun μX 1 < survivalFun μY 1 := by
    rw [survivalFun_conv, survivalFun_conv]
    have hintX : Integrable (fun z ↦ survivalFun (expMeasure (5 / 2)) (1 - z)) μZ := by
      refine Integrable.of_bound
        (((antitone_survivalFun (expMeasure (5 / 2))).measurable.comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable) 1 (ae_of_all _ fun z ↦ ?_)
      change ‖survivalFun (expMeasure (5 / 2)) (1 - z)‖ ≤ 1
      rw [Real.norm_of_nonneg (survivalFun_nonneg _ _)]; exact survivalFun_le_one _ _
    have hintY : Integrable (fun z ↦ survivalFun (expMeasure (3 / 2)) (1 - z)) μZ := by
      refine Integrable.of_bound
        (((antitone_survivalFun (expMeasure (3 / 2))).measurable.comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable) 1 (ae_of_all _ fun z ↦ ?_)
      change ‖survivalFun (expMeasure (3 / 2)) (1 - z)‖ ≤ 1
      rw [Real.norm_of_nonneg (survivalFun_nonneg _ _)]; exact survivalFun_le_one _ _
    have hdiff_pos : 0 < ∫ z, (survivalFun (expMeasure (3 / 2)) (1 - z) -
        survivalFun (expMeasure (5 / 2)) (1 - z)) ∂μZ := by
      have hint_sub : Integrable (fun z ↦ survivalFun (expMeasure (3 / 2)) (1 - z) -
          survivalFun (expMeasure (5 / 2)) (1 - z)) μZ := hintY.sub hintX
      have hnn : ∀ z : ℝ, 0 ≤ survivalFun (expMeasure (3 / 2)) (1 - z) -
          survivalFun (expMeasure (5 / 2)) (1 - z) := fun z ↦
        sub_nonneg.mpr (stochOrderLe_iff.mp
          (hazardRateOrder_expMeasure hr₁ hr₂ (by norm_num)).stochOrderLe (1 - z))
      set δ : ℝ := Real.exp (-(3 / 2 : ℝ)) * (1 - Real.exp (-(1 / 2 : ℝ)))
      have hδ_pos : 0 < δ := by
        have he : Real.exp (-(1 / 2 : ℝ)) < 1 := by simp [Real.exp_lt_one_iff]
        exact mul_pos (Real.exp_pos _) (by linarith)
      have hge_ind : ∀ z : ℝ, (Ioc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ δ) z ≤
          survivalFun (expMeasure (3 / 2)) (1 - z) - survivalFun (expMeasure (5 / 2)) (1 - z) := by
        intro z
        by_cases hz : z ∈ Ioc (0 : ℝ) (1 / 2)
        · rw [Set.indicator_of_mem hz, survivalFun_expMeasure hr₂, survivalFun_expMeasure hr₁]
          have h1z_ge : 1 / 2 ≤ 1 - z := by linarith [hz.2]
          have h1z_le : 1 - z ≤ 1 := by linarith [hz.1]
          have h1z_pos : 0 < 1 - z := by linarith
          rw [ite_eq_right h1z_pos.not_ge, ite_eq_right h1z_pos.not_ge]
          have hfactor : Real.exp (-(3 / 2 : ℝ) * (1 - z)) - Real.exp (-(5 / 2 : ℝ) * (1 - z)) =
              Real.exp (-(3 / 2 : ℝ) * (1 - z)) * (1 - Real.exp (-(1 - z))) := by
            symm
            calc Real.exp (-(3 / 2 : ℝ) * (1 - z)) * (1 - Real.exp (-(1 - z)))
                = Real.exp (-(3 / 2 : ℝ) * (1 - z)) -
                    Real.exp (-(3 / 2 : ℝ) * (1 - z)) * Real.exp (-(1 - z)) := by ring
              _ = Real.exp (-(3 / 2 : ℝ) * (1 - z)) - Real.exp (-(5 / 2 : ℝ) * (1 - z)) := by
                    rw [← Real.exp_add]; congr 2; ring
          rw [hfactor]
          have h_e1 : Real.exp (-(3 / 2 : ℝ)) ≤ Real.exp (-(3 / 2 : ℝ) * (1 - z)) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have h_e2 : 1 - Real.exp (-(1 / 2 : ℝ)) ≤ 1 - Real.exp (-(1 - z)) := by
            linarith [Real.exp_le_exp.mpr (by linarith : -(1 - z) ≤ -(1 / 2 : ℝ))]
          have h_e2_nn : 0 ≤ 1 - Real.exp (-(1 / 2 : ℝ)) := by
            have he : Real.exp (-(1 / 2 : ℝ)) < 1 := by simp [Real.exp_lt_one_iff]
            linarith
          exact mul_le_mul h_e1 h_e2 h_e2_nn (Real.exp_pos _).le
        · rw [Set.indicator_of_notMem hz]; exact hnn z
      have hμ_pos : 0 < μZ.real (Ioc (0 : ℝ) (1 / 2)) := by
        have hIoc : μZ.real (Ioc (0 : ℝ) (1 / 2)) = cdf μZ (1 / 2) - cdf μZ 0 := by
          rw [cdf_eq_real, cdf_eq_real, ← measureReal_sdiff (Iic_subset_Iic.mpr (by norm_num))
            measurableSet_Iic, show Iic (1 / 2 : ℝ) \ Iic 0 = Ioc 0 (1 / 2) by ext x; simp]
        rw [hIoc, cdf_logLogisticMeasure_eq zero_lt_one (by norm_num),
          cdf_logLogisticMeasure_eq zero_lt_one (by norm_num)]
        simp only [le_refl, ↓reduceIte, show ¬ ((1 / 2 : ℝ) ≤ 0) by norm_num, sub_zero]
        positivity
      have hmono_int := integral_mono ((integrable_const δ).indicator measurableSet_Ioc)
        hint_sub hge_ind
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul] at hmono_int
      exact lt_of_lt_of_le (mul_pos hμ_pos hδ_pos) hmono_int
    rw [integral_sub hintY hintX] at hdiff_pos
    linarith
  have hratio_gt : 1 < survivalFun μY 1 / survivalFun μX 1 :=
    (one_lt_div (hposX 1)).mpr hlt_one
  have hlim_ratio : Tendsto (fun t : ℝ ↦ survivalFun μY t / survivalFun μX t) atTop (𝓝 1) := by
    have hdiv := (tendsto_survivalFun_conv_exp_logLogistic_div hr₂).div
      (tendsto_survivalFun_conv_exp_logLogistic_div hr₁) one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr fun t ↦ ?_
    dsimp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ (survivalFun_logLogistic_one_three_pos t).ne' _ _
  have hle : survivalFun μY 1 / survivalFun μX 1 ≤ 1 :=
    ge_of_tendsto hlim_ratio (eventually_ge_atTop (1 : ℝ) |>.mono fun t ht ↦ hmono ht)
  linarith

/-- **Counterexample 4.4**: The hazard rate order `≤_hr` is not closed under independent addition
(`ManuscriptFile.tex:239-242`), witnessed by `X ~ Exp(5/2)`, `Y ~ Exp(3/2)`, and independent
`Z ~ LogLogistic(scale = 1, shape = 3)`. -/
theorem not_hazardRateOrder_add_of_indepFun :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y Z : Ω → ℝ), AEMeasurable X P ∧ AEMeasurable Y P ∧ AEMeasurable Z P ∧
        (∀ᵐ ω ∂P, 0 < X ω) ∧ (∀ᵐ ω ∂P, 0 < Y ω) ∧ (∀ᵐ ω ∂P, 0 < Z ω) ∧
        IndepFun X Z P ∧ IndepFun Y Z P ∧
        HazardRateOrder (P.map X) (P.map Y) ∧
        ¬ HazardRateOrder (P.map (X + Z)) (P.map (Y + Z)) := by
  have hr₁ : (0 : ℝ) < 5 / 2 := by norm_num
  have hr₂ : (0 : ℝ) < 3 / 2 := by norm_num
  have := isProbabilityMeasure_expMeasure hr₁
  have := isProbabilityMeasure_expMeasure hr₂
  have := isProbabilityMeasure_logLogisticMeasure zero_lt_one (by norm_num : (0 : ℝ) < 3)
  let P : Measure ((ℝ × ℝ) × ℝ) :=
    ((expMeasure (5 / 2)).prod (expMeasure (3 / 2))).prod (logLogisticMeasure 1 3)
  let X : (ℝ × ℝ) × ℝ → ℝ := fun ω ↦ ω.1.1
  let Y : (ℝ × ℝ) × ℝ → ℝ := fun ω ↦ ω.1.2
  let Z : (ℝ × ℝ) × ℝ → ℝ := fun ω ↦ ω.2
  have hXm : Measurable X := measurable_fst.comp measurable_fst
  have hYm : Measurable Y := measurable_snd.comp measurable_fst
  have hZm : Measurable Z := measurable_snd
  have hmapX : P.map X = expMeasure (5 / 2) := by
    have : P.map X = (P.map Prod.fst).map Prod.fst :=
      (Measure.map_map measurable_fst measurable_fst).symm
    simp [this, P]
  have hmapY : P.map Y = expMeasure (3 / 2) := by
    have : P.map Y = (P.map Prod.fst).map Prod.snd :=
      (Measure.map_map measurable_snd measurable_fst).symm
    simp [this, P]
  have hmapZ : P.map Z = logLogisticMeasure 1 3 := by simp [P, Z]
  have hXZ : IndepFun X Z P := indepFun_prod measurable_fst measurable_id
  have hYZ : IndepFun Y Z P := indepFun_prod measurable_snd measurable_id
  refine ⟨(ℝ × ℝ) × ℝ, inferInstance, P, inferInstance, X, Y, Z,
    hXm.aemeasurable, hYm.aemeasurable, hZm.aemeasurable, ?_, ?_, ?_, hXZ, hYZ, ?_, ?_⟩
  · have hpos : ∀ᵐ x ∂expMeasure (5 / 2), 0 < x := by
      have h0 : expMeasure (5 / 2) (Iic 0) = 0 := by
        rw [← measureReal_eq_zero_iff, ← cdf_eq_real]
        have h1 := survivalFun_expMeasure hr₁ 0
        rw [survivalFun_def, ite_eq_left le_rfl] at h1
        linarith
      have hset : {x : ℝ | ¬ 0 < x} = Iic 0 := by ext x; simp
      rw [ae_iff, hset]; exact h0
    exact ae_of_ae_map hXm.aemeasurable (by rwa [hmapX])
  · have hpos : ∀ᵐ y ∂expMeasure (3 / 2), 0 < y := by
      have h0 : expMeasure (3 / 2) (Iic 0) = 0 := by
        rw [← measureReal_eq_zero_iff, ← cdf_eq_real]
        have h1 := survivalFun_expMeasure hr₂ 0
        rw [survivalFun_def, ite_eq_left le_rfl] at h1
        linarith
      have hset : {y : ℝ | ¬ 0 < y} = Iic 0 := by ext y; simp
      rw [ae_iff, hset]; exact h0
    exact ae_of_ae_map hYm.aemeasurable (by rwa [hmapY])
  · exact ae_of_ae_map hZm.aemeasurable
      (by rw [hmapZ]; exact ae_mem_Ioi_logLogisticMeasure 1 3)
  · rw [hmapX, hmapY]
    exact hazardRateOrder_expMeasure hr₁ hr₂ (by norm_num)
  · rw [map_add_eq_conv_surv hXm.aemeasurable hZm.aemeasurable hXZ,
      map_add_eq_conv_surv hYm.aemeasurable hZm.aemeasurable hYZ,
      hmapX, hmapY, hmapZ]
    exact not_hazardRateOrder_conv_exp_logLogistic

/-- **Counterexample 4.5**: The hazard rate order `≤_hr` is not closed under independent
multiplication by a positive random variable (`ManuscriptFile.tex:244-246`), obtained by
exponentiating Counterexample 4.4 (`X* = exp X`, `Y* = exp Y`, `Z* = exp Z`) via Theorem 2.5. -/
theorem not_hazardRateOrder_mul_of_indepFun :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y Z : Ω → ℝ), AEMeasurable X P ∧ AEMeasurable Y P ∧ AEMeasurable Z P ∧
        (∀ᵐ ω ∂P, 0 < X ω) ∧ (∀ᵐ ω ∂P, 0 < Y ω) ∧ (∀ᵐ ω ∂P, 0 < Z ω) ∧
        IndepFun X Z P ∧ IndepFun Y Z P ∧
        HazardRateOrder (P.map X) (P.map Y) ∧
        ¬ HazardRateOrder (P.map (X * Z)) (P.map (Y * Z)) := by
  obtain ⟨Ω, _, P, _, X, Y, Z, hX, hY, hZ, _, _, _, hXZ, hYZ, hXY, hnot⟩ :=
    not_hazardRateOrder_add_of_indepFun
  let X' : Ω → ℝ := fun ω ↦ Real.exp (X ω)
  let Y' : Ω → ℝ := fun ω ↦ Real.exp (Y ω)
  let Z' : Ω → ℝ := fun ω ↦ Real.exp (Z ω)
  have hX' : AEMeasurable X' P := Real.measurable_exp.comp_aemeasurable hX
  have hY' : AEMeasurable Y' P := Real.measurable_exp.comp_aemeasurable hY
  have hZ' : AEMeasurable Z' P := Real.measurable_exp.comp_aemeasurable hZ
  refine ⟨Ω, inferInstance, P, inferInstance, X', Y', Z', hX', hY', hZ',
    ae_of_all _ (fun ω ↦ Real.exp_pos (X ω)),
    ae_of_all _ (fun ω ↦ Real.exp_pos (Y ω)),
    ae_of_all _ (fun ω ↦ Real.exp_pos (Z ω)),
    hXZ.comp Real.measurable_exp Real.measurable_exp,
    hYZ.comp Real.measurable_exp Real.measurable_exp, ?_, ?_⟩
  · exact hazardRateOrder_comp_of_monotone hX hY Real.exp_strictMono.monotone hXY
  · intro hmul
    have hX'Z' : X' * Z' = fun ω ↦ Real.exp ((X + Z) ω) := by
      ext ω; simp [X', Z', Real.exp_add]
    have hY'Z' : Y' * Z' = fun ω ↦ Real.exp ((Y + Z) ω) := by
      ext ω; simp [Y', Z', Real.exp_add]
    have : IsProbabilityMeasure (P.map (X' * Z')) :=
      (Measure.isProbabilityMeasure_map_iff (hX'.mul hZ')).mpr inferInstance
    have : IsProbabilityMeasure (P.map (Y' * Z')) :=
      (Measure.isProbabilityMeasure_map_iff (hY'.mul hZ')).mpr inferInstance
    have hpos1 : (P.map (X' * Z')) (Iic 0) = 0 := by
      rw [Measure.map_apply_of_aemeasurable (hX'.mul hZ') measurableSet_Iic]
      have hempty : (X' * Z') ⁻¹' Iic 0 = ∅ := by
        ext ω; simp [hX'Z', not_le.mpr (Real.exp_pos _)]
      rw [hempty, measure_empty]
    have hpos2 : (P.map (Y' * Z')) (Iic 0) = 0 := by
      rw [Measure.map_apply_of_aemeasurable (hY'.mul hZ') measurableSet_Iic]
      have hempty : (Y' * Z') ⁻¹' Iic 0 = ∅ := by
        ext ω; simp [hY'Z', not_le.mpr (Real.exp_pos _)]
      rw [hempty, measure_empty]
    have hlog := hazardRateOrder_map_of_monotoneOn_Ioi hpos1 hpos2 Real.measurable_log
      (fun a ha b _ hab ↦ Real.log_le_log ha hab) hmul
    rw [AEMeasurable.map_map_of_aemeasurable Real.measurable_log.aemeasurable (hX'.mul hZ'),
      AEMeasurable.map_map_of_aemeasurable Real.measurable_log.aemeasurable (hY'.mul hZ')] at hlog
    have hcomp1 : Real.log ∘ (X' * Z') = X + Z := by
      ext ω; simp [hX'Z', Real.log_exp]
    have hcomp2 : Real.log ∘ (Y' * Z') = Y + Z := by
      ext ω; simp [hY'Z', Real.log_exp]
    rw [hcomp1, hcomp2] at hlog
    exact hnot hlog

end HazardRateCounterexamples

/-! ### Counterexample 4.6: Likelihood Ratio Order (`≤_lr`) -/

section LikelihoodRatioCounterexamples

/-- Convolution density of `N(m, 1) ∗ Cauchy(0, 1)`. -/
noncomputable def gaussianCauchyConvPDF (m t : ℝ) : ℝ :=
  ∫ x : ℝ, gaussianPDFReal m 1 x * cauchyPDFReal 0 1 (t - x)

/-- Definitional unfolding of `gaussianCauchyConvPDF`. -/
theorem gaussianCauchyConvPDF_def (m t : ℝ) :
    gaussianCauchyConvPDF m t =
      ∫ x : ℝ, gaussianPDFReal m 1 x * cauchyPDFReal 0 1 (t - x) := by
  rfl

private lemma cauchyPDFReal_zero_one_eq (y : ℝ) :
    cauchyPDFReal 0 1 y = Real.pi⁻¹ * (y ^ 2 + 1)⁻¹ := by
  rw [cauchyPDFReal_def]
  simp

private lemma cauchyPDFReal_zero_one_le (y : ℝ) :
    cauchyPDFReal 0 1 y ≤ Real.pi⁻¹ := by
  rw [cauchyPDFReal_zero_one_eq]
  have h1 : (1 : ℝ) ≤ y ^ 2 + 1 := by nlinarith [sq_nonneg y]
  have hinv : (y ^ 2 + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  simpa using mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr Real.pi_pos.le)

private lemma integrable_gaussianPDFReal_mul_cauchyPDFReal (m t : ℝ) :
    Integrable (fun x : ℝ ↦ gaussianPDFReal m 1 x * cauchyPDFReal 0 1 (t - x)) := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ gaussianPDFReal m 1 x * cauchyPDFReal 0 1 (t - x)) volume := by
    refine (measurable_gaussianPDFReal m 1).aestronglyMeasurable.mul ?_
    exact ((measurable_cauchyPDFReal 0 1).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  refine ((integrable_gaussianPDFReal m 1).mul_const Real.pi⁻¹).mono' hmeas
    (ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ gaussianPDFReal m 1 x * cauchyPDFReal 0 1 (t - x) :=
    mul_nonneg (gaussianPDFReal_nonneg m 1 x) (cauchyPDF_pos 0 one_ne_zero (t - x)).le
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_left (cauchyPDFReal_zero_one_le (t - x))
    (gaussianPDFReal_nonneg m 1 x)

private lemma gaussianCauchyConvPDF_nonneg (m t : ℝ) : 0 ≤ gaussianCauchyConvPDF m t :=
  integral_nonneg fun x ↦
    mul_nonneg (gaussianPDFReal_nonneg m 1 x) (cauchyPDF_pos 0 one_ne_zero (t - x)).le

private lemma gaussianCauchyConvPDF_pos (m t : ℝ) : 0 < gaussianCauchyConvPDF m t := by
  set c : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-((|m| + 1) ^ 2) / 2) *
    (Real.pi⁻¹ * ((|t| + 1) ^ 2 + 1)⁻¹)
  have hc_pos : 0 < c := by positivity
  have hge : ∀ x : ℝ, (Ioc (0 : ℝ) 1).indicator (fun _ ↦ c) x ≤
      gaussianPDFReal m 1 x * cauchyPDFReal 0 1 (t - x) := by
    intro x
    by_cases hx : x ∈ Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx, gaussianPDFReal_def, cauchyPDFReal_zero_one_eq]
      simp only [NNReal.coe_one, mul_one]
      have hx_le : |x - m| ≤ |m| + 1 := by
        calc |x - m| ≤ |x| + |m| := abs_sub x m
          _ ≤ 1 + |m| := by rw [abs_of_pos hx.1]; linarith [hx.2]
          _ = |m| + 1 := add_comm _ _
      have hsq1 : (x - m) ^ 2 ≤ (|m| + 1) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0 ≤ |m| + 1)]; exact hx_le)
      have htx_le : |t - x| ≤ |t| + 1 := by
        calc |t - x| ≤ |t| + |x| := abs_sub t x
          _ ≤ |t| + 1 := by rw [abs_of_pos hx.1]; linarith [hx.2]
      have hsq2 : (t - x) ^ 2 ≤ (|t| + 1) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0 ≤ |t| + 1)]; exact htx_le)
      have h1 : (√(2 * Real.pi))⁻¹ * Real.exp (-((|m| + 1) ^ 2) / 2) ≤
          (√(2 * Real.pi))⁻¹ * Real.exp (-(x - m) ^ 2 / 2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith
      have h2 : Real.pi⁻¹ * ((|t| + 1) ^ 2 + 1)⁻¹ ≤ Real.pi⁻¹ * ((t - x) ^ 2 + 1)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact inv_anti₀ (by positivity) (by linarith)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    · rw [Set.indicator_of_notMem hx]
      exact mul_nonneg (gaussianPDFReal_nonneg m 1 x) (cauchyPDF_pos 0 one_ne_zero (t - x)).le
  have hint_ind : Integrable ((Ioc (0 : ℝ) 1).indicator (fun _ ↦ c)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  have hmono := integral_mono hint_ind (integrable_gaussianPDFReal_mul_cauchyPDFReal m t) hge
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, Measure.real_def,
    Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul] at hmono
  exact lt_of_lt_of_le hc_pos hmono

private lemma continuous_gaussianCauchyConvPDF (m : ℝ) : Continuous (gaussianCauchyConvPDF m) := by
  refine continuous_of_dominated
    (bound := fun x : ℝ ↦ gaussianPDFReal m 1 x * Real.pi⁻¹) ?_ ?_
    ((integrable_gaussianPDFReal m 1).mul_const Real.pi⁻¹) ?_
  · intro t
    exact (integrable_gaussianPDFReal_mul_cauchyPDFReal m t).aestronglyMeasurable
  · intro t
    filter_upwards with x
    have hnn : 0 ≤ gaussianPDFReal m 1 x * cauchyPDFReal 0 1 (t - x) :=
      mul_nonneg (gaussianPDFReal_nonneg m 1 x) (cauchyPDF_pos 0 one_ne_zero (t - x)).le
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (cauchyPDFReal_zero_one_le (t - x))
      (gaussianPDFReal_nonneg m 1 x)
  · filter_upwards with x
    have hc : Continuous (fun t : ℝ ↦ cauchyPDFReal 0 1 (t - x)) := by
      simp_rw [cauchyPDFReal_zero_one_eq]
      exact continuous_const.mul
        (((continuous_id.sub continuous_const).pow 2 |>.add continuous_const).inv₀
          fun t ↦ ne_of_gt (by positivity : (0 : ℝ) < (t - x) ^ 2 + 1))
    exact continuous_const.mul hc

private lemma gaussianReal_conv_cauchyMeasure_eq_withDensity (m : ℝ) :
    gaussianReal m 1 ∗ cauchyMeasure 0 1 =
      volume.withDensity (fun t ↦ ENNReal.ofReal (gaussianCauchyConvPDF m t)) := by
  ext s hs
  rw [Measure.conv, Measure.map_apply measurable_add hs,
    gaussianReal_of_var_ne_zero m one_ne_zero, cauchyMeasure_of_scale_ne_zero 0 one_ne_zero,
    Measure.prod_apply (measurable_add hs),
    withDensity_apply _ hs]
  have hmeas_g : Measurable (gaussianPDF m 1) := measurable_gaussianPDF m 1
  have hmeas_c : Measurable (cauchyPDF 0 1) := measurable_cauchyPDF 0 1
  have hstep1 :
      ∫⁻ x, (volume.withDensity (cauchyPDF 0 1))
          (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s))
          ∂(volume.withDensity (gaussianPDF m 1)) =
        ∫⁻ x, gaussianPDF m 1 x * ∫⁻ y in (fun z ↦ x + z) ⁻¹' s, cauchyPDF 0 1 y := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_g]
    · refine lintegral_congr fun x ↦ ?_
      dsimp only [Pi.mul_apply]
      have hset : Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s) = (fun z ↦ x + z) ⁻¹' s := rfl
      have hmeas_shift : MeasurableSet ((fun z : ℝ ↦ x + z) ⁻¹' s) :=
        (measurable_const_add x) hs
      rw [hset, withDensity_apply _ hmeas_shift]
    · exact measurable_measure_prodMk_left (measurable_add hs)
  have hstep2 : ∀ x : ℝ,
      ∫⁻ y in (fun z ↦ x + z) ⁻¹' s, cauchyPDF 0 1 y =
        ∫⁻ t in s, cauchyPDF 0 1 (t - x) := by
    intro x
    have h1 := lintegral_add_left_eq_self (μ := volume)
      (f := fun t : ℝ ↦ s.indicator (fun u ↦ cauchyPDF 0 1 (u - x)) t) x
    rw [lintegral_indicator hs] at h1
    rw [← h1, ← lintegral_indicator ((measurable_const_add x) hs)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : x + y ∈ s
    · rw [Set.indicator_of_mem (show y ∈ (fun z ↦ x + z) ⁻¹' s from hy),
        Set.indicator_of_mem hy, add_sub_cancel_left]
    · rw [Set.indicator_of_notMem (show y ∉ (fun z ↦ x + z) ⁻¹' s from hy),
        Set.indicator_of_notMem hy]
  rw [hstep1]
  have hstep3 :
      ∫⁻ x, gaussianPDF m 1 x * ∫⁻ y in (fun z ↦ x + z) ⁻¹' s, cauchyPDF 0 1 y =
        ∫⁻ x, ∫⁻ t in s, gaussianPDF m 1 x * cauchyPDF 0 1 (t - x) :=
    lintegral_congr fun x ↦ by
      rw [hstep2 x, ← lintegral_const_mul _
        (show Measurable (fun t : ℝ ↦ cauchyPDF 0 1 (t - x)) from
          hmeas_c.comp (measurable_sub_const x))]
  rw [hstep3]
  rw [lintegral_lintegral_swap (by
    exact ((hmeas_g.comp measurable_fst).mul
      (hmeas_c.comp (measurable_snd.sub measurable_fst))).aemeasurable)]
  refine setLIntegral_congr_fun hs fun t _ ↦ ?_
  have hint := integrable_gaussianPDFReal_mul_cauchyPDFReal m t
  rw [gaussianCauchyConvPDF,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦
      mul_nonneg (gaussianPDFReal_nonneg m 1 x) (cauchyPDF_pos 0 one_ne_zero (t - x)).le)
      hint.aestronglyMeasurable,
    ENNReal.ofReal_toReal]
  · refine lintegral_congr fun x ↦ ?_
    rw [gaussianPDF_def, cauchyPDF_def,
      ENNReal.ofReal_mul (gaussianPDFReal_nonneg m 1 x)]
  · exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦
      mul_nonneg (gaussianPDFReal_nonneg m 1 x) (cauchyPDF_pos 0 one_ne_zero (t - x)).le)).mp
      hint.hasFiniteIntegral |>.ne

private lemma gaussianCauchyConvPDF_one_eq (t : ℝ) :
    gaussianCauchyConvPDF 1 t = gaussianCauchyConvPDF 0 (t - 1) := by
  rw [gaussianCauchyConvPDF, gaussianCauchyConvPDF,
    ← integral_add_right_eq_self
      (fun x : ℝ ↦ gaussianPDFReal 1 1 x * cauchyPDFReal 0 1 (t - x)) 1]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have h1 : gaussianPDFReal 1 1 (x + 1) = gaussianPDFReal 0 1 x := by
    simp [gaussianPDFReal_def]
  rw [h1]
  congr 2
  ring

private lemma exists_gaussianCauchyConvPDF_zero_lt_one :
    ∃ t : ℝ, gaussianCauchyConvPDF 0 t < gaussianCauchyConvPDF 1 t := by
  have hint0 : Integrable (gaussianCauchyConvPDF 0) := by
    have hprob : IsProbabilityMeasure
        (volume.withDensity (fun t ↦ ENNReal.ofReal (gaussianCauchyConvPDF 0 t))) := by
      rw [← gaussianReal_conv_cauchyMeasure_eq_withDensity 0]
      infer_instance
    refine ⟨(continuous_gaussianCauchyConvPDF 0).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (gaussianCauchyConvPDF_nonneg 0))]
    have h1 : (volume.withDensity (fun t ↦ ENNReal.ofReal (gaussianCauchyConvPDF 0 t))) univ = 1 :=
      measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    rw [h1]
    exact ENNReal.one_lt_top
  have hshift : ∫ t in Ioi (0 : ℝ), gaussianCauchyConvPDF 1 t =
      ∫ u in Ioi (-1 : ℝ), gaussianCauchyConvPDF 0 u := by
    rw [show ∫ t in Ioi (0 : ℝ), gaussianCauchyConvPDF 1 t =
        ∫ t in Ioi (0 : ℝ), gaussianCauchyConvPDF 0 (t - 1) from
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ gaussianCauchyConvPDF_one_eq t,
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_sub_right_eq_self
        ((Ioi (-1 : ℝ)).indicator (gaussianCauchyConvPDF 0)) 1]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : (0 : ℝ) < t
    · have h1 : -1 < t - 1 := by linarith
      simp [ht, h1]
    · have h1 : ¬ (-1 < t - 1) := by linarith
      simp [ht, h1]
  have hsplit : ∫ u in Ioi (-1 : ℝ), gaussianCauchyConvPDF 0 u =
      (∫ u in Ioc (-1 : ℝ) 0, gaussianCauchyConvPDF 0 u) +
        ∫ u in Ioi (0 : ℝ), gaussianCauchyConvPDF 0 u := by
    rw [show Ioi (-1 : ℝ) = Ioc (-1 : ℝ) 0 ∪ Ioi 0 from (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        hint0.integrableOn hint0.integrableOn]
  have hIoc_pos : 0 < ∫ u in Ioc (-1 : ℝ) 0, gaussianCauchyConvPDF 0 u := by
    obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 0))
      (continuous_gaussianCauchyConvPDF 0).continuousOn
    have hmin_pos : 0 < gaussianCauchyConvPDF 0 u₀ := gaussianCauchyConvPDF_pos 0 u₀
    have hmono := setIntegral_mono_on (integrableOn_const (by simp)) hint0.integrableOn
      measurableSet_Ioc fun u hu ↦ hu₀ ⟨hu.1.le, hu.2⟩
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_neg_eq_add, zero_add,
      ENNReal.ofReal_one, ENNReal.toReal_one, one_smul] at hmono
    exact lt_of_lt_of_le hmin_pos hmono
  have hlt_int : ∫ t in Ioi (0 : ℝ), gaussianCauchyConvPDF 0 t <
      ∫ t in Ioi (0 : ℝ), gaussianCauchyConvPDF 1 t := by
    rw [hshift, hsplit]; linarith
  by_contra hge
  push Not at hge
  have hint1 : Integrable (gaussianCauchyConvPDF 1) := by
    have hprob : IsProbabilityMeasure
        (volume.withDensity (fun t ↦ ENNReal.ofReal (gaussianCauchyConvPDF 1 t))) := by
      rw [← gaussianReal_conv_cauchyMeasure_eq_withDensity 1]
      infer_instance
    refine ⟨(continuous_gaussianCauchyConvPDF 1).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (gaussianCauchyConvPDF_nonneg 1))]
    have h1 : (volume.withDensity (fun t ↦ ENNReal.ofReal (gaussianCauchyConvPDF 1 t))) univ = 1 :=
      measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    rw [h1]
    exact ENNReal.one_lt_top
  have hle : ∫ t in Ioi (0 : ℝ), gaussianCauchyConvPDF 1 t ≤
      ∫ t in Ioi (0 : ℝ), gaussianCauchyConvPDF 0 t :=
    setIntegral_mono_on hint1.integrableOn hint0.integrableOn measurableSet_Ioi fun t _ ↦ hge t
  linarith

private lemma tendsto_sq_mul_gaussianCauchyConvPDF (m : ℝ) :
    Tendsto (fun t : ℝ ↦ t ^ 2 * gaussianCauchyConvPDF m t) atTop (𝓝 Real.pi⁻¹) := by
  have hdom_int :
      Integrable (fun x : ℝ ↦ gaussianPDFReal m 1 x * (2 * Real.pi⁻¹ * (1 + x ^ 2))) := by
    have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal m 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    have hpoly : Integrable (fun x : ℝ ↦ 2 * Real.pi⁻¹ * (1 + x ^ 2)) (gaussianReal m 1) :=
      ((integrable_const (1 : ℝ)).add hsq).const_mul (2 * Real.pi⁻¹)
    rw [gaussianReal_of_var_ne_zero m one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF m 1)
        (ae_of_all _ fun x ↦ gaussianPDF_lt_top)] at hpoly
    refine hpoly.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg m 1 x), mul_comm]
  have hlim : Tendsto (fun t : ℝ ↦ ∫ x : ℝ,
      gaussianPDFReal m 1 x * (t ^ 2 * cauchyPDFReal 0 1 (t - x)))
      atTop (𝓝 (∫ x : ℝ, gaussianPDFReal m 1 x * Real.pi⁻¹)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ gaussianPDFReal m 1 x * (2 * Real.pi⁻¹ * (1 + x ^ 2))) ?_ ?_ hdom_int ?_
    · exact Eventually.of_forall fun t ↦
        ((integrable_gaussianPDFReal_mul_cauchyPDFReal m t).const_mul (t ^ 2))
          |>.aestronglyMeasurable.congr (ae_of_all _ fun x ↦ by ring)
    · refine Eventually.of_forall fun t ↦ ae_of_all _ fun x ↦ ?_
      have hnn : 0 ≤ gaussianPDFReal m 1 x * (t ^ 2 * cauchyPDFReal 0 1 (t - x)) :=
        mul_nonneg (gaussianPDFReal_nonneg m 1 x)
          (mul_nonneg (sq_nonneg t) (cauchyPDF_pos 0 one_ne_zero (t - x)).le)
      rw [Real.norm_of_nonneg hnn]
      refine mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg m 1 x)
      rw [cauchyPDFReal_zero_one_eq]
      have hfrac : t ^ 2 * ((t - x) ^ 2 + 1)⁻¹ ≤ 2 * (1 + x ^ 2) := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < (t - x) ^ 2 + 1)]
        nlinarith [sq_nonneg (t - 2 * x), sq_nonneg (x * (t - x))]
      have hmul := mul_le_mul_of_nonneg_left hfrac (inv_nonneg.mpr Real.pi_pos.le)
      linarith
    · refine ae_of_all _ fun x ↦ ?_
      have hratio : Tendsto (fun t : ℝ ↦ t ^ 2 * ((t - x) ^ 2 + 1)⁻¹) atTop (𝓝 1) := by
        have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
        have hden : Tendsto (fun t : ℝ ↦ (1 - x * t⁻¹) ^ 2 + (t⁻¹) ^ 2) atTop
            (𝓝 ((1 - x * 0) ^ 2 + (0 : ℝ) ^ 2)) :=
          ((tendsto_const_nhds.sub (hinv.const_mul x)).pow 2).add (hinv.pow 2)
        have hinv_den := hden.inv₀ (by norm_num)
        have hval : ((1 - x * 0) ^ 2 + (0 : ℝ) ^ 2)⁻¹ = 1 := by norm_num
        rw [hval] at hinv_den
        refine hinv_den.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have ht_ne : t ≠ 0 := ht.ne'
        field_simp [ht_ne]
      have hprod := (hratio.const_mul Real.pi⁻¹).const_mul (gaussianPDFReal m 1 x)
      rw [mul_one] at hprod
      exact hprod.congr fun t ↦ by rw [cauchyPDFReal_zero_one_eq]; ring
  have hval_int : ∫ x : ℝ, gaussianPDFReal m 1 x * Real.pi⁻¹ = Real.pi⁻¹ := by
    rw [integral_mul_const, integral_gaussianPDFReal_eq_one m one_ne_zero, one_mul]
  rw [hval_int] at hlim
  refine hlim.congr fun t ↦ ?_
  rw [gaussianCauchyConvPDF, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)

private lemma likelihoodRatioOrder_gaussianReal_zero_one :
    LikelihoodRatioOrder (gaussianReal 0 1) (gaussianReal 1 1) := by
  have hf_cont : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
  have hg_cont : Continuous (gaussianPDFReal 1 1) := by unfold gaussianPDFReal; fun_prop
  have h0 : gaussianReal 0 1 =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have h1 : gaussianReal 1 1 =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 1 1 x)) :=
    gaussianReal_of_var_ne_zero 1 one_ne_zero
  have : IsFiniteMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x))) := by
    rw [← h0]; infer_instance
  have : IsFiniteMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 1 1 x))) := by
    rw [← h1]; infer_instance
  rw [h0, h1, likelihoodRatioOrder_withDensity_iff_antitone_div hf_cont hg_cont
    (gaussianPDFReal_nonneg 0 1) (fun x ↦ by rw [gaussianPDFReal_def]; positivity)]
  intro s t hst
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hpos : (0 : ℝ) < (√(2 * Real.pi))⁻¹ := by positivity
  rw [mul_div_mul_left _ _ hpos.ne', mul_div_mul_left _ _ hpos.ne',
    ← Real.exp_sub, ← Real.exp_sub]
  exact Real.exp_le_exp.mpr (by linarith [sq_nonneg s, sq_nonneg t])

/-- **Counterexample 4.6 (measure form)**: `N(0, 1) ≤_lr N(1, 1)`, yet convolving both with
`Cauchy(0, 1)` destroys the likelihood ratio order. -/
theorem not_likelihoodRatioOrder_conv_gaussian_cauchy :
    ¬ LikelihoodRatioOrder (gaussianReal 0 1 ∗ cauchyMeasure 0 1)
        (gaussianReal 1 1 ∗ cauchyMeasure 0 1) := by
  intro hlr
  have h0 := gaussianReal_conv_cauchyMeasure_eq_withDensity 0
  have h1 := gaussianReal_conv_cauchyMeasure_eq_withDensity 1
  have : IsFiniteMeasure
      (volume.withDensity (fun t ↦ ENNReal.ofReal (gaussianCauchyConvPDF 0 t))) := by
    rw [← h0]; infer_instance
  have : IsFiniteMeasure
      (volume.withDensity (fun t ↦ ENNReal.ofReal (gaussianCauchyConvPDF 1 t))) := by
    rw [← h1]; infer_instance
  rw [h0, h1, likelihoodRatioOrder_withDensity_iff_antitone_div
    (continuous_gaussianCauchyConvPDF 0) (continuous_gaussianCauchyConvPDF 1)
    (gaussianCauchyConvPDF_nonneg 0) (gaussianCauchyConvPDF_pos 1)] at hlr
  obtain ⟨t₁, ht₁⟩ := exists_gaussianCauchyConvPDF_zero_lt_one
  have hlt1 : gaussianCauchyConvPDF 0 t₁ / gaussianCauchyConvPDF 1 t₁ < 1 :=
    (div_lt_one (gaussianCauchyConvPDF_pos 1 t₁)).mpr ht₁
  have hlim_ratio : Tendsto (fun t : ℝ ↦ gaussianCauchyConvPDF 0 t / gaussianCauchyConvPDF 1 t)
      atTop (𝓝 1) := by
    have hdiv := (tendsto_sq_mul_gaussianCauchyConvPDF 0).div
      (tendsto_sq_mul_gaussianCauchyConvPDF 1) (inv_ne_zero Real.pi_pos.ne')
    rw [div_self (inv_ne_zero Real.pi_pos.ne')] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [Pi.div_apply]
    exact mul_div_mul_left _ _ (pow_ne_zero 2 ht.ne')
  have hge : 1 ≤ gaussianCauchyConvPDF 0 t₁ / gaussianCauchyConvPDF 1 t₁ :=
    le_of_tendsto hlim_ratio (eventually_ge_atTop t₁ |>.mono fun t ht ↦ hlr ht)
  linarith

/-- **Counterexample 4.6**: The likelihood ratio order `≤_lr` is not closed under independent
addition (`ManuscriptFile.tex:248-251`), witnessed by `X ~ N(0, 1)`, `Y ~ N(1, 1)`, and
independent `Z ~ Cauchy(0, 1)`. -/
theorem not_likelihoodRatioOrder_add_of_indepFun :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y Z : Ω → ℝ), AEMeasurable X P ∧ AEMeasurable Y P ∧ AEMeasurable Z P ∧
        IndepFun X Z P ∧ IndepFun Y Z P ∧
        LikelihoodRatioOrder (P.map X) (P.map Y) ∧
        ¬ LikelihoodRatioOrder (P.map (X + Z)) (P.map (Y + Z)) := by
  let P : Measure ((ℝ × ℝ) × ℝ) :=
    ((gaussianReal 0 1).prod (gaussianReal 1 1)).prod (cauchyMeasure 0 1)
  let X : (ℝ × ℝ) × ℝ → ℝ := fun ω ↦ ω.1.1
  let Y : (ℝ × ℝ) × ℝ → ℝ := fun ω ↦ ω.1.2
  let Z : (ℝ × ℝ) × ℝ → ℝ := fun ω ↦ ω.2
  have hXm : Measurable X := measurable_fst.comp measurable_fst
  have hYm : Measurable Y := measurable_snd.comp measurable_fst
  have hZm : Measurable Z := measurable_snd
  have hmapX : P.map X = gaussianReal 0 1 := by
    have : P.map X = (P.map Prod.fst).map Prod.fst :=
      (Measure.map_map measurable_fst measurable_fst).symm
    simp [this, P]
  have hmapY : P.map Y = gaussianReal 1 1 := by
    have : P.map Y = (P.map Prod.fst).map Prod.snd :=
      (Measure.map_map measurable_snd measurable_fst).symm
    simp [this, P]
  have hmapZ : P.map Z = cauchyMeasure 0 1 := by simp [P, Z]
  have hXZ : IndepFun X Z P := indepFun_prod measurable_fst measurable_id
  have hYZ : IndepFun Y Z P := indepFun_prod measurable_snd measurable_id
  refine ⟨(ℝ × ℝ) × ℝ, inferInstance, P, inferInstance, X, Y, Z,
    hXm.aemeasurable, hYm.aemeasurable, hZm.aemeasurable, hXZ, hYZ, ?_, ?_⟩
  · rw [hmapX, hmapY]
    exact likelihoodRatioOrder_gaussianReal_zero_one
  · rw [map_add_eq_conv_surv hXm.aemeasurable hZm.aemeasurable hXZ,
      map_add_eq_conv_surv hYm.aemeasurable hZm.aemeasurable hYZ,
      hmapX, hmapY, hmapZ]
    exact not_likelihoodRatioOrder_conv_gaussian_cauchy

/-- **Counterexample 4.6 (multiplicative corollary)**: The likelihood ratio order `≤_lr` is not
closed under independent multiplication by a positive random variable (`ManuscriptFile.tex:252`),
obtained by exponentiating Counterexample 4.6 via Theorem 2.5. -/
theorem not_likelihoodRatioOrder_mul_of_indepFun :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y Z : Ω → ℝ), AEMeasurable X P ∧ AEMeasurable Y P ∧ AEMeasurable Z P ∧
        (∀ᵐ ω ∂P, 0 < X ω) ∧ (∀ᵐ ω ∂P, 0 < Y ω) ∧ (∀ᵐ ω ∂P, 0 < Z ω) ∧
        IndepFun X Z P ∧ IndepFun Y Z P ∧
        LikelihoodRatioOrder (P.map X) (P.map Y) ∧
        ¬ LikelihoodRatioOrder (P.map (X * Z)) (P.map (Y * Z)) := by
  obtain ⟨Ω, _, P, _, X, Y, Z, hX, hY, hZ, hXZ, hYZ, hXY, hnot⟩ :=
    not_likelihoodRatioOrder_add_of_indepFun
  let X' : Ω → ℝ := fun ω ↦ Real.exp (X ω)
  let Y' : Ω → ℝ := fun ω ↦ Real.exp (Y ω)
  let Z' : Ω → ℝ := fun ω ↦ Real.exp (Z ω)
  have hX' : AEMeasurable X' P := Real.measurable_exp.comp_aemeasurable hX
  have hY' : AEMeasurable Y' P := Real.measurable_exp.comp_aemeasurable hY
  have hZ' : AEMeasurable Z' P := Real.measurable_exp.comp_aemeasurable hZ
  refine ⟨Ω, inferInstance, P, inferInstance, X', Y', Z', hX', hY', hZ',
    ae_of_all _ (fun ω ↦ Real.exp_pos (X ω)),
    ae_of_all _ (fun ω ↦ Real.exp_pos (Y ω)),
    ae_of_all _ (fun ω ↦ Real.exp_pos (Z ω)),
    hXZ.comp Real.measurable_exp Real.measurable_exp,
    hYZ.comp Real.measurable_exp Real.measurable_exp, ?_, ?_⟩
  · exact likelihoodRatioOrder_comp_of_monotone hX hY Real.exp_strictMono.monotone hXY
  · intro hmul
    have hX'Z' : X' * Z' = fun ω ↦ Real.exp ((X + Z) ω) := by
      ext ω; simp [X', Z', Real.exp_add]
    have hY'Z' : Y' * Z' = fun ω ↦ Real.exp ((Y + Z) ω) := by
      ext ω; simp [Y', Z', Real.exp_add]
    have : IsProbabilityMeasure (P.map (X' * Z')) :=
      (Measure.isProbabilityMeasure_map_iff (hX'.mul hZ')).mpr inferInstance
    have : IsProbabilityMeasure (P.map (Y' * Z')) :=
      (Measure.isProbabilityMeasure_map_iff (hY'.mul hZ')).mpr inferInstance
    have hpos1 : (P.map (X' * Z')) (Iic 0) = 0 := by
      rw [Measure.map_apply_of_aemeasurable (hX'.mul hZ') measurableSet_Iic]
      have hempty : (X' * Z') ⁻¹' Iic 0 = ∅ := by
        ext ω; simp [hX'Z', not_le.mpr (Real.exp_pos _)]
      rw [hempty, measure_empty]
    have hpos2 : (P.map (Y' * Z')) (Iic 0) = 0 := by
      rw [Measure.map_apply_of_aemeasurable (hY'.mul hZ') measurableSet_Iic]
      have hempty : (Y' * Z') ⁻¹' Iic 0 = ∅ := by
        ext ω; simp [hY'Z', not_le.mpr (Real.exp_pos _)]
      rw [hempty, measure_empty]
    have hlog := likelihoodRatioOrder_map_of_monotoneOn_Ioi hpos1 hpos2 Real.measurable_log
      (fun a ha b _ hab ↦ Real.log_le_log ha hab) hmul
    rw [AEMeasurable.map_map_of_aemeasurable Real.measurable_log.aemeasurable (hX'.mul hZ'),
      AEMeasurable.map_map_of_aemeasurable Real.measurable_log.aemeasurable (hY'.mul hZ')] at hlog
    have hcomp1 : Real.log ∘ (X' * Z') = X + Z := by
      ext ω; simp [hX'Z', Real.log_exp]
    have hcomp2 : Real.log ∘ (Y' * Z') = Y + Z := by
      ext ω; simp [hY'Z', Real.log_exp]
    rw [hcomp1, hcomp2] at hlog
    exact hnot hlog

end LikelihoodRatioCounterexamples

end Papers.arxiv_1904_02264
