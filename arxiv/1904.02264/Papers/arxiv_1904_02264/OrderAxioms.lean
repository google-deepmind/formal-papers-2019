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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_1904_02264.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Probability.Moments.IntegrableExpMul
import Papers.arxiv_1904_02264.Characterizations
import Papers.arxiv_1904_02264.MomentIndeterminacy
import TauCeti.Probability.Moments.Determinacy
import TauCeti.Probability.StochasticOrder

/-!
# Partial-Order Axioms for Eight Stochastic Orders (and MGF Order)

Formalizes the partial-order remarks in Section 4 (`ManuscriptFile.tex:166`) together with the
MGF order duality of Definition 2.4(v) (`ManuscriptFile.tex:101`) from Mohsen Soltanifar,
*Some Results on the Additivity and Multiplication Order Preserving Properties of Stochastic
Orders* (`arXiv:1904.02264v5`, *Mathematics* 2022, 10(22), 4362).

Specifically, this module proves reflexivity, antisymmetry (up to equality in distribution
`μ = ν` / `P.map X = P.map Y`), and transitivity for:
* the full-line hazard rate order `HazardRateOrder` (`≤_hr`),
* the starshaped order `StarshapedOrder` (`≤_ss`),
* the likelihood ratio order `LikelihoodRatioOrder` (`≤_lr`),
* the mean residual life order `MrlOrder` (`≤_mrl`),
* the moment order `MomentOrder` (`≤_m`), with sharp repaired antisymmetry under moment
  determinacy (finite exponential moments near `0`) and the random-variable counterexample
  showing unrestricted antisymmetry fails (Heyde 1963),
* the Laplace transform order `LaplaceOrder` (`≤_Lt`) and its dual `MgfOrder` (`≤_mgf`),
* the convolution order `ProbabilityTheory.IsConvolutionDominated` (`≤_conv`), including both
  the iterated-derivative Leibniz-rule proof of transitivity on Laplace ratios
  (`neg_one_pow_iteratedDeriv_laplaceRatio_chain`, `isConvolutionDominated_trans_via_laplaceRatio`)
  and the general unconditional transitivity and antisymmetry theorems,
* the increasing convex order `ProbabilityTheory.IsIncreasingConvexOrder` (`≤_icx`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1904_02264.hazardRateOrder_refl`,
  `Papers.arxiv_1904_02264.hazardRateOrder_antisymm`,
  `Papers.arxiv_1904_02264.hazardRateOrder_trans` (and `*_map_*` forms)
* `Papers.arxiv_1904_02264.starshapedOrder_refl`,
  `Papers.arxiv_1904_02264.starshapedOrder_antisymm`,
  `Papers.arxiv_1904_02264.starshapedOrder_trans` (and `*_map_*` forms)
* `Papers.arxiv_1904_02264.likelihoodRatioOrder_refl`,
  `Papers.arxiv_1904_02264.likelihoodRatioOrder_antisymm`,
  `Papers.arxiv_1904_02264.likelihoodRatioOrder_trans` (and `*_map_*` forms)
* `Papers.arxiv_1904_02264.mrlOrder_refl`,
  `Papers.arxiv_1904_02264.mrlOrder_antisymm`,
  `Papers.arxiv_1904_02264.mrlOrder_trans` (and `*_map_*` forms)
* `Papers.arxiv_1904_02264.momentOrder_refl`,
  `Papers.arxiv_1904_02264.momentOrder_trans`,
  `Papers.arxiv_1904_02264.momentOrder_antisymm_of_mem_interior_integrableExpSet`,
  `Papers.arxiv_1904_02264.momentOrder_antisymm_of_exists_integrable_exp`,
  `Papers.arxiv_1904_02264.momentOrder_antisymm_of_exists_integrable_exp_mul`,
  `Papers.arxiv_1904_02264.momentOrder_map_antisymm_of_mem_interior_integrableExpSet`,
  `Papers.arxiv_1904_02264.not_antisymm_momentOrder_map`
* `Papers.arxiv_1904_02264.laplaceOrder_refl`,
  `Papers.arxiv_1904_02264.laplaceOrder_antisymm`,
  `Papers.arxiv_1904_02264.laplaceOrder_trans` (and `*_map_*` forms)
* `Papers.arxiv_1904_02264.mgfOrder_refl`,
  `Papers.arxiv_1904_02264.mgfOrder_antisymm`,
  `Papers.arxiv_1904_02264.mgfOrder_trans` (and `*_map_*` forms)
* `Papers.arxiv_1904_02264.isConvolutionDominated_refl`,
  `Papers.arxiv_1904_02264.isConvolutionDominated_antisymm`,
  `Papers.arxiv_1904_02264.neg_one_pow_iteratedDeriv_laplaceRatio_chain`,
  `Papers.arxiv_1904_02264.isConvolutionDominated_trans_via_laplaceRatio`,
  `Papers.arxiv_1904_02264.isConvolutionDominated_trans` (and `*_map_*` forms)
* `Papers.arxiv_1904_02264.isIncreasingConvexOrder_refl`,
  `Papers.arxiv_1904_02264.isIncreasingConvexOrder_antisymm`,
  `Papers.arxiv_1904_02264.isIncreasingConvexOrder_trans` (and `*_map_*` forms)

## Source correspondence

Compiled source: `ManuscriptFile.tex` (`arXiv:1904.02264v5`):
* Section 4 (line 166): partial-order remarks on reflexivity, antisymmetry, and transitivity
  for the eight Section 4 stochastic orders (`≤_m`, `≤_ss`, `≤_Lt`, `≤_conv`, `≤_icx`,
  `≤_hr`, `≤_lr`, `≤_mrl`), with `≤_m` antisymmetry repaired under moment determinacy.
* Section 2, Definition 2.4(v) (line 101): duality corollaries for `≤_mgf`.

## Formalization notes

Unrestricted antisymmetry of `MomentOrder` fails due to Stieltjes moment indeterminacy (see
`Papers/arxiv-1904.02264/README.md` and `Papers/arxiv-1904.02264/MomentIndeterminacy.lean`).
This module provides the sharp repaired antisymmetry theorems under finite exponential moments
near `0` together with the random-variable counterexample `not_antisymm_momentOrder_map`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1904_02264

/-! ### Private Helpers -/

private lemma map_Iio_zero_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    (P.map X) (Iio 0) = 0 := by
  rw [Measure.map_apply_of_aemeasurable hX measurableSet_Iio]
  have hset : X ⁻¹' Iio 0 = {ω : Ω | ¬ 0 ≤ X ω} := by ext ω; simp
  rw [hset]
  exact ae_iff.mp hX0

private lemma map_Ioi_zero_of_ae_nonpos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hX0 : ∀ᵐ ω ∂P, X ω ≤ 0) :
    (P.map X) (Ioi 0) = 0 := by
  rw [Measure.map_apply_of_aemeasurable hX measurableSet_Ioi]
  have hset : X ⁻¹' Ioi 0 = {ω : Ω | ¬ X ω ≤ 0} := by ext ω; simp
  rw [hset]
  exact ae_iff.mp hX0

private lemma map_neg_map_neg (μ : Measure ℝ) : (μ.map Neg.neg).map Neg.neg = μ := by
  rw [Measure.map_map measurable_neg measurable_neg]
  have hid : (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id := by ext x; simp
  rw [hid, Measure.map_id]

private lemma zero_mem_interior_integrableExpSet_of_exists_integrable_exp_abs {μ : Measure ℝ}
    (hμ : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) μ) :
    (0 : ℝ) ∈ interior (integrableExpSet id μ) := by
  obtain ⟨a, ha, hint⟩ := hμ
  refine mem_interior.mpr
    ⟨Ioo (-a) a, ?_, isOpen_Ioo, mem_Ioo.mpr ⟨neg_lt_zero.mpr ha, ha⟩⟩
  intro t ht
  simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
  refine hint.mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  calc t * x ≤ |t * x| := le_abs_self _
    _ = |t| * |x| := abs_mul t x
    _ ≤ a * |x| := mul_le_mul_of_nonneg_right (abs_lt.mpr ht).le (abs_nonneg x)

private lemma integrableExpSet_id_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) :
    integrableExpSet id (P.map X) = integrableExpSet X P := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
  exact integrable_map_measure
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable hX

/-! ### Hazard Rate Order (`≤_hr`) -/

section HazardRateOrderAxioms

/-- Reflexivity of the full-line hazard rate order. -/
theorem hazardRateOrder_refl (μ : Measure ℝ) : HazardRateOrder μ μ := by
  rw [hazardRateOrder_iff]
  intro s t _
  exact le_of_eq (mul_comm _ _)

/-- Antisymmetry of the full-line hazard rate order on Borel probability measures. -/
theorem hazardRateOrder_antisymm {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : HazardRateOrder μ ν) (hνμ : HazardRateOrder ν μ) : μ = ν :=
  Measure.eq_of_cdf_le_cdf_le μ ν
    (stochOrderLe_iff_cdf_le.mp hμν.stochOrderLe)
    (stochOrderLe_iff_cdf_le.mp hνμ.stochOrderLe)

/-- Transitivity of the full-line hazard rate order on Borel measures on `ℝ`. -/
theorem hazardRateOrder_trans {μ ν ρ : Measure ℝ}
    (hμν : HazardRateOrder μ ν) (hνρ : HazardRateOrder ν ρ) :
    HazardRateOrder μ ρ := by
  rw [hazardRateOrder_iff]
  intro s t hst
  rcases (survivalFun_nonneg ν t).eq_or_lt with hνt0 | hνt_pos
  · have hμt_le : survivalFun μ t ≤ survivalFun ν t :=
      stochOrderLe_iff.mp hμν.stochOrderLe t
    have hμt0 : survivalFun μ t = 0 :=
      le_antisymm (hμt_le.trans_eq hνt0.symm) (survivalFun_nonneg μ t)
    rw [hμt0, zero_mul]
    exact mul_nonneg (survivalFun_nonneg μ s) (survivalFun_nonneg ρ t)
  · have hνs_pos : 0 < survivalFun ν s :=
      hνt_pos.trans_le (antitone_survivalFun ν hst)
    have h1 := (hazardRateOrder_iff.mp hμν) hst
    have h2 := (hazardRateOrder_iff.mp hνρ) hst
    have hmul :
        (survivalFun μ t * survivalFun ρ s) * (survivalFun ν t * survivalFun ν s) ≤
          (survivalFun μ s * survivalFun ρ t) * (survivalFun ν t * survivalFun ν s) := by
      have hprod := mul_le_mul h1 h2
        (mul_nonneg hνt_pos.le (survivalFun_nonneg ρ s))
        (mul_nonneg (survivalFun_nonneg μ s) hνt_pos.le)
      linarith
    exact le_of_mul_le_mul_right hmul (mul_pos hνt_pos hνs_pos)

/-- Random-variable reflexivity of the full-line hazard rate order. -/
theorem hazardRateOrder_map_refl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    HazardRateOrder (P.map X) (P.map X) :=
  hazardRateOrder_refl (P.map X)

/-- Random-variable antisymmetry of the full-line hazard rate order up to equality in
distribution. -/
theorem hazardRateOrder_map_antisymm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : HazardRateOrder (P.map X) (P.map Y)) (hYX : HazardRateOrder (P.map Y) (P.map X)) :
    P.map X = P.map Y := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  exact hazardRateOrder_antisymm hXY hYX

/-- Random-variable transitivity of the full-line hazard rate order. -/
theorem hazardRateOrder_map_trans {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Z : Ω → ℝ}
    (hXY : HazardRateOrder (P.map X) (P.map Y)) (hYZ : HazardRateOrder (P.map Y) (P.map Z)) :
    HazardRateOrder (P.map X) (P.map Z) :=
  hazardRateOrder_trans hXY hYZ

end HazardRateOrderAxioms

/-! ### Moment Order (`≤_m`) -/

section MomentOrderAxioms

/-- Reflexivity of the moment order on nonnegative-support measures. -/
theorem momentOrder_refl {μ : Measure ℝ} (hμ0 : μ (Iio 0) = 0) : MomentOrder μ μ :=
  momentOrder_iff.mpr ⟨hμ0, hμ0, fun _ ↦ le_rfl⟩

/-- Transitivity of the moment order. -/
theorem momentOrder_trans {μ ν ρ : Measure ℝ}
    (hμν : MomentOrder μ ν) (hνρ : MomentOrder ν ρ) : MomentOrder μ ρ :=
  momentOrder_iff.mpr
    ⟨hμν.measure_Iio_zero_left, hνρ.measure_Iio_zero_right,
      fun m ↦ (hμν.lintegral_pow_le m).trans (hνρ.lintegral_pow_le m)⟩

/-- Antisymmetry of the moment order under moment determinacy (finite exponential moments in a
neighborhood of `0`). -/
theorem momentOrder_antisymm_of_mem_interior_integrableExpSet {μ ν : Measure ℝ}
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ))
    (hν : (0 : ℝ) ∈ interior (integrableExpSet id ν))
    (hμν : MomentOrder μ ν) (hνμ : MomentOrder ν μ) : μ = ν := by
  have hμ_int : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) μ :=
    integrable_pow_of_mem_interior_integrableExpSet hμ
  have hν_int : ∀ m : ℕ, Integrable (fun y : ℝ ↦ y ^ m) ν :=
    integrable_pow_of_mem_interior_integrableExpSet hν
  have h1 := (momentOrder_iff_integral_pow_le
    hμν.measure_Iio_zero_left hμν.measure_Iio_zero_right hμ_int hν_int).mp hμν
  have h2 := (momentOrder_iff_integral_pow_le
    hνμ.measure_Iio_zero_left hνμ.measure_Iio_zero_right hν_int hμ_int).mp hνμ
  exact TauCeti.Measure.ext_of_forall_integral_pow_eq hμ hν fun m ↦ le_antisymm (h1 m) (h2 m)

/-- Antisymmetry of the moment order when each measure admits an integrable exponential moment
`∫ x, exp (a * |x|)` for some `a > 0`. -/
theorem momentOrder_antisymm_of_exists_integrable_exp {μ ν : Measure ℝ}
    (hμ : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) μ)
    (hν : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) ν)
    (hμν : MomentOrder μ ν) (hνμ : MomentOrder ν μ) : μ = ν :=
  momentOrder_antisymm_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_of_exists_integrable_exp_abs hμ)
    (zero_mem_interior_integrableExpSet_of_exists_integrable_exp_abs hν)
    hμν hνμ

/-- Antisymmetry of the moment order when each nonnegative-support measure admits a positive
exponential moment `∫ x, exp (a * x)` for some `a > 0`. -/
theorem momentOrder_antisymm_of_exists_integrable_exp_mul {μ ν : Measure ℝ}
    (hμ : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * x)) μ)
    (hν : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * x)) ν)
    (hμν : MomentOrder μ ν) (hνμ : MomentOrder ν μ) : μ = ν := by
  have to_abs : ∀ {ρ : Measure ℝ}, ρ (Iio 0) = 0 →
      (∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * x)) ρ) →
      ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) ρ := by
    rintro ρ hρ0 ⟨a, ha, hint⟩
    refine ⟨a, ha, hint.congr ?_⟩
    have hae : ∀ᵐ x ∂ρ, 0 ≤ x := by
      have hset : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by ext x; simp
      rw [ae_iff, hset]
      exact hρ0
    filter_upwards [hae] with x hx
    rw [abs_of_nonneg hx]
  exact momentOrder_antisymm_of_exists_integrable_exp
    (to_abs hμν.measure_Iio_zero_left hμ)
    (to_abs hμν.measure_Iio_zero_right hν) hμν hνμ

/-- Random-variable reflexivity of the moment order for almost surely nonnegative variables. -/
theorem momentOrder_map_refl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    MomentOrder (P.map X) (P.map X) :=
  momentOrder_refl (map_Iio_zero_of_ae_nonneg hX hX0)

/-- Random-variable transitivity of the moment order. -/
theorem momentOrder_map_trans {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Z : Ω → ℝ}
    (hXY : MomentOrder (P.map X) (P.map Y)) (hYZ : MomentOrder (P.map Y) (P.map Z)) :
    MomentOrder (P.map X) (P.map Z) :=
  momentOrder_trans hXY hYZ

/-- Random-variable antisymmetry of the moment order up to equality in distribution under finite
exponential moments near `0`. -/
theorem momentOrder_map_antisymm_of_mem_interior_integrableExpSet
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hX_exp : (0 : ℝ) ∈ interior (integrableExpSet X P))
    (hY_exp : (0 : ℝ) ∈ interior (integrableExpSet Y P))
    (hXY : MomentOrder (P.map X) (P.map Y)) (hYX : MomentOrder (P.map Y) (P.map X)) :
    P.map X = P.map Y :=
  momentOrder_antisymm_of_mem_interior_integrableExpSet
    (by rwa [integrableExpSet_id_map hX])
    (by rwa [integrableExpSet_id_map hY])
    hXY hYX

/-- Random-variable antisymmetry of the moment order up to equality in distribution when each
variable has an integrable exponential moment `E[exp(a * |·|)]` for some `a > 0`. -/
theorem momentOrder_map_antisymm_of_exists_integrable_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hX_exp : ∃ a : ℝ, 0 < a ∧ Integrable (fun ω ↦ Real.exp (a * |X ω|)) P)
    (hY_exp : ∃ a : ℝ, 0 < a ∧ Integrable (fun ω ↦ Real.exp (a * |Y ω|)) P)
    (hXY : MomentOrder (P.map X) (P.map Y)) (hYX : MomentOrder (P.map Y) (P.map X)) :
    P.map X = P.map Y := by
  have hX' : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) (P.map X) := by
    obtain ⟨a, ha, hint⟩ := hX_exp
    refine ⟨a, ha, (integrable_map_measure ?_ hX).mpr hint⟩
    exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_abs)).aestronglyMeasurable
  have hY' : ∃ a : ℝ, 0 < a ∧ Integrable (fun y : ℝ ↦ Real.exp (a * |y|)) (P.map Y) := by
    obtain ⟨a, ha, hint⟩ := hY_exp
    refine ⟨a, ha, (integrable_map_measure ?_ hY).mpr hint⟩
    exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_abs)).aestronglyMeasurable
  exact momentOrder_antisymm_of_exists_integrable_exp hX' hY' hXY hYX

/-- Random-variable counterexample showing that unrestricted antisymmetry of the moment order fails
even for strictly positive random variables with finite moments of all orders on a single
probability space. -/
theorem not_antisymm_momentOrder_map :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : Ω → ℝ), AEMeasurable X P ∧ AEMeasurable Y P ∧
        (∀ᵐ ω ∂P, 0 < X ω) ∧ (∀ᵐ ω ∂P, 0 < Y ω) ∧
        (∀ m : ℕ, Integrable (fun ω ↦ X ω ^ m) P) ∧
        (∀ m : ℕ, Integrable (fun ω ↦ Y ω ^ m) P) ∧
        MomentOrder (P.map X) (P.map Y) ∧ MomentOrder (P.map Y) (P.map X) ∧
        P.map X ≠ P.map Y := by
  have := isProbabilityMeasure_heydeLogNormalMeasure
  have := isProbabilityMeasure_heydePerturbedMeasure
  let P : Measure (ℝ × ℝ) := heydeLogNormalMeasure.prod heydePerturbedMeasure
  have hmapX : P.map Prod.fst = heydeLogNormalMeasure := by
    simp [P]
  have hmapY : P.map Prod.snd = heydePerturbedMeasure := by
    simp [P]
  refine ⟨ℝ × ℝ, inferInstance, P, inferInstance, Prod.fst, Prod.snd,
    measurable_fst.aemeasurable, measurable_snd.aemeasurable, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpos : ∀ᵐ x ∂heydeLogNormalMeasure, 0 < x := by
      have hset : {x : ℝ | ¬ 0 < x} = Iic 0 := by ext x; simp
      rw [ae_iff, hset]
      exact heydeLogNormalMeasure_Iic_zero
    have hcomp : ∀ᵐ x ∂P.map Prod.fst, 0 < x := by rwa [hmapX]
    exact ae_of_ae_map measurable_fst.aemeasurable hcomp
  · have hpos : ∀ᵐ y ∂heydePerturbedMeasure, 0 < y := by
      have hset : {y : ℝ | ¬ 0 < y} = Iic 0 := by ext y; simp
      rw [ae_iff, hset]
      exact heydePerturbedMeasure_Iic_zero
    have hcomp : ∀ᵐ y ∂P.map Prod.snd, 0 < y := by rwa [hmapY]
    exact ae_of_ae_map measurable_snd.aemeasurable hcomp
  · intro m
    have hint : Integrable (fun x : ℝ ↦ x ^ m) (P.map Prod.fst) := by
      rw [hmapX]
      exact integrable_pow_heydeLogNormalMeasure m
    exact (integrable_map_measure (continuous_pow m).aestronglyMeasurable
      measurable_fst.aemeasurable).mp hint
  · intro m
    have hint : Integrable (fun y : ℝ ↦ y ^ m) (P.map Prod.snd) := by
      rw [hmapY]
      exact integrable_pow_heydePerturbedMeasure m
    exact (integrable_map_measure (continuous_pow m).aestronglyMeasurable
      measurable_snd.aemeasurable).mp hint
  · rw [hmapX, hmapY]
    exact momentOrder_heydeLogNormal_heydePerturbed
  · rw [hmapX, hmapY]
    exact momentOrder_heydePerturbed_heydeLogNormal
  · rw [hmapX, hmapY]
    exact heydeLogNormalMeasure_ne_heydePerturbedMeasure

end MomentOrderAxioms

/-! ### Laplace Transform Order (`≤_Lt`) and MGF Order (`≤_mgf`) -/

section LaplaceAndMgfOrderAxioms

/-- Reflexivity of the Laplace transform order on nonnegative-support measures. -/
theorem laplaceOrder_refl {μ : Measure ℝ} (hμ0 : μ (Iio 0) = 0) : LaplaceOrder μ μ :=
  laplaceOrder_iff.mpr ⟨hμ0, hμ0, fun _ _ ↦ le_rfl⟩

/-- Antisymmetry of the Laplace transform order on Borel probability measures. -/
theorem laplaceOrder_antisymm {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : LaplaceOrder μ ν) (hνμ : LaplaceOrder ν μ) : μ = ν :=
  measure_ext_of_forall_mgf_neg_eq
    (fun _ hs ↦ integrable_exp_neg_mul_of_Iio_zero hμν.measure_Iio_zero_left hs)
    (fun _ hs ↦ integrable_exp_neg_mul_of_Iio_zero hμν.measure_Iio_zero_right hs)
    (fun _ hs ↦ le_antisymm (hνμ.mgf_neg_le hs) (hμν.mgf_neg_le hs))

/-- Transitivity of the Laplace transform order. -/
theorem laplaceOrder_trans {μ ν ρ : Measure ℝ}
    (hμν : LaplaceOrder μ ν) (hνρ : LaplaceOrder ν ρ) : LaplaceOrder μ ρ :=
  laplaceOrder_iff.mpr
    ⟨hμν.measure_Iio_zero_left, hνρ.measure_Iio_zero_right,
      fun _ hs ↦ (hνρ.mgf_neg_le hs).trans (hμν.mgf_neg_le hs)⟩

/-- Random-variable reflexivity of the Laplace transform order for almost surely nonnegative
variables. -/
theorem laplaceOrder_map_refl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    LaplaceOrder (P.map X) (P.map X) :=
  laplaceOrder_refl (map_Iio_zero_of_ae_nonneg hX hX0)

/-- Random-variable antisymmetry of the Laplace transform order up to equality in distribution. -/
theorem laplaceOrder_map_antisymm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : LaplaceOrder (P.map X) (P.map Y)) (hYX : LaplaceOrder (P.map Y) (P.map X)) :
    P.map X = P.map Y := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  exact laplaceOrder_antisymm hXY hYX

/-- Random-variable transitivity of the Laplace transform order. -/
theorem laplaceOrder_map_trans {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Z : Ω → ℝ}
    (hXY : LaplaceOrder (P.map X) (P.map Y)) (hYZ : LaplaceOrder (P.map Y) (P.map Z)) :
    LaplaceOrder (P.map X) (P.map Z) :=
  laplaceOrder_trans hXY hYZ

/-- Reflexivity of the moment generating function order on nonpositive-support measures. -/
theorem mgfOrder_refl {μ : Measure ℝ} (hμ0 : μ (Ioi 0) = 0) : MgfOrder μ μ :=
  mgfOrder_iff.mpr ⟨hμ0, hμ0, fun _ _ ↦ le_rfl⟩

/-- Antisymmetry of the moment generating function order on Borel probability measures, obtained
by negation duality from `laplaceOrder_antisymm`. -/
theorem mgfOrder_antisymm {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : MgfOrder μ ν) (hνμ : MgfOrder ν μ) : μ = ν := by
  have : IsProbabilityMeasure (μ.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hneg : ν.map Neg.neg = μ.map Neg.neg :=
    laplaceOrder_antisymm
      (mgfOrder_iff_laplaceOrder_neg.mp hμν)
      (mgfOrder_iff_laplaceOrder_neg.mp hνμ)
  calc μ = (μ.map Neg.neg).map Neg.neg := (map_neg_map_neg μ).symm
    _ = (ν.map Neg.neg).map Neg.neg := by rw [hneg]
    _ = ν := map_neg_map_neg ν

/-- Transitivity of the moment generating function order, obtained by negation duality from
`laplaceOrder_trans`. -/
theorem mgfOrder_trans {μ ν ρ : Measure ℝ}
    (hμν : MgfOrder μ ν) (hνρ : MgfOrder ν ρ) : MgfOrder μ ρ :=
  mgfOrder_iff_laplaceOrder_neg.mpr
    (laplaceOrder_trans
      (mgfOrder_iff_laplaceOrder_neg.mp hνρ)
      (mgfOrder_iff_laplaceOrder_neg.mp hμν))

/-- Random-variable reflexivity of the moment generating function order for almost surely
nonpositive variables. -/
theorem mgfOrder_map_refl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hX0 : ∀ᵐ ω ∂P, X ω ≤ 0) :
    MgfOrder (P.map X) (P.map X) :=
  mgfOrder_refl (map_Ioi_zero_of_ae_nonpos hX hX0)

/-- Random-variable antisymmetry of the moment generating function order up to equality in
distribution. -/
theorem mgfOrder_map_antisymm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : MgfOrder (P.map X) (P.map Y)) (hYX : MgfOrder (P.map Y) (P.map X)) :
    P.map X = P.map Y := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  exact mgfOrder_antisymm hXY hYX

/-- Random-variable transitivity of the moment generating function order. -/
theorem mgfOrder_map_trans {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Z : Ω → ℝ}
    (hXY : MgfOrder (P.map X) (P.map Y)) (hYZ : MgfOrder (P.map Y) (P.map Z)) :
    MgfOrder (P.map X) (P.map Z) :=
  mgfOrder_trans hXY hYZ

end LaplaceAndMgfOrderAxioms

/-! ### Convolution Order (`≤_conv`) -/

section ConvolutionOrderAxioms

/-- Reflexivity of the convolution order for `SFinite` Borel measures on `ℝ`. -/
theorem isConvolutionDominated_refl (μ : Measure ℝ) [SFinite μ] :
    IsConvolutionDominated μ μ :=
  IsConvolutionDominated.refl μ

/-- Antisymmetry of the convolution order on Borel probability measures. -/
theorem isConvolutionDominated_antisymm {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : IsConvolutionDominated μ ν) (hνμ : IsConvolutionDominated ν μ) : μ = ν :=
  Measure.eq_of_cdf_le_cdf_le μ ν
    (stochOrderLe_iff_cdf_le.mp
      (stochOrderLe_iff_isStochasticallyDominated.mpr hμν.isStochasticallyDominated))
    (stochOrderLe_iff_cdf_le.mp
      (stochOrderLe_iff_isStochasticallyDominated.mpr hνμ.isStochasticallyDominated))

/-- Antisymmetry of the convolution order proved via complete monotonicity of the Laplace-transform
ratio on `(0, ∞)`, when both probability measures have finite Laplace transforms on `(0, ∞)`. -/
theorem isConvolutionDominated_antisymm_via_laplaceRatio {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) μ)
    (hν : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) ν)
    (hμν : IsConvolutionDominated μ ν) (hνμ : IsConvolutionDominated ν μ) : μ = ν := by
  have hcm₁ := (isConvolutionDominated_iff_isCompletelyMonotoneOnIoi hμ hν).mp hμν
  have hcm₂ := (isConvolutionDominated_iff_isCompletelyMonotoneOnIoi hν hμ).mp hνμ
  refine measure_ext_of_forall_mgf_neg_eq hμ hν fun s hs ↦ ?_
  have hpos_μ : 0 < mgf id μ (-s) := mgf_pos (by simpa [id_eq] using hμ s hs)
  have hpos_ν : 0 < mgf id ν (-s) := mgf_pos (by simpa [id_eq] using hν s hs)
  have hlim₁ : Tendsto (laplaceRatio μ ν) (𝓝[>] 0) (𝓝 1) := by
    rw [laplaceRatio_def, ← div_one (1 : ℝ)]
    exact (tendsto_mgf_neg_nhdsGT_zero hν).div (tendsto_mgf_neg_nhdsGT_zero hμ) one_ne_zero
  have hlim₂ : Tendsto (laplaceRatio ν μ) (𝓝[>] 0) (𝓝 1) := by
    rw [laplaceRatio_def, ← div_one (1 : ℝ)]
    exact (tendsto_mgf_neg_nhdsGT_zero hμ).div (tendsto_mgf_neg_nhdsGT_zero hν) one_ne_zero
  have hanti : ∀ {f : ℝ → ℝ}, TauCeti.IsCompletelyMonotoneOnIoi f → AntitoneOn f (Ioi 0) :=
    fun hf t ht s hs hts ↦ by
      have h := (hf.isCompletelyMonotone_comp_add_const ht).antitoneOn
        (le_rfl : (0 : ℝ) ≤ 0) (sub_nonneg.mpr hts) (sub_nonneg.mpr hts)
      simpa [zero_add, sub_add_cancel] using h
  have hle₁ : laplaceRatio μ ν s ≤ 1 :=
    ge_of_tendsto hlim₁ <|
      Filter.eventually_of_mem (Ioo_mem_nhdsGT hs) fun t ht ↦ hanti hcm₁ ht.1 hs ht.2.le
  have hle₂ : laplaceRatio ν μ s ≤ 1 :=
    ge_of_tendsto hlim₂ <|
      Filter.eventually_of_mem (Ioo_mem_nhdsGT hs) fun t ht ↦ hanti hcm₂ ht.1 hs ht.2.le
  rw [laplaceRatio_apply, div_le_one hpos_μ] at hle₁
  rw [laplaceRatio_apply, div_le_one hpos_ν] at hle₂
  exact le_antisymm hle₂ hle₁

/-- Leibniz-rule expansion for the signed `n`-th derivative of the Laplace-transform ratio chain
`laplaceRatio μ ρ = laplaceRatio μ ν * laplaceRatio ν ρ` on `(0, ∞)`. -/
theorem neg_one_pow_iteratedDeriv_laplaceRatio_chain {μ ν ρ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) μ)
    (hν : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) ν)
    (hρ : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) ρ)
    (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (-1 : ℝ) ^ n * iteratedDeriv n (laplaceRatio μ ρ) s =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) *
          ((-1 : ℝ) ^ k * iteratedDeriv k (laplaceRatio μ ν) s) *
          ((-1 : ℝ) ^ (n - k) * iteratedDeriv (n - k) (laplaceRatio ν ρ) s) := by
  have hev : laplaceRatio μ ρ =ᶠ[𝓝 s] (laplaceRatio μ ν * laplaceRatio ν ρ) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun t ht ↦ laplaceRatio_mul_chain hν ht
  have h1 : ContDiffAt ℝ (n : WithTop ℕ∞) (laplaceRatio μ ν) s :=
    ((contDiffOn_Ioi_laplaceRatio hμ hν).contDiffAt (isOpen_Ioi.mem_nhds hs)).of_le
      (by exact_mod_cast le_top)
  have h2 : ContDiffAt ℝ (n : WithTop ℕ∞) (laplaceRatio ν ρ) s :=
    ((contDiffOn_Ioi_laplaceRatio hν hρ).contDiffAt (isOpen_Ioi.mem_nhds hs)).of_le
      (by exact_mod_cast le_top)
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_mul h1 h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsign : (-1 : ℝ) ^ n = (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkn]
  rw [hsign]
  ring

/-- Transitivity of the convolution order proved via complete monotonicity of Laplace-transform
ratios and the Leibniz rule for higher derivatives. -/
theorem isConvolutionDominated_trans_via_laplaceRatio {μ ν ρ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hμ : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) μ)
    (hν : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) ν)
    (hρ : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) ρ)
    (hμν : IsConvolutionDominated μ ν) (hνρ : IsConvolutionDominated ν ρ) :
    IsConvolutionDominated μ ρ := by
  have h1 := (isConvolutionDominated_iff_forall_iteratedDeriv_laplaceRatio hμ hν).mp hμν
  have h2 := (isConvolutionDominated_iff_forall_iteratedDeriv_laplaceRatio hν hρ).mp hνρ
  refine (isConvolutionDominated_iff_forall_iteratedDeriv_laplaceRatio hμ hρ).mpr fun n s hs ↦ ?_
  rw [neg_one_pow_iteratedDeriv_laplaceRatio_chain hμ hν hρ n hs]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (h1 k s hs)) (h2 (n - k) s hs)

/-- General transitivity of the convolution order without Laplace-integrability assumptions. -/
theorem isConvolutionDominated_trans {μ ν ρ : Measure ℝ}
    (hμν : IsConvolutionDominated μ ν) (hνρ : IsConvolutionDominated ν ρ) :
    IsConvolutionDominated μ ρ :=
  hμν.trans hνρ

/-- Random-variable reflexivity of the convolution order. -/
theorem isConvolutionDominated_map_refl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    IsConvolutionDominated (P.map X) (P.map X) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  exact isConvolutionDominated_refl (P.map X)

/-- Random-variable antisymmetry of the convolution order up to equality in distribution. -/
theorem isConvolutionDominated_map_antisymm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IsConvolutionDominated (P.map X) (P.map Y))
    (hYX : IsConvolutionDominated (P.map Y) (P.map X)) :
    P.map X = P.map Y := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  exact isConvolutionDominated_antisymm hXY hYX

/-- Random-variable transitivity of the convolution order. -/
theorem isConvolutionDominated_map_trans {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Z : Ω → ℝ}
    (hXY : IsConvolutionDominated (P.map X) (P.map Y))
    (hYZ : IsConvolutionDominated (P.map Y) (P.map Z)) :
    IsConvolutionDominated (P.map X) (P.map Z) :=
  isConvolutionDominated_trans hXY hYZ

end ConvolutionOrderAxioms

/-! ### Increasing Convex Order (`≤_icx`) -/

section IncreasingConvexOrderAxioms

/-- Reflexivity of the increasing convex order on measures with finite first moment. -/
theorem isIncreasingConvexOrder_refl {μ : Measure ℝ} (hμ : HasFiniteFirstMoment μ) :
    IsIncreasingConvexOrder μ μ :=
  IsIncreasingConvexOrder.refl hμ

/-- Antisymmetry of the increasing convex order on Borel measures on `ℝ`. -/
theorem isIncreasingConvexOrder_antisymm {μ ν : Measure ℝ}
    (hμν : IsIncreasingConvexOrder μ ν) (hνμ : IsIncreasingConvexOrder ν μ) : μ = ν := by
  obtain ⟨hμ_prob, hμ_int⟩ := hasFiniteFirstMoment_iff.mp hμν.hasFiniteFirstMoment_left
  obtain ⟨hν_prob, hν_int⟩ := hasFiniteFirstMoment_iff.mp hμν.hasFiniteFirstMoment_right
  have := hμ_prob
  have := hν_prob
  have h1 : ∀ x : ℝ, callPriceMeasure μ x ≤ callPriceMeasure ν x :=
    ((tfae_isIncreasingConvexOrder_real hμ_int hν_int).out 1 3).mp hμν
  have h2 : ∀ x : ℝ, callPriceMeasure ν x ≤ callPriceMeasure μ x :=
    ((tfae_isIncreasingConvexOrder_real hν_int hμ_int).out 1 3).mp hνμ
  exact Measure.eq_of_callPriceMeasure_eq hμ_int hν_int fun x ↦ le_antisymm (h1 x) (h2 x)

/-- Transitivity of the increasing convex order. -/
theorem isIncreasingConvexOrder_trans {μ ν ρ : Measure ℝ}
    (hμν : IsIncreasingConvexOrder μ ν) (hνρ : IsIncreasingConvexOrder ν ρ) :
    IsIncreasingConvexOrder μ ρ :=
  hμν.trans hνρ

/-- Random-variable reflexivity of the increasing convex order for integrable variables. -/
theorem isIncreasingConvexOrder_map_refl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P) :
    IsIncreasingConvexOrder (P.map X) (P.map X) := by
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hprob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hXm).mpr inferInstance
  have hint : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hXm).mpr hX
  exact isIncreasingConvexOrder_refl (hasFiniteFirstMoment_iff.mpr ⟨hprob, hint⟩)

/-- Random-variable antisymmetry of the increasing convex order up to equality in distribution. -/
theorem isIncreasingConvexOrder_map_antisymm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ}
    (hXY : IsIncreasingConvexOrder (P.map X) (P.map Y))
    (hYX : IsIncreasingConvexOrder (P.map Y) (P.map X)) :
    P.map X = P.map Y :=
  isIncreasingConvexOrder_antisymm hXY hYX

/-- Random-variable transitivity of the increasing convex order. -/
theorem isIncreasingConvexOrder_map_trans {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Z : Ω → ℝ}
    (hXY : IsIncreasingConvexOrder (P.map X) (P.map Y))
    (hYZ : IsIncreasingConvexOrder (P.map Y) (P.map Z)) :
    IsIncreasingConvexOrder (P.map X) (P.map Z) :=
  isIncreasingConvexOrder_trans hXY hYZ

end IncreasingConvexOrderAxioms

/-! ### Starshaped Order (`≤_ss`) -/

section StarshapedOrderAxioms

/-- Reflexivity of the starshaped order on nonnegative-support measures. -/
theorem starshapedOrder_refl {μ : Measure ℝ} (hμ0 : μ (Iio 0) = 0) :
    StarshapedOrder μ μ :=
  starshapedOrder_iff.mpr ⟨hμ0, hμ0, fun _ _ ↦ le_rfl⟩

/-- Transitivity of the starshaped order. -/
theorem starshapedOrder_trans {μ ν ρ : Measure ℝ}
    (hμν : StarshapedOrder μ ν) (hνρ : StarshapedOrder ν ρ) :
    StarshapedOrder μ ρ :=
  starshapedOrder_iff.mpr
    ⟨hμν.measure_Iio_zero_left, hνρ.measure_Iio_zero_right,
      fun _ hg ↦ (hμν.lintegral_le hg).trans (hνρ.lintegral_le hg)⟩

/-- Antisymmetry of the starshaped order on Borel probability measures with finite first moments. -/
theorem starshapedOrder_antisymm {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_int : Integrable id μ)
    (hμν : StarshapedOrder μ ν) (hνμ : StarshapedOrder ν μ) : μ = ν := by
  have hμ0 : μ (Iio 0) = 0 := hμν.measure_Iio_zero_left
  have hν0 : ν (Iio 0) = 0 := hμν.measure_Iio_zero_right
  have h1 := (starshapedOrder_iff_forall_setLIntegral_Ici hμ0 hν0).mp hμν
  have h2 := (starshapedOrder_iff_forall_setLIntegral_Ici hν0 hμ0).mp hνμ
  have htail : ∀ x : ℝ, 0 ≤ x →
      ∫⁻ t in Ici x, ENNReal.ofReal t ∂μ = ∫⁻ t in Ici x, ENNReal.ofReal t ∂ν :=
    fun x hx ↦ le_antisymm (h1 x hx) (h2 x hx)
  set μ' : Measure ℝ := μ.withDensity (fun t ↦ ENNReal.ofReal t)
  set ν' : Measure ℝ := ν.withDensity (fun t ↦ ENNReal.ofReal t)
  have hmeas_ofReal : Measurable (fun t : ℝ ↦ ENNReal.ofReal t) :=
    ENNReal.measurable_ofReal
  have hfin_μ' : IsFiniteMeasure μ' := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ t, ENNReal.ofReal t ∂μ
        ≤ ∫⁻ t, ‖t‖ₑ ∂μ := by
            refine lintegral_mono fun t ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (le_abs_self t)
      _ < ⊤ := hμ_int.hasFiniteIntegral
  have hwd_zero : ∀ (m : Measure ℝ) (s : Set ℝ), s ⊆ Iic 0 →
      (m.withDensity (fun t ↦ ENNReal.ofReal t)) s = 0 := by
    intro m s hs
    have hsub : (m.withDensity (fun t ↦ ENNReal.ofReal t)) s ≤
        (m.withDensity (fun t ↦ ENNReal.ofReal t)) (Iic 0) := measure_mono hs
    refine le_antisymm (hsub.trans ?_) zero_le
    rw [withDensity_apply _ measurableSet_Iic]
    refine le_of_eq ?_
    calc ∫⁻ t in Iic (0 : ℝ), ENNReal.ofReal t ∂m
        = ∫⁻ _ in Iic (0 : ℝ), (0 : ℝ≥0∞) ∂m :=
            setLIntegral_congr_fun measurableSet_Iic fun t ht ↦ ENNReal.ofReal_of_nonpos ht
      _ = 0 := by simp
  have hμ'_eq : μ' = ν' := by
    refine Measure.ext_of_Ici μ' ν' fun a ↦ ?_
    by_cases ha : 0 ≤ a
    · rw [withDensity_apply _ measurableSet_Ici, withDensity_apply _ measurableSet_Ici]
      exact htail a ha
    · have ha' : a < 0 := lt_of_not_ge ha
      have hunion : Ici a = Ico a 0 ∪ Ici 0 := (Ico_union_Ici_eq_Ici ha'.le).symm
      have hdisj : Disjoint (Ico a 0) (Ici 0) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2 h2
      rw [hunion, measure_union hdisj measurableSet_Ici, measure_union hdisj measurableSet_Ici,
        hwd_zero μ (Ico a 0) (fun _ hx ↦ hx.2.le), hwd_zero ν (Ico a 0) (fun _ hx ↦ hx.2.le),
        zero_add, zero_add, withDensity_apply _ measurableSet_Ici,
        withDensity_apply _ measurableSet_Ici]
      exact htail 0 le_rfl
  have hIoi_eq : ∀ s : Set ℝ, MeasurableSet s → s ⊆ Ioi 0 → μ s = ν s := by
    intro s hs hsub
    have hmeas_inv : Measurable (fun t : ℝ ↦ ENNReal.ofReal t⁻¹) :=
      ENNReal.measurable_ofReal.comp measurable_inv
    have hrec : ∀ m : Measure ℝ,
        m s = ∫⁻ t in s, ENNReal.ofReal t⁻¹ ∂(m.withDensity (fun t ↦ ENNReal.ofReal t)) := by
      intro m
      rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hmeas_ofReal hmeas_inv hs]
      calc m s = ∫⁻ _ in s, (1 : ℝ≥0∞) ∂m := by rw [setLIntegral_const, one_mul]
        _ = ∫⁻ t in s, ENNReal.ofReal t * ENNReal.ofReal t⁻¹ ∂m := by
              refine setLIntegral_congr_fun hs fun t ht ↦ ?_
              have ht_pos : 0 < t := hsub ht
              rw [← ENNReal.ofReal_mul ht_pos.le, mul_inv_cancel₀ ht_pos.ne', ENNReal.ofReal_one]
    rw [hrec μ, hrec ν]
    exact congrArg (fun m ↦ ∫⁻ t in s, ENNReal.ofReal t⁻¹ ∂m) hμ'_eq
  have hzero_eq : μ {0} = ν {0} := by
    have hpart : ∀ (m : Measure ℝ) [IsProbabilityMeasure m], m (Iio 0) = 0 →
        m {0} + m (Ioi 0) = 1 := by
      intro m _ hm0
      have huniv : (Iio (0 : ℝ) ∪ {0}) ∪ Ioi 0 = univ := by
        ext t; simp only [mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, mem_univ, iff_true]
        exact lt_trichotomy t 0 |> fun h ↦ by rcases h with h | h | h <;> tauto
      have h1_disj : Disjoint (Iio (0 : ℝ)) {0} := by
        rw [Set.disjoint_left]; intro t ht h0; exact lt_irrefl 0 (h0 ▸ ht)
      have h2_disj : Disjoint (Iio (0 : ℝ) ∪ {0}) (Ioi 0) := by
        rw [Set.disjoint_left]; intro t ht1 ht2
        rcases ht1 with hlt | heq
        · exact lt_asymm hlt ht2
        · exact lt_irrefl 0 (heq ▸ ht2)
      have hsum : m ((Iio (0 : ℝ) ∪ {0}) ∪ Ioi 0) = 1 := by rw [huniv, measure_univ]
      rw [measure_union h2_disj measurableSet_Ioi,
        measure_union h1_disj (measurableSet_singleton 0), hm0, zero_add] at hsum
      exact hsum
    have hμ_sum := hpart μ hμ0
    have hν_sum := hpart ν hν0
    rw [hIoi_eq (Ioi 0) measurableSet_Ioi Subset.rfl] at hμ_sum
    exact (ENNReal.add_left_inj (measure_ne_top ν (Ioi 0))).mp (hμ_sum.trans hν_sum.symm)
  ext s hs
  have hdecomp : s = (s ∩ Iio 0) ∪ (s ∩ {0}) ∪ (s ∩ Ioi 0) := by
    ext t
    simp only [mem_union, mem_inter_iff, mem_Iio, mem_singleton_iff, mem_Ioi]
    constructor
    · intro hts
      rcases lt_trichotomy t 0 with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨hts, hlt⟩)
      · exact Or.inl (Or.inr ⟨hts, heq⟩)
      · exact Or.inr ⟨hts, hgt⟩
    · rintro ((⟨hts, _⟩ | ⟨hts, _⟩) | ⟨hts, _⟩) <;> exact hts
  have hd1 : Disjoint (s ∩ Iio 0) (s ∩ {0}) := by
    rw [Set.disjoint_left]; intro t h1 h2; exact lt_irrefl 0 (h2.2 ▸ h1.2)
  have hd2 : Disjoint ((s ∩ Iio 0) ∪ (s ∩ {0})) (s ∩ Ioi 0) := by
    rw [Set.disjoint_left]; intro t h1 h2
    rcases h1 with hlt | heq
    · exact lt_asymm hlt.2 h2.2
    · exact lt_irrefl 0 (heq.2 ▸ h2.2)
  rw [hdecomp, measure_union hd2 (hs.inter measurableSet_Ioi),
    measure_union hd1 (hs.inter (measurableSet_singleton 0)),
    measure_union hd2 (hs.inter measurableSet_Ioi),
    measure_union hd1 (hs.inter (measurableSet_singleton 0))]
  have hlt_eq : μ (s ∩ Iio 0) = ν (s ∩ Iio 0) := by
    rw [measure_mono_null inter_subset_right hμ0, measure_mono_null inter_subset_right hν0]
  have hgt_eq : μ (s ∩ Ioi 0) = ν (s ∩ Ioi 0) :=
    hIoi_eq (s ∩ Ioi 0) (hs.inter measurableSet_Ioi) inter_subset_right
  have hpt_eq : μ (s ∩ {0}) = ν (s ∩ {0}) := by
    by_cases h0s : (0 : ℝ) ∈ s
    · have : s ∩ {0} = {0} := by ext t; simp [h0s]
      rw [this, hzero_eq]
    · have : s ∩ {0} = ∅ := by ext t; simp [h0s]
      rw [this, measure_empty, measure_empty]
  rw [hlt_eq, hpt_eq, hgt_eq]

/-- Random-variable reflexivity of the starshaped order for almost surely nonnegative variables. -/
theorem starshapedOrder_map_refl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    StarshapedOrder (P.map X) (P.map X) :=
  starshapedOrder_refl (map_Iio_zero_of_ae_nonneg hX hX0)

/-- Random-variable transitivity of the starshaped order. -/
theorem starshapedOrder_map_trans {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Z : Ω → ℝ}
    (hXY : StarshapedOrder (P.map X) (P.map Y))
    (hYZ : StarshapedOrder (P.map Y) (P.map Z)) :
    StarshapedOrder (P.map X) (P.map Z) :=
  starshapedOrder_trans hXY hYZ

/-- Random-variable antisymmetry of the starshaped order up to equality in distribution for
integrable variables. -/
theorem starshapedOrder_map_antisymm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Integrable X P) (hY : AEMeasurable Y P)
    (hXY : StarshapedOrder (P.map X) (P.map Y)) (hYX : StarshapedOrder (P.map Y) (P.map X)) :
    P.map X = P.map Y := by
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hXm).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  exact starshapedOrder_antisymm
    ((integrable_map_measure aestronglyMeasurable_id hXm).mpr hX) hXY hYX

end StarshapedOrderAxioms

/-! ### Likelihood Ratio Order (`≤_lr`) -/

section LikelihoodRatioOrderAxioms

/-- Reflexivity of the likelihood ratio order. -/
theorem likelihoodRatioOrder_refl (μ : Measure ℝ) : LikelihoodRatioOrder μ μ := by
  rw [likelihoodRatioOrder_iff]
  intro A B _ _ _
  exact le_of_eq (mul_comm _ _)

/-- Antisymmetry of the likelihood ratio order on Borel probability measures. -/
theorem likelihoodRatioOrder_antisymm {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : LikelihoodRatioOrder μ ν) (hνμ : LikelihoodRatioOrder ν μ) : μ = ν :=
  hazardRateOrder_antisymm hμν.hazardRateOrder hνμ.hazardRateOrder

/-- Transitivity of the likelihood ratio order when the intermediate measure is a Borel
probability measure. -/
theorem likelihoodRatioOrder_trans {μ ν ρ : Measure ℝ}
    [IsProbabilityMeasure ν]
    (hμν : LikelihoodRatioOrder μ ν) (hνρ : LikelihoodRatioOrder ν ρ) :
    LikelihoodRatioOrder μ ρ := by
  rw [likelihoodRatioOrder_iff]
  intro A B hA hB hAB
  by_cases hAe : A = ∅
  · subst hAe; simp
  by_cases hBe : B = ∅
  · subst hBe; simp
  have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hAe
  have hBne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr hBe
  by_cases hνA : ν A = 0
  · by_cases hνB : ν B = 0
    · obtain ⟨b₀, hb₀⟩ := hBne
      have hAbdd : BddAbove A := ⟨b₀, fun a ha ↦ hAB a ha b₀ hb₀⟩
      set c : ℝ := sSup A
      have hAc : ∀ a ∈ A, a ≤ c := fun a ha ↦ le_csSup hAbdd ha
      have hcB : ∀ b ∈ B, c ≤ b := fun b hb ↦ csSup_le hAne fun a ha ↦ hAB a ha b hb
      have hpart : ν (Iio c) + ν {c} + ν (Ioi c) = 1 := by
        have huniv : (Iio c ∪ {c}) ∪ Ioi c = univ := by
          ext t; simp only [mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, mem_univ, iff_true]
          rcases lt_trichotomy t c with h | h | h <;> tauto
        have hd1 : Disjoint (Iio c) {c} := by
          rw [Set.disjoint_left]; intro t h1 h2; exact lt_irrefl c (h2 ▸ h1)
        have hd2 : Disjoint (Iio c ∪ {c}) (Ioi c) := by
          rw [Set.disjoint_left]; intro t h1 h2
          rcases h1 with hlt | heq
          · exact lt_asymm hlt h2
          · exact lt_irrefl c (heq ▸ h2)
        have hsum : ν ((Iio c ∪ {c}) ∪ Ioi c) = 1 := by rw [huniv, measure_univ]
        rwa [measure_union hd2 measurableSet_Ioi,
          measure_union hd1 (measurableSet_singleton c)] at hsum
      by_cases hlt : ν (Iio c) ≠ 0
      · have h1 := (likelihoodRatioOrder_iff.mp hμν) measurableSet_Iio hB
          (fun x hx b hb ↦ le_trans (le_of_lt hx) (hcB b hb))
        rw [hνB, mul_zero] at h1
        have hμB : μ B = 0 := by
          rcases mul_eq_zero.mp (le_antisymm h1 zero_le) with h | h
          · exact h
          · exact absurd h hlt
        rw [hμB, zero_mul]; exact zero_le
      · by_cases heq : ν {c} ≠ 0
        · have h1 := (likelihoodRatioOrder_iff.mp hμν) (measurableSet_singleton c) hB
            (fun x hx b hb ↦ by rw [mem_singleton_iff.mp hx]; exact hcB b hb)
          rw [hνB, mul_zero] at h1
          have hμB : μ B = 0 := by
            rcases mul_eq_zero.mp (le_antisymm h1 zero_le) with h | h
            · exact h
            · exact absurd h heq
          rw [hμB, zero_mul]; exact zero_le
        · have hgt : ν (Ioi c) ≠ 0 := by
            intro hgt0
            push Not at hlt heq
            rw [hlt, heq, hgt0, zero_add, zero_add] at hpart
            exact zero_ne_one hpart
          have h2 := (likelihoodRatioOrder_iff.mp hνρ) hA measurableSet_Ioi
            (fun a ha y hy ↦ le_trans (hAc a ha) (le_of_lt hy))
          rw [hνA, zero_mul] at h2
          have hρA : ρ A = 0 := by
            rcases mul_eq_zero.mp (le_antisymm h2 zero_le) with h | h
            · exact absurd h hgt
            · exact h
          rw [hρA, mul_zero]; exact zero_le
    · have h2 := (likelihoodRatioOrder_iff.mp hνρ) hA hB hAB
      rw [hνA, zero_mul] at h2
      have hρA : ρ A = 0 := by
        rcases mul_eq_zero.mp (le_antisymm h2 zero_le) with h | h
        · exact absurd h hνB
        · exact h
      rw [hρA, mul_zero]; exact zero_le
  · by_cases hνB : ν B = 0
    · have h1 := (likelihoodRatioOrder_iff.mp hμν) hA hB hAB
      rw [hνB, mul_zero] at h1
      have hμB : μ B = 0 := by
        rcases mul_eq_zero.mp (le_antisymm h1 zero_le) with h | h
        · exact h
        · exact absurd h hνA
      rw [hμB, zero_mul]; exact zero_le
    · have h1 := (likelihoodRatioOrder_iff.mp hμν) hA hB hAB
      have h2 := (likelihoodRatioOrder_iff.mp hνρ) hA hB hAB
      have hprod : (μ B * ρ A) * (ν A * ν B) ≤ (μ A * ρ B) * (ν A * ν B) := by
        calc (μ B * ρ A) * (ν A * ν B)
            = (μ B * ν A) * (ν B * ρ A) := by ring
          _ ≤ (μ A * ν B) * (ν A * ρ B) := mul_le_mul' h1 h2
          _ = (μ A * ρ B) * (ν A * ν B) := by ring
      have hne0 : ν A * ν B ≠ 0 := mul_ne_zero hνA hνB
      have hneTop : ν A * ν B ≠ ⊤ :=
        ENNReal.mul_ne_top (measure_ne_top ν A) (measure_ne_top ν B)
      exact (ENNReal.mul_le_mul_iff_left hne0 hneTop).mp hprod

/-- Random-variable reflexivity of the likelihood ratio order. -/
theorem likelihoodRatioOrder_map_refl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) :
    LikelihoodRatioOrder (P.map X) (P.map X) :=
  likelihoodRatioOrder_refl (P.map X)

/-- Random-variable antisymmetry of the likelihood ratio order up to equality in distribution. -/
theorem likelihoodRatioOrder_map_antisymm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : LikelihoodRatioOrder (P.map X) (P.map Y))
    (hYX : LikelihoodRatioOrder (P.map Y) (P.map X)) :
    P.map X = P.map Y := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  exact likelihoodRatioOrder_antisymm hXY hYX

/-- Random-variable transitivity of the likelihood ratio order. -/
theorem likelihoodRatioOrder_map_trans {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXY : LikelihoodRatioOrder (P.map X) (P.map Y))
    (hYZ : LikelihoodRatioOrder (P.map Y) (P.map Z)) :
    LikelihoodRatioOrder (P.map X) (P.map Z) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  exact likelihoodRatioOrder_trans hXY hYZ

end LikelihoodRatioOrderAxioms

/-! ### Mean Residual Life Order (`≤_mrl`) -/

section MrlOrderAxioms

private lemma tendsto_mrlTailIntegral_div_neg_atBot {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) :
    Tendsto (fun t : ℝ ↦ mrlTailIntegral μ t / (-t)) atBot (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_atBot]
  have hsurv_lim : Tendsto (survivalFun μ) atBot (𝓝 1) := by
    have hcdf : Tendsto (cdf μ) atBot (𝓝 0) := tendsto_cdf_atBot μ
    have hsub : Tendsto (fun x : ℝ ↦ 1 - cdf μ x) atBot (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hcdf
    rw [sub_zero] at hsub
    exact hsub.congr fun x ↦ (survivalFun_def μ x).symm
  obtain ⟨M, hM⟩ := Filter.eventually_atBot.mp
    ((Metric.tendsto_nhds.mp hsurv_lim) (ε / 2) (half_pos hε))
  set M₀ : ℝ := min M (-1)
  have hM₀_le_M : M₀ ≤ M := min_le_left M (-1)
  have hM₀_neg : M₀ < 0 := lt_of_le_of_lt (min_le_right M (-1)) (by norm_num)
  set C : ℝ := |mrlTailIntegral μ M₀| + |M₀|
  have hC_nonneg : 0 ≤ C := add_nonneg (abs_nonneg _) (abs_nonneg _)
  set B : ℝ := min (M₀ - 1) (-(2 * (C + 1) / ε))
  refine ⟨B, fun t ht ↦ ?_⟩
  have ht_lt_M₀ : t < M₀ := by
    have : t ≤ M₀ - 1 := ht.trans (min_le_left _ _)
    linarith
  have ht_neg : t < 0 := ht_lt_M₀.trans hM₀_neg
  have hnt_pos : 0 < -t := neg_pos.mpr ht_neg
  have hsplit : mrlTailIntegral μ t =
      (∫ u in Ioc t M₀, survivalFun μ u) + mrlTailIntegral μ M₀ := by
    rw [mrlTailIntegral_def, mrlTailIntegral_def,
      show Ioi t = Ioc t M₀ ∪ Ioi M₀ from (Ioc_union_Ioi_eq_Ioi ht_lt_M₀.le).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (integrableOn_survivalFun_Ioc μ t M₀) (integrableOn_survivalFun_Ioi hμ M₀)]
  have hbound_lo : (1 - ε / 2) * (M₀ - t) ≤ ∫ u in Ioc t M₀, survivalFun μ u := by
    have hconst : ∫ _ in Ioc t M₀, (1 - ε / 2 : ℝ) = (1 - ε / 2) * (M₀ - t) := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht_lt_M₀.le), smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (integrableOn_survivalFun_Ioc μ t M₀) measurableSet_Ioc fun u hu ↦ ?_
    have hd := hM u (hu.2.trans hM₀_le_M)
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hbound_hi : ∫ u in Ioc t M₀, survivalFun μ u ≤ M₀ - t := by
    have hconst : ∫ _ in Ioc t M₀, (1 : ℝ) = M₀ - t := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht_lt_M₀.le), smul_eq_mul, mul_one]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_survivalFun_Ioc μ t M₀)
      (integrableOn_const (by simp)) measurableSet_Ioc fun u _ ↦ survivalFun_le_one μ u
  have hC_bound : C / (-t) < ε / 2 := by
    have htB : t ≤ -(2 * (C + 1) / ε) := ht.trans (min_le_right _ _)
    have h1 : 2 * (C + 1) / ε ≤ -t := by linarith
    have h2 : 2 * (C + 1) ≤ (-t) * ε := (div_le_iff₀ hε).mp h1
    have h3 : C < (ε / 2) * (-t) := by linarith
    exact (div_lt_iff₀ hnt_pos).mpr h3
  have hdiff_lo : mrlTailIntegral μ t / (-t) - 1 > -ε := by
    have hI_lo : (1 - ε / 2) * (M₀ - t) + mrlTailIntegral μ M₀ ≤ mrlTailIntegral μ t := by
      rw [hsplit]; linarith
    have hdiv_lo : ((1 - ε / 2) * (M₀ - t) + mrlTailIntegral μ M₀) / (-t) ≤
        mrlTailIntegral μ t / (-t) := div_le_div_of_nonneg_right hI_lo hnt_pos.le
    have hM₀_abs : -|M₀| ≤ M₀ := neg_abs_le M₀
    have hI₀_abs : -|mrlTailIntegral μ M₀| ≤ mrlTailIntegral μ M₀ := neg_abs_le _
    have hterm : ((1 - ε / 2) * (M₀ - t) + mrlTailIntegral μ M₀) / (-t) - 1 ≥
        -(ε / 2) - C / (-t) := by
      have hexp : ((1 - ε / 2) * (M₀ - t) + mrlTailIntegral μ M₀) / (-t) - 1 =
          -(ε / 2) + ((1 - ε / 2) * M₀ + mrlTailIntegral μ M₀) / (-t) := by
        field_simp [ht_neg.ne]; ring
      rw [hexp]
      have hnum : -C ≤ (1 - ε / 2) * M₀ + mrlTailIntegral μ M₀ := by
        have h1 : (1 - ε / 2) * M₀ ≥ M₀ := by
          have : -(ε / 2) * M₀ ≥ 0 := by nlinarith
          linarith
        have h2 : M₀ + mrlTailIntegral μ M₀ ≥ -C := by
          simp only [C]; linarith
        linarith
      have hdiv_ge : -C / (-t) ≤ ((1 - ε / 2) * M₀ + mrlTailIntegral μ M₀) / (-t) :=
        div_le_div_of_nonneg_right hnum hnt_pos.le
      have : -C / (-t) = -(C / (-t)) := neg_div (-t) C
      linarith
    linarith
  have hdiff_hi : mrlTailIntegral μ t / (-t) - 1 < ε := by
    have hI_hi : mrlTailIntegral μ t ≤ (M₀ - t) + mrlTailIntegral μ M₀ := by
      rw [hsplit]; linarith
    have hdiv_hi : mrlTailIntegral μ t / (-t) ≤ ((M₀ - t) + mrlTailIntegral μ M₀) / (-t) :=
      div_le_div_of_nonneg_right hI_hi hnt_pos.le
    have hexp : ((M₀ - t) + mrlTailIntegral μ M₀) / (-t) - 1 =
        (M₀ + mrlTailIntegral μ M₀) / (-t) := by
      field_simp [ht_neg.ne]; ring
    have hnum : M₀ + mrlTailIntegral μ M₀ ≤ C := by
      simp only [C]; linarith [le_abs_self M₀, le_abs_self (mrlTailIntegral μ M₀)]
    have hdiv_le : (M₀ + mrlTailIntegral μ M₀) / (-t) ≤ C / (-t) :=
      div_le_div_of_nonneg_right hnum hnt_pos.le
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨hdiff_lo, hdiff_hi⟩

/-- Reflexivity of the mean residual life order. -/
theorem mrlOrder_refl (μ : Measure ℝ) : MrlOrder μ μ := by
  rw [mrlOrder_iff]
  intro _ hS
  exact ⟨hS, le_rfl⟩

/-- Transitivity of the mean residual life order. -/
theorem mrlOrder_trans {μ ν ρ : Measure ℝ}
    (hμν : MrlOrder μ ν) (hνρ : MrlOrder ν ρ) : MrlOrder μ ρ := by
  rw [mrlOrder_iff]
  intro t hSμ
  obtain ⟨hSν, h1⟩ := (mrlOrder_iff.mp hμν) t hSμ
  obtain ⟨hSρ, h2⟩ := (mrlOrder_iff.mp hνρ) t hSν
  exact ⟨hSρ, h1.trans h2⟩

/-- Antisymmetry of the mean residual life order on Borel probability measures with finite first
moments. -/
theorem mrlOrder_antisymm {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν)
    (hμν : MrlOrder μ ν) (hνμ : MrlOrder ν μ) : μ = ν := by
  obtain ⟨hdom₁, hanti₁⟩ := (mrlOrder_iff_antitoneOn_mrlTailRatio hμ hν).mp hμν
  obtain ⟨hdom₂, hanti₂⟩ := (mrlOrder_iff_antitoneOn_mrlTailRatio hν hμ).mp hνμ
  set S : Set ℝ := {t : ℝ | 0 < mrlTailIntegral ν t}
  have hS_eq : S = {t : ℝ | 0 < mrlTailIntegral μ t} := by
    ext t
    simp only [S, Set.mem_ofPred_eq, mrlTailIntegral_pos_iff_survivalFun_pos hν,
      mrlTailIntegral_pos_iff_survivalFun_pos hμ]
    exact ⟨hdom₂ t, hdom₁ t⟩
  have hconst : ∀ s ∈ S, ∀ t ∈ S, mrlTailRatio μ ν s = mrlTailRatio μ ν t := by
    have hle : ∀ s ∈ S, ∀ t ∈ S, s ≤ t → mrlTailRatio μ ν s = mrlTailRatio μ ν t := by
      intro s hs t ht hst
      have h1 : mrlTailRatio μ ν t ≤ mrlTailRatio μ ν s := hanti₁ hs ht hst
      have hsμ : 0 < mrlTailIntegral μ s := by rwa [hS_eq] at hs
      have htμ : 0 < mrlTailIntegral μ t := by rwa [hS_eq] at ht
      have h2 : mrlTailRatio ν μ t ≤ mrlTailRatio ν μ s := hanti₂ hsμ htμ hst
      rw [mrlTailRatio_def, mrlTailRatio_def] at h1 h2 ⊢
      have h2' : mrlTailIntegral μ s / mrlTailIntegral ν s ≤
          mrlTailIntegral μ t / mrlTailIntegral ν t := by
        rw [div_le_div_iff₀ hs ht]
        rw [div_le_div_iff₀ htμ hsμ] at h2
        linarith
      exact le_antisymm h2' h1
    intro s hs t ht
    rcases le_total s t with hst | hts
    · exact hle s hs t ht hst
    · exact (hle t ht s hs hts).symm
  have hratio_lim : Tendsto (mrlTailRatio μ ν) atBot (𝓝 1) := by
    have hμ_lim := tendsto_mrlTailIntegral_div_neg_atBot hμ
    have hν_lim := tendsto_mrlTailIntegral_div_neg_atBot hν
    have hdiv : Tendsto (fun t : ℝ ↦ (mrlTailIntegral μ t / (-t)) /
        (mrlTailIntegral ν t / (-t))) atBot (𝓝 (1 / 1)) :=
      hμ_lim.div hν_lim one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    have hnt : -t ≠ 0 := (neg_pos.mpr ht).ne'
    rw [mrlTailRatio_def, div_div_div_cancel_right₀ hnt]
  have hS_ev : ∀ᶠ t : ℝ in atBot, t ∈ S := by
    have hsurv_lim : Tendsto (survivalFun ν) atBot (𝓝 1) := by
      have hsub : Tendsto (fun x : ℝ ↦ 1 - cdf ν x) atBot (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_cdf_atBot ν)
      rw [sub_zero] at hsub
      exact hsub.congr fun x ↦ (survivalFun_def ν x).symm
    filter_upwards [hsurv_lim.eventually (eventually_gt_nhds zero_lt_one)] with t ht
    exact (mrlTailIntegral_pos_iff_survivalFun_pos hν t).mpr ht
  have hI_eq : mrlTailIntegral μ = mrlTailIntegral ν := by
    ext t
    by_cases ht : t ∈ S
    · have hratio_one : mrlTailRatio μ ν t = 1 := by
        have hev : ∀ᶠ s : ℝ in atBot, mrlTailRatio μ ν s = mrlTailRatio μ ν t :=
          hS_ev.mono fun s hs ↦ hconst s hs t ht
        exact tendsto_nhds_unique tendsto_const_nhds (hratio_lim.congr' hev)
      rw [mrlTailRatio_def, div_eq_one_iff_eq (ne_of_gt ht)] at hratio_one
      exact hratio_one
    · have hIν0 : mrlTailIntegral ν t = 0 := by
        have hnn : 0 ≤ mrlTailIntegral ν t := by
          rw [mrlTailIntegral_def]
          exact setIntegral_nonneg measurableSet_Ioi fun u _ ↦ survivalFun_nonneg ν u
        exact le_antisymm (not_lt.mp ht) hnn
      have htμ : t ∉ {u : ℝ | 0 < mrlTailIntegral μ u} := by rwa [← hS_eq]
      have hIμ0 : mrlTailIntegral μ t = 0 := by
        have hnn : 0 ≤ mrlTailIntegral μ t := by
          rw [mrlTailIntegral_def]
          exact setIntegral_nonneg measurableSet_Ioi fun u _ ↦ survivalFun_nonneg μ u
        exact le_antisymm (not_lt.mp htμ) hnn
      rw [hIμ0, hIν0]
  have hsurv_eq : ∀ t : ℝ, survivalFun μ t = survivalFun ν t := by
    intro t
    have hdμ := hasDerivWithinAt_mrlTailIntegral_Ici hμ t
    have hdν := hasDerivWithinAt_mrlTailIntegral_Ici hν t
    rw [hI_eq] at hdμ
    have hneg := (hdμ.derivWithin (uniqueDiffWithinAt_Ici t)).symm.trans
      (hdν.derivWithin (uniqueDiffWithinAt_Ici t))
    linarith
  refine Measure.eq_of_cdf_le_cdf_le μ ν ?_ ?_ <;> intro t <;>
    have := hsurv_eq t <;>
    rw [survivalFun_def, survivalFun_def] at this <;>
    linarith

/-- Random-variable reflexivity of the mean residual life order. -/
theorem mrlOrder_map_refl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    MrlOrder (P.map X) (P.map X) :=
  mrlOrder_refl (P.map X)

/-- Random-variable transitivity of the mean residual life order. -/
theorem mrlOrder_map_trans {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Z : Ω → ℝ}
    (hXY : MrlOrder (P.map X) (P.map Y)) (hYZ : MrlOrder (P.map Y) (P.map Z)) :
    MrlOrder (P.map X) (P.map Z) :=
  mrlOrder_trans hXY hYZ

/-- Random-variable antisymmetry of the mean residual life order up to equality in distribution
for integrable variables. -/
theorem mrlOrder_map_antisymm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hXY : MrlOrder (P.map X) (P.map Y)) (hYX : MrlOrder (P.map Y) (P.map X)) :
    P.map X = P.map Y := by
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hYm : AEMeasurable Y P := hY.aestronglyMeasurable.aemeasurable
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hXm).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hYm).mpr inferInstance
  exact mrlOrder_antisymm
    ((integrable_map_measure aestronglyMeasurable_id hXm).mpr hX)
    ((integrable_map_measure aestronglyMeasurable_id hYm).mpr hY) hXY hYX

end MrlOrderAxioms

end Papers.arxiv_1904_02264
