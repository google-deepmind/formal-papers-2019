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

public import Papers.arxiv_1904_02264.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Probability.Moments.MGFAnalytic
import Papers.arxiv_1904_02264.Characterizations

/-!
# Nonnegative-Support MGF Order (Literal Reading of Definition 2.4(v))

Formalizes `NonnegMgfOrder`, corresponding to the literal `0 ≤ X, Y` side condition printed in
Section 2, Definition 2.4(v) (`ManuscriptFile.tex:101`) of Mohsen Soltanifar, *Some Results on the
Additivity and Multiplication Order Preserving Properties of Stochastic Orders*
(`arXiv:1904.02264v5`, *Mathematics* 2022, 10(22), 4362):

* `Papers.arxiv_1904_02264.NonnegMgfOrder`: `μ (Iio 0) = 0`, `ν (Iio 0) = 0`, and
  `∫⁻ x, ENNReal.ofReal (exp (s * x)) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (exp (s * y)) ∂ν` for `s > 0`
  (using `lintegral` so divergent positive exponential moments do not collapse to `0`).
* `Papers.arxiv_1904_02264.nonnegMgfOrder_iff_mgf_le`: equivalence with pointwise
  `mgf id μ s ≤ mgf id ν s` when positive exponential moments are integrable.
* `Papers.arxiv_1904_02264.nonnegMgfOrder_dirac_iff`,
  `Papers.arxiv_1904_02264.nonnegMgfOrder_dirac_zero_iff`,
  `Papers.arxiv_1904_02264.nonnegMgfOrder_expMeasure`: constant-RV and exponential witnesses.
* `Papers.arxiv_1904_02264.not_nonnegMgfOrder_iff_laplaceOrder_neg`: formal proof that the literal
  `0 ≤ X, Y` condition conflicts with Lemma 2.6(iv) (`X ≤_mgf Y ↔ -Y ≤_Lt -X`), complementing the
  nonpositive-support `MgfOrder` in `Defs.lean` where Lemma 2.6(iv) holds unconditionally.
* `Papers.arxiv_1904_02264.nonnegMgfOrder_refl`,
  `Papers.arxiv_1904_02264.nonnegMgfOrder_trans`,
  `Papers.arxiv_1904_02264.nonnegMgfOrder_antisymm` (and `*_map_*` forms): partial-order axioms.
* `Papers.arxiv_1904_02264.nonnegMgfOrder_conv_right`,
  `Papers.arxiv_1904_02264.nonnegMgfOrder_add_of_indepFun`,
  `Papers.arxiv_1904_02264.nonnegMgfOrder_mul_of_indepFun`: additivity and multiplicativity under
  independent nonnegative `Z` (`0 ≤ Z`).

All results are proved under standard Lean axioms.

## Source correspondence

Compiled source: `ManuscriptFile.tex` (`arXiv:1904.02264v5`):
* Section 2, Definition 2.4(v) (line 101): `NonnegMgfOrder`, `nonnegMgfOrder_dirac_iff`.
* Section 2, Lemma 2.6(iv) (line 124): `not_nonnegMgfOrder_iff_laplaceOrder_neg`.
* Section 4, prose (line 166) & Theorem 4.1(i)–(ii) (lines 168–171, 216, 226):
  `nonnegMgfOrder_{refl,antisymm,trans}`, `nonnegMgfOrder_add_of_indepFun`,
  `nonnegMgfOrder_mul_of_indepFun`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1904_02264

section NonnegMgfOrderDefs

private lemma ae_nonneg_of_Iio_zero_nnmgf {μ : Measure ℝ} (hμ0 : μ (Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  have hset : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by ext x; simp
  rw [ae_iff, hset]
  exact hμ0

private lemma isProbMap_nnmgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    IsProbabilityMeasure (P.map X) :=
  (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance

private lemma map_Iio_zero_of_ae_nonneg_nnmgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    (P.map X) (Iio 0) = 0 := by
  rw [Measure.map_apply_of_aemeasurable hX measurableSet_Iio]
  have hset : X ⁻¹' Iio 0 = {ω : Ω | ¬ 0 ≤ X ω} := by ext ω; simp
  rw [hset]
  exact ae_iff.mp hX0

private lemma conv_Iio_zero_nnmgf {μ η : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hμ0 : μ (Iio 0) = 0) (hη0 : η (Iio 0) = 0) :
    (μ ∗ η) (Iio 0) = 0 := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Iio]
  have hsub : (fun q : ℝ × ℝ ↦ q.1 + q.2) ⁻¹' Iio 0 ⊆ (Iio 0 ×ˢ univ) ∪ (univ ×ˢ Iio 0) := by
    intro q hq
    simp only [mem_preimage, mem_Iio, mem_union, mem_prod, mem_univ, and_true, true_and] at hq ⊢
    by_contra! hge
    linarith [hge.1, hge.2]
  exact measure_mono_null hsub <| measure_union_null
    (by simp [Measure.prod_prod, hμ0]) (by simp [Measure.prod_prod, hη0])

private lemma map_mul_Iio_zero_nnmgf {μ η : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hμ0 : μ (Iio 0) = 0) (hη0 : η (Iio 0) = 0) :
    ((μ.prod η).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) (Iio 0) = 0 := by
  rw [Measure.map_apply measurable_mul measurableSet_Iio]
  have hsub : (fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Iio 0 ⊆ (Iio 0 ×ˢ univ) ∪ (univ ×ˢ Iio 0) := by
    intro p hp
    simp only [mem_preimage, mem_Iio, mem_union, mem_prod, mem_univ, and_true, true_and] at hp ⊢
    by_contra! hge
    linarith [mul_nonneg hge.1 hge.2]
  exact measure_mono_null hsub <| measure_union_null
    (by simp [Measure.prod_prod, hμ0]) (by simp [Measure.prod_prod, hη0])

/-- Nonnegative-support moment generating function order matching the literal `0 ≤ X, Y` side
condition of Definition 2.4(v) (`ManuscriptFile.tex:101`): `μ (Iio 0) = 0`, `ν (Iio 0) = 0`, and
`∫⁻ x, ENNReal.ofReal (exp (s * x)) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (exp (s * y)) ∂ν` for all `s > 0`.
Using `lintegral` avoids Bochner `0`-junk values when exponential moments diverge. -/
def NonnegMgfOrder (μ ν : Measure ℝ) : Prop :=
  μ (Iio 0) = 0 ∧ ν (Iio 0) = 0 ∧
    ∀ s : ℝ, 0 < s →
      ∫⁻ x, ENNReal.ofReal (Real.exp (s * x)) ∂μ ≤
        ∫⁻ y, ENNReal.ofReal (Real.exp (s * y)) ∂ν

/-- Definitional unfolding of `NonnegMgfOrder`. -/
theorem nonnegMgfOrder_def (μ ν : Measure ℝ) :
    NonnegMgfOrder μ ν =
      (μ (Iio 0) = 0 ∧ ν (Iio 0) = 0 ∧
        ∀ s : ℝ, 0 < s →
          ∫⁻ x, ENNReal.ofReal (Real.exp (s * x)) ∂μ ≤
            ∫⁻ y, ENNReal.ofReal (Real.exp (s * y)) ∂ν) := by
  rfl

/-- Characterization of `NonnegMgfOrder`. -/
@[grind =]
theorem nonnegMgfOrder_iff {μ ν : Measure ℝ} :
    NonnegMgfOrder μ ν ↔
      μ (Iio 0) = 0 ∧ ν (Iio 0) = 0 ∧
        ∀ s : ℝ, 0 < s →
          ∫⁻ x, ENNReal.ofReal (Real.exp (s * x)) ∂μ ≤
            ∫⁻ y, ENNReal.ofReal (Real.exp (s * y)) ∂ν := by
  rfl

/-- Left support projection of `NonnegMgfOrder`. -/
theorem NonnegMgfOrder.measure_Iio_zero_left {μ ν : Measure ℝ} (h : NonnegMgfOrder μ ν) :
    μ (Iio 0) = 0 := (nonnegMgfOrder_iff.mp h).1

/-- Right support projection of `NonnegMgfOrder`. -/
theorem NonnegMgfOrder.measure_Iio_zero_right {μ ν : Measure ℝ} (h : NonnegMgfOrder μ ν) :
    ν (Iio 0) = 0 := (nonnegMgfOrder_iff.mp h).2.1

/-- Exponential `lintegral` inequality projection of `NonnegMgfOrder`. -/
theorem NonnegMgfOrder.lintegral_exp_le {μ ν : Measure ℝ} (h : NonnegMgfOrder μ ν)
    {s : ℝ} (hs : 0 < s) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (s * x)) ∂μ ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (s * y)) ∂ν :=
  (nonnegMgfOrder_iff.mp h).2.2 s hs

/-- When all positive exponential moments of `μ` and `ν` are integrable and both measures are
supported on `[0, ∞)`, `NonnegMgfOrder μ ν` coincides with `∀ s > 0, mgf id μ s ≤ mgf id ν s`. -/
theorem nonnegMgfOrder_iff_mgf_le {μ ν : Measure ℝ}
    (hμ0 : μ (Iio 0) = 0) (hν0 : ν (Iio 0) = 0)
    (hμ_int : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (s * x)) μ)
    (hν_int : ∀ s : ℝ, 0 < s → Integrable (fun y : ℝ ↦ Real.exp (s * y)) ν) :
    NonnegMgfOrder μ ν ↔ ∀ s : ℝ, 0 < s → mgf id μ s ≤ mgf id ν s := by
  have heq : ∀ s : ℝ, 0 < s →
      ((∫⁻ x, ENNReal.ofReal (Real.exp (s * x)) ∂μ ≤
          ∫⁻ y, ENNReal.ofReal (Real.exp (s * y)) ∂ν) ↔
        mgf id μ s ≤ mgf id ν s) := fun s hs ↦ by
    have h1 := ofReal_integral_eq_lintegral_ofReal (hμ_int s hs)
      (ae_of_all _ fun x ↦ (Real.exp_pos _).le)
    have h2 := ofReal_integral_eq_lintegral_ofReal (hν_int s hs)
      (ae_of_all _ fun y ↦ (Real.exp_pos _).le)
    rw [← h1, ← h2]
    exact ENNReal.ofReal_le_ofReal_iff mgf_nonneg
  simp only [nonnegMgfOrder_iff, hμ0, hν0, true_and]
  exact forall₂_congr fun s hs ↦ heq s hs

/-- A real probability measure `μ` dominates `Measure.dirac 0` in `NonnegMgfOrder` if and only if
`μ` is supported on `[0, ∞)`. -/
theorem nonnegMgfOrder_dirac_zero_iff {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    NonnegMgfOrder (Measure.dirac 0) μ ↔ μ (Iio 0) = 0 := by
  rw [nonnegMgfOrder_iff]
  constructor
  · exact fun h ↦ h.2.1
  · intro hμ0
    refine ⟨by simp [Measure.dirac_apply'], hμ0, fun s hs ↦ ?_⟩
    rw [lintegral_dirac' _ (by fun_prop), mul_zero, Real.exp_zero, ENNReal.ofReal_one]
    have h1 : (1 : ℝ≥0∞) = ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μ := by simp
    rw [h1]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_nonneg_of_Iio_zero_nnmgf hμ0] with y hy
    exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (mul_nonneg hs.le hy))

/-- `NonnegMgfOrder` on constant random variables coincides with `≤` on `[0, ∞)`. -/
theorem nonnegMgfOrder_dirac_iff {a b : ℝ} :
    NonnegMgfOrder (Measure.dirac a) (Measure.dirac b) ↔ 0 ≤ a ∧ a ≤ b := by
  have hIio : ∀ c : ℝ, Measure.dirac c (Iio 0) = 0 ↔ 0 ≤ c := fun c ↦ by
    rw [Measure.dirac_apply' c measurableSet_Iio]
    by_cases hc : c < 0
    · simp [hc, not_le.mpr hc]
    · simp [hc, le_of_not_gt hc]
  rw [nonnegMgfOrder_iff, hIio a, hIio b]
  constructor
  · rintro ⟨ha, _, hM⟩
    refine ⟨ha, ?_⟩
    have h1 := hM 1 one_pos
    rw [lintegral_dirac' _ (by fun_prop), lintegral_dirac' _ (by fun_prop), one_mul, one_mul] at h1
    exact Real.exp_le_exp.mp ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos b).le).mp h1)
  · rintro ⟨ha, hab⟩
    refine ⟨ha, ha.trans hab, fun s hs ↦ ?_⟩
    rw [lintegral_dirac' _ (by fun_prop), lintegral_dirac' _ (by fun_prop)]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hs.le))

/-- Formal proof of the internal sign-domain conflict in `ManuscriptFile.tex`: under the literal
`0 ≤ X, Y` condition of Definition 2.4(v) (`NonnegMgfOrder`), Lemma 2.6(iv)
(`X ≤_mgf Y ↔ -Y ≤_Lt -X`) fails (witnessed by constant laws `δ_1` and `δ_2`), whereas under
`MgfOrder` (`X, Y ≤ 0`) Lemma 2.6(iv) holds (`mgfOrder_iff_laplaceOrder_neg`). -/
theorem not_nonnegMgfOrder_iff_laplaceOrder_neg :
    ¬ (∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      μ (Iio 0) = 0 → ν (Iio 0) = 0 →
      (NonnegMgfOrder μ ν ↔ LaplaceOrder (ν.map Neg.neg) (μ.map Neg.neg))) := by
  intro h
  have h12 : NonnegMgfOrder (Measure.dirac (1 : ℝ)) (Measure.dirac (2 : ℝ)) :=
    nonnegMgfOrder_dirac_iff.mpr ⟨by norm_num, by norm_num⟩
  have hLt := (h (Measure.dirac 1) (Measure.dirac 2) inferInstance inferInstance
    h12.measure_Iio_zero_left h12.measure_Iio_zero_right).mp h12
  have hIio := hLt.measure_Iio_zero_left
  rw [Measure.map_apply measurable_neg measurableSet_Iio,
    Measure.dirac_apply' _ (measurable_neg measurableSet_Iio)] at hIio
  simp at hIio

end NonnegMgfOrderDefs

section NonnegMgfOrderAxioms

/-- Reflexivity of the nonnegative-support moment generating function order. -/
theorem nonnegMgfOrder_refl {μ : Measure ℝ} (hμ0 : μ (Iio 0) = 0) :
    NonnegMgfOrder μ μ :=
  nonnegMgfOrder_iff.mpr ⟨hμ0, hμ0, fun _ _ ↦ le_rfl⟩

/-- Transitivity of the nonnegative-support moment generating function order. -/
theorem nonnegMgfOrder_trans {μ ν ρ : Measure ℝ}
    (hμν : NonnegMgfOrder μ ν) (hνρ : NonnegMgfOrder ν ρ) : NonnegMgfOrder μ ρ :=
  nonnegMgfOrder_iff.mpr
    ⟨hμν.measure_Iio_zero_left, hνρ.measure_Iio_zero_right,
      fun _ hs ↦ (hμν.lintegral_exp_le hs).trans (hνρ.lintegral_exp_le hs)⟩

/-- Antisymmetry of `NonnegMgfOrder` on Borel measures when the MGF is finite at some
`s > 0`, proved by analytic continuation of `mgf id` onto `(-∞, s)` and Laplace uniqueness. -/
theorem nonnegMgfOrder_antisymm {μ ν : Measure ℝ}
    (hμ : ∃ s : ℝ, 0 < s ∧ Integrable (fun x : ℝ ↦ Real.exp (s * x)) μ)
    (hμν : NonnegMgfOrder μ ν) (hνμ : NonnegMgfOrder ν μ) : μ = ν := by
  obtain ⟨s₀, hs₀, hintμ⟩ := hμ
  have hμ0 : μ (Iio 0) = 0 := hμν.measure_Iio_zero_left
  have hν0 : ν (Iio 0) = 0 := hμν.measure_Iio_zero_right
  have hint_le : ∀ {ρ : Measure ℝ}, ρ (Iio 0) = 0 →
      Integrable (fun x : ℝ ↦ Real.exp (s₀ * x)) ρ →
      ∀ {t : ℝ}, t ≤ s₀ → Integrable (fun x : ℝ ↦ Real.exp (t * x)) ρ := by
    intro ρ hρ0 hρ t ht
    refine hρ.mono'
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
    filter_upwards [ae_nonneg_of_Iio_zero_nnmgf hρ0] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht hx)
  have heq_lint : ∀ s : ℝ, 0 < s →
      ∫⁻ x, ENNReal.ofReal (Real.exp (s * x)) ∂μ =
        ∫⁻ y, ENNReal.ofReal (Real.exp (s * y)) ∂ν := fun s hs ↦
    le_antisymm (hμν.lintegral_exp_le hs) (hνμ.lintegral_exp_le hs)
  have hintν : Integrable (fun y : ℝ ↦ Real.exp (s₀ * y)) ν := by
    have hfinμ : ∫⁻ x, ENNReal.ofReal (Real.exp (s₀ * x)) ∂μ < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hintμ
        (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_lt_top
    have hfinν : ∫⁻ y, ENNReal.ofReal (Real.exp (s₀ * y)) ∂ν < ⊤ :=
      (heq_lint s₀ hs₀).symm.trans_lt hfinμ
    refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable,
      ?_⟩
    have heq : (fun y : ℝ ↦ ‖Real.exp (s₀ * y)‖ₑ) =
        fun y : ℝ ↦ ENNReal.ofReal (Real.exp (s₀ * y)) := by
      ext y
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    rw [HasFiniteIntegral, heq]
    exact hfinν
  have hIio_sub : ∀ {ρ : Measure ℝ}, ρ (Iio 0) = 0 →
      Integrable (fun x : ℝ ↦ Real.exp (s₀ * x)) ρ →
      Iio s₀ ⊆ interior (integrableExpSet id ρ) := by
    intro ρ hρ0 hρ
    refine interior_maximal (fun t ht ↦ ?_) isOpen_Iio
    exact hint_le hρ0 hρ (le_of_lt (mem_Iio.mp ht))
  have han_μ : AnalyticOnNhd ℝ (mgf id μ) (Iio s₀) :=
    analyticOnNhd_mgf.mono (hIio_sub hμ0 hintμ)
  have han_ν : AnalyticOnNhd ℝ (mgf id ν) (Iio s₀) :=
    analyticOnNhd_mgf.mono (hIio_sub hν0 hintν)
  have hev : ∀ᶠ t in 𝓝[≠] (s₀ / 2), mgf id μ t = mgf id ν t := by
    have hIoo : Ioo 0 s₀ ∈ 𝓝[≠] (s₀ / 2) :=
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    refine Filter.eventually_of_mem hIoo fun t ht ↦ ?_
    have h1 := ofReal_integral_eq_lintegral_ofReal (hint_le hμ0 hintμ ht.2.le)
      (ae_of_all _ fun x ↦ (Real.exp_pos _).le)
    have h2 := ofReal_integral_eq_lintegral_ofReal (hint_le hν0 hintν ht.2.le)
      (ae_of_all _ fun y ↦ (Real.exp_pos _).le)
    have hof : ENNReal.ofReal (mgf id μ t) = ENNReal.ofReal (mgf id ν t) := by
      simpa only [mgf, id_eq] using h1.trans ((heq_lint t ht.1).trans h2.symm)
    exact (ENNReal.ofReal_eq_ofReal_iff mgf_nonneg mgf_nonneg).mp hof
  have heq_on : EqOn (mgf id μ) (mgf id ν) (Iio s₀) :=
    han_μ.eqOn_of_preconnected_of_frequently_eq han_ν isPreconnected_Iio
      (by simp [hs₀] : s₀ / 2 ∈ Iio s₀) hev.frequently
  refine measure_ext_of_forall_mgf_neg_eq
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · simpa only [neg_mul] using hint_le hμ0 hintμ (by linarith : -s ≤ s₀)
  · simpa only [neg_mul] using hint_le hν0 hintν (by linarith : -s ≤ s₀)
  · exact heq_on (mem_Iio.mpr (by linarith))

/-- Random-variable reflexivity of `NonnegMgfOrder` for almost surely nonnegative variables. -/
theorem nonnegMgfOrder_map_refl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    NonnegMgfOrder (P.map X) (P.map X) :=
  nonnegMgfOrder_refl (map_Iio_zero_of_ae_nonneg_nnmgf hX hX0)

/-- Random-variable transitivity of `NonnegMgfOrder`. -/
theorem nonnegMgfOrder_map_trans {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Z : Ω → ℝ}
    (hXY : NonnegMgfOrder (P.map X) (P.map Y))
    (hYZ : NonnegMgfOrder (P.map Y) (P.map Z)) :
    NonnegMgfOrder (P.map X) (P.map Z) :=
  nonnegMgfOrder_trans hXY hYZ

/-- Random-variable antisymmetry of `NonnegMgfOrder` up to equality in distribution when `X` has
a finite positive exponential moment. -/
theorem nonnegMgfOrder_map_antisymm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : AEMeasurable X P)
    (hX_exp : ∃ s : ℝ, 0 < s ∧ Integrable (fun ω ↦ Real.exp (s * X ω)) P)
    (hXY : NonnegMgfOrder (P.map X) (P.map Y))
    (hYX : NonnegMgfOrder (P.map Y) (P.map X)) :
    P.map X = P.map Y := by
  have hX' : ∃ s : ℝ, 0 < s ∧ Integrable (fun x : ℝ ↦ Real.exp (s * x)) (P.map X) := by
    obtain ⟨s, hs, hint⟩ := hX_exp
    refine ⟨s, hs, (integrable_map_measure ?_ hX).mpr hint⟩
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  exact nonnegMgfOrder_antisymm hX' hXY hYX

end NonnegMgfOrderAxioms

section NonnegMgfOrderAddMul

/-- Convolution on the right by a nonnegative-support probability measure preserves
`NonnegMgfOrder`. -/
theorem nonnegMgfOrder_conv_right {μ ν η : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (hμν : NonnegMgfOrder μ ν) (hη0 : η (Iio 0) = 0) :
    NonnegMgfOrder (μ ∗ η) (ν ∗ η) := by
  refine nonnegMgfOrder_iff.mpr
    ⟨conv_Iio_zero_nnmgf hμν.measure_Iio_zero_left hη0,
     conv_Iio_zero_nnmgf hμν.measure_Iio_zero_right hη0, fun s hs ↦ ?_⟩
  have hcalc : ∀ ρ : Measure ℝ, [IsProbabilityMeasure ρ] →
      ∫⁻ x, ENNReal.ofReal (Real.exp (s * x)) ∂(ρ ∗ η) =
        (∫⁻ x, ENNReal.ofReal (Real.exp (s * x)) ∂ρ) *
          (∫⁻ z, ENNReal.ofReal (Real.exp (s * z)) ∂η) := fun ρ _ ↦ by
    rw [Measure.conv, lintegral_map (by fun_prop) measurable_add]
    have hmul : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (s * (p.1 + p.2)))) =
        fun p : ℝ × ℝ ↦
          ENNReal.ofReal (Real.exp (s * p.1)) * ENNReal.ofReal (Real.exp (s * p.2)) := by
      ext p
      rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [hmul, lintegral_prod_mul
      (f := fun x : ℝ ↦ ENNReal.ofReal (Real.exp (s * x)))
      (g := fun z : ℝ ↦ ENNReal.ofReal (Real.exp (s * z))) (by fun_prop) (by fun_prop)]
  rw [hcalc μ, hcalc ν]
  exact mul_le_mul_left (hμν.lintegral_exp_le hs) _

/-- Additivity of `NonnegMgfOrder` (literal `0 ≤ X, Y` reading of Definition 2.4(v)): if
`X ≤_mgf Y`, `0 ≤_mgf Z`, and `Z` is independent of both `X` and `Y`, then `X + Z ≤_mgf Y + Z`. -/
theorem nonnegMgfOrder_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXZ : IndepFun X Z P) (hYZ : IndepFun Y Z P)
    (hXY : NonnegMgfOrder (P.map X) (P.map Y))
    (hZ0 : NonnegMgfOrder (Measure.dirac 0) (P.map Z)) :
    NonnegMgfOrder (P.map (X + Z)) (P.map (Y + Z)) := by
  have := isProbMap_nnmgf hX; have := isProbMap_nnmgf hY; have := isProbMap_nnmgf hZ
  have hmap_add : ∀ W : Ω → ℝ, AEMeasurable W P → IndepFun W Z P →
      P.map (W + Z) = P.map W ∗ P.map Z := fun W hW hWZ ↦ by
    rw [Measure.conv, ← hWZ.map_prod_eq_prod_map_map hW hZ,
      AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable (hW.prodMk hZ)]
    rfl
  rw [hmap_add X hX hXZ, hmap_add Y hY hYZ]
  exact nonnegMgfOrder_conv_right hXY hZ0.measure_Iio_zero_right

/-- Multiplicativity of `NonnegMgfOrder` (literal `0 ≤ X, Y` reading of Definition 2.4(v)): if
`X ≤_mgf Y`, `0 ≤_st Z`, and `Z` is independent of both `X` and `Y`, then
`X * Z ≤_mgf Y * Z`. -/
theorem nonnegMgfOrder_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXZ : IndepFun X Z P) (hYZ : IndepFun Y Z P)
    (hXY : NonnegMgfOrder (P.map X) (P.map Y))
    (hZ0 : StochOrderLe (Measure.dirac 0) (P.map Z)) :
    NonnegMgfOrder (P.map (X * Z)) (P.map (Y * Z)) := by
  have := isProbMap_nnmgf hX; have := isProbMap_nnmgf hY; have := isProbMap_nnmgf hZ
  have hZ_Iio : (P.map Z) (Iio 0) = 0 := stochOrderLe_dirac_zero_iff.mp hZ0
  have hmap_mul : ∀ W : Ω → ℝ, AEMeasurable W P → IndepFun W Z P →
      P.map (W * Z) = ((P.map W).prod (P.map Z)).map (fun p : ℝ × ℝ ↦ p.1 * p.2) :=
    fun W hW hWZ ↦ by
      rw [← hWZ.map_prod_eq_prod_map_map hW hZ,
        AEMeasurable.map_map_of_aemeasurable measurable_mul.aemeasurable (hW.prodMk hZ)]
      rfl
  rw [hmap_mul X hX hXZ, hmap_mul Y hY hYZ]
  refine nonnegMgfOrder_iff.mpr
    ⟨map_mul_Iio_zero_nnmgf hXY.measure_Iio_zero_left hZ_Iio,
     map_mul_Iio_zero_nnmgf hXY.measure_Iio_zero_right hZ_Iio, fun s hs ↦ ?_⟩
  have hcalc : ∀ ρ : Measure ℝ, [IsProbabilityMeasure ρ] →
      ∫⁻ t, ENNReal.ofReal (Real.exp (s * t))
          ∂((ρ.prod (P.map Z)).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) =
        ∫⁻ z, (∫⁻ x, ENNReal.ofReal (Real.exp ((s * z) * x)) ∂ρ) ∂(P.map Z) := fun ρ _ ↦ by
    rw [lintegral_map (by fun_prop) measurable_mul,
      lintegral_prod_symm (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (s * (p.1 * p.2))))
        (by fun_prop)]
    refine lintegral_congr_ae (ae_of_all _ fun z ↦ lintegral_congr_ae (ae_of_all _ fun x ↦ ?_))
    dsimp only
    rw [mul_assoc, mul_comm z x, ← mul_assoc]
  rw [hcalc (P.map X), hcalc (P.map Y)]
  refine lintegral_mono_ae ((ae_nonneg_of_Iio_zero_nnmgf hZ_Iio).mono fun z hz ↦ ?_)
  rcases hz.eq_or_lt with rfl | hz_pos
  · simp
  · exact hXY.lintegral_exp_le (mul_pos hs hz_pos)

/-- Exponential-distribution witness for `NonnegMgfOrder`: for rates `0 < r₂ ≤ r₁`,
`Exp(r₁) ≤_mgf Exp(r₂)` in `NonnegMgfOrder`. -/
theorem nonnegMgfOrder_expMeasure {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (h12 : r₂ ≤ r₁) :
    NonnegMgfOrder (expMeasure r₁) (expMeasure r₂) := by
  have hr₁ : 0 < r₁ := lt_of_lt_of_le hr₂ h12
  have := isProbabilityMeasure_expMeasure hr₁
  have := isProbabilityMeasure_expMeasure hr₂
  have hexp0 : ∀ r : ℝ, expMeasure r (Iio 0) = 0 := fun r ↦ by
    rw [TauCeti.Probability.expMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iio]
    refine setLIntegral_eq_zero measurableSet_Iio fun x hx ↦ ?_
    simp [exponentialPDF_eq, not_le.mpr (mem_Iio.mp hx)]
  have hconv : IsConvolutionDominated (expMeasure r₁) (expMeasure r₂) :=
    (expMeasure_satisfies_all_six_orders hr₂ h12).2.2.2.2.1
  obtain ⟨η, hη_prob, hη0, hη_eq⟩ := isConvolutionDominated_iff.mp hconv
  refine nonnegMgfOrder_iff.mpr ⟨hexp0 r₁, hexp0 r₂, fun s hs ↦ ?_⟩
  rw [hη_eq, Measure.conv, lintegral_map (by fun_prop) measurable_add]
  have hmul : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (s * (p.1 + p.2)))) =
      fun p : ℝ × ℝ ↦
        ENNReal.ofReal (Real.exp (s * p.1)) * ENNReal.ofReal (Real.exp (s * p.2)) := by
    ext p
    rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [hmul, lintegral_prod_mul
    (f := fun x : ℝ ↦ ENNReal.ofReal (Real.exp (s * x)))
    (g := fun z : ℝ ↦ ENNReal.ofReal (Real.exp (s * z))) (by fun_prop) (by fun_prop)]
  have hge1 : (1 : ℝ≥0∞) ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (s * z)) ∂η := by
    have h1 : (1 : ℝ≥0∞) = ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂η := by simp
    rw [h1]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_nonneg_of_Iio_zero_nnmgf hη0] with z hz
    exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (mul_nonneg hs.le hz))
  simpa using mul_le_mul_right hge1 (∫⁻ x, ENNReal.ofReal (Real.exp (s * x)) ∂expMeasure r₁)

end NonnegMgfOrderAddMul

end Papers.arxiv_1904_02264
