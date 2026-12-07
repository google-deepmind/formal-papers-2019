module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Lev, Máté Matolcsi, "The Fuglede
   conjecture for convex domains is true in all dimensions", arXiv:1904.12262 (v4),
   https://arxiv.org/abs/1904.12262, DOI: https://doi.org/10.4310/acta.2022.v228.n2.a3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_1904_12262.TranslationBounded

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.Distribution.TestFunction.Approximation

/-!
# Preliminaries: Vague Compactness, Positive-Definite Distributions, and Convolution Limits

Formalization of Section 2.2 (vague compactness, tempered-distribution convergence, positive and
positive-definite tempered distributions, Lemma 2.1, and Lemma 2.2) of Nir Lev and Máté Matolcsi,
*The Fuglede conjecture for convex domains is true in all dimensions* (`arXiv:1904.12262v4`):
- Sequential vague compactness (`exists_subseq_vague_tendsto_of_isUniformlyTranslationBounded`),
  equivalence with convergence in `𝓢'(E, ℂ)` (`tendsto_vague_iff_tendsto_toTemperedDistribution`),
  and closed-support / open-set restriction stability under vague convergence
  (`measure_eq_zero_of_isOpen_of_tendsto_vague`, `support_subset_of_tendsto_vague`,
  `restrict_eq_of_isOpen_of_tendsto_vague`).
- Positive and positive-definite tempered distributions (`IsPositiveTempered`,
  `IsPositiveDefiniteTempered`), positive-definite Fourier limit measures
  (`exists_fourierMeasure_of_tendsto_vague_positiveDefinite`), Lemma 2.1
  (`integral_fourier_conv_finite`, `integral_mul_fourier_indicator_neg_eq`), and Lemma 2.2
  (`conv_ae_eq_one_of_tendsto_vague`).

## Main declarations

- `Papers.arxiv_1904_12262.isTranslationBounded_of_tendsto_vague`,
  `Papers.arxiv_1904_12262.exists_subseq_vague_tendsto_of_isUniformlyTranslationBounded`
- `Papers.arxiv_1904_12262.tendsto_vague_iff_tendsto_toTemperedDistribution`
- `Papers.arxiv_1904_12262.measure_eq_zero_of_isOpen_of_tendsto_vague`
- `Papers.arxiv_1904_12262.support_subset_of_tendsto_vague`
- `Papers.arxiv_1904_12262.restrict_eq_of_isOpen_of_tendsto_vague`
- `Papers.arxiv_1904_12262.IsPositiveTempered`,
  `Papers.arxiv_1904_12262.IsPositiveDefiniteTempered`
- `Papers.arxiv_1904_12262.exists_fourierMeasure_of_tendsto_vague_positiveDefinite`,
  `Papers.arxiv_1904_12262.isTranslationBounded_of_fourier_eq_measure`
- `Papers.arxiv_1904_12262.integral_fourier_conv_finite`
- `Papers.arxiv_1904_12262.integral_mul_fourier_indicator_neg_eq`
- `Papers.arxiv_1904_12262.conv_ae_eq_one_of_tendsto_vague`

## Source correspondence
Compiled `main.tex` (`arXiv:1904.12262v4`): Section 2.2 (lines
567–654, Lemmas 2.1–2.2) and Section 3.1 (lines 909–928).
-/

public section

noncomputable section

namespace Papers.arxiv_1904_12262

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction CompactlySupported ENNReal FourierTransform NNReal Pointwise
  RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Vague compactness, tempered convergence, and localization -/

section VagueCompactnessAndTempered

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A measure `μ` obtained as a vague limit of a uniformly translation-bounded family `μs` along a
nontrivial filter `l` is itself translation-bounded (with the same unit-ball bound). -/
theorem isTranslationBounded_of_tendsto_vague {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs : ι → Measure E} (hUTB : IsUniformlyTranslationBounded μs)
    {μ : Measure E} [IsLocallyFiniteMeasure μ]
    (hvague : ∀ f : C_c(E, ℝ), Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) l (𝓝 (∫ x, f x ∂μ))) :
    IsTranslationBounded μ := by
  obtain ⟨C₀, hC₀⟩ := isUniformlyTranslationBounded_iff.mp hUTB
  refine ⟨C₀, fun x ↦ ?_⟩
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  rw [Metric.isOpen_ball.measure_eq_iSup_isCompact]
  refine iSup₂_le fun C hC_sub ↦ iSup_le fun hC_comp ↦ ?_
  obtain ⟨f, hf_one, hf_supp, hf_sub, hf_range⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hC_comp Metric.isOpen_ball hC_sub
  let fc : C_c(E, ℝ) := ⟨f, hasCompactSupport_def.mpr hf_supp⟩
  have h_le_int : μ C ≤ ENNReal.ofReal (∫ y, fc y ∂μ) := by
    have hfc_one : Set.EqOn (fc : E → ℝ) (1 : E → ℝ) C := hf_one
    have hint_C : ∫ y in C, fc y ∂μ = μ.real C := by
      rw [setIntegral_congr_fun hC_comp.measurableSet hfc_one]; simp
    rw [← ENNReal.ofReal_toReal hC_comp.measure_lt_top.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← measureReal_def, ← hint_C]
    exact setIntegral_le_integral fc.integrable (ae_of_all _ fun y ↦ (hf_range y).1)
  have h_int_le : ∫ y, fc y ∂μ ≤ C₀ :=
    le_of_tendsto (hvague fc) (Eventually.of_forall fun i ↦ by
      have : IsLocallyFiniteMeasure (μs i) :=
        (hUTB.isTranslationBounded i).isLocallyFiniteMeasure
      have h_le_ball : ∫ y, fc y ∂(μs i) ≤
          ∫ y, (Metric.ball x 1).indicator (1 : E → ℝ) y ∂(μs i) := by
        refine integral_mono fc.integrable
          (((continuousOn_const.integrableOn_compact (isCompact_closedBall x 1)).mono_set
            Metric.ball_subset_closedBall).integrable_indicator measurableSet_ball) fun y ↦ ?_
        by_cases hy : y ∈ Metric.ball x 1
        · rw [Set.indicator_of_mem hy]; exact (hf_range y).2
        · rw [Set.indicator_of_notMem hy]
          exact (image_eq_zero_of_notMem_tsupport fun hc ↦ hy (hf_sub hc)).le
      rw [integral_indicator_one measurableSet_ball] at h_le_ball
      exact h_le_ball.trans
        (ENNReal.toReal_le_of_le_ofReal C₀.coe_nonneg (by simpa using hC₀ i x)))
  exact h_le_int.trans ((ENNReal.ofReal_le_ofReal h_int_le).trans (by simp))

/-- **Sequential vague compactness** of uniformly translation-bounded sequences: every uniformly
translation-bounded sequence `μs : ℕ → Measure E` admits a strictly increasing subsequence
converging vaguely to a translation-bounded measure `μ` with the same unit-ball bound. -/
theorem exists_subseq_vague_tendsto_of_isUniformlyTranslationBounded
    {μs : ℕ → Measure E} (hUTB : IsUniformlyTranslationBounded μs) :
    ∃ (μ : Measure E) (φ : ℕ → ℕ), IsTranslationBounded μ ∧ StrictMono φ ∧
      ∀ f : C_c(E, ℝ), Tendsto (fun n ↦ ∫ x, f x ∂(μs (φ n))) atTop (𝓝 (∫ x, f x ∂μ)) := by
  obtain ⟨C₀, hC₀⟩ := isUniformlyTranslationBounded_iff.mp hUTB
  let K : CompactExhaustion E := CompactExhaustion.choice E
  choose M hM using fun m : ℕ ↦ hUTB.exists_forall_vadd_compact_le (K.isCompact m)
  let νs : ℕ → LocallyFiniteMeasure E :=
    fun n ↦ ⟨μs n, (hUTB.isTranslationBounded n).isLocallyFiniteMeasure⟩
  have hνs_mem : ∀ n, νs n ∈ closure {ν : LocallyFiniteMeasure E |
      ∀ m, (ν : Measure E) (K m) ≤ M m} :=
    fun n ↦ subset_closure fun m ↦ by change μs n (K m) ≤ M m; simpa using hM m n 0
  obtain ⟨ν, _, φ, hφ_mono, hφ_lim⟩ :=
    (LocallyFiniteMeasure.isCompact_closure_setOf_forall_measure_le K M).isSeqCompact hνs_mem
  have hvague : ∀ f : C_c(E, ℝ),
      Tendsto (fun n ↦ ∫ x, f x ∂(μs (φ n))) atTop (𝓝 (∫ x, f x ∂(ν : Measure E))) :=
    LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim
  have hUTB_sub : IsUniformlyTranslationBounded (fun n ↦ μs (φ n)) :=
    ⟨C₀, fun n x ↦ hC₀ (φ n) x⟩
  exact ⟨(ν : Measure E), φ, isTranslationBounded_of_tendsto_vague hUTB_sub hvague, hφ_mono, hvague⟩

private lemma tendsto_integral_schwartz_of_vague {ι : Type*} {l : Filter ι}
    {μs : ι → Measure E} (hUTB : IsUniformlyTranslationBounded μs)
    {μ : Measure E} (hμ : IsTranslationBounded μ)
    (hvague : ∀ f : C_c(E, ℝ), Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) l (𝓝 (∫ x, f x ∂μ)))
    (ψ : 𝓢(E, ℂ)) : Tendsto (fun i ↦ ∫ x, ψ x ∂(μs i)) l (𝓝 (∫ x, ψ x ∂μ)) := by
  let μs' : Option ι → Measure E := Option.elim' μ μs
  have hUTB' : IsUniformlyTranslationBounded μs' := by
    obtain ⟨C₁, hC₁⟩ := isUniformlyTranslationBounded_iff.mp hUTB
    obtain ⟨C₂, hC₂⟩ := isTranslationBounded_iff.mp hμ
    exact ⟨max C₁ C₂, fun o x ↦ by
      cases o with
      | none => exact (hC₂ x).trans (ENNReal.coe_le_coe.mpr (le_max_right _ _))
      | some i => exact (hC₁ i x).trans (ENNReal.coe_le_coe.mpr (le_max_left _ _))⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  let N := 2 * Module.finrank ℝ E
  obtain ⟨M, _, hM⟩ := hUTB'.exists_integral_one_add_norm_pow_le
  let C_ψ : ℝ :=
    (2 : ℝ) ^ (N + 1) * (SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ (N + 1) 0 ψ)
  have hpt (x : E) : (1 + ‖x‖) * ‖ψ x‖ ≤ C_ψ * (1 + ‖x‖) ^ (-(N : ℝ)) := by
    have hpow : (1 + ‖x‖) ^ (N + 1) * ‖ψ x‖ ≤ C_ψ := by
      rcases le_total ‖x‖ 1 with hx | hx
      · exact (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
          (by simpa using SchwartzMap.le_seminorm ℝ 0 0 ψ x) (norm_nonneg _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (apply_nonneg _ _)) (by positivity))
      · calc (1 + ‖x‖) ^ (N + 1) * ‖ψ x‖ ≤ (2 : ℝ) ^ (N + 1) * (‖x‖ ^ (N + 1) * ‖ψ x‖) := by
              rw [← mul_assoc, ← mul_pow]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)
          _ ≤ (2 : ℝ) ^ (N + 1) * SchwartzMap.seminorm ℝ (N + 1) 0 ψ :=
              mul_le_mul_of_nonneg_left (by simpa using SchwartzMap.le_seminorm ℝ (N + 1) 0 ψ x)
                (by positivity)
          _ ≤ C_ψ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (apply_nonneg _ _))
              (by positivity)
    calc (1 + ‖x‖) * ‖ψ x‖ = (1 + ‖x‖) ^ (-(N : ℝ)) * ((1 + ‖x‖) ^ (N + 1) * ‖ψ x‖) := by
          rw [← Real.rpow_natCast (1 + ‖x‖) (N + 1), ← mul_assoc, ← Real.rpow_add (by positivity)]
          push_cast; simp [Real.rpow_one]
      _ ≤ C_ψ * (1 + ‖x‖) ^ (-(N : ℝ)) :=
          (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (mul_comm _ _)
  let χ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let R : ℝ := max 1 (3 * C_ψ * M / ε)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_err : C_ψ * M / (1 + R) < ε / 3 := by
    have h1R : 3 * C_ψ * M / ε < 1 + R := (le_max_right 1 _).trans_lt (lt_one_add R)
    rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hε] at h1R; linarith
  let fRe : C_c(E, ℝ) :=
    ⟨⟨fun x ↦ χ (R⁻¹ • x) * (ψ x).re, (χ.continuous.comp (continuous_const.smul continuous_id)).mul
      (Complex.continuous_re.comp ψ.continuous)⟩,
      (χ.hasCompactSupport.comp_smul (inv_ne_zero hR_pos.ne')).mul_right⟩
  let fIm : C_c(E, ℝ) :=
    ⟨⟨fun x ↦ χ (R⁻¹ • x) * (ψ x).im, (χ.continuous.comp (continuous_const.smul continuous_id)).mul
      (Complex.continuous_im.comp ψ.continuous)⟩,
      (χ.hasCompactSupport.comp_smul (inv_ne_zero hR_pos.ne')).mul_right⟩
  let gC : E → ℂ := fun x ↦ Complex.ofRealCLM (fRe x) + Complex.I * Complex.ofRealCLM (fIm x)
  have hgC_eq : gC = fun x ↦ (χ (R⁻¹ • x) : ℂ) * ψ x := by
    ext x; dsimp [gC, fRe, fIm]; push_cast
    rw [show ↑(χ (R⁻¹ • x)) * ↑(ψ x).re + Complex.I * (↑(χ (R⁻¹ • x)) * ↑(ψ x).im) =
      ↑(χ (R⁻¹ • x)) * (↑(ψ x).re + ↑(ψ x).im * Complex.I) by ring, Complex.re_add_im]
  have htail_bound (o : Option ι) :
      ‖∫ x, ψ x ∂(μs' o) - ∫ x, gC x ∂(μs' o)‖ ≤ C_ψ * M / (1 + R) := by
    let _ := (hUTB'.isTranslationBounded o).isLocallyFiniteMeasure
    let _ := (hUTB'.isTranslationBounded o).hasTemperateGrowth
    have hint_gC : Integrable gC (μs' o) :=
      (Complex.ofRealCLM.integrable_comp fRe.integrable).add
        ((Complex.ofRealCLM.integrable_comp fIm.integrable).const_mul Complex.I)
    rw [← integral_sub ψ.integrable hint_gC]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle_pt (x : E) : ‖ψ x - gC x‖ ≤ (C_ψ / (1 + R)) * (1 + ‖x‖) ^ (-(N : ℝ)) := by
      rw [hgC_eq, show ψ x - (χ (R⁻¹ • x) : ℂ) * ψ x = ((1 - χ (R⁻¹ • x) : ℝ) : ℂ) * ψ x by
        push_cast; ring, norm_mul, Complex.norm_real]
      rcases lt_or_ge ‖x‖ R with hx | hx
      · have hx' : R⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv,
            Real.norm_of_nonneg hR_pos.le, inv_mul_le_iff₀ hR_pos, mul_one]; exact hx.le
        rw [χ.one_of_mem_closedBall hx', sub_self, norm_zero, zero_mul]; positivity
      · have hχ_bd : ‖1 - χ (R⁻¹ • x)‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [χ.le_one (x := R⁻¹ • x)], by linarith [χ.nonneg (x := R⁻¹ • x)]⟩
        calc ‖1 - χ (R⁻¹ • x)‖ * ‖ψ x‖ ≤ 1 * ‖ψ x‖ :=
              mul_le_mul_of_nonneg_right hχ_bd (norm_nonneg _)
          _ ≤ ((1 + ‖x‖) / (1 + R)) * ‖ψ x‖ :=
              mul_le_mul_of_nonneg_right ((one_le_div (by positivity)).mpr (by linarith))
                (norm_nonneg _)
          _ = ((1 + ‖x‖) * ‖ψ x‖) / (1 + R) := by ring
          _ ≤ (C_ψ / (1 + R)) * (1 + ‖x‖) ^ (-(N : ℝ)) :=
              (div_le_div_of_nonneg_right (hpt x) (by positivity)).trans_eq (by ring)
    exact ((integral_mono (ψ.integrable.sub hint_gC).norm ((hM o).1.const_mul _) hle_pt).trans_eq
      (integral_const_mul _ _)).trans
      ((mul_le_mul_of_nonneg_left (hM o).2 (by positivity)).trans_eq (by ring))
  have h_eq (ν : Measure E) [IsLocallyFiniteMeasure ν] :
      ∫ x, gC x ∂ν = ((∫ x, fRe x ∂ν : ℝ) : ℂ) + Complex.I * ((∫ x, fIm x ∂ν : ℝ) : ℂ) := by
    dsimp only [gC]
    rw [integral_add (Complex.ofRealCLM.integrable_comp fRe.integrable)
      ((Complex.ofRealCLM.integrable_comp fIm.integrable).const_mul Complex.I), integral_const_mul]
    congr 1
    · simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm fRe.integrable
    · congr 1
      simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm fIm.integrable
  have hgC_lim : Tendsto (fun i ↦ ∫ x, gC x ∂(μs i)) l (𝓝 (∫ x, gC x ∂μ)) := by
    let _ := hμ.isLocallyFiniteMeasure; rw [h_eq μ]
    exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hvague fRe)).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hvague fIm)).const_mul
        Complex.I)).congr fun i ↦ by
      let _ := (hUTB.isTranslationBounded i).isLocallyFiniteMeasure; exact (h_eq (μs i)).symm
  filter_upwards [Metric.tendsto_nhds.mp hgC_lim (ε / 3) (by linarith)] with i hi
  have h1 : dist (∫ x, ψ x ∂(μs i)) (∫ x, gC x ∂(μs i)) < ε / 3 := by
    rw [dist_eq_norm]; exact (htail_bound (some i)).trans_lt hR_err
  have h2 : dist (∫ x, gC x ∂μ) (∫ x, ψ x ∂μ) < ε / 3 := by
    rw [dist_comm, dist_eq_norm]; exact (htail_bound none).trans_lt hR_err
  exact (dist_triangle _ (∫ x, gC x ∂(μs i)) _).trans_lt
    ((add_lt_add h1 ((dist_triangle _ (∫ x, gC x ∂μ) _).trans_lt (add_lt_add hi h2))).trans_eq
      (by ring))

private lemma tendsto_vague_of_integral_schwartz {ι : Type*} {l : Filter ι}
    {μs : ι → Measure E} (hUTB : IsUniformlyTranslationBounded μs)
    {μ : Measure E} (hμ : IsTranslationBounded μ)
    (htemp : ∀ ψ : 𝓢(E, ℂ), Tendsto (fun i ↦ ∫ x, ψ x ∂(μs i)) l (𝓝 (∫ x, ψ x ∂μ)))
    (f : C_c(E, ℝ)) : Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) l (𝓝 (∫ x, f x ∂μ)) := by
  let μs' : Option ι → Measure E := Option.elim' μ μs
  have hUTB' : IsUniformlyTranslationBounded μs' := by
    obtain ⟨C₁, hC₁⟩ := isUniformlyTranslationBounded_iff.mp hUTB
    obtain ⟨C₂, hC₂⟩ := isTranslationBounded_iff.mp hμ
    exact ⟨max C₁ C₂, fun o x ↦ by
      cases o with
      | none => exact (hC₂ x).trans (ENNReal.coe_le_coe.mpr (le_max_right _ _))
      | some i => exact (hC₁ i x).trans (ENNReal.coe_le_coe.mpr (le_max_left _ _))⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  let K := tsupport f; let K₁ := Metric.cthickening 1 K
  obtain ⟨M₁, hM₁⟩ := hUTB'.exists_forall_vadd_compact_le f.hasCompactSupport.cthickening
  let δ : ℝ := ε / (3 * ((M₁ : ℝ) + 1)); have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨φ, hφ_supp, hφ_dist⟩ := f.continuous.exists_testFunction_dist_le (Ω := (⊤ : Opens E))
    f.hasCompactSupport subset_rfl zero_lt_one (Set.subset_univ _) hδ
  have hdiff_bound (o : Option ι) :
      |∫ x, f x ∂(μs' o) - ∫ x, φ x ∂(μs' o)| ≤ (M₁ : ℝ) * δ := by
    let _ := (hUTB'.isTranslationBounded o).isLocallyFiniteMeasure
    rw [← integral_sub f.integrable
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport),
      show ∫ x, (f x - φ x) ∂(μs' o) = ∫ x in K₁, (f x - φ x) ∂(μs' o) by
        symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun hc ↦
              hx (Metric.self_subset_cthickening (δ := 1) K hc),
            image_eq_zero_of_notMem_tsupport fun hc ↦ hx (hφ_supp hc)],
      ← Real.norm_eq_abs]
    exact (norm_setIntegral_le_of_norm_le_const (C := δ)
      ((by simpa using hM₁ o 0 : μs' o K₁ ≤ M₁).trans_lt ENNReal.coe_lt_top) fun x _ ↦ by
        simpa [Real.dist_eq, abs_sub_comm] using hφ_dist x).trans
      ((mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal M₁.coe_nonneg
        (by simpa using hM₁ o 0)) hδ.le).trans_eq (mul_comm _ _))
  have hMδ : (M₁ : ℝ) * δ < ε / 3 := by
    have hlt : (M₁ : ℝ) / ((M₁ : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hden : (M₁ : ℝ) + 1 ≠ 0 := by positivity
    calc (M₁ : ℝ) * δ = ((M₁ : ℝ) / ((M₁ : ℝ) + 1)) * (ε / 3) := by dsimp [δ]; field_simp [hden]
      _ < 1 * (ε / 3) := mul_lt_mul_of_pos_right hlt (by linarith)
      _ = ε / 3 := one_mul _
  let φC : 𝓢(E, ℂ) := (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  have h_eq_re (ν : Measure E) [IsLocallyFiniteMeasure ν] : (∫ x, φC x ∂ν).re = ∫ x, φ x ∂ν := by
    have hcoe : (fun x ↦ φC x) = fun x ↦ Complex.ofRealCLM (φ x) := rfl
    rw [hcoe, Complex.ofRealCLM.integral_comp_comm
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)]
    simp [Complex.ofRealCLM_apply]
  have hφ_lim : Tendsto (fun i ↦ ∫ x, φ x ∂(μs i)) l (𝓝 (∫ x, φ x ∂μ)) := by
    let _ := hμ.isLocallyFiniteMeasure; rw [← h_eq_re μ]
    exact (Complex.continuous_re.continuousAt.tendsto.comp (htemp φC)).congr fun i ↦ by
      let _ := (hUTB.isTranslationBounded i).isLocallyFiniteMeasure; exact h_eq_re (μs i)
  filter_upwards [Metric.tendsto_nhds.mp hφ_lim (ε / 3) (by linarith)] with i hi
  rw [Real.dist_eq] at hi ⊢
  have h1 := hdiff_bound (some i); have h2 := hdiff_bound none
  simp only [μs', Option.elim'_some, Option.elim'_none] at h1 h2
  have htri : |∫ x, f x ∂(μs i) - ∫ x, f x ∂μ| ≤
      |∫ x, f x ∂(μs i) - ∫ x, φ x ∂(μs i)| +
        (|∫ x, φ x ∂(μs i) - ∫ x, φ x ∂μ| + |∫ x, φ x ∂μ - ∫ x, f x ∂μ|) :=
    (abs_sub_le _ _ _).trans (add_le_add_right (abs_sub_le _ _ _) _)
  rw [abs_sub_comm (∫ x, φ x ∂μ) (∫ x, f x ∂μ)] at htri; linarith

/-- **Equivalence between vague convergence and convergence in `𝓢'(E, ℂ)`** for uniformly
translation-bounded families of measures. -/
theorem tendsto_vague_iff_tendsto_toTemperedDistribution {ι : Type*} {l : Filter ι}
    {μs : ι → Measure E} (hUTB : IsUniformlyTranslationBounded μs)
    {μ : Measure E} (hμ : IsTranslationBounded μ) :
    (∀ f : C_c(E, ℝ), Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) l (𝓝 (∫ x, f x ∂μ))) ↔
      Tendsto (fun i ↦
          let _ := (hUTB.isTranslationBounded i).hasTemperateGrowth
          (μs i).toTemperedDistribution)
        l (𝓝 (let _ := hμ.hasTemperateGrowth; μ.toTemperedDistribution)) := by
  let _ : ∀ i, (μs i).HasTemperateGrowth := fun i ↦ (hUTB.isTranslationBounded i).hasTemperateGrowth
  let _ : μ.HasTemperateGrowth := hμ.hasTemperateGrowth
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  simp only [Measure.toTemperedDistribution_apply]
  exact ⟨fun h ψ ↦ tendsto_integral_schwartz_of_vague hUTB hμ h ψ,
    fun h f ↦ tendsto_vague_of_integral_schwartz hUTB hμ h f⟩

/-- If `μs` converges vaguely to `μ` along `[l.NeBot]` and vanishes eventually on an open set `U`,
then `μ U = 0`. -/
theorem measure_eq_zero_of_isOpen_of_tendsto_vague {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs : ι → Measure E} {μ : Measure E} [IsLocallyFiniteMeasure μ]
    (hvague : ∀ f : C_c(E, ℝ), Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) l (𝓝 (∫ x, f x ∂μ)))
    {U : Set E} (hU : IsOpen U) (hzero : ∀ᶠ i in l, μs i U = 0) : μ U = 0 := by
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  rw [hU.measure_eq_iSup_isCompact]
  refine iSup₂_eq_bot.mpr fun K hKU ↦ iSup_eq_bot.mpr fun hK ↦ ?_
  obtain ⟨f, hf_one, hf_supp, hf_sub, hf_range⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
  let fc : C_c(E, ℝ) := ⟨f, hasCompactSupport_def.mpr hf_supp⟩
  have hint_zero : ∫ x, fc x ∂μ = 0 := tendsto_nhds_unique (hvague fc) (tendsto_const_nhds.congr'
    (hzero.mono fun i hi ↦ (integral_eq_zero_of_ae (ae_iff.mpr (measure_mono_null (fun x hx ↦
      by_contra fun hnx ↦ hx (image_eq_zero_of_notMem_tsupport fun hc ↦ hnx (hf_sub hc)))
        hi))).symm))
  have hK_le : μ.real K ≤ 0 := by
    have hfc_one : Set.EqOn (fc : E → ℝ) (1 : E → ℝ) K := hf_one
    have h1 : ∫ x in K, fc x ∂μ = μ.real K := by
      rw [setIntegral_congr_fun hK.measurableSet hfc_one]; simp
    exact h1 ▸ hint_zero ▸
      setIntegral_le_integral fc.integrable (ae_of_all _ fun x ↦ (hf_range x).1)
  exact (measureReal_eq_zero_iff hK.measure_lt_top.ne).mp (le_antisymm hK_le measureReal_nonneg)

/-- Closed support preservation under vague convergence. -/
theorem support_subset_of_tendsto_vague {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs : ι → Measure E} {μ : Measure E} [IsLocallyFiniteMeasure μ]
    (hvague : ∀ f : C_c(E, ℝ), Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) l (𝓝 (∫ x, f x ∂μ)))
    {F : Set E} (hF : IsClosed F) (hsupp : ∀ᶠ i in l, μs i Fᶜ = 0) :
    μ Fᶜ = 0 ∧ μ.support ⊆ F :=
  let h := measure_eq_zero_of_isOpen_of_tendsto_vague hvague hF.isOpen_compl hsupp
  ⟨h, Measure.support_subset_of_isClosed hF (ae_iff.mpr h)⟩

private lemma isLocallyFiniteMeasure_comap_subtype_isOpen {U : Set E} (hU : IsOpen U)
    (ρ : Measure E) [IsLocallyFiniteMeasure ρ] :
    IsLocallyFiniteMeasure (ρ.comap (Subtype.val : U → E)) :=
  ⟨fun x ↦ by
    obtain ⟨K, hK_comp, hK_mem⟩ := exists_compact_mem_nhds x.1
    obtain ⟨V, hV_sub, hV_open, hxV⟩ := _root_.mem_nhds_iff.mp hK_mem
    refine ⟨Subtype.val ⁻¹' (V ∩ U),
      ((hV_open.inter hU).preimage continuous_subtype_val).mem_nhds ⟨hxV, x.2⟩, ?_⟩
    rw [hU.isOpenEmbedding_subtypeVal.measurableEmbedding.comap_apply ρ]
    have hsub : Subtype.val '' (Subtype.val ⁻¹' (V ∩ U) : Set U) ⊆ K := by
      rintro _ ⟨z, hz, rfl⟩; exact hV_sub hz.1
    exact (measure_mono hsub).trans_lt hK_comp.measure_lt_top⟩

/-- Open-set restriction invariance under vague convergence. -/
theorem restrict_eq_of_isOpen_of_tendsto_vague {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs : ι → Measure E} {μ ν : Measure E} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (hvague : ∀ f : C_c(E, ℝ), Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) l (𝓝 (∫ x, f x ∂μ)))
    {U : Set E} (hU : IsOpen U) (hrest : ∀ᶠ i in l, (μs i).restrict U = ν.restrict U) :
    μ.restrict U = ν.restrict U := by
  let _ : LocallyCompactSpace U := hU.locallyCompactSpace
  let _ := isLocallyFiniteMeasure_comap_subtype_isOpen hU μ
  let _ := isLocallyFiniteMeasure_comap_subtype_isOpen hU ν
  have : (μ.comap (Subtype.val : U → E)).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have : (ν.comap (Subtype.val : U → E)).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have heq_comap : μ.comap (Subtype.val : U → E) = ν.comap (Subtype.val : U → E) := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
    let g₀ : C_c(E, ℝ) :=
      { toFun := Function.extend Subtype.val g 0
        continuous_toFun := g.hasCompactSupport.continuous_extend_zero hU g.continuous
        hasCompactSupport' := g.hasCompactSupport.extend_zero continuous_subtype_val }
    have hg₀_compl : ∀ x ∉ U, g₀ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hc ↦
      hx ((g.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val).trans
        (Subtype.coe_image_subset _ _) hc)
    have hint_eq (ρ : Measure E) : ∫ x : U, g x ∂(ρ.comap Subtype.val) = ∫ x, g₀ x ∂ρ := by
      rw [show (fun x : U ↦ g x) = fun x : U ↦ g₀ (x : E) from
          funext fun x ↦ (Subtype.val_injective.extend_apply g 0 x).symm,
        integral_subtype_comap hU.measurableSet g₀,
        setIntegral_eq_integral_of_forall_compl_eq_zero hg₀_compl]
    have h_ev : ∀ᶠ i in l, ∫ x, g₀ x ∂(μs i) = ∫ x, g₀ x ∂ν := hrest.mono fun i hi ↦ by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg₀_compl,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν) hg₀_compl, hi]
    rw [hint_eq μ, hint_eq ν]
    exact tendsto_nhds_unique (hvague g₀) (tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm))
  calc μ.restrict U = (μ.comap Subtype.val).map Subtype.val :=
        (map_comap_subtype_coe hU.measurableSet μ).symm
    _ = (ν.comap Subtype.val).map Subtype.val := congrArg (Measure.map Subtype.val) heq_comap
    _ = ν.restrict U := map_comap_subtype_coe hU.measurableSet ν

end VagueCompactnessAndTempered

/-! ### 2. Positive/positive-definite tempered distributions and Section 2.2 lemmas -/

section TemperedFourierAndConvolution

variable {d : ℕ}

/-- A tempered distribution `α` on `ℝ^d` is *positive* if `α φ` is a nonnegative real number for
every nonnegative real-valued Schwartz function `φ`. -/
@[expose] def IsPositiveTempered (α : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) : Prop :=
  ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
    (∀ x, (φ x).im = 0 ∧ 0 ≤ (φ x).re) → (α φ).im = 0 ∧ 0 ≤ (α φ).re

theorem isPositiveTempered_def (α : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    IsPositiveTempered α = (∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      (∀ x, (φ x).im = 0 ∧ 0 ≤ (φ x).re) → (α φ).im = 0 ∧ 0 ≤ (α φ).re) := rfl

@[simp, grind =] theorem isPositiveTempered_iff {α : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} :
    IsPositiveTempered α ↔ ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      (∀ x, (φ x).im = 0 ∧ 0 ≤ (φ x).re) → (α φ).im = 0 ∧ 0 ≤ (α φ).re := Iff.rfl

/-- Every positive Borel measure of temperate growth defines a positive tempered distribution. -/
theorem isPositiveTempered_toTemperedDistribution
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [μ.HasTemperateGrowth] :
    IsPositiveTempered μ.toTemperedDistribution := fun φ hφ ↦ by
  simp only [Measure.toTemperedDistribution_apply]
  have him : (∫ x, φ x ∂μ).im = ∫ x, (φ x).im ∂μ :=
    (Complex.imCLM.integral_comp_comm φ.integrable).symm
  have hre : (∫ x, φ x ∂μ).re = ∫ x, (φ x).re ∂μ :=
    (Complex.reCLM.integral_comp_comm φ.integrable).symm
  rw [him, hre, integral_congr_ae (.of_forall fun x ↦ (hφ x).1), integral_zero]
  exact ⟨rfl, integral_nonneg fun x ↦ (hφ x).2⟩

/-- A tempered distribution `α` on `ℝ^d` is *positive-definite* if its Fourier transform `𝓕 α` is
a positive tempered distribution. -/
@[expose] def IsPositiveDefiniteTempered (α : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) : Prop :=
  IsPositiveTempered (𝓕 α)

theorem isPositiveDefiniteTempered_def (α : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    IsPositiveDefiniteTempered α = IsPositiveTempered (𝓕 α) := rfl

@[simp, grind =] theorem isPositiveDefiniteTempered_iff {α : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} :
    IsPositiveDefiniteTempered α ↔ IsPositiveTempered (𝓕 α) := Iff.rfl

/-- If a measure `γ` of temperate growth has distributional Fourier transform represented by a
positive measure `σ` of temperate growth, then `γ.toTemperedDistribution` is positive-definite. -/
theorem isPositiveDefiniteTempered_of_fourier_eq_measure
    {γ σ : Measure (EuclideanSpace ℝ (Fin d))} [γ.HasTemperateGrowth] [σ.HasTemperateGrowth]
    (hF : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), ∫ t, 𝓕 φ t ∂γ = ∫ y, φ y ∂σ) :
    IsPositiveDefiniteTempered γ.toTemperedDistribution := fun φ hφ ↦ by
  have heq : (𝓕 γ.toTemperedDistribution) φ = σ.toTemperedDistribution φ := by
    simp only [TemperedDistribution.fourier_apply, Measure.toTemperedDistribution_apply]
    exact hF φ
  rw [heq]
  exact isPositiveTempered_toTemperedDistribution σ φ hφ

private lemma fourier_compSubConst_apply (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x t : EuclideanSpace ℝ (Fin d)) :
    𝓕 (φ.compSubConstCLM ℂ x) t = expChar t x * 𝓕 φ t := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  have hsub := MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure _))
    (fun y : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (((-(2 * Real.pi * inner ℝ (y + x) t) : ℝ) : ℂ) * Complex.I) • φ y) x
  have h1 : (∫ y : EuclideanSpace ℝ (Fin d),
      Complex.exp (((-2 * Real.pi * inner ℝ y t : ℝ) : ℂ) * Complex.I) •
        (φ.compSubConstCLM ℂ x) y) =
      ∫ y : EuclideanSpace ℝ (Fin d),
        Complex.exp (((-(2 * Real.pi * inner ℝ (y + x) t) : ℝ) : ℂ) * Complex.I) • φ y := by
    rw [← hsub]; refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; rw [sub_add_cancel]
    have hexp : (-2 * Real.pi * inner ℝ y t : ℝ) = -(2 * Real.pi * inner ℝ y t) := by ring
    rw [hexp]; rfl
  rw [h1, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only; simp only [smul_eq_mul, expChar_def, inner_add_left, real_inner_comm x t]
  rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- **Elementary positive-definite Fourier-measure theorem**: if a uniformly translation-bounded
sequence of positive measures `γs` converges vaguely to `γ`, and each `γs n` has distributional
Fourier transform represented by a positive locally finite measure `σs n`, then `{σs n}` is
uniformly translation-bounded and there exists a positive translation-bounded Borel measure `σ`
representing `𝓕 γ` on all Schwartz functions (`∫ 𝓕 φ ∂γ = ∫ φ ∂σ`). -/
theorem exists_fourierMeasure_of_tendsto_vague_positiveDefinite
    {γs σs : ℕ → Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (EuclideanSpace ℝ (Fin d))}
    (hγs_utb : IsUniformlyTranslationBounded γs) (hγ_tb : IsTranslationBounded γ)
    (hγ_lim : ∀ f : C_c(EuclideanSpace ℝ (Fin d), ℝ),
      Tendsto (fun n ↦ ∫ x, f x ∂(γs n)) atTop (𝓝 (∫ x, f x ∂γ)))
    (hσs_lf : ∀ n, IsLocallyFiniteMeasure (σs n))
    (hσs_int : ∀ n (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)), Integrable (φ : _ → ℂ) (σs n))
    (hpair : ∀ n (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      ∫ t, 𝓕 φ t ∂(γs n) = ∫ y, φ y ∂(σs n)) :
    ∃ σ : Measure (EuclideanSpace ℝ (Fin d)), IsTranslationBounded σ ∧
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), ∫ t, 𝓕 φ t ∂γ = ∫ y, φ y ∂σ := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φB : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp χ.contDiff)
  obtain ⟨B, hB0, hB⟩ := hγs_utb.exists_integral_norm_sub_le (𝓕 φB)
  have hσs_utb : IsUniformlyTranslationBounded σs := by
    refine ⟨⟨B, hB0⟩, fun n x ↦ ?_⟩
    let _ := hσs_lf n
    let φx : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := φB.compSubConstCLM ℂ x
    have hre_ge : ∀ y : EuclideanSpace ℝ (Fin d),
        (Metric.ball x 1).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y ≤ (φx y).re := fun y ↦ by
      have hval : (φx y).re = χ (y - x) := by
        change (((χ (y - x) : ℝ) : ℂ)).re = χ (y - x); simp
      rw [hval]
      by_cases hy : y ∈ Metric.ball x 1
      · rw [Set.indicator_of_mem hy]
        have hmem : y - x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right, Metric.mem_ball, dist_eq_norm] using
            (Metric.mem_ball.mp hy).le
        exact (χ.one_of_mem_closedBall hmem).ge
      · rw [Set.indicator_of_notMem hy]; exact χ.nonneg
    have hball_int :
        Integrable ((Metric.ball x 1).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) (σs n) :=
      ((continuousOn_const.integrableOn_compact (isCompact_closedBall x 1)).mono_set
        Metric.ball_subset_closedBall).integrable_indicator measurableSet_ball
    have hle_real : (σs n).real (Metric.ball x 1) ≤ B := by
      have hre_eq : ∫ y, (φx y).re ∂(σs n) = (∫ y, φx y ∂(σs n)).re :=
        Complex.reCLM.integral_comp_comm (hσs_int n φx)
      calc (σs n).real (Metric.ball x 1)
          = ∫ y, (Metric.ball x 1).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y ∂(σs n) :=
              (integral_indicator_one measurableSet_ball).symm
        _ ≤ ∫ y, (φx y).re ∂(σs n) := integral_mono hball_int (hσs_int n φx).re hre_ge
        _ = (∫ y, φx y ∂(σs n)).re := hre_eq
        _ ≤ ‖∫ y, φx y ∂(σs n)‖ := Complex.re_le_norm _
        _ = ‖∫ t, 𝓕 φx t ∂(γs n)‖ := by rw [hpair n φx]
        _ ≤ ∫ t, ‖𝓕 φx t‖ ∂(γs n) := norm_integral_le_integral_norm _
        _ = ∫ t, ‖𝓕 φB t‖ ∂(γs n) := integral_congr_ae (.of_forall fun t ↦ by
            dsimp only [φx]; rw [fourier_compSubConst_apply, norm_mul, norm_expChar, one_mul])
        _ ≤ B := by simpa using hB n 0
    rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := σs n)).ne]
    exact (ENNReal.ofReal_le_ofReal hle_real).trans_eq (ENNReal.ofReal_eq_coe_nnreal hB0)
  obtain ⟨σ, sub, hσ_tb, hsub_mono, hσ_vague⟩ :=
    exists_subseq_vague_tendsto_of_isUniformlyTranslationBounded hσs_utb
  refine ⟨σ, hσ_tb, fun φ ↦ ?_⟩
  have hσ_sub_utb : IsUniformlyTranslationBounded (fun n ↦ σs (sub n)) :=
    let ⟨C, hC⟩ := isUniformlyTranslationBounded_iff.mp hσs_utb; ⟨C, fun n x ↦ hC (sub n) x⟩
  have hγ_sub_utb : IsUniformlyTranslationBounded (fun n ↦ γs (sub n)) :=
    let ⟨C, hC⟩ := isUniformlyTranslationBounded_iff.mp hγs_utb; ⟨C, fun n x ↦ hC (sub n) x⟩
  have hσ_sch : Tendsto (fun n ↦ ∫ y, φ y ∂(σs (sub n))) atTop (𝓝 (∫ y, φ y ∂σ)) :=
    tendsto_integral_schwartz_of_vague hσ_sub_utb hσ_tb hσ_vague φ
  have hγ_sch : Tendsto (fun n ↦ ∫ t, 𝓕 φ t ∂(γs (sub n))) atTop (𝓝 (∫ t, 𝓕 φ t ∂γ)) :=
    tendsto_integral_schwartz_of_vague hγ_sub_utb hγ_tb
      (fun f ↦ (hγ_lim f).comp hsub_mono.tendsto_atTop) (𝓕 φ)
  exact tendsto_nhds_unique hγ_sch (hσ_sch.congr fun n ↦ (hpair (sub n) φ).symm)

private lemma hasTemperateGrowth_expChar (y : EuclideanSpace ℝ (Fin d)) :
    (fun t : EuclideanSpace ℝ (Fin d) ↦ expChar t y).HasTemperateGrowth := by
  have hlin : Function.HasTemperateGrowth
      (fun t : EuclideanSpace ℝ (Fin d) ↦ -(2 * Real.pi) * inner ℝ t y) := by fun_prop
  have hcomp : Function.HasTemperateGrowth
      (fun t : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (((-(2 * Real.pi) * inner ℝ t y : ℝ) : ℂ) *
        Complex.I)) := Complex.hasTemperateGrowth_exp_mul_I.comp hlin
  have heq : (fun t : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (((-(2 * Real.pi) * inner ℝ t y : ℝ) : ℂ) * Complex.I)) =
      fun t : EuclideanSpace ℝ (Fin d) ↦ expChar t y := funext fun t ↦ by
    simp only [expChar_def]; congr 1; push_cast; ring
  exact heq ▸ hcomp

/-- **Boundedness from Fourier transform of a translation-bounded measure**: if `μ` is
translation-bounded and a locally finite positive Borel measure `σ` satisfies `∫ 𝓕 φ ∂μ = ∫ φ ∂σ`
for all `φ ∈ 𝓢(ℝ^d, ℂ)`, then `σ` is also translation-bounded. -/
theorem isTranslationBounded_of_fourier_eq_measure
    {μ σ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsTranslationBounded μ) [IsLocallyFiniteMeasure σ]
    (hF : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), ∫ t, 𝓕 φ t ∂μ = ∫ t, φ t ∂σ) :
    IsTranslationBounded σ := by
  let _ := hμ.isLocallyFiniteMeasure
  let _ := hμ.hasTemperateGrowth
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φB : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp χ.contDiff)
  let B : ℝ := ∫ t, ‖𝓕 φB t‖ ∂μ
  have hB0 : 0 ≤ B := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨⟨B, hB0⟩, fun x ↦ ?_⟩
  let φx : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := φB.compSubConstCLM ℂ x
  have hφx_supp : HasCompactSupport (φx : EuclideanSpace ℝ (Fin d) → ℂ) := by
    have hsuppB : HasCompactSupport (φB : EuclideanSpace ℝ (Fin d) → ℂ) :=
      χ.hasCompactSupport.comp_left Complex.ofReal_zero
    exact hsuppB.comp_homeomorph (Homeomorph.subRight x)
  have hint_φx : Integrable (φx : EuclideanSpace ℝ (Fin d) → ℂ) σ :=
    φx.continuous.integrable_of_hasCompactSupport hφx_supp
  have hre_ge : ∀ y : EuclideanSpace ℝ (Fin d),
      (Metric.ball x 1).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y ≤ (φx y).re := fun y ↦ by
    have hval : (φx y).re = χ (y - x) := by
      change (((χ (y - x) : ℝ) : ℂ)).re = χ (y - x); simp
    rw [hval]
    by_cases hy : y ∈ Metric.ball x 1
    · rw [Set.indicator_of_mem hy]
      have hmem : y - x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right, Metric.mem_ball, dist_eq_norm] using
          (Metric.mem_ball.mp hy).le
      exact (χ.one_of_mem_closedBall hmem).ge
    · rw [Set.indicator_of_notMem hy]; exact χ.nonneg
  have hball_int :
      Integrable ((Metric.ball x 1).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) σ :=
    ((continuousOn_const.integrableOn_compact (isCompact_closedBall x 1)).mono_set
      Metric.ball_subset_closedBall).integrable_indicator measurableSet_ball
  have hle_real : σ.real (Metric.ball x 1) ≤ B := by
    have hre_eq : ∫ y, (φx y).re ∂σ = (∫ y, φx y ∂σ).re :=
      Complex.reCLM.integral_comp_comm hint_φx
    calc σ.real (Metric.ball x 1)
        = ∫ y, (Metric.ball x 1).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y ∂σ :=
            (integral_indicator_one measurableSet_ball).symm
      _ ≤ ∫ y, (φx y).re ∂σ := integral_mono hball_int hint_φx.re hre_ge
      _ = (∫ y, φx y ∂σ).re := hre_eq
      _ ≤ ‖∫ y, φx y ∂σ‖ := Complex.re_le_norm _
      _ = ‖∫ t, 𝓕 φx t ∂μ‖ := by rw [hF φx]
      _ ≤ ∫ t, ‖𝓕 φx t‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ t, ‖𝓕 φB t‖ ∂μ := integral_congr_ae (.of_forall fun t ↦ by
          dsimp only [φx]; rw [fourier_compSubConst_apply, norm_mul, norm_expChar, one_mul])
  rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := σ)).ne]
  exact (ENNReal.ofReal_le_ofReal hle_real).trans_eq (ENNReal.ofReal_eq_coe_nnreal hB0)

/-- **Lemma 2.1**: if `ν` is a finite Borel measure on `ℝ^d` and `μ` is a
translation-bounded Borel measure whose distributional Fourier transform is represented by a
locally finite positive Borel measure `σ` (`∫ 𝓕 φ ∂μ = ∫ φ ∂σ` for all `φ ∈ 𝓢(ℝ^d, ℂ)`), then `σ`
is translation-bounded and `∫ 𝓕 φ ∂(μ ∗ ν) = ∫ t, φ t * fourierMeasure ν t ∂σ` for all
`φ ∈ 𝓢(ℝ^d, ℂ)`. -/
theorem integral_fourier_conv_finite
    {μ σ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsTranslationBounded μ) [IsLocallyFiniteMeasure σ] [IsFiniteMeasure ν]
    (hF : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), ∫ t, 𝓕 φ t ∂μ = ∫ t, φ t ∂σ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∫ x, 𝓕 φ x ∂(μ ∗ ν) = ∫ t, φ t * fourierMeasure ν t ∂σ := by
  have hσ : IsTranslationBounded σ := isTranslationBounded_of_fourier_eq_measure hμ hF
  let _ := hμ.isLocallyFiniteMeasure
  let _ := hμ.hasTemperateGrowth
  let _ := hσ.hasTemperateGrowth
  let _ := (hμ.conv_finite (ν := ν)).hasTemperateGrowth
  have hconv : ∫ x, 𝓕 φ x ∂(μ ∗ ν) = ∫ x, ∫ y, 𝓕 φ (x + y) ∂ν ∂μ :=
    integral_conv (𝓕 φ).integrable
  have hswap1 : ∫ x, ∫ y, 𝓕 φ (x + y) ∂ν ∂μ = ∫ y, ∫ x, 𝓕 φ (x + y) ∂μ ∂ν :=
    integral_integral_swap ((integrable_map_measure (𝓕 φ).continuous.aestronglyMeasurable
      measurable_add.aemeasurable).mp ((𝓕 φ).integrable (μ := μ ∗ ν)))
  have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
      ∫ x, 𝓕 φ (x + y) ∂μ = ∫ t, expChar t y * φ t ∂σ := fun y ↦ by
    have hexp_tg := hasTemperateGrowth_expChar y
    have hshift : ∫ x, 𝓕 φ (x + y) ∂μ =
        ∫ x, 𝓕 (SchwartzMap.smulLeftCLM ℂ (fun t ↦ expChar t y) φ) x ∂μ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only; rw [SchwartzMap.smulLeftCLM_apply_apply hexp_tg]
      simp only [smul_eq_mul, expChar_def, inner_add_right]
      rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hshift, hF]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; rw [SchwartzMap.smulLeftCLM_apply_apply hexp_tg, smul_eq_mul]
  have hswap2 : ∫ y, ∫ t, expChar t y * φ t ∂σ ∂ν = ∫ t, ∫ y, expChar t y * φ t ∂ν ∂σ := by
    refine integral_integral_swap ?_
    have hcont_exp : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        expChar p.2 p.1) := by simp_rw [expChar_def]; fun_prop
    have hmeas : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ expChar p.2 p.1 * φ p.2)
        (ν.prod σ) := (hcont_exp.mul (φ.continuous.comp continuous_snd)).aestronglyMeasurable
    refine (integrable_prod_iff hmeas).mpr ⟨.of_forall fun y ↦ ?_, ?_⟩
    · have hm_y : AEStronglyMeasurable (fun t ↦ expChar t y * φ t) σ :=
        ((hcont_exp.comp (continuous_const.prodMk continuous_id)).mul
          φ.continuous).aestronglyMeasurable
      exact φ.integrable.norm.mono' hm_y
        (.of_forall fun t ↦ by rw [norm_mul, expChar_comm, norm_expChar, one_mul])
    · refine (integrable_const (∫ t, ‖φ t‖ ∂σ)).congr (.of_forall fun y ↦ ?_)
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only; rw [norm_mul, norm_expChar, one_mul]
  rw [hconv, hswap1]; simp_rw [hinner]; rw [hswap2]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only; rw [integral_mul_const, mul_comm, fourierMeasure_def]

/-- Dual convolution formula needed in Section 3.2: if `γ` is translation-bounded and `σ` is a
locally finite positive Borel measure with `∫ 𝓕 φ ∂γ = ∫ φ ∂σ` for all `φ ∈ 𝓢`, and `Ω` is
bounded measurable, then for every `φ ∈ 𝓢(ℝ^d, ℂ)`,
`∫ t, φ t * fourierMeasure (volume.restrict (-Ω)) t ∂γ =
∫ x, 𝓕⁻ φ x * ((∫ y, Ω.indicator (1 : _ → ℝ) (x - y) ∂σ : ℝ) : ℂ)`. -/
theorem integral_mul_fourier_indicator_neg_eq
    {γ σ : Measure (EuclideanSpace ℝ (Fin d))}
    (hγ : IsTranslationBounded γ) [IsLocallyFiniteMeasure σ]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hF : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), ∫ t, 𝓕 φ t ∂γ = ∫ t, φ t ∂σ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∫ t, φ t * fourierMeasure (volume.restrict (-Ω)) t ∂γ =
      ∫ x, 𝓕⁻ φ x * ((∫ y, Ω.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (x - y) ∂σ
        : ℝ) : ℂ) := by
  have hσ : IsTranslationBounded σ := isTranslationBounded_of_fourier_eq_measure hγ hF
  let _ := hγ.isLocallyFiniteMeasure
  let _ := hγ.hasTemperateGrowth; let _ := hσ.hasTemperateGrowth
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  have hF_inv (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : ∫ t, 𝓕 ψ t ∂σ = ∫ t, ψ (-t) ∂γ := by
    rw [← hF (𝓕 ψ)]; refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only
    have hinv := congrFun (congrArg DFunLike.coe
      (FourierTransform.fourierInv_fourier_eq (E := 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
        (F := 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ψ)) (-t)
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg] at hinv; exact hinv
  let negL : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := LinearIsometryEquiv.neg ℝ
  let φ_neg : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ negL.toContinuousLinearEquiv φ
  have h_lhs : ∫ t, φ t * fourierMeasure (volume.restrict (-Ω)) t ∂γ =
      ∫ t, φ_neg (-t) * fourierMeasure (volume.restrict Ω) (-t) ∂γ := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only
    have hfm : fourierMeasure (volume.restrict (-Ω)) t =
        fourierMeasure (volume.restrict Ω) (-t) := by
      rw [fourierMeasure_def, fourierMeasure_def]
      have hneg := (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d))))
        |>.setIntegral_preimage_emb (MeasurableEquiv.neg _).measurableEmbedding
        (fun x ↦ expChar t x) (-Ω)
      rw [show Neg.neg ⁻¹' (-Ω) = Ω by ext x; simp] at hneg; rw [← hneg]
      exact setIntegral_congr_fun hΩ fun x _ ↦ by rw [expChar_neg_right, expChar_neg_left]
    rw [show φ_neg (-t) = φ t by simp [φ_neg, negL], hfm]
  have hσ_dual (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      ∫ x, 𝓕 ψ x ∂σ = ∫ t, ψ t ∂(γ.map Neg.neg) := by
    rw [hF_inv ψ, integral_map measurable_neg.aemeasurable ψ.continuous.aestronglyMeasurable]
  let _ := hγ.map_neg.isLocallyFiniteMeasure
  have h1 := integral_fourier_conv_finite hσ (ν := volume.restrict Ω) hσ_dual φ_neg
  have h1_rhs : ∫ t, φ_neg t * fourierMeasure (volume.restrict Ω) t ∂(γ.map Neg.neg) =
      ∫ t, φ t * fourierMeasure (volume.restrict (-Ω)) t ∂γ := by
    rw [h_lhs]; exact integral_map measurable_neg.aemeasurable
      (φ_neg.continuous.mul (continuous_fourierMeasure (volume.restrict Ω))).aestronglyMeasurable
  rw [← h1_rhs, ← h1]
  have hF_neg (x : EuclideanSpace ℝ (Fin d)) : 𝓕 φ_neg x = 𝓕⁻ φ x := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
    exact Real.fourier_comp_linearIsometry negL φ x
  let _ := (hσ.conv_finite (ν := volume.restrict Ω)).hasTemperateGrowth
  rw [integral_conv (𝓕 φ_neg).integrable]
  have hshift (y : EuclideanSpace ℝ (Fin d)) : ∫ z, 𝓕 φ_neg (y + z) ∂(volume.restrict Ω) =
      ∫ x, 𝓕 φ_neg x *
        ((Ω.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (x - y) : ℝ) : ℂ) := by
    rw [← integral_indicator hΩ]
    rw [← MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure _))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Ω.indicator (fun z ↦ 𝓕 φ_neg (y + z)) x) y]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; by_cases hxy : x - y ∈ Ω <;> simp [hxy, add_sub_cancel]
  simp_rw [hshift]
  have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      𝓕 φ_neg p.2 *
        ((Ω.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (p.2 - p.1) : ℝ) : ℂ))
      (σ.prod volume) := by
    have hmeas_ind : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((Ω.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (p.2 - p.1) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((measurable_const.indicator hΩ).comp (measurable_snd.sub measurable_fst))
    have hmeas : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          𝓕 φ_neg p.2 *
            ((Ω.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (p.2 - p.1) : ℝ) : ℂ))
        (σ.prod volume) :=
      ((𝓕 φ_neg).continuous.comp continuous_snd).aestronglyMeasurable.mul
        hmeas_ind.aestronglyMeasurable
    refine (integrable_prod_iff hmeas).mpr ⟨.of_forall fun y ↦ ?_, ?_⟩
    · have hmx : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
          ((Ω.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (x - y) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          ((measurable_const.indicator hΩ).comp (measurable_id.sub measurable_const))
      refine (𝓕 φ_neg).integrable.norm.mono'
        ((𝓕 φ_neg).continuous.aestronglyMeasurable.mul hmx.aestronglyMeasurable)
        (.of_forall fun x ↦ ?_)
      rw [norm_mul, Complex.norm_real]; by_cases hxy : x - y ∈ Ω <;> simp [hxy]
    · have hbd (y : EuclideanSpace ℝ (Fin d)) : ∫ x, ‖𝓕 φ_neg x *
            ((Ω.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (x - y) : ℝ) : ℂ)‖ =
            ∫ z in Ω, ‖𝓕 φ_neg (y + z)‖ := by
        rw [← integral_indicator hΩ,
          ← MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure _))
            (fun x : EuclideanSpace ℝ (Fin d) ↦ Ω.indicator (fun z ↦ ‖𝓕 φ_neg (y + z)‖) x) y]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only; by_cases hxy : x - y ∈ Ω <;> simp [hxy, add_sub_cancel]
      exact ((integrable_map_measure (𝓕 φ_neg).continuous.norm.aestronglyMeasurable
        measurable_add.aemeasurable).mp
          ((𝓕 φ_neg).integrable (μ := σ ∗ volume.restrict Ω)).norm).integral_prod_left.congr
        (.of_forall fun y ↦ (hbd y).symm)
  rw [integral_integral_swap hprod_int]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
  rw [integral_const_mul, hF_neg x]; congr 1
  have hint_y : Integrable
      (fun y ↦ Ω.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (x - y)) σ := by
    obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    have hfin : σ ((fun y ↦ x - y) ⁻¹' Ω) < ⊤ := (measure_mono fun y hy ↦ by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using
        mem_closedBall_zero_iff.mp (hR hy)).trans_lt (isCompact_closedBall x R).measure_lt_top
    rw [show (fun y ↦ Ω.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (x - y)) =
        ((fun y ↦ x - y) ⁻¹' Ω).indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) by
      ext y; by_cases h : x - y ∈ Ω <;> simp [h]]
    exact (integrableOn_const hfin.ne).integrable_indicator
      (hΩ.preimage (measurable_const.sub measurable_id))
  simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_y

private lemma integral_norm_translate_le_of_compact
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) {C : ℝ≥0} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, ‖φ x‖ ≤ M) (hC : ∀ x : EuclideanSpace ℝ (Fin d), ν (x +ᵥ tsupport φ) ≤ C)
    (u : EuclideanSpace ℝ (Fin d)) : ∫ y, ‖φ (u + y)‖ ∂ν ≤ M * (C : ℝ) := by
  let K := tsupport φ
  have hsub : (fun y ↦ u + y) ⁻¹' K = (-u) +ᵥ K := by
    ext y; simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  have hset : ∫ y, ‖φ (u + y)‖ ∂ν = ∫ y in (-u) +ᵥ K, ‖φ (u + y)‖ ∂ν := by
    symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    simp [image_eq_zero_of_notMem_tsupport (show u + y ∉ K by rwa [← hsub] at hy)]
  rw [hset, ← Real.norm_of_nonneg (setIntegral_nonneg (φ.hasCompactSupport.vadd _).measurableSet
    fun _ _ ↦ norm_nonneg _)]
  exact (norm_setIntegral_le_of_norm_le_const (C := M) ((hC (-u)).trans_lt ENNReal.coe_lt_top)
    fun y _ ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hM (u + y)).trans
    (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_le_of_le_ofReal C.coe_nonneg (by simpa using hC (-u))) hM0)

private lemma integral_mul_conv_eq_swap
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsTranslationBounded ν)
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (φ p.1 : ℝ) • f (p.1 - p.2)) (volume.prod ν) ∧
      ∫ x, (φ x : ℝ) • (∫ y, f (x - y) ∂ν) = ∫ u, (∫ y, φ (u + y) ∂ν) • f u := by
  let _ := hν.isLocallyFiniteMeasure
  obtain ⟨C, hC⟩ := (show IsUniformlyTranslationBounded (fun _ : Unit ↦ ν) from
    isUniformlyTranslationBounded_iff.mpr (by simpa using hν)).exists_forall_vadd_compact_le
      φ.hasCompactSupport.isCompact
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have hM0 : 0 ≤ M := (norm_nonneg (φ 0)).trans (hM 0)
  let e : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ≃ᵐ
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    (MeasurableEquiv.shearAddRight (EuclideanSpace ℝ (Fin d))).trans MeasurableEquiv.prodComm
  have he_coe : (e : _ → _) = fun p ↦ (p.1 + p.2, p.1) := funext fun ⟨_, _⟩ ↦ rfl
  have hshear_e : MeasurePreserving e (ν.prod volume) (volume.prod ν) :=
    he_coe.symm ▸ (Measure.measurePreserving_swap.comp (measurePreserving_prod_add ν volume))
  have hint_sheared : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (φ (p.1 + p.2) : ℝ) • f p.2)
      (ν.prod volume) := by
    have hm : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (φ (p.1 + p.2) : ℝ) • f p.2)
        (ν.prod volume) :=
      (φ.continuous.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable.smul
        (hf.aestronglyMeasurable.comp_snd (μ := ν))
    refine (integrable_prod_iff' hm).mpr ⟨.of_forall fun u ↦
      ((φ.continuous.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
        (by simpa [Function.comp_def] using
          φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight u))).smul_const (f u), ?_⟩
    have hm_int : AEStronglyMeasurable (fun u ↦ ∫ y, ‖(φ (y + u) : ℝ) • f u‖ ∂ν) volume :=
      (((φ.continuous.comp (continuous_snd.add continuous_fst)).aestronglyMeasurable.smul
        (hf.aestronglyMeasurable.comp_fst (ν := ν))).norm).integral_prod_right'
    refine (hf.norm.const_mul (M * (C : ℝ))).mono' hm_int (.of_forall fun u ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      show ∫ y, ‖(φ (y + u) : ℝ) • f u‖ ∂ν = ‖f u‖ * ∫ y, ‖φ (u + y)‖ ∂ν by
        simp_rw [norm_smul, add_comm _ u, mul_comm _ ‖f u‖, integral_const_mul],
      mul_comm (M * (C : ℝ))]
    exact mul_le_mul_of_nonneg_left
      (integral_norm_translate_le_of_compact φ hM0 hM (hC ()) u) (norm_nonneg _)
  have hint_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (φ p.1 : ℝ) • f (p.1 - p.2))
      (volume.prod ν) :=
    (hshear_e.integrable_comp_emb e.measurableEmbedding).mp (hint_sheared.congr (.of_forall
      fun ⟨y, u⟩ ↦ by simp [he_coe, add_sub_cancel_left]))
  refine ⟨hint_prod, ?_⟩
  rw [show ∫ x, (φ x : ℝ) • (∫ y, f (x - y) ∂ν) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), (φ p.1 : ℝ) • f (p.1 - p.2)
        ∂(volume.prod ν) by
        rw [integral_prod _ hint_prod]
        exact integral_congr_ae (.of_forall fun x ↦ (integral_smul (φ x) _).symm),
    ← hshear_e.integral_comp e.measurableEmbedding,
    integral_congr_ae (.of_forall fun ⟨y, u⟩ ↦ by simp [he_coe, add_sub_cancel_left] :
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (φ (e p).1 : ℝ) • f ((e p).1 - (e p).2)) =ᵐ[ν.prod volume]
        fun p ↦ (φ (p.1 + p.2) : ℝ) • f p.2),
    integral_prod_symm _ hint_sheared]
  exact integral_congr_ae (.of_forall fun u ↦ by
    dsimp only; simp_rw [add_comm _ u]; rw [integral_smul_const])

/-- **Lemma 2.2**: if `f ∈ L¹(ℝ^d)` (`Integrable f volume`), `{μs}` is a uniformly
translation-bounded sequence of positive Borel measures converging vaguely to `μ`, and
`(f ∗ μs n)(x) = 1` a.e. for every `n`, then `(f ∗ μ)(x) = 1` a.e. -/
theorem conv_ae_eq_one_of_tendsto_vague
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume)
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hUTB : IsUniformlyTranslationBounded μs) [IsLocallyFiniteMeasure μ]
    (hvague : ∀ φ : C_c(EuclideanSpace ℝ (Fin d), ℝ),
      Tendsto (fun n ↦ ∫ y, φ y ∂(μs n)) atTop (𝓝 (∫ y, φ y ∂μ)))
    (h1 : ∀ n, (fun x ↦ ∫ y, f (x - y) ∂(μs n)) =ᵐ[volume] fun _ ↦ (1 : ℂ)) :
    (fun x ↦ ∫ y, f (x - y) ∂μ) =ᵐ[volume] fun _ ↦ (1 : ℂ) := by
  have hμ : IsTranslationBounded μ := isTranslationBounded_of_tendsto_vague hUTB hvague
  have hloc : LocallyIntegrable (fun x ↦ ∫ y, f (x - y) ∂μ) volume :=
    locallyIntegrable_iff.mpr fun K hK ↦ by
      obtain ⟨g, hg_one, hg_supp, -, -⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (Set.subset_univ K)
      let gc : C_c(EuclideanSpace ℝ (Fin d), ℝ) := ⟨g, hasCompactSupport_def.mpr hg_supp⟩
      exact ((integral_mul_conv_eq_swap hf hμ gc).1.integral_prod_left.congr
        (.of_forall fun x ↦ integral_smul (gc x) _)).integrableOn.congr_fun
        (fun x hx ↦ by dsimp only; rw [show gc x = 1 from hg_one hx, one_smul]) hK.measurableSet
  refine ae_eq_of_integral_contDiff_smul_eq hloc (locallyIntegrable_const (1 : ℂ))
    fun g hg hg_supp ↦ ?_
  let φ : C_c(EuclideanSpace ℝ (Fin d), ℝ) := ⟨⟨g, hg.continuous⟩, hg_supp⟩
  have hφ_swap := (integral_mul_conv_eq_swap hf hμ φ).2
  have hφ_swap_n (n : ℕ) := (integral_mul_conv_eq_swap hf (hUTB.isTranslationBounded n) φ).2
  have h_const_n (n : ℕ) :
      ∫ x, (φ x : ℝ) • (∫ y, f (x - y) ∂(μs n)) = ∫ x, (φ x : ℝ) • (1 : ℂ) :=
    integral_congr_ae ((h1 n).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  obtain ⟨C, hC⟩ := hUTB.exists_forall_vadd_compact_le φ.hasCompactSupport.isCompact
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have hM0 : 0 ≤ M := (norm_nonneg (φ 0)).trans (hM 0)
  let φ_shift (u : EuclideanSpace ℝ (Fin d)) : C_c(EuclideanSpace ℝ (Fin d), ℝ) :=
    ⟨⟨fun y ↦ φ (u + y), φ.continuous.comp (continuous_const.add continuous_id)⟩,
      by
        change HasCompactSupport ((φ : _ → ℝ) ∘ Homeomorph.addLeft u)
        exact φ.hasCompactSupport.comp_homeomorph (Homeomorph.addLeft u)⟩
  have hshift_eq (u : EuclideanSpace ℝ (Fin d)) (ν : Measure (EuclideanSpace ℝ (Fin d))) :
      ∫ y, φ_shift u y ∂ν = ∫ y, φ (u + y) ∂ν := rfl
  have hdom := tendsto_integral_of_dominated_convergence (fun u ↦ (M * (C : ℝ)) * ‖f u‖)
    (fun n ↦ by
      let _ := (hUTB.isTranslationBounded n).isLocallyFiniteMeasure
      exact (((φ.continuous.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
        (μ := volume.prod (μs n))).integral_prod_right').smul hf.aestronglyMeasurable)
    (hf.norm.const_mul _)
    (fun n ↦ .of_forall fun u ↦ by
      let _ := (hUTB.isTranslationBounded n).isLocallyFiniteMeasure
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right
        ((norm_integral_le_integral_norm (fun y ↦ φ (u + y))).trans
          (integral_norm_translate_le_of_compact φ hM0 hM (hC n) u))
        (norm_nonneg _))
    (.of_forall fun u ↦ (hvague (φ_shift u)).smul_const (f u))
  have heq : ∫ u, (∫ y, φ (u + y) ∂μ) • f u = ∫ x, (φ x : ℝ) • (1 : ℂ) :=
    tendsto_nhds_unique (hdom.congr fun n ↦ by
      simp_rw [hshift_eq]; rw [← hφ_swap_n n, h_const_n n]) tendsto_const_nhds
  exact hφ_swap.trans heq

end TemperedFourierAndConvolution

end Papers.arxiv_1904_12262
