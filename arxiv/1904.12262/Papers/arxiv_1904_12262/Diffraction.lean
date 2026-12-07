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

public import Papers.arxiv_1904_12262.WeakTiling

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Autocorrelation, Diffraction, and Weak Tiling of Complements

Formalization of Sections 3.1, 3.2, and 3.4 of Nir Lev and Máté Matolcsi, *The Fuglede conjecture
for convex domains is true in all dimensions* (`arXiv:1904.12262v4`), under standard Lean axioms:

- Hof's discrete-averaged autocorrelation measure $\gamma$ and diffraction measure
  $\sigma = \widehat{\gamma}$ of a bounded measurable spectral set $\Omega \subseteq \mathbb{R}^d$
  (`exists_autocorrelation_diffraction_measure`).
- Weak tiling of the complement $\Omega^\complement$ by translates of $\Omega$ for every bounded
  measurable spectral set (`exists_isTranslationBounded_isWeakTilingMeasure_compl_of_isSpectralSet`,
  `admitsWeakTiling_compl_of_isSpectralSet`).
- Non-spectrality criterion for sets with an obstructed complement portion
  (`not_admitsWeakTiling_compl_of_obstructed_subset`, `not_isSpectralSet_of_obstructed_subset`),
  its planar holed-domain realization (`holedPlanarDomain`, `not_isSpectralSet_holedPlanarDomain`),
  and vanishing boundary measure of bounded open spectral sets
  (`volume_frontier_eq_zero_of_isOpen_of_isSpectralSet`).

## Main declarations

- `Papers.arxiv_1904_12262.exists_autocorrelation_diffraction_measure`
- `Papers.arxiv_1904_12262.exists_isTranslationBounded_isWeakTilingMeasure_compl_of_isSpectralSet`
- `Papers.arxiv_1904_12262.admitsWeakTiling_compl_of_isSpectralSet`
- `Papers.arxiv_1904_12262.not_admitsWeakTiling_compl_of_obstructed_subset`
- `Papers.arxiv_1904_12262.not_isSpectralSet_of_obstructed_subset`
- `Papers.arxiv_1904_12262.holedPlanarDomain`,
  `Papers.arxiv_1904_12262.not_isSpectralSet_holedPlanarDomain`
- `Papers.arxiv_1904_12262.volume_frontier_eq_zero_of_isOpen_of_isSpectralSet`

## Source correspondence
Compiled `main.tex` (`arXiv:1904.12262v4`): Section 1.3 (lines
409–416, Theorem 1.5), Section 3.1 (lines 829–991, Theorem 3.1), Section 3.2 (lines
997–1030, proof of Theorem 1.5), and Section 3.4 (lines 1135–1272, Theorem 3.5,
Figure 3.1, Theorem 3.6).
-/

public section
noncomputable section

namespace Papers.arxiv_1904_12262

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped CompactlySupported ComplexConjugate ENNReal FourierTransform InnerProductSpace NNReal
  Pointwise RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Autocorrelation and diffraction measures of a spectral set (Section 3.1) -/

section AutocorrelationAndDiffraction
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

private lemma finset_sum_measure_apply {ι : Type*} (F : Finset ι) (μ : ι → Measure Euc)
    (s : Set Euc) : (∑ i ∈ F, μ i) s = ∑ i ∈ F, μ i s := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih => simp [Finset.sum_insert ha, ih]

private lemma restrict_finset_sum_measure {ι : Type*} (F : Finset ι) (μ : ι → Measure Euc)
    (U : Set Euc) : (∑ i ∈ F, μ i).restrict U = ∑ i ∈ F, (μ i).restrict U := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih => simp [Finset.sum_insert ha, Measure.restrict_add, ih]

private lemma countingOn_neg_finset (F : Finset Euc) :
    countingOn (-(F : Set Euc)) = ∑ b ∈ F, Measure.dirac (-b) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    have hdisj : Disjoint ({-a} : Set Euc) (-(F : Set Euc)) := by
      rw [Set.disjoint_singleton_left, Set.mem_neg, neg_neg, Finset.mem_coe]; exact ha
    have hneg : -({a} ∪ (F : Set Euc)) = ({-a} : Set Euc) ∪ -(F : Set Euc) := by ext x; simp
    rw [Finset.coe_insert, Set.insert_eq, hneg,
      countingOn_union_disjoint hdisj F.finite_toSet.neg.measurableSet, countingOn_singleton,
      Finset.sum_insert ha, ih]

private lemma conv_countingOn_neg_finset (μ : Measure Euc) [SFinite μ] (F : Finset Euc) :
    μ ∗ countingOn (-(F : Set Euc)) = ∑ b ∈ F, μ.map (· - b) := by
  classical
  rw [countingOn_neg_finset]
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, Measure.conv_add, Measure.conv_dirac, ih, Finset.sum_insert ha]
    simp_rw [sub_eq_add_neg]

private lemma conv_finset_countingOn_neg_finset (F : Finset Euc) :
    countingOn (F : Set Euc) ∗ countingOn (-(F : Set Euc)) =
      ∑ b ∈ F, ∑ a ∈ F, Measure.dirac (a - b) := by
  let _ : SFinite (countingOn (F : Set Euc)) := sfinite_countingOn_of_countable F.countable_toSet
  rw [conv_countingOn_neg_finset _ F, countingOn_finset]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ext s hs
  rw [Measure.map_apply (measurable_sub_const b) hs, finset_sum_measure_apply,
    finset_sum_measure_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [Measure.dirac_apply' a (hs.preimage (measurable_sub_const b)),
      Measure.dirac_apply' (a - b) hs]; rfl

private lemma fourier_self_conv_finset (F : Finset Euc) (hF : F.Nonempty) :
    let g : Euc → ℝ := fun y ↦ (F.card : ℝ)⁻¹ * ‖∑ a ∈ F, expChar y a‖ ^ 2
    let σ : Measure Euc := volume.withDensity (fun y ↦ ENNReal.ofReal (g y))
    IsLocallyFiniteMeasure σ ∧
      (∀ φ : 𝓢(Euc, ℂ), Integrable (φ : Euc → ℂ) σ) ∧
      (∀ φ : 𝓢(Euc, ℂ),
        ∫ t, 𝓕 φ t ∂((F.card : ℝ≥0∞)⁻¹ •
          (countingOn (F : Set Euc) ∗ countingOn (-(F : Set Euc)))) =
          ∫ y, φ y ∂σ) := by
  intro g σ
  have hcard_pos : 0 < F.card := Finset.card_pos.mpr hF
  have hg_nonneg (y : Euc) : 0 ≤ g y :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _)
  have hg_cont : Continuous g := by dsimp only [g]; simp_rw [expChar_def]; fun_prop
  have hg_le (y : Euc) : g y ≤ F.card := by
    have hnorm : ‖∑ a ∈ F, expChar y a‖ ≤ F.card :=
      (norm_sum_le F _).trans_eq (by simp [norm_expChar])
    have hne : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    calc g y ≤ (F.card : ℝ)⁻¹ * (F.card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
              (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = F.card := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hσ_le : σ ≤ ENNReal.ofReal (F.card : ℝ) • (volume : Measure Euc) := fun s ↦ by
    rw [withDensity_apply' (fun y ↦ ENNReal.ofReal (g y)) s, smul_apply, smul_eq_mul,
      ← setLIntegral_const]
    exact setLIntegral_mono measurable_const fun y _ ↦ ENNReal.ofReal_le_ofReal (hg_le y)
  have hσ_tb : IsTranslationBounded σ := by
    refine ⟨((F.card : ℝ≥0) * (volume (Metric.ball (0 : Euc) 1)).toNNReal), fun x ↦ ?_⟩
    calc σ (Metric.ball x 1)
        ≤ (ENNReal.ofReal (F.card : ℝ) • (volume : Measure Euc)) (Metric.ball x 1) := hσ_le _
      _ = (F.card : ℝ≥0) * ((volume (Metric.ball (0 : Euc) 1)).toNNReal : ℝ≥0∞) := by
          rw [smul_apply, smul_eq_mul, volume.addHaar_ball_center x 1,
            ENNReal.ofReal_natCast, ENNReal.coe_toNNReal measure_ball_lt_top.ne]; rfl
      _ = _ := by push_cast; rfl
  have hσ_int (φ : 𝓢(Euc, ℂ)) : Integrable (φ : Euc → ℂ) σ :=
    ((φ.integrable (μ := volume)).smul_measure ENNReal.ofReal_ne_top).mono_measure hσ_le
  refine ⟨hσ_tb.isLocallyFiniteMeasure, hσ_int, fun φ ↦ ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    conv_finset_countingOn_neg_finset,
    integral_finsetSum_measure fun b _ ↦
      integrable_finsetSum_measure.mpr fun a _ ↦ integrable_dirac (by simp)]
  have hinner_sum (b : Euc) :
      ∫ t, 𝓕 φ t ∂(∑ a ∈ F, Measure.dirac (a - b)) = ∑ a ∈ F, 𝓕 φ (a - b) := by
    rw [integral_finsetSum_measure fun a _ ↦ integrable_dirac (by simp)]
    exact Finset.sum_congr rfl fun a _ ↦ integral_dirac _ (a - b)
  have hterm (a b : Euc) : 𝓕 φ (a - b) =
      ∫ y : Euc, (expChar y a * star (expChar y b)) * φ y ∂volume := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [smul_eq_mul]; congr 1
    rw [← expChar_neg_right, ← expChar_add_right, expChar_def, inner_add_right, inner_neg_right,
      ← sub_eq_add_neg, ← inner_sub_right]
    congr 1; push_cast; ring
  simp_rw [hinner_sum, hterm]
  have hint_ab (a b : Euc) :
      Integrable (fun y : Euc ↦ (expChar y a * star (expChar y b)) * φ y) volume := by
    have hcont : Continuous (fun y : Euc ↦ expChar y a * star (expChar y b)) := by
      simp_rw [expChar_def]; fun_prop
    exact (φ.integrable (μ := volume)).norm.mono' (hcont.mul φ.continuous).aestronglyMeasurable
      (.of_forall fun y ↦ by simp [norm_expChar])
  have hsum_int :
      (∑ b ∈ F, ∑ a ∈ F, ∫ y : Euc, (expChar y a * star (expChar y b)) * φ y ∂volume) =
        ∫ y : Euc, (‖∑ a ∈ F, expChar y a‖ ^ 2 : ℂ) * φ y ∂volume := by
    simp_rw [← integral_finsetSum F fun a _ ↦ hint_ab a _]
    rw [← integral_finsetSum F fun b _ ↦ integrable_finsetSum F fun a _ ↦ hint_ab a b]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp_rw [← Finset.sum_mul]; congr 1
    rw [← Finset.mul_sum, ← star_sum, ← starRingEnd_apply (R := ℂ), Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast; rfl
  rw [hsum_int, Complex.real_smul, integral_withDensity_eq_integral_toReal_smul
      hg_cont.measurable.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hg_nonneg y), Complex.real_smul]
  dsimp only [g, smul_eq_mul]; push_cast; ring

private lemma restrict_ball_map_sub_countingOn {Λ : Set Euc} {ε : ℝ}
    (hε : 0 < ε) (hdist : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → ε ≤ dist x y) {b : Euc} (hb : b ∈ Λ) :
    ((countingOn Λ).map (· - b)).restrict (Metric.ball (0 : Euc) ε) =
      (Measure.dirac 0).restrict (Metric.ball (0 : Euc) ε) := by
  classical
  have h0 : (0 : Euc) ∈ Metric.ball (0 : Euc) ε := Metric.mem_ball_self hε
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    Measure.map_apply (measurable_sub_const b) (hs.inter measurableSet_ball),
    countingOn_apply ((hs.inter measurableSet_ball).preimage (measurable_sub_const b)),
    Measure.dirac_apply' 0 (hs.inter measurableSet_ball)]
  have hinter : ((fun x : Euc ↦ x - b) ⁻¹' (s ∩ Metric.ball (0 : Euc) ε)) ∩ Λ =
      if (0 : Euc) ∈ s then {b} else ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    by_cases h0s : (0 : Euc) ∈ s
    · simp only [h0s, ite_true, Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨_, hxb⟩, hxΛ⟩ ↦ by_contra fun hne ↦ ?_, fun hxb ↦ ?_⟩
      · have hle := hdist x hxΛ b hb hne; rw [dist_eq_norm] at hle; linarith
      · subst hxb; simpa [h0s] using ⟨hε, hb⟩
    · simp only [h0s, ite_false, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hxs, hxb⟩ hxΛ
      have hxeq : x = b := by_contra fun hne ↦ by
        have hle := hdist x hxΛ b hb hne; rw [dist_eq_norm] at hle; linarith
      subst hxeq; simp [h0s] at hxs
  rw [hinter]; by_cases h0s : (0 : Euc) ∈ s <;> simp [h0s, h0]

private lemma conv_withDensity_eq_volume_of_ae_eq_one {f : Euc → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ t, 0 ≤ f t) {γ : Measure Euc}
    (hγ : IsTranslationBounded γ)
    (hae : (fun x ↦ ∫ y, f (x - y) ∂γ) =ᵐ[volume] fun _ ↦ (1 : ℝ)) :
    γ ∗ (volume.withDensity fun t ↦ ENNReal.ofReal (f t)) = volume := by
  let _ := hγ.isLocallyFiniteMeasure
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  rw [Measure.lintegral_conv hg]
  have hinner (y : Euc) :
      ∫⁻ t, g (y + t) ∂(volume.withDensity fun t ↦ ENNReal.ofReal (f t)) =
        ∫⁻ x, ENNReal.ofReal (f (x - y)) * g x ∂volume := by
    have hm_add : Measurable fun t : Euc ↦ g (y + t) := hg.comp (measurable_const_add y)
    rw [lintegral_withDensity_eq_lintegral_mul volume hf_meas.ennreal_ofReal hm_add]
    dsimp only [Pi.mul_apply]
    rw [← lintegral_sub_right_eq_self (fun t ↦ ENNReal.ofReal (f t) * g (y + t)) y]
    exact lintegral_congr fun x ↦ by rw [add_sub_cancel]
  simp_rw [hinner]
  have hm_prod : Measurable (Function.uncurry fun y x : Euc ↦ ENNReal.ofReal (f (x - y)) * g x) :=
    ((hf_meas.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal).mul (hg.comp measurable_snd)
  rw [lintegral_lintegral_swap hm_prod.aemeasurable]
  refine lintegral_congr_ae (hae.mono fun x hx_one ↦ ?_)
  dsimp only at hx_one ⊢
  have hm_sub : Measurable fun y : Euc ↦ ENNReal.ofReal (f (x - y)) :=
    (hf_meas.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  rw [lintegral_mul_const _ hm_sub]
  have hint_x : Integrable (fun y ↦ f (x - y)) γ := by
    by_contra hni; rw [integral_undef hni] at hx_one; exact zero_ne_one hx_one
  rw [← ofReal_integral_eq_lintegral_ofReal hint_x (.of_forall fun y ↦ hf_nonneg (x - y)),
    hx_one, ENNReal.ofReal_one, one_mul]

private lemma restrict_posDiffSet_eq_volume_smul_dirac
    {Ω : Set Euc} (hΩ : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    {σ : Measure Euc} (hσ : IsTranslationBounded σ)
    (heval : ∀ χ : 𝓢(Euc, ℂ),
      ∫ y, χ y *
        (((volume.real Ω)⁻¹ ^ 2 * volume.real (Ω ∩ (y +ᵥ Ω)) : ℝ) : ℂ) ∂σ = χ 0) :
    σ.restrict (posDiffSet Ω) = volume Ω • Measure.dirac 0 := by
  let _ := hσ.isLocallyFiniteMeasure; let _ := hσ.hasTemperateGrowth
  let w : Euc → ℝ := fun y ↦ (volume.real Ω)⁻¹ ^ 2 * volume.real (Ω ∩ (y +ᵥ Ω))
  have hw_nonneg (y : Euc) : 0 ≤ w y := mul_nonneg (sq_nonneg _) measureReal_nonneg
  have hw_cont : Continuous w := continuous_const.mul
    (by simpa only [Set.inter_comm] using continuous_volumeReal_vadd_inter hΩ hfin hΩ)
  have hvr : volume.real Ω ≠ 0 := (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
  have hw_le (y : Euc) : w y ≤ (volume.real Ω)⁻¹ :=
    (mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_left hfin.ne)
      (sq_nonneg _)).trans_eq (by rw [sq, mul_assoc, inv_mul_cancel₀ hvr, mul_one])
  let W : Euc → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (w y)
  let ρ : Measure Euc := σ.withDensity W
  let c₀ : ℝ≥0 := ⟨(volume.real Ω)⁻¹, inv_nonneg.mpr measureReal_nonneg⟩
  have hρ_le : ρ ≤ (c₀ : ℝ≥0∞) • σ := fun s ↦ by
    rw [withDensity_apply' W s, smul_apply, smul_eq_mul, ← setLIntegral_const]
    exact setLIntegral_mono measurable_const fun y _ ↦
      (ENNReal.ofReal_le_ofReal (hw_le y)).trans_eq
        (ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr measureReal_nonneg))
  have hρ_tb : IsTranslationBounded ρ := (hσ.smul c₀).mono hρ_le
  let _ := hρ_tb.isLocallyFiniteMeasure; let _ := hρ_tb.hasTemperateGrowth
  have hρ_temp : ρ.toTemperedDistribution = (Measure.dirac (0 : Euc)).toTemperedDistribution := by
    ext χ; simp only [Measure.toTemperedDistribution_apply, integral_dirac]
    rw [integral_withDensity_eq_integral_toReal_smul hw_cont.measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← heval χ]
    exact integral_congr_ae (.of_forall fun y ↦ by
      dsimp only [W]; rw [ENNReal.toReal_ofReal (hw_nonneg y), Complex.real_smul]
      dsimp only [w, smul_eq_mul]; ring)
  have hρ_vague := (tendsto_vague_iff_tendsto_toTemperedDistribution (l := (atTop : Filter ℕ))
    (μs := fun _ ↦ ρ) (isUniformlyTranslationBounded_iff.mpr
      (let ⟨C, hC⟩ := isTranslationBounded_iff.mp hρ_tb; ⟨C, fun _ x ↦ hC x⟩))
    (isTranslationBounded_of_isFiniteMeasure (Measure.dirac (0 : Euc)))).mpr
    (by simp_rw [hρ_temp]; exact tendsto_const_nhds)
  have hρ_eq : ρ = Measure.dirac 0 := by
    have : ρ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ρ
    have : (Measure.dirac (0 : Euc)).Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    exact Measure.ext_of_integral_eq_on_compactlySupported fun f ↦
      tendsto_nhds_unique tendsto_const_nhds (hρ_vague f)
  have hopen_pos : IsOpen (posDiffSet Ω) := isOpen_posDiffSet hΩ hfin
  have h0_mem : (0 : Euc) ∈ posDiffSet Ω := zero_mem_posDiffSet hpos
  ext s hs
  let B : Set Euc := s ∩ posDiffSet Ω
  have hB : MeasurableSet B := hs.inter hopen_pos.measurableSet
  have hinv_mul : ∫⁻ y in B, (W y)⁻¹ * W y ∂σ = σ B := by
    rw [← setLIntegral_one]; refine setLIntegral_congr_fun hB fun y hy ↦ ?_
    have hv_pos : 0 < volume (Ω ∩ (y +ᵥ Ω)) := mem_posDiffSet_iff.mp hy.2
    have hv_fin : volume (Ω ∩ (y +ᵥ Ω)) < ⊤ := (measure_mono Set.inter_subset_left).trans_lt hfin
    have hwy_pos : 0 < w y := mul_pos
      (pow_pos (inv_pos.mpr (ENNReal.toReal_pos hpos.ne' hfin.ne)) 2)
      (ENNReal.toReal_pos hv_pos.ne' hv_fin.ne)
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hwy_pos).ne' ENNReal.ofReal_ne_top
  have hwith : ∫⁻ y in B, (W y)⁻¹ ∂ρ = ∫⁻ y in B, (W y)⁻¹ * W y ∂σ := by
    have hW_meas : Measurable W := hw_cont.measurable.ennreal_ofReal
    dsimp only [ρ]
    rw [setLIntegral_withDensity_eq_setLIntegral_mul σ hW_meas
      (g := fun y ↦ (W y)⁻¹) hW_meas.inv hB]
    exact setLIntegral_congr_fun hB fun _ _ ↦ by dsimp only [Pi.mul_apply]; rw [mul_comm]
  have hW0_inv : (W 0)⁻¹ = volume Ω := by
    have hw0 : w 0 = (volume.real Ω)⁻¹ := by
      dsimp only [w]; rw [zero_vadd, Set.inter_self, sq, mul_assoc, inv_mul_cancel₀ hvr, mul_one]
    dsimp only [W]
    rw [hw0, Measure.real_def, ← ENNReal.toReal_inv,
      ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hpos.ne'), inv_inv]
  have hm_ind : Measurable (B.indicator fun y ↦ (W y)⁻¹) :=
    (hw_cont.measurable.ennreal_ofReal.inv).indicator hB
  rw [Measure.restrict_apply hs, ← hinv_mul, ← hwith, hρ_eq, ← lintegral_indicator hB,
    lintegral_dirac' 0 hm_ind, smul_apply, Measure.dirac_apply' 0 hs, smul_eq_mul]
  by_cases h0s : (0 : Euc) ∈ s
  · have h0B : (0 : Euc) ∈ B := ⟨h0s, h0_mem⟩; simp [h0s, h0B, hW0_inv]
  · have h0B : (0 : Euc) ∉ B := fun h ↦ h0s h.1; simp [h0s, h0B]

/-- Every bounded measurable spectral set `Ω ⊆ ℝ^d` admits a positive translation-bounded
autocorrelation measure `γ` supported in `fourierIndicatorZeroSet Ω ∪ {0}` with `γ = δ_0` near `0`,
whose distributional Fourier transform is a positive translation-bounded diffraction measure `σ`
satisfying `σ = volume Ω • δ_0` on `posDiffSet Ω`. -/
theorem exists_autocorrelation_diffraction_measure
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (hspec : IsSpectralSet Ω) :
    ∃ γ σ : Measure (EuclideanSpace ℝ (Fin d)),
      ∃ hγ : IsTranslationBounded γ,
        Measure.support γ ⊆ fourierIndicatorZeroSet Ω ∪ {0} ∧
        (∃ U : Set (EuclideanSpace ℝ (Fin d)),
          IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin d)) ∈ U ∧ γ.restrict U = Measure.dirac 0) ∧
        (∃ hσ : IsTranslationBounded σ,
          (let _ := hγ.hasTemperateGrowth; let _ := hσ.hasTemperateGrowth
            𝓕 γ.toTemperedDistribution = σ.toTemperedDistribution) ∧
          (∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), ∫ t, 𝓕 φ t ∂γ = ∫ y, φ y ∂σ)) ∧
        σ.restrict (posDiffSet Ω) = volume Ω • Measure.dirac 0 := by
  classical
  obtain ⟨Λ, hΛ⟩ := exists_hasLebesgueSpectrum_iff_isSpectralSet.mpr hspec
  have hpos : 0 < volume Ω := hΛ.volume_pos
  have hfin : volume Ω < ⊤ := hbdd.measure_lt_top
  have hUD : IsUniformlyDiscrete Λ := isUniformlyDiscrete_of_hasLebesgueSpectrum hΛ
  have hRD : IsBallRelativelyDense Λ := isRelativelyDense_of_hasLebesgueSpectrum hΛ
  have hcnt : Λ.Countable := countable_of_isUniformlyDiscrete hUD
  let _ : SFinite (countingOn Λ) := sfinite_countingOn_of_countable hcnt
  have hsub_zero : Λ - Λ ⊆ fourierIndicatorZeroSet Ω ∪ {0} := by
    obtain ⟨_, _, _, horth, _⟩ := hasLebesgueSpectrum_iff_orthogonal.mp hΛ
    exact (pairwise_orthogonal_posExpCharLp_iff_sub_subset hfin).mp fun l₁ hl₁ l₂ hl₂ hne ↦
      @horth ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ fun heq ↦ hne (congrArg Subtype.val heq)
  obtain ⟨R₀, _, hR₀_cov⟩ := isBallRelativelyDense_iff.mp hRD
  obtain ⟨CΛ, hCΛ⟩ := isTranslationBounded_iff.mp
    (isTranslationBounded_countingOn_of_isUniformlyDiscrete hUD)
  let r₀ : ℕ → ℝ := fun n ↦ R₀ + (n : ℝ) + 1
  have hr₀_gt (n : ℕ) : R₀ < r₀ n := by dsimp [r₀]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr₀_tendsto : Tendsto r₀ atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop 1
      (Filter.tendsto_atTop_add_const_left atTop R₀ tendsto_natCast_atTop_atTop)
  let Λ_ball : ℝ → Set Euc := fun r ↦ Λ ∩ Metric.ball (0 : Euc) r
  have hΛ_fin (r : ℝ) : (Λ_ball r).Finite := finite_inter_ball_of_isUniformlyDiscrete hUD 0 r
  let F_r (r : ℝ) : Finset Euc := (hΛ_fin r).toFinset
  have hFr_coe (r : ℝ) : (F_r r : Set Euc) = Λ_ball r := (hΛ_fin r).coe_toFinset
  have hFr_card (r : ℝ) : (Λ_ball r).ncard = (F_r r).card :=
    Set.ncard_eq_toFinset_card _ (hΛ_fin r)
  have hFr_ne (r : ℝ) (hr : R₀ ≤ r) : (F_r r).Nonempty := by
    rw [← Finset.coe_nonempty, hFr_coe]
    exact (hR₀_cov 0).mono (Set.inter_subset_inter_right Λ (Metric.ball_subset_ball hr))
  have hFr_pos (r : ℝ) (hr : R₀ ≤ r) : 0 < (F_r r).card := Finset.card_pos.mpr (hFr_ne r hr)
  let γ_r : ℝ → Measure Euc := fun r ↦
    (((Λ_ball r).ncard : ℝ≥0∞)⁻¹) • (countingOn (Λ_ball r) ∗ countingOn (-(Λ_ball r)))
  let ν_r : ℝ → Measure Euc := fun r ↦
    (((Λ_ball r).ncard : ℝ≥0∞)⁻¹) • (countingOn Λ ∗ countingOn (-(Λ_ball r)))
  have hν_ball_le (r : ℝ) (hr : R₀ ≤ r) (x : Euc) : ν_r r (Metric.ball x 1) ≤ CΛ := by
    dsimp only [ν_r]
    rw [hFr_card r, ← hFr_coe r, smul_apply, smul_eq_mul,
      conv_countingOn_neg_finset (countingOn Λ) (F_r r), finset_sum_measure_apply]
    have hsum_le : (∑ b ∈ F_r r, (countingOn Λ).map (· - b) (Metric.ball x 1)) ≤
        ((F_r r).card : ℝ≥0∞) * CΛ := by
      refine (Finset.sum_le_sum fun b _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      rw [Measure.map_apply (measurable_sub_const b) measurableSet_ball,
        show (fun z : Euc ↦ z - b) ⁻¹' Metric.ball x 1 = Metric.ball (x + b) 1 by
          ext z; simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
          rw [show z - b - x = z - (x + b) by abel]]
      exact hCΛ (x + b)
    calc ((F_r r).card : ℝ≥0∞)⁻¹ * (∑ b ∈ F_r r, (countingOn Λ).map (· - b) (Metric.ball x 1))
        ≤ ((F_r r).card : ℝ≥0∞)⁻¹ * (((F_r r).card : ℝ≥0∞) * CΛ) := by gcongr
      _ = CΛ := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel
            (Nat.cast_ne_zero.mpr (hFr_pos r hr).ne') (ENNReal.natCast_ne_top _), one_mul]
  have hγ_le_ν (r : ℝ) : γ_r r ≤ ν_r r := by
    have hconv_le : countingOn (Λ_ball r) ∗ countingOn (-(Λ_ball r)) ≤
        countingOn Λ ∗ countingOn (-(Λ_ball r)) := Measure.le_iff.mpr fun s hs ↦ by
      let _ : SFinite (countingOn (Λ_ball r)) :=
        sfinite_countingOn_of_countable (hΛ_fin r).countable
      let _ : SFinite (countingOn (-(Λ_ball r))) :=
        sfinite_countingOn_of_countable (hΛ_fin r).neg.countable
      rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
        Measure.lintegral_conv (measurable_one.indicator hs),
        Measure.lintegral_conv (measurable_one.indicator hs)]
      exact lintegral_mono' (Measure.restrict_mono Set.inter_subset_left le_rfl) le_rfl
    exact fun s ↦ by
      dsimp only [γ_r, ν_r]; rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      gcongr
  have hγ₀_utb : IsUniformlyTranslationBounded (fun n ↦ γ_r (r₀ n)) :=
    ⟨CΛ, fun n x ↦ (hγ_le_ν (r₀ n) _).trans (hν_ball_le (r₀ n) (hr₀_gt n).le x)⟩
  obtain ⟨γ, sub, hγ_tb, hsub_mono, hμ_vague⟩ :=
    exists_subseq_vague_tendsto_of_isUniformlyTranslationBounded hγ₀_utb
  let r_n : ℕ → ℝ := fun n ↦ r₀ (sub n)
  have hr_n_gt (n : ℕ) : R₀ < r_n n := hr₀_gt (sub n)
  have hr_n_tendsto : Tendsto r_n atTop atTop := hr₀_tendsto.comp hsub_mono.tendsto_atTop
  let μ_n : ℕ → Measure Euc := fun n ↦ γ_r (r_n n)
  let ν_n : ℕ → Measure Euc := fun n ↦ ν_r (r_n n)
  have hμ_utb : IsUniformlyTranslationBounded μ_n :=
    ⟨CΛ, fun n x ↦ (hγ_le_ν (r_n n) _).trans (hν_ball_le (r_n n) (hr_n_gt n).le x)⟩
  have hν_utb : IsUniformlyTranslationBounded ν_n :=
    ⟨CΛ, fun n x ↦ hν_ball_le (r_n n) (hr_n_gt n).le x⟩
  let _ := hγ_tb.isLocallyFiniteMeasure
  obtain ⟨σ, hσ_tb, hpair⟩ : ∃ σ : Measure Euc, IsTranslationBounded σ ∧
      ∀ φ : 𝓢(Euc, ℂ), ∫ t, 𝓕 φ t ∂γ = ∫ y, φ y ∂σ := by
    have hF_prop (n : ℕ) := fourier_self_conv_finset (F_r (r_n n)) (hFr_ne (r_n n) (hr_n_gt n).le)
    have hμ_eq_Fn (n : ℕ) : μ_n n = (((F_r (r_n n)).card : ℝ≥0∞)⁻¹) •
        (countingOn (F_r (r_n n) : Set Euc) ∗ countingOn (-(F_r (r_n n) : Set Euc))) := by
      dsimp only [μ_n, γ_r]; rw [hFr_card, hFr_coe]
    exact exists_fourierMeasure_of_tendsto_vague_positiveDefinite hμ_utb hγ_tb hμ_vague
      (fun n ↦ (hF_prop n).1) (fun n ↦ (hF_prop n).2.1)
      (fun n φ ↦ by rw [hμ_eq_Fn n]; exact (hF_prop n).2.2 φ)
  have hFT : (let _ := hγ_tb.hasTemperateGrowth; let _ := hσ_tb.hasTemperateGrowth
      𝓕 γ.toTemperedDistribution = σ.toTemperedDistribution) := by
    let _ := hγ_tb.hasTemperateGrowth; let _ := hσ_tb.hasTemperateGrowth
    ext φ; simp only [TemperedDistribution.fourier_apply, Measure.toTemperedDistribution_apply]
    exact hpair φ
  let δ_n : ℕ → Measure Euc := fun n ↦
    (((Λ_ball (r_n n)).ncard : ℝ≥0∞)⁻¹) •
      (countingOn (Λ \ Metric.ball (0 : Euc) (r_n n)) ∗ countingOn (-(Λ_ball (r_n n))))
  have hν_decomp (n : ℕ) : ν_n n = μ_n n + δ_n n := by
    have hunion : Λ_ball (r_n n) ∪ (Λ \ Metric.ball (0 : Euc) (r_n n)) = Λ :=
      Set.inter_union_sdiff Λ _
    have hdisj : Disjoint (Λ_ball (r_n n)) (Λ \ Metric.ball (0 : Euc) (r_n n)) :=
      Set.disjoint_sdiff_right.mono_left Set.inter_subset_right
    let _ : SFinite (countingOn (Λ_ball (r_n n))) :=
      sfinite_countingOn_of_countable (hΛ_fin (r_n n)).countable
    let _ : SFinite (countingOn (Λ \ Metric.ball (0 : Euc) (r_n n))) :=
      sfinite_countingOn_of_countable (hcnt.mono Set.sdiff_subset)
    let _ : SFinite (countingOn (-(Λ_ball (r_n n)))) :=
      sfinite_countingOn_of_countable (hΛ_fin (r_n n)).neg.countable
    dsimp only [ν_n, ν_r, μ_n, γ_r, δ_n]
    rw [← hunion, countingOn_union_disjoint hdisj (hcnt.mono Set.sdiff_subset).measurableSet,
      hunion, Measure.add_conv, smul_add]
  have hν_vague : ∀ f : C_c(Euc, ℝ),
      Tendsto (fun n ↦ ∫ x, f x ∂(ν_n n)) atTop (𝓝 (∫ x, f x ∂γ)) := fun f ↦ by
    obtain ⟨s, _, hs_sub⟩ := f.hasCompactSupport.isCompact.isBounded.subset_ball_lt 0 0
    obtain ⟨M, hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
    have hδ_lf (n : ℕ) : IsLocallyFiniteMeasure (δ_n n) :=
      ((hν_utb.isTranslationBounded n).mono
        (by rw [hν_decomp n]; exact Measure.le_add_left le_rfl)).isLocallyFiniteMeasure
    have hδ_lim : Tendsto (fun n ↦ ∫ x, f x ∂(δ_n n)) atTop (𝓝 0) := by
      have hratio := (tendsto_boundaryPair_div_ncard_zero hUD hRD s).comp hr_n_tendsto
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa [mul_zero] using hratio.const_mul M)
      let _ := hδ_lf n
      have hset : ∫ x, f x ∂(δ_n n) = ∫ x in Metric.ball (0 : Euc) s, f x ∂(δ_n n) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
          image_eq_zero_of_notMem_tsupport fun hxf ↦ hx (hs_sub hxf)).symm
      have hball_eq : (δ_n n).real (Metric.ball (0 : Euc) s) =
          (∑' l : ↥(Λ_ball (r_n n)),
            (((Λ \ Metric.ball (0 : Euc) (r_n n)) ∩ Metric.ball l.1 s).ncard : ℝ)) /
          ((Λ_ball (r_n n)).ncard : ℝ) := by
        let _ : SFinite (countingOn (Λ \ Metric.ball (0 : Euc) (r_n n))) :=
          sfinite_countingOn_of_countable (hcnt.mono Set.sdiff_subset)
        dsimp only [δ_n]
        rw [Measure.real_def, ← hFr_coe (r_n n),
          conv_countingOn_neg_finset (countingOn (Λ \ Metric.ball (0 : Euc) (r_n n))) (F_r (r_n n)),
          smul_apply, smul_eq_mul, hFr_coe (r_n n), ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, finset_sum_measure_apply, ENNReal.toReal_sum (fun b _ ↦ by
            rw [Measure.map_apply (measurable_sub_const b) measurableSet_ball]
            have hfin_b : (((fun x : Euc ↦ x - b) ⁻¹' Metric.ball (0 : Euc) s) ∩
                (Λ \ Metric.ball (0 : Euc) (r_n n))).Finite :=
              (finite_inter_ball_of_isUniformlyDiscrete hUD b s).subset fun x hx ↦
                ⟨hx.2.1, by simpa [Metric.mem_ball, dist_eq_norm] using hx.1⟩
            rw [countingOn_apply_finite hfin_b
              (measurableSet_ball.preimage (measurable_sub_const b))]
            exact ENNReal.natCast_ne_top _),
          div_eq_inv_mul]
        congr 1
        let _ : Fintype ↥(Λ_ball (r_n n)) := (hΛ_fin (r_n n)).fintype
        rw [tsum_fintype, ← Finset.sum_coe_sort (F_r (r_n n))]
        refine Fintype.sum_equiv
          ⟨fun l ↦ ⟨l.1, (hΛ_fin (r_n n)).mem_toFinset.mp l.2⟩,
            fun l ↦ ⟨l.1, (hΛ_fin (r_n n)).mem_toFinset.mpr l.2⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun l ↦ ?_
        rw [Measure.map_apply (measurable_sub_const l.1) measurableSet_ball,
          show (fun x : Euc ↦ x - l.1) ⁻¹' Metric.ball (0 : Euc) s = Metric.ball l.1 s by
            ext x; simp [Metric.mem_ball, dist_eq_norm]]
        have hfin_l : (Metric.ball l.1 s ∩ (Λ \ Metric.ball (0 : Euc) (r_n n))).Finite :=
          (finite_inter_ball_of_isUniformlyDiscrete hUD l.1 s).subset fun x hx ↦ ⟨hx.2.1, hx.1⟩
        rw [countingOn_apply_finite hfin_l measurableSet_ball, ENNReal.toReal_natCast,
          ← Set.ncard_eq_toFinset_card _ hfin_l, Set.inter_comm]
        rfl
      rw [hset]
      exact (norm_setIntegral_le_of_norm_le_const
        (measure_ball_lt_top (μ := δ_n n)) fun x _ ↦ hM x).trans_eq (by rw [hball_eq, mul_comm])
    have hint_eq (n : ℕ) : ∫ x, f x ∂(ν_n n) = ∫ x, f x ∂(μ_n n) + ∫ x, f x ∂(δ_n n) := by
      let _ := (hμ_utb.isTranslationBounded n).isLocallyFiniteMeasure; let _ := hδ_lf n
      rw [hν_decomp n]; exact integral_add_measure
        (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
        (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
    simpa only [hint_eq, add_zero] using (hμ_vague f).add hδ_lim
  have hsupp_γ : Measure.support γ ⊆ fourierIndicatorZeroSet Ω ∪ {0} := by
    have hclosed : IsClosed (fourierIndicatorZeroSet Ω ∪ {0}) :=
      (isClosed_fourierIndicatorZeroSet hfin).union isClosed_singleton
    refine (support_subset_of_tendsto_vague hμ_vague hclosed (.of_forall fun n ↦ ?_)).2
    dsimp only [μ_n, γ_r]
    rw [← hFr_coe (r_n n), conv_finset_countingOn_neg_finset (F_r (r_n n)), smul_apply,
      smul_eq_mul, finset_sum_measure_apply]
    have h0 : ∑ b ∈ F_r (r_n n), (∑ a ∈ F_r (r_n n), Measure.dirac (a - b))
        (fourierIndicatorZeroSet Ω ∪ {0})ᶜ = 0 := Finset.sum_eq_zero fun b hb ↦ by
      rw [finset_sum_measure_apply]; refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hab : a - b ∈ fourierIndicatorZeroSet Ω ∪ {0} :=
        hsub_zero ⟨a, ((hFr_coe (r_n n)) ▸ Finset.mem_coe.mpr ha).1,
          b, ((hFr_coe (r_n n)) ▸ Finset.mem_coe.mpr hb).1, rfl⟩
      rw [Measure.dirac_apply' _ hclosed.isOpen_compl.measurableSet,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hab)]
    rw [h0, mul_zero]
  have hγ_ball : ∃ U : Set Euc, IsOpen U ∧ (0 : Euc) ∈ U ∧ γ.restrict U = Measure.dirac 0 := by
    obtain ⟨ε, hε_pos, hε_dist⟩ := isUniformlyDiscrete_iff.mp hUD
    let U : Set Euc := Metric.ball (0 : Euc) ε
    have h0U : (0 : Euc) ∈ U := Metric.mem_ball_self hε_pos
    have hdirac_U : (Measure.dirac (0 : Euc)).restrict U = Measure.dirac 0 := by
      ext s hs; rw [Measure.restrict_apply hs, Measure.dirac_apply' 0 (hs.inter measurableSet_ball),
        Measure.dirac_apply' 0 hs]
      by_cases h0s : (0 : Euc) ∈ s <;> simp [h0s, hε_pos]
    refine ⟨U, Metric.isOpen_ball, h0U, ?_⟩
    rw [← hdirac_U]
    refine restrict_eq_of_isOpen_of_tendsto_vague hν_vague Metric.isOpen_ball
      (.of_forall fun n ↦ ?_)
    dsimp only [ν_n, ν_r]
    rw [hFr_card (r_n n), ← hFr_coe (r_n n),
      conv_countingOn_neg_finset (countingOn Λ) (F_r (r_n n)),
      Measure.restrict_smul, restrict_finset_sum_measure]
    have hsum_dirac : (∑ b ∈ F_r (r_n n), ((countingOn Λ).map (· - b)).restrict U) =
        ((F_r (r_n n)).card : ℝ≥0∞) • (Measure.dirac (0 : Euc)).restrict U := by
      refine (Finset.sum_congr rfl fun b hb ↦ restrict_ball_map_sub_countingOn hε_pos hε_dist
        ((hFr_coe (r_n n)) ▸ Finset.mem_coe.mpr hb).1).trans ?_
      rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
    rw [hsum_dirac, smul_smul, ENNReal.inv_mul_cancel
      (Nat.cast_ne_zero.mpr (hFr_pos (r_n n) (hr_n_gt n).le).ne') (ENNReal.natCast_ne_top _),
      one_smul]
  have hσ_posDiff : σ.restrict (posDiffSet Ω) = volume Ω • Measure.dirac 0 := by
    let f := spectralKernel Ω
    have hf_int : Integrable f volume := integrable_spectralKernel hΩ hfin
    have hν_conv (n : ℕ) : (fun x ↦ ∫ y, f (x - y) ∂(ν_n n)) =ᵐ[volume] fun _ ↦ (1 : ℝ) :=
      .of_forall fun x ↦ by
        have hb_int (b : Euc) :
            Integrable (fun y ↦ f (x - y)) ((countingOn Λ).map (· - b)) ∧
              ∫ y, f (x - y) ∂((countingOn Λ).map (· - b)) = 1 := by
          obtain ⟨hint_xb, h1_xb⟩ := conv_spectralKernel_eq_one_of_hasLebesgueSpectrum hΛ (x + b)
          have hcomp : ((fun y : Euc ↦ f (x - y)) ∘ (· - b)) = fun y ↦ f ((x + b) - y) :=
            funext fun y ↦ congrArg f (sub_sub_eq_add_sub x y b)
          have hm : AEStronglyMeasurable (fun y ↦ f (x - y)) ((countingOn Λ).map (· - b)) :=
            ((continuous_spectralKernel hfin).comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable
          exact ⟨(integrable_map_measure hm (measurable_sub_const b).aemeasurable).mpr
            (hcomp.symm ▸ hint_xb), by
              rw [integral_map (measurable_sub_const b).aemeasurable hm]
              simp_rw [sub_sub_eq_add_sub]; exact h1_xb⟩
        dsimp only [ν_n, ν_r]
        rw [hFr_card (r_n n), ← hFr_coe (r_n n),
          conv_countingOn_neg_finset (countingOn Λ) (F_r (r_n n)),
          integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
          integral_finsetSum_measure fun b _ ↦ (hb_int b).1]
        simp_rw [(hb_int _).2]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hFr_pos (r_n n) (hr_n_gt n).le).ne')]
    have hγ_conv : (fun x ↦ ∫ y, f (x - y) ∂γ) =ᵐ[volume] fun _ ↦ (1 : ℝ) := by
      have hofReal_int (g : Euc → ℝ) (ν : Measure Euc) :
          (∫ y, (g y : ℂ) ∂ν) = ((∫ y, g y ∂ν : ℝ) : ℂ) := by
        by_cases hg : Integrable g ν
        · simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hg
        · have hgC : ¬ Integrable (fun y ↦ (g y : ℂ)) ν := fun h ↦
            hg (by simpa [Complex.reCLM_apply] using Complex.reCLM.integrable_comp h)
          rw [integral_undef hg, integral_undef hgC, Complex.ofReal_zero]
      have hℂ := conv_ae_eq_one_of_tendsto_vague (Complex.ofRealCLM.integrable_comp hf_int)
        hν_utb hν_vague fun n ↦ (hν_conv n).mono fun x hx ↦ by
          dsimp only at hx ⊢
          change ∫ y, (f (x - y) : ℂ) ∂(ν_n n) = 1
          rw [hofReal_int (fun y ↦ f (x - y)) (ν_n n), hx, Complex.ofReal_one]
      exact hℂ.mono fun x hx ↦ by
        have hx' := congrArg Complex.re hx
        dsimp only at hx' ⊢
        change (∫ y, (f (x - y) : ℂ) ∂γ).re = 1 at hx'
        rwa [hofReal_int (fun y ↦ f (x - y)) γ, Complex.ofReal_re] at hx'
    let ν_f : Measure Euc := volume.withDensity fun t ↦ ENNReal.ofReal (f t)
    have : IsFiniteMeasure ν_f := ⟨by
      rw [withDensity_apply' (fun t ↦ ENNReal.ofReal (f t)) Set.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall (spectralKernel_nonneg Ω))]
      exact ENNReal.ofReal_lt_top⟩
    have hconv_vol : γ ∗ ν_f = volume := conv_withDensity_eq_volume_of_ae_eq_one
      (continuous_spectralKernel hfin).measurable (spectralKernel_nonneg Ω) hγ_tb hγ_conv
    refine restrict_posDiffSet_eq_volume_smul_dirac hΩ hpos hfin hσ_tb fun χ ↦ ?_
    let _ := hσ_tb.isLocallyFiniteMeasure
    have hlem := integral_fourier_conv_finite hγ_tb (ν := ν_f) hpair χ
    rw [hconv_vol] at hlem
    have hlhs : ∫ x : Euc, 𝓕 χ x ∂volume = χ 0 := by
      have hinv := congrFun (congrArg DFunLike.coe
        (FourierTransform.fourierInv_fourier_eq (E := 𝓢(Euc, ℂ)) (F := 𝓢(Euc, ℂ)) χ)) 0
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hinv; simpa using hinv
    rw [hlhs] at hlem
    exact (integral_congr_ae (.of_forall fun y ↦ by
      dsimp only [ν_f, f]; rw [fourierMeasure_withDensity_spectralKernel hΩ hfin y])).symm.trans
      hlem.symm
  exact ⟨γ, σ, hγ_tb, hsupp_γ, hγ_ball, ⟨hσ_tb, hFT, hpair⟩, hσ_posDiff⟩

end AutocorrelationAndDiffraction

/-! ### 2. Weak tiling of the complement of a spectral set (Section 3.2) -/

section WeakTilingOfComplement
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

private lemma locallyIntegrable_indicatorConv_of_isBounded {Ω : Set Euc}
    (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    (σ : Measure Euc) [IsLocallyFiniteMeasure σ] :
    LocallyIntegrable (indicatorConv Ω σ) volume :=
  locallyIntegrable_iff.mpr fun K hK ↦ by
    refine ⟨(stronglyMeasurable_indicatorConv hΩ σ).aestronglyMeasurable.restrict, ?_⟩
    rw [HasFiniteIntegral, show (fun x ↦ ‖indicatorConv Ω σ x‖ₑ) =
        fun x ↦ ENNReal.ofReal (indicatorConv Ω σ x) by
          ext x; rw [← ofReal_norm, Real.norm_of_nonneg (indicatorConv_nonneg Ω σ x)],
      setLIntegral_indicatorConv hΩ hbdd hK.measurableSet σ]
    obtain ⟨R₁, _, hR₁⟩ := hbdd.subset_ball_lt 0 0
    obtain ⟨R₂, _, hR₂⟩ := hK.isBounded.subset_ball_lt 0 0
    let B := Metric.ball (0 : Euc) (R₁ + R₂)
    have hout : ∀ t ∉ B, volume ((t +ᵥ Ω) ∩ K) = 0 := fun t ht ↦ by
      have hemp : (t +ᵥ Ω) ∩ K = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun x ⟨⟨y, hyΩ, hyx⟩, hxK⟩ ↦ ht <| by
          change t + y = x at hyx; subst hyx
          have hy_lt : ‖y‖ < R₁ := by simpa [Metric.mem_ball] using hR₁ hyΩ
          have hx_lt : ‖t + y‖ < R₂ := by simpa [Metric.mem_ball] using hR₂ hxK
          rw [Metric.mem_ball, dist_zero_right, show t = (t + y) - y by abel]
          exact (norm_sub_le _ _).trans_lt (by linarith)
      simp [hemp]
    have hle : (∫⁻ t, volume ((t +ᵥ Ω) ∩ K) ∂σ) ≤ volume Ω * σ B := by
      rw [← setLIntegral_const B (volume Ω), ← lintegral_indicator measurableSet_ball]
      refine lintegral_mono fun t ↦ ?_
      by_cases ht : t ∈ B
      · rw [Set.indicator_of_mem ht]
        exact (measure_mono Set.inter_subset_left).trans_eq (by rw [measure_vadd])
      · rw [Set.indicator_of_notMem ht, hout t ht]
    exact hle.trans_lt (ENNReal.mul_lt_top hbdd.measure_lt_top measure_ball_lt_top)

/-- For every bounded measurable spectral set `Ω ⊆ ℝ^d`, there exists a positive
translation-bounded weak tiling measure `μ` of `Ωᶜ` by translates of `Ω`. -/
theorem exists_isTranslationBounded_isWeakTilingMeasure_compl_of_isSpectralSet
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (hspec : IsSpectralSet Ω) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
      IsTranslationBounded μ ∧ IsWeakTilingMeasure Ω Ωᶜ μ := by
  obtain ⟨_, hpos, _⟩ := isSpectralSet_iff.mp hspec
  have hfin : volume Ω < ⊤ := hbdd.measure_lt_top
  have hvr_pos : 0 < volume.real Ω := ENNReal.toReal_pos hpos.ne' hfin.ne
  obtain ⟨γ, σ, hγ, hsupp, ⟨U, hU_open, h0U, hγU⟩, ⟨hσ, _, hpair⟩, hσ_posDiff⟩ :=
    exists_autocorrelation_diffraction_measure hΩ hbdd hspec
  let _ := hγ.isLocallyFiniteMeasure; let _ := hσ.isLocallyFiniteMeasure
  let _ := hγ.hasTemperateGrowth
  have hfin_neg : IsFiniteMeasure (volume.restrict (-Ω)) :=
    ⟨by rw [Measure.restrict_apply_univ, Measure.measure_neg]; exact hfin⟩
  have hlhs_eval (φ : 𝓢(Euc, ℂ)) :
      ∫ t, φ t * fourierMeasure (volume.restrict (-Ω)) t ∂γ = φ 0 * (volume.real Ω : ℂ) := by
    let g : Euc → ℂ := fun t ↦ φ t * fourierMeasure (volume.restrict (-Ω)) t
    have hg_int : Integrable g γ :=
      (φ.integrable (μ := γ).norm.const_mul (volume.real (-Ω))).mono'
        (φ.continuous.mul (continuous_fourierMeasure (volume.restrict (-Ω)))).aestronglyMeasurable
        (.of_forall fun t ↦ by
          dsimp only [g]; rw [norm_mul, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [fourierMeasure_def]
          exact (norm_integral_le_integral_norm _).trans_eq
            (by simp [norm_expChar, Measure.real_def]))
    rw [← integral_add_compl hU_open.measurableSet hg_int]
    have hinU : ∫ t in U, g t ∂γ = φ 0 * (volume.real Ω : ℂ) := by
      rw [hγU, integral_dirac]; dsimp only [g]
      rw [fourierMeasure_zero, Measure.real_def, Measure.restrict_apply_univ, Measure.measure_neg,
        ← Measure.real_def]
    have houtU : ∫ t in Uᶜ, g t ∂γ = 0 := by
      refine integral_eq_zero_of_ae ?_
      have hcompl_null : (γ.restrict Uᶜ) {t | t ∉ Measure.support γ} = 0 :=
        nonpos_iff_eq_zero.mp
          ((Measure.restrict_le_self (μ := γ) (s := Uᶜ) _).trans_eq γ.measure_compl_support)
      filter_upwards [ae_iff.mpr hcompl_null,
        ae_restrict_mem hU_open.isClosed_compl.measurableSet] with t ht_supp ht_notU
      have ht0 : t ≠ 0 := fun h0 ↦ ht_notU (h0 ▸ h0U)
      have ht_zero : t ∈ fourierIndicatorZeroSet (-Ω) := by
        rw [fourierIndicatorZeroSet_neg Ω hΩ]
        exact (hsupp ht_supp).resolve_right (Set.mem_singleton_iff.not.mpr ht0)
      dsimp only [g, Pi.zero_apply]; rw [mem_fourierIndicatorZeroSet_iff.mp ht_zero, mul_zero]
    rw [hinU, houtU, add_zero]
  have hschwartz_eq (ψ : 𝓢(Euc, ℂ)) :
      ∫ x, ψ x * (indicatorConv Ω σ x : ℂ) = ∫ x, ψ x * (volume.real Ω : ℂ) := by
    let _ := hσ.isLocallyFiniteMeasure
    have hdual := integral_mul_fourier_indicator_neg_eq hγ hΩ hbdd hpair (𝓕 ψ)
    rw [hlhs_eval (𝓕 ψ)] at hdual
    have hF0 : (𝓕 ψ : 𝓢(Euc, ℂ)) 0 = ∫ x, ψ x := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']; simp
    have hinv (x : Euc) : (𝓕⁻ (𝓕 ψ) : 𝓢(Euc, ℂ)) x = ψ x :=
      congrFun (congrArg DFunLike.coe
        (FourierTransform.fourierInv_fourier_eq (E := 𝓢(Euc, ℂ)) (F := 𝓢(Euc, ℂ)) ψ)) x
    rw [hF0, ← integral_mul_const] at hdual
    exact (integral_congr_ae (.of_forall fun x ↦ by
      rw [hinv x, indicatorConv_apply])).symm.trans hdual.symm
  have hσ_conv_ae : indicatorConv Ω σ =ᵐ[volume] fun _ ↦ volume.real Ω := by
    have hloc := locallyIntegrable_indicatorConv_of_isBounded hΩ hbdd σ
    refine ae_eq_of_integral_contDiff_smul_eq hloc (locallyIntegrable_const _) fun g hg hg_supp ↦ ?_
    let ψ : 𝓢(Euc, ℂ) := (hg_supp.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg)
    have hre := congrArg Complex.reCLM (hschwartz_eq ψ)
    have hint₁ : Integrable (fun x : Euc ↦ (g x : ℂ) * (indicatorConv Ω σ x : ℂ)) volume :=
      (Complex.ofRealCLM.integrable_comp
        (hloc.integrable_smul_left_of_hasCompactSupport hg.continuous hg_supp)).congr
        (.of_forall fun x ↦ by simp [Complex.ofRealCLM_apply])
    have hint₂ : Integrable (fun x : Euc ↦ (g x : ℂ) * (volume.real Ω : ℂ)) volume :=
      (Complex.ofRealCLM.integrable_comp
        ((hg.continuous.integrable_of_hasCompactSupport hg_supp).mul_const
          (volume.real Ω))).congr (.of_forall fun x ↦ by simp [Complex.ofRealCLM_apply])
    have hcoe (x : Euc) : (ψ x : ℂ) = (g x : ℂ) := rfl
    simp_rw [hcoe] at hre
    rw [← Complex.reCLM.integral_comp_comm hint₁, ← Complex.reCLM.integral_comp_comm hint₂] at hre
    simpa [Complex.reCLM_apply, smul_eq_mul] using hre
  let μ : Measure Euc := (volume Ω)⁻¹ • σ.restrict (posDiffSet Ω)ᶜ
  have hinv_lt : (volume Ω)⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr hpos
  have hμ_tb : IsTranslationBounded μ := by
    have hcoe : ((volume Ω)⁻¹.toNNReal : ℝ≥0∞) = (volume Ω)⁻¹ := ENNReal.coe_toNNReal hinv_lt.ne
    simpa only [μ, hcoe] using (hσ.mono Measure.restrict_le_self).smul ((volume Ω)⁻¹.toNNReal)
  let _ := hμ_tb.isLocallyFiniteMeasure
  have hσ_decomp : σ = volume Ω • (Measure.dirac 0 + μ) := by
    have h1 := (Measure.restrict_add_restrict_compl (μ := σ)
      (isOpen_posDiffSet hΩ hfin).measurableSet).symm
    rw [hσ_posDiff] at h1
    rw [smul_add, show volume Ω • μ = σ.restrict (posDiffSet Ω)ᶜ by
      dsimp only [μ]; rw [smul_smul, ENNReal.mul_inv_cancel hpos.ne' hfin.ne, one_smul]]
    exact h1
  refine ⟨μ, hμ_tb, isWeakTilingMeasure_iff.mpr ⟨hμ_tb.isLocallyFiniteMeasure, ?_⟩⟩
  filter_upwards [hσ_conv_ae] with x hx
  have hpt : indicatorConv Ω σ x =
      volume.real Ω * (Ω.indicator (fun _ ↦ (1 : ℝ)) x + indicatorConv Ω μ x) := by
    conv_lhs => rw [hσ_decomp, indicatorConv_apply, integral_smul_measure]
    rw [← Measure.real_def, smul_eq_mul, ← indicatorConv_apply,
      indicatorConv_add_measure hΩ hbdd (Measure.dirac 0) μ x,
      indicatorConv_apply Ω (Measure.dirac 0) x, integral_dirac, sub_zero]
  rw [hpt] at hx
  have hsum_one : Ω.indicator (fun _ ↦ (1 : ℝ)) x + indicatorConv Ω μ x = 1 :=
    mul_left_cancel₀ hvr_pos.ne' (by linarith)
  by_cases hxΩ : x ∈ Ω <;> simp [hxΩ] at hsum_one ⊢ <;> linarith

/-- Every bounded measurable spectral set `Ω ⊆ ℝ^d` has the property that its complement `Ωᶜ`
admits a weak tiling by translates of `Ω`. -/
theorem admitsWeakTiling_compl_of_isSpectralSet
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (hspec : IsSpectralSet Ω) :
    AdmitsWeakTiling Ω Ωᶜ :=
  let ⟨μ, _, hμ⟩ :=
    exists_isTranslationBounded_isWeakTilingMeasure_compl_of_isSpectralSet hΩ hbdd hspec
  admitsWeakTiling_iff.mpr ⟨μ, hμ⟩

end WeakTilingOfComplement

/-! ### 3. Geometric obstructions, Figure 3.1, and boundary measure zero (Section 3.4) -/

section GeometricObstructions
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

/-- If a measurable set `S` of positive Lebesgue measure is essentially disjoint from a bounded
measurable set `Ω` and every translate `x +ᵥ Ω` meeting `S` in positive measure also meets `Ω` in
positive measure, then `Ωᶜ` does not admit a weak tiling by translates of `Ω`. -/
theorem not_admitsWeakTiling_compl_of_obstructed_subset
    {Ω S : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (hS : MeasurableSet S) (hS_pos : 0 < volume S)
    (hS_disj : volume (S ∩ Ω) = 0)
    (hc : ∀ x : EuclideanSpace ℝ (Fin d),
      0 < volume ((x +ᵥ Ω) ∩ S) → 0 < volume ((x +ᵥ Ω) ∩ Ω)) :
    ¬ AdmitsWeakTiling Ω Ωᶜ := fun hw ↦ by
  obtain ⟨μ, hμ⟩ := admitsWeakTiling_iff.mp hw
  let _ := hμ.isLocallyFiniteMeasure
  have hS_eq : volume S = volume (S ∩ Ωᶜ) := by
    rw [← measure_inter_add_sdiff S hΩ, hS_disj, zero_add, Set.sdiff_eq]
  have hlhs : ∫⁻ x in S, ENNReal.ofReal (indicatorConv Ω μ x) ∂volume = volume S := by
    rw [hS_eq, lintegral_congr_ae (ae_restrict_of_ae (hμ.ae_eq.mono fun x hx ↦ by rw [hx])),
      ← lintegral_indicator hS,
      show (fun a ↦ S.indicator (fun z ↦ ENNReal.ofReal (Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) z)) a) =
        (S ∩ Ωᶜ).indicator (1 : Euc → ℝ≥0∞) by
        ext x; by_cases hxS : x ∈ S <;> by_cases hxΩ : x ∈ Ω <;> simp [hxS, hxΩ],
      lintegral_indicator_one (hS.inter hΩ.compl)]
  have hsupp := support_subset_compl_posDiffSet_of_isWeakTilingMeasure hΩ hbdd hμ
  have hrhs : ∫⁻ x, volume ((x +ᵥ Ω) ∩ S) ∂μ = 0 := by
    refine (lintegral_eq_zero_iff' ?_).mpr ?_
    · have hfin : volume Ω < ⊤ := hbdd.measure_lt_top
      have heq : (fun x : Euc ↦ volume ((x +ᵥ Ω) ∩ S)) =
          fun x ↦ ENNReal.ofReal (volume.real ((x +ᵥ Ω) ∩ S)) := funext fun x ↦ by
        have hlt : volume ((x +ᵥ Ω) ∩ S) < ⊤ :=
          (measure_mono Set.inter_subset_left).trans_lt (by simpa [measure_vadd] using hfin)
        exact (ENNReal.ofReal_toReal hlt.ne).symm
      rw [heq]
      exact (continuous_volumeReal_vadd_inter hΩ hfin hS).measurable.ennreal_ofReal.aemeasurable
    · refine ae_iff.mpr (measure_mono_null ?_ μ.measure_compl_support)
      intro x hx hx_supp
      have hpos_int : 0 < volume (Ω ∩ (x +ᵥ Ω)) := by
        rw [Set.inter_comm]; exact hc x (pos_iff_ne_zero.mpr hx)
      exact hsupp hx_supp (mem_posDiffSet_iff.mpr hpos_int)
  exact hS_pos.ne' (hlhs.symm.trans ((setLIntegral_indicatorConv hΩ hbdd hS μ).trans hrhs))

/-- If a bounded measurable set `Ω ⊆ ℝ^d` admits a measurable set `S` of positive Lebesgue measure
with `volume (S ∩ Ω) = 0` such that every translate `x +ᵥ Ω` meeting `S` in positive measure also
meets `Ω` in positive measure, then `Ω` is not a spectral set. -/
theorem not_isSpectralSet_of_obstructed_subset
    {Ω S : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (hS : MeasurableSet S) (hS_pos : 0 < volume S)
    (hS_disj : volume (S ∩ Ω) = 0)
    (hc : ∀ x : EuclideanSpace ℝ (Fin d),
      0 < volume ((x +ᵥ Ω) ∩ S) → 0 < volume ((x +ᵥ Ω) ∩ Ω)) :
    ¬ IsSpectralSet Ω := fun hspec ↦
  not_admitsWeakTiling_compl_of_obstructed_subset hΩ hbdd hS hS_pos hS_disj hc
    (admitsWeakTiling_compl_of_isSpectralSet hΩ hbdd hspec)

/-- Concrete multiply-connected planar polygonal domain with an L-shaped interior hole, illustrating
geometric non-spectrality via obstructed complement subsets. -/
def holedPlanarDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  ({x | x 0 ∈ Set.Icc 1 6 ∧ x 1 ∈ Set.Icc 1 4} ∪
    {x | x 0 ∈ Set.Icc 2 6 ∧ x 1 ∈ Set.Icc 4 5}) \
  ({x | x 0 ∈ Set.Ioo 2 5 ∧ x 1 ∈ Set.Ioo 2 3} ∪
    {x | x 0 ∈ Set.Ioo 3 5 ∧ x 1 ∈ Set.Ioo 2 4})

/-- Definitional expansion of `holedPlanarDomain`. -/
theorem holedPlanarDomain_def :
    holedPlanarDomain =
      ({x | x 0 ∈ Set.Icc 1 6 ∧ x 1 ∈ Set.Icc 1 4} ∪
        {x | x 0 ∈ Set.Icc 2 6 ∧ x 1 ∈ Set.Icc 4 5}) \
      ({x | x 0 ∈ Set.Ioo 2 5 ∧ x 1 ∈ Set.Ioo 2 3} ∪
        {x | x 0 ∈ Set.Ioo 3 5 ∧ x 1 ∈ Set.Ioo 2 4}) := by
  unfold holedPlanarDomain; rfl

/-- Membership characterization for `holedPlanarDomain`. -/
@[simp, grind =] theorem mem_holedPlanarDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ holedPlanarDomain ↔
      ((x 0 ∈ Set.Icc 1 6 ∧ x 1 ∈ Set.Icc 1 4) ∨
        (x 0 ∈ Set.Icc 2 6 ∧ x 1 ∈ Set.Icc 4 5)) ∧
      ¬ ((x 0 ∈ Set.Ioo 2 5 ∧ x 1 ∈ Set.Ioo 2 3) ∨
        (x 0 ∈ Set.Ioo 3 5 ∧ x 1 ∈ Set.Ioo 2 4)) := by
  unfold holedPlanarDomain; rfl

private lemma isOpen_planarOpenBox (a b c d : ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo c d} :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)

private lemma isClosed_planarClosedBox (a b c d : ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc c d} :=
  (isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
    (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous)

/-- Measurability of `holedPlanarDomain`. -/
theorem measurableSet_holedPlanarDomain : MeasurableSet holedPlanarDomain := by
  rw [holedPlanarDomain_def]
  exact ((isClosed_planarClosedBox 1 6 1 4).union
    (isClosed_planarClosedBox 2 6 4 5)).measurableSet.diff
    ((isOpen_planarOpenBox 2 5 2 3).union (isOpen_planarOpenBox 3 5 2 4)).measurableSet

/-- Boundedness of `holedPlanarDomain`. -/
theorem isBounded_holedPlanarDomain : Bornology.IsBounded holedPlanarDomain := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 10)).subset
    fun x hx ↦ ?_
  rw [mem_holedPlanarDomain_iff] at hx
  have hx0 : 1 ≤ x 0 ∧ x 0 ≤ 6 := by
    rcases hx.1 with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩ <;> exact ⟨by linarith, h2⟩
  have hx1 : 1 ≤ x 1 ∧ x 1 ≤ 5 := by
    rcases hx.1 with ⟨_, ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0_sq : x 0 ^ 2 ≤ 36 := by nlinarith
  have h1_sq : x 1 ^ 2 ≤ 25 := by nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by simp [Real.norm_eq_abs, sq_abs]; linarith⟩

private lemma volume_pos_of_planarOpenBox_subset {A : Set (EuclideanSpace ℝ (Fin 2))}
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hsub : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo c d} ⊆ A) :
    0 < volume A := by
  let p : EuclideanSpace ℝ (Fin 2) := !₂[(a + b) / 2, (c + d) / 2]
  have hp : p ∈ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo c d} := by
    change p 0 ∈ Set.Ioo a b ∧ p 1 ∈ Set.Ioo c d
    simp only [Set.mem_Ioo, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact ((isOpen_planarOpenBox a b c d).measure_pos volume ⟨p, hp⟩).trans_le (measure_mono hsub)

/-- Positive Lebesgue area of `holedPlanarDomain`. -/
theorem volume_holedPlanarDomain_pos : 0 < volume holedPlanarDomain :=
  volume_pos_of_planarOpenBox_subset (a := 1) (b := 6) (c := 1) (d := 2)
    (by norm_num) (by norm_num) fun _ ⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩ ↦
      mem_holedPlanarDomain_iff.mpr ⟨Or.inl ⟨⟨hx0_lo.le, hx0_hi.le⟩, ⟨hx1_lo.le, by linarith⟩⟩,
        by rintro (⟨_, h1, _⟩ | ⟨_, h1, _⟩) <;> linarith⟩

private lemma volume_pos_vadd_inter_of_planarOpenBoxes {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (t : EuclideanSpace ℝ (Fin 2)) {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (hA : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo a₁ b₁ ∧ x 1 ∈ Set.Ioo c₁ d₁} ⊆ A)
    (hB : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo a₂ b₂ ∧ x 1 ∈ Set.Ioo c₂ d₂} ⊆ B)
    (hx : (t 0 + a₁ < t 0 + b₁ ∧ t 0 + a₁ < b₂) ∧ a₂ < t 0 + b₁ ∧ a₂ < b₂)
    (hy : (t 1 + c₁ < t 1 + d₁ ∧ t 1 + c₁ < d₂) ∧ c₂ < t 1 + d₁ ∧ c₂ < d₂) :
    0 < volume ((t +ᵥ A) ∩ B) := by
  have hx' : max (t 0 + a₁) a₂ < min (t 0 + b₁) b₂ := by
    simp only [lt_min_iff, max_lt_iff]; exact ⟨⟨hx.1.1, hx.2.1⟩, ⟨hx.1.2, hx.2.2⟩⟩
  have hy' : max (t 1 + c₁) c₂ < min (t 1 + d₁) d₂ := by
    simp only [lt_min_iff, max_lt_iff]; exact ⟨⟨hy.1.1, hy.2.1⟩, ⟨hy.1.2, hy.2.2⟩⟩
  refine volume_pos_of_planarOpenBox_subset hx' hy' fun z ⟨⟨hzx_lo, hzx_hi⟩, ⟨hzy_lo, hzy_hi⟩⟩ ↦ ?_
  refine ⟨⟨z - t, hA ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, add_sub_cancel t z⟩,
    hB ⟨⟨(le_max_right _ _).trans_lt hzx_lo, hzx_hi.trans_le (min_le_right _ _)⟩,
      ⟨(le_max_right _ _).trans_lt hzy_lo, hzy_hi.trans_le (min_le_right _ _)⟩⟩⟩
  · have := (le_max_left (t 0 + a₁) a₂).trans_lt hzx_lo; simp only [PiLp.sub_apply]; linarith
  · have := hzx_hi.trans_le (min_le_left (t 0 + b₁) b₂); simp only [PiLp.sub_apply]; linarith
  · have := (le_max_left (t 1 + c₁) c₂).trans_lt hzy_lo; simp only [PiLp.sub_apply]; linarith
  · have := hzy_hi.trans_le (min_le_left (t 1 + d₁) d₂); simp only [PiLp.sub_apply]; linarith

/-- The planar holed domain `holedPlanarDomain` is not a spectral set. -/
theorem not_isSpectralSet_holedPlanarDomain : ¬ IsSpectralSet holedPlanarDomain := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Set.Ioo 2 3 ∧ x 1 ∈ Set.Ioo 2 3}
  have hS_meas : MeasurableSet S := (isOpen_planarOpenBox 2 3 2 3).measurableSet
  have hS_pos : 0 < volume S :=
    volume_pos_of_planarOpenBox_subset (by norm_num) (by norm_num) Subset.rfl
  have hS_disj : volume (S ∩ holedPlanarDomain) = 0 := by
    have hemp : S ∩ holedPlanarDomain = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun x ⟨⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩, hxΩ⟩ ↦
        (mem_holedPlanarDomain_iff.mp hxΩ).2 (Or.inl ⟨⟨hx0_lo, by linarith⟩, ⟨hx1_lo, hx1_hi⟩⟩)
    simp [hemp]
  have hB_bot : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo 1 6 ∧ x 1 ∈ Set.Ioo 1 2} ⊆
      holedPlanarDomain := fun _ ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ ↦
    mem_holedPlanarDomain_iff.mpr ⟨Or.inl ⟨⟨h0a.le, h0b.le⟩, ⟨h1a.le, by linarith⟩⟩,
      by rintro (⟨_, h, _⟩ | ⟨_, h, _⟩) <;> linarith⟩
  have hB_top : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo 2 6 ∧ x 1 ∈ Set.Ioo 4 5} ⊆
      holedPlanarDomain := fun _ ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ ↦
    mem_holedPlanarDomain_iff.mpr ⟨Or.inr ⟨⟨h0a.le, h0b.le⟩, ⟨h1a.le, h1b.le⟩⟩,
      by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> linarith⟩
  have hB_left : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo 1 2 ∧ x 1 ∈ Set.Ioo 1 4} ⊆
      holedPlanarDomain := fun _ ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ ↦
    mem_holedPlanarDomain_iff.mpr ⟨Or.inl ⟨⟨h0a.le, by linarith⟩, ⟨h1a.le, h1b.le⟩⟩,
      by rintro (⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩) <;> linarith⟩
  have hB_right : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo 5 6 ∧ x 1 ∈ Set.Ioo 1 5} ⊆
      holedPlanarDomain := fun x ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ ↦ by
    rw [mem_holedPlanarDomain_iff]
    refine ⟨?_, by rintro (⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩) <;> linarith⟩
    by_cases h4 : x 1 ≤ 4
    · exact Or.inl ⟨⟨by linarith, h0b.le⟩, ⟨h1a.le, h4⟩⟩
    · exact Or.inr ⟨⟨by linarith, h0b.le⟩, ⟨by linarith, h1b.le⟩⟩
  refine not_isSpectralSet_of_obstructed_subset measurableSet_holedPlanarDomain
    isBounded_holedPlanarDomain hS_meas hS_pos hS_disj fun t ht_pos ↦ ?_
  obtain ⟨z, ⟨⟨w, hwΩ, rfl⟩, ⟨⟨hz0_lo, hz0_hi⟩, ⟨hz1_lo, hz1_hi⟩⟩⟩⟩ :=
    nonempty_of_measure_ne_zero ht_pos.ne'
  rw [mem_holedPlanarDomain_iff] at hwΩ
  have hw0 : 1 ≤ w 0 ∧ w 0 ≤ 6 := by
    rcases hwΩ.1 with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩ <;> exact ⟨by linarith, h2⟩
  have hw1 : 1 ≤ w 1 ∧ w 1 ≤ 5 := by
    rcases hwΩ.1 with ⟨_, ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩⟩ <;> exact ⟨by linarith, by linarith⟩
  simp only [vadd_eq_add, PiLp.add_apply] at hz0_lo hz0_hi hz1_lo hz1_hi
  by_cases ht0 : t 0 < 1 <;> [by_cases ht1 : t 1 ≤ 0; by_cases ht1 : t 1 < 1]
  · exact volume_pos_vadd_inter_of_planarOpenBoxes t hB_right hB_bot
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · exact volume_pos_vadd_inter_of_planarOpenBoxes t hB_right hB_top
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · exact volume_pos_vadd_inter_of_planarOpenBoxes t hB_left hB_bot
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · exact volume_pos_vadd_inter_of_planarOpenBoxes t hB_left hB_top
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every bounded open spectral set `Ω ⊆ ℝ^d` has boundary `frontier Ω` of Lebesgue measure
zero. -/
theorem volume_frontier_eq_zero_of_isOpen_of_isSpectralSet
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (hspec : IsSpectralSet Ω) :
    volume (frontier Ω) = 0 := by
  by_contra hne
  have hpos : 0 < volume (frontier Ω) := pos_iff_ne_zero.mpr hne
  have hdisj : volume (frontier Ω ∩ Ω) = 0 := by
    rw [frontier, hopen.interior_eq, Set.sdiff_inter_self, measure_empty]
  refine not_isSpectralSet_of_obstructed_subset hopen.measurableSet hbdd
    isClosed_frontier.measurableSet hpos hdisj (fun x hx_pos ↦ ?_) hspec
  obtain ⟨y, hy_vadd, hy_fr⟩ := nonempty_of_measure_ne_zero hx_pos.ne'
  have hvadd_open : IsOpen (x +ᵥ Ω) := hopen.vadd x
  obtain ⟨z, hz_vadd, hzΩ⟩ := mem_closure_iff.mp (frontier_subset_closure hy_fr)
    (x +ᵥ Ω) hvadd_open hy_vadd
  exact (hvadd_open.inter hopen).measure_pos volume ⟨z, hz_vadd, hzΩ⟩

end GeometricObstructions

end Papers.arxiv_1904_12262
