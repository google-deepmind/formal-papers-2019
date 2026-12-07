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

public import PaperLib.Analysis.Fourier.SpectralMeasure.MomentumExtension
public import Papers.arxiv_1904_12262.VagueCompactness

import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Spectra, Autocorrelation Kernels, and Weak Tilings

Formalization of Section 1.3 (definitions of weak and proper tilings) and Sections 2.3–2.4
(spectra, orthogonality difference condition, uniform discreteness and relative density of
spectra, Lemma 2.3, Lemma 2.4, Lemma 2.5, and Corollary 2.6) of Nir Lev and Máté Matolcsi, *The
Fuglede conjecture for convex domains is true in all dimensions* (`arXiv:1904.12262v4`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_12262.fourierIndicatorZeroSet`,
  `Papers.arxiv_1904_12262.pairwise_orthogonal_posExpCharLp_iff_sub_subset`
- `Papers.arxiv_1904_12262.spectralKernel`,
  `Papers.arxiv_1904_12262.integrable_spectralKernel`,
  `Papers.arxiv_1904_12262.integral_spectralKernel`,
  `Papers.arxiv_1904_12262.fourier_spectralKernel`,
  `Papers.arxiv_1904_12262.fourierMeasure_withDensity_spectralKernel`
- `Papers.arxiv_1904_12262.conv_spectralKernel_eq_one_of_hasLebesgueSpectrum`,
  `Papers.arxiv_1904_12262.hasLebesgueSpectrum_iff_conv_spectralKernel_ae_eq_one`,
  `Papers.arxiv_1904_12262.isUniformlyDiscrete_of_hasLebesgueSpectrum`,
  `Papers.arxiv_1904_12262.isRelativelyDense_of_hasLebesgueSpectrum`
- `Papers.arxiv_1904_12262.indicatorConv`, `Papers.arxiv_1904_12262.IsWeakTilingMeasure`,
  `Papers.arxiv_1904_12262.AdmitsWeakTiling`, `Papers.arxiv_1904_12262.IsProperTilingMeasure`,
  `Papers.arxiv_1904_12262.AdmitsProperTiling`,
  `Papers.arxiv_1904_12262.admitsProperTiling_compl_iff_isTranslationalTile`
- `Papers.arxiv_1904_12262.isTranslationBounded_of_indicator_conv_ae_le_one`,
  `Papers.arxiv_1904_12262.volume_vadd_inter_compl_eq_zero_of_mem_support`,
  `Papers.arxiv_1904_12262.support_subset_compl_posDiffSet_of_isWeakTilingMeasure`

## Source correspondence
Compiled `main.tex` (`arXiv:1904.12262v4`): Section 1.3 (lines
382–425), Section 2.3 (lines 659–702, Equation (2.1), Lemma 2.3), and Section 2.4 (lines
707–803, Lemmas 2.4–2.5, Corollary 2.6).
-/

public section
noncomputable section

namespace Papers.arxiv_1904_12262

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate Convolution ENNReal FourierTransform InnerProductSpace NNReal
  Pointwise RealInnerProductSpace Topology

/-! ### 1. Zero set of $\widehat{\mathbf{1}}_\Omega$ and spectral kernel $f$ -/

section SpectralKernel
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

/-- The zero set $\mathcal{Z}(\widehat{\mathbf{1}}_\Omega) = \{t \in \mathbb{R}^d :
\widehat{\mathbf{1}}_\Omega(t) = 0\}$ of the Fourier transform of $\mathbf{1}_\Omega$. -/
def fourierIndicatorZeroSet (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) := {t | fourierMeasure (volume.restrict Ω) t = 0}
theorem fourierIndicatorZeroSet_def (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    fourierIndicatorZeroSet Ω = {t | fourierMeasure (volume.restrict Ω) t = 0} := by
  unfold fourierIndicatorZeroSet; rfl
@[simp, grind =] theorem mem_fourierIndicatorZeroSet_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {t : EuclideanSpace ℝ (Fin d)} :
    t ∈ fourierIndicatorZeroSet Ω ↔ fourierMeasure (volume.restrict Ω) t = 0 := Iff.rfl

/-- Symmetry of the Fourier zero set: `-fourierIndicatorZeroSet Ω = fourierIndicatorZeroSet Ω`. -/
theorem neg_fourierIndicatorZeroSet (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    -fourierIndicatorZeroSet Ω = fourierIndicatorZeroSet Ω := by
  ext t
  simp only [Set.mem_neg, mem_fourierIndicatorZeroSet_iff, fourierMeasure_neg, star_eq_zero]

private lemma fourierMeasure_restrict_neg {Ω : Set Euc} (hΩ : MeasurableSet Ω) (t : Euc) :
    fourierMeasure (volume.restrict (-Ω)) t = fourierMeasure (volume.restrict Ω) (-t) := by
  rw [fourierMeasure_def, fourierMeasure_def]
  have hneg := (Measure.measurePreserving_neg (volume : Measure Euc))
    |>.setIntegral_preimage_emb (MeasurableEquiv.neg _).measurableEmbedding (expChar t) (-Ω)
  rw [show Neg.neg ⁻¹' (-Ω) = Ω by ext x; simp] at hneg; rw [← hneg]
  exact setIntegral_congr_fun hΩ fun x _ ↦ by rw [expChar_neg_right, expChar_neg_left]

/-- The zero set of $\widehat{\mathbf{1}}_{-\Omega}$ equals `fourierIndicatorZeroSet Ω`. -/
theorem fourierIndicatorZeroSet_neg (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : MeasurableSet Ω) :
    fourierIndicatorZeroSet (-Ω) = fourierIndicatorZeroSet Ω := by
  ext t; simp only [mem_fourierIndicatorZeroSet_iff, fourierMeasure_restrict_neg hΩ,
    fourierMeasure_neg, star_eq_zero]

/-- For any finite-volume set `Ω`, `fourierIndicatorZeroSet Ω` is closed. -/
theorem isClosed_fourierIndicatorZeroSet {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hfin : volume Ω < ⊤) : IsClosed (fourierIndicatorZeroSet Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  exact isClosed_eq (continuous_fourierMeasure (volume.restrict Ω)) continuous_const

/-- For `0 < volume Ω < ⊤`, the origin does not lie in `fourierIndicatorZeroSet Ω`. -/
theorem zero_notMem_fourierIndicatorZeroSet {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    (0 : EuclideanSpace ℝ (Fin d)) ∉ fourierIndicatorZeroSet Ω := by
  rw [mem_fourierIndicatorZeroSet_iff, fourierMeasure_zero, Measure.real_def,
    Measure.restrict_apply_univ, Complex.ofReal_eq_zero]
  exact (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'

/-- For `Ω` of finite volume, pairwise orthogonality of `{posExpCharLp Ω l : l ∈ Λ}` in
$L^2(\Omega)$ is equivalent to $\Lambda - \Lambda \subseteq
\mathcal{Z}(\widehat{\mathbf{1}}_\Omega) \cup \{0\}$. -/
theorem pairwise_orthogonal_posExpCharLp_iff_sub_subset
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} (hfin : volume Ω < ⊤) :
    (∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → ⟪posExpCharLp Ω l₁, posExpCharLp Ω l₂⟫_ℂ = 0) ↔
      Λ - Λ ⊆ fourierIndicatorZeroSet Ω ∪ {0} := by
  constructor
  · rintro horth _ ⟨l₁, hl₁, l₂, hl₂, rfl⟩
    by_cases hne : l₁ = l₂
    · exact Or.inr (by simp [hne])
    · exact Or.inl (by
        rw [mem_fourierIndicatorZeroSet_iff, ← inner_posExpCharLp hfin]
        exact horth l₁ hl₁ l₂ hl₂ hne)
  · intro hsub l₁ hl₁ l₂ hl₂ hne; rw [inner_posExpCharLp hfin]
    exact (hsub ⟨l₁, hl₁, l₂, hl₂, rfl⟩).resolve_right fun h0 ↦
      hne (sub_eq_zero.mp (Set.mem_singleton_iff.mp h0))

/-- The normalized spectral autocorrelation kernel
$f(t) = m(\Omega)^{-2} |\widehat{\mathbf{1}}_\Omega(t)|^2$ on $\mathbb{R}^d$. -/
def spectralKernel (Ω : Set (EuclideanSpace ℝ (Fin d))) (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (volume.real Ω)⁻¹ ^ 2 * ‖fourierMeasure (volume.restrict Ω) t‖ ^ 2
theorem spectralKernel_def (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    spectralKernel Ω =
      fun t ↦ (volume.real Ω)⁻¹ ^ 2 * ‖fourierMeasure (volume.restrict Ω) t‖ ^ 2 := by
  unfold spectralKernel; rfl
@[grind =] theorem spectralKernel_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) :
    spectralKernel Ω t = (volume.real Ω)⁻¹ ^ 2 * ‖fourierMeasure (volume.restrict Ω) t‖ ^ 2 := by
  unfold spectralKernel; rfl
/-- Nonnegativity of `spectralKernel`. -/
theorem spectralKernel_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) : 0 ≤ spectralKernel Ω t := by
  rw [spectralKernel_apply]; positivity
@[simp] theorem spectralKernel_neg (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) : spectralKernel Ω (-t) = spectralKernel Ω t := by
  simp [spectralKernel_apply]

/-- Value of `spectralKernel Ω` at the origin when `0 < volume Ω < ⊤`. -/
theorem spectralKernel_zero {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) : spectralKernel Ω 0 = 1 := by
  have hvr : (volume Ω).toReal ≠ 0 := (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
  rw [spectralKernel_apply, fourierMeasure_zero]; simp_rw [Measure.real_def]
  rw [Measure.restrict_apply_univ, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hvr)]

/-- Continuity of `spectralKernel Ω` for any finite-volume set `Ω`. -/
theorem continuous_spectralKernel {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hfin : volume Ω < ⊤) : Continuous (spectralKernel Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  rw [spectralKernel_def]
  exact continuous_const.mul (((continuous_fourierMeasure (volume.restrict Ω)).norm).pow 2)

/-- Expressing `spectralKernel Ω` via `(volume Ω)⁻¹ • volume.restrict Ω`. -/
theorem spectralKernel_eq_norm_fourierMeasure_normalized_sq
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (t : EuclideanSpace ℝ (Fin d)) :
    spectralKernel Ω t = ‖fourierMeasure ((volume Ω)⁻¹ • volume.restrict Ω) t‖ ^ 2 := by
  rw [spectralKernel_apply, fourierMeasure_def (μ := (volume Ω)⁻¹ • volume.restrict Ω),
    integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def, Complex.real_smul, norm_mul,
    Complex.norm_real, norm_inv, Real.norm_of_nonneg measureReal_nonneg, mul_pow,
    ← fourierMeasure_def]

private lemma fourier_indicator_one_eq_fourierMeasure {Ω : Set Euc} (hΩ : MeasurableSet Ω)
    (t : Euc) : 𝓕 (Ω.indicator (1 : Euc → ℂ)) t = fourierMeasure (volume.restrict Ω) t := by
  rw [Real.fourier_eq', fourierMeasure_def, ← integral_indicator hΩ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  by_cases hv : v ∈ Ω
  · simp only [Set.indicator_of_mem hv, Pi.one_apply, smul_eq_mul, mul_one, expChar_def,
      real_inner_comm v t]; congr 1; push_cast; ring
  · simp [hv]

/-- For a measurable set `Ω` of finite volume, `spectralKernel Ω` is Lebesgue integrable. -/
theorem integrable_spectralKernel {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hfin : volume Ω < ⊤) : Integrable (spectralKernel Ω) volume := by
  let g : Euc → ℂ := Ω.indicator 1
  have hg₁ : Integrable g volume := (integrableOn_const hfin.ne).integrable_indicator hΩ
  have hg₂ : MemLp g 2 volume := memLp_indicator_const 2 hΩ.nullMeasurableSet 1 (Or.inr hfin.ne)
  refine (((hg₁.memLp_fourier_two hg₂).integrable_norm_pow two_ne_zero).const_mul
    ((volume.real Ω)⁻¹ ^ 2)).congr (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [g]; rw [fourier_indicator_one_eq_fourierMeasure hΩ, ← spectralKernel_apply]

/-- Plancherel identity for `spectralKernel Ω`: when `0 < volume Ω < ⊤`,
$\int_{\mathbb{R}^d} f(t)\,\mathrm{d}t = m(\Omega)^{-1}$. -/
theorem integral_spectralKernel {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    ∫ t, spectralKernel Ω t = (volume.real Ω)⁻¹ := by
  let g : Euc → ℂ := Ω.indicator 1
  have hg₁ : Integrable g volume := (integrableOn_const hfin.ne).integrable_indicator hΩ
  have hg₂ : MemLp g 2 volume := memLp_indicator_const 2 hΩ.nullMeasurableSet 1 (Or.inr hfin.ne)
  have hnorm_sq : ∀ {u : Euc → ℂ}, MemLp u 2 volume →
      ∫ t, ‖u t‖ ^ 2 = (eLpNorm u 2 volume).toReal ^ 2 := fun {u} hu ↦ by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hu.integrable_norm_pow two_ne_zero).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hu.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast _ 2, Nat.cast_ofNat,
      ← Real.rpow_mul ENNReal.toReal_nonneg, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      Real.rpow_one]
    congr 1; exact lintegral_congr fun _ ↦ by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast, Nat.cast_ofNat]
  have hint_Fg : ∫ t, ‖fourierMeasure (volume.restrict Ω) t‖ ^ 2 = volume.real Ω := by
    simp_rw [← fourier_indicator_one_eq_fourierMeasure hΩ]
    change ∫ t, ‖𝓕 g t‖ ^ 2 = volume.real Ω
    rw [hnorm_sq (hg₁.memLp_fourier_two hg₂), hg₁.eLpNorm_fourier_two_eq hg₂, ← hnorm_sq hg₂,
      show (fun x ↦ ‖g x‖ ^ 2) = Ω.indicator (1 : Euc → ℝ) by
        ext x; by_cases hx : x ∈ Ω <;> simp [g, hx], integral_indicator_one hΩ]
  have hvr : volume.real Ω ≠ 0 := (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
  rw [spectralKernel_def, integral_const_mul, hint_Fg, sq, mul_assoc,
    inv_mul_cancel₀ hvr, mul_one]

/-- Fourier transform of `spectralKernel Ω`:
$\widehat{f}(x) = m(\Omega)^{-2}\, m(\Omega \cap (\Omega + x))$. -/
theorem fourier_spectralKernel {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hfin : volume Ω < ⊤) (x : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun t ↦ (spectralKernel Ω t : ℂ)) x =
      (((volume.real Ω)⁻¹ ^ 2 * volume.real (Ω ∩ (x +ᵥ Ω)) : ℝ) : ℂ) := by
  let g₁ : Euc → ℂ := Ω.indicator 1; let g₂ : Euc → ℂ := (-Ω).indicator 1
  have hfin_neg : volume (-Ω) < ⊤ := by rwa [Measure.measure_neg]
  have hg₁ : Integrable g₁ volume := (integrableOn_const hfin.ne).integrable_indicator hΩ
  have hg₂ : Integrable g₂ volume := (integrableOn_const hfin_neg.ne).integrable_indicator hΩ.neg
  let h : Euc → ℂ := g₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] g₂
  have hh_eq (z : Euc) : h z = (volume.real (Ω ∩ (z +ᵥ Ω)) : ℂ) := by
    change ∫ u, g₁ u * g₂ (z - u) = _
    have hind : (fun u ↦ g₁ u * g₂ (z - u)) = (Ω ∩ (z +ᵥ Ω)).indicator (fun _ ↦ (1 : ℂ)) := by
      ext u
      have hmem : z - u ∈ -Ω ↔ u ∈ z +ᵥ Ω := by
        simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, sub_eq_add_neg, add_comm]
      by_cases hu₁ : u ∈ Ω <;> by_cases hu₂ : z - u ∈ -Ω <;>
        simp [g₁, g₂, hu₁, hu₂, hmem.mp, mt hmem.mpr]
    rw [hind, integral_indicator_const (1 : ℂ) (hΩ.inter (hΩ.const_vadd z)), Complex.real_smul,
      mul_one]
  have hh_cont : Continuous h := funext hh_eq ▸ Complex.continuous_ofReal.comp
    (by simpa only [Set.inter_comm] using continuous_volumeReal_vadd_inter hΩ hfin hΩ)
  let c : ℝ := (volume.real Ω)⁻¹ ^ 2; let H : Euc → ℂ := (c : ℂ) • h
  have hH_cont : Continuous H := continuous_const.smul hh_cont
  have hH_int : Integrable H volume :=
    (hg₁.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) hg₂).smul (c : ℂ)
  have hFH_eq : 𝓕 H = fun t ↦ (spectralKernel Ω t : ℂ) := by
    ext t; have hinv := Real.fourierInv_mul_convolution_eq (R := ℂ) hg₁ hg₂ (-t)
    rw [Real.fourierInv_eq_fourier_neg, neg_neg, Real.fourierInv_eq_fourier_neg, neg_neg,
      Real.fourierInv_eq_fourier_neg, neg_neg, fourier_indicator_one_eq_fourierMeasure hΩ,
      fourier_indicator_one_eq_fourierMeasure hΩ.neg, fourierMeasure_restrict_neg hΩ,
      fourierMeasure_neg, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hinv
    rw [congrFun (Real.fourier_const_smul (c : ℂ) h) t, Pi.smul_apply, smul_eq_mul, hinv,
      ← Complex.ofReal_mul, ← spectralKernel_apply]
  have hFH_int : Integrable (𝓕 H) volume :=
    hFH_eq ▸ Complex.ofRealCLM.integrable_comp (integrable_spectralKernel hΩ hfin)
  have hinv := congrFun (hH_cont.fourierInv_fourier_eq hH_int hFH_int) (-x)
  rw [Real.fourierInv_eq_fourier_neg, neg_neg, hFH_eq] at hinv
  rw [hinv]; dsimp only [H, Pi.smul_apply, smul_eq_mul, c]; rw [hh_eq (-x)]
  have htr : x +ᵥ (Ω ∩ ((-x) +ᵥ Ω)) = Ω ∩ (x +ᵥ Ω) := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by simpa [add_assoc] using h2, by simpa [add_comm] using h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by simpa [add_comm] using h2, by simpa [add_assoc] using h1⟩⟩
  simp [Measure.real_def, ← htr, measure_vadd]

/-- Measure Fourier transform of `volume.withDensity (ENNReal.ofReal ∘ spectralKernel Ω)`. -/
theorem fourierMeasure_withDensity_spectralKernel {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hfin : volume Ω < ⊤) (x : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure (volume.withDensity fun t ↦ ENNReal.ofReal (spectralKernel Ω t)) x =
      (((volume.real Ω)⁻¹ ^ 2 * volume.real (Ω ∩ (x +ᵥ Ω)) : ℝ) : ℂ) := by
  rw [fourierMeasure_def, integral_withDensity_eq_integral_toReal_smul
    ((continuous_spectralKernel hfin).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← fourier_spectralKernel hΩ hfin x, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_); dsimp only
  rw [ENNReal.toReal_ofReal (spectralKernel_nonneg Ω t), Complex.real_smul, smul_eq_mul, mul_comm,
    expChar_def, real_inner_comm x t]; congr 2; push_cast; ring

end SpectralKernel

/-! ### 2. Spectral kernel convolution criterion and geometry of spectra -/

section SpectraCharacterization
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

private lemma continuous_expCharLp (μ : Measure Euc) [IsProbabilityMeasure μ] :
    Continuous (expCharLp μ) := by
  rw [continuous_iff_continuousAt]; intro ξ₀; rw [Metric.continuousAt_iff]; intro ε hε
  have hcont_re : Continuous fun ξ ↦ (fourierMeasure μ (ξ - ξ₀)).re :=
    Complex.continuous_re.comp ((continuous_fourierMeasure μ).comp (continuous_sub_right ξ₀))
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_re.continuousAt (ε ^ 2 / 2)
    (by positivity)
  refine ⟨δ, hδ, fun ξ hξ ↦ ?_⟩
  have hre := hball hξ; rw [show (fourierMeasure μ (ξ₀ - ξ₀)).re = 1 by simp, Real.dist_eq] at hre
  have hsq : dist (expCharLp μ ξ) (expCharLp μ ξ₀) ^ 2 < ε ^ 2 := by
    rw [dist_comm, dist_eq_norm, @norm_sub_sq ℂ, norm_expCharLp_eq_one, norm_expCharLp_eq_one,
      inner_expCharLp, RCLike.re_to_complex]; linarith [(abs_lt.mp hre).1]
  nlinarith [dist_nonneg (x := expCharLp μ ξ) (y := expCharLp μ ξ₀)]

private lemma norm_orthonormal_proj_finset_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : Type*} {v : ι → E} (hv : Orthonormal ℂ v)
    (s : Finset ι) (u : E) : ‖∑ i ∈ s, ⟪v i, u⟫_ℂ • v i‖ ^ 2 = ∑ i ∈ s, ‖⟪v i, u⟫_ℂ‖ ^ 2 := by
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ E, sum_inner]
  simp_rw [inner_smul_left, inner_sum, inner_smul_right, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hv.2 hji.symm, mul_zero])
    (fun hi' ↦ absurd hi hi'),
    show (⟪v i, v i⟫_ℂ) = 1 by rw [inner_self_eq_norm_sq_to_K, hv.1 i]; norm_num,
    mul_one, RCLike.conj_mul]; norm_cast

private lemma isUniformlyDiscrete_of_ker_zero {Ω Λ : Set Euc} (hpos : 0 < volume Ω)
    (hfin : volume Ω < ⊤) (hker : ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → spectralKernel Ω (l₁ - l₂) = 0) :
    IsUniformlyDiscrete Λ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    (isClosed_fourierIndicatorZeroSet hfin).isOpen_compl 0
    (zero_notMem_fourierIndicatorZeroSet hpos hfin)
  refine isUniformlyDiscrete_iff.mpr ⟨δ, hδ, fun l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have h0 := hker l₁ hl₁ l₂ hl₂ hne
  have hvr : (volume.real Ω)⁻¹ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (inv_ne_zero (ENNReal.toReal_pos hpos.ne' hfin.ne).ne')
  rw [spectralKernel_apply, mul_eq_zero] at h0
  exact hball (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (h0.resolve_left hvr)))

/-- If `Λ` is a Lebesgue spectrum of `Ω`, then `spectralKernel Ω (x - ·)` is `countingOn Λ`-
integrable and `(spectralKernel Ω ∗ countingOn Λ)(x) = 1` for every `x ∈ ℝ^d`. -/
theorem conv_spectralKernel_eq_one_of_hasLebesgueSpectrum
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} (h : HasLebesgueSpectrum Ω Λ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ spectralKernel Ω (x - y)) (countingOn Λ) ∧
      ∫ y, spectralKernel Ω (x - y) ∂countingOn Λ = 1 := by
  obtain ⟨_, _, _, hsp⟩ := hasLebesgueSpectrum_iff_isSpectralPair.mp h
  let μ := (volume Ω)⁻¹ • volume.restrict Ω
  have : IsProbabilityMeasure μ := hsp.isProbabilityMeasure
  have hcnt : Λ.Countable := hsp.countable
  have hsum1 := (isSpectralPair_iff_spectralSum_eq_one μ Λ).mp hsp (-x)
  have hker (y : Euc) : spectralKernel Ω (x - y) = ‖fourierMeasure μ (-x + y)‖ ^ 2 := by
    rw [← spectralKernel_neg, show -(x - y) = -x + y by abel,
      spectralKernel_eq_norm_fourierMeasure_normalized_sq]
  have hint : Integrable (fun y ↦ spectralKernel Ω (x - y)) (countingOn Λ) :=
    (integrable_countingOn_iff hcnt).mpr ((summable_of_spectralSum_eq_one hsum1).congr fun _ ↦ by
      rw [Real.norm_of_nonneg (spectralKernel_nonneg Ω _), hker])
  exact ⟨hint, by rw [integral_countingOn hcnt hint]; simp_rw [hker]; rwa [← spectralSum_def]⟩

/-- Characterization of Lebesgue spectra for finite-volume measurable sets: `Λ` is a spectrum of
`Ω` if and only if `(spectralKernel Ω ∗ countingOn Λ)(x) = 1` almost everywhere on `ℝ^d`. -/
theorem hasLebesgueSpectrum_iff_conv_spectralKernel_ae_eq_one_of_volume_lt_top
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hfin : volume Ω < ⊤) :
    HasLebesgueSpectrum Ω Λ ↔
      (fun x ↦ ∫ y, spectralKernel Ω (x - y) ∂countingOn Λ) =ᵐ[volume] fun _ ↦ (1 : ℝ) := by
  refine ⟨fun h ↦ Filter.Eventually.of_forall fun x ↦
    (conv_spectralKernel_eq_one_of_hasLebesgueSpectrum h x).2, fun hae ↦ ?_⟩
  have hpos : 0 < volume Ω := by
    by_contra hnp; obtain ⟨x, hx⟩ := hae.exists
    simp [spectralKernel_apply, Measure.real_def, nonpos_iff_eq_zero.mp (not_lt.mp hnp)] at hx
  let μ := (volume Ω)⁻¹ • volume.restrict Ω
  have : IsProbabilityMeasure μ := isProbabilityMeasure_normalized_restrict hpos hfin
  have hker_orth : ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → spectralKernel Ω (l₂ - l₁) = 0 := by
    intro l₁ hl₁ l₂ hl₂ hne; by_contra hne0
    have hc : 0 < spectralKernel Ω (l₂ - l₁) :=
      lt_of_le_of_ne (spectralKernel_nonneg Ω _) (Ne.symm hne0)
    let φ : Euc → ℝ := fun z ↦ spectralKernel Ω (z - l₁) + spectralKernel Ω (z - l₂)
    have hU_open : IsOpen {z | 1 < φ z} := isOpen_lt continuous_const
      (((continuous_spectralKernel hfin).comp (continuous_sub_right l₁)).add
        ((continuous_spectralKernel hfin).comp (continuous_sub_right l₂)))
    have hl₂U : l₂ ∈ {z | 1 < φ z} := by
      change 1 < spectralKernel Ω (l₂ - l₁) + spectralKernel Ω (l₂ - l₂)
      rw [sub_self, spectralKernel_zero hpos hfin]; linarith
    have hU_pos : 0 < volume {z | 1 < φ z} := hU_open.measure_pos volume ⟨l₂, hl₂U⟩
    have hne_z : ({z | 1 < φ z} ∩
        {z | ∫ y, spectralKernel Ω (z - y) ∂countingOn Λ = 1}).Nonempty := by
      by_contra hemp; apply hU_pos.ne'
      refine measure_mono_null ?_ (ae_iff.mp hae); intro z hz h1; exact hemp ⟨z, hz, h1⟩
    obtain ⟨z, hzU, hz1⟩ := hne_z
    change 1 < φ z at hzU; dsimp only [φ] at hzU
    change ∫ y, spectralKernel Ω (z - y) ∂countingOn Λ = 1 at hz1
    have hint_z : Integrable (fun y ↦ spectralKernel Ω (z - y)) (countingOn Λ) := by
      by_contra hni; rw [integral_undef hni] at hz1; norm_num at hz1
    have hle_meas : Measure.dirac l₁ + Measure.dirac l₂ ≤ countingOn Λ := by
      rw [← countingOn_singleton l₁, ← countingOn_singleton l₂, ← countingOn_union_disjoint
        (Set.disjoint_singleton.mpr hne) (measurableSet_singleton l₂)]
      exact Measure.restrict_mono (Set.union_subset (Set.singleton_subset_iff.mpr hl₁)
        (Set.singleton_subset_iff.mpr hl₂)) le_rfl
    have hle1 := integral_mono_measure hle_meas
      (Filter.Eventually.of_forall fun _ ↦ spectralKernel_nonneg Ω _) hint_z
    rw [hz1, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac] at hle1; linarith
  have horth : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1) := by
    rw [orthonormal_expCharLp_iff]; intro l₁ hl₁ l₂ hl₂ hne
    have h0 := hker_orth l₁ hl₁ l₂ hl₂ hne
    rw [spectralKernel_eq_norm_fourierMeasure_normalized_sq] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hcnt : Λ.Countable := countable_of_isUniformlyDiscrete
    (isUniformlyDiscrete_of_ker_zero hpos hfin fun l₁ hl₁ l₂ hl₂ hne ↦
      hker_orth l₂ hl₂ l₁ hl₁ (Ne.symm hne))
  rw [hasLebesgueSpectrum_iff_isSpectralPair]
  refine ⟨hΩ, hpos, hfin, (isSpectralPair_iff_spectralSum_eq_one μ Λ).mpr fun ξ ↦
    le_antisymm (spectralSum_le_one_of_orthonormal horth ξ) ?_⟩
  by_contra hlt; push Not at hlt
  let ε : ℝ := min (1 / 8) ((1 - spectralSum μ Λ ξ) / 5)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  obtain ⟨δ, hδ, hcont_δ⟩ := Metric.continuousAt_iff.mp
    ((continuous_expCharLp μ).continuousAt (x := -ξ)) ε hε_pos
  have hpos_δ : 0 < volume (Metric.ball (-ξ) δ) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hδ)
  have hx₀_ne : (Metric.ball (-ξ) δ ∩
      {x | ∫ y, spectralKernel Ω (x - y) ∂countingOn Λ = 1}).Nonempty := by
    by_contra hemp; apply hpos_δ.ne'
    refine measure_mono_null ?_ (ae_iff.mp hae); intro x hx h1; exact hemp ⟨x, hx, h1⟩
  obtain ⟨x₀, hx₀_ball, hx₀_one⟩ := hx₀_ne
  change ∫ y, spectralKernel Ω (x₀ - y) ∂countingOn Λ = 1 at hx₀_one
  have hint_x₀ : Integrable (fun y ↦ spectralKernel Ω (x₀ - y)) (countingOn Λ) := by
    by_contra hni; rw [integral_undef hni] at hx₀_one; norm_num at hx₀_one
  let v : Λ → Lp ℂ 2 μ := fun l ↦ expCharLp μ l.1
  let u₀ : Lp ℂ 2 μ := expCharLp μ x₀; let u : Lp ℂ 2 μ := expCharLp μ (-ξ)
  have hdist_u : ‖u₀ - u‖ < ε := by simpa [u₀, u, dist_eq_norm] using hcont_δ hx₀_ball
  have hhas_u₀ : HasSum (fun l : Λ ↦ ‖⟪v l, u₀⟫_ℂ‖ ^ 2) 1 := by
    have hker_eq : (fun l : Λ ↦ ‖⟪v l, u₀⟫_ℂ‖ ^ 2) = fun l : Λ ↦ spectralKernel Ω (x₀ - l.1) := by
      ext l; dsimp only [v, u₀]
      rw [inner_expCharLp, ← spectralKernel_eq_norm_fourierMeasure_normalized_sq]
    rw [hker_eq, show (1 : ℝ) = ∑' l : Λ, spectralKernel Ω (x₀ - l.1) by
      rw [← integral_countingOn hcnt hint_x₀, hx₀_one]]
    exact (((integrable_countingOn_iff hcnt).mp hint_x₀).congr fun _ ↦
      Real.norm_of_nonneg (spectralKernel_nonneg Ω _)).hasSum
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hhas_u₀ ε hε_pos
  have hs_ge : 1 - ε < ∑ l ∈ s, ‖⟪v l, u₀⟫_ℂ‖ ^ 2 := by
    have h1 := hs s le_rfl; rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1]
  let P : Lp ℂ 2 μ → Lp ℂ 2 μ := fun w ↦ ∑ l ∈ s, ⟪v l, w⟫_ℂ • v l
  have hP_norm_le (w : Lp ℂ 2 μ) : ‖P w‖ ≤ ‖w‖ := by
    have hsq : ‖P w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [norm_orthonormal_proj_finset_sq horth s w]; exact horth.sum_inner_products_le w
    nlinarith [norm_nonneg (P w), norm_nonneg w]
  have hPu₀_le1 : ‖P u₀‖ ≤ 1 := (hP_norm_le u₀).trans_eq (norm_expCharLp_eq_one μ x₀)
  have hPu₀_gt : 1 - ε < ‖P u₀‖ := by
    have hsq : ‖P u₀‖ ^ 2 ≤ ‖P u₀‖ := by nlinarith [norm_nonneg (P u₀)]
    rw [norm_orthonormal_proj_finset_sq horth s u₀] at hsq; linarith
  have hPu_gt : 1 - 2 * ε < ‖P u‖ := by
    have hP_sub : P u₀ - P u = P (u₀ - u) := by
      dsimp only [P]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← sub_smul, inner_sub_right]
    linarith [hP_sub ▸ norm_sub_norm_le (P u₀) (P u), hP_norm_le (u₀ - u)]
  have hPu_sq_le : ‖P u‖ ^ 2 ≤ spectralSum μ Λ ξ := by
    rw [norm_orthonormal_proj_finset_sq horth s u, show ∑ l ∈ s, ‖⟪v l, u⟫_ℂ‖ ^ 2 =
        ∑ l ∈ s, ‖fourierMeasure μ (ξ + l.1)‖ ^ 2 from Finset.sum_congr rfl fun l _ ↦ by
      dsimp only [v, u]; rw [inner_expCharLp, show -ξ - l.1 = -(ξ + l.1) by abel,
        fourierMeasure_neg, norm_star], spectralSum_def]
    exact (summable_norm_fourierMeasure_sq_of_orthonormal horth ξ).sum_le_tsum s
      fun _ _ ↦ sq_nonneg _
  have hε_le : ε ≤ 1 / 8 := min_le_left _ _
  have hε_bd : 5 * ε ≤ 1 - spectralSum μ Λ ξ := by
    linarith [min_le_right (1 / 8) ((1 - spectralSum μ Λ ξ) / 5)]
  have hsq_lt : (1 - 2 * ε) ^ 2 < ‖P u‖ ^ 2 := by nlinarith
  nlinarith [sq_nonneg ε]

/-- Convolution characterization of Lebesgue spectra for bounded measurable sets: `Λ` is a
spectrum of `Ω` if and only if `(spectralKernel Ω ∗ countingOn Λ)(x) = 1` almost everywhere. -/
theorem hasLebesgueSpectrum_iff_conv_spectralKernel_ae_eq_one
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω) :
    HasLebesgueSpectrum Ω Λ ↔
      (fun x ↦ ∫ y, spectralKernel Ω (x - y) ∂countingOn Λ) =ᵐ[volume] fun _ ↦ (1 : ℝ) :=
  hasLebesgueSpectrum_iff_conv_spectralKernel_ae_eq_one_of_volume_lt_top hΩ hbdd.measure_lt_top

/-- Every Lebesgue spectrum `Λ` of a finite-volume set `Ω` is uniformly discrete. -/
theorem isUniformlyDiscrete_of_hasLebesgueSpectrum
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} (h : HasLebesgueSpectrum Ω Λ) :
    IsUniformlyDiscrete Λ := by
  obtain ⟨_, hpos, hfin, hsp⟩ := hasLebesgueSpectrum_iff_isSpectralPair.mp h
  let μ := (volume Ω)⁻¹ • volume.restrict Ω
  have : IsProbabilityMeasure μ := hsp.isProbabilityMeasure
  refine isUniformlyDiscrete_of_ker_zero hpos hfin fun l₁ hl₁ l₂ hl₂ hne ↦ ?_
  have hfm0 := (orthonormal_expCharLp_iff (μ := μ) (Λ := Λ)).mp hsp.orthonormal l₂ hl₂ l₁ hl₁
    (Ne.symm hne)
  rw [spectralKernel_eq_norm_fourierMeasure_normalized_sq, hfm0, norm_zero, sq, mul_zero]

/-- Every Lebesgue spectrum `Λ` of a finite-volume measurable set `Ω` is relatively dense. -/
theorem isRelativelyDense_of_hasLebesgueSpectrum
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} (h : HasLebesgueSpectrum Ω Λ) :
    IsBallRelativelyDense Λ := by
  have hUD := isUniformlyDiscrete_of_hasLebesgueSpectrum h
  have hcnt := countable_of_isUniformlyDiscrete hUD; let : Countable Λ := hcnt.to_subtype
  obtain ⟨C, hC⟩ := isTranslationBounded_iff.mp
    (isTranslationBounded_countingOn_of_isUniformlyDiscrete hUD)
  let B₁ := Metric.ball (0 : Euc) 1
  have hB₁_pos : 0 < volume B₁ :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  let fₑ : Euc → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (spectralKernel Ω z)
  have hfₑ_meas : Measurable fₑ :=
    (continuous_spectralKernel h.volume_lt_top).measurable.ennreal_ofReal
  have hfₑ_int : ∫⁻ z, fₑ z ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_spectralKernel h.measurableSet h.volume_lt_top)
      (Filter.Eventually.of_forall fun _ ↦ spectralKernel_nonneg Ω _)]
    exact ENNReal.ofReal_ne_top
  have h0 : Tendsto (fun n : ℕ ↦ ∫⁻ z, (Metric.ball (0 : Euc) (n : ℝ))ᶜ.indicator fₑ z)
      atTop (𝓝 0) := by
    simpa using tendsto_lintegral_filter_of_dominated_convergence
      (F := fun n : ℕ ↦ (Metric.ball (0 : Euc) (n : ℝ))ᶜ.indicator fₑ) (f := 0) fₑ
      (Filter.Eventually.of_forall fun _ ↦ hfₑ_meas.indicator measurableSet_ball.compl)
      (Filter.Eventually.of_forall fun _ ↦
        Filter.Eventually.of_forall fun z ↦ Set.indicator_le_self _ _ z) hfₑ_int
      (Filter.Eventually.of_forall fun z ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_gt_atTop (Nat.ceil ‖z‖)] with n hn
        exact (Set.indicator_of_notMem (by
          simp [Metric.mem_ball, (Nat.le_ceil ‖z‖).trans_lt (Nat.cast_lt.mpr hn)]) fₑ).symm)
  have htail_lim : Tendsto (fun n : ℕ ↦ (C : ℝ≥0∞) *
      ∫⁻ z, (Metric.ball (0 : Euc) (n : ℝ))ᶜ.indicator fₑ z) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.coe_ne_top)
  obtain ⟨N, hN⟩ := ((tendsto_order.mp htail_lim).2 (volume B₁) hB₁_pos).exists
  refine isBallRelativelyDense_iff.mpr ⟨(N : ℝ) + 1, by positivity, fun x₀ ↦ ?_⟩
  by_contra hemp; have hemp' := Set.not_nonempty_iff_eq_empty.mp hemp
  have hvol_eq : volume B₁ = ∑' l : Λ, ∫⁻ z, (Metric.ball (x₀ - l.1) 1).indicator fₑ z := by
    calc volume B₁ = volume (Metric.ball x₀ 1) := (volume.addHaar_ball_center x₀ 1).symm
      _ = ∫⁻ x in Metric.ball x₀ 1, (∫⁻ y, fₑ (x - y) ∂countingOn Λ) ∂volume := by
            rw [← setLIntegral_one]; refine setLIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
            obtain ⟨hint_x, h1⟩ := conv_spectralKernel_eq_one_of_hasLebesgueSpectrum h x
            rw [← ofReal_integral_eq_lintegral_ofReal hint_x
              (Filter.Eventually.of_forall fun _ ↦ spectralKernel_nonneg Ω _), h1,
              ENNReal.ofReal_one]
      _ = ∑' l : Λ, ∫⁻ x in Metric.ball x₀ 1, fₑ (x - l.1) ∂volume := by
            simp_rw [lintegral_countingOn hcnt]
            exact lintegral_tsum fun _ ↦
              (hfₑ_meas.comp (measurable_id.sub measurable_const)).aemeasurable
      _ = ∑' l : Λ, ∫⁻ z, (Metric.ball (x₀ - l.1) 1).indicator fₑ z := by
            refine tsum_congr fun l ↦ ?_
            rw [← lintegral_indicator measurableSet_ball,
              ← lintegral_add_right_eq_self (fun z ↦ (Metric.ball (x₀ - l.1) 1).indicator fₑ z)
                (-l.1)]
            refine lintegral_congr fun x ↦ ?_
            have hmem : x ∈ Metric.ball x₀ 1 ↔ x - l.1 ∈ Metric.ball (x₀ - l.1) 1 := by
              simp only [Metric.mem_ball, dist_eq_norm]
              rw [show x - l.1 - (x₀ - l.1) = x - x₀ by abel]
            rw [← sub_eq_add_neg]; by_cases hx : x ∈ Metric.ball x₀ 1 <;>
              simp [hx, hmem.mp, mt hmem.mpr]
  have hsum_le : (∑' l : Λ, ∫⁻ z, (Metric.ball (x₀ - l.1) 1).indicator fₑ z) ≤
      (C : ℝ≥0∞) * ∫⁻ z, (Metric.ball (0 : Euc) (N : ℝ))ᶜ.indicator fₑ z := by
    rw [← lintegral_tsum fun _ ↦ (hfₑ_meas.indicator measurableSet_ball).aemeasurable,
      ← lintegral_const_mul _ (hfₑ_meas.indicator measurableSet_ball.compl)]
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : z ∈ (Metric.ball (0 : Euc) (N : ℝ))ᶜ
    · rw [Set.indicator_of_mem hz]
      have hfactor : (∑' l : Λ, (Metric.ball (x₀ - l.1) 1).indicator fₑ z) =
          (∑' l : Λ, (Metric.ball (x₀ - z) 1).indicator (1 : Euc → ℝ≥0∞) l.1) * fₑ z := by
        rw [← ENNReal.tsum_mul_right]; refine tsum_congr fun l ↦ ?_
        have hmem : z ∈ Metric.ball (x₀ - l.1) 1 ↔ l.1 ∈ Metric.ball (x₀ - z) 1 := by
          simp only [Metric.mem_ball, dist_eq_norm]
          rw [← norm_neg (z - (x₀ - l.1)), show -(z - (x₀ - l.1)) = x₀ - z - l.1 by abel,
            norm_sub_rev]
        by_cases hzl : z ∈ Metric.ball (x₀ - l.1) 1 <;> simp [hzl, hmem.mp, mt hmem.mpr]
      rw [hfactor, ← lintegral_countingOn hcnt, lintegral_indicator_one measurableSet_ball]
      gcongr; exact hC (x₀ - z)
    · rw [Set.indicator_of_notMem hz, mul_zero]
      have hz_lt : ‖z‖ < N := by simpa [Metric.mem_ball] using not_not.mp hz
      have hzero : ∀ l : Λ, (Metric.ball (x₀ - l.1) 1).indicator fₑ z = 0 := fun l ↦
        Set.indicator_of_notMem (f := fₑ) fun hzl ↦ by
          have h1 : ‖z - (x₀ - l.1)‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hzl
          have hl_lt : dist l.1 x₀ < (N : ℝ) + 1 := by
            rw [dist_eq_norm, show l.1 - x₀ = (z - (x₀ - l.1)) - z by abel]
            exact (norm_sub_le _ _).trans_lt (by linarith)
          exact Set.eq_empty_iff_forall_notMem.mp hemp' l.1 ⟨l.2, hl_lt⟩
      simp [hzero]
  exact lt_irrefl (volume B₁) ((hvol_eq.trans_le hsum_le).trans_lt hN)

end SpectraCharacterization

/-! ### 3. Indicator convolution, weak and proper tilings, and Section 2.4 lemmas -/

section IndicatorConvAPI

/-- Convolution $(\mathbf{1}_A * \mu)(x) = \int \mathbf{1}_A(x - y)\,\mathrm{d}\mu(y)$ of the
indicator function of a set `A` with a measure `μ`. -/
def indicatorConv {E : Type*} [AddGroup E] [MeasurableSpace E]
    (A : Set E) (μ : Measure E) (x : E) : ℝ := ∫ y, A.indicator (fun _ ↦ (1 : ℝ)) (x - y) ∂μ
theorem indicatorConv_def {E : Type*} [AddGroup E] [MeasurableSpace E]
    (A : Set E) (μ : Measure E) :
    indicatorConv A μ = fun x ↦ ∫ y, A.indicator (fun _ ↦ (1 : ℝ)) (x - y) ∂μ := by
  unfold indicatorConv; rfl
@[simp, grind =] theorem indicatorConv_apply {E : Type*} [AddGroup E] [MeasurableSpace E]
    (A : Set E) (μ : Measure E) (x : E) :
    indicatorConv A μ x = ∫ y, A.indicator (fun _ ↦ (1 : ℝ)) (x - y) ∂μ := by
  unfold indicatorConv; rfl
/-- Pointwise nonnegativity of `indicatorConv`. -/
theorem indicatorConv_nonneg {E : Type*} [AddGroup E] [MeasurableSpace E]
    (A : Set E) (μ : Measure E) (x : E) : 0 ≤ indicatorConv A μ x :=
  integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- For any finite measure `μ`, `indicatorConv A μ x ≤ μ.real Set.univ`. -/
theorem indicatorConv_le_measureReal_univ {E : Type*} [AddGroup E] [MeasurableSpace E]
    (A : Set E) (μ : Measure E) [IsFiniteMeasure μ] (x : E) :
    indicatorConv A μ x ≤ μ.real Set.univ := by
  rw [indicatorConv_apply]
  by_cases hint : Integrable (fun y ↦ A.indicator (fun _ ↦ (1 : ℝ)) (x - y)) μ
  · refine (integral_mono hint (integrable_const 1) fun y ↦ ?_).trans_eq (by simp)
    by_cases h : x - y ∈ A <;> simp [h]
  · rw [integral_undef hint]; exact measureReal_nonneg

/-- Translation covariance of `indicatorConv` under `(τ +ᵥ A)` and `μ.map (· - τ)`. -/
theorem indicatorConv_vadd_map_sub {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableNeg E] {A : Set E} (hA : MeasurableSet A) (τ : E)
    (μ : Measure E) (x : E) : indicatorConv (τ +ᵥ A) (μ.map (· - τ)) x = indicatorConv A μ x := by
  have hvadd : MeasurableSet (τ +ᵥ A) := by
    rw [show τ +ᵥ A = (fun z : E ↦ z - τ) ⁻¹' A by
      ext z; simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]]
    exact hA.preimage (measurable_sub_const τ)
  have hm : Measurable fun y : E ↦ (τ +ᵥ A).indicator (fun _ ↦ (1 : ℝ)) (x - y) :=
    (measurable_const.indicator hvadd).comp (measurable_const.sub measurable_id)
  rw [indicatorConv_apply, indicatorConv_apply,
    integral_map (measurable_sub_const τ).aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
  have hmem : x - (y - τ) ∈ τ +ᵥ A ↔ x - y ∈ A := by
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    rw [show -τ + (x - (y - τ)) = x - y by abel]
  by_cases h : x - y ∈ A <;> simp [h, hmem.mpr, mt hmem.mp]

section ProperNormedGroup
variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Integrability of `y ↦ A.indicator 1 (x - y)` against a locally finite Borel measure. -/
theorem integrable_indicator_sub {A : Set E} (hA : MeasurableSet A) (hbdd : Bornology.IsBounded A)
    (μ : Measure E) [IsLocallyFiniteMeasure μ] (x : E) :
    Integrable (fun y ↦ A.indicator (fun _ ↦ (1 : ℝ)) (x - y)) μ := by
  let s : Set E := (fun y ↦ x - y) ⁻¹' A
  rw [show (fun y ↦ A.indicator (fun _ ↦ (1 : ℝ)) (x - y)) = s.indicator (1 : E → ℝ) by
    ext y; by_cases hy : x - y ∈ A <;> simp [s, hy]]
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E)
  have hs_bdd : Bornology.IsBounded s :=
    (Metric.isBounded_closedBall (x := x) (r := R)).subset fun _ hy ↦ by
      simpa [s, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hR hy
  exact (integrableOn_const hs_bdd.measure_lt_top.ne).integrable_indicator
    (hA.preimage (measurable_const.sub measurable_id))

/-- For measurable `A`, `indicatorConv A μ x` equals `μ.real ((fun y ↦ x - y) ⁻¹' A)`. -/
theorem indicatorConv_eq_measureReal {A : Set E} (hA : MeasurableSet A) (μ : Measure E) (x : E) :
    indicatorConv A μ x = μ.real ((fun y ↦ x - y) ⁻¹' A) := by
  let s : Set E := (fun y ↦ x - y) ⁻¹' A
  have hs : MeasurableSet s := hA.preimage (measurable_const.sub measurable_id)
  rw [indicatorConv_apply, show (fun y ↦ A.indicator (fun _ ↦ (1 : ℝ)) (x - y)) =
      fun y ↦ s.indicator (1 : E → ℝ) y by ext y; by_cases hy : x - y ∈ A <;> simp [s, hy],
    integral_indicator_one hs]

/-- Additivity of `indicatorConv` in the measure argument. -/
theorem indicatorConv_add_measure {A : Set E} (hA : MeasurableSet A)
    (hbdd : Bornology.IsBounded A) (μ ν : Measure E) [IsLocallyFiniteMeasure μ]
    [IsLocallyFiniteMeasure ν] (x : E) :
    indicatorConv A (μ + ν) x = indicatorConv A μ x + indicatorConv A ν x := by
  rw [indicatorConv_apply, indicatorConv_apply, indicatorConv_apply]
  exact integral_add_measure (integrable_indicator_sub hA hbdd μ x)
    (integrable_indicator_sub hA hbdd ν x)

/-- Monotonicity of `indicatorConv` in the set argument. -/
theorem indicatorConv_mono_set {A B : Set E} (hAB : A ⊆ B) (hB : MeasurableSet B)
    (hbdd : Bornology.IsBounded B) (μ : Measure E) [IsLocallyFiniteMeasure μ] (x : E) :
    indicatorConv A μ x ≤ indicatorConv B μ x := by
  by_cases hint : Integrable (fun y ↦ A.indicator (fun _ ↦ (1 : ℝ)) (x - y)) μ
  · rw [indicatorConv_apply, indicatorConv_apply]
    exact integral_mono hint (integrable_indicator_sub hB hbdd μ x) fun y ↦
      Set.indicator_le_indicator_of_subset hAB (fun _ ↦ zero_le_one) (x - y)
  · rw [indicatorConv_apply, integral_undef hint]; exact indicatorConv_nonneg B μ x

/-- Monotonicity of `indicatorConv` in the measure argument. -/
theorem indicatorConv_mono_measure {A : Set E} (hA : MeasurableSet A)
    (hbdd : Bornology.IsBounded A) {μ ν : Measure E} [IsLocallyFiniteMeasure ν] (hle : μ ≤ ν)
    (x : E) : indicatorConv A μ x ≤ indicatorConv A ν x := by
  rw [indicatorConv_apply, indicatorConv_apply]
  exact integral_mono_measure hle
    (Filter.Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (integrable_indicator_sub hA hbdd ν x)

/-- Symmetric-difference stability bound for `indicatorConv`. -/
theorem indicatorConv_sub_le_symmDiff {A B : Set E} (hA : MeasurableSet A)
    (hA_bdd : Bornology.IsBounded A) (hB : MeasurableSet B) (hB_bdd : Bornology.IsBounded B)
    (μ : Measure E) [IsLocallyFiniteMeasure μ] (x : E) :
    |indicatorConv A μ x - indicatorConv B μ x| ≤ indicatorConv (symmDiff A B) μ x := by
  rw [indicatorConv_apply, indicatorConv_apply, indicatorConv_apply,
    ← integral_sub (integrable_indicator_sub hA hA_bdd μ x)
      (integrable_indicator_sub hB hB_bdd μ x), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
  dsimp only [Real.norm_eq_abs]
  by_cases hyA : x - y ∈ A <;> by_cases hyB : x - y ∈ B <;> simp [Set.mem_symmDiff, hyA, hyB]

/-- Strong measurability of `indicatorConv A μ` for measurable `A` and locally finite `μ`. -/
theorem stronglyMeasurable_indicatorConv {A : Set E} (hA : MeasurableSet A) (μ : Measure E)
    [IsLocallyFiniteMeasure μ] : StronglyMeasurable (indicatorConv A μ) := by
  have : SigmaFinite μ := inferInstance
  rw [indicatorConv_def]
  exact (((measurable_const.indicator hA).comp
    (measurable_fst.sub measurable_snd)).stronglyMeasurable).integral_prod_right'

end ProperNormedGroup

section HaarTonelli
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Tonelli identity for `indicatorConv`: integrating `indicatorConv A μ` over a measurable set
`S` equals $\int m((t + A) \cap S)\,\mathrm{d}\mu(t)$. -/
theorem setLIntegral_indicatorConv {A S : Set E} (hA : MeasurableSet A)
    (hbdd : Bornology.IsBounded A) (hS : MeasurableSet S) (μ : Measure E)
    [IsLocallyFiniteMeasure μ] :
    ∫⁻ x in S, ENNReal.ofReal (indicatorConv A μ x) ∂volume =
      ∫⁻ t, volume ((t +ᵥ A) ∩ S) ∂μ := by
  have : SigmaFinite μ := inferInstance
  have hpt (x : E) : ENNReal.ofReal (indicatorConv A μ x) =
      ∫⁻ t, A.indicator (1 : E → ℝ≥0∞) (x - t) ∂μ := by
    rw [indicatorConv_apply,
      ofReal_integral_eq_lintegral_ofReal (integrable_indicator_sub hA hbdd μ x)
        (Filter.Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    exact lintegral_congr fun t ↦ by by_cases h : x - t ∈ A <;> simp [h]
  simp_rw [hpt]
  have hm : Measurable (Function.uncurry fun x t : E ↦ A.indicator (1 : E → ℝ≥0∞) (x - t)) :=
    (measurable_one.indicator hA).comp (measurable_fst.sub measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]; refine lintegral_congr fun t ↦ ?_
  rw [← lintegral_indicator hS, show (fun x ↦
      S.indicator (fun z ↦ A.indicator (1 : E → ℝ≥0∞) (z - t)) x) =
      ((t +ᵥ A) ∩ S).indicator (1 : E → ℝ≥0∞) by
    ext x
    have hmem : x - t ∈ A ↔ x ∈ t +ᵥ A := by
      simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
    by_cases hxS : x ∈ S <;> by_cases hxA : x - t ∈ A <;> simp [hxS, hxA, hmem.mp, mt hmem.mpr],
    lintegral_indicator_one ((hA.const_vadd t).inter hS)]

/-- Integrability of `indicatorConv A μ` against `volume` for bounded `A` and finite `μ`. -/
theorem integrable_indicatorConv {A : Set E} (hA : MeasurableSet A)
    (hbdd : Bornology.IsBounded A) (μ : Measure E) [IsFiniteMeasure μ] :
    Integrable (indicatorConv A μ) volume := by
  refine ⟨(stronglyMeasurable_indicatorConv hA μ).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (fun x ↦ ‖indicatorConv A μ x‖ₑ) =
      fun x ↦ ENNReal.ofReal (indicatorConv A μ x) by
    ext x; rw [← ofReal_norm, Real.norm_of_nonneg (indicatorConv_nonneg A μ x)],
    ← setLIntegral_univ, setLIntegral_indicatorConv hA hbdd MeasurableSet.univ μ]
  simp_rw [Set.inter_univ, measure_vadd]; rw [lintegral_const]
  exact ENNReal.mul_lt_top hbdd.measure_lt_top (measure_lt_top μ Set.univ)

/-- Total integral identity for `indicatorConv A μ` when `μ` is finite:
$\int (\mathbf{1}_A * \mu)(x)\,\mathrm{d}x = m(A)\,\mu(\mathbb{R}^d)$. -/
theorem integral_indicatorConv {A : Set E} (hA : MeasurableSet A)
    (hbdd : Bornology.IsBounded A) (μ : Measure E) [IsFiniteMeasure μ] :
    ∫ x, indicatorConv A μ x ∂volume = volume.real A * μ.real Set.univ := by
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ indicatorConv_nonneg A μ x)
      (stronglyMeasurable_indicatorConv hA μ).aestronglyMeasurable,
    ← setLIntegral_univ, setLIntegral_indicatorConv hA hbdd MeasurableSet.univ μ]
  simp_rw [Set.inter_univ, measure_vadd]
  rw [lintegral_const, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]

end HaarTonelli
end IndicatorConvAPI

section WeakAndProperTiling
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

/-- A positive Borel measure `μ` on $\mathbb{R}^d$ is a *weak tiling measure* of `S` by translates
of `Ω` if `μ` is locally finite and $\mathbf{1}_\Omega * \mu = \mathbf{1}_S$ almost everywhere. -/
def IsWeakTilingMeasure (Ω S : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsLocallyFiniteMeasure μ ∧ indicatorConv Ω μ =ᵐ[volume] S.indicator (fun _ ↦ (1 : ℝ))
theorem isWeakTilingMeasure_def (Ω S : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsWeakTilingMeasure Ω S μ =
      (IsLocallyFiniteMeasure μ ∧
        indicatorConv Ω μ =ᵐ[volume] S.indicator (fun _ ↦ (1 : ℝ))) := by
  unfold IsWeakTilingMeasure; rfl
@[simp, grind =] theorem isWeakTilingMeasure_iff {Ω S : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} : IsWeakTilingMeasure Ω S μ ↔
      IsLocallyFiniteMeasure μ ∧ indicatorConv Ω μ =ᵐ[volume] S.indicator (fun _ ↦ (1 : ℝ)) :=
  Iff.rfl
theorem IsWeakTilingMeasure.isLocallyFiniteMeasure {Ω S : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (h : IsWeakTilingMeasure Ω S μ) :
    IsLocallyFiniteMeasure μ := h.1
theorem IsWeakTilingMeasure.ae_eq {Ω S : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (h : IsWeakTilingMeasure Ω S μ) :
    indicatorConv Ω μ =ᵐ[volume] S.indicator (fun _ ↦ (1 : ℝ)) := h.2

/-- A set `S` in $\mathbb{R}^d$ *admits a weak tiling* by translates of `Ω` if there exists `μ`
satisfying `IsWeakTilingMeasure Ω S μ`. -/
def AdmitsWeakTiling (Ω S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsWeakTilingMeasure Ω S μ
theorem admitsWeakTiling_def (Ω S : Set (EuclideanSpace ℝ (Fin d))) :
    AdmitsWeakTiling Ω S = ∃ μ, IsWeakTilingMeasure Ω S μ := by unfold AdmitsWeakTiling; rfl
@[simp, grind =] theorem admitsWeakTiling_iff {Ω S : Set (EuclideanSpace ℝ (Fin d))} :
    AdmitsWeakTiling Ω S ↔ ∃ μ, IsWeakTilingMeasure Ω S μ := Iff.rfl

/-- Every bounded measurable set `Ω` of positive Lebesgue measure weakly tiles $\mathbb{R}^d$ with
respect to $m(\Omega)^{-1}\,\mathrm{d}x$. -/
theorem isWeakTilingMeasure_univ_smul_volume
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (hpos : 0 < volume Ω) (hbdd : Bornology.IsBounded Ω) :
    IsWeakTilingMeasure Ω Set.univ ((volume Ω)⁻¹ • volume) := by
  refine ⟨volume.isLocallyFiniteMeasure_smul (ENNReal.inv_ne_top.mpr hpos.ne'),
    Filter.Eventually.of_forall fun x ↦ ?_⟩
  have hvr : volume.real Ω ≠ 0 := (ENNReal.toReal_pos hpos.ne' hbdd.measure_lt_top.ne).ne'
  rw [indicatorConv_apply, Set.indicator_univ, integral_smul_measure, ENNReal.toReal_inv,
    ← Measure.real_def, smul_eq_mul, integral_sub_left_eq_self _ volume x,
    show (fun z : Euc ↦ Ω.indicator (fun _ ↦ (1 : ℝ)) z) = Ω.indicator (1 : Euc → ℝ) from rfl,
    integral_indicator_one hΩ, inv_mul_cancel₀ hvr]

/-- A measure `μ` on $\mathbb{R}^d$ is a *proper tiling measure* of `S` by translates of `Ω` if
`μ` is a weak tiling measure of the form `countingOn Λ` for some subset `Λ ⊆ ℝ^d`. -/
def IsProperTilingMeasure (Ω S : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsWeakTilingMeasure Ω S μ ∧ ∃ Λ : Set (EuclideanSpace ℝ (Fin d)), μ = countingOn Λ
theorem isProperTilingMeasure_def (Ω S : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsProperTilingMeasure Ω S μ = (IsWeakTilingMeasure Ω S μ ∧ ∃ Λ, μ = countingOn Λ) := by
  unfold IsProperTilingMeasure; rfl
@[simp, grind =] theorem isProperTilingMeasure_iff {Ω S : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsProperTilingMeasure Ω S μ ↔ IsWeakTilingMeasure Ω S μ ∧ ∃ Λ, μ = countingOn Λ := Iff.rfl

private lemma finite_inter_of_countingOn_lt_top {Λ s : Set Euc}
    (hs : MeasurableSet s) (hlt : countingOn Λ s < ⊤) : (s ∩ Λ).Finite := by
  rw [countingOn_apply hs] at hlt
  by_contra hinf; exact hlt.ne (Measure.count_apply_infinite hinf)

/-- Every proper tiling measure assigns `ℕ`-valued mass to bounded measurable sets. -/
theorem IsProperTilingMeasure.apply_mem_range_natCast
    {Ω S : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsProperTilingMeasure Ω S μ) {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) (hbdd : Bornology.IsBounded s) :
    μ s ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞) := by
  let _ := h.1.isLocallyFiniteMeasure; obtain ⟨Λ, rfl⟩ := h.2
  have hfin := finite_inter_of_countingOn_lt_top hs (hbdd.measure_lt_top (μ := countingOn Λ))
  rw [countingOn_apply_finite hfin hs]; exact ⟨hfin.toFinset.card, rfl⟩

/-- A set `S` in $\mathbb{R}^d$ *admits a proper tiling* by translates of `Ω` if there exists `μ`
satisfying `IsProperTilingMeasure Ω S μ`. -/
def AdmitsProperTiling (Ω S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsProperTilingMeasure Ω S μ
theorem admitsProperTiling_def (Ω S : Set (EuclideanSpace ℝ (Fin d))) :
    AdmitsProperTiling Ω S = ∃ μ, IsProperTilingMeasure Ω S μ := by unfold AdmitsProperTiling; rfl
@[simp, grind =] theorem admitsProperTiling_iff {Ω S : Set (EuclideanSpace ℝ (Fin d))} :
    AdmitsProperTiling Ω S ↔ ∃ μ, IsProperTilingMeasure Ω S μ := Iff.rfl

/-- Any locally finite measure `μ` on $\mathbb{R}^d$ satisfying $\mathbf{1}_\Omega * \mu \le 1$
almost everywhere for a bounded measurable set `Ω` of positive volume is translation-bounded. -/
theorem isTranslationBounded_of_indicator_conv_ae_le_one
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (hpos : 0 < volume Ω)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsLocallyFiniteMeasure μ]
    (hle : ∀ᵐ x ∂volume, indicatorConv Ω μ x ≤ 1) : IsTranslationBounded μ := by
  obtain ⟨R, _, hR_sub⟩ := hbdd.subset_ball_lt 0 0
  let s : ℝ := R + 1; let B_s := Metric.ball (0 : Euc) s
  have hbound_lt : (volume Ω)⁻¹ * volume B_s < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hpos) measure_ball_lt_top
  refine ⟨((volume Ω)⁻¹ * volume B_s).toNNReal, fun x₀ ↦ ?_⟩
  have hprod_le : volume Ω * μ (Metric.ball x₀ 1) ≤ volume B_s := by
    calc volume Ω * μ (Metric.ball x₀ 1)
        = ∫⁻ _t in Metric.ball x₀ 1, volume Ω ∂μ := by simp [mul_comm]
      _ ≤ ∫⁻ t in Metric.ball x₀ 1, volume ((t +ᵥ Ω) ∩ Metric.ball x₀ s) ∂μ :=
            setLIntegral_mono' measurableSet_ball fun t ht ↦ by
              have hsub : t +ᵥ Ω ⊆ Metric.ball x₀ s := by
                rintro _ ⟨y, hy, rfl⟩
                have hyR : ‖y‖ < R := by simpa [Metric.mem_ball] using hR_sub hy
                have htx : ‖t - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using ht
                dsimp only [vadd_eq_add]
                rw [Metric.mem_ball, dist_eq_norm, show (t + y) - x₀ = (t - x₀) + y by abel]
                exact (norm_add_le _ _).trans_lt (by dsimp [s]; linarith)
              rw [Set.inter_eq_self_of_subset_left hsub, measure_vadd]
      _ ≤ ∫⁻ t, volume ((t +ᵥ Ω) ∩ Metric.ball x₀ s) ∂μ := setLIntegral_le_lintegral _ _
      _ = ∫⁻ x in Metric.ball x₀ s, ENNReal.ofReal (indicatorConv Ω μ x) ∂volume :=
            (setLIntegral_indicatorConv hΩ hbdd measurableSet_ball μ).symm
      _ ≤ ∫⁻ _x in Metric.ball x₀ s, 1 ∂volume :=
            lintegral_mono_ae ((ae_restrict_of_ae hle).mono fun _ hx ↦ by
              simpa using ENNReal.ofReal_le_ofReal hx)
      _ = volume B_s := by rw [setLIntegral_one, volume.addHaar_ball_center x₀ s]
  calc μ (Metric.ball x₀ 1)
      = ((volume Ω)⁻¹ * volume Ω) * μ (Metric.ball x₀ 1) := by
          rw [ENNReal.inv_mul_cancel hpos.ne' hbdd.measure_lt_top.ne, one_mul]
    _ = (volume Ω)⁻¹ * (volume Ω * μ (Metric.ball x₀ 1)) := mul_assoc _ _ _
    _ ≤ (volume Ω)⁻¹ * volume B_s := by gcongr
    _ = ↑(((volume Ω)⁻¹ * volume B_s).toNNReal) := (ENNReal.coe_toNNReal hbound_lt.ne).symm

/-- If $\mathbf{1}_\Omega * \mu = 0$ almost everywhere on a measurable set `B` for bounded
measurable `Ω` and locally finite `μ`, then $m((\Omega + t) \cap B) = 0$ for every
$t \in \mathrm{supp}(\mu)$. -/
theorem volume_vadd_inter_eq_zero_of_mem_support
    {Ω B : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (hB : MeasurableSet B)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsLocallyFiniteMeasure μ]
    (hzero : ∀ᵐ x ∂(volume.restrict B), indicatorConv Ω μ x = 0)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Measure.support μ) :
    volume ((t +ᵥ Ω) ∩ B) = 0 := by
  let φ : Euc → ℝ := fun s ↦ volume.real ((s +ᵥ Ω) ∩ B)
  by_contra hne
  have hfin_s (s : Euc) : volume ((s +ᵥ Ω) ∩ B) < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt
      (by simpa [measure_vadd] using hbdd.measure_lt_top)
  have hφ_pos : 0 < φ t := ENNReal.toReal_pos hne (hfin_s t).ne
  let U : Set Euc := {s | φ t / 2 < φ s}
  have hU_open : IsOpen U :=
    isOpen_Ioi.preimage (continuous_volumeReal_vadd_inter hΩ hbdd.measure_lt_top hB)
  have hμU_pos : 0 < μ U := (Measure.mem_support_iff_forall t).mp ht U
    (hU_open.mem_nhds (by change φ t / 2 < φ t; linarith))
  have hlint_zero : ∫⁻ s, volume ((s +ᵥ Ω) ∩ B) ∂μ = 0 := by
    rw [← setLIntegral_indicatorConv hΩ hbdd hB μ]
    exact (lintegral_eq_zero_iff'
      (stronglyMeasurable_indicatorConv hΩ μ).measurable.ennreal_ofReal.aemeasurable).mpr
      (hzero.mono fun _ hx ↦ by dsimp only [Pi.zero_apply]; rw [hx, ENNReal.ofReal_zero])
  have hlint_pos : 0 < ∫⁻ s, volume ((s +ᵥ Ω) ∩ B) ∂μ := by
    calc 0 < ENNReal.ofReal (φ t / 2) * μ U :=
            ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hφ_pos)).ne' hμU_pos.ne'
      _ = ∫⁻ _s in U, ENNReal.ofReal (φ t / 2) ∂μ := by simp
      _ ≤ ∫⁻ s in U, volume ((s +ᵥ Ω) ∩ B) ∂μ :=
            setLIntegral_mono' hU_open.measurableSet fun s hs ↦ by
              rw [← ENNReal.ofReal_toReal (hfin_s s).ne]
              exact ENNReal.ofReal_le_ofReal (le_of_lt hs)
      _ ≤ ∫⁻ s, volume ((s +ᵥ Ω) ∩ B) ∂μ := setLIntegral_le_lintegral _ _
  exact hlint_pos.ne' hlint_zero

/-- If $\mathbf{1}_\Omega * \mu = 0$ almost everywhere on $S^\complement$ for bounded measurable
`Ω`, measurable `S`, and locally finite `μ`, then $m((\Omega + t) \cap S^\complement) = 0$ for
every $t \in \mathrm{supp}(\mu)$. -/
theorem volume_vadd_inter_compl_eq_zero_of_mem_support
    {Ω S : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (hS : MeasurableSet S)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsLocallyFiniteMeasure μ]
    (hzero : ∀ᵐ x ∂(volume.restrict Sᶜ), indicatorConv Ω μ x = 0)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Measure.support μ) :
    volume ((t +ᵥ Ω) ∩ Sᶜ) = 0 :=
  volume_vadd_inter_eq_zero_of_mem_support hΩ hbdd hS.compl hzero ht

/-- For any weak tiling measure `μ` of $\Omega^\complement$ by translates of a bounded measurable
set `Ω`, $\mathrm{supp}(\mu) \subseteq \Delta(\Omega)^\complement$. -/
theorem support_subset_compl_posDiffSet_of_isWeakTilingMeasure
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsWeakTilingMeasure Ω Ωᶜ μ) :
    Measure.support μ ⊆ (posDiffSet Ω)ᶜ := by
  let _ := hμ.isLocallyFiniteMeasure
  have hzero : ∀ᵐ x ∂(volume.restrict Ω), indicatorConv Ω μ x = 0 := by
    filter_upwards [ae_restrict_of_ae hμ.ae_eq, ae_restrict_mem hΩ] with x hx hxΩ
    rw [hx, Set.indicator_of_notMem (not_not.mpr hxΩ)]
  intro t ht
  rw [Set.mem_compl_iff, mem_posDiffSet_iff, not_lt, nonpos_iff_eq_zero, Set.inter_comm]
  exact volume_vadd_inter_eq_zero_of_mem_support hΩ hbdd hΩ hzero ht

/-- If $\Omega^\complement$ admits a weak tiling by translates of a bounded measurable set `Ω`,
then `0 < volume Ω`. -/
theorem volume_pos_of_admitsWeakTiling_compl
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (hw : AdmitsWeakTiling Ω Ωᶜ) : 0 < volume Ω := by
  by_contra hnp; have hv0 : volume Ω = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnp)
  obtain ⟨μ, hlf, hae⟩ := hw; let _ := hlf
  have hcompl_pos : 0 < volume Ωᶜ := by
    by_contra hc0
    have huniv : volume (Set.univ : Set Euc) = 0 :=
      Set.union_compl_self Ω ▸ measure_union_null hv0 (nonpos_iff_eq_zero.mp (not_lt.mp hc0))
    have hb_pos : 0 < volume (Metric.ball (0 : Euc) 1) :=
      Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
    exact hb_pos.ne' (measure_mono_null (Set.subset_univ _) huniv)
  have hlhs : ∫⁻ x in Ωᶜ, ENNReal.ofReal (indicatorConv Ω μ x) ∂volume = volume Ωᶜ := by
    rw [lintegral_congr_ae (by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hΩ.compl] with x hx hxc
      rw [hx, Set.indicator_of_mem hxc, ENNReal.ofReal_one]), setLIntegral_one]
  have hrhs : ∫⁻ t, volume ((t +ᵥ Ω) ∩ Ωᶜ) ∂μ = 0 := by
    have ht0 (t : Euc) : volume ((t +ᵥ Ω) ∩ Ωᶜ) = 0 :=
      measure_mono_null Set.inter_subset_left (by rw [measure_vadd, hv0])
    simp_rw [ht0]; simp
  exact hcompl_pos.ne'
    (hlhs.symm.trans ((setLIntegral_indicatorConv hΩ hbdd hΩ.compl μ).trans hrhs))

/-- For any bounded measurable set `Ω ⊆ ℝ^d`, $\Omega^\complement$ admits a proper tiling by
translates of `Ω` if and only if `Ω` tiles $\mathbb{R}^d$ by translations. -/
theorem admitsProperTiling_compl_iff_isTranslationalTile
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω) :
    AdmitsProperTiling Ω Ωᶜ ↔ IsTranslationalTile Ω := by
  constructor
  · rintro ⟨_, hweak, Λ, rfl⟩
    have hpos : 0 < volume Ω := volume_pos_of_admitsWeakTiling_compl hΩ hbdd ⟨_, hweak⟩
    let _ := hweak.isLocallyFiniteMeasure
    have h0_notMem : (0 : Euc) ∉ Λ := fun h0Λ ↦ by
      have h0_supp : (0 : Euc) ∈ Measure.support (countingOn Λ) := by
        rw [Measure.mem_support_iff_forall]; intro U hU
        obtain ⟨V, hVU, hV_open, h0V⟩ := _root_.mem_nhds_iff.mp hU
        refine lt_of_lt_of_le ?_ (measure_mono hVU)
        rw [countingOn_apply hV_open.measurableSet, pos_iff_ne_zero]
        exact fun h0c ↦ Set.eq_empty_iff_forall_notMem.mp
          (Measure.count_eq_zero_iff.mp h0c) 0 ⟨h0V, h0Λ⟩
      exact support_subset_compl_posDiffSet_of_isWeakTilingMeasure hΩ hbdd hweak h0_supp
        (zero_mem_posDiffSet hpos)
    let T : Set Euc := Λ ∪ {0}
    have hT_eq : countingOn T = countingOn Λ + Measure.dirac 0 := by
      rw [countingOn_union_disjoint (Set.disjoint_singleton_right.mpr h0_notMem)
        (measurableSet_singleton 0), countingOn_singleton]
    have : IsLocallyFiniteMeasure (countingOn T) := ⟨fun x ↦ by
      obtain ⟨U, hU, hlt⟩ := (countingOn Λ).finiteAt_nhds x
      exact ⟨U, hU, by
        rw [hT_eq, add_apply]
        exact ENNReal.add_lt_top.mpr ⟨hlt, measure_lt_top (Measure.dirac 0) U⟩⟩⟩
    refine isTranslationalTile_iff_exists_ae_unique.mpr ⟨hΩ, hpos, hbdd.measure_lt_top, T, ?_⟩
    filter_upwards [hweak.ae_eq] with x hx
    have hconv1 : indicatorConv Ω (countingOn T) x = 1 := by
      rw [hT_eq, indicatorConv_add_measure hΩ hbdd _ _ x, hx, indicatorConv_apply, integral_dirac,
        sub_zero]
      by_cases hxΩ : x ∈ Ω <;> simp [hxΩ]
    let A_x : Set Euc := (fun y ↦ x - y) ⁻¹' Ω
    have hAx_meas : MeasurableSet A_x := hΩ.preimage (measurable_const.sub measurable_id)
    have hAx_bdd : Bornology.IsBounded A_x := by
      obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Euc)
      exact (Metric.isBounded_closedBall (x := x) (r := R)).subset fun _ hy ↦ by
        simpa [A_x, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hR hy
    have hfin_x := finite_inter_of_countingOn_lt_top hAx_meas
      (hAx_bdd.measure_lt_top (μ := countingOn T))
    rw [indicatorConv_eq_measureReal hΩ (countingOn T) x, Measure.real_def,
      countingOn_apply_finite hfin_x hAx_meas, ENNReal.toReal_natCast] at hconv1
    obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp
      (Nat.cast_injective (R := ℝ) (by rw [Nat.cast_one]; exact hconv1))
    have hmem_iff (t : Euc) : (t ∈ T ∧ x ∈ t +ᵥ Ω) ↔ t = t₀ := by
      rw [← Finset.mem_singleton, ← ht₀, hfin_x.mem_toFinset]
      simp [A_x, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, and_comm]
    exact ⟨t₀, (hmem_iff t₀).mpr rfl, fun t ht ↦ (hmem_iff t).mp ht⟩
  · intro htile
    obtain ⟨_, hpos, hfin, T₀, hae₀⟩ := isTranslationalTile_iff_exists_ae_unique.mp htile
    obtain ⟨_, t₀, ⟨ht₀, _⟩, _⟩ := hae₀.exists
    let T : Set Euc := (-t₀) +ᵥ T₀
    have h0T : (0 : Euc) ∈ T := ⟨t₀, ht₀, neg_add_cancel t₀⟩
    have haeT : ∀ᵐ x ∂volume, ∃! s, s ∈ T ∧ x ∈ s +ᵥ Ω := by
      have hae_tr := (measurePreserving_add_left volume t₀).quasiMeasurePreserving.ae hae₀
      filter_upwards [hae_tr] with x ⟨t₁, ⟨ht₁, hxt₁⟩, huniq⟩
      have hiff (t : Euc) :
          (t ∈ T₀ ∧ t₀ + x ∈ t +ᵥ Ω) ↔ (-t₀ + t) ∈ T ∧ x ∈ (-t₀ + t) +ᵥ Ω := by
        refine ⟨fun ⟨ht, hx⟩ ↦ ⟨⟨t, ht, rfl⟩, ?_⟩, fun ⟨⟨t', ht', heq⟩, hx⟩ ↦ ?_⟩
        · simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_assoc] using hx
        · change -t₀ + t' = -t₀ + t at heq; rw [← add_left_cancel heq] at hx ⊢
          exact ⟨ht', by
            simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_assoc] using hx⟩
      refine ⟨-t₀ + t₁, (hiff t₁).mp ⟨ht₁, hxt₁⟩, fun s ⟨⟨t, ht, hs⟩, hxs⟩ ↦ ?_⟩
      change -t₀ + t = s at hs; subst hs
      exact congrArg (-t₀ + ·) (huniq t ((hiff t).mpr ⟨⟨t, ht, rfl⟩, hxs⟩))
    have hUD_T : IsUniformlyDiscrete T := by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_posDiffSet hΩ hfin) 0
        (zero_mem_posDiffSet hpos)
      refine isUniformlyDiscrete_iff.mpr ⟨δ, hδ, fun s₁ hs₁ s₂ hs₂ hne ↦ ?_⟩
      by_contra hlt; push Not at hlt
      have hpos_int : 0 < volume (Ω ∩ ((s₁ - s₂) +ᵥ Ω)) :=
        hball (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
      have htr : s₂ +ᵥ (Ω ∩ ((s₁ - s₂) +ᵥ Ω)) = (s₂ +ᵥ Ω) ∩ (s₁ +ᵥ Ω) := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
        rw [show -(s₁ - s₂) + (-s₂ + z) = -s₁ + z by abel]
      rw [← measure_vadd _ s₂, htr] at hpos_int; apply hpos_int.ne'
      refine measure_mono_null ?_ (mem_ae_iff.mp haeT)
      exact fun z ⟨hz₂, hz₁⟩ ⟨_, _, hu⟩ ↦ hne ((hu s₁ ⟨hs₁, hz₁⟩).trans (hu s₂ ⟨hs₂, hz₂⟩).symm)
    let Λ : Set Euc := T \ {0}
    have hΛ_cnt : Λ.Countable := (countable_of_isUniformlyDiscrete hUD_T).mono Set.sdiff_subset
    have hΛ_lf : IsLocallyFiniteMeasure (countingOn Λ) :=
      ((isTranslationBounded_countingOn_of_isUniformlyDiscrete hUD_T).mono
        (Measure.restrict_mono Set.sdiff_subset le_rfl)).isLocallyFiniteMeasure
    refine ⟨countingOn Λ, ⟨⟨hΛ_lf, ?_⟩, Λ, rfl⟩⟩
    filter_upwards [haeT] with x ⟨s₀, ⟨hs₀T, hxs₀⟩, huniq⟩
    rw [indicatorConv_apply, integral_countingOn hΛ_cnt
      (integrable_indicator_sub hΩ hbdd (countingOn Λ) x)]
    have hmem_iff (z : Euc) : x - z ∈ Ω ↔ x ∈ z +ᵥ Ω := by
      simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
    by_cases hxΩ : x ∈ Ω
    · have hs₀0 : s₀ = 0 := (huniq 0 ⟨h0T, by simpa using hxΩ⟩).symm
      have hzero : ∀ l : Λ, Ω.indicator (fun _ ↦ (1 : ℝ)) (x - l.1) = 0 := fun ⟨l, hlT, hl0⟩ ↦
        Set.indicator_of_notMem
          (fun hxl ↦ hl0 ((huniq l ⟨hlT, (hmem_iff l).mp hxl⟩).trans hs₀0)) _
      simp [hxΩ, hzero]
    · have hs₀0 : s₀ ≠ 0 := fun h0 ↦ hxΩ (by simpa [h0] using hxs₀)
      rw [Set.indicator_of_mem hxΩ, tsum_eq_single ⟨s₀, hs₀T, hs₀0⟩]
      · exact Set.indicator_of_mem ((hmem_iff s₀).mpr hxs₀) _
      · rintro ⟨l, hlT, _⟩ hne
        exact Set.indicator_of_notMem
          (fun hxl ↦ hne (Subtype.ext (huniq l ⟨hlT, (hmem_iff l).mp hxl⟩))) _

end WeakAndProperTiling

end Papers.arxiv_1904_12262
