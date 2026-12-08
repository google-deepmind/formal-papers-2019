module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Belardinelli, "Generalized Fourier
   transform applied to fractional derivatives and Quantum Statistics Distributions",
   arXiv:1912.11614 (v1), https://arxiv.org/abs/1912.11614. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1912_11614.FractionalDerivatives

import Papers.arxiv_1912_11614.PowerTransforms
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fractional Derivatives of Heaviside, Delta, Constant, and Power Distributions

This module formalizes Section IV, Eqs. (40)–(45) and (47) (continuing
`Papers.arxiv_1912_11614.FractionalDerivatives`, with Eq. (46) in
`Papers.arxiv_1912_11614.PowerTransforms` and Section IV.A in
`Papers.arxiv_1912_11614.FractionalFourierSeries`) of Cyril Belardinelli, *Generalized Fourier
transform applied to fractional derivatives and Quantum Statistics Distributions*
(`arXiv:1912.11614v1`).

## Main declarations

* `Papers.arxiv_1912_11614.heavisideHalfDerivPos`,
  `Papers.arxiv_1912_11614.heavisideHalfDerivDist`,
  `Papers.arxiv_1912_11614.lizorkinDistFracDeriv_half_heavisideReal`,
  `Papers.arxiv_1912_11614.lizorkinDistFracDeriv_half_delta_zero`,
  `Papers.arxiv_1912_11614.derivCLM_heavisideHalfDerivDist_apply_of_tsupport_subset_Ioi`:
  real-space distributional half-derivatives of $\Theta(x)$ and $\delta_0$ in
  $\mathcal{Z}^\prime(\mathbb{R}, \mathbb{C})$, together with the pointwise derivative of
  $1/\sqrt{\pi x}$ on $(0, \infty)$.
* `Papers.arxiv_1912_11614.constDist`,
  `Papers.arxiv_1912_11614.toLizorkin_constDist_eq_zero`,
  `Papers.arxiv_1912_11614.tendsto_fracDerivMultiplier_zero`,
  `Papers.arxiv_1912_11614.tendsto_constDist_mollified_zero`,
  `Papers.arxiv_1912_11614.tendsto_constDist_mollified_order_zero`,
  `Papers.arxiv_1912_11614.lizorkinDistFracDeriv_constDist`: vanishing of $\partial^\alpha c$ for
  $\alpha > 0$ via Lizorkin quotient collapse, punctured-neighborhood multiplier vanishing, and
  Gaussian-mollified Fourier-inversion convergence in $\mathcal{S}^\prime(\mathbb{R}, \mathbb{C})$
  (contrasted with $\alpha = 0$ recovering `constDist c`), plus distributional and pointwise
  integer-order derivatives of $x^n$ and $x^{-n}$.

## Source correspondence

* `Generalized_Fourier_Fresnel.tex` (`arXiv:1912.11614v1`), Section IV (Eqs. (40)–(47),
  `Generalized_Fourier_Fresnel.tex:237-287`):
  * Eq. (40) (`Generalized_Fourier_Fresnel.tex:239-245`): `heavisideHalfDerivPos`,
    `heavisideHalfDerivDist`, `fourierPhysCLM_heavisideHalfDerivDist`,
    `fourierPhysLizorkinEquiv_half_heavisideReal`, `lizorkinDistFracDeriv_half_heavisideReal`.
  * Eq. (41) (`Generalized_Fourier_Fresnel.tex:247-251`): `derivCLM_heavisideReal`,
    `lizorkinDistFracDeriv_half_delta_zero`, `hasDerivAt_heavisideHalfDerivPos`,
    `derivCLM_heavisideHalfDerivDist_apply_of_tsupport_subset_Ioi`.
  * Eqs. (42)–(43) (`Generalized_Fourier_Fresnel.tex:252-261`): `fourierPhysCLM_constDist`,
    `toLizorkin_constDist_eq_zero`, `tendsto_fracDerivMultiplier_zero`,
    `tendsto_constDist_mollified_zero`, `tendsto_constDist_mollified_order_zero`,
    `lizorkinDistFracDeriv_constDist`.
  * Eqs. (44)–(45), (47) (`Generalized_Fourier_Fresnel.tex:262-287`):
    `fourierPhysCLM_monomialDist`, `smul_coord_pow_iterated_derivCLM_delta_zero`,
    `iterated_derivCLM_monomialDist`, `iteratedDeriv_real_pow`, `iteratedDeriv_real_zpow_neg`.

## Formalization notes

* In Eq. (41) (`Generalized_Fourier_Fresnel.tex:249-251`), $\partial(1/\sqrt{\pi x})$ is written
  $-2/\sqrt{\pi}\,x^{-3/2}$ instead of $-1/(2\sqrt{\pi})\,x^{-3/2}$, and the global distributional
  derivative of $\Theta(x)/\sqrt{\pi x}$ requires Hadamard finite-part regularization at $x = 0$;
  `lizorkinDistFracDeriv_half_delta_zero` establishes $\partial^{1/2}\delta_0 = \partial(\Theta(x)/
  \sqrt{\pi x})$ globally in $\mathcal{Z}^\prime(\mathbb{R}, \mathbb{C})$, while
  `hasDerivAt_heavisideHalfDerivPos` and
  `derivCLM_heavisideHalfDerivDist_apply_of_tsupport_subset_Ioi` identify it with
  $-(1/(2\sqrt{\pi})) x^{-3/2}$ on $(0, \infty)$.
* In Eq. (45) (`Generalized_Fourier_Fresnel.tex:272`), the prefactor outside
  $\mathcal{F}^{-1}(\cdots)$ is printed as $n! / m!$ instead of $n! / (n - m)!$;
  `iterated_derivCLM_monomialDist` and `iteratedDeriv_real_pow` prove the exact identity with
  $n! / (n - m)!$ both in $\mathcal{S}^\prime(\mathbb{R}, \mathbb{C})$ and pointwise.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff NNReal Real RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_1912_11614

/-! ### Elementary functions: Heaviside `Θ`, `δ₀`, constants, and powers `x^n`, `x^{-n}` -/

/-- Distributional derivative of the Heaviside step function `∂ Θ = δ₀` in `𝓢'(ℝ, ℂ)` (Eq. (41)). -/
theorem derivCLM_heavisideReal :
    TemperedDistribution.derivCLM ℂ TemperedDistribution.heavisideReal =
      TemperedDistribution.delta (0 : ℝ) := by
  ext φ
  rw [TemperedDistribution.derivCLM_apply_apply, TemperedDistribution.heavisideReal_apply,
    TemperedDistribution.delta_apply]
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (φ : ℝ → ℂ) (SchwartzMap.derivCLM ℂ ℂ φ x) x :=
    fun x _ ↦ (φ.differentiableAt (x := x)).hasDerivAt
  have hlim : Tendsto (φ : ℝ → ℂ) atTop (𝓝 0) :=
    (SchwartzMap.tendsto_cocompact φ).mono_left atTop_le_cocompact
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (SchwartzMap.derivCLM ℂ ℂ φ).integrable.integrableOn hlim
  rw [zero_sub] at hftc
  have hneg : ∫ t in Set.Ioi (0 : ℝ), (-(SchwartzMap.derivCLM ℂ ℂ φ)) t =
      -∫ t in Set.Ioi (0 : ℝ), SchwartzMap.derivCLM ℂ ℂ φ t := by
    simp_rw [neg_apply]
    exact integral_neg _
  rw [hneg, hftc, neg_neg]

/-- Action of `𝓕_phys [Θ]` on `Ψ(ℝ)` (Eq. (40) restricted to Fourier-flat test functions):
`𝓕_phys [Θ] η = ∫ k, (ik)⁻¹ η(k)`. -/
theorem fourierPhysCLM_heavisideReal_psi (η : SchwartzMap.psiSubmodule ℝ) :
    TemperedDistribution.fourierPhysCLM ℝ ℂ TemperedDistribution.heavisideReal
        (η : 𝓢(ℝ, ℂ)) =
      ∫ k : ℝ, (Complex.I * (k : ℂ))⁻¹ * (η : 𝓢(ℝ, ℂ)) k := by
  let ψ : SchwartzMap.psiSubmodule ℝ := fracDerivMulCLM (-1) η
  have hψ_val : ∀ k : ℝ, (ψ : 𝓢(ℝ, ℂ)) k =
      if k = 0 then 0 else (Complex.I * (k : ℂ))⁻¹ * (η : 𝓢(ℝ, ℂ)) k := by
    intro k
    dsimp only [ψ]
    rw [fracDerivMulCLM_apply_coe]
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ↓reduceIte]
      rw [fracDerivMultiplier_of_ne_zero (-1) hk]
      push_cast
      rw [neg_one_mul, Complex.exp_neg,
        Complex.exp_log (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk))]
  have hmul : SchwartzMap.smulLeftCLM ℂ (fun k : ℝ ↦ Complex.I * (k : ℂ)) (ψ : 𝓢(ℝ, ℂ)) =
      (η : 𝓢(ℝ, ℂ)) := by
    have htg : (fun k : ℝ ↦ Complex.I * (k : ℂ)).HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const Complex.I).mul hasTemperateGrowth_coord_complex
    ext k
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, hψ_val k]
    by_cases hk : k = 0
    · subst hk; simp [SchwartzMap.apply_zero_of_mem_psiSubmodule η.2]
    · simp only [hk, ↓reduceIte, smul_eq_mul]
      have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
      field_simp [Complex.I_ne_zero, hkC]
  have hf := congrArg (fun u : 𝓢'(ℝ, ℂ) ↦ u (ψ : 𝓢(ℝ, ℂ)))
    (fourierPhysCLM_derivCLM TemperedDistribution.heavisideReal)
  rw [derivCLM_heavisideReal, TemperedDistribution.fourierPhysCLM_delta_zero,
    TemperedDistribution.smulLeftCLM_apply_apply, hmul,
    Measure.toTemperedDistribution_apply (volume : Measure ℝ) (ψ : 𝓢(ℝ, ℂ))] at hf
  rw [← hf]
  refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
  rw [hψ_val k]
  by_cases hk : k = 0
  · subst hk; simp [SchwartzMap.apply_zero_of_mem_psiSubmodule η.2]
  · simp [hk]

/-- Fourier transform of the half-derivative of `Θ(x)` in `Ψ'(ℝ, ℂ)` (Eq. (40)):
`𝓕_phys (∂^{1/2} Θ) ψ = ∫ k, (ik)^{-1/2} ψ(k)`. -/
theorem fourierPhysLizorkinEquiv_half_heavisideReal (ψ : SchwartzMap.psiSubmodule ℝ) :
    TemperedDistribution.fourierPhysLizorkinEquiv
        (lizorkinDistFracDeriv (1 / 2)
          (TemperedDistribution.toLizorkin TemperedDistribution.heavisideReal)) ψ =
      ∫ k : ℝ, fracDerivMultiplier (-1 / 2) k * (ψ : 𝓢(ℝ, ℂ)) k := by
  rw [fourierPhysLizorkinEquiv_lizorkinDistFracDeriv, fracDerivMulPsi_apply,
    TemperedDistribution.fourierPhysLizorkinEquiv_toLizorkin, TemperedDistribution.toPsi_apply,
    fourierPhysCLM_heavisideReal_psi]
  refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [fracDerivMulCLM_apply_coe]
  by_cases hk : k = 0
  · subst hk; simp
  · have hinv : (Complex.I * (k : ℂ))⁻¹ = fracDerivMultiplier (-1) k := by
      rw [fracDerivMultiplier_of_ne_zero (-1) hk]
      push_cast
      rw [neg_one_mul, Complex.exp_neg,
        Complex.exp_log (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk))]
    rw [hinv, ← mul_assoc, fracDerivMultiplier_mul]
    norm_num

/-- Real-space value `(π x)^{-1/2}` of `∂^{1/2} Θ(x)` on `(0, ∞)` (Eq. (40)). -/
def heavisideHalfDerivPos (x : ℝ) : ℝ :=
  1 / Real.sqrt (Real.pi * x)

private lemma heavisideHalfDerivPos_eq_rpow {x : ℝ} (hx : 0 < x) :
    heavisideHalfDerivPos x = (Real.sqrt Real.pi)⁻¹ * x ^ (-1 / 2 : ℝ) := by
  have h1 : x ^ (-1 / 2 : ℝ) = (Real.sqrt x)⁻¹ := by
    have hsplit : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by ring
    rw [hsplit, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  rw [heavisideHalfDerivPos, Real.sqrt_mul Real.pi_pos.le x, one_div, mul_inv, h1]

private lemma integrableOn_Ioc_rpow_neg_half :
    IntegrableOn (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) (Set.Ioc 0 1) :=
  (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (by norm_num : (-1 : ℝ) < -1 / 2)).1

/-- Integrability of `(π x)^{-1/2} φ(x)` on `(0, ∞)` for every Schwartz function `φ`. -/
theorem integrableOn_Ioi_heavisideHalfDerivPos_mul (φ : 𝓢(ℝ, ℂ)) :
    IntegrableOn (fun x : ℝ ↦ ((heavisideHalfDerivPos x : ℝ) : ℂ) * φ x) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ ((heavisideHalfDerivPos x : ℝ) : ℂ) * φ x) (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul φ.continuous.continuousOn
    intro x hx
    have hpos : 0 < Real.pi * x := mul_pos Real.pi_pos hx
    exact (continuousAt_const.div
      ((continuousAt_const.mul continuousAt_id).sqrt)
      (Real.sqrt_ne_zero'.mpr hpos)).continuousWithinAt
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
    · intro hx; by_cases h : x ≤ 1
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · linarith
  rw [hsplit, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hdom := (integrableOn_Ioc_rpow_neg_half.const_mul
      ((Real.sqrt Real.pi)⁻¹ * SchwartzMap.seminorm ℝ 0 0 φ))
    refine hdom.mono' (hmeas.mono_set (Set.Ioc_subset_Ioi_self.trans subset_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, heavisideHalfDerivPos_eq_rpow hx0,
      abs_of_nonneg (by positivity)]
    have hφ : ‖φ x‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := by
      simpa [iteratedFDeriv_zero_eq_comp] using φ.le_seminorm ℝ 0 0 x
    calc (Real.sqrt Real.pi)⁻¹ * x ^ (-1 / 2 : ℝ) * ‖φ x‖
        ≤ (Real.sqrt Real.pi)⁻¹ * x ^ (-1 / 2 : ℝ) * SchwartzMap.seminorm ℝ 0 0 φ := by gcongr
      _ = (Real.sqrt Real.pi)⁻¹ * SchwartzMap.seminorm ℝ 0 0 φ * x ^ (-1 / 2 : ℝ) := by ring
  · have hdom : IntegrableOn (fun x : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * ‖φ x‖) (Set.Ioi 1) :=
      (φ.integrable (μ := volume)).norm.integrableOn.const_mul _
    refine hdom.mono' (hmeas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : 0 < x := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, heavisideHalfDerivPos_eq_rpow hx0,
      abs_of_nonneg (by positivity)]
    have hrpow : x ^ (-1 / 2 : ℝ) ≤ 1 := by
      have := Real.rpow_le_rpow_of_nonpos zero_lt_one hx1.le (by norm_num : (-1 / 2 : ℝ) ≤ 0)
      simpa using this
    calc (Real.sqrt Real.pi)⁻¹ * x ^ (-1 / 2 : ℝ) * ‖φ x‖
        ≤ (Real.sqrt Real.pi)⁻¹ * 1 * ‖φ x‖ := by gcongr
      _ = (Real.sqrt Real.pi)⁻¹ * ‖φ x‖ := by ring

/-- The tempered distribution `Θ(x) / √(π x)` in `𝓢'(ℝ, ℂ)` representing `∂^{1/2} Θ(x)` in real
space (Eq. (40)). -/
def heavisideHalfDerivDist : 𝓢'(ℝ, ℂ) :=
  let L : 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ : 𝓢(ℝ, ℂ) ↦
        ∫ x in Set.Ioi (0 : ℝ), ((heavisideHalfDerivPos x : ℝ) : ℂ) * φ x
      map_add' := fun φ ψ ↦ by
        simp_rw [add_apply, mul_add]
        exact integral_add (integrableOn_Ioi_heavisideHalfDerivPos_mul φ)
          (integrableOn_Ioi_heavisideHalfDerivPos_mul ψ)
      map_smul' := fun a φ ↦ by
        simp_rw [smul_apply, smul_eq_mul, mul_left_comm ((heavisideHalfDerivPos _ : ℝ) : ℂ)]
        rw [integral_const_mul]; rfl }
  { toLinearMap := L
    cont := by
      let C : ℝ := (Real.sqrt Real.pi)⁻¹ *
        ((∫ x in Set.Ioc (0 : ℝ) 1, x ^ (-1 / 2 : ℝ)) + 2 * ∫ x : ℝ, (1 + x ^ 2)⁻¹)
      have hC_nn : 0 ≤ C := by
        dsimp only [C]
        refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
        · exact setIntegral_nonneg measurableSet_Ioc fun x hx ↦ Real.rpow_nonneg hx.1.le _
        · exact mul_nonneg zero_le_two (integral_nonneg fun x ↦ by positivity)
      refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℝ ℝ ℂ)
        (norm_withSeminorms ℝ ℂ) (L.restrictScalars ℝ) fun _ ↦
        ⟨{(0, 0), (2, 0)}, ⟨C, hC_nn⟩, fun φ ↦ ?_⟩
      set S := ({(0, 0), (2, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℝ ℝ ℂ) φ
      have hS_nn : 0 ≤ S := apply_nonneg _ _
      have hs0 : SchwartzMap.seminorm ℝ 0 0 φ ≤ S := Seminorm.le_def.mp
        (Finset.le_sup (f := schwartzSeminormFamily ℝ ℝ ℂ) (by simp : (0, 0) ∈ _)) φ
      have hs2 : SchwartzMap.seminorm ℝ 2 0 φ ≤ S := Seminorm.le_def.mp
        (Finset.le_sup (f := schwartzSeminormFamily ℝ ℝ ℂ) (by simp : (2, 0) ∈ _)) φ
      change ‖∫ x in Set.Ioi (0 : ℝ), ((heavisideHalfDerivPos x : ℝ) : ℂ) * φ x‖ ≤ C * S
      have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
        ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
        · intro hx; by_cases h : x ≤ 1
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr (lt_of_not_ge h)
        · rintro (⟨hx, _⟩ | hx)
          · exact hx
          · linarith
      have hint : IntegrableOn (fun x : ℝ ↦ ‖((heavisideHalfDerivPos x : ℝ) : ℂ) * φ x‖)
          (Set.Ioi 0) := (integrableOn_Ioi_heavisideHalfDerivPos_mul φ).norm
      have hint1 : IntegrableOn (fun x : ℝ ↦ ‖((heavisideHalfDerivPos x : ℝ) : ℂ) * φ x‖)
          (Set.Ioc 0 1) := hint.mono_set Set.Ioc_subset_Ioi_self
      have hint2 : IntegrableOn (fun x : ℝ ↦ ‖((heavisideHalfDerivPos x : ℝ) : ℂ) * φ x‖)
          (Set.Ioi 1) := hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)
      have hbound1 : ∫ x in Set.Ioc (0 : ℝ) 1, ‖((heavisideHalfDerivPos x : ℝ) : ℂ) * φ x‖ ≤
          (Real.sqrt Real.pi)⁻¹ * S * ∫ x in Set.Ioc (0 : ℝ) 1, x ^ (-1 / 2 : ℝ) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hint1 (integrableOn_Ioc_rpow_neg_half.const_mul _)
          measurableSet_Ioc fun x hx ↦ ?_
        have h0 : ‖φ x‖ ≤ S := by
          have hle := φ.le_seminorm ℝ 0 0 x
          rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hle
          exact hle.trans hs0
        have hxr : 0 ≤ x ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx.1.le _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, heavisideHalfDerivPos_eq_rpow hx.1,
          abs_of_nonneg (mul_nonneg (by positivity) hxr)]
        calc (Real.sqrt Real.pi)⁻¹ * x ^ (-1 / 2 : ℝ) * ‖φ x‖
            ≤ (Real.sqrt Real.pi)⁻¹ * x ^ (-1 / 2 : ℝ) * S := by gcongr
          _ = (Real.sqrt Real.pi)⁻¹ * S * x ^ (-1 / 2 : ℝ) := by ring
      have hbound2 : ∫ x in Set.Ioi (1 : ℝ), ‖((heavisideHalfDerivPos x : ℝ) : ℂ) * φ x‖ ≤
          (Real.sqrt Real.pi)⁻¹ * (2 * S) * ∫ x : ℝ, (1 + x ^ 2)⁻¹ := by
        have hstep : ∫ x in Set.Ioi (1 : ℝ), ‖((heavisideHalfDerivPos x : ℝ) : ℂ) * φ x‖ ≤
            ∫ x in Set.Ioi (1 : ℝ), ((Real.sqrt Real.pi)⁻¹ * (2 * S)) * (1 + x ^ 2)⁻¹ := by
          refine setIntegral_mono_on hint2
            (integrable_inv_one_add_sq.integrableOn.const_mul _) measurableSet_Ioi fun x hx ↦ ?_
          have hx1 : (1 : ℝ) < x := hx
          have hx0 : 0 < x := by linarith
          have h0 : ‖φ x‖ ≤ S := by
            have hle := φ.le_seminorm ℝ 0 0 x
            rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hle
            exact hle.trans hs0
          have h2 : x ^ 2 * ‖φ x‖ ≤ S := by
            have hle := φ.le_seminorm ℝ 2 0 x
            rw [Real.norm_eq_abs, sq_abs, norm_iteratedFDeriv_zero] at hle
            exact hle.trans hs2
          have hrpow : x ^ (-1 / 2 : ℝ) ≤ 1 := by
            simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hx1.le
              (by norm_num : (-1 / 2 : ℝ) ≤ 0)
          have hφ_le : ‖φ x‖ ≤ (2 * S) * (1 + x ^ 2)⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, heavisideHalfDerivPos_eq_rpow hx0,
            abs_of_nonneg (by positivity)]
          calc (Real.sqrt Real.pi)⁻¹ * x ^ (-1 / 2 : ℝ) * ‖φ x‖
              ≤ (Real.sqrt Real.pi)⁻¹ * 1 * ((2 * S) * (1 + x ^ 2)⁻¹) := by gcongr
            _ = (Real.sqrt Real.pi)⁻¹ * (2 * S) * (1 + x ^ 2)⁻¹ := by ring
        calc ∫ x in Set.Ioi (1 : ℝ), ‖((heavisideHalfDerivPos x : ℝ) : ℂ) * φ x‖
            ≤ ∫ x in Set.Ioi (1 : ℝ), ((Real.sqrt Real.pi)⁻¹ * (2 * S)) * (1 + x ^ 2)⁻¹ := hstep
          _ = (Real.sqrt Real.pi)⁻¹ * (2 * S) * ∫ x in Set.Ioi (1 : ℝ), (1 + x ^ 2)⁻¹ :=
              integral_const_mul _ _
          _ ≤ (Real.sqrt Real.pi)⁻¹ * (2 * S) * ∫ x : ℝ, (1 + x ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left
                (setIntegral_le_integral integrable_inv_one_add_sq
                  (Eventually.of_forall fun x ↦ by positivity))
                (by positivity)
      calc ‖∫ x in Set.Ioi (0 : ℝ), ((heavisideHalfDerivPos x : ℝ) : ℂ) * φ x‖
          ≤ ∫ x in Set.Ioi (0 : ℝ), ‖((heavisideHalfDerivPos x : ℝ) : ℂ) * φ x‖ :=
            norm_integral_le_integral_norm _
        _ = (∫ x in Set.Ioc (0 : ℝ) 1, ‖((heavisideHalfDerivPos x : ℝ) : ℂ) * φ x‖) +
            (∫ x in Set.Ioi (1 : ℝ), ‖((heavisideHalfDerivPos x : ℝ) : ℂ) * φ x‖) := by
            rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
              hint1 hint2]
        _ ≤ (Real.sqrt Real.pi)⁻¹ * S * (∫ x in Set.Ioc (0 : ℝ) 1, x ^ (-1 / 2 : ℝ)) +
            (Real.sqrt Real.pi)⁻¹ * (2 * S) * (∫ x : ℝ, (1 + x ^ 2)⁻¹) :=
            add_le_add hbound1 hbound2
        _ = C * S := by dsimp only [C]; ring }

@[simp, grind =]
theorem heavisideHalfDerivDist_apply (φ : 𝓢(ℝ, ℂ)) :
    heavisideHalfDerivDist φ =
      ∫ x in Set.Ioi (0 : ℝ), ((heavisideHalfDerivPos x : ℝ) : ℂ) * φ x := by rfl

private lemma integrable_abs_rpow_neg_half_mul_schwartz (ψ : 𝓢(ℝ, ℂ)) :
    Integrable (fun k : ℝ ↦ |k| ^ (-1 / 2 : ℝ) * ‖ψ k‖) := by
  have hmeas : AEStronglyMeasurable (fun k : ℝ ↦ |k| ^ (-1 / 2 : ℝ) * ‖ψ k‖) volume :=
    ((continuous_abs.measurable.pow_const (-1 / 2 : ℝ)).mul
      ψ.continuous.norm.measurable).aestronglyMeasurable
  rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-1 : ℝ) 1), integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hsplit : Set.Icc (-1 : ℝ) 1 = Set.Icc (-1) 0 ∪ Set.Ioc 0 1 := by
      ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]; constructor
      · rintro ⟨h1, h2⟩
        by_cases h : x ≤ 0
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨lt_of_not_ge h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by linarith⟩
        · exact ⟨by linarith, h2⟩
    rw [hsplit, integrableOn_union]
    refine ⟨?_, ?_⟩
    · have hint_neg : IntegrableOn (fun k : ℝ ↦ |k| ^ (-1 / 2 : ℝ)) (Set.Icc (-1) 0) := by
        rw [integrableOn_Icc_iff_integrableOn_Ioc]
        have hcomp := integrableOn_Ioc_rpow_neg_half.comp_neg
        rw [Set.neg_Ioc, neg_zero] at hcomp
        have hsub : Set.Ioo (-1 : ℝ) 0 ⊆ Set.Ico (-1 : ℝ) 0 := fun _ hx ↦ ⟨hx.1.le, hx.2⟩
        have hint_ioo : IntegrableOn (fun k : ℝ ↦ |k| ^ (-1 / 2 : ℝ)) (Set.Ioo (-1) 0) := by
          refine (hcomp.mono_set hsub).congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
          rw [abs_of_neg hx.2]
        exact hint_ioo.congr_set_ae Ioo_ae_eq_Ioc.symm
      refine (hint_neg.mul_const (SchwartzMap.seminorm ℝ 0 0 ψ)).mono' hmeas.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with k _
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg k) _) (norm_nonneg _))]
      have hψ : ‖ψ k‖ ≤ SchwartzMap.seminorm ℝ 0 0 ψ := by
        simpa [iteratedFDeriv_zero_eq_comp] using ψ.le_seminorm ℝ 0 0 k
      gcongr
    · refine (integrableOn_Ioc_rpow_neg_half.mul_const (SchwartzMap.seminorm ℝ 0 0 ψ)).mono'
        hmeas.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
      have hk_nn : 0 ≤ k ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hk.1.le _
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg k) _) (norm_nonneg _)),
        abs_of_pos hk.1]
      have hψ : ‖ψ k‖ ≤ SchwartzMap.seminorm ℝ 0 0 ψ := by
        simpa [iteratedFDeriv_zero_eq_comp] using ψ.le_seminorm ℝ 0 0 k
      gcongr
  · refine (ψ.integrable (μ := volume)).norm.integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_Icc.isOpen_compl.measurableSet] with k hk
    rw [Real.norm_of_nonneg (by positivity)]
    have habs : (1 : ℝ) ≤ |k| := by
      by_contra hlt; push Not at hlt
      exact hk (abs_le.mp hlt.le)
    have hrpow : |k| ^ (-1 / 2 : ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one habs (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    calc |k| ^ (-1 / 2 : ℝ) * ‖ψ k‖ ≤ 1 * ‖ψ k‖ := by gcongr
      _ = ‖ψ k‖ := one_mul _

/-- Physics-normalized Fourier transform of `Θ(x) / √(π x)` on `𝓢(ℝ, ℂ)` (Eq. (40)):
`𝓕_phys [Θ(x) / √(π x)] ψ = ∫ k, (ik)^{-1/2} ψ(k)`. -/
theorem fourierPhysCLM_heavisideHalfDerivDist (ψ : 𝓢(ℝ, ℂ)) :
    TemperedDistribution.fourierPhysCLM ℝ ℂ heavisideHalfDerivDist ψ =
      ∫ k : ℝ, fracDerivMultiplier (-1 / 2) k * ψ k := by
  have hlim1 : Tendsto
      (fun ε : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (-(ε : ℂ) * (x : ℂ)) * ((heavisideHalfDerivPos x : ℝ) : ℂ) *
          SchwartzMap.fourierPhysCLM ℝ ℂ ψ x)
      (𝓝[>] 0) (𝓝 (TemperedDistribution.fourierPhysCLM ℝ ℂ heavisideHalfDerivDist ψ)) := by
    rw [TemperedDistribution.fourierPhysCLM_apply, heavisideHalfDerivDist_apply]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ ‖((heavisideHalfDerivPos x : ℝ) : ℂ) *
        SchwartzMap.fourierPhysCLM ℝ ℂ ψ x‖) ?_ ?_
      (integrableOn_Ioi_heavisideHalfDerivPos_mul (SchwartzMap.fourierPhysCLM ℝ ℂ ψ)).norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ((by fun_prop :
          Continuous fun x : ℝ ↦ Complex.exp (-(ε : ℂ) * (x : ℂ))).continuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn fun x hx ↦ ?_)).mul
        (SchwartzMap.fourierPhysCLM ℝ ℂ ψ).continuous.continuousOn
      exact (continuousAt_const.div ((continuousAt_const.mul continuousAt_id).sqrt)
        (Real.sqrt_ne_zero'.mpr (mul_pos Real.pi_pos hx))).continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [mul_assoc, norm_mul, Complex.norm_exp]
      have hre : (-(ε : ℂ) * (x : ℂ)).re = -(ε * x) := by simp
      rw [hre]
      have hexp : Real.exp (-(ε * x)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hε])
      calc Real.exp (-(ε * x)) * ‖((heavisideHalfDerivPos x : ℝ) : ℂ) *
              SchwartzMap.fourierPhysCLM ℝ ℂ ψ x‖
          ≤ 1 * ‖((heavisideHalfDerivPos x : ℝ) : ℂ) *
              SchwartzMap.fourierPhysCLM ℝ ℂ ψ x‖ := by gcongr
        _ = _ := one_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      have hcont : ContinuousAt
          (fun ε : ℝ ↦ Complex.exp (-(ε : ℂ) * (x : ℂ)) *
            ((heavisideHalfDerivPos x : ℝ) : ℂ) * SchwartzMap.fourierPhysCLM ℝ ℂ ψ x) 0 := by
        fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hfub : ∀ ε : ℝ, 0 < ε →
      (∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (-(ε : ℂ) * (x : ℂ)) * ((heavisideHalfDerivPos x : ℝ) : ℂ) *
          SchwartzMap.fourierPhysCLM ℝ ℂ ψ x) =
      ∫ k : ℝ, (Complex.I * (k : ℂ) + (ε : ℂ)) ^ (-(1 / 2 : ℂ)) * ψ k := by
    intro ε hε
    let F : ℝ × ℝ → ℂ := fun p ↦
      ((heavisideHalfDerivPos p.1 : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (p.2 : ℂ) + (ε : ℂ)) * (p.1 : ℂ)) * ψ p.2
    have hrewrite :
        (∫ x in Set.Ioi (0 : ℝ),
          Complex.exp (-(ε : ℂ) * (x : ℂ)) * ((heavisideHalfDerivPos x : ℝ) : ℂ) *
            SchwartzMap.fourierPhysCLM ℝ ℂ ψ x) =
        ∫ x in Set.Ioi (0 : ℝ), ∫ k : ℝ, F (x, k) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [SchwartzMap.fourierPhysCLM_apply_eq_integral, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
      simp only [F, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      have hexp : Complex.exp (-(ε : ℂ) * (x : ℂ)) *
          Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) =
          Complex.exp (-(Complex.I * (k : ℂ) + (ε : ℂ)) * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc Complex.exp (-(ε : ℂ) * (x : ℂ)) * ((heavisideHalfDerivPos x : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) * ψ k)
          = ((heavisideHalfDerivPos x : ℝ) : ℂ) *
              (Complex.exp (-(ε : ℂ) * (x : ℂ)) * Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ))) *
              ψ k := by ring
        _ = _ := by rw [hexp]
    have hF_int : Integrable F ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
      have hα : -1 < (-(1 / 2 : ℂ)).re := by norm_num
      have hx_int : IntegrableOn (fun x : ℝ ↦ (Real.sqrt Real.pi)⁻¹ *
          ‖(x : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.exp (-(ε : ℂ) * (x : ℂ))‖) (Set.Ioi 0) :=
        (integrableOn_Ioi_cpow_mul_cexp_neg_mul hα (by simpa using hε)).norm.const_mul _
      have hdom : Integrable (fun p : ℝ × ℝ ↦
          ((Real.sqrt Real.pi)⁻¹ *
            ‖(p.1 : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.exp (-(ε : ℂ) * (p.1 : ℂ))‖) * ‖ψ p.2‖)
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
        hx_int.mul_prod (ψ.integrable (μ := volume)).norm
      have hF_meas : AEStronglyMeasurable F ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
        have h1 : Measurable (fun x : ℝ ↦ ((heavisideHalfDerivPos x : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            (measurable_const.div ((measurable_const.mul measurable_id).sqrt))
        have h2 : Continuous (fun p : ℝ × ℝ ↦
            Complex.exp (-(Complex.I * (p.2 : ℂ) + (ε : ℂ)) * (p.1 : ℂ)) * ψ p.2) := by
          refine (Complex.continuous_exp.comp ?_).mul (ψ.continuous.comp continuous_snd)
          exact ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).add
            continuous_const).neg.mul (Complex.continuous_ofReal.comp continuous_fst)
        refine ((h1.comp measurable_fst).mul h2.measurable).aestronglyMeasurable.congr ?_
        filter_upwards with p
        dsimp only [F, Function.comp_def, Pi.mul_apply]; ring
      refine hdom.mono' hF_meas ?_
      have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume), 0 < p.1 := by
        rw [Measure.ae_prod_iff_ae_ae]
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact Eventually.of_forall fun _ ↦ hx
        · exact measurable_fst measurableSet_Ioi
      filter_upwards [hae] with p hp
      have hp0 : 0 < p.1 := hp
      dsimp only [F]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        heavisideHalfDerivPos_eq_rpow hp0, abs_of_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg hp0.le _)), norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.norm_exp, Complex.norm_exp]
      have hre1 : (-(Complex.I * (p.2 : ℂ) + (ε : ℂ)) * (p.1 : ℂ)).re = -(ε * p.1) := by simp
      have hre2 : (-(ε : ℂ) * (p.1 : ℂ)).re = -(ε * p.1) := by simp
      have hre3 : (-(1 / 2 : ℂ)).re = (-1 / 2 : ℝ) := by norm_num
      rw [hre1, hre2, hre3]
      exact le_of_eq (by ring)
    rw [hrewrite, MeasureTheory.integral_integral_swap hF_int]
    refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
    dsimp only
    have hinner : ∫ x in Set.Ioi (0 : ℝ), F (x, k) =
        (((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (-(1 / 2 : ℂ)) *
            Complex.exp (-(Complex.I * (k : ℂ) + (ε : ℂ)) * (x : ℂ))) * ψ k := by
      rw [← integral_const_mul, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      dsimp only [F]
      rw [heavisideHalfDerivPos_eq_rpow hx, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_cpow (le_of_lt hx)]
      have hcast : ((-1 / 2 : ℝ) : ℂ) = -(1 / 2 : ℂ) := by norm_num
      rw [hcast]; ring
    rw [hinner, integral_Ioi_cpow_mul_cexp_neg_mul (by norm_num : -1 < (-(1 / 2 : ℂ)).re)
      (by simpa using hε : 0 < (Complex.I * (k : ℂ) + (ε : ℂ)).re)]
    have hhalf1 : -(1 / 2 : ℂ) + 1 = ((1 / 2 : ℝ) : ℂ) := by norm_num
    have hhalf2 : -(-(1 / 2 : ℂ)) - 1 = -(1 / 2 : ℂ) := by ring
    rw [hhalf1, hhalf2, Complex.Gamma_ofReal, Real.Gamma_one_half_eq]
    have hpi_ne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    field_simp [hpi_ne]
  have hlim2 : Tendsto
      (fun ε : ℝ ↦ ∫ k : ℝ, (Complex.I * (k : ℂ) + (ε : ℂ)) ^ (-(1 / 2 : ℂ)) * ψ k)
      (𝓝[>] 0) (𝓝 (∫ k : ℝ, fracDerivMultiplier (-1 / 2) k * ψ k)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k : ℝ ↦ |k| ^ (-1 / 2 : ℝ) * ‖ψ k‖) ?_ ?_
      (integrable_abs_rpow_neg_half_mul_schwartz ψ) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Continuous.aestronglyMeasurable ?_
      refine Continuous.mul ?_ ψ.continuous
      refine continuous_iff_continuousAt.mpr fun k ↦ ?_
      have hslit : Complex.I * (k : ℂ) + (ε : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hε))
      have hcp : ContinuousAt (fun z : ℂ ↦ z ^ (-(1 / 2 : ℂ)))
          (Complex.I * (k : ℂ) + (ε : ℂ)) :=
        (differentiableAt_id.cpow_const hslit).continuousAt
      have hadd : ContinuousAt (fun t : ℝ ↦ Complex.I * (t : ℂ) + (ε : ℂ)) k :=
        ((continuous_const.mul Complex.continuous_ofReal).add continuous_const).continuousAt
      exact ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (-(1 / 2 : ℂ)))
        (f := fun t : ℝ ↦ Complex.I * (t : ℂ) + (ε : ℂ)) hcp hadd
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hne : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := ae_iff.mpr (by simp)
      filter_upwards [hne] with k hk
      rw [norm_mul]
      have hz0 : Complex.I * (k : ℂ) + (ε : ℂ) ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp at this; linarith [Set.mem_Ioi.mp hε]
      have hnorm_cpow : ‖(Complex.I * (k : ℂ) + (ε : ℂ)) ^ (-(1 / 2 : ℂ))‖ =
          ‖Complex.I * (k : ℂ) + (ε : ℂ)‖ ^ (-1 / 2 : ℝ) := by
        rw [Complex.cpow_def_of_ne_zero hz0, Complex.norm_exp,
          Real.rpow_def_of_pos (norm_pos_iff.mpr hz0)]
        congr 1
        have hlog_re : (Complex.log (Complex.I * (k : ℂ) + (ε : ℂ))).re =
            Real.log ‖Complex.I * (k : ℂ) + (ε : ℂ)‖ := Complex.log_re _
        simp [hlog_re]; ring
      rw [hnorm_cpow]
      have habs_le : |k| ≤ ‖Complex.I * (k : ℂ) + (ε : ℂ)‖ := by
        have him : (Complex.I * (k : ℂ) + (ε : ℂ)).im = k := by simp
        simpa [him] using Complex.abs_im_le_norm (Complex.I * (k : ℂ) + (ε : ℂ))
      have hrpow_le : ‖Complex.I * (k : ℂ) + (ε : ℂ)‖ ^ (-1 / 2 : ℝ) ≤ |k| ^ (-1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hk) habs_le (by norm_num)
      gcongr
    · have hne : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := ae_iff.mpr (by simp)
      filter_upwards [hne] with k hk
      have hslit : Complex.I * (k : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hk]))
      have hcont : ContinuousAt
          (fun ε : ℝ ↦ (Complex.I * (k : ℂ) + (ε : ℂ)) ^ (-(1 / 2 : ℂ)) * ψ k) 0 := by
        have h1 : ContinuousAt (fun ε : ℝ ↦ Complex.I * (k : ℂ) + (ε : ℂ)) 0 :=
          (continuous_const.add Complex.continuous_ofReal).continuousAt
        have hcp : ContinuousAt (fun z : ℂ ↦ z ^ (-(1 / 2 : ℂ)))
            (Complex.I * (k : ℂ) + ((0 : ℝ) : ℂ)) :=
          (differentiableAt_id.cpow_const (by simpa using hslit)).continuousAt
        exact (ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (-(1 / 2 : ℂ)))
          (f := fun ε : ℝ ↦ Complex.I * (k : ℂ) + (ε : ℂ)) hcp h1).mul continuousAt_const
      have hval : (Complex.I * (k : ℂ) + ((0 : ℝ) : ℂ)) ^ (-(1 / 2 : ℂ)) =
          fracDerivMultiplier (-1 / 2) k := by
        rw [Complex.ofReal_zero, add_zero, fracDerivMultiplier_of_ne_zero (-1 / 2) hk,
          Complex.cpow_def_of_ne_zero
            (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk))]
        congr 1; push_cast; ring
      rw [← hval]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim1' : Tendsto
      (fun ε : ℝ ↦ ∫ k : ℝ, (Complex.I * (k : ℂ) + (ε : ℂ)) ^ (-(1 / 2 : ℂ)) * ψ k)
      (𝓝[>] 0) (𝓝 (TemperedDistribution.fourierPhysCLM ℝ ℂ heavisideHalfDerivDist ψ)) :=
    hlim1.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hfub ε hε)
  exact tendsto_nhds_unique hlim1' hlim2

/-- Real-space half-derivative of the Heaviside step function in `𝒵'(ℝ, ℂ)` (Eq. (40)):
`∂^{1/2} Θ = Θ(x) / √(π x)`. -/
theorem lizorkinDistFracDeriv_half_heavisideReal :
    lizorkinDistFracDeriv (1 / 2)
        (TemperedDistribution.toLizorkin TemperedDistribution.heavisideReal) =
      TemperedDistribution.toLizorkin heavisideHalfDerivDist := by
  apply TemperedDistribution.fourierPhysLizorkinEquiv.injective; ext ψ
  rw [fourierPhysLizorkinEquiv_half_heavisideReal,
    TemperedDistribution.fourierPhysLizorkinEquiv_toLizorkin, TemperedDistribution.toPsi_apply,
    fourierPhysCLM_heavisideHalfDerivDist]

/-- Half-derivative of the Dirac delta distribution in `𝒵'(ℝ, ℂ)` (Eq. (41)):
`∂^{1/2} δ₀ = ∂(Θ(x) / √(π x))`. -/
theorem lizorkinDistFracDeriv_half_delta_zero :
    lizorkinDistFracDeriv (1 / 2)
        (TemperedDistribution.toLizorkin (TemperedDistribution.delta (0 : ℝ))) =
      TemperedDistribution.toLizorkin (TemperedDistribution.derivCLM ℂ heavisideHalfDerivDist) := by
  rw [← derivCLM_heavisideReal, ← lizorkinDistFracDeriv_one_toLizorkin,
    lizorkinDistFracDeriv_comp, add_comm, ← lizorkinDistFracDeriv_comp,
    lizorkinDistFracDeriv_half_heavisideReal, lizorkinDistFracDeriv_one_toLizorkin]

/-- Repaired derivative of `heavisideHalfDerivPos` on `(0, ∞)` (Eq. (41)):
`d/dx (1 / √(π x)) = -(1 / (2 √π)) x^{-3/2}`. -/
theorem hasDerivAt_heavisideHalfDerivPos {x : ℝ} (hx : 0 < x) :
    HasDerivAt heavisideHalfDerivPos
      (-(1 / (2 * Real.sqrt Real.pi)) * x ^ (-3 / 2 : ℝ)) x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (Real.pi * t))
      (Real.pi / (2 * Real.sqrt (Real.pi * x))) x :=
    (hmul.sqrt (mul_pos hpi hx).ne').congr_deriv (by ring)
  have hinv : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (Real.pi * t))⁻¹)
      (-(Real.pi / (2 * Real.sqrt (Real.pi * x))) / Real.sqrt (Real.pi * x) ^ 2) x :=
    hsqrt.inv (Real.sqrt_ne_zero'.mpr (mul_pos hpi hx))
  have heq : (fun t : ℝ ↦ (Real.sqrt (Real.pi * t))⁻¹) = heavisideHalfDerivPos :=
    funext fun t ↦ (one_div (Real.sqrt (Real.pi * t))).symm
  rw [heq] at hinv
  refine hinv.congr_deriv ?_
  have hsq : Real.sqrt (Real.pi * x) = Real.sqrt Real.pi * Real.sqrt x :=
    Real.sqrt_mul hpi.le x
  have hrpow : x ^ (-3 / 2 : ℝ) = (Real.sqrt x * x)⁻¹ := by
    have hsplit : (-3 / 2 : ℝ) = -(1 / 2 + 1) := by norm_num
    rw [hsplit, Real.rpow_neg hx.le, Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr hpi
  have hx_ne : Real.sqrt x ≠ 0 := Real.sqrt_ne_zero'.mpr hx
  rw [hsq, hrpow]
  have hpisq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
  have hxsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  calc -(Real.pi / (2 * (Real.sqrt Real.pi * Real.sqrt x))) /
          (Real.sqrt Real.pi * Real.sqrt x) ^ 2
      = -(Real.sqrt Real.pi * Real.sqrt Real.pi / (2 * (Real.sqrt Real.pi * Real.sqrt x))) /
          (Real.sqrt Real.pi * Real.sqrt x) ^ 2 := by rw [hpisq]
    _ = -(1 / (2 * Real.sqrt Real.pi)) * (Real.sqrt x * (Real.sqrt x * Real.sqrt x))⁻¹ := by
          field_simp [hpi_ne, hx_ne]
    _ = -(1 / (2 * Real.sqrt Real.pi)) * (Real.sqrt x * x)⁻¹ := by rw [hxsq]

/-- Identification of `∂(Θ(x) / √(π x))` with `-(1 / (2 √π)) x^{-3/2}` on Schwartz test
functions supported in `(0, ∞)` (Eq. (41) away from the Hadamard singularity at `x = 0`). -/
theorem derivCLM_heavisideHalfDerivDist_apply_of_tsupport_subset_Ioi {φ : 𝓢(ℝ, ℂ)}
    (hsupp : tsupport (φ : ℝ → ℂ) ⊆ Set.Ioi 0) :
    TemperedDistribution.derivCLM ℂ heavisideHalfDerivDist φ =
      ∫ x in Set.Ioi (0 : ℝ),
        ((-(1 / (2 * Real.sqrt Real.pi)) * x ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * φ x := by
  have h0_not : (0 : ℝ) ∉ tsupport (φ : ℝ → ℂ) := fun h ↦ (Set.mem_Ioi.mp (hsupp h)).false
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isClosed_tsupport (φ : ℝ → ℂ)).isOpen_compl
    0 h0_not
  let a : ℝ := δ / 2
  have ha_pos : 0 < a := half_pos hδ_pos
  have hφ_zero : ∀ x ≤ a, φ x = 0 := by
    intro x hx
    by_cases hx0 : x ≤ 0
    · exact image_eq_zero_of_notMem_tsupport (fun h ↦ not_lt.mpr hx0 (hsupp h))
    · push Not at hx0
      have hmem : x ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx0]; dsimp only [a] at hx; linarith
      exact image_eq_zero_of_notMem_tsupport (hball hmem)
  have hdφ_zero : ∀ x < a, SchwartzMap.derivCLM ℂ ℂ φ x = 0 := by
    intro x hx
    change deriv (φ : ℝ → ℂ) x = 0
    have hev : (φ : ℝ → ℂ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      exact hφ_zero t (le_of_lt ht)
    rw [hev.deriv_eq, deriv_const]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 a ∪ Set.Ioi a := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
    · intro hx; by_cases h : x ≤ a
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · linarith
  have hleft_int : IntegrableOn
      (fun x : ℝ ↦ ((heavisideHalfDerivPos x : ℝ) : ℂ) * SchwartzMap.derivCLM ℂ ℂ φ x)
      (Set.Ioi a) :=
    (integrableOn_Ioi_heavisideHalfDerivPos_mul (SchwartzMap.derivCLM ℂ ℂ φ)).mono_set
      (Set.Ioi_subset_Ioi ha_pos.le)
  have hright_int : IntegrableOn
      (fun x : ℝ ↦ ((-(1 / (2 * Real.sqrt Real.pi)) * x ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * φ x)
      (Set.Ioi a) := by
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ ↦ ((-(1 / (2 * Real.sqrt Real.pi)) * x ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * φ x)
        (volume.restrict (Set.Ioi a)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul φ.continuous.continuousOn
      intro x hx
      have hx0 : 0 < x := lt_trans ha_pos hx
      exact (continuousAt_const.mul
        (Real.continuousAt_rpow_const x _ (Or.inl hx0.ne'))).continuousWithinAt
    refine ((φ.integrable (μ := volume)).norm.integrableOn.const_mul
      ((1 / (2 * Real.sqrt Real.pi)) * a ^ (-3 / 2 : ℝ))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (by positivity), abs_of_nonneg (Real.rpow_nonneg (lt_trans ha_pos hx).le _)]
    have hpow : x ^ (-3 / 2 : ℝ) ≤ a ^ (-3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos ha_pos (le_of_lt hx) (by norm_num)
    gcongr
  have hprod_deriv : ∀ x ∈ Set.Ici a,
      HasDerivAt (fun t : ℝ ↦ ((heavisideHalfDerivPos t : ℝ) : ℂ) * φ t)
        (((-(1 / (2 * Real.sqrt Real.pi)) * x ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * φ x +
          ((heavisideHalfDerivPos x : ℝ) : ℂ) * SchwartzMap.derivCLM ℂ ℂ φ x) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha_pos hx
    have h1 : HasDerivAt (fun t : ℝ ↦ ((heavisideHalfDerivPos t : ℝ) : ℂ))
        (((-(1 / (2 * Real.sqrt Real.pi)) * x ^ (-3 / 2 : ℝ) : ℝ) : ℂ)) x := by
      have hre : HasDerivAt heavisideHalfDerivPos
          (-(1 / (2 * Real.sqrt Real.pi)) * x ^ (-3 / 2 : ℝ)) x :=
        hasDerivAt_heavisideHalfDerivPos hx0
      exact HasDerivAt.ofReal_comp hre
    have h2 : HasDerivAt (φ : ℝ → ℂ) (SchwartzMap.derivCLM ℂ ℂ φ x) x :=
      (φ.differentiableAt (x := x)).hasDerivAt
    exact h1.mul h2
  have hlim0 : Tendsto (fun t : ℝ ↦ ((heavisideHalfDerivPos t : ℝ) : ℂ) * φ t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hφ0 : Tendsto (fun t : ℝ ↦ ‖φ t‖) atTop (𝓝 0) :=
      ((SchwartzMap.tendsto_cocompact φ).mono_left atTop_le_cocompact).norm.trans (by simp)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hφ0.const_mul (Real.sqrt Real.pi)⁻¹)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      heavisideHalfDerivPos_eq_rpow (lt_of_lt_of_le zero_lt_one ht), abs_of_nonneg (by positivity)]
    have hpow : t ^ (-1 / 2 : ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one ht (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    calc (Real.sqrt Real.pi)⁻¹ * t ^ (-1 / 2 : ℝ) * ‖φ t‖
        ≤ (Real.sqrt Real.pi)⁻¹ * 1 * ‖φ t‖ := by gcongr
      _ = (Real.sqrt Real.pi)⁻¹ * ‖φ t‖ := by ring
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hprod_deriv
    (hright_int.add hleft_int) hlim0
  rw [hφ_zero a le_rfl, mul_zero, sub_zero, integral_add hright_int hleft_int] at hftc
  have hstep1 : TemperedDistribution.derivCLM ℂ heavisideHalfDerivDist φ =
      -∫ x in Set.Ioi a, ((heavisideHalfDerivPos x : ℝ) : ℂ) * SchwartzMap.derivCLM ℂ ℂ φ x := by
    rw [TemperedDistribution.derivCLM_apply_apply, heavisideHalfDerivDist_apply]
    have hneg : ∫ x in Set.Ioi (0 : ℝ),
        ((heavisideHalfDerivPos x : ℝ) : ℂ) * (-(SchwartzMap.derivCLM ℂ ℂ φ)) x =
        -∫ x in Set.Ioi (0 : ℝ),
          ((heavisideHalfDerivPos x : ℝ) : ℂ) * SchwartzMap.derivCLM ℂ ℂ φ x := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp
    rw [hneg, hsplit, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_Ioi_heavisideHalfDerivPos_mul (SchwartzMap.derivCLM ℂ ℂ φ)).mono_set
        Set.Ioc_subset_Ioi_self) hleft_int]
    have hzero_ioc : ∫ x in Set.Ioc (0 : ℝ) a,
        ((heavisideHalfDerivPos x : ℝ) : ℂ) * SchwartzMap.derivCLM ℂ ℂ φ x = 0 := by
      rw [integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rw [hdφ_zero x hx.2, mul_zero]
    rw [hzero_ioc, zero_add]
  have hstep2 : ∫ x in Set.Ioi (0 : ℝ),
        ((-(1 / (2 * Real.sqrt Real.pi)) * x ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * φ x =
      ∫ x in Set.Ioi a,
        ((-(1 / (2 * Real.sqrt Real.pi)) * x ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * φ x := by
    have hzero_ioc : IntegrableOn
        (fun x : ℝ ↦ ((-(1 / (2 * Real.sqrt Real.pi)) * x ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * φ x)
        (Set.Ioc 0 a) := by
      refine (integrableOn_zero (s := Set.Ioc (0 : ℝ) a)).congr_fun (fun x hx ↦ ?_)
        measurableSet_Ioc
      rw [hφ_zero x hx.2, mul_zero]
    rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hzero_ioc
      hright_int,
      setIntegral_eq_zero_of_forall_eq_zero (fun x hx ↦ by rw [hφ_zero x hx.2, mul_zero]),
      zero_add]
  rw [hstep1, hstep2]
  exact (eq_neg_of_add_eq_zero_left hftc).symm

/-- The constant tempered distribution `x ↦ c` in `𝓢'(ℝ, ℂ)` (Section IV). -/
def constDist (c : ℂ) : 𝓢'(ℝ, ℂ) :=
  c • MeasureTheory.volume.toTemperedDistribution

@[simp]
theorem constDist_apply (c : ℂ) (φ : 𝓢(ℝ, ℂ)) :
    constDist c φ = c * ∫ x : ℝ, φ x := by
  rw [constDist, smul_apply, Measure.toTemperedDistribution_apply (volume : Measure ℝ) φ,
    smul_eq_mul]

/-- Fourier transform of a constant distribution `c` (Eq. (42)): `𝓕_phys [c] = 2π c δ₀`. -/
theorem fourierPhysCLM_constDist (c : ℂ) :
    TemperedDistribution.fourierPhysCLM ℝ ℂ (constDist c) =
      (2 * Real.pi * c) • TemperedDistribution.delta (0 : ℝ) := by
  rw [constDist, map_smul, fourierPhysCLM_volume, smul_smul, mul_comm c]

/-- Every constant tempered distribution vanishes in the Lizorkin dual `𝒵'(ℝ, ℂ)` because
Lizorkin test functions have vanishing zero-th moment (no reliance on the `k = 0` multiplier
convention). -/
theorem toLizorkin_constDist_eq_zero (c : ℂ) :
    TemperedDistribution.toLizorkin (constDist c) = 0 := by
  ext φ
  rw [TemperedDistribution.toLizorkin_apply, constDist, smul_apply,
    Measure.toTemperedDistribution_apply (volume : Measure ℝ) (φ : 𝓢(ℝ, ℂ)), zero_apply]
  have hmom := (SchwartzMap.mem_lizorkinSubmodule_iff.mp φ.2) 0 Fin.elim0
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at hmom
  rw [hmom, smul_zero]

/-- Genuine punctured-neighborhood vanishing `lim_{k → 0, k ≠ 0} (ik)^α = 0` for `α > 0`
(frequency-space basis of Eq. (43)). -/
theorem tendsto_fracDerivMultiplier_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fracDerivMultiplier α) (𝓝[≠] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have habs : Tendsto (fun k : ℝ ↦ |k| ^ α) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun k : ℝ ↦ |k| ^ α) 0 :=
      (Real.continuous_rpow_const hα.le).continuousAt.comp continuous_abs.continuousAt
    simpa [Real.zero_rpow hα.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine habs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have hm : 0 < -k := neg_pos.mpr hlt
    have hk_eq : k = -(-k) := (neg_neg k).symm
    conv_rhs => rw [hk_eq]
    rw [fracDerivMultiplier_of_neg α hm, norm_mul, Complex.norm_real, abs_of_neg hlt,
      Complex.norm_exp]
    have hre : (-Complex.I * (α : ℂ) * (Real.pi : ℂ) / 2).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one]
    change (-k) ^ α = ‖(-k) ^ α‖
    exact (Real.norm_of_nonneg (Real.rpow_nonneg hm.le α)).symm
  · rw [fracDerivMultiplier_of_pos α hgt, norm_mul, Complex.norm_real, abs_of_pos hgt,
      Complex.norm_exp]
    have hre : (Complex.I * (α : ℂ) * (Real.pi : ℂ) / 2).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one]
    change k ^ α = ‖k ^ α‖
    exact (Real.norm_of_nonneg (Real.rpow_nonneg hgt.le α)).symm

/-- Continuity of `fracDerivMultiplier α` at `k = 0` for `α > 0`. -/
theorem continuousAt_fracDerivMultiplier_zero {α : ℝ} (hα : 0 < α) :
    ContinuousAt (fracDerivMultiplier α) 0 := by
  rw [continuousAt_iff_punctured_nhds, fracDerivMultiplier_zero]
  exact tendsto_fracDerivMultiplier_zero hα

/-- Contrast witness at order `α = 0`: `lim_{k → 0, k ≠ 0} (ik)^0 = 1 ≠ 0`, confirming that the
vanishing in Eq. (43) depends genuinely on `0 < α` rather than the `k = 0` default value. -/
theorem tendsto_fracDerivMultiplier_zero_order_zero :
    Tendsto (fracDerivMultiplier 0) (𝓝[≠] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [fracDerivMultiplier_of_ne_zero 0 hk]; simp

/-- Frequency-space annihilation `(2π c) (ik)^α φ(k) → 0` as `k → 0` (`k ≠ 0`) for `α > 0`
(Eq. (43) paired against `𝓕_phys [c] = 2π c δ₀`). -/
theorem tendsto_fourierPhysCLM_constDist_multiplier_zero {α : ℝ} (hα : 0 < α) (c : ℂ)
    (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun k : ℝ ↦ (2 * Real.pi * c) * fracDerivMultiplier α k * φ k) (𝓝[≠] 0) (𝓝 0) := by
  have h1 := (tendsto_fracDerivMultiplier_zero hα).const_mul (2 * Real.pi * c)
  have h2 : Tendsto (φ : ℝ → ℂ) (𝓝[≠] 0) (𝓝 (φ 0)) :=
    (φ.continuous.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  simpa [mul_assoc] using h1.mul h2

/-- Fractional derivative of a constant function vanishes in `𝒵'(ℝ, ℂ)` for `α > 0` (Eq. (43)),
following directly from `toLizorkin_constDist_eq_zero` without invoking the `k = 0` default of
`fracDerivMultiplier`. -/
theorem lizorkinDistFracDeriv_constDist (c : ℂ) {α : ℝ} (_hα : 0 < α) :
    lizorkinDistFracDeriv α (TemperedDistribution.toLizorkin (constDist c)) = 0 := by
  rw [toLizorkin_constDist_eq_zero, map_zero]

private lemma norm_fracDerivMultiplier_of_pos_order {α : ℝ} (hα : 0 < α) (k : ℝ) :
    ‖fracDerivMultiplier α k‖ = |k| ^ α := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [Real.zero_rpow hα.ne']
  · rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hm : 0 < -k := neg_pos.mpr hlt
      have hk_eq : k = -(-k) := (neg_neg k).symm
      conv_lhs => rw [hk_eq]
      rw [fracDerivMultiplier_of_neg α hm, norm_mul, Complex.norm_real, abs_of_neg hlt,
        Complex.norm_exp]
      have hre : (-Complex.I * (α : ℂ) * (Real.pi : ℂ) / 2).re = 0 := by simp
      rw [hre, Real.exp_zero, mul_one]
      exact Real.norm_of_nonneg (Real.rpow_nonneg hm.le α)
    · rw [fracDerivMultiplier_of_pos α hgt, norm_mul, Complex.norm_real, abs_of_pos hgt,
        Complex.norm_exp]
      have hre : (Complex.I * (α : ℂ) * (Real.pi : ℂ) / 2).re = 0 := by simp
      rw [hre, Real.exp_zero, mul_one]
      exact Real.norm_of_nonneg (Real.rpow_nonneg hgt.le α)

private lemma integrable_rpow_abs_mul_exp_neg_sq {α : ℝ} (hα : 0 < α) :
    Integrable (fun u : ℝ ↦ |u| ^ α * Real.exp (-(u ^ 2))) := by
  let N : ℕ := Nat.ceil α
  have hdom_int : Integrable
      (fun u : ℝ ↦ (2 + (2 : ℝ) ^ N * (N.factorial : ℝ)) * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine hdom_int.mono' ((continuous_abs.rpow_const (fun _ ↦ Or.inr hα.le)).mul
      (Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2)))).aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)
  have hu_nn : 0 ≤ |u| ^ α := Real.rpow_nonneg (abs_nonneg u) α
  have hpow : |u| ^ α ≤ 2 + (u ^ 2) ^ N := by
    by_cases h1 : |u| ≤ 1
    · have := Real.rpow_le_one (abs_nonneg u) h1 hα.le
      linarith [pow_nonneg (sq_nonneg u) N]
    · have hlt : 1 < |u| := lt_of_not_ge h1
      have hleN : α ≤ (N : ℝ) := Nat.le_ceil α
      have h1' : |u| ^ α ≤ |u| ^ (N : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlt.le hleN
      rw [Real.rpow_natCast] at h1'
      have hsq : |u| ^ N ≤ |u| ^ (2 * N) := pow_le_pow_right₀ hlt.le (by omega)
      have h2n : |u| ^ (2 * N) = (u ^ 2) ^ N := by rw [pow_mul, sq_abs]
      linarith
  have hexp_bound : (u ^ 2) ^ N * Real.exp (-(u ^ 2) / 2) ≤ (2 : ℝ) ^ N * (N.factorial : ℝ) := by
    have hfac := Real.pow_div_factorial_le_exp (u ^ 2 / 2) (by positivity) N
    have hdiv : (u ^ 2 / 2) ^ N / (N.factorial : ℝ) =
        ((u ^ 2) ^ N / ((2 : ℝ) ^ N * (N.factorial : ℝ))) := by
      rw [div_pow]; ring
    rw [hdiv, div_le_iff₀ (by positivity)] at hfac
    have hpos : 0 < Real.exp (u ^ 2 / 2) := Real.exp_pos _
    rw [show -(u ^ 2) / 2 = -(u ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ hpos]
    calc (u ^ 2) ^ N ≤ Real.exp (u ^ 2 / 2) * ((2 : ℝ) ^ N * (N.factorial : ℝ)) := hfac
      _ = (2 : ℝ) ^ N * (N.factorial : ℝ) * Real.exp (u ^ 2 / 2) := by ring
  have hexp_split : Real.exp (-(u ^ 2)) =
      Real.exp (-(u ^ 2) / 2) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.norm_of_nonneg (mul_nonneg hu_nn (Real.exp_pos _).le)]
  calc |u| ^ α * Real.exp (-(u ^ 2))
      ≤ (2 + (u ^ 2) ^ N) * Real.exp (-(u ^ 2)) := by gcongr
    _ = 2 * Real.exp (-(u ^ 2)) + ((u ^ 2) ^ N * Real.exp (-(u ^ 2) / 2)) *
          Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
        rw [hexp_split]; ring
    _ ≤ 2 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) +
          ((2 : ℝ) ^ N * (N.factorial : ℝ)) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
        gcongr
        nlinarith [sq_nonneg u]
    _ = (2 + (2 : ℝ) ^ N * (N.factorial : ℝ)) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by ring

private lemma measurable_fracDerivMultiplier (α : ℝ) : Measurable (fracDerivMultiplier α) := by
  have hfun : fracDerivMultiplier α =
      fun k : ℝ ↦ if k = 0 then 0 else
        Complex.exp ((α : ℂ) * Complex.log (Complex.I * (k : ℂ))) :=
    funext fun k ↦ fracDerivMultiplier_def α k
  rw [hfun]
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.measurable_log.comp
      (measurable_const.mul Complex.continuous_ofReal.measurable)))

private lemma change_of_var_gaussian_mollifier (α : ℝ) (c : ℂ) (φ : 𝓢(ℝ, ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    (∫ k : ℝ, (2 * Real.pi * c) * fracDerivMultiplier α k *
        (((Real.sqrt Real.pi * ε)⁻¹ * Real.exp (-(k / ε) ^ 2) : ℝ) : ℂ) *
        SchwartzMap.fourierPhysInvCLM ℝ ℂ φ k) =
      (2 * Real.pi * c / (Real.sqrt Real.pi : ℂ)) *
        ∫ u : ℝ, fracDerivMultiplier α (ε * u) * ((Real.exp (-(u ^ 2)) : ℝ) : ℂ) *
          SchwartzMap.fourierPhysInvCLM ℝ ℂ φ (ε * u) := by
  let g : ℝ → ℂ := fun k ↦ (2 * Real.pi * c) * fracDerivMultiplier α k *
    (((Real.sqrt Real.pi * ε)⁻¹ * Real.exp (-(k / ε) ^ 2) : ℝ) : ℂ) *
    SchwartzMap.fourierPhysInvCLM ℝ ℂ φ k
  have hcomp := Measure.integral_comp_mul_left g ε
  have heq : (∫ k : ℝ, g k) = (ε : ℂ) * ∫ u : ℝ, g (ε * u) := by
    have h1 : (∫ k : ℝ, g (ε * k)) = (ε : ℂ)⁻¹ * ∫ k : ℝ, g k := by
      rw [hcomp, abs_inv, abs_of_pos hε, Complex.real_smul]; push_cast; rfl
    calc ∫ k : ℝ, g k = (ε : ℂ) * ((ε : ℂ)⁻¹ * ∫ k : ℝ, g k) := by
          field_simp [Complex.ofReal_ne_zero.mpr hε.ne']
      _ = (ε : ℂ) * ∫ u : ℝ, g (ε * u) := by rw [h1]
  rw [heq, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only [g]
  have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have heps : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hdiv : ε * u / ε = u := by field_simp [hε.ne']
  rw [hdiv]
  push_cast
  field_simp [hsqrt, heps]

/-- Genuine `𝓢'(ℝ, ℂ)` mollified Fourier-inversion vanishing for Eq. (43): regularizing
`𝓕_phys [c] = 2π c δ₀` by the Gaussian approximation `g_ε(k) = (√π ε)⁻¹ exp(-(k/ε)²)` and
multiplying by `(ik)^α` (`α > 0`), the inverse Fourier pairing against every `φ ∈ 𝓢(ℝ, ℂ)` tends
to `0` as `ε → 0⁺` (independently of the value of `(ik)^α` at `k = 0`). -/
theorem tendsto_constDist_mollified_zero {α : ℝ} (hα : 0 < α) (c : ℂ) (φ : 𝓢(ℝ, ℂ)) :
    Tendsto
      (fun ε : ℝ ↦ ∫ k : ℝ, (2 * Real.pi * c) * fracDerivMultiplier α k *
        (((Real.sqrt Real.pi * ε)⁻¹ * Real.exp (-(k / ε) ^ 2) : ℝ) : ℂ) *
        SchwartzMap.fourierPhysInvCLM ℝ ℂ φ k)
      (𝓝[>] 0) (𝓝 0) := by
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.fourierPhysInvCLM ℝ ℂ φ
  let F : ℝ → ℝ → ℂ := fun ε u ↦
    fracDerivMultiplier α (ε * u) * ((Real.exp (-(u ^ 2)) : ℝ) : ℂ) * ψ (ε * u)
  have hcongr : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ k : ℝ, (2 * Real.pi * c) * fracDerivMultiplier α k *
        (((Real.sqrt Real.pi * ε)⁻¹ * Real.exp (-(k / ε) ^ 2) : ℝ) : ℂ) * ψ k) =
        (2 * Real.pi * c / (Real.sqrt Real.pi : ℂ)) * ∫ u : ℝ, F ε u := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact change_of_var_gaussian_mollifier α c φ hε
  rw [tendsto_congr' hcongr]
  have hF_int : Tendsto (fun ε : ℝ ↦ ∫ u : ℝ, F ε u) (𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ (|u| ^ α * Real.exp (-(u ^ 2))) * SchwartzMap.seminorm ℝ 0 0 ψ)
      ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      have hmeas_mul : Measurable (fun u : ℝ ↦ fracDerivMultiplier α (ε * u)) :=
        (measurable_fracDerivMultiplier α).comp (measurable_const.mul measurable_id)
      have hmeas_exp : Measurable (fun u : ℝ ↦ ((Real.exp (-(u ^ 2)) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          (Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).measurable
      exact ((hmeas_mul.mul hmeas_exp).mul
        (ψ.continuous.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with ε hε
      refine Eventually.of_forall fun u ↦ ?_
      dsimp only [F]
      have hψ_le : ‖ψ (ε * u)‖ ≤ SchwartzMap.seminorm ℝ 0 0 ψ := by
        simpa [iteratedFDeriv_zero_eq_comp] using ψ.le_seminorm ℝ 0 0 (ε * u)
      have hm_le : ‖fracDerivMultiplier α (ε * u)‖ ≤ |u| ^ α := by
        rw [norm_fracDerivMultiplier_of_pos_order hα, abs_mul, abs_of_pos hε.1,
          Real.mul_rpow hε.1.le (abs_nonneg u)]
        calc ε ^ α * |u| ^ α ≤ 1 * |u| ^ α := by
              gcongr
              exact Real.rpow_le_one hε.1.le hε.2.le hα.le
          _ = |u| ^ α := one_mul _
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hm_le (Real.exp_pos _).le)
        hψ_le (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg (abs_nonneg u) α) (Real.exp_pos _).le)
    · exact (integrable_rpow_abs_mul_exp_neg_sq hα).mul_const _
    · refine Eventually.of_forall fun u ↦ ?_
      dsimp only [F]
      have hmul : Tendsto (fun ε : ℝ ↦ ε * u) (𝓝[>] 0) (𝓝 0) := by
        have := ((continuous_id.mul_const u).continuousAt (x := 0)).tendsto
        simpa using this.mono_left nhdsWithin_le_nhds
      have hm_lim : Tendsto (fun ε : ℝ ↦ fracDerivMultiplier α (ε * u)) (𝓝[>] 0) (𝓝 0) := by
        have h := (continuousAt_fracDerivMultiplier_zero hα).tendsto.comp hmul
        rw [fracDerivMultiplier_zero] at h
        exact h
      have hψ_lim : Tendsto (fun ε : ℝ ↦ ψ (ε * u)) (𝓝[>] 0) (𝓝 (ψ 0)) :=
        ψ.continuous.continuousAt.tendsto.comp hmul
      convert (hm_lim.mul_const ((Real.exp (-(u ^ 2)) : ℝ) : ℂ)).mul hψ_lim using 2
      simp
  simpa using hF_int.const_mul (2 * Real.pi * c / (Real.sqrt Real.pi : ℂ))

/-- Contrast witness in `𝓢'(ℝ, ℂ)` at order `α = 0`: under the same Gaussian mollification of
`𝓕_phys [c] = 2π c δ₀`, multiplying by `(ik)^0` recovers `constDist c φ` as `ε → 0⁺`. -/
theorem tendsto_constDist_mollified_order_zero (c : ℂ) (φ : 𝓢(ℝ, ℂ)) :
    Tendsto
      (fun ε : ℝ ↦ ∫ k : ℝ, (2 * Real.pi * c) * fracDerivMultiplier 0 k *
        (((Real.sqrt Real.pi * ε)⁻¹ * Real.exp (-(k / ε) ^ 2) : ℝ) : ℂ) *
        SchwartzMap.fourierPhysInvCLM ℝ ℂ φ k)
      (𝓝[>] 0) (𝓝 (constDist c φ)) := by
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.fourierPhysInvCLM ℝ ℂ φ
  let F : ℝ → ℝ → ℂ := fun ε u ↦
    fracDerivMultiplier 0 (ε * u) * ((Real.exp (-(u ^ 2)) : ℝ) : ℂ) * ψ (ε * u)
  have hcongr : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ k : ℝ, (2 * Real.pi * c) * fracDerivMultiplier 0 k *
        (((Real.sqrt Real.pi * ε)⁻¹ * Real.exp (-(k / ε) ^ 2) : ℝ) : ℂ) * ψ k) =
        (2 * Real.pi * c / (Real.sqrt Real.pi : ℂ)) * ∫ u : ℝ, F ε u := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact change_of_var_gaussian_mollifier 0 c φ hε
  rw [tendsto_congr' hcongr]
  have hF_int : Tendsto (fun ε : ℝ ↦ ∫ u : ℝ, F ε u) (𝓝[>] 0)
      (𝓝 (∫ u : ℝ, ((Real.exp (-(u ^ 2)) : ℝ) : ℂ) * ψ 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ Real.exp (-(u ^ 2)) * SchwartzMap.seminorm ℝ 0 0 ψ) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      have hmeas_mul : Measurable (fun u : ℝ ↦ fracDerivMultiplier 0 (ε * u)) :=
        (measurable_fracDerivMultiplier 0).comp (measurable_const.mul measurable_id)
      have hmeas_exp : Measurable (fun u : ℝ ↦ ((Real.exp (-(u ^ 2)) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          (Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).measurable
      exact ((hmeas_mul.mul hmeas_exp).mul
        (ψ.continuous.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu
      dsimp only [F]
      have hne : ε * u ≠ 0 := mul_ne_zero hε.ne' hu
      have hm1 : fracDerivMultiplier 0 (ε * u) = 1 := by
        rw [fracDerivMultiplier_of_ne_zero 0 hne]; simp
      have hψ_le : ‖ψ (ε * u)‖ ≤ SchwartzMap.seminorm ℝ 0 0 ψ := by
        simpa [iteratedFDeriv_zero_eq_comp] using ψ.le_seminorm ℝ 0 0 (ε * u)
      rw [hm1, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left hψ_le (Real.exp_pos _).le
    · have hexp : (fun u : ℝ ↦ Real.exp (-(u ^ 2)) * SchwartzMap.seminorm ℝ 0 0 ψ) =
          fun u : ℝ ↦ Real.exp (-1 * u ^ 2) * SchwartzMap.seminorm ℝ 0 0 ψ := by
        ext u; ring_nf
      rw [hexp]
      exact (integrable_exp_neg_mul_sq zero_lt_one).mul_const _
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu
      dsimp only [F]
      have hm_lim : Tendsto (fun ε : ℝ ↦ fracDerivMultiplier 0 (ε * u)) (𝓝[>] 0) (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [fracDerivMultiplier_of_ne_zero 0 (mul_ne_zero hε.ne' hu)]; simp
      have hmul : Tendsto (fun ε : ℝ ↦ ε * u) (𝓝[>] 0) (𝓝 0) := by
        have := ((continuous_id.mul_const u).continuousAt (x := 0)).tendsto
        simpa using this.mono_left nhdsWithin_le_nhds
      have hψ_lim : Tendsto (fun ε : ℝ ↦ ψ (ε * u)) (𝓝[>] 0) (𝓝 (ψ 0)) :=
        ψ.continuous.continuousAt.tendsto.comp hmul
      convert (hm_lim.mul_const ((Real.exp (-(u ^ 2)) : ℝ) : ℂ)).mul hψ_lim using 2
      simp
  have hgauss : (∫ u : ℝ, ((Real.exp (-(u ^ 2)) : ℝ) : ℂ) * ψ 0) =
      (Real.sqrt Real.pi : ℂ) * ψ 0 := by
    rw [integral_mul_const, integral_complex_ofReal]
    have hg := integral_gaussian (1 : ℝ)
    simp only [div_one] at hg
    rw [show (fun u : ℝ ↦ Real.exp (-(u ^ 2))) = (fun u : ℝ ↦ Real.exp (-1 * u ^ 2)) by
      ext u; ring_nf, hg]
  have hψ0 : ψ 0 = (2 * Real.pi : ℂ)⁻¹ * ∫ x : ℝ, φ x := by
    dsimp only [ψ]
    rw [SchwartzMap.fourierPhysInvCLM_apply_eq_integral]
    simp [Module.finrank_self, Complex.real_smul]
  have htarget : (2 * Real.pi * c / (Real.sqrt Real.pi : ℂ)) * ((Real.sqrt Real.pi : ℂ) * ψ 0) =
      constDist c φ := by
    have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    rw [hψ0, constDist_apply]
    field_simp [hsqrt, hpi]
  rw [← htarget]
  exact (hF_int.const_mul (2 * Real.pi * c / (Real.sqrt Real.pi : ℂ))).trans (by rw [hgauss])

/-- Fourier transform of the monomial distribution `x^n` (Eq. (44)):
`𝓕_phys [x^n] = 2π i^n (d^n/dk^n) δ₀`. -/
theorem fourierPhysCLM_monomialDist (n : ℕ) :
    TemperedDistribution.fourierPhysCLM ℝ ℂ
        (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ) ^ n)
          MeasureTheory.volume.toTemperedDistribution) =
      (2 * Real.pi : ℂ) • (Complex.I ^ n •
        ((TemperedDistribution.derivCLM ℂ)^[n] (TemperedDistribution.delta (0 : ℝ)))) := by
  rw [fourierPhysCLM_smul_coord_pow, fourierPhysCLM_volume]
  have hcomm : ∀ k : ℕ, ((TemperedDistribution.derivCLM ℂ)^[k])
      ((2 * Real.pi : ℂ) • TemperedDistribution.delta (0 : ℝ)) =
      (2 * Real.pi : ℂ) •
        ((TemperedDistribution.derivCLM ℂ)^[k] (TemperedDistribution.delta (0 : ℝ))) := by
    intro k; induction k with
    | zero => simp
    | succ k ihk => rw [Function.iterate_succ_apply', ihk, map_smul, Function.iterate_succ_apply']
  rw [hcomm, smul_comm]

private lemma smul_coord_derivCLM (u : 𝓢'(ℝ, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (fun k : ℝ ↦ (k : ℂ)) (TemperedDistribution.derivCLM ℂ u) =
      TemperedDistribution.derivCLM ℂ
        (TemperedDistribution.smulLeftCLM ℂ (fun k : ℝ ↦ (k : ℂ)) u) - u := by
  ext φ
  rw [TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.derivCLM_apply_apply,
    sub_apply, TemperedDistribution.derivCLM_apply_apply,
    TemperedDistribution.smulLeftCLM_apply_apply]
  have hderiv : SchwartzMap.derivCLM ℂ ℂ
      (SchwartzMap.smulLeftCLM ℂ (fun k : ℝ ↦ (k : ℂ)) φ) =
      φ + SchwartzMap.smulLeftCLM ℂ (fun k : ℝ ↦ (k : ℂ)) (SchwartzMap.derivCLM ℂ ℂ φ) := by
    ext x
    have hk : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hφ : HasDerivAt (φ : ℝ → ℂ) (SchwartzMap.derivCLM ℂ ℂ φ x) x := φ.hasDerivAt x
    have hmul : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * φ t)
        (1 * φ x + (x : ℂ) * SchwartzMap.derivCLM ℂ ℂ φ x) x := hk.mul hφ
    change deriv (fun t : ℝ ↦ (SchwartzMap.smulLeftCLM ℂ (fun k : ℝ ↦ (k : ℂ)) φ) t) x = _
    have hfun : (fun t : ℝ ↦ (SchwartzMap.smulLeftCLM ℂ (fun k : ℝ ↦ (k : ℂ)) φ) t) =
        fun t : ℝ ↦ (t : ℂ) * φ t := by
      ext t; rw [SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_coord_complex]; rfl
    rw [hfun, hmul.deriv, one_mul, add_apply,
      SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_coord_complex, smul_eq_mul]
  rw [hderiv]
  simp only [map_neg, map_add]
  ring

private lemma smul_coord_iterated_derivCLM_delta_zero (n : ℕ) :
    TemperedDistribution.smulLeftCLM ℂ (fun k : ℝ ↦ (k : ℂ))
        ((TemperedDistribution.derivCLM ℂ)^[n] (TemperedDistribution.delta (0 : ℝ))) =
      if n = 0 then 0 else (-(n : ℂ)) •
        ((TemperedDistribution.derivCLM ℂ)^[n - 1] (TemperedDistribution.delta (0 : ℝ))) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply, ↓reduceIte]
    ext φ
    rw [TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.delta_apply,
      SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_coord_complex]
    simp
  | succ n ihn =>
    rw [Function.iterate_succ_apply', smul_coord_derivCLM, ihn]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hn : n = 0
    · subst hn
      simp [Function.iterate_zero_apply]
    · simp only [hn, ↓reduceIte, map_smul]
      have hsucc : n = (n - 1) + 1 := (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hn)).symm
      have hstep : TemperedDistribution.derivCLM ℂ
          ((TemperedDistribution.derivCLM ℂ)^[n - 1] (TemperedDistribution.delta (0 : ℝ))) =
          (TemperedDistribution.derivCLM ℂ)^[n] (TemperedDistribution.delta (0 : ℝ)) := by
        conv_rhs => rw [hsucc, Function.iterate_succ_apply']
      rw [hstep]
      ext φ
      simp only [sub_apply, smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring

/-- Coordinate power identity for derivatives of the Dirac delta distribution (Eq. (45)):
`k^m • δ₀^{(n)} = (-1)^m (n! / (n - m)!) • δ₀^{(n - m)}` for `m ≤ n`. -/
theorem smul_coord_pow_iterated_derivCLM_delta_zero {m n : ℕ} (hmn : m ≤ n) :
    TemperedDistribution.smulLeftCLM ℂ (fun k : ℝ ↦ (k : ℂ) ^ m)
        ((TemperedDistribution.derivCLM ℂ)^[n] (TemperedDistribution.delta (0 : ℝ))) =
      ((-1 : ℂ) ^ m * ((n.factorial / (n - m).factorial : ℕ) : ℂ)) •
        ((TemperedDistribution.derivCLM ℂ)^[n - m] (TemperedDistribution.delta (0 : ℝ))) := by
  induction m generalizing n with
  | zero =>
    have h1 : (fun k : ℝ ↦ (k : ℂ) ^ 0) = fun _ ↦ (1 : ℂ) := funext fun _ ↦ pow_zero _
    rw [h1, TemperedDistribution.smulLeftCLM_const (F := ℂ) (1 : ℂ), one_smul, pow_zero,
      Nat.sub_zero, Nat.div_self (Nat.factorial_pos n), Nat.cast_one, mul_one, one_smul]
  | succ m ihm =>
    have hm1 : m ≤ n := by omega
    have hpow : (fun k : ℝ ↦ (k : ℂ) ^ (m + 1)) =
        (fun k : ℝ ↦ (k : ℂ)) * (fun k : ℝ ↦ (k : ℂ) ^ m) :=
      funext fun k ↦ pow_succ' (k : ℂ) m
    rw [hpow, ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
      hasTemperateGrowth_coord_complex (hasTemperateGrowth_coord_pow m),
      smul_coord_iterated_derivCLM_delta_zero n]
    have hn_pos : n ≠ 0 := by omega
    simp only [hn_pos, ↓reduceIte, map_smul, ihm (by omega : m ≤ n - 1)]
    rw [show n - 1 - m = n - (m + 1) by omega, smul_smul]
    congr 1
    have hdvd1 : (n - (m + 1)).factorial ∣ (n - 1).factorial :=
      Nat.factorial_dvd_factorial (by omega)
    have hfacn : n.factorial = n * (n - 1).factorial := by
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hn_pos)]
      rw [Nat.factorial_succ, Nat.pred_eq_sub_one,
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn_pos)]
    have hdiv_rel : n * ((n - 1).factorial / (n - (m + 1)).factorial) =
        n.factorial / (n - (m + 1)).factorial := by
      have h1 : (n - 1).factorial / (n - (m + 1)).factorial * (n - (m + 1)).factorial =
          (n - 1).factorial := Nat.div_mul_cancel hdvd1
      have h2 : n.factorial / (n - (m + 1)).factorial * (n - (m + 1)).factorial =
          n.factorial := Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
      have hpos : 0 < (n - (m + 1)).factorial := Nat.factorial_pos _
      nlinarith
    have hcast : ((n : ℂ) * (((n - 1).factorial / (n - (m + 1)).factorial : ℕ) : ℂ)) =
        ((n.factorial / (n - (m + 1)).factorial : ℕ) : ℂ) := by
      exact_mod_cast hdiv_rel
    calc -(n : ℂ) * ((-1 : ℂ) ^ m * (((n - 1).factorial / (n - (m + 1)).factorial : ℕ) : ℂ))
        = (-1 : ℂ) ^ (m + 1) *
            ((n : ℂ) * (((n - 1).factorial / (n - (m + 1)).factorial : ℕ) : ℂ)) := by
          rw [pow_succ]; ring
      _ = (-1 : ℂ) ^ (m + 1) * ((n.factorial / (n - (m + 1)).factorial : ℕ) : ℂ) := by
          rw [hcast]

/-- Coordinate power identity for derivatives of the Dirac delta distribution when `n < m`:
`k^m • δ₀^{(n)} = 0`. -/
theorem smul_coord_pow_iterated_derivCLM_delta_zero_of_lt {m n : ℕ} (hnm : n < m) :
    TemperedDistribution.smulLeftCLM ℂ (fun k : ℝ ↦ (k : ℂ) ^ m)
        ((TemperedDistribution.derivCLM ℂ)^[n] (TemperedDistribution.delta (0 : ℝ))) = 0 := by
  have hle : n + 1 ≤ m := hnm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hpow : (fun k : ℝ ↦ (k : ℂ) ^ (n + 1 + r)) =
      ((fun k : ℝ ↦ (k : ℂ) ^ n) * (fun k : ℝ ↦ (k : ℂ))) *
        (fun k : ℝ ↦ (k : ℂ) ^ r) := by
    ext k; simp only [Pi.mul_apply]; ring
  rw [hpow,
    ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
      ((hasTemperateGrowth_coord_pow n).mul hasTemperateGrowth_coord_complex)
      (hasTemperateGrowth_coord_pow r),
    ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_coord_pow n)
      hasTemperateGrowth_coord_complex,
    smul_coord_pow_iterated_derivCLM_delta_zero (m := n) (n := n) le_rfl, map_smul, map_smul,
    smul_coord_iterated_derivCLM_delta_zero (n - n)]
  simp

/-- Distributional `m`-th derivative of the monomial distribution `x^n` in `𝓢'(ℝ, ℂ)` for `m ≤ n`
(Eq. (45)): `(d^m/dx^m) x^n = (n! / (n - m)!) x^{n - m}`. -/
theorem iterated_derivCLM_monomialDist {m n : ℕ} (hmn : m ≤ n) :
    (TemperedDistribution.derivCLM ℂ)^[m]
        (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ) ^ n)
          MeasureTheory.volume.toTemperedDistribution) =
      (((n.factorial / (n - m).factorial : ℕ) : ℂ)) •
        (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ) ^ (n - m))
          MeasureTheory.volume.toTemperedDistribution) := by
  rw [← TemperedDistribution.fourierPhysInvCLM_fourierPhysCLM ℝ ℂ
    ((TemperedDistribution.derivCLM ℂ)^[m] _),
    ← TemperedDistribution.fourierPhysInvCLM_fourierPhysCLM ℝ ℂ (_ • _)]
  congr 1
  rw [fourierPhysCLM_iterated_derivCLM, fourierPhysCLM_monomialDist]
  conv_rhs => rw [map_smul, fourierPhysCLM_monomialDist]
  have hpow : (fun k : ℝ ↦ (Complex.I * (k : ℂ)) ^ m) =
      (fun k : ℝ ↦ (k : ℂ) ^ m) * (fun _ : ℝ ↦ Complex.I ^ m) := by
    ext k; rw [Pi.mul_apply, mul_pow, mul_comm]
  rw [map_smul, map_smul, hpow,
    ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_coord_pow m)
      (Function.HasTemperateGrowth.const (Complex.I ^ m)),
    TemperedDistribution.smulLeftCLM_const,
    smul_coord_pow_iterated_derivCLM_delta_zero hmn]
  have hI : Complex.I ^ m * Complex.I ^ n * (-1 : ℂ) ^ m = Complex.I ^ (n - m) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [show m + d - m = d by omega, pow_add]
    calc Complex.I ^ m * (Complex.I ^ m * Complex.I ^ d) * (-1 : ℂ) ^ m
        = (Complex.I ^ 2 * (-1 : ℂ)) ^ m * Complex.I ^ d := by
          rw [mul_pow, ← pow_mul, pow_mul]; ring
      _ = Complex.I ^ d := by simp [Complex.I_sq]
  ext φ
  simp only [smul_apply, smul_eq_mul]
  calc (2 * (Real.pi : ℂ)) * (Complex.I ^ n * (Complex.I ^ m *
          (((-1 : ℂ) ^ m * ((n.factorial / (n - m).factorial : ℕ) : ℂ)) *
            ((TemperedDistribution.derivCLM ℂ)^[n - m] (TemperedDistribution.delta (0 : ℝ))) φ)))
      = ((n.factorial / (n - m).factorial : ℕ) : ℂ) * ((2 * (Real.pi : ℂ)) *
          ((Complex.I ^ m * Complex.I ^ n * (-1 : ℂ) ^ m) *
            ((TemperedDistribution.derivCLM ℂ)^[n - m]
              (TemperedDistribution.delta (0 : ℝ))) φ)) := by ring
    _ = ((n.factorial / (n - m).factorial : ℕ) : ℂ) * ((2 * (Real.pi : ℂ)) *
          (Complex.I ^ (n - m) *
            ((TemperedDistribution.derivCLM ℂ)^[n - m]
              (TemperedDistribution.delta (0 : ℝ))) φ)) := by rw [hI]

/-- Distributional `m`-th derivative of `x^n` in `𝓢'(ℝ, ℂ)` vanishes when `n < m`. -/
theorem iterated_derivCLM_monomialDist_of_lt {m n : ℕ} (hnm : n < m) :
    (TemperedDistribution.derivCLM ℂ)^[m]
        (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ) ^ n)
          MeasureTheory.volume.toTemperedDistribution) = 0 := by
  rw [← TemperedDistribution.fourierPhysInvCLM_fourierPhysCLM ℝ ℂ
    ((TemperedDistribution.derivCLM ℂ)^[m] _)]
  have hzero : TemperedDistribution.fourierPhysCLM ℝ ℂ
      ((TemperedDistribution.derivCLM ℂ)^[m]
        (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ) ^ n)
          MeasureTheory.volume.toTemperedDistribution)) = 0 := by
    rw [fourierPhysCLM_iterated_derivCLM, fourierPhysCLM_monomialDist]
    have hpow : (fun k : ℝ ↦ (Complex.I * (k : ℂ)) ^ m) =
        (fun k : ℝ ↦ (k : ℂ) ^ m) * (fun _ : ℝ ↦ Complex.I ^ m) := by
      ext k; rw [Pi.mul_apply, mul_pow, mul_comm]
    rw [map_smul, map_smul, hpow,
      ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_coord_pow m)
        (Function.HasTemperateGrowth.const (Complex.I ^ m)),
      TemperedDistribution.smulLeftCLM_const,
      smul_coord_pow_iterated_derivCLM_delta_zero_of_lt hnm, smul_zero, smul_zero, smul_zero]
  rw [hzero, map_zero]

/-- Integer-order derivative of `x^n` for `m ≤ n` (Eq. (45)):
`(d^m/dx^m) x^n = (n! / (n - m)!) x^{n - m}`. -/
theorem iteratedDeriv_real_pow {m n : ℕ} (hmn : m ≤ n) (x : ℝ) :
    iteratedDeriv m (fun t : ℝ ↦ t ^ n) x =
      ((n.factorial / (n - m).factorial : ℕ) : ℝ) * x ^ (n - m) := by
  rw [iteratedDeriv_pow, Nat.descFactorial_eq_div hmn]

/-- Integer-order derivative of `x^{-n}` for `1 ≤ n` and `x ≠ 0` (Eq. (47)):
`(d^m/dx^m) x^{-n} = (-1)^m ((n + m - 1)! / (n - 1)!) x^{-(n + m)}`. -/
theorem iteratedDeriv_real_zpow_neg {m n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv m (fun t : ℝ ↦ t ^ (-(n : ℤ))) x =
      (-1 : ℝ) ^ m * (((n + m - 1).factorial / (n - 1).factorial : ℕ) : ℝ) *
        x ^ (-((n + m : ℕ) : ℤ)) := by
  have hprod : (∏ i ∈ Finset.range m, (-(n : ℝ) - (i : ℝ))) =
      (-1 : ℝ) ^ m * (((n + m - 1).factorial / (n - 1).factorial : ℕ) : ℝ) := by
    induction m with
    | zero => simp [Nat.div_self (Nat.factorial_pos _)]
    | succ m ihm =>
      rw [Finset.prod_range_succ, ihm]
      have hdiv : ((n - 1).factorial) ∣ (n + m - 1).factorial :=
        Nat.factorial_dvd_factorial (by omega)
      have hfac : (n + (m + 1) - 1).factorial = (n + m) * (n + m - 1).factorial := by
        have heq : n + (m + 1) - 1 = (n + m - 1) + 1 := by omega
        have hsucc : n + m = (n + m - 1) + 1 := by omega
        rw [heq, Nat.factorial_succ, ← hsucc]
      rw [hfac, Nat.mul_div_assoc _ hdiv, Nat.cast_mul, pow_succ]
      push_cast; ring
  have hU : IsOpen ({0} : Set ℝ)ᶜ := isClosed_singleton.isOpen_compl
  have h := iteratedDerivWithin_zpow (-(n : ℤ)) m hU hx
  rw [iteratedDerivWithin_of_isOpen hU hx] at h
  dsimp only at h
  push_cast at h
  have hexp : -(n : ℤ) - (m : ℤ) = -((n + m : ℕ) : ℤ) := by push_cast; ring
  rw [h, hexp, hprod]

end Papers.arxiv_1912_11614
