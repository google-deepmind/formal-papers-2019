module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicholas M. Boffi and Jean-Jacques E. Slotine, "Implicit Regularization and Momentum Algorithms in
Nonlinearly Parameterized Adaptive Control and Prediction", arXiv:1912.13154v7 (v7),
https://arxiv.org/abs/1912.13154; Neural Computation (2021) 33(3):590-673,
DOI: 10.1162/neco_a_01360 (https://doi.org/10.1162/neco_a_01360). Copyright (c) 2019-2023 Nicholas
M. Boffi and Jean-Jacques E. Slotine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties per Section 5
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/


public import PaperLib.Analysis.ODE.BarbalatSplit
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Barbalat's Lemma, Lyapunov Integral Extraction, and First-Order Filter Calculus

This module formalizes the foundational analytical and low-pass filter machinery for Boffi and
Slotine, *Implicit Regularization and Momentum Algorithms in Nonlinearly Parameterized Adaptive
Control and Prediction* (`arXiv:1912.13154v7`), verified under standard Lean axioms:

1. **Barbalat's Lemma (Appendix C, Lemma C.1)**: the improper-integral form on Hilbert spaces,
   the bounded-$L^1$-integral form, the integrable-and-uniformly-continuous form, and the
   $L^2 \cap L^\infty$ with bounded derivative corollary used throughout.
2. **First-order low-pass filter calculus (Section 2.1, Appendix C, Lemma C.2)**: for
   $\dot{s} = -\eta s + \tilde{f}$ ($\eta > 0$), explicit variation of constants,
   Cauchy–Schwarz $L^\infty$ bound, energy-identity $L^2$ bound, and asymptotic vanishing from
   $L^2$ inputs alone (`firstOrderFilter_tendsto_zero_of_L2`).

All declarations live in `namespace Papers.arxiv_1912_13154`.

## Main declarations

- `barbalat_improper_tendsto_zero`, `barbalat_abs_integral_bdd_tendsto_zero`,
  `barbalat_tendsto_zero`: Barbalat's lemma (Lemma C.1).
- `uniformContinuousOn_of_hasDerivAt_norm_le`, `barbalat_sq_tendsto_zero`,
  `barbalat_scalar_sq_tendsto_zero`: $L^2 \cap L^\infty$ with bounded derivative implies vanishing
  at $+\infty$.
- `lyapunov_integral_le_of_deriv_le`, `lyapunov_nonneg_antitone_and_integrableOn`,
  `integrableOn_of_le_const_mul`, `integral_sq_le_of_const_mul_le`: Lyapunov decay integral bounds.
- `firstOrderFilter_variationOfConstants`, `firstOrderFilter_abs_le_exp_add_sqrt`,
  `firstOrderFilter_abs_le_of_integral_sq`, `firstOrderFilter_integral_sq_le`,
  `firstOrderFilter_bdd_of_bdd`, `firstOrderFilter_tendsto_zero`,
  `firstOrderFilter_tendsto_zero_of_L2`: low-pass filter calculus (Section 2.1 and Lemma C.2).

## Source correspondence

All references are to `arXiv:1912.13154v7`:
- Section 2.1: `firstOrderFilter_bdd_of_bdd`, `firstOrderFilter_tendsto_zero`.
- Appendix C (Lemmas C.1 and C.2): `barbalat_improper_tendsto_zero`,
  `barbalat_abs_integral_bdd_tendsto_zero`, `barbalat_tendsto_zero`, `barbalat_sq_tendsto_zero`,
  `firstOrderFilter_variationOfConstants`, `firstOrderFilter_abs_le_of_integral_sq`,
  `firstOrderFilter_integral_sq_le`, `firstOrderFilter_tendsto_zero_of_L2`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_1912_13154

/-! ### 1. Barbalat's Lemma and Lyapunov Integral Extraction -/

section Barbalat

/-- **Improper-integral Barbalat's Lemma** (Lemma C.1, label: `lem:barbalat`): if `x : ℝ → E` into
a real Hilbert space is uniformly continuous on `[0, ∞)` and the improper integral
`lim_{t → ∞} ∫₀ᵗ x(τ) dτ = I` converges, then `x t → 0` as `t → ∞` (without assuming
`‖x‖ ∈ L¹([0, ∞))`). -/
theorem barbalat_improper_tendsto_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {x : ℝ → E} {I : E}
    (hx_uc : UniformContinuousOn x (Ici (0 : ℝ)))
    (hx_int : Tendsto (fun t ↦ ∫ τ in (0 : ℝ)..t, x τ) atTop (𝓝 I)) :
    Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp hx_uc (ε / 2) (half_pos hε)
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hx_int (ε * δ / 8) (by positivity)
  have hx_cont : ContinuousOn x (Ici (0 : ℝ)) := hx_uc.continuousOn
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  by_contra hnot
  have hge : ε ≤ ‖x t‖ := not_lt.mp (by simpa [dist_zero_right] using hnot)
  have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
  have htT : T ≤ t := (le_max_left T 0).trans ht
  have hpos_norm : 0 < ‖x t‖ := hε.trans_le hge
  set t' := t + δ / 2
  have htt' : t ≤ t' := by dsimp [t']; linarith
  have ht'T : T ≤ t' := htT.trans htt'
  have hint_0t : IntervalIntegrable x volume 0 t :=
    (hx_cont.mono (fun _ (hs : _ ∈ Icc (0 : ℝ) t) ↦ hs.1)).intervalIntegrable_of_Icc ht0
  have hint_tt' : IntervalIntegrable x volume t t' :=
    (hx_cont.mono (fun _ (hs : _ ∈ Icc t t') ↦ ht0.trans hs.1)).intervalIntegrable_of_Icc htt'
  have hsplit : (∫ τ in (0 : ℝ)..t', x τ) - (∫ τ in (0 : ℝ)..t, x τ) = ∫ τ in t..t', x τ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0t hint_tt']
    abel
  have hdiff_lt : ‖∫ τ in t..t', x τ‖ < ε * δ / 4 := by
    rw [← hsplit]
    have h1 : ‖(∫ τ in (0 : ℝ)..t', x τ) - I‖ < ε * δ / 8 := by
      simpa [dist_eq_norm] using hT t' ht'T
    have h2 : ‖(∫ τ in (0 : ℝ)..t, x τ) - I‖ < ε * δ / 8 := by
      simpa [dist_eq_norm] using hT t htT
    calc ‖(∫ τ in (0 : ℝ)..t', x τ) - (∫ τ in (0 : ℝ)..t, x τ)‖
        = ‖((∫ τ in (0 : ℝ)..t', x τ) - I) - ((∫ τ in (0 : ℝ)..t, x τ) - I)‖ := by abel_nf
      _ ≤ ‖(∫ τ in (0 : ℝ)..t', x τ) - I‖ + ‖(∫ τ in (0 : ℝ)..t, x τ) - I‖ := norm_sub_le _ _
      _ < ε * δ / 8 + ε * δ / 8 := add_lt_add h1 h2
      _ = ε * δ / 4 := by ring
  let L : E →L[ℝ] ℝ := innerSL ℝ (x t)
  have hcomm : ⟪x t, ∫ τ in t..t', x τ⟫ = ∫ τ in t..t', ⟪x t, x τ⟫ := by
    simpa [L] using (L.intervalIntegral_comp_comm hint_tt').symm
  have hupper : ⟪x t, ∫ τ in t..t', x τ⟫ < ‖x t‖ * (ε * δ / 4) :=
    (real_inner_le_norm _ _).trans_lt (mul_lt_mul_of_pos_left hdiff_lt hpos_norm)
  have hpw : ∀ τ ∈ Icc t t', ‖x t‖ * (ε / 2) ≤ ⟪x t, x τ⟫ := fun τ hτ ↦ by
    have hdist : dist τ t < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
      dsimp [t'] at hτ
      linarith [hτ.2]
    have hclose : ‖x τ - x t‖ < ε / 2 := by
      simpa [dist_eq_norm] using huc τ (ht0.trans hτ.1) t ht0 hdist
    have hdecomp : ⟪x t, x τ⟫ = ‖x t‖ ^ 2 + ⟪x t, x τ - x t⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
    have hcs : -⟪x t, x τ - x t⟫ ≤ ‖x t‖ * (ε / 2) := by
      have h1 : |-⟪x t, x τ - x t⟫| ≤ ‖x t‖ * ‖x τ - x t‖ := by
        rw [abs_neg]; exact abs_real_inner_le_norm _ _
      exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hclose.le hpos_norm.le))
    nlinarith [mul_le_mul_of_nonneg_left hge hpos_norm.le]
  have hint_inner : IntervalIntegrable (fun τ ↦ ⟪x t, x τ⟫) volume t t' :=
    (L.continuous.comp_continuousOn
      (hx_cont.mono fun _ (hs : _ ∈ Icc t t') ↦ ht0.trans hs.1)).intervalIntegrable_of_Icc htt'
  have hlower : ‖x t‖ * (ε * δ / 4) ≤ ∫ τ in t..t', ⟪x t, x τ⟫ := by
    have hmono := intervalIntegral.integral_mono_on htt'
      intervalIntegrable_const hint_inner hpw
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlen : (t' - t) * (‖x t‖ * (ε / 2)) = ‖x t‖ * (ε * δ / 4) := by dsimp [t']; ring
    linarith
  linarith

/-- **Barbalat's Lemma** (bounded finite-horizon `L¹` integral form, Lemma C.1,
label: `lem:barbalat`): if `x : ℝ → E` is uniformly continuous on `[0, ∞)` and
`∫₀ᵗ ‖x τ‖ dτ ≤ C` for all `t ≥ 0` (equivalently `lim_{t → ∞} ∫₀ᵗ ‖x τ‖ dτ < ∞`), then `x` is
integrable on `[0, ∞)` and `x t → 0` as `t → ∞`. -/
theorem barbalat_abs_integral_bdd_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    {x : ℝ → E} {C : ℝ}
    (hx_uc : UniformContinuousOn x (Ici (0 : ℝ)))
    (hx_bdd : ∀ t ≥ (0 : ℝ), ∫ τ in (0 : ℝ)..t, ‖x τ‖ ≤ C) :
    IntegrableOn x (Ici (0 : ℝ)) volume ∧ Tendsto x atTop (𝓝 0) := by
  have hx_cont : ContinuousOn x (Ici (0 : ℝ)) := hx_uc.continuousOn
  have hx_int : IntegrableOn x (Ici (0 : ℝ)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded C 0
      (f := x) (l := atTop) (b := id) (fun b ↦ ?_) tendsto_id ?_
    · by_cases hb : 0 ≤ b
      · have hsub : Icc (0 : ℝ) b ⊆ Ici (0 : ℝ) := fun τ hτ ↦ hτ.1
        exact (hx_cont.mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      · rw [Ioc_eq_empty (by dsimp [id]; linarith)]
        exact integrableOn_empty
    · refine Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun t ht ↦ ?_
      exact hx_bdd t ht
  exact ⟨hx_int, ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn hx_int hx_uc⟩

/-- **Barbalat's Lemma** (Lemma C.1, label: `lem:barbalat`): if `x : ℝ → ℝ` is integrable on
`[0, ∞)` and uniformly continuous on `[0, ∞)`, then `x t → 0` as `t → ∞`. -/
theorem barbalat_tendsto_zero {x : ℝ → ℝ}
    (hx_int : IntegrableOn x (Ici (0 : ℝ)) volume)
    (hx_uc : UniformContinuousOn x (Ici (0 : ℝ))) :
    Tendsto x atTop (𝓝 0) :=
  ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn hx_int hx_uc

/-- **Uniform continuity from bounded derivative** on `[0, ∞)`: if `x : ℝ → E` into a real normed
space has derivative `x' t` for all `t ≥ 0` with `‖x' t‖ ≤ M`, then `x` is Lipschitz (hence
uniformly continuous) on `[0, ∞)`. -/
theorem uniformContinuousOn_of_hasDerivAt_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x x' : ℝ → E} {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ t ≥ (0 : ℝ), HasDerivAt x (x' t) t)
    (hbd : ∀ t ≥ (0 : ℝ), ‖x' t‖ ≤ M) :
    UniformContinuousOn x (Ici (0 : ℝ)) := by
  have hlip : LipschitzOnWith ⟨M, hM⟩ x (Ici (0 : ℝ)) :=
    Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Ici 0)
      (fun t ht ↦ (hx t ht).hasDerivWithinAt)
      (fun t ht ↦ by exact_mod_cast hbd t ht)
  exact hlip.uniformContinuousOn

/-- **Squared-signal Barbalat corollary (Lemma C.1, label: `lem:barbalat`)**: if `x : ℝ → E` into
a real normed space satisfies `‖x t‖^2 ∈ L¹([0, ∞))`, `‖x t‖ ≤ B`, and `HasDerivAt x (x' t) t`
with `‖x' t‖ ≤ M` for all `t ≥ 0`, then `x t → 0` as `t → ∞`. -/
theorem barbalat_sq_tendsto_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x x' : ℝ → E} {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hint : IntegrableOn (fun t ↦ ‖x t‖ ^ 2) (Ici (0 : ℝ)) volume)
    (hx : ∀ t ≥ (0 : ℝ), HasDerivAt x (x' t) t)
    (hxb : ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B)
    (hx'b : ∀ t ≥ (0 : ℝ), ‖x' t‖ ≤ M) :
    Tendsto x atTop (𝓝 0) := by
  have huc : UniformContinuousOn x (Ici (0 : ℝ)) :=
    uniformContinuousOn_of_hasDerivAt_norm_le hM hx hx'b
  have huc_sq : UniformContinuousOn (fun t ↦ ‖x t‖ ^ 2) (Ici (0 : ℝ)) := by
    rw [Metric.uniformContinuousOn_iff] at huc ⊢
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * B + 1)) (by positivity)
    refine ⟨δ, hδ_pos, fun s hs t ht hst ↦ ?_⟩
    have hclose : ‖x s - x t‖ < ε / (2 * B + 1) := by
      simpa [dist_eq_norm] using hδ s hs t ht hst
    have hdiff : |‖x s‖ ^ 2 - ‖x t‖ ^ 2| ≤ (2 * B + 1) * ‖x s - x t‖ := by
      have hfac : ‖x s‖ ^ 2 - ‖x t‖ ^ 2 = (‖x s‖ + ‖x t‖) * (‖x s‖ - ‖x t‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      calc (‖x s‖ + ‖x t‖) * |‖x s‖ - ‖x t‖|
          ≤ (2 * B + 1) * |‖x s‖ - ‖x t‖| :=
            mul_le_mul_of_nonneg_right (by linarith [hxb s hs, hxb t ht]) (abs_nonneg _)
        _ ≤ (2 * B + 1) * ‖x s - x t‖ :=
            mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)
    rw [Real.dist_eq]
    have h2 : (2 * B + 1) * ‖x s - x t‖ < ε := by
      have hpos : (0 : ℝ) < 2 * B + 1 := by positivity
      calc (2 * B + 1) * ‖x s - x t‖
          < (2 * B + 1) * (ε / (2 * B + 1)) := mul_lt_mul_of_pos_left hclose hpos
        _ = ε := mul_div_cancel₀ ε hpos.ne'
    linarith
  have hlim_sq : Tendsto (fun t ↦ ‖x t‖ ^ 2) atTop (𝓝 0) :=
    barbalat_tendsto_zero hint huc_sq
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt : Tendsto (fun t ↦ Real.sqrt (‖x t‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hlim_sq
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- **Scalar squared-signal Barbalat corollary (Lemma C.1, label: `lem:barbalat`)**: if
`s : ℝ → ℝ` satisfies `s^2 ∈ L¹([0, ∞))`, `|s t| ≤ B`, and `|s' t| ≤ M` on `[0, ∞)`, then
`s t → 0` as `t → ∞`. -/
theorem barbalat_scalar_sq_tendsto_zero {s s' : ℝ → ℝ} {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hint : IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume)
    (hs : ∀ t ≥ (0 : ℝ), HasDerivAt s (s' t) t)
    (hsb : ∀ t ≥ (0 : ℝ), |s t| ≤ B)
    (hs'b : ∀ t ≥ (0 : ℝ), |s' t| ≤ M) :
    Tendsto s atTop (𝓝 0) := by
  refine barbalat_sq_tendsto_zero hB hM ?_ hs ?_ ?_
  · simpa [Real.norm_eq_abs, sq_abs] using hint
  · simpa [Real.norm_eq_abs] using hsb
  · simpa [Real.norm_eq_abs] using hs'b

/-- **Lyapunov decay monotonicity and finite-interval integral bound**: if `V` is differentiable on
`[0, T]` with `V' t ≤ -g t` (and `V'`, `g` continuous on `[0, T]`), then
`∫₀ᵗ g ≤ V 0 - V t` for all `t ∈ [0, T]`. -/
theorem lyapunov_integral_le_of_deriv_le {V V' g : ℝ → ℝ} {T : ℝ}
    (hV : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt V (V' t) t)
    (hV'_cont : ContinuousOn V' (Icc (0 : ℝ) T))
    (hg_cont : ContinuousOn g (Icc (0 : ℝ) T))
    (hdec : ∀ t ∈ Icc (0 : ℝ) T, V' t ≤ -g t) :
    ∀ t ∈ Icc (0 : ℝ) T, ∫ τ in (0 : ℝ)..t, g τ ≤ V 0 - V t := by
  intro t ht
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2
  have huIcc : uIcc (0 : ℝ) t = Icc (0 : ℝ) t := uIcc_of_le ht.1
  have hV'_int : IntervalIntegrable V' volume 0 t :=
    (hV'_cont.mono (by rwa [huIcc])).intervalIntegrable
  have hg_int : IntervalIntegrable g volume 0 t :=
    (hg_cont.mono (by rwa [huIcc])).intervalIntegrable
  have hftc : ∫ τ in (0 : ℝ)..t, V' τ = V t - V 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦ hV τ (hsub (by rwa [huIcc] at hτ)))
      hV'_int
  have hmono : ∫ τ in (0 : ℝ)..t, V' τ ≤ ∫ τ in (0 : ℝ)..t, (-g τ) :=
    intervalIntegral.integral_mono_on ht.1 hV'_int hg_int.neg fun τ hτ ↦ hdec τ (hsub hτ)
  rw [intervalIntegral.integral_neg, hftc] at hmono
  linarith

/-- **Lyapunov decay implies boundedness and `L¹([0, ∞))` integrability**: if `V ≥ 0` on `[0, ∞)`
has continuous derivative `V' t ≤ -g t` with `g ≥ 0` continuous on `[0, ∞)`, then for all `t ≥ 0`
we have `V t ≤ V 0`, and `g` is integrable on `[0, ∞)` with `∫₀ᵗ g ≤ V 0`. -/
theorem lyapunov_nonneg_antitone_and_integrableOn {V V' g : ℝ → ℝ}
    (hV_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ V t)
    (hV : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t)
    (hV'_cont : ContinuousOn V' (Ici (0 : ℝ)))
    (hg_cont : ContinuousOn g (Ici (0 : ℝ)))
    (hg_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ g t)
    (hdec : ∀ t ≥ (0 : ℝ), V' t ≤ -g t) :
    (∀ t ≥ (0 : ℝ), V t ≤ V 0) ∧ IntegrableOn g (Ici (0 : ℝ)) volume ∧
      ∀ t ≥ (0 : ℝ), ∫ τ in (0 : ℝ)..t, g τ ≤ V 0 := by
  have hbound : ∀ t ≥ (0 : ℝ), ∫ τ in (0 : ℝ)..t, g τ ≤ V 0 - V t := fun t ht ↦
    lyapunov_integral_le_of_deriv_le
      (fun τ hτ ↦ hV τ hτ.1)
      (hV'_cont.mono fun τ hτ ↦ hτ.1)
      (hg_cont.mono fun τ hτ ↦ hτ.1)
      (fun τ hτ ↦ hdec τ hτ.1) t ⟨ht, le_rfl⟩
  have hV_le : ∀ t ≥ (0 : ℝ), V t ≤ V 0 := fun t ht ↦ by
    have h1 := hbound t ht
    have h2 : 0 ≤ ∫ τ in (0 : ℝ)..t, g τ :=
      intervalIntegral.integral_nonneg ht fun τ hτ ↦ hg_nonneg τ hτ.1
    linarith
  have hint_le : ∀ t ≥ (0 : ℝ), ∫ τ in (0 : ℝ)..t, g τ ≤ V 0 := fun t ht ↦ by
    linarith [hbound t ht, hV_nonneg t ht]
  have hint_on : IntegrableOn g (Ici (0 : ℝ)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (V 0) 0
      (f := g) (l := atTop) (b := id) (fun b ↦ ?_) tendsto_id ?_
    · by_cases hb : 0 ≤ b
      · have hsub : Icc (0 : ℝ) b ⊆ Ici (0 : ℝ) := fun τ hτ ↦ hτ.1
        exact (hg_cont.mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      · rw [Ioc_eq_empty (by dsimp [id]; linarith)]
        exact integrableOn_empty
    · refine Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun t ht ↦ ?_
      dsimp only [id]
      have heq : ∫ τ in (0 : ℝ)..t, ‖g τ‖ = ∫ τ in (0 : ℝ)..t, g τ :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [uIcc_of_le ht] at hτ
          rw [Real.norm_of_nonneg (hg_nonneg τ hτ.1)]
      rw [heq]
      exact hint_le t ht
  exact ⟨hV_le, hint_on, hint_le⟩

/-- **Integrability comparison on `[0, ∞)`**: if `0 ≤ f t` and `c * f t ≤ g t` (`c > 0`) on
`[0, ∞)` for a continuous function `f` and an integrable function `g`, then `f` is integrable on
`[0, ∞)`. -/
theorem integrableOn_of_le_const_mul {f g : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hf_cont : ContinuousOn f (Ici (0 : ℝ)))
    (hf_nn : ∀ t ≥ (0 : ℝ), 0 ≤ f t)
    (hle : ∀ t ≥ (0 : ℝ), c * f t ≤ g t)
    (hg : IntegrableOn g (Ici (0 : ℝ)) volume) :
    IntegrableOn f (Ici (0 : ℝ)) volume := by
  refine (hg.const_mul c⁻¹).mono (hf_cont.aestronglyMeasurable measurableSet_Ici) ?_
  refine (ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ ?_
  rw [Real.norm_of_nonneg (hf_nn t ht)]
  have h1 : f t ≤ c⁻¹ * g t := by
    have := mul_le_mul_of_nonneg_left (hle t ht) (inv_pos.mpr hc).le
    rwa [inv_mul_cancel_left₀ hc.ne'] at this
  exact h1.trans (le_abs_self _)

/-- **Finite-horizon integral comparison**: if `0 ≤ f τ`, `c * f τ ≤ g τ` (`c > 0`), and
`∫₀ᵗ g ≤ V₀` for continuous `f, g` on `[0, ∞)`, then `∫₀ᵗ f ≤ V₀ / c` for all `t ≥ 0`. -/
theorem integral_sq_le_of_const_mul_le {f g : ℝ → ℝ} {c V₀ : ℝ}
    (hc : 0 < c) (hf_cont : ContinuousOn f (Ici (0 : ℝ)))
    (hg_cont : ContinuousOn g (Ici (0 : ℝ)))
    (hle : ∀ t ≥ (0 : ℝ), c * f t ≤ g t)
    (hV₀ : ∀ t ≥ (0 : ℝ), ∫ τ in (0 : ℝ)..t, g τ ≤ V₀) :
    ∀ t ≥ (0 : ℝ), ∫ τ in (0 : ℝ)..t, f τ ≤ V₀ / c := by
  intro t ht
  have hf_int : IntervalIntegrable f volume 0 t :=
    (hf_cont.mono fun τ (hτ : τ ∈ Icc (0 : ℝ) t) ↦ hτ.1).intervalIntegrable_of_Icc ht
  have hg_int : IntervalIntegrable g volume 0 t :=
    (hg_cont.mono fun τ (hτ : τ ∈ Icc (0 : ℝ) t) ↦ hτ.1).intervalIntegrable_of_Icc ht
  have h1 : ∫ τ in (0 : ℝ)..t, (c * f τ) ≤ ∫ τ in (0 : ℝ)..t, g τ :=
    intervalIntegral.integral_mono_on ht (hf_int.const_mul c) hg_int fun τ hτ ↦ hle τ hτ.1
  rw [intervalIntegral.integral_const_mul] at h1
  exact (le_div_iff₀' hc).mpr (h1.trans (hV₀ t ht))

end Barbalat

/-! ### 2. First-Order Error Filter and Convergence Lemma (Lemma C.2) -/

section FirstOrderFilter

private lemma hasDerivAt_exp_neg_mul_sub (c t r : ℝ) :
    HasDerivAt (fun u ↦ Real.exp (-c * (t - u))) (c * Real.exp (-c * (t - r))) r := by
  have hsub : HasDerivAt (fun u : ℝ ↦ t - u) (-1) r := by
    simpa using (hasDerivAt_const r t).fun_sub (hasDerivAt_id r)
  have h1 : HasDerivAt (fun u : ℝ ↦ -c * (t - u)) c r := by
    refine (hsub.const_mul (-c)).congr_deriv ?_
    ring
  refine (HasDerivAt.exp h1).congr_deriv ?_
  ring

/-- **Integrating factor derivative** for the stable first-order filter `s' = -η s + f̃`:
`d/dt (e^{η t} s(t)) = e^{η t} f̃(t)`. -/
theorem hasDerivAt_exp_mul_of_firstOrderFilter {s f_tilde : ℝ → ℝ} {η t : ℝ}
    (hs : HasDerivAt s (-η * s t + f_tilde t) t) :
    HasDerivAt (fun τ ↦ Real.exp (η * τ) * s τ) (Real.exp (η * t) * f_tilde t) t := by
  have hexp : HasDerivAt (fun τ ↦ Real.exp (η * τ)) (Real.exp (η * t) * η) t := by
    have h1 : HasDerivAt (fun τ ↦ η * τ) η t := by simpa using (hasDerivAt_id t).const_mul η
    exact (Real.hasDerivAt_exp (η * t)).comp t h1
  convert hexp.mul hs using 1
  ring

/-- **Variation of constants formula** (with general initial value `s(0)`):
if `s' = -η s + f̃` on `[0, t]` with `f̃` continuous on `[0, t]`, then
`s(t) = e^{-η t} s(0) + ∫₀ᵗ e^{-η(t - τ)} f̃(τ) dτ`. -/
theorem firstOrderFilter_variationOfConstants {s f_tilde : ℝ → ℝ} {η t : ℝ} (ht : 0 ≤ t)
    (hs : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt s (-η * s τ + f_tilde τ) τ)
    (hf_cont : ContinuousOn f_tilde (Icc (0 : ℝ) t)) :
    s t = Real.exp (-η * t) * s 0 +
      ∫ τ in (0 : ℝ)..t, Real.exp (-η * (t - τ)) * f_tilde τ := by
  have huIcc : uIcc (0 : ℝ) t = Icc (0 : ℝ) t := uIcc_of_le ht
  have hint : IntervalIntegrable (fun τ ↦ Real.exp (η * τ) * f_tilde τ) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf_cont
  have hftc : ∫ τ in (0 : ℝ)..t, Real.exp (η * τ) * f_tilde τ =
      Real.exp (η * t) * s t - Real.exp (η * 0) * s 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ hasDerivAt_exp_mul_of_firstOrderFilter (hs τ (by rwa [huIcc] at hτ))) hint
  have hmul : Real.exp (-η * t) * (∫ τ in (0 : ℝ)..t, Real.exp (η * τ) * f_tilde τ) =
      ∫ τ in (0 : ℝ)..t, Real.exp (-η * (t - τ)) * f_tilde τ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [← hmul, hftc]
  simp only [mul_zero, Real.exp_zero, one_mul, mul_sub]
  rw [← mul_assoc, ← Real.exp_add]
  have h0 : -η * t + η * t = 0 := by ring
  rw [h0, Real.exp_zero, one_mul]
  ring

/-- **Sharp Cauchy–Schwarz bound for the first-order filter**: if `s' = -η s + f̃` (`η > 0`) on
`[0, t]` with `f̃` continuous on `[0, t]`, then
`|s(t)| ≤ e^{-η t} |s(0)| + √((1 / (2 η)) * ∫₀ᵗ f̃(τ)^2 dτ)`. -/
theorem firstOrderFilter_abs_le_exp_add_sqrt {s f_tilde : ℝ → ℝ} {η t : ℝ}
    (hη : 0 < η) (ht : 0 ≤ t)
    (hs : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt s (-η * s τ + f_tilde τ) τ)
    (hf_cont : ContinuousOn f_tilde (Icc (0 : ℝ) t)) :
    |s t| ≤ Real.exp (-η * t) * |s 0| +
      Real.sqrt ((1 / (2 * η)) * ∫ τ in (0 : ℝ)..t, f_tilde τ ^ 2) := by
  have hvoc := firstOrderFilter_variationOfConstants ht hs hf_cont
  rw [hvoc]
  have hterm1 : |Real.exp (-η * t) * s 0| = Real.exp (-η * t) * |s 0| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  set K : ℝ → ℝ := fun τ ↦ Real.exp (-η * (t - τ))
  have hK_cont : ContinuousOn K (Icc (0 : ℝ) t) := by fun_prop
  have hK2_int : IntervalIntegrable (fun τ ↦ K τ ^ 2) volume 0 t :=
    (hK_cont.pow 2).intervalIntegrable_of_Icc ht
  have hf2_int : IntervalIntegrable (fun τ ↦ f_tilde τ ^ 2) volume 0 t :=
    (hf_cont.pow 2).intervalIntegrable_of_Icc ht
  have hKf_int : IntervalIntegrable (fun τ ↦ K τ * f_tilde τ) volume 0 t :=
    (hK_cont.mul hf_cont).intervalIntegrable_of_Icc ht
  have hCS : (∫ τ in (0 : ℝ)..t, K τ * f_tilde τ) ^ 2 ≤
      (∫ τ in (0 : ℝ)..t, K τ ^ 2) * (∫ τ in (0 : ℝ)..t, f_tilde τ ^ 2) := by
    have hquad : ∀ a : ℝ, 0 ≤ a ^ 2 * (∫ τ in (0 : ℝ)..t, K τ ^ 2) -
        2 * a * (∫ τ in (0 : ℝ)..t, K τ * f_tilde τ) +
        (∫ τ in (0 : ℝ)..t, f_tilde τ ^ 2) := fun a ↦ by
      have hnn : 0 ≤ ∫ τ in (0 : ℝ)..t, (a * K τ - f_tilde τ) ^ 2 :=
        intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
      have hexp : (fun τ ↦ (a * K τ - f_tilde τ) ^ 2) =
          fun τ ↦ a ^ 2 * K τ ^ 2 - 2 * a * (K τ * f_tilde τ) + f_tilde τ ^ 2 := by
        ext τ; ring
      rw [hexp, intervalIntegral.integral_add ((hK2_int.const_mul _).sub (hKf_int.const_mul _))
        hf2_int, intervalIntegral.integral_sub (hK2_int.const_mul _) (hKf_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
      exact hnn
    set A := ∫ τ in (0 : ℝ)..t, K τ ^ 2
    set B := ∫ τ in (0 : ℝ)..t, K τ * f_tilde τ
    set C := ∫ τ in (0 : ℝ)..t, f_tilde τ ^ 2
    have hA_nonneg : 0 ≤ A := intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
    by_cases hA : A = 0
    · have hB0 : B = 0 := by
        by_contra hBne
        have h1 := hquad ((C + 1) / (2 * B))
        rw [hA, mul_zero, zero_sub] at h1
        have h2 : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp
        linarith
      rw [hB0, hA]; norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA)
      have h1 := hquad (B / A)
      have h2 : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
        field_simp; ring
      rw [h2] at h1
      have h3 : B ^ 2 / A ≤ C := by linarith
      exact (div_le_iff₀ hA_pos).mp h3 |>.trans_eq (mul_comm C A)
  have hK2_val : ∫ τ in (0 : ℝ)..t, K τ ^ 2 ≤ 1 / (2 * η) := by
    have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun u ↦ (1 / (2 * η)) * Real.exp (-(2 * η) * (t - u))) (K τ ^ 2) τ := by
      intro τ _
      have h0 := (hasDerivAt_exp_neg_mul_sub (2 * η) t τ).const_mul (1 / (2 * η))
      refine h0.congr_deriv ?_
      have hsq : K τ ^ 2 = Real.exp (-(2 * η) * (t - τ)) := by
        simp only [K, sq, ← Real.exp_add]; congr 1; ring
      rw [hsq]
      field_simp [hη.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hK2_int]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
    have hnn : 0 ≤ (1 / (2 * η)) * Real.exp (-(2 * η) * t) := by positivity
    linarith
  have hf2_nonneg : 0 ≤ ∫ τ in (0 : ℝ)..t, f_tilde τ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  have hsq_le : (∫ τ in (0 : ℝ)..t, K τ * f_tilde τ) ^ 2 ≤
      (1 / (2 * η)) * ∫ τ in (0 : ℝ)..t, f_tilde τ ^ 2 :=
    hCS.trans (mul_le_mul_of_nonneg_right hK2_val hf2_nonneg)
  have hterm2 : |∫ τ in (0 : ℝ)..t, K τ * f_tilde τ| ≤
      Real.sqrt ((1 / (2 * η)) * ∫ τ in (0 : ℝ)..t, f_tilde τ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_le
  have htri := abs_add_le (Real.exp (-η * t) * s 0) (∫ τ in (0 : ℝ)..t, K τ * f_tilde τ)
  linarith

/-- **Cauchy–Schwarz $L^\infty$ bound for the first-order filter** (with arbitrary `s(0)`):
if `s' = -η s + f̃` (`η > 0`) on `[0, t]` with `f̃` continuous on `[0, t]`, then
`|s(t)| ≤ |s(0)| + √((1 / (2 η)) * ∫₀ᵗ f̃(τ)^2 dτ)`. -/
theorem firstOrderFilter_abs_le_of_integral_sq {s f_tilde : ℝ → ℝ} {η t : ℝ}
    (hη : 0 < η) (ht : 0 ≤ t)
    (hs : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt s (-η * s τ + f_tilde τ) τ)
    (hf_cont : ContinuousOn f_tilde (Icc (0 : ℝ) t)) :
    |s t| ≤ |s 0| + Real.sqrt ((1 / (2 * η)) * ∫ τ in (0 : ℝ)..t, f_tilde τ ^ 2) := by
  have h1 := firstOrderFilter_abs_le_exp_add_sqrt hη ht hs hf_cont
  have hexp_le : Real.exp (-η * t) * |s 0| ≤ |s 0| :=
    mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  linarith

/-- **Energy-identity $L^2$ bound for the first-order filter**: if `s' = -η s + f̃` (`η > 0`) on
`[0, t]` with `f̃` continuous on `[0, t]`, then
`(η / 2) * ∫₀ᵗ s(τ)^2 dτ ≤ (1 / 2) * s(0)^2 + (1 / (2 η)) * ∫₀ᵗ f̃(τ)^2 dτ`. -/
theorem firstOrderFilter_integral_sq_le {s f_tilde : ℝ → ℝ} {η t : ℝ}
    (hη : 0 < η) (ht : 0 ≤ t)
    (hs : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt s (-η * s τ + f_tilde τ) τ)
    (hf_cont : ContinuousOn f_tilde (Icc (0 : ℝ) t)) :
    (η / 2) * ∫ τ in (0 : ℝ)..t, s τ ^ 2 ≤
      (1 / 2) * s 0 ^ 2 + (1 / (2 * η)) * ∫ τ in (0 : ℝ)..t, f_tilde τ ^ 2 := by
  have hs_cont : ContinuousOn s (Icc (0 : ℝ) t) := fun τ hτ ↦
    (hs τ hτ).continuousAt.continuousWithinAt
  have hV_deriv : ∀ τ ∈ Icc (0 : ℝ) t,
      HasDerivAt (fun u ↦ (1 / 2) * s u ^ 2) (s τ * (-η * s τ + f_tilde τ)) τ := fun τ hτ ↦ by
    have h1 := ((hs τ hτ).pow 2).const_mul (1 / 2 : ℝ)
    convert h1 using 1; ring
  have hV'_cont : ContinuousOn (fun τ ↦ s τ * (-η * s τ + f_tilde τ)) (Icc (0 : ℝ) t) :=
    hs_cont.mul ((continuousOn_const.mul hs_cont).add hf_cont)
  have hV'_int : IntervalIntegrable (fun τ ↦ s τ * (-η * s τ + f_tilde τ)) volume 0 t :=
    hV'_cont.intervalIntegrable_of_Icc ht
  have hs2_int : IntervalIntegrable (fun τ ↦ s τ ^ 2) volume 0 t :=
    (hs_cont.pow 2).intervalIntegrable_of_Icc ht
  have hf2_int : IntervalIntegrable (fun τ ↦ f_tilde τ ^ 2) volume 0 t :=
    (hf_cont.pow 2).intervalIntegrable_of_Icc ht
  have hftc : ∫ τ in (0 : ℝ)..t, s τ * (-η * s τ + f_tilde τ) =
      (1 / 2) * s t ^ 2 - (1 / 2) * s 0 ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ hV_deriv τ (by rwa [uIcc_of_le ht] at hτ)) hV'_int
  have hpw : ∀ τ ∈ Icc (0 : ℝ) t,
      s τ * (-η * s τ + f_tilde τ) ≤ -(η / 2) * s τ ^ 2 + (1 / (2 * η)) * f_tilde τ ^ 2 := by
    intro τ _
    have hsq : 0 ≤ (η * s τ - f_tilde τ) ^ 2 := sq_nonneg _
    have hmul : 2 * η * (s τ * (-η * s τ + f_tilde τ)) ≤
        2 * η * (-(η / 2) * s τ ^ 2 + (1 / (2 * η)) * f_tilde τ ^ 2) := by
      have hr : 2 * η * (-(η / 2) * s τ ^ 2 + (1 / (2 * η)) * f_tilde τ ^ 2) =
          -(η ^ 2) * s τ ^ 2 + f_tilde τ ^ 2 := by
        field_simp [hη.ne']
      rw [hr]
      nlinarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hmono : ∫ τ in (0 : ℝ)..t, s τ * (-η * s τ + f_tilde τ) ≤
      ∫ τ in (0 : ℝ)..t, (-(η / 2) * s τ ^ 2 + (1 / (2 * η)) * f_tilde τ ^ 2) :=
    intervalIntegral.integral_mono_on ht hV'_int
      ((hs2_int.const_mul _).add (hf2_int.const_mul _)) hpw
  rw [hftc, intervalIntegral.integral_add (hs2_int.const_mul _) (hf2_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hst : 0 ≤ (1 / 2 : ℝ) * s t ^ 2 := by positivity
  linarith

/-- **Bounded-input bounded-output stability of a first-order filter**: if `z' = -λ z + u` with
`λ > 0` and `|u(t)| ≤ M` for all `t ≥ 0` (with `u` continuous on `[0, ∞)`), then
`|z(t)| ≤ |z(0)| + M / λ` for all `t ≥ 0`. -/
theorem firstOrderFilter_bdd_of_bdd {z u : ℝ → ℝ} {lam M : ℝ}
    (hlam : 0 < lam) (hM : 0 ≤ M)
    (hz : ∀ t ≥ (0 : ℝ), HasDerivAt z (-lam * z t + u t) t)
    (hu_cont : ContinuousOn u (Ici (0 : ℝ)))
    (hu_bd : ∀ t ≥ (0 : ℝ), |u t| ≤ M) :
    ∀ t ≥ (0 : ℝ), |z t| ≤ |z 0| + M / lam := by
  intro t ht
  have hsub : Icc (0 : ℝ) t ⊆ Ici (0 : ℝ) := fun τ hτ ↦ hτ.1
  rw [firstOrderFilter_variationOfConstants ht (fun τ hτ ↦ hz τ hτ.1) (hu_cont.mono hsub)]
  have h1 : |Real.exp (-lam * t) * z 0| ≤ |z 0| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  have hint1 : IntervalIntegrable (fun τ ↦ Real.exp (-lam * (t - τ)) * u τ) volume 0 t :=
    ((ContinuousOn.mul (by fun_prop) (hu_cont.mono hsub))).intervalIntegrable_of_Icc ht
  have hint2 : IntervalIntegrable (fun τ ↦ Real.exp (-lam * (t - τ)) * M) volume 0 t :=
    ((ContinuousOn.mul (by fun_prop) continuousOn_const)).intervalIntegrable_of_Icc ht
  have h2 : |∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ)) * u τ| ≤
      ∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ)) * M := by
    calc |∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ)) * u τ|
        ≤ ∫ τ in (0 : ℝ)..t, |Real.exp (-lam * (t - τ)) * u τ| :=
          intervalIntegral.abs_integral_le_integral_abs ht
      _ ≤ ∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ)) * M :=
          intervalIntegral.integral_mono_on ht hint1.abs hint2 fun τ hτ ↦ by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left (hu_bd τ hτ.1) (Real.exp_pos _).le
  have h3 : ∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ)) * M ≤ M / lam := by
    have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun r ↦ (M / lam) * Real.exp (-lam * (t - r)))
          (Real.exp (-lam * (t - τ)) * M) τ := fun τ _ ↦ by
      refine ((hasDerivAt_exp_neg_mul_sub lam t τ).const_mul (M / lam)).congr_deriv ?_
      field_simp [hlam.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
    have hnn : 0 ≤ (M / lam) * Real.exp (-lam * t) := by positivity
    linarith
  exact (abs_add_le _ _).trans (add_le_add h1 (h2.trans h3))

/-- **Vanishing-input vanishing-output stability of a first-order filter**:
if `z' = -λ z + u` with `λ > 0`, `u` continuous and bounded on `[0, ∞)`, and `u(t) → 0` as
`t → ∞`, then `z(t) → 0` as `t → ∞`. -/
theorem firstOrderFilter_tendsto_zero {z u : ℝ → ℝ} {lam M : ℝ}
    (hlam : 0 < lam) (hM : 0 ≤ M)
    (hz : ∀ t ≥ (0 : ℝ), HasDerivAt z (-lam * z t + u t) t)
    (hu_cont : ContinuousOn u (Ici (0 : ℝ)))
    (hu_bd : ∀ t ≥ (0 : ℝ), |u t| ≤ M)
    (hu_lim : Tendsto u atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hu_lim (ε * lam / 3) (by positivity)
  set T₀ := max T₁ 0
  have hT₀_nonneg : 0 ≤ T₀ := le_max_right _ _
  have hexp_lim : Tendsto (fun t ↦ Real.exp (-lam * t) * (|z 0| + (M / lam) * Real.exp (lam * T₀)))
      atTop (𝓝 0) := by
    have hneg : Tendsto (fun t ↦ -lam * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id
    simpa using ((Real.tendsto_exp_atBot.comp hneg).mul_const
      (|z 0| + (M / lam) * Real.exp (lam * T₀)))
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hexp_lim (ε / 3) (by positivity)
  refine ⟨max T₀ T₂, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := hT₀_nonneg.trans ((le_max_left T₀ T₂).trans ht)
  have hT₀_le_t : T₀ ≤ t := (le_max_left T₀ T₂).trans ht
  have hT₂_le_t : T₂ ≤ t := (le_max_right T₀ T₂).trans ht
  rw [Real.dist_eq, sub_zero, firstOrderFilter_variationOfConstants ht0 (fun τ hτ ↦ hz τ hτ.1)
    (hu_cont.mono fun τ hτ ↦ hτ.1)]
  have hint_full : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun τ ↦ Real.exp (-lam * (t - τ)) * u τ) volume a b := by
    intro a b ha hab
    have hsub : Icc a b ⊆ Ici (0 : ℝ) := fun τ hτ ↦ ha.trans hτ.1
    exact ((ContinuousOn.mul (by fun_prop) (hu_cont.mono hsub))).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_full 0 T₀ le_rfl hT₀_nonneg)
    (hint_full T₀ t hT₀_nonneg hT₀_le_t)]
  have hpart1 : |∫ τ in (0 : ℝ)..T₀, Real.exp (-lam * (t - τ)) * u τ| ≤
      Real.exp (-lam * t) * ((M / lam) * Real.exp (lam * T₀)) := by
    have hintM : IntervalIntegrable (fun τ ↦ Real.exp (-lam * (t - τ)) * M) volume 0 T₀ :=
      (ContinuousOn.mul (by fun_prop) continuousOn_const).intervalIntegrable_of_Icc hT₀_nonneg
    have h1 : |∫ τ in (0 : ℝ)..T₀, Real.exp (-lam * (t - τ)) * u τ| ≤
        ∫ τ in (0 : ℝ)..T₀, Real.exp (-lam * (t - τ)) * M :=
      (intervalIntegral.abs_integral_le_integral_abs hT₀_nonneg).trans
        (intervalIntegral.integral_mono_on hT₀_nonneg
          (hint_full 0 T₀ le_rfl hT₀_nonneg).abs hintM fun τ hτ ↦ by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left (hu_bd τ hτ.1) (Real.exp_pos _).le)
    have hderiv : ∀ τ ∈ uIcc (0 : ℝ) T₀,
        HasDerivAt (fun r ↦ (M / lam) * Real.exp (-lam * (t - r)))
          (Real.exp (-lam * (t - τ)) * M) τ := fun τ _ ↦ by
      refine ((hasDerivAt_exp_neg_mul_sub lam t τ).const_mul (M / lam)).congr_deriv ?_
      field_simp [hlam.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintM] at h1
    have h2 : (M / lam) * Real.exp (-lam * (t - T₀)) - (M / lam) * Real.exp (-lam * (t - 0)) ≤
        Real.exp (-lam * t) * ((M / lam) * Real.exp (lam * T₀)) := by
      have heq : Real.exp (-lam * (t - T₀)) = Real.exp (-lam * t) * Real.exp (lam * T₀) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [heq]
      have hnn : 0 ≤ (M / lam) * Real.exp (-lam * (t - 0)) := by positivity
      linarith
    exact h1.trans h2
  have hpart2 : |∫ τ in T₀..t, Real.exp (-lam * (t - τ)) * u τ| ≤ ε / 3 := by
    set δ := ε * lam / 3
    have hintδ : IntervalIntegrable (fun τ ↦ Real.exp (-lam * (t - τ)) * δ) volume T₀ t :=
      (ContinuousOn.mul (by fun_prop) continuousOn_const).intervalIntegrable_of_Icc hT₀_le_t
    have h1 : |∫ τ in T₀..t, Real.exp (-lam * (t - τ)) * u τ| ≤
        ∫ τ in T₀..t, Real.exp (-lam * (t - τ)) * δ :=
      (intervalIntegral.abs_integral_le_integral_abs hT₀_le_t).trans
        (intervalIntegral.integral_mono_on hT₀_le_t
          (hint_full T₀ t hT₀_nonneg hT₀_le_t).abs hintδ fun τ hτ ↦ by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            have hT₁τ : T₁ ≤ τ := (le_max_left T₁ 0).trans hτ.1
            have hu_small : |u τ| ≤ δ := by
              have := hT₁ τ hT₁τ
              rw [Real.dist_eq, sub_zero] at this
              exact this.le
            exact mul_le_mul_of_nonneg_left hu_small (Real.exp_pos _).le)
    have hderiv : ∀ τ ∈ uIcc T₀ t,
        HasDerivAt (fun r ↦ (δ / lam) * Real.exp (-lam * (t - r)))
          (Real.exp (-lam * (t - τ)) * δ) τ := fun τ _ ↦ by
      refine ((hasDerivAt_exp_neg_mul_sub lam t τ).const_mul (δ / lam)).congr_deriv ?_
      field_simp [hlam.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintδ] at h1
    have hδ_div : δ / lam = ε / 3 := by dsimp [δ]; field_simp [hlam.ne']
    have hnn : 0 ≤ (δ / lam) * Real.exp (-lam * (t - T₀)) := by positivity
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h1
    linarith
  have hdecay : Real.exp (-lam * t) * (|z 0| + (M / lam) * Real.exp (lam * T₀)) < ε / 3 := by
    have := hT₂ t hT₂_le_t
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  have hterm0 : |Real.exp (-lam * t) * z 0| = Real.exp (-lam * t) * |z 0| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have htri1 := abs_add_le (Real.exp (-lam * t) * z 0)
    ((∫ τ in (0 : ℝ)..T₀, Real.exp (-lam * (t - τ)) * u τ) +
      ∫ τ in T₀..t, Real.exp (-lam * (t - τ)) * u τ)
  have htri2 := abs_add_le (∫ τ in (0 : ℝ)..T₀, Real.exp (-lam * (t - τ)) * u τ)
    (∫ τ in T₀..t, Real.exp (-lam * (t - τ)) * u τ)
  linarith

/-- **$L^2$-input stability and asymptotic vanishing of a first-order filter**:
if `z' = -λ z + u` (`λ > 0`) on `[0, ∞)` with `u` continuous on `[0, ∞)` and `u^2 ∈ L¹([0, ∞))`
(requiring **no** uniform bound on `u`), then `z` is uniformly bounded on `[0, ∞)`,
`z^2 ∈ L¹([0, ∞))`, and `z(t) → 0` as `t → ∞`. -/
theorem firstOrderFilter_tendsto_zero_of_L2 {z u : ℝ → ℝ} {lam : ℝ}
    (hlam : 0 < lam)
    (hz : ∀ t ≥ (0 : ℝ), HasDerivAt z (-lam * z t + u t) t)
    (hu_cont : ContinuousOn u (Ici (0 : ℝ)))
    (hu_L2 : IntegrableOn (fun t ↦ u t ^ 2) (Ici (0 : ℝ)) volume) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |z t| ≤ B) ∧
    IntegrableOn (fun t ↦ z t ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto z atTop (𝓝 0) := by
  set C := ∫ τ in Ici (0 : ℝ), u τ ^ 2
  have hC_nn : 0 ≤ C := setIntegral_nonneg measurableSet_Ici fun _ _ ↦ sq_nonneg _
  have hu_int_le : ∀ t ≥ (0 : ℝ), ∫ τ in (0 : ℝ)..t, u τ ^ 2 ≤ C := fun t ht ↦ by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_mono_set hu_L2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ (h : _ ∈ Ioc _ _) ↦ mem_Ici.mpr h.1.le)
  have hz_bd : ∀ t ≥ (0 : ℝ), |z t| ≤ |z 0| + Real.sqrt ((1 / (2 * lam)) * C) := fun t ht ↦ by
    have h1 := firstOrderFilter_abs_le_of_integral_sq hlam ht
      (fun τ hτ ↦ hz τ hτ.1) (hu_cont.mono fun τ (hτ : τ ∈ Icc (0 : ℝ) t) ↦ hτ.1)
    have h2 : Real.sqrt ((1 / (2 * lam)) * ∫ τ in (0 : ℝ)..t, u τ ^ 2) ≤
        Real.sqrt ((1 / (2 * lam)) * C) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hu_int_le t ht) (by positivity))
    linarith
  have hz_cont : ContinuousOn z (Ici (0 : ℝ)) := fun t ht ↦
    (hz t ht).continuousAt.continuousWithinAt
  have hz_L2 : IntegrableOn (fun t ↦ z t ^ 2) (Ici (0 : ℝ)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    set B₂ := (1 / lam) * z 0 ^ 2 + (1 / lam ^ 2) * C
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded B₂ 0
      (f := fun t ↦ z t ^ 2) (l := atTop) (b := id) (fun b ↦ ?_) tendsto_id ?_
    · by_cases hb : 0 ≤ b
      · have hsub : Icc (0 : ℝ) b ⊆ Ici (0 : ℝ) := fun τ hτ ↦ hτ.1
        exact ((hz_cont.pow 2).mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      · rw [Ioc_eq_empty (by dsimp [id]; linarith)]; exact integrableOn_empty
    · refine Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun t ht ↦ ?_
      dsimp only [id]
      have heq : ∫ τ in (0 : ℝ)..t, ‖z τ ^ 2‖ = ∫ τ in (0 : ℝ)..t, z τ ^ 2 :=
        intervalIntegral.integral_congr fun τ _ ↦ Real.norm_of_nonneg (sq_nonneg _)
      rw [heq]
      have h1 := firstOrderFilter_integral_sq_le hlam ht (fun τ hτ ↦ hz τ hτ.1)
        (hu_cont.mono fun τ (hτ : τ ∈ Icc (0 : ℝ) t) ↦ hτ.1)
      have h2 : (lam / 2) * ∫ τ in (0 : ℝ)..t, z τ ^ 2 ≤
          (1 / 2) * z 0 ^ 2 + (1 / (2 * lam)) * C := by
        have hmul := mul_le_mul_of_nonneg_left (hu_int_le t ht)
          (show (0 : ℝ) ≤ 1 / (2 * lam) by positivity)
        linarith
      have h3 : ∫ τ in (0 : ℝ)..t, z τ ^ 2 ≤
          ((1 / 2) * z 0 ^ 2 + (1 / (2 * lam)) * C) / (lam / 2) :=
        (le_div_iff₀' (by positivity)).mpr h2
      have h4 : ((1 / 2) * z 0 ^ 2 + (1 / (2 * lam)) * C) / (lam / 2) = B₂ := by
        dsimp [B₂]; field_simp [hlam.ne']
      linarith
  have hz_lim : Tendsto z atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htail : Tendsto (fun n : ℕ ↦ ∫ τ in Ici (n : ℝ), u τ ^ 2) atTop (𝓝 0) := by
      have hL : Tendsto (fun n : ℕ ↦ ∫ τ in Ici (n : ℝ), u τ ^ 2) atTop
          (𝓝 (∫ τ in ⋂ n : ℕ, Ici (n : ℝ), u τ ^ 2)) := by
        refine tendsto_setIntegral_of_antitone (fun _ ↦ measurableSet_Ici) ?_ ?_
        · intro m n hmn; exact Ici_subset_Ici.mpr (Nat.cast_le.mpr hmn)
        · exact ⟨0, by simpa using hu_L2⟩
      have hinter : (⋂ n : ℕ, Ici (n : ℝ)) = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_gt x
        have hx' : (n : ℝ) ≤ x := mem_iInter.mp hx n
        linarith
      simpa [hinter] using hL
    obtain ⟨N, hN⟩ := (tendsto_order.1 htail).2 (2 * lam * (ε / 3) ^ 2) (by positivity) |>.exists
    set T₀ : ℝ := (N : ℝ)
    have hT₀ : 0 ≤ T₀ := Nat.cast_nonneg N
    have hexp_lim : Tendsto (fun t ↦ Real.exp (-lam * (t - T₀)) * |z T₀|) atTop (𝓝 0) := by
      have hneg : Tendsto (fun t ↦ -lam * (t - T₀)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam)
          (tendsto_id.atTop_add tendsto_const_nhds)
      simpa using (Real.tendsto_exp_atBot.comp hneg).mul_const |z T₀|
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hexp_lim (ε / 3) (by positivity)
    refine ⟨max T₀ T₁, fun t ht ↦ ?_⟩
    have hT₀_le : T₀ ≤ t := (le_max_left T₀ T₁).trans ht
    have hT₁_le : T₁ ≤ t := (le_max_right T₀ T₁).trans ht
    have hr : 0 ≤ t - T₀ := sub_nonneg.mpr hT₀_le
    let z_sh : ℝ → ℝ := fun r ↦ z (r + T₀)
    let u_sh : ℝ → ℝ := fun r ↦ u (r + T₀)
    have hz_sh : ∀ r ∈ Icc (0 : ℝ) (t - T₀), HasDerivAt z_sh (-lam * z_sh r + u_sh r) r := by
      intro r hr_mem
      refine ((hz (r + T₀) (by linarith [hr_mem.1])).comp r
        ((hasDerivAt_id r).add_const T₀)).congr_deriv ?_
      dsimp only [z_sh, u_sh]
      ring
    have hu_sh_cont : ContinuousOn u_sh (Icc (0 : ℝ) (t - T₀)) :=
      hu_cont.comp (continuous_id.add continuous_const).continuousOn
        (fun r hr_mem ↦ mem_Ici.mpr (by linarith [hr_mem.1]))
    have hsh_bd := firstOrderFilter_abs_le_exp_add_sqrt hlam hr hz_sh hu_sh_cont
    have hz_sh_eq : z_sh (t - T₀) = z t := by simp [z_sh]
    have hz_sh0 : z_sh 0 = z T₀ := by simp [z_sh]
    rw [hz_sh_eq, hz_sh0] at hsh_bd
    have hint_eq : ∫ r in (0 : ℝ)..(t - T₀), u_sh r ^ 2 = ∫ τ in T₀..t, u τ ^ 2 := by
      simpa [u_sh] using intervalIntegral.integral_comp_add_right (fun τ ↦ u τ ^ 2) T₀
        (a := (0 : ℝ)) (b := t - T₀)
    have htail_le : ∫ τ in T₀..t, u τ ^ 2 ≤ ∫ τ in Ici T₀, u τ ^ 2 := by
      rw [intervalIntegral.integral_of_le hT₀_le]
      exact setIntegral_mono_set (hu_L2.mono_set (Ici_subset_Ici.mpr hT₀))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ (h : _ ∈ Ioc _ _) ↦ mem_Ici.mpr h.1.le)
    have hsqrt_le :
        Real.sqrt ((1 / (2 * lam)) * ∫ r in (0 : ℝ)..(t - T₀), u_sh r ^ 2) ≤ ε / 3 := by
      rw [hint_eq]
      have hlt : (1 / (2 * lam)) * ∫ τ in T₀..t, u τ ^ 2 ≤ (ε / 3) ^ 2 := by
        have h1 : ∫ τ in T₀..t, u τ ^ 2 ≤ 2 * lam * (ε / 3) ^ 2 := htail_le.trans hN.le
        calc (1 / (2 * lam)) * ∫ τ in T₀..t, u τ ^ 2
            ≤ (1 / (2 * lam)) * (2 * lam * (ε / 3) ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (ε / 3) ^ 2 := by field_simp [hlam.ne']
      exact (Real.sqrt_le_sqrt hlt).trans_eq (Real.sqrt_sq (by positivity))
    have hexp_lt : Real.exp (-lam * (t - T₀)) * |z T₀| < ε / 3 := by
      have := hT₁ t hT₁_le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    rw [Real.dist_eq, sub_zero]
    linarith
  exact ⟨⟨|z 0| + Real.sqrt ((1 / (2 * lam)) * C), by positivity, hz_bd⟩, hz_L2, hz_lim⟩

end FirstOrderFilter

end Papers.arxiv_1912_13154
