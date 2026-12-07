module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Carley, "Closed-form evaluation of
   potential integrals in the Boundary Element Method", arXiv:1902.05501,
   https://arxiv.org/abs/1902.05501. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_05501.ElementaryIntegrals

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Logarithmic Trigonometric Integrals and Base $z$-Derivatives

Formalization of the logarithmic trigonometric integrals $L_c$, $L_s$ and the $z$-derivatives of
the base closed-form integrals $I_{0,c}$, $I_{0,s}$ from Appendix A ("Basic integrals") of
Michael Carley, "Closed-form evaluation of potential integrals in the Boundary Element Method"
(`arXiv:1902.05501`).

## Main declarations

* `logCosAntideriv`, `logSinAntideriv`, `logCosIntegral`, `logSinIntegral`,
  `logCosIntegral_eq`, `logSinIntegral_eq`: logarithmic trigonometric integrals $L_c$ and $L_s$.
* `baseICos`, `baseISin`, `hasDerivAt_baseICos_of_pos`, `hasDerivAt_baseICos_of_neg`,
  `hasDerivAt_baseISin_of_pos`, `hasDerivAt_baseISin_of_neg`,
  `erratum_baseICos_deriv_counterexample`, `erratum_baseISin_deriv_counterexample`:
  base integrals $I_{0,c}$ and $I_{0,s}$, their repaired $z$-derivatives carrying the $1/4$
  factor on $L_c$ and $L_s$, and counterexamples for the omitted $1/4$ factor.

## Source correspondence

* Appendix A (`sec:basic:integrals`, "Basic integrals") of `arXiv:1902.05501v1`:
  - Eqs. (34)–(35) (`equ:integrals:log:cos`, `equ:integrals:log:sin`, lines 1217–1238): closed-form
    antiderivatives for $L_c$ and $L_s$.
  - Eqs. (38) and (42) (lines 1245, 1274): base integrals $I_{0,c}$ and $I_{0,s}$.
  - Eqs. (40) and (44) (lines 1259–1265, 1288–1294): $z$-derivatives $\partial I_{0,c}/\partial z$
    and $\partial I_{0,s}/\partial z$.

## Formalization notes

* Appendix A, Eqs. (40) and (44) (base $z$-derivatives $\partial I_{0,c}/\partial z$ and
  $\partial I_{0,s}/\partial z$): the printed formulas omit the factor $1/4$ multiplying $L_c$ and
  $L_s$ arising from differentiating $\frac{|z|}{4} L_c$ (Eq. (38)) and $\frac{|z|}{4} L_s$
  (Eq. (42)).
-/

public section

open Filter Finset MeasureTheory Real Set
open scoped Real Interval Topology

namespace Papers.arxiv_1902_05501

noncomputable section

/-! ### 1. Logarithmic trigonometric integrals L_c and L_s -/

/-- Antiderivative for the cosine logarithmic trigonometric integral $L_c$. -/
def logCosAntideriv (α θ : ℝ) : ℝ :=
  Real.sin θ * Real.log ((deltaFactor α θ - alphaPrime α) / (deltaFactor α θ + alphaPrime α)) +
    Real.log ((deltaFactor α θ + alphaPrime α * Real.sin θ) /
      (deltaFactor α θ - alphaPrime α * Real.sin θ)) -
    2 * (alphaPrime α / α) * Real.arcsin (α * Real.sin θ)

/-- Unfolding identity for `logCosAntideriv`. -/
lemma logCosAntideriv_def (α θ : ℝ) :
    logCosAntideriv α θ =
      Real.sin θ * Real.log ((deltaFactor α θ - alphaPrime α) / (deltaFactor α θ + alphaPrime α)) +
        Real.log ((deltaFactor α θ + alphaPrime α * Real.sin θ) /
          (deltaFactor α θ - alphaPrime α * Real.sin θ)) -
        2 * (alphaPrime α / α) * Real.arcsin (α * Real.sin θ) := by rfl

@[simp, grind =] lemma logCosAntideriv_zero_right (α : ℝ) : logCosAntideriv α 0 = 0 := by
  simp [logCosAntideriv]

@[simp, grind =] lemma logCosAntideriv_neg_right (α θ : ℝ) :
    logCosAntideriv α (-θ) = -logCosAntideriv α θ := by
  simp only [logCosAntideriv, Real.sin_neg, deltaFactor_neg_right, mul_neg, neg_mul,
    Real.arcsin_neg]
  have hinv : (deltaFactor α θ + -(alphaPrime α * Real.sin θ)) /
      (deltaFactor α θ - -(alphaPrime α * Real.sin θ)) =
      ((deltaFactor α θ + alphaPrime α * Real.sin θ) /
        (deltaFactor α θ - alphaPrime α * Real.sin θ))⁻¹ := by rw [inv_div]; ring_nf
  rw [hinv, Real.log_inv]; ring

/-- Antiderivative for the sine logarithmic trigonometric integral $L_s$. -/
def logSinAntideriv (α θ : ℝ) : ℝ :=
  -Real.cos θ * Real.log ((deltaFactor α θ - alphaPrime α) / (deltaFactor α θ + alphaPrime α)) +
    2 * (alphaPrime α / α) * Real.log (α * Real.cos θ + deltaFactor α θ)

/-- Unfolding identity for `logSinAntideriv`. -/
lemma logSinAntideriv_def (α θ : ℝ) :
    logSinAntideriv α θ =
      -Real.cos θ * Real.log ((deltaFactor α θ - alphaPrime α) / (deltaFactor α θ + alphaPrime α)) +
        2 * (alphaPrime α / α) * Real.log (α * Real.cos θ + deltaFactor α θ) := by rfl

@[simp, grind =] lemma logSinAntideriv_neg_right (α θ : ℝ) :
    logSinAntideriv α (-θ) = logSinAntideriv α θ := by simp [logSinAntideriv]

/-- The cosine logarithmic trigonometric integral $L_c = \int_a^b \cos\theta
\log\frac{\Delta - \alpha'}{\Delta + \alpha'}\,\mathrm{d}\theta$. -/
def logCosIntegral (α a b : ℝ) : ℝ :=
  ∫ θ in a..b,
    Real.cos θ * Real.log ((deltaFactor α θ - alphaPrime α) / (deltaFactor α θ + alphaPrime α))

/-- Unfolding identity for `logCosIntegral`. -/
lemma logCosIntegral_def (α a b : ℝ) :
    logCosIntegral α a b = ∫ θ in a..b, Real.cos θ *
      Real.log ((deltaFactor α θ - alphaPrime α) / (deltaFactor α θ + alphaPrime α)) := by rfl

@[simp, grind =] lemma logCosIntegral_self (α a : ℝ) : logCosIntegral α a a = 0 := by
  simp [logCosIntegral]
@[simp, grind =] lemma logCosIntegral_neg_left (α a b : ℝ) :
    logCosIntegral (-α) a b = logCosIntegral α a b := by simp [logCosIntegral]

/-- The sine logarithmic trigonometric integral $L_s = \int_a^b \sin\theta
\log\frac{\Delta - \alpha'}{\Delta + \alpha'}\,\mathrm{d}\theta$. -/
def logSinIntegral (α a b : ℝ) : ℝ :=
  ∫ θ in a..b,
    Real.sin θ * Real.log ((deltaFactor α θ - alphaPrime α) / (deltaFactor α θ + alphaPrime α))

/-- Unfolding identity for `logSinIntegral`. -/
lemma logSinIntegral_def (α a b : ℝ) :
    logSinIntegral α a b = ∫ θ in a..b, Real.sin θ *
      Real.log ((deltaFactor α θ - alphaPrime α) / (deltaFactor α θ + alphaPrime α)) := by rfl

@[simp, grind =] lemma logSinIntegral_self (α a : ℝ) : logSinIntegral α a a = 0 := by
  simp [logSinIntegral]
@[simp, grind =] lemma logSinIntegral_neg_left (α a b : ℝ) :
    logSinIntegral (-α) a b = logSinIntegral α a b := by simp [logSinIntegral]

private lemma continuousOn_log_delta_ratio {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    ContinuousOn
      (fun θ ↦ Real.log ((deltaFactor α θ - alphaPrime α) / (deltaFactor α θ + alphaPrime α)))
      [[a, b]] := by
  have hsub := uIcc_subset_Ioo_pi_div_two ha hb
  refine ContinuousOn.log ?_ fun θ hθ ↦ ?_
  · exact ((continuous_deltaFactor α).continuousOn.sub continuousOn_const).div
      ((continuous_deltaFactor α).continuousOn.add continuousOn_const) fun θ _ ↦
      (deltaFactor_add_alphaPrime_pos hα0.le hα1 θ).ne'
  · exact (div_pos (deltaFactor_sub_alphaPrime_pos hα0 hα1 (hsub hθ))
      (deltaFactor_add_alphaPrime_pos hα0.le hα1 θ)).ne'

private lemma log_delta_ratio_neg {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    Real.log ((deltaFactor α θ - alphaPrime α) / (deltaFactor α θ + alphaPrime α)) < 0 := by
  have hlt : (deltaFactor α θ - alphaPrime α) / (deltaFactor α θ + alphaPrime α) < 1 :=
    (div_lt_one (deltaFactor_add_alphaPrime_pos hα0.le hα1 θ)).2
      (by linarith [alphaPrime_pos hα0.le hα1])
  exact Real.log_neg (div_pos (deltaFactor_sub_alphaPrime_pos hα0 hα1 hθ)
    (deltaFactor_add_alphaPrime_pos hα0.le hα1 θ)) hlt

private lemma hasDerivAt_log_delta_sub_div_add {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt
      (fun t ↦ Real.log ((deltaFactor α t - alphaPrime α) / (deltaFactor α t + alphaPrime α)))
      (-2 * alphaPrime α * Real.sin θ / (deltaFactor α θ * Real.cos θ)) θ := by
  have hsub_pos := deltaFactor_sub_alphaPrime_pos hα0 hα1 hθ
  have hadd_pos := deltaFactor_add_alphaPrime_pos hα0.le hα1 θ
  have hdpos := deltaFactor_pos hα0.le hα1 θ; have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hnum : HasDerivAt (fun t ↦ deltaFactor α t - alphaPrime α)
      (-(α ^ 2 * Real.sin θ * Real.cos θ) / deltaFactor α θ) θ :=
    (hasDerivAt_deltaFactor hα0.le hα1 θ).sub_const _
  have hden : HasDerivAt (fun t ↦ deltaFactor α t + alphaPrime α)
      (-(α ^ 2 * Real.sin θ * Real.cos θ) / deltaFactor α θ) θ :=
    (hasDerivAt_deltaFactor hα0.le hα1 θ).add_const _
  refine ((hnum.div hden hadd_pos.ne').log (div_pos hsub_pos hadd_pos).ne').congr_deriv ?_
  dsimp only [Pi.div_apply]
  have hap := alphaPrime_sq hα0.le hα1; have hdsq := deltaFactor_sq hα0.le hα1 θ
  have htrig := Real.sin_sq_add_cos_sq θ
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := eq_sub_of_add_eq htrig
  field_simp [hsub_pos.ne', hadd_pos.ne', hdpos.ne', hcos]
  linear_combination 2 * Real.sin θ * alphaPrime α * (hdsq - hap - α ^ 2 * htrig)

private lemma hasDerivAt_log_delta_add_sub_mul_sin {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt
      (fun t ↦ Real.log ((deltaFactor α t + alphaPrime α * Real.sin t) /
        (deltaFactor α t - alphaPrime α * Real.sin t)))
      (2 * alphaPrime α / (deltaFactor α θ * Real.cos θ)) θ := by
  have hp := deltaFactor_add_alphaPrime_mul_sin_pos hα0.le hα1 hθ
  have hm := deltaFactor_sub_alphaPrime_mul_sin_pos hα0.le hα1 hθ
  have hdpos := deltaFactor_pos hα0.le hα1 θ; have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hnum := (hasDerivAt_deltaFactor hα0.le hα1 θ).add
    ((Real.hasDerivAt_sin θ).const_mul (alphaPrime α))
  have hden := (hasDerivAt_deltaFactor hα0.le hα1 θ).sub
    ((Real.hasDerivAt_sin θ).const_mul (alphaPrime α))
  refine ((hnum.div hden hm.ne').log (div_pos hp hm).ne').congr_deriv ?_
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply]
  have hap := alphaPrime_sq hα0.le hα1; have hdsq := deltaFactor_sq hα0.le hα1 θ
  have htrig := Real.sin_sq_add_cos_sq θ
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := eq_sub_of_add_eq htrig
  have hdiff : (deltaFactor α θ - Real.sin θ * alphaPrime α) *
      (deltaFactor α θ + Real.sin θ * alphaPrime α) = Real.cos θ ^ 2 := by
    have h1 : (deltaFactor α θ - Real.sin θ * alphaPrime α) *
        (deltaFactor α θ + Real.sin θ * alphaPrime α) =
        deltaFactor α θ ^ 2 - Real.sin θ ^ 2 * alphaPrime α ^ 2 := by ring
    rw [h1, hdsq, hap, hsin_sq]; ring
  field_simp [hp.ne', hm.ne', hdpos.ne', hcos]
  rw [hdiff]; field_simp [hcos]
  linear_combination 2 * alphaPrime α * hdsq

/-- Derivative of `logCosAntideriv` equals
$\cos\theta \log \frac{\Delta - \alpha'}{\Delta + \alpha'}$. -/
lemma hasDerivAt_logCosAntideriv {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (logCosAntideriv α)
      (Real.cos θ * Real.log ((deltaFactor α θ - alphaPrime α) / (deltaFactor α θ + alphaPrime α)))
      θ := by
  have hd1 := (Real.hasDerivAt_sin θ).mul (hasDerivAt_log_delta_sub_div_add hα0 hα1 hθ)
  have hd2 := hasDerivAt_log_delta_add_sub_mul_sin hα0 hα1 hθ
  have hd3 := (hasDerivAt_arcsin_mul_sin hα0.le hα1 θ).const_mul (2 * (alphaPrime α / α))
  refine ((hd1.add hd2).sub hd3).congr_deriv ?_
  have hα := hα0.ne'; have hdpos := (deltaFactor_pos hα0.le hα1 θ).ne'
  have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'; have htrig := Real.sin_sq_add_cos_sq θ
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := eq_sub_of_add_eq htrig
  field_simp [hα, hdpos, hcos]; rw [hsin_sq]; ring

/-- Closed-form evaluation of `logCosIntegral` via `logCosAntideriv` for $0 < \alpha < 1$. -/
theorem logCosIntegral_eq {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    logCosIntegral α a b = logCosAntideriv α b - logCosAntideriv α a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hθ ↦ hasDerivAt_logCosAntideriv hα0 hα1 (uIcc_subset_Ioo_pi_div_two ha hb hθ))
    (Real.continuous_cos.continuousOn.mul
      (continuousOn_log_delta_ratio hα0 hα1 ha hb)).intervalIntegrable

/-- Derivative of `logSinAntideriv` equals
$\sin\theta \log \frac{\Delta - \alpha'}{\Delta + \alpha'}$. -/
lemma hasDerivAt_logSinAntideriv {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (logSinAntideriv α)
      (Real.sin θ * Real.log ((deltaFactor α θ - alphaPrime α) / (deltaFactor α θ + alphaPrime α)))
      θ := by
  have hd1 := (Real.hasDerivAt_cos θ).neg.mul (hasDerivAt_log_delta_sub_div_add hα0 hα1 hθ)
  have hd2 := (hasDerivAt_log_mul_cos_add_deltaFactor hα0.le hα1 hθ).const_mul
    (2 * (alphaPrime α / α))
  refine (hd1.add hd2).congr_deriv ?_
  dsimp only [Pi.mul_apply, Pi.neg_apply]
  have hα := hα0.ne'; have hdpos := (deltaFactor_pos hα0.le hα1 θ).ne'
  have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'
  field_simp [hα, hdpos, hcos]; ring

/-- Closed-form evaluation of `logSinIntegral` via `logSinAntideriv` for $0 < \alpha < 1$. -/
theorem logSinIntegral_eq {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    logSinIntegral α a b = logSinAntideriv α b - logSinAntideriv α a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hθ ↦ hasDerivAt_logSinAntideriv hα0 hα1 (uIcc_subset_Ioo_pi_div_two ha hb hθ))
    (Real.continuous_sin.continuousOn.mul
      (continuousOn_log_delta_ratio hα0 hα1 ha hb)).intervalIntegrable

/-! ### 2. Base integrals I_{0,c}, I_{0,s}, z-derivatives, and Erratum A3 -/

/-- Closed-form base integral $I_{0,c}(s, z; a, b) = \frac{s}{2}(b - a) + \frac{|z|}{4} L_c$. -/
def baseICos (s z a b : ℝ) : ℝ :=
  (s / 2) * (b - a) + (|z| / 4) * logCosIntegral (|z| / √(s ^ 2 + z ^ 2)) a b

/-- Unfolding identity for `baseICos`. -/
lemma baseICos_def (s z a b : ℝ) :
    baseICos s z a b =
      (s / 2) * (b - a) + (|z| / 4) * logCosIntegral (|z| / √(s ^ 2 + z ^ 2)) a b := by rfl

@[simp, grind =] lemma baseICos_self (s z a : ℝ) : baseICos s z a a = 0 := by simp [baseICos]
@[simp, grind =] lemma baseICos_neg (s z a b : ℝ) : baseICos s (-z) a b = baseICos s z a b := by
  simp [baseICos]

/-- Closed-form base integral $I_{0,s}(s, z; a, b) = -\frac{s}{2}(\log\cos b - \log\cos a) +
\frac{|z|}{4} L_s$. -/
def baseISin (s z a b : ℝ) : ℝ :=
  -(s / 2) * (Real.log (Real.cos b) - Real.log (Real.cos a)) +
    (|z| / 4) * logSinIntegral (|z| / √(s ^ 2 + z ^ 2)) a b

/-- Unfolding identity for `baseISin`. -/
lemma baseISin_def (s z a b : ℝ) :
    baseISin s z a b =
      -(s / 2) * (Real.log (Real.cos b) - Real.log (Real.cos a)) +
        (|z| / 4) * logSinIntegral (|z| / √(s ^ 2 + z ^ 2)) a b := by rfl

@[simp, grind =] lemma baseISin_self (s z a : ℝ) : baseISin s z a a = 0 := by simp [baseISin]
@[simp, grind =] lemma baseISin_neg (s z a b : ℝ) : baseISin s (-z) a b = baseISin s z a b := by
  simp [baseISin]

private noncomputable def radZ (s θ w : ℝ) : ℝ := √(s ^ 2 + w ^ 2 * Real.cos θ ^ 2)

private noncomputable def baseICosTerm (s θ w : ℝ) : ℝ :=
  (w / 4) * Real.sin θ * Real.log ((radZ s θ w - s) / (radZ s θ w + s)) +
    (w / 4) * Real.log ((radZ s θ w + s * Real.sin θ) / (radZ s θ w - s * Real.sin θ)) -
    (s / 2) * Real.arcsin (w / √(s ^ 2 + w ^ 2) * Real.sin θ)

private noncomputable def baseISinTerm (s θ w : ℝ) : ℝ :=
  -(w / 4) * Real.cos θ * Real.log ((radZ s θ w - s) / (radZ s θ w + s)) +
    (s / 2) * Real.log (w * Real.cos θ + radZ s θ w)

private lemma alpha_param_bounds {s w : ℝ} (hs : 0 < s) (hw : 0 < w) :
    0 < w / √(s ^ 2 + w ^ 2) ∧ w / √(s ^ 2 + w ^ 2) < 1 := by
  have hS : 0 < √(s ^ 2 + w ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hlt : w < √(s ^ 2 + w ^ 2) := by
    calc w = √(w ^ 2) := (Real.sqrt_sq hw.le).symm
      _ < √(s ^ 2 + w ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg w) (by linarith [sq_pos_of_pos hs])
  exact ⟨div_pos hw hS, (div_lt_one hS).2 hlt⟩

private lemma alphaPrime_param_eq {s w : ℝ} (hs : 0 < s) :
    alphaPrime (w / √(s ^ 2 + w ^ 2)) = s / √(s ^ 2 + w ^ 2) := by
  have hS : 0 < √(s ^ 2 + w ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hSsq : √(s ^ 2 + w ^ 2) ^ 2 = s ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
  rw [alphaPrime_def, ← Real.sqrt_sq (div_pos hs hS).le]; congr 1
  rw [div_pow, div_pow, hSsq]; field_simp [hSsq]; ring

private lemma deltaFactor_param_eq {s θ w : ℝ} (hs : 0 < s) :
    deltaFactor (w / √(s ^ 2 + w ^ 2)) θ = radZ s θ w / √(s ^ 2 + w ^ 2) := by
  have hS : 0 < √(s ^ 2 + w ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hSsq : √(s ^ 2 + w ^ 2) ^ 2 = s ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
  have hrad : 0 < radZ s θ w := Real.sqrt_pos.2 (by positivity)
  have hradsq : radZ s θ w ^ 2 = s ^ 2 + w ^ 2 * Real.cos θ ^ 2 := Real.sq_sqrt (by positivity)
  rw [deltaFactor_def, ← Real.sqrt_sq (div_pos hrad hS).le]; congr 1
  rw [div_pow, div_pow, hradsq, hSsq]
  have htrig := Real.sin_sq_add_cos_sq θ
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := eq_sub_of_add_eq htrig
  field_simp [hSsq]; rw [hsin_sq]; ring

private lemma radZ_sub_div_add_eq {s θ w : ℝ} (hs : 0 < s) :
    (deltaFactor (w / √(s ^ 2 + w ^ 2)) θ - alphaPrime (w / √(s ^ 2 + w ^ 2))) /
      (deltaFactor (w / √(s ^ 2 + w ^ 2)) θ + alphaPrime (w / √(s ^ 2 + w ^ 2))) =
      (radZ s θ w - s) / (radZ s θ w + s) := by
  have hS : √(s ^ 2 + w ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [alphaPrime_param_eq hs, deltaFactor_param_eq hs]; field_simp [hS]

private lemma radZ_sin_ratio_eq {s θ w : ℝ} (hs : 0 < s) :
    (deltaFactor (w / √(s ^ 2 + w ^ 2)) θ +
        alphaPrime (w / √(s ^ 2 + w ^ 2)) * Real.sin θ) /
      (deltaFactor (w / √(s ^ 2 + w ^ 2)) θ -
        alphaPrime (w / √(s ^ 2 + w ^ 2)) * Real.sin θ) =
      (radZ s θ w + s * Real.sin θ) / (radZ s θ w - s * Real.sin θ) := by
  have hS : √(s ^ 2 + w ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [alphaPrime_param_eq hs, deltaFactor_param_eq hs]; field_simp [hS]

private lemma radZ_sub_pos {s θ w : ℝ} (hw : 0 < w)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) : 0 < radZ s θ w - s := by
  have hcos := Real.cos_pos_of_mem_Ioo hθ
  rw [sub_pos, radZ]
  exact Real.lt_sqrt_of_sq_lt (by nlinarith [mul_pos (sq_pos_of_pos hw) (sq_pos_of_pos hcos)])

private lemma radZ_sub_mul_sin_pos {s θ w : ℝ} (hs : 0 < s) (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    0 < radZ s θ w - s * |Real.sin θ| := by
  have hsin := sin_sq_lt_one_of_mem_Ioo hθ
  simp only [radZ]
  rw [sub_pos, ← sq_lt_sq₀ (mul_nonneg hs.le (abs_nonneg _)) (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity), mul_pow, sq_abs]
  nlinarith [sq_pos_of_pos hs, sq_nonneg w, sq_nonneg (Real.cos θ)]

private lemma hasDerivAt_radZ {s θ z : ℝ} (hs : 0 < s) :
    HasDerivAt (radZ s θ) (z * Real.cos θ ^ 2 / radZ s θ z) z := by
  have hpos : 0 < s ^ 2 + z ^ 2 * Real.cos θ ^ 2 := by positivity
  have hd : HasDerivAt (fun w ↦ s ^ 2 + w ^ 2 * Real.cos θ ^ 2)
      (0 + 2 * z ^ (2 - 1) * Real.cos θ ^ 2) z :=
    (hasDerivAt_const z _).add ((hasDerivAt_pow 2 z).mul_const _)
  have hsq := hd.sqrt hpos.ne'
  change HasDerivAt (radZ s θ) _ z at hsq
  refine hsq.congr_deriv ?_
  have hr : radZ s θ z ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  simp only [radZ] at hr ⊢; field_simp [hr]; ring

private lemma hasDerivAt_S {s z : ℝ} (hs : 0 < s) :
    HasDerivAt (fun w ↦ √(s ^ 2 + w ^ 2)) (z / √(s ^ 2 + z ^ 2)) z := by
  have hfun : (fun w ↦ √(s ^ 2 + w ^ 2)) = radZ s 0 := by ext w; simp [radZ]
  rw [hfun]
  simpa [radZ] using hasDerivAt_radZ (θ := 0) hs (z := z)

private lemma hasDerivAt_log_radZ_ratio {s θ z : ℝ} (hs : 0 < s) (hz : 0 < z)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (fun w ↦ Real.log ((radZ s θ w - s) / (radZ s θ w + s)))
      (2 * s / (z * radZ s θ z)) z := by
  have hR_pos : 0 < radZ s θ z := Real.sqrt_pos.2 (by positivity)
  have hRm := (radZ_sub_pos (s := s) hz hθ).ne'; have hRp := (add_pos hR_pos hs).ne'
  have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hdR := hasDerivAt_radZ (θ := θ) hs (z := z)
  refine (((hdR.sub_const s).div (hdR.add_const s) hRp).log
    (div_ne_zero hRm hRp)).congr_deriv ?_
  dsimp only [Pi.div_apply]
  have hRsq : radZ s θ z ^ 2 = s ^ 2 + z ^ 2 * Real.cos θ ^ 2 := Real.sq_sqrt (by positivity)
  field_simp [hRm, hRp, hR_pos.ne', hz.ne', hcos]; ring_nf; rw [hRsq]; ring

private lemma baseICosTerm_eq {s θ w : ℝ} (hs : 0 < s) (hw : 0 < w) :
    (w / 4) * logCosAntideriv (w / √(s ^ 2 + w ^ 2)) θ = baseICosTerm s θ w := by
  have hS : √(s ^ 2 + w ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [logCosAntideriv_def, radZ_sub_div_add_eq hs, radZ_sin_ratio_eq hs, alphaPrime_param_eq hs,
    baseICosTerm]
  field_simp [hS, hw.ne']; ring

private lemma hasDerivAt_baseICosTerm {s θ z : ℝ} (hs : 0 < s) (hz : 0 < z)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (baseICosTerm s θ)
      ((1 / 4) * (Real.sin θ * Real.log ((radZ s θ z - s) / (radZ s θ z + s)) +
        Real.log ((radZ s θ z + s * Real.sin θ) / (radZ s θ z - s * Real.sin θ)))) z := by
  set S : ℝ → ℝ := fun w ↦ √(s ^ 2 + w ^ 2)
  have hR_pos : 0 < radZ s θ z := Real.sqrt_pos.2 (by positivity)
  have hS_pos : 0 < S z := Real.sqrt_pos.2 (by positivity)
  have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hsin_abs := radZ_sub_mul_sin_pos (w := z) hs hθ
  have hRsinp : 0 < radZ s θ z + s * Real.sin θ := by nlinarith [neg_le_abs (Real.sin θ)]
  have hRsinm : 0 < radZ s θ z - s * Real.sin θ := by nlinarith [le_abs_self (Real.sin θ)]
  have hdR := hasDerivAt_radZ (θ := θ) hs (z := z)
  have hdS := hasDerivAt_S hs (z := z)
  have hdlog1 := hasDerivAt_log_radZ_ratio hs hz hθ
  have hdlog2 : HasDerivAt (fun w ↦ Real.log ((radZ s θ w + s * Real.sin θ) /
        (radZ s θ w - s * Real.sin θ)))
      (-(2 * s * z * Real.sin θ / (S z ^ 2 * radZ s θ z))) z := by
    have hq := ((hdR.add_const _).div (hdR.sub_const _) hRsinm.ne').log
      (div_pos hRsinp hRsinm).ne'
    refine hq.congr_deriv ?_
    dsimp only [Pi.div_apply]
    have hRsq : radZ s θ z ^ 2 = s ^ 2 + z ^ 2 * Real.cos θ ^ 2 := Real.sq_sqrt (by positivity)
    have hSsq : S z ^ 2 = s ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
    have htrig := Real.sin_sq_add_cos_sq θ
    field_simp [hRsinp.ne', hRsinm.ne', hR_pos.ne', hS_pos.ne', hcos]
    linear_combination 2 * s * Real.sin θ * (hRsq - Real.cos θ ^ 2 * hSsq - s ^ 2 * htrig)
  have hdarcsin : HasDerivAt (fun w ↦ Real.arcsin (w / S w * Real.sin θ))
      (s ^ 2 * Real.sin θ / (S z ^ 2 * radZ s θ z)) z := by
    have hαb := alpha_param_bounds hs hz
    have hlt := abs_lt.1 (abs_mul_sin_lt_one hαb.1.le hαb.2 θ)
    have hlin : HasDerivAt (fun w ↦ w / S w * Real.sin θ)
        ((1 * S z - z * (z / √(s ^ 2 + z ^ 2))) / S z ^ 2 * Real.sin θ) z :=
      ((hasDerivAt_id z).div hdS hS_pos.ne').mul_const (Real.sin θ)
    refine ((Real.hasDerivAt_arcsin (by linarith) (by linarith)).comp z hlin).congr_deriv ?_
    have hRsq : radZ s θ z ^ 2 = s ^ 2 + z ^ 2 * Real.cos θ ^ 2 := Real.sq_sqrt (by positivity)
    have hSsq : S z ^ 2 = s ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
    have htrig := Real.sin_sq_add_cos_sq θ
    have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := eq_sub_of_add_eq htrig
    have hsqrt_eq : √(1 - (z / S z * Real.sin θ) ^ 2) = radZ s θ z / S z := by
      rw [← Real.sqrt_sq (div_pos hR_pos hS_pos).le]; congr 1
      rw [mul_pow, div_pow, div_pow, hRsq, hSsq]
      field_simp [hSsq]; rw [hsin_sq]; ring
    rw [hsqrt_eq]
    have hS_eq : √(s ^ 2 + z ^ 2) = S z := rfl
    rw [hS_eq]
    field_simp [hR_pos.ne', hS_pos.ne']
    rw [hSsq]; ring
  have h1 := (((hasDerivAt_id z).div_const 4).mul_const (Real.sin θ)).mul hdlog1
  have h2 := ((hasDerivAt_id z).div_const 4).mul hdlog2
  have h3 := hdarcsin.const_mul (s / 2)
  refine ((h1.add h2).sub h3).congr_deriv ?_
  dsimp only [Pi.mul_apply, id_eq]
  have hSsq : S z ^ 2 = s ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  field_simp [hz.ne', hR_pos.ne', hS_pos.ne']
  rw [hSsq]; ring

/-- Derivative of `baseICos` wrt $z$ for $z > 0$, $s > 0$, and $a, b \in (-\pi/2, \pi/2)$. -/
theorem hasDerivAt_baseICos_of_pos {s z a b : ℝ} (hs : 0 < s) (hz : 0 < z)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (fun w ↦ baseICos s w a b)
      ((1 / 4) * logCosIntegral (z / √(s ^ 2 + z ^ 2)) a b +
        (s / (2 * √(s ^ 2 + z ^ 2))) *
          ∫ θ in a..b, Real.cos θ / deltaFactor (z / √(s ^ 2 + z ^ 2)) θ) z := by
  have hev : (fun w ↦ baseICos s w a b) =ᶠ[𝓝 z]
      fun w ↦ (s / 2) * (b - a) + (baseICosTerm s b w - baseICosTerm s a w) := by
    filter_upwards [lt_mem_nhds hz] with w hw
    have hα := alpha_param_bounds hs hw
    simp only [baseICos_def, abs_of_pos hw, logCosIntegral_eq hα.1 hα.2 ha hb, mul_sub,
      baseICosTerm_eq hs hw]
  have hd := (hasDerivAt_const z ((s / 2) * (b - a))).add
    ((hasDerivAt_baseICosTerm hs hz hb).sub (hasDerivAt_baseICosTerm hs hz ha))
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  have hα := alpha_param_bounds hs hz
  have hint := integral_secDeltaRatio_neg_one hα.1 hα.2 ha hb
  have hcongr : ∫ θ in a..b, secDeltaRatio (z / √(s ^ 2 + z ^ 2)) θ ^ (-1 : ℤ) =
      ∫ θ in a..b, Real.cos θ / deltaFactor (z / √(s ^ 2 + z ^ 2)) θ :=
    intervalIntegral.integral_congr fun θ _ ↦ by rw [secDeltaRatio_def, zpow_neg_one, inv_div]
  rw [← hcongr, hint, logCosIntegral_eq hα.1 hα.2 ha hb, logCosAntideriv_def, logCosAntideriv_def,
    radZ_sub_div_add_eq hs, radZ_sub_div_add_eq hs, radZ_sin_ratio_eq hs, radZ_sin_ratio_eq hs,
    alphaPrime_param_eq hs]
  have hS : √(s ^ 2 + z ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp [hS, hz.ne']; ring

/-- Derivative of `baseICos` wrt $z$ for $z < 0$, $s > 0$, and $a, b \in (-\pi/2, \pi/2)$. -/
theorem hasDerivAt_baseICos_of_neg {s z a b : ℝ} (hs : 0 < s) (hz : z < 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (fun w ↦ baseICos s w a b)
      (-((1 / 4) * logCosIntegral (|z| / √(s ^ 2 + z ^ 2)) a b) -
        (s / (2 * √(s ^ 2 + z ^ 2))) *
          ∫ θ in a..b, Real.cos θ / deltaFactor (|z| / √(s ^ 2 + z ^ 2)) θ) z := by
  have hd := (hasDerivAt_baseICos_of_pos hs (neg_pos.2 hz) ha hb).comp z (hasDerivAt_neg z)
  change HasDerivAt (fun w ↦ baseICos s (-w) a b) _ z at hd
  have hfun : (fun w ↦ baseICos s (-w) a b) = fun w ↦ baseICos s w a b := by
    ext w; exact baseICos_neg s w a b
  rw [hfun] at hd; rw [abs_of_neg hz]; convert hd using 1; simp only [neg_sq]; ring

private lemma baseISinTerm_eq {s θ w : ℝ} (hs : 0 < s) (hw : 0 < w)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    (w / 4) * logSinAntideriv (w / √(s ^ 2 + w ^ 2)) θ =
      baseISinTerm s θ w - (s / 2) * Real.log (√(s ^ 2 + w ^ 2)) := by
  have hS : 0 < √(s ^ 2 + w ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hcos := Real.cos_pos_of_mem_Ioo hθ
  have hrad : 0 < radZ s θ w := Real.sqrt_pos.2 (by positivity)
  have hsum : 0 < w * Real.cos θ + radZ s θ w := by positivity
  rw [logSinAntideriv_def, radZ_sub_div_add_eq hs, alphaPrime_param_eq hs,
    deltaFactor_param_eq hs, baseISinTerm]
  have h2 : w / √(s ^ 2 + w ^ 2) * Real.cos θ + radZ s θ w / √(s ^ 2 + w ^ 2) =
      (w * Real.cos θ + radZ s θ w) / √(s ^ 2 + w ^ 2) := by ring
  rw [h2, Real.log_div hsum.ne' hS.ne']; field_simp [hS.ne', hw.ne']; ring

private lemma hasDerivAt_baseISinTerm {s θ z : ℝ} (hs : 0 < s) (hz : 0 < z)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (baseISinTerm s θ)
      (-(1 / 4) * Real.cos θ * Real.log ((radZ s θ z - s) / (radZ s θ z + s))) z := by
  have hR_pos : 0 < radZ s θ z := Real.sqrt_pos.2 (by positivity)
  have hcos := Real.cos_pos_of_mem_Ioo hθ
  have hdR := hasDerivAt_radZ (θ := θ) hs (z := z)
  have hdlog1 := hasDerivAt_log_radZ_ratio hs hz hθ
  have hsum_pos : 0 < z * Real.cos θ + radZ s θ z := by positivity
  have hdlog2 : HasDerivAt (fun w ↦ Real.log (w * Real.cos θ + radZ s θ w))
      (Real.cos θ / radZ s θ z) z := by
    refine ((((hasDerivAt_id z).mul_const (Real.cos θ)).add hdR).log hsum_pos.ne').congr_deriv ?_
    dsimp only [Pi.add_apply, id_eq]
    field_simp [hsum_pos.ne', hR_pos.ne']; ring
  have h1 := (((hasDerivAt_id z).div_const 4).neg.mul_const (Real.cos θ)).mul hdlog1
  refine (h1.add (hdlog2.const_mul (s / 2))).congr_deriv ?_
  dsimp only [Pi.mul_apply, Pi.neg_apply, id_eq]
  field_simp [hz.ne', hR_pos.ne']; ring

/-- Derivative of `baseISin` wrt $z$ for $z > 0$, $s > 0$, and $a, b \in (-\pi/2, \pi/2)$. -/
theorem hasDerivAt_baseISin_of_pos {s z a b : ℝ} (hs : 0 < s) (hz : 0 < z)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (fun w ↦ baseISin s w a b)
      ((1 / 4) * logSinIntegral (z / √(s ^ 2 + z ^ 2)) a b +
        (s / (2 * √(s ^ 2 + z ^ 2))) *
          ∫ θ in a..b, Real.sin θ / deltaFactor (z / √(s ^ 2 + z ^ 2)) θ) z := by
  have hev : (fun w ↦ baseISin s w a b) =ᶠ[𝓝 z] fun w ↦
      -(s / 2) * (Real.log (Real.cos b) - Real.log (Real.cos a)) +
        (baseISinTerm s b w - baseISinTerm s a w) := by
    filter_upwards [lt_mem_nhds hz] with w hw
    have hα := alpha_param_bounds hs hw
    simp only [baseISin_def, abs_of_pos hw, logSinIntegral_eq hα.1 hα.2 ha hb, mul_sub,
      baseISinTerm_eq hs hw hb, baseISinTerm_eq hs hw ha]
    ring
  have hd := (hasDerivAt_const z
      (-(s / 2) * (Real.log (Real.cos b) - Real.log (Real.cos a)))).add
    ((hasDerivAt_baseISinTerm hs hz hb).sub (hasDerivAt_baseISinTerm hs hz ha))
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  have hα := alpha_param_bounds hs hz
  have hint := integral_secDeltaRatio_neg_one_mul_tan hα.1 hα.2 ha hb
  have hcongr : ∫ θ in a..b,
      secDeltaRatio (z / √(s ^ 2 + z ^ 2)) θ ^ (-1 : ℤ) * (Real.sin θ / Real.cos θ) =
      ∫ θ in a..b, Real.sin θ / deltaFactor (z / √(s ^ 2 + z ^ 2)) θ :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      have hcos := (Real.cos_pos_of_mem_Ioo (uIcc_subset_Ioo_pi_div_two ha hb hθ)).ne'
      rw [secDeltaRatio_def, zpow_neg_one, inv_div]; field_simp [hcos]
  rw [← hcongr, hint, logSinIntegral_eq hα.1 hα.2 ha hb, logSinAntideriv_def, logSinAntideriv_def,
    radZ_sub_div_add_eq hs, radZ_sub_div_add_eq hs, alphaPrime_param_eq hs,
    deltaFactor_param_eq hs, deltaFactor_param_eq hs]
  have hS : √(s ^ 2 + z ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hcb := Real.cos_pos_of_mem_Ioo hb; have hca := Real.cos_pos_of_mem_Ioo ha
  have hrb : 0 < radZ s b z := Real.sqrt_pos.2 (by positivity)
  have hra : 0 < radZ s a z := Real.sqrt_pos.2 (by positivity)
  have h2b : z / √(s ^ 2 + z ^ 2) * Real.cos b + radZ s b z / √(s ^ 2 + z ^ 2) =
      (z * Real.cos b + radZ s b z) / √(s ^ 2 + z ^ 2) := by ring
  have h2a : z / √(s ^ 2 + z ^ 2) * Real.cos a + radZ s a z / √(s ^ 2 + z ^ 2) =
      (z * Real.cos a + radZ s a z) / √(s ^ 2 + z ^ 2) := by ring
  rw [h2b, h2a, Real.log_div (by positivity) hS, Real.log_div (by positivity) hS]
  field_simp [hS, hz.ne']; ring

/-- Derivative of `baseISin` wrt $z$ for $z < 0$, $s > 0$, and $a, b \in (-\pi/2, \pi/2)$. -/
theorem hasDerivAt_baseISin_of_neg {s z a b : ℝ} (hs : 0 < s) (hz : z < 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (fun w ↦ baseISin s w a b)
      (-((1 / 4) * logSinIntegral (|z| / √(s ^ 2 + z ^ 2)) a b) -
        (s / (2 * √(s ^ 2 + z ^ 2))) *
          ∫ θ in a..b, Real.sin θ / deltaFactor (|z| / √(s ^ 2 + z ^ 2)) θ) z := by
  have hd := (hasDerivAt_baseISin_of_pos hs (neg_pos.2 hz) ha hb).comp z (hasDerivAt_neg z)
  change HasDerivAt (fun w ↦ baseISin s (-w) a b) _ z at hd
  have hfun : (fun w ↦ baseISin s (-w) a b) = fun w ↦ baseISin s w a b := by
    ext w; exact baseISin_neg s w a b
  rw [hfun] at hd; rw [abs_of_neg hz]; convert hd using 1; simp only [neg_sq]; ring

/-- Counterexample showing that omitting the $1/4$ factor on $L_c$ in
$\partial I_{0,c}/\partial z$ fails at $s = 1$, $z = 1$, $a = 0$, $b = \pi / 4$. -/
theorem erratum_baseICos_deriv_counterexample :
    deriv (fun w ↦ baseICos 1 w 0 (π / 4)) 1 ≠
      logCosIntegral (1 / √((1 : ℝ) ^ 2 + 1 ^ 2)) 0 (π / 4) +
        (1 / (2 * √((1 : ℝ) ^ 2 + 1 ^ 2))) *
          ∫ θ in (0 : ℝ)..(π / 4), Real.cos θ / deltaFactor (1 / √((1 : ℝ) ^ 2 + 1 ^ 2)) θ := by
  have ha : (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], by positivity⟩
  have hb : (π / 4 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hsub : Icc (0 : ℝ) (π / 4) ⊆ Ioo (-(π / 2)) (π / 2) := by
    rw [← uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 4)]; exact uIcc_subset_Ioo_pi_div_two ha hb
  rw [(hasDerivAt_baseICos_of_pos (s := 1) (z := 1) one_pos one_pos ha hb).deriv]
  have hα := alpha_param_bounds one_pos one_pos
  have hneg : logCosIntegral (1 / √((1 : ℝ) ^ 2 + 1 ^ 2)) 0 (π / 4) < 0 := by
    rw [logCosIntegral_def, ← neg_pos, ← intervalIntegral.integral_neg]
    have hcont : ContinuousOn (fun θ ↦ -Real.cos θ *
        Real.log ((deltaFactor (1 / √((1 : ℝ) ^ 2 + 1 ^ 2)) θ -
          alphaPrime (1 / √((1 : ℝ) ^ 2 + 1 ^ 2))) /
          (deltaFactor (1 / √((1 : ℝ) ^ 2 + 1 ^ 2)) θ +
          alphaPrime (1 / √((1 : ℝ) ^ 2 + 1 ^ 2))))) (Icc 0 (π / 4)) := by
      have hlog := continuousOn_log_delta_ratio hα.1 hα.2 ha hb
      rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 4)] at hlog
      exact Real.continuous_cos.neg.continuousOn.mul hlog
    refine intervalIntegral.integral_pos (by positivity)
      (hcont.congr fun θ _ ↦ by ring)
      (fun θ hθ ↦ by
        have hθ' := hsub ⟨hθ.1.le, hθ.2⟩
        have hmul := mul_nonpos_of_nonneg_of_nonpos (Real.cos_pos_of_mem_Ioo hθ').le
          (log_delta_ratio_neg hα.1 hα.2 hθ').le
        linarith)
      ⟨0, left_mem_Icc.2 (by positivity), by simpa using log_delta_ratio_neg hα.1 hα.2 ha⟩
  intro heq; linarith

/-- Counterexample showing that omitting the $1/4$ factor on $L_s$ in
$\partial I_{0,s}/\partial z$ fails at $s = 1$, $z = 1$, $a = 0$, $b = \pi / 4$. -/
theorem erratum_baseISin_deriv_counterexample :
    deriv (fun w ↦ baseISin 1 w 0 (π / 4)) 1 ≠
      logSinIntegral (1 / √((1 : ℝ) ^ 2 + 1 ^ 2)) 0 (π / 4) +
        (1 / (2 * √((1 : ℝ) ^ 2 + 1 ^ 2))) *
          ∫ θ in (0 : ℝ)..(π / 4), Real.sin θ / deltaFactor (1 / √((1 : ℝ) ^ 2 + 1 ^ 2)) θ := by
  have ha : (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], by positivity⟩
  have hb : (π / 4 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hsub : Icc (0 : ℝ) (π / 4) ⊆ Ioo (-(π / 2)) (π / 2) := by
    rw [← uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 4)]; exact uIcc_subset_Ioo_pi_div_two ha hb
  rw [(hasDerivAt_baseISin_of_pos (s := 1) (z := 1) one_pos one_pos ha hb).deriv]
  have hα := alpha_param_bounds one_pos one_pos
  have hneg : logSinIntegral (1 / √((1 : ℝ) ^ 2 + 1 ^ 2)) 0 (π / 4) < 0 := by
    rw [logSinIntegral_def, ← neg_pos, ← intervalIntegral.integral_neg]
    have hcont : ContinuousOn (fun θ ↦ -Real.sin θ *
        Real.log ((deltaFactor (1 / √((1 : ℝ) ^ 2 + 1 ^ 2)) θ -
          alphaPrime (1 / √((1 : ℝ) ^ 2 + 1 ^ 2))) /
          (deltaFactor (1 / √((1 : ℝ) ^ 2 + 1 ^ 2)) θ +
          alphaPrime (1 / √((1 : ℝ) ^ 2 + 1 ^ 2))))) (Icc 0 (π / 4)) := by
      have hlog := continuousOn_log_delta_ratio hα.1 hα.2 ha hb
      rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 4)] at hlog
      exact Real.continuous_sin.neg.continuousOn.mul hlog
    refine intervalIntegral.integral_pos (by positivity)
      (hcont.congr fun θ _ ↦ by ring)
      (fun θ hθ ↦ by
        have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, pi_pos])
        have hmul := mul_nonpos_of_nonneg_of_nonpos hsin
          (log_delta_ratio_neg hα.1 hα.2 (hsub ⟨hθ.1.le, hθ.2⟩)).le
        linarith)
      ⟨π / 4, right_mem_Icc.2 (by positivity), by
        have hsin : 0 < Real.sin (π / 4) :=
          Real.sin_pos_of_mem_Ioo ⟨by positivity, by linarith [pi_pos]⟩
        have hmul := mul_neg_of_pos_of_neg hsin (log_delta_ratio_neg hα.1 hα.2 hb)
        linarith⟩
  intro heq; linarith

end

end Papers.arxiv_1902_05501
