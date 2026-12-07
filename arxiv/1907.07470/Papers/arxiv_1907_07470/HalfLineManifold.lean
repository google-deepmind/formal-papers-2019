module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Siemer, Ivan Ovsyannikov, Jens D. M.
   Rademacher, "Inhomogeneous domain walls in spintronic nanowires", arXiv:1907.07470,
   https://arxiv.org/abs/1907.07470v2, DOI: https://doi.org/10.1088/1361-6544/ab6f4e. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_1907_07470.Defs
import PaperLib.Analysis.SpecialFunctions.ComplexSinc
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Saddle Equilibrium Branches, Trajectory Gluing, IVP Uniqueness, and BCF Perron Calculus

This module constructs smooth ($C^\infty$) saddle equilibrium branches on the blow-up charts
$\{\theta = 0\}$ and $\{\theta = \pi\}$, proves trajectory gluing on half-lines, strip
invariance on $(0, \pi)$, right-half-line Grönwall IVP uniqueness, inhomogeneity for
$c_p \neq 0, \beta \neq 0$, and the Banach-algebra Nemytskii/inversion $C^\infty$ calculus on
bounded continuous functions together with variational integrating factors for `arXiv:1907.07470v2`,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_07470.Param7`, `baseParam7`, `z0Saddle`, `E0Saddle`, `zPiSaddleCodim2`,
  `EPiSaddleCodim2`, `EPiMinus`: 7-tuple parameter space and smooth saddle equilibrium branches.
* `Papers.arxiv_1907_07470.IsDomainWall.isInhomogeneousDomainWall_of_ccp_ne_zero`,
  `glueTrajAt`, `glueTraj`, `isCoherent2Sol_glueTrajAt`, `isCoherent2Sol_glueTraj`,
  `theta_mem_Ioo_of_deriv`, `eqOn_Ici_of_coherent2_ivp`: inhomogeneity for $c_p \neq 0$,
  $\beta \neq 0$, trajectory gluing, $(0, \pi)$ invariance, and Grönwall uniqueness.
* `Papers.arxiv_1907_07470.bcfMap`, `hasFDerivAt_bcfMap`, `contDiff_bcfMap`, `bcfInvOneAdd`,
  `contDiffAt_bcfInvOneAdd`, `bcfInvOneAdd_apply_of_norm_lt_one`, `bcf_trig_diff_cos`,
  `bcf_trig_diff_sin`: $C^\infty$ Nemytskii and algebraic inversion calculus on bounded continuous
  functions.
* `Papers.arxiv_1907_07470.varRadius`, `varRot`, `varForcingPQ`: variational integrating factor,
  rotation matrix, and parameter-forcing vector.
-/

public section

namespace Papers.arxiv_1907_07470

open Filter Topology MeasureTheory Set
open scoped ContDiff BoundedContinuousFunction

/-! ### 1. Smooth Complex Square Root and Saddle Equilibrium Branches -/

/-- Full 7-tuple parameter vector `(ccp, α, β, h, μ, s, Ω)` for the desingularized blow-up ODE. -/
abbrev Param7 : Type := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

/-- Base parameter 7-tuple `(0, α₀, β₀, h₀, μ₀, s₀, Ω₀)` at $c_p = 0$. -/
noncomputable def baseParam7 (α₀ β₀ h₀ μ₀ : ℝ) : Param7 :=
  (0, α₀, β₀, h₀, μ₀, s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀)

theorem baseParam7_def : baseParam7 = fun α₀ β₀ h₀ μ₀ : ℝ ↦
    (0, α₀, β₀, h₀, μ₀, s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀) := by rfl
@[simp] theorem baseParam7_apply (α₀ β₀ h₀ μ₀ : ℝ) : baseParam7 α₀ β₀ h₀ μ₀ =
    (0, α₀, β₀, h₀, μ₀, s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀) := by rfl

/-- Smooth complex saddle equilibrium $z^0_{\mathrm{sad}} = \frac{1}{2}(B + (-D^0)^{1/2})$ on
$\{\theta = 0\}$, avoiding the negative-real branch cut at $s_0 = 0$. -/
noncomputable def z0Saddle (α β ccp h μ s Ω : ℝ) : ℂ :=
  (chartB α s + (-chartDiscr α β ccp h μ s Ω 0) ^ ((1 : ℂ) / 2)) / 2

theorem z0Saddle_def : z0Saddle = fun α β ccp h μ s Ω : ℝ ↦
    (chartB α s + (-chartDiscr α β ccp h μ s Ω 0) ^ ((1 : ℂ) / 2)) / 2 := by rfl
@[simp] theorem z0Saddle_apply (α β ccp h μ s Ω : ℝ) : z0Saddle α β ccp h μ s Ω =
    (chartB α s + (-chartDiscr α β ccp h μ s Ω 0) ^ ((1 : ℂ) / 2)) / 2 := by rfl

/-- Full 3D saddle equilibrium $E^0_{\mathrm{sad}}(P) = (0, \mathrm{Re}\,z^0_{\mathrm{sad}},
\mathrm{Im}\,z^0_{\mathrm{sad}})$ on $\{\theta = 0\}$. -/
noncomputable def E0Saddle (P : Param7) : ℝ × ℝ × ℝ :=
  let z := z0Saddle P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
  (0, z.re, z.im)

theorem E0Saddle_def : E0Saddle = fun P : Param7 ↦
    (0, (z0Saddle P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2).re,
     (z0Saddle P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2).im) := by rfl
@[simp] theorem E0Saddle_apply (P : Param7) : E0Saddle P =
    (0, (z0Saddle P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2).re,
     (z0Saddle P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2).im) := by rfl

/-- Smooth complex saddle equilibrium $z^\pi_{\mathrm{sad}} = \frac{1}{2}(-B + (-D^\pi)^{1/2})$ on
$\{\theta = \pi\}$ in the codimension-2 regime $0 \le s_0 < 2\sqrt{-\mu_0}/\alpha_0$. -/
noncomputable def zPiSaddleCodim2 (α β ccp h μ s Ω : ℝ) : ℂ :=
  (-chartB α s + (-chartDiscr α β ccp h μ s Ω Real.pi) ^ ((1 : ℂ) / 2)) / 2

theorem zPiSaddleCodim2_def : zPiSaddleCodim2 = fun α β ccp h μ s Ω : ℝ ↦
    (-chartB α s + (-chartDiscr α β ccp h μ s Ω Real.pi) ^ ((1 : ℂ) / 2)) / 2 := by rfl
@[simp] theorem zPiSaddleCodim2_apply (α β ccp h μ s Ω : ℝ) : zPiSaddleCodim2 α β ccp h μ s Ω =
    (-chartB α s + (-chartDiscr α β ccp h μ s Ω Real.pi) ^ ((1 : ℂ) / 2)) / 2 := by rfl

/-- Full 3D saddle equilibrium $E^\pi_{\mathrm{sad}}(P) = (\pi, \mathrm{Re}\,z^\pi_{\mathrm{sad}},
\mathrm{Im}\,z^\pi_{\mathrm{sad}})$ on $\{\theta = \pi\}$ in the codimension-2 regime. -/
noncomputable def EPiSaddleCodim2 (P : Param7) : ℝ × ℝ × ℝ :=
  let z := zPiSaddleCodim2 P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
  (Real.pi, z.re, z.im)

theorem EPiSaddleCodim2_def : EPiSaddleCodim2 = fun P : Param7 ↦ (Real.pi,
    (zPiSaddleCodim2 P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2).re,
    (zPiSaddleCodim2 P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2).im) :=
  by rfl
@[simp] theorem EPiSaddleCodim2_apply (P : Param7) : EPiSaddleCodim2 P = (Real.pi,
    (zPiSaddleCodim2 P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2).re,
    (zPiSaddleCodim2 P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2).im) :=
  by rfl

/-- Full 3D equilibrium $Z^\pi_-$ packaged on `Param7`. -/
noncomputable def EPiMinus (P : Param7) : ℝ × ℝ × ℝ :=
  ZPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2

theorem EPiMinus_def : EPiMinus = fun P : Param7 ↦
    ZPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 := by rfl
@[simp] theorem EPiMinus_apply (P : Param7) : EPiMinus P =
    ZPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 := by rfl

/-- $C^\infty$ composition helper modulo an explicit value equality `g x = y`. -/
theorem cdAt_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → F} {f : F → G} {x : E} {y : F}
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) (hf : ContDiffAt ℝ (⊤ : ℕ∞) f y) (hy : g x = y := by rfl) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z ↦ f (g z)) x := by subst hy; exact ContDiffAt.comp x hf hg

/-- Squaring the principal complex square root recovers `z`. -/
theorem cpow_half_sq (z : ℂ) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; rw [Complex.zero_cpow (by norm_num)]; ring
  · rw [Complex.cpow_def_of_ne_zero hz, sq, ← Complex.exp_add,
      show Complex.log z * (1 / 2) + Complex.log z * (1 / 2) = Complex.log z by ring,
      Complex.exp_log hz]

/-- Strict positivity of the real part of the principal square root on `Complex.slitPlane`. -/
theorem cpow_half_re_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < (z ^ ((1 : ℂ) / 2)).re := by
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hz), Complex.exp_re,
    show (Complex.log z * ((1 : ℂ) / 2)).im = z.arg / 2 by
      simp [Complex.mul_im, Complex.log_im, div_eq_mul_inv]]
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.slitPlane_arg_ne_pi hz)
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

/-- For `0 < w.re`, `w ^ 2` lies in `Complex.slitPlane` and `(w ^ 2) ^ (1 / 2) = w`. -/
theorem sq_mem_slitPlane_and_cpow_half {w : ℂ} (hw : 0 < w.re) :
    w ^ 2 ∈ Complex.slitPlane ∧ (w ^ 2) ^ ((1 : ℂ) / 2) = w := by
  have hslit : w ^ 2 ∈ Complex.slitPlane := by
    rw [Complex.slitPlane_eq_union, Set.mem_union]
    by_cases him : w.im = 0
    · left; change 0 < (w ^ 2).re; simp [sq, Complex.mul_re, him, mul_pos hw hw]
    · right; change (w ^ 2).im ≠ 0
      rw [show (w ^ 2).im = 2 * w.re * w.im by simp [sq, Complex.mul_im]; ring]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hw.ne') him
  refine ⟨hslit, (sq_eq_sq_iff_eq_or_eq_neg.mp (cpow_half_sq (w ^ 2))).resolve_right fun h ↦ ?_⟩
  have hp := cpow_half_re_pos hslit; rw [h, Complex.neg_re] at hp; linarith

/-- Real $C^\infty$ smoothness of the principal complex square root on `Complex.slitPlane`. -/
theorem cdAt_cpow_half {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ ↦ w ^ ((1 : ℂ) / 2)) z :=
  ((analyticAt_id.cpow analyticAt_const hz).restrictScalars (𝕜 := ℝ)).contDiffAt

/-- Local equality of `f P ^ (1 / 2) = g P` near `P₀` from matching squares and positive real
part. -/
theorem eventually_cpow_eq_of_sq {f g : Param7 → ℂ} {P₀ : Param7}
    (hf : ContinuousAt f P₀) (hg : ContinuousAt g P₀) (hslit : f P₀ ∈ Complex.slitPlane)
    (hre : 0 < (g P₀).re) (hsq : ∀ P, (f P ^ ((1 : ℂ) / 2)) ^ 2 = (g P) ^ 2) :
    ∀ᶠ P in 𝓝 P₀, f P ^ ((1 : ℂ) / 2) = g P := by
  filter_upwards [hf.eventually (Complex.isOpen_slitPlane.mem_nhds hslit),
    (Complex.continuous_re.continuousAt.comp hg).eventually (lt_mem_nhds hre)] with P hs hr
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp (hsq P)).resolve_right fun h ↦ ?_
  have hp := cpow_half_re_pos hs; rw [h, Complex.neg_re] at hp
  change 0 < (g P).re at hr; linarith

/-- Smoothness ($C^\infty$) of `chartB` on `Param7`. -/
theorem cdAt_chartB (P₀ : Param7) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun P : Param7 ↦ chartB P.2.1 P.2.2.2.2.2.1) P₀ := by
  simp_rw [chartB_apply]
  exact (((Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffAt.add
    (contDiffAt_const (c := Complex.I))).mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp
        (contDiff_snd.comp contDiff_snd)))))).contDiffAt).neg

/-- Smoothness ($C^\infty$) of `chartDiscr ... θ` on `Param7` whenever `1 - chartA θ * P₀.1 ≠ 0`. -/
theorem cdAt_chartDiscr (P₀ : Param7) (θ : ℝ) (hden : 1 - chartA θ * P₀.1 ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun P : Param7 ↦
      chartDiscr P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 θ) P₀ := by
  have c1 : ContDiff ℝ (⊤ : ℕ∞) (fun P : Param7 ↦ P.1) := contDiff_fst
  have c2 : ContDiff ℝ (⊤ : ℕ∞) (fun P : Param7 ↦ P.2.1) := contDiff_fst.comp contDiff_snd
  have c3 : ContDiff ℝ (⊤ : ℕ∞) (fun P : Param7 ↦ P.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have c4 : ContDiff ℝ (⊤ : ℕ∞) (fun P : Param7 ↦ P.2.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have c5 : ContDiff ℝ (⊤ : ℕ∞) (fun P : Param7 ↦ P.2.2.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  have c7 : ContDiff ℝ (⊤ : ℕ∞) (fun P : Param7 ↦ P.2.2.2.2.2.2) := contDiff_snd.comp
    (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
  have hdiv := c3.contDiffAt (x := P₀) |>.div ((contDiffAt_const (c := (1 : ℝ))).sub
    ((contDiffAt_const (c := chartA θ)).mul c1.contDiffAt)) hden
  have hreC := (c4.contDiffAt (x := P₀) |>.sub c7.contDiffAt).add
    ((contDiffAt_const (c := chartA θ)).mul c5.contDiffAt)
  have himC := (c2.contDiffAt (x := P₀) |>.mul c7.contDiffAt).sub hdiv
  have hC : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun P : Param7 ↦ chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 θ) P₀ := by
    simp_rw [chartC_apply]
    exact (cdAt_comp hreC Complex.ofRealCLM.contDiff.contDiffAt).add
      ((contDiffAt_const (c := Complex.I)).mul
        (cdAt_comp himC Complex.ofRealCLM.contDiff.contDiffAt))
  simp_rw [chartDiscr_apply]
  exact ((contDiffAt_const (c := 4 * (chartA θ : ℂ))).mul hC).sub ((cdAt_chartB P₀).pow 2)

/-- Algebraic identities satisfied by `s0Param` and `omega0Param` for $\mu_0 < 0$. -/
theorem baseParam_relations {α₀ β₀ h₀ μ₀ : ℝ} (hμ₀ : μ₀ < 0) :
    h₀ - omega0Param α₀ β₀ h₀ = α₀ * Real.sqrt (-μ₀) * s0Param α₀ β₀ h₀ μ₀ ∧
      α₀ * omega0Param α₀ β₀ h₀ - β₀ = Real.sqrt (-μ₀) * s0Param α₀ β₀ h₀ μ₀ ∧
      Real.sqrt (-μ₀) ^ 2 = -μ₀ := by
  have hκ : Real.sqrt (-μ₀) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have h1α : 1 + α₀ ^ 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, Real.sq_sqrt (by linarith)⟩ <;>
    · rw [s0Param_apply, omega0Param_apply]; field_simp [hκ, h1α]; ring

/-- Factorization of `-chartDiscr` at $\theta = 0$ and `baseParam7` as an exact complex square. -/
theorem neg_chartDiscr_zero_base_eq_sq {α₀ β₀ h₀ μ₀ : ℝ} (hμ₀ : μ₀ < 0) :
    -chartDiscr α₀ β₀ 0 h₀ μ₀ (s0Param α₀ β₀ h₀ μ₀) (omega0Param α₀ β₀ h₀) 0 =
      (((2 * Real.sqrt (-μ₀) + α₀ * s0Param α₀ β₀ h₀ μ₀ : ℝ) : ℂ) +
        Complex.I * (s0Param α₀ β₀ h₀ μ₀ : ℂ)) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := baseParam_relations (α₀ := α₀) (β₀ := β₀) (h₀ := h₀) hμ₀
  set s₀ := s0Param α₀ β₀ h₀ μ₀; set κ₀ := Real.sqrt (-μ₀); have hμ_eq : μ₀ = -κ₀ ^ 2 := by linarith
  rw [chartDiscr_apply, chartC_apply, chartB_apply, chartA_apply, Real.cos_zero, neg_one_mul,
    mul_zero, sub_zero, div_one, h1, h2, hμ_eq]; apply Complex.ext <;> simp [sq] <;> ring

/-- Factorization of `-chartDiscr` at $\theta = \pi$ and `baseParam7` as an exact complex square. -/
theorem neg_chartDiscr_pi_base_eq_sq {α₀ β₀ h₀ μ₀ : ℝ} (hμ₀ : μ₀ < 0) :
    -chartDiscr α₀ β₀ 0 h₀ μ₀ (s0Param α₀ β₀ h₀ μ₀) (omega0Param α₀ β₀ h₀) Real.pi =
      (((2 * Real.sqrt (-μ₀) - α₀ * s0Param α₀ β₀ h₀ μ₀ : ℝ) : ℂ) -
        Complex.I * (s0Param α₀ β₀ h₀ μ₀ : ℂ)) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := baseParam_relations (α₀ := α₀) (β₀ := β₀) (h₀ := h₀) hμ₀
  set s₀ := s0Param α₀ β₀ h₀ μ₀; set κ₀ := Real.sqrt (-μ₀); have hμ_eq : μ₀ = -κ₀ ^ 2 := by linarith
  rw [chartDiscr_apply, chartC_apply, chartB_apply, chartA_apply, Real.cos_pi, neg_neg, one_mul,
    mul_zero, sub_zero, div_one, h1, h2, hμ_eq]; apply Complex.ext <;> simp [sq] <;> ring

/-- Factorization of `chartDiscr` at $\theta = \pi$ and `baseParam7` as an exact complex square. -/
theorem chartDiscr_pi_base_eq_sq {α₀ β₀ h₀ μ₀ : ℝ} (hμ₀ : μ₀ < 0) :
    chartDiscr α₀ β₀ 0 h₀ μ₀ (s0Param α₀ β₀ h₀ μ₀) (omega0Param α₀ β₀ h₀) Real.pi =
      ((s0Param α₀ β₀ h₀ μ₀ : ℂ) -
        Complex.I * ((α₀ * s0Param α₀ β₀ h₀ μ₀ - 2 * Real.sqrt (-μ₀) : ℝ) : ℂ)) ^ 2 := by
  have hneg := congrArg Neg.neg (neg_chartDiscr_pi_base_eq_sq (α₀ := α₀) (β₀ := β₀) (h₀ := h₀) hμ₀)
  rw [neg_neg] at hneg; rw [hneg]; apply Complex.ext <;> simp [sq] <;> ring

private lemma isCoherent2Sol_const_chart {θ : ℝ} (hθ : θ = 0 ∨ θ = Real.pi)
    {α β ccp h μ s Ω : ℝ} {z : ℂ}
    (hric : (chartA θ : ℂ) * z ^ 2 + chartB α s * z + chartC α β ccp h μ Ω θ = 0) :
    IsCoherent2Sol α β ccp h μ s Ω (fun _ ↦ (θ, z.re, z.im)) := by
  have hre := congrArg Complex.re hric; have him := congrArg Complex.im hric
  rcases hθ with rfl | rfl
  · rw [isCoherent2Sol_chartZero_iff]
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im, sq,
      Complex.mul_re, Complex.mul_im, chartB_apply, chartC_apply, chartA_apply, Real.cos_zero,
      mul_zero, sub_zero, Complex.neg_re, Complex.neg_im, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, one_mul, zero_mul, add_zero] at hre him
    rw [show 1 - -1 * ccp = 1 + ccp by ring] at him
    exact fun ξ ↦ ⟨by convert hasDerivAt_const ξ z.re using 1; linarith,
      by convert hasDerivAt_const ξ z.im using 1; linarith⟩
  · rw [isCoherent2Sol_chartPi_iff]
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im, sq,
      Complex.mul_re, Complex.mul_im, chartB_apply, chartC_apply, chartA_apply, Real.cos_pi,
      neg_neg, Complex.ofReal_one, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, one_mul, zero_mul, add_zero, sub_zero] at hre him
    exact fun ξ ↦ ⟨by convert hasDerivAt_const ξ z.re using 1; linarith,
      by convert hasDerivAt_const ξ z.im using 1; linarith⟩

/-- At every parameter tuple $P$, `E0Saddle P` coincides with either `Z0Plus` or `Z0Minus`. -/
theorem E0Saddle_mem_Z0 (P : Param7) :
    E0Saddle P = Z0Plus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 ∨
      E0Saddle P = Z0Minus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 := by
  rcases P with ⟨ccp, α, β, h, μ, s, Ω⟩
  have hsq : ((-chartDiscr α β ccp h μ s Ω 0) ^ ((1 : ℂ) / 2)) ^ 2 =
      (Complex.I * gamma0 α β ccp h μ s Ω) ^ 2 := by
    rw [cpow_half_sq, mul_pow, Complex.I_sq, gamma0_apply, cpow_half_sq]; simp [chartDiscr_apply]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
  · right; rw [E0Saddle_apply, Z0Minus_apply, z0Saddle_apply, z0Minus_apply]; dsimp only; rw [h1]
  · left; rw [E0Saddle_apply, Z0Plus_apply, z0Saddle_apply, z0Plus_apply]
    dsimp only; rw [h1, sub_eq_add_neg]

/-- The constant profile `fun _ ↦ E0Saddle P` solves `IsCoherent2Sol` for every $P$. -/
theorem E0Saddle_isCoherent2Sol (P : Param7) :
    IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
      (fun _ ↦ E0Saddle P) := by
  rcases P with ⟨ccp, α, β, h, μ, s, Ω⟩; rw [E0Saddle_def]; dsimp only
  apply isCoherent2Sol_const_chart (Or.inl rfl)
  have hsq := cpow_half_sq (-chartDiscr α β ccp h μ s Ω 0)
  rw [show (-chartDiscr α β ccp h μ s Ω 0) ^ ((1 : ℂ) / 2) =
    2 * z0Saddle α β ccp h μ s Ω - chartB α s by rw [z0Saddle_apply]; ring] at hsq
  simp only [chartDiscr_apply, chartA_apply, Real.cos_zero, Complex.ofReal_neg,
    Complex.ofReal_one] at hsq ⊢
  linear_combination -hsq / 4

/-- For $\alpha_0 > 0$, $\mu_0 < 0$, and $s_0 \ge 0$, `-chartDiscr` at $\theta = 0$ and `baseParam7`
lies in `Complex.slitPlane`. -/
theorem neg_chartDiscr_zero_mem_slitPlane {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    -chartDiscr α₀ β₀ 0 h₀ μ₀ (s0Param α₀ β₀ h₀ μ₀) (omega0Param α₀ β₀ h₀) 0 ∈
      Complex.slitPlane := by
  rw [neg_chartDiscr_zero_base_eq_sq hμ₀]; refine (sq_mem_slitPlane_and_cpow_half ?_).1
  have hκ := Real.sqrt_pos.mpr (by linarith : 0 < -μ₀)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul]; nlinarith

/-- Value of `E0Saddle` at the unperturbed parameter `baseParam7`. -/
theorem E0Saddle_baseParam7 {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    E0Saddle (baseParam7 α₀ β₀ h₀ μ₀) = (0, Real.sqrt (-μ₀), 0) := by
  have hκ := Real.sqrt_pos.mpr (by linarith : 0 < -μ₀)
  have hre : 0 < (((2 * Real.sqrt (-μ₀) + α₀ * s0Param α₀ β₀ h₀ μ₀ : ℝ) : ℂ) +
      Complex.I * (s0Param α₀ β₀ h₀ μ₀ : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul]
    nlinarith
  have hz : z0Saddle α₀ β₀ 0 h₀ μ₀ (s0Param α₀ β₀ h₀ μ₀) (omega0Param α₀ β₀ h₀) =
      (Real.sqrt (-μ₀) : ℂ) := by
    rw [z0Saddle_apply, neg_chartDiscr_zero_base_eq_sq hμ₀,
      (sq_mem_slitPlane_and_cpow_half hre).2, chartB_apply]; push_cast; ring
  rw [E0Saddle_apply, baseParam7_apply]; dsimp only; rw [hz]; simp

/-- Smoothness ($C^\infty$) of `E0Saddle` at `baseParam7` for $\alpha_0 > 0$, $\mu_0 < 0$,
$s_0 \ge 0$. -/
theorem contDiffAt_E0Saddle {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) E0Saddle (baseParam7 α₀ β₀ h₀ μ₀) := by
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀
  have hz : ContDiffAt ℝ (⊤ : ℕ∞) (fun P : Param7 ↦
      z0Saddle P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2) P₀ := by
    simp_rw [z0Saddle_apply, div_eq_mul_inv]
    exact ((cdAt_chartB P₀).add (cdAt_comp (cdAt_chartDiscr P₀ 0 (by simp [P₀])).neg
      (cdAt_cpow_half (neg_chartDiscr_zero_mem_slitPlane hα₀ hμ₀ hs₀)))).mul
        (contDiffAt_const (c := (2 : ℂ)⁻¹))
  rw [E0Saddle_def]
  exact (contDiffAt_const (c := (0 : ℝ))).prodMk
    ((cdAt_comp hz Complex.reCLM.contDiff.contDiffAt).prodMk
      (cdAt_comp hz Complex.imCLM.contDiff.contDiffAt))

/-- When $s_0 > 0$, `E0Saddle P` agrees with `Z0Minus` in a neighborhood of `baseParam7`. -/
theorem eventually_E0Saddle_eq_Z0Minus {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 < s0Param α₀ β₀ h₀ μ₀) :
    ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀),
      E0Saddle P =
        Z0Minus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 := by
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀; set s₀ := s0Param α₀ β₀ h₀ μ₀; set κ₀ := Real.sqrt (-μ₀)
  have hκ : 0 < κ₀ := Real.sqrt_pos.mpr (by linarith)
  have hd_eq : chartDiscr α₀ β₀ 0 h₀ μ₀ s₀ (omega0Param α₀ β₀ h₀) 0 =
      ((s₀ : ℂ) - Complex.I * ((2 * κ₀ + α₀ * s₀ : ℝ) : ℂ)) ^ 2 := by
    have hneg := congrArg Neg.neg
      (neg_chartDiscr_zero_base_eq_sq (α₀ := α₀) (β₀ := β₀) (h₀ := h₀) hμ₀)
    rw [neg_neg] at hneg; rw [hneg]; apply Complex.ext <;> simp [sq, κ₀, s₀] <;> ring
  obtain ⟨hslit_d, hroot_d⟩ := sq_mem_slitPlane_and_cpow_half
    (w := (s₀ : ℂ) - Complex.I * ((2 * κ₀ + α₀ * s₀ : ℝ) : ℂ)) (by simp; linarith)
  rw [← hd_eq] at hslit_d hroot_d
  have hcd_d := cdAt_chartDiscr P₀ 0 (by simp [P₀])
  have hcont_g : ContinuousAt (fun P : Param7 ↦
      Complex.I * gamma0 P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2) P₀ :=
    continuousAt_const.mul ((cdAt_comp hcd_d (cdAt_cpow_half hslit_d)).continuousAt.congr
      (Eventually.of_forall fun P ↦ by simp [gamma0_apply, chartDiscr_apply]))
  have hg0 : gamma0 α₀ β₀ 0 h₀ μ₀ s₀ (omega0Param α₀ β₀ h₀) =
      (s₀ : ℂ) - Complex.I * ((2 * κ₀ + α₀ * s₀ : ℝ) : ℂ) := by
    rw [gamma0_apply, show -4 * chartC α₀ β₀ 0 h₀ μ₀ (omega0Param α₀ β₀ h₀) 0 - chartB α₀ s₀ ^ 2 =
      chartDiscr α₀ β₀ 0 h₀ μ₀ s₀ (omega0Param α₀ β₀ h₀) 0 by simp [chartDiscr_apply], hroot_d]
  filter_upwards [eventually_cpow_eq_of_sq hcd_d.continuousAt.neg hcont_g
    (neg_chartDiscr_zero_mem_slitPlane hα₀ hμ₀ hs₀.le)
    (by dsimp [P₀, baseParam7]; rw [hg0]; simp; nlinarith)
    (fun P ↦ by rw [cpow_half_sq, mul_pow, Complex.I_sq, gamma0_apply, cpow_half_sq]
                simp [chartDiscr_apply])] with P hP
  change (-chartDiscr P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 0) ^
    ((1 : ℂ) / 2) =
    Complex.I * gamma0 P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 at hP
  rw [E0Saddle_apply, Z0Minus_apply, z0Saddle_apply, z0Minus_apply, hP]

private lemma hasDerivAt_E0Saddle_q_ccp_aux {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    let s₀ := s0Param α₀ β₀ h₀ μ₀; let Ω₀ := omega0Param α₀ β₀ h₀
    let a := 2 * Real.sqrt (-μ₀) + α₀ * s₀
    HasDerivAt (fun ccp : ℝ ↦ (E0Saddle (ccp, α₀, β₀, h₀, μ₀, s₀, Ω₀)).2.2)
      (β₀ * a / (a ^ 2 + s₀ ^ 2)) 0 := by
  intro s₀ Ω₀ a
  have hκ : 0 < Real.sqrt (-μ₀) := Real.sqrt_pos.mpr (by linarith)
  have ha : 0 < a := by dsimp [a]; nlinarith
  have hden_pos : 0 < a ^ 2 + s₀ ^ 2 := by positivity
  set w₀ : ℂ := (a : ℂ) + Complex.I * (s₀ : ℂ)
  obtain ⟨hslit, hroot⟩ := sq_mem_slitPlane_and_cpow_half (w := w₀) (by simp [w₀, ha])
  have hd0 : -chartDiscr α₀ β₀ 0 h₀ μ₀ s₀ Ω₀ 0 = w₀ ^ 2 := by
    simpa [w₀, a, s₀, Ω₀] using neg_chartDiscr_zero_base_eq_sq hμ₀
  have him : HasDerivAt (fun ccp : ℝ ↦ α₀ * Ω₀ - β₀ / (1 + ccp)) β₀ 0 := by
    convert (hasDerivAt_const (0 : ℝ) (α₀ * Ω₀)).sub
      ((hasDerivAt_const (0 : ℝ) β₀).div ((hasDerivAt_id' (0 : ℝ)).const_add 1)
        (by norm_num)) using 1; ring
  have hnegD : HasDerivAt (fun ccp : ℝ ↦ -chartDiscr α₀ β₀ ccp h₀ μ₀ s₀ Ω₀ 0)
      (4 * Complex.I * (β₀ : ℂ)) 0 :=
    (((hasDerivAt_const (0 : ℝ) (((h₀ - Ω₀ - μ₀ : ℝ) : ℂ) * 4)).add
      (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 him).const_mul Complex.I).mul_const
        (4 : ℂ))).add (hasDerivAt_const (0 : ℝ) (chartB α₀ s₀ ^ 2)))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun ccp ↦ by
        simp [chartDiscr_apply, chartC_apply]; ring) |>.congr_deriv (by simp; ring)
  have hcpow_c := Complex.hasStrictDerivAt_cpow_const (c := (1 : ℂ) / 2) hslit
  rw [show (1 : ℂ) / 2 - 1 = -((1 : ℂ) / 2) by ring, Complex.cpow_neg, hroot] at hcpow_c
  have hsqrt : HasDerivAt (fun ccp : ℝ ↦
      (-chartDiscr α₀ β₀ ccp h₀ μ₀ s₀ Ω₀ 0) ^ ((1 : ℂ) / 2))
      (2 * Complex.I * (β₀ : ℂ) * w₀⁻¹) 0 := by
    have hf := hcpow_c.hasDerivAt.hasFDerivAt.restrictScalars (𝕜 := ℝ); rw [← hd0] at hf
    refine (hf.comp_hasDerivAt 0 hnegD).congr_deriv ?_; simp [smul_eq_mul]; ring
  have hz : HasDerivAt (fun ccp : ℝ ↦ z0Saddle α₀ β₀ ccp h₀ μ₀ s₀ Ω₀)
      (Complex.I * (β₀ : ℂ) * w₀⁻¹) 0 :=
    (((hasDerivAt_const (0 : ℝ) (chartB α₀ s₀)).add hsqrt).mul_const ((2 : ℂ)⁻¹))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun ccp ↦ by
        simp [z0Saddle_apply, div_eq_mul_inv]) |>.congr_deriv (by simp; ring)
  have him_val : (Complex.I * (β₀ : ℂ) * w₀⁻¹).im = β₀ * a / (a ^ 2 + s₀ ^ 2) := by
    have hw_ne : w₀ ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [w₀] at this; linarith
    have hconj : w₀⁻¹ = ((a : ℂ) - Complex.I * (s₀ : ℂ)) / ((a ^ 2 + s₀ ^ 2 : ℝ) : ℂ) := by
      apply eq_div_of_mul_eq (by exact_mod_cast hden_pos.ne')
      rw [inv_mul_eq_iff_eq_mul₀ hw_ne]; apply Complex.ext <;> [simp [w₀, sq];
        · simp [w₀, sq]; ring]
    rw [hconj, ← mul_div_assoc, show Complex.I * (β₀ : ℂ) * ((a : ℂ) - Complex.I * (s₀ : ℂ)) =
        ((β₀ * s₀ : ℝ) : ℂ) + Complex.I * ((β₀ * a : ℝ) : ℂ) by
        apply Complex.ext <;> simp, Complex.div_ofReal_im]; simp
  exact ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hz).congr_of_eventuallyEq
    (Eventually.of_forall fun ccp ↦ by simp [E0Saddle_apply])).congr_deriv
      (by simpa using him_val)

/-- Derivative with respect to $c_p$ at $c_p = 0$ of the wavenumber component
`(E0Saddle ...).2.2`. -/
theorem hasDerivAt_E0Saddle_q_ccp {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    let s₀ := s0Param α₀ β₀ h₀ μ₀; let Ω₀ := omega0Param α₀ β₀ h₀
    let a := 2 * Real.sqrt (-μ₀) + α₀ * s₀
    HasDerivAt (fun ccp : ℝ ↦ (E0Saddle (ccp, α₀, β₀, h₀, μ₀, s₀, Ω₀)).2.2)
      (β₀ * a / (a ^ 2 + s₀ ^ 2)) 0 :=
  hasDerivAt_E0Saddle_q_ccp_aux hα₀ hμ₀ hs₀

/-- For $\beta_0 \neq 0$, the $c_p$-derivative of `(E0Saddle ...).2.2` at $c_p = 0$ is nonzero. -/
theorem deriv_E0Saddle_q_ccp_ne_zero {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) (hβ₀ : β₀ ≠ 0) :
    deriv (fun ccp : ℝ ↦
      (E0Saddle (ccp, α₀, β₀, h₀, μ₀, s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀)).2.2) 0 ≠ 0 := by
  rw [(hasDerivAt_E0Saddle_q_ccp hα₀ hμ₀ hs₀).deriv]
  have hκ : 0 < Real.sqrt (-μ₀) := Real.sqrt_pos.mpr (by linarith)
  have ha : 0 < 2 * Real.sqrt (-μ₀) + α₀ * s0Param α₀ β₀ h₀ μ₀ := by nlinarith
  exact div_ne_zero (mul_ne_zero hβ₀ ha.ne') (by positivity)

/-- At every parameter tuple $P$, `EPiSaddleCodim2 P` coincides with either `ZPiPlus` or
`ZPiMinus`. -/
theorem EPiSaddleCodim2_mem_ZPi (P : Param7) :
    EPiSaddleCodim2 P =
        ZPiPlus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 ∨
      EPiSaddleCodim2 P =
        ZPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 := by
  rcases P with ⟨ccp, α, β, h, μ, s, Ω⟩
  have hsq : ((-chartDiscr α β ccp h μ s Ω Real.pi) ^ ((1 : ℂ) / 2)) ^ 2 =
      (Complex.I * gammaPi α β ccp h μ s Ω) ^ 2 := by
    rw [cpow_half_sq, mul_pow, Complex.I_sq, gammaPi_apply, cpow_half_sq]; simp [chartDiscr_apply]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
  · left; rw [EPiSaddleCodim2_apply, ZPiPlus_apply, zPiSaddleCodim2_apply, zPiPlus_apply]
    dsimp only; rw [h1]
  · right; rw [EPiSaddleCodim2_apply, ZPiMinus_apply, zPiSaddleCodim2_apply, zPiMinus_apply]
    dsimp only; rw [h1, sub_eq_add_neg]

/-- The constant profile `fun _ ↦ EPiSaddleCodim2 P` solves `IsCoherent2Sol` for every $P$. -/
theorem EPiSaddleCodim2_isCoherent2Sol (P : Param7) :
    IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
      (fun _ ↦ EPiSaddleCodim2 P) := by
  rcases P with ⟨ccp, α, β, h, μ, s, Ω⟩; rw [EPiSaddleCodim2_def]; dsimp only
  apply isCoherent2Sol_const_chart (Or.inr rfl)
  have hsq := cpow_half_sq (-chartDiscr α β ccp h μ s Ω Real.pi)
  rw [show (-chartDiscr α β ccp h μ s Ω Real.pi) ^ ((1 : ℂ) / 2) =
    2 * zPiSaddleCodim2 α β ccp h μ s Ω + chartB α s by rw [zPiSaddleCodim2_apply]; ring] at hsq
  simp only [chartDiscr_apply, chartA_apply, Real.cos_pi, neg_neg, Complex.ofReal_one] at hsq ⊢
  linear_combination hsq / 4

/-- In the codimension-2 regime $0 \le s_0 < 2\sqrt{-\mu_0}/\alpha_0$, `-chartDiscr` at
$\theta = \pi$ and `baseParam7` lies in `Complex.slitPlane`. -/
theorem neg_chartDiscr_pi_mem_slitPlane {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    -chartDiscr α₀ β₀ 0 h₀ μ₀ (s0Param α₀ β₀ h₀ μ₀) (omega0Param α₀ β₀ h₀) Real.pi ∈
      Complex.slitPlane := by
  rw [neg_chartDiscr_pi_base_eq_sq hμ₀]; refine (sq_mem_slitPlane_and_cpow_half ?_).1
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul]
  linarith [(lt_div_iff₀ hα₀).mp hs₀_hi]

/-- Value of `EPiSaddleCodim2` at `baseParam7` in the codimension-2 regime. -/
theorem EPiSaddleCodim2_baseParam7 {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    EPiSaddleCodim2 (baseParam7 α₀ β₀ h₀ μ₀) = (Real.pi, Real.sqrt (-μ₀), 0) := by
  have hmul := (lt_div_iff₀ hα₀).mp hs₀_hi
  have hre : 0 < (((2 * Real.sqrt (-μ₀) - α₀ * s0Param α₀ β₀ h₀ μ₀ : ℝ) : ℂ) -
      Complex.I * (s0Param α₀ β₀ h₀ μ₀ : ℂ)).re := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul]; linarith
  have hz : zPiSaddleCodim2 α₀ β₀ 0 h₀ μ₀ (s0Param α₀ β₀ h₀ μ₀) (omega0Param α₀ β₀ h₀) =
      (Real.sqrt (-μ₀) : ℂ) := by
    rw [zPiSaddleCodim2_apply, neg_chartDiscr_pi_base_eq_sq hμ₀,
      (sq_mem_slitPlane_and_cpow_half hre).2, chartB_apply]; push_cast; ring
  rw [EPiSaddleCodim2_apply, baseParam7_apply]; dsimp only; rw [hz]; simp

/-- Smoothness ($C^\infty$) of `EPiSaddleCodim2` at `baseParam7` in the codimension-2 regime. -/
theorem contDiffAt_EPiSaddleCodim2 {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) EPiSaddleCodim2 (baseParam7 α₀ β₀ h₀ μ₀) := by
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀
  have hz : ContDiffAt ℝ (⊤ : ℕ∞) (fun P : Param7 ↦
      zPiSaddleCodim2 P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2) P₀ := by
    simp_rw [zPiSaddleCodim2_apply, div_eq_mul_inv]
    exact ((cdAt_chartB P₀).neg.add (cdAt_comp (cdAt_chartDiscr P₀ Real.pi (by simp [P₀])).neg
      (cdAt_cpow_half (neg_chartDiscr_pi_mem_slitPlane hα₀ hμ₀ hs₀_hi)))).mul
        (contDiffAt_const (c := (2 : ℂ)⁻¹))
  rw [EPiSaddleCodim2_def]
  exact (contDiffAt_const (c := Real.pi)).prodMk
    ((cdAt_comp hz Complex.reCLM.contDiff.contDiffAt).prodMk
      (cdAt_comp hz Complex.imCLM.contDiff.contDiffAt))

/-- The constant profile `fun _ ↦ EPiMinus P` solves `IsCoherent2Sol` for every $P$. -/
theorem EPiMinus_isCoherent2Sol (P : Param7) :
    IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
      (fun _ ↦ EPiMinus P) := by
  rcases P with ⟨ccp, α, β, h, μ, s, Ω⟩
  rw [EPiMinus_def]; dsimp only; rw [ZPiMinus_apply]; apply isCoherent2Sol_const_chart (Or.inr rfl)
  have hsq := cpow_half_sq (4 * chartC α β ccp h μ Ω Real.pi - chartB α s ^ 2)
  have hsq2 : (2 * zPiMinus α β ccp h μ s Ω + chartB α s) ^ 2 =
      -(4 * chartC α β ccp h μ Ω Real.pi - chartB α s ^ 2) := by
    rw [show 2 * zPiMinus α β ccp h μ s Ω + chartB α s = -Complex.I * gammaPi α β ccp h μ s Ω by
      simp [zPiMinus_apply]; ring, mul_pow, neg_sq, Complex.I_sq, gammaPi_apply, hsq]; ring
  simp only [chartA_apply, Real.cos_pi, neg_neg, Complex.ofReal_one, one_mul]
  linear_combination hsq2 / 4

/-- For $s_0 > 0$ (in particular in the center and codimension-0 regimes
$s_0 \ge 2\sqrt{-\mu_0}/\alpha_0$), `chartDiscr` at $\theta = \pi$ and `baseParam7` lies in
`Complex.slitPlane`. -/
theorem chartDiscr_pi_mem_slitPlane {α₀ β₀ h₀ μ₀ : ℝ} (hμ₀ : μ₀ < 0)
    (hs₀ : 0 < s0Param α₀ β₀ h₀ μ₀) :
    chartDiscr α₀ β₀ 0 h₀ μ₀ (s0Param α₀ β₀ h₀ μ₀) (omega0Param α₀ β₀ h₀) Real.pi ∈
      Complex.slitPlane := by
  rw [chartDiscr_pi_base_eq_sq hμ₀]; refine (sq_mem_slitPlane_and_cpow_half ?_).1
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul]; linarith

/-- Value of `EPiMinus` (`ZPiMinus`) at `baseParam7` whenever $s_0 > 0$ (in particular when
$s_0 \ge 2\sqrt{-\mu_0}/\alpha_0$). -/
theorem EPiMinus_baseParam7 {α₀ β₀ h₀ μ₀ : ℝ} (hμ₀ : μ₀ < 0)
    (hs₀ : 0 < s0Param α₀ β₀ h₀ μ₀) :
    EPiMinus (baseParam7 α₀ β₀ h₀ μ₀) = (Real.pi, Real.sqrt (-μ₀), 0) := by
  set s₀ := s0Param α₀ β₀ h₀ μ₀; set κ₀ := Real.sqrt (-μ₀)
  have hroot := (sq_mem_slitPlane_and_cpow_half
    (w := (s₀ : ℂ) - Complex.I * ((α₀ * s₀ - 2 * κ₀ : ℝ) : ℂ)) (by simp; linarith)).2
  have hg : gammaPi α₀ β₀ 0 h₀ μ₀ s₀ (omega0Param α₀ β₀ h₀) =
      (s₀ : ℂ) - Complex.I * ((α₀ * s₀ - 2 * κ₀ : ℝ) : ℂ) := by
    rw [gammaPi_apply, show 4 * chartC α₀ β₀ 0 h₀ μ₀ (omega0Param α₀ β₀ h₀) Real.pi -
      chartB α₀ s₀ ^ 2 = chartDiscr α₀ β₀ 0 h₀ μ₀ s₀ (omega0Param α₀ β₀ h₀) Real.pi by
        simp [chartDiscr_apply], chartDiscr_pi_base_eq_sq hμ₀, hroot]
  have hz : zPiMinus α₀ β₀ 0 h₀ μ₀ s₀ (omega0Param α₀ β₀ h₀) = (κ₀ : ℂ) := by
    rw [zPiMinus_apply, hg, chartB_apply]; apply Complex.ext <;> simp
  rw [EPiMinus_apply, baseParam7_apply]; dsimp only; rw [ZPiMinus_apply, hz]; simp [κ₀]

/-- Smoothness ($C^\infty$) of `EPiMinus` (`ZPiMinus`) at `baseParam7` whenever $s_0 > 0$ (in
particular for $s_0 \ge 2\sqrt{-\mu_0}/\alpha_0$). -/
theorem contDiffAt_EPiMinus {α₀ β₀ h₀ μ₀ : ℝ} (hμ₀ : μ₀ < 0)
    (hs₀ : 0 < s0Param α₀ β₀ h₀ μ₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) EPiMinus (baseParam7 α₀ β₀ h₀ μ₀) := by
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀
  have hg : ContDiffAt ℝ (⊤ : ℕ∞) (fun P : Param7 ↦
      gammaPi P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2) P₀ :=
    (cdAt_comp (cdAt_chartDiscr P₀ Real.pi (by simp [P₀]))
      (cdAt_cpow_half (chartDiscr_pi_mem_slitPlane hμ₀ hs₀))).congr_of_eventuallyEq
      (Eventually.of_forall fun P ↦ by simp [gammaPi_apply, chartDiscr_apply])
  have hz : ContDiffAt ℝ (⊤ : ℕ∞) (fun P : Param7 ↦
      zPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2) P₀ := by
    simp_rw [zPiMinus_apply, div_eq_mul_inv]
    exact (((cdAt_chartB P₀).neg.sub ((contDiffAt_const (c := Complex.I)).mul hg)).mul
      (contDiffAt_const (c := (2 : ℂ)⁻¹)))
  rw [show EPiMinus = fun P : Param7 ↦ (Real.pi,
      (zPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2).re,
      (zPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2).im) by
    funext P; simp]
  exact (contDiffAt_const (c := Real.pi)).prodMk
    ((cdAt_comp hz Complex.reCLM.contDiff.contDiffAt).prodMk
      (cdAt_comp hz Complex.imCLM.contDiff.contDiffAt))

/-- When $0 < s_0 < 2\sqrt{-\mu_0}/\alpha_0$, `EPiSaddleCodim2 P` agrees with `EPiMinus P`
(`ZPiMinus`) in a neighborhood of `baseParam7`. -/
theorem eventually_EPiSaddleCodim2_eq_ZPiMinus {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_lo : 0 < s0Param α₀ β₀ h₀ μ₀) (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀), EPiSaddleCodim2 P = EPiMinus P := by
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀; set s₀ := s0Param α₀ β₀ h₀ μ₀; set κ₀ := Real.sqrt (-μ₀)
  have hmul := (lt_div_iff₀ hα₀).mp hs₀_hi
  have hroot := (sq_mem_slitPlane_and_cpow_half
    (w := (s₀ : ℂ) - Complex.I * ((α₀ * s₀ - 2 * κ₀ : ℝ) : ℂ)) (by simp; linarith)).2
  have hcd_d := cdAt_chartDiscr P₀ Real.pi (by simp [P₀])
  have hcont_g : ContinuousAt (fun P : Param7 ↦ -Complex.I *
      gammaPi P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2) P₀ :=
    continuousAt_const.mul ((cdAt_comp hcd_d
      (cdAt_cpow_half (chartDiscr_pi_mem_slitPlane hμ₀ hs₀_lo))).continuousAt.congr
      (Eventually.of_forall fun P ↦ by simp [gammaPi_apply, chartDiscr_apply]))
  have hg : gammaPi α₀ β₀ 0 h₀ μ₀ s₀ (omega0Param α₀ β₀ h₀) =
      (s₀ : ℂ) - Complex.I * ((α₀ * s₀ - 2 * κ₀ : ℝ) : ℂ) := by
    rw [gammaPi_apply, show 4 * chartC α₀ β₀ 0 h₀ μ₀ (omega0Param α₀ β₀ h₀) Real.pi -
      chartB α₀ s₀ ^ 2 = chartDiscr α₀ β₀ 0 h₀ μ₀ s₀ (omega0Param α₀ β₀ h₀) Real.pi by
        simp [chartDiscr_apply], chartDiscr_pi_base_eq_sq hμ₀, hroot]
  filter_upwards [eventually_cpow_eq_of_sq hcd_d.continuousAt.neg hcont_g
    (neg_chartDiscr_pi_mem_slitPlane hα₀ hμ₀ hs₀_hi)
    (by dsimp [P₀, baseParam7]; rw [hg]; simp; linarith)
    (fun P ↦ by
      rw [cpow_half_sq, mul_pow, neg_sq, Complex.I_sq, gammaPi_apply, cpow_half_sq]
      simp [chartDiscr_apply])] with P hP
  change (-chartDiscr P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
    Real.pi) ^ ((1 : ℂ) / 2) =
    -Complex.I * gammaPi P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
    at hP
  rw [EPiSaddleCodim2_apply, EPiMinus_apply, ZPiMinus_apply, zPiSaddleCodim2_apply, zPiMinus_apply,
    hP]; simp only [sub_eq_add_neg]; ring_nf

/-- Every domain wall at $\beta \neq 0$ and $c_p \in (-1, 1) \setminus \{0\}$ is necessarily
inhomogeneous ($q \not\equiv 0$), even when $(s, \Omega)$ vary with $c_p$. -/
theorem IsDomainWall.isInhomogeneousDomainWall_of_ccp_ne_zero {α β ccp h μ s Ω : ℝ}
    {u : ℝ → ℝ × ℝ × ℝ} (hu : IsDomainWall α β ccp h μ s Ω u) (hβ : β ≠ 0)
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) (hccp_ne : ccp ≠ 0) :
    IsInhomogeneousDomainWall α β ccp h μ s Ω u := by
  rw [isInhomogeneousDomainWall_iff]; refine ⟨hu, ?_⟩
  by_contra hq_all; simp only [not_exists, not_not] at hq_all; rw [isDomainWall_iff] at hu
  have hsol : IsCoherent2Sol α β ccp h μ s Ω u := hu.elim
    (fun hR ↦ ((isRightDomainWall_iff _ _ _ _ _ _ _ _).mp hR).1)
    (fun hL ↦ ((isLeftDomainWall_iff _ _ _ _ _ _ _ _).mp hL).1)
  have hcomp := (isCoherent2Sol_iff_components α β ccp h μ s Ω u).mp hsol
  have hcont_cos : Continuous (fun ξ ↦ Real.cos (u ξ).1) := Real.continuous_cos.comp
    (show Differentiable ℝ fun ξ ↦ (u ξ).1 from fun ξ ↦ (hcomp ξ).1.differentiableAt).continuous
  have hcos_surj : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, ∃ ξ : ℝ, Real.cos (u ξ).1 = y := fun y hy ↦ by
    have iv : ∀ {b1 b2 : ℝ} (hb1 : Tendsto (fun ξ ↦ Real.cos (u ξ).1) atBot (𝓝 b1))
        (hb2 : Tendsto (fun ξ ↦ Real.cos (u ξ).1) atTop (𝓝 b2)),
        b1 < y ∧ y < b2 ∨ b2 < y ∧ y < b1 → ∃ ξ : ℝ, Real.cos (u ξ).1 = y := by
      intro b1 b2 hb1 hb2 hord
      rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨a, ha⟩ := (hb1.eventually (gt_mem_nhds h1)).exists
        obtain ⟨M, hM⟩ := mem_atTop_sets.mp (hb2.eventually (lt_mem_nhds h2))
        exact (intermediate_value_Icc (le_max_left a M) hcont_cos.continuousOn
          ⟨ha.le, (hM _ (le_max_right a M)).le⟩).imp fun ξ hξ ↦ hξ.2
      · obtain ⟨a, ha⟩ := (hb1.eventually (lt_mem_nhds h2)).exists
        obtain ⟨M, hM⟩ := mem_atTop_sets.mp (hb2.eventually (gt_mem_nhds h1))
        exact (intermediate_value_Icc' (le_max_left a M) hcont_cos.continuousOn
          ⟨(hM _ (le_max_right a M)).le, ha.le⟩).imp fun ξ hξ ↦ hξ.2
    rcases hu with hR | hL
    · rw [isRightDomainWall_iff] at hR
      exact iv (by simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp hR.2.2.1)
        (by simpa [Function.comp_def] using (Real.continuous_cos.tendsto Real.pi).comp hR.2.2.2)
        (Or.inr hy)
    · rw [isLeftDomainWall_iff] at hL
      exact iv
        (by simpa [Function.comp_def] using (Real.continuous_cos.tendsto Real.pi).comp hL.2.2.1)
        (by simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp hL.2.2.2)
        (Or.inl hy)
  have hsp : ∀ ξ : ℝ, s * (u ξ).2.1 = α * Ω - β / (1 + ccp * Real.cos (u ξ).1) := fun ξ ↦ by
    have heq := (hcomp ξ).2.2.unique (by rw [funext hq_all]; exact hasDerivAt_const ξ 0)
    rw [hq_all ξ] at heq; linarith
  by_cases hs : s = 0
  · obtain ⟨ξ₁, hξ₁⟩ := hcos_surj 0 ⟨by norm_num, by norm_num⟩
    obtain ⟨ξ₂, hξ₂⟩ := hcos_surj (1 / 2) ⟨by norm_num, by norm_num⟩
    have e1 := hsp ξ₁; rw [hs, zero_mul, hξ₁, mul_zero, add_zero, div_one] at e1
    have e2 := hsp ξ₂; rw [hs, zero_mul, hξ₂] at e2
    have := (div_eq_iff (by linarith [hccp.1] : 1 + ccp * (1 / 2) ≠ 0)).mp (by linarith : β / _ = β)
    exact (mul_eq_zero.mp (by linarith : β * (ccp * (1 / 2)) = 0)).elim
      hβ fun h ↦ hccp_ne (by linarith)
  · set P4 : ℝ → ℝ := fun x ↦ -β * ccp * (1 - x ^ 2) * (α * Ω * (1 + ccp * x) - β) -
      (s ^ 2 * (h - Ω) * (1 + ccp * x) ^ 3 -
        α * s ^ 2 * (α * Ω * (1 + ccp * x) - β) * (1 + ccp * x) ^ 2 -
        ((α * Ω * (1 + ccp * x) - β) ^ 2 + μ * s ^ 2 * (1 + ccp * x) ^ 2) * x * (1 + ccp * x))
    have hP0 : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, P4 y = 0 := fun y hy ↦ by
      obtain ⟨ξ, hξ⟩ := hcos_surj y hy
      have hden_ne : 1 + ccp * Real.cos (u ξ).1 ≠ 0 := (one_add_ccp_mul_cos_pos hccp (u ξ).1).ne'
      have hd1 : HasDerivAt (fun η ↦ s * (u η).2.1)
          (s * (h - Ω - α * s * (u ξ).2.1 - ((u ξ).2.1 ^ 2 + μ) * Real.cos (u ξ).1)) ξ := by
        convert (hcomp ξ).2.1.const_mul s using 1; rw [hq_all ξ]; ring
      have hd_cos : HasDerivAt (fun η ↦ 1 + ccp * Real.cos (u η).1)
          (-ccp * Real.sin (u ξ).1 * (Real.sin (u ξ).1 * (u ξ).2.1)) ξ := by
        convert (((hcomp ξ).1.cos.const_mul ccp).const_add 1) using 1; ring
      have hd2 : HasDerivAt (fun η ↦ s * (u η).2.1)
          (-β * ccp * Real.sin (u ξ).1 ^ 2 * (u ξ).2.1 / (1 + ccp * Real.cos (u ξ).1) ^ 2) ξ := by
        rw [funext hsp]
        convert (hasDerivAt_const ξ (α * Ω)).sub ((hasDerivAt_const ξ β).div hd_cos hden_ne) using 1
        field_simp [hden_ne]; ring
      have hd_eq := hd1.unique hd2
      have hsin2 : Real.sin (u ξ).1 ^ 2 = 1 - y ^ 2 := by
        rw [← hξ]; linarith [Real.sin_sq_add_cos_sq (u ξ).1]
      have hp_val : (u ξ).2.1 = (α * Ω * (1 + ccp * y) - β) / (s * (1 + ccp * y)) := by
        have hspξ := hsp ξ; rw [hξ] at hspξ hden_ne
        apply eq_div_of_mul_eq (mul_ne_zero hs hden_ne)
        calc (u ξ).2.1 * (s * (1 + ccp * y)) = (s * (u ξ).2.1) * (1 + ccp * y) := by ring
          _ = (α * Ω - β / (1 + ccp * y)) * (1 + ccp * y) := by rw [hspξ]
          _ = α * Ω * (1 + ccp * y) - β := by field_simp [hden_ne]
      rw [hξ, hsin2, hp_val] at hd_eq; rw [hξ] at hden_ne
      dsimp only [P4]; field_simp [hs, hden_ne] at hd_eq; linarith
    have hv_m2 := hP0 (-1 / 2) ⟨by norm_num, by norm_num⟩
    have hv_m1 := hP0 (-1 / 4) ⟨by norm_num, by norm_num⟩
    have hv_0 := hP0 0 ⟨by norm_num, by norm_num⟩
    have hv_p1 := hP0 (1 / 4) ⟨by norm_num, by norm_num⟩
    have hv_p2 := hP0 (1 / 2) ⟨by norm_num, by norm_num⟩
    have hpole : P4 (-1 / ccp) = 0 := by
      set x := -1 / ccp; dsimp only [P4] at hv_m2 hv_m1 hv_0 hv_p1 hv_p2 ⊢
      linear_combination
        (4 * x * (4 * x + 1) * (4 * x - 1) * (4 * x - 2) / 24) * hv_m2 +
          (-(4 * x * (4 * x + 2) * (4 * x - 1) * (4 * x - 2) / 6)) * hv_m1 +
          ((4 * x + 2) * (4 * x + 1) * (4 * x - 1) * (4 * x - 2) / 4) * hv_0 +
          (-(4 * x * (4 * x + 2) * (4 * x + 1) * (4 * x - 2) / 6)) * hv_p1 +
          (4 * x * (4 * x + 2) * (4 * x + 1) * (4 * x - 1) / 24) * hv_p2
    dsimp only [P4] at hpole; rw [show ccp * (-1 / ccp) = -1 by field_simp [hccp_ne]] at hpole
    have hsimp : β ^ 2 * ccp * (1 - (-1 / ccp) ^ 2) = 0 := by linarith
    have h1 : 1 - (-1 / ccp) ^ 2 ≠ 0 := fun hsq1 ↦ by
      field_simp [hccp_ne] at hsq1; nlinarith [hccp.1, hccp.2]
    exact (mul_eq_zero.mp hsimp).elim
      (fun h0 ↦ (mul_eq_zero.mp h0).elim (fun hb2 ↦ hβ (pow_eq_zero_iff two_ne_zero |>.mp hb2))
        hccp_ne) h1

/-! ### 2. Gluing, $(0, \pi)$ Strip Invariance, IVP Uniqueness, and $C^\infty$ BCF Maps -/

/-- Piecewise trajectory gluing `uL` on `(-∞, ξ₀]` and `uR` on `(ξ₀, +∞)`. -/
noncomputable def glueTrajAt (ξ₀ : ℝ) (uL uR : ℝ → ℝ × ℝ × ℝ) (ξ : ℝ) : ℝ × ℝ × ℝ :=
  if ξ ≤ ξ₀ then uL ξ else uR ξ

theorem glueTrajAt_def :
    glueTrajAt = fun (ξ₀ : ℝ) (uL uR : ℝ → ℝ × ℝ × ℝ) (ξ : ℝ) ↦
      if ξ ≤ ξ₀ then uL ξ else uR ξ := by rfl
@[simp] theorem glueTrajAt_of_le {ξ₀ : ℝ} {uL uR : ℝ → ℝ × ℝ × ℝ} {ξ : ℝ} (hξ : ξ ≤ ξ₀) :
    glueTrajAt ξ₀ uL uR ξ = uL ξ := by simp [glueTrajAt, hξ]
@[simp] theorem glueTrajAt_of_gt {ξ₀ : ℝ} {uL uR : ℝ → ℝ × ℝ × ℝ} {ξ : ℝ} (hξ : ξ₀ < ξ) :
    glueTrajAt ξ₀ uL uR ξ = uR ξ := by simp [glueTrajAt, not_le.mpr hξ]

/-- Piecewise trajectory gluing `uL` on $(-\infty, 0]$ and `uR` on $(0, +\infty)$. -/
noncomputable def glueTraj (uL uR : ℝ → ℝ × ℝ × ℝ) (ξ : ℝ) : ℝ × ℝ × ℝ :=
  glueTrajAt 0 uL uR ξ

theorem glueTraj_def :
    glueTraj = fun (uL uR : ℝ → ℝ × ℝ × ℝ) (ξ : ℝ) ↦ glueTrajAt 0 uL uR ξ := by rfl
@[simp] theorem glueTraj_of_le {uL uR : ℝ → ℝ × ℝ × ℝ} {ξ : ℝ} (hξ : ξ ≤ 0) :
    glueTraj uL uR ξ = uL ξ := glueTrajAt_of_le hξ
@[simp] theorem glueTraj_of_gt {uL uR : ℝ → ℝ × ℝ × ℝ} {ξ : ℝ} (hξ : 0 < ξ) :
    glueTraj uL uR ξ = uR ξ := glueTrajAt_of_gt hξ

/-- Gluing a left solution on `Set.Iic ξ₀` and a right solution on `Set.Ici ξ₀` that match at
$\xi = \xi_0$ produces a genuine global `IsCoherent2Sol` on $\mathbb{R}$. -/
theorem isCoherent2Sol_glueTrajAt {α β ccp h μ s Ω ξ₀ : ℝ} {uL uR : ℝ → ℝ × ℝ × ℝ}
    (huL : ∀ ξ ≤ ξ₀,
      HasDerivWithinAt uL (coherent2Field α β ccp h μ s Ω (uL ξ)) (Set.Iic ξ₀) ξ)
    (huR : ∀ ξ ≥ ξ₀,
      HasDerivWithinAt uR (coherent2Field α β ccp h μ s Ω (uR ξ)) (Set.Ici ξ₀) ξ)
    (hmatch : uL ξ₀ = uR ξ₀) :
    IsCoherent2Sol α β ccp h μ s Ω (glueTrajAt ξ₀ uL uR) := by
  rw [isCoherent2Sol_iff]; intro ξ
  rcases lt_trichotomy ξ ξ₀ with hlt | rfl | hgt
  · have hev : glueTrajAt ξ₀ uL uR =ᶠ[𝓝 ξ] uL :=
      (gt_mem_nhds hlt).mono fun η hη ↦ glueTrajAt_of_le hη.le
    simpa [glueTrajAt_of_le hlt.le] using
      ((huL ξ hlt.le).hasDerivAt (Iic_mem_nhds hlt)).congr_of_eventuallyEq hev
  · have hL0 : HasDerivWithinAt (glueTrajAt ξ uL uR)
        (coherent2Field α β ccp h μ s Ω (uL ξ)) (Set.Iic ξ) ξ :=
      (huL ξ le_rfl).congr (fun η hη ↦ glueTrajAt_of_le hη) (glueTrajAt_of_le le_rfl)
    have hR0 : HasDerivWithinAt (glueTrajAt ξ uL uR)
        (coherent2Field α β ccp h μ s Ω (uL ξ)) (Set.Ici ξ) ξ := by
      rw [hmatch]; refine (huR ξ le_rfl).congr (fun η (hη : ξ ≤ η) ↦ ?_) (by simp [hmatch])
      rcases eq_or_lt_of_le hη with rfl | hpos
      · simp [hmatch]
      · exact glueTrajAt_of_gt hpos
    have hunion := hL0.union hR0; rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    rwa [glueTrajAt_of_le le_rfl]
  · have hev : glueTrajAt ξ₀ uL uR =ᶠ[𝓝 ξ] uR :=
      (lt_mem_nhds hgt).mono fun η hη ↦ glueTrajAt_of_gt hη
    simpa [glueTrajAt_of_gt hgt] using
      ((huR ξ hgt.le).hasDerivAt (Ici_mem_nhds hgt)).congr_of_eventuallyEq hev

/-- Gluing a left solution on `Set.Iic 0` and a right solution on `Set.Ici 0` that match at
$\xi = 0$ produces a genuine global `IsCoherent2Sol` on $\mathbb{R}$. -/
theorem isCoherent2Sol_glueTraj {α β ccp h μ s Ω : ℝ} {uL uR : ℝ → ℝ × ℝ × ℝ}
    (huL : ∀ ξ ≤ 0, HasDerivWithinAt uL (coherent2Field α β ccp h μ s Ω (uL ξ)) (Set.Iic 0) ξ)
    (huR : ∀ ξ ≥ 0, HasDerivWithinAt uR (coherent2Field α β ccp h μ s Ω (uR ξ)) (Set.Ici 0) ξ)
    (hmatch : uL 0 = uR 0) :
    IsCoherent2Sol α β ccp h μ s Ω (glueTraj uL uR) :=
  isCoherent2Sol_glueTrajAt huL huR hmatch

/-- Product identity $x\,\mathrm{sinc}(x) = \sin(x)$ for all $x \in \mathbb{R}$. -/
theorem mul_sinc_eq_sin (x : ℝ) : x * Real.sinc x = Real.sin x := by
  rw [Real.sinc_apply]; split_ifs with hx
  · subst hx; simp
  · exact mul_div_cancel₀ _ hx

private lemma pos_of_deriv_sin_mul {I : Set ℝ} (hconv : Convex ℝ I) {θ p : ℝ → ℝ}
    (hθ_cont : ContinuousOn θ I) (hp_cont : ContinuousOn p I)
    (hderiv : ∀ ξ ∈ interior I, HasDerivAt θ (Real.sin (θ ξ) * p ξ) ξ)
    {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ I) (hinit : 0 < θ ξ₀) : ∀ ξ ∈ I, 0 < θ ξ := by
  intro ξ hξ; rcases eq_or_ne ξ ξ₀ with rfl | hne; · exact hinit
  set a := min ξ ξ₀; set b := max ξ ξ₀; have hab : a < b := min_lt_max.mpr hne
  have haI : a ∈ I := by rcases min_choice ξ ξ₀ with h | h <;> simp [a, h, hξ, hξ₀]
  have hbI : b ∈ I := by rcases max_choice ξ ξ₀ with h | h <;> simp [b, h, hξ, hξ₀]
  have hsub : Set.Icc a b ⊆ I := hconv.ordConnected.out haI hbI
  have hsub_open : Set.Ioo a b ⊆ interior I := by rw [← interior_Icc]; exact interior_mono hsub
  set cl : ℝ → ℝ := fun τ ↦ max a (min b τ)
  have hcl_cont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hcl_mem : ∀ τ, cl τ ∈ Set.Icc a b :=
    fun τ ↦ ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hg1 : Continuous (fun τ ↦ Real.sinc (θ (cl τ)) * p (cl τ)) :=
    (Real.continuous_sinc.comp ((hθ_cont.mono hsub).comp_continuous hcl_cont hcl_mem)).mul
      ((hp_cont.mono hsub).comp_continuous hcl_cont hcl_mem)
  set G1 : ℝ → ℝ := fun η ↦ ∫ τ in a..η, Real.sinc (θ (cl τ)) * p (cl τ)
  have hG1_d : ∀ η, HasDerivAt G1 (Real.sinc (θ (cl η)) * p (cl η)) η := fun η ↦
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hg1.intervalIntegrable a η) (hg1.stronglyMeasurableAtFilter _ _) hg1.continuousAt).hasDerivAt
  set Ψ1 : ℝ → ℝ := fun η ↦ θ η * Real.exp (-G1 η)
  have hΨ1_cont : ContinuousOn Ψ1 (Set.Icc a b) := (hθ_cont.mono hsub).mul (Real.continuous_exp.comp
    (show Differentiable ℝ G1 from fun η ↦ (hG1_d η).differentiableAt).continuous.neg).continuousOn
  have hΨ1_d : ∀ η ∈ Set.Ioo a b, HasDerivAt Ψ1 0 η := fun η hη ↦ by
    have hcl_eq : cl η = η := by simp [cl, min_eq_right hη.2.le, max_eq_right hη.1.le]
    refine ((hderiv η (hsub_open hη)).mul (hG1_d η).neg.exp).congr_deriv ?_
    simp [hcl_eq, ← mul_sinc_eq_sin (θ η)]; ring
  obtain ⟨_, _, hc1⟩ := exists_hasDerivAt_eq_slope Ψ1 (fun _ ↦ 0) hab hΨ1_cont hΨ1_d
  have hΨ1_eq : Ψ1 b = Ψ1 a := by linarith [(div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hc1.symm]
  have hΨ1_ξ : Ψ1 ξ = Ψ1 ξ₀ := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [a, b, min_eq_left h.le, max_eq_right h.le] using hΨ1_eq.symm
    · simpa [a, b, min_eq_right h.le, max_eq_left h.le] using hΨ1_eq
  have hpos1 : 0 < Ψ1 ξ := by rw [hΨ1_ξ]; exact mul_pos hinit (Real.exp_pos _)
  exact pos_of_mul_pos_left hpos1 (Real.exp_pos _).le

/-- Strict invariance of the open interval $(0, \pi)$ along any convex interval $I$ for solutions
of $\theta'(\xi) = \sin(\theta(\xi)) p(\xi)$. -/
theorem theta_mem_Ioo_of_deriv {I : Set ℝ} (hconv : Convex ℝ I) {θ p : ℝ → ℝ}
    (hθ_cont : ContinuousOn θ I) (hp_cont : ContinuousOn p I)
    (hderiv : ∀ ξ ∈ interior I, HasDerivAt θ (Real.sin (θ ξ) * p ξ) ξ)
    {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ I) (hinit : θ ξ₀ ∈ Set.Ioo 0 Real.pi) :
    ∀ ξ ∈ I, θ ξ ∈ Set.Ioo 0 Real.pi := fun ξ hξ ↦
  ⟨pos_of_deriv_sin_mul hconv hθ_cont hp_cont hderiv hξ₀ hinit.1 ξ hξ,
   sub_pos.mp <| pos_of_deriv_sin_mul hconv (continuousOn_const.sub hθ_cont) hp_cont.neg
     (fun η hη ↦ ((hasDerivAt_const η Real.pi).sub (hderiv η hη)).congr_of_eventuallyEq
       (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by
         change 0 - Real.sin (θ η) * p η = Real.sin (Real.pi - θ η) * -p η
         rw [Real.sin_pi_sub]; ring))
     hξ₀ (sub_pos.mpr hinit.2) ξ hξ⟩

/-- Grönwall uniqueness on $[a, +\infty)$ for right-half-line solutions of `coherent2Field`. -/
theorem eqOn_Ici_of_coherent2_ivp {α β ccp h μ s Ω a : ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) {u₁ u₂ : ℝ → ℝ × ℝ × ℝ}
    (hu₁ : ∀ ξ ≥ a, HasDerivWithinAt u₁ (coherent2Field α β ccp h μ s Ω (u₁ ξ)) (Set.Ici a) ξ)
    (hu₂ : ∀ ξ ≥ a, HasDerivWithinAt u₂ (coherent2Field α β ccp h μ s Ω (u₂ ξ)) (Set.Ici a) ξ)
    (hinit : u₁ a = u₂ a) : ∀ ξ ≥ a, u₁ ξ = u₂ ξ := by
  intro ξ hξ; rcases eq_or_lt_of_le hξ with rfl | hlt; · exact hinit
  have hc1 : ContinuousOn u₁ (Set.Icc a ξ) :=
    fun η hη ↦ (hu₁ η hη.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hc2 : ContinuousOn u₂ (Set.Icc a ξ) :=
    fun η hη ↦ (hu₂ η hη.1).continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨R1, hR1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
  obtain ⟨R2, hR2⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  set R := max (max R1 R2) 1
  have hF := contDiff_coherent2Field (α := α) (β := β) (h := h) (μ := μ) (s := s) (Ω := Ω) hccp
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℝ × ℝ × ℝ) R).exists_bound_of_continuousOn
    (hF.continuous_fderiv (by simp)).continuousOn
  set K' := max K 0
  have hd_right : ∀ η ∈ Set.Ico a ξ, HasDerivWithinAt (fun t ↦ u₁ t - u₂ t)
      (coherent2Field α β ccp h μ s Ω (u₁ η) - coherent2Field α β ccp h μ s Ω (u₂ η))
      (Set.Ici η) η :=
    fun η hη ↦ ((hu₁ η hη.1).sub (hu₂ η hη.1)).mono (Ici_subset_Ici.mpr hη.1)
  have hbound : ∀ η ∈ Set.Ico a ξ, ‖coherent2Field α β ccp h μ s Ω (u₁ η) -
      coherent2Field α β ccp h μ s Ω (u₂ η)‖ ≤ K' * ‖u₁ η - u₂ η‖ := fun η hη ↦
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hF.differentiable (by simp) z) (fun z hz ↦ (hK z hz).trans (le_max_left K 0))
      (convex_closedBall 0 R)
      (mem_closedBall_zero_iff.mpr <|
        (hR2 η ⟨hη.1, hη.2.le⟩).trans ((le_max_right R1 R2).trans (le_max_left _ 1)))
      (mem_closedBall_zero_iff.mpr <|
        (hR1 η ⟨hη.1, hη.2.le⟩).trans ((le_max_left R1 R2).trans (le_max_left _ 1)))
  exact sub_eq_zero.mp <| eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (hc1.sub hc2) hd_right (sub_eq_zero.mpr hinit) hbound ξ ⟨hlt.le, le_rfl⟩

/-- Pointwise Nemytskii composition operator `f ↦ φ ∘ f` on bounded continuous real functions. -/
noncomputable def bcfMap {X : Type*} [TopologicalSpace X] (φ : ℝ → ℝ) (hφ : Continuous φ)
    (f : X →ᵇ ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ φ (f x)) (hφ.comp f.continuous)
    (Classical.choose (isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (-‖f‖) ‖f‖) hφ.continuousOn))
    (fun x ↦ Classical.choose_spec (isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (-‖f‖) ‖f‖) hφ.continuousOn) (f x)
      ⟨by linarith [abs_le.mp (f.norm_coe_le_norm x)],
        by linarith [abs_le.mp (f.norm_coe_le_norm x)]⟩)

@[simp] theorem bcfMap_apply {X : Type*} [TopologicalSpace X] (φ : ℝ → ℝ)
    (hφ : Continuous φ) (f : X →ᵇ ℝ) (x : X) : bcfMap φ hφ f x = φ (f x) := by
  simp [bcfMap]

/-- Fréchet derivative of the Nemytskii composition map `bcfMap φ hφ` on `X →ᵇ ℝ`. -/
theorem hasFDerivAt_bcfMap {X : Type*} [TopologicalSpace X] {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (f : X →ᵇ ℝ) :
    HasFDerivAt (bcfMap φ hφ.continuous)
      (ContinuousLinearMap.mul ℝ (X →ᵇ ℝ)
        (bcfMap (deriv φ) (contDiff_infty_iff_deriv.mp hφ).2.continuous f)) f := by
  have hφ' := (contDiff_infty_iff_deriv.mp hφ).2; have hφ'' := (contDiff_infty_iff_deriv.mp hφ').2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-(‖f‖ + 1)) (‖f‖ + 1)) hφ''.continuous.continuousOn
  set M' := max M 0; have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hquad : ∀ h : X →ᵇ ℝ, ‖h‖ < 1 →
      ‖bcfMap φ hφ.continuous (f + h) - bcfMap φ hφ.continuous f -
        ContinuousLinearMap.mul ℝ (X →ᵇ ℝ) (bcfMap (deriv φ) hφ'.continuous f) h‖ ≤
          M' * ‖h‖ ^ 2 := fun h hh1 ↦ by
    refine (BoundedContinuousFunction.norm_le (mul_nonneg hM'_nn (sq_nonneg ‖h‖))).mpr fun x ↦ ?_
    simp only [sub_apply, add_apply, bcfMap_apply, ContinuousLinearMap.mul_apply', mul_apply,
      Real.norm_eq_abs]
    have hfx : |f x| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
    have hhx : |h x| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm x
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, f x + t * h x ∈ Set.Icc (-(‖f‖ + 1)) (‖f‖ + 1) :=
      fun t ht ↦ by
        have hth : |t * h x| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg ht.1]
          exact (mul_le_mul ht.2 hhx (abs_nonneg _) zero_le_one).trans (by linarith)
        exact ⟨by linarith [(abs_le.mp hfx).1, (abs_le.mp hth).1],
          by linarith [(abs_le.mp hfx).2, (abs_le.mp hth).2]⟩
    set g : ℝ → ℝ := fun s ↦ φ (f x + s * h x) - s * (deriv φ (f x) * h x)
    have hg_d : ∀ s : ℝ, HasDerivAt g ((deriv φ (f x + s * h x) - deriv φ (f x)) * h x) s :=
      fun s ↦ (((hφ.differentiable (by simp) _).hasDerivAt.comp s
        (by simpa using ((hasDerivAt_id' s).mul_const (h x)).const_add (f x))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.sub
            (by simpa using (hasDerivAt_id' s).mul_const (deriv φ (f x) * h x))).congr_deriv
          (by ring)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hg_d s).hasDerivWithinAt) (fun s hs ↦ by
        have hd2 := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv φ)
          (fun y _ ↦ hφ'.differentiable (by simp) y) (fun y hy ↦ (hM y hy).trans (le_max_left M 0))
          (convex_Icc _ _) (hseg 0 ⟨le_rfl, zero_le_one⟩) (hseg s hs)
        rw [Real.norm_eq_abs, abs_mul]
        have hlip : |deriv φ (f x + s * h x) - deriv φ (f x)| ≤ M' * |s * h x| := by
          simpa [Real.norm_eq_abs] using hd2
        calc |deriv φ (f x + s * h x) - deriv φ (f x)| * |h x|
            ≤ M' * |s * h x| * |h x| := mul_le_mul_of_nonneg_right hlip (abs_nonneg _)
          _ = M' * s * |h x| ^ 2 := by rw [abs_mul, abs_of_nonneg hs.1]; ring
          _ ≤ M' * |h x| ^ 2 := by
              simpa [mul_one] using mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hs.2 hM'_nn) (sq_nonneg |h x|))
      (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    rw [show φ (f x + h x) - φ (f x) - deriv φ (f x) * h x = g 1 - g 0 by simp [g]; ring]
    exact (by simpa [Real.norm_eq_abs] using hmvt : |g 1 - g 0| ≤ _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hhx 2) hM'_nn)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : X →ᵇ ℝ)
    (lt_min zero_lt_one (div_pos hc (by linarith : 0 < M' + 1)))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ < 1 := hh.trans_le (min_le_left _ _)
  have hhc : (M' + 1) * ‖h‖ ≤ c := by
    rw [mul_comm]
    exact (le_div_iff₀ (by linarith : 0 < M' + 1)).mp (hh.trans_le (min_le_right _ _)).le
  calc _ ≤ M' * ‖h‖ ^ 2 := hquad h hh1
    _ ≤ (M' + 1) * ‖h‖ * ‖h‖ := by nlinarith [norm_nonneg h, sq_nonneg ‖h‖]
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hhc (norm_nonneg h)

/-- $C^\infty$ smoothness of `bcfMap φ hφ` on `X →ᵇ ℝ` whenever `φ : ℝ → ℝ` is $C^\infty$. -/
theorem contDiff_bcfMap {X : Type*} [TopologicalSpace X] {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : ContDiff ℝ (⊤ : ℕ∞) (bcfMap (X := X) φ hφ.continuous) := by
  rw [contDiff_infty]; intro n; induction n generalizing φ with
  | zero => exact contDiff_zero.mpr (show Differentiable ℝ (bcfMap (X := X) φ hφ.continuous)
      from fun f ↦ (hasFDerivAt_bcfMap hφ f).differentiableAt).continuous
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun f ↦ (hasFDerivAt_bcfMap hφ f).differentiableAt, fun hω ↦ by simp at hω, ?_⟩
    rw [show fderiv ℝ (bcfMap (X := X) φ hφ.continuous) = fun f ↦ ContinuousLinearMap.mul ℝ (X →ᵇ ℝ)
        (bcfMap (deriv φ) (contDiff_infty_iff_deriv.mp hφ).2.continuous f) from
      funext fun f ↦ (hasFDerivAt_bcfMap hφ f).fderiv]
    exact (ContinuousLinearMap.mul ℝ (X →ᵇ ℝ)).contDiff.comp (ih (contDiff_infty_iff_deriv.mp hφ).2)

/-- Ring inverse `(1 + u)⁻¹` on the Banach algebra `X →ᵇ ℝ`. -/
noncomputable def bcfInvOneAdd {X : Type*} [TopologicalSpace X] (u : X →ᵇ ℝ) : X →ᵇ ℝ :=
  Ring.inverse ((1 : X →ᵇ ℝ) + u)

theorem bcfInvOneAdd_def {X : Type*} [TopologicalSpace X] :
    bcfInvOneAdd (X := X) = fun u : X →ᵇ ℝ ↦ Ring.inverse ((1 : X →ᵇ ℝ) + u) := by rfl

/-- $C^\infty$ smoothness of `bcfInvOneAdd` at `0 : X →ᵇ ℝ`. -/
theorem contDiffAt_bcfInvOneAdd {X : Type*} [TopologicalSpace X] :
    ContDiffAt ℝ (⊤ : ℕ∞) (bcfInvOneAdd (X := X)) 0 := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (Ring.inverse : (X →ᵇ ℝ) → (X →ᵇ ℝ)) ((1 : X →ᵇ ℝ) + 0) := by
    rw [add_zero]; exact contDiffAt_ringInverse ℝ (1 : (X →ᵇ ℝ)ˣ)
  exact (h1.comp (0 : X →ᵇ ℝ) ((contDiffAt_const (c := (1 : X →ᵇ ℝ))).add contDiffAt_id))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-- Pointwise evaluation `(bcfInvOneAdd u) x = (1 + u x)⁻¹` whenever `‖u‖ < 1`. -/
theorem bcfInvOneAdd_apply_of_norm_lt_one {X : Type*} [TopologicalSpace X] {u : X →ᵇ ℝ}
    (hu : ‖u‖ < 1) (x : X) : bcfInvOneAdd u x = (1 + u x)⁻¹ := by
  have hnorm : ‖-u‖ < 1 := by simpa using hu
  have hmul : ((1 : X →ᵇ ℝ) + u) * bcfInvOneAdd u = 1 := by
    rw [bcfInvOneAdd, show (1 : X →ᵇ ℝ) + u = 1 - (-u) by abel,
      NormedRing.inverse_one_sub (-u) hnorm]; exact Units.mul_inv (Units.oneSub (-u) hnorm)
  have hx := congrArg (fun f : X →ᵇ ℝ ↦ f x) hmul; simp only [mul_apply, add_apply, one_apply] at hx
  exact eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hx)

/-! ### 3. Variational Integrating Factor, Rotation Matrix, and Forcing -/

/-- Integrating factor $r(\xi) = (1 + e^{2\kappa \xi})^2 e^{-(2\kappa + \alpha s)\xi}$ for the
$(p, q)$ homogeneous variational subsystem. -/
noncomputable def varRadius (α s κ ξ : ℝ) : ℝ :=
  (1 + Real.exp (2 * κ * ξ)) ^ 2 * Real.exp (-(2 * κ + α * s) * ξ)

theorem varRadius_def : varRadius = fun α s κ ξ : ℝ ↦
    (1 + Real.exp (2 * κ * ξ)) ^ 2 * Real.exp (-(2 * κ + α * s) * ξ) := by rfl
@[simp] theorem varRadius_apply (α s κ ξ : ℝ) : varRadius α s κ ξ =
    (1 + Real.exp (2 * κ * ξ)) ^ 2 * Real.exp (-(2 * κ + α * s) * ξ) := by rfl

/-- Planar rotation matrix $\mathrm{Rot}(\varphi)(v_1, v_2) =
(\cos\varphi\,v_1 - \sin\varphi\,v_2,\;\sin\varphi\,v_1 + \cos\varphi\,v_2)$. -/
noncomputable def varRot (φ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos φ * v.1 - Real.sin φ * v.2, Real.sin φ * v.1 + Real.cos φ * v.2)

theorem varRot_def : varRot = fun (φ : ℝ) (v : ℝ × ℝ) ↦
    (Real.cos φ * v.1 - Real.sin φ * v.2, Real.sin φ * v.1 + Real.cos φ * v.2) := by rfl
@[simp] theorem varRot_apply (φ : ℝ) (v : ℝ × ℝ) : varRot φ v =
    (Real.cos φ * v.1 - Real.sin φ * v.2, Real.sin φ * v.1 + Real.cos φ * v.2) := by rfl

/-- Parameter-variation forcing $(\partial_P f_2, \partial_P f_3)(P_0, u_0(\tau))\,\Delta P$ along
the unperturbed domain wall $u_0(\tau) = (\theta_0(\tau), \kappa_0, 0)$ with
$\cos\theta_0(\tau) = \frac{1 - e^{2\kappa_0\tau}}{1 + e^{2\kappa_0\tau}}$. -/
noncomputable def varForcingPQ (α₀ β₀ s₀ Ω₀ κ₀ τ : ℝ) (ΔP : Param7) : ℝ × ℝ :=
  let cθ := (1 - Real.exp (2 * κ₀ * τ)) / (1 + Real.exp (2 * κ₀ * τ))
  (ΔP.2.2.2.1 - ΔP.2.2.2.2.2.2 - s₀ * κ₀ * ΔP.2.1 - α₀ * κ₀ * ΔP.2.2.2.2.2.1 - cθ * ΔP.2.2.2.2.1,
   Ω₀ * ΔP.2.1 + α₀ * ΔP.2.2.2.2.2.2 - ΔP.2.2.1 + β₀ * cθ * ΔP.1 - κ₀ * ΔP.2.2.2.2.2.1)

theorem varForcingPQ_def : varForcingPQ = fun (α₀ β₀ s₀ Ω₀ κ₀ τ : ℝ) (ΔP : Param7) ↦
    let cθ := (1 - Real.exp (2 * κ₀ * τ)) / (1 + Real.exp (2 * κ₀ * τ))
    (ΔP.2.2.2.1 - ΔP.2.2.2.2.2.2 - s₀ * κ₀ * ΔP.2.1 - α₀ * κ₀ * ΔP.2.2.2.2.2.1 -
        cθ * ΔP.2.2.2.2.1,
     Ω₀ * ΔP.2.1 + α₀ * ΔP.2.2.2.2.2.2 - ΔP.2.2.1 + β₀ * cθ * ΔP.1 -
        κ₀ * ΔP.2.2.2.2.2.1) := by rfl
@[simp] theorem varForcingPQ_apply (α₀ β₀ s₀ Ω₀ κ₀ τ : ℝ) (ΔP : Param7) :
    varForcingPQ α₀ β₀ s₀ Ω₀ κ₀ τ ΔP =
      let cθ := (1 - Real.exp (2 * κ₀ * τ)) / (1 + Real.exp (2 * κ₀ * τ))
      (ΔP.2.2.2.1 - ΔP.2.2.2.2.2.2 - s₀ * κ₀ * ΔP.2.1 - α₀ * κ₀ * ΔP.2.2.2.2.2.1 -
          cθ * ΔP.2.2.2.2.1,
       Ω₀ * ΔP.2.1 + α₀ * ΔP.2.2.2.2.2.2 - ΔP.2.2.1 + β₀ * cθ * ΔP.1 -
          κ₀ * ΔP.2.2.2.2.2.1) := by rfl

/-- Sinc-factored trigonometric difference identity for cosine:
$\cos(a + h) - \cos a = h(-\sin a\,\mathrm{sinc}(h) - \frac{h}{2}\cos a\,\mathrm{sinc}(h/2)^2)$. -/
theorem bcf_trig_diff_cos (a h : ℝ) :
    Real.cos (a + h) - Real.cos a =
      h * (-Real.sin a * Real.sinc h - (h / 2) * Real.cos a * Real.sinc (h / 2) ^ 2) := by
  have hs1 := mul_sinc_eq_sin h; have hs2 := mul_sinc_eq_sin (h / 2)
  have hcos : Real.cos h = 1 - 2 * Real.sin (h / 2) ^ 2 := by
    nth_rw 1 [show h = 2 * (h / 2) by ring]; rw [Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (h / 2)]
  rw [Real.cos_add, hcos]; calc
    _ = -Real.sin a * (h * Real.sinc h) - 2 * Real.cos a * ((h / 2) * Real.sinc (h / 2)) ^ 2 := by
      rw [hs1, hs2]; ring
    _ = _ := by ring

/-- Sinc-factored trigonometric difference identity for sine:
$\sin(a + h) - \sin a = h(\cos a\,\mathrm{sinc}(h) - \frac{h}{2}\sin a\,\mathrm{sinc}(h/2)^2)$. -/
theorem bcf_trig_diff_sin (a h : ℝ) :
    Real.sin (a + h) - Real.sin a =
      h * (Real.cos a * Real.sinc h - (h / 2) * Real.sin a * Real.sinc (h / 2) ^ 2) := by
  have hs1 := mul_sinc_eq_sin h; have hs2 := mul_sinc_eq_sin (h / 2)
  have hcos : Real.cos h = 1 - 2 * Real.sin (h / 2) ^ 2 := by
    nth_rw 1 [show h = 2 * (h / 2) by ring]; rw [Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (h / 2)]
  rw [Real.sin_add, hcos]; calc
    _ = Real.cos a * (h * Real.sinc h) - 2 * Real.sin a * ((h / 2) * Real.sinc (h / 2)) ^ 2 := by
      rw [hs1, hs2]; ring
    _ = _ := by ring

end Papers.arxiv_1907_07470

end
