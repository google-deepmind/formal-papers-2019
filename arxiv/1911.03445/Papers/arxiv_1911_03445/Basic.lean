module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Santiago Schnell, "The
   Quasi-Steady-State Approximations revisited: Timescales, small parameters, singularities, and
   normal forms in enzyme kinetic", arXiv:1911.03445 (v3), https://arxiv.org/abs/1911.03445, DOI:
   https://doi.org/10.1016/j.mbs.2020.108339. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Michaelis--Menten Kinetic Parameters, Nullclines, Timescales, and Small-Parameter Hierarchy

Foundational kinetic parameters, dimensional and dimensionless constants, quadratic nullcline
roots, timescale ratios, and singular-limit identities for the irreversible Michaelis--Menten
reaction mechanism $S + E \xrightleftharpoons[k_{-1}]{k_1} C \xrightarrow{k_2} E + P$:

1. **Kinetic parameter bundle (`MMParams`)**: rate constants $(k_1, k_{-1}, k_2)$
   with $k_1 > 0$, $k_{-1} \ge 0$, $k_2 > 0$, and initial concentrations $e_0 > 0$, $s_0 > 0$.
2. **Dimensional constants and timescales**: Michaelis constant $K_M = (k_{-1}+k_2)/k_1$,
   dissociation constant $K_S = k_{-1}/k_1$, limiting rate $V = k_2 e_0$, Segel timescales
   $t_C = 1/(k_1(s_0+K_M))$ and $t_{\mathcal{D}} = (K_M+s_0)/V$, quadratic nullcline roots
   $h^-(p) \equiv c_0(p)$ and $h^+(p)$, complex upper bound $\lambda = c_0(0)$, contraction rate
   $\zeta_T = k_1(e_0 - \lambda + K_M)$, Tzafriri fast timescale $t_C^*$, repaired slow timescale
   $t_P = s_0/(k_2 \lambda)$, and heuristic rQSSA timescales $t_\ell = (s_0 - e_0)/(k_2 e_0)$ and
   $t_{\mathrm{slow}} = 1/k_2$.
3. **Dimensionless small parameters and ratios**: $\varepsilon_{SS}$,
   $\epsilon = t_C/t_{\mathcal{D}}$, $\sigma$, $\beta$, $\mu$, $\kappa$, $\alpha$, $\nu$,
   $\tilde{\nu}$, $\eta = e_0/K_M$, $\varepsilon^* = K_M/e_0$,
   $\varepsilon_{SM} = 1/\varepsilon_{SS}$, $\ell = s_0/e_0$, $\theta_{\mathrm{ext}}$,
   $\underline{\varepsilon} = K_M/(e_0 - \lambda)$, $\tilde{\varepsilon} = K_S/(e_0 - \lambda)$,
   $\varepsilon_T = t_C^*/t_P$, $\varepsilon_D$, $\varepsilon_L$, $\varepsilon_{LT}$, and
   $\tilde{\epsilon} = K_M/(e_0 + K_M)$.
4. **Sharp algebraic bounds, nullcline calculus, and singular limits**: strict positivity
   $0 < \lambda < \min(e_0, s_0)$, Vieta factorization of the complex quadratic, exact first and
   second derivatives of $c_0(p)$ with concavity and $\max_{p \in [0, s_0]} |c_0'(p)| =
   e_0/(K_M+e_0)$, the parameter hierarchy $\varepsilon_T \le \varepsilon_D \le \varepsilon_L \le
   \eta$, auxiliary function $\theta(c) = c - h^+(s_0 - c)$ and overlap identity at $e_0 = s_0$,
   and the exact $K_M \to 0^+$ limit of $\underline{\varepsilon}$ in both regimes $s_0 < e_0$ and
   $e_0 < s_0$.

## Main declarations

* `Papers.arxiv_1911_03445.MMParams` and associated rate, timescale, nullcline, and
  small-parameter projections.
* `Papers.arxiv_1911_03445.MMParams.lam_lt_e0`,
  `Papers.arxiv_1911_03445.MMParams.lam_lt_s0`,
  `Papers.arxiv_1911_03445.MMParams.cQuad_eq_factored`: physical bounds and Vieta factorization.
* `Papers.arxiv_1911_03445.MMParams.hasDerivAt_hMinus`,
  `Papers.arxiv_1911_03445.MMParams.hasDerivAt_deriv_hMinus`,
  `Papers.arxiv_1911_03445.MMParams.abs_deriv_hMinus_le_of_le_s₀`: nullcline derivatives,
  concavity, and sharp slope bound on $[0, s_0]$.
* `Papers.arxiv_1911_03445.MMParams.epsT_le_epsD`,
  `Papers.arxiv_1911_03445.MMParams.epsD_le_epsL`,
  `Papers.arxiv_1911_03445.MMParams.epsL_le_eta`: small-parameter hierarchy.
* `Papers.arxiv_1911_03445.tendsto_epsBar_nhdsGT_zero_of_lt`,
  `Papers.arxiv_1911_03445.tendsto_epsBar_nhdsGT_zero_of_gt`: singular $K_M \to 0^+$ limits of
  $\underline{\varepsilon}$.

## Source correspondence

* Staged manuscript: `sm_6-preprint.tex` (`arXiv:1911.03445v3`).
* Section 2.1 (Eq. (6), Eq. (7), Eq. (8), Eq. (14),
  line 373): `epsSS`, `michaelisMentenRate`, `tC`, `tD`, `epsTimescale`,
  `epsTimescale_eq_and_le_epsSS`.
* Section 2.2–2.5 (Eq. (25), Eq. (26), Eq. (28), Eq. (29),
  Eq. (33), Eq. (35)): `sigma`, `beta`, `mu`, `kappa`, `alpha`, `nu`, `eta`,
  `epsStar`, `epsSM`, `hMinus`, `hPlus`, `lam`, `tCStar`, `tP`, `epsT`.
* Section 5.2–5.3 (Eq. (100), line 1537, line 1545): `tEll`, `tSlow`, `epsBar`,
  `epsTilde`, `tendsto_epsBar_nhdsGT_zero_of_lt`, `tendsto_epsBar_nhdsGT_zero_of_gt`.
* Section 6.1–6.2 (Eq. (123), Eq. (124), line 1648, lines 1672–1692) &
  Appendix A.4–A.5 (lines 1929–1984, 2022): `epsD`, `epsL`, `thetaAux`, `epsLT`, `epsPrac`,
  `tCStar_eq_sum_sub_lam`, `epsT_le_epsD`, `epsD_le_epsL`, `thetaAux_le_thetaAux_e0`,
  `overlap_identity_of_e0_eq_s0`.

## Formalization notes

* In lines 692 and 697 (Eq. (35)), the printed formulas for $t_P$ and $\varepsilon_T$
  omit the catalytic rate factor $k_2$; here `tP` and `epsT` carry the dimensionally consistent
  factor $k_2$, under which `epsT_le_epsD` holds unconditionally (the unscaled variant and its
  counterexample are formalized in `Papers/arxiv_1911_03445/Errata.lean`).
-/

public section

namespace Papers.arxiv_1911_03445

open Filter Set Topology

/-! ### 1. Kinetic Parameters and Dimensional / Dimensionless Quantities -/

/-- Kinetic rate constants and positive initial enzyme and substrate concentrations for the
irreversible Michaelis--Menten mechanism
$S + E \xrightleftharpoons[k_{-1}]{k_1} C \xrightarrow{k_2} E + P$. -/
@[ext]
structure MMParams where
  /-- Forward binding rate constant $k_1 > 0$. -/
  k₁ : ℝ
  /-- Reverse unbinding rate constant $k_{-1} \ge 0$. -/
  km₁ : ℝ
  /-- Catalytic product-formation rate constant $k_2 > 0$. -/
  k₂ : ℝ
  /-- Initial total enzyme concentration $e_0 > 0$. -/
  e₀ : ℝ
  /-- Initial total substrate concentration $s_0 > 0$. -/
  s₀ : ℝ
  /-- Strict positivity $k_1 > 0$. -/
  k₁_pos : 0 < k₁
  /-- Nonnegativity $k_{-1} \ge 0$ (allowing $k_{-1} = 0$ as a Tikhonov--Fenichel limit). -/
  km₁_nonneg : 0 ≤ km₁
  /-- Strict positivity $k_2 > 0$. -/
  k₂_pos : 0 < k₂
  /-- Strict positivity $e_0 > 0$. -/
  e₀_pos : 0 < e₀
  /-- Strict positivity $s_0 > 0$. -/
  s₀_pos : 0 < s₀

namespace MMParams

variable (P : MMParams)

/-- Michaelis constant $K_M = (k_{-1} + k_2) / k_1$. -/
@[expose]
noncomputable def KM : ℝ := (P.km₁ + P.k₂) / P.k₁

/-- Enzyme--substrate dissociation constant $K_S = k_{-1} / k_1$. -/
@[expose]
noncomputable def KS : ℝ := P.km₁ / P.k₁

/-- Limiting catalytic rate $V = k_2 e_0$. -/
@[expose]
noncomputable def Vmax : ℝ := P.k₂ * P.e₀

/-- Segel--Slemrod reactant-stationary parameter $\varepsilon_{SS} = e_0 / (K_M + s_0)$. -/
@[expose]
noncomputable def epsSS : ℝ := P.e₀ / (P.KM + P.s₀)

/-- Segel fast transient timescale $t_C = 1 / (k_1 (s_0 + K_M))$. -/
@[expose]
noncomputable def tC : ℝ := 1 / (P.k₁ * (P.s₀ + P.KM))

/-- Segel substrate-depletion slow timescale $t_{\mathcal{D}} = (K_M + s_0) / V$. -/
@[expose]
noncomputable def tD : ℝ := (P.KM + P.s₀) / P.Vmax

/-- Segel timescale-separation ratio $\epsilon = t_C / t_{\mathcal{D}}$. -/
@[expose]
noncomputable def epsTimescale : ℝ := P.tC / P.tD

/-- Dimensionless initial substrate saturation $\sigma = s_0 / K_M$. -/
@[expose]
noncomputable def sigma : ℝ := P.s₀ / P.KM

/-- Dimensionless parameter $\beta = 1 / (1 + \sigma) = K_M / (K_M + s_0)$. -/
@[expose]
noncomputable def beta : ℝ := 1 / (1 + P.sigma)

/-- Dimensionless parameter $\mu = 1 - \beta = s_0 / (K_M + s_0)$. -/
@[expose]
noncomputable def mu : ℝ := 1 - P.beta

/-- Unbinding-to-catalysis ratio $\kappa = k_{-1} / k_2$. -/
@[expose]
noncomputable def kappa : ℝ := P.km₁ / P.k₂

/-- Dimensionless parameter $\alpha = \kappa / (1 + \kappa) = k_{-1} / (k_{-1} + k_2)$. -/
@[expose]
noncomputable def alpha : ℝ := P.kappa / (1 + P.kappa)

/-- Catalytic branching ratio $\nu = k_2 / (k_{-1} + k_2) = 1 / (1 + \kappa)$. -/
@[expose]
noncomputable def nu : ℝ := P.k₂ / (P.km₁ + P.k₂)

/-- Extended-QSSA small parameter $\tilde{\nu} = k_2 / k_{-1}$. -/
@[expose]
noncomputable def nuTilde : ℝ := P.k₂ / P.km₁

/-- Extended-QSSA parameter $\theta = \sigma / (\alpha + \sigma)$. -/
@[expose]
noncomputable def thetaExt : ℝ := P.sigma / (P.alpha + P.sigma)

/-- Global sQSSA enzyme-to-Michaelis ratio $\eta = e_0 / K_M$. -/
@[expose]
noncomputable def eta : ℝ := P.e₀ / P.KM

/-- Reciprocal enzyme-to-Michaelis parameter $\varepsilon^* = K_M / e_0 = \eta^{-1}$. -/
@[expose]
noncomputable def epsStar : ℝ := P.KM / P.e₀

/-- Schnell--Maini parameter $\varepsilon_{SM} = \eta^{-1} + s_0 / e_0 = (K_M + s_0) / e_0$. -/
@[expose]
noncomputable def epsSM : ℝ := P.epsStar + P.s₀ / P.e₀

/-- Substrate-to-enzyme ratio $\ell = s_0 / e_0$. -/
@[expose]
noncomputable def ell : ℝ := P.s₀ / P.e₀

/-- Michaelis--Menten reaction velocity $v(s) = V s / (K_M + s)$. -/
@[expose]
noncomputable def michaelisMentenRate (s : ℝ) : ℝ := P.Vmax * s / (P.KM + s)

/-- Standard QSSA $c$-nullcline $c = e_0 s / (K_M + s)$ in $(s, c)$ coordinates. -/
@[expose]
noncomputable def sQSSANullcline (s : ℝ) : ℝ := P.e₀ * s / (P.KM + s)

/-- Quadratic discriminant $\Delta(p) = (e_0 + K_M + s_0 - p)^2 - 4 e_0 (s_0 - p)$ of the
$(p, c)$ $c$-nullcline equation. -/
@[expose]
noncomputable def nullclineDisc (p : ℝ) : ℝ :=
  (P.e₀ + P.KM + P.s₀ - p) ^ 2 - 4 * P.e₀ * (P.s₀ - p)

/-- Physical lower root $h^-(p) \equiv c_0(p)$ of the $(p, c)$ $c$-nullcline quadratic. -/
@[expose]
noncomputable def hMinus (p : ℝ) : ℝ :=
  ((P.e₀ + P.KM + P.s₀ - p) - Real.sqrt (P.nullclineDisc p)) / 2

/-- Non-physical upper root $h^+(p)$ of the $(p, c)$ $c$-nullcline quadratic. -/
@[expose]
noncomputable def hPlus (p : ℝ) : ℝ :=
  ((P.e₀ + P.KM + P.s₀ - p) + Real.sqrt (P.nullclineDisc p)) / 2

/-- Maximum complex bound $\lambda = h^-(0) = c_0(0)$. -/
@[expose]
noncomputable def lam : ℝ := P.hMinus 0

/-- Dimensionless $(p, c)$ $c$-nullcline $\bar{c}_0(\bar{p}) = h^-(s_0 \bar{p}) / \lambda$. -/
@[expose]
noncomputable def c0Bar (pBar : ℝ) : ℝ := P.hMinus (P.s₀ * pBar) / P.lam

/-- Tzafriri fast timescale $t_C^* = 1 / (k_1 \sqrt{\Delta(0)})$. -/
@[expose]
noncomputable def tCStar : ℝ := 1 / (P.k₁ * Real.sqrt (P.nullclineDisc 0))

/-- Dimensionally consistent Tzafriri slow timescale $t_P = s_0 / (k_2 \lambda)$. -/
@[expose]
noncomputable def tP : ℝ := P.s₀ / (P.k₂ * P.lam)

/-- Dimensionally consistent Tzafriri timescale-separation ratio $\varepsilon_T = t_C^* / t_P$. -/
@[expose]
noncomputable def epsT : ℝ := P.tCStar / P.tP

/-- Contraction rate $\zeta_T = k_1 (e_0 - \lambda + K_M)$ on $[0, s_0] \times [0, \lambda]$. -/
@[expose]
noncomputable def zetaT : ℝ := P.k₁ * (P.e₀ - P.lam + P.KM)

/-- Eilertsen--Schnell reverse-QSSA small parameter
$\underline{\varepsilon} = K_M / (e_0 - \lambda)$. -/
@[expose]
noncomputable def epsBar : ℝ := P.KM / (P.e₀ - P.lam)

/-- Dissociation small parameter $\tilde{\varepsilon} = K_S / (e_0 - \lambda)$. -/
@[expose]
noncomputable def epsTilde : ℝ := P.KS / (P.e₀ - P.lam)

/-- Heuristic intermediate-stage rQSSA duration $t_\ell = (s_0 - e_0) / (k_2 e_0)$. -/
@[expose]
noncomputable def tEll : ℝ := (P.s₀ - P.e₀) / (P.k₂ * P.e₀)

/-- Heuristic slow rQSSA completion timescale $t_{\mathrm{slow}} = 1 / k_2$. -/
@[expose]
noncomputable def tSlow : ℝ := 1 / P.k₂

/-- Exponential decay parameter $\varepsilon_D = (\lambda / s_0) \nu \underline{\varepsilon} /
(1 + \underline{\varepsilon})$ in Tzafriri time $T_z = t / t_P$. -/
@[expose]
noncomputable def epsD : ℝ :=
  (P.lam / P.s₀) * (1 / (1 + P.kappa)) * (P.epsBar / (1 + P.epsBar))

/-- Global long-time tQSSA error parameter $\varepsilon_L = (\eta / (1 + \eta)) (1 / (1 + \kappa))
(\underline{\varepsilon} / (1 + \underline{\varepsilon}))$. -/
@[expose]
noncomputable def epsL : ℝ :=
  (P.eta / (1 + P.eta)) * (1 / (1 + P.kappa)) * (P.epsBar / (1 + P.epsBar))

/-- Auxiliary tightening function $\theta(c) = c - h^+(s_0 - c)$ from Section 6.2. -/
@[expose]
noncomputable def thetaAux (c : ℝ) : ℝ := c - P.hPlus (P.s₀ - c)

/-- Tightened long-time tQSSA error parameter
$\varepsilon_{LT} = \frac{\eta}{1+\eta}\frac{1}{1+\kappa}
\frac{2 K_M}{K_M + \sqrt{K_M^2 + 4 e_0 K_M}}$ from Section 6.2. -/
@[expose]
noncomputable def epsLT : ℝ :=
  (P.eta / (1 + P.eta)) * (1 / (1 + P.kappa)) *
    (2 * P.KM / (P.KM + Real.sqrt (P.KM ^ 2 + 4 * P.e₀ * P.KM)))

/-- Practical tQSSA parameter $\tilde{\epsilon} = K_M / (e_0 + K_M)$ from Appendix A.5. -/
@[expose]
noncomputable def epsPrac : ℝ := P.KM / (P.e₀ + P.KM)

/-- Practical tQSSA leading-order complex approximation
$c_{\mathrm{prac}}(p) = e_0 (s_0 - p) / (e_0 + K_M + s_0 - p)$ from Appendix A.5. -/
@[expose]
noncomputable def practicalC0 (p : ℝ) : ℝ :=
  P.e₀ * (P.s₀ - p) / (P.e₀ + P.KM + P.s₀ - p)

/-! ### 2. Definitional Equalities and Basic Positivity Lemmas -/

lemma KM_def : P.KM = (P.km₁ + P.k₂) / P.k₁ := rfl
lemma KS_def : P.KS = P.km₁ / P.k₁ := rfl
lemma Vmax_def : P.Vmax = P.k₂ * P.e₀ := rfl
lemma epsSS_def : P.epsSS = P.e₀ / (P.KM + P.s₀) := rfl
lemma tC_def : P.tC = 1 / (P.k₁ * (P.s₀ + P.KM)) := rfl
lemma tD_def : P.tD = (P.KM + P.s₀) / P.Vmax := rfl
lemma epsTimescale_def : P.epsTimescale = P.tC / P.tD := rfl
lemma sigma_def : P.sigma = P.s₀ / P.KM := rfl
lemma beta_def : P.beta = 1 / (1 + P.sigma) := rfl
lemma mu_def : P.mu = 1 - P.beta := rfl
lemma kappa_def : P.kappa = P.km₁ / P.k₂ := rfl
lemma alpha_def : P.alpha = P.kappa / (1 + P.kappa) := rfl
lemma nu_def : P.nu = P.k₂ / (P.km₁ + P.k₂) := rfl
lemma nuTilde_def : P.nuTilde = P.k₂ / P.km₁ := rfl
lemma thetaExt_def : P.thetaExt = P.sigma / (P.alpha + P.sigma) := rfl
lemma eta_def : P.eta = P.e₀ / P.KM := rfl
lemma epsStar_def : P.epsStar = P.KM / P.e₀ := rfl
lemma epsSM_def : P.epsSM = P.epsStar + P.s₀ / P.e₀ := rfl
lemma ell_def : P.ell = P.s₀ / P.e₀ := rfl
lemma michaelisMentenRate_def (s : ℝ) : P.michaelisMentenRate s = P.Vmax * s / (P.KM + s) := rfl
lemma sQSSANullcline_def (s : ℝ) : P.sQSSANullcline s = P.e₀ * s / (P.KM + s) := rfl
lemma nullclineDisc_def (p : ℝ) :
    P.nullclineDisc p = (P.e₀ + P.KM + P.s₀ - p) ^ 2 - 4 * P.e₀ * (P.s₀ - p) := rfl
lemma hMinus_def (p : ℝ) :
    P.hMinus p = ((P.e₀ + P.KM + P.s₀ - p) - Real.sqrt (P.nullclineDisc p)) / 2 := rfl
lemma hPlus_def (p : ℝ) :
    P.hPlus p = ((P.e₀ + P.KM + P.s₀ - p) + Real.sqrt (P.nullclineDisc p)) / 2 := rfl
lemma lam_def : P.lam = P.hMinus 0 := rfl
lemma c0Bar_def (pBar : ℝ) : P.c0Bar pBar = P.hMinus (P.s₀ * pBar) / P.lam := rfl
lemma tCStar_def : P.tCStar = 1 / (P.k₁ * Real.sqrt (P.nullclineDisc 0)) := rfl
lemma tP_def : P.tP = P.s₀ / (P.k₂ * P.lam) := rfl
lemma epsT_def : P.epsT = P.tCStar / P.tP := rfl
lemma zetaT_def : P.zetaT = P.k₁ * (P.e₀ - P.lam + P.KM) := rfl
lemma epsBar_def : P.epsBar = P.KM / (P.e₀ - P.lam) := rfl
lemma epsTilde_def : P.epsTilde = P.KS / (P.e₀ - P.lam) := rfl
lemma tEll_def : P.tEll = (P.s₀ - P.e₀) / (P.k₂ * P.e₀) := rfl
lemma tSlow_def : P.tSlow = 1 / P.k₂ := rfl
lemma epsD_def :
    P.epsD = (P.lam / P.s₀) * (1 / (1 + P.kappa)) * (P.epsBar / (1 + P.epsBar)) := rfl
lemma epsL_def :
    P.epsL = (P.eta / (1 + P.eta)) * (1 / (1 + P.kappa)) * (P.epsBar / (1 + P.epsBar)) := rfl
lemma thetaAux_def (c : ℝ) : P.thetaAux c = c - P.hPlus (P.s₀ - c) := rfl
lemma epsLT_def :
    P.epsLT = (P.eta / (1 + P.eta)) * (1 / (1 + P.kappa)) *
      (2 * P.KM / (P.KM + Real.sqrt (P.KM ^ 2 + 4 * P.e₀ * P.KM))) := rfl
lemma epsPrac_def : P.epsPrac = P.KM / (P.e₀ + P.KM) := rfl
lemma practicalC0_def (p : ℝ) :
    P.practicalC0 p = P.e₀ * (P.s₀ - p) / (P.e₀ + P.KM + P.s₀ - p) := rfl

@[simp] theorem hMinus_zero : P.hMinus 0 = P.lam := rfl

/-- Strict positivity $k_{-1} + k_2 > 0$. -/
theorem km₁_add_k₂_pos : 0 < P.km₁ + P.k₂ := add_pos_of_nonneg_of_pos P.km₁_nonneg P.k₂_pos

/-- Strict positivity $K_M > 0$. -/
theorem KM_pos : 0 < P.KM := div_pos P.km₁_add_k₂_pos P.k₁_pos

/-- Nonnegativity $K_S \ge 0$, with $K_S \le K_M$. -/
theorem KS_nonneg : 0 ≤ P.KS := div_nonneg P.km₁_nonneg P.k₁_pos.le

theorem KS_le_KM : P.KS ≤ P.KM := by
  rw [KS_def, KM_def]
  exact div_le_div_of_nonneg_right (by linarith [P.k₂_pos]) P.k₁_pos.le

theorem k₁_mul_KM : P.k₁ * P.KM = P.km₁ + P.k₂ := mul_div_cancel₀ _ P.k₁_pos.ne'
theorem k₁_mul_KS : P.k₁ * P.KS = P.km₁ := mul_div_cancel₀ _ P.k₁_pos.ne'

theorem Vmax_pos : 0 < P.Vmax := mul_pos P.k₂_pos P.e₀_pos
theorem KM_add_s₀_pos : 0 < P.KM + P.s₀ := add_pos P.KM_pos P.s₀_pos
theorem e₀_add_KM_pos : 0 < P.e₀ + P.KM := add_pos P.e₀_pos P.KM_pos
theorem epsSS_pos : 0 < P.epsSS := div_pos P.e₀_pos P.KM_add_s₀_pos
theorem tC_pos : 0 < P.tC := one_div_pos.mpr (mul_pos P.k₁_pos (add_pos P.s₀_pos P.KM_pos))
theorem tD_pos : 0 < P.tD := div_pos P.KM_add_s₀_pos P.Vmax_pos
theorem sigma_pos : 0 < P.sigma := div_pos P.s₀_pos P.KM_pos
theorem eta_pos : 0 < P.eta := div_pos P.e₀_pos P.KM_pos
theorem epsStar_pos : 0 < P.epsStar := div_pos P.KM_pos P.e₀_pos
theorem kappa_nonneg : 0 ≤ P.kappa := div_nonneg P.km₁_nonneg P.k₂_pos.le
theorem nu_pos : 0 < P.nu := div_pos P.k₂_pos P.km₁_add_k₂_pos

theorem nu_le_one : P.nu ≤ 1 := by
  rw [nu_def, div_le_one P.km₁_add_k₂_pos]
  linarith [P.km₁_nonneg]

/-- Exact dimensionless algebraic identities: $\beta = K_M/(K_M+s_0)$, $\mu = s_0/(K_M+s_0)$,
$\nu = 1/(1+\kappa)$, $\alpha + \nu = 1$, and $\varepsilon_{SM} = 1/\varepsilon_{SS}$. -/
theorem beta_eq_div : P.beta = P.KM / (P.KM + P.s₀) := by
  have hKM := P.KM_pos.ne'
  have hsum := P.KM_add_s₀_pos.ne'
  rw [beta_def, sigma_def]
  field_simp

theorem mu_eq_div : P.mu = P.s₀ / (P.KM + P.s₀) := by
  rw [mu_def, beta_eq_div]
  have hsum := P.KM_add_s₀_pos.ne'
  field_simp
  ring

theorem beta_pos : 0 < P.beta := P.beta_eq_div ▸ div_pos P.KM_pos P.KM_add_s₀_pos
theorem mu_pos : 0 < P.mu := P.mu_eq_div ▸ div_pos P.s₀_pos P.KM_add_s₀_pos
theorem mu_lt_one : P.mu < 1 := by
  rw [mu_def]
  linarith [P.beta_pos]

theorem nu_eq_one_div_one_add_kappa : P.nu = 1 / (1 + P.kappa) := by
  have hk2 := P.k₂_pos.ne'
  have hsum := P.km₁_add_k₂_pos.ne'
  have h1 : 1 + P.km₁ / P.k₂ ≠ 0 := by linarith [div_nonneg P.km₁_nonneg P.k₂_pos.le]
  rw [nu_def, kappa_def, div_eq_div_iff hsum h1]
  field_simp [hk2]
  ring

theorem alpha_eq_div : P.alpha = P.km₁ / (P.km₁ + P.k₂) := by
  have hk2 := P.k₂_pos.ne'
  have hsum := P.km₁_add_k₂_pos.ne'
  have h1 : 1 + P.km₁ / P.k₂ ≠ 0 := by linarith [div_nonneg P.km₁_nonneg P.k₂_pos.le]
  rw [alpha_def, kappa_def, div_eq_div_iff h1 hsum]
  field_simp [hk2]
  ring

theorem alpha_add_nu : P.alpha + P.nu = 1 := by
  rw [alpha_eq_div, nu_def]
  have hsum := P.km₁_add_k₂_pos.ne'
  field_simp [hsum]

theorem epsSM_eq_inv_epsSS : P.epsSM = 1 / P.epsSS := by
  have he0 := P.e₀_pos.ne'
  have hsum := P.KM_add_s₀_pos.ne'
  rw [epsSM_def, epsStar_def, epsSS_def]
  field_simp

theorem epsSS_le_eta : P.epsSS ≤ P.eta := by
  rw [epsSS_def, eta_def]
  exact div_le_div_of_nonneg_left P.e₀_pos.le P.KM_pos (by linarith [P.s₀_pos])

/-- Heuristic rQSSA timescale ratio $t_\ell / t_{\mathrm{slow}} = (s_0 - e_0) / e_0$
(Eq. (100), line 1491). -/
theorem tEll_div_tSlow : P.tEll / P.tSlow = (P.s₀ - P.e₀) / P.e₀ := by
  have hk2 := P.k₂_pos.ne'
  have he0 := P.e₀_pos.ne'
  rw [tEll_def, tSlow_def]
  field_simp

/-- Segel's timescale-separation identity and Reactant-Stationary-Assumption dominance
(Section 2.1, line 373):
$\epsilon = \frac{\varepsilon_{SS}}{(1 + k_{-1}/k_2)(1 + s_0/K_M)} \le \varepsilon_{SS}$. -/
theorem epsTimescale_eq_and_le_epsSS :
    P.epsTimescale = P.epsSS / ((1 + P.km₁ / P.k₂) * (1 + P.s₀ / P.KM)) ∧
      P.epsTimescale ≤ P.epsSS := by
  have hk1 := P.k₁_pos.ne'
  have hk2 := P.k₂_pos.ne'
  have hKM := P.KM_pos.ne'
  have hsum := P.KM_add_s₀_pos.ne'
  have hsum' : P.s₀ + P.KM ≠ 0 := (add_pos P.s₀_pos P.KM_pos).ne'
  have h1 : 1 ≤ 1 + P.km₁ / P.k₂ := by linarith [div_nonneg P.km₁_nonneg P.k₂_pos.le]
  have h2 : 1 ≤ 1 + P.s₀ / P.KM := by linarith [div_pos P.s₀_pos P.KM_pos]
  have heq : P.epsTimescale = P.epsSS / ((1 + P.km₁ / P.k₂) * (1 + P.s₀ / P.KM)) := by
    rw [epsTimescale_def, tC_def, tD_def, Vmax_def, epsSS_def]
    have hk1KM := P.k₁_mul_KM
    have hfac1 : 1 + P.km₁ / P.k₂ = (P.k₁ * P.KM) / P.k₂ := by
      rw [hk1KM]; field_simp [hk2]; ring
    have hfac2 : 1 + P.s₀ / P.KM = (P.KM + P.s₀) / P.KM := by field_simp [hKM]
    rw [hfac1, hfac2]
    field_simp [hk1, hk2, hKM, hsum, hsum', P.e₀_pos.ne']
    ring
  exact ⟨heq, heq ▸ div_le_self P.epsSS_pos.le (one_le_mul_of_one_le_of_one_le h1 h2)⟩

/-- Maximum initial substrate depletion rate $\max |\dot{s}| \cdot t_C = k_1 e_0 s_0 t_C =
\varepsilon_{SS} s_0$ (Eq. (11), line 341). -/
theorem max_s_depletion_mul_tC : P.k₁ * P.e₀ * P.s₀ * P.tC = P.epsSS * P.s₀ := by
  have hk1 := P.k₁_pos.ne'
  have hsum := P.KM_add_s₀_pos.ne'
  have hsum' : P.s₀ + P.KM ≠ 0 := (add_pos P.s₀_pos P.KM_pos).ne'
  rw [tC_def, epsSS_def]
  field_simp [hk1, hsum, hsum']
  ring

/-- Segel slow-timescale derivation $s_0 / v(s_0) = t_{\mathcal{D}}$ (Eq. (14), line 365). -/
theorem s₀_div_michaelisMentenRate_s₀ : P.s₀ / P.michaelisMentenRate P.s₀ = P.tD := by
  have hs0 := P.s₀_pos.ne'
  have hV := P.Vmax_pos.ne'
  have hsum := P.KM_add_s₀_pos.ne'
  rw [michaelisMentenRate_def, tD_def]
  field_simp

/-! ### 3. Nullcline Discriminant, Physical Bounds on $h^\mp(p)$ and $\lambda$, and Calculus -/

/-- Sum-of-squares identity $\Delta(p) = (e_0 - (s_0 - p) - K_M)^2 + 4 e_0 K_M$. -/
theorem nullclineDisc_eq_sq_add_four_e₀_KM (p : ℝ) :
    P.nullclineDisc p = (P.e₀ - (P.s₀ - p) - P.KM) ^ 2 + 4 * P.e₀ * P.KM := by
  rw [nullclineDisc_def]
  ring

/-- Unconditional strict positivity $\Delta(p) > 0$ for every $p \in \mathbb{R}$, since
$\Delta(p) = (e_0 - (s_0 - p) - K_M)^2 + 4 e_0 K_M \ge 4 e_0 K_M > 0$. -/
theorem nullclineDisc_pos (p : ℝ) : 0 < P.nullclineDisc p := by
  rw [nullclineDisc_eq_sq_add_four_e₀_KM]
  have h4 : 0 < 4 * P.e₀ * P.KM := by positivity [P.e₀_pos, P.KM_pos]
  linarith [sq_nonneg (P.e₀ - (P.s₀ - p) - P.KM)]

/-- Vieta sum and product identities for $h^-(p)$ and $h^+(p)$, and quadratic factorization
$k_1(e_0 - c)(s_0 - c - p) - k_1 K_M c = k_1 (c - h^-(p))(c - h^+(p))$ (line 1609). -/
theorem hMinus_add_hPlus (p : ℝ) : P.hMinus p + P.hPlus p = P.e₀ + P.KM + P.s₀ - p := by
  rw [hMinus_def, hPlus_def]
  ring

theorem hMinus_mul_hPlus (p : ℝ) : P.hMinus p * P.hPlus p = P.e₀ * (P.s₀ - p) := by
  rw [hMinus_def, hPlus_def]
  have hsq : Real.sqrt (P.nullclineDisc p) ^ 2 = P.nullclineDisc p :=
    Real.sq_sqrt (P.nullclineDisc_pos p).le
  calc ((P.e₀ + P.KM + P.s₀ - p - Real.sqrt (P.nullclineDisc p)) / 2) *
        ((P.e₀ + P.KM + P.s₀ - p + Real.sqrt (P.nullclineDisc p)) / 2)
      = ((P.e₀ + P.KM + P.s₀ - p) ^ 2 - Real.sqrt (P.nullclineDisc p) ^ 2) / 4 := by ring
    _ = ((P.e₀ + P.KM + P.s₀ - p) ^ 2 - P.nullclineDisc p) / 4 := by rw [hsq]
    _ = P.e₀ * (P.s₀ - p) := by rw [nullclineDisc_def]; ring

theorem cQuad_eq_factored (p c : ℝ) :
    P.k₁ * (P.e₀ - c) * (P.s₀ - c - p) - P.k₁ * P.KM * c =
      P.k₁ * (c - P.hMinus p) * (c - P.hPlus p) := by
  have hsum := P.hMinus_add_hPlus p
  have hprod := P.hMinus_mul_hPlus p
  calc P.k₁ * (P.e₀ - c) * (P.s₀ - c - p) - P.k₁ * P.KM * c
      = P.k₁ * (c ^ 2 - (P.e₀ + P.KM + P.s₀ - p) * c + P.e₀ * (P.s₀ - p)) := by ring
    _ = P.k₁ * (c ^ 2 - (P.hMinus p + P.hPlus p) * c + P.hMinus p * P.hPlus p) := by
          rw [hsum, hprod]
    _ = P.k₁ * (c - P.hMinus p) * (c - P.hPlus p) := by ring

/-- At $p = s_0$, $h^-(s_0) = 0$ and $h^+(s_0) = e_0 + K_M$. -/
@[simp]
theorem hMinus_s₀ : P.hMinus P.s₀ = 0 := by
  have hdisc : P.nullclineDisc P.s₀ = (P.e₀ + P.KM) ^ 2 := by rw [nullclineDisc_def]; ring
  rw [hMinus_def, hdisc, Real.sqrt_sq P.e₀_add_KM_pos.le]
  ring

@[simp]
theorem hPlus_s₀ : P.hPlus P.s₀ = P.e₀ + P.KM := by
  have h := P.hMinus_add_hPlus P.s₀
  rw [P.hMinus_s₀, zero_add] at h
  linarith

/-- Strict bounds on $h^-(p)$ and $h^+(p)$ for $p \in [0, s_0]$:
$0 \le h^-(p) < e_0$, $h^-(p) \le s_0 - p$, and $e_0 + K_M \le h^+(p)$. -/
theorem hMinus_nonneg_of_le_s₀ {p : ℝ} (hp : p ≤ P.s₀) : 0 ≤ P.hMinus p := by
  have hpos : 0 < P.e₀ + P.KM + P.s₀ - p := by linarith [P.e₀_pos, P.KM_pos]
  have hle : Real.sqrt (P.nullclineDisc p) ≤ P.e₀ + P.KM + P.s₀ - p := by
    rw [← Real.sqrt_sq hpos.le]
    refine Real.sqrt_le_sqrt ?_
    rw [nullclineDisc_def]
    nlinarith [P.e₀_pos]
  rw [hMinus_def]
  linarith

theorem hMinus_pos_of_lt_s₀ {p : ℝ} (hp : p < P.s₀) : 0 < P.hMinus p := by
  have hpos : 0 < P.e₀ + P.KM + P.s₀ - p := by linarith [P.e₀_pos, P.KM_pos]
  have hlt : Real.sqrt (P.nullclineDisc p) < P.e₀ + P.KM + P.s₀ - p := by
    rw [← Real.sqrt_sq hpos.le]
    refine Real.sqrt_lt_sqrt (P.nullclineDisc_pos p).le ?_
    rw [nullclineDisc_def]
    nlinarith [P.e₀_pos]
  rw [hMinus_def]
  linarith

/-- Unconditional upper bound $h^-(p) < e_0$ for every $p \in \mathbb{R}$. -/
theorem hMinus_lt_e₀ (p : ℝ) : P.hMinus p < P.e₀ := by
  have hgt : P.KM + (P.s₀ - p) - P.e₀ < Real.sqrt (P.nullclineDisc p) := by
    rcases le_or_gt 0 (P.KM + (P.s₀ - p) - P.e₀) with hnn | hneg
    · rw [← Real.sqrt_sq hnn]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      rw [nullclineDisc_def]
      have h4 : 0 < 4 * P.e₀ * P.KM := by positivity [P.e₀_pos, P.KM_pos]
      have hid : (P.e₀ + P.KM + P.s₀ - p) ^ 2 - 4 * P.e₀ * (P.s₀ - p) -
          (P.KM + (P.s₀ - p) - P.e₀) ^ 2 = 4 * P.e₀ * P.KM := by ring
      linarith
    · exact hneg.trans_le (Real.sqrt_nonneg _)
  rw [hMinus_def]
  linarith

theorem hMinus_le_s₀_sub {p : ℝ} (hp : p ≤ P.s₀) : P.hMinus p ≤ P.s₀ - p := by
  have hge : P.e₀ + P.KM - (P.s₀ - p) ≤ Real.sqrt (P.nullclineDisc p) := by
    rcases le_or_gt 0 (P.e₀ + P.KM - (P.s₀ - p)) with hnn | hneg
    · rw [← Real.sqrt_sq hnn]
      refine Real.sqrt_le_sqrt ?_
      rw [nullclineDisc_def]
      have hid : (P.e₀ + P.KM + P.s₀ - p) ^ 2 - 4 * P.e₀ * (P.s₀ - p) -
          (P.e₀ + P.KM - (P.s₀ - p)) ^ 2 = 4 * P.KM * (P.s₀ - p) := by ring
      have h4 : 0 ≤ 4 * P.KM * (P.s₀ - p) := by
        have hsp : 0 ≤ P.s₀ - p := sub_nonneg.mpr hp
        positivity [P.KM_pos]
      linarith
    · exact hneg.le.trans (Real.sqrt_nonneg _)
  rw [hMinus_def]
  linarith

theorem hMinus_lt_s₀_sub {p : ℝ} (hp : p < P.s₀) : P.hMinus p < P.s₀ - p := by
  have hgt : P.e₀ + P.KM - (P.s₀ - p) < Real.sqrt (P.nullclineDisc p) := by
    rcases le_or_gt 0 (P.e₀ + P.KM - (P.s₀ - p)) with hnn | hneg
    · rw [← Real.sqrt_sq hnn]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      rw [nullclineDisc_def]
      have hid : (P.e₀ + P.KM + P.s₀ - p) ^ 2 - 4 * P.e₀ * (P.s₀ - p) -
          (P.e₀ + P.KM - (P.s₀ - p)) ^ 2 = 4 * P.KM * (P.s₀ - p) := by ring
      have h4 : 0 < 4 * P.KM * (P.s₀ - p) := by
        have hsp : 0 < P.s₀ - p := sub_pos.mpr hp
        positivity [P.KM_pos]
      linarith
    · exact hneg.trans_le (Real.sqrt_nonneg _)
  rw [hMinus_def]
  linarith

theorem e₀_add_KM_le_hPlus {p : ℝ} (hp : p ≤ P.s₀) : P.e₀ + P.KM ≤ P.hPlus p := by
  have hsum := P.hMinus_add_hPlus p
  have hle := P.hMinus_le_s₀_sub hp
  linarith

/-- Strict complex bound $0 < \lambda < \min(e_0, s_0)$, hence $e_0 - \lambda > 0$ and
$s_0 - \lambda > 0$. -/
theorem lam_pos : 0 < P.lam := P.hMinus_pos_of_lt_s₀ P.s₀_pos
theorem lam_lt_e0 : P.lam < P.e₀ := P.hMinus_lt_e₀ 0
theorem lam_lt_s0 : P.lam < P.s₀ := by simpa using P.hMinus_lt_s₀_sub P.s₀_pos
theorem e0_sub_lam_pos : 0 < P.e₀ - P.lam := sub_pos.mpr P.lam_lt_e0
theorem s0_sub_lam_pos : 0 < P.s₀ - P.lam := sub_pos.mpr P.lam_lt_s0

theorem epsBar_pos : 0 < P.epsBar := div_pos P.KM_pos P.e0_sub_lam_pos
theorem epsTilde_nonneg : 0 ≤ P.epsTilde := div_nonneg P.KS_nonneg P.e0_sub_lam_pos.le
theorem epsTilde_le_epsBar : P.epsTilde ≤ P.epsBar :=
  div_le_div_of_nonneg_right P.KS_le_KM P.e0_sub_lam_pos.le
theorem zetaT_pos : 0 < P.zetaT :=
  mul_pos P.k₁_pos (add_pos P.e0_sub_lam_pos P.KM_pos)
theorem tCStar_pos : 0 < P.tCStar :=
  one_div_pos.mpr (mul_pos P.k₁_pos (Real.sqrt_pos.mpr (P.nullclineDisc_pos 0)))
theorem tP_pos : 0 < P.tP := div_pos P.s₀_pos (mul_pos P.k₂_pos P.lam_pos)
theorem epsT_pos : 0 < P.epsT := div_pos P.tCStar_pos P.tP_pos

/-- First and second derivatives of $h^-(p)$, strict concavity $h^{-\prime\prime}(p) < 0$
(line 1933), and sharp slope bound $\max_{p \in [0, s_0]} |h^{-\prime}(p)| = -h^{-\prime}(s_0) =
e_0 / (K_M + e_0)$ (line 1937). -/
theorem hasDerivAt_nullclineDisc (p : ℝ) :
    HasDerivAt P.nullclineDisc (-2 * (P.e₀ + P.KM + P.s₀ - p) + 4 * P.e₀) p := by
  have h1 : HasDerivAt (fun q : ℝ ↦ P.e₀ + P.KM + P.s₀ - q) (-1) p := by
    simpa using (hasDerivAt_const p (P.e₀ + P.KM + P.s₀)).fun_sub (hasDerivAt_id p)
  have h2 : HasDerivAt (fun q : ℝ ↦ (P.e₀ + P.KM + P.s₀ - q) ^ 2)
      (2 * (P.e₀ + P.KM + P.s₀ - p) * (-1)) p := by
    simpa [Function.comp_def] using (hasDerivAt_pow 2 (P.e₀ + P.KM + P.s₀ - p)).scomp p h1
  have h3 : HasDerivAt (fun q : ℝ ↦ 4 * P.e₀ * (P.s₀ - q)) (-4 * P.e₀) p := by
    have hs : HasDerivAt (fun q : ℝ ↦ P.s₀ - q) (-1) p := by
      simpa using (hasDerivAt_const p P.s₀).fun_sub (hasDerivAt_id p)
    simpa [mul_neg] using hs.const_mul (4 * P.e₀)
  exact (h2.fun_sub h3).congr_deriv (by ring)

theorem hasDerivAt_hMinus (p : ℝ) :
    HasDerivAt P.hMinus
      ((-1 - (-2 * (P.e₀ + P.KM + P.s₀ - p) + 4 * P.e₀) /
        (2 * Real.sqrt (P.nullclineDisc p))) / 2) p := by
  have hsqrt := (P.hasDerivAt_nullclineDisc p).sqrt (P.nullclineDisc_pos p).ne'
  have hlin : HasDerivAt (fun q : ℝ ↦ P.e₀ + P.KM + P.s₀ - q) (-1) p := by
    simpa using (hasDerivAt_const p (P.e₀ + P.KM + P.s₀)).fun_sub (hasDerivAt_id p)
  exact ((hlin.fun_sub hsqrt).div_const 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

theorem deriv_hMinus_eq (p : ℝ) :
    deriv P.hMinus p =
      ((P.KM + P.s₀ - p - P.e₀) / Real.sqrt (P.nullclineDisc p) - 1) / 2 := by
  rw [(P.hasDerivAt_hMinus p).deriv]
  have hs : Real.sqrt (P.nullclineDisc p) ≠ 0 := (Real.sqrt_pos.mpr (P.nullclineDisc_pos p)).ne'
  field_simp
  ring

theorem deriv_hMinus_s₀ : deriv P.hMinus P.s₀ = -P.e₀ / (P.KM + P.e₀) := by
  have hdisc : P.nullclineDisc P.s₀ = (P.e₀ + P.KM) ^ 2 := by rw [nullclineDisc_def]; ring
  rw [P.deriv_hMinus_eq P.s₀, hdisc, Real.sqrt_sq P.e₀_add_KM_pos.le]
  have heKM : P.e₀ + P.KM ≠ 0 := P.e₀_add_KM_pos.ne'
  have heKM' : P.KM + P.e₀ ≠ 0 := (add_pos P.KM_pos P.e₀_pos).ne'
  field_simp
  ring

/-- Second derivative identity $\frac{\mathrm{d}^2 h^-}{\mathrm{d}p^2}(p) =
-\frac{2 e_0 K_M}{\Delta(p)^{3/2}} < 0$ (Appendix A.4, line 1933). -/
theorem hasDerivAt_deriv_hMinus (p : ℝ) :
    HasDerivAt (deriv P.hMinus)
      (-(2 * P.e₀ * P.KM) / (Real.sqrt (P.nullclineDisc p)) ^ 3) p := by
  have heq : deriv P.hMinus = fun q ↦
      ((P.KM + P.s₀ - q - P.e₀) / Real.sqrt (P.nullclineDisc q) - 1) / 2 :=
    funext P.deriv_hMinus_eq
  rw [heq]
  have hd_pos := P.nullclineDisc_pos p
  have hs_pos : 0 < Real.sqrt (P.nullclineDisc p) := Real.sqrt_pos.mpr hd_pos
  have hnum : HasDerivAt (fun q : ℝ ↦ P.KM + P.s₀ - q - P.e₀) (-1) p := by
    have h1 : HasDerivAt (fun q : ℝ ↦ P.KM + P.s₀ - q) (-1) p := by
      simpa using (hasDerivAt_const p (P.KM + P.s₀)).fun_sub (hasDerivAt_id p)
    simpa using h1.sub_const P.e₀
  have hden := (P.hasDerivAt_nullclineDisc p).sqrt hd_pos.ne'
  have hquot := hnum.div hden hs_pos.ne'
  have hfull := (hquot.sub_const 1).div_const 2
  refine hfull.congr_deriv ?_
  have hsq : Real.sqrt (P.nullclineDisc p) ^ 2 = P.nullclineDisc p := Real.sq_sqrt hd_pos.le
  have hs_ne : Real.sqrt (P.nullclineDisc p) ≠ 0 := hs_pos.ne'
  field_simp [hs_ne]
  rw [hsq, nullclineDisc_def]
  ring

theorem deriv2_hMinus_neg (p : ℝ) : deriv (deriv P.hMinus) p < 0 := by
  rw [(P.hasDerivAt_deriv_hMinus p).deriv]
  have hs_pos : 0 < Real.sqrt (P.nullclineDisc p) := Real.sqrt_pos.mpr (P.nullclineDisc_pos p)
  exact div_neg_of_neg_of_pos (by nlinarith [P.e₀_pos, P.KM_pos]) (pow_pos hs_pos 3)

/-- Monotone decrease of $h^{-\prime}(p)$, strict negativity $h^{-\prime}(p) < 0$, and sharp bound
$|h^{-\prime}(p)| \le -h^{-\prime}(s_0) = e_0 / (K_M + e_0)$ for all $p \le s_0$ (line 1937). -/
theorem deriv_hMinus_neg (p : ℝ) : deriv P.hMinus p < 0 := by
  rw [P.deriv_hMinus_eq p]
  have hs_pos : 0 < Real.sqrt (P.nullclineDisc p) := Real.sqrt_pos.mpr (P.nullclineDisc_pos p)
  have hlt : P.KM + P.s₀ - p - P.e₀ < Real.sqrt (P.nullclineDisc p) := by
    rcases le_or_gt 0 (P.KM + P.s₀ - p - P.e₀) with hnn | hneg
    · rw [← Real.sqrt_sq hnn]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      rw [nullclineDisc_def]
      have hid : (P.e₀ + P.KM + P.s₀ - p) ^ 2 - 4 * P.e₀ * (P.s₀ - p) -
          (P.KM + P.s₀ - p - P.e₀) ^ 2 = 4 * P.e₀ * P.KM := by ring
      have h4 : 0 < 4 * P.e₀ * P.KM := by positivity [P.e₀_pos, P.KM_pos]
      linarith
    · exact hneg.trans_le hs_pos.le
  have hdiv : (P.KM + P.s₀ - p - P.e₀) / Real.sqrt (P.nullclineDisc p) < 1 :=
    (div_lt_one hs_pos).mpr hlt
  linarith

theorem strictAnti_deriv_hMinus : StrictAnti (deriv P.hMinus) :=
  strictAnti_of_deriv_neg P.deriv2_hMinus_neg

theorem abs_deriv_hMinus_le_of_le_s₀ {p : ℝ} (hp : p ≤ P.s₀) :
    |deriv P.hMinus p| ≤ P.e₀ / (P.KM + P.e₀) := by
  have hneg := P.deriv_hMinus_neg p
  have hanti : deriv P.hMinus P.s₀ ≤ deriv P.hMinus p := P.strictAnti_deriv_hMinus.antitone hp
  have hs₀_eq : -deriv P.hMinus P.s₀ = P.e₀ / (P.KM + P.e₀) := by
    rw [P.deriv_hMinus_s₀]
    ring
  rw [abs_of_neg hneg, ← hs₀_eq]
  linarith

/-- Antitonicity of $h^-(p)$: $h^-(p) \le h^-(0) = \lambda$ for all $p \ge 0$. -/
theorem strictAnti_hMinus : StrictAnti P.hMinus :=
  strictAnti_of_deriv_neg P.deriv_hMinus_neg

theorem hMinus_le_lam_of_nonneg {p : ℝ} (hp : 0 ≤ p) : P.hMinus p ≤ P.lam :=
  P.strictAnti_hMinus.antitone hp

/-! ### 4. Small-Parameter Hierarchy and Section 6.2 Tightening Identities -/

/-- Tzafriri fast-timescale identity $t_C^* = \frac{1}{k_1(K_M + e_0 - \lambda + s_0 - \lambda)}$
(Eq. (124), line 1646). -/
theorem sqrt_nullclineDisc_zero :
    Real.sqrt (P.nullclineDisc 0) = P.KM + P.e₀ - P.lam + P.s₀ - P.lam := by
  have hlam : P.lam = ((P.e₀ + P.KM + P.s₀) - Real.sqrt (P.nullclineDisc 0)) / 2 := by
    simp [lam_def, hMinus_def]
  linarith

theorem tCStar_eq_sum_sub_lam :
    P.tCStar = 1 / (P.k₁ * (P.KM + P.e₀ - P.lam + P.s₀ - P.lam)) := by
  rw [tCStar_def, P.sqrt_nullclineDisc_zero]

/-- Dimensionless algebraic bridges for $\varepsilon_D$ and $\varepsilon_L$:
$\frac{\underline{\varepsilon}}{1 + \underline{\varepsilon}} = \frac{K_M}{e_0 - \lambda + K_M}$,
$\frac{\eta}{1 + \eta} = \frac{e_0}{K_M + e_0}$, and
$\frac{\lambda}{s_0} \le \frac{\eta}{1+\eta}$. -/
theorem epsBar_div_one_add_epsBar :
    P.epsBar / (1 + P.epsBar) = P.KM / (P.e₀ - P.lam + P.KM) := by
  have h1 := P.e0_sub_lam_pos.ne'
  have h2 : P.e₀ - P.lam + P.KM ≠ 0 := (add_pos P.e0_sub_lam_pos P.KM_pos).ne'
  rw [epsBar_def]
  field_simp

theorem eta_div_one_add_eta : P.eta / (1 + P.eta) = P.e₀ / (P.KM + P.e₀) := by
  have hKM := P.KM_pos.ne'
  have heKM : P.KM + P.e₀ ≠ 0 := (add_pos P.KM_pos P.e₀_pos).ne'
  rw [eta_def]
  field_simp

theorem lam_div_s0_le_eta_div_one_add_eta : P.lam / P.s₀ ≤ P.eta / (1 + P.eta) := by
  rw [P.eta_div_one_add_eta, div_le_div_iff₀ P.s₀_pos (add_pos P.KM_pos P.e₀_pos)]
  have hquad : P.k₁ * (P.e₀ - P.lam) * (P.s₀ - P.lam) - P.k₁ * P.KM * P.lam = 0 := by
    have h := P.cQuad_eq_factored 0 P.lam
    rw [sub_zero, ← P.lam_def, sub_self, mul_zero, zero_mul] at h
    exact h
  have hquad' : (P.e₀ - P.lam) * (P.s₀ - P.lam) = P.KM * P.lam := by
    have hk1 := P.k₁_pos.ne'
    apply mul_left_cancel₀ hk1
    linarith
  have hid2 : P.e₀ * P.s₀ - P.lam * (P.KM + P.e₀) =
      P.lam * (P.s₀ - P.lam) + ((P.e₀ - P.lam) * (P.s₀ - P.lam) - P.KM * P.lam) := by ring
  have hpos : 0 < P.lam * (P.s₀ - P.lam) := mul_pos P.lam_pos P.s0_sub_lam_pos
  linarith

/-- **Hierarchy inequality $\varepsilon_T \le \varepsilon_D$** (Section 6.1, line 1648, with the
dimensionally consistent rate factor $k_2$ in $t_P$). -/
theorem epsT_le_epsD : P.epsT ≤ P.epsD := by
  have hepsD : P.epsD =
      (P.lam / P.s₀) * (P.k₂ / (P.k₁ * P.KM)) * (P.KM / (P.e₀ - P.lam + P.KM)) := by
    rw [epsD_def, ← P.nu_eq_one_div_one_add_kappa, P.nu_def, ← P.k₁_mul_KM,
      P.epsBar_div_one_add_epsBar]
  have hepsT : P.epsT =
      (P.lam / P.s₀) * (P.k₂ / (P.k₁ * (P.KM + P.e₀ - P.lam + P.s₀ - P.lam))) := by
    rw [epsT_def, P.tCStar_eq_sum_sub_lam, tP_def]
    have hs0 := P.s₀_pos.ne'
    have hk2 := P.k₂_pos.ne'
    have hlam := P.lam_pos.ne'
    have hk1 := P.k₁_pos.ne'
    have hden : P.KM + P.e₀ - P.lam + P.s₀ - P.lam ≠ 0 :=
      (by linarith [P.KM_pos, P.e0_sub_lam_pos, P.s0_sub_lam_pos])
    field_simp
  rw [hepsT, hepsD]
  have hfac : (P.lam / P.s₀) * (P.k₂ / (P.k₁ * P.KM)) * (P.KM / (P.e₀ - P.lam + P.KM)) =
      (P.lam / P.s₀) * (P.k₂ / (P.k₁ * (P.e₀ - P.lam + P.KM))) := by
    have hKM := P.KM_pos.ne'
    have hk1 := P.k₁_pos.ne'
    have hden : P.e₀ - P.lam + P.KM ≠ 0 := (add_pos P.e0_sub_lam_pos P.KM_pos).ne'
    field_simp
  rw [hfac]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg P.lam_pos.le P.s₀_pos.le)
  refine div_le_div_of_nonneg_left P.k₂_pos.le
    (mul_pos P.k₁_pos (add_pos P.e0_sub_lam_pos P.KM_pos)) ?_
  exact mul_le_mul_of_nonneg_left (by linarith [P.s0_sub_lam_pos]) P.k₁_pos.le

/-- **Hierarchy inequality $\varepsilon_D \le \varepsilon_L$** (Section 6.1, line 1648, &
Appendix A.4, line 1984). -/
theorem epsD_le_epsL : P.epsD ≤ P.epsL := by
  rw [epsD_def, epsL_def]
  have h1 : 0 ≤ 1 / (1 + P.kappa) := by positivity [P.kappa_nonneg]
  have h2 : 0 ≤ P.epsBar / (1 + P.epsBar) := by positivity [P.epsBar_pos]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right P.lam_div_s0_le_eta_div_one_add_eta h1) h2

/-- **Hierarchy inequalities $\varepsilon_L \le \eta$ and
$\varepsilon_L \le \underline{\varepsilon}$** (Section 6.1 & Appendix A.4). -/
theorem epsL_le_eta : P.epsL ≤ P.eta := by
  rw [epsL_def]
  have heta : P.eta / (1 + P.eta) ≤ P.eta :=
    div_le_self P.eta_pos.le (by linarith [P.eta_pos])
  have hkap : 1 / (1 + P.kappa) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [P.kappa_nonneg]) (by positivity [P.kappa_nonneg])
  have heps : P.epsBar / (1 + P.epsBar) ≤ 1 :=
    (div_le_one (by linarith [P.epsBar_pos])).mpr (by linarith)
  have hprod1 : (1 / (1 + P.kappa)) * (P.epsBar / (1 + P.epsBar)) ≤ 1 := by
    simpa using mul_le_mul hkap heps (by positivity [P.epsBar_pos]) zero_le_one
  calc (P.eta / (1 + P.eta)) * (1 / (1 + P.kappa)) * (P.epsBar / (1 + P.epsBar))
      = (P.eta / (1 + P.eta)) * ((1 / (1 + P.kappa)) * (P.epsBar / (1 + P.epsBar))) := by ring
    _ ≤ (P.eta / (1 + P.eta)) * 1 :=
          mul_le_mul_of_nonneg_left hprod1 (by positivity [P.eta_pos])
    _ = P.eta / (1 + P.eta) := mul_one _
    _ ≤ P.eta := heta

theorem epsL_le_epsBar : P.epsL ≤ P.epsBar := by
  rw [epsL_def]
  have heta : P.eta / (1 + P.eta) ≤ 1 :=
    (div_le_one (by linarith [P.eta_pos])).mpr (by linarith)
  have hkap : 1 / (1 + P.kappa) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [P.kappa_nonneg]) (by positivity [P.kappa_nonneg])
  have heps : P.epsBar / (1 + P.epsBar) ≤ P.epsBar :=
    div_le_self P.epsBar_pos.le (by linarith [P.epsBar_pos])
  have hprod : (P.eta / (1 + P.eta)) * (1 / (1 + P.kappa)) ≤ 1 := by
    simpa using mul_le_mul heta hkap (by positivity [P.kappa_nonneg]) zero_le_one
  calc (P.eta / (1 + P.eta)) * (1 / (1 + P.kappa)) * (P.epsBar / (1 + P.epsBar))
      ≤ 1 * (P.epsBar / (1 + P.epsBar)) :=
          mul_le_mul_of_nonneg_right hprod (by positivity [P.epsBar_pos])
    _ = P.epsBar / (1 + P.epsBar) := one_mul _
    _ ≤ P.epsBar := heps

/-- Section 6.2 tightening formulas (lines 1672–1692): explicit formula for $\theta(c) =
c - h^+(s_0 - c)$, strict monotonicity $\theta(c_1) \le \theta(c_2)$ for $c_1 \le c_2$, negativity
$\theta(e_0) = -\frac{1}{2}(K_M + \sqrt{4 e_0 K_M + K_M^2}) < 0$, and overlap identity
$\frac{K_M}{e_0 - \lambda + K_M} = \frac{K_M}{|\theta(e_0)|}$ when $e_0 = s_0$. -/
theorem thetaAux_eq (c : ℝ) :
    P.thetaAux c =
      (c - (P.e₀ + P.KM + Real.sqrt ((P.e₀ + P.KM + c) ^ 2 - 4 * P.e₀ * c))) / 2 := by
  rw [thetaAux_def, hPlus_def, nullclineDisc_def]
  have hid1 : P.e₀ + P.KM + P.s₀ - (P.s₀ - c) = P.e₀ + P.KM + c := by ring
  have hid2 : P.s₀ - (P.s₀ - c) = c := by ring
  rw [hid1, hid2]
  ring

theorem thetaAux_e0 :
    P.thetaAux P.e₀ = -(P.KM + Real.sqrt (4 * P.e₀ * P.KM + P.KM ^ 2)) / 2 := by
  rw [P.thetaAux_eq P.e₀]
  have hid : (P.e₀ + P.KM + P.e₀) ^ 2 - 4 * P.e₀ * P.e₀ = 4 * P.e₀ * P.KM + P.KM ^ 2 := by ring
  rw [hid]
  ring

theorem thetaAux_e0_neg : P.thetaAux P.e₀ < 0 := by
  rw [P.thetaAux_e0]
  have hpos : 0 < P.KM + Real.sqrt (4 * P.e₀ * P.KM + P.KM ^ 2) :=
    add_pos_of_pos_of_nonneg P.KM_pos (Real.sqrt_nonneg _)
  linarith

theorem hasDerivAt_thetaAux (c : ℝ) :
    HasDerivAt P.thetaAux
      ((1 - (P.e₀ + P.KM + c - 2 * P.e₀) /
        Real.sqrt ((P.e₀ + P.KM + c) ^ 2 - 4 * P.e₀ * c)) / 2) c := by
  have heq : P.thetaAux = fun x ↦
      (x - (P.e₀ + P.KM + Real.sqrt ((P.e₀ + P.KM + x) ^ 2 - 4 * P.e₀ * x))) / 2 :=
    funext P.thetaAux_eq
  rw [heq]
  have hd_eq : (P.e₀ + P.KM + c) ^ 2 - 4 * P.e₀ * c = P.nullclineDisc (P.s₀ - c) := by
    rw [nullclineDisc_def]; ring
  have hd_pos : 0 < (P.e₀ + P.KM + c) ^ 2 - 4 * P.e₀ * c := hd_eq ▸ P.nullclineDisc_pos (P.s₀ - c)
  have hpoly : HasDerivAt (fun x : ℝ ↦ (P.e₀ + P.KM + x) ^ 2 - 4 * P.e₀ * x)
      (2 * (P.e₀ + P.KM + c) - 4 * P.e₀) c := by
    have hlin : HasDerivAt (fun x : ℝ ↦ P.e₀ + P.KM + x) 1 c := by
      simpa using (hasDerivAt_id c).const_add (P.e₀ + P.KM)
    have h1 : HasDerivAt (fun x : ℝ ↦ (P.e₀ + P.KM + x) ^ 2) (2 * (P.e₀ + P.KM + c)) c := by
      simpa [Function.comp_def] using (hasDerivAt_pow 2 (P.e₀ + P.KM + c)).scomp c hlin
    have h2 : HasDerivAt (fun x : ℝ ↦ 4 * P.e₀ * x) (4 * P.e₀) c := by
      simpa using (hasDerivAt_id c).const_mul (4 * P.e₀)
    exact h1.fun_sub h2
  have hsqrt := hpoly.sqrt hd_pos.ne'
  have hfull := ((hasDerivAt_id c).fun_sub (hsqrt.const_add (P.e₀ + P.KM))).div_const 2
  refine hfull.congr_deriv ?_
  have hs_ne : Real.sqrt ((P.e₀ + P.KM + c) ^ 2 - 4 * P.e₀ * c) ≠ 0 :=
    (Real.sqrt_pos.mpr hd_pos).ne'
  field_simp [hs_ne]
  ring

theorem deriv_thetaAux_pos (c : ℝ) : 0 < deriv P.thetaAux c := by
  rw [(P.hasDerivAt_thetaAux c).deriv]
  have hd_eq : (P.e₀ + P.KM + c) ^ 2 - 4 * P.e₀ * c = (c + P.KM - P.e₀) ^ 2 + 4 * P.e₀ * P.KM := by
    ring
  have hd_pos : 0 < (P.e₀ + P.KM + c) ^ 2 - 4 * P.e₀ * c := by
    rw [hd_eq]
    have h4 : 0 < 4 * P.e₀ * P.KM := by positivity [P.e₀_pos, P.KM_pos]
    linarith [sq_nonneg (c + P.KM - P.e₀)]
  have hs_pos : 0 < Real.sqrt ((P.e₀ + P.KM + c) ^ 2 - 4 * P.e₀ * c) := Real.sqrt_pos.mpr hd_pos
  have hlt : P.e₀ + P.KM + c - 2 * P.e₀ < Real.sqrt ((P.e₀ + P.KM + c) ^ 2 - 4 * P.e₀ * c) := by
    rcases le_or_gt 0 (P.e₀ + P.KM + c - 2 * P.e₀) with hnn | hneg
    · rw [← Real.sqrt_sq hnn]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      rw [hd_eq]
      have h4 : 0 < 4 * P.e₀ * P.KM := by positivity [P.e₀_pos, P.KM_pos]
      have hid : (c + P.KM - P.e₀) ^ 2 - (P.e₀ + P.KM + c - 2 * P.e₀) ^ 2 = 0 := by ring
      linarith
    · exact hneg.trans_le hs_pos.le
  have hdiv : (P.e₀ + P.KM + c - 2 * P.e₀) /
      Real.sqrt ((P.e₀ + P.KM + c) ^ 2 - 4 * P.e₀ * c) < 1 := (div_lt_one hs_pos).mpr hlt
  linarith

theorem strictMono_thetaAux : StrictMono P.thetaAux :=
  strictMono_of_deriv_pos P.deriv_thetaAux_pos

theorem thetaAux_le_thetaAux_e0 {c : ℝ} (hc : c ≤ P.e₀) : P.thetaAux c ≤ P.thetaAux P.e₀ :=
  P.strictMono_thetaAux.monotone hc

/-- Overlap identity at $e_0 = s_0$ (Section 6.2, line 1692):
$\frac{K_M}{e_0 - \lambda + K_M} = \frac{K_M}{-\theta(e_0)} = \frac{K_M}{|\theta(e_0)|}$, and hence
$\varepsilon_L = \varepsilon_{LT}$. -/
theorem overlap_identity_of_e0_eq_s0 (heq : P.e₀ = P.s₀) :
    P.KM / (P.e₀ - P.lam + P.KM) = P.KM / (-P.thetaAux P.e₀) ∧
      P.KM / (-P.thetaAux P.e₀) = P.KM / |P.thetaAux P.e₀| ∧
      P.epsL = P.epsLT := by
  have hdisc0 : P.nullclineDisc 0 = 4 * P.e₀ * P.KM + P.KM ^ 2 := by
    rw [nullclineDisc_def, ← heq]
    ring
  have hdenom : P.e₀ - P.lam + P.KM = -P.thetaAux P.e₀ := by
    rw [P.lam_def, P.hMinus_def, hdisc0, P.thetaAux_e0, ← heq]
    ring
  have habs : |P.thetaAux P.e₀| = -P.thetaAux P.e₀ := abs_of_neg P.thetaAux_e0_neg
  refine ⟨by rw [hdenom], by rw [habs], ?_⟩
  rw [epsL_def, epsLT_def, P.epsBar_div_one_add_epsBar, hdenom, P.thetaAux_e0]
  have hid : 4 * P.e₀ * P.KM + P.KM ^ 2 = P.KM ^ 2 + 4 * P.e₀ * P.KM := by ring
  rw [hid]
  have hpos : P.KM + Real.sqrt (P.KM ^ 2 + 4 * P.e₀ * P.KM) ≠ 0 :=
    (add_pos_of_pos_of_nonneg P.KM_pos (Real.sqrt_nonneg _)).ne'
  field_simp [hpos]

/-- Tightened long-time inequality $\varepsilon_{LT} \le \varepsilon_L$ whenever $e_0 \le s_0$,
with strict inequality $\varepsilon_{LT} < \varepsilon_L$ whenever $e_0 < s_0$ (Section 6.2,
line 1670). -/
theorem epsLT_le_epsL_of_e0_le_s0 (hle : P.e₀ ≤ P.s₀) : P.epsLT ≤ P.epsL := by
  rw [epsLT_def, epsL_def, P.epsBar_div_one_add_epsBar]
  have hfac_nonneg : 0 ≤ (P.eta / (1 + P.eta)) * (1 / (1 + P.kappa)) :=
    mul_nonneg (by positivity [P.eta_pos]) (by positivity [P.kappa_nonneg])
  refine mul_le_mul_of_nonneg_left ?_ hfac_nonneg
  have h2_eq : 2 * P.KM / (P.KM + Real.sqrt (P.KM ^ 2 + 4 * P.e₀ * P.KM)) =
      P.KM / (-P.thetaAux P.e₀) := by
    rw [P.thetaAux_e0]
    have hid : 4 * P.e₀ * P.KM + P.KM ^ 2 = P.KM ^ 2 + 4 * P.e₀ * P.KM := by ring
    rw [hid]
    have hpos : P.KM + Real.sqrt (P.KM ^ 2 + 4 * P.e₀ * P.KM) ≠ 0 :=
      (add_pos_of_pos_of_nonneg P.KM_pos (Real.sqrt_nonneg _)).ne'
    field_simp [hpos]
  rw [h2_eq]
  refine div_le_div_of_nonneg_left P.KM_pos.le (add_pos P.e0_sub_lam_pos P.KM_pos) ?_
  rw [P.lam_def, P.hMinus_def, P.thetaAux_e0]
  have hsqrt_le : Real.sqrt (P.nullclineDisc 0) ≤
      P.s₀ - P.e₀ + Real.sqrt (4 * P.e₀ * P.KM + P.KM ^ 2) := by
    have hrhs_nn : 0 ≤ P.s₀ - P.e₀ + Real.sqrt (4 * P.e₀ * P.KM + P.KM ^ 2) :=
      add_nonneg (sub_nonneg.mpr hle) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hrhs_nn]
    refine Real.sqrt_le_sqrt ?_
    have h4pos : 0 ≤ 4 * P.e₀ * P.KM + P.KM ^ 2 := by positivity [P.e₀_pos, P.KM_pos]
    have hsq : Real.sqrt (4 * P.e₀ * P.KM + P.KM ^ 2) ^ 2 = 4 * P.e₀ * P.KM + P.KM ^ 2 :=
      Real.sq_sqrt h4pos
    have hKM_le : P.KM ≤ Real.sqrt (4 * P.e₀ * P.KM + P.KM ^ 2) := by
      have h1 := Real.sqrt_le_sqrt (by linarith [mul_pos P.e₀_pos P.KM_pos] :
        P.KM ^ 2 ≤ 4 * P.e₀ * P.KM + P.KM ^ 2)
      rwa [Real.sqrt_sq P.KM_pos.le] at h1
    have hcross : P.KM * (P.s₀ - P.e₀) ≤
        (P.s₀ - P.e₀) * Real.sqrt (4 * P.e₀ * P.KM + P.KM ^ 2) := by
      rw [mul_comm P.KM]
      exact mul_le_mul_of_nonneg_left hKM_le (sub_nonneg.mpr hle)
    rw [nullclineDisc_def]
    have hid : (P.e₀ + P.KM + P.s₀ - 0) ^ 2 - 4 * P.e₀ * (P.s₀ - 0) =
        (P.s₀ - P.e₀) ^ 2 + 2 * (P.KM * (P.s₀ - P.e₀)) + (4 * P.e₀ * P.KM + P.KM ^ 2) := by ring
    rw [hid]
    calc (P.s₀ - P.e₀) ^ 2 + 2 * (P.KM * (P.s₀ - P.e₀)) + (4 * P.e₀ * P.KM + P.KM ^ 2)
        ≤ (P.s₀ - P.e₀) ^ 2 +
            2 * ((P.s₀ - P.e₀) * Real.sqrt (4 * P.e₀ * P.KM + P.KM ^ 2)) +
            Real.sqrt (4 * P.e₀ * P.KM + P.KM ^ 2) ^ 2 := by rw [hsq]; linarith
      _ = (P.s₀ - P.e₀ + Real.sqrt (4 * P.e₀ * P.KM + P.KM ^ 2)) ^ 2 := by ring
  linarith

/-- Strict tightening $\varepsilon_{LT} < \varepsilon_L$ whenever $e_0 < s_0$ (Section 6.2,
line 1670). -/
theorem epsLT_lt_epsL_of_e0_lt_s0 (hlt : P.e₀ < P.s₀) : P.epsLT < P.epsL := by
  rw [epsLT_def, epsL_def, P.epsBar_div_one_add_epsBar]
  have hfac_pos : 0 < (P.eta / (1 + P.eta)) * (1 / (1 + P.kappa)) :=
    mul_pos (div_pos P.eta_pos (by linarith [P.eta_pos]))
      (one_div_pos.mpr (by linarith [P.kappa_nonneg]))
  refine mul_lt_mul_of_pos_left ?_ hfac_pos
  have h2_eq : 2 * P.KM / (P.KM + Real.sqrt (P.KM ^ 2 + 4 * P.e₀ * P.KM)) =
      P.KM / (-P.thetaAux P.e₀) := by
    rw [P.thetaAux_e0]
    have hid : 4 * P.e₀ * P.KM + P.KM ^ 2 = P.KM ^ 2 + 4 * P.e₀ * P.KM := by ring
    rw [hid]
    have hpos : P.KM + Real.sqrt (P.KM ^ 2 + 4 * P.e₀ * P.KM) ≠ 0 :=
      (add_pos_of_pos_of_nonneg P.KM_pos (Real.sqrt_nonneg _)).ne'
    field_simp [hpos]
  rw [h2_eq]
  refine div_lt_div_of_pos_left P.KM_pos (add_pos P.e0_sub_lam_pos P.KM_pos) ?_
  rw [P.lam_def, P.hMinus_def, P.thetaAux_e0]
  have hsqrt_lt : Real.sqrt (P.nullclineDisc 0) <
      P.s₀ - P.e₀ + Real.sqrt (4 * P.e₀ * P.KM + P.KM ^ 2) := by
    have hrhs_pos : 0 < P.s₀ - P.e₀ + Real.sqrt (4 * P.e₀ * P.KM + P.KM ^ 2) :=
      add_pos_of_pos_of_nonneg (sub_pos.mpr hlt) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hrhs_pos.le]
    refine Real.sqrt_lt_sqrt (P.nullclineDisc_pos 0).le ?_
    have h4pos : 0 ≤ 4 * P.e₀ * P.KM + P.KM ^ 2 := by positivity [P.e₀_pos, P.KM_pos]
    have hsq : Real.sqrt (4 * P.e₀ * P.KM + P.KM ^ 2) ^ 2 = 4 * P.e₀ * P.KM + P.KM ^ 2 :=
      Real.sq_sqrt h4pos
    have hKM_lt : P.KM < Real.sqrt (4 * P.e₀ * P.KM + P.KM ^ 2) := by
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [mul_pos P.e₀_pos P.KM_pos] :
        P.KM ^ 2 < 4 * P.e₀ * P.KM + P.KM ^ 2)
      rwa [Real.sqrt_sq P.KM_pos.le] at h1
    have hcross : P.KM * (P.s₀ - P.e₀) <
        (P.s₀ - P.e₀) * Real.sqrt (4 * P.e₀ * P.KM + P.KM ^ 2) := by
      rw [mul_comm P.KM]
      exact mul_lt_mul_of_pos_left hKM_lt (sub_pos.mpr hlt)
    rw [nullclineDisc_def]
    have hid : (P.e₀ + P.KM + P.s₀ - 0) ^ 2 - 4 * P.e₀ * (P.s₀ - 0) =
        (P.s₀ - P.e₀) ^ 2 + 2 * (P.KM * (P.s₀ - P.e₀)) + (4 * P.e₀ * P.KM + P.KM ^ 2) := by ring
    rw [hid]
    calc (P.s₀ - P.e₀) ^ 2 + 2 * (P.KM * (P.s₀ - P.e₀)) + (4 * P.e₀ * P.KM + P.KM ^ 2)
        < (P.s₀ - P.e₀) ^ 2 +
            2 * ((P.s₀ - P.e₀) * Real.sqrt (4 * P.e₀ * P.KM + P.KM ^ 2)) +
            Real.sqrt (4 * P.e₀ * P.KM + P.KM ^ 2) ^ 2 := by rw [hsq]; linarith
      _ = (P.s₀ - P.e₀ + Real.sqrt (4 * P.e₀ * P.KM + P.KM ^ 2)) ^ 2 := by ring
  linarith

end MMParams

/-! ### 5. Singular Limit $K_M \to 0^+$ of $\underline{\varepsilon}$ (Section 5.3, Line 1545) -/

/-- Parametric complex upper bound $\lambda(e_0, s_0, K_M)$ as a function of $K_M$. -/
@[expose]
noncomputable def lamOfKM (e₀ s₀ KM : ℝ) : ℝ :=
  ((e₀ + KM + s₀) - Real.sqrt ((e₀ + KM + s₀) ^ 2 - 4 * e₀ * s₀)) / 2

/-- Parametric reverse-QSSA small parameter $\underline{\varepsilon}(e_0, s_0, K_M) =
K_M / (e_0 - \lambda(e_0, s_0, K_M))$. -/
@[expose]
noncomputable def epsBarOfKM (e₀ s₀ KM : ℝ) : ℝ :=
  KM / (e₀ - lamOfKM e₀ s₀ KM)

theorem MMParams.lam_eq_lamOfKM (P : MMParams) : P.lam = lamOfKM P.e₀ P.s₀ P.KM := by
  simp [MMParams.lam_def, MMParams.hMinus_def, MMParams.nullclineDisc_def, lamOfKM]

theorem MMParams.epsBar_eq_epsBarOfKM (P : MMParams) : P.epsBar = epsBarOfKM P.e₀ P.s₀ P.KM := by
  rw [MMParams.epsBar_def, P.lam_eq_lamOfKM, epsBarOfKM]

/-- **Singular limit of $\underline{\varepsilon}$ for $s_0 < e_0$** (Section 5.3, line 1545):
$\lim_{K_M \to 0^+} \underline{\varepsilon}(e_0, s_0, K_M) = 0$ whenever $0 < s_0 < e_0$. -/
theorem tendsto_epsBar_nhdsGT_zero_of_lt {e₀ s₀ : ℝ} (hlt : s₀ < e₀) :
    Tendsto (epsBarOfKM e₀ s₀) (𝓝[>] 0) (𝓝 0) := by
  have hcont_lam : Continuous (lamOfKM e₀ s₀) := by
    unfold lamOfKM
    fun_prop
  have hlam0 : lamOfKM e₀ s₀ 0 = s₀ := by
    unfold lamOfKM
    have hid : (e₀ + 0 + s₀) ^ 2 - 4 * e₀ * s₀ = (e₀ - s₀) ^ 2 := by ring
    rw [hid, Real.sqrt_sq (sub_pos.mpr hlt).le]
    ring
  have hden0 : e₀ - lamOfKM e₀ s₀ 0 ≠ 0 := by rw [hlam0]; linarith
  have hcont_eps : ContinuousAt (epsBarOfKM e₀ s₀) 0 := by
    unfold epsBarOfKM
    exact continuousAt_id.div (continuousAt_const.sub hcont_lam.continuousAt) hden0
  have hval0 : epsBarOfKM e₀ s₀ 0 = 0 := by simp [epsBarOfKM]
  simpa [hval0] using hcont_eps.tendsto.mono_left nhdsWithin_le_nhds

/-- **Singular limit of $\underline{\varepsilon}$ for $s_0 > e_0$** (Section 5.3, line 1545):
$\lim_{K_M \to 0^+} \underline{\varepsilon}(e_0, s_0, K_M) = (s_0 - e_0) / e_0$ whenever
$0 < e_0 < s_0$. -/
theorem tendsto_epsBar_nhdsGT_zero_of_gt {e₀ s₀ : ℝ} (he₀ : 0 < e₀) (hgt : e₀ < s₀) :
    Tendsto (epsBarOfKM e₀ s₀) (𝓝[>] 0) (𝓝 ((s₀ - e₀) / e₀)) := by
  let f : ℝ → ℝ := fun KM ↦
    (Real.sqrt ((e₀ + KM + s₀) ^ 2 - 4 * e₀ * s₀) + (s₀ - e₀ + KM)) / (2 * e₀)
  have hf_cont : Continuous f := by
    dsimp [f]
    fun_prop
  have hf0 : f 0 = (s₀ - e₀) / e₀ := by
    dsimp [f]
    have hid : (e₀ + 0 + s₀) ^ 2 - 4 * e₀ * s₀ = (s₀ - e₀) ^ 2 := by ring
    rw [hid, Real.sqrt_sq (sub_pos.mpr hgt).le]
    have he0' := he₀.ne'
    field_simp
    ring
  have hev : epsBarOfKM e₀ s₀ =ᶠ[𝓝[>] 0] f := by
    filter_upwards [self_mem_nhdsWithin] with KM (hKM : 0 < KM)
    dsimp [epsBarOfKM, lamOfKM, f]
    set D := (e₀ + KM + s₀) ^ 2 - 4 * e₀ * s₀
    have hD_eq : D = (s₀ - e₀ + KM) ^ 2 + 4 * e₀ * KM := by dsimp [D]; ring
    have hD_pos : 0 < D := by
      rw [hD_eq]
      have h4 : 0 < 4 * e₀ * KM := by positivity
      linarith [sq_nonneg (s₀ - e₀ + KM)]
    have hsum_pos : 0 < Real.sqrt D + (s₀ - e₀ + KM) := by
      have hs : 0 < s₀ - e₀ + KM := by linarith
      linarith [Real.sqrt_pos.mpr hD_pos]
    have hdiff_pos : 0 < e₀ - (e₀ + KM + s₀ - Real.sqrt D) / 2 := by
      have hgt_sq : s₀ - e₀ + KM < Real.sqrt D := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ s₀ - e₀ + KM)]
        refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
        rw [hD_eq]
        have h4 : 0 < 4 * e₀ * KM := by positivity
        linarith
      linarith
    rw [div_eq_div_iff hdiff_pos.ne' (mul_pos two_pos he₀).ne']
    have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
    calc KM * (2 * e₀) = (D - (s₀ - e₀ + KM) ^ 2) / 2 := by rw [hD_eq]; ring
      _ = (Real.sqrt D ^ 2 - (s₀ - e₀ + KM) ^ 2) / 2 := by rw [hsq]
      _ = (Real.sqrt D + (s₀ - e₀ + KM)) * (e₀ - (e₀ + KM + s₀ - Real.sqrt D) / 2) := by ring
  exact (hf0 ▸ hf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- At criticality $e_0 = s_0$, $\underline{\varepsilon}(e_0, e_0, K_M)$ converges to $0$ at the
square-root rate $O(\sqrt{K_M})$ as $K_M \to 0^+$ (Section 6.2, line 1694):
$\lim_{K_M \to 0^+} \underline{\varepsilon}(e_0, e_0, K_M) = 0$. -/
theorem tendsto_epsBar_nhdsGT_zero_of_eq {e₀ : ℝ} (he₀ : 0 < e₀) :
    Tendsto (epsBarOfKM e₀ e₀) (𝓝[>] 0) (𝓝 0) := by
  let f : ℝ → ℝ := fun KM ↦
    (Real.sqrt ((e₀ + KM + e₀) ^ 2 - 4 * e₀ * e₀) + KM) / (2 * e₀)
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hf0 : f 0 = 0 := by
    dsimp [f]
    have hid : (e₀ + 0 + e₀) ^ 2 - 4 * e₀ * e₀ = 0 := by ring
    rw [hid, Real.sqrt_zero, add_zero, zero_div]
  have hev : epsBarOfKM e₀ e₀ =ᶠ[𝓝[>] 0] f := by
    filter_upwards [self_mem_nhdsWithin] with KM (hKM : 0 < KM)
    dsimp [epsBarOfKM, lamOfKM, f]
    set D := (e₀ + KM + e₀) ^ 2 - 4 * e₀ * e₀
    have hD_eq : D = KM ^ 2 + 4 * e₀ * KM := by dsimp [D]; ring
    have hD_pos : 0 < D := by rw [hD_eq]; positivity
    have hdiff_pos : 0 < e₀ - (e₀ + KM + e₀ - Real.sqrt D) / 2 := by
      have hgt_sq : KM < Real.sqrt D := by
        rw [← Real.sqrt_sq hKM.le]
        refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
        rw [hD_eq]
        have h4 : 0 < 4 * e₀ * KM := by positivity
        linarith
      linarith
    rw [div_eq_div_iff hdiff_pos.ne' (mul_pos two_pos he₀).ne']
    have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
    calc KM * (2 * e₀) = (D - KM ^ 2) / 2 := by rw [hD_eq]; ring
      _ = (Real.sqrt D ^ 2 - KM ^ 2) / 2 := by rw [hsq]
      _ = (Real.sqrt D + KM) * (e₀ - (e₀ + KM + e₀ - Real.sqrt D) / 2) := by ring
  exact (hf0 ▸ hf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

end Papers.arxiv_1911_03445
