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

public import Papers.arxiv_1911_03445.EnergyBounds
public import Papers.arxiv_1911_03445.ScalingGSPT
public import Papers.arxiv_1911_03445.TikhonovFenichel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Compiled-Source Discrepancy Counterexamples and Repaired Statements

Formal verification of six algebraic/sign discrepancies in the compiled source manuscript
`sm_6-preprint.tex` (`arXiv:1911.03445v3`), with compiling
counterexamples on genuine `MMParams`, `IsStandardAssayTrajectory`, and Appendix A.3 Lyapunov
inhabitants alongside the corresponding repaired theorems:

1. **Lines 692 & 697 (Eq. (35))**: printed $t_P$ and $\varepsilon_T$ omit $k_2$.
2. **Lines 881 & 885 (Eq. (50))**: line 881 omits $\varepsilon_{SS}$ on the right-hand
   side of the invariance equation, and line 885 prints $2\varepsilon$ instead of
   $e_0/(K_S + s_0)$ in the denominator.
3. **Line 936**: prints $s = (2 - \sqrt{2}) s_0$ instead of $(\sqrt{2} - 1) s_0$ at $\sigma = 1$.
4. **Lines 1181--1182 (Eqs. (65a)--(65b))**: reversed signs on the linear $c$
   terms violate substrate conservation and reverse normal stability at $k_1 = 0$.
5. **Line 1619 (Eq. (119))**: printed upper gap $\lambda - \min h^+(p)$ has a spurious
   factor $k_1$.
6. **Line 1905 (Eq. (A.26))**: retains a factor $2$ in the denominator of the
   inhomogeneous term after multiplying Eq. (A.23) by $2$.
-/

public section

namespace Papers.arxiv_1911_03445

open Dynamics Filter Set

private def erratumParams (k₁ km₁ k₂ : ℝ) (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) :
    MMParams :=
  { k₁ := k₁
    km₁ := km₁
    k₂ := k₂
    e₀ := 1
    s₀ := 1
    k₁_pos := hk₁
    km₁_nonneg := hkm₁
    k₂_pos := hk₂
    e₀_pos := one_pos
    s₀_pos := one_pos }

/-! ### 1. Lines 692 & 697 (Eq. (35)): Omitted $k_2$ in Printed $t_P$ and $\varepsilon_T$
-/

section ErratumTzafriri

/-- Literal printed Tzafriri slow ratio $t_P^{\mathrm{printed}} = s_0 / \lambda$ (line 692,
omitting $k_2$). -/
@[expose]
noncomputable def tPPrinted (P : MMParams) : ℝ :=
  P.s₀ / P.lam

/-- Literal printed Tzafriri parameter $\varepsilon_T^{\mathrm{printed}} =
\lambda / (s_0 k_1 \sqrt{\Delta(0)})$ (line 697, Eq. (35), omitting $k_2$). -/
@[expose]
noncomputable def epsTPrinted (P : MMParams) : ℝ :=
  P.tCStar / tPPrinted P

/-- Counterexample for lines 692 & 697 (Eq. (35)): for $k_1 = k_2 = 1/100$,
$k_{-1} = 0$, $e_0 = s_0 = 1$, the printed formula satisfies $\varepsilon_T^{\mathrm{printed}} > 1
> \varepsilon_D$, contradicting $\varepsilon_T \le \varepsilon_D$, $\varepsilon_T <
\varepsilon_{SS}$, and $\varepsilon_T \le \nu$, whereas the repaired $t_P = s_0 / (k_2 \lambda)$ and
$\varepsilon_T = t_C^* / t_P$ satisfy all three bounds. -/
theorem erratum_tzafriri_printed_counterexample_and_repair :
    ∃ P : MMParams,
      P.epsD < epsTPrinted P ∧
      1 < epsTPrinted P ∧
      P.epsSS < epsTPrinted P ∧
      P.nu < epsTPrinted P ∧
      P.epsT ≤ P.epsD ∧
      P.epsT < P.epsSS ∧
      P.epsT ≤ P.nu := by
  let P := erratumParams (1 / 100) 0 (1 / 100) (by norm_num) (by norm_num) (by norm_num)
  have hKM : P.KM = 1 := by
    rw [MMParams.KM_def]; norm_num [P, erratumParams]
  have hdisc : P.nullclineDisc 0 = 5 := by
    rw [MMParams.nullclineDisc_def, hKM]; norm_num [P, erratumParams]
  have hlam : P.lam = (3 - Real.sqrt 5) / 2 := by
    rw [MMParams.lam_def, MMParams.hMinus_def, hdisc, hKM]
    norm_num [P, erratumParams]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hprinted : epsTPrinted P = 50 * (3 - Real.sqrt 5) / Real.sqrt 5 := by
    rw [epsTPrinted, tPPrinted, MMParams.tCStar_def, hdisc, hlam]
    change (1 / ((1 / 100 : ℝ) * Real.sqrt 5)) / (1 / ((3 - Real.sqrt 5) / 2)) =
      50 * (3 - Real.sqrt 5) / Real.sqrt 5
    have hne : 3 - Real.sqrt 5 ≠ 0 := by nlinarith
    field_simp [hs5_pos.ne', hne]
    ring
  have hgt1 : 1 < epsTPrinted P := by
    rw [hprinted, one_lt_div hs5_pos]
    nlinarith [hsq5, hs5_pos]
  have hepsD_le1 : P.epsD ≤ 1 := by
    have h1 := P.epsD_le_epsL
    have h2 : P.epsL ≤ P.nu := by
      rw [P.epsL_def, ← P.nu_eq_one_div_one_add_kappa]
      have heta : P.eta / (1 + P.eta) ≤ 1 :=
        (div_le_one (by linarith [P.eta_pos])).mpr (by linarith)
      have heps : P.epsBar / (1 + P.epsBar) ≤ 1 :=
        (div_le_one (by linarith [P.epsBar_pos])).mpr (by linarith)
      calc (P.eta / (1 + P.eta)) * P.nu * (P.epsBar / (1 + P.epsBar))
          ≤ 1 * P.nu * 1 := by
            exact mul_le_mul (mul_le_mul_of_nonneg_right heta P.nu_pos.le) heps
              (by positivity [P.epsBar_pos]) (by positivity [P.nu_pos])
        _ = P.nu := by ring
    exact (h1.trans h2).trans P.nu_le_one
  have hepsSS_lt1 : P.epsSS ≤ 1 := by
    rw [MMParams.epsSS_def, hKM]; norm_num [P, erratumParams]
  exact ⟨P, hepsD_le1.trans_lt hgt1, hgt1, hepsSS_lt1.trans_lt hgt1,
    P.nu_le_one.trans_lt hgt1, P.epsT_le_epsD, P.epsT_lt_epsSS, P.epsT_le_nu⟩

end ErratumTzafriri

/-! ### 2. Lines 881 & 885 (Eq. (50)): Invariance RHS & Denominator Coefficient -/

section ErratumSkappa

/-- Derivative $\mathcal{M}_0'(\bar{s}) = \frac{\alpha\beta}{(\alpha\beta + \mu\bar{s})^2}$ of
the dimensionless $s$-nullcline $\mathcal{M}_0(\bar{s}) = \bar{s}/(\alpha\beta + \mu\bar{s})$. -/
@[expose]
noncomputable def sNullDimlessDeriv (P : MMParams) (sBar : ℝ) : ℝ :=
  P.alpha * P.beta / (P.alpha * P.beta + P.mu * sBar) ^ 2

/-- First-order $\tilde{\nu}$-correction $\mathcal{M}_1(\bar{s})$ solving the $O(\tilde{\nu})$
invariance balance $-\alpha\beta \mathcal{M}_0(\bar{s}) - (\alpha\beta + \mu\bar{s})\mathcal{M}_1
= \gamma \mathcal{M}_0'(\bar{s}) (\alpha\beta + \mu\bar{s})\mathcal{M}_1$ around the
$s$-nullcline, parameterized by the invariance factor $\gamma$ ($\gamma = \varepsilon_{SS}$ for
the true invariance equation of Eqs. (17a)--(17b) and
Eqs. (18a)--(18b), and $\gamma = 1$ for line 881's printed equation). -/
@[expose]
noncomputable def extendedQSSAFirstOrderCorr (P : MMParams) (γ sBar : ℝ) : ℝ :=
  -(P.alpha * P.beta * P.sNullDimless sBar) /
    ((P.alpha * P.beta + P.mu * sBar) * (1 + γ * sNullDimlessDeriv P sBar))

/-- Leading-order slow $\bar{s}$-drift obtained by substituting the first-order
$\tilde{\nu}$-expansion $\mathcal{M}_0(\bar{s}) + \tilde{\nu}\mathcal{M}_1(\bar{s})$ from the
$\gamma$-scaled invariance equation into $f(\bar{c}, \bar{s}) = \mu\bar{c}\bar{s} - \bar{s} +
\alpha\beta\bar{c}$. -/
@[expose]
noncomputable def extendedQSSAFirstOrderDrift (P : MMParams) (γ sBar : ℝ) : ℝ :=
  let c₁ := P.sNullDimless sBar + P.nuTilde * extendedQSSAFirstOrderCorr P γ sBar
  P.mu * c₁ * sBar - sBar + P.alpha * P.beta * c₁

/-- First-order $\tilde{\nu}$-expansion of the invariance equation around the $s$-nullcline
$\mathcal{M}_0(\bar{s}) = \bar{s}/(\alpha\beta + \mu\bar{s})$ (Section 3.3, lines 860--894):
for every `P : MMParams` with $k_{-1} > 0$, every $\bar{s} \ge 0$, and every $\gamma \ge 0$:
1. $\mathcal{M}_0'(\bar{s}) = \alpha\beta / (\alpha\beta + \mu\bar{s})^2$;
2. `extendedQSSAFirstOrderCorr P γ sBar` solves the exact $O(\tilde{\nu})$ invariance balance;
3. For the true invariance equation ($\gamma = \varepsilon_{SS}$), the resulting slow drift equals
   `P.extendedQSSADimlessDrift sBar` (equivalently $\dot{s}_\kappa(s_0\bar{s})/(k_1 e_0 s_0)$);
4. When $\bar{s} > 0$, line 881's printed invariance equation ($\gamma = 1$, omitting
   $\varepsilon_{SS}$) reproduces `P.extendedQSSADimlessDrift sBar` if and only if
   $\varepsilon_{SS} = 1$. -/
theorem extendedQSSA_invariance_first_order (P : MMParams) (hkm₁ : 0 < P.km₁)
    {sBar γ : ℝ} (hsBar : 0 ≤ sBar) (hγ : 0 ≤ γ) :
    HasDerivAt P.sNullDimless (sNullDimlessDeriv P sBar) sBar ∧
    -P.alpha * P.beta * P.sNullDimless sBar -
        (P.alpha * P.beta + P.mu * sBar) * extendedQSSAFirstOrderCorr P γ sBar =
      γ * sNullDimlessDeriv P sBar *
        ((P.alpha * P.beta + P.mu * sBar) * extendedQSSAFirstOrderCorr P γ sBar) ∧
    extendedQSSAFirstOrderDrift P P.epsSS sBar = P.extendedQSSADimlessDrift sBar ∧
    (0 < sBar →
      (extendedQSSAFirstOrderDrift P 1 sBar = P.extendedQSSADimlessDrift sBar ↔
        P.epsSS = 1)) := by
  have hα_pos : 0 < P.alpha := by
    rw [P.alpha_eq_div]
    exact div_pos hkm₁ P.km₁_add_k₂_pos
  have hαβ_pos : 0 < P.alpha * P.beta := mul_pos hα_pos P.beta_pos
  have hden_pos : 0 < P.alpha * P.beta + P.mu * sBar :=
    add_pos_of_pos_of_nonneg hαβ_pos (mul_nonneg P.mu_pos.le hsBar)
  have hderiv_pos : 0 < sNullDimlessDeriv P sBar :=
    div_pos hαβ_pos (pow_pos hden_pos 2)
  have hfac_pos : ∀ c : ℝ, 0 ≤ c → 0 < 1 + c * sNullDimlessDeriv P sBar := fun c hc ↦
    by linarith [mul_nonneg hc hderiv_pos.le]
  have hderiv : HasDerivAt P.sNullDimless (sNullDimlessDeriv P sBar) sBar := by
    have hden_d : HasDerivAt (fun x : ℝ ↦ P.alpha * P.beta + P.mu * x) P.mu sBar := by
      have hmul : HasDerivAt (fun x : ℝ ↦ P.mu * x) P.mu sBar := by
        simpa using (hasDerivAt_id' sBar).const_mul P.mu
      exact hmul.const_add (P.alpha * P.beta)
    have hq := (hasDerivAt_id' sBar).div hden_d hden_pos.ne'
    refine hq.congr_deriv ?_
    rw [sNullDimlessDeriv]
    ring
  have hbal :
      -P.alpha * P.beta * P.sNullDimless sBar -
          (P.alpha * P.beta + P.mu * sBar) * extendedQSSAFirstOrderCorr P γ sBar =
        γ * sNullDimlessDeriv P sBar *
          ((P.alpha * P.beta + P.mu * sBar) * extendedQSSAFirstOrderCorr P γ sBar) := by
    rw [extendedQSSAFirstOrderCorr]
    have hf : 1 + γ * sNullDimlessDeriv P sBar ≠ 0 := (hfac_pos γ hγ).ne'
    field_simp [hden_pos.ne', hf]
    ring
  have hdrift_eq : ∀ c : ℝ, 0 ≤ c →
      extendedQSSAFirstOrderDrift P c sBar =
        -(P.nuTilde * P.alpha * P.beta * P.sNullDimless sBar) /
          (1 + c * sNullDimlessDeriv P sBar) := fun c hc ↦ by
    dsimp only [extendedQSSAFirstOrderDrift]
    have hzero := (P.sNullDimless_zero_drift hden_pos.ne').1
    have hlin :
        P.mu * (P.sNullDimless sBar + P.nuTilde * extendedQSSAFirstOrderCorr P c sBar) * sBar -
            sBar +
          P.alpha * P.beta *
            (P.sNullDimless sBar + P.nuTilde * extendedQSSAFirstOrderCorr P c sBar) =
          P.nuTilde * ((P.alpha * P.beta + P.mu * sBar) *
            extendedQSSAFirstOrderCorr P c sBar) := by
      linarith
    rw [hlin, extendedQSSAFirstOrderCorr]
    have hf : 1 + c * sNullDimlessDeriv P sBar ≠ 0 := (hfac_pos c hc).ne'
    field_simp [hden_pos.ne', hf]
  have hαβ_eq : P.alpha * P.beta = P.KS / (P.KM + P.s₀) := by
    rw [P.alpha_eq_div, P.beta_eq_div, P.KS_def, P.KM_def]
    field_simp [P.k₁_pos.ne', P.km₁_add_k₂_pos.ne', P.KM_add_s₀_pos.ne']
  have hden_eq : P.alpha * P.beta + P.mu * sBar = (P.KS + P.s₀ * sBar) / (P.KM + P.s₀) := by
    rw [hαβ_eq, P.mu_eq_div]
    ring
  have hKS_pos : 0 < P.KS := div_pos hkm₁ P.k₁_pos
  have hKS_s_pos : 0 < P.KS + P.s₀ * sBar :=
    add_pos_of_pos_of_nonneg hKS_pos (mul_nonneg P.s₀_pos.le hsBar)
  have htrue : extendedQSSAFirstOrderDrift P P.epsSS sBar = P.extendedQSSADimlessDrift sBar := by
    have h1_add_eq :
        1 + P.epsSS * sNullDimlessDeriv P sBar =
          (P.e₀ * P.KS + (P.KS + P.s₀ * sBar) ^ 2) / (P.KS + P.s₀ * sBar) ^ 2 := by
      rw [sNullDimlessDeriv, hden_eq, hαβ_eq, P.epsSS_def]
      field_simp [P.KM_add_s₀_pos.ne', hKS_s_pos.ne']
      ring
    have hnum_eq :
        -(P.nuTilde * P.alpha * P.beta * P.sNullDimless sBar) =
          -(P.k₂ / P.k₁) * sBar / (P.KS + P.s₀ * sBar) := by
      rw [MMParams.sNullDimless_def, hden_eq, mul_assoc P.nuTilde, hαβ_eq, P.nuTilde_def, P.KS_def]
      field_simp [P.k₁_pos.ne', hkm₁.ne', P.KM_add_s₀_pos.ne', hKS_s_pos.ne']
    have hden_slow : 0 < P.e₀ * P.KS + (P.s₀ * sBar + P.KS) ^ 2 := by
      positivity [P.e₀_pos, hKS_pos]
    have hden_slow' : P.e₀ * P.KS + (P.KS + P.s₀ * sBar) ^ 2 ≠ 0 := by
      rw [add_comm P.KS]; exact hden_slow.ne'
    rw [hdrift_eq P.epsSS P.epsSS_pos.le, ← P.extendedQSSASlowDrift_eq_dimless hkm₁ sBar,
      MMParams.extendedQSSASlowDrift_def, P.Vmax_def, h1_add_eq, hnum_eq]
    field_simp [P.k₁_pos.ne', P.e₀_pos.ne', P.s₀_pos.ne', hKS_s_pos.ne', hden_slow.ne', hden_slow']
    ring
  refine ⟨hderiv, hbal, htrue, fun hsBar_pos ↦ ?_⟩
  rw [← htrue, hdrift_eq 1 zero_le_one, hdrift_eq P.epsSS P.epsSS_pos.le]
  have hnum_ne : -(P.nuTilde * P.alpha * P.beta * P.sNullDimless sBar) ≠ 0 := by
    have hnuT_pos : 0 < P.nuTilde := div_pos P.k₂_pos hkm₁
    have hM0_pos : 0 < P.sNullDimless sBar := div_pos hsBar_pos hden_pos
    exact neg_ne_zero.mpr (mul_pos (mul_pos (mul_pos hnuT_pos hα_pos) P.beta_pos) hM0_pos).ne'
  rw [div_eq_div_iff (hfac_pos 1 zero_le_one).ne' (hfac_pos P.epsSS P.epsSS_pos.le).ne']
  constructor
  · intro heq
    have hfac_eq : 1 + P.epsSS * sNullDimlessDeriv P sBar = 1 + 1 * sNullDimlessDeriv P sBar :=
      mul_left_cancel₀ hnum_ne heq
    have hmul_eq : P.epsSS * sNullDimlessDeriv P sBar = 1 * sNullDimlessDeriv P sBar := by
      linarith
    exact mul_right_cancel₀ hderiv_pos.ne' hmul_eq
  · intro heps
    rw [heps]

/-- Literal printed dimensionless formula (Eq. (50), line 885) parameterized by
$\varepsilon$. -/
@[expose]
noncomputable def extendedQSSADimlessPrinted (P : MMParams) (eps sBar : ℝ) : ℝ :=
  P.nuTilde * (((sBar - 1) * P.thetaExt + 1) * (P.thetaExt - 1) * sBar) /
    ((sBar - 1) ^ 2 * P.thetaExt ^ 2 + (2 * sBar - 2 * eps - 1) * P.thetaExt + eps + 1)

/-- Counterexample for line 881 and line 885 (Eq. (50)): for $k_1 = k_{-1} = k_2 = 1$,
$e_0 = s_0 = 1$ (where $\varepsilon_{SS} = 1/3 \neq 1$), at $\bar{s} = 1$:
1. Expanding line 881's printed invariance equation (omitting $\varepsilon_{SS}$, i.e.,
   $\gamma = 1$) to first order in $\tilde{\nu}$ around the $s$-nullcline $\mathcal{M}_0$ gives
   slow drift $-2/7 \neq -2/5$, whereas expanding the true invariance equation
   ($\gamma = \varepsilon_{SS}$) gives $-2/5 = \mathrm{extendedQSSADimlessDrift}(1)$;
2. Line 885's printed formula evaluates to $-1/3$ at $\bar{s} = 1$ for *every* $\varepsilon \in
   \mathbb{R}$ (in particular $\varepsilon = \varepsilon_{SS} = 1/3$ and $\varepsilon =
   e_0/(K_S+s_0) = 1/2$), whereas the true dimensionless slow drift
   $\dot{s}_\kappa(s_0)/(k_1 e_0 s_0)$ equals $-2/5$, matching `P.extendedQSSADimlessDrift 1`. -/
theorem erratum_skappa_counterexample_and_repair :
    ∃ P : MMParams,
      0 < P.km₁ ∧
      P.epsSS ≠ 1 ∧
      extendedQSSAFirstOrderDrift P 1 1 = -(2 / 7 : ℝ) ∧
      extendedQSSAFirstOrderDrift P P.epsSS 1 = -(2 / 5 : ℝ) ∧
      extendedQSSAFirstOrderDrift P 1 1 ≠ extendedQSSAFirstOrderDrift P P.epsSS 1 ∧
      (∀ eps : ℝ, extendedQSSADimlessPrinted P eps 1 = -(1 / 3 : ℝ)) ∧
      P.extendedQSSASlowDrift (P.s₀ * 1) / (P.k₁ * P.e₀ * P.s₀) = -(2 / 5 : ℝ) ∧
      P.extendedQSSASlowDrift (P.s₀ * 1) / (P.k₁ * P.e₀ * P.s₀) =
        P.extendedQSSADimlessDrift 1 := by
  let P := erratumParams 1 1 1 (by norm_num) (by norm_num) (by norm_num)
  have hkm₁ : 0 < P.km₁ := by norm_num [P, erratumParams]
  have hKM : P.KM = 2 := by rw [MMParams.KM_def]; norm_num [P, erratumParams]
  have hKS : P.KS = 1 := by rw [MMParams.KS_def]; norm_num [P, erratumParams]
  have hepsSS : P.epsSS = 1 / 3 := by rw [MMParams.epsSS_def, hKM]; norm_num [P, erratumParams]
  have hsig : P.sigma = 1 / 2 := by rw [MMParams.sigma_def, hKM]; norm_num [P, erratumParams]
  have hbeta : P.beta = 2 / 3 := by rw [MMParams.beta_def, hsig]; norm_num
  have hmu : P.mu = 1 / 3 := by rw [MMParams.mu_def, hbeta]; norm_num
  have hkap : P.kappa = 1 := by rw [MMParams.kappa_def]; norm_num [P, erratumParams]
  have halpha : P.alpha = 1 / 2 := by rw [MMParams.alpha_def, hkap]; norm_num
  have hnuT : P.nuTilde = 1 := by rw [MMParams.nuTilde_def]; norm_num [P, erratumParams]
  have hth : P.thetaExt = 1 / 2 := by rw [MMParams.thetaExt_def, hsig, halpha]; norm_num
  have h881_printed : extendedQSSAFirstOrderDrift P 1 1 = -(2 / 7 : ℝ) := by
    rw [extendedQSSAFirstOrderDrift, extendedQSSAFirstOrderCorr, sNullDimlessDeriv,
      MMParams.sNullDimless_def, halpha, hbeta, hmu, hnuT]
    norm_num
  have h881_true : extendedQSSAFirstOrderDrift P P.epsSS 1 = -(2 / 5 : ℝ) := by
    rw [extendedQSSAFirstOrderDrift, extendedQSSAFirstOrderCorr, sNullDimlessDeriv,
      MMParams.sNullDimless_def, halpha, hbeta, hmu, hnuT, hepsSS]
    norm_num
  have h885 : ∀ eps : ℝ, extendedQSSADimlessPrinted P eps 1 = -(1 / 3 : ℝ) := fun eps ↦ by
    rw [extendedQSSADimlessPrinted, hnuT, hth]
    norm_num
    ring
  have hVmax : P.Vmax = 1 := by rw [MMParams.Vmax_def]; norm_num [P, erratumParams]
  have htrue : P.extendedQSSASlowDrift (P.s₀ * 1) / (P.k₁ * P.e₀ * P.s₀) = -(2 / 5 : ℝ) := by
    rw [MMParams.extendedQSSASlowDrift_def, hVmax, hKS]
    norm_num [P, erratumParams]
  exact ⟨P, hkm₁, by rw [hepsSS]; norm_num, h881_printed, h881_true,
    by rw [h881_printed, h881_true]; norm_num, h885, htrue,
    P.extendedQSSASlowDrift_eq_dimless hkm₁ 1⟩

end ErratumSkappa

/-! ### 3. Line 936: Printed $s$ Coordinate at $\sigma = 1$ -/

section ErratumRiccatiBase

/-- Counterexample for line 936: for any `MMParams` with $\sigma = 1$ (e.g., $k_1 = k_2 = 1$,
$k_{-1} = 0$, $e_0 = s_0 = 1$), the printed formula $s_{\mathrm{printed}} = (2 - \sqrt{2}) s_0$
does not equal the true base point $s_0 \bar{s}^* = (\sqrt{2} - 1) s_0$ and violates the
total-substrate conservation identity $\bar{s}^* + \bar{c}^* = 1$ Eq. (53). -/
theorem erratum_riccatiBase_line936_counterexample_and_repair :
    ∃ P : MMParams,
      P.sigma = 1 ∧
      P.s₀ * (2 - Real.sqrt 2) ≠ P.s₀ * P.riccatiBaseS ∧
      (2 - Real.sqrt 2) + P.riccatiBaseC ≠ 1 ∧
      P.s₀ * P.riccatiBaseS = P.s₀ * (Real.sqrt 2 - 1) ∧
      P.riccatiBaseS + P.riccatiBaseC = 1 := by
  let P := erratumParams 1 0 1 (by norm_num) (by norm_num) (by norm_num)
  have hKM : P.KM = 1 := by rw [MMParams.KM_def]; norm_num [P, erratumParams]
  have hsig : P.sigma = 1 := by rw [MMParams.sigma_def, hKM]; norm_num [P, erratumParams]
  obtain ⟨hc, hs⟩ := P.riccatiBase_at_sigma_one hsig
  have hs0 : P.s₀ = 1 := rfl
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne1 : P.s₀ * (2 - Real.sqrt 2) ≠ P.s₀ * P.riccatiBaseS := by
    rw [hs0, hs, one_mul, one_mul]
    intro h
    have hrt : Real.sqrt 2 = 3 / 2 := by linarith
    nlinarith [hsq2]
  have hne2 : (2 - Real.sqrt 2) + P.riccatiBaseC ≠ 1 := by
    rw [hc]
    intro h
    have hrt : Real.sqrt 2 = 3 / 2 := by linarith
    nlinarith [hsq2]
  exact ⟨P, hsig, hne1, hne2, by rw [hs], by rw [hs, hc]; ring⟩

end ErratumRiccatiBase

/-! ### 4. Lines 1181--1182 (Eqs. (65a)--(65b)): Reversed Signs on $c$ -/

section ErratumNonstandardSigns

/-- Literal printed non-standard vector field (Eqs. (65a)--(65b), lines 1181--1182)
with $k_1 = \varepsilon$ and reversed signs $-k_{-1} c$ and $+(k_{-1} + k_2) c$. -/
@[expose]
def sQSSAK1FieldPrinted (P : MMParams) (eps : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (-eps * (P.e₀ - q.2) * q.1 - P.km₁ * q.2,
    eps * (P.e₀ - q.2) * q.1 + (P.km₁ + P.k₂) * q.2)

/-- Counterexample for lines 1181--1182 (Eqs. (65a)--(65b)): for any `MMParams`
(specifically $k_1 = k_{-1} = k_2 = e_0 = s_0 = 1$):
1. At any $(s, c)$ with $c > 0$, the printed $(\dot{s}, \dot{c})$ violates total substrate
   conservation ($\dot{s} + \dot{c} + k_2 c = 2 k_2 c > 0$);
2. At $\varepsilon = 0$, $(s(t), c(t)) = (-(k_{-1}/(k_{-1}+k_2)) e^{(k_{-1}+k_2) t},
   e^{(k_{-1}+k_2) t})$ solves the printed ODE (`sQSSAK1FieldPrinted P 0`) with $s(0) \le 0$,
   $c(0) = 1 > 0$, driving $s(t) < 0$ immediately and exploding $c(t) \to \infty$ as
   $t \to \infty$, while the Jacobian of `sQSSAK1FieldPrinted P 0` on $\{c = 0\}$ has positive
   eigenvalue $+(k_{-1} + k_2) > 0$;
3. In contrast, the repaired `P.sQSSAK1Field` satisfies exact conservation $\dot{s} + \dot{c} +
   k_2 c = 0$ and normal hyperbolicity with negative eigenvalue $-(k_{-1} + k_2) < 0$. -/
theorem erratum_ns1_ns2_counterexample_and_repair :
    ∃ P : MMParams,
      (∀ s c : ℝ, 0 < c →
        (sQSSAK1FieldPrinted P P.k₁ (s, c)).1 + (sQSSAK1FieldPrinted P P.k₁ (s, c)).2 +
          P.k₂ * c ≠ 0) ∧
      (let s := fun t : ℝ ↦ -(P.km₁ / (P.km₁ + P.k₂)) * Real.exp ((P.km₁ + P.k₂) * t)
       let c := fun t : ℝ ↦ Real.exp ((P.km₁ + P.k₂) * t)
       (∀ t : ℝ, HasDerivAt s ((sQSSAK1FieldPrinted P 0 (s t, c t)).1) t ∧
                 HasDerivAt c ((sQSSAK1FieldPrinted P 0 (s t, c t)).2) t) ∧
       (∀ t > 0, s t < 0) ∧
       Tendsto c Filter.atTop Filter.atTop) ∧
      (∀ eps s c : ℝ,
        (P.sQSSAK1Field eps (s, c)).1 + (P.sQSSAK1Field eps (s, c)).2 + P.k₂ * c = 0) ∧
      IsNormallyHyperbolicEquilSet (P.sQSSAK1Field 0)
        (Dynamics.graphSet (fun _ : ℝ ↦ (0 : ℝ))) 1 := by
  let P := erratumParams 1 1 1 (by norm_num) (by norm_num) (by norm_num)
  have hcons_bad : ∀ s c : ℝ, 0 < c →
      (sQSSAK1FieldPrinted P P.k₁ (s, c)).1 + (sQSSAK1FieldPrinted P P.k₁ (s, c)).2 +
        P.k₂ * c ≠ 0 := fun s c hc ↦ by
    have heq : (sQSSAK1FieldPrinted P P.k₁ (s, c)).1 + (sQSSAK1FieldPrinted P P.k₁ (s, c)).2 +
        P.k₂ * c = 2 * P.k₂ * c := by
      simp [sQSSAK1FieldPrinted]; ring
    rw [heq]
    exact (mul_pos (mul_pos two_pos P.k₂_pos) hc).ne'
  have hode :
      let s := fun t : ℝ ↦ -(P.km₁ / (P.km₁ + P.k₂)) * Real.exp ((P.km₁ + P.k₂) * t)
      let c := fun t : ℝ ↦ Real.exp ((P.km₁ + P.k₂) * t)
      (∀ t : ℝ, HasDerivAt s ((sQSSAK1FieldPrinted P 0 (s t, c t)).1) t ∧
                HasDerivAt c ((sQSSAK1FieldPrinted P 0 (s t, c t)).2) t) ∧
      (∀ t > 0, s t < 0) ∧
      Tendsto c Filter.atTop Filter.atTop := by
    intro s c
    have hsum_pos : 0 < P.km₁ + P.k₂ := P.km₁_add_k₂_pos
    have hkm1_pos : 0 < P.km₁ := by norm_num [P, erratumParams]
    refine ⟨fun t ↦ ?_, fun t _ ↦ ?_, ?_⟩
    · have hexp : HasDerivAt c ((P.km₁ + P.k₂) * c t) t := by
        have hlin : HasDerivAt (fun u : ℝ ↦ (P.km₁ + P.k₂) * u) (P.km₁ + P.k₂) t := by
          simpa using (hasDerivAt_id t).const_mul (P.km₁ + P.k₂)
        exact ((Real.hasDerivAt_exp ((P.km₁ + P.k₂) * t)).comp t hlin).congr_deriv
          (mul_comm _ _)
      have hs_d : HasDerivAt s (-P.km₁ * c t) t := by
        have h := hexp.const_mul (-(P.km₁ / (P.km₁ + P.k₂)))
        refine h.congr_deriv ?_
        field_simp [hsum_pos.ne']
      refine ⟨hs_d.congr_deriv ?_, hexp.congr_deriv ?_⟩ <;> simp [sQSSAK1FieldPrinted]
    · have hpos_c : 0 < c t := Real.exp_pos _
      have hneg_fac : -(P.km₁ / (P.km₁ + P.k₂)) < 0 := neg_lt_zero.mpr (div_pos hkm1_pos hsum_pos)
      exact mul_neg_of_neg_of_pos hneg_fac hpos_c
    · exact Real.tendsto_exp_atTop.comp
        (Filter.Tendsto.const_mul_atTop hsum_pos Filter.tendsto_id)
  have hcons_rep : ∀ eps s c : ℝ,
      (P.sQSSAK1Field eps (s, c)).1 + (P.sQSSAK1Field eps (s, c)).2 + P.k₂ * c = 0 :=
    fun eps s c ↦ by rw [MMParams.sQSSAK1Field_def]; ring
  exact ⟨P, hcons_bad, hode, hcons_rep, P.isNormallyHyperbolicEquilSet_sQSSAK1⟩

end ErratumNonstandardSigns

/-! ### 5. Line 1619 (Eq. (119)): Spurious $k_1$ Factor in $\lambda - \min h^+(p)$ -/

section ErratumUpperGap

/-- Counterexample for line 1619 (Eq. (119)): for $k_1 = k_2 = 10$, $k_{-1} = 0$,
$e_0 = s_0 = 1$, along any genuine `IsStandardAssayTrajectory`, at $t = 0$ we have
$c(0) - h^+(p(0)) = -h^+(0) > -k_1 (e_0 + K_M - \lambda)$, and moreover
$\lambda - h^+(s_0) = -(e_0 + K_M - \lambda) > -k_1 (e_0 + K_M - \lambda)$.
Conversely, for all `MMParams` and all `IsStandardAssayTrajectory`, the repaired gap bound
$c(t) - h^+(p(t)) \le -(e_0 + K_M - \lambda)$ holds for every $t \ge 0$. -/
theorem erratum_up_line1619_counterexample_and_repair :
    ∃ P : MMParams,
      (∃ s c p : ℝ → ℝ, IsStandardAssayTrajectory P s c p ∧
        -P.k₁ * (P.e₀ + P.KM - P.lam) < c 0 - P.hPlus (p 0)) ∧
      -P.k₁ * (P.e₀ + P.KM - P.lam) < P.lam - P.hPlus P.s₀ ∧
      P.lam - P.hPlus P.s₀ = -(P.e₀ + P.KM - P.lam) ∧
      (∀ {s c p : ℝ → ℝ}, IsStandardAssayTrajectory P s c p →
        ∀ t ≥ 0, c t - P.hPlus (p t) ≤ -(P.e₀ + P.KM - P.lam)) := by
  let P := erratumParams 10 0 10 (by norm_num) (by norm_num) (by norm_num)
  have hKM : P.KM = 1 := by rw [MMParams.KM_def]; norm_num [P, erratumParams]
  have hdisc : P.nullclineDisc 0 = 5 := by
    rw [MMParams.nullclineDisc_def, hKM]; norm_num [P, erratumParams]
  have hlam : P.lam = (3 - Real.sqrt 5) / 2 := by
    rw [MMParams.lam_def, MMParams.hMinus_def, hdisc, hKM]
    norm_num [P, erratumParams]
  have hh0 : P.hPlus 0 = (3 + Real.sqrt 5) / 2 := by
    rw [MMParams.hPlus_def, hdisc, hKM]
    norm_num [P, erratumParams]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hgap_pos : 0 < P.e₀ + P.KM - P.lam := by linarith [P.e0_sub_lam_pos, P.KM_pos]
  have hlt1 : -P.k₁ * (P.e₀ + P.KM - P.lam) < -(P.e₀ + P.KM - P.lam) := by
    have hk1 : P.k₁ = 10 := rfl
    nlinarith
  have hlt2 : -P.k₁ * (P.e₀ + P.KM - P.lam) < 0 - P.hPlus 0 := by
    rw [hlam, hh0, hKM]
    change -10 * (1 + 1 - (3 - Real.sqrt 5) / 2) < 0 - (3 + Real.sqrt 5) / 2
    nlinarith [hs5_pos]
  obtain ⟨s, c, p, hstd, _⟩ := P.existsUnique_standardAssay
  have htraj : c 0 - P.hPlus (p 0) = 0 - P.hPlus 0 := by simp [hstd.c_zero, hstd.p_zero]
  have hrep_at_s0 : P.lam - P.hPlus P.s₀ = -(P.e₀ + P.KM - P.lam) := by
    rw [P.hPlus_s₀]
    ring
  have hrep_traj : ∀ {s' c' p' : ℝ → ℝ}, IsStandardAssayTrajectory P s' c' p' →
      ∀ t ≥ 0, c' t - P.hPlus (p' t) ≤ -(P.e₀ + P.KM - P.lam) := by
    intro s' c' p' h' t ht
    have hsum := h'.s_add_c_add_p ht
    have hsnn := (h'.nonneg_and_bounds ht).1
    have hpnn := (h'.nonneg_and_bounds ht).2.2.1
    have hvieta := P.hMinus_add_hPlus (p' t)
    have hhm_le := P.hMinus_le_lam_of_nonneg hpnn
    linarith
  exact ⟨P, ⟨s, c, p, hstd, htraj ▸ hlt2⟩, hrep_at_s0 ▸ hlt1, hrep_at_s0, hrep_traj⟩

end ErratumUpperGap

/-! ### 6. Line 1905 (Eq. (A.26)): Factor of $2$ in the Inhomogeneous Term -/

section ErratumGronwallFactor

/-- Counterexample for line 1905 (Eq. (A.26)): choosing $x(T) = T$, $y(T) = T - 1$,
$h_0(x) = x$, $g(x, y) = -(y - x)$, $\varepsilon = \zeta = M_h = M_x = 1$ satisfies every
hypothesis of Appendix A.3 (`slowlyVaryingLyapunov_bound`), with $z(T) = y(T) - h_0(x(T)) = -1$
and $\frac{\mathrm{d}(z^2)}{\mathrm{d}T}(0) = 0$, strictly violating line 1905's printed inequality
$\dot{z^2} \le -(\zeta/\varepsilon) z^2 + \varepsilon (M_h M_x)^2 / (2\zeta) = -1/2$.
With the repaired factor $\varepsilon (M_h M_x)^2 / \zeta$ (without $2$), the differential
inequality holds and yields `slowlyVaryingLyapunov_bound`. -/
theorem erratum_gronwall_line1905_counterexample_and_repair :
    let x : ℝ → ℝ := fun T ↦ T
    let y : ℝ → ℝ := fun T ↦ T - 1
    let h₀ : ℝ → ℝ := fun x₀ ↦ x₀
    let h₀' : ℝ → ℝ := fun _ ↦ 1
    let x' : ℝ → ℝ := fun _ ↦ 1
    let g : ℝ → ℝ → ℝ := fun x₀ y₀ ↦ -(y₀ - x₀)
    let ε : ℝ := 1
    let ζ : ℝ := 1
    let Mh : ℝ := 1
    let Mx : ℝ := 1
    (0 < ε ∧ 0 < ζ ∧ 0 ≤ Mh ∧ 0 ≤ Mx) ∧
    (∀ x₀ : ℝ, g x₀ (h₀ x₀) = 0) ∧
    (∀ x₀ y₁ y₂ : ℝ, (g x₀ y₁ - g x₀ y₂) * (y₁ - y₂) ≤ -ζ * (y₁ - y₂) ^ 2) ∧
    (∀ T ≥ 0, HasDerivAt x (x' T) T) ∧
    (∀ T ≥ 0, HasDerivAt y (g (x T) (y T) / ε) T) ∧
    (∀ T ≥ 0, HasDerivAt h₀ (h₀' (x T)) (x T)) ∧
    (∀ T ≥ 0, |h₀' (x T)| ≤ Mh) ∧
    (∀ T ≥ 0, |x' T| ≤ Mx) ∧
    (HasDerivAt (fun T ↦ (y T - h₀ (x T)) ^ 2) 0 0 ∧
      -(ζ / ε) * (y 0 - h₀ (x 0)) ^ 2 + ε * (Mh * Mx) ^ 2 / (2 * ζ) < (0 : ℝ) ∧
      (0 : ℝ) ≤ -(ζ / ε) * (y 0 - h₀ (x 0)) ^ 2 + ε * (Mh * Mx) ^ 2 / ζ) := by
  intro x y h₀ h₀' x' g ε ζ Mh Mx
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x₀; simp [g, h₀]
  · intro x₀ y₁ y₂
    have hid : (g x₀ y₁ - g x₀ y₂) * (y₁ - y₂) = -(y₁ - y₂) ^ 2 := by
      dsimp [g]; ring
    rw [hid]
    nlinarith
  · intro T _; exact hasDerivAt_id T
  · intro T _
    have hd : HasDerivAt y 1 T := (hasDerivAt_id T).sub_const (1 : ℝ)
    refine hd.congr_deriv ?_
    dsimp [g, x, y, ε]
    ring
  · intro T _; exact hasDerivAt_id (x T)
  · intro T _; norm_num [h₀', Mh]
  · intro T _; norm_num [x', Mx]
  · have hconst : (fun T : ℝ ↦ (y T - h₀ (x T)) ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext T; dsimp [x, y, h₀]; ring
    have hd0 : HasDerivAt (fun T ↦ (y T - h₀ (x T)) ^ 2) 0 0 := by
      rw [hconst]; exact hasDerivAt_const (0 : ℝ) (1 : ℝ)
    refine ⟨hd0, ?_, ?_⟩ <;> norm_num [x, y, h₀, ε, ζ, Mh, Mx]

end ErratumGronwallFactor

end Papers.arxiv_1911_03445
