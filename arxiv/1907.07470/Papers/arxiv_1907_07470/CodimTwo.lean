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

public import Papers.arxiv_1907_07470.Homogeneous
public import Papers.arxiv_1907_07470.MelnikovIFT

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Theorem 3: Codimension-2 Domain Walls, Symmetries, Zero-Speed Melnikov Splitting, and `β = 0`

This module completes the formalization of Theorem 3 (`theo:codim2`, `main.tex:672-675`) and
Appendix 6.2 (`main.tex:1092-1152`) of `arXiv:1907.07470v2` (*Inhomogeneous domain walls in
spintronic nanowires*, L. Siemer, I. Ovsyannikov, and J. D. M. Rademacher), proved entirely under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_07470.theo_codim2`: full Theorem 3 in the right-moving codimension-2 regime
  $\beta_0 / \alpha_0 \le h_0 < h^\ast(\alpha_0, \beta_0, \mu_0)$ ($0 \le s_0 < 2\sqrt{-\mu_0} /
  \alpha_0$), bundling $C^\infty$ selection of $(s^\ast, \Omega^\ast)$ and profile $u$, flatness,
  asymptotic convergence to $(E^0_{\mathrm{sad}}, E^\pi_{\mathrm{sad}})$, inhomogeneity whenever
  $\beta \neq 0$ and $c_p \neq 0$, lifting to classical unit-sphere LLGS PDE solutions via
  `coherentAnsatz_isLLGSSolution`, and local uniqueness up to unique small spatial shift.
* `Papers.arxiv_1907_07470.theo_codim2_melnikov_and_zero_speed`: exact Melnikov splitting
  derivative matching `melnikovMatrix`, full-rank non-degeneracy of the $(s, \Omega)$ block, and
  zero-speed ($h_0 = \beta_0 / \alpha_0$) first-order $c_p$-independence
  (`\eqref{eq:melnikovzerospeed}`).
* `Papers.arxiv_1907_07470.flipParam5`, `spinFlipReflectSol`, `codim2LeftSelectSO`,
  `codim2LeftDW`, `theo_codim2_left`, `theo_codim2_spatialReflect`: exact spin-flip + spatial-
  reflection symmetry covering the lower codimension-2 regime
  $h_\ast(\alpha_0, \beta_0, \mu_0) < h_0 \le \beta_0 / \alpha_0$ ($-2\sqrt{-\mu_0}/\alpha_0 <
  s_0 \le 0$) as well as direct spatial reflection of right-moving walls to left-connecting walls.
* `Papers.arxiv_1907_07470.theo_codim2_beta_zero_counterexample`: explicit witness at
  $(\alpha_0, \beta_0, h_0, \mu_0) = (1, 0, 1, -1)$ showing that for $\beta = 0$ and all
  sufficiently small $c_p \neq 0$ the codimension-2 domain wall remains homogeneous
  (`homDWProfile (-1) 1`), demonstrating that $\beta \neq 0$ is necessary for the $c_p \neq 0$
  inhomogeneity claim in `main.tex:672`.

## Source correspondence

* `main.tex`, Section 3.2, Theorem 3 (`theo:codim2`, lines
  672–684), and Appendix 6.2 (`app:proof`, `\eqref{eq:melnikov integral}`,
  `\eqref{eq:splitting function}`, `\eqref{eq:melnikovzerospeed}`, lines 1092–1152).

## Source notes

* In `main.tex:672` (`arXiv:1907.07470v2`), Theorem 3 states that
  the codimension-2 family consists of inhomogeneous flat domain walls for $c_p \neq 0$ without
  excluding $\beta = 0$. When $\beta = 0$, the LLGS blow-up ODE is independent of $c_p$ and the
  selected codimension-2 profile coincides identically with the homogeneous profile
  `homDWProfile μ₀ 1` for all small $c_p$; see `theo_codim2_beta_zero_counterexample`.
-/

public section

namespace Papers.arxiv_1907_07470

open Filter Topology MeasureTheory Set
open scoped ContDiff

/-! ### 1. PDE Lift Helper and Main Theorem 3 (`theo:codim2`) -/

private lemma exists_llgs_lift_of_isCoherent2Sol {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) (hu : IsCoherent2Sol α β ccp h μ s Ω u) :
    ∃ ϕ : ℝ → ℝ, (∀ ξ, HasDerivAt ϕ (u ξ).2.2 ξ) ∧
      IsLLGSSolution α β ccp h μ (coherentAnsatz s Ω u ϕ) := by
  have hcont_u : Continuous u := continuous_iff_continuousAt.mpr fun ξ ↦
    ((isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp hu ξ).continuousAt
  have hcont_q : Continuous (fun ξ ↦ (u ξ).2.2) :=
    (continuous_snd.comp continuous_snd).comp hcont_u
  have hϕ : ∀ ξ, HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..x, (u τ).2.2) (u ξ).2.2 ξ := fun ξ ↦
    intervalIntegral.integral_hasDerivAt_right (hcont_q.intervalIntegrable 0 ξ)
      (hcont_q.stronglyMeasurableAtFilter volume (𝓝 ξ)) hcont_q.continuousAt
  exact ⟨fun x ↦ ∫ τ in (0 : ℝ)..x, (u τ).2.2, hϕ, coherentAnsatz_isLLGSSolution hccp hu hϕ⟩

private lemma mem_Ioo_neg_one_one_of_ball {α₀ β₀ h₀ μ₀ δ5 : ℝ} (hδ5 : δ5 ≤ 1)
    {P5 : Param5} (hP5 : P5 ∈ Metric.ball (baseParam5 α₀ β₀ h₀ μ₀) δ5) :
    P5.1 ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hd : dist P5.1 0 < 1 := by
    have hlt := (Metric.mem_ball.mp hP5).trans_le hδ5
    rw [baseParam5_apply, Prod.dist_eq] at hlt
    exact (le_max_left _ _).trans_lt hlt
  rw [Real.dist_eq, sub_zero] at hd
  exact abs_lt.mp hd

/-- Theorem 3 (`theo:codim2`, `main.tex:672-675`): for any parameters $(\alpha_0, \beta_0, h_0,
\mu_0)$ with $\alpha_0 > 0$, $\mu_0 < 0$, and $\beta_0 / \alpha_0 \le h_0 < h^\ast(\alpha_0,
\beta_0, \mu_0)$, the explicit homogeneous domain wall `homDWProfile μ₀ 1` lies in a $C^\infty$
family `codim2DW` of flat right-connecting domain walls parameterized by `(ccp, α, β, h, μ)` near
`(0, α₀, β₀, h₀, μ₀)` with $C^\infty$ selected speed and frequency `codim2SelectSO`, converging to
`(E0Saddle, EPiSaddleCodim2)`, lifting to classical LLGS PDE solutions, locally unique up to small
spatial translation, and inhomogeneous whenever $\beta \neq 0$ and $c_p \neq 0$. -/
theorem theo_codim2 {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hh_lo : β₀ / α₀ ≤ h₀) (hh_hi : h₀ < hUpperThreshold α₀ β₀ μ₀) :
    let hs₀ := (codim2_iff_s0Param hα₀ hμ₀).mp ⟨hh_lo, hh_hi⟩
    let sel := codim2SelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀.1 hs₀.2
    let dw := codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀.1 hs₀.2
    sel (baseParam5 α₀ β₀ h₀ μ₀) = (s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀) ∧
      ContDiffAt ℝ (⊤ : ℕ∞) sel (baseParam5 α₀ β₀ h₀ μ₀) ∧
      dw (baseParam5 α₀ β₀ h₀ μ₀) = homDWProfile μ₀ 1 ∧
      (∀ ξ, ContDiffAt ℝ (⊤ : ℕ∞) (fun P5 ↦ dw P5 ξ) (baseParam5 α₀ β₀ h₀ μ₀)) ∧
      ∃ δ5 > 0, ∃ δsΩ > 0, ∃ δ_loc > 0, ∀ P5 ∈ Metric.ball (baseParam5 α₀ β₀ h₀ μ₀) δ5,
        let P := codim2Param7 α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀.1 hs₀.2 P5
        let u := dw P5
        (IsRightDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u ∧
          IsFlatDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u) ∧
        (Tendsto u atBot (𝓝 (E0Saddle P)) ∧ Tendsto u atTop (𝓝 (EPiSaddleCodim2 P))) ∧
        (P5.2.2.1 ≠ 0 → P5.1 ≠ 0 →
          IsInhomogeneousDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
            P.2.2.2.2.2.2 u) ∧
        (∃ ϕ : ℝ → ℝ, (∀ ξ, HasDerivAt ϕ (u ξ).2.2 ξ) ∧
          IsLLGSSolution P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
            (coherentAnsatz P.2.2.2.2.2.1 P.2.2.2.2.2.2 u ϕ)) ∧
        (∀ sΩ ∈ Metric.ball (s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀) δsΩ,
          ∀ v : ℝ → ℝ × ℝ × ℝ,
            IsCoherent2Sol P5.2.1 P5.2.2.1 P5.1 P5.2.2.2.1 P5.2.2.2.2 sΩ.1 sΩ.2 v →
            (∀ ξ, dist (v ξ) (homDWProfile μ₀ 1 ξ) < δ_loc) →
            sΩ = sel P5 ∧
              ∃! ξ₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), translateSol ξ₀ v = u) := by
  dsimp only
  set hs₀ := (codim2_iff_s0Param hα₀ hμ₀).mp ⟨hh_lo, hh_hi⟩
  refine ⟨codim2SelectSO_baseParam5 hα₀ hμ₀ hs₀.1 hs₀.2,
    contDiffAt_codim2SelectSO hα₀ hμ₀ hs₀.1 hs₀.2,
    codim2DW_baseParam5 hα₀ hμ₀ hs₀.1 hs₀.2,
    contDiffAt_codim2DW hα₀ hμ₀ hs₀.1 hs₀.2, ?_⟩
  obtain ⟨δ_loc, hδ_loc, δsΩ, hδsΩ, huniq⟩ := codim2DW_localUnique hα₀ hμ₀ hs₀.1 hs₀.2
  have hboth := (codim2DW_isRightDomainWall_and_flat hα₀ hμ₀ hs₀.1 hs₀.2).and huniq
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hboth
  refine ⟨min ε 1, lt_min hε zero_lt_one, δsΩ, hδsΩ, δ_loc, hδ_loc, fun P5 hP5 ↦ ?_⟩
  have hP5_ε : dist P5 (baseParam5 α₀ β₀ h₀ μ₀) < ε :=
    (Metric.mem_ball.mp hP5).trans_le (min_le_left _ _)
  obtain ⟨⟨hrdw, hflat, hbot, htop⟩, hU⟩ := hball hP5_ε
  have hccp : P5.1 ∈ Set.Ioo (-1 : ℝ) 1 := mem_Ioo_neg_one_one_of_ball (min_le_right _ _) hP5
  have hsol := ((isRightDomainWall_iff _ _ _ _ _ _ _ _).mp hrdw).1
  have hdw := (isDomainWall_iff _ _ _ _ _ _ _ _).mpr (Or.inl hrdw)
  refine ⟨⟨hrdw, hflat⟩, ⟨hbot, htop⟩, fun hβ hccp_ne ↦ ?_, ?_, fun sΩ hsΩ v hv_sol hv_dist ↦ ?_⟩
  · exact hdw.isInhomogeneousDomainWall_of_ccp_ne_zero
      (by simpa [codim2Param7_apply] using hβ) (by simpa [codim2Param7_apply] using hccp)
      (by simpa [codim2Param7_apply] using hccp_ne)
  · exact exists_llgs_lift_of_isCoherent2Sol (by simpa [codim2Param7_apply] using hccp) hsol
  · exact hU sΩ hsΩ v (by simpa [mergeParam_apply] using hv_sol) hv_dist

/-- In the strictly moving right-going codimension-2 regime
$\beta_0 / \alpha_0 < h_0 < h^\ast(\alpha_0, \beta_0, \mu_0)$, the asymptotic equilibria of
`codim2DW` coincide with `Z0Minus` at $-\infty$ and `ZPiMinus` at $+\infty$. -/
theorem theo_codim2_tendsto_Z0Minus_ZPiMinus {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hh_lo : β₀ / α₀ < h₀) (hh_hi : h₀ < hUpperThreshold α₀ β₀ μ₀) :
    let hs₀ := (codim2_iff_s0Param hα₀ hμ₀).mp ⟨hh_lo.le, hh_hi⟩
    ∀ᶠ P5 in 𝓝 (baseParam5 α₀ β₀ h₀ μ₀),
      let P := codim2Param7 α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀.1 hs₀.2 P5
      Tendsto (codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀.1 hs₀.2 P5) atBot
          (𝓝 (Z0Minus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) ∧
        Tendsto (codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀.1 hs₀.2 P5) atTop
          (𝓝 (ZPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) := by
  dsimp only
  have hs₀_pos : 0 < s0Param α₀ β₀ h₀ μ₀ := (s0Param_pos_iff hα₀ hμ₀).mpr hh_lo
  exact codim2DW_tendsto_Z0Minus_ZPiMinus hα₀ hμ₀ hs₀_pos
    ((codim2_iff_s0Param hα₀ hμ₀).mp ⟨hh_lo.le, hh_hi⟩).2

/-! ### 2. Melnikov Derivative and Zero-Speed First-Order `c_p`-Independence -/

/-- Exact Melnikov splitting derivative (`\eqref{eq:melnikov integral}`,
`\eqref{eq:splitting function}`), invertibility of the $(s, \Omega)$ submatrix across the full
codimension-2 regime, and zero-speed ($h_0 = \beta_0 / \alpha_0$) first-order $c_p$-independence
(`\eqref{eq:melnikovzerospeed}`, `main.tex:1147-1152`). -/
theorem theo_codim2_melnikov_and_zero_speed {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hh_lo : β₀ / α₀ ≤ h₀) (hh_hi : h₀ < hUpperThreshold α₀ β₀ μ₀) :
    let hs₀ := (codim2_iff_s0Param hα₀ hμ₀).mp ⟨hh_lo, hh_hi⟩
    (∀ dcc ds dΩ : ℝ,
      fderiv ℝ (melnikovShoot α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀.1 hs₀.2) (baseParam7 α₀ β₀ h₀ μ₀)
          (dcc, 0, 0, 0, 0, ds, dΩ) =
        ((melnikovMatrix α₀ β₀ μ₀ (s0Param α₀ β₀ h₀ μ₀)).mulVec ![dcc, ds, dΩ] 0,
         (melnikovMatrix α₀ β₀ μ₀ (s0Param α₀ β₀ h₀ μ₀)).mulVec ![dcc, ds, dΩ] 1)) ∧
    IsUnit (melnikovCol23Matrix α₀ μ₀ (s0Param α₀ β₀ h₀ μ₀)) ∧
    (h₀ = β₀ / α₀ →
      melnikovMatrix α₀ β₀ μ₀ (s0Param α₀ β₀ h₀ μ₀) =
          Matrix.of ![![0, -(1 / 2), α₀ / (2 * Real.sqrt (-μ₀))],
            ![0, -(α₀ / 2), -(1 / (2 * Real.sqrt (-μ₀)))]] ∧
        deriv (fun ccp ↦
          codim2SelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀.1 hs₀.2 (ccp, α₀, β₀, h₀, μ₀)) 0 = (0, 0)) := by
  dsimp only
  set hs₀ := (codim2_iff_s0Param hα₀ hμ₀).mp ⟨hh_lo, hh_hi⟩
  refine ⟨fderiv_melnikovShoot_c_s_omega hα₀ hμ₀ hs₀.1 hs₀.2,
    melnikovCol23Matrix_isUnit hα₀ hμ₀ hs₀.1 hs₀.2, fun hh_eq ↦ ?_⟩
  have hs₀_zero : s0Param α₀ β₀ h₀ μ₀ = 0 := (s0Param_eq_zero_iff hα₀ hμ₀).mpr hh_eq
  refine ⟨?_, fderiv_codim2SelectSO_ccp_zero_speed hα₀ hμ₀ hs₀.1 hs₀.2 hs₀_zero⟩
  rw [hs₀_zero]
  exact melnikovMatrix_zero hμ₀

/-! ### 3. Symmetries and Left-Moving Codimension-2 Domain Walls -/

/-- Parameter involution `(ccp, α, β, h, μ) ↦ (-ccp, α, -β, -h, μ)` pairing the lower
codimension-2 interval $h_\ast < h_0 \le \beta_0 / \alpha_0$ with the upper interval
$-\beta_0 / \alpha_0 \le -h_0 < h^\ast(\alpha_0, -\beta_0, \mu_0)$. -/
def flipParam5 (P5 : Param5) : Param5 :=
  (-P5.1, P5.2.1, -P5.2.2.1, -P5.2.2.2.1, P5.2.2.2.2)

/-- Unapplied equation lemma for `flipParam5`. -/
theorem flipParam5_def :
    flipParam5 = fun P5 : Param5 ↦ (-P5.1, P5.2.1, -P5.2.2.1, -P5.2.2.2.1, P5.2.2.2.2) := by rfl

/-- Pointwise evaluation of `flipParam5`. -/
@[simp] theorem flipParam5_apply (P5 : Param5) :
    flipParam5 P5 = (-P5.1, P5.2.1, -P5.2.2.1, -P5.2.2.2.1, P5.2.2.2.2) := by rfl

/-- `flipParam5` is an involution. -/
theorem flipParam5_involutive (P5 : Param5) : flipParam5 (flipParam5 P5) = P5 := by
  rcases P5 with ⟨c, α, β, h, μ⟩; simp

/-- Combined spin-flip and spatial-reflection involution
$(\theta(\xi), p(\xi), q(\xi)) \mapsto (\pi - \theta(-\xi), p(-\xi), q(-\xi))$, mapping
solutions at `(α, -β, -ccp, -h, μ, -s, -Ω)` bijectively to solutions at `(α, β, ccp, h, μ, s, Ω)`
while preserving right-connecting orientation ($0 \to \pi$) and fixing `homDWProfile μ 1`. -/
noncomputable def spinFlipReflectSol (u : ℝ → ℝ × ℝ × ℝ) (ξ : ℝ) : ℝ × ℝ × ℝ :=
  (Real.pi - (u (-ξ)).1, (u (-ξ)).2.1, (u (-ξ)).2.2)

/-- Unapplied equation lemma for `spinFlipReflectSol`. -/
theorem spinFlipReflectSol_def :
    spinFlipReflectSol = fun (u : ℝ → ℝ × ℝ × ℝ) (ξ : ℝ) ↦
      (Real.pi - (u (-ξ)).1, (u (-ξ)).2.1, (u (-ξ)).2.2) := by rfl

/-- Pointwise evaluation of `spinFlipReflectSol`. -/
@[simp] theorem spinFlipReflectSol_apply (u : ℝ → ℝ × ℝ × ℝ) (ξ : ℝ) :
    spinFlipReflectSol u ξ = (Real.pi - (u (-ξ)).1, (u (-ξ)).2.1, (u (-ξ)).2.2) := by rfl

/-- `spinFlipReflectSol` is an involution. -/
@[simp] theorem spinFlipReflectSol_involutive (u : ℝ → ℝ × ℝ × ℝ) :
    spinFlipReflectSol (spinFlipReflectSol u) = u := by
  funext ξ; simp

private lemma spinFlipReflectSol_isCoherent2Sol {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hu : IsCoherent2Sol α (-β) (-ccp) (-h) μ (-s) (-Ω) u) :
    IsCoherent2Sol α β ccp h μ s Ω (spinFlipReflectSol u) := by
  rw [isCoherent2Sol_iff_components] at hu ⊢
  intro ξ
  obtain ⟨hθ, hp, hq⟩ := hu (-ξ)
  have hneg : HasDerivAt (fun η : ℝ ↦ -η) (-1) ξ := hasDerivAt_neg ξ
  refine ⟨?_, ?_, ?_⟩
  · have hc : HasDerivAt (fun η ↦ Real.pi - (u (-η)).1)
        (-(Real.sin (u (-ξ)).1 * (u (-ξ)).2.1 * -1)) ξ := (hθ.comp ξ hneg).const_sub Real.pi
    refine hc.congr_deriv ?_
    simp only [spinFlipReflectSol_apply, Real.sin_pi_sub]; ring
  · have hc : HasDerivAt (fun η ↦ (u (-η)).2.1)
        ((-h - -Ω - α * -s * (u (-ξ)).2.1 + -s * (u (-ξ)).2.2 -
          ((u (-ξ)).2.1 ^ 2 - (u (-ξ)).2.2 ^ 2 + μ) * Real.cos (u (-ξ)).1) * -1) ξ :=
      hp.comp ξ hneg
    refine hc.congr_deriv ?_
    simp only [spinFlipReflectSol_apply, Real.cos_pi_sub]; ring
  · have hc : HasDerivAt (fun η ↦ (u (-η)).2.2)
        ((α * -Ω - -β / (1 + -ccp * Real.cos (u (-ξ)).1) - -s * (u (-ξ)).2.1 -
          α * -s * (u (-ξ)).2.2 - 2 * (u (-ξ)).2.1 * (u (-ξ)).2.2 * Real.cos (u (-ξ)).1) * -1) ξ :=
      hq.comp ξ hneg
    refine hc.congr_deriv ?_
    simp only [spinFlipReflectSol_apply, Real.cos_pi_sub]
    rw [show 1 + ccp * -Real.cos (u (-ξ)).1 = 1 + -ccp * Real.cos (u (-ξ)).1 by ring, neg_div]
    ring

/-- Combined spin-flip and spatial reflection is a bijection between coherent ODE solutions at
`(α, β, ccp, h, μ, s, Ω)` and at `(α, -β, -ccp, -h, μ, -s, -Ω)`. -/
theorem isCoherent2Sol_spinFlipReflectSol_iff (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) :
    IsCoherent2Sol α β ccp h μ s Ω (spinFlipReflectSol u) ↔
      IsCoherent2Sol α (-β) (-ccp) (-h) μ (-s) (-Ω) u := by
  refine ⟨fun hu ↦ ?_, spinFlipReflectSol_isCoherent2Sol⟩
  have h := spinFlipReflectSol_isCoherent2Sol (α := α) (β := -β) (ccp := -ccp) (h := -h) (μ := μ)
    (s := -s) (Ω := -Ω) (by simpa only [neg_neg] using hu)
  rwa [spinFlipReflectSol_involutive] at h

/-- `spinFlipReflectSol` maps right-connecting domain walls at `(α, -β, -ccp, -h, μ, -s, -Ω)`
bijectively to right-connecting domain walls at `(α, β, ccp, h, μ, s, Ω)`. -/
theorem isRightDomainWall_spinFlipReflectSol_iff (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) :
    IsRightDomainWall α β ccp h μ s Ω (spinFlipReflectSol u) ↔
      IsRightDomainWall α (-β) (-ccp) (-h) μ (-s) (-Ω) u := by
  simp only [isRightDomainWall_iff, isCoherent2Sol_spinFlipReflectSol_iff,
    spinFlipReflectSol_apply]
  refine and_congr_right fun _ ↦ ?_
  have heq : ((fun ξ ↦ Real.pi - (u (-ξ)).1) ∘ fun x : ℝ ↦ -x) = fun ξ ↦ Real.pi - (u ξ).1 :=
    funext fun ξ ↦ by simp
  constructor
  · rintro ⟨hmem, hbot, htop⟩
    refine ⟨fun ξ ↦ ?_, ?_, ?_⟩
    · have hm := hmem (-ξ); simp only [neg_neg, Set.mem_Ioo] at hm ⊢; constructor <;> linarith
    · have h1 := (htop.comp tendsto_neg_atBot_atTop).const_sub Real.pi
      rw [heq] at h1; simpa only [sub_sub_cancel, sub_self] using h1
    · have h1 := (hbot.comp tendsto_neg_atTop_atBot).const_sub Real.pi
      rw [heq] at h1; simpa only [sub_sub_cancel, sub_zero] using h1
  · rintro ⟨hmem, hbot, htop⟩
    refine ⟨fun ξ ↦ ?_, ?_, ?_⟩
    · have hm := hmem (-ξ); simp only [Set.mem_Ioo] at hm ⊢; constructor <;> linarith
    · have h1 := (htop.comp tendsto_neg_atBot_atTop).const_sub Real.pi
      simpa only [Function.comp_def, sub_self] using h1
    · have h1 := (hbot.comp tendsto_neg_atTop_atBot).const_sub Real.pi
      simpa only [Function.comp_def, sub_zero] using h1

/-- `spinFlipReflectSol` fixes the explicit right-connecting homogeneous profile
`homDWProfile μ 1`. -/
@[simp] theorem spinFlipReflectSol_homDWProfile_one (μ : ℝ) :
    spinFlipReflectSol (homDWProfile μ 1) = homDWProfile μ 1 := by
  funext ξ
  simp only [spinFlipReflectSol_apply, homDWProfile_apply]
  refine Prod.ext ?_ rfl
  have hinv := Real.arctan_inv_of_pos (Real.exp_pos (1 * Real.sqrt (-μ) * -ξ))
  rw [← Real.exp_neg, show -(1 * Real.sqrt (-μ) * -ξ) = 1 * Real.sqrt (-μ) * ξ by ring] at hinv
  linarith

private lemma dist_flipParam5 (P5 Q5 : Param5) :
    dist (flipParam5 P5) (flipParam5 Q5) = dist P5 Q5 := by
  rcases P5 with ⟨c1, α1, β1, h1, μ1⟩; rcases Q5 with ⟨c2, α2, β2, h2, μ2⟩
  simp [flipParam5_apply, Prod.dist_eq, dist_neg_neg]

private lemma dist_spinFlipReflectSol (u v : ℝ → ℝ × ℝ × ℝ) (ξ : ℝ) :
    dist (spinFlipReflectSol u ξ) (spinFlipReflectSol v ξ) = dist (u (-ξ)) (v (-ξ)) := by
  simp only [spinFlipReflectSol_apply, Prod.dist_eq, Real.dist_eq]
  congr 1
  rw [show Real.pi - (u (-ξ)).1 - (Real.pi - (v (-ξ)).1) = -((u (-ξ)).1 - (v (-ξ)).1) by ring,
    abs_neg]

private lemma dist_neg_right_eq (a b : ℝ) : dist (-a) b = dist a (-b) := by
  rw [← dist_neg_neg (-a) b, neg_neg]

private lemma spinFlipReflectSol_translateSol (ξ₀ : ℝ) (u : ℝ → ℝ × ℝ × ℝ) :
    spinFlipReflectSol (translateSol ξ₀ u) = translateSol (-ξ₀) (spinFlipReflectSol u) := by
  funext ξ
  simp only [spinFlipReflectSol_apply, translateSol_apply]
  rw [show -(ξ + -ξ₀) = -ξ + ξ₀ by ring]

private lemma spatialReflectSol_translateSol (ξ₀ : ℝ) (u : ℝ → ℝ × ℝ × ℝ) :
    spatialReflectSol (translateSol ξ₀ u) = translateSol (-ξ₀) (spatialReflectSol u) := by
  funext ξ
  simp only [spatialReflectSol_apply, translateSol_apply]
  rw [show -(ξ + -ξ₀) = -ξ + ξ₀ by ring]

private lemma E0Saddle_EPiSaddleCodim2_flip (P5 : Param5) (sΩ : ℝ × ℝ) :
    let P := mergeParam P5 sΩ
    let Pf := mergeParam (flipParam5 P5) (-sΩ.1, -sΩ.2)
    (0, (EPiSaddleCodim2 Pf).2.1, (EPiSaddleCodim2 Pf).2.2) = E0Saddle P ∧
      (Real.pi, (E0Saddle Pf).2.1, (E0Saddle Pf).2.2) = EPiSaddleCodim2 P := by
  rcases P5 with ⟨c, α, β, h, μ⟩; rcases sΩ with ⟨s, Ω⟩
  dsimp only
  have hB : chartB α (-s) = -chartB α s := by simp [chartB_apply]
  have hC1 : chartC α (-β) (-c) (-h) μ (-Ω) Real.pi = -chartC α β c h μ Ω 0 := by
    have hr : (-h - -Ω + 1 * μ : ℝ) = -(h - Ω + -1 * μ) := by ring
    have hi : (α * -Ω - -β / (1 - 1 * -c) : ℝ) = -(α * Ω - β / (1 - -1 * c)) := by
      rw [show 1 - 1 * -c = 1 - -1 * c by ring, neg_div]; ring
    simp only [chartC_apply, chartA_apply, Real.cos_pi, Real.cos_zero, neg_neg, hr, hi]
    push_cast; ring
  have hC2 : chartC α (-β) (-c) (-h) μ (-Ω) 0 = -chartC α β c h μ Ω Real.pi := by
    have hr : (-h - -Ω + -1 * μ : ℝ) = -(h - Ω + 1 * μ) := by ring
    have hi : (α * -Ω - -β / (1 - -1 * -c) : ℝ) = -(α * Ω - β / (1 - 1 * c)) := by
      rw [show 1 - -1 * -c = 1 - 1 * c by ring, neg_div]; ring
    simp only [chartC_apply, chartA_apply, Real.cos_pi, Real.cos_zero, neg_neg, hr, hi]
    push_cast; ring
  have hD1 : chartDiscr α (-β) (-c) (-h) μ (-s) (-Ω) Real.pi = chartDiscr α β c h μ s Ω 0 := by
    simp only [chartDiscr_apply, chartA_apply, Real.cos_pi, Real.cos_zero, neg_neg, hC1, hB,
      neg_sq]; push_cast; ring
  have hD2 : chartDiscr α (-β) (-c) (-h) μ (-s) (-Ω) 0 = chartDiscr α β c h μ s Ω Real.pi := by
    simp only [chartDiscr_apply, chartA_apply, Real.cos_pi, Real.cos_zero, neg_neg, hC2, hB,
      neg_sq]; push_cast; ring
  have hz1 : zPiSaddleCodim2 α (-β) (-c) (-h) μ (-s) (-Ω) = z0Saddle α β c h μ s Ω := by
    simp only [zPiSaddleCodim2_apply, z0Saddle_apply, hB, neg_neg, hD1]
  have hz2 : z0Saddle α (-β) (-c) (-h) μ (-s) (-Ω) = zPiSaddleCodim2 α β c h μ s Ω := by
    simp only [zPiSaddleCodim2_apply, z0Saddle_apply, hB, hD2]
  constructor
  · simp only [EPiSaddleCodim2_apply, E0Saddle_apply, flipParam5_apply, mergeParam_apply, hz1]
  · simp only [EPiSaddleCodim2_apply, E0Saddle_apply, flipParam5_apply, mergeParam_apply, hz2]

/-- The lower codimension-2 applied-field interval $h_\ast < h_0 \le \beta_0 / \alpha_0$ maps under
$(\beta_0, h_0) \mapsto (-\beta_0, -h_0)$ into the upper codimension-2 interval
$-\beta_0 / \alpha_0 \le -h_0 < h^\ast(\alpha_0, -\beta_0, \mu_0)$. -/
theorem codim2_lower_to_upper {α₀ β₀ h₀ μ₀ : ℝ}
    (hh_lo : hLowerThreshold α₀ β₀ μ₀ < h₀) (hh_hi : h₀ ≤ β₀ / α₀) :
    -β₀ / α₀ ≤ -h₀ ∧ -h₀ < hUpperThreshold α₀ (-β₀) μ₀ := by
  simp only [hLowerThreshold_apply, hUpperThreshold_apply] at hh_lo ⊢
  constructor
  · rw [neg_div]; linarith
  · rw [neg_div]; linarith

/-- Smooth implicit parameter selection `(s*, Ω*)` in the lower codimension-2 regime
$h_\ast(\alpha_0, \beta_0, \mu_0) < h_0 \le \beta_0 / \alpha_0$ ($-2\sqrt{-\mu_0}/\alpha_0 <
s_0 \le 0$), obtained by applying `codim2SelectSO` at $(\alpha_0, -\beta_0, -h_0, \mu_0)$ via
`flipParam5` and negating $(s, \Omega)$. -/
noncomputable def codim2LeftSelectSO (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hh_lo : hLowerThreshold α₀ β₀ μ₀ < h₀) (hh_hi : h₀ ≤ β₀ / α₀) (P5 : Param5) : ℝ × ℝ :=
  let hs := (codim2_iff_s0Param hα₀ hμ₀).mp (codim2_lower_to_upper hh_lo hh_hi)
  let p := codim2SelectSO α₀ (-β₀) (-h₀) μ₀ hα₀ hμ₀ hs.1 hs.2 (flipParam5 P5)
  (-p.1, -p.2)

/-- Unapplied equation lemma for `codim2LeftSelectSO`. -/
theorem codim2LeftSelectSO_def (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hh_lo : hLowerThreshold α₀ β₀ μ₀ < h₀) (hh_hi : h₀ ≤ β₀ / α₀) :
    codim2LeftSelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hh_lo hh_hi = fun P5 ↦
      let hs := (codim2_iff_s0Param hα₀ hμ₀).mp (codim2_lower_to_upper hh_lo hh_hi)
      let p := codim2SelectSO α₀ (-β₀) (-h₀) μ₀ hα₀ hμ₀ hs.1 hs.2 (flipParam5 P5)
      (-p.1, -p.2) := by rfl

/-- Pointwise evaluation of `codim2LeftSelectSO`. -/
@[simp] theorem codim2LeftSelectSO_apply (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hh_lo : hLowerThreshold α₀ β₀ μ₀ < h₀) (hh_hi : h₀ ≤ β₀ / α₀) (P5 : Param5) :
    codim2LeftSelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hh_lo hh_hi P5 =
      let hs := (codim2_iff_s0Param hα₀ hμ₀).mp (codim2_lower_to_upper hh_lo hh_hi)
      let p := codim2SelectSO α₀ (-β₀) (-h₀) μ₀ hα₀ hμ₀ hs.1 hs.2 (flipParam5 P5)
      (-p.1, -p.2) := by rfl

/-- Smooth left-moving codimension-2 domain wall family in the lower regime
$h_\ast(\alpha_0, \beta_0, \mu_0) < h_0 \le \beta_0 / \alpha_0$, obtained by applying
`spinFlipReflectSol` to `codim2DW` at `flipParam5 P5`. -/
noncomputable def codim2LeftDW (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hh_lo : hLowerThreshold α₀ β₀ μ₀ < h₀) (hh_hi : h₀ ≤ β₀ / α₀) (P5 : Param5) :
    ℝ → ℝ × ℝ × ℝ :=
  let hs := (codim2_iff_s0Param hα₀ hμ₀).mp (codim2_lower_to_upper hh_lo hh_hi)
  spinFlipReflectSol (codim2DW α₀ (-β₀) (-h₀) μ₀ hα₀ hμ₀ hs.1 hs.2 (flipParam5 P5))

/-- Unapplied equation lemma for `codim2LeftDW`. -/
theorem codim2LeftDW_def (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hh_lo : hLowerThreshold α₀ β₀ μ₀ < h₀) (hh_hi : h₀ ≤ β₀ / α₀) :
    codim2LeftDW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hh_lo hh_hi = fun P5 ↦
      let hs := (codim2_iff_s0Param hα₀ hμ₀).mp (codim2_lower_to_upper hh_lo hh_hi)
      spinFlipReflectSol (codim2DW α₀ (-β₀) (-h₀) μ₀ hα₀ hμ₀ hs.1 hs.2 (flipParam5 P5)) := by rfl

/-- Pointwise evaluation of `codim2LeftDW`. -/
@[simp] theorem codim2LeftDW_apply (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hh_lo : hLowerThreshold α₀ β₀ μ₀ < h₀) (hh_hi : h₀ ≤ β₀ / α₀) (P5 : Param5) (ξ : ℝ) :
    codim2LeftDW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hh_lo hh_hi P5 ξ =
      let hs := (codim2_iff_s0Param hα₀ hμ₀).mp (codim2_lower_to_upper hh_lo hh_hi)
      spinFlipReflectSol (codim2DW α₀ (-β₀) (-h₀) μ₀ hα₀ hμ₀ hs.1 hs.2 (flipParam5 P5)) ξ := by rfl

private lemma contDiff_flipParam5 : ContDiff ℝ (⊤ : ℕ∞) flipParam5 := by
  rw [flipParam5_def]
  have c1 : ContDiff ℝ (⊤ : ℕ∞) (fun P : Param5 ↦ P.1) := contDiff_fst
  have c2 : ContDiff ℝ (⊤ : ℕ∞) (fun P : Param5 ↦ P.2.1) := contDiff_fst.comp contDiff_snd
  have c3 : ContDiff ℝ (⊤ : ℕ∞) (fun P : Param5 ↦ P.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have c4 : ContDiff ℝ (⊤ : ℕ∞) (fun P : Param5 ↦ P.2.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have c5 : ContDiff ℝ (⊤ : ℕ∞) (fun P : Param5 ↦ P.2.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  exact c1.neg.prodMk (c2.prodMk (c3.neg.prodMk (c4.neg.prodMk c5)))

/-- Left-moving codimension-2 theorem (`theo:codim2` on the lower applied-field interval
$h_\ast(\alpha_0, \beta_0, \mu_0) < h_0 \le \beta_0 / \alpha_0$, i.e.
$-2\sqrt{-\mu_0} / \alpha_0 < s_0 \le 0$): by the combined spin-flip and spatial-reflection
symmetry `spinFlipReflectSol`, `homDWProfile μ₀ 1` lies in a $C^\infty$ locally unique family of
flat left-moving right-connecting domain walls with $C^\infty$ selected speed and frequency
`codim2LeftSelectSO` near `(s₀, Ω₀)`, converging to `(E0Saddle, EPiSaddleCodim2)`, lifting to LLGS
PDE solutions, and inhomogeneous whenever $\beta \neq 0$ and $c_p \neq 0$. -/
theorem theo_codim2_left {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hh_lo : hLowerThreshold α₀ β₀ μ₀ < h₀) (hh_hi : h₀ ≤ β₀ / α₀) :
    let sel := codim2LeftSelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hh_lo hh_hi
    let dw := codim2LeftDW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hh_lo hh_hi
    (-2 * Real.sqrt (-μ₀) / α₀ < s0Param α₀ β₀ h₀ μ₀ ∧ s0Param α₀ β₀ h₀ μ₀ ≤ 0) ∧
      sel (baseParam5 α₀ β₀ h₀ μ₀) = (s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀) ∧
      ContDiffAt ℝ (⊤ : ℕ∞) sel (baseParam5 α₀ β₀ h₀ μ₀) ∧
      dw (baseParam5 α₀ β₀ h₀ μ₀) = homDWProfile μ₀ 1 ∧
      (∀ ξ, ContDiffAt ℝ (⊤ : ℕ∞) (fun P5 ↦ dw P5 ξ) (baseParam5 α₀ β₀ h₀ μ₀)) ∧
      ∃ δ5 > 0, ∃ δsΩ > 0, ∃ δ_loc > 0, ∀ P5 ∈ Metric.ball (baseParam5 α₀ β₀ h₀ μ₀) δ5,
        let P := mergeParam P5 (sel P5)
        let u := dw P5
        (IsRightDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u ∧
          IsFlatDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u) ∧
        (Tendsto u atBot (𝓝 (E0Saddle P)) ∧ Tendsto u atTop (𝓝 (EPiSaddleCodim2 P))) ∧
        (P5.2.2.1 ≠ 0 ∧ P5.1 ≠ 0 → IsInhomogeneousDomainWall
          P5.2.1 P5.2.2.1 P5.1 P5.2.2.2.1 P5.2.2.2.2 (sel P5).1 (sel P5).2 u) ∧
        (∃ ϕ : ℝ → ℝ, (∀ ξ, HasDerivAt ϕ (u ξ).2.2 ξ) ∧ IsLLGSSolution
          P5.2.1 P5.2.2.1 P5.1 P5.2.2.2.1 P5.2.2.2.2 (coherentAnsatz (sel P5).1 (sel P5).2 u ϕ)) ∧
        (∀ s Ω : ℝ, (s, Ω) ∈ Metric.ball (s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀) δsΩ →
          ∀ v : ℝ → ℝ × ℝ × ℝ,
            IsCoherent2Sol P5.2.1 P5.2.2.1 P5.1 P5.2.2.2.1 P5.2.2.2.2 s Ω v →
            (∀ ξ, dist (v ξ) (homDWProfile μ₀ 1 ξ) < δ_loc) →
            (s, Ω) = sel P5 ∧ ∃! ξ₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), translateSol ξ₀ v = u) := by
  dsimp only
  have hup := codim2_lower_to_upper hh_lo hh_hi
  have hs_up := (codim2_iff_s0Param hα₀ hμ₀).mp hup
  have hs_neg : s0Param α₀ (-β₀) (-h₀) μ₀ = -s0Param α₀ β₀ h₀ μ₀ := by
    simp only [s0Param_apply]; ring
  have hΩ_neg : omega0Param α₀ (-β₀) (-h₀) = -omega0Param α₀ β₀ h₀ := by
    simp only [omega0Param_apply]; ring
  have hbase_flip : flipParam5 (baseParam5 α₀ β₀ h₀ μ₀) = baseParam5 α₀ (-β₀) (-h₀) μ₀ := by
    simp [flipParam5_apply]
  obtain ⟨hsel0, hsel_cd, hdw0, hdw_cd, δ5, hδ5, δsΩ, hδsΩ, δ_loc, hδ_loc, hmain⟩ :=
    theo_codim2 hα₀ hμ₀ hup.1 hup.2
  have hs_bounds : -2 * Real.sqrt (-μ₀) / α₀ < s0Param α₀ β₀ h₀ μ₀ ∧ s0Param α₀ β₀ h₀ μ₀ ≤ 0 := by
    rw [hs_neg] at hs_up
    have hneg_div : -(2 * Real.sqrt (-μ₀) / α₀) = -2 * Real.sqrt (-μ₀) / α₀ := by ring
    exact ⟨by linarith [hs_up.2], by linarith [hs_up.1]⟩
  refine ⟨hs_bounds, ?_, ?_, ?_, ?_, min δ5 1, lt_min hδ5 zero_lt_one, δsΩ, hδsΩ, δ_loc, hδ_loc,
    fun P5 hP5 ↦ ?_⟩
  · rw [codim2LeftSelectSO_apply]; dsimp only
    rw [hbase_flip, hsel0, hs_neg, hΩ_neg, neg_neg, neg_neg]
  · rw [codim2LeftSelectSO_def]
    have hcomp := cdAt_comp (contDiff_flipParam5.contDiffAt) hsel_cd hbase_flip
    exact hcomp.fst.neg.prodMk hcomp.snd.neg
  · rw [codim2LeftDW_def]; dsimp only
    rw [hbase_flip, hdw0, spinFlipReflectSol_homDWProfile_one]
  · intro ξ
    have hcomp := cdAt_comp (contDiff_flipParam5.contDiffAt) (hdw_cd (-ξ)) hbase_flip
    simp_rw [codim2LeftDW_apply, spinFlipReflectSol_apply]
    exact ((contDiffAt_const (c := Real.pi)).sub hcomp.fst).prodMk
      (hcomp.snd.fst.prodMk hcomp.snd.snd)
  · have hPf_ball : flipParam5 P5 ∈ Metric.ball (baseParam5 α₀ (-β₀) (-h₀) μ₀) δ5 := by
      rw [Metric.mem_ball, ← hbase_flip, dist_flipParam5]
      exact (Metric.mem_ball.mp hP5).trans_le (min_le_left _ _)
    obtain ⟨⟨hrdw_f, _⟩, ⟨hbot_f, htop_f⟩, _, _, hU_f⟩ := hmain (flipParam5 P5) hPf_ball
    set P := mergeParam P5 (codim2LeftSelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hh_lo hh_hi P5)
    set u := codim2LeftDW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hh_lo hh_hi P5
    have hrdw : IsRightDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
        P.2.2.2.2.2.2 u := by
      rw [show u = spinFlipReflectSol (codim2DW α₀ (-β₀) (-h₀) μ₀ hα₀ hμ₀ hs_up.1 hs_up.2
        (flipParam5 P5)) from rfl, isRightDomainWall_spinFlipReflectSol_iff]
      simpa only [P, codim2LeftSelectSO_apply, mergeParam_apply, flipParam5_apply,
        codim2Param7_apply, neg_neg] using hrdw_f
    have hpf : mergeParam (flipParam5 P5)
        (-(codim2LeftSelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hh_lo hh_hi P5).1,
         -(codim2LeftSelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hh_lo hh_hi P5).2) =
        codim2Param7 α₀ (-β₀) (-h₀) μ₀ hα₀ hμ₀ hs_up.1 hs_up.2 (flipParam5 P5) := by
      simp [codim2LeftSelectSO_apply, codim2Param7_apply]
    have hmap_cont : Continuous (fun w : ℝ × ℝ × ℝ ↦ (Real.pi - w.1, w.2.1, w.2.2)) :=
      (continuous_const.sub continuous_fst).prodMk
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))
    have hbot : Tendsto u atBot (𝓝 (E0Saddle P)) := by
      have h1 := (hmap_cont.tendsto _).comp (htop_f.comp tendsto_neg_atBot_atTop)
      have heq := (E0Saddle_EPiSaddleCodim2_flip P5
        (codim2LeftSelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hh_lo hh_hi P5)).1
      rw [hpf] at heq
      have hpi : Real.pi - (EPiSaddleCodim2
          (codim2Param7 α₀ (-β₀) (-h₀) μ₀ hα₀ hμ₀ hs_up.1 hs_up.2 (flipParam5 P5))).1 = 0 := by
        simp [EPiSaddleCodim2_apply]
      simpa only [u, codim2LeftDW_def, spinFlipReflectSol_def, Function.comp_def, hpi, heq] using h1
    have htop : Tendsto u atTop (𝓝 (EPiSaddleCodim2 P)) := by
      have h1 := (hmap_cont.tendsto _).comp (hbot_f.comp tendsto_neg_atTop_atBot)
      have heq := (E0Saddle_EPiSaddleCodim2_flip P5
        (codim2LeftSelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hh_lo hh_hi P5)).2
      rw [hpf] at heq
      have h0 : Real.pi - (E0Saddle
          (codim2Param7 α₀ (-β₀) (-h₀) μ₀ hα₀ hμ₀ hs_up.1 hs_up.2 (flipParam5 P5))).1 = Real.pi :=
        by simp [E0Saddle_apply]
      simpa only [u, codim2LeftDW_def, spinFlipReflectSol_def, Function.comp_def, h0, heq] using h1
    have hflat : IsFlatDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
        P.2.2.2.2.2.2 u :=
      (isFlatDomainWall_iff _ _ _ _ _ _ _ _).mpr
        ⟨(isDomainWall_iff _ _ _ _ _ _ _ _).mpr (Or.inl hrdw),
          (hasAbsLimitInExtReal_iff _ _).mpr (Or.inl ⟨|(E0Saddle P).2.2|,
            ((continuous_abs.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hbot⟩),
          (hasAbsLimitInExtReal_iff _ _).mpr (Or.inl ⟨|(EPiSaddleCodim2 P).2.2|,
            ((continuous_abs.comp (continuous_snd.comp continuous_snd)).tendsto _).comp htop⟩)⟩
    have hccp : P5.1 ∈ Set.Ioo (-1 : ℝ) 1 := mem_Ioo_neg_one_one_of_ball (min_le_right _ _) hP5
    have hsol := ((isRightDomainWall_iff _ _ _ _ _ _ _ _).mp hrdw).1
    have hdw := (isDomainWall_iff _ _ _ _ _ _ _ _).mpr (Or.inl hrdw)
    refine ⟨⟨hrdw, hflat⟩, ⟨hbot, htop⟩, fun ⟨hβ, hccp_ne⟩ ↦ ?_, ?_,
      fun s Ω hsΩ v hv_sol hv_dist ↦ ?_⟩
    · simpa [P, mergeParam_apply] using
        hdw.isInhomogeneousDomainWall_of_ccp_ne_zero
          (by simpa [P, mergeParam_apply] using hβ) (by simpa [P, mergeParam_apply] using hccp)
          (by simpa [P, mergeParam_apply] using hccp_ne)
    · simpa [P, mergeParam_apply] using
        exists_llgs_lift_of_isCoherent2Sol (by simpa [P, mergeParam_apply] using hccp) hsol
    · have hsΩ_f : (-s, -Ω) ∈
          Metric.ball (s0Param α₀ (-β₀) (-h₀) μ₀, omega0Param α₀ (-β₀) (-h₀)) δsΩ := by
        rw [Metric.mem_ball] at hsΩ ⊢
        rw [hs_neg, hΩ_neg]
        simpa [Prod.dist_eq, dist_neg_neg] using hsΩ
      have hv_sol_f : IsCoherent2Sol (flipParam5 P5).2.1 (flipParam5 P5).2.2.1 (flipParam5 P5).1
          (flipParam5 P5).2.2.2.1 (flipParam5 P5).2.2.2.2 (-s) (-Ω)
          (spinFlipReflectSol v) := by
        have h1 := (isCoherent2Sol_spinFlipReflectSol_iff P5.2.1 P5.2.2.1 P5.1 P5.2.2.2.1
          P5.2.2.2.2 s Ω (spinFlipReflectSol v)).mp
        rw [spinFlipReflectSol_involutive] at h1
        exact h1 hv_sol
      have hv_dist_f : ∀ ξ, dist (spinFlipReflectSol v ξ) (homDWProfile μ₀ 1 ξ) < δ_loc :=
        fun ξ ↦ by
          rw [← spinFlipReflectSol_homDWProfile_one μ₀, dist_spinFlipReflectSol]
          exact hv_dist (-ξ)
      obtain ⟨hsΩ_eq, ξf, ⟨hξf_mem, hξf_eq⟩, hξf_uniq⟩ := hU_f (-s, -Ω) hsΩ_f
        (spinFlipReflectSol v) hv_sol_f hv_dist_f
      refine ⟨?_, -ξf, ⟨⟨by linarith [hξf_mem.2], by linarith [hξf_mem.1]⟩, ?_⟩,
        fun ξ' ⟨hξ'_mem, hξ'_eq⟩ ↦ ?_⟩
      · rw [codim2LeftSelectSO_apply]; dsimp only
        exact Prod.ext (by linarith [congrArg Prod.fst hsΩ_eq])
          (by linarith [congrArg Prod.snd hsΩ_eq])
      · have h1 := congrArg spinFlipReflectSol hξf_eq
        rw [spinFlipReflectSol_translateSol, spinFlipReflectSol_involutive] at h1
        exact h1
      · have hneg_eq : translateSol (-ξ') (spinFlipReflectSol v) =
            codim2DW α₀ (-β₀) (-h₀) μ₀ hα₀ hμ₀ hs_up.1 hs_up.2 (flipParam5 P5) := by
          have h1 := congrArg spinFlipReflectSol hξ'_eq
          rw [spinFlipReflectSol_translateSol] at h1
          simpa only [u, codim2LeftDW_def, spinFlipReflectSol_involutive] using h1
        have hmem' : -ξ' ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
          ⟨by linarith [hξ'_mem.2], by linarith [hξ'_mem.1]⟩
        linarith [hξf_uniq (-ξ') ⟨hmem', hneg_eq⟩]

/-- Direct spatial reflection of Theorem 3 (`theo_codim2`): on the upper interval
$\beta_0 / \alpha_0 \le h_0 < h^\ast(\alpha_0, \beta_0, \mu_0)$, applying `spatialReflectSol`
yields a $C^\infty$ locally unique family of flat left-connecting (`IsLeftDomainWall`),
left-moving ($s = -s^\ast \approx -s_0 \le 0$) domain walls near `homDWProfile μ₀ (-1)`. -/
theorem theo_codim2_spatialReflect {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hh_lo : β₀ / α₀ ≤ h₀) (hh_hi : h₀ < hUpperThreshold α₀ β₀ μ₀) :
    let hs₀ := (codim2_iff_s0Param hα₀ hμ₀).mp ⟨hh_lo, hh_hi⟩
    let sel := fun P5 ↦
      let p := codim2SelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀.1 hs₀.2 P5; (-p.1, p.2)
    let dw := fun P5 ↦ spatialReflectSol (codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀.1 hs₀.2 P5)
    sel (baseParam5 α₀ β₀ h₀ μ₀) = (-s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀) ∧
      ContDiffAt ℝ (⊤ : ℕ∞) sel (baseParam5 α₀ β₀ h₀ μ₀) ∧
      dw (baseParam5 α₀ β₀ h₀ μ₀) = homDWProfile μ₀ (-1) ∧
      (∀ ξ, ContDiffAt ℝ (⊤ : ℕ∞) (fun P5 ↦ dw P5 ξ) (baseParam5 α₀ β₀ h₀ μ₀)) ∧
      ∃ δ5 > 0, ∃ δsΩ > 0, ∃ δ_loc > 0, ∀ P5 ∈ Metric.ball (baseParam5 α₀ β₀ h₀ μ₀) δ5,
        let P := mergeParam P5 (sel P5)
        let u := dw P5
        (IsLeftDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u ∧
          IsFlatDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u) ∧
        (P5.1 ≠ 0 → P5.2.2.1 ≠ 0 →
          IsInhomogeneousDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
            P.2.2.2.2.2.2 u) ∧
        (∃ ϕ : ℝ → ℝ,
          IsLLGSSolution P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
            (coherentAnsatz P.2.2.2.2.2.1 P.2.2.2.2.2.2 u ϕ) ∧
          (∀ ξ, HasDerivAt ϕ (u ξ).2.2 ξ)) ∧
        (∀ sΩ ∈ Metric.ball (-s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀) δsΩ,
          ∀ v : ℝ → ℝ × ℝ × ℝ,
            IsCoherent2Sol P5.2.1 P5.2.2.1 P5.1 P5.2.2.2.1 P5.2.2.2.2 sΩ.1 sΩ.2 v →
            (∀ ξ, dist (v ξ) (homDWProfile μ₀ (-1) ξ) < δ_loc) →
            sΩ = sel P5 ∧
              ∃! ξ₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), translateSol ξ₀ v = u) := by
  dsimp only
  set hs₀ := (codim2_iff_s0Param hα₀ hμ₀).mp ⟨hh_lo, hh_hi⟩
  obtain ⟨hsel0, hsel_cd, hdw0, hdw_cd, δ5, hδ5, δsΩ, hδsΩ, δ_loc, hδ_loc, hmain⟩ :=
    theo_codim2 hα₀ hμ₀ hh_lo hh_hi
  refine ⟨by rw [hsel0], hsel_cd.fst.neg.prodMk hsel_cd.snd,
    by rw [hdw0, spatialReflectSol_homDWProfile], fun ξ ↦ ?_,
    min δ5 1, lt_min hδ5 zero_lt_one, δsΩ, hδsΩ, δ_loc, hδ_loc, fun P5 hP5 ↦ ?_⟩
  · simp_rw [spatialReflectSol_apply]
    exact (hdw_cd (-ξ)).fst.prodMk ((hdw_cd (-ξ)).snd.fst.neg.prodMk (hdw_cd (-ξ)).snd.snd.neg)
  · have hP5' : P5 ∈ Metric.ball (baseParam5 α₀ β₀ h₀ μ₀) δ5 :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hP5).trans_le (min_le_left _ _))
    obtain ⟨⟨hrdw, hflat⟩, _, _, _, hU⟩ := hmain P5 hP5'
    simp only [codim2Param7_apply, mergeParam_apply] at hrdw hflat ⊢
    have hldw := (isLeftDomainWall_spatialReflectSol_iff _ _ _ _ _ _ _ _).mpr hrdw
    have hflat' := (isFlatDomainWall_spatialReflectSol_iff _ _ _ _ _ _ _ _).mpr hflat
    have hccp : P5.1 ∈ Set.Ioo (-1 : ℝ) 1 := mem_Ioo_neg_one_one_of_ball (min_le_right _ _) hP5
    have hsol := ((isLeftDomainWall_iff _ _ _ _ _ _ _ _).mp hldw).1
    have hdw := (isDomainWall_iff _ _ _ _ _ _ _ _).mpr (Or.inr hldw)
    obtain ⟨ϕ, hϕ, hllgs⟩ := exists_llgs_lift_of_isCoherent2Sol hccp hsol
    refine ⟨⟨hldw, hflat'⟩, fun hccp_ne hβ ↦ hdw.isInhomogeneousDomainWall_of_ccp_ne_zero
        hβ hccp hccp_ne, ⟨ϕ, hllgs, hϕ⟩,
      fun sΩ hsΩ v hv_sol hv_dist ↦ ?_⟩
    have hsΩ' : (-sΩ.1, sΩ.2) ∈ Metric.ball (s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀) δsΩ := by
      rw [Metric.mem_ball, Prod.dist_eq] at hsΩ ⊢
      rwa [dist_neg_right_eq]
    have hv_sol' : IsCoherent2Sol P5.2.1 P5.2.2.1 P5.1 P5.2.2.2.1 P5.2.2.2.2 (-sΩ.1) sΩ.2
        (spatialReflectSol v) :=
      (isCoherent2Sol_spatialReflectSol_iff _ _ _ _ _ _ _ _).mpr hv_sol
    have hv_dist' : ∀ ξ, dist (spatialReflectSol v ξ) (homDWProfile μ₀ 1 ξ) < δ_loc := fun ξ ↦ by
      have h1 := hv_dist (-ξ)
      rw [← spatialReflectSol_homDWProfile] at h1
      simpa only [spatialReflectSol_apply, Prod.dist_eq, neg_neg, dist_neg_right_eq] using h1
    obtain ⟨hsΩ_eq, ξ₀, ⟨hξ₀_mem, hξ₀_eq⟩, hξ₀_uniq⟩ :=
      hU (-sΩ.1, sΩ.2) hsΩ' (spatialReflectSol v) hv_sol' hv_dist'
    refine ⟨Prod.ext (by linarith [congrArg Prod.fst hsΩ_eq])
        (by simpa using congrArg Prod.snd hsΩ_eq),
      -ξ₀, ⟨⟨by linarith [hξ₀_mem.2], by linarith [hξ₀_mem.1]⟩, ?_⟩,
      fun ξ' ⟨hξ'_mem, hξ'_eq⟩ ↦ ?_⟩
    · have h1 := congrArg spatialReflectSol hξ₀_eq
      rw [spatialReflectSol_translateSol, spatialReflectSol_involutive] at h1
      exact h1
    · have h1 := congrArg spatialReflectSol hξ'_eq
      rw [spatialReflectSol_translateSol, spatialReflectSol_involutive] at h1
      have hmem' : -ξ' ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
        ⟨by linarith [hξ'_mem.2], by linarith [hξ'_mem.1]⟩
      linarith [hξ₀_uniq (-ξ') ⟨hmem', h1⟩]

/-! ### 4. Explicit `β = 0` Homogeneity Counterexample Witness (`main.tex:672`) -/

/-- Explicit counterexample witness showing that the hypothesis $\beta \neq 0$ is strictly
necessary for the $c_p \neq 0$ inhomogeneity claim of Theorem 3 (`theo:codim2`, `main.tex:672`).
At the codimension-2 parameter set $(\alpha_0, \beta_0, h_0, \mu_0) = (1, 0, 1, -1)$ (where
$0 = \beta_0 / \alpha_0 \le h_0 = 1 < 4 = h^\ast(1, 0, -1)$), for all sufficiently small $c_p$
(including nonzero $c_p$), `codim2SelectSO` remains constant at $(s_0, \Omega_0) = (1/2, 1/2)$ and
`codim2DW` equals `homDWProfile (-1) 1`, which is homogeneous (`¬IsInhomogeneousDomainWall`). -/
theorem theo_codim2_beta_zero_counterexample :
    let hα : (0 : ℝ) < 1 := zero_lt_one
    let hμ : (-1 : ℝ) < 0 := by norm_num
    let hh_lo : (0 : ℝ) / 1 ≤ 1 := by norm_num
    let hh_hi : (1 : ℝ) < hUpperThreshold 1 0 (-1) := by
      rw [hUpperThreshold_apply]; norm_num
    let hs₀ := (codim2_iff_s0Param hα hμ).mp ⟨hh_lo, hh_hi⟩
    ∃ δ > 0, ∀ ccp : ℝ, |ccp| < δ →
      codim2SelectSO 1 0 1 (-1) hα hμ hs₀.1 hs₀.2 (ccp, 1, 0, 1, -1) =
          (s0Param 1 0 1 (-1), omega0Param 1 0 1) ∧
        codim2DW 1 0 1 (-1) hα hμ hs₀.1 hs₀.2 (ccp, 1, 0, 1, -1) = homDWProfile (-1) 1 ∧
        IsHomogeneousDomainWall 1 0 ccp 1 (-1) (s0Param 1 0 1 (-1)) (omega0Param 1 0 1)
          (codim2DW 1 0 1 (-1) hα hμ hs₀.1 hs₀.2 (ccp, 1, 0, 1, -1)) ∧
        ¬IsInhomogeneousDomainWall 1 0 ccp 1 (-1) (s0Param 1 0 1 (-1)) (omega0Param 1 0 1)
          (codim2DW 1 0 1 (-1) hα hμ hs₀.1 hs₀.2 (ccp, 1, 0, 1, -1)) := by
  dsimp only
  have hα : (0 : ℝ) < 1 := zero_lt_one
  have hμ : (-1 : ℝ) < 0 := by norm_num
  have hh_lo : (0 : ℝ) / 1 ≤ 1 := by norm_num
  have hh_hi : (1 : ℝ) < hUpperThreshold 1 0 (-1) := by rw [hUpperThreshold_apply]; norm_num
  set hs₀ := (codim2_iff_s0Param hα hμ).mp ⟨hh_lo, hh_hi⟩
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff.mp (codim2_beta_zero_exact hα hμ hs₀.1 hs₀.2)
  refine ⟨δ, hδ, fun ccp hccp ↦ ?_⟩
  have hdist : dist ccp 0 < δ := by simpa [Real.dist_eq] using hccp
  obtain ⟨hsel, hdw, hhom⟩ := hball hdist
  refine ⟨hsel, hdw, hhom, ?_⟩
  rw [hdw, isInhomogeneousDomainWall_iff]
  rintro ⟨_, ξ, hq⟩
  exact hq (by simp [homDWProfile_apply])

end Papers.arxiv_1907_07470

end
