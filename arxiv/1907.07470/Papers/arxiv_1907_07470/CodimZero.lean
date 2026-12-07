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
public import Papers.arxiv_1907_07470.RightFlowAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Theorem 1 (Codimension-0), Corollary 1 (Transition), Reflection Symmetries, and LLG Corollary

This module completes the formalization of Theorem 1 (`theo:codim0`, `main.tex:634-644`), Corollary
1 (`cor:transition`, `main.tex:648-654`, with both amended conditions), the left-moving and
spatial-reflection codimension-0 symmetries, the LLG ($\beta = 0$) flat inhomogeneous domain wall
corollary, and the $\beta = 0, c_p \neq 0$ counterexample witness for `arXiv:1907.07470v2`, proved
entirely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_07470.codim0DW`, `codim0DW_baseParam7`, `contDiffAt_codim0DW`: global glued
  codimension-0 / transition domain-wall family and its $C^\infty$ dependence on parameters.
* `Papers.arxiv_1907_07470.exists_coherentAnsatz_isLLGSSolution`: azimuthal antiderivative lift
  from any coherent-structure ODE solution with $c_p \in (-1, 1)$ to a classical unit-sphere LLGS
  PDE solution.
* `Papers.arxiv_1907_07470.theo_codim0`: full Theorem 1 in the right-moving codimension-0 regime
  $h_0 > h^\ast(\alpha_0, \beta_0, \mu_0)$ with $C^\infty$ smoothness, flatness, asymptotic
  convergence to $(Z^0_-, Z^\pi_-)$, local uniqueness up to small spatial shift, inhomogeneity, and
  PDE lift.
* `Papers.arxiv_1907_07470.flipParam7`, `codim0_lower_to_upper`, `codim0DWLeft`,
  `theo_codim0_left`, `theo_codim0_spatialReflect`: spin-flip + spatial-reflection symmetry
  covering the lower codimension-0 regime $h_0 < h_\ast(\alpha_0, \beta_0, \mu_0)$ and direct
  spatial-reflection symmetry producing left-connecting walls at $h_0 > h^\ast$.
* `Papers.arxiv_1907_07470.cor_transition_flat`, `cor_transition_center`: amended Corollary 1 at
  the transition threshold $h_0 = h^\ast(\alpha_0, \beta_0, \mu_0)$ for
  $\Omega < \beta^- / \alpha + s^2 / 2$ (flat) and $\Omega = \beta^- / \alpha + s^2 / 2$,
  $\Omega < h + \mu + \frac{s^2}{4}(1 - \alpha^2)$ (flat/non-flat Hamiltonian dichotomy).
* `Papers.arxiv_1907_07470.cor_llg_codim0_flat`: existence of a punctured $(s, \Omega)$
  neighborhood of inhomogeneous flat LLG ($\beta = 0$) domain walls solving `IsLLGSolution`.
* `Papers.arxiv_1907_07470.theo_codim0_beta_zero_ccp_counterexample`: explicit witness at
  $(\alpha, \beta, c_p, h, \mu) = (1, 0, 1/2, 5, -1)$ showing $\beta \neq 0$ is necessary for the
  $c_p \neq 0$ inhomogeneity claim in `main.tex:635, 641`.

## Source correspondence

* `main.tex`, Section 1 (lines 202–204), Section 3.1 (lines 574–586),
  and Section 3.2 (`theo:codim0`, `cor:transition`, lines 634–654, 683).

## Source notes

* In `main.tex:635, 641` (`arXiv:1907.07470v2`), Theorem 1 asserts
  that $c_p \neq 0$ yields inhomogeneous domain walls and a nonzero $c_p$-derivative of the
  $q$-equation without excluding $\beta = 0$; see `theo_codim0_beta_zero_ccp_counterexample`.
* In `main.tex:649, 653`, Corollary 1 prints the reversed inequality
  $\Omega > s^2 / 2 + \beta^- / \alpha$ and the sign typo $(1 + \alpha^2)$ instead of
  $\Omega < \beta^- / \alpha + s^2 / 2$ and $(1 - \alpha^2)$ (refuted in
  `RightFlowAsymptotics.cor_transition_paper_counterexample`); `cor_transition_flat` and
  `cor_transition_center` formalize the corrected statements.
-/

public section

namespace Papers.arxiv_1907_07470

open Filter Topology MeasureTheory Set
open scoped ContDiff

/-! ### 1. Glued Codimension-0 Trajectory Family and PDE Antiderivative Lift -/

/-- Glued global domain-wall trajectory joining `leftManifoldSol` on $(-\infty, 0]$ with the
forward parametric flow `rightFlowSol` on $(0, +\infty)$. -/
noncomputable def codim0DW (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) (P : Param7) : ℝ → ℝ × ℝ × ℝ :=
  glueTraj (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P)
    (rightFlowSol P (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P 0))

/-- Unapplied equation lemma for `codim0DW`. -/
theorem codim0DW_def (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ = fun P : Param7 ↦
      glueTraj (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P)
        (rightFlowSol P (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P 0)) := by rfl

/-- Pointwise evaluation of `codim0DW`. -/
@[simp] theorem codim0DW_apply (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) (P : Param7) (ξ : ℝ) :
    codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ =
      glueTraj (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P)
        (rightFlowSol P (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P 0)) ξ := by rfl

/-- At `baseParam7`, `codim0DW` recovers the explicit homogeneous domain wall `homDWProfile μ₀ 1`
globally on $\mathbb{R}$. -/
theorem codim0DW_baseParam7 {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ (baseParam7 α₀ β₀ h₀ μ₀) = homDWProfile μ₀ 1 := by
  have hsol := ((isRightDomainWall_iff _ _ _ _ _ _ _ _).mp
    (homDWProfile_one_isRightDomainWall (α := α₀) (β := β₀) (h := h₀) hμ₀).1).1
  have hsolP : IsCoherent2Sol (baseParam7 α₀ β₀ h₀ μ₀).2.1 (baseParam7 α₀ β₀ h₀ μ₀).2.2.1
      (baseParam7 α₀ β₀ h₀ μ₀).1 (baseParam7 α₀ β₀ h₀ μ₀).2.2.2.1
      (baseParam7 α₀ β₀ h₀ μ₀).2.2.2.2.1 (baseParam7 α₀ β₀ h₀ μ₀).2.2.2.2.2.1
      (baseParam7 α₀ β₀ h₀ μ₀).2.2.2.2.2.2 (homDWProfile μ₀ 1) := by
    simpa only [baseParam7_apply] using hsol
  funext ξ
  rw [codim0DW_apply]
  rcases le_or_gt ξ 0 with hle | hgt
  · rw [glueTraj_of_le hle, leftManifoldSol_baseParam7 hα₀ hμ₀ hs₀ hle]
  · rw [glueTraj_of_gt hgt, leftManifoldSol_baseParam7 hα₀ hμ₀ hs₀ le_rfl]
    exact rightFlowSol_eq_of_isCoherent2Sol (P := baseParam7 α₀ β₀ h₀ μ₀)
      (by simp [baseParam7_apply]) hsolP rfl ξ

/-- For every $\xi \in \mathbb{R}$, the parameter map $P \mapsto \mathrm{codim0DW}(\dots, P, \xi)$
is $C^\infty$ smooth at `baseParam7`. -/
theorem contDiffAt_codim0DW {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) (ξ : ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun P ↦ codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ)
      (baseParam7 α₀ β₀ h₀ μ₀) := by
  have hsol := ((isRightDomainWall_iff _ _ _ _ _ _ _ _).mp
    (homDWProfile_one_isRightDomainWall (α := α₀) (β := β₀) (h := h₀) hμ₀).1).1
  have hsolP : IsCoherent2Sol (baseParam7 α₀ β₀ h₀ μ₀).2.1 (baseParam7 α₀ β₀ h₀ μ₀).2.2.1
      (baseParam7 α₀ β₀ h₀ μ₀).1 (baseParam7 α₀ β₀ h₀ μ₀).2.2.2.1
      (baseParam7 α₀ β₀ h₀ μ₀).2.2.2.2.1 (baseParam7 α₀ β₀ h₀ μ₀).2.2.2.2.2.1
      (baseParam7 α₀ β₀ h₀ μ₀).2.2.2.2.2.2 (homDWProfile μ₀ 1) := by
    simpa only [baseParam7_apply] using hsol
  rcases le_or_gt ξ 0 with hle | hgt
  · refine (contDiffAt_leftManifoldSol hα₀ hμ₀ hs₀ ξ).congr_of_eventuallyEq
      (Eventually.of_forall fun P ↦ ?_)
    dsimp only; rw [codim0DW_apply, glueTraj_of_le hle]
  · have hflow := (contDiffAt_rightFlowSol_of_hasDerivAt (P := baseParam7 α₀ β₀ h₀ μ₀)
      (x₀ := homDWProfile μ₀ 1 0) (ξ₀ := ξ) (a := -1) (b := ξ + 1)
      (by simp [baseParam7_apply]) (by simp [hgt.le]) (by simp [hgt.le]) rfl
      (fun t _ ↦ (isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp hsolP t)).2
    have hmap : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun P : Param7 ↦ (P, leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P 0, ξ))
        (baseParam7 α₀ β₀ h₀ μ₀) :=
      contDiffAt_id.prodMk ((contDiffAt_leftManifoldSol hα₀ hμ₀ hs₀ 0).prodMk contDiffAt_const)
    have hval : (baseParam7 α₀ β₀ h₀ μ₀,
        leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ (baseParam7 α₀ β₀ h₀ μ₀) 0, ξ) =
        (baseParam7 α₀ β₀ h₀ μ₀, homDWProfile μ₀ 1 0, ξ) := by
      rw [leftManifoldSol_baseParam7 hα₀ hμ₀ hs₀ le_rfl]
    refine (cdAt_comp hmap hflow hval).congr_of_eventuallyEq (Eventually.of_forall fun P ↦ ?_)
    dsimp only; rw [codim0DW_apply, glueTraj_of_gt hgt]

/-- Antiderivative lift of any coherent-structure ODE solution with $c_p \in (-1, 1)$ to a
classical unit-sphere LLGS PDE solution via $\phi(\xi) = \int_0^\xi q(\tau)\,\mathrm{d}\tau$. -/
theorem exists_coherentAnsatz_isLLGSSolution {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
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

/-! ### 2. Shared Gluing, Flat-Core, and Local-Uniqueness Helpers -/

private lemma hasAbsLimitInExtReal_congr {f g : ℝ → ℝ} {l : Filter ℝ} (h : f =ᶠ[l] g) :
    HasAbsLimitInExtReal f l ↔ HasAbsLimitInExtReal g l := by
  have habs : (fun ξ ↦ |f ξ|) =ᶠ[l] (fun ξ ↦ |g ξ|) := h.mono fun ξ hξ ↦ congrArg abs hξ
  simp only [hasAbsLimitInExtReal_iff]
  exact or_congr (exists_congr fun _ ↦ tendsto_congr' habs) (tendsto_congr' habs)

private lemma hasAbsLimitInExtReal_of_tendsto {f : ℝ → ℝ} {l : Filter ℝ} {a : ℝ}
    (hf : Tendsto f l (𝓝 a)) : HasAbsLimitInExtReal f l :=
  (hasAbsLimitInExtReal_iff _ _).mpr (Or.inl ⟨|a|, (continuous_abs.tendsto a).comp hf⟩)

private lemma codim0_inhom_of_rightDW {P : Param7} {u : ℝ → ℝ × ℝ × ℝ}
    (hccp : P.1 ∈ Set.Ioo (-1 : ℝ) 1)
    (hrdw : IsRightDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
      P.2.2.2.2.2.2 u)
    (hcond : (P.1 = 0 ∧ (P.2.2.2.2.2.1, P.2.2.2.2.2.2) ≠
        (s0Param P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2.1,
         omega0Param P.2.1 P.2.2.1 P.2.2.2.1)) ∨ (P.2.2.1 ≠ 0 ∧ P.1 ≠ 0)) :
    IsInhomogeneousDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
      P.2.2.2.2.2.2 u := by
  rcases hcond with ⟨hc0, hne⟩ | ⟨hβ, hcne⟩
  · rcases P with ⟨c, α, β, h, μ, s, Ω⟩; dsimp only at hc0 hne hrdw ⊢; subst hc0
    exact hrdw.isInhomogeneousDomainWall_of_ne_s0_omega0 hne
  · have hdw : IsDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
        P.2.2.2.2.2.2 u := (isDomainWall_iff _ _ _ _ _ _ _ _).mpr (Or.inl hrdw)
    exact hdw.isInhomogeneousDomainWall_of_ccp_ne_zero hβ hccp hcne

private lemma eventually_left_bundle {α₀ β₀ h₀ μ₀ δx : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 < s0Param α₀ β₀ h₀ μ₀) (hδx : 0 < δx) :
    ∃ δ_loc > 0, ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀),
      let uL := leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀.le P
      P.1 ∈ Set.Ioo (-1 : ℝ) 1 ∧
        (∀ ξ ≤ 0, HasDerivWithinAt uL
          (coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
            (uL ξ)) (Set.Iic 0) ξ) ∧
        (∀ ξ ≤ 0, (uL ξ).1 ∈ Set.Ioo 0 Real.pi) ∧
        (uL 0).1 = Real.pi / 2 ∧
        Tendsto uL atBot
          (𝓝 (Z0Minus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) ∧
        uL 0 ∈ Metric.ball (homDWProfile μ₀ 1 0) δx ∧
        (∀ u : ℝ → ℝ × ℝ × ℝ,
          IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u →
          (∀ ξ ≤ 1, dist (u ξ) (homDWProfile μ₀ 1 ξ) < δ_loc) →
          ∃! ξ₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), (translateSol ξ₀ u 0).1 = Real.pi / 2 ∧
            ∀ ξ ≤ 0, translateSol ξ₀ u ξ = uL ξ) := by
  obtain ⟨δ_loc, hδ_loc, hshift⟩ := exists_shift_eq_leftManifoldSol hα₀ hμ₀ hs₀.le
  have hccp_ev : ∀ᶠ P : Param7 in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀), P.1 ∈ Set.Ioo (-1 : ℝ) 1 :=
    continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simp [baseParam7_apply]))
  have hu0_ev : ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀),
      leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀.le P 0 ∈ Metric.ball (homDWProfile μ₀ 1 0) δx := by
    have hc := (contDiffAt_leftManifoldSol hα₀ hμ₀ hs₀.le 0).continuousAt
    exact hc.eventually (Metric.isOpen_ball.mem_nhds (by
      dsimp only; rw [leftManifoldSol_baseParam7 hα₀ hμ₀ hs₀.le le_rfl]
      exact Metric.mem_ball_self hδx))
  refine ⟨δ_loc, hδ_loc, ?_⟩
  filter_upwards [hccp_ev, leftManifoldSol_hasDerivWithinAt hα₀ hμ₀ hs₀.le,
    leftManifoldSol_theta_mem_Ioo hα₀ hμ₀ hs₀.le, leftManifoldSol_zero_theta hα₀ hμ₀ hs₀.le,
    leftManifoldSol_tendsto_Z0Minus_atBot hα₀ hμ₀ hs₀, hu0_ev, hshift]
    with P h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private lemma assemble_codim0DW {α₀ β₀ h₀ μ₀ δ_loc : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) {P : Param7}
    (hccp : P.1 ∈ Set.Ioo (-1 : ℝ) 1)
    (huL_d : ∀ ξ ≤ 0, HasDerivWithinAt (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P)
      (coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
        (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ)) (Set.Iic 0) ξ)
    (huL_θ : ∀ ξ ≤ 0, (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ).1 ∈ Set.Ioo 0 Real.pi)
    (huL_0 : (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P 0).1 = Real.pi / 2)
    (huL_bot : Tendsto (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P) atBot
      (𝓝 (Z0Minus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)))
    (hshift : ∀ u : ℝ → ℝ × ℝ × ℝ,
      IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u →
      (∀ ξ ≤ 1, dist (u ξ) (homDWProfile μ₀ 1 ξ) < δ_loc) →
      ∃! ξ₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), (translateSol ξ₀ u 0).1 = Real.pi / 2 ∧
        ∀ ξ ≤ 0, translateSol ξ₀ u ξ = leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ)
    (huR_d : ∀ ξ ≥ 0, HasDerivAt
      (rightFlowSol P (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P 0))
      (coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
        (rightFlowSol P (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P 0) ξ)) ξ)
    (huR_θ : ∀ ξ ≥ 0,
      (rightFlowSol P (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P 0) ξ).1 ∈ Set.Ioo 0 Real.pi)
    (huR_top : Tendsto (fun ξ ↦
      (rightFlowSol P (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P 0) ξ).1) atTop (𝓝 Real.pi)) :
    let u := codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P
    IsRightDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u ∧
      Tendsto u atBot
        (𝓝 (Z0Minus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) ∧
      HasAbsLimitInExtReal (fun ξ ↦ (u ξ).2.2) atBot ∧
      (∀ v : ℝ → ℝ × ℝ × ℝ,
        IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 v →
        (∀ ξ, dist (v ξ) (homDWProfile μ₀ 1 ξ) < δ_loc) →
        ∃! ξ₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), translateSol ξ₀ v = u) := by
  set uL := leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P
  set uR := rightFlowSol P (uL 0)
  set u := codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P
  have hsol : IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
      P.2.2.2.2.2.2 u :=
    isCoherent2Sol_glueTraj huL_d (fun ξ hξ ↦ (huR_d ξ hξ).hasDerivWithinAt)
      (rightFlowSol_zero P (uL 0)).symm
  have hθ : ∀ ξ, (u ξ).1 ∈ Set.Ioo 0 Real.pi := fun ξ ↦ by
    rcases le_or_gt ξ 0 with hle | hgt
    · rw [show u ξ = uL ξ by simp [u, uL, codim0DW_apply, glueTraj_of_le hle]]
      exact huL_θ ξ hle
    · rw [show u ξ = uR ξ by simp [u, uL, uR, codim0DW_apply, glueTraj_of_gt hgt]]
      exact huR_θ ξ hgt.le
  have hbot : Tendsto u atBot
      (𝓝 (Z0Minus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) :=
    huL_bot.congr' ((eventually_le_atBot 0).mono fun ξ hξ ↦ by
      simp [u, uL, codim0DW_apply, glueTraj_of_le hξ])
  have hθ_bot : Tendsto (fun ξ ↦ (u ξ).1) atBot (𝓝 0) := by
    simpa only [Function.comp_def, Z0Minus_apply] using (continuous_fst.tendsto _).comp hbot
  have hθ_top : Tendsto (fun ξ ↦ (u ξ).1) atTop (𝓝 Real.pi) :=
    huR_top.congr' ((eventually_gt_atTop 0).mono fun ξ hξ ↦ by
      simp only [u, uL, uR, codim0DW_apply, glueTraj_of_gt hξ])
  have hflat_bot : HasAbsLimitInExtReal (fun ξ ↦ (u ξ).2.2) atBot :=
    hasAbsLimitInExtReal_of_tendsto ((continuous_snd.comp continuous_snd).tendsto _ |>.comp hbot)
  have hrdw : IsRightDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
      P.2.2.2.2.2.2 u := (isRightDomainWall_iff _ _ _ _ _ _ _ _).mpr ⟨hsol, hθ, hθ_bot, hθ_top⟩
  refine ⟨hrdw, hbot, hflat_bot, fun v hv hdist ↦ ?_⟩
  obtain ⟨ξ₀, ⟨hξ₀_Icc, _, hξ₀_le⟩, huniq⟩ := hshift v hv (fun ξ _ ↦ hdist ξ)
  refine ⟨ξ₀, ⟨hξ₀_Icc, ?_⟩, fun ξ₁ ⟨hξ₁_Icc, hξ₁_eq⟩ ↦ huniq ξ₁ ⟨hξ₁_Icc, ?_, ?_⟩⟩
  · exact eq_of_isCoherent2Sol_eq_at hccp (hv.translate ξ₀) hsol (by
      rw [hξ₀_le 0 le_rfl]; exact (glueTraj_of_le (le_rfl : (0 : ℝ) ≤ 0)).symm)
  · rw [hξ₁_eq]; change (glueTraj uL uR 0).1 = Real.pi / 2
    rw [glueTraj_of_le (le_rfl : (0 : ℝ) ≤ 0)]; exact huL_0
  · intro ξ hξ; rw [hξ₁_eq]; exact glueTraj_of_le hξ

/-- Shared flat-branch core for both Theorem 1 (`s₀ > 2√(-μ₀)/α₀`) and Corollary 1 flat branch
(`s₀ = 2√(-μ₀)/α₀`). -/
private lemma codim0_flat_core {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_lo : 2 * Real.sqrt (-μ₀) / α₀ ≤ s0Param α₀ β₀ h₀ μ₀) :
    let hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀ :=
      ((div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀))) hα₀).trans_le hs₀_lo).le
    let uFam := codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀
    ∃ δP > 0, ∃ δ_loc > 0, ∀ P ∈ Metric.ball (baseParam7 α₀ β₀ h₀ μ₀) δP,
      P.2.2.2.2.2.2 < betaMinus P.2.2.1 P.1 / P.2.1 + P.2.2.2.2.2.1 ^ 2 / 2 →
      P.1 ∈ Set.Ioo (-1 : ℝ) 1 ∧
      Tendsto (uFam P) atTop
        (𝓝 (ZPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) ∧
      Tendsto (uFam P) atBot
        (𝓝 (Z0Minus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) ∧
      IsFlatDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
        (uFam P) ∧
      IsRightDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
        (uFam P) ∧
      (∀ u : ℝ → ℝ × ℝ × ℝ,
        IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u →
        (∀ ξ, dist (u ξ) (homDWProfile μ₀ 1 ξ) < δ_loc) →
        ∃! ξ₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), translateSol ξ₀ u = uFam P) := by
  have hs₀_pos : 0 < s0Param α₀ β₀ h₀ μ₀ :=
    (div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀))) hα₀).trans_le hs₀_lo
  obtain ⟨δP_rf, hδP_rf, δx, hδx, _, _, _, _, _, _, _, _, hrf⟩ :=
    rightFlow_codim0_limit hα₀ hμ₀ hs₀_lo
  obtain ⟨δ_loc, hδ_loc, hleft⟩ := eventually_left_bundle hα₀ hμ₀ hs₀_pos hδx
  obtain ⟨δP, hδP, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.Eventually.and (Metric.ball_mem_nhds (baseParam7 α₀ β₀ h₀ μ₀) hδP_rf) hleft)
  refine ⟨δP, hδP, δ_loc, hδ_loc, fun P hP hΩ ↦ ?_⟩
  obtain ⟨hPrf, hccp, huL_d, huL_θ, huL_0, huL_bot, huL_ball, hshift⟩ := hball P hP
  obtain ⟨huR_d, huR_θ, _, _, huR_top, huR_flat⟩ := hrf P hPrf hΩ _ huL_ball
  obtain ⟨hrdw, hbot, hflat_bot, huniq⟩ := assemble_codim0DW hα₀ hμ₀ hs₀_pos.le hccp huL_d huL_θ
    huL_0 huL_bot hshift (fun ξ hξ ↦ (huR_d ξ hξ).1) huR_θ
    (by simpa only [Function.comp_def, ZPiMinus_apply] using
      (continuous_fst.tendsto _).comp huR_top)
  have hev_top : codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le P =ᶠ[atTop]
      rightFlowSol P (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le P 0) :=
    (eventually_gt_atTop 0).mono fun ξ hξ ↦ by simp [codim0DW_apply, glueTraj_of_gt hξ]
  have htop : Tendsto (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le P) atTop
      (𝓝 (ZPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) :=
    huR_top.congr' (hev_top.mono fun _ h ↦ h.symm)
  have hflat_top : HasAbsLimitInExtReal
      (fun ξ ↦ (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le P ξ).2.2) atTop :=
    (hasAbsLimitInExtReal_congr (hev_top.mono fun _ h ↦ congrArg (fun x ↦ x.2.2) h)).mpr huR_flat
  have hflat : IsFlatDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
      P.2.2.2.2.2.2 (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le P) :=
    (isFlatDomainWall_iff _ _ _ _ _ _ _ _).mpr
      ⟨(isDomainWall_iff _ _ _ _ _ _ _ _).mpr (Or.inl hrdw), hflat_bot, hflat_top⟩
  exact ⟨hccp, htop, hbot, hflat, hrdw, huniq⟩

/-! ### 3. Theorem 1 (`theo:codim0`) -/

/-- Theorem 1 (`theo:codim0`, `main.tex:634-644`): for $\alpha_0 > 0$, $\mu_0 < 0$, and
$h_0 > h^\ast(\alpha_0, \beta_0, \mu_0)$, the explicit homogeneous domain wall `homDWProfile μ₀ 1`
lies in a $C^\infty$ 7-parameter family `codim0DW` of flat right-connecting domain walls converging
to $(Z^0_-, Z^\pi_-)$, locally unique up to small spatial shift, inhomogeneous whenever either
$c_p = 0$ with $(s, \Omega) \neq (s_0, \Omega_0)$ or $\beta \neq 0$ and $c_p \neq 0$, and lifting
to classical unit-sphere LLGS PDE solutions. -/
theorem theo_codim0 {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hh₀ : hUpperThreshold α₀ β₀ μ₀ < h₀) :
    let hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀ :=
      ((div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀))) hα₀).trans
        ((codim0_iff_s0Param hα₀ hμ₀).mp hh₀)).le
    let uFam := codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀
    uFam (baseParam7 α₀ β₀ h₀ μ₀) = homDWProfile μ₀ 1 ∧
      (∀ ξ, ContDiffAt ℝ (⊤ : ℕ∞) (fun P ↦ uFam P ξ) (baseParam7 α₀ β₀ h₀ μ₀)) ∧
      ∃ δP > 0, ∃ δ_loc > 0, ∀ P ∈ Metric.ball (baseParam7 α₀ β₀ h₀ μ₀) δP,
        IsRightDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
          (uFam P) ∧
        IsFlatDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
          (uFam P) ∧
        Tendsto (uFam P) atBot
          (𝓝 (Z0Minus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) ∧
        Tendsto (uFam P) atTop
          (𝓝 (ZPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) ∧
        (∀ u : ℝ → ℝ × ℝ × ℝ,
          IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u →
          (∀ ξ, dist (u ξ) (homDWProfile μ₀ 1 ξ) < δ_loc) →
          ∃! ξ₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), translateSol ξ₀ u = uFam P) ∧
        (((P.1 = 0 ∧ (P.2.2.2.2.2.1, P.2.2.2.2.2.2) ≠
              (s0Param P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2.1,
               omega0Param P.2.1 P.2.2.1 P.2.2.2.1)) ∨
            (P.2.2.1 ≠ 0 ∧ P.1 ≠ 0)) →
          IsInhomogeneousDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
            P.2.2.2.2.2.2 (uFam P)) ∧
        (∃ ϕ : ℝ → ℝ, (∀ ξ, HasDerivAt ϕ (uFam P ξ).2.2 ξ) ∧
          IsLLGSSolution P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
            (coherentAnsatz P.2.2.2.2.2.1 P.2.2.2.2.2.2 (uFam P) ϕ)) := by
  have hs₀_gt : 2 * Real.sqrt (-μ₀) / α₀ < s0Param α₀ β₀ h₀ μ₀ :=
    (codim0_iff_s0Param hα₀ hμ₀).mp hh₀
  have hs₀_pos : 0 < s0Param α₀ β₀ h₀ μ₀ :=
    (div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀))) hα₀).trans hs₀_gt
  refine ⟨codim0DW_baseParam7 hα₀ hμ₀ hs₀_pos.le, contDiffAt_codim0DW hα₀ hμ₀ hs₀_pos.le, ?_⟩
  obtain ⟨δP0, hδP0, δ_loc, hδ_loc, hcore⟩ := codim0_flat_core hα₀ hμ₀ hs₀_gt.le
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀
  have hΩ_lt0 : P₀.2.2.2.2.2.2 < betaMinus P₀.2.2.1 P₀.1 / P₀.2.1 + P₀.2.2.2.2.2.1 ^ 2 / 2 := by
    simp only [P₀, baseParam7_apply, betaMinus_apply, sub_zero, div_one]
    rw [omega0Param_eq_add_s0Param hα₀.ne' hμ₀]
    have hmul : Real.sqrt (-μ₀) / α₀ < s0Param α₀ β₀ h₀ μ₀ / 2 := by
      have : 2 * (Real.sqrt (-μ₀) / α₀) = 2 * Real.sqrt (-μ₀) / α₀ := by ring
      linarith
    nlinarith [hs₀_pos]
  have hΩ_ev : ∀ᶠ P : Param7 in 𝓝 P₀,
      P.2.2.2.2.2.2 < betaMinus P.2.2.1 P.1 / P.2.1 + P.2.2.2.2.2.1 ^ 2 / 2 := by
    have hcont : ContinuousAt
        (fun P : Param7 ↦ betaMinus P.2.2.1 P.1 / P.2.1 + P.2.2.2.2.2.1 ^ 2 / 2 -
          P.2.2.2.2.2.2) P₀ := by
      simp_rw [betaMinus_apply]
      have h1 : ContinuousAt (fun P : Param7 ↦ P.2.2.1 / (1 - P.1)) P₀ :=
        (by fun_prop : ContinuousAt (fun P : Param7 ↦ P.2.2.1) P₀).div
          (by fun_prop : ContinuousAt (fun P : Param7 ↦ 1 - P.1) P₀) (by simp [P₀])
      have h2 : ContinuousAt (fun P : Param7 ↦ P.2.2.1 / (1 - P.1) / P.2.1) P₀ :=
        h1.div (by fun_prop) (by simpa [P₀] using hα₀.ne')
      exact (h2.add (by fun_prop)).sub (by fun_prop)
    exact (hcont.eventually (Ioi_mem_nhds (sub_pos.mpr hΩ_lt0))).mono fun _ h ↦ sub_pos.mp h
  obtain ⟨δP1, hδP1, hΩ_ball⟩ := Metric.eventually_nhds_iff_ball.mp hΩ_ev
  refine ⟨min δP0 δP1, lt_min hδP0 hδP1, δ_loc, hδ_loc, fun P hP ↦ ?_⟩
  have hP0 : P ∈ Metric.ball P₀ δP0 :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hP).trans_le (min_le_left _ _))
  have hP1 : P ∈ Metric.ball P₀ δP1 :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hP).trans_le (min_le_right _ _))
  obtain ⟨hccp, htop, hbot, hflat, hrdw, huniq⟩ := hcore P hP0 (hΩ_ball P hP1)
  exact ⟨hrdw, hflat, hbot, htop, huniq, codim0_inhom_of_rightDW hccp hrdw,
    exists_coherentAnsatz_isLLGSSolution hccp ((isRightDomainWall_iff _ _ _ _ _ _ _ _).mp hrdw).1⟩

/-! ### 4. Left-Moving (`h₀ < h_*`) and Spatial-Reflection Codimension-0 Symmetries -/

/-- Spin-flip parameter involution `(ccp, α, β, h, μ, s, Ω) ↦ (-ccp, α, -β, -h, μ, -s, -Ω)` mapping
the lower codimension-0 regime $h_0 < h_\ast$ to the upper regime $-h_0 > h^\ast(\alpha_0, -\beta_0,
\mu_0)$. -/
def flipParam7 (P : Param7) : Param7 :=
  (-P.1, P.2.1, -P.2.2.1, -P.2.2.2.1, P.2.2.2.2.1, -P.2.2.2.2.2.1, -P.2.2.2.2.2.2)

/-- Unapplied equation lemma for `flipParam7`. -/
theorem flipParam7_def :
    flipParam7 = fun P : Param7 ↦
      (-P.1, P.2.1, -P.2.2.1, -P.2.2.2.1, P.2.2.2.2.1, -P.2.2.2.2.2.1, -P.2.2.2.2.2.2) := by rfl

/-- Pointwise evaluation of `flipParam7`. -/
@[simp] theorem flipParam7_apply (P : Param7) :
    flipParam7 P =
      (-P.1, P.2.1, -P.2.2.1, -P.2.2.2.1, P.2.2.2.2.1, -P.2.2.2.2.2.1, -P.2.2.2.2.2.2) := by rfl

/-- The lower codimension-0 regime $h_0 < h_\ast(\alpha_0, \beta_0, \mu_0)$ maps under
$(\beta_0, h_0) \mapsto (-\beta_0, -h_0)$ to the upper codimension-0 regime
$h^\ast(\alpha_0, -\beta_0, \mu_0) < -h_0$. -/
theorem codim0_lower_to_upper {α₀ β₀ h₀ μ₀ : ℝ} (hh₀ : h₀ < hLowerThreshold α₀ β₀ μ₀) :
    hUpperThreshold α₀ (-β₀) μ₀ < -h₀ := by
  simp only [hLowerThreshold_apply, hUpperThreshold_apply] at hh₀ ⊢
  rw [neg_div]; linarith

private noncomputable def poleSpaceReflect (u : ℝ → ℝ × ℝ × ℝ) (ξ : ℝ) : ℝ × ℝ × ℝ :=
  (Real.pi - (u (-ξ)).1, (u (-ξ)).2.1, (u (-ξ)).2.2)

private lemma poleSpaceReflect_involutive (u : ℝ → ℝ × ℝ × ℝ) :
    poleSpaceReflect (poleSpaceReflect u) = u := by
  funext ξ; simp [poleSpaceReflect]

private lemma poleSpaceReflect_homDWProfile_one (μ : ℝ) :
    poleSpaceReflect (homDWProfile μ 1) = homDWProfile μ 1 := by
  funext ξ
  simp only [poleSpaceReflect, homDWProfile_apply]
  refine Prod.ext ?_ rfl
  have hinv := Real.arctan_inv_of_pos (Real.exp_pos (1 * Real.sqrt (-μ) * -ξ))
  rw [← Real.exp_neg, show -(1 * Real.sqrt (-μ) * -ξ) = 1 * Real.sqrt (-μ) * ξ by ring] at hinv
  linarith

private lemma isCoherent2Sol_poleSpaceReflect_iff (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) :
    IsCoherent2Sol α β ccp h μ s Ω (poleSpaceReflect u) ↔
      IsCoherent2Sol α (-β) (-ccp) (-h) μ (-s) (-Ω) u := by
  have hdir : ∀ {α' β' c' h' μ' s' Ω' : ℝ} {v : ℝ → ℝ × ℝ × ℝ},
      IsCoherent2Sol α' (-β') (-c') (-h') μ' (-s') (-Ω') v →
      IsCoherent2Sol α' β' c' h' μ' s' Ω' (poleSpaceReflect v) := by
    intro α' β' c' h' μ' s' Ω' v hv
    rw [isCoherent2Sol_iff_components] at hv ⊢
    intro ξ
    obtain ⟨hθ, hp, hq⟩ := hv (-ξ)
    have hneg : HasDerivAt (fun η : ℝ ↦ -η) (-1) ξ := hasDerivAt_neg ξ
    refine ⟨?_, ?_, ?_⟩
    · have h1 := (hasDerivAt_const ξ Real.pi).sub (hθ.comp ξ hneg)
      refine h1.congr_deriv ?_; dsimp only [poleSpaceReflect]; rw [Real.sin_pi_sub]; ring
    · refine (hp.comp ξ hneg).congr_deriv ?_; dsimp only [poleSpaceReflect]
      rw [Real.cos_pi_sub]; ring
    · refine (hq.comp ξ hneg).congr_deriv ?_; dsimp only [poleSpaceReflect]
      rw [Real.cos_pi_sub, show 1 + -c' * Real.cos (v (-ξ)).1 =
        1 + c' * -Real.cos (v (-ξ)).1 by ring, neg_div]; ring
  refine ⟨fun hu ↦ ?_, hdir⟩
  have h1 := hdir (α' := α) (β' := -β) (c' := -ccp) (h' := -h) (μ' := μ) (s' := -s) (Ω' := -Ω)
    (by simpa only [neg_neg] using hu)
  rwa [poleSpaceReflect_involutive] at h1

private lemma isRightDomainWall_poleSpaceReflect_iff (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) :
    IsRightDomainWall α β ccp h μ s Ω (poleSpaceReflect u) ↔
      IsRightDomainWall α (-β) (-ccp) (-h) μ (-s) (-Ω) u := by
  simp only [isRightDomainWall_iff, isCoherent2Sol_poleSpaceReflect_iff, poleSpaceReflect]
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
    · simpa only [Function.comp_def, sub_self] using
        (htop.comp tendsto_neg_atBot_atTop).const_sub Real.pi
    · simpa only [Function.comp_def, sub_zero] using
        (hbot.comp tendsto_neg_atTop_atBot).const_sub Real.pi

private lemma isFlatDomainWall_poleSpaceReflect_of_right {α β ccp h μ s Ω : ℝ}
    {u : ℝ → ℝ × ℝ × ℝ} (hr : IsRightDomainWall α (-β) (-ccp) (-h) μ (-s) (-Ω) u)
    (hf : IsFlatDomainWall α (-β) (-ccp) (-h) μ (-s) (-Ω) u) :
    IsFlatDomainWall α β ccp h μ s Ω (poleSpaceReflect u) := by
  have hr' := (isRightDomainWall_poleSpaceReflect_iff α β ccp h μ s Ω u).mpr hr
  obtain ⟨_, hbot, htop⟩ := (isFlatDomainWall_iff _ _ _ _ _ _ _ _).mp hf
  have hsw1 : HasAbsLimitInExtReal (fun ξ ↦ (u (-ξ)).2.2) atBot := by
    rw [hasAbsLimitInExtReal_iff] at htop ⊢
    exact htop.imp (fun ⟨a, h⟩ ↦ ⟨a, h.comp tendsto_neg_atBot_atTop⟩)
      (fun h ↦ h.comp tendsto_neg_atBot_atTop)
  have hsw2 : HasAbsLimitInExtReal (fun ξ ↦ (u (-ξ)).2.2) atTop := by
    rw [hasAbsLimitInExtReal_iff] at hbot ⊢
    exact hbot.imp (fun ⟨a, h⟩ ↦ ⟨a, h.comp tendsto_neg_atTop_atBot⟩)
      (fun h ↦ h.comp tendsto_neg_atTop_atBot)
  exact (isFlatDomainWall_iff _ _ _ _ _ _ _ _).mpr
    ⟨(isDomainWall_iff _ _ _ _ _ _ _ _).mpr (Or.inl hr'), hsw1, hsw2⟩

private lemma flipParam7_Z_eq (P : Param7) :
    let Pf := flipParam7 P
    (Real.pi - (ZPiMinus Pf.2.1 Pf.2.2.1 Pf.1 Pf.2.2.2.1 Pf.2.2.2.2.1 Pf.2.2.2.2.2.1
        Pf.2.2.2.2.2.2).1,
      (ZPiMinus Pf.2.1 Pf.2.2.1 Pf.1 Pf.2.2.2.1 Pf.2.2.2.2.1 Pf.2.2.2.2.2.1 Pf.2.2.2.2.2.2).2.1,
      (ZPiMinus Pf.2.1 Pf.2.2.1 Pf.1 Pf.2.2.2.1 Pf.2.2.2.2.1 Pf.2.2.2.2.2.1 Pf.2.2.2.2.2.2).2.2) =
      Z0Plus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 ∧
    (Real.pi - (Z0Minus Pf.2.1 Pf.2.2.1 Pf.1 Pf.2.2.2.1 Pf.2.2.2.2.1 Pf.2.2.2.2.2.1
        Pf.2.2.2.2.2.2).1,
      (Z0Minus Pf.2.1 Pf.2.2.1 Pf.1 Pf.2.2.2.1 Pf.2.2.2.2.1 Pf.2.2.2.2.2.1 Pf.2.2.2.2.2.2).2.1,
      (Z0Minus Pf.2.1 Pf.2.2.1 Pf.1 Pf.2.2.2.1 Pf.2.2.2.2.1 Pf.2.2.2.2.2.1 Pf.2.2.2.2.2.2).2.2) =
      ZPiPlus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 := by
  rcases P with ⟨c, α, β, h, μ, s, Ω⟩; dsimp only [flipParam7]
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
  have hg1 : gammaPi α (-β) (-c) (-h) μ (-s) (-Ω) = gamma0 α β c h μ s Ω := by
    simp only [gammaPi_apply, gamma0_apply, hC1, hB, neg_sq]; congr 1; ring
  have hg2 : gamma0 α (-β) (-c) (-h) μ (-s) (-Ω) = gammaPi α β c h μ s Ω := by
    simp only [gammaPi_apply, gamma0_apply, hC2, hB, neg_sq]; congr 1; ring
  have hz1 : zPiMinus α (-β) (-c) (-h) μ (-s) (-Ω) = z0Plus α β c h μ s Ω := by
    simp only [zPiMinus_apply, z0Plus_apply, hB, neg_neg, hg1]
  have hz2 : z0Minus α (-β) (-c) (-h) μ (-s) (-Ω) = zPiPlus α β c h μ s Ω := by
    simp only [z0Minus_apply, zPiPlus_apply, hB, hg2]
  simp only [ZPiMinus_apply, Z0Minus_apply, Z0Plus_apply, ZPiPlus_apply, hz1, hz2, sub_self,
    sub_zero, and_self]

/-- Smooth left-moving codimension-0 domain-wall family in the lower regime
$h_0 < h_\ast(\alpha_0, \beta_0, \mu_0)$ ($s_0 < -2\sqrt{-\mu_0}/\alpha_0 < 0$), constructed by
applying spin-flip + spatial-reflection symmetry to `codim0DW` at `flipParam7 P`. -/
noncomputable def codim0DWLeft (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hh₀ : h₀ < hLowerThreshold α₀ β₀ μ₀) (P : Param7) : ℝ → ℝ × ℝ × ℝ :=
  let hs₀ : 0 ≤ s0Param α₀ (-β₀) (-h₀) μ₀ :=
    ((div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀))) hα₀).trans
      ((codim0_iff_s0Param hα₀ hμ₀).mp (codim0_lower_to_upper hh₀))).le
  poleSpaceReflect (codim0DW α₀ (-β₀) (-h₀) μ₀ hα₀ hμ₀ hs₀ (flipParam7 P))

/-- Unapplied equation lemma for `codim0DWLeft`. -/
theorem codim0DWLeft_def (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hh₀ : h₀ < hLowerThreshold α₀ β₀ μ₀) :
    codim0DWLeft α₀ β₀ h₀ μ₀ hα₀ hμ₀ hh₀ = fun P ξ ↦
      let hs₀ : 0 ≤ s0Param α₀ (-β₀) (-h₀) μ₀ :=
        ((div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀))) hα₀).trans
          ((codim0_iff_s0Param hα₀ hμ₀).mp (codim0_lower_to_upper hh₀))).le
      let v := codim0DW α₀ (-β₀) (-h₀) μ₀ hα₀ hμ₀ hs₀ (flipParam7 P) (-ξ)
      (Real.pi - v.1, v.2.1, v.2.2) := by rfl

/-- Pointwise evaluation of `codim0DWLeft`. -/
@[simp] theorem codim0DWLeft_apply (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hh₀ : h₀ < hLowerThreshold α₀ β₀ μ₀) (P : Param7) (ξ : ℝ) :
    codim0DWLeft α₀ β₀ h₀ μ₀ hα₀ hμ₀ hh₀ P ξ =
      let hs₀ : 0 ≤ s0Param α₀ (-β₀) (-h₀) μ₀ :=
        ((div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀))) hα₀).trans
          ((codim0_iff_s0Param hα₀ hμ₀).mp (codim0_lower_to_upper hh₀))).le
      let v := codim0DW α₀ (-β₀) (-h₀) μ₀ hα₀ hμ₀ hs₀ (flipParam7 P) (-ξ)
      (Real.pi - v.1, v.2.1, v.2.2) := by rfl

/-- Left-moving codimension-0 Theorem 1 (`main.tex:202, 586, 683`): for $\alpha_0 > 0$, $\mu_0 < 0$,
and $h_0 < h_\ast(\alpha_0, \beta_0, \mu_0)$, `codim0DWLeft` gives a $C^\infty$ 7-parameter family
of left-moving ($s < 0$) flat domain walls near `baseParam7 α₀ β₀ h₀ μ₀` converging to
$(Z^0_+, Z^\pi_+)$, locally unique up to small spatial shift, inhomogeneous for $(c_p = 0,
(s, \Omega) \neq (s_0, \Omega_0))$ or $(\beta \neq 0, c_p \neq 0)$, and lifting to classical LLGS
PDE solutions. -/
theorem theo_codim0_left {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hh₀ : h₀ < hLowerThreshold α₀ β₀ μ₀) :
    let uFam := codim0DWLeft α₀ β₀ h₀ μ₀ hα₀ hμ₀ hh₀
    uFam (baseParam7 α₀ β₀ h₀ μ₀) = homDWProfile μ₀ 1 ∧
      (∀ ξ, ContDiffAt ℝ (⊤ : ℕ∞) (fun P ↦ uFam P ξ) (baseParam7 α₀ β₀ h₀ μ₀)) ∧
      ∃ δP > 0, ∃ δ_loc > 0, ∀ P ∈ Metric.ball (baseParam7 α₀ β₀ h₀ μ₀) δP,
        P.2.2.2.2.2.1 < 0 ∧
        IsRightDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
          (uFam P) ∧
        IsFlatDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
          (uFam P) ∧
        Tendsto (uFam P) atBot
          (𝓝 (Z0Plus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) ∧
        Tendsto (uFam P) atTop
          (𝓝 (ZPiPlus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) ∧
        (∀ u : ℝ → ℝ × ℝ × ℝ,
          IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u →
          (∀ ξ, dist (u ξ) (homDWProfile μ₀ 1 ξ) < δ_loc) →
          ∃! ξ₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), translateSol ξ₀ u = uFam P) ∧
        (((P.2.2.1 ≠ 0 ∧ P.1 ≠ 0) ∨ (P.1 = 0 ∧ (P.2.2.2.2.2.1, P.2.2.2.2.2.2) ≠
              (s0Param P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2.1,
               omega0Param P.2.1 P.2.2.1 P.2.2.2.1))) →
          IsInhomogeneousDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
            P.2.2.2.2.2.2 (uFam P)) ∧
        (∃ ϕ : ℝ → ℝ, IsLLGSSolution P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
            (coherentAnsatz P.2.2.2.2.2.1 P.2.2.2.2.2.2 (uFam P) ϕ) ∧
          (∀ ξ, HasDerivAt ϕ (uFam P ξ).2.2 ξ)) := by
  have hh_up := codim0_lower_to_upper hh₀
  have hflip_base : flipParam7 (baseParam7 α₀ β₀ h₀ μ₀) = baseParam7 α₀ (-β₀) (-h₀) μ₀ := by
    simp only [flipParam7_apply, baseParam7_apply, neg_zero, s0Param_apply, omega0Param_apply]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))))
    · rw [← neg_div]; ring
    · rw [← neg_div]; ring
  obtain ⟨hbase, hcd, δP0, hδP0, δ_loc, hδ_loc, hmain⟩ := theo_codim0 hα₀ hμ₀ hh_up
  have hs₀_neg : s0Param α₀ β₀ h₀ μ₀ < 0 := by
    have hs_pos : 0 < s0Param α₀ (-β₀) (-h₀) μ₀ :=
      (div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀))) hα₀).trans
        ((codim0_iff_s0Param hα₀ hμ₀).mp hh_up)
    have hneg : s0Param α₀ (-β₀) (-h₀) μ₀ = -s0Param α₀ β₀ h₀ μ₀ := by
      simp only [s0Param_apply]; rw [← neg_div]; congr 1; ring
    linarith
  have hflip_cd : ContDiff ℝ (⊤ : ℕ∞) flipParam7 := by rw [flipParam7_def]; fun_prop
  refine ⟨?_, fun ξ ↦ ?_, min (min δP0 1) (-s0Param α₀ β₀ h₀ μ₀),
    lt_min (lt_min hδP0 zero_lt_one) (neg_pos.mpr hs₀_neg), δ_loc, hδ_loc, fun P hP ↦ ?_⟩
  · change poleSpaceReflect (codim0DW α₀ (-β₀) (-h₀) μ₀ hα₀ hμ₀ _ (flipParam7 _)) = _
    rw [hflip_base, hbase, poleSpaceReflect_homDWProfile_one]
  · have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun P ↦ codim0DW α₀ (-β₀) (-h₀) μ₀ hα₀ hμ₀ _ (flipParam7 P) (-ξ))
        (baseParam7 α₀ β₀ h₀ μ₀) :=
      cdAt_comp hflip_cd.contDiffAt (hcd (-ξ)) hflip_base
    exact (contDiffAt_const.sub hcomp.fst).prodMk (hcomp.snd.fst.prodMk hcomp.snd.snd)
  · have hdist_flip : ∀ Q : Param7, dist (flipParam7 P) (flipParam7 Q) = dist P Q := fun Q ↦ by
      rcases P with ⟨c1, α1, β1, h1, μ1, s1, Ω1⟩
      rcases Q with ⟨c2, α2, β2, h2, μ2, s2, Ω2⟩
      simp [flipParam7_apply, Prod.dist_eq, dist_neg_neg]
    have hP_lt := Metric.mem_ball.mp hP
    have hPf : flipParam7 P ∈ Metric.ball (baseParam7 α₀ (-β₀) (-h₀) μ₀) δP0 := by
      rw [Metric.mem_ball, ← hflip_base, hdist_flip]
      exact hP_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hccp : P.1 ∈ Set.Ioo (-1 : ℝ) 1 := by
      have hlt := hP_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      rw [baseParam7_apply, Prod.dist_eq] at hlt
      exact abs_lt.mp (by simpa [Real.dist_eq] using (le_max_left _ _).trans_lt hlt)
    have hs_neg : P.2.2.2.2.2.1 < 0 := by
      have hlt := hP_lt.trans_le (min_le_right _ _)
      rw [baseParam7_apply, Prod.dist_eq] at hlt
      have := (le_max_right _ _).trans_lt hlt
      rw [Prod.dist_eq] at this; have := (le_max_right _ _).trans_lt this
      rw [Prod.dist_eq] at this; have := (le_max_right _ _).trans_lt this
      rw [Prod.dist_eq] at this; have := (le_max_right _ _).trans_lt this
      rw [Prod.dist_eq] at this; have := (le_max_right _ _).trans_lt this
      rw [Prod.dist_eq] at this
      have hd := (le_max_left _ _).trans_lt this
      rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
    obtain ⟨hrdw, hflat, hbot, htop, huniq, _, _⟩ := hmain (flipParam7 P) hPf
    have hrdw' : IsRightDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
        P.2.2.2.2.2.2 (codim0DWLeft α₀ β₀ h₀ μ₀ hα₀ hμ₀ hh₀ P) :=
      (isRightDomainWall_poleSpaceReflect_iff _ _ _ _ _ _ _ _).mpr hrdw
    have hflat' : IsFlatDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
        P.2.2.2.2.2.2 (codim0DWLeft α₀ β₀ h₀ μ₀ hα₀ hμ₀ hh₀ P) :=
      isFlatDomainWall_poleSpaceReflect_of_right hrdw hflat
    obtain ⟨hZbot, hZtop⟩ := flipParam7_Z_eq P
    have hmap_cont : Continuous (fun v : ℝ × ℝ × ℝ ↦ (Real.pi - v.1, v.2.1, v.2.2)) :=
      (continuous_const.sub continuous_fst).prodMk
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))
    have hbot' : Tendsto (codim0DWLeft α₀ β₀ h₀ μ₀ hα₀ hμ₀ hh₀ P) atBot
        (𝓝 (Z0Plus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) := by
      rw [← hZbot]; exact (hmap_cont.tendsto _).comp (htop.comp tendsto_neg_atBot_atTop)
    have htop' : Tendsto (codim0DWLeft α₀ β₀ h₀ μ₀ hα₀ hμ₀ hh₀ P) atTop
        (𝓝 (ZPiPlus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) := by
      rw [← hZtop]; exact (hmap_cont.tendsto _).comp (hbot.comp tendsto_neg_atTop_atBot)
    have hsol' := ((isRightDomainWall_iff _ _ _ _ _ _ _ _).mp hrdw').1
    obtain ⟨ϕ, hϕ, hllgs⟩ := exists_coherentAnsatz_isLLGSSolution hccp hsol'
    refine ⟨hs_neg, hrdw', hflat', hbot', htop', fun u hu hdist ↦ ?_,
      fun h ↦ codim0_inhom_of_rightDW hccp hrdw' h.symm, ⟨ϕ, hllgs, hϕ⟩⟩
    have hu' : IsCoherent2Sol (flipParam7 P).2.1 (flipParam7 P).2.2.1 (flipParam7 P).1
        (flipParam7 P).2.2.2.1 (flipParam7 P).2.2.2.2.1 (flipParam7 P).2.2.2.2.2.1
        (flipParam7 P).2.2.2.2.2.2 (poleSpaceReflect u) :=
      (isCoherent2Sol_poleSpaceReflect_iff _ _ _ _ _ _ _ _).mp
        (by rwa [poleSpaceReflect_involutive])
    have hdist' : ∀ ξ, dist (poleSpaceReflect u ξ) (homDWProfile μ₀ 1 ξ) < δ_loc := fun ξ ↦ by
      rw [← poleSpaceReflect_homDWProfile_one μ₀]
      have hd : dist (poleSpaceReflect u ξ) (poleSpaceReflect (homDWProfile μ₀ 1) ξ) =
          dist (u (-ξ)) (homDWProfile μ₀ 1 (-ξ)) := by
        simp only [poleSpaceReflect, Prod.dist_eq, Real.dist_eq]
        congr 1
        rw [show Real.pi - (u (-ξ)).1 - (Real.pi - (homDWProfile μ₀ 1 (-ξ)).1) =
          -((u (-ξ)).1 - (homDWProfile μ₀ 1 (-ξ)).1) by ring, abs_neg]
      rw [hd]; exact hdist (-ξ)
    obtain ⟨ξ₀, ⟨hξ₀_Icc, hξ₀_eq⟩, hξ₀_uniq⟩ := huniq (poleSpaceReflect u) hu' hdist'
    have htr : ∀ (c : ℝ) (v : ℝ → ℝ × ℝ × ℝ),
        poleSpaceReflect (translateSol c v) = translateSol (-c) (poleSpaceReflect v) := fun c v ↦ by
      funext ξ; simp only [poleSpaceReflect, translateSol_apply]
      rw [show -(ξ + -c) = -ξ + c by ring]
    refine ⟨-ξ₀, ⟨⟨by linarith [hξ₀_Icc.2], by linarith [hξ₀_Icc.1]⟩, ?_⟩,
      fun ξ₁ ⟨hξ₁_Icc, hξ₁_eq⟩ ↦ ?_⟩
    · have h1 := congrArg poleSpaceReflect hξ₀_eq
      rw [htr ξ₀ (poleSpaceReflect u), poleSpaceReflect_involutive] at h1
      exact h1
    · have hs_up : 0 ≤ s0Param α₀ (-β₀) (-h₀) μ₀ :=
        ((div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀))) hα₀).trans
          ((codim0_iff_s0Param hα₀ hμ₀).mp hh_up)).le
      have h1 : translateSol (-ξ₁) (poleSpaceReflect u) =
          codim0DW α₀ (-β₀) (-h₀) μ₀ hα₀ hμ₀ hs_up (flipParam7 P) := by
        rw [← htr ξ₁ u, hξ₁_eq]; exact poleSpaceReflect_involutive _
      have hneg_eq := hξ₀_uniq (-ξ₁) ⟨⟨by linarith [hξ₁_Icc.2], by linarith [hξ₁_Icc.1]⟩, h1⟩
      linarith

/-- Direct spatial-reflection symmetry (`main.tex:577`) in the upper codimension-0 regime
$h_0 > h^\ast(\alpha_0, \beta_0, \mu_0)$: applying `spatialReflectSol` to `codim0DW` at negated
speed yields a $C^\infty$ 7-parameter family of left-connecting (`IsLeftDomainWall`, $\pi \to 0$)
left-moving ($s < 0$) flat domain walls near `(0, α₀, β₀, h₀, μ₀, -s₀, Ω₀)` matching
`homDWProfile μ₀ (-1)`. -/
theorem theo_codim0_spatialReflect {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hh₀ : hUpperThreshold α₀ β₀ μ₀ < h₀) :
    let hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀ :=
      ((div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀))) hα₀).trans
        ((codim0_iff_s0Param hα₀ hμ₀).mp hh₀)).le
    let P₀_neg : Param7 := (0, α₀, β₀, h₀, μ₀, -s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀)
    let negS : Param7 → Param7 :=
      fun P ↦ (P.1, P.2.1, P.2.2.1, P.2.2.2.1, P.2.2.2.2.1, -P.2.2.2.2.2.1, P.2.2.2.2.2.2)
    let uFam : Param7 → ℝ → ℝ × ℝ × ℝ :=
      fun P ↦ spatialReflectSol (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ (negS P))
    uFam P₀_neg = homDWProfile μ₀ (-1) ∧
      (∀ ξ, ContDiffAt ℝ (⊤ : ℕ∞) (fun P ↦ uFam P ξ) P₀_neg) ∧
      ∃ δP > 0, ∃ δ_loc > 0, ∀ P ∈ Metric.ball P₀_neg δP,
        P.2.2.2.2.2.1 < 0 ∧
        IsLeftDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
          (uFam P) ∧
        IsFlatDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
          (uFam P) ∧
        (∀ u : ℝ → ℝ × ℝ × ℝ,
          IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u →
          (∀ ξ, dist (u ξ) (homDWProfile μ₀ (-1) ξ) < δ_loc) →
          ∃! ξ₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), translateSol ξ₀ u = uFam P) ∧
        ((P.1 = 0 ∧ (P.2.2.2.2.2.1, P.2.2.2.2.2.2) ≠
            (-s0Param P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2.1,
             omega0Param P.2.1 P.2.2.1 P.2.2.2.1)) →
          IsInhomogeneousDomainWall
            P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 (uFam P)) ∧
        (P.2.2.1 ≠ 0 → P.1 ≠ 0 →
          IsInhomogeneousDomainWall
            P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 (uFam P)) ∧
        (∃ ϕ : ℝ → ℝ, (∀ ξ, HasDerivAt ϕ (uFam P ξ).2.2 ξ) ∧
          IsLLGSSolution
            P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
            (coherentAnsatz P.2.2.2.2.2.1 P.2.2.2.2.2.2 (uFam P) ϕ)) := by
  have hs₀_pos : 0 < s0Param α₀ β₀ h₀ μ₀ :=
    (div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀))) hα₀).trans
      ((codim0_iff_s0Param hα₀ hμ₀).mp hh₀)
  obtain ⟨hbase, hcd, δP0, hδP0, δ_loc, hδ_loc, hmain⟩ := theo_codim0 hα₀ hμ₀ hh₀
  let P₀_neg : Param7 := (0, α₀, β₀, h₀, μ₀, -s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀)
  let negS : Param7 → Param7 :=
    fun P ↦ (P.1, P.2.1, P.2.2.1, P.2.2.2.1, P.2.2.2.2.1, -P.2.2.2.2.2.1, P.2.2.2.2.2.2)
  have hnegS_base : negS P₀_neg = baseParam7 α₀ β₀ h₀ μ₀ := by
    simp [negS, P₀_neg, baseParam7_apply]
  have hnegS_cd : ContDiff ℝ (⊤ : ℕ∞) negS := by dsimp only [negS]; fun_prop
  refine ⟨?_, fun ξ ↦ ?_, min (min δP0 1) (s0Param α₀ β₀ h₀ μ₀),
    lt_min (lt_min hδP0 zero_lt_one) hs₀_pos, δ_loc, hδ_loc, fun P hP ↦ ?_⟩
  · change spatialReflectSol (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ _ (negS P₀_neg)) = _
    rw [hnegS_base, hbase, spatialReflectSol_homDWProfile]
  · have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun P ↦ codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ _ (negS P) (-ξ)) P₀_neg :=
      cdAt_comp hnegS_cd.contDiffAt (hcd (-ξ)) hnegS_base
    exact (hcomp.fst.prodMk (hcomp.snd.fst.neg.prodMk hcomp.snd.snd.neg)).congr_of_eventuallyEq
      (Eventually.of_forall fun P ↦ by simp only [spatialReflectSol_apply, negS])
  · have hdist_negS : ∀ Q : Param7, dist (negS P) (negS Q) = dist P Q := fun Q ↦ by
      rcases P with ⟨c1, α1, β1, h1, μ1, s1, Ω1⟩
      rcases Q with ⟨c2, α2, β2, h2, μ2, s2, Ω2⟩
      simp [negS, Prod.dist_eq, dist_neg_neg]
    have hP_lt := Metric.mem_ball.mp hP
    have hPn : negS P ∈ Metric.ball (baseParam7 α₀ β₀ h₀ μ₀) δP0 := by
      rw [Metric.mem_ball, ← hnegS_base, hdist_negS]
      exact hP_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hccp : P.1 ∈ Set.Ioo (-1 : ℝ) 1 := by
      have hlt := hP_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      rw [Prod.dist_eq] at hlt
      exact abs_lt.mp (by simpa [Real.dist_eq] using (le_max_left _ _).trans_lt hlt)
    have hs_neg : P.2.2.2.2.2.1 < 0 := by
      have hlt := hP_lt.trans_le (min_le_right _ _)
      rw [Prod.dist_eq] at hlt; have := (le_max_right _ _).trans_lt hlt
      rw [Prod.dist_eq] at this; have := (le_max_right _ _).trans_lt this
      rw [Prod.dist_eq] at this; have := (le_max_right _ _).trans_lt this
      rw [Prod.dist_eq] at this; have := (le_max_right _ _).trans_lt this
      rw [Prod.dist_eq] at this; have := (le_max_right _ _).trans_lt this
      rw [Prod.dist_eq] at this
      have hd := (le_max_left _ _).trans_lt this
      simp only [Real.dist_eq, sub_neg_eq_add] at hd
      linarith [(abs_lt.mp hd).2]
    obtain ⟨hrdw, hflat, _, _, huniq, _, _⟩ := hmain (negS P) hPn
    have hldw : IsLeftDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
        P.2.2.2.2.2.2 (spatialReflectSol (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le (negS P))) := by
      simpa only [neg_neg] using
        (isLeftDomainWall_spatialReflectSol_iff P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
          (-P.2.2.2.2.2.1) P.2.2.2.2.2.2 _).mpr hrdw
    have hflat' : IsFlatDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
        P.2.2.2.2.2.2 (spatialReflectSol (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le (negS P))) := by
      simpa only [neg_neg] using
        (isFlatDomainWall_spatialReflectSol_iff P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
          (-P.2.2.2.2.2.1) P.2.2.2.2.2.2 _).mpr hflat
    have hsol' := ((isLeftDomainWall_iff _ _ _ _ _ _ _ _).mp hldw).1
    refine ⟨hs_neg, hldw, hflat', fun u hu hdist ↦ ?_, fun ⟨hc0, hne⟩ ↦ ?_,
      fun hβ hcne ↦ ((isDomainWall_iff _ _ _ _ _ _ _ _).mpr
        (Or.inr hldw)).isInhomogeneousDomainWall_of_ccp_ne_zero hβ hccp hcne,
      exists_coherentAnsatz_isLLGSSolution hccp hsol'⟩
    · have hu' : IsCoherent2Sol (negS P).2.1 (negS P).2.2.1 (negS P).1 (negS P).2.2.2.1
          (negS P).2.2.2.2.1 (negS P).2.2.2.2.2.1 (negS P).2.2.2.2.2.2 (spatialReflectSol u) :=
        (isCoherent2Sol_spatialReflectSol_iff _ _ _ _ _ _ _ _).mpr hu
      have hdist' : ∀ ξ, dist (spatialReflectSol u ξ) (homDWProfile μ₀ 1 ξ) < δ_loc := fun ξ ↦ by
        rw [show homDWProfile μ₀ 1 = spatialReflectSol (homDWProfile μ₀ (-1)) by
          rw [spatialReflectSol_homDWProfile, neg_neg]]
        have hd : dist (spatialReflectSol u ξ) (spatialReflectSol (homDWProfile μ₀ (-1)) ξ) =
            dist (u (-ξ)) (homDWProfile μ₀ (-1) (-ξ)) := by
          simp only [spatialReflectSol_apply, Prod.dist_eq, dist_neg_neg]
        rw [hd]; exact hdist (-ξ)
      obtain ⟨ξ₀, ⟨hξ₀_Icc, hξ₀_eq⟩, hξ₀_uniq⟩ := huniq (spatialReflectSol u) hu' hdist'
      have htr : ∀ (c : ℝ) (v : ℝ → ℝ × ℝ × ℝ),
          spatialReflectSol (translateSol c v) = translateSol (-c) (spatialReflectSol v) := by
        intro c v; funext ξ; simp only [spatialReflectSol_apply, translateSol_apply]
        rw [show -(ξ + -c) = -ξ + c by ring]
      refine ⟨-ξ₀, ⟨⟨by linarith [hξ₀_Icc.2], by linarith [hξ₀_Icc.1]⟩, ?_⟩,
        fun ξ₁ ⟨hξ₁_Icc, hξ₁_eq⟩ ↦ ?_⟩
      · have h1 := congrArg spatialReflectSol hξ₀_eq
        rw [htr ξ₀ (spatialReflectSol u), spatialReflectSol_involutive] at h1
        exact h1
      · have h1 : translateSol (-ξ₁) (spatialReflectSol u) =
            codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le (negS P) := by
          rw [← htr ξ₁ u, hξ₁_eq]; exact spatialReflectSol_involutive _
        have hneg_eq := hξ₀_uniq (-ξ₁) ⟨⟨by linarith [hξ₁_Icc.2], by linarith [hξ₁_Icc.1]⟩, h1⟩
        linarith
    · rcases P with ⟨c, α, β, h, μ, s, Ω⟩; dsimp only at hc0 hne hldw ⊢; subst hc0
      rw [isInhomogeneousDomainWall_iff]
      refine ⟨(isDomainWall_iff _ _ _ _ _ _ _ _).mpr (Or.inr hldw), ?_⟩
      by_contra! hq
      obtain ⟨_, rfl, rfl, _⟩ := (isLeftDomainWall_and_hom_ccp_zero_iff _ _ _ _ _ _ _).mp
        ⟨hldw, hq⟩
      exact hne rfl

/-! ### 5. Corollary 1 (`cor:transition`, Amended Flat and Center Branches) -/

/-- Amended Corollary 1, flat branch (`cor:transition`, `main.tex:648-654`): at the center
threshold $h_0 = h^\ast(\alpha_0, \beta_0, \mu_0)$, perturbations satisfying the corrected
inequality $\Omega < \beta^- / \alpha + s^2 / 2$ yield smooth locally unique flat right-connecting
domain walls converging to $(Z^0_-, Z^\pi_-)$, inhomogeneous for $(c_p = 0, (s, \Omega) \neq
(s_0, \Omega_0))$ or $(\beta \neq 0, c_p \neq 0)$, and lifting to classical LLGS PDE solutions. -/
theorem cor_transition_flat {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hh₀ : h₀ = hUpperThreshold α₀ β₀ μ₀) :
    let hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀ :=
      ((div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀))) hα₀).trans_eq
        ((center_iff_s0Param hα₀ hμ₀).mp hh₀).symm).le
    let uFam := codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀
    uFam (baseParam7 α₀ β₀ h₀ μ₀) = homDWProfile μ₀ 1 ∧
      (∀ ξ, ContDiffAt ℝ (⊤ : ℕ∞) (fun P ↦ uFam P ξ) (baseParam7 α₀ β₀ h₀ μ₀)) ∧
      ∃ δP > 0, ∃ δ_loc > 0, ∀ P ∈ Metric.ball (baseParam7 α₀ β₀ h₀ μ₀) δP,
        P.2.2.2.2.2.2 < betaMinus P.2.2.1 P.1 / P.2.1 + P.2.2.2.2.2.1 ^ 2 / 2 →
        IsFlatDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
          (uFam P) ∧
        IsRightDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
          (uFam P) ∧
        Tendsto (uFam P) atBot
          (𝓝 (Z0Minus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) ∧
        Tendsto (uFam P) atTop
          (𝓝 (ZPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) ∧
        (∀ u : ℝ → ℝ × ℝ × ℝ,
          IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u →
          (∀ ξ, dist (u ξ) (homDWProfile μ₀ 1 ξ) < δ_loc) →
          ∃! ξ₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), translateSol ξ₀ u = uFam P) ∧
        ((P.1 = 0 → (P.2.2.2.2.2.1, P.2.2.2.2.2.2) ≠
              (s0Param P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2.1,
               omega0Param P.2.1 P.2.2.1 P.2.2.2.1) →
            IsInhomogeneousDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
              P.2.2.2.2.2.2 (uFam P)) ∧
          (P.2.2.1 ≠ 0 → P.1 ≠ 0 →
            IsInhomogeneousDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
              P.2.2.2.2.2.2 (uFam P))) ∧
        (∃ ϕ : ℝ → ℝ, (∀ ξ, HasDerivAt ϕ (uFam P ξ).2.2 ξ) ∧
          IsLLGSSolution P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
            (coherentAnsatz P.2.2.2.2.2.1 P.2.2.2.2.2.2 (uFam P) ϕ)) := by
  have hs₀_eq : s0Param α₀ β₀ h₀ μ₀ = 2 * Real.sqrt (-μ₀) / α₀ :=
    (center_iff_s0Param hα₀ hμ₀).mp hh₀
  have hs₀_pos : 0 < s0Param α₀ β₀ h₀ μ₀ :=
    (div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀))) hα₀).trans_eq hs₀_eq.symm
  obtain ⟨δP, hδP, δ_loc, hδ_loc, hcore⟩ := codim0_flat_core hα₀ hμ₀ hs₀_eq.symm.le
  refine ⟨codim0DW_baseParam7 hα₀ hμ₀ hs₀_pos.le, contDiffAt_codim0DW hα₀ hμ₀ hs₀_pos.le,
    δP, hδP, δ_loc, hδ_loc, fun P hP hΩ ↦ ?_⟩
  obtain ⟨hccp, htop, hbot, hflat, hrdw, huniq⟩ := hcore P hP hΩ
  exact ⟨hflat, hrdw, hbot, htop, huniq,
    ⟨fun h0 hne ↦ codim0_inhom_of_rightDW hccp hrdw (Or.inl ⟨h0, hne⟩),
     fun hβ hcne ↦ codim0_inhom_of_rightDW hccp hrdw (Or.inr ⟨hβ, hcne⟩)⟩,
    exists_coherentAnsatz_isLLGSSolution hccp ((isRightDomainWall_iff _ _ _ _ _ _ _ _).mp hrdw).1⟩

/-- Amended Corollary 1, center branch (`cor:transition`, `main.tex:648-654`): at the center
threshold $h_0 = h^\ast(\alpha_0, \beta_0, \mu_0)$, perturbations satisfying
$\Omega = \beta^- / \alpha + s^2 / 2$ and the corrected inequality
$\Omega < h + \mu + \frac{s^2}{4}(1 - \alpha^2)$ yield smooth locally unique right-connecting
domain walls for which flatness, convergence to `ZPiMinus`, and $\tilde{H} \to 0$ are mutually
equivalent, together with inhomogeneity and LLGS PDE lift. -/
theorem cor_transition_center {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hh₀ : h₀ = hUpperThreshold α₀ β₀ μ₀) :
    let hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀ :=
      ((div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀))) hα₀).trans_eq
        ((center_iff_s0Param hα₀ hμ₀).mp hh₀).symm).le
    let uFam := codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀
    uFam (baseParam7 α₀ β₀ h₀ μ₀) = homDWProfile μ₀ 1 ∧
      (∀ ξ, ContDiffAt ℝ (⊤ : ℕ∞) (fun P ↦ uFam P ξ) (baseParam7 α₀ β₀ h₀ μ₀)) ∧
      ∃ δP > 0, ∃ δ_loc > 0, ∀ P ∈ Metric.ball (baseParam7 α₀ β₀ h₀ μ₀) δP,
        P.2.2.2.2.2.2 = betaMinus P.2.2.1 P.1 / P.2.1 + P.2.2.2.2.2.1 ^ 2 / 2 →
        P.2.2.2.2.2.2 < P.2.2.2.1 + P.2.2.2.2.1 +
          P.2.2.2.2.2.1 ^ 2 / 4 * (1 - P.2.1 ^ 2) →
        IsRightDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
          (uFam P) ∧
        Tendsto (uFam P) atBot
          (𝓝 (Z0Minus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) ∧
        (∃ H_lim : ℝ, H_lim ≤ 0 ∧
          Tendsto (fun ξ ↦ hamiltonianPiDiff P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
            P.2.2.2.2.2.1 P.2.2.2.2.2.2 (uFam P ξ).2.1 (uFam P ξ).2.2) atTop (𝓝 H_lim)) ∧
        (IsFlatDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
            (uFam P) ↔
          Tendsto (fun ξ ↦ hamiltonianPiDiff P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
            P.2.2.2.2.2.1 P.2.2.2.2.2.2 (uFam P ξ).2.1 (uFam P ξ).2.2) atTop (𝓝 0)) ∧
        (Tendsto (uFam P) atTop
            (𝓝 (ZPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) ↔
          Tendsto (fun ξ ↦ hamiltonianPiDiff P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
            P.2.2.2.2.2.1 P.2.2.2.2.2.2 (uFam P ξ).2.1 (uFam P ξ).2.2) atTop (𝓝 0)) ∧
        (∀ u : ℝ → ℝ × ℝ × ℝ,
          IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u →
          (∀ ξ, dist (u ξ) (homDWProfile μ₀ 1 ξ) < δ_loc) →
          ∃! ξ₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), translateSol ξ₀ u = uFam P) ∧
        (((P.2.2.1 ≠ 0 ∧ P.1 ≠ 0) ∨ (P.1 = 0 ∧ (P.2.2.2.2.2.1, P.2.2.2.2.2.2) ≠
              (s0Param P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2.1,
               omega0Param P.2.1 P.2.2.1 P.2.2.2.1))) →
          IsInhomogeneousDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
            P.2.2.2.2.2.2 (uFam P)) ∧
        (∃ ϕ : ℝ → ℝ, (∀ ξ, HasDerivAt ϕ (uFam P ξ).2.2 ξ) ∧
          IsLLGSSolution P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
            (coherentAnsatz P.2.2.2.2.2.1 P.2.2.2.2.2.2 (uFam P) ϕ)) := by
  have hs₀_eq : s0Param α₀ β₀ h₀ μ₀ = 2 * Real.sqrt (-μ₀) / α₀ :=
    (center_iff_s0Param hα₀ hμ₀).mp hh₀
  have hs₀_pos : 0 < s0Param α₀ β₀ h₀ μ₀ :=
    (div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀))) hα₀).trans_eq hs₀_eq.symm
  refine ⟨codim0DW_baseParam7 hα₀ hμ₀ hs₀_pos.le, contDiffAt_codim0DW hα₀ hμ₀ hs₀_pos.le, ?_⟩
  obtain ⟨δP_rf, hδP_rf, δx, hδx, _, _, _, _, _, _, _, _, _, _, hrf⟩ :=
    rightFlow_center_dichotomy hα₀ hμ₀ hs₀_eq.symm.le
  obtain ⟨δ_loc, hδ_loc, hleft⟩ := eventually_left_bundle hα₀ hμ₀ hs₀_pos hδx
  obtain ⟨δP, hδP, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.Eventually.and (Metric.ball_mem_nhds (baseParam7 α₀ β₀ h₀ μ₀) hδP_rf) hleft)
  refine ⟨δP, hδP, δ_loc, hδ_loc, fun P hP hΩ hcenter ↦ ?_⟩
  obtain ⟨hPrf, hccp, huL_d, huL_θ, huL_0, huL_bot, huL_ball, hshift⟩ := hball P hP
  obtain ⟨huR_d, huR_θ, huR_θlim, _, _, hH_ex, hZ_iff, hfl_iff⟩ :=
    hrf P hPrf hΩ hcenter _ huL_ball
  obtain ⟨hrdw, hbot, hflat_bot, huniq⟩ := assemble_codim0DW hα₀ hμ₀ hs₀_pos.le hccp huL_d huL_θ
    huL_0 huL_bot hshift (fun ξ hξ ↦ (huR_d ξ hξ).1) huR_θ huR_θlim
  have hev_top : codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le P =ᶠ[atTop]
      rightFlowSol P (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le P 0) :=
    (eventually_gt_atTop 0).mono fun ξ hξ ↦ by simp [codim0DW_apply, glueTraj_of_gt hξ]
  have hev_H : (fun ξ ↦ hamiltonianPiDiff P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
        P.2.2.2.2.2.1 P.2.2.2.2.2.2 (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le P ξ).2.1
        (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le P ξ).2.2) =ᶠ[atTop]
      (fun ξ ↦ hamiltonianPiDiff P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
        P.2.2.2.2.2.2 (rightFlowSol P (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le P 0) ξ).2.1
        (rightFlowSol P (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le P 0) ξ).2.2) :=
    hev_top.mono fun _ h ↦ by dsimp only; rw [h]
  obtain ⟨H_lim, hH_le, hH_tend⟩ := hH_ex
  have hH_tend' : Tendsto (fun ξ ↦ hamiltonianPiDiff P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
      P.2.2.2.2.2.1 P.2.2.2.2.2.2 (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le P ξ).2.1
      (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le P ξ).2.2) atTop (𝓝 H_lim) :=
    hH_tend.congr' (hev_H.mono fun _ h ↦ h.symm)
  have hfl_iff' : IsFlatDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
      P.2.2.2.2.2.2 (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le P) ↔
      Tendsto (fun ξ ↦ hamiltonianPiDiff P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
        P.2.2.2.2.2.1 P.2.2.2.2.2.2 (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le P ξ).2.1
        (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le P ξ).2.2) atTop (𝓝 0) := by
    rw [isFlatDomainWall_iff,
      hasAbsLimitInExtReal_congr (hev_top.mono fun _ h ↦ congrArg (fun x ↦ x.2.2) h),
      hfl_iff, tendsto_congr' hev_H]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦
      ⟨(isDomainWall_iff _ _ _ _ _ _ _ _).mpr (Or.inl hrdw), hflat_bot, h⟩⟩
  have hZ_iff' : Tendsto (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le P) atTop
      (𝓝 (ZPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) ↔
      Tendsto (fun ξ ↦ hamiltonianPiDiff P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
        P.2.2.2.2.2.1 P.2.2.2.2.2.2 (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le P ξ).2.1
        (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le P ξ).2.2) atTop (𝓝 0) := by
    rw [tendsto_congr' hev_top, hZ_iff, tendsto_congr' hev_H]
  exact ⟨hrdw, hbot, ⟨H_lim, hH_le, hH_tend'⟩, hfl_iff', hZ_iff', huniq,
    fun h ↦ codim0_inhom_of_rightDW hccp hrdw h.symm,
    exists_coherentAnsatz_isLLGSSolution hccp ((isRightDomainWall_iff _ _ _ _ _ _ _ _).mp hrdw).1⟩

/-! ### 6. LLG (`β = 0`) Flat Inhomogeneous Domain Wall Corollary and `β = 0` Witness -/

/-- LLG ($\beta = 0$) codimension-0 corollary: for $\alpha_0 > 0$, $\mu_0 < 0$, and
$h_0 > h^\ast(\alpha_0, 0, \mu_0)$, every perturbed speed-frequency pair
$(s, \Omega) \neq (s_0, \Omega_0)$ in a punctured ball around $(s_0, \Omega_0)$ admits a flat
inhomogeneous right-connecting domain wall lifting to a classical solution of the LLG PDE
`IsLLGSolution`. -/
theorem cor_llg_codim0_flat {α₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hh₀ : hUpperThreshold α₀ 0 μ₀ < h₀) :
    ∃ δ > 0, ∀ s Ω : ℝ,
      dist (s, Ω) (s0Param α₀ 0 h₀ μ₀, omega0Param α₀ 0 h₀) < δ →
      (s, Ω) ≠ (s0Param α₀ 0 h₀ μ₀, omega0Param α₀ 0 h₀) →
      ∃ u : ℝ → ℝ × ℝ × ℝ, ∃ ϕ : ℝ → ℝ,
        IsRightDomainWall α₀ 0 0 h₀ μ₀ s Ω u ∧
        IsFlatDomainWall α₀ 0 0 h₀ μ₀ s Ω u ∧
        IsInhomogeneousDomainWall α₀ 0 0 h₀ μ₀ s Ω u ∧
        (∀ ξ, HasDerivAt ϕ (u ξ).2.2 ξ) ∧
        IsLLGSolution α₀ h₀ μ₀ (coherentAnsatz s Ω u ϕ) := by
  obtain ⟨_, _, δP, hδP, _, _, hmain⟩ := theo_codim0 hα₀ hμ₀ hh₀
  refine ⟨δP, hδP, fun s Ω hdist hne ↦ ?_⟩
  let P : Param7 := (0, α₀, 0, h₀, μ₀, s, Ω)
  have hP : P ∈ Metric.ball (baseParam7 α₀ 0 h₀ μ₀) δP := by
    rw [Metric.mem_ball]
    have hEq : dist P (baseParam7 α₀ 0 h₀ μ₀) =
        dist (s, Ω) (s0Param α₀ 0 h₀ μ₀, omega0Param α₀ 0 h₀) := by
      simp [P, baseParam7_apply, Prod.dist_eq]
    rwa [hEq]
  obtain ⟨hrdw, hflat, _, _, _, hinhom, ϕ, hϕ, hllgs⟩ := hmain P hP
  exact ⟨_, ϕ, hrdw, hflat, hinhom (Or.inl ⟨rfl, hne⟩), hϕ,
    (isLLGSSolution_beta_zero_iff α₀ 0 h₀ μ₀ _).mp hllgs⟩

/-- Explicit counterexample witness for the unguarded $c_p \neq 0$ inhomogeneity claim in
Theorem 1 (`main.tex:635, 641`): at $(\alpha, \beta, c_p, h, \mu) = (1, 0, 1/2, 5, -1)$, we are in
the codimension-0 regime $h > h^\ast = 4$ with $c_p = 1/2 \neq 0$, yet `homDWProfile (-1) 1`
remains a homogeneous (hence not inhomogeneous) right-connecting domain wall at $(s_0, \Omega_0)$
and the $c_p$-derivative of `(E0Saddle ...).2.2` vanishes identically at $c_p = 0$. -/
theorem theo_codim0_beta_zero_ccp_counterexample :
    hUpperThreshold 1 0 (-1) < (5 : ℝ) ∧
      ((1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧ (1 / 2 : ℝ) ≠ 0) ∧
      IsRightDomainWall 1 0 (1 / 2) 5 (-1) (s0Param 1 0 5 (-1)) (omega0Param 1 0 5)
        (homDWProfile (-1) 1) ∧
      IsHomogeneousDomainWall 1 0 (1 / 2) 5 (-1) (s0Param 1 0 5 (-1)) (omega0Param 1 0 5)
        (homDWProfile (-1) 1) ∧
      ¬IsInhomogeneousDomainWall 1 0 (1 / 2) 5 (-1) (s0Param 1 0 5 (-1)) (omega0Param 1 0 5)
        (homDWProfile (-1) 1) ∧
      deriv (fun c : ℝ ↦
        (E0Saddle (c, 1, 0, 5, -1, s0Param 1 0 5 (-1), omega0Param 1 0 5)).2.2) 0 = 0 := by
  have hh : hUpperThreshold 1 0 (-1) < (5 : ℝ) := by simp [hUpperThreshold_apply]; norm_num
  have hμ : (-1 : ℝ) < 0 := by norm_num
  have hs₀ : 0 ≤ s0Param 1 0 5 (-1) := by
    simp only [s0Param_apply, one_mul, sub_zero, neg_neg, Real.sqrt_one, one_pow]; positivity
  obtain ⟨hrdw0, _⟩ := homDWProfile_one_isRightDomainWall (α := 1) (β := 0) (h := 5) hμ
  have hfield_eq : coherent2Field 1 0 (1 / 2) 5 (-1) (s0Param 1 0 5 (-1)) (omega0Param 1 0 5) =
      coherent2Field 1 0 0 5 (-1) (s0Param 1 0 5 (-1)) (omega0Param 1 0 5) := by
    funext u; simp [coherent2Field_apply]
  have hrdw : IsRightDomainWall 1 0 (1 / 2) 5 (-1) (s0Param 1 0 5 (-1)) (omega0Param 1 0 5)
      (homDWProfile (-1) 1) := by
    rw [isRightDomainWall_iff, isCoherent2Sol_iff, hfield_eq]
    simpa only [isCoherent2Sol_iff] using (isRightDomainWall_iff _ _ _ _ _ _ _ _).mp hrdw0
  have hhom : IsHomogeneousDomainWall 1 0 (1 / 2) 5 (-1) (s0Param 1 0 5 (-1)) (omega0Param 1 0 5)
      (homDWProfile (-1) 1) :=
    (isHomogeneousDomainWall_iff _ _ _ _ _ _ _ _).mpr
      ⟨(isDomainWall_iff _ _ _ _ _ _ _ _).mpr (Or.inl hrdw), fun _ ↦ by simp [homDWProfile_apply]⟩
  have hnot_inhom : ¬IsInhomogeneousDomainWall 1 0 (1 / 2) 5 (-1) (s0Param 1 0 5 (-1))
      (omega0Param 1 0 5) (homDWProfile (-1) 1) := by
    rw [isInhomogeneousDomainWall_iff]; rintro ⟨_, ξ, hξ⟩; simp [homDWProfile_apply] at hξ
  have hderiv : deriv (fun c : ℝ ↦
      (E0Saddle (c, 1, 0, 5, -1, s0Param 1 0 5 (-1), omega0Param 1 0 5)).2.2) 0 = 0 := by
    rw [(hasDerivAt_E0Saddle_q_ccp (α₀ := 1) (β₀ := 0) (h₀ := 5) (μ₀ := -1) zero_lt_one hμ
      hs₀).deriv]
    simp
  exact ⟨hh, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, hrdw, hhom, hnot_inhom, hderiv⟩

end Papers.arxiv_1907_07470
end
