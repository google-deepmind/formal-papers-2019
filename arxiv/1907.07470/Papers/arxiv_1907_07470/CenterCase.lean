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

public import Papers.arxiv_1907_07470.CenterTaylorBound
public import Papers.arxiv_1907_07470.CodimZero
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Compactness.Compact


/-!
# Center-Case Theorem 2 and Corollary 2 (`arXiv:1907.07470`)

This module completes the proof of Theorem 2 (`theo:center`, `main.tex:663-665`, Appendix
`main.tex:876-1091`) and Corollary 2 (`main.tex:680-681`, LLG flat and non-flat branches) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_07470.theo_center`: Theorem 2 (`theo:center`) for the smooth center-case
  family from Corollary 1 (`cor_transition_center`), establishing the zero-level surface
  characterization of flat domain walls, the cusp bound
  $|h - h_0|^2 + |s - s_0|^2 \le C |c_p|^3$,
  and non-flatness of all perturbed walls not equal to `homDWProfile μ₀ 1` when $c_p = 0$ or
  $\beta_0 = 0$.
* `Papers.arxiv_1907_07470.cor_llg_center_nonflat` and
  `Papers.arxiv_1907_07470.cor_llg_inhom_dw`: Corollary 2 (`main.tex:680-681`) on the existence
  of both flat and non-flat inhomogeneous domain walls in the LLG ($\beta = 0$) equation.
-/

public section

namespace Papers.arxiv_1907_07470

open Filter Topology Set

/-! ### 4. Independence of `c_+` When `β = 0` -/

private lemma codim0DW_centerParamMap_apply {α₀ β₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ (hUpperThreshold α₀ β₀ μ₀) μ₀) (η : ℝ × ℝ × ℝ) :
    codim0DW α₀ β₀ (hUpperThreshold α₀ β₀ μ₀) μ₀ hα₀ hμ₀ hs₀ (centerParamMap α₀ β₀ μ₀ η) =
      centerSol α₀ β₀ μ₀ hα₀ hμ₀ η := by
  funext ξ
  simp only [codim0DW_apply, centerSol_apply]

/-- When $\beta_0 = 0$, the center-case solution `centerSol α₀ 0 μ₀ hα₀ hμ₀ (ccp, s, h)` is
locally independent of `ccp`: it coincides identically on $\mathbb{R}$ with the `ccp = 0`
solution `centerSol α₀ 0 μ₀ hα₀ hμ₀ (0, s, h)`. -/
private theorem centerSol_beta_zero_indep_ccp {α₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0) :
    let h₀ := hUpperThreshold α₀ 0 μ₀
    let κ₀ := Real.sqrt (-μ₀)
    let η₀ : ℝ × ℝ × ℝ := (0, 2 * κ₀ / α₀, h₀)
    ∃ δ > 0, ∀ η ∈ Metric.ball η₀ δ,
      centerSol α₀ 0 μ₀ hα₀ hμ₀ η = centerSol α₀ 0 μ₀ hα₀ hμ₀ (0, η.2.1, η.2.2) := by
  intro h₀ κ₀ η₀
  have hκ₀ : 0 < κ₀ := Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)
  set hs₀_le := (s0Param_hUpperThreshold_pos (β₀ := 0) hα₀ hμ₀).le
  set P₀ := baseParam7 α₀ 0 h₀ μ₀
  have hPm0 : centerParamMap α₀ 0 μ₀ η₀ = P₀ := centerParamMap_base hα₀ hμ₀
  obtain ⟨δ_u, hδ_u, huniq_ev⟩ := leftManifoldSol_localUnique (β₀ := 0) hα₀ hμ₀ hs₀_le
  have hP_cd : ContDiffAt ℝ (⊤ : ℕ∞) (centerParamMap α₀ 0 μ₀) η₀ := by
    have hfun : centerParamMap α₀ 0 μ₀ = fun η : ℝ × ℝ × ℝ ↦
        (η.1, α₀, 0, η.2.2, μ₀, η.2.1, (0 : ℝ) / (1 - η.1) / α₀ + η.2.1 ^ 2 / 2) := by
      funext η; simp [centerParamMap_apply, betaMinus_apply]
    rw [hfun]
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun η : ℝ × ℝ × ℝ ↦ η.1) η₀ := by fun_prop
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun η : ℝ × ℝ × ℝ ↦ η.2.1) η₀ := by fun_prop
    have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun η : ℝ × ℝ × ℝ ↦ η.2.2) η₀ := by fun_prop
    exact h1.prodMk (contDiffAt_const.prodMk (contDiffAt_const.prodMk
      (h3.prodMk (contDiffAt_const.prodMk (h2.prodMk ((((contDiffAt_const (c := (0 : ℝ))).div
        ((contDiffAt_const (c := (1 : ℝ))).sub h1) (by simp [η₀])).div_const α₀).add
          ((h2.pow 2).div_const 2)))))))
  -- Uniform `(-∞, 0]` closeness of `leftManifoldSol` to `homDWProfile μ₀ 1` near `P₀`
  have hW_c := (contDiffAt_leftManifoldW (β₀ := 0) hα₀ hμ₀ hs₀_le).continuousAt
  have hW0 := leftManifoldW_baseParam7 (β₀ := 0) hα₀ hμ₀ hs₀_le
  have hE_c := (contDiffAt_E0Saddle (β₀ := 0) hα₀ hμ₀ hs₀_le).continuousAt
  have hE0 := E0Saddle_baseParam7 (β₀ := 0) hα₀ hμ₀ hs₀_le
  have hW_ev : ∀ᶠ P in 𝓝 P₀,
      ‖leftManifoldW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P‖ < δ_u / 2 := by
    refine hW_c.norm.eventually (Iio_mem_nhds ?_)
    change ‖leftManifoldW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P₀‖ < δ_u / 2
    rw [hW0, norm_zero]; positivity
  have hE_ev : ∀ᶠ P in 𝓝 P₀, ‖(E0Saddle P).2 - (κ₀, (0 : ℝ))‖ < δ_u / 2 := by
    refine ((hE_c.snd.sub continuousAt_const).norm).eventually (Iio_mem_nhds ?_)
    change ‖(E0Saddle P₀).2 - (κ₀, (0 : ℝ))‖ < δ_u / 2
    rw [hE0, sub_self, norm_zero]; positivity
  have hθ0_ev := leftManifoldSol_zero_theta (β₀ := 0) hα₀ hμ₀ hs₀_le
  obtain ⟨_, _, δP_c, hδP_c, _, _, hcor⟩ := cor_transition_center (β₀ := 0) hα₀ hμ₀ rfl
  have hP_ev : ∀ᶠ P in 𝓝 P₀,
      (∀ u : ℝ → ℝ × ℝ × ℝ,
        IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u →
        (∀ ξ ≤ 0, dist (u ξ) (homDWProfile μ₀ 1 ξ) < δ_u) →
        (u 0).1 = Real.pi / 2 →
        ∀ ξ ≤ 0, u ξ = leftManifoldSol α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P ξ) ∧
      ‖leftManifoldW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P‖ < δ_u / 2 ∧
      ‖(E0Saddle P).2 - (κ₀, (0 : ℝ))‖ < δ_u / 2 ∧
      (leftManifoldSol α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P 0).1 = Real.pi / 2 ∧
      P ∈ Metric.ball P₀ δP_c ∧
      P.1 ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine huniq_ev.and (hW_ev.and (hE_ev.and (hθ0_ev.and
      (Filter.Eventually.and (Metric.ball_mem_nhds P₀ hδP_c)
        (continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by simp) (by simp)))))))
  have hη_ev : ∀ᶠ η in 𝓝 η₀,
      centerParamMap α₀ 0 μ₀ η ∈ {P |
        (∀ u : ℝ → ℝ × ℝ × ℝ,
          IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u →
          (∀ ξ ≤ 0, dist (u ξ) (homDWProfile μ₀ 1 ξ) < δ_u) →
          (u 0).1 = Real.pi / 2 →
          ∀ ξ ≤ 0, u ξ = leftManifoldSol α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P ξ) ∧
        ‖leftManifoldW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P‖ < δ_u / 2 ∧
        ‖(E0Saddle P).2 - (κ₀, (0 : ℝ))‖ < δ_u / 2 ∧
        (leftManifoldSol α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P 0).1 = Real.pi / 2 ∧
        P ∈ Metric.ball P₀ δP_c ∧
        P.1 ∈ Set.Ioo (-1 : ℝ) 1} ∧
      betaMinus 0 η.1 / α₀ + η.2.1 ^ 2 / 2 <
        η.2.2 + μ₀ + η.2.1 ^ 2 / 4 * (1 - α₀ ^ 2) := by
    have hrad_val : h₀ + μ₀ + (2 * κ₀ / α₀) ^ 2 / 4 * (1 - α₀ ^ 2) -
        (betaMinus 0 0 / α₀ + (2 * κ₀ / α₀) ^ 2 / 2) = (κ₀ / α₀) ^ 2 := by
      have hκ2 : κ₀ ^ 2 = -μ₀ := Real.sq_sqrt (neg_pos.mpr hμ₀).le
      simp only [h₀, hUpperThreshold_apply, betaMinus_apply, zero_div]
      field_simp [hα₀.ne']; nlinarith
    have hrad_cont : ContinuousAt (fun η : ℝ × ℝ × ℝ ↦
        η.2.2 + μ₀ + η.2.1 ^ 2 / 4 * (1 - α₀ ^ 2) -
          (betaMinus 0 η.1 / α₀ + η.2.1 ^ 2 / 2)) η₀ := by
      have hfun : (fun η : ℝ × ℝ × ℝ ↦
          η.2.2 + μ₀ + η.2.1 ^ 2 / 4 * (1 - α₀ ^ 2) - (betaMinus 0 η.1 / α₀ + η.2.1 ^ 2 / 2)) =
          fun η : ℝ × ℝ × ℝ ↦ η.2.2 + μ₀ + η.2.1 ^ 2 / 4 * (1 - α₀ ^ 2) -
            (η.2.1 ^ 2 / 2) := by
        funext η; simp [betaMinus_apply]
      rw [hfun]
      have h2 : ContinuousAt (fun η : ℝ × ℝ × ℝ ↦ η.2.1) η₀ :=
        (continuous_fst.comp continuous_snd).continuousAt
      have h3 : ContinuousAt (fun η : ℝ × ℝ × ℝ ↦ η.2.2) η₀ :=
        (continuous_snd.comp continuous_snd).continuousAt
      exact ((h3.add continuousAt_const).add (((h2.pow 2).div_const 4).mul continuousAt_const)).sub
        ((h2.pow 2).div_const 2)
    refine (hP_cd.continuousAt.eventually (by rw [hPm0]; exact hP_ev)).and
      ((hrad_cont.eventually (Ioi_mem_nhds (by
        change 0 < h₀ + μ₀ + (2 * κ₀ / α₀) ^ 2 / 4 * (1 - α₀ ^ 2) -
          (betaMinus 0 0 / α₀ + (2 * κ₀ / α₀) ^ 2 / 2)
        rw [hrad_val]; positivity))).mono fun _ h ↦ sub_pos.mp h)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hη_ev
  refine ⟨δ, hδ, fun η hη ↦ ?_⟩
  have hη0_mem : (0, η.2.1, η.2.2) ∈ Metric.ball η₀ δ := by
    rw [Metric.mem_ball, Prod.dist_eq] at hη ⊢
    simpa [η₀, dist_self] using (le_max_right _ _).trans_lt hη
  obtain ⟨⟨huniq_η, _, _, _, _, hccp_η⟩, _⟩ := hball η hη
  obtain ⟨⟨_, hW_0, hE_0, hθ0_0, hP_0, _⟩, hcenter_0⟩ := hball (0, η.2.1, η.2.2) hη0_mem
  set Pη := centerParamMap α₀ 0 μ₀ η
  set P0 := centerParamMap α₀ 0 μ₀ (0, η.2.1, η.2.2)
  have hfield_eq : coherent2Field α₀ 0 η.1 η.2.2 μ₀ η.2.1 (betaMinus 0 η.1 / α₀ + η.2.1 ^ 2 / 2) =
      coherent2Field α₀ 0 0 η.2.2 μ₀ η.2.1 (betaMinus 0 0 / α₀ + η.2.1 ^ 2 / 2) := by
    funext x; simp [coherent2Field_apply, betaMinus_apply]
  -- `u0 = centerSol ... (0, η.2.1, η.2.2)` solves the `P0` ODE, hence also the `Pη` ODE
  let u0 := centerSol α₀ 0 μ₀ hα₀ hμ₀ (0, η.2.1, η.2.2)
  have hu0_sol0 : IsCoherent2Sol P0.2.1 P0.2.2.1 P0.1 P0.2.2.2.1 P0.2.2.2.2.1
      P0.2.2.2.2.2.1 P0.2.2.2.2.2.2 u0 := by
    have hP0_surf : P0.2.2.2.2.2.2 = betaMinus P0.2.2.1 P0.1 / P0.2.1 + P0.2.2.2.2.2.1 ^ 2 / 2 := by
      simp [P0, centerParamMap_apply]
    have hP0_lt : P0.2.2.2.2.2.2 <
        P0.2.2.2.1 + P0.2.2.2.2.1 + P0.2.2.2.2.2.1 ^ 2 / 4 * (1 - P0.2.1 ^ 2) := by
      simpa [P0, centerParamMap_apply] using hcenter_0
    have hrdw := (hcor P0 hP_0 hP0_surf hP0_lt).1
    have heq : codim0DW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P0 = u0 :=
      codim0DW_centerParamMap_apply (β₀ := 0) hα₀ hμ₀ hs₀_le (0, η.2.1, η.2.2)
    rw [heq] at hrdw
    exact ((isRightDomainWall_iff _ _ _ _ _ _ _ _).mp hrdw).1
  have hu0_solη : IsCoherent2Sol Pη.2.1 Pη.2.2.1 Pη.1 Pη.2.2.2.1 Pη.2.2.2.2.1
      Pη.2.2.2.2.2.1 Pη.2.2.2.2.2.2 u0 := by
    rw [isCoherent2Sol_iff]
    simpa [Pη, P0, hfield_eq] using (isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp hu0_sol0
  have hu0_close : ∀ ξ ≤ 0, dist (u0 ξ) (homDWProfile μ₀ 1 ξ) < δ_u := by
    intro ξ hξ
    have hu0_L : u0 ξ = leftManifoldSol α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P0 ξ := by
      dsimp only [u0, P0]
      rw [centerSol_apply, glueTraj_of_le hξ]
    have hmin_eq : (⟨min ξ 0, min_le_right ξ 0⟩ : Set.Iic (0 : ℝ)) = ⟨ξ, hξ⟩ :=
      Subtype.ext (min_eq_left hξ)
    have hL_val : leftManifoldSol α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P0 ξ =
        (2 * Real.arctan (Real.exp (κ₀ * ξ)) +
            (leftManifoldW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P0).1 ⟨ξ, hξ⟩,
          (E0Saddle P0).2.1 + (leftManifoldW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P0).2.1 ⟨ξ, hξ⟩,
          (E0Saddle P0).2.2 + (leftManifoldW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P0).2.2 ⟨ξ, hξ⟩) := by
      dsimp only [h₀]
      rw [leftManifoldSol_apply, hmin_eq]
    rw [hu0_L, hL_val, dist_eq_norm, homDWProfile_apply, one_mul]
    have hdiff : (2 * Real.arctan (Real.exp (κ₀ * ξ)) +
          (leftManifoldW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P0).1 ⟨ξ, hξ⟩,
        (E0Saddle P0).2.1 + (leftManifoldW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P0).2.1 ⟨ξ, hξ⟩,
        (E0Saddle P0).2.2 + (leftManifoldW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P0).2.2 ⟨ξ, hξ⟩) -
        (2 * Real.arctan (Real.exp (κ₀ * ξ)), κ₀, (0 : ℝ)) =
        ((leftManifoldW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P0).1 ⟨ξ, hξ⟩,
         (leftManifoldW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P0).2.1 ⟨ξ, hξ⟩,
         (leftManifoldW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P0).2.2 ⟨ξ, hξ⟩) +
        ((0 : ℝ), (E0Saddle P0).2.1 - κ₀, (E0Saddle P0).2.2 - 0) := by
      ext <;> simp <;> ring
    rw [hdiff]
    have hW_pt : ‖((leftManifoldW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P0).1 ⟨ξ, hξ⟩,
        (leftManifoldW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P0).2.1 ⟨ξ, hξ⟩,
        (leftManifoldW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P0).2.2 ⟨ξ, hξ⟩)‖ < δ_u / 2 := by
      have h1 := BoundedContinuousFunction.norm_coe_le_norm
        (leftManifoldW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P0).1 ⟨ξ, hξ⟩
      have h2 := BoundedContinuousFunction.norm_coe_le_norm
        (leftManifoldW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P0).2.1 ⟨ξ, hξ⟩
      have h3 := BoundedContinuousFunction.norm_coe_le_norm
        (leftManifoldW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P0).2.2 ⟨ξ, hξ⟩
      have hn1 := h1.trans (norm_fst_le (leftManifoldW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P0))
      have hn2 := h2.trans ((norm_fst_le _).trans
        (norm_snd_le (leftManifoldW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P0)))
      have hn3 := h3.trans ((norm_snd_le _).trans
        (norm_snd_le (leftManifoldW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P0)))
      rw [Prod.norm_def, Prod.norm_def]
      exact (max_le hn1 (max_le hn2 hn3)).trans_lt hW_0
    have hE_pt : ‖((0 : ℝ), (E0Saddle P0).2.1 - κ₀, (E0Saddle P0).2.2 - 0)‖ < δ_u / 2 := by
      simpa [Prod.norm_def] using hE_0
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hu0_theta0 : (u0 0).1 = Real.pi / 2 := by
    have : u0 0 = leftManifoldSol α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le P0 0 := by
      dsimp only [u0, P0]
      rw [centerSol_apply, glueTraj_of_le le_rfl]
    rw [this]; exact hθ0_0
  have hleft_eq : ∀ ξ ≤ 0,
      u0 ξ = leftManifoldSol α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le Pη ξ :=
    huniq_η u0 hu0_solη hu0_close hu0_theta0
  funext ξ
  rcases le_or_gt ξ 0 with hle | hgt
  · rw [centerSol_apply, glueTraj_of_le hle]
    exact (hleft_eq ξ hle).symm
  · rw [centerSol_apply, glueTraj_of_gt hgt]
    have h0_eq : u0 0 = leftManifoldSol α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀_le Pη 0 := hleft_eq 0 le_rfl
    exact rightFlowSol_eq_of_isCoherent2Sol hccp_η hu0_solη h0_eq ξ

/-! ### 5. Theorem 2 (`theo:center`) and Corollary 2 (`β = 0`, LLG) -/

private lemma cusp_bound_of_quad {c_Q C_Q : ℝ} (hc_Q : 0 < c_Q) (hC_Q : 0 < C_Q)
    {ccp ds dh : ℝ}
    (hQ_abs : c_Q * (ds ^ 2 + dh ^ 2) ≤ C_Q * ‖((ccp : ℝ), ds, dh)‖ ^ 3)
    (hη_small : ‖((ccp : ℝ), ds, dh)‖ < c_Q / (16 * C_Q)) :
    dh ^ 2 + ds ^ 2 ≤ (16 * C_Q / c_Q) * |ccp| ^ 3 := by
  set m : ℝ := max |ds| |dh|
  have hm_nn : 0 ≤ m := le_max_of_le_left (abs_nonneg _)
  have hnorm_eq : ‖((ccp : ℝ), ds, dh)‖ = max |ccp| m := by
    simp [m, Prod.norm_def, Real.norm_eq_abs]
  have hnorm_le : ‖((ccp : ℝ), ds, dh)‖ ≤ |ccp| + m := by
    rw [hnorm_eq]
    exact max_le (le_add_of_nonneg_right hm_nn) (le_add_of_nonneg_left (abs_nonneg _))
  have hm_sq : m ^ 2 ≤ ds ^ 2 + dh ^ 2 := by
    dsimp only [m]
    rcases le_total |ds| |dh| with hle | hle
    · rw [max_eq_right hle, sq_abs]; linarith [sq_nonneg ds]
    · rw [max_eq_left hle, sq_abs]; linarith [sq_nonneg dh]
  have hm_lt : m < c_Q / (16 * C_Q) := by
    have hle : m ≤ ‖((ccp : ℝ), ds, dh)‖ := by rw [hnorm_eq]; exact le_max_right _ _
    exact hle.trans_lt hη_small
  have hcube : ‖((ccp : ℝ), ds, dh)‖ ^ 3 ≤ 4 * (|ccp| ^ 3 + m ^ 3) := by
    have h1 : (|ccp| + m) ^ 3 ≤ 4 * (|ccp| ^ 3 + m ^ 3) := by
      nlinarith [sq_nonneg (|ccp| - m), abs_nonneg ccp, hm_nn]
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 3).trans h1
  have h4m3 : 4 * C_Q * m ^ 3 ≤ (c_Q / 2) * (ds ^ 2 + dh ^ 2) := by
    have h1 : 4 * C_Q * m ≤ c_Q / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * C_Q)).mp hm_lt
      linarith
    have h2 : 4 * C_Q * m ^ 3 = (4 * C_Q * m) * m ^ 2 := by ring
    rw [h2]
    exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg m)).trans
      (mul_le_mul_of_nonneg_left hm_sq (by positivity))
  have h1 : c_Q * (ds ^ 2 + dh ^ 2) ≤ 4 * C_Q * |ccp| ^ 3 + 4 * C_Q * m ^ 3 := by
    calc
      c_Q * (ds ^ 2 + dh ^ 2) ≤ C_Q * ‖((ccp : ℝ), ds, dh)‖ ^ 3 := hQ_abs
      _ ≤ C_Q * (4 * (|ccp| ^ 3 + m ^ 3)) := mul_le_mul_of_nonneg_left hcube hC_Q.le
      _ = 4 * C_Q * |ccp| ^ 3 + 4 * C_Q * m ^ 3 := by ring
  have hfinal : (c_Q / 2) * (ds ^ 2 + dh ^ 2) ≤ 4 * C_Q * |ccp| ^ 3 := by linarith only [h1, h4m3]
  have hfinal' : (dh ^ 2 + ds ^ 2) * c_Q ≤ 16 * C_Q * |ccp| ^ 3 := by
    have hpos : 0 ≤ C_Q * |ccp| ^ 3 := by positivity
    linarith only [hfinal, hpos]
  rw [div_mul_eq_mul_div, le_div_iff₀ hc_Q]
  exact hfinal'

private lemma eq_zero_of_quad_le_cube {c_Q C_Q ds dh : ℝ} (hc_Q : 0 < c_Q) (hC_Q : 0 < C_Q)
    (hQ_abs : c_Q * (ds ^ 2 + dh ^ 2) ≤ C_Q * (max |ds| |dh|) ^ 3)
    (hm_lt : max |ds| |dh| < c_Q / (16 * C_Q)) :
    ds = 0 ∧ dh = 0 := by
  have hcusp := cusp_bound_of_quad hc_Q hC_Q (ccp := 0)
    (by simpa [Prod.norm_def, Real.norm_eq_abs] using hQ_abs)
    (by simpa [Prod.norm_def, Real.norm_eq_abs] using hm_lt)
  rw [abs_zero, zero_pow (by norm_num), mul_zero] at hcusp
  have h1 : ds ^ 2 ≤ 0 := by linarith [sq_nonneg dh, hcusp]
  have h2 : dh ^ 2 ≤ 0 := by linarith [sq_nonneg ds, hcusp]
  have h3 : ds ^ 2 = 0 := le_antisymm h1 (sq_nonneg ds)
  have h4 : dh ^ 2 = 0 := le_antisymm h2 (sq_nonneg dh)
  exact ⟨sq_eq_zero_iff.mp h3, sq_eq_zero_iff.mp h4⟩

/-- Theorem 2 (`theo:center`, `main.tex:663-665`, Appendix `main.tex:876-1091`):
For fixed $\alpha_0 > 0$, $\beta_0 \in \mathbb{R}$, and $\mu_0 < 0$ at the center-case threshold
$h_0 = h^\ast(\alpha_0, \beta_0, \mu_0)$ and $s_0 = 2\sqrt{-\mu_0}/\alpha_0$, consider the smooth
family of right-connecting domain walls `centerSol` from Corollary 1 (`cor_transition_center`) on
the center surface $\Omega = \beta^- / \alpha_0 + s^2 / 2$ parameterized by
$\eta = (c_p, s, h)$ near $\eta_0 = (0, s_0, h_0)$:
1. It agrees identically with `codim0DW` restricted to `centerParamMap`, equals `homDWProfile μ₀ 1`
   at $\eta_0$, and is $C^\infty$ in $\eta$ at $\eta_0$.
2. Flat domain walls occur precisely on the zero-level surface
   `{η | centerHamiltonianLim ... η = 0}`
   of the asymptotic south-pole Hamiltonian limit `centerHamiltonianLim`.
3. The second-order approximation (`eq:second order approx`)
   $|H_{\lim}(\eta) - Q_{\mathrm{center}}(s - s_0, h - h_0)| \le C_Q \|\eta - \eta_0\|^3$ holds.
4. Every flat domain wall in this neighborhood satisfies the cusp bound
   $|h - h_0|^2 + |s - s_0|^2 \le C_{\mathrm{cusp}} |c_p|^3$.
5. All domain walls not equal to `homDWProfile μ₀ 1` with $c_p = 0$ or $\beta_0 = 0$ are non-flat.
6. Every wall with $(\beta_0 \neq 0 \land c_p \neq 0)$ or $(c_p = 0 \land (s, h) \neq (s_0, h_0))$
   is inhomogeneous, and every wall in the family lifts to a classical `IsLLGSSolution`. -/
theorem theo_center {α₀ β₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0) :
    let h₀ := hUpperThreshold α₀ β₀ μ₀
    let s₀ := 2 * Real.sqrt (-μ₀) / α₀
    let η₀ : ℝ × ℝ × ℝ := (0, s₀, h₀)
    let hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀ := (s0Param_hUpperThreshold_pos hα₀ hμ₀).le
    let uFam := centerSol α₀ β₀ μ₀ hα₀ hμ₀
    uFam η₀ = homDWProfile μ₀ 1 ∧
      (∀ ξ, ContDiffAt ℝ (⊤ : ℕ∞) (fun η ↦ uFam η ξ) η₀) ∧
      ∃ δ > 0, ∃ C_Q > 0, ∃ C_cusp > 0, ∀ η ∈ Metric.ball η₀ δ,
        let ccp := η.1; let s := η.2.1; let h := η.2.2
        let Ω := betaMinus β₀ ccp / α₀ + s ^ 2 / 2
        let P := centerParamMap α₀ β₀ μ₀ η
        uFam η = codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ∧
        IsRightDomainWall α₀ β₀ ccp h μ₀ s Ω (uFam η) ∧
        Tendsto (fun ξ ↦ hamiltonianPiDiff α₀ β₀ ccp h μ₀ s Ω (uFam η ξ).2.1 (uFam η ξ).2.2)
          atTop (𝓝 (centerHamiltonianLim α₀ β₀ μ₀ hα₀ hμ₀ η)) ∧
        (IsFlatDomainWall α₀ β₀ ccp h μ₀ s Ω (uFam η) ↔
          centerHamiltonianLim α₀ β₀ μ₀ hα₀ hμ₀ η = 0) ∧
        |centerHamiltonianLim α₀ β₀ μ₀ hα₀ hμ₀ η - centerQuadForm α₀ μ₀ (s - s₀) (h - h₀)| ≤
          C_Q * ‖η - η₀‖ ^ 3 ∧
        (IsFlatDomainWall α₀ β₀ ccp h μ₀ s Ω (uFam η) →
          (h - h₀) ^ 2 + (s - s₀) ^ 2 ≤ C_cusp * |ccp| ^ 3) ∧
        (ccp = 0 → uFam η ≠ homDWProfile μ₀ 1 →
          ¬IsFlatDomainWall α₀ β₀ ccp h μ₀ s Ω (uFam η)) ∧
        (β₀ = 0 → uFam η ≠ homDWProfile μ₀ 1 →
          ¬IsFlatDomainWall α₀ β₀ ccp h μ₀ s Ω (uFam η)) ∧
        (((β₀ ≠ 0 ∧ ccp ≠ 0) ∨ (ccp = 0 ∧ (s, h) ≠ (s₀, h₀))) →
          IsInhomogeneousDomainWall α₀ β₀ ccp h μ₀ s Ω (uFam η)) ∧
        (∃ ϕ : ℝ → ℝ, (∀ ξ, HasDerivAt ϕ (uFam η ξ).2.2 ξ) ∧
          IsLLGSSolution α₀ β₀ ccp h μ₀ (coherentAnsatz s Ω (uFam η) ϕ)) := by
  intro h₀ s₀ η₀ hs₀ uFam
  have hκ₀ : 0 < Real.sqrt (-μ₀) := Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)
  have hPm0 : centerParamMap α₀ β₀ μ₀ η₀ = baseParam7 α₀ β₀ h₀ μ₀ := centerParamMap_base hα₀ hμ₀
  have hP_cd : ContDiffAt ℝ (⊤ : ℕ∞) (centerParamMap α₀ β₀ μ₀) η₀ := by
    have hfun : centerParamMap α₀ β₀ μ₀ = fun η : ℝ × ℝ × ℝ ↦
        (η.1, α₀, β₀, η.2.2, μ₀, η.2.1, β₀ / (1 - η.1) / α₀ + η.2.1 ^ 2 / 2) := by
      funext η; simp [centerParamMap_apply, betaMinus_apply]
    rw [hfun]
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun η : ℝ × ℝ × ℝ ↦ η.1) η₀ := by fun_prop
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun η : ℝ × ℝ × ℝ ↦ η.2.1) η₀ := by fun_prop
    have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun η : ℝ × ℝ × ℝ ↦ η.2.2) η₀ := by fun_prop
    exact h1.prodMk (contDiffAt_const.prodMk (contDiffAt_const.prodMk
      (h3.prodMk (contDiffAt_const.prodMk (h2.prodMk ((((contDiffAt_const (c := β₀)).div
        ((contDiffAt_const (c := (1 : ℝ))).sub h1) (by simp [η₀])).div_const α₀).add
          ((h2.pow 2).div_const 2)))))))
  obtain ⟨_, hcor_cd, δP_c, hδP_c, _, _, hcor⟩ := cor_transition_center (β₀ := β₀) hα₀ hμ₀ rfl
  obtain ⟨δ_t, hδ_t, C_Q, hC_Q, htaylor⟩ := centerHamiltonianLim_taylor_bound (β₀ := β₀) hα₀ hμ₀
  obtain ⟨c_Q, hc_Q, hQ_neg⟩ := centerQuadForm_neg_def hα₀ hμ₀
  -- Neighborhood where `centerParamMap η ∈ ball P₀ δP_c` and `hcenter` holds
  have hrad_val : h₀ + μ₀ + s₀ ^ 2 / 4 * (1 - α₀ ^ 2) - (betaMinus β₀ 0 / α₀ + s₀ ^ 2 / 2) =
      (s₀ / 2) ^ 2 := by
    have hκ2 : Real.sqrt (-μ₀) ^ 2 = -μ₀ := Real.sq_sqrt (neg_pos.mpr hμ₀).le
    simp only [h₀, hUpperThreshold_apply, betaMinus_apply, sub_zero, div_one, s₀]
    field_simp [hα₀.ne']; nlinarith
  have hrad_cont : ContinuousAt (fun η : ℝ × ℝ × ℝ ↦
      η.2.2 + μ₀ + η.2.1 ^ 2 / 4 * (1 - α₀ ^ 2) -
        (betaMinus β₀ η.1 / α₀ + η.2.1 ^ 2 / 2)) η₀ := by
    have hfun : (fun η : ℝ × ℝ × ℝ ↦
        η.2.2 + μ₀ + η.2.1 ^ 2 / 4 * (1 - α₀ ^ 2) - (betaMinus β₀ η.1 / α₀ + η.2.1 ^ 2 / 2)) =
        fun η : ℝ × ℝ × ℝ ↦ η.2.2 + μ₀ + η.2.1 ^ 2 / 4 * (1 - α₀ ^ 2) -
          (β₀ / (1 - η.1) / α₀ + η.2.1 ^ 2 / 2) := by
      funext η; simp [betaMinus_apply]
    rw [hfun]
    have h1 : ContinuousAt (fun η : ℝ × ℝ × ℝ ↦ η.1) η₀ := continuous_fst.continuousAt
    have h2 : ContinuousAt (fun η : ℝ × ℝ × ℝ ↦ η.2.1) η₀ :=
      (continuous_fst.comp continuous_snd).continuousAt
    have h3 : ContinuousAt (fun η : ℝ × ℝ × ℝ ↦ η.2.2) η₀ :=
      (continuous_snd.comp continuous_snd).continuousAt
    have hΩ := (((continuousAt_const (y := β₀)).div
      ((continuousAt_const (y := (1 : ℝ))).sub h1) (by simp [η₀])).div_const
        α₀).add ((h2.pow 2).div_const 2)
    exact ((h3.add continuousAt_const).add (((h2.pow 2).div_const 4).mul continuousAt_const)).sub hΩ
  have hev_c : ∀ᶠ η in 𝓝 η₀,
      centerParamMap α₀ β₀ μ₀ η ∈ Metric.ball (baseParam7 α₀ β₀ h₀ μ₀) δP_c ∧
      betaMinus β₀ η.1 / α₀ + η.2.1 ^ 2 / 2 <
        η.2.2 + μ₀ + η.2.1 ^ 2 / 4 * (1 - α₀ ^ 2) :=
    (hP_cd.continuousAt.eventually (by rw [hPm0]; exact Metric.ball_mem_nhds _ hδP_c)).and
      ((hrad_cont.eventually (Ioi_mem_nhds (by
        change 0 < h₀ + μ₀ + s₀ ^ 2 / 4 * (1 - α₀ ^ 2) - (betaMinus β₀ 0 / α₀ + s₀ ^ 2 / 2)
        rw [hrad_val]; positivity))).mono fun _ h ↦ sub_pos.mp h)
  obtain ⟨δ_c, hδ_c, hball_c⟩ := Metric.eventually_nhds_iff_ball.mp hev_c
  -- Also pull in `β₀ = 0` independence radius (unconditionally, by `by_cases hβ : β₀ = 0`)
  obtain ⟨δ_b0, hδ_b0, hb0_indep⟩ : ∃ δ_b0 > 0,
      β₀ = 0 → ∀ η ∈ Metric.ball η₀ δ_b0, uFam η = uFam (0, η.2.1, η.2.2) := by
    by_cases hβ : β₀ = 0
    · subst hβ
      obtain ⟨δ_0, hδ_0, h0⟩ := centerSol_beta_zero_indep_ccp hα₀ hμ₀
      exact ⟨δ_0, hδ_0, fun _ ↦ h0⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hβ⟩
  set δ : ℝ := min (min δ_t δ_c) (min δ_b0 (c_Q / (16 * C_Q)))
  have hδ : 0 < δ := lt_min (lt_min hδ_t hδ_c) (lt_min hδ_b0 (by positivity))
  set C_cusp : ℝ := 16 * C_Q / c_Q
  have hC_cusp : 0 < C_cusp := by positivity
  refine ⟨funext (centerSol_base hα₀ hμ₀), fun ξ ↦ ?_, δ, hδ, C_Q, hC_Q, C_cusp, hC_cusp,
    fun η hη ↦ ?_⟩
  · have h1 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun P ↦ codim0DW α₀ β₀ (hUpperThreshold α₀ β₀ μ₀) μ₀ hα₀ hμ₀
          (s0Param_hUpperThreshold_pos hα₀ hμ₀).le P ξ)
        (centerParamMap α₀ β₀ μ₀ η₀) := by
      rw [hPm0]; exact hcor_cd ξ
    have h2 := h1.comp η₀ hP_cd
    have h3 : (fun P ↦ codim0DW α₀ β₀ (hUpperThreshold α₀ β₀ μ₀) μ₀ hα₀ hμ₀
          (s0Param_hUpperThreshold_pos hα₀ hμ₀).le P ξ) ∘ centerParamMap α₀ β₀ μ₀ =
        fun η ↦ uFam η ξ := by
      funext η
      exact congrFun (codim0DW_centerParamMap_apply (β₀ := β₀) hα₀ hμ₀
        (s0Param_hUpperThreshold_pos hα₀ hμ₀).le η) ξ
    rwa [h3] at h2
  · intro ccp s h Ω P
    have hη_t : η ∈ Metric.ball η₀ δ_t :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hη
    have hη_c : η ∈ Metric.ball η₀ δ_c :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hη
    have hη_b0 : η ∈ Metric.ball η₀ δ_b0 :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hη
    have hη_small : ‖η - η₀‖ < c_Q / (16 * C_Q) :=
      (Metric.mem_ball.mp hη).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨hP_ball, hcenter⟩ := hball_c η hη_c
    have hP_surf : P.2.2.2.2.2.2 = betaMinus P.2.2.1 P.1 / P.2.1 + P.2.2.2.2.2.1 ^ 2 / 2 := by
      simp [P, centerParamMap_apply]
    have hP_lt : P.2.2.2.2.2.2 <
        P.2.2.2.1 + P.2.2.2.2.1 + P.2.2.2.2.2.1 ^ 2 / 4 * (1 - P.2.1 ^ 2) := by
      simpa [P, centerParamMap_apply] using hcenter
    obtain ⟨hrdw, _, _, hflat_iff, _, _, hinhom, hllgs⟩ := hcor P hP_ball hP_surf hP_lt
    have huFam_eq : uFam η = codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P :=
      (codim0DW_centerParamMap_apply (β₀ := β₀) hα₀ hμ₀ hs₀ η).symm
    obtain ⟨hH_tend, hH_le, hH_tay⟩ := htaylor η hη_t
    have hflat_eq0 : IsFlatDomainWall α₀ β₀ ccp h μ₀ s Ω (uFam η) ↔
        centerHamiltonianLim α₀ β₀ μ₀ hα₀ hμ₀ η = 0 := by
      have hflat_iff' :
          IsFlatDomainWall α₀ β₀ ccp h μ₀ s Ω (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P) ↔
            Tendsto (fun ξ ↦ hamiltonianPiDiff α₀ β₀ ccp h μ₀ s Ω
              (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ).2.1
              (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ).2.2) atTop (𝓝 0) := by
        simpa only [P, centerParamMap_apply, ccp, s, h, Ω] using hflat_iff
      have ht2 : Tendsto
          (fun ξ ↦ hamiltonianPiDiff α₀ β₀ ccp h μ₀ s Ω (uFam η ξ).2.1 (uFam η ξ).2.2)
          atTop (𝓝 (centerHamiltonianLim α₀ β₀ μ₀ hα₀ hμ₀ η)) := by
        have ht := hH_tend
        simp only [centerH_apply, centerParamMap_apply] at ht
        exact ht
      rw [huFam_eq, hflat_iff', ← huFam_eq]
      exact ⟨fun h0 ↦ tendsto_nhds_unique ht2 h0, fun h0 ↦ h0 ▸ ht2⟩
    -- Cusp estimate `(h - h₀)^2 + (s - s₀)^2 ≤ C_cusp * |ccp|^3` whenever flat
    have hdiff_eq : η - η₀ = (ccp, s - s₀, h - h₀) := by
      ext <;> simp [η₀, ccp, s, h]
    have hcusp : IsFlatDomainWall α₀ β₀ ccp h μ₀ s Ω (uFam η) →
        (h - h₀) ^ 2 + (s - s₀) ^ 2 ≤ C_cusp * |ccp| ^ 3 := by
      intro hflat
      have hH0 : centerHamiltonianLim α₀ β₀ μ₀ hα₀ hμ₀ η = 0 := hflat_eq0.mp hflat
      rw [hH0, zero_sub, abs_neg] at hH_tay
      have hQ_le := hQ_neg (s - s₀) (h - h₀)
      have hQ_abs : c_Q * ((s - s₀) ^ 2 + (h - h₀) ^ 2) ≤
          C_Q * ‖((ccp : ℝ), s - s₀, h - h₀)‖ ^ 3 := by
        have h1 : c_Q * ((s - s₀) ^ 2 + (h - h₀) ^ 2) ≤
            -centerQuadForm α₀ μ₀ (s - s₀) (h - h₀) := by
          linarith only [hQ_le]
        have hH_tay' : |centerQuadForm α₀ μ₀ (s - s₀) (h - h₀)| ≤
            C_Q * ‖((ccp : ℝ), s - s₀, h - h₀)‖ ^ 3 := by
          have ht := hH_tay
          dsimp only at ht
          rw [← hdiff_eq]
          exact ht
        exact h1.trans ((neg_le_abs _).trans hH_tay')
      exact cusp_bound_of_quad hc_Q hC_Q hQ_abs (hdiff_eq ▸ hη_small)
    -- Non-flatness for `ccp = 0`
    have hnonflat_c0 : ccp = 0 → uFam η ≠ homDWProfile μ₀ 1 →
        ¬IsFlatDomainWall α₀ β₀ ccp h μ₀ s Ω (uFam η) := by
      intro hc0 hne hflat
      have h0 := hcusp hflat
      rw [hc0, abs_zero, zero_pow (by norm_num), mul_zero] at h0
      have hh_sq : (h - h₀) ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg (s - s₀), h0]) (sq_nonneg _)
      have hs_sq : (s - s₀) ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg (h - h₀), h0]) (sq_nonneg _)
      have hh_eq : h = h₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp hh_sq)
      have hs_eq : s = s₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp hs_sq)
      have hη_eq : η = η₀ := Prod.ext hc0 (Prod.ext hs_eq hh_eq)
      exact hne (by rw [hη_eq]; exact funext (centerSol_base hα₀ hμ₀))
    -- Non-flatness for `β₀ = 0`
    have hnonflat_b0 : β₀ = 0 → uFam η ≠ homDWProfile μ₀ 1 →
        ¬IsFlatDomainWall α₀ β₀ ccp h μ₀ s Ω (uFam η) := by
      intro hβ0 hne hflat
      have hindep : uFam η = uFam (0, s, h) := hb0_indep hβ0 η hη_b0
      have hη0_mem : (0, s, h) ∈ Metric.ball η₀ δ := by
        rw [Metric.mem_ball, Prod.dist_eq] at hη ⊢
        simpa [η₀, s, h, dist_self] using (le_max_right _ _).trans_lt hη
      have hη0_t : (0, s, h) ∈ Metric.ball η₀ δ_t :=
        Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hη0_mem
      have hη0_c : (0, s, h) ∈ Metric.ball η₀ δ_c :=
        Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hη0_mem
      obtain ⟨hP0_ball, hcenter0⟩ := hball_c (0, s, h) hη0_c
      set P0' := centerParamMap α₀ β₀ μ₀ (0, s, h)
      have hP0_surf : P0'.2.2.2.2.2.2 =
        betaMinus P0'.2.2.1 P0'.1 / P0'.2.1 + P0'.2.2.2.2.2.1 ^ 2 / 2 := by
        simp [P0', centerParamMap_apply]
      have hP0_lt : P0'.2.2.2.2.2.2 <
          P0'.2.2.2.1 + P0'.2.2.2.2.1 + P0'.2.2.2.2.2.1 ^ 2 / 4 * (1 - P0'.2.1 ^ 2) := by
        simpa [P0', centerParamMap_apply] using hcenter0
      obtain ⟨_, _, _, hflat0_iff, _, _, _, _⟩ := hcor P0' hP0_ball hP0_surf hP0_lt
      obtain ⟨hH0_tend, _, hH0_tay⟩ := htaylor (0, s, h) hη0_t
      have hflat0 : IsFlatDomainWall α₀ β₀ 0 h μ₀ s (betaMinus β₀ 0 / α₀ + s ^ 2 / 2)
          (uFam (0, s, h)) := by
        have hf := hflat
        rw [hindep] at hf
        rw [isFlatDomainWall_iff, isDomainWall_iff, isRightDomainWall_iff,
          isLeftDomainWall_iff, isCoherent2Sol_iff] at hf ⊢
        simpa only [coherent2Field_apply, Ω, betaMinus_apply, hβ0, zero_div] using hf
      have hH0_zero : centerHamiltonianLim α₀ β₀ μ₀ hα₀ hμ₀ (0, s, h) = 0 := by
        have hflat0_iff' :
            IsFlatDomainWall α₀ β₀ 0 h μ₀ s (betaMinus β₀ 0 / α₀ + s ^ 2 / 2)
              (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P0') ↔
              Tendsto (fun ξ ↦ hamiltonianPiDiff α₀ β₀ 0 h μ₀ s (betaMinus β₀ 0 / α₀ + s ^ 2 / 2)
                (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P0' ξ).2.1
                (codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P0' ξ).2.2) atTop (𝓝 0) := by
          simpa only [P0', centerParamMap_apply] using hflat0_iff
        have hu0_eq : uFam (0, s, h) = codim0DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P0' :=
          (codim0DW_centerParamMap_apply (β₀ := β₀) hα₀ hμ₀ hs₀ (0, s, h)).symm
        have ht1 := hflat0_iff'.mp (hu0_eq ▸ hflat0)
        have ht2 : Tendsto (fun ξ ↦ hamiltonianPiDiff α₀ β₀ 0 h μ₀ s (betaMinus β₀ 0 / α₀ +
          s ^ 2 / 2)
            (uFam (0, s, h) ξ).2.1 (uFam (0, s, h) ξ).2.2) atTop
            (𝓝 (centerHamiltonianLim α₀ β₀ μ₀ hα₀ hμ₀ (0, s, h))) := by
          have ht := hH0_tend
          simp only [centerH_apply, centerParamMap_apply] at ht
          exact ht
        exact tendsto_nhds_unique ht2 (hu0_eq ▸ ht1)
      rw [hH0_zero, zero_sub, abs_neg] at hH0_tay
      have hQ_le := hQ_neg (s - s₀) (h - h₀)
      have hnorm0 : ‖((0 : ℝ), s, h) - η₀‖ = max |s - s₀| |h - h₀| := by
        simp [η₀, Prod.norm_def, Real.norm_eq_abs]
      have hQ_abs : c_Q * ((s - s₀) ^ 2 + (h - h₀) ^ 2) ≤
          C_Q * (max |s - s₀| |h - h₀|) ^ 3 := by
        have h1 : c_Q * ((s - s₀) ^ 2 + (h - h₀) ^ 2) ≤
            -centerQuadForm α₀ μ₀ (s - s₀) (h - h₀) := by
          linarith only [hQ_le]
        have hH0_tay' : |centerQuadForm α₀ μ₀ (s - s₀) (h - h₀)| ≤
            C_Q * (max |s - s₀| |h - h₀|) ^ 3 := by
          have h1 := hH0_tay
          dsimp only at h1
          rw [← hnorm0]
          exact h1
        exact h1.trans ((neg_le_abs _).trans hH0_tay')
      have hm_lt : max |s - s₀| |h - h₀| < c_Q / (16 * C_Q) := by
        have hle : max |s - s₀| |h - h₀| ≤ ‖η - η₀‖ := by
          rw [hdiff_eq, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
            Real.norm_eq_abs]
          exact le_max_right _ _
        exact hle.trans_lt hη_small
      obtain ⟨hs_sub, hh_sub⟩ := eq_zero_of_quad_le_cube hc_Q hC_Q hQ_abs hm_lt
      have hs_eq : s = s₀ := sub_eq_zero.mp hs_sub
      have hh_eq : h = h₀ := sub_eq_zero.mp hh_sub
      exact hne (by rw [hindep, hs_eq, hh_eq]; exact funext (centerSol_base hα₀ hμ₀))
    -- Inhomogeneity from `hinhom`
    have hinhom' : ((β₀ ≠ 0 ∧ ccp ≠ 0) ∨ (ccp = 0 ∧ (s, h) ≠ (s₀, h₀))) →
        IsInhomogeneousDomainWall α₀ β₀ ccp h μ₀ s Ω (uFam η) := by
      rintro (⟨hβ_ne, hc_ne⟩ | ⟨hc0, hsh_ne⟩)
      · have hp1 : P.2.2.1 ≠ 0 := by
          change (centerParamMap α₀ β₀ μ₀ η).2.2.1 ≠ 0
          rw [centerParamMap_apply]; exact hβ_ne
        have hp2 : P.1 ≠ 0 := by
          change (centerParamMap α₀ β₀ μ₀ η).1 ≠ 0
          rw [centerParamMap_apply]; exact hc_ne
        have hi := hinhom (Or.inl ⟨hp1, hp2⟩)
        rw [← huFam_eq] at hi
        convert hi using 1 <;> simp [P, centerParamMap_apply, ccp, s, h, Ω]
      · have hp1 : P.1 = 0 := by
          change (centerParamMap α₀ β₀ μ₀ η).1 = 0
          rw [centerParamMap_apply]; exact hc0
        have hp2 : (P.2.2.2.2.2.1, P.2.2.2.2.2.2) ≠
            (s0Param P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2.1,
             omega0Param P.2.1 P.2.2.1 P.2.2.2.1) := by
          intro hpair
          have hpair' : (s, Ω) = (s0Param α₀ β₀ h μ₀, omega0Param α₀ β₀ h) := by
            have ha := hpair
            change ((centerParamMap α₀ β₀ μ₀ η).2.2.2.2.2.1,
              (centerParamMap α₀ β₀ μ₀ η).2.2.2.2.2.2) =
              (s0Param (centerParamMap α₀ β₀ μ₀ η).2.1 (centerParamMap α₀ β₀ μ₀ η).2.2.1
                (centerParamMap α₀ β₀ μ₀ η).2.2.2.1 (centerParamMap α₀ β₀ μ₀ η).2.2.2.2.1,
               omega0Param (centerParamMap α₀ β₀ μ₀ η).2.1 (centerParamMap α₀ β₀ μ₀ η).2.2.1
                (centerParamMap α₀ β₀ μ₀ η).2.2.2.1) at ha
            rw [centerParamMap_apply] at ha
            exact ha
          have hs_eq : s = s0Param α₀ β₀ h μ₀ := congrArg Prod.fst hpair'
          have hΩ_eq : Ω = omega0Param α₀ β₀ h := congrArg Prod.snd hpair'
          have hΩ_val : omega0Param α₀ β₀ h = β₀ / α₀ + s0Param α₀ β₀ h μ₀ ^ 2 / 2 := by
            rw [← hΩ_eq, ← hs_eq]; simp [Ω, hc0, betaMinus_apply]
          have hh_eq : h = h₀ := by
            have hsq : s0Param α₀ β₀ h μ₀ ^ 2 = -(β₀ - α₀ * h) ^ 2 / (μ₀ * (1 + α₀ ^ 2) ^ 2) :=
              s0Param_sq_eq hμ₀
            have hΩ_eq' : (h + α₀ * β₀) / (1 + α₀ ^ 2) =
                β₀ / α₀ + s0Param α₀ β₀ h μ₀ ^ 2 / 2 := by
              rw [omega0Param_apply] at hΩ_val
              exact hΩ_val
            rw [hsq] at hΩ_eq'
            have hden1 : 1 + α₀ ^ 2 ≠ 0 := by positivity
            have hden2 : μ₀ ≠ 0 := hμ₀.ne
            field_simp [hα₀.ne', hden1, hden2] at hΩ_eq'
            have hfac : (α₀ * h - β₀) * (α₀ ^ 2 * h - α₀ * β₀ + 2 * μ₀ * (1 + α₀ ^ 2)) = 0 := by
              nlinarith only [hΩ_eq']
            rcases mul_eq_zero.mp hfac with hlin | hlin
            · have hs_zero : s = 0 := by rw [hs_eq, s0Param_apply, hlin]; simp
              have hcenter' : betaMinus β₀ 0 / α₀ + 0 ^ 2 / 2 <
                  h + μ₀ + 0 ^ 2 / 4 * (1 - α₀ ^ 2) := by
                have hc' := hcenter
                change betaMinus β₀ ccp / α₀ + s ^ 2 / 2 < h + μ₀ + s ^ 2 / 4 * (1 - α₀ ^ 2) at hc'
                rwa [hc0, hs_zero] at hc'
              simp only [betaMinus_apply, sub_zero, div_one, zero_pow (by norm_num : 2 ≠ 0),
                zero_div, add_zero, zero_mul] at hcenter'
              have hh_val : α₀ * h = β₀ := sub_eq_zero.mp hlin
              have hba : β₀ / α₀ = h := by rw [← hh_val, mul_div_cancel_left₀ _ hα₀.ne']
              rw [hba] at hcenter'
              linarith only [hcenter', hμ₀]
            · simp only [h₀, hUpperThreshold_apply]
              field_simp [hα₀.ne']; linarith only [hlin]
          have hs_eq0 : s = s₀ := by
            rw [hs_eq, hh_eq, s0Param_hUpperThreshold hα₀ hμ₀]
          exact hsh_ne (Prod.ext hs_eq0 hh_eq)
        have hi := hinhom (Or.inr ⟨hp1, hp2⟩)
        rw [← huFam_eq] at hi
        convert hi using 1 <;> simp [P, centerParamMap_apply, ccp, s, h, Ω]
    have hrdw' : IsRightDomainWall α₀ β₀ ccp h μ₀ s Ω (uFam η) := by
      have hr := hrdw
      rw [← huFam_eq] at hr
      convert hr using 1 <;> simp [P, centerParamMap_apply, ccp, s, h, Ω]
    have hH_tend' :
        Tendsto (fun ξ ↦ hamiltonianPiDiff α₀ β₀ ccp h μ₀ s Ω (uFam η ξ).2.1 (uFam η ξ).2.2)
          atTop (𝓝 (centerHamiltonianLim α₀ β₀ μ₀ hα₀ hμ₀ η)) := by
      have ht := hH_tend
      simp only [centerH_apply, centerParamMap_apply] at ht
      exact ht
    have hllgs' : ∃ ϕ : ℝ → ℝ, (∀ ξ, HasDerivAt ϕ (uFam η ξ).2.2 ξ) ∧
        IsLLGSSolution α₀ β₀ ccp h μ₀ (coherentAnsatz s Ω (uFam η) ϕ) := by
      have hl := hllgs
      rw [← huFam_eq] at hl
      convert hl using 1; simp [P, centerParamMap_apply, ccp, s, h, Ω]
    exact ⟨huFam_eq, hrdw', hH_tend', hflat_eq0, hH_tay, hcusp, hnonflat_c0, hnonflat_b0,
      hinhom', hllgs'⟩

/-- Corollary 2 (`main.tex:680-681`), non-flat LLG ($\beta = 0$) branch: for any $\alpha_0 > 0$ and
$\mu_0 < 0$ at $h_0 = h^\ast(\alpha_0, 0, \mu_0)$ and $s_0 = 2\sqrt{-\mu_0}/\alpha_0$, every
perturbed pair $(s, h) \neq (s_0, h_0)$ in a punctured neighborhood of $(s_0, h_0)$ admits a
**non-flat** inhomogeneous right-connecting domain wall at $\Omega = s^2 / 2$ lifting to a
classical LLG solution `IsLLGSolution`. -/
theorem cor_llg_center_nonflat {α₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0) :
    let h₀ := hUpperThreshold α₀ 0 μ₀
    let s₀ := 2 * Real.sqrt (-μ₀) / α₀
    ∃ δ > 0, ∀ s h : ℝ,
      dist (s, h) (s₀, h₀) < δ → (s, h) ≠ (s₀, h₀) →
      ∃ u : ℝ → ℝ × ℝ × ℝ, ∃ ϕ : ℝ → ℝ,
        IsRightDomainWall α₀ 0 0 h μ₀ s (s ^ 2 / 2) u ∧
        ¬IsFlatDomainWall α₀ 0 0 h μ₀ s (s ^ 2 / 2) u ∧
        IsInhomogeneousDomainWall α₀ 0 0 h μ₀ s (s ^ 2 / 2) u ∧
        (∀ ξ, HasDerivAt ϕ (u ξ).2.2 ξ) ∧
        IsLLGSolution α₀ h μ₀ (coherentAnsatz s (s ^ 2 / 2) u ϕ) := by
  intro h₀ s₀
  obtain ⟨_, _, δ, hδ, _, _, _, _, hmain⟩ := theo_center (β₀ := 0) hα₀ hμ₀
  refine ⟨δ, hδ, fun s h hdist hne ↦ ?_⟩
  have hη : ((0 : ℝ), s, h) ∈ Metric.ball ((0 : ℝ), s₀, h₀) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self]
    simpa [max_eq_right dist_nonneg] using hdist
  obtain ⟨_, hrdw, _, _, _, _, hnonflat, _, hinhom, ϕ, hϕ, hllgs⟩ := hmain (0, s, h) hη
  have hΩ_eq : betaMinus 0 0 / α₀ + s ^ 2 / 2 = s ^ 2 / 2 := by simp [betaMinus_apply]
  rw [hΩ_eq] at hrdw hnonflat hinhom hllgs
  have hu_ne : centerSol α₀ 0 μ₀ hα₀ hμ₀ (0, s, h) ≠ homDWProfile μ₀ 1 := by
    intro heq
    have hinh := hinhom (Or.inr ⟨rfl, hne⟩)
    rw [heq, isInhomogeneousDomainWall_iff] at hinh
    obtain ⟨_, ξ, hξ⟩ := hinh
    simp [homDWProfile_apply] at hξ
  exact ⟨centerSol α₀ 0 μ₀ hα₀ hμ₀ (0, s, h), ϕ, hrdw, hnonflat rfl hu_ne,
    hinhom (Or.inr ⟨rfl, hne⟩), hϕ, (isLLGSSolution_beta_zero_iff α₀ 0 h μ₀ _).mp hllgs⟩

/-- Corollary 2 (`main.tex:680-681`): for every $\alpha_0 > 0$ and $\mu_0 < 0$, the LLG equation
($\beta = 0$) admits both **flat** inhomogeneous domain walls (from the codimension-0 regime,
`cor_llg_codim0_flat`) and **non-flat** inhomogeneous domain walls (from the center regime,
`cor_llg_center_nonflat`), each lifting to a classical `IsLLGSolution`. -/
theorem cor_llg_inhom_dw {α₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0) :
    (∃ h s Ω : ℝ, ∃ u : ℝ → ℝ × ℝ × ℝ, ∃ ϕ : ℝ → ℝ,
      IsRightDomainWall α₀ 0 0 h μ₀ s Ω u ∧
      IsFlatDomainWall α₀ 0 0 h μ₀ s Ω u ∧
      IsInhomogeneousDomainWall α₀ 0 0 h μ₀ s Ω u ∧
      (∀ ξ, HasDerivAt ϕ (u ξ).2.2 ξ) ∧
      IsLLGSolution α₀ h μ₀ (coherentAnsatz s Ω u ϕ)) ∧
    (∃ h s Ω : ℝ, ∃ u : ℝ → ℝ × ℝ × ℝ, ∃ ϕ : ℝ → ℝ,
      IsRightDomainWall α₀ 0 0 h μ₀ s Ω u ∧
      ¬IsFlatDomainWall α₀ 0 0 h μ₀ s Ω u ∧
      IsInhomogeneousDomainWall α₀ 0 0 h μ₀ s Ω u ∧
      (∀ ξ, HasDerivAt ϕ (u ξ).2.2 ξ) ∧
      IsLLGSolution α₀ h μ₀ (coherentAnsatz s Ω u ϕ)) := by
  constructor
  · set h₁ : ℝ := hUpperThreshold α₀ 0 μ₀ + 1
    have hh₁ : hUpperThreshold α₀ 0 μ₀ < h₁ := by simp only [h₁, lt_add_iff_pos_right, zero_lt_one]
    obtain ⟨δ, hδ, hflat⟩ := cor_llg_codim0_flat hα₀ hμ₀ hh₁
    set s₁ : ℝ := s0Param α₀ 0 h₁ μ₀ + δ / 2
    set Ω₁ : ℝ := omega0Param α₀ 0 h₁
    have hdist : dist (s₁, Ω₁) (s0Param α₀ 0 h₁ μ₀, omega0Param α₀ 0 h₁) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      simp [s₁, abs_of_pos (half_pos hδ)]; linarith
    have hne : (s₁, Ω₁) ≠ (s0Param α₀ 0 h₁ μ₀, omega0Param α₀ 0 h₁) := by
      intro heq
      have := congrArg Prod.fst heq
      dsimp [s₁] at this; linarith
    obtain ⟨u, ϕ, h1, h2, h3, h4, h5⟩ := hflat s₁ Ω₁ hdist hne
    exact ⟨h₁, s₁, Ω₁, u, ϕ, h1, h2, h3, h4, h5⟩
  · obtain ⟨δ, hδ, hnf⟩ := cor_llg_center_nonflat hα₀ hμ₀
    set h₀ : ℝ := hUpperThreshold α₀ 0 μ₀
    set s₀ : ℝ := 2 * Real.sqrt (-μ₀) / α₀
    set s₁ : ℝ := s₀ + δ / 2
    have hdist : dist (s₁, h₀) (s₀, h₀) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      simp [s₁, abs_of_pos (half_pos hδ)]; linarith
    have hne : (s₁, h₀) ≠ (s₀, h₀) := by
      intro heq
      have := congrArg Prod.fst heq
      dsimp [s₁] at this; linarith
    obtain ⟨u, ϕ, h1, h2, h3, h4, h5⟩ := hnf s₁ h₀ hdist hne
    exact ⟨h₀, s₁, s₁ ^ 2 / 2, u, ϕ, h1, h2, h3, h4, h5⟩

end Papers.arxiv_1907_07470
end
