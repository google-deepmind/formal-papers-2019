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

public import Papers.arxiv_1907_07470.ChartDynamics
public import Papers.arxiv_1907_07470.LeftManifold

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Left Unstable Manifold Asymptotics and Proposition 2 Uniqueness (`arXiv:1907.07470`)

This module establishes the $\xi \to -\infty$ convergence of `leftManifoldSol` to `E0Saddle` (and
`Z0Minus`), local uniqueness of `leftManifoldSol` on $(-\infty, 0]$ (with and without phase shift),
global ODE uniqueness from a single matching point, and Proposition 2 (`prop:equilibriumconnection`)
uniqueness up to spatial translation via a maximum-principle estimate on $(-\infty, 0]$, all under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_07470.eq_of_isCoherent2Sol_eq_at`: global uniqueness on $\mathbb{R}$ of
  solutions to `coherent2Field` sharing a single value.
* `Papers.arxiv_1907_07470.leftManifoldSol_tendsto_atBot`,
  `Papers.arxiv_1907_07470.leftManifoldSol_tendsto_Z0Minus_atBot`: $\xi \to -\infty$ convergence
  of `leftManifoldSol` to `E0Saddle` and `Z0Minus`.
* `Papers.arxiv_1907_07470.leftManifoldSol_localUnique`,
  `Papers.arxiv_1907_07470.exists_shift_eq_leftManifoldSol`: local uniqueness near
  `homDWProfile μ₀ 1` on $(-\infty, 0]$ and unique phase-shift normalization.
* `Papers.arxiv_1907_07470.prop_equilibriumconnection_unique`: Proposition 2 uniqueness up to
  spatial translation for orbits asymptotic to $\{\theta = 0\}$ when $\mathrm{Im}\,\gamma^0 \neq 0$
  and the transverse eigenvalue at the selected saddle is positive.
-/

public section

namespace Papers.arxiv_1907_07470

open Filter Topology Set
open scoped BoundedContinuousFunction

/-! ### 1. Global ODE Uniqueness on `ℝ` -/

/-- Two global solutions of `coherent2Field` on `ℝ` with `c_p ∈ (-1, 1)` that agree at one point
`a` coincide everywhere on `ℝ`. -/
theorem eq_of_isCoherent2Sol_eq_at {α β ccp h μ s Ω a : ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) {u₁ u₂ : ℝ → ℝ × ℝ × ℝ}
    (hu₁ : IsCoherent2Sol α β ccp h μ s Ω u₁) (hu₂ : IsCoherent2Sol α β ccp h μ s Ω u₂)
    (ha : u₁ a = u₂ a) : u₁ = u₂ := by
  have hge : ∀ ξ ≥ a, u₁ ξ = u₂ ξ :=
    eqOn_Ici_of_coherent2_ivp hccp
      (fun ξ _ ↦ ((isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp hu₁ ξ).hasDerivWithinAt)
      (fun ξ _ ↦ ((isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp hu₂ ξ).hasDerivWithinAt)
      ha
  have hr₁ : IsCoherent2Sol α β ccp h μ (-s) Ω (spatialReflectSol (translateSol a u₁)) :=
    (isCoherent2Sol_spatialReflectSol_iff α β ccp h μ s Ω _).mpr (hu₁.translate a)
  have hr₂ : IsCoherent2Sol α β ccp h μ (-s) Ω (spatialReflectSol (translateSol a u₂)) :=
    (isCoherent2Sol_spatialReflectSol_iff α β ccp h μ s Ω _).mpr (hu₂.translate a)
  have hra : spatialReflectSol (translateSol a u₁) 0 =
      spatialReflectSol (translateSol a u₂) 0 := by
    simp only [spatialReflectSol_apply, translateSol_apply, neg_zero, zero_add]
    rw [ha]
  have hrge : ∀ t ≥ 0, spatialReflectSol (translateSol a u₁) t =
      spatialReflectSol (translateSol a u₂) t :=
    eqOn_Ici_of_coherent2_ivp hccp
      (fun t _ ↦ ((isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp hr₁ t).hasDerivWithinAt)
      (fun t _ ↦ ((isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp hr₂ t).hasDerivWithinAt)
      hra
  funext ξ
  rcases le_total a ξ with hle | hle
  · exact hge ξ hle
  · have ht := hrge (a - ξ) (sub_nonneg.mpr hle)
    simp only [spatialReflectSol_apply, translateSol_apply,
      show -(a - ξ) + a = ξ by ring] at ht
    simp only [Prod.mk.injEq, neg_inj] at ht
    exact Prod.ext ht.1 (Prod.ext ht.2.1 ht.2.2)

/-! ### 2. Exponential Convergence of `leftManifoldSol` as `ξ → -∞` -/

private lemma coherent2Field_E0Saddle_eq_zero {P : Param7} :
    coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
      (E0Saddle P) = 0 := by
  have hsol := E0Saddle_isCoherent2Sol P
  rw [isCoherent2Sol_iff] at hsol
  exact ((hasDerivAt_const (0 : ℝ) (E0Saddle P)).unique (hsol 0)).symm

private lemma leftManifold_theta_exp_decay {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    let κ₀ := Real.sqrt (-μ₀)
    ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀),
      ∀ ξ ≤ 0, 0 < (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ).1 ∧
        (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ).1 ≤
          (Real.pi / 2) * Real.exp ((κ₀ / Real.pi) * ξ) := by
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀
  set κ₀ := Real.sqrt (-μ₀)
  have hκ₀ : 0 < κ₀ := Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)
  have hE_c := (contDiffAt_E0Saddle hα₀ hμ₀ hs₀).continuousAt
  have hw_c := (contDiffAt_leftManifoldW hα₀ hμ₀ hs₀).continuousAt
  have hE0 := E0Saddle_baseParam7 hα₀ hμ₀ hs₀
  have hw0 := leftManifoldW_baseParam7 hα₀ hμ₀ hs₀
  have hp_base : (E0Saddle P₀).2.1 = κ₀ := by rw [hE0]
  have hp_ev : ∀ᶠ P in 𝓝 P₀, |(E0Saddle P).2.1 - κ₀| < κ₀ / 4 :=
    ((continuous_fst.comp continuous_snd).continuousAt.comp hE_c).sub continuousAt_const |>.abs
      |>.eventually (Iio_mem_nhds (by
        change |(E0Saddle P₀).2.1 - κ₀| < κ₀ / 4
        rw [hp_base, sub_self, abs_zero]; exact div_pos hκ₀ (by norm_num)))
  have hw_ev : ∀ᶠ P in 𝓝 P₀, ‖leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P‖ < κ₀ / 4 :=
    ((hw_c.norm).eventually (Iio_mem_nhds (by
      dsimp only [P₀]; rw [hw0, norm_zero]; exact div_pos hκ₀ (by norm_num))))
  filter_upwards [leftManifoldSol_zero_theta hα₀ hμ₀ hs₀,
    leftManifoldSol_hasDerivWithinAt hα₀ hμ₀ hs₀,
    leftManifoldSol_theta_mem_Ioo hα₀ hμ₀ hs₀, hp_ev, hw_ev] with P h0 hd hmem hp_bd hw_bd ξ hξ
  let u := leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P
  let w := leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P
  have hp_ge : ∀ τ ≤ 0, κ₀ / 2 ≤ (u τ).2.1 := fun τ hτ ↦ by
    have h1 : |(E0Saddle P).2.1 - κ₀| ≤ κ₀ / 4 := hp_bd.le
    have h2 : |w.2.1 ⟨τ, hτ⟩| ≤ κ₀ / 4 := by
      have hw21 := (norm_fst_le w.2).trans (norm_snd_le w)
      exact ((w.2.1.norm_coe_le_norm ⟨τ, hτ⟩).trans hw21).trans hw_bd.le
    have hu21 : (u τ).2.1 = (E0Saddle P).2.1 + w.2.1 ⟨τ, hτ⟩ := by
      dsimp only [u, w]
      rw [leftManifoldSol_apply]
      dsimp only
      rw [show (⟨min τ 0, min_le_right τ 0⟩ : Set.Iic (0 : ℝ)) = ⟨τ, hτ⟩ from
        Subtype.ext (min_eq_left hτ)]
    rw [hu21]
    linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]
  have hθ_deriv_pos : ∀ τ ∈ interior (Set.Iic (0 : ℝ)),
      HasDerivAt (fun t ↦ (u t).1) (Real.sin (u τ).1 * (u τ).2.1) τ ∧
        0 < Real.sin (u τ).1 * (u τ).2.1 := fun τ hτ ↦ by
    rw [interior_Iic] at hτ
    have hdt : HasDerivAt (fun t ↦ (u t).1) (Real.sin (u τ).1 * (u τ).2.1) τ := by
      simpa only [coherent2Field_apply, ContinuousLinearMap.coe_fst', Function.comp_def] using
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt τ
          ((hd τ hτ.le).hasDerivAt (Iic_mem_nhds hτ)))
    have hs := Real.sin_pos_of_pos_of_lt_pi (hmem τ hτ.le).1 (hmem τ hτ.le).2
    exact ⟨hdt, mul_pos hs (by linarith [hp_ge τ hτ.le])⟩
  have hθ_cont : ContinuousOn (fun t ↦ (u t).1) (Set.Iic 0) :=
    fun τ hτ ↦ (hd τ hτ).continuousWithinAt.fst
  have hmono : StrictMonoOn (fun t ↦ (u t).1) (Set.Iic 0) :=
    strictMonoOn_of_deriv_pos (convex_Iic 0) hθ_cont
      fun τ hτ ↦ by rw [(hθ_deriv_pos τ hτ).1.deriv]; exact (hθ_deriv_pos τ hτ).2
  have hθ_le_pi2 : ∀ τ ≤ 0, (u τ).1 ≤ Real.pi / 2 := fun τ hτ ↦ by
    rw [← h0]; exact hmono.monotoneOn hτ le_rfl hτ
  let V : ℝ → ℝ := fun t ↦ (u (-t)).1
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    hθ_cont.comp continuous_neg.continuousOn fun _ ht ↦ neg_nonpos.mpr ht
  have hV_d : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt V (-Real.sin (u (-t)).1 * (u (-t)).2.1) (Set.Ici t) t := fun t ht ↦ by
    have hu_d : HasDerivWithinAt (fun τ ↦ (u τ).1) (Real.sin (u (-t)).1 * (u (-t)).2.1)
        (Set.Iic 0) (-t) := by
      simpa only [coherent2Field_apply, ContinuousLinearMap.coe_fst', Function.comp_def] using
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt (-t)
          (hd (-t) (neg_nonpos.mpr ht)))
    exact (hu_d.scomp t (hasDerivAt_neg t).hasDerivWithinAt
      fun _ hs ↦ neg_nonpos.mpr (ht.trans hs)).congr_deriv (by simp [smul_eq_mul])
  have hV_le : ∀ t ∈ Set.Ici (0 : ℝ),
      -Real.sin (u (-t)).1 * (u (-t)).2.1 ≤ -(κ₀ / Real.pi) * V t := fun t ht ↦ by
    have ht0 : -t ≤ 0 := neg_nonpos.mpr ht
    have hsin_ge := Real.mul_le_sin (hmem (-t) ht0).1.le (hθ_le_pi2 (-t) ht0)
    have hmul := mul_le_mul hsin_ge (hp_ge (-t) ht0) (by positivity)
      (Real.sin_nonneg_of_mem_Icc ⟨(hmem (-t) ht0).1.le, (hmem (-t) ht0).2.le⟩)
    have heq : 2 / Real.pi * (u (-t)).1 * (κ₀ / 2) = (κ₀ / Real.pi) * V t := by dsimp [V]; ring
    linarith
  have hcmp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_d hV_le
    (neg_nonneg.mpr hξ)
  rw [show V 0 = Real.pi / 2 by simp only [V, u, neg_zero, h0], sub_zero,
    show -(κ₀ / Real.pi) * -ξ = (κ₀ / Real.pi) * ξ by ring] at hcmp
  exact ⟨(hmem ξ hξ).1, by simpa only [V, neg_neg] using hcmp⟩

private lemma leftResidual_frac_le {β ccp cosθ : ℝ}
    (hccp : |ccp| ≤ 1 / 2) (hcos : |cosθ| ≤ 1) :
    |β * ccp / ((1 + ccp * cosθ) * (1 + ccp))| ≤ 4 * |β| := by
  have hd1 : 1 / 2 ≤ 1 + ccp := by linarith [(abs_le.mp hccp).1]
  have hmc : |ccp * cosθ| ≤ 1 / 2 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hcos).trans hccp
  have hd2 : 1 / 2 ≤ 1 + ccp * cosθ := by linarith [(abs_le.mp hmc).1]
  have hden : 1 / 4 ≤ (1 + ccp * cosθ) * (1 + ccp) := by nlinarith
  rw [abs_div, abs_of_pos (show 0 < (1 + ccp * cosθ) * (1 + ccp) by linarith),
    div_le_iff₀ (by linarith), abs_mul]
  have hnum : |β| * |ccp| ≤ |β| * 1 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  exact hnum.trans (by nlinarith [abs_nonneg β])

private lemma leftResidual_pq_abs_le {P : Param7} {α₀ s₀ κ₀ θ θ₀ w₂ w₃ : ℝ}
    (hccp : |P.1| ≤ 1 / 2) :
    let p_eq := (E0Saddle P).2.1
    let q_eq := (E0Saddle P).2.2
    let u : ℝ × ℝ × ℝ := (θ, p_eq + w₂, q_eq + w₃)
    let f := coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u
    let L₁ := |α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1| + 2 * |κ₀| * |θ₀| + 2 * |κ₀ - p_eq| +
      2 * |p_eq| * |θ| + |P.2.2.2.2.2.1 - s₀| + 2 * |q_eq| + (|w₂| + |w₃|)
    let Cθ := (|p_eq ^ 2 - q_eq ^ 2 + P.2.2.2.2.1| +
      (2 * |p_eq| * |q_eq| + 4 * |P.2.2.1|)) * |θ|
    max |f.2.1 - (-(α₀ * s₀ + 2 * κ₀ * Real.cos θ₀) * w₂ + s₀ * w₃)|
        |f.2.2 - (-s₀ * w₂ - (α₀ * s₀ + 2 * κ₀ * Real.cos θ₀) * w₃)| ≤
      L₁ * max |w₂| |w₃| + Cθ := by
  intro p_eq q_eq u f L₁ Cθ
  have h0 := coherent2Field_E0Saddle_eq_zero (P := P)
  have h0_2 := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) h0
  have h0_3 := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.2) h0
  simp only [coherent2Field_apply, E0Saddle_apply, Real.cos_zero, mul_one, Prod.snd_zero,
    Prod.fst_zero] at h0_2 h0_3
  have hden1 : 1 / 2 ≤ 1 + P.1 := by linarith [(abs_le.mp hccp).1]
  have hden2 : 1 / 2 ≤ 1 + P.1 * Real.cos θ := by
    have hcos : |P.1 * Real.cos θ| ≤ 1 / 2 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)).trans hccp
    linarith [(abs_le.mp hcos).1]
  have h1cθ0 : |Real.cos θ₀ - 1| ≤ |θ₀| := by
    simpa [Real.cos_zero, sub_zero] using Real.abs_cos_sub_cos_le θ₀ 0
  have h1cθ : |1 - Real.cos θ| ≤ |θ| := by
    simpa [Real.cos_zero, zero_sub, abs_neg] using Real.abs_cos_sub_cos_le 0 θ
  let W := max |w₂| |w₃|
  have hw2 : |w₂| ≤ W := le_max_left _ _
  have hw3 : |w₃| ≤ W := le_max_right _ _
  have hr2 : f.2.1 - (-(α₀ * s₀ + 2 * κ₀ * Real.cos θ₀) * w₂ + s₀ * w₃) =
      ((α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1) + 2 * κ₀ * (Real.cos θ₀ - 1) + 2 * (κ₀ - p_eq) +
        2 * p_eq * (1 - Real.cos θ) - Real.cos θ * w₂) * w₂ +
      ((P.2.2.2.2.2.1 - s₀) + 2 * q_eq * Real.cos θ + Real.cos θ * w₃) * w₃ +
      (p_eq ^ 2 - q_eq ^ 2 + P.2.2.2.2.1) * (1 - Real.cos θ) := by
    rw [← sub_zero f.2.1, ← h0_2]; dsimp [f, u, p_eq, q_eq]
    simp only [coherent2Field_apply, E0Saddle_apply]; ring
  have hr3 : f.2.2 - (-s₀ * w₂ - (α₀ * s₀ + 2 * κ₀ * Real.cos θ₀) * w₃) =
      ((s₀ - P.2.2.2.2.2.1) - 2 * q_eq * Real.cos θ - Real.cos θ * w₃) * w₂ +
      ((α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1) + 2 * κ₀ * (Real.cos θ₀ - 1) + 2 * (κ₀ - p_eq) +
        2 * p_eq * (1 - Real.cos θ) - Real.cos θ * w₂) * w₃ +
      (2 * p_eq * q_eq - P.2.2.1 * P.1 / ((1 + P.1 * Real.cos θ) * (1 + P.1))) *
        (1 - Real.cos θ) := by
    rw [← sub_zero f.2.2, ← h0_3]; dsimp [f, u, p_eq, q_eq]
    simp only [coherent2Field_apply, E0Saddle_apply]
    field_simp [show (1 : ℝ) + P.1 ≠ 0 by linarith,
      show (1 : ℝ) + P.1 * Real.cos θ ≠ 0 by linarith]
    ring
  have hc1 : |2 * κ₀ * (Real.cos θ₀ - 1)| ≤ 2 * |κ₀| * |θ₀| := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos]
    exact mul_le_mul_of_nonneg_left h1cθ0 (by positivity)
  have hc2 : |2 * (κ₀ - p_eq)| = 2 * |κ₀ - p_eq| := by rw [abs_mul, abs_of_pos two_pos]
  have hc3 : |2 * p_eq * (1 - Real.cos θ)| ≤ 2 * |p_eq| * |θ| := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos]
    exact mul_le_mul_of_nonneg_left h1cθ (by positivity)
  have hc4 : |Real.cos θ * w₂| ≤ |w₂| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)
  have hA : |(α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1) + 2 * κ₀ * (Real.cos θ₀ - 1) + 2 * (κ₀ - p_eq) +
      2 * p_eq * (1 - Real.cos θ) - Real.cos θ * w₂| ≤
      |α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1| + 2 * |κ₀| * |θ₀| + 2 * |κ₀ - p_eq| +
        2 * |p_eq| * |θ| + |w₂| := by
    linarith [abs_sub ((α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1) + 2 * κ₀ * (Real.cos θ₀ - 1) +
        2 * (κ₀ - p_eq) + 2 * p_eq * (1 - Real.cos θ)) (Real.cos θ * w₂),
      abs_add_le ((α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1) + 2 * κ₀ * (Real.cos θ₀ - 1) +
        2 * (κ₀ - p_eq)) (2 * p_eq * (1 - Real.cos θ)),
      abs_add_le ((α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1) + 2 * κ₀ * (Real.cos θ₀ - 1))
        (2 * (κ₀ - p_eq)),
      abs_add_le (α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1) (2 * κ₀ * (Real.cos θ₀ - 1))]
  have hc_q : |2 * q_eq * Real.cos θ| ≤ 2 * |q_eq| := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one θ)
  have hc_w3 : |Real.cos θ * w₃| ≤ |w₃| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)
  have hB2 : |(P.2.2.2.2.2.1 - s₀) + 2 * q_eq * Real.cos θ + Real.cos θ * w₃| ≤
      |P.2.2.2.2.2.1 - s₀| + 2 * |q_eq| + |w₃| := by
    linarith [abs_add_le ((P.2.2.2.2.2.1 - s₀) + 2 * q_eq * Real.cos θ) (Real.cos θ * w₃),
      abs_add_le (P.2.2.2.2.2.1 - s₀) (2 * q_eq * Real.cos θ)]
  have hB3 : |(s₀ - P.2.2.2.2.2.1) - 2 * q_eq * Real.cos θ - Real.cos θ * w₃| ≤
      |P.2.2.2.2.2.1 - s₀| + 2 * |q_eq| + |w₃| := by
    linarith [abs_sub ((s₀ - P.2.2.2.2.2.1) - 2 * q_eq * Real.cos θ) (Real.cos θ * w₃),
      abs_sub (s₀ - P.2.2.2.2.2.1) (2 * q_eq * Real.cos θ), abs_sub_comm s₀ P.2.2.2.2.2.1]
  have hC2 : |(p_eq ^ 2 - q_eq ^ 2 + P.2.2.2.2.1) * (1 - Real.cos θ)| ≤ Cθ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h1cθ (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (abs_nonneg _))
  have hC3 : |(2 * p_eq * q_eq - P.2.2.1 * P.1 / ((1 + P.1 * Real.cos θ) * (1 + P.1))) *
      (1 - Real.cos θ)| ≤ Cθ := by
    rw [abs_mul]
    have hfrac := leftResidual_frac_le (β := P.2.2.1) hccp (Real.abs_cos_le_one θ)
    have hpre : |2 * p_eq * q_eq - P.2.2.1 * P.1 / ((1 + P.1 * Real.cos θ) * (1 + P.1))| ≤
        2 * |p_eq| * |q_eq| + 4 * |P.2.2.1| :=
      (abs_sub _ _).trans (by rw [abs_mul, abs_mul, abs_of_pos two_pos]; linarith)
    exact (mul_le_mul hpre h1cθ (abs_nonneg _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _))
  rw [max_le_iff]; constructor
  · rw [hr2]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hC2)).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hA hw2 (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul hB2 hw3 (abs_nonneg _) (by positivity)
    dsimp [L₁]; linarith
  · rw [hr3]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hC3)).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hB3 hw2 (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul hA hw3 (abs_nonneg _) (by positivity)
    dsimp [L₁]; linarith

/-- For $P$ near `baseParam7 α₀ β₀ h₀ μ₀`, `leftManifoldSol` converges exponentially as
$\xi \to -\infty$ to `E0Saddle P`. -/
theorem leftManifoldSol_tendsto_atBot {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀),
      Tendsto (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P) atBot (𝓝 (E0Saddle P)) := by
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀
  set κ₀ := Real.sqrt (-μ₀)
  set s₀ := s0Param α₀ β₀ h₀ μ₀
  have hκ₀ : 0 < κ₀ := Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)
  set lam := 2 * κ₀ + α₀ * s₀
  have hlam : 0 < lam := by positivity
  have hE_c := (contDiffAt_E0Saddle hα₀ hμ₀ hs₀).continuousAt
  have hw_c := (contDiffAt_leftManifoldW hα₀ hμ₀ hs₀).continuousAt
  have hE0 := E0Saddle_baseParam7 hα₀ hμ₀ hs₀
  have hw0 := leftManifoldW_baseParam7 hα₀ hμ₀ hs₀
  have hL0 : |α₀ * s₀ - P₀.2.1 * P₀.2.2.2.2.2.1| + 2 * |κ₀ - (E0Saddle P₀).2.1| +
      |P₀.2.2.2.2.2.1 - s₀| + 2 * |(E0Saddle P₀).2.2| +
      2 * ‖leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P₀‖ = 0 := by
    dsimp only [P₀]; rw [hE0, hw0, baseParam7_apply]; simp [κ₀, s₀]
  have hL_cont : ContinuousAt (fun P : Param7 ↦
      |α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1| + 2 * |κ₀ - (E0Saddle P).2.1| +
        |P.2.2.2.2.2.1 - s₀| + 2 * |(E0Saddle P).2.2| +
        2 * ‖leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P‖) P₀ := by
    have hc1 : ContinuousAt (fun P : Param7 ↦ α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1) P₀ := by fun_prop
    have hc2 : ContinuousAt (fun P : Param7 ↦ κ₀ - (E0Saddle P).2.1) P₀ :=
      continuousAt_const.sub ((continuous_fst.comp continuous_snd).continuousAt.comp hE_c)
    have hc3 : ContinuousAt (fun P : Param7 ↦ P.2.2.2.2.2.1 - s₀) P₀ := by fun_prop
    have hc4 : ContinuousAt (fun P : Param7 ↦ (E0Saddle P).2.2) P₀ :=
      (continuous_snd.comp continuous_snd).continuousAt.comp hE_c
    exact (((hc1.abs.add (continuousAt_const.mul hc2.abs)).add hc3.abs).add
      (continuousAt_const.mul hc4.abs)).add (continuousAt_const.mul hw_c.norm)
  have hL_ev : ∀ᶠ P in 𝓝 P₀,
      |α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1| + 2 * |κ₀ - (E0Saddle P).2.1| +
        |P.2.2.2.2.2.1 - s₀| + 2 * |(E0Saddle P).2.2| +
        2 * ‖leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P‖ < lam / 32 :=
    hL_cont.eventually (Iio_mem_nhds (by dsimp only [P₀] at hL0 ⊢; rw [hL0]; positivity))
  have hccp_ev : ∀ᶠ P : Param7 in 𝓝 P₀, |P.1| ≤ 1 / 2 :=
    ((continuous_abs.comp continuous_fst).continuousAt.eventually
      (Iio_mem_nhds (by dsimp only [P₀]; simp))).mono fun _ h ↦ h.le
  filter_upwards [leftManifold_theta_exp_decay hα₀ hμ₀ hs₀, leftManifoldW_eq_perron_pt hα₀ hμ₀ hs₀,
    hL_ev, hccp_ev]
    with P hθ_dec ⟨g, hw_eq, hg_eq⟩ hL_lt hccp_le
  let u := leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P
  let w := leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P
  have hθ_lim : Tendsto (fun ξ ↦ (u ξ).1) atBot (𝓝 0) := by
    have hexp0 : Tendsto (fun ξ ↦ (Real.pi / 2) * Real.exp ((κ₀ / Real.pi) * ξ))
        atBot (𝓝 0) := by
      have hk_pos : 0 < κ₀ / Real.pi := div_pos hκ₀ Real.pi_pos
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atBot hk_pos tendsto_id)).const_mul (Real.pi / 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
      (eventually_le_atBot 0 |>.mono fun ξ hξ ↦ (hθ_dec ξ hξ).1.le)
      (eventually_le_atBot 0 |>.mono fun ξ hξ ↦ (hθ_dec ξ hξ).2)
  have hθ0_lim : Tendsto (fun ξ ↦ 2 * Real.arctan (Real.exp (κ₀ * ξ))) atBot (𝓝 0) := by
    have h0 := Real.continuous_arctan.continuousAt.tendsto.comp
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hκ₀ tendsto_id))
    simpa [Real.arctan_zero] using h0.const_mul 2
  have hpq_lim : Tendsto (fun ξ ↦ ((u ξ).2.1 - (E0Saddle P).2.1, (u ξ).2.2 - (E0Saddle P).2.2))
      atBot (𝓝 (0, 0)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    simp only [Filter.eventually_atBot]
    let p_eq := (E0Saddle P).2.1; let q_eq := (E0Saddle P).2.2
    let Cθ_coef : ℝ := |p_eq ^ 2 - q_eq ^ 2 + P.2.2.2.2.1| +
      (2 * |p_eq| * |q_eq| + 4 * |P.2.2.1|)
    let C_rad : ℝ := 2 * |κ₀| + 2 * |p_eq|
    let c_lip : ℝ := (lam / 32) / (C_rad + 1)
    let c_tail : ℝ := (ε / 4) / ((8 / lam) * (Cθ_coef + 1))
    have hc_lip : 0 < c_lip := div_pos (by positivity) (by positivity)
    have hc_tail : 0 < c_tail := div_pos (by positivity) (by positivity)
    have hsmall : ∀ᶠ τ in atBot, τ ≤ 0 ∧ (u τ).1 < min c_lip c_tail ∧
        2 * Real.arctan (Real.exp (κ₀ * τ)) < min c_lip c_tail :=
      (eventually_le_atBot 0).and ((hθ_lim.eventually (Iio_mem_nhds (lt_min hc_lip hc_tail))).and
        (hθ0_lim.eventually (Iio_mem_nhds (lt_min hc_lip hc_tail))))
    obtain ⟨T, hT⟩ := eventually_atBot.mp hsmall
    have hT0 : T ≤ 0 := (hT T le_rfl).1
    let R₀ : ℝ := max ‖w.2.1‖ ‖w.2.2‖
    have hR₀_nn : 0 ≤ R₀ := le_max_of_le_left (norm_nonneg _)
    have hind : ∀ n : ℕ, ∀ ξ (hξ : ξ ≤ T),
        max |w.2.1 ⟨ξ, hξ.trans hT0⟩| |w.2.2 ⟨ξ, hξ.trans hT0⟩| ≤
          (1 / 2 : ℝ) ^ n * R₀ + 2 * (ε / 4) := by
      intro n
      induction n with
      | zero =>
        intro ξ hξ
        have hξ0 : ξ ≤ 0 := hξ.trans hT0
        have h1 : |w.2.1 ⟨ξ, hξ0⟩| ≤ R₀ :=
          (le_of_eq_of_le (Real.norm_eq_abs _).symm
            (w.2.1.norm_coe_le_norm ⟨ξ, hξ0⟩)).trans (le_max_left _ _)
        have h2 : |w.2.2 ⟨ξ, hξ0⟩| ≤ R₀ :=
          (le_of_eq_of_le (Real.norm_eq_abs _).symm
            (w.2.2.norm_coe_le_norm ⟨ξ, hξ0⟩)).trans (le_max_right _ _)
        simpa [pow_zero, one_mul] using le_add_of_le_of_nonneg (max_le h1 h2) (by linarith)
      | succ n ih =>
        intro ξ hξT
        have hξ0 : ξ ≤ 0 := hξT.trans hT0
        let R := (1 / 2 : ℝ) ^ n * R₀ + 2 * (ε / 4)
        have hR_nn : 0 ≤ R := by positivity
        let B := (lam / 16) * R + (lam / 8) * (ε / 4)
        have hB_nn : 0 ≤ B := by positivity
        have hg_tail : ∀ τ ≤ T, max |leftExt g.2.1 τ| |leftExt g.2.2 τ| ≤ B := fun τ hτT ↦ by
          have hτ0 : τ ≤ 0 := hτT.trans hT0
          have hτ_sm := hT τ hτT
          have hθ_nn : 0 ≤ (u τ).1 := (hθ_dec τ hτ0).1.le
          have hθ0_nn : 0 ≤ 2 * Real.arctan (Real.exp (κ₀ * τ)) :=
            mul_nonneg two_pos.le (Real.arctan_pos.mpr (Real.exp_pos _)).le
          have h2_eq := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) (hg_eq hτ0)
          have h3_eq := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.2) (hg_eq hτ0)
          have hlext2 : leftExt g.2.1 τ = g.2.1 ⟨τ, hτ0⟩ := by
            simp [leftExt_apply, clampIic_apply, min_eq_left hτ0]
          have hlext3 : leftExt g.2.2 τ = g.2.2 ⟨τ, hτ0⟩ := by
            simp [leftExt_apply, clampIic_apply, min_eq_left hτ0]
          rw [hlext2, hlext3]
          simp only [Prod.fst_sub, Prod.snd_sub] at h2_eq h3_eq
          have hu_eq : u τ = ((u τ).1, p_eq + w.2.1 ⟨τ, hτ0⟩, q_eq + w.2.2 ⟨τ, hτ0⟩) := by
            ext <;> simp [u, leftManifoldSol_apply, p_eq, q_eq, min_eq_left hτ0, w]
          have hbd := leftResidual_pq_abs_le (P := P) (α₀ := α₀) (s₀ := s₀) (κ₀ := κ₀)
            (θ := (u τ).1) (θ₀ := 2 * Real.arctan (Real.exp (κ₀ * τ)))
            (w₂ := w.2.1 ⟨τ, hτ0⟩) (w₃ := w.2.2 ⟨τ, hτ0⟩) hccp_le
          dsimp only at hbd
          rw [← hu_eq] at hbd
          have h2'_eq : g.2.1 ⟨τ, hτ0⟩ =
              (coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
                P.2.2.2.2.2.2 (u τ)).2.1 -
              (-(α₀ * s₀ + 2 * κ₀ * Real.cos (2 * Real.arctan (Real.exp (κ₀ * τ)))) *
                w.2.1 ⟨τ, hτ0⟩ + s₀ * w.2.2 ⟨τ, hτ0⟩) := by
            simpa [sub_zero, s₀, κ₀, u, w] using h2_eq
          have h3'_eq : g.2.2 ⟨τ, hτ0⟩ =
              (coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
                P.2.2.2.2.2.2 (u τ)).2.2 -
              (-s₀ * w.2.1 ⟨τ, hτ0⟩ -
                (α₀ * s₀ + 2 * κ₀ * Real.cos (2 * Real.arctan (Real.exp (κ₀ * τ)))) *
                w.2.2 ⟨τ, hτ0⟩) := by
            simpa [sub_zero, s₀, κ₀, u, w] using h3_eq
          rw [h2'_eq, h3'_eq]
          have hw_sum : |w.2.1 ⟨τ, hτ0⟩| + |w.2.2 ⟨τ, hτ0⟩| ≤ 2 * ‖w‖ := by
            have h1 : |w.2.1 ⟨τ, hτ0⟩| ≤ ‖w‖ :=
              ((Real.norm_eq_abs _).symm.trans_le (w.2.1.norm_coe_le_norm ⟨τ, hτ0⟩)).trans
                ((norm_fst_le w.2).trans (norm_snd_le w))
            have h2 : |w.2.2 ⟨τ, hτ0⟩| ≤ ‖w‖ :=
              ((Real.norm_eq_abs _).symm.trans_le (w.2.2.norm_coe_le_norm ⟨τ, hτ0⟩)).trans
                ((norm_snd_le w.2).trans (norm_snd_le w))
            linarith [h1, h2]
          have ha_θ : |(u τ).1| < c_lip :=
            (abs_of_nonneg hθ_nn).symm ▸ (hτ_sm.2.1.trans_le (min_le_left _ _))
          have ha_θ0 : |2 * Real.arctan (Real.exp (κ₀ * τ))| < c_lip :=
            (abs_of_nonneg hθ0_nn).symm ▸ (hτ_sm.2.2.trans_le (min_le_left _ _))
          have hrad_le : 2 * |κ₀| * |2 * Real.arctan (Real.exp (κ₀ * τ))| +
              2 * |p_eq| * |(u τ).1| ≤ lam / 32 := by
            have h1 := mul_le_mul_of_nonneg_left ha_θ0.le (by positivity : 0 ≤ 2 * |κ₀|)
            have h2 := mul_le_mul_of_nonneg_left ha_θ.le (by positivity : 0 ≤ 2 * |p_eq|)
            have h3 : (2 * |κ₀| + 2 * |p_eq|) * c_lip ≤ (C_rad + 1) * c_lip :=
              mul_le_mul_of_nonneg_right (by change C_rad ≤ C_rad + 1; linarith) hc_lip.le
            have h4 : (C_rad + 1) * c_lip = lam / 32 :=
              mul_div_cancel₀ (lam / 32) (by positivity)
            linarith [h1, h2, h3, h4]
          have hL_le : |α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1| +
              2 * |κ₀| * |2 * Real.arctan (Real.exp (κ₀ * τ))| + 2 * |κ₀ - p_eq| +
              2 * |p_eq| * |(u τ).1| + |P.2.2.2.2.2.1 - s₀| + 2 * |q_eq| +
              (|w.2.1 ⟨τ, hτ0⟩| + |w.2.2 ⟨τ, hτ0⟩|) ≤ lam / 16 := by
            linarith [hL_lt, hw_sum, hrad_le]
          have ha_θt : |(u τ).1| ≤ c_tail :=
            (abs_of_nonneg hθ_nn).symm ▸ (hτ_sm.2.1.trans_le (min_le_right _ _)).le
          have hC_le : Cθ_coef * |(u τ).1| ≤ (lam / 8) * (ε / 4) := by
            have h1 : Cθ_coef * |(u τ).1| ≤ (Cθ_coef + 1) * c_tail :=
              mul_le_mul (le_add_of_nonneg_right zero_le_one) ha_θt (abs_nonneg _) (by positivity)
            have h2 : (Cθ_coef + 1) * c_tail = (lam / 8) * (ε / 4) := by
              have hC1 : Cθ_coef + 1 ≠ 0 := by positivity
              dsimp only [c_tail]
              field_simp [hC1, hlam.ne']
            exact h1.trans_eq h2
          have hW_le : max |w.2.1 ⟨τ, hτ0⟩| |w.2.2 ⟨τ, hτ0⟩| ≤ R := ih τ hτT
          refine hbd.trans ?_
          change _ * _ + Cθ_coef * |(u τ).1| ≤ B
          dsimp only [B]
          exact add_le_add (mul_le_mul hL_le hW_le (by positivity) (by positivity)) hC_le
        have hperr := norm_leftPerron23_tail_le hα₀ hs₀ hκ₀ g.2.1 g.2.2 hξT hT0 hB_nn hg_tail
        have hw23_eq : (w.2.1 ⟨ξ, hξ0⟩, w.2.2 ⟨ξ, hξ0⟩) =
            leftPerron23 α₀ s₀ κ₀ g.2.1 g.2.2 ξ := by
          have h1 := congrArg (fun x : LeftBCF3 ↦ (x.2.1 ⟨ξ, hξ0⟩, x.2.2 ⟨ξ, hξ0⟩)) hw_eq
          simpa only [w, leftPerronOp_apply_snd_fst, leftPerronOp_apply_snd_snd,
            Prod.mk.eta] using h1
        rw [← hw23_eq, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hperr
        refine hperr.trans_eq ?_
        rw [show 2 * κ₀ + α₀ * s₀ = lam from rfl]
        dsimp only [B, R]
        field_simp [hlam.ne']
        ring
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * R₀) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num :
        (1 / 2 : ℝ) < 1)).mul_const R₀
    obtain ⟨n, hn⟩ := (hpow.eventually (Iio_mem_nhds (by linarith : 0 < ε / 2))).exists
    refine ⟨T, fun ξ hξT ↦ ?_⟩
    have hξ0 : ξ ≤ 0 := hξT.trans hT0
    have hstep := hind n ξ hξT
    have hw_eq2 : (u ξ).2.1 - (E0Saddle P).2.1 = w.2.1 ⟨ξ, hξ0⟩ := by
      simp [u, leftManifoldSol_apply, min_eq_left hξ0, w]
    have hw_eq3 : (u ξ).2.2 - (E0Saddle P).2.2 = w.2.2 ⟨ξ, hξ0⟩ := by
      simp [u, leftManifoldSol_apply, min_eq_left hξ0, w]
    rw [dist_eq_norm, ← Prod.zero_eq_mk, sub_zero, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, hw_eq2, hw_eq3]
    exact hstep.trans_lt (by linarith)
  have h2 : Tendsto (fun ξ ↦ ((u ξ).2.1, (u ξ).2.2)) atBot
      (𝓝 ((E0Saddle P).2.1, (E0Saddle P).2.2)) := by
    simpa using hpq_lim.add_const ((E0Saddle P).2.1, (E0Saddle P).2.2)
  have hE_eq' : ((E0Saddle P).1, (E0Saddle P).2.1, (E0Saddle P).2.2) = E0Saddle P := rfl
  have h0_eq : (E0Saddle P).1 = 0 := by simp [E0Saddle_apply]
  simpa [hE_eq', h0_eq] using hθ_lim.prodMk_nhds h2

/-- When $s_0 > 0$, `leftManifoldSol` converges exponentially as $\xi \to -\infty$ to
`Z0Minus` near `baseParam7`. -/
theorem leftManifoldSol_tendsto_Z0Minus_atBot {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 < s0Param α₀ β₀ h₀ μ₀) :
    ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀),
      Tendsto (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀.le P) atBot
        (𝓝 (Z0Minus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) := by
  filter_upwards [leftManifoldSol_tendsto_atBot hα₀ hμ₀ hs₀.le,
    eventually_E0Saddle_eq_Z0Minus hα₀ hμ₀ hs₀] with P h_tend hE_eq
  exact hE_eq ▸ h_tend

/-! ### 3. Local Uniqueness Near `homDWProfile μ₀ 1` on `(-∞, 0]` -/

/-- Local uniqueness of `leftManifoldSol` among half-line solutions staying uniformly close to
`homDWProfile μ₀ 1` on $(-\infty, 0]$ with $\theta(0) = \pi / 2$. -/
theorem leftManifoldSol_localUnique {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    ∃ δ > 0, ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀), ∀ u : ℝ → ℝ × ℝ × ℝ,
      IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u →
      (∀ ξ ≤ 0, dist (u ξ) (homDWProfile μ₀ 1 ξ) < δ) →
      (u 0).1 = Real.pi / 2 →
      ∀ ξ ≤ 0, u ξ = leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ := by
  obtain ⟨δW, hδW, huniq⟩ := leftManifoldW_unique_of_solve hα₀ hμ₀ hs₀
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀
  set κ₀ := Real.sqrt (-μ₀)
  have hE_c := (contDiffAt_E0Saddle hα₀ hμ₀ hs₀).continuousAt
  have hE0 := E0Saddle_baseParam7 hα₀ hμ₀ hs₀
  have hE_ev : ∀ᶠ P in 𝓝 P₀, ‖(E0Saddle P).2 - (κ₀, (0 : ℝ))‖ < δW / 4 := by
    have heq : (E0Saddle P₀).2 = (κ₀, (0 : ℝ)) := by dsimp only [P₀]; rw [hE0]
    exact ((hE_c.snd.sub continuousAt_const).norm).eventually (Iio_mem_nhds (by
      change ‖(E0Saddle P₀).2 - (κ₀, (0 : ℝ))‖ < δW / 4
      rw [heq, sub_self, norm_zero]; positivity))
  refine ⟨δW / 4, by positivity, ?_⟩
  filter_upwards [huniq, hE_ev] with P hP hE u hu_sol hu_dist hu0 ξ hξ
  have hu_cont : Continuous u := by
    have hsol := (isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp hu_sol
    exact continuous_iff_continuousAt.mpr fun t ↦ (hsol t).continuousAt
  let w₁ : LeftBCF := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun τ : Set.Iic (0 : ℝ) ↦ (u τ.1).1 - 2 * Real.arctan (Real.exp (κ₀ * τ.1)))
    ((continuous_fst.comp (hu_cont.comp continuous_subtype_val)).sub (by fun_prop))
    (δW / 4) fun τ ↦ by
      have hn : ‖u τ.1 - homDWProfile μ₀ 1 τ.1‖ ≤ δW / 4 :=
        (dist_eq_norm (u τ.1) (homDWProfile μ₀ 1 τ.1)).symm.trans_le (hu_dist τ.1 τ.2).le
      have hd := (norm_fst_le (u τ.1 - homDWProfile μ₀ 1 τ.1)).trans hn
      simpa [homDWProfile_apply, Real.norm_eq_abs, κ₀] using hd
  let w₂ : LeftBCF := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun τ : Set.Iic (0 : ℝ) ↦ (u τ.1).2.1 - (E0Saddle P).2.1)
    ((continuous_fst.comp (continuous_snd.comp (hu_cont.comp continuous_subtype_val))).sub
      continuous_const)
    (δW / 2) fun τ ↦ by
      have hn : ‖u τ.1 - homDWProfile μ₀ 1 τ.1‖ ≤ δW / 4 :=
        (dist_eq_norm (u τ.1) (homDWProfile μ₀ 1 τ.1)).symm.trans_le (hu_dist τ.1 τ.2).le
      have hd := ((norm_fst_le _).trans (norm_snd_le (u τ.1 - homDWProfile μ₀ 1 τ.1))).trans hn
      have h1 : |(u τ.1).2.1 - κ₀| ≤ δW / 4 := by
        simpa [homDWProfile_apply, Real.norm_eq_abs, κ₀] using hd
      have h2 : |κ₀ - (E0Saddle P).2.1| ≤ δW / 4 := by
        have := (norm_fst_le ((E0Saddle P).2 - (κ₀, (0 : ℝ)))).trans_lt hE
        simpa [Real.norm_eq_abs, abs_sub_comm] using this.le
      rw [Real.norm_eq_abs]
      calc |(u τ.1).2.1 - (E0Saddle P).2.1| ≤ |(u τ.1).2.1 - κ₀| + |κ₀ - (E0Saddle P).2.1| :=
            abs_sub_le _ _ _
        _ ≤ δW / 4 + δW / 4 := add_le_add h1 h2
        _ = δW / 2 := by ring
  let w₃ : LeftBCF := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun τ : Set.Iic (0 : ℝ) ↦ (u τ.1).2.2 - (E0Saddle P).2.2)
    ((continuous_snd.comp (continuous_snd.comp (hu_cont.comp continuous_subtype_val))).sub
      continuous_const)
    (δW / 2) fun τ ↦ by
      have hn : ‖u τ.1 - homDWProfile μ₀ 1 τ.1‖ ≤ δW / 4 :=
        (dist_eq_norm (u τ.1) (homDWProfile μ₀ 1 τ.1)).symm.trans_le (hu_dist τ.1 τ.2).le
      have hd := ((norm_snd_le _).trans (norm_snd_le (u τ.1 - homDWProfile μ₀ 1 τ.1))).trans hn
      have h1 : |(u τ.1).2.2| ≤ δW / 4 := by
        simpa [homDWProfile_apply, Real.norm_eq_abs] using hd
      have h2 : |(E0Saddle P).2.2| ≤ δW / 4 := by
        have h' := ((norm_snd_le ((E0Saddle P).2 - (κ₀, (0 : ℝ)))).trans_lt hE).le
        rw [Real.norm_eq_abs] at h'
        simpa using h'
      rw [Real.norm_eq_abs]
      calc |(u τ.1).2.2 - (E0Saddle P).2.2| ≤ |(u τ.1).2.2| + |(E0Saddle P).2.2| := by
            simpa [sub_zero, zero_sub] using abs_sub_le ((u τ.1).2.2) 0 (E0Saddle P).2.2
        _ ≤ δW / 4 + δW / 4 := add_le_add h1 h2
        _ = δW / 2 := by ring
  let w : LeftBCF3 := (w₁, w₂, w₃)
  have hw_norm : ‖w‖ < δW := by
    have h1 : ‖w₁‖ ≤ δW / 4 := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
      (by positivity) _
    have h2 : ‖w₂‖ ≤ δW / 2 := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
      (by positivity) _
    have h3 : ‖w₃‖ ≤ δW / 2 := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
      (by positivity) _
    rw [Prod.norm_def, Prod.norm_def]
    exact lt_of_le_of_lt (max_le (h1.trans (by linarith)) (max_le h2 h3)) (by linarith)
  have hw0 : w.1 ⟨0, le_rfl⟩ = 0 := by
    simp [w, w₁, hu0]; ring
  have hw_d : ∀ τ ≤ 0,
      let uFn : ℝ → ℝ × ℝ × ℝ := fun t ↦
        (2 * Real.arctan (Real.exp (Real.sqrt (-μ₀) * t)) + w.1 ⟨min t 0, min_le_right t 0⟩,
         (E0Saddle P).2.1 + w.2.1 ⟨min t 0, min_le_right t 0⟩,
         (E0Saddle P).2.2 + w.2.2 ⟨min t 0, min_le_right t 0⟩)
      HasDerivWithinAt uFn
        (coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
          P.2.2.2.2.2.1 P.2.2.2.2.2.2 (uFn τ)) (Set.Iic 0) τ := fun τ hτ ↦ by
    have heq : Set.EqOn u (fun t ↦
        (2 * Real.arctan (Real.exp (Real.sqrt (-μ₀) * t)) + w.1 ⟨min t 0, min_le_right t 0⟩,
         (E0Saddle P).2.1 + w.2.1 ⟨min t 0, min_le_right t 0⟩,
         (E0Saddle P).2.2 + w.2.2 ⟨min t 0, min_le_right t 0⟩)) (Set.Iic 0) := fun t ht ↦ by
      ext <;> simp [w, w₁, w₂, w₃, min_eq_left ht, κ₀]
    have hderiv := (((isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp hu_sol τ).hasDerivWithinAt).congr
      (fun t ht ↦ (heq ht).symm) (heq hτ).symm
    rwa [heq hτ] at hderiv
  have hweq := hP w hw_norm hw0 hw_d
  rw [leftManifoldSol_apply, ← hweq]
  ext <;> simp [w, w₁, w₂, w₃, min_eq_left hξ, κ₀]

private lemma dist_homDWProfile_le {μ₀ : ℝ} (_hμ₀ : μ₀ < 0) (ξ ξ₀ : ℝ) :
    dist (homDWProfile μ₀ 1 (ξ + ξ₀)) (homDWProfile μ₀ 1 ξ) ≤ Real.sqrt (-μ₀) * |ξ₀| := by
  set κ₀ := Real.sqrt (-μ₀)
  have hκ₀ : 0 ≤ κ₀ := Real.sqrt_nonneg _
  have hdiff : ∀ t : ℝ,
      HasDerivAt (fun s ↦ 2 * Real.arctan (Real.exp (κ₀ * s)))
        (κ₀ * Real.sin (2 * Real.arctan (Real.exp (κ₀ * t)))) t := fun t ↦ by
    convert hasDerivAt_homTheta κ₀ t using 1
  have hbd : ∀ t : ℝ, ‖κ₀ * Real.sin (2 * Real.arctan (Real.exp (κ₀ * t)))‖ ≤ κ₀ := fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hκ₀]
    exact mul_le_of_le_one_right hκ₀ (Real.abs_sin_le_one _)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hdiff t).hasDerivWithinAt) (fun t _ ↦ hbd t) convex_univ
    (Set.mem_univ ξ) (Set.mem_univ (ξ + ξ₀))
  rw [add_sub_cancel_left] at hmvt
  rw [dist_eq_norm]
  have hsub : homDWProfile μ₀ 1 (ξ + ξ₀) - homDWProfile μ₀ 1 ξ =
      (2 * Real.arctan (Real.exp (κ₀ * (ξ + ξ₀))) - 2 * Real.arctan (Real.exp (κ₀ * ξ)),
       (0, 0)) := by
    ext <;> simp [homDWProfile_apply, κ₀]
  rw [hsub, Prod.norm_def, Prod.norm_def, norm_zero, max_self, max_eq_left (norm_nonneg _)]
  exact hmvt

/-- Unique small spatial phase shift `ξ₀` normalizing any solution uniformly close to
`homDWProfile μ₀ 1` to satisfy `(translateSol ξ₀ u 0).1 = π / 2` and coincide with
`leftManifoldSol` on `(-∞, 0]`. -/
theorem exists_shift_eq_leftManifoldSol {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    ∃ δ > 0, ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀), ∀ u : ℝ → ℝ × ℝ × ℝ,
      IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u →
      (∀ ξ ≤ 1, dist (u ξ) (homDWProfile μ₀ 1 ξ) < δ) →
      ∃! ξ₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), (translateSol ξ₀ u 0).1 = Real.pi / 2 ∧
        ∀ ξ ≤ 0, translateSol ξ₀ u ξ = leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ := by
  obtain ⟨δu, hδu, hloc⟩ := leftManifoldSol_localUnique hα₀ hμ₀ hs₀
  set κ₀ := Real.sqrt (-μ₀)
  have hκ₀ : 0 < κ₀ := Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)
  let r : ℝ := min (1 / 2) (δu / (4 * (κ₀ + 1)))
  have hr : 0 < r := lt_min (by norm_num) (div_pos hδu (by positivity))
  have hr_half : r ≤ 1 / 2 := min_le_left _ _
  let θ_lo : ℝ := (homDWProfile μ₀ 1 (-r)).1
  let θ_hi : ℝ := (homDWProfile μ₀ 1 r).1
  have hθ_lo_lt : θ_lo < Real.pi / 2 := by
    rw [show θ_lo = (homDWProfile μ₀ 1 (-r)).1 by rfl, homDWProfile_apply]
    have hlt : Real.exp (1 * κ₀ * -r) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith [Real.arctan_strictMono hlt, Real.arctan_one]
  have hθ_hi_gt : Real.pi / 2 < θ_hi := by
    rw [show θ_hi = (homDWProfile μ₀ 1 r).1 by rfl, homDWProfile_apply]
    have hgt : 1 < Real.exp (1 * κ₀ * r) := Real.one_lt_exp_iff.mpr (by nlinarith)
    linarith [Real.arctan_strictMono hgt, Real.arctan_one]
  let θ_mhalf : ℝ := (homDWProfile μ₀ 1 (-1 / 2)).1
  let θ_phalf : ℝ := (homDWProfile μ₀ 1 (1 / 2)).1
  have hθ_mhalf_pos : 0 < θ_mhalf := by
    rw [show θ_mhalf = (homDWProfile μ₀ 1 (-1 / 2)).1 by rfl, homDWProfile_apply]
    exact mul_pos two_pos (Real.arctan_pos.mpr (Real.exp_pos _))
  have hθ_phalf_lt : θ_phalf < Real.pi := by
    rw [show θ_phalf = (homDWProfile μ₀ 1 (1 / 2)).1 by rfl, homDWProfile_apply]
    linarith [Real.arctan_lt_pi_div_two (Real.exp (1 * κ₀ * (1 / 2)))]
  let δ : ℝ := min (min (min (δu / 2) (κ₀ / 2))
      (min ((Real.pi / 2 - θ_lo) / 2) ((θ_hi - Real.pi / 2) / 2)))
    (min (θ_mhalf / 2) ((Real.pi - θ_phalf) / 2))
  have hδ : 0 < δ := lt_min
    (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by linarith) (by linarith)))
    (lt_min (by linarith) (by linarith))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hloc] with P hlocP u hu_sol hu_dist
  have hu_comp := (isCoherent2Sol_iff_components _ _ _ _ _ _ _ _).mp hu_sol
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦
    ((isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp hu_sol t).continuousAt
  have hθ_Ioo_half : ∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), (u ξ).1 ∈ Set.Ioo 0 Real.pi := by
    intro ξ hξ
    have hn : ‖u ξ - homDWProfile μ₀ 1 ξ‖ ≤ δ :=
      (dist_eq_norm (u ξ) (homDWProfile μ₀ 1 ξ)).symm.trans_le
        (hu_dist ξ (hξ.2.trans (by norm_num))).le
    have h1 := (norm_fst_le (u ξ - homDWProfile μ₀ 1 ξ)).trans hn
    have hm1 : θ_mhalf ≤ (homDWProfile μ₀ 1 ξ).1 := by
      rw [show θ_mhalf = (homDWProfile μ₀ 1 (-1 / 2)).1 by rfl,
        homDWProfile_apply, homDWProfile_apply]
      have hexp : Real.exp (1 * κ₀ * (-1 / 2)) ≤ Real.exp (1 * κ₀ * ξ) :=
        Real.exp_le_exp.mpr (by nlinarith [hξ.1])
      linarith [Real.arctan_mono hexp]
    have hm2 : (homDWProfile μ₀ 1 ξ).1 ≤ θ_phalf := by
      rw [show θ_phalf = (homDWProfile μ₀ 1 (1 / 2)).1 by rfl,
        homDWProfile_apply, homDWProfile_apply]
      have hexp : Real.exp (1 * κ₀ * ξ) ≤ Real.exp (1 * κ₀ * (1 / 2)) :=
        Real.exp_le_exp.mpr (by nlinarith [hξ.2])
      linarith [Real.arctan_mono hexp]
    have hδ1 : δ ≤ θ_mhalf / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ2 : δ ≤ (Real.pi - θ_phalf) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    simp only [homDWProfile_apply, one_mul] at hm1 hm2
    have ha := abs_le.mp (by simpa [Real.norm_eq_abs] using h1)
    exact ⟨by linarith, by linarith⟩
  have hp_pos_half : ∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 < (u ξ).2.1 := fun ξ hξ ↦ by
    have hn : ‖u ξ - homDWProfile μ₀ 1 ξ‖ ≤ δ :=
      (dist_eq_norm (u ξ) (homDWProfile μ₀ 1 ξ)).symm.trans_le
        (hu_dist ξ (hξ.2.trans (by norm_num))).le
    have h1 := ((norm_fst_le _).trans (norm_snd_le (u ξ - homDWProfile μ₀ 1 ξ))).trans hn
    have hδκ : δ ≤ κ₀ / 2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have ha := abs_le.mp (by simpa [homDWProfile_apply, Real.norm_eq_abs, κ₀] using h1)
    linarith
  have hmono : StrictMonoOn (fun ξ ↦ (u ξ).1) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_fst.comp hu_cont).continuousOn
      fun ξ hξ ↦ by
        rw [interior_Icc] at hξ
        rw [(hu_comp ξ).1.deriv]
        have hmem := hθ_Ioo_half ξ (Ioo_subset_Icc_self hξ)
        exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2)
          (hp_pos_half ξ (Ioo_subset_Icc_self hξ))
  have h_lo : (u (-r)).1 < Real.pi / 2 := by
    have hn : ‖u (-r) - homDWProfile μ₀ 1 (-r)‖ ≤ δ :=
      (dist_eq_norm (u (-r)) (homDWProfile μ₀ 1 (-r))).symm.trans_le (hu_dist (-r) (by linarith)).le
    have h1 := (norm_fst_le (u (-r) - homDWProfile μ₀ 1 (-r))).trans hn
    have hδ_lo : δ ≤ (Real.pi / 2 - θ_lo) / 2 :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    dsimp only [θ_lo] at hδ_lo
    simp only [homDWProfile_apply, one_mul, mul_neg] at hδ_lo
    have ha := abs_le.mp (by simpa [Real.norm_eq_abs] using h1)
    linarith
  have h_hi : Real.pi / 2 < (u r).1 := by
    have hn : ‖u r - homDWProfile μ₀ 1 r‖ ≤ δ :=
      (dist_eq_norm (u r) (homDWProfile μ₀ 1 r)).symm.trans_le (hu_dist r (by linarith)).le
    have h1 := (norm_fst_le (u r - homDWProfile μ₀ 1 r)).trans hn
    have hδ_hi : δ ≤ (θ_hi - Real.pi / 2) / 2 :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    dsimp only [θ_hi] at hδ_hi
    simp only [homDWProfile_apply, one_mul] at hδ_hi
    have ha := abs_le.mp (by simpa [Real.norm_eq_abs] using h1)
    linarith
  obtain ⟨ξ₀, hξ₀_r, hξ₀_pi2⟩ := intermediate_value_Icc (by linarith : -r ≤ r)
    (continuous_fst.comp hu_cont).continuousOn ⟨h_lo.le, h_hi.le⟩
  have hξ₀_half : ξ₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    ⟨by linarith [hξ₀_r.1], by linarith [hξ₀_r.2]⟩
  have h_shift_dist : ∀ ξ ≤ 0, dist (translateSol ξ₀ u ξ) (homDWProfile μ₀ 1 ξ) < δu :=
    fun ξ hξ ↦ by
    have hle1 : ξ + ξ₀ ≤ 1 := by linarith [hξ₀_half.2]
    have h1 := hu_dist (ξ + ξ₀) hle1
    have h2 := dist_homDWProfile_le hμ₀ ξ ξ₀
    have hδ_u : δ ≤ δu / 2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hξ₀_abs : |ξ₀| ≤ r := abs_le.mpr hξ₀_r
    have hr_u : κ₀ * |ξ₀| ≤ δu / 4 := by
      calc κ₀ * |ξ₀| ≤ κ₀ * r := mul_le_mul_of_nonneg_left hξ₀_abs hκ₀.le
        _ ≤ κ₀ * (δu / (4 * (κ₀ + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hκ₀.le
        _ = (δu / 4) * (κ₀ / (κ₀ + 1)) := by
            field_simp [show (1 : ℝ) + κ₀ ≠ 0 by positivity]
        _ ≤ (δu / 4) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity : 0 < κ₀ + 1)).mpr (by linarith)) (by positivity)
        _ = δu / 4 := mul_one _
    rw [translateSol_apply]
    calc dist (u (ξ + ξ₀)) (homDWProfile μ₀ 1 ξ)
        ≤ dist (u (ξ + ξ₀)) (homDWProfile μ₀ 1 (ξ + ξ₀)) +
            dist (homDWProfile μ₀ 1 (ξ + ξ₀)) (homDWProfile μ₀ 1 ξ) := dist_triangle _ _ _
      _ < δ + δu / 4 := add_lt_add_of_lt_of_le h1 (h2.trans hr_u)
      _ ≤ δu / 2 + δu / 4 := by linarith
      _ < δu := by linarith
  have htr_sol : IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
      P.2.2.2.2.2.2 (translateSol ξ₀ u) := hu_sol.translate ξ₀
  have htr_0 : (translateSol ξ₀ u 0).1 = Real.pi / 2 := by
    simpa [translateSol_apply] using hξ₀_pi2
  refine ⟨ξ₀, ⟨hξ₀_half, htr_0, hlocP (translateSol ξ₀ u) htr_sol h_shift_dist htr_0⟩, ?_⟩
  rintro ξ' ⟨hξ'_half, htr', _⟩
  have htr'' : (u ξ').1 = Real.pi / 2 := by simpa [translateSol_apply] using htr'
  have h0' : (u ξ₀).1 = Real.pi / 2 := hξ₀_pi2
  exact hmono.injOn hξ'_half hξ₀_half (htr''.trans h0'.symm)

/-! ### 4. Proposition 2 (`prop:equilibriumconnection`) Uniqueness up to Translation -/

private lemma hasDerivAt_normSq {f : ℝ → ℂ} {f' : ℂ} {ξ : ℝ} (hf : HasDerivAt f f' ξ) :
    HasDerivAt (fun η ↦ Complex.normSq (f η)) (2 * (star (f ξ) * f').re) ξ := by
  have hre : HasDerivAt (fun η ↦ (f η).re) f'.re ξ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ hf
  have him : HasDerivAt (fun η ↦ (f η).im) f'.im ξ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt ξ hf
  convert (hre.mul hre).add (him.mul him) using 1
  · funext η; exact Complex.normSq_apply (f η)
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private lemma hasDerivAt_z_chart {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hu : IsCoherent2Sol α β ccp h μ s Ω u) (ξ : ℝ) :
    HasDerivAt (fun t ↦ ((u t).2.1 : ℂ) + Complex.I * ((u t).2.2 : ℂ))
      ((chartA (u ξ).1 : ℂ) * (((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)) ^ 2 +
        chartB α s * (((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)) +
        chartC α β ccp h μ Ω (u ξ).1) ξ := by
  have hc := (isCoherent2Sol_iff_components α β ccp h μ s Ω u).mp hu ξ
  have hid : HasDerivAt (fun t ↦ ((u t).2.1 : ℂ) + Complex.I * ((u t).2.2 : ℂ))
      (((coherent2Field α β ccp h μ s Ω (u ξ)).2.1 : ℂ) +
        Complex.I * ((coherent2Field α β ccp h μ s Ω (u ξ)).2.2 : ℂ)) ξ := by
    have hp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ hc.2.1
    have hq : HasDerivAt (fun t ↦ Complex.I * ((u t).2.2 : ℂ))
        (Complex.I * ((coherent2Field α β ccp h μ s Ω (u ξ)).2.2 : ℂ)) ξ :=
      ((hasDerivAt_const ξ Complex.I).mul
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ hc.2.2)).congr_deriv (by
          simp only [Complex.ofRealCLM_apply, coherent2Field_apply, zero_mul, zero_add])
    exact (hp.add hq).congr_deriv (by
      simp only [Complex.ofRealCLM_apply, coherent2Field_apply])
  obtain ⟨hre, him⟩ := fiberRiccati_rhs_re_im α β ccp h μ s Ω (u ξ).1 (u ξ).2.1 (u ξ).2.2
  refine hid.congr_deriv ?_
  apply Complex.ext
  · simp only [coherent2Field_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
      add_zero] at hre ⊢
    exact hre.symm
  · simp only [coherent2Field_apply, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add,
      add_zero] at him ⊢
    exact him.symm

private lemma exists_isMaxOn_Iic_of_tendsto_zero {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Iic 0))
    (_hf_nn : ∀ ξ ≤ 0, 0 ≤ f ξ) (hf_lim : Tendsto f atBot (𝓝 0))
    (hpos : ∃ ξ₀ ≤ 0, 0 < f ξ₀) :
    ∃ ξm ≤ 0, 0 < f ξm ∧ ∀ ξ ≤ 0, f ξ ≤ f ξm := by
  obtain ⟨ξ₀, hξ₀_le, hξ₀_pos⟩ := hpos
  obtain ⟨A₁, hA₁⟩ := eventually_atBot.mp (hf_lim.eventually (Iio_mem_nhds (half_pos hξ₀_pos)))
  let A := min A₁ (ξ₀ - 1)
  have hA_le : A ≤ ξ₀ := (min_le_right _ _).trans (by linarith)
  obtain ⟨ξm, hξm_Icc, hξm_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨ξ₀, hA_le, hξ₀_le⟩ (hf_cont.mono Icc_subset_Iic_self)
  have hξm_pos : 0 < f ξm := hξ₀_pos.trans_le (hξm_max ⟨hA_le, hξ₀_le⟩)
  refine ⟨ξm, hξm_Icc.2, hξm_pos, fun ξ hξ ↦ ?_⟩
  rcases le_or_gt A ξ with hle | hlt
  · exact hξm_max ⟨hle, hξ⟩
  · have hlt_A₁ : ξ ≤ A₁ := hlt.le.trans (min_le_left _ _)
    exact (hA₁ ξ hlt_A₁).le.trans (by linarith [show f ξ₀ ≤ f ξm from hξm_max ⟨hA_le, hξ₀_le⟩])

private lemma abs_cos_sub_cos_le_of_nonneg_le {θ₁ θ₂ θm : ℝ}
    (h1 : 0 ≤ θ₁) (h1m : θ₁ ≤ θm) (h2 : 0 ≤ θ₂) (h2m : θ₂ ≤ θm) :
    |Real.cos θ₁ - Real.cos θ₂| ≤ θm * |θ₁ - θ₂| := by
  wlog hle : θ₁ ≤ θ₂ generalizing θ₁ θ₂
  · rw [abs_sub_comm θ₁ θ₂, abs_sub_comm (Real.cos θ₁)]
    exact this h2 h2m h1 h1m (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t ↦ -Real.sin t) hlt
    Real.continuous_cos.continuousOn (fun t _ ↦ Real.hasDerivAt_cos t)
  have hsub : Real.cos θ₂ - Real.cos θ₁ = -Real.sin c * (θ₂ - θ₁) :=
    ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hc_eq).symm
  rw [abs_sub_comm θ₁ θ₂, abs_sub_comm (Real.cos θ₁), hsub, abs_mul, abs_neg]
  have hc_pos : 0 ≤ c := h1.trans hc_mem.1.le
  have hsin_c : |Real.sin c| ≤ c := by
    simpa [abs_of_nonneg hc_pos] using Real.abs_sin_le_abs (x := c)
  exact mul_le_mul_of_nonneg_right (hsin_c.trans (hc_mem.2.le.trans h2m)) (abs_nonneg _)

private lemma chartC_sub_norm_le {α β ccp h μ Ω θ₁ θ₂ c_lo : ℝ}
    (hc_lo : 0 < c_lo) (hd1 : c_lo ≤ 1 + ccp * Real.cos θ₁)
    (hd2 : c_lo ≤ 1 + ccp * Real.cos θ₂) :
    ‖chartC α β ccp h μ Ω θ₁ - chartC α β ccp h μ Ω θ₂‖ ≤
      (|μ| + |β * ccp| / c_lo ^ 2) * |Real.cos θ₂ - Real.cos θ₁| := by
  have heq : chartC α β ccp h μ Ω θ₁ - chartC α β ccp h μ Ω θ₂ =
      (((Real.cos θ₂ - Real.cos θ₁) * μ : ℝ) : ℂ) +
      Complex.I * (((β * ccp * (Real.cos θ₁ - Real.cos θ₂) /
        ((1 + ccp * Real.cos θ₁) * (1 + ccp * Real.cos θ₂))) : ℝ) : ℂ) := by
    simp only [chartC_apply, chartA_apply, neg_mul, sub_neg_eq_add]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul]; ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
      have h1' : 1 + ccp * Real.cos θ₁ ≠ 0 := (lt_of_lt_of_le hc_lo hd1).ne'
      have h2' : 1 + ccp * Real.cos θ₂ ≠ 0 := (lt_of_lt_of_le hc_lo hd2).ne'
      have h1'' : 1 + Real.cos θ₁ * ccp ≠ 0 := by linarith
      have h2'' : 1 + Real.cos θ₂ * ccp ≠ 0 := by linarith
      field_simp [h1', h2', h1'', h2'']; ring
  rw [heq]
  have hre : ‖(((Real.cos θ₂ - Real.cos θ₁) * μ : ℝ) : ℂ)‖ ≤
      |μ| * |Real.cos θ₂ - Real.cos θ₁| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_comm]
  have hden_pos : 0 < (1 + ccp * Real.cos θ₁) * (1 + ccp * Real.cos θ₂) :=
    mul_pos (lt_of_lt_of_le hc_lo hd1) (lt_of_lt_of_le hc_lo hd2)
  have him : ‖Complex.I * (((β * ccp * (Real.cos θ₁ - Real.cos θ₂) /
      ((1 + ccp * Real.cos θ₁) * (1 + ccp * Real.cos θ₂))) : ℝ) : ℂ)‖ ≤
      (|β * ccp| / c_lo ^ 2) * |Real.cos θ₂ - Real.cos θ₁| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_mul, abs_of_pos hden_pos, abs_sub_comm (Real.cos θ₁)]
    have hden2 : c_lo ^ 2 ≤ (1 + ccp * Real.cos θ₁) * (1 + ccp * Real.cos θ₂) := by nlinarith
    calc |β * ccp| * |Real.cos θ₂ - Real.cos θ₁| /
          ((1 + ccp * Real.cos θ₁) * (1 + ccp * Real.cos θ₂))
        ≤ |β * ccp| * |Real.cos θ₂ - Real.cos θ₁| / c_lo ^ 2 := by gcongr
      _ = _ := by ring
  exact (norm_add_le _ _).trans (by linarith)

private lemma eqconn_theta_bounds {c_neg M_z C_err z_re θ_star : ℝ}
    (hc_neg : 0 < c_neg) (hz_re : 0 < z_re) (hM_z : 0 ≤ M_z) (hC_err : 0 ≤ C_err)
    (hθ_pos : 0 < θ_star)
    (h1 : θ_star ≤ c_neg / (16 * (M_z + 1)))
    (h2 : θ_star ≤ Real.sqrt (c_neg * z_re / (32 * (C_err + 1)))) :
    2 * M_z * θ_star ≤ c_neg / 8 ∧ C_err * (4 / z_re) * θ_star ^ 2 ≤ c_neg / 8 := by
  constructor
  · have h3 : θ_star * (M_z + 1) ≤ c_neg / 16 := by
      rw [← div_div] at h1
      exact (le_div_iff₀ (by positivity : 0 < M_z + 1)).mp h1
    have h4 : 2 * M_z * θ_star ≤ 2 * (θ_star * (M_z + 1)) := by nlinarith
    linarith
  · have hsq : θ_star ^ 2 ≤ c_neg * z_re / (32 * (C_err + 1)) :=
      (pow_le_pow_left₀ hθ_pos.le h2 2).trans_eq (Real.sq_sqrt (by positivity))
    calc C_err * (4 / z_re) * θ_star ^ 2
        ≤ (C_err + 1) * (4 / z_re) * (c_neg * z_re / (32 * (C_err + 1))) := by
          gcongr; linarith
      _ = c_neg / 8 := by
          have hC1 : C_err + 1 ≠ 0 := by positivity
          field_simp [hC1, hz_re.ne']; ring

private lemma eqconn_contradiction {c_neg S r M_z θ_star C_err z_re : ℝ}
    {dz z1_err z2_err R_err z_lin : ℂ}
    (hc_neg : 0 < c_neg) (hS_pos : 0 < S) (hSn : ‖dz‖ = S)
    (hmain_re : (star dz * z_lin * dz).re = -c_neg * S ^ 2)
    (hr_c : 2 * r ≤ c_neg / 8) (hz1 : ‖z1_err‖ ≤ r) (hz2 : ‖z2_err‖ ≤ r)
    (hR_le : ‖R_err‖ ≤ (2 * M_z * θ_star + C_err * (4 / z_re) * θ_star ^ 2) * S)
    (hθ1 : 2 * M_z * θ_star ≤ c_neg / 8) (hθ2 : C_err * (4 / z_re) * θ_star ^ 2 ≤ c_neg / 8)
    (hslope_nn : 0 ≤ 2 * (star dz * ((z_lin - z1_err - z2_err) * dz + R_err)).re) : False := by
  have hsplit2 : star dz * ((z_lin - z1_err - z2_err) * dz + R_err) =
      star dz * z_lin * dz - star dz * z1_err * dz - star dz * z2_err * dz + star dz * R_err := by
    ring
  rw [hsplit2, Complex.add_re, Complex.sub_re, Complex.sub_re, hmain_re] at hslope_nn
  have hb1 : -(star dz * z1_err * dz).re ≤ r * S ^ 2 := by
    have h1 : |(star dz * z1_err * dz).re| ≤ ‖z1_err‖ * S ^ 2 :=
      (Complex.abs_re_le_norm (star dz * z1_err * dz)).trans_eq
        (by rw [norm_mul, norm_mul, norm_star, hSn]; ring)
    have h2 : ‖z1_err‖ * S ^ 2 ≤ r * S ^ 2 :=
      mul_le_mul_of_nonneg_right hz1 (sq_nonneg S)
    linarith [(abs_le.mp h1).1]
  have hb2 : -(star dz * z2_err * dz).re ≤ r * S ^ 2 := by
    have h1 : |(star dz * z2_err * dz).re| ≤ ‖z2_err‖ * S ^ 2 :=
      (Complex.abs_re_le_norm (star dz * z2_err * dz)).trans_eq
        (by rw [norm_mul, norm_mul, norm_star, hSn]; ring)
    have h2 : ‖z2_err‖ * S ^ 2 ≤ r * S ^ 2 :=
      mul_le_mul_of_nonneg_right hz2 (sq_nonneg S)
    linarith [(abs_le.mp h1).1]
  have hb3 : (star dz * R_err).re ≤ S * ‖R_err‖ := by
    have h1 := le_abs_self (star dz * R_err).re
    exact h1.trans ((Complex.abs_re_le_norm _).trans_eq
      (by rw [norm_mul, norm_star, hSn]))
  have hR_sq : S * ‖R_err‖ ≤ (c_neg / 4) * S ^ 2 := by
    have hcoeff : 2 * M_z * θ_star + C_err * (4 / z_re) * θ_star ^ 2 ≤ c_neg / 4 := by linarith
    calc S * ‖R_err‖ ≤ S * ((2 * M_z * θ_star + C_err * (4 / z_re) * θ_star ^ 2) * S) :=
          mul_le_mul_of_nonneg_left hR_le hS_pos.le
      _ = (2 * M_z * θ_star + C_err * (4 / z_re) * θ_star ^ 2) * S ^ 2 := by ring
      _ ≤ (c_neg / 4) * S ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg S)
  have hS2 : 0 < S ^ 2 := sq_pos_of_pos hS_pos
  nlinarith

private lemma half_abs_sub_le_abs_sin_sub {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 3)
    (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi / 3) : (1 / 2 : ℝ) * |x - y| ≤ |Real.sin x - Real.sin y| := by
  wlog hle : y ≤ x generalizing x y
  · rw [abs_sub_comm x y, abs_sub_comm (Real.sin x)]; exact this hy0 hy1 hx0 hx1 (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hlt
    Real.continuous_sin.continuousOn fun t _ ↦ Real.hasDerivAt_sin t
  have hsub : Real.sin x - Real.sin y = Real.cos c * (x - y) :=
    ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hc_eq).symm
  have hcos_ge : 1 / 2 ≤ Real.cos c := by
    have := Real.cos_le_cos_of_nonneg_of_le_pi (hy0.trans hc_mem.1.le) (by linarith [Real.pi_pos])
      (hc_mem.2.le.trans hx1)
    rwa [Real.cos_pi_div_three] at this
  rw [hsub, abs_mul, abs_of_nonneg (show 0 ≤ Real.cos c by linarith)]
  exact mul_le_mul_of_nonneg_right hcos_ge (abs_nonneg _)

private lemma equilibriumconnection_unique_of_eq {α β ccp h μ s Ω : ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) {z_eq : ℂ}
    (_hz_root : (-1 : ℂ) * z_eq ^ 2 + chartB α s * z_eq + chartC α β ccp h μ Ω 0 = 0)
    (hz_re : 0 < z_eq.re) (hlin_re : ((-2 : ℂ) * z_eq + chartB α s).re < 0)
    {u₁ u₂ : ℝ → ℝ × ℝ × ℝ}
    (hu₁ : IsCoherent2Sol α β ccp h μ s Ω u₁) (hu₂ : IsCoherent2Sol α β ccp h μ s Ω u₂)
    (hmem₁ : ∀ ξ, (u₁ ξ).1 ∈ Set.Ioo 0 Real.pi) (hmem₂ : ∀ ξ, (u₂ ξ).1 ∈ Set.Ioo 0 Real.pi)
    (hz₁ : Tendsto (fun ξ ↦ ((u₁ ξ).2.1 : ℂ) + Complex.I * ((u₁ ξ).2.2 : ℂ)) atBot (𝓝 z_eq))
    (hz₂ : Tendsto (fun ξ ↦ ((u₂ ξ).2.1 : ℂ) + Complex.I * ((u₂ ξ).2.2 : ℂ)) atBot (𝓝 z_eq))
    (hθ₁ : Tendsto (fun ξ ↦ (u₁ ξ).1) atBot (𝓝 0))
    (hθ₂ : Tendsto (fun ξ ↦ (u₂ ξ).1) atBot (𝓝 0)) :
    ∃ ξ₀ : ℝ, u₂ = translateSol ξ₀ u₁ := by
  let c_neg : ℝ := -((-2 : ℂ) * z_eq + chartB α s).re
  have hc_neg : 0 < c_neg := neg_pos.mpr hlin_re
  let M_z : ℝ := ‖z_eq‖ + 1
  let c_lo : ℝ := 1 - |ccp|
  have hc_lo : 0 < c_lo := sub_pos.mpr (abs_lt.mpr hccp)
  let C_err : ℝ := 4 * M_z ^ 2 + |μ| + |β * ccp| / c_lo ^ 2
  have hC_err : 0 ≤ C_err := by positivity
  let r : ℝ := min (1 / 2) (min (z_eq.re / 4) (c_neg / 16))
  have hr : 0 < r := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  let θ_b : ℝ := min (Real.pi / 4)
    (min (c_neg / (16 * (M_z + 1))) (Real.sqrt (c_neg * z_eq.re / (32 * (C_err + 1)))))
  have hθ_b : 0 < θ_b := lt_min (by positivity)
    (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity)))
  have hθ_b_pi4 : θ_b ≤ Real.pi / 4 := min_le_left _ _
  have hz₁_ev : ∀ᶠ ξ in atBot, ‖((u₁ ξ).2.1 : ℂ) + Complex.I * ((u₁ ξ).2.2 : ℂ) - z_eq‖ ≤ r ∧
      (u₁ ξ).1 < θ_b := by
    have ha := (hz₁.eventually (Metric.ball_mem_nhds z_eq hr)).and
      (hθ₁.eventually (Iio_mem_nhds hθ_b))
    exact ha.mono fun ξ h ↦ ⟨(Complex.dist_eq _ _ ▸ Metric.mem_ball.mp h.1).le, h.2⟩
  have hz₂_ev : ∀ᶠ ξ in atBot, ‖((u₂ ξ).2.1 : ℂ) + Complex.I * ((u₂ ξ).2.2 : ℂ) - z_eq‖ ≤ r ∧
      (u₂ ξ).1 < θ_b := by
    have ha := (hz₂.eventually (Metric.ball_mem_nhds z_eq hr)).and
      (hθ₂.eventually (Iio_mem_nhds hθ_b))
    exact ha.mono fun ξ h ↦ ⟨(Complex.dist_eq _ _ ▸ Metric.mem_ball.mp h.1).le, h.2⟩
  obtain ⟨M, hM⟩ := eventually_atBot.mp (hz₁_ev.and hz₂_ev)
  let θ_star : ℝ := min (θ_b / 2) (min ((u₁ M).1 / 2) ((u₂ M).1 / 2))
  have hθ_star : 0 < θ_star := lt_min (half_pos hθ_b)
    (lt_min (half_pos (hmem₁ M).1) (half_pos (hmem₂ M).1))
  have hθ_star_b : θ_star ≤ θ_b := (min_le_left _ _).trans (by linarith)
  have hu₁_cont := ((isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp hu₁)
  have hu₂_cont := ((isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp hu₂)
  obtain ⟨a₁, ha₁⟩ := eventually_atBot.mp ((eventually_le_atBot M).and
    (hθ₁.eventually (Iio_mem_nhds hθ_star)))
  obtain ⟨a₂, ha₂⟩ := eventually_atBot.mp ((eventually_le_atBot M).and
    (hθ₂.eventually (Iio_mem_nhds hθ_star)))
  have ha₁_M : a₁ ≤ M := (ha₁ a₁ le_rfl).1
  have ha₂_M : a₂ ≤ M := (ha₂ a₂ le_rfl).1
  obtain ⟨T₁, hT₁_Icc, hT₁_eq⟩ := intermediate_value_Icc ha₁_M
    (fun t _ ↦ (hu₁_cont t).continuousAt.continuousWithinAt.fst)
    ⟨(ha₁ a₁ le_rfl).2.le, (min_le_right _ _ |>.trans (min_le_left _ _)).trans
      (by linarith [(hmem₁ M).1])⟩
  obtain ⟨T₂, hT₂_Icc, hT₂_eq⟩ := intermediate_value_Icc ha₂_M
    (fun t _ ↦ (hu₂_cont t).continuousAt.continuousWithinAt.fst)
    ⟨(ha₂ a₂ le_rfl).2.le, (min_le_right _ _ |>.trans (min_le_right _ _)).trans
      (by linarith [(hmem₂ M).1])⟩
  let v₁ : ℝ → ℝ × ℝ × ℝ := translateSol T₁ u₁
  let v₂ : ℝ → ℝ × ℝ × ℝ := translateSol T₂ u₂
  have hv₁_sol := hu₁.translate T₁
  have hv₂_sol := hu₂.translate T₂
  have hv₁_c := (isCoherent2Sol_iff_components _ _ _ _ _ _ _ _).mp hv₁_sol
  have hv₂_c := (isCoherent2Sol_iff_components _ _ _ _ _ _ _ _).mp hv₂_sol
  let z₁ : ℝ → ℂ := fun ξ ↦ ((v₁ ξ).2.1 : ℂ) + Complex.I * ((v₁ ξ).2.2 : ℂ)
  let z₂ : ℝ → ℂ := fun ξ ↦ ((v₂ ξ).2.1 : ℂ) + Complex.I * ((v₂ ξ).2.2 : ℂ)
  have hv_bd : ∀ ξ ≤ 0, ‖z₁ ξ - z_eq‖ ≤ r ∧ ‖z₂ ξ - z_eq‖ ≤ r ∧
      (v₁ ξ).1 ∈ Set.Ioo 0 Real.pi ∧ (v₂ ξ).1 ∈ Set.Ioo 0 Real.pi ∧
      (v₁ ξ).1 ≤ θ_star ∧ (v₂ ξ).1 ≤ θ_star ∧
      z_eq.re / 2 ≤ (v₁ ξ).2.1 ∧ z_eq.re / 2 ≤ (v₂ ξ).2.1 := by
    intro ξ hξ
    have hm1 : ξ + T₁ ≤ M := by linarith [hT₁_Icc.2]
    have hm2 : ξ + T₂ ≤ M := by linarith [hT₂_Icc.2]
    have hp1 : ‖z₁ ξ - z_eq‖ ≤ r := by
      simpa [z₁, v₁, translateSol_apply] using (hM (ξ + T₁) hm1).1.1
    have hp2 : ‖z₂ ξ - z_eq‖ ≤ r := by
      simpa [z₂, v₂, translateSol_apply] using (hM (ξ + T₂) hm2).2.1
    have hr_le : r ≤ z_eq.re / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hre1 : z_eq.re / 2 ≤ (v₁ ξ).2.1 := by
      have hr1 := (Complex.abs_re_le_norm (z₁ ξ - z_eq)).trans hp1
      have hre_eq : (z₁ ξ - z_eq).re = (v₁ ξ).2.1 - z_eq.re := by simp [z₁]
      rw [hre_eq] at hr1; linarith [(abs_le.mp hr1).1]
    have hre2 : z_eq.re / 2 ≤ (v₂ ξ).2.1 := by
      have hr2 := (Complex.abs_re_le_norm (z₂ ξ - z_eq)).trans hp2
      have hre_eq : (z₂ ξ - z_eq).re = (v₂ ξ).2.1 - z_eq.re := by simp [z₂]
      rw [hre_eq] at hr2; linarith [(abs_le.mp hr2).1]
    have hmono1 : MonotoneOn (fun t ↦ (v₁ t).1) (Set.Iic 0) :=
      monotoneOn_of_deriv_nonneg (convex_Iic 0)
        (fun t _ ↦ (hv₁_c t).1.continuousAt.continuousWithinAt)
        (fun t _ ↦ (hv₁_c t).1.differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Iic, Set.mem_Iio] at ht; rw [(hv₁_c t).1.deriv]
          have hmem : (v₁ t).1 ∈ Set.Ioo 0 Real.pi := by
            simpa [v₁, translateSol_apply] using hmem₁ (t + T₁)
          have ht1 : t + T₁ ≤ M := by linarith [hT₁_Icc.2, ht]
          have hpt : ‖z₁ t - z_eq‖ ≤ r := by
            simpa [z₁, v₁, translateSol_apply] using (hM (t + T₁) ht1).1.1
          have hr_t := (Complex.abs_re_le_norm (z₁ t - z_eq)).trans hpt
          have hre_eq : (z₁ t - z_eq).re = (v₁ t).2.1 - z_eq.re := by simp [z₁]
          rw [hre_eq] at hr_t
          have hre_pos : 0 < (v₁ t).2.1 := by linarith [(abs_le.mp hr_t).1]
          exact mul_nonneg (Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2).le hre_pos.le
    have hmono2 : MonotoneOn (fun t ↦ (v₂ t).1) (Set.Iic 0) :=
      monotoneOn_of_deriv_nonneg (convex_Iic 0)
        (fun t _ ↦ (hv₂_c t).1.continuousAt.continuousWithinAt)
        (fun t _ ↦ (hv₂_c t).1.differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Iic, Set.mem_Iio] at ht; rw [(hv₂_c t).1.deriv]
          have hmem : (v₂ t).1 ∈ Set.Ioo 0 Real.pi := by
            simpa [v₂, translateSol_apply] using hmem₂ (t + T₂)
          have ht2 : t + T₂ ≤ M := by linarith [hT₂_Icc.2, ht]
          have hpt : ‖z₂ t - z_eq‖ ≤ r := by
            simpa [z₂, v₂, translateSol_apply] using (hM (t + T₂) ht2).2.1
          have hr_t := (Complex.abs_re_le_norm (z₂ t - z_eq)).trans hpt
          have hre_eq : (z₂ t - z_eq).re = (v₂ t).2.1 - z_eq.re := by simp [z₂]
          rw [hre_eq] at hr_t
          have hre_pos : 0 < (v₂ t).2.1 := by linarith [(abs_le.mp hr_t).1]
          exact mul_nonneg (Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2).le hre_pos.le
    have hv1_0 : (v₁ 0).1 = θ_star := by simp [v₁, translateSol_apply, hT₁_eq]
    have hv2_0 : (v₂ 0).1 = θ_star := by simp [v₂, translateSol_apply, hT₂_eq]
    exact ⟨hp1, hp2, by simpa [v₁, translateSol_apply] using hmem₁ (ξ + T₁),
      by simpa [v₂, translateSol_apply] using hmem₂ (ξ + T₂), hv1_0 ▸ hmono1 hξ le_rfl hξ,
      hv2_0 ▸ hmono2 hξ le_rfl hξ, hre1, hre2⟩
  let Δz : ℝ → ℂ := fun ξ ↦ z₁ ξ - z₂ ξ
  have hΔz_lim : Tendsto (fun ξ ↦ Complex.normSq (Δz ξ)) atBot (𝓝 0) := by
    have h1 : Tendsto z₁ atBot (𝓝 z_eq) :=
      (hz₁.comp (tendsto_atBot_add_const_right _ T₁ tendsto_id)).congr fun ξ ↦ by
        simp [z₁, v₁, translateSol_apply]
    have h2 : Tendsto z₂ atBot (𝓝 z_eq) :=
      (hz₂.comp (tendsto_atBot_add_const_right _ T₂ tendsto_id)).congr fun ξ ↦ by
        simp [z₂, v₂, translateSol_apply]
    have hd : Tendsto Δz atBot (𝓝 0) := by simpa [Δz] using h1.sub h2
    have hc : Continuous (fun w : ℂ ↦ Complex.normSq w) := by
      have : (fun w : ℂ ↦ Complex.normSq w) = fun w ↦ w.re ^ 2 + w.im ^ 2 :=
        funext fun w ↦ by simp [Complex.normSq_apply, sq]
      rw [this]; fun_prop
    exact ((hc.tendsto 0).comp hd).trans (by simp)
  have hΔθ_lim : Tendsto (fun ξ ↦ ((v₁ ξ).1 - (v₂ ξ).1) ^ 2) atBot (𝓝 0) := by
    have h1 : Tendsto (fun ξ ↦ (v₁ ξ).1) atBot (𝓝 0) :=
      (hθ₁.comp (tendsto_atBot_add_const_right _ T₁ tendsto_id)).congr fun ξ ↦ by
        simp [v₁, translateSol_apply]
    have h2 : Tendsto (fun ξ ↦ (v₂ ξ).1) atBot (𝓝 0) :=
      (hθ₂.comp (tendsto_atBot_add_const_right _ T₂ tendsto_id)).congr fun ξ ↦ by
        simp [v₂, translateSol_apply]
    have hd : Tendsto (fun ξ ↦ (v₁ ξ).1 - (v₂ ξ).1) atBot (𝓝 0) := by simpa using h1.sub h2
    simpa using hd.pow 2
  have hθ_crit : ∀ {τ₀ : ℝ}, τ₀ ≤ 0 → (v₁ τ₀).1 - (v₂ τ₀).1 ≠ 0 →
      ∃ ξ₁ ≤ 0, (v₁ ξ₁).1 - (v₂ ξ₁).1 ≠ 0 ∧
        Real.sin (v₁ ξ₁).1 * (v₁ ξ₁).2.1 - Real.sin (v₂ ξ₁).1 * (v₂ ξ₁).2.1 = 0 ∧
        ∀ t ≤ 0, ((v₁ t).1 - (v₂ t).1) ^ 2 ≤ ((v₁ ξ₁).1 - (v₂ ξ₁).1) ^ 2 := by
    intro τ₀ hτ₀_le hτ₀_ne
    have hth_cont : Continuous (fun t ↦ ((v₁ t).1 - (v₂ t).1) ^ 2) :=
      ((continuous_iff_continuousAt.mpr fun t ↦ (hv₁_c t).1.continuousAt).sub
        (continuous_iff_continuousAt.mpr fun t ↦ (hv₂_c t).1.continuousAt)).pow 2
    obtain ⟨ξ₁, hξ₁_le, hξ₁_pos, hξ₁_max⟩ := exists_isMaxOn_Iic_of_tendsto_zero
      hth_cont.continuousOn (fun t _ ↦ sq_nonneg _) hΔθ_lim
      ⟨τ₀, hτ₀_le, sq_pos_of_ne_zero hτ₀_ne⟩
    have hξ₁_lt0 : ξ₁ < 0 := lt_of_le_of_ne hξ₁_le fun heq ↦ by
      have hv0 : ((v₁ 0).1 - (v₂ 0).1) ^ 2 = 0 := by
        simp [v₁, v₂, translateSol_apply, hT₁_eq, hT₂_eq]
      linarith [heq ▸ hξ₁_pos]
    have hloc_max : IsLocalMax (fun t ↦ ((v₁ t).1 - (v₂ t).1) ^ 2) ξ₁ :=
      Eventually.mono (Iio_mem_nhds hξ₁_lt0) fun t (ht : t < 0) ↦ hξ₁_max t ht.le
    have hd_zero := hloc_max.deriv_eq_zero
    have hd_at : HasDerivAt (fun t ↦ ((v₁ t).1 - (v₂ t).1) ^ 2)
        (2 * ((v₁ ξ₁).1 - (v₂ ξ₁).1) *
          (Real.sin (v₁ ξ₁).1 * (v₁ ξ₁).2.1 - Real.sin (v₂ ξ₁).1 * (v₂ ξ₁).2.1)) ξ₁ := by
      refine (((hv₁_c ξ₁).1.sub (hv₂_c ξ₁).1).pow 2).congr_deriv ?_
      dsimp only [Pi.sub_apply]; ring
    rw [hd_at.deriv] at hd_zero
    have hθ_ne : (v₁ ξ₁).1 - (v₂ ξ₁).1 ≠ 0 := fun h ↦ by
      rw [h, zero_pow two_ne_zero] at hξ₁_pos; exact hξ₁_pos.false
    have hderiv_zero : Real.sin (v₁ ξ₁).1 * (v₁ ξ₁).2.1 -
        Real.sin (v₂ ξ₁).1 * (v₂ ξ₁).2.1 = 0 :=
      (mul_eq_zero.mp hd_zero).resolve_left (mul_ne_zero two_ne_zero hθ_ne)
    exact ⟨ξ₁, hξ₁_le, hθ_ne, hderiv_zero, hξ₁_max⟩
  have hΔz_cont : Continuous Δz :=
    ((Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hv₁_c t).2.1.continuousAt)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_iff_continuousAt.mpr fun t ↦ (hv₁_c t).2.2.continuousAt)))).sub
    ((Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hv₂_c t).2.1.continuousAt)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_iff_continuousAt.mpr fun t ↦ (hv₂_c t).2.2.continuousAt))))
  have hΔz_zero : ∀ ξ ≤ 0, Δz ξ = 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨ξ₀, hξ₀_le, hξ₀_ne⟩ := hnot
    have hns_cont : Continuous (fun ξ ↦ Complex.normSq (Δz ξ)) := by
      have : (fun ξ ↦ Complex.normSq (Δz ξ)) = fun ξ ↦ (Δz ξ).re ^ 2 + (Δz ξ).im ^ 2 :=
        funext fun ξ ↦ by simp [Complex.normSq_apply, sq]
      rw [this]; exact ((Complex.continuous_re.comp hΔz_cont).pow 2).add
        ((Complex.continuous_im.comp hΔz_cont).pow 2)
    obtain ⟨ξ₂, hξ₂_le, hξ₂_pos, hξ₂_max⟩ := exists_isMaxOn_Iic_of_tendsto_zero
      hns_cont.continuousOn (fun ξ _ ↦ Complex.normSq_nonneg _) hΔz_lim
      ⟨ξ₀, hξ₀_le, Complex.normSq_pos.mpr hξ₀_ne⟩
    let S : ℝ := ‖Δz ξ₂‖
    have hS_pos : 0 < S := norm_pos_iff.mpr (Complex.normSq_pos.mp hξ₂_pos)
    have hΔz_le_S : ∀ ξ ≤ 0, ‖Δz ξ‖ ≤ S := fun ξ hξ ↦ by
      have hsq := hξ₂_max ξ hξ
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq
      exact (sq_le_sq₀ (norm_nonneg _) hS_pos.le).mp hsq
    have hΔθ_le : ∀ ξ ≤ 0, |(v₁ ξ).1 - (v₂ ξ).1| ≤ (4 / z_eq.re) * θ_star * S := fun ξ hξ ↦ by
      by_cases hth : ∃ τ ≤ 0, (v₁ τ).1 - (v₂ τ).1 ≠ 0
      · obtain ⟨τ₀, hτ₀_le, hτ₀_ne⟩ := hth
        obtain ⟨ξ₁, hξ₁_le, _, hderiv_zero, hξ₁_max⟩ := hθ_crit hτ₀_le hτ₀_ne
        have hbd₁ := hv_bd ξ₁ hξ₁_le
        have hsin_diff : (1 / 2 : ℝ) * |(v₁ ξ₁).1 - (v₂ ξ₁).1| ≤
            |Real.sin (v₁ ξ₁).1 - Real.sin (v₂ ξ₁).1| :=
          half_abs_sub_le_abs_sin_sub (hbd₁.2.2.1.1).le
            ((hbd₁.2.2.2.2.1.trans (hθ_star_b.trans hθ_b_pi4)).trans (by linarith [Real.pi_pos]))
            (hbd₁.2.2.2.1.1).le
            ((hbd₁.2.2.2.2.2.1.trans (hθ_star_b.trans hθ_b_pi4)).trans (by linarith [Real.pi_pos]))
        have hid : (Real.sin (v₁ ξ₁).1 - Real.sin (v₂ ξ₁).1) * (v₁ ξ₁).2.1 =
            Real.sin (v₂ ξ₁).1 * ((v₂ ξ₁).2.1 - (v₁ ξ₁).2.1) := by linarith
        have hlhs : (z_eq.re / 4) * |(v₁ ξ₁).1 - (v₂ ξ₁).1| ≤
            |(Real.sin (v₁ ξ₁).1 - Real.sin (v₂ ξ₁).1) * (v₁ ξ₁).2.1| := by
          have hp1_ge : z_eq.re / 2 ≤ (v₁ ξ₁).2.1 := hbd₁.2.2.2.2.2.2.1
          have hp1_pos : 0 < (v₁ ξ₁).2.1 := by linarith
          calc (z_eq.re / 4) * |(v₁ ξ₁).1 - (v₂ ξ₁).1|
              = (1 / 2 * |(v₁ ξ₁).1 - (v₂ ξ₁).1|) * (z_eq.re / 2) := by ring
            _ ≤ |Real.sin (v₁ ξ₁).1 - Real.sin (v₂ ξ₁).1| * (v₁ ξ₁).2.1 :=
                mul_le_mul hsin_diff hp1_ge (by positivity) (abs_nonneg _)
            _ = |(Real.sin (v₁ ξ₁).1 - Real.sin (v₂ ξ₁).1) * (v₁ ξ₁).2.1| := by
                rw [abs_mul, abs_of_pos hp1_pos]
        have hrhs : |Real.sin (v₂ ξ₁).1 * ((v₂ ξ₁).2.1 - (v₁ ξ₁).2.1)| ≤ θ_star * S := by
          rw [abs_mul]
          have hsin2 : |Real.sin (v₂ ξ₁).1| ≤ θ_star := by
            have hle_abs := Real.abs_sin_le_abs (x := (v₂ ξ₁).1)
            rw [abs_of_pos hbd₁.2.2.2.1.1] at hle_abs
            exact hle_abs.trans hbd₁.2.2.2.2.2.1
          have hdp : |(v₂ ξ₁).2.1 - (v₁ ξ₁).2.1| ≤ S := by
            have := (Complex.abs_re_le_norm (Δz ξ₁)).trans (hΔz_le_S ξ₁ hξ₁_le)
            simpa [Δz, z₁, z₂, abs_sub_comm] using this
          exact mul_le_mul hsin2 hdp (abs_nonneg _) hθ_star.le
        rw [hid] at hlhs
        have hξ₁_bound : |(v₁ ξ₁).1 - (v₂ ξ₁).1| ≤ (4 / z_eq.re) * θ_star * S := by
          rw [show (4 / z_eq.re) * θ_star * S = (θ_star * S) / (z_eq.re / 4) by
            field_simp [hz_re.ne']]
          exact (le_div_iff₀ (by positivity)).mpr (by linarith)
        have hξ_sq : |(v₁ ξ).1 - (v₂ ξ).1| ^ 2 ≤ |(v₁ ξ₁).1 - (v₂ ξ₁).1| ^ 2 := by
          rw [sq_abs, sq_abs]; exact hξ₁_max ξ hξ
        exact ((sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hξ_sq).trans hξ₁_bound
      · push Not at hth; rw [hth ξ hξ, abs_zero]; positivity
    have hbd₂ := hv_bd ξ₂ hξ₂_le
    have hz₁_d : HasDerivAt z₁
        ((chartA (v₁ ξ₂).1 : ℂ) * z₁ ξ₂ ^ 2 + chartB α s * z₁ ξ₂ +
          chartC α β ccp h μ Ω (v₁ ξ₂).1) ξ₂ :=
      hasDerivAt_z_chart hv₁_sol ξ₂
    have hz₂_d : HasDerivAt z₂
        ((chartA (v₂ ξ₂).1 : ℂ) * z₂ ξ₂ ^ 2 + chartB α s * z₂ ξ₂ +
          chartC α β ccp h μ Ω (v₂ ξ₂).1) ξ₂ :=
      hasDerivAt_z_chart hv₂_sol ξ₂
    have hΔz_d := hz₁_d.sub hz₂_d
    let R_err : ℂ :=
      ((1 - Real.cos (v₁ ξ₂).1 : ℝ) : ℂ) * (z₁ ξ₂ + z₂ ξ₂) * Δz ξ₂ +
      ((Real.cos (v₂ ξ₂).1 - Real.cos (v₁ ξ₂).1 : ℝ) : ℂ) * z₂ ξ₂ ^ 2 +
      (chartC α β ccp h μ Ω (v₁ ξ₂).1 - chartC α β ccp h μ Ω (v₂ ξ₂).1)
    have hsplit : ((chartA (v₁ ξ₂).1 : ℂ) * z₁ ξ₂ ^ 2 + chartB α s * z₁ ξ₂ +
          chartC α β ccp h μ Ω (v₁ ξ₂).1) -
        ((chartA (v₂ ξ₂).1 : ℂ) * z₂ ξ₂ ^ 2 + chartB α s * z₂ ξ₂ +
          chartC α β ccp h μ Ω (v₂ ξ₂).1) =
        (((-2 : ℂ) * z_eq + chartB α s) - (z₁ ξ₂ - z_eq) - (z₂ ξ₂ - z_eq)) * Δz ξ₂ + R_err := by
      simp only [chartA_apply, Complex.ofReal_neg, R_err, Δz]
      push_cast; ring
    have hns_d : HasDerivAt (fun t ↦ Complex.normSq (Δz t))
        (2 * (star (Δz ξ₂) * ((((-2 : ℂ) * z_eq + chartB α s) - (z₁ ξ₂ - z_eq) -
          (z₂ ξ₂ - z_eq)) * Δz ξ₂ + R_err)).re) ξ₂ :=
      (hasDerivAt_normSq hΔz_d).congr_deriv (by
        dsimp only [Pi.sub_apply]
        rw [← show Δz ξ₂ = z₁ ξ₂ - z₂ ξ₂ from rfl, hsplit])
    have hslope_nn : 0 ≤ 2 * (star (Δz ξ₂) * ((((-2 : ℂ) * z_eq + chartB α s) -
        (z₁ ξ₂ - z_eq) - (z₂ ξ₂ - z_eq)) * Δz ξ₂ + R_err)).re := by
      have h_lt := ((hasDerivAt_iff_tendsto_slope.mp hns_d).mono_left
        (nhdsWithin_mono ξ₂ (s := Set.Iio ξ₂) fun _ ht ↦ ne_of_lt ht))
      refine ge_of_tendsto h_lt (eventually_nhdsWithin_of_forall fun t (ht : t < ξ₂) ↦ ?_)
      have h1 : Complex.normSq (Δz t) - Complex.normSq (Δz ξ₂) ≤ 0 :=
        sub_nonpos.mpr (hξ₂_max t (ht.le.trans hξ₂_le))
      have h2 : t - ξ₂ < 0 := sub_neg.mpr ht
      rw [slope_def_field]
      exact div_nonneg_of_nonpos h1 h2.le
    have hmain_re : (star (Δz ξ₂) * ((-2 : ℂ) * z_eq + chartB α s) * Δz ξ₂).re =
        -c_neg * S ^ 2 := by
      have hS2 : S ^ 2 = (Δz ξ₂).re ^ 2 + (Δz ξ₂).im ^ 2 := by
        dsimp [S]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hS2]
      dsimp only [c_neg]
      simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    have hr_half : r ≤ 1 / 2 := min_le_left _ _
    have hz₁_M : ‖z₁ ξ₂‖ ≤ M_z := by
      have h1 : ‖(z₁ ξ₂ - z_eq) + z_eq‖ ≤ ‖z₁ ξ₂ - z_eq‖ + ‖z_eq‖ := norm_add_le _ _
      rw [sub_add_cancel] at h1
      dsimp [M_z]; linarith [hbd₂.1, hr_half]
    have hz₂_M : ‖z₂ ξ₂‖ ≤ M_z := by
      have h1 : ‖(z₂ ξ₂ - z_eq) + z_eq‖ ≤ ‖z₂ ξ₂ - z_eq‖ + ‖z_eq‖ := norm_add_le _ _
      rw [sub_add_cancel] at h1
      dsimp [M_z]; linarith [hbd₂.2.1, hr_half]
    have h1cos : |1 - Real.cos (v₁ ξ₂).1| ≤ θ_star := by
      have h := Real.abs_cos_sub_cos_le 0 (v₁ ξ₂).1
      rw [Real.cos_zero, zero_sub, abs_neg, abs_of_pos hbd₂.2.2.1.1] at h
      exact h.trans hbd₂.2.2.2.2.1
    have hcos_diff : |Real.cos (v₂ ξ₂).1 - Real.cos (v₁ ξ₂).1| ≤
        θ_star * |(v₁ ξ₂).1 - (v₂ ξ₂).1| := by
      rw [abs_sub_comm]
      exact abs_cos_sub_cos_le_of_nonneg_le hbd₂.2.2.1.1.le hbd₂.2.2.2.2.1
        hbd₂.2.2.2.1.1.le hbd₂.2.2.2.2.2.1
    have hden_ge : ∀ θ : ℝ, c_lo ≤ 1 + ccp * Real.cos θ := fun θ ↦ by
      have h1 : |ccp * Real.cos θ| ≤ |ccp| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
      dsimp [c_lo]; linarith [(abs_le.mp h1).1]
    have hC_diff := chartC_sub_norm_le (α := α) (β := β) (ccp := ccp) (h := h) (μ := μ) (Ω := Ω)
      hc_lo (hden_ge (v₁ ξ₂).1) (hden_ge (v₂ ξ₂).1)
    have hR_norm : ‖R_err‖ ≤ 2 * M_z * θ_star * S +
        C_err * θ_star * |(v₁ ξ₂).1 - (v₂ ξ₂).1| := by
      have ht1 : ‖((1 - Real.cos (v₁ ξ₂).1 : ℝ) : ℂ) * (z₁ ξ₂ + z₂ ξ₂) * Δz ξ₂‖ ≤
          2 * M_z * θ_star * S := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hzsum : ‖z₁ ξ₂ + z₂ ξ₂‖ ≤ 2 * M_z :=
          (norm_add_le _ _).trans (by linarith)
        calc |1 - Real.cos (v₁ ξ₂).1| * ‖z₁ ξ₂ + z₂ ξ₂‖ * S
            ≤ θ_star * (2 * M_z) * S := by gcongr
          _ = _ := by ring
      have ht2 : ‖((Real.cos (v₂ ξ₂).1 - Real.cos (v₁ ξ₂).1 : ℝ) : ℂ) * z₂ ξ₂ ^ 2‖ ≤
          M_z ^ 2 * θ_star * |(v₁ ξ₂).1 - (v₂ ξ₂).1| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        calc |Real.cos (v₂ ξ₂).1 - Real.cos (v₁ ξ₂).1| * ‖z₂ ξ₂‖ ^ 2
            ≤ (θ_star * |(v₁ ξ₂).1 - (v₂ ξ₂).1|) * M_z ^ 2 := by gcongr
          _ = _ := by ring
      have ht3 := hC_diff.trans (mul_le_mul_of_nonneg_left hcos_diff (by positivity))
      dsimp only [R_err]
      have ha1 := (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)
      have hcerr : M_z ^ 2 + (|μ| + |β * ccp| / c_lo ^ 2) ≤ C_err := by
        dsimp [C_err]; linarith [sq_nonneg M_z]
      have hmul := mul_le_mul_of_nonneg_right hcerr
        (mul_nonneg hθ_star.le (abs_nonneg ((v₁ ξ₂).1 - (v₂ ξ₂).1)))
      linarith [show M_z ^ 2 * θ_star * |(v₁ ξ₂).1 - (v₂ ξ₂).1| +
          (|μ| + |β * ccp| / c_lo ^ 2) * (θ_star * |(v₁ ξ₂).1 - (v₂ ξ₂).1|) =
          (M_z ^ 2 + (|μ| + |β * ccp| / c_lo ^ 2)) * (θ_star * |(v₁ ξ₂).1 - (v₂ ξ₂).1|) by ring,
        show C_err * θ_star * |(v₁ ξ₂).1 - (v₂ ξ₂).1| =
          C_err * (θ_star * |(v₁ ξ₂).1 - (v₂ ξ₂).1|) by ring]
    have hR_sq : ‖R_err‖ ≤ (2 * M_z * θ_star + C_err * (4 / z_eq.re) * θ_star ^ 2) * S := by
      refine hR_norm.trans ?_
      have h1 := mul_le_mul_of_nonneg_left (hΔθ_le ξ₂ hξ₂_le) (mul_nonneg hC_err hθ_star.le)
      linarith [show C_err * θ_star * (4 / z_eq.re * θ_star * S) =
        C_err * (4 / z_eq.re) * θ_star ^ 2 * S by ring,
        show (2 * M_z * θ_star + C_err * (4 / z_eq.re) * θ_star ^ 2) * S =
          2 * M_z * θ_star * S + C_err * (4 / z_eq.re) * θ_star ^ 2 * S by ring]
    have hr_c : 2 * r ≤ c_neg / 8 := by
      have h1 : r ≤ c_neg / 16 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    obtain ⟨hθ_c1, hθ_c2⟩ := eqconn_theta_bounds hc_neg hz_re (by dsimp [M_z]; positivity)
      hC_err hθ_star (hθ_star_b.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hθ_star_b.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hSn : ‖Δz ξ₂‖ = S := rfl
    exact eqconn_contradiction hc_neg hS_pos hSn hmain_re hr_c hbd₂.1 hbd₂.2.1 hR_sq hθ_c1 hθ_c2
      hslope_nn
  have hΔθ0 : ∀ ξ ≤ 0, (v₁ ξ).1 = (v₂ ξ).1 := fun ξ hξ ↦ by
    by_contra hne
    obtain ⟨ξ₁, hξ₁_le, hθ_ne, hderiv_zero, _⟩ := hθ_crit hξ (sub_ne_zero.mpr hne)
    have hz0 := hΔz_zero ξ₁ hξ₁_le
    have hp_eq : (v₁ ξ₁).2.1 = (v₂ ξ₁).2.1 := by
      have hre := congrArg Complex.re hz0
      simpa [Δz, z₁, z₂, sub_eq_zero] using hre
    rw [hp_eq, ← sub_mul] at hderiv_zero
    have hbd₁ := hv_bd ξ₁ hξ₁_le
    have hp_pos : (v₂ ξ₁).2.1 ≠ 0 := by linarith [hbd₁.2.2.2.2.2.2.2]
    have hsin_eq : Real.sin (v₁ ξ₁).1 = Real.sin (v₂ ξ₁).1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hderiv_zero).resolve_right hp_pos)
    have hsin_inj := Real.strictMonoOn_sin.injOn
    have hv1_pi2 : (v₁ ξ₁).1 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hbd₁.2.2.1.1], hbd₁.2.2.2.2.1.trans (hθ_star_b.trans (hθ_b_pi4.trans
        (by linarith [Real.pi_pos])))⟩
    have hv2_pi2 : (v₂ ξ₁).1 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hbd₁.2.2.2.1.1], hbd₁.2.2.2.2.2.1.trans (hθ_star_b.trans (hθ_b_pi4.trans
        (by linarith [Real.pi_pos])))⟩
    exact hθ_ne (sub_eq_zero.mpr (hsin_inj hv1_pi2 hv2_pi2 hsin_eq))
  have hv_eq0 : v₁ 0 = v₂ 0 := by
    have hz0 := hΔz_zero 0 le_rfl
    have hre := congrArg Complex.re hz0
    have him := congrArg Complex.im hz0
    simp only [Δz, z₁, z₂, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.add_im,
      Complex.mul_im, zero_mul, sub_zero, add_zero, one_mul, zero_add] at hre him
    ext
    · exact hΔθ0 0 le_rfl
    · exact sub_eq_zero.mp hre
    · exact sub_eq_zero.mp him
  have hv_eq : v₁ = v₂ := eq_of_isCoherent2Sol_eq_at hccp hv₁_sol hv₂_sol hv_eq0
  refine ⟨T₁ - T₂, ?_⟩
  funext ξ
  have h := congrFun hv_eq (ξ - T₂)
  simpa [v₁, v₂, translateSol_apply, show ξ - T₂ + T₁ = ξ + (T₁ - T₂) by ring,
    show ξ - T₂ + T₂ = ξ by ring] using h.symm

/-- Proposition 2 (`prop:equilibriumconnection`) uniqueness up to translation: for any parameters
with $c_p \in (-1, 1)$, $\alpha > 0$, $\mathrm{Im}\,\gamma^0 \neq 0$, and positive transverse
eigenvalue at the selected saddle (`z0Minus` when $\Omega > \beta^+ / \alpha - s^2 / 2$ with
$\mathrm{Re}\,z^0_+ < 0 < \mathrm{Re}\,z^0_-$, or `z0Plus` when $\Omega < \beta^+ / \alpha -
s^2 / 2$ or $\Omega = \beta^+ / \alpha - s^2 / 2$ with $\Omega < h - \mu +
\frac{s^2}{4}(\alpha^2 - 1)$ and $\mathrm{Re}\,z^0_- < 0 < \mathrm{Re}\,z^0_+$), any two
solutions in $\{\theta \in (0, \pi)\}$ converging to $\{\theta = 0\}$ as $\xi \to -\infty$ differ
by a spatial translation. -/
theorem prop_equilibriumconnection_unique {α β ccp h μ s Ω : ℝ}
    (hα : 0 < α) (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1)
    {u₁ u₂ : ℝ → ℝ × ℝ × ℝ}
    (hu₁ : IsCoherent2Sol α β ccp h μ s Ω u₁) (hu₂ : IsCoherent2Sol α β ccp h μ s Ω u₂)
    (hmem₁ : ∀ ξ, (u₁ ξ).1 ∈ Set.Ioo 0 Real.pi) (hmem₂ : ∀ ξ, (u₂ ξ).1 ∈ Set.Ioo 0 Real.pi)
    (hθ₁ : Tendsto (fun ξ ↦ (u₁ ξ).1) atBot (𝓝 0))
    (hθ₂ : Tendsto (fun ξ ↦ (u₂ ξ).1) atBot (𝓝 0))
    (hreg : (betaPlus β ccp / α - s ^ 2 / 2 < Ω ∧
        (z0Plus α β ccp h μ s Ω).re < 0 ∧ 0 < (z0Minus α β ccp h μ s Ω).re) ∨
      ((Ω < betaPlus β ccp / α - s ^ 2 / 2 ∨
          (Ω = betaPlus β ccp / α - s ^ 2 / 2 ∧ Ω < h - μ + s ^ 2 / 4 * (α ^ 2 - 1))) ∧
        (z0Minus α β ccp h μ s Ω).re < 0 ∧ 0 < (z0Plus α β ccp h μ s Ω).re)) :
    ∃ ξ₀ : ℝ, u₂ = translateSol ξ₀ u₁ := by
  rcases hreg with ⟨hΩ, hzp_re, hzm_re⟩ | ⟨hΩ, hzm_re, hzp_re⟩
  · have h1 := prop_equilibrium_selection_atBot_gt hα hccp hΩ hzp_re hu₁ hmem₁ hθ₁
    have h2 := prop_equilibrium_selection_atBot_gt hα hccp hΩ hzp_re hu₂ hmem₂ hθ₂
    have hz_rt : (-1 : ℂ) * z0Minus α β ccp h μ s Ω ^ 2 +
        chartB α s * z0Minus α β ccp h μ s Ω + chartC α β ccp h μ Ω 0 = 0 := by
      have h0 := (fiberRiccati_equilibria_iff (α := α) (β := β) (ccp := ccp) (h := h) (μ := μ)
        (s := s) (Ω := Ω) (θ := 0) (by simp [chartA_apply]) (z0Minus α β ccp h μ s Ω)).mpr
        (Or.inr (chartEquilMinus_zero α β ccp h μ s Ω).symm)
      simpa [chartA_apply, Real.cos_zero] using h0
    have hlin : ((-2 : ℂ) * z0Minus α β ccp h μ s Ω + chartB α s).re < 0 := by
      have hid : (-2 : ℂ) * z0Minus α β ccp h μ s Ω + chartB α s =
          -(Complex.I * gamma0 α β ccp h μ s Ω) := by
        rw [z0Minus_apply]; ring
      rw [hid, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_sub, neg_neg]
      exact (gamma0_im_neg_iff hα).mpr hΩ
    exact equilibriumconnection_unique_of_eq hccp hz_rt hzm_re hlin hu₁ hu₂ hmem₁ hmem₂
      h1.1 h2.1 hθ₁ hθ₂
  · have h1 := prop_equilibrium_selection_atBot_lt hα hccp hΩ hzm_re hu₁ hmem₁ hθ₁
    have h2 := prop_equilibrium_selection_atBot_lt hα hccp hΩ hzm_re hu₂ hmem₂ hθ₂
    have hz_rt : (-1 : ℂ) * z0Plus α β ccp h μ s Ω ^ 2 +
        chartB α s * z0Plus α β ccp h μ s Ω + chartC α β ccp h μ Ω 0 = 0 := by
      have h0 := (fiberRiccati_equilibria_iff (α := α) (β := β) (ccp := ccp) (h := h) (μ := μ)
        (s := s) (Ω := Ω) (θ := 0) (by simp [chartA_apply]) (z0Plus α β ccp h μ s Ω)).mpr
        (Or.inl (chartEquilPlus_zero α β ccp h μ s Ω).symm)
      simpa [chartA_apply, Real.cos_zero] using h0
    have hlin : ((-2 : ℂ) * z0Plus α β ccp h μ s Ω + chartB α s).re < 0 := by
      have hid : (-2 : ℂ) * z0Plus α β ccp h μ s Ω + chartB α s =
          Complex.I * gamma0 α β ccp h μ s Ω := by
        rw [z0Plus_apply]; ring
      rw [hid, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, neg_lt_zero]
      exact (gamma0_im_pos_iff hα).mpr hΩ
    exact equilibriumconnection_unique_of_eq hccp hz_rt hzp_re hlin hu₁ hu₂ hmem₁ hmem₂
      h1.1 h2.1 hθ₁ hθ₂

end Papers.arxiv_1907_07470

end

