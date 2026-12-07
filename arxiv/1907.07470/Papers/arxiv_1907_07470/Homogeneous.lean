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

public import Papers.arxiv_1907_07470.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Homogeneous Domain Walls, ODE Classification, Asymptotic Equilibria, and Stability Curves

This module formalizes the complete ODE classification and spectral-regime analysis of homogeneous
domain walls ($q \equiv 0$) for `arXiv:1907.07470v2`, proved directly from the desingularized
blow-up ODE under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_07470.homDWProfile_neg_one_isLeftDomainWall`, `s0Param_bijOn_Ici`,
  `s0Param_surjOn_Ici`: left-connecting explicit arctangent profile via spatial reflection and
  bijectivity/surjectivity of the homogeneous velocity map $h \mapsto s_0(\alpha, \beta, h, \mu)$
  from $[\beta / \alpha, \infty)$ onto $[0, \infty)$.
* `Papers.arxiv_1907_07470.homDW_ccp_eq_zero_of_beta_ne_zero`,
  `isRightDomainWall_and_hom_ccp_zero_iff`, `isLeftDomainWall_and_hom_ccp_zero_iff`,
  `isHomogeneousDomainWall_ccp_zero_iff`, `isHomogeneousDomainWall_iff_of_beta_ne_zero`: complete
  ODE classification proving that homogeneous domain walls require $c_p = 0$ whenever $\beta \neq
  0$, force $\mu < 0$ and $(s, \Omega) = (\pm s_0, \Omega_0)$, and coincide up to spatial
  translation with `homDWProfile μ (±1)`.
* `Papers.arxiv_1907_07470.gamma0_s0Param`, `gammaPi_s0Param`, `Z0Minus_s0Param`,
  `ZPiMinus_s0Param`, `codim0_iff_s0Param`, `center_iff_s0Param`, `codim2_iff_s0Param`: unified
  asymptotic states $E^0, E^\pi$, spatial eigenvalues, and codimension-0 / center / codimension-2
  parameter equivalences.
* `Papers.arxiv_1907_07470.stabilityCurvePlus`, `stabilityCurveMinus`,
  `stabilityCurvePlus_eq_stabilityCurveMinus_iff`, `beta_div_alpha_sub_mu_lt_hUpperThreshold`,
  `stabilityCurveMinus_hUpperThreshold_ne_zero`: PDE essential-spectrum stability curves
  $\Gamma^\pm$, their intersection point, and strict separation of $h^\ast$ from the
  destabilization threshold $\beta / \alpha - \mu$.

## Source correspondence

* `main.tex`, Section 3.1 (`sec:homogeneous DW`, `eq:atan`,
  `eq:moving wall`, `eq:initialspeedfrequenzy`, `eq:eigenvalues`, lines 560–600) and Section 3.2
  opening & `rem:stab` (lines 601–630, 643).

## Source notes

None.
-/

public section

namespace Papers.arxiv_1907_07470

open Filter Topology

/-! ### 1. Symmetries, Left-Moving Explicit Profile, and Velocity Surjectivity -/

/-- Spatial translation preserves right-connecting domain walls. -/
theorem IsRightDomainWall.translate {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hu : IsRightDomainWall α β ccp h μ s Ω u) (ξ₀ : ℝ) :
    IsRightDomainWall α β ccp h μ s Ω (translateSol ξ₀ u) := by
  rw [isRightDomainWall_iff] at hu ⊢
  simp only [translateSol_apply]
  obtain ⟨hsol, hmem, hbot, htop⟩ := hu
  exact ⟨hsol.translate ξ₀, fun ξ ↦ hmem (ξ + ξ₀),
    (hbot.comp (tendsto_atBot_add_const_right atBot ξ₀ tendsto_id)).congr fun _ ↦ rfl,
    (htop.comp (tendsto_atTop_add_const_right atTop ξ₀ tendsto_id)).congr fun _ ↦ rfl⟩

/-- Spatial translation preserves left-connecting domain walls. -/
theorem IsLeftDomainWall.translate {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hu : IsLeftDomainWall α β ccp h μ s Ω u) (ξ₀ : ℝ) :
    IsLeftDomainWall α β ccp h μ s Ω (translateSol ξ₀ u) := by
  rw [isLeftDomainWall_iff] at hu ⊢
  simp only [translateSol_apply]
  obtain ⟨hsol, hmem, hbot, htop⟩ := hu
  exact ⟨hsol.translate ξ₀, fun ξ ↦ hmem (ξ + ξ₀),
    (hbot.comp (tendsto_atBot_add_const_right atBot ξ₀ tendsto_id)).congr fun _ ↦ rfl,
    (htop.comp (tendsto_atTop_add_const_right atTop ξ₀ tendsto_id)).congr fun _ ↦ rfl⟩

/-- Spatial translation preserves domain walls. -/
theorem IsDomainWall.translate {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hu : IsDomainWall α β ccp h μ s Ω u) (ξ₀ : ℝ) :
    IsDomainWall α β ccp h μ s Ω (translateSol ξ₀ u) := by
  rw [isDomainWall_iff] at hu ⊢
  exact hu.imp (fun h ↦ h.translate ξ₀) (fun h ↦ h.translate ξ₀)

/-- Spatial translation preserves homogeneous domain walls. -/
theorem IsHomogeneousDomainWall.translate {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hu : IsHomogeneousDomainWall α β ccp h μ s Ω u) (ξ₀ : ℝ) :
    IsHomogeneousDomainWall α β ccp h μ s Ω (translateSol ξ₀ u) := by
  rw [isHomogeneousDomainWall_iff] at hu ⊢
  simp only [translateSol_apply]
  exact ⟨hu.1.translate ξ₀, fun ξ ↦ hu.2 (ξ + ξ₀)⟩

/-- Right-connecting and left-connecting domain walls are mutually exclusive. -/
theorem IsRightDomainWall.not_isLeftDomainWall {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hr : IsRightDomainWall α β ccp h μ s Ω u) :
    ¬IsLeftDomainWall α β ccp h μ s Ω u := by
  rw [isRightDomainWall_iff] at hr
  rw [isLeftDomainWall_iff]
  rintro ⟨_, _, hbot_pi, _⟩
  exact Real.pi_ne_zero (tendsto_nhds_unique hbot_pi hr.2.2.1)

/-- Spatial reflection flips the orientation sign $\sigma \mapsto -\sigma$ of `homDWProfile`. -/
@[simp] theorem spatialReflectSol_homDWProfile (μ σ : ℝ) :
    spatialReflectSol (homDWProfile μ σ) = homDWProfile μ (-σ) := by
  funext ξ
  simp only [spatialReflectSol_apply, homDWProfile_apply, neg_zero]
  refine Prod.ext ?_ (Prod.ext (by ring) rfl)
  rw [show σ * Real.sqrt (-μ) * -ξ = -σ * Real.sqrt (-μ) * ξ by ring]

/-- Spatial reflection maps homogeneous domain walls at speed $s$ bijectively to homogeneous
domain walls at speed $-s$. -/
theorem isHomogeneousDomainWall_spatialReflectSol_iff (α β ccp h μ s Ω : ℝ)
    (u : ℝ → ℝ × ℝ × ℝ) :
    IsHomogeneousDomainWall α β ccp h μ (-s) Ω (spatialReflectSol u) ↔
      IsHomogeneousDomainWall α β ccp h μ s Ω u := by
  have hd : IsDomainWall α β ccp h μ (-s) Ω (spatialReflectSol u) ↔
      IsDomainWall α β ccp h μ s Ω u := by
    rw [isDomainWall_iff, isDomainWall_iff, isLeftDomainWall_spatialReflectSol_iff]
    have hr := (isLeftDomainWall_spatialReflectSol_iff α β ccp h μ (-s) Ω
      (spatialReflectSol u)).symm
    rw [neg_neg, spatialReflectSol_involutive] at hr
    rw [hr, or_comm]
  rw [isHomogeneousDomainWall_iff, isHomogeneousDomainWall_iff, hd]
  refine and_congr_right fun _ ↦ ?_
  simp only [spatialReflectSol_apply, neg_eq_zero]
  exact ⟨fun h ξ ↦ by simpa using h (-ξ), fun h ξ ↦ h (-ξ)⟩

/-- For $\mu < 0$ and $c_p = 0$, the explicit profile `homDWProfile μ (-1)` is a homogeneous
left-connecting domain wall at speed `-s0Param α β h μ` and frequency `omega0Param α β h`. -/
theorem homDWProfile_neg_one_isLeftDomainWall {α β h μ : ℝ} (hμ : μ < 0) :
    IsLeftDomainWall α β 0 h μ (-s0Param α β h μ) (omega0Param α β h) (homDWProfile μ (-1)) ∧
      IsHomogeneousDomainWall α β 0 h μ (-s0Param α β h μ) (omega0Param α β h)
        (homDWProfile μ (-1)) := by
  obtain ⟨hr, _⟩ := homDWProfile_one_isRightDomainWall (α := α) (β := β) (h := h) hμ
  have hl : IsLeftDomainWall α β 0 h μ (-s0Param α β h μ) (omega0Param α β h)
      (spatialReflectSol (homDWProfile μ 1)) :=
    (isLeftDomainWall_spatialReflectSol_iff α β 0 h μ (s0Param α β h μ) (omega0Param α β h)
      (homDWProfile μ 1)).mpr hr
  rw [spatialReflectSol_homDWProfile] at hl
  exact ⟨hl, (isHomogeneousDomainWall_iff _ _ _ _ _ _ _ _).mpr
    ⟨(isDomainWall_iff _ _ _ _ _ _ _ _).mpr (Or.inr hl),
      fun ξ ↦ by simp [homDWProfile_apply]⟩⟩

/-- Squared velocity identity $s_0^2 = -\frac{(\beta - \alpha h)^2}{\mu (1 + \alpha^2)^2}$ for
$\mu < 0$. -/
theorem s0Param_sq_eq {α β h μ : ℝ} (hμ : μ < 0) :
    s0Param α β h μ ^ 2 = -(β - α * h) ^ 2 / (μ * (1 + α ^ 2) ^ 2) := by
  rw [s0Param_apply, div_pow, mul_pow, Real.sq_sqrt (by linarith)]
  have h1α : (1 + α ^ 2) ^ 2 ≠ 0 := by positivity
  field_simp [hμ.ne, h1α]
  ring

/-- Linear frequency-velocity scaling $\Omega_0 = \frac{\beta}{\alpha} +
\frac{\sqrt{-\mu}}{\alpha} s_0$ for $\alpha \neq 0$ and $\mu < 0$. -/
theorem omega0Param_eq_add_s0Param {α β h μ : ℝ} (hα : α ≠ 0) (hμ : μ < 0) :
    omega0Param α β h = β / α + Real.sqrt (-μ) / α * s0Param α β h μ := by
  have hκ : Real.sqrt (-μ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have h1α : 1 + α ^ 2 ≠ 0 := by positivity
  rw [omega0Param_apply, s0Param_apply]
  field_simp [hα, hκ, h1α]
  ring

/-- For $\alpha > 0$ and $\mu < 0$, the homogeneous speed $s_0$ is nonnegative if and only if
$\beta / \alpha \le h$. -/
theorem s0Param_nonneg_iff {α β h μ : ℝ} (hα : 0 < α) (hμ : μ < 0) :
    0 ≤ s0Param α β h μ ↔ β / α ≤ h := by
  have hden : 0 < Real.sqrt (-μ) * (1 + α ^ 2) :=
    mul_pos (Real.sqrt_pos.mpr (by linarith)) (by positivity)
  rw [s0Param_apply, div_nonneg_iff]
  refine ⟨fun hdisj ↦ ?_, fun hh ↦ Or.inl ⟨?_, hden.le⟩⟩
  · rcases hdisj with ⟨hnum, _⟩ | ⟨_, hden_neg⟩
    · rwa [div_le_iff₀ hα, mul_comm, ← sub_nonneg]
    · linarith
  · have := (div_le_iff₀ hα).mp hh
    linarith

/-- For $\alpha > 0$ and $\mu < 0$, the homogeneous speed $s_0$ is strictly positive if and only
if $\beta / \alpha < h$. -/
theorem s0Param_pos_iff {α β h μ : ℝ} (hα : 0 < α) (hμ : μ < 0) :
    0 < s0Param α β h μ ↔ β / α < h := by
  have hden : 0 < Real.sqrt (-μ) * (1 + α ^ 2) :=
    mul_pos (Real.sqrt_pos.mpr (by linarith)) (by positivity)
  rw [s0Param_apply, div_pos_iff]
  refine ⟨fun hdisj ↦ ?_, fun hh ↦ Or.inl ⟨?_, hden⟩⟩
  · rcases hdisj with ⟨hnum, _⟩ | ⟨_, hden_neg⟩
    · rwa [div_lt_iff₀ hα, mul_comm, ← sub_pos]
    · linarith
  · have := (div_lt_iff₀ hα).mp hh
    linarith

/-- For $\alpha > 0$ and $\mu < 0$, the homogeneous speed $s_0$ vanishes if and only if
$h = \beta / \alpha$. -/
theorem s0Param_eq_zero_iff {α β h μ : ℝ} (hα : 0 < α) (hμ : μ < 0) :
    s0Param α β h μ = 0 ↔ h = β / α := by
  have hden : Real.sqrt (-μ) * (1 + α ^ 2) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (by linarith)).ne' (by positivity)
  rw [s0Param_apply, div_eq_zero_iff, or_iff_left hden, sub_eq_zero, eq_div_iff hα.ne', mul_comm]

/-- For $\alpha > 0$ and $\mu < 0$, the map $h \mapsto s_0(\alpha, \beta, h, \mu)$ is strictly
increasing. -/
theorem s0Param_strictMono {α β μ : ℝ} (hα : 0 < α) (hμ : μ < 0) :
    StrictMono (fun h ↦ s0Param α β h μ) := by
  intro h₁ h₂ hh
  have hden : 0 < Real.sqrt (-μ) * (1 + α ^ 2) :=
    mul_pos (Real.sqrt_pos.mpr (by linarith)) (by positivity)
  simp only [s0Param_apply]
  exact div_lt_div_of_pos_right (by nlinarith) hden

/-- For $\alpha > 0$ and $\mu < 0$, the speed map $h \mapsto s_0(\alpha, \beta, h, \mu)$ defines
a bijection from $[\beta / \alpha, \infty)$ onto $[0, \infty)$. -/
theorem s0Param_bijOn_Ici {α β μ : ℝ} (hα : 0 < α) (hμ : μ < 0) :
    Set.BijOn (fun h ↦ s0Param α β h μ) (Set.Ici (β / α)) (Set.Ici 0) := by
  have hκ : 0 < Real.sqrt (-μ) := Real.sqrt_pos.mpr (by linarith)
  have h1α : 0 < 1 + α ^ 2 := by positivity
  refine ⟨fun h hh ↦ (s0Param_nonneg_iff hα hμ).mpr hh,
    (s0Param_strictMono hα hμ).injective.injOn, ?_⟩
  intro s hs
  rw [Set.mem_Ici] at hs
  refine ⟨(β + s * (Real.sqrt (-μ) * (1 + α ^ 2))) / α, ?_, ?_⟩
  · rw [Set.mem_Ici, div_le_div_iff_of_pos_right hα]
    nlinarith [mul_pos hκ h1α]
  · dsimp only
    rw [s0Param_apply, mul_div_cancel₀ _ hα.ne']
    field_simp [hκ.ne', h1α.ne']
    ring

/-- For $\alpha > 0$ and $\mu < 0$, the speed map $h \mapsto s_0(\alpha, \beta, h, \mu)$ is
surjective from $[\beta / \alpha, \infty)$ onto $[0, \infty)$, so every nonnegative domain wall
velocity is realized. -/
theorem s0Param_surjOn_Ici {α β μ : ℝ} (hα : 0 < α) (hμ : μ < 0) :
    Set.SurjOn (fun h ↦ s0Param α β h μ) (Set.Ici (β / α)) (Set.Ici 0) :=
  (s0Param_bijOn_Ici hα hμ).surjOn

/-! ### 2. Complete ODE Classification of Homogeneous Domain Walls -/

private lemma hasDerivAt_comp_real {f g : ℝ → ℝ} {f' g' x y : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' x) (hy : g x = y := by rfl) :
    HasDerivAt (fun z ↦ f (g z)) (f' * g') x := by
  subst hy; exact HasDerivAt.comp x hf hg

private lemma exists_cos_eq_of_isDomainWall {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hu : IsDomainWall α β ccp h μ s Ω u) {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ ξ : ℝ, Real.cos (u ξ).1 = y := by
  have hθ_cont : Continuous (fun ξ ↦ (u ξ).1) := by
    have hsol : IsCoherent2Sol α β ccp h μ s Ω u := by
      rw [isDomainWall_iff] at hu
      exact hu.elim (fun hr ↦ ((isRightDomainWall_iff _ _ _ _ _ _ _ _).mp hr).1)
        (fun hl ↦ ((isLeftDomainWall_iff _ _ _ _ _ _ _ _).mp hl).1)
    rw [isCoherent2Sol_iff_components] at hsol
    exact (show Differentiable ℝ (fun ξ ↦ (u ξ).1) from
      fun ξ ↦ (hsol ξ).1.differentiableAt).continuous
  have hcos_cont : Continuous (fun ξ ↦ Real.cos (u ξ).1) := Real.continuous_cos.comp hθ_cont
  rw [isDomainWall_iff] at hu
  rcases hu with hr | hl
  · rw [isRightDomainWall_iff] at hr
    obtain ⟨_, _, hbot, htop⟩ := hr
    have hc_bot : Tendsto (fun ξ ↦ Real.cos (u ξ).1) atBot (𝓝 1) := by
      have h := (Real.continuous_cos.tendsto 0).comp hbot
      rwa [Real.cos_zero] at h
    have hc_top : Tendsto (fun ξ ↦ Real.cos (u ξ).1) atTop (𝓝 (-1)) := by
      have h := (Real.continuous_cos.tendsto Real.pi).comp htop
      rwa [Real.cos_pi] at h
    obtain ⟨ξ, -, hξ⟩ := isPreconnected_univ.intermediate_value_Ioo (l₁ := atTop) (l₂ := atBot)
      (by simp) (by simp) hcos_cont.continuousOn hc_top hc_bot hy
    exact ⟨ξ, hξ⟩
  · rw [isLeftDomainWall_iff] at hl
    obtain ⟨_, _, hbot, htop⟩ := hl
    have hc_bot : Tendsto (fun ξ ↦ Real.cos (u ξ).1) atBot (𝓝 (-1)) := by
      have h := (Real.continuous_cos.tendsto Real.pi).comp hbot
      rwa [Real.cos_pi] at h
    have hc_top : Tendsto (fun ξ ↦ Real.cos (u ξ).1) atTop (𝓝 1) := by
      have h := (Real.continuous_cos.tendsto 0).comp htop
      rwa [Real.cos_zero] at h
    obtain ⟨ξ, -, hξ⟩ := isPreconnected_univ.intermediate_value_Ioo (l₁ := atBot) (l₂ := atTop)
      (by simp) (by simp) hcos_cont.continuousOn hc_bot hc_top hy
    exact ⟨ξ, hξ⟩

private lemma deg4_eq_zero_of_Ioo {c₀ c₁ c₂ c₃ c₄ : ℝ}
    (h : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 = 0) (x : ℝ) :
    c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 = 0 := by
  have h0 := h 0 (by norm_num)
  have h1 := h (1 / 2) (by norm_num)
  have h2 := h (-1 / 2) (by norm_num)
  have h3 := h (1 / 4) (by norm_num)
  have h4 := h (-1 / 4) (by norm_num)
  have hc0 : c₀ = 0 := by linarith
  have hc1 : c₁ = 0 := by linarith
  have hc2 : c₂ = 0 := by linarith
  have hc3 : c₃ = 0 := by linarith
  have hc4 : c₄ = 0 := by linarith
  simp [hc0, hc1, hc2, hc3, hc4]

/-- For polarization $c_p \in (-1, 1)$ and nonzero spin-transfer strength $\beta \neq 0$, every
homogeneous domain wall ($q \equiv 0$) necessarily satisfies $c_p = 0$. -/
theorem homDW_ccp_eq_zero_of_beta_ne_zero {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) (hβ : β ≠ 0)
    (hu : IsHomogeneousDomainWall α β ccp h μ s Ω u) :
    ccp = 0 := by
  rw [isHomogeneousDomainWall_iff] at hu
  obtain ⟨hdw, hq⟩ := hu
  have hsol : IsCoherent2Sol α β ccp h μ s Ω u := by
    rw [isDomainWall_iff] at hdw
    exact hdw.elim (fun hr ↦ ((isRightDomainWall_iff _ _ _ _ _ _ _ _).mp hr).1)
      (fun hl ↦ ((isLeftDomainWall_iff _ _ _ _ _ _ _ _).mp hl).1)
  rw [isCoherent2Sol_iff_components] at hsol
  have hq_eq : ∀ ξ, α * Ω - β / (1 + ccp * Real.cos (u ξ).1) - s * (u ξ).2.1 = 0 := by
    intro ξ
    have hq0 : HasDerivAt (fun η ↦ (u η).2.2) 0 ξ := by
      simpa only [funext hq] using hasDerivAt_const ξ (0 : ℝ)
    have huq := (hsol ξ).2.2
    rw [hq ξ] at huq
    simpa using huq.unique hq0
  by_cases hs : s = 0
  · obtain ⟨ξ₀, hξ₀⟩ := exists_cos_eq_of_isDomainWall hdw (y := 0) (by norm_num)
    obtain ⟨ξ₁, hξ₁⟩ := exists_cos_eq_of_isDomainWall hdw (y := 1 / 2) (by norm_num)
    have heq0 := hq_eq ξ₀
    have heq1 := hq_eq ξ₁
    rw [hs, hξ₀, mul_zero, add_zero, div_one, zero_mul, sub_zero] at heq0
    rw [hs, hξ₁] at heq1
    have hden : 1 + ccp * (1 / 2) ≠ 0 := by linarith [hccp.1]
    have hαΩ : α * Ω = β := by linarith
    rw [hαΩ, zero_mul, sub_zero, sub_eq_zero, eq_div_iff hden] at heq1
    have hmul : β * ccp = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hβ
  · by_contra hccp_ne
    set a := α * Ω / s
    set b := β / s
    have hb_ne : b ≠ 0 := div_ne_zero hβ hs
    have hp_formula : ∀ ξ, (u ξ).2.1 = a - b / (1 + ccp * Real.cos (u ξ).1) := by
      intro ξ
      have hden_ne := (one_add_ccp_mul_cos_pos hccp (u ξ).1).ne'
      dsimp only [a, b]
      field_simp [hs, hden_ne]
      have hqξ := hq_eq ξ
      field_simp [hden_ne] at hqξ
      linarith
    let P : ℝ → ℝ := fun x ↦
      -b * ccp * (1 - x ^ 2) * (a * (1 + ccp * x) - b) -
        ((h - Ω - μ * x) * (1 + ccp * x) ^ 3 -
          α * s * (a * (1 + ccp * x) - b) * (1 + ccp * x) ^ 2 -
          (a * (1 + ccp * x) - b) ^ 2 * x * (1 + ccp * x))
    have hP_Ioo : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, P x = 0 := by
      intro x hx
      obtain ⟨ξ, hξ⟩ := exists_cos_eq_of_isDomainWall hdw hx
      have hden_pos := one_add_ccp_mul_cos_pos hccp (u ξ).1
      have hden_ne : 1 + ccp * Real.cos (u ξ).1 ≠ 0 := hden_pos.ne'
      have hθ_d := (hsol ξ).1
      have hcos_d : HasDerivAt (fun η ↦ Real.cos (u η).1)
          (-Real.sin (u ξ).1 * (Real.sin (u ξ).1 * (u ξ).2.1)) ξ := hθ_d.cos
      have hden_d : HasDerivAt (fun η ↦ 1 + ccp * Real.cos (u η).1)
          (ccp * (-Real.sin (u ξ).1 * (Real.sin (u ξ).1 * (u ξ).2.1))) ξ := by
        simpa using (hcos_d.const_mul ccp).const_add 1
      have hp_d1 : HasDerivAt (fun η ↦ (u η).2.1)
          (0 - (0 * (1 + ccp * Real.cos (u ξ).1) -
            b * (ccp * (-Real.sin (u ξ).1 * (Real.sin (u ξ).1 * (u ξ).2.1)))) /
              (1 + ccp * Real.cos (u ξ).1) ^ 2) ξ := by
        rw [funext hp_formula]
        exact (hasDerivAt_const ξ a).sub ((hasDerivAt_const ξ b).div hden_d hden_ne)
      have hp_d2 := (hsol ξ).2.1
      rw [hq ξ] at hp_d2
      have hp_eq := hp_d1.unique hp_d2
      have hsin_sq : Real.sin (u ξ).1 ^ 2 = 1 - x ^ 2 := by
        rw [← hξ]; linarith [Real.sin_sq_add_cos_sq (u ξ).1]
      rw [hp_formula ξ, hξ] at hp_eq
      have hden_x : 1 + ccp * x ≠ 0 := by rwa [hξ] at hden_ne
      have hclear :
          -b * ccp * Real.sin (u ξ).1 ^ 2 * (a * (1 + ccp * x) - b) =
            (h - Ω - μ * x) * (1 + ccp * x) ^ 3 -
              α * s * (a * (1 + ccp * x) - b) * (1 + ccp * x) ^ 2 -
              (a * (1 + ccp * x) - b) ^ 2 * x * (1 + ccp * x) := by
        field_simp [hden_x] at hp_eq
        linarith
      dsimp only [P]
      rw [← hsin_sq, hclear, sub_self]
    let c₀ := -a * b * ccp + b ^ 2 * ccp - h + Ω + α * s * a - α * s * b
    let c₁ := -a * b * ccp ^ 2 + μ - 3 * ccp * (h - Ω) +
      α * s * (3 * a * ccp - 2 * b * ccp) + (a - b) ^ 2
    let c₂ := a * b * ccp - b ^ 2 * ccp + 3 * μ * ccp - 3 * ccp ^ 2 * (h - Ω) +
      α * s * (3 * a * ccp ^ 2 - b * ccp ^ 2) +
      ccp * (a - b) * (3 * a - b)
    let c₃ := a * b * ccp ^ 2 + 3 * μ * ccp ^ 2 - ccp ^ 3 * (h - Ω) +
      α * s * a * ccp ^ 3 + a * ccp ^ 2 * (3 * a - 2 * b)
    let c₄ := μ * ccp ^ 3 + a ^ 2 * ccp ^ 3
    have hP_expand : ∀ x, P x = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 := by
      intro x; dsimp only [P, c₀, c₁, c₂, c₃, c₄]; ring
    have hP_all : ∀ x, P x = 0 := fun x ↦ by
      rw [hP_expand]
      exact deg4_eq_zero_of_Ioo (fun y hy ↦ by rw [← hP_expand]; exact hP_Ioo y hy) x
    have hroot := hP_all (-1 / ccp)
    have h1z : 1 + ccp * (-1 / ccp) = 0 := by field_simp [hccp_ne]; ring
    dsimp only [P] at hroot
    rw [h1z] at hroot
    have hsimp : b ^ 2 * ccp * (1 - (-1 / ccp) ^ 2) = 0 := by linarith
    have hccp_sq : ccp ^ 2 < 1 := by nlinarith [hccp.1, hccp.2]
    have hfac : 1 - (-1 / ccp) ^ 2 ≠ 0 := by
      intro hz
      have : ccp ^ 2 = 1 := by field_simp [hccp_ne] at hz; linarith
      linarith
    have hb0 : b ^ 2 * ccp = 0 := (mul_eq_zero.mp hsimp).resolve_right hfac
    exact hccp_ne ((mul_eq_zero.mp hb0).resolve_left (pow_ne_zero 2 hb_ne))

private lemma sq_deriv_tendsto_atTop_eq_zero {θ θ' : ℝ → ℝ} {L M : ℝ}
    (hθ : ∀ ξ, HasDerivAt θ (θ' ξ) ξ)
    (hlim : Tendsto θ atTop (𝓝 L))
    (hsq : Tendsto (fun ξ ↦ θ' ξ ^ 2) atTop (𝓝 M)) :
    M = 0 := by
  have hM_nonneg : 0 ≤ M := ge_of_tendsto' hsq fun ξ ↦ sq_nonneg (θ' ξ)
  by_contra hM_ne
  have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM_ne)
  set c := Real.sqrt (M / 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc_sq : c ^ 2 = M / 2 := Real.sq_sqrt (by linarith)
  have hev1 : ∀ᶠ ξ in atTop, c ^ 2 < θ' ξ ^ 2 :=
    (tendsto_order.mp hsq).1 (c ^ 2) (by linarith)
  have hev2 : ∀ᶠ ξ in atTop, |θ ξ - L| < 1 / 2 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hlim (1 / 2) (by norm_num)
  obtain ⟨X, hX⟩ := (hev1.and hev2).exists_forall_of_atTop
  set Y := X + 2 / c
  have hXY : X < Y := by dsimp [Y]; linarith [div_pos two_pos hc_pos]
  have hθ_cont : Continuous θ :=
    (show Differentiable ℝ θ from fun ξ ↦ (hθ ξ).differentiableAt).continuous
  obtain ⟨η, hη_mem, hη_eq⟩ := exists_hasDerivAt_eq_slope θ θ' hXY hθ_cont.continuousOn
    fun x _ ↦ hθ x
  have hX_bound := (hX X le_rfl).2
  have hY_bound := (hX Y hXY.le).2
  have hη_gt := (hX η hη_mem.1.le).1
  have hdiff_abs : |θ Y - θ X| < 1 := by
    calc
      |θ Y - θ X| = |(θ Y - L) - (θ X - L)| := by ring_nf
      _ ≤ |θ Y - L| + |θ X - L| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add hY_bound hX_bound
      _ = 1 := by norm_num
  have hdiff_sq : (θ Y - θ X) ^ 2 < 1 := by
    have hbounds := abs_lt.mp hdiff_abs
    nlinarith [hbounds.1, hbounds.2]
  have hYX : Y - X = 2 / c := by dsimp [Y]; ring
  rw [hYX] at hη_eq
  have hη_sq : θ' η ^ 2 = (θ Y - θ X) ^ 2 * c ^ 2 / 4 := by
    rw [hη_eq]; field_simp [hc_pos.ne']; ring
  nlinarith [sq_pos_of_pos hc_pos]

private lemma sq_deriv_tendsto_atBot_eq_zero {θ θ' : ℝ → ℝ} {L M : ℝ}
    (hθ : ∀ ξ, HasDerivAt θ (θ' ξ) ξ)
    (hlim : Tendsto θ atBot (𝓝 L))
    (hsq : Tendsto (fun ξ ↦ θ' ξ ^ 2) atBot (𝓝 M)) :
    M = 0 := by
  refine sq_deriv_tendsto_atTop_eq_zero (θ := fun ξ ↦ θ (-ξ)) (θ' := fun ξ ↦ -θ' (-ξ))
    (L := L) (M := M) ?_ (hlim.comp tendsto_neg_atTop_atBot) ?_
  · intro ξ
    convert hasDerivAt_comp_real (hθ (-ξ)) (hasDerivAt_neg ξ) using 1
    ring
  · exact (hsq.comp tendsto_neg_atTop_atBot).congr fun ξ ↦ (neg_sq _).symm

private lemma integrate_sin_ode {μ σ : ℝ} {θ : ℝ → ℝ} (hμ : μ < 0)
    (hσ : σ = 1 ∨ σ = -1)
    (hmem : ∀ ξ, θ ξ ∈ Set.Ioo 0 Real.pi)
    (hθ : ∀ ξ, HasDerivAt θ (Real.sin (θ ξ) * (σ * Real.sqrt (-μ))) ξ) :
    ∃ ξ₀ : ℝ, ∀ ξ, θ ξ = (translateSol ξ₀ (homDWProfile μ σ) ξ).1 := by
  set κ := σ * Real.sqrt (-μ)
  have hκ_ne : κ ≠ 0 := by
    have hsqrt : Real.sqrt (-μ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    rcases hσ with rfl | rfl <;> simp [κ, hsqrt]
  have hhalf : ∀ ξ, θ ξ / 2 ∈ Set.Ioo 0 (Real.pi / 2) := fun ξ ↦ by
    obtain ⟨h1, h2⟩ := hmem ξ
    exact ⟨by linarith, by linarith⟩
  have hcos_pos : ∀ ξ, 0 < Real.cos (θ ξ / 2) := fun ξ ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(hhalf ξ).1, Real.pi_pos], (hhalf ξ).2⟩
  have hsin_pos : ∀ ξ, 0 < Real.sin (θ ξ / 2) := fun ξ ↦
    Real.sin_pos_of_mem_Ioo ⟨(hhalf ξ).1, by linarith [(hhalf ξ).2, Real.pi_pos]⟩
  let g : ℝ → ℝ := fun ξ ↦
    (Real.sin (θ ξ / 2) / Real.cos (θ ξ / 2)) * Real.exp (-(κ * ξ))
  have hg_deriv : ∀ ξ, HasDerivAt g 0 ξ := by
    intro ξ
    have hh_d : HasDerivAt (fun η ↦ θ η / 2) (Real.sin (θ ξ) * κ / 2) ξ :=
      (hθ ξ).div_const 2
    have htan_d : HasDerivAt (fun η ↦ Real.sin (θ η / 2) / Real.cos (θ η / 2))
        ((Real.cos (θ ξ / 2) * (Real.sin (θ ξ) * κ / 2) * Real.cos (θ ξ / 2) -
          Real.sin (θ ξ / 2) * (-Real.sin (θ ξ / 2) * (Real.sin (θ ξ) * κ / 2))) /
            Real.cos (θ ξ / 2) ^ 2) ξ := hh_d.sin.div hh_d.cos (hcos_pos ξ).ne'
    have hexp_d : HasDerivAt (fun η ↦ Real.exp (-(κ * η)))
        (Real.exp (-(κ * ξ)) * (-κ)) ξ :=
      (((hasDerivAt_id ξ).const_mul κ).neg.congr_deriv (by ring)).exp
    have hmul_d := htan_d.mul hexp_d
    have hsin2 : Real.sin (θ ξ) = 2 * Real.sin (θ ξ / 2) * Real.cos (θ ξ / 2) := by
      conv_lhs => rw [show θ ξ = 2 * (θ ξ / 2) by ring]
      exact Real.sin_two_mul (θ ξ / 2)
    have hsin_sq : Real.sin (θ ξ / 2) ^ 2 = 1 - Real.cos (θ ξ / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (θ ξ / 2)]
    convert hmul_d using 1
    have hc_ne := (hcos_pos ξ).ne'
    dsimp only [κ]
    rw [hsin2]
    field_simp [hc_ne]
    rw [hsin_sq]; ring
  have hg_const : ∀ ξ, g ξ = g 0 := fun ξ ↦
    is_const_of_deriv_eq_zero (fun η ↦ (hg_deriv η).differentiableAt)
      (fun η ↦ (hg_deriv η).deriv) ξ 0
  have hg0_pos : 0 < g 0 := by
    dsimp [g]; simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    exact div_pos (hsin_pos 0) (hcos_pos 0)
  refine ⟨Real.log (g 0) / κ, fun ξ ↦ ?_⟩
  have htan_eq : Real.tan (θ ξ / 2) = Real.exp (κ * (ξ + Real.log (g 0) / κ)) := by
    have hgx := hg_const ξ
    dsimp [g] at hgx
    rw [← Real.tan_eq_sin_div_cos] at hgx
    have htan1 : Real.tan (θ ξ / 2) = g 0 * Real.exp (κ * ξ) := by
      calc
        Real.tan (θ ξ / 2) = Real.tan (θ ξ / 2) * Real.exp (-(κ * ξ)) * Real.exp (κ * ξ) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ = g 0 * Real.exp (κ * ξ) := by rw [hgx]
    have hg0_exp : g 0 = Real.exp (Real.log (g 0)) := (Real.exp_log hg0_pos).symm
    rw [htan1]
    conv_lhs => rw [hg0_exp]
    rw [← Real.exp_add]
    congr 1
    field_simp [hκ_ne]
    ring
  have harc := congrArg Real.arctan htan_eq
  rw [Real.arctan_tan (by linarith [(hhalf ξ).1, Real.pi_pos]) (hhalf ξ).2] at harc
  simp only [translateSol_apply, homDWProfile_apply]
  dsimp [κ] at harc
  linarith

private lemma homDW_ccp_zero_standing {α β h μ Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hdw : IsDomainWall α β 0 h μ 0 Ω u) (hq : ∀ ξ, (u ξ).2.2 = 0) :
    (∀ ξ, (u ξ).2.1 = (u 0).2.1) ∧ (u 0).2.1 ^ 2 + μ = 0 ∧ h - Ω = 0 ∧ α * Ω - β = 0 := by
  have hsol : IsCoherent2Sol α β 0 h μ 0 Ω u := by
    rw [isDomainWall_iff] at hdw
    exact hdw.elim (fun hr ↦ ((isRightDomainWall_iff _ _ _ _ _ _ _ _).mp hr).1)
      (fun hl ↦ ((isLeftDomainWall_iff _ _ _ _ _ _ _ _).mp hl).1)
  have hmem : ∀ ξ, (u ξ).1 ∈ Set.Ioo 0 Real.pi := by
    rw [isDomainWall_iff] at hdw
    exact hdw.elim (fun hr ↦ ((isRightDomainWall_iff _ _ _ _ _ _ _ _).mp hr).2.1)
      (fun hl ↦ ((isLeftDomainWall_iff _ _ _ _ _ _ _ _).mp hl).2.1)
  rw [isCoherent2Sol_iff_components] at hsol
  have hαΩ : α * Ω - β = 0 := by
    have hq0 : HasDerivAt (fun η ↦ (u η).2.2) 0 0 := by
      simpa only [funext hq] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have huq := (hsol 0).2.2
    rw [hq 0] at huq
    simpa using huq.unique hq0
  let E : ℝ → ℝ := fun ξ ↦
    Real.sin (u ξ).1 ^ 2 * ((u ξ).2.1 ^ 2 + μ) + 2 * (h - Ω) * Real.cos (u ξ).1
  have hE_deriv : ∀ ξ, HasDerivAt E 0 ξ := by
    intro ξ
    have hθ_d := (hsol ξ).1
    have hp_d := (hsol ξ).2.1
    rw [hq ξ] at hp_d
    have hsum : HasDerivAt E _ ξ :=
      ((hθ_d.sin.pow 2).mul ((hp_d.pow 2).add_const μ)).add (hθ_d.cos.const_mul (2 * (h - Ω)))
    convert hsum using 1
    simp only [Pi.pow_apply]; push_cast; ring
  have hE_const : ∀ ξ, E ξ = E 0 := fun ξ ↦
    is_const_of_deriv_eq_zero (fun η ↦ (hE_deriv η).differentiableAt)
      (fun η ↦ (hE_deriv η).deriv) ξ 0
  set C := E 0
  have hsq_eq : ∀ ξ, (Real.sin (u ξ).1 * (u ξ).2.1) ^ 2 =
      C - μ * Real.sin (u ξ).1 ^ 2 - 2 * (h - Ω) * Real.cos (u ξ).1 := fun ξ ↦ by
    have hEx := hE_const ξ
    dsimp [E] at hEx
    linarith [show (Real.sin (u ξ).1 * (u ξ).2.1) ^ 2 =
      Real.sin (u ξ).1 ^ 2 * (u ξ).2.1 ^ 2 by ring]
  have hlim_aux : ∀ {l : Filter ℝ} {L c_val : ℝ},
      Tendsto (fun ξ ↦ (u ξ).1) l (𝓝 L) → Real.sin L = 0 → Real.cos L = c_val →
      Tendsto (fun ξ ↦ (Real.sin (u ξ).1 * (u ξ).2.1) ^ 2) l (𝓝 (C - 2 * (h - Ω) * c_val)) := by
    intro l L c_val hlim hsinL hcosL
    rw [funext hsq_eq]
    have hs_l := ((Real.continuous_sin.tendsto L).comp hlim).pow 2
    have hc_l := (Real.continuous_cos.tendsto L).comp hlim
    simpa [hsinL, hcosL, mul_comm (2 * (h - Ω))] using
      (tendsto_const_nhds.sub (hs_l.const_mul μ)).sub (hc_l.const_mul (2 * (h - Ω)))
  have hC_both : C - 2 * (h - Ω) = 0 ∧ C + 2 * (h - Ω) = 0 := by
    rw [isDomainWall_iff] at hdw
    rcases hdw with hr | hl
    · rw [isRightDomainWall_iff] at hr
      obtain ⟨_, _, hbot, htop⟩ := hr
      have hb := sq_deriv_tendsto_atBot_eq_zero (fun ξ ↦ (hsol ξ).1) hbot
        (hlim_aux hbot Real.sin_zero Real.cos_zero)
      have ht := sq_deriv_tendsto_atTop_eq_zero (fun ξ ↦ (hsol ξ).1) htop
        (hlim_aux htop Real.sin_pi Real.cos_pi)
      exact ⟨by linarith, by linarith⟩
    · rw [isLeftDomainWall_iff] at hl
      obtain ⟨_, _, hbot, htop⟩ := hl
      have hb := sq_deriv_tendsto_atBot_eq_zero (fun ξ ↦ (hsol ξ).1) hbot
        (hlim_aux hbot Real.sin_pi Real.cos_pi)
      have ht := sq_deriv_tendsto_atTop_eq_zero (fun ξ ↦ (hsol ξ).1) htop
        (hlim_aux htop Real.sin_zero Real.cos_zero)
      exact ⟨by linarith, by linarith⟩
  have hC0 : C = 0 := by linarith [hC_both.1, hC_both.2]
  have hhΩ : h - Ω = 0 := by linarith [hC_both.1, hC_both.2]
  have hp_sq_all : ∀ ξ, (u ξ).2.1 ^ 2 + μ = 0 := fun ξ ↦ by
    have hEx := hE_const ξ
    dsimp [E] at hEx
    rw [hC0, hhΩ, mul_zero, zero_mul, add_zero] at hEx
    exact (mul_eq_zero.mp hEx).resolve_left (pow_ne_zero 2 (Real.sin_pos_of_mem_Ioo (hmem ξ)).ne')
  have hp_deriv0 : ∀ ξ, HasDerivAt (fun η ↦ (u η).2.1) 0 ξ := fun ξ ↦ by
    have hp_d := (hsol ξ).2.1
    rw [hq ξ] at hp_d
    have hp_z : (u ξ).2.1 ^ 2 - 0 ^ 2 + μ = 0 := by linarith [hp_sq_all ξ]
    convert hp_d using 1
    rw [hp_z]; linarith [hhΩ]
  exact ⟨fun ξ ↦ is_const_of_deriv_eq_zero (fun η ↦ (hp_deriv0 η).differentiableAt)
      (fun η ↦ (hp_deriv0 η).deriv) ξ 0, hp_sq_all 0, hhΩ, hαΩ⟩

private lemma homDW_ccp_zero_core {α β h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hu : IsHomogeneousDomainWall α β 0 h μ s Ω u) :
    μ < 0 ∧ Ω = omega0Param α β h ∧
      ((s = s0Param α β h μ ∧ ∃ ξ₀ : ℝ, u = translateSol ξ₀ (homDWProfile μ 1)) ∨
        (s = -s0Param α β h μ ∧ ∃ ξ₀ : ℝ, u = translateSol ξ₀ (homDWProfile μ (-1)))) := by
  rw [isHomogeneousDomainWall_iff] at hu
  obtain ⟨hdw, hq⟩ := hu
  have hsol : IsCoherent2Sol α β 0 h μ s Ω u := by
    rw [isDomainWall_iff] at hdw
    exact hdw.elim (fun hr ↦ ((isRightDomainWall_iff _ _ _ _ _ _ _ _).mp hr).1)
      (fun hl ↦ ((isLeftDomainWall_iff _ _ _ _ _ _ _ _).mp hl).1)
  have hmem : ∀ ξ, (u ξ).1 ∈ Set.Ioo 0 Real.pi := by
    rw [isDomainWall_iff] at hdw
    exact hdw.elim (fun hr ↦ ((isRightDomainWall_iff _ _ _ _ _ _ _ _).mp hr).2.1)
      (fun hl ↦ ((isLeftDomainWall_iff _ _ _ _ _ _ _ _).mp hl).2.1)
  rw [isCoherent2Sol_iff_components] at hsol
  have hθ_not_const : ¬∀ ξ, (u ξ).1 = (u 0).1 := by
    intro hconst
    rw [isDomainWall_iff] at hdw
    rcases hdw with hr | hl
    · rw [isRightDomainWall_iff] at hr
      have hb : Tendsto (fun ξ ↦ (u ξ).1) atBot (𝓝 (u 0).1) := by
        simpa only [funext hconst] using tendsto_const_nhds
      have ht : Tendsto (fun ξ ↦ (u ξ).1) atTop (𝓝 (u 0).1) := by
        simpa only [funext hconst] using tendsto_const_nhds
      exact Real.pi_ne_zero ((tendsto_nhds_unique hr.2.2.2 ht).trans
        (tendsto_nhds_unique hb hr.2.2.1))
    · rw [isLeftDomainWall_iff] at hl
      have hb : Tendsto (fun ξ ↦ (u ξ).1) atBot (𝓝 (u 0).1) := by
        simpa only [funext hconst] using tendsto_const_nhds
      have ht : Tendsto (fun ξ ↦ (u ξ).1) atTop (𝓝 (u 0).1) := by
        simpa only [funext hconst] using tendsto_const_nhds
      exact Real.pi_ne_zero ((tendsto_nhds_unique hl.2.2.1 hb).trans
        (tendsto_nhds_unique ht hl.2.2.2))
  have hq_eq : ∀ ξ, α * Ω - β - s * (u ξ).2.1 = 0 := by
    intro ξ
    have hq0 : HasDerivAt (fun η ↦ (u η).2.2) 0 ξ := by
      simpa only [funext hq] using hasDerivAt_const ξ (0 : ℝ)
    have huq := (hsol ξ).2.2
    rw [hq ξ] at huq
    simpa using huq.unique hq0
  have hconst_p : ∃ p₀ : ℝ, (∀ ξ, (u ξ).2.1 = p₀) ∧ p₀ ^ 2 + μ = 0 ∧
      h - Ω - α * s * p₀ = 0 ∧ s * p₀ = α * Ω - β := by
    by_cases hs : s = 0
    · subst hs
      obtain ⟨hp_c, hp_s, hhΩ, hαΩ⟩ := homDW_ccp_zero_standing hdw hq
      exact ⟨(u 0).2.1, hp_c, hp_s, by simp [hhΩ], by linarith⟩
    · set p₀ := (α * Ω - β) / s
      have hp_const : ∀ ξ, (u ξ).2.1 = p₀ := fun ξ ↦ by
        have h1 := hq_eq ξ
        exact (eq_div_iff hs).mpr (by linarith)
      have hp_rel : ∀ ξ, (h - Ω - α * s * p₀) - (p₀ ^ 2 + μ) * Real.cos (u ξ).1 = 0 := fun ξ ↦ by
        have hp0 : HasDerivAt (fun η ↦ (u η).2.1) 0 ξ := by
          simpa only [funext hp_const] using hasDerivAt_const ξ p₀
        have hp_d := (hsol ξ).2.1
        rw [hq ξ, hp_const ξ] at hp_d
        simpa using hp_d.unique hp0
      obtain ⟨ξ₀, hξ₀⟩ := exists_cos_eq_of_isDomainWall hdw (y := 0) (by norm_num)
      obtain ⟨ξ₁, hξ₁⟩ := exists_cos_eq_of_isDomainWall hdw (y := 1 / 2) (by norm_num)
      have hr0 := hp_rel ξ₀
      have hr1 := hp_rel ξ₁
      rw [hξ₀] at hr0; rw [hξ₁] at hr1
      exact ⟨p₀, hp_const, by linarith, by linarith, mul_div_cancel₀ (α * Ω - β) hs⟩
  obtain ⟨p₀, hp_const, hp_sq, hhΩ, hsp₀⟩ := hconst_p
  have hp₀_ne : p₀ ≠ 0 := by
    intro hp0
    apply hθ_not_const
    intro ξ
    have hθ0 : ∀ η, HasDerivAt (fun τ ↦ (u τ).1) 0 η := fun η ↦ by
      have hd := (hsol η).1
      rw [hp_const η, hp0, mul_zero] at hd
      exact hd
    exact is_const_of_deriv_eq_zero (fun η ↦ (hθ0 η).differentiableAt)
      (fun η ↦ (hθ0 η).deriv) ξ 0
  have hμ : μ < 0 := by nlinarith [sq_pos_of_ne_zero hp₀_ne]
  have hκ_pos : 0 < Real.sqrt (-μ) := Real.sqrt_pos.mpr (by linarith)
  have h1α : 1 + α ^ 2 ≠ 0 := by positivity
  have hΩ_eq : Ω = omega0Param α β h := by
    rw [omega0Param_apply, eq_div_iff h1α]
    linear_combination -hhΩ - α * hsp₀
  have hp_abs : p₀ = Real.sqrt (-μ) ∨ p₀ = -Real.sqrt (-μ) := by
    refine sq_eq_sq_iff_eq_or_eq_neg.mp ?_
    rw [Real.sq_sqrt (by linarith)]
    linarith
  refine ⟨hμ, hΩ_eq, ?_⟩
  rcases hp_abs with hp_pos | hp_neg
  · left
    have hs_eq : s = s0Param α β h μ := by
      rw [s0Param_apply, eq_div_iff (mul_ne_zero hκ_pos.ne' h1α)]
      rw [hp_pos] at hhΩ hsp₀
      linear_combination -α * hhΩ + hsp₀
    obtain ⟨ξ₀, hξ₀⟩ := integrate_sin_ode hμ (Or.inl rfl) hmem fun ξ ↦ by
      simpa [hp_const ξ, hp_pos] using (hsol ξ).1
    refine ⟨hs_eq, ξ₀, funext fun ξ ↦ Prod.ext (hξ₀ ξ) (Prod.ext ?_ ?_)⟩
    · simp [hp_const ξ, hp_pos, homDWProfile_apply]
    · simp [hq ξ, homDWProfile_apply]
  · right
    have hs_eq : s = -s0Param α β h μ := by
      rw [s0Param_apply, ← neg_div, eq_div_iff (mul_ne_zero hκ_pos.ne' h1α)]
      rw [hp_neg] at hhΩ hsp₀
      linear_combination α * hhΩ - hsp₀
    obtain ⟨ξ₀, hξ₀⟩ := integrate_sin_ode hμ (Or.inr rfl) hmem fun ξ ↦ by
      simpa [hp_const ξ, hp_neg] using (hsol ξ).1
    refine ⟨hs_eq, ξ₀, funext fun ξ ↦ Prod.ext (hξ₀ ξ) (Prod.ext ?_ ?_)⟩
    · simp [hp_const ξ, hp_neg, homDWProfile_apply]
    · simp [hq ξ, homDWProfile_apply]

/-- Complete classification of right-connecting homogeneous domain walls at $c_p = 0$: they exist
if and only if $\mu < 0$, $(s, \Omega) = (s_0, \Omega_0)$, and $u$ is a spatial translate of
`homDWProfile μ 1`. -/
theorem isRightDomainWall_and_hom_ccp_zero_iff (α β h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) :
    (IsRightDomainWall α β 0 h μ s Ω u ∧ ∀ ξ, (u ξ).2.2 = 0) ↔
      μ < 0 ∧ s = s0Param α β h μ ∧ Ω = omega0Param α β h ∧
        ∃ ξ₀ : ℝ, u = translateSol ξ₀ (homDWProfile μ 1) := by
  constructor
  · rintro ⟨hr, hq⟩
    have hhom : IsHomogeneousDomainWall α β 0 h μ s Ω u :=
      (isHomogeneousDomainWall_iff _ _ _ _ _ _ _ _).mpr
        ⟨(isDomainWall_iff _ _ _ _ _ _ _ _).mpr (Or.inl hr), hq⟩
    obtain ⟨hμ, hΩ, ⟨hs, ξ₀, hu_eq⟩ | ⟨hs, ξ₀, hu_eq⟩⟩ := homDW_ccp_zero_core hhom
    · exact ⟨hμ, hs, hΩ, ξ₀, hu_eq⟩
    · exfalso
      have hl := ((homDWProfile_neg_one_isLeftDomainWall (α := α) (β := β) (h := h) hμ).1).translate
        ξ₀
      rw [← hs, ← hΩ, ← hu_eq] at hl
      exact hr.not_isLeftDomainWall hl
  · rintro ⟨hμ, rfl, rfl, ξ₀, rfl⟩
    exact ⟨((homDWProfile_one_isRightDomainWall hμ).1).translate ξ₀,
      fun ξ ↦ by simp [homDWProfile_apply]⟩

/-- Complete classification of left-connecting homogeneous domain walls at $c_p = 0$: they exist
if and only if $\mu < 0$, $(s, \Omega) = (-s_0, \Omega_0)$, and $u$ is a spatial translate of
`homDWProfile μ (-1)`. -/
theorem isLeftDomainWall_and_hom_ccp_zero_iff (α β h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) :
    (IsLeftDomainWall α β 0 h μ s Ω u ∧ ∀ ξ, (u ξ).2.2 = 0) ↔
      μ < 0 ∧ s = -s0Param α β h μ ∧ Ω = omega0Param α β h ∧
        ∃ ξ₀ : ℝ, u = translateSol ξ₀ (homDWProfile μ (-1)) := by
  constructor
  · rintro ⟨hl, hq⟩
    have hhom : IsHomogeneousDomainWall α β 0 h μ s Ω u :=
      (isHomogeneousDomainWall_iff _ _ _ _ _ _ _ _).mpr
        ⟨(isDomainWall_iff _ _ _ _ _ _ _ _).mpr (Or.inr hl), hq⟩
    obtain ⟨hμ, hΩ, ⟨hs, ξ₀, hu_eq⟩ | ⟨hs, ξ₀, hu_eq⟩⟩ := homDW_ccp_zero_core hhom
    · exfalso
      have hr := ((homDWProfile_one_isRightDomainWall (α := α) (β := β) (h := h) hμ).1).translate ξ₀
      rw [← hs, ← hΩ, ← hu_eq] at hr
      exact hr.not_isLeftDomainWall hl
    · exact ⟨hμ, hs, hΩ, ξ₀, hu_eq⟩
  · rintro ⟨hμ, rfl, rfl, ξ₀, rfl⟩
    exact ⟨((homDWProfile_neg_one_isLeftDomainWall hμ).1).translate ξ₀,
      fun ξ ↦ by simp [homDWProfile_apply]⟩

/-- Complete classification of homogeneous domain walls at $c_p = 0$ (applicable for all $\beta \in
\mathbb{R}$, including the $\beta = 0$ LLG case): a trajectory $u$ is a homogeneous domain wall if
and only if $\mu < 0$ and $(s, \Omega, u)$ belongs to either the right-connecting branch
`homDWProfile μ 1` at $(s_0, \Omega_0)$ or the left-connecting branch `homDWProfile μ (-1)` at
$(-s_0, \Omega_0)$ up to spatial translation. -/
theorem isHomogeneousDomainWall_ccp_zero_iff (α β h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) :
    IsHomogeneousDomainWall α β 0 h μ s Ω u ↔
      μ < 0 ∧
        ((s = s0Param α β h μ ∧ Ω = omega0Param α β h ∧
            ∃ ξ₀ : ℝ, u = translateSol ξ₀ (homDWProfile μ 1)) ∨
          (s = -s0Param α β h μ ∧ Ω = omega0Param α β h ∧
            ∃ ξ₀ : ℝ, u = translateSol ξ₀ (homDWProfile μ (-1)))) := by
  rw [isHomogeneousDomainWall_iff, isDomainWall_iff, or_and_right,
    isRightDomainWall_and_hom_ccp_zero_iff, isLeftDomainWall_and_hom_ccp_zero_iff]
  tauto

/-- Complete classification of homogeneous domain walls for $c_p \in (-1, 1)$ and $\beta \neq 0$:
homogeneous domain walls exist only at $c_p = 0$ with $\mu < 0$, where they are uniquely given up
to spatial translation by `homDWProfile μ (±1)` at $(\pm s_0, \Omega_0)$. -/
theorem isHomogeneousDomainWall_iff_of_beta_ne_zero {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) (hβ : β ≠ 0) :
    IsHomogeneousDomainWall α β ccp h μ s Ω u ↔
      ccp = 0 ∧ μ < 0 ∧
        ((s = s0Param α β h μ ∧ Ω = omega0Param α β h ∧
            ∃ ξ₀ : ℝ, u = translateSol ξ₀ (homDWProfile μ 1)) ∨
          (s = -s0Param α β h μ ∧ Ω = omega0Param α β h ∧
            ∃ ξ₀ : ℝ, u = translateSol ξ₀ (homDWProfile μ (-1)))) := by
  constructor
  · intro hu
    have hc0 := homDW_ccp_eq_zero_of_beta_ne_zero hccp hβ hu
    subst hc0
    exact ⟨rfl, (isHomogeneousDomainWall_ccp_zero_iff α β h μ s Ω u).mp hu⟩
  · rintro ⟨rfl, hrest⟩
    exact (isHomogeneousDomainWall_ccp_zero_iff α β h μ s Ω u).mpr hrest

/-- For $\alpha > 0$ and $h > \beta / \alpha$, the topological connection direction ($0 \to \pi$
versus $\pi \to 0$) of any homogeneous domain wall at $c_p = 0$ is determined by the sign of its
propagation velocity $s$. -/
theorem homDW_direction_iff_speed_sign {α β h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hα : 0 < α) (hh : β / α < h)
    (hu : IsHomogeneousDomainWall α β 0 h μ s Ω u) :
    (IsRightDomainWall α β 0 h μ s Ω u ↔ 0 < s) ∧
      (IsLeftDomainWall α β 0 h μ s Ω u ↔ s < 0) := by
  obtain ⟨hμ, ⟨hs, hΩ, ξ₀, hu_eq⟩ | ⟨hs, hΩ, ξ₀, hu_eq⟩⟩ :=
    (isHomogeneousDomainWall_ccp_zero_iff α β h μ s Ω u).mp hu
  · have hs_pos : 0 < s := hs ▸ (s0Param_pos_iff hα hμ).mpr hh
    have hr : IsRightDomainWall α β 0 h μ s Ω u := by
      rw [hs, hΩ, hu_eq]; exact ((homDWProfile_one_isRightDomainWall hμ).1).translate ξ₀
    exact ⟨⟨fun _ ↦ hs_pos, fun _ ↦ hr⟩,
      ⟨fun hl ↦ absurd hl hr.not_isLeftDomainWall, fun hlt ↦ absurd hlt (not_lt.mpr hs_pos.le)⟩⟩
  · have hs0_pos : 0 < s0Param α β h μ := (s0Param_pos_iff hα hμ).mpr hh
    have hs_neg : s < 0 := by linarith
    have hl : IsLeftDomainWall α β 0 h μ s Ω u := by
      rw [hs, hΩ, hu_eq]; exact ((homDWProfile_neg_one_isLeftDomainWall hμ).1).translate ξ₀
    exact ⟨⟨fun hr ↦ absurd hl hr.not_isLeftDomainWall,
        fun hgt ↦ absurd hgt (not_lt.mpr hs_neg.le)⟩,
      ⟨fun _ ↦ hs_neg, fun _ ↦ hl⟩⟩

/-- Every domain wall with $c_p \in (-1, 1)$, $\beta \neq 0$, and $c_p \neq 0$ is necessarily
inhomogeneous ($q \not\equiv 0$). -/
theorem IsDomainWall.isInhomogeneousDomainWall_of_beta_ccp_ne_zero
    {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) (hβ : β ≠ 0) (hccp_ne : ccp ≠ 0)
    (hu : IsDomainWall α β ccp h μ s Ω u) :
    IsInhomogeneousDomainWall α β ccp h μ s Ω u := by
  rw [isInhomogeneousDomainWall_iff]
  refine ⟨hu, ?_⟩
  by_contra! hq
  exact hccp_ne (homDW_ccp_eq_zero_of_beta_ne_zero hccp hβ
    ((isHomogeneousDomainWall_iff _ _ _ _ _ _ _ _).mpr ⟨hu, hq⟩))

/-- Every right-connecting domain wall at $c_p = 0$ whose speed-frequency pair $(s, \Omega)$
differs from $(s_0(\alpha, \beta, h, \mu), \Omega_0(\alpha, \beta, h))$ is necessarily
inhomogeneous ($q \not\equiv 0$). -/
theorem IsRightDomainWall.isInhomogeneousDomainWall_of_ne_s0_omega0
    {α β h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hu : IsRightDomainWall α β 0 h μ s Ω u)
    (hne : (s, Ω) ≠ (s0Param α β h μ, omega0Param α β h)) :
    IsInhomogeneousDomainWall α β 0 h μ s Ω u := by
  rw [isInhomogeneousDomainWall_iff]
  refine ⟨(isDomainWall_iff _ _ _ _ _ _ _ _).mpr (Or.inl hu), ?_⟩
  by_contra! hq
  obtain ⟨_, rfl, rfl, _⟩ := (isRightDomainWall_and_hom_ccp_zero_iff α β h μ s Ω u).mp ⟨hu, hq⟩
  exact hne rfl

/-! ### 3. Asymptotic Equilibria, Spatial Eigenvalues, Regimes, and Stability Curves -/

private lemma s0Param_omega0Param_relations {α β h μ : ℝ} (hμ : μ < 0) :
    α * omega0Param α β h - β = s0Param α β h μ * Real.sqrt (-μ) ∧
      h - omega0Param α β h = α * s0Param α β h μ * Real.sqrt (-μ) := by
  have hκ : Real.sqrt (-μ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have h1α : 1 + α ^ 2 ≠ 0 := by positivity
  rw [s0Param_apply, omega0Param_apply]
  constructor <;> (field_simp [hκ, h1α]; ring)

/-- For $\mu < 0$, the north-pole chart discriminant at $c_p = 0$ and $(s_0, \Omega_0)$ is the
exact square $(s_0 - \mathrm{i}(\alpha s_0 + 2 \sqrt{-\mu}))^2$. -/
theorem chartDiscr_zero_s0Param {α β h μ : ℝ} (hμ : μ < 0) :
    chartDiscr α β 0 h μ (s0Param α β h μ) (omega0Param α β h) 0 =
      ((s0Param α β h μ : ℂ) -
        Complex.I * ((α * s0Param α β h μ + 2 * Real.sqrt (-μ) : ℝ) : ℂ)) ^ 2 := by
  obtain ⟨hrel1, hrel2⟩ := s0Param_omega0Param_relations (α := α) (β := β) (h := h) hμ
  have hμ_c : (μ : ℂ) + (Real.sqrt (-μ) : ℂ) ^ 2 = 0 := by
    exact_mod_cast (by rw [Real.sq_sqrt (by linarith)]; ring : μ + Real.sqrt (-μ) ^ 2 = 0)
  simp only [chartDiscr_apply, chartA_apply, Real.cos_zero, chartC_apply, chartB_apply,
    mul_zero, sub_zero, div_one]
  rw [hrel1, hrel2]
  push_cast
  linear_combination 4 * hμ_c -
    ((α : ℂ) ^ 2 * (s0Param α β h μ : ℂ) ^ 2 +
      4 * (α : ℂ) * (s0Param α β h μ : ℂ) * (Real.sqrt (-μ) : ℂ) +
      4 * (Real.sqrt (-μ) : ℂ) ^ 2 + (s0Param α β h μ : ℂ) ^ 2) * Complex.I_sq

/-- For $\mu < 0$, the south-pole chart discriminant at $c_p = 0$ and $(s_0, \Omega_0)$ is the
exact square $(s_0 - \mathrm{i}(\alpha s_0 - 2 \sqrt{-\mu}))^2$. -/
theorem chartDiscr_pi_s0Param {α β h μ : ℝ} (hμ : μ < 0) :
    chartDiscr α β 0 h μ (s0Param α β h μ) (omega0Param α β h) Real.pi =
      ((s0Param α β h μ : ℂ) -
        Complex.I * ((α * s0Param α β h μ - 2 * Real.sqrt (-μ) : ℝ) : ℂ)) ^ 2 := by
  obtain ⟨hrel1, hrel2⟩ := s0Param_omega0Param_relations (α := α) (β := β) (h := h) hμ
  have hμ_c : (μ : ℂ) + (Real.sqrt (-μ) : ℂ) ^ 2 = 0 := by
    exact_mod_cast (by rw [Real.sq_sqrt (by linarith)]; ring : μ + Real.sqrt (-μ) ^ 2 = 0)
  simp only [chartDiscr_apply, chartA_apply, Real.cos_pi, neg_neg, chartC_apply, chartB_apply,
    mul_zero, sub_zero, div_one]
  rw [hrel1, hrel2]
  push_cast
  linear_combination 4 * hμ_c -
    ((α : ℂ) ^ 2 * (s0Param α β h μ : ℂ) ^ 2 -
      4 * (α : ℂ) * (s0Param α β h μ : ℂ) * (Real.sqrt (-μ) : ℂ) +
      4 * (Real.sqrt (-μ) : ℂ) ^ 2 + (s0Param α β h μ : ℂ) ^ 2) * Complex.I_sq

/-- Unified north-pole square-root parameter $\gamma^0 = s_0 - \mathrm{i}(\alpha s_0 +
2\sqrt{-\mu})$ across all right-moving regimes ($\alpha > 0$, $\mu < 0$, $\beta / \alpha < h$). -/
theorem gamma0_s0Param {α β h μ : ℝ} (hα : 0 < α) (hμ : μ < 0) (hh : β / α < h) :
    gamma0 α β 0 h μ (s0Param α β h μ) (omega0Param α β h) =
      (s0Param α β h μ : ℂ) -
        Complex.I * ((α * s0Param α β h μ + 2 * Real.sqrt (-μ) : ℝ) : ℂ) := by
  rw [← chartGamma_zero, chartGamma_apply, chartDiscr_zero_s0Param hμ, one_div]
  refine Complex.sq_cpow_two_inv ?_
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, one_mul, sub_self, sub_zero]
  exact (s0Param_pos_iff hα hμ).mpr hh

/-- Unified south-pole square-root parameter $\gamma^\pi = s_0 - \mathrm{i}(\alpha s_0 -
2\sqrt{-\mu})$ across the codimension-2, center, and codimension-0 regimes ($\alpha > 0$,
$\mu < 0$, $\beta / \alpha < h$). -/
theorem gammaPi_s0Param {α β h μ : ℝ} (hα : 0 < α) (hμ : μ < 0) (hh : β / α < h) :
    gammaPi α β 0 h μ (s0Param α β h μ) (omega0Param α β h) =
      (s0Param α β h μ : ℂ) -
        Complex.I * ((α * s0Param α β h μ - 2 * Real.sqrt (-μ) : ℝ) : ℂ) := by
  rw [← chartGamma_pi, chartGamma_apply, chartDiscr_pi_s0Param hμ, one_div]
  refine Complex.sq_cpow_two_inv ?_
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, one_mul, sub_self, sub_zero]
  exact (s0Param_pos_iff hα hμ).mpr hh

/-- Complex north-pole saddle equilibrium $z^0_- = \sqrt{-\mu}$ at $(s_0, \Omega_0)$ for
$\alpha > 0$, $\mu < 0$, and $\beta / \alpha < h$. -/
theorem z0Minus_s0Param {α β h μ : ℝ} (hα : 0 < α) (hμ : μ < 0) (hh : β / α < h) :
    z0Minus α β 0 h μ (s0Param α β h μ) (omega0Param α β h) = (Real.sqrt (-μ) : ℂ) := by
  rw [z0Minus_apply, gamma0_s0Param hα hμ hh, chartB_apply]
  push_cast
  linear_combination -((α : ℂ) * (s0Param α β h μ : ℂ) + 2 * (Real.sqrt (-μ) : ℂ)) / 2 *
    Complex.I_sq

/-- Complex north-pole sink equilibrium $z^0_+ = -(\alpha s_0 + \sqrt{-\mu}) - \mathrm{i} s_0$ at
$(s_0, \Omega_0)$ for $\alpha > 0$, $\mu < 0$, and $\beta / \alpha < h$. -/
theorem z0Plus_s0Param {α β h μ : ℝ} (hα : 0 < α) (hμ : μ < 0) (hh : β / α < h) :
    z0Plus α β 0 h μ (s0Param α β h μ) (omega0Param α β h) =
      -((α * s0Param α β h μ + Real.sqrt (-μ) : ℝ) : ℂ) -
        Complex.I * (s0Param α β h μ : ℂ) := by
  rw [z0Plus_apply, gamma0_s0Param hα hμ hh, chartB_apply]
  push_cast
  linear_combination ((α : ℂ) * (s0Param α β h μ : ℂ) + 2 * (Real.sqrt (-μ) : ℂ)) / 2 *
    Complex.I_sq

/-- Complex south-pole equilibrium $z^\pi_- = \sqrt{-\mu}$ at $(s_0, \Omega_0)$ for $\alpha > 0$,
$\mu < 0$, and $\beta / \alpha < h$. -/
theorem zPiMinus_s0Param {α β h μ : ℝ} (hα : 0 < α) (hμ : μ < 0) (hh : β / α < h) :
    zPiMinus α β 0 h μ (s0Param α β h μ) (omega0Param α β h) = (Real.sqrt (-μ) : ℂ) := by
  rw [zPiMinus_apply, gammaPi_s0Param hα hμ hh, chartB_apply]
  push_cast
  linear_combination ((α : ℂ) * (s0Param α β h μ : ℂ) - 2 * (Real.sqrt (-μ) : ℂ)) / 2 *
    Complex.I_sq

/-- Complex south-pole equilibrium $z^\pi_+ = (\alpha s_0 - \sqrt{-\mu}) + \mathrm{i} s_0$ at
$(s_0, \Omega_0)$ for $\alpha > 0$, $\mu < 0$, and $\beta / \alpha < h$. -/
theorem zPiPlus_s0Param {α β h μ : ℝ} (hα : 0 < α) (hμ : μ < 0) (hh : β / α < h) :
    zPiPlus α β 0 h μ (s0Param α β h μ) (omega0Param α β h) =
      ((α * s0Param α β h μ - Real.sqrt (-μ) : ℝ) : ℂ) +
        Complex.I * (s0Param α β h μ : ℂ) := by
  rw [zPiPlus_apply, gammaPi_s0Param hα hμ hh, chartB_apply]
  push_cast
  linear_combination -((α : ℂ) * (s0Param α β h μ : ℂ) - 2 * (Real.sqrt (-μ) : ℂ)) / 2 *
    Complex.I_sq

/-- Asymptotic north-pole equilibrium $E^0 = Z^0_-|_{(s_0, \Omega_0)} = (0, \sqrt{-\mu}, 0)$ for
$\alpha > 0$, $\mu < 0$, and $\beta / \alpha < h$. -/
theorem Z0Minus_s0Param {α β h μ : ℝ} (hα : 0 < α) (hμ : μ < 0) (hh : β / α < h) :
    Z0Minus α β 0 h μ (s0Param α β h μ) (omega0Param α β h) = (0, Real.sqrt (-μ), 0) := by
  rw [Z0Minus_apply, z0Minus_s0Param hα hμ hh]
  simp

/-- Asymptotic south-pole equilibrium $E^\pi = Z^\pi_-|_{(s_0, \Omega_0)} = (\pi, \sqrt{-\mu}, 0)$
for $\alpha > 0$, $\mu < 0$, and $\beta / \alpha < h$. -/
theorem ZPiMinus_s0Param {α β h μ : ℝ} (hα : 0 < α) (hμ : μ < 0) (hh : β / α < h) :
    ZPiMinus α β 0 h μ (s0Param α β h μ) (omega0Param α β h) = (Real.pi, Real.sqrt (-μ), 0) := by
  rw [ZPiMinus_apply, zPiMinus_s0Param hα hμ hh]
  simp

/-- For $\alpha > 0$, $\mu < 0$, and $\beta / \alpha < h$, the explicit profile `homDWProfile μ 1`
converges in $\mathbb{R}^3$ to $E^0 = Z^0_-$ at $-\infty$ and to $E^\pi = Z^\pi_-$ at $+\infty$. -/
theorem homDWProfile_one_tendsto_Z0Minus_ZPiMinus {α β h μ : ℝ}
    (hα : 0 < α) (hμ : μ < 0) (hh : β / α < h) :
    Tendsto (homDWProfile μ 1) atBot
        (𝓝 (Z0Minus α β 0 h μ (s0Param α β h μ) (omega0Param α β h))) ∧
      Tendsto (homDWProfile μ 1) atTop
        (𝓝 (ZPiMinus α β 0 h μ (s0Param α β h μ) (omega0Param α β h))) := by
  obtain ⟨hr, _⟩ := homDWProfile_one_isRightDomainWall (α := α) (β := β) (h := h) hμ
  rw [isRightDomainWall_iff] at hr
  obtain ⟨_, _, hbot, htop⟩ := hr
  rw [Z0Minus_s0Param hα hμ hh, ZPiMinus_s0Param hα hμ hh]
  have hp : ∀ ξ, (homDWProfile μ 1 ξ).2 = (Real.sqrt (-μ), 0) := fun ξ ↦ by
    simp [homDWProfile_apply]
  refine ⟨hbot.prodMk_nhds ?_, htop.prodMk_nhds ?_⟩ <;>
    simpa only [funext hp] using tendsto_const_nhds

/-- In-chart eigenvalue $-\mathrm{i}\gamma^0 = (-\alpha s_0 - 2\sqrt{-\mu}) - \mathrm{i} s_0$ at
$E^0 = Z^0_-$ for $\alpha > 0$, $\mu < 0$, and $\beta / \alpha < h$. -/
theorem neg_I_mul_gamma0_s0Param {α β h μ : ℝ} (hα : 0 < α) (hμ : μ < 0) (hh : β / α < h) :
    -Complex.I * gamma0 α β 0 h μ (s0Param α β h μ) (omega0Param α β h) =
      ((-α * s0Param α β h μ - 2 * Real.sqrt (-μ) : ℝ) : ℂ) -
        Complex.I * (s0Param α β h μ : ℂ) := by
  rw [gamma0_s0Param hα hμ hh]
  push_cast
  linear_combination ((α : ℂ) * (s0Param α β h μ : ℂ) + 2 * (Real.sqrt (-μ) : ℂ)) * Complex.I_sq

/-- In-chart eigenvalue $-\mathrm{i}\gamma^\pi = (-\alpha s_0 + 2\sqrt{-\mu}) - \mathrm{i} s_0$ at
$E^\pi = Z^\pi_-$ for $\alpha > 0$, $\mu < 0$, and $\beta / \alpha < h$. -/
theorem neg_I_mul_gammaPi_s0Param {α β h μ : ℝ} (hα : 0 < α) (hμ : μ < 0) (hh : β / α < h) :
    -Complex.I * gammaPi α β 0 h μ (s0Param α β h μ) (omega0Param α β h) =
      ((-α * s0Param α β h μ + 2 * Real.sqrt (-μ) : ℝ) : ℂ) -
        Complex.I * (s0Param α β h μ : ℂ) := by
  rw [gammaPi_s0Param hα hμ hh]
  push_cast
  linear_combination ((α : ℂ) * (s0Param α β h μ : ℂ) - 2 * (Real.sqrt (-μ) : ℂ)) * Complex.I_sq

/-- For $\alpha > 0$, $\mu < 0$, and $\beta / \alpha \le h$ ($s_0 \ge 0$), the north-pole chart
never has a neutral center at $(s_0, \Omega_0)$ ($\mathrm{Im}\,\gamma^0 \neq 0$). -/
theorem gamma0_s0Param_im_ne_zero {α β h μ : ℝ} (hα : 0 < α) (hμ : μ < 0) (hh : β / α ≤ h) :
    (gamma0 α β 0 h μ (s0Param α β h μ) (omega0Param α β h)).im ≠ 0 := by
  have hκ : 0 < Real.sqrt (-μ) := Real.sqrt_pos.mpr (by linarith)
  rcases eq_or_lt_of_le hh with rfl | hh_lt
  · have hs0 : s0Param α β (β / α) μ = 0 := (s0Param_eq_zero_iff hα hμ).mpr rfl
    rw [← chartGamma_zero, chartGamma_apply, chartDiscr_zero_s0Param hμ, hs0]
    have hsq : (((0 : ℝ) : ℂ) -
        Complex.I * ((α * 0 + 2 * Real.sqrt (-μ) : ℝ) : ℂ)) ^ 2 =
          ((2 * Real.sqrt (-μ) : ℝ) * Complex.I) ^ 2 := by
      push_cast
      linear_combination (0 : ℂ) * Complex.I_sq
    rw [hsq, one_div, Complex.pow_cpow_ofNat_inv]
    · simp [hκ.ne']
    · rw [Complex.arg_real_mul Complex.I (by positivity), Complex.arg_I]
      norm_num; exact Real.pi_pos
    · rw [Complex.arg_real_mul Complex.I (by positivity), Complex.arg_I]
  · rw [gamma0_s0Param hα hμ hh_lt]
    have hs0_pos : 0 < s0Param α β h μ := (s0Param_pos_iff hα hμ).mpr hh_lt
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub]
    linarith [mul_pos hα hs0_pos]

/-- Value of $s_0$ at the upper bifurcation threshold $h^\ast$:
$s_0(\alpha, \beta, h^\ast, \mu) = \frac{2\sqrt{-\mu}}{\alpha}$. -/
theorem s0Param_hUpperThreshold {α β μ : ℝ} (hα : 0 < α) (hμ : μ < 0) :
    s0Param α β (hUpperThreshold α β μ) μ = 2 * Real.sqrt (-μ) / α := by
  have hκ : Real.sqrt (-μ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hκ_sq : Real.sqrt (-μ) ^ 2 = -μ := Real.sq_sqrt (by linarith)
  have h1α : 1 + α ^ 2 ≠ 0 := by positivity
  rw [s0Param_apply, hUpperThreshold_apply]
  field_simp [hα.ne', hκ, h1α]
  rw [hκ_sq]; ring

/-- Value of $s_0$ at the lower bifurcation threshold $h_\ast$:
$s_0(\alpha, \beta, h_\ast, \mu) = -\frac{2\sqrt{-\mu}}{\alpha}$. -/
theorem s0Param_hLowerThreshold {α β μ : ℝ} (hα : 0 < α) (hμ : μ < 0) :
    s0Param α β (hLowerThreshold α β μ) μ = -2 * Real.sqrt (-μ) / α := by
  have hκ : Real.sqrt (-μ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hκ_sq : Real.sqrt (-μ) ^ 2 = -μ := Real.sq_sqrt (by linarith)
  have h1α : 1 + α ^ 2 ≠ 0 := by positivity
  rw [s0Param_apply, hLowerThreshold_apply]
  field_simp [hα.ne', hκ, h1α]
  rw [hκ_sq]; ring

/-- Value of $\Omega_0$ at the upper bifurcation threshold $h^\ast$:
$\Omega_0(\alpha, \beta, h^\ast) = \frac{\beta}{\alpha} - \frac{2\mu}{\alpha^2}$. -/
theorem omega0Param_hUpperThreshold {α β μ : ℝ} (hα : α ≠ 0) :
    omega0Param α β (hUpperThreshold α β μ) = β / α - 2 * μ / α ^ 2 := by
  have h1α : 1 + α ^ 2 ≠ 0 := by positivity
  rw [omega0Param_apply, hUpperThreshold_apply]
  field_simp [hα, h1α]
  ring

/-- Value of $\Omega_0$ at the zero-velocity threshold $h = \beta / \alpha$:
$\Omega_0(\alpha, \beta, \beta / \alpha) = \beta / \alpha$. -/
theorem omega0Param_beta_div_alpha {α β : ℝ} (hα : α ≠ 0) :
    omega0Param α β (β / α) = β / α := by
  have h1α : 1 + α ^ 2 ≠ 0 := by positivity
  rw [omega0Param_apply]
  field_simp [hα, h1α]

private lemma omega0Param_strictMono (α β : ℝ) : StrictMono (fun h ↦ omega0Param α β h) := by
  intro h₁ h₂ hh
  simp only [omega0Param_apply]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- Codimension-0 regime characterization in terms of velocity: $h > h^\ast$ if and only if
$s_0 > \frac{2\sqrt{-\mu}}{\alpha}$. -/
theorem codim0_iff_s0Param {α β h μ : ℝ} (hα : 0 < α) (hμ : μ < 0) :
    hUpperThreshold α β μ < h ↔ 2 * Real.sqrt (-μ) / α < s0Param α β h μ := by
  rw [← s0Param_hUpperThreshold hα hμ]
  exact (s0Param_strictMono hα hμ).lt_iff_lt.symm

/-- Codimension-0 regime characterization in terms of precession frequency: $h > h^\ast$ if and
only if $\Omega_0 > \frac{\beta}{\alpha} - \frac{2\mu}{\alpha^2}$. -/
theorem codim0_iff_omega0Param {α β h μ : ℝ} (hα : 0 < α) :
    hUpperThreshold α β μ < h ↔ β / α - 2 * μ / α ^ 2 < omega0Param α β h := by
  rw [← omega0Param_hUpperThreshold hα.ne']
  exact (omega0Param_strictMono α β).lt_iff_lt.symm

/-- Center-case threshold characterization in terms of velocity: $h = h^\ast$ if and only if
$s_0 = \frac{2\sqrt{-\mu}}{\alpha}$. -/
theorem center_iff_s0Param {α β h μ : ℝ} (hα : 0 < α) (hμ : μ < 0) :
    h = hUpperThreshold α β μ ↔ s0Param α β h μ = 2 * Real.sqrt (-μ) / α := by
  rw [← s0Param_hUpperThreshold hα hμ]
  exact (s0Param_strictMono hα hμ).injective.eq_iff.symm

/-- Center-case threshold characterization in terms of precession frequency: $h = h^\ast$ if and
only if $\Omega_0 = \frac{\beta}{\alpha} - \frac{2\mu}{\alpha^2}$. -/
theorem center_iff_omega0Param {α β h μ : ℝ} (hα : 0 < α) :
    h = hUpperThreshold α β μ ↔ omega0Param α β h = β / α - 2 * μ / α ^ 2 := by
  rw [← omega0Param_hUpperThreshold hα.ne']
  exact (omega0Param_strictMono α β).injective.eq_iff.symm

/-- Codimension-2 regime characterization in terms of velocity: $\frac{\beta}{\alpha} \le h <
h^\ast$ if and only if $0 \le s_0 < \frac{2\sqrt{-\mu}}{\alpha}$. -/
theorem codim2_iff_s0Param {α β h μ : ℝ} (hα : 0 < α) (hμ : μ < 0) :
    (β / α ≤ h ∧ h < hUpperThreshold α β μ) ↔
      (0 ≤ s0Param α β h μ ∧ s0Param α β h μ < 2 * Real.sqrt (-μ) / α) := by
  rw [s0Param_nonneg_iff hα hμ, ← s0Param_hUpperThreshold hα hμ,
    (s0Param_strictMono hα hμ).lt_iff_lt]

/-- Codimension-2 regime characterization in terms of precession frequency: $\frac{\beta}{\alpha}
\le h < h^\ast$ if and only if $\frac{\beta}{\alpha} \le \Omega_0 < \frac{\beta}{\alpha} -
\frac{2\mu}{\alpha^2}$. -/
theorem codim2_iff_omega0Param {α β h μ : ℝ} (hα : 0 < α) :
    (β / α ≤ h ∧ h < hUpperThreshold α β μ) ↔
      (β / α ≤ omega0Param α β h ∧ omega0Param α β h < β / α - 2 * μ / α ^ 2) := by
  rw [← omega0Param_hUpperThreshold hα.ne', (omega0Param_strictMono α β).lt_iff_lt]
  refine and_congr_left fun _ ↦ ?_
  conv_rhs => rw [← omega0Param_beta_div_alpha (β := β) hα.ne']
  exact (omega0Param_strictMono α β).le_iff_le.symm

/-- Sign of $\mathrm{Im}\,\gamma^\pi$ across the three bifurcation regimes for $\alpha > 0$,
$\mu < 0$, and $\beta / \alpha < h$. -/
theorem gammaPi_s0Param_im_sign_iff {α β h μ : ℝ} (hα : 0 < α) (hμ : μ < 0) (hh : β / α < h) :
    ((gammaPi α β 0 h μ (s0Param α β h μ) (omega0Param α β h)).im < 0 ↔
        hUpperThreshold α β μ < h) ∧
      ((gammaPi α β 0 h μ (s0Param α β h μ) (omega0Param α β h)).im = 0 ↔
        h = hUpperThreshold α β μ) ∧
      (0 < (gammaPi α β 0 h μ (s0Param α β h μ) (omega0Param α β h)).im ↔
        h < hUpperThreshold α β μ) := by
  rw [gammaPi_s0Param hα hμ hh]
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub]
  refine ⟨?_, ?_, ?_⟩
  · rw [codim0_iff_s0Param hα hμ, div_lt_iff₀ hα, mul_comm _ α, neg_lt_zero, sub_pos]
  · rw [center_iff_s0Param hα hμ, neg_eq_zero, sub_eq_zero, eq_div_iff hα.ne', mul_comm]
  · conv_rhs => rw [← (s0Param_strictMono (β := β) hα hμ).lt_iff_lt, s0Param_hUpperThreshold hα hμ]
    rw [lt_div_iff₀ hα, mul_comm, neg_pos, sub_neg]

/-- PDE essential-spectrum stability curve $\Gamma^+(\alpha, \beta, h, \mu) =
\frac{\beta / \alpha}{h - \mu} - 1$ for the north-pole state $e_3$. -/
noncomputable def stabilityCurvePlus (α β h μ : ℝ) : ℝ :=
  (β / α) / (h - μ) - 1

/-- PDE essential-spectrum stability curve $\Gamma^-(\alpha, \beta, h, \mu) =
1 - \frac{\beta / \alpha}{h + \mu}$ for the south-pole state $-e_3$. -/
noncomputable def stabilityCurveMinus (α β h μ : ℝ) : ℝ :=
  1 - (β / α) / (h + μ)

theorem stabilityCurvePlus_def :
    stabilityCurvePlus = fun α β h μ : ℝ ↦ (β / α) / (h - μ) - 1 := by rfl
theorem stabilityCurveMinus_def :
    stabilityCurveMinus = fun α β h μ : ℝ ↦ 1 - (β / α) / (h + μ) := by rfl
@[simp] theorem stabilityCurvePlus_apply (α β h μ : ℝ) :
    stabilityCurvePlus α β h μ = (β / α) / (h - μ) - 1 := by rfl
@[simp] theorem stabilityCurveMinus_apply (α β h μ : ℝ) :
    stabilityCurveMinus α β h μ = 1 - (β / α) / (h + μ) := by rfl

/-- In the physical domain $h > |\mu|$ where both denominators $h \mp \mu$ are strictly positive,
the stability curves $\Gamma^+$ and $\Gamma^-$ intersect if and only if
$h = \frac{\beta}{2\alpha} + \sqrt{\frac{\beta^2}{4\alpha^2} + \mu^2}$. -/
theorem stabilityCurvePlus_eq_stabilityCurveMinus_iff {α β h μ : ℝ} (hh : |μ| < h) :
    stabilityCurvePlus α β h μ = stabilityCurveMinus α β h μ ↔
      h = β / (2 * α) + Real.sqrt (β ^ 2 / (4 * α ^ 2) + μ ^ 2) := by
  have hm_sub : 0 < h - μ := by linarith [le_abs_self μ]
  have hm_add : 0 < h + μ := by linarith [neg_le_abs μ]
  have hh_pos : 0 < h := lt_of_le_of_lt (abs_nonneg μ) hh
  have hhalf_ba : 2 * (β / (2 * α)) = β / α := by
    rw [← mul_div_assoc, mul_div_mul_left β α two_ne_zero]
  have hsq_ba : (β / (2 * α)) ^ 2 = β ^ 2 / (4 * α ^ 2) := by rw [div_pow]; ring
  rw [stabilityCurvePlus_apply, stabilityCurveMinus_apply]
  constructor
  · intro heq
    have hquad : h ^ 2 - (β / α) * h - μ ^ 2 = 0 := by
      field_simp [hm_sub.ne', hm_add.ne'] at heq
      linarith
    have hcomp_sq : (h - β / (2 * α)) ^ 2 = β ^ 2 / (4 * α ^ 2) + μ ^ 2 := by
      rw [← hsq_ba]
      rw [← hhalf_ba] at hquad
      linear_combination hquad
    have hdiff_pos : 0 ≤ h - β / (2 * α) := by
      have h2h : 2 * h * (h - β / (2 * α)) = h ^ 2 + μ ^ 2 := by
        rw [← hhalf_ba] at hquad
        linarith
      have hpos_rhs : 0 < 2 * h * (h - β / (2 * α)) := by
        rw [h2h]; nlinarith [sq_pos_of_pos hh_pos, sq_nonneg μ]
      nlinarith
    have hsqrt_eq := congrArg Real.sqrt hcomp_sq
    rw [Real.sqrt_sq hdiff_pos] at hsqrt_eq
    linarith
  · intro h_eq
    have hcomp_sq : (h - β / (2 * α)) ^ 2 = β ^ 2 / (4 * α ^ 2) + μ ^ 2 := by
      have hd : h - β / (2 * α) = Real.sqrt (β ^ 2 / (4 * α ^ 2) + μ ^ 2) := by linarith
      rw [hd, Real.sq_sqrt (by positivity)]
    have hquad : h ^ 2 - (β / α) * h - μ ^ 2 = 0 := by
      rw [← hsq_ba] at hcomp_sq
      rw [← hhalf_ba]
      linear_combination hcomp_sq
    field_simp [hm_sub.ne', hm_add.ne']
    linarith

/-- For $\alpha > 0$ and $\beta > 0$, the intersection point
$h = \frac{\beta}{2\alpha} + \sqrt{\frac{\beta^2}{4\alpha^2} + \mu^2}$ strictly exceeds $|\mu|$. -/
theorem abs_lt_stabilityCurve_intersect {α β μ : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    |μ| < β / (2 * α) + Real.sqrt (β ^ 2 / (4 * α ^ 2) + μ ^ 2) := by
  have h1 : |μ| ≤ Real.sqrt (β ^ 2 / (4 * α ^ 2) + μ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [show 0 ≤ β ^ 2 / (4 * α ^ 2) by positivity])
  have h2 : 0 < β / (2 * α) := by positivity
  linarith

/-- In the easy-axis regime ($\alpha > 0$, $\mu < 0$), the center-case threshold $h^\ast$ strictly
exceeds the $-e_3$ destabilization threshold $\beta / \alpha - \mu$. -/
theorem beta_div_alpha_sub_mu_lt_hUpperThreshold {α β μ : ℝ} (hα : 0 < α) (hμ : μ < 0) :
    β / α - μ < hUpperThreshold α β μ := by
  rw [hUpperThreshold_apply]
  have hterm : 0 < -2 * μ / α ^ 2 := div_pos (by linarith) (sq_pos_of_pos hα)
  have hexpand : β / α - 2 * μ / α ^ 2 * (1 + α ^ 2) =
      (β / α - μ) + (-2 * μ / α ^ 2 - μ) := by
    field_simp [hα.ne']; ring
  linarith

/-- For $\alpha > 0$, $\beta \ge 0$, and $\mu < 0$, the denominator $h^\ast + \mu$ of $\Gamma^-$
at $h = h^\ast$ is strictly positive and $\Gamma^-(h^\ast) > 0$. -/
theorem stabilityCurveMinus_hUpperThreshold_pos {α β μ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hμ : μ < 0) :
    0 < hUpperThreshold α β μ + μ ∧
      0 < stabilityCurveMinus α β (hUpperThreshold α β μ) μ := by
  have hlt := beta_div_alpha_sub_mu_lt_hUpperThreshold (β := β) hα hμ
  have hba : 0 ≤ β / α := div_nonneg hβ hα.le
  have hden : 0 < hUpperThreshold α β μ + μ := by linarith
  refine ⟨hden, ?_⟩
  rw [stabilityCurveMinus_apply, sub_pos, div_lt_one hden]
  linarith

/-- For $\alpha > 0$, $\beta \ge 0$, and $\mu < 0$, the south-pole stability curve $\Gamma^-$ does
not intersect the line $c_p = 0$ at the center-case field $h = h^\ast$. -/
theorem stabilityCurveMinus_hUpperThreshold_ne_zero {α β μ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hμ : μ < 0) :
    stabilityCurveMinus α β (hUpperThreshold α β μ) μ ≠ 0 :=
  (stabilityCurveMinus_hUpperThreshold_pos hα hβ hμ).2.ne'

end Papers.arxiv_1907_07470

end
