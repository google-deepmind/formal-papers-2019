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

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_1907_07470.Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Domain Walls, Symmetries, Blow-Up Chart Parameters, and Explicit Profiles

This module defines right- and left-connecting domain walls, homogeneity and flatness predicates,
translation and spatial-reflection symmetries, complex Riccati parameters and asymptotic equilibria
on the blow-up charts $\{\theta = 0\}$ and $\{\theta = \pi\}$, chart Hamiltonians, bifurcation
thresholds $h_\ast < h^\ast$, and the explicit arctangent homogeneous domain wall family for
`arXiv:1907.07470v2`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_07470.IsRightDomainWall`, `IsLeftDomainWall`, `IsDomainWall`,
  `IsHomogeneousDomainWall`, `IsInhomogeneousDomainWall`, `HasAbsLimitInExtReal`,
  `IsFlatDomainWall`, `IsNonFlatDomainWall`, `translateSol`, `spatialReflectSol`: domain wall
  classes and translation/reflection symmetries.
* `Papers.arxiv_1907_07470.chartA`, `chartB`, `chartC`, `chartDiscr`, `chartGamma`,
  `chartEquilPlus`, `chartEquilMinus`, `Z0Plus`, `Z0Minus`, `ZPiPlus`, `ZPiMinus`, `betaMinus`,
  `betaPlus`, `hamiltonianZero`, `hamiltonianPi`, `hamiltonianPiDiff`, `hLowerThreshold`,
  `hUpperThreshold`, `s0Param`, `omega0Param`, `homDWProfile`: blow-up chart complex parameters,
  asymptotic equilibria, chart Hamiltonians, bifurcation thresholds, and the explicit arctangent
  homogeneous domain wall family.
-/

public section

namespace Papers.arxiv_1907_07470

open Filter Topology

private lemma hasDerivAt_comp_real {f g : ℝ → ℝ} {f' g' x y : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' x) (hy : g x = y := by rfl) :
    HasDerivAt (fun z ↦ f (g z)) (f' * g') x := by
  subst hy; exact HasDerivAt.comp x hf hg

private lemma hasDerivAt_const_mul_id (c t : ℝ) :
    HasDerivAt (fun t' ↦ c * t') c t := by
  simpa using (hasDerivAt_id t).const_mul c

/-! ### 3. Domain Walls, Homogeneity, Flatness, and Symmetries -/

/-- Right-connecting domain wall: heteroclinic solution of the desingularized blow-up ODE with
$\theta(\xi) \in (0, \pi)$ connecting $\theta(-\infty) = 0$ to $\theta(+\infty) = \pi$. -/
def IsRightDomainWall (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) : Prop :=
  IsCoherent2Sol α β ccp h μ s Ω u ∧
    (∀ ξ, (u ξ).1 ∈ Set.Ioo 0 Real.pi) ∧
    Tendsto (fun ξ ↦ (u ξ).1) atBot (𝓝 0) ∧
    Tendsto (fun ξ ↦ (u ξ).1) atTop (𝓝 Real.pi)

theorem isRightDomainWall_def :
    IsRightDomainWall = fun (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) ↦
      IsCoherent2Sol α β ccp h μ s Ω u ∧ (∀ ξ, (u ξ).1 ∈ Set.Ioo 0 Real.pi) ∧
        Tendsto (fun ξ ↦ (u ξ).1) atBot (𝓝 0) ∧ Tendsto (fun ξ ↦ (u ξ).1) atTop (𝓝 Real.pi) :=
  by rfl
@[simp] theorem isRightDomainWall_iff (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) :
    IsRightDomainWall α β ccp h μ s Ω u ↔
      IsCoherent2Sol α β ccp h μ s Ω u ∧ (∀ ξ, (u ξ).1 ∈ Set.Ioo 0 Real.pi) ∧
        Tendsto (fun ξ ↦ (u ξ).1) atBot (𝓝 0) ∧ Tendsto (fun ξ ↦ (u ξ).1) atTop (𝓝 Real.pi) :=
  by rfl

/-- Left-connecting domain wall: heteroclinic solution of the desingularized blow-up ODE with
$\theta(\xi) \in (0, \pi)$ connecting $\theta(-\infty) = \pi$ to $\theta(+\infty) = 0$. -/
def IsLeftDomainWall (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) : Prop :=
  IsCoherent2Sol α β ccp h μ s Ω u ∧
    (∀ ξ, (u ξ).1 ∈ Set.Ioo 0 Real.pi) ∧
    Tendsto (fun ξ ↦ (u ξ).1) atBot (𝓝 Real.pi) ∧
    Tendsto (fun ξ ↦ (u ξ).1) atTop (𝓝 0)

theorem isLeftDomainWall_def :
    IsLeftDomainWall = fun (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) ↦
      IsCoherent2Sol α β ccp h μ s Ω u ∧ (∀ ξ, (u ξ).1 ∈ Set.Ioo 0 Real.pi) ∧
        Tendsto (fun ξ ↦ (u ξ).1) atBot (𝓝 Real.pi) ∧ Tendsto (fun ξ ↦ (u ξ).1) atTop (𝓝 0) :=
  by rfl
@[simp] theorem isLeftDomainWall_iff (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) :
    IsLeftDomainWall α β ccp h μ s Ω u ↔
      IsCoherent2Sol α β ccp h μ s Ω u ∧ (∀ ξ, (u ξ).1 ∈ Set.Ioo 0 Real.pi) ∧
        Tendsto (fun ξ ↦ (u ξ).1) atBot (𝓝 Real.pi) ∧ Tendsto (fun ξ ↦ (u ξ).1) atTop (𝓝 0) :=
  by rfl

/-- Domain wall: either a right-connecting ($0 \to \pi$) or left-connecting ($\pi \to 0$)
heteroclinic orbit between the blow-up charts. -/
def IsDomainWall (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) : Prop :=
  IsRightDomainWall α β ccp h μ s Ω u ∨ IsLeftDomainWall α β ccp h μ s Ω u

theorem isDomainWall_def :
    IsDomainWall = fun (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) ↦
      IsRightDomainWall α β ccp h μ s Ω u ∨ IsLeftDomainWall α β ccp h μ s Ω u := by rfl
@[simp] theorem isDomainWall_iff (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) :
    IsDomainWall α β ccp h μ s Ω u ↔
      IsRightDomainWall α β ccp h μ s Ω u ∨ IsLeftDomainWall α β ccp h μ s Ω u := by rfl

/-- Homogeneous domain wall: a domain wall whose local azimuthal wavenumber vanishes identically
($q \equiv 0$). -/
def IsHomogeneousDomainWall (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) : Prop :=
  IsDomainWall α β ccp h μ s Ω u ∧ ∀ ξ, (u ξ).2.2 = 0

theorem isHomogeneousDomainWall_def :
    IsHomogeneousDomainWall = fun (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) ↦
      IsDomainWall α β ccp h μ s Ω u ∧ ∀ ξ, (u ξ).2.2 = 0 := by rfl
@[simp] theorem isHomogeneousDomainWall_iff (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) :
    IsHomogeneousDomainWall α β ccp h μ s Ω u ↔
      IsDomainWall α β ccp h μ s Ω u ∧ ∀ ξ, (u ξ).2.2 = 0 := by rfl

/-- Inhomogeneous domain wall: a domain wall with non-identically-zero local wavenumber $q$. -/
def IsInhomogeneousDomainWall (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) : Prop :=
  IsDomainWall α β ccp h μ s Ω u ∧ ∃ ξ, (u ξ).2.2 ≠ 0

theorem isInhomogeneousDomainWall_def :
    IsInhomogeneousDomainWall = fun (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) ↦
      IsDomainWall α β ccp h μ s Ω u ∧ ∃ ξ, (u ξ).2.2 ≠ 0 := by rfl
@[simp] theorem isInhomogeneousDomainWall_iff (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) :
    IsInhomogeneousDomainWall α β ccp h μ s Ω u ↔
      IsDomainWall α β ccp h μ s Ω u ∧ ∃ ξ, (u ξ).2.2 ≠ 0 := by rfl

/-- Predicate expressing that $|f(\xi)|$ has a limit in $\mathbb{R} \cup \{+\infty\}$ along filter
`l`. -/
def HasAbsLimitInExtReal (f : ℝ → ℝ) (l : Filter ℝ) : Prop :=
  (∃ a : ℝ, Tendsto (fun ξ ↦ |f ξ|) l (𝓝 a)) ∨ Tendsto (fun ξ ↦ |f ξ|) l atTop

theorem hasAbsLimitInExtReal_def :
    HasAbsLimitInExtReal = fun (f : ℝ → ℝ) (l : Filter ℝ) ↦
      (∃ a : ℝ, Tendsto (fun ξ ↦ |f ξ|) l (𝓝 a)) ∨ Tendsto (fun ξ ↦ |f ξ|) l atTop := by rfl
@[simp] theorem hasAbsLimitInExtReal_iff (f : ℝ → ℝ) (l : Filter ℝ) :
    HasAbsLimitInExtReal f l ↔
      (∃ a : ℝ, Tendsto (fun ξ ↦ |f ξ|) l (𝓝 a)) ∨ Tendsto (fun ξ ↦ |f ξ|) l atTop := by rfl

/-- Flat domain wall: a domain wall whose local wavenumber $|q(\xi)|$ has a limit in
$\mathbb{R} \cup \{+\infty\}$ at both $\xi \to -\infty$ and $\xi \to +\infty$. -/
def IsFlatDomainWall (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) : Prop :=
  IsDomainWall α β ccp h μ s Ω u ∧
    HasAbsLimitInExtReal (fun ξ ↦ (u ξ).2.2) atBot ∧
    HasAbsLimitInExtReal (fun ξ ↦ (u ξ).2.2) atTop

theorem isFlatDomainWall_def :
    IsFlatDomainWall = fun (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) ↦
      IsDomainWall α β ccp h μ s Ω u ∧
        HasAbsLimitInExtReal (fun ξ ↦ (u ξ).2.2) atBot ∧
        HasAbsLimitInExtReal (fun ξ ↦ (u ξ).2.2) atTop := by rfl
@[simp] theorem isFlatDomainWall_iff (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) :
    IsFlatDomainWall α β ccp h μ s Ω u ↔
      IsDomainWall α β ccp h μ s Ω u ∧
        HasAbsLimitInExtReal (fun ξ ↦ (u ξ).2.2) atBot ∧
        HasAbsLimitInExtReal (fun ξ ↦ (u ξ).2.2) atTop := by rfl

/-- Non-flat domain wall: a domain wall for which $|q(\xi)|$ fails to have a limit in
$\mathbb{R} \cup \{+\infty\}$ at $-\infty$ or $+\infty$. -/
def IsNonFlatDomainWall (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) : Prop :=
  IsDomainWall α β ccp h μ s Ω u ∧
    ¬(HasAbsLimitInExtReal (fun ξ ↦ (u ξ).2.2) atBot ∧
      HasAbsLimitInExtReal (fun ξ ↦ (u ξ).2.2) atTop)

theorem isNonFlatDomainWall_def :
    IsNonFlatDomainWall = fun (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) ↦
      IsDomainWall α β ccp h μ s Ω u ∧
        ¬(HasAbsLimitInExtReal (fun ξ ↦ (u ξ).2.2) atBot ∧
          HasAbsLimitInExtReal (fun ξ ↦ (u ξ).2.2) atTop) := by rfl
@[simp] theorem isNonFlatDomainWall_iff (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) :
    IsNonFlatDomainWall α β ccp h μ s Ω u ↔
      IsDomainWall α β ccp h μ s Ω u ∧
        ¬(HasAbsLimitInExtReal (fun ξ ↦ (u ξ).2.2) atBot ∧
          HasAbsLimitInExtReal (fun ξ ↦ (u ξ).2.2) atTop) := by rfl

/-- Every homogeneous domain wall ($q \equiv 0$) is a flat domain wall. -/
theorem IsHomogeneousDomainWall.isFlatDomainWall {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hu : IsHomogeneousDomainWall α β ccp h μ s Ω u) :
    IsFlatDomainWall α β ccp h μ s Ω u := by
  obtain ⟨hdw, hq⟩ := hu
  exact ⟨hdw, Or.inl ⟨0, by simp [hq]⟩, Or.inl ⟨0, by simp [hq]⟩⟩

private lemma continuous_sphericalMag_zero :
    Continuous (fun θ : ℝ ↦ sphericalMag θ 0) := by
  simp_rw [sphericalMag_def]
  fun_prop

/-- For every domain wall, the unrotated meridian profile $m_0(\xi) = (\sin \theta(\xi), 0,
\cos \theta(\xi))$ converges to $\pm e_3$ as $\xi \to \mp \infty$. -/
theorem IsDomainWall.tendsto_sphericalMag_zero_poles {α β ccp h μ s Ω : ℝ}
    {u : ℝ → ℝ × ℝ × ℝ} (hu : IsDomainWall α β ccp h μ s Ω u) :
    (Tendsto (fun ξ ↦ sphericalMag (u ξ).1 0) atBot (𝓝 e3Vec) ∧
        Tendsto (fun ξ ↦ sphericalMag (u ξ).1 0) atTop (𝓝 (-e3Vec))) ∨
      (Tendsto (fun ξ ↦ sphericalMag (u ξ).1 0) atBot (𝓝 (-e3Vec)) ∧
        Tendsto (fun ξ ↦ sphericalMag (u ξ).1 0) atTop (𝓝 e3Vec)) := by
  rcases hu with ⟨_, _, hbot, htop⟩ | ⟨_, _, hbot, htop⟩
  · left
    have h1 := (continuous_sphericalMag_zero.tendsto 0).comp hbot
    have h2 := (continuous_sphericalMag_zero.tendsto Real.pi).comp htop
    rw [sphericalMag_zero] at h1; rw [sphericalMag_pi] at h2
    exact ⟨h1, h2⟩
  · right
    have h1 := (continuous_sphericalMag_zero.tendsto Real.pi).comp hbot
    have h2 := (continuous_sphericalMag_zero.tendsto 0).comp htop
    rw [sphericalMag_pi] at h1; rw [sphericalMag_zero] at h2
    exact ⟨h1, h2⟩

/-- Spatial translation $\xi \mapsto u(\xi + \xi_0)$ of a coherent-structure trajectory. -/
def translateSol (ξ₀ : ℝ) (u : ℝ → ℝ × ℝ × ℝ) (ξ : ℝ) : ℝ × ℝ × ℝ := u (ξ + ξ₀)

theorem translateSol_def :
    translateSol = fun (ξ₀ : ℝ) (u : ℝ → ℝ × ℝ × ℝ) (ξ : ℝ) ↦ u (ξ + ξ₀) := by rfl
@[simp] theorem translateSol_apply (ξ₀ : ℝ) (u : ℝ → ℝ × ℝ × ℝ) (ξ : ℝ) :
    translateSol ξ₀ u ξ = u (ξ + ξ₀) := by rfl

/-- Spatial translation preserves solutions of the desingularized blow-up ODE. -/
theorem IsCoherent2Sol.translate {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hu : IsCoherent2Sol α β ccp h μ s Ω u) (ξ₀ : ℝ) :
    IsCoherent2Sol α β ccp h μ s Ω (translateSol ξ₀ u) := by
  rw [isCoherent2Sol_iff] at hu ⊢
  intro ξ
  have hsh : HasDerivAt (fun η : ℝ ↦ η + ξ₀) 1 ξ := (hasDerivAt_id ξ).add_const ξ₀
  have hc : HasDerivAt (fun η ↦ u (η + ξ₀))
      ((1 : ℝ) • coherent2Field α β ccp h μ s Ω (u (ξ + ξ₀))) ξ :=
    (hu (ξ + ξ₀)).scomp ξ hsh
  rwa [one_smul] at hc

/-- Spatial reflection $(\theta(\xi), p(\xi), q(\xi)) \mapsto (\theta(-\xi), -p(-\xi), -q(-\xi))$
exchanging right-moving and left-moving domain walls while negating velocity $s \mapsto -s$. -/
noncomputable def spatialReflectSol (u : ℝ → ℝ × ℝ × ℝ) (ξ : ℝ) : ℝ × ℝ × ℝ :=
  ((u (-ξ)).1, -(u (-ξ)).2.1, -(u (-ξ)).2.2)

theorem spatialReflectSol_def :
    spatialReflectSol = fun (u : ℝ → ℝ × ℝ × ℝ) (ξ : ℝ) ↦
      ((u (-ξ)).1, -(u (-ξ)).2.1, -(u (-ξ)).2.2) := by rfl
@[simp] theorem spatialReflectSol_apply (u : ℝ → ℝ × ℝ × ℝ) (ξ : ℝ) :
    spatialReflectSol u ξ = ((u (-ξ)).1, -(u (-ξ)).2.1, -(u (-ξ)).2.2) := by rfl

@[simp] theorem spatialReflectSol_involutive (u : ℝ → ℝ × ℝ × ℝ) :
    spatialReflectSol (spatialReflectSol u) = u := by
  funext ξ; simp

private lemma isCoherent2Sol_spatialReflectSol {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hu : IsCoherent2Sol α β ccp h μ s Ω u) :
    IsCoherent2Sol α β ccp h μ (-s) Ω (spatialReflectSol u) := by
  rw [isCoherent2Sol_iff_components] at hu ⊢
  intro ξ
  obtain ⟨hθ, hp, hq⟩ := hu (-ξ)
  have hneg : HasDerivAt (fun η : ℝ ↦ -η) (-1) ξ := hasDerivAt_neg ξ
  refine ⟨?_, ?_, ?_⟩
  · have hc := hasDerivAt_comp_real hθ hneg
    change HasDerivAt (fun η ↦ (u (-η)).1) (Real.sin (u (-ξ)).1 * -(u (-ξ)).2.1) ξ
    convert hc using 1; ring
  · have hc := (hasDerivAt_comp_real hp hneg).neg
    change HasDerivAt (fun η ↦ -(u (-η)).2.1)
      (h - Ω - α * (-s) * -(u (-ξ)).2.1 + (-s) * -(u (-ξ)).2.2 -
        ((-(u (-ξ)).2.1) ^ 2 - (-(u (-ξ)).2.2) ^ 2 + μ) * Real.cos (u (-ξ)).1) ξ
    convert hc using 1; ring
  · have hc := (hasDerivAt_comp_real hq hneg).neg
    change HasDerivAt (fun η ↦ -(u (-η)).2.2)
      (α * Ω - β / (1 + ccp * Real.cos (u (-ξ)).1) - (-s) * -(u (-ξ)).2.1 -
        α * (-s) * -(u (-ξ)).2.2 - 2 * -(u (-ξ)).2.1 * -(u (-ξ)).2.2 * Real.cos (u (-ξ)).1) ξ
    convert hc using 1; ring

/-- Spatial reflection maps coherent ODE solutions at speed $s$ bijectively to coherent ODE
solutions at speed $-s$ with all other physical and frequency parameters unchanged. -/
theorem isCoherent2Sol_spatialReflectSol_iff (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) :
    IsCoherent2Sol α β ccp h μ (-s) Ω (spatialReflectSol u) ↔
      IsCoherent2Sol α β ccp h μ s Ω u := by
  refine ⟨fun hu ↦ ?_, isCoherent2Sol_spatialReflectSol⟩
  have h := isCoherent2Sol_spatialReflectSol hu
  rwa [neg_neg, spatialReflectSol_involutive] at h

/-- Spatial reflection maps right-connecting domain walls at speed $s$ bijectively to
left-connecting domain walls at speed $-s$. -/
theorem isLeftDomainWall_spatialReflectSol_iff (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) :
    IsLeftDomainWall α β ccp h μ (-s) Ω (spatialReflectSol u) ↔
      IsRightDomainWall α β ccp h μ s Ω u := by
  simp only [isLeftDomainWall_iff, isRightDomainWall_iff, isCoherent2Sol_spatialReflectSol_iff,
    spatialReflectSol_apply]
  refine and_congr_right fun _ ↦ ?_
  have heq : ((fun ξ ↦ (u (-ξ)).1) ∘ fun x : ℝ ↦ -x) = fun ξ ↦ (u ξ).1 :=
    funext fun ξ ↦ by simp
  constructor
  · rintro ⟨hmem, hbot, htop⟩
    refine ⟨fun ξ ↦ by simpa only [neg_neg] using hmem (-ξ), ?_, ?_⟩
    · have h := htop.comp tendsto_neg_atBot_atTop; rwa [heq] at h
    · have h := hbot.comp tendsto_neg_atTop_atBot; rwa [heq] at h
  · rintro ⟨hmem, hbot, htop⟩
    exact ⟨fun ξ ↦ hmem (-ξ), htop.comp tendsto_neg_atBot_atTop,
      hbot.comp tendsto_neg_atTop_atBot⟩

/-- Spatial reflection preserves flatness of domain walls under $s \mapsto -s$. -/
theorem isFlatDomainWall_spatialReflectSol_iff (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) :
    IsFlatDomainWall α β ccp h μ (-s) Ω (spatialReflectSol u) ↔
      IsFlatDomainWall α β ccp h μ s Ω u := by
  have hd : IsDomainWall α β ccp h μ (-s) Ω (spatialReflectSol u) ↔
      IsDomainWall α β ccp h μ s Ω u := by
    rw [isDomainWall_iff, isDomainWall_iff, isLeftDomainWall_spatialReflectSol_iff]
    have hr := (isLeftDomainWall_spatialReflectSol_iff α β ccp h μ (-s) Ω
      (spatialReflectSol u)).symm
    rw [neg_neg, spatialReflectSol_involutive] at hr
    rw [hr, or_comm]
  have hlim : ∀ f : ℝ → ℝ,
      HasAbsLimitInExtReal (fun ξ ↦ -(f (-ξ))) atBot ↔ HasAbsLimitInExtReal f atTop := by
    intro f
    have heq : ((fun ξ ↦ |f (-ξ)|) ∘ fun x : ℝ ↦ -x) = fun ξ ↦ |f ξ| :=
      funext fun ξ ↦ by simp
    simp only [hasAbsLimitInExtReal_iff, abs_neg]
    refine or_congr (exists_congr fun a ↦ ⟨fun h ↦ ?_, fun h ↦ h.comp tendsto_neg_atBot_atTop⟩)
      ⟨fun h ↦ ?_, fun h ↦ h.comp tendsto_neg_atBot_atTop⟩
    · have hc := h.comp tendsto_neg_atTop_atBot; rwa [heq] at hc
    · have hc := h.comp tendsto_neg_atTop_atBot; rwa [heq] at hc
  have hlim2 : ∀ f : ℝ → ℝ,
      HasAbsLimitInExtReal (fun ξ ↦ -(f (-ξ))) atTop ↔ HasAbsLimitInExtReal f atBot := by
    intro f
    have h := (hlim fun ξ ↦ -(f (-ξ))).symm
    simpa only [neg_neg] using h
  rw [isFlatDomainWall_iff, isFlatDomainWall_iff, hd]
  simp only [spatialReflectSol_apply]
  rw [hlim (fun ξ ↦ (u ξ).2.2), hlim2 (fun ξ ↦ (u ξ).2.2),
    and_comm (a := HasAbsLimitInExtReal _ _)]

/-! ### 4. Blow-Up Chart Complex Parameters, Hamiltonians, and Explicit Homogeneous Profiles -/

/-- Quadratic coefficient $A(\theta) = -\cos \theta$ of the scalar complex Riccati fiber equation
$z' = A z^2 + B z + C^\theta$. -/
noncomputable def chartA (θ : ℝ) : ℝ := -Real.cos θ

theorem chartA_def : chartA = fun θ : ℝ ↦ -Real.cos θ := by rfl
@[simp] theorem chartA_apply (θ : ℝ) : chartA θ = -Real.cos θ := by rfl

/-- Linear coefficient $B(\alpha, s) = -(\alpha + \mathrm{i}) s$ of the complex Riccati fiber
equation. -/
noncomputable def chartB (α s : ℝ) : ℂ := -(((α : ℂ) + Complex.I) * (s : ℂ))

theorem chartB_def : chartB = fun α s : ℝ ↦ -(((α : ℂ) + Complex.I) * (s : ℂ)) := by rfl
@[simp] theorem chartB_apply (α s : ℝ) : chartB α s = -(((α : ℂ) + Complex.I) * (s : ℂ)) := by rfl

/-- Constant term $C^\theta = (h - \Omega + A \mu) + \mathrm{i}(\alpha \Omega -
\frac{\beta}{1 - A c_p})$ of the complex Riccati fiber equation at fixed $\theta$. -/
noncomputable def chartC (α β ccp h μ Ω θ : ℝ) : ℂ :=
  ((h - Ω + chartA θ * μ : ℝ) : ℂ) +
    Complex.I * ((α * Ω - β / (1 - chartA θ * ccp) : ℝ) : ℂ)

theorem chartC_def :
    chartC = fun α β ccp h μ Ω θ : ℝ ↦
      ((h - Ω + chartA θ * μ : ℝ) : ℂ) +
        Complex.I * ((α * Ω - β / (1 - chartA θ * ccp) : ℝ) : ℂ) := by rfl
@[simp] theorem chartC_apply (α β ccp h μ Ω θ : ℝ) :
    chartC α β ccp h μ Ω θ =
      ((h - Ω + chartA θ * μ : ℝ) : ℂ) +
        Complex.I * ((α * Ω - β / (1 - chartA θ * ccp) : ℝ) : ℂ) := by rfl

/-- Complex discriminant $4 A(\theta) C^\theta - B^2$ of the Riccati fiber equation. -/
noncomputable def chartDiscr (α β ccp h μ s Ω θ : ℝ) : ℂ :=
  4 * (chartA θ : ℂ) * chartC α β ccp h μ Ω θ - chartB α s ^ 2

theorem chartDiscr_def :
    chartDiscr = fun α β ccp h μ s Ω θ : ℝ ↦
      4 * (chartA θ : ℂ) * chartC α β ccp h μ Ω θ - chartB α s ^ 2 := by rfl
@[simp] theorem chartDiscr_apply (α β ccp h μ s Ω θ : ℝ) :
    chartDiscr α β ccp h μ s Ω θ =
      4 * (chartA θ : ℂ) * chartC α β ccp h μ Ω θ - chartB α s ^ 2 := by rfl

/-- Principal complex square root $\gamma^\theta = (4 A C^\theta - B^2)^{1/2}$. -/
noncomputable def chartGamma (α β ccp h μ s Ω θ : ℝ) : ℂ :=
  chartDiscr α β ccp h μ s Ω θ ^ ((1 : ℂ) / 2)

theorem chartGamma_def :
    chartGamma = fun α β ccp h μ s Ω θ : ℝ ↦
      chartDiscr α β ccp h μ s Ω θ ^ ((1 : ℂ) / 2) := by rfl
theorem chartGamma_apply (α β ccp h μ s Ω θ : ℝ) :
    chartGamma α β ccp h μ s Ω θ = chartDiscr α β ccp h μ s Ω θ ^ ((1 : ℂ) / 2) := by rfl

/-- Upper fiber equilibrium $z^\theta_+ = -\frac{B}{2A} + \mathrm{i} \frac{\gamma^\theta}{2A}$. -/
noncomputable def chartEquilPlus (α β ccp h μ s Ω θ : ℝ) : ℂ :=
  -chartB α s / (2 * (chartA θ : ℂ)) +
    Complex.I * chartGamma α β ccp h μ s Ω θ / (2 * (chartA θ : ℂ))

theorem chartEquilPlus_def :
    chartEquilPlus = fun α β ccp h μ s Ω θ : ℝ ↦
      -chartB α s / (2 * (chartA θ : ℂ)) +
        Complex.I * chartGamma α β ccp h μ s Ω θ / (2 * (chartA θ : ℂ)) := by rfl
theorem chartEquilPlus_apply (α β ccp h μ s Ω θ : ℝ) :
    chartEquilPlus α β ccp h μ s Ω θ =
      -chartB α s / (2 * (chartA θ : ℂ)) +
        Complex.I * chartGamma α β ccp h μ s Ω θ / (2 * (chartA θ : ℂ)) := by rfl

/-- Lower fiber equilibrium $z^\theta_- = -\frac{B}{2A} - \mathrm{i} \frac{\gamma^\theta}{2A}$. -/
noncomputable def chartEquilMinus (α β ccp h μ s Ω θ : ℝ) : ℂ :=
  -chartB α s / (2 * (chartA θ : ℂ)) -
    Complex.I * chartGamma α β ccp h μ s Ω θ / (2 * (chartA θ : ℂ))

theorem chartEquilMinus_def :
    chartEquilMinus = fun α β ccp h μ s Ω θ : ℝ ↦
      -chartB α s / (2 * (chartA θ : ℂ)) -
        Complex.I * chartGamma α β ccp h μ s Ω θ / (2 * (chartA θ : ℂ)) := by rfl
theorem chartEquilMinus_apply (α β ccp h μ s Ω θ : ℝ) :
    chartEquilMinus α β ccp h μ s Ω θ =
      -chartB α s / (2 * (chartA θ : ℂ)) -
        Complex.I * chartGamma α β ccp h μ s Ω θ / (2 * (chartA θ : ℂ)) := by rfl

/-- North-pole chart square-root parameter $\gamma^0 = (-4 C^0 - B^2)^{1/2}$. -/
noncomputable def gamma0 (α β ccp h μ s Ω : ℝ) : ℂ :=
  (-4 * chartC α β ccp h μ Ω 0 - chartB α s ^ 2) ^ ((1 : ℂ) / 2)

/-- South-pole chart square-root parameter $\gamma^\pi = (4 C^\pi - B^2)^{1/2}$. -/
noncomputable def gammaPi (α β ccp h μ s Ω : ℝ) : ℂ :=
  (4 * chartC α β ccp h μ Ω Real.pi - chartB α s ^ 2) ^ ((1 : ℂ) / 2)

theorem gamma0_def :
    gamma0 = fun α β ccp h μ s Ω : ℝ ↦
      (-4 * chartC α β ccp h μ Ω 0 - chartB α s ^ 2) ^ ((1 : ℂ) / 2) := by rfl
theorem gammaPi_def :
    gammaPi = fun α β ccp h μ s Ω : ℝ ↦
      (4 * chartC α β ccp h μ Ω Real.pi - chartB α s ^ 2) ^ ((1 : ℂ) / 2) := by rfl
@[simp] theorem gamma0_apply (α β ccp h μ s Ω : ℝ) :
    gamma0 α β ccp h μ s Ω =
      (-4 * chartC α β ccp h μ Ω 0 - chartB α s ^ 2) ^ ((1 : ℂ) / 2) := by rfl
@[simp] theorem gammaPi_apply (α β ccp h μ s Ω : ℝ) :
    gammaPi α β ccp h μ s Ω =
      (4 * chartC α β ccp h μ Ω Real.pi - chartB α s ^ 2) ^ ((1 : ℂ) / 2) := by rfl
@[simp] theorem chartGamma_zero (α β ccp h μ s Ω : ℝ) :
    chartGamma α β ccp h μ s Ω 0 = gamma0 α β ccp h μ s Ω := by simp [chartGamma]
@[simp] theorem chartGamma_pi (α β ccp h μ s Ω : ℝ) :
    chartGamma α β ccp h μ s Ω Real.pi = gammaPi α β ccp h μ s Ω := by simp [chartGamma]

/-- Complex equilibrium $z^0_+ = \frac{1}{2}(B - \mathrm{i}\gamma^0)$ on $\{\theta = 0\}$. -/
noncomputable def z0Plus (α β ccp h μ s Ω : ℝ) : ℂ :=
  (chartB α s - Complex.I * gamma0 α β ccp h μ s Ω) / 2

/-- Complex equilibrium $z^0_- = \frac{1}{2}(B + \mathrm{i}\gamma^0)$ on $\{\theta = 0\}$. -/
noncomputable def z0Minus (α β ccp h μ s Ω : ℝ) : ℂ :=
  (chartB α s + Complex.I * gamma0 α β ccp h μ s Ω) / 2

/-- Complex equilibrium $z^\pi_+ = \frac{1}{2}(-B + \mathrm{i}\gamma^\pi)$ on $\{\theta = \pi\}$. -/
noncomputable def zPiPlus (α β ccp h μ s Ω : ℝ) : ℂ :=
  (-chartB α s + Complex.I * gammaPi α β ccp h μ s Ω) / 2

/-- Complex equilibrium $z^\pi_- = \frac{1}{2}(-B - \mathrm{i}\gamma^\pi)$ on $\{\theta = \pi\}$. -/
noncomputable def zPiMinus (α β ccp h μ s Ω : ℝ) : ℂ :=
  (-chartB α s - Complex.I * gammaPi α β ccp h μ s Ω) / 2

theorem z0Plus_def : z0Plus = fun α β ccp h μ s Ω : ℝ ↦
    (chartB α s - Complex.I * gamma0 α β ccp h μ s Ω) / 2 := by rfl
theorem z0Minus_def : z0Minus = fun α β ccp h μ s Ω : ℝ ↦
    (chartB α s + Complex.I * gamma0 α β ccp h μ s Ω) / 2 := by rfl
theorem zPiPlus_def : zPiPlus = fun α β ccp h μ s Ω : ℝ ↦
    (-chartB α s + Complex.I * gammaPi α β ccp h μ s Ω) / 2 := by rfl
theorem zPiMinus_def : zPiMinus = fun α β ccp h μ s Ω : ℝ ↦
    (-chartB α s - Complex.I * gammaPi α β ccp h μ s Ω) / 2 := by rfl
@[simp] theorem z0Plus_apply (α β ccp h μ s Ω : ℝ) :
    z0Plus α β ccp h μ s Ω = (chartB α s - Complex.I * gamma0 α β ccp h μ s Ω) / 2 := by rfl
@[simp] theorem z0Minus_apply (α β ccp h μ s Ω : ℝ) :
    z0Minus α β ccp h μ s Ω = (chartB α s + Complex.I * gamma0 α β ccp h μ s Ω) / 2 := by rfl
@[simp] theorem zPiPlus_apply (α β ccp h μ s Ω : ℝ) :
    zPiPlus α β ccp h μ s Ω = (-chartB α s + Complex.I * gammaPi α β ccp h μ s Ω) / 2 := by rfl
@[simp] theorem zPiMinus_apply (α β ccp h μ s Ω : ℝ) :
    zPiMinus α β ccp h μ s Ω = (-chartB α s - Complex.I * gammaPi α β ccp h μ s Ω) / 2 := by rfl
@[simp] theorem chartEquilPlus_zero (α β ccp h μ s Ω : ℝ) :
    chartEquilPlus α β ccp h μ s Ω 0 = z0Plus α β ccp h μ s Ω := by
  rw [chartEquilPlus_apply, chartGamma_zero]
  simp only [chartA_apply, Real.cos_zero, Complex.ofReal_neg, Complex.ofReal_one, z0Plus_apply]
  ring
@[simp] theorem chartEquilMinus_zero (α β ccp h μ s Ω : ℝ) :
    chartEquilMinus α β ccp h μ s Ω 0 = z0Minus α β ccp h μ s Ω := by
  rw [chartEquilMinus_apply, chartGamma_zero]
  simp only [chartA_apply, Real.cos_zero, Complex.ofReal_neg, Complex.ofReal_one, z0Minus_apply]
  ring
@[simp] theorem chartEquilPlus_pi (α β ccp h μ s Ω : ℝ) :
    chartEquilPlus α β ccp h μ s Ω Real.pi = zPiPlus α β ccp h μ s Ω := by
  rw [chartEquilPlus_apply, chartGamma_pi]
  simp only [chartA_apply, Real.cos_pi, neg_neg, Complex.ofReal_one, zPiPlus_apply]; ring
@[simp] theorem chartEquilMinus_pi (α β ccp h μ s Ω : ℝ) :
    chartEquilMinus α β ccp h μ s Ω Real.pi = zPiMinus α β ccp h μ s Ω := by
  rw [chartEquilMinus_apply, chartGamma_pi]
  simp only [chartA_apply, Real.cos_pi, neg_neg, Complex.ofReal_one, zPiMinus_apply]; ring

/-- Full 3D equilibrium $Z^0_+ = (0, \mathrm{Re}\,z^0_+, \mathrm{Im}\,z^0_+)$ on
$\{\theta = 0\}$. -/
noncomputable def Z0Plus (α β ccp h μ s Ω : ℝ) : ℝ × ℝ × ℝ :=
  (0, (z0Plus α β ccp h μ s Ω).re, (z0Plus α β ccp h μ s Ω).im)
/-- Full 3D equilibrium $Z^0_- = (0, \mathrm{Re}\,z^0_-, \mathrm{Im}\,z^0_-)$ on
$\{\theta = 0\}$. -/
noncomputable def Z0Minus (α β ccp h μ s Ω : ℝ) : ℝ × ℝ × ℝ :=
  (0, (z0Minus α β ccp h μ s Ω).re, (z0Minus α β ccp h μ s Ω).im)
/-- Full 3D equilibrium $Z^\pi_+ = (\pi, \mathrm{Re}\,z^\pi_+, \mathrm{Im}\,z^\pi_+)$ on
$\{\theta = \pi\}$. -/
noncomputable def ZPiPlus (α β ccp h μ s Ω : ℝ) : ℝ × ℝ × ℝ :=
  (Real.pi, (zPiPlus α β ccp h μ s Ω).re, (zPiPlus α β ccp h μ s Ω).im)
/-- Full 3D equilibrium $Z^\pi_- = (\pi, \mathrm{Re}\,z^\pi_-, \mathrm{Im}\,z^\pi_-)$ on
$\{\theta = \pi\}$. -/
noncomputable def ZPiMinus (α β ccp h μ s Ω : ℝ) : ℝ × ℝ × ℝ :=
  (Real.pi, (zPiMinus α β ccp h μ s Ω).re, (zPiMinus α β ccp h μ s Ω).im)

theorem Z0Plus_def : Z0Plus = fun α β ccp h μ s Ω : ℝ ↦
    (0, (z0Plus α β ccp h μ s Ω).re, (z0Plus α β ccp h μ s Ω).im) := by rfl
theorem Z0Minus_def : Z0Minus = fun α β ccp h μ s Ω : ℝ ↦
    (0, (z0Minus α β ccp h μ s Ω).re, (z0Minus α β ccp h μ s Ω).im) := by rfl
theorem ZPiPlus_def : ZPiPlus = fun α β ccp h μ s Ω : ℝ ↦
    (Real.pi, (zPiPlus α β ccp h μ s Ω).re, (zPiPlus α β ccp h μ s Ω).im) := by rfl
theorem ZPiMinus_def : ZPiMinus = fun α β ccp h μ s Ω : ℝ ↦
    (Real.pi, (zPiMinus α β ccp h μ s Ω).re, (zPiMinus α β ccp h μ s Ω).im) := by rfl
@[simp] theorem Z0Plus_apply (α β ccp h μ s Ω : ℝ) :
    Z0Plus α β ccp h μ s Ω = (0, (z0Plus α β ccp h μ s Ω).re, (z0Plus α β ccp h μ s Ω).im) := by rfl
@[simp] theorem Z0Minus_apply (α β ccp h μ s Ω : ℝ) :
    Z0Minus α β ccp h μ s Ω =
      (0, (z0Minus α β ccp h μ s Ω).re, (z0Minus α β ccp h μ s Ω).im) := by rfl
@[simp] theorem ZPiPlus_apply (α β ccp h μ s Ω : ℝ) :
    ZPiPlus α β ccp h μ s Ω =
      (Real.pi, (zPiPlus α β ccp h μ s Ω).re, (zPiPlus α β ccp h μ s Ω).im) := by rfl
@[simp] theorem ZPiMinus_apply (α β ccp h μ s Ω : ℝ) :
    ZPiMinus α β ccp h μ s Ω =
      (Real.pi, (zPiMinus α β ccp h μ s Ω).re, (zPiMinus α β ccp h μ s Ω).im) := by rfl

/-- Effective spin-transfer coefficient $\beta^- = \frac{\beta}{1 - c_p}$ at $\theta = \pi$. -/
noncomputable def betaMinus (β ccp : ℝ) : ℝ := β / (1 - ccp)
/-- Effective spin-transfer coefficient $\beta^+ = \frac{\beta}{1 + c_p}$ at $\theta = 0$. -/
noncomputable def betaPlus (β ccp : ℝ) : ℝ := β / (1 + ccp)
theorem betaMinus_def : betaMinus = fun β ccp : ℝ ↦ β / (1 - ccp) := by rfl
theorem betaPlus_def : betaPlus = fun β ccp : ℝ ↦ β / (1 + ccp) := by rfl
@[simp] theorem betaMinus_apply (β ccp : ℝ) : betaMinus β ccp = β / (1 - ccp) := by rfl
@[simp] theorem betaPlus_apply (β ccp : ℝ) : betaPlus β ccp = β / (1 + ccp) := by rfl

/-- Rescaled Hamiltonian $H^0(p, q)$ on the north-pole chart $\{\theta = 0\}$ in the center case
$\Omega = \frac{\beta^+}{\alpha} - \frac{s^2}{2}$. -/
noncomputable def hamiltonianZero (α β ccp h μ s : ℝ) (p q : ℝ) : ℝ :=
  -(p ^ 2 + q ^ 2 + α * s * p + s * q - h + betaPlus β ccp / α + μ) / (q + s / 2)

theorem hamiltonianZero_def :
    hamiltonianZero = fun (α β ccp h μ s p q : ℝ) ↦
      -(p ^ 2 + q ^ 2 + α * s * p + s * q - h + betaPlus β ccp / α + μ) / (q + s / 2) := by rfl
@[simp] theorem hamiltonianZero_apply (α β ccp h μ s p q : ℝ) :
    hamiltonianZero α β ccp h μ s p q =
      -(p ^ 2 + q ^ 2 + α * s * p + s * q - h + betaPlus β ccp / α + μ) / (q + s / 2) := by rfl

/-- Rescaled Hamiltonian $H^\pi(p, q)$ on the south-pole chart $\{\theta = \pi\}$ in the center
case $\Omega = \frac{\beta^-}{\alpha} + \frac{s^2}{2}$. -/
noncomputable def hamiltonianPi (α β ccp h μ s : ℝ) (p q : ℝ) : ℝ :=
  (p ^ 2 + q ^ 2 - α * s * p - s * q + h - betaMinus β ccp / α + μ) / (q - s / 2)

theorem hamiltonianPi_def :
    hamiltonianPi = fun (α β ccp h μ s p q : ℝ) ↦
      (p ^ 2 + q ^ 2 - α * s * p - s * q + h - betaMinus β ccp / α + μ) / (q - s / 2) := by rfl
@[simp] theorem hamiltonianPi_apply (α β ccp h μ s p q : ℝ) :
    hamiltonianPi α β ccp h μ s p q =
      (p ^ 2 + q ^ 2 - α * s * p - s * q + h - betaMinus β ccp / α + μ) / (q - s / 2) := by rfl

/-- Relative south-pole Hamiltonian $\tilde{H}(p, q) = H^\pi(p, q) - H^\pi(Z^\pi_-)$. -/
noncomputable def hamiltonianPiDiff (α β ccp h μ s Ω : ℝ) (p q : ℝ) : ℝ :=
  hamiltonianPi α β ccp h μ s p q -
    hamiltonianPi α β ccp h μ s (ZPiMinus α β ccp h μ s Ω).2.1 (ZPiMinus α β ccp h μ s Ω).2.2

theorem hamiltonianPiDiff_def :
    hamiltonianPiDiff = fun (α β ccp h μ s Ω p q : ℝ) ↦
      hamiltonianPi α β ccp h μ s p q -
        hamiltonianPi α β ccp h μ s (ZPiMinus α β ccp h μ s Ω).2.1
          (ZPiMinus α β ccp h μ s Ω).2.2 := by rfl
@[simp] theorem hamiltonianPiDiff_apply (α β ccp h μ s Ω p q : ℝ) :
    hamiltonianPiDiff α β ccp h μ s Ω p q =
      hamiltonianPi α β ccp h μ s p q -
        hamiltonianPi α β ccp h μ s (ZPiMinus α β ccp h μ s Ω).2.1
          (ZPiMinus α β ccp h μ s Ω).2.2 := by rfl

/-- Lower center-bifurcation applied-field threshold
$h_\ast = \frac{\beta}{\alpha} + \frac{2 \mu}{\alpha^2} (1 + \alpha^2)$. -/
noncomputable def hLowerThreshold (α β μ : ℝ) : ℝ :=
  β / α + 2 * μ / α ^ 2 * (1 + α ^ 2)

/-- Upper center-bifurcation applied-field threshold
$h^\ast = \frac{\beta}{\alpha} - \frac{2 \mu}{\alpha^2} (1 + \alpha^2)$. -/
noncomputable def hUpperThreshold (α β μ : ℝ) : ℝ :=
  β / α - 2 * μ / α ^ 2 * (1 + α ^ 2)

theorem hLowerThreshold_def :
    hLowerThreshold = fun α β μ : ℝ ↦ β / α + 2 * μ / α ^ 2 * (1 + α ^ 2) := by rfl
theorem hUpperThreshold_def :
    hUpperThreshold = fun α β μ : ℝ ↦ β / α - 2 * μ / α ^ 2 * (1 + α ^ 2) := by rfl
@[simp] theorem hLowerThreshold_apply (α β μ : ℝ) :
    hLowerThreshold α β μ = β / α + 2 * μ / α ^ 2 * (1 + α ^ 2) := by rfl
@[simp] theorem hUpperThreshold_apply (α β μ : ℝ) :
    hUpperThreshold α β μ = β / α - 2 * μ / α ^ 2 * (1 + α ^ 2) := by rfl

/-- In the easy-axis nanowire regime ($\alpha > 0$, $\mu < 0$), the bifurcation thresholds satisfy
$h_\ast < h^\ast$. -/
theorem hLowerThreshold_lt_hUpperThreshold {α β μ : ℝ} (hα : 0 < α) (hμ : μ < 0) :
    hLowerThreshold α β μ < hUpperThreshold α β μ := by
  simp only [hLowerThreshold_apply, hUpperThreshold_apply]
  have hneg : 2 * μ / α ^ 2 * (1 + α ^ 2) < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hα)) (by positivity)
  linarith

/-- Speed $s_0(\alpha, \beta, h, \mu) = \frac{\alpha h - \beta}{\sqrt{-\mu}(1 + \alpha^2)}$ of the
explicit homogeneous domain wall at $c_p = 0$. -/
noncomputable def s0Param (α β h μ : ℝ) : ℝ :=
  (α * h - β) / (Real.sqrt (-μ) * (1 + α ^ 2))

/-- Precession frequency $\Omega_0(\alpha, \beta, h) = \frac{h + \alpha \beta}{1 + \alpha^2}$ of
the explicit homogeneous domain wall at $c_p = 0$. -/
noncomputable def omega0Param (α β h : ℝ) : ℝ :=
  (h + α * β) / (1 + α ^ 2)

theorem s0Param_def :
    s0Param = fun α β h μ : ℝ ↦ (α * h - β) / (Real.sqrt (-μ) * (1 + α ^ 2)) := by rfl
theorem omega0Param_def :
    omega0Param = fun α β h : ℝ ↦ (h + α * β) / (1 + α ^ 2) := by rfl
@[simp] theorem s0Param_apply (α β h μ : ℝ) :
    s0Param α β h μ = (α * h - β) / (Real.sqrt (-μ) * (1 + α ^ 2)) := by rfl
@[simp] theorem omega0Param_apply (α β h : ℝ) :
    omega0Param α β h = (h + α * β) / (1 + α ^ 2) := by rfl

/-- Explicit arctangent homogeneous domain wall profile
$(\theta_0(\xi), p_0(\xi), q_0(\xi)) =
(2 \arctan(\exp(\sigma \sqrt{-\mu}\,\xi)), \sigma \sqrt{-\mu}, 0)$ for orientation sign
$\sigma \in \{\pm 1\}$. -/
noncomputable def homDWProfile (μ σ : ℝ) (ξ : ℝ) : ℝ × ℝ × ℝ :=
  (2 * Real.arctan (Real.exp (σ * Real.sqrt (-μ) * ξ)), σ * Real.sqrt (-μ), 0)

theorem homDWProfile_def :
    homDWProfile = fun (μ σ ξ : ℝ) ↦
      (2 * Real.arctan (Real.exp (σ * Real.sqrt (-μ) * ξ)), σ * Real.sqrt (-μ), 0) := by rfl
@[simp] theorem homDWProfile_apply (μ σ ξ : ℝ) :
    homDWProfile μ σ ξ =
      (2 * Real.arctan (Real.exp (σ * Real.sqrt (-μ) * ξ)), σ * Real.sqrt (-μ), 0) := by rfl

/-- For $\mu < 0$ and $c_p = 0$, the explicit profile `homDWProfile μ 1` is a homogeneous (hence
flat) right-connecting domain wall at speed `s0Param α β h μ` and frequency `omega0Param α β h`. -/
theorem homDWProfile_one_isRightDomainWall {α β h μ : ℝ} (hμ : μ < 0) :
    IsRightDomainWall α β 0 h μ (s0Param α β h μ) (omega0Param α β h) (homDWProfile μ 1) ∧
      IsHomogeneousDomainWall α β 0 h μ (s0Param α β h μ) (omega0Param α β h)
        (homDWProfile μ 1) := by
  have hκ : 0 < Real.sqrt (-μ) := Real.sqrt_pos.mpr (by linarith)
  have hκ_sq : Real.sqrt (-μ) ^ 2 = -μ := Real.sq_sqrt (by linarith)
  have h1α : 1 + α ^ 2 ≠ 0 := by positivity
  have hsol : IsCoherent2Sol α β 0 h μ (s0Param α β h μ) (omega0Param α β h)
      (homDWProfile μ 1) := by
    rw [isCoherent2Sol_iff_components]
    intro ξ
    set e := Real.exp (1 * Real.sqrt (-μ) * ξ)
    have hlin : HasDerivAt (fun η ↦ 1 * Real.sqrt (-μ) * η) (1 * Real.sqrt (-μ)) ξ :=
      hasDerivAt_const_mul_id (1 * Real.sqrt (-μ)) ξ
    have hexp : HasDerivAt (fun η ↦ Real.exp (1 * Real.sqrt (-μ) * η))
        (e * (1 * Real.sqrt (-μ))) ξ := hlin.exp
    have hθ_d : HasDerivAt (fun η ↦ 2 * Real.arctan (Real.exp (1 * Real.sqrt (-μ) * η)))
        (2 * (1 / (1 + e ^ 2) * (e * (1 * Real.sqrt (-μ))))) ξ := hexp.arctan.const_mul 2
    have hsin2 : Real.sin (2 * Real.arctan e) = 2 * e / (1 + e ^ 2) := by
      rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
      have hpos : 0 < 1 + e ^ 2 := by positivity
      calc
        2 * (e / Real.sqrt (1 + e ^ 2)) * (1 / Real.sqrt (1 + e ^ 2))
            = 2 * e / (Real.sqrt (1 + e ^ 2) ^ 2) := by ring
        _ = 2 * e / (1 + e ^ 2) := by rw [Real.sq_sqrt hpos.le]
    refine ⟨?_, ?_, ?_⟩
    · simp only [homDWProfile_apply]
      convert hθ_d using 1
      rw [hsin2]; ring
    · simp only [homDWProfile_apply, s0Param_apply, omega0Param_apply]
      convert hasDerivAt_const ξ (1 * Real.sqrt (-μ)) using 1
      field_simp [hκ.ne', h1α]
      rw [hκ_sq]; ring
    · simp only [homDWProfile_apply, s0Param_apply, omega0Param_apply]
      convert hasDerivAt_const ξ (0 : ℝ) using 1
      field_simp [hκ.ne', h1α]
      ring
  have hmem : ∀ ξ, (homDWProfile μ 1 ξ).1 ∈ Set.Ioo 0 Real.pi := by
    intro ξ
    simp only [homDWProfile_apply, Set.mem_Ioo]
    have harc_pos := Real.arctan_pos.mpr (Real.exp_pos (1 * Real.sqrt (-μ) * ξ))
    have harc_lt := Real.arctan_lt_pi_div_two (Real.exp (1 * Real.sqrt (-μ) * ξ))
    exact ⟨by linarith, by linarith⟩
  have hbot : Tendsto (fun ξ ↦ (homDWProfile μ 1 ξ).1) atBot (𝓝 0) := by
    simp_rw [homDWProfile_apply, one_mul]
    have hexp0 : Tendsto (fun ξ ↦ Real.exp (Real.sqrt (-μ) * ξ)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hκ tendsto_id)
    have harc0 : Tendsto (fun ξ ↦ Real.arctan (Real.exp (Real.sqrt (-μ) * ξ))) atBot (𝓝 0) := by
      have h := (Real.continuous_arctan.tendsto 0).comp hexp0
      rwa [Real.arctan_zero] at h
    have h2 := harc0.const_mul 2
    rwa [mul_zero] at h2
  have htop : Tendsto (fun ξ ↦ (homDWProfile μ 1 ξ).1) atTop (𝓝 Real.pi) := by
    simp_rw [homDWProfile_apply, one_mul]
    have hexp_top : Tendsto (fun ξ ↦ Real.exp (Real.sqrt (-μ) * ξ)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hκ tendsto_id)
    have harc_top : Tendsto (fun ξ ↦ Real.arctan (Real.exp (Real.sqrt (-μ) * ξ)))
        atTop (𝓝 (Real.pi / 2)) :=
      (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1.comp hexp_top
    have h2 := harc_top.const_mul 2
    rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h2
  have hrdw : IsRightDomainWall α β 0 h μ (s0Param α β h μ) (omega0Param α β h)
      (homDWProfile μ 1) :=
    ⟨hsol, hmem, hbot, htop⟩
  exact ⟨hrdw, ⟨Or.inl hrdw, fun _ ↦ rfl⟩⟩

end Papers.arxiv_1907_07470

end
