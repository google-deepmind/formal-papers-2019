module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isam Al-Darabsah, Sue Ann Campbell, "A
   Phase Model with Large Time Delayed Coupling", arXiv:1910.03435v4,
   https://arxiv.org/abs/1910.03435, DOI: https://doi.org/10.1016/j.physd.2020.132559. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.DelayedReduction
public import Papers.arxiv_1910_03435.PhaseModel
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact

/-!
# Network Time Rescaling, Perturbation Expansion, and Appendix Phase Reduction

This module formalizes the $n$-oscillator coupled delayed network, time rescaling, perturbation
expansion, adjoint equation, Fredholm orthogonality, repaired phase-drift extraction, and
small-delay reduction from Section 1 (Eqs. (10)--(12)) and Appendix A (Eqs. (A.1)--(A.14)) of
Isam Al-Darabsah and Sue Ann Campbell, *"A Phase Model with Large Time Delayed Coupling"*
(`arXiv:1910.03435v4`), in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_1910_03435.IsFullDelayedNetworkSol`,
  `Papers.arxiv_1910_03435.IsRescaledDelayedNetworkSol`,
  `Papers.arxiv_1910_03435.isRescaledDelayedNetworkSol_iff`,
  `Papers.arxiv_1910_03435.isFullDelayedPairSol_iff_network`: $n$-oscillator pairwise delayed
  network DDE, $\rho \mapsto \Omega\rho$ time-rescaling equivalence, and exact $n = 2$ equivalence
  with `IsFullDelayedPairSol`.
- `Papers.arxiv_1910_03435.rescaledOrbit`,
  `Papers.arxiv_1910_03435.periodic_rescaledOrbit`,
  `Papers.arxiv_1910_03435.hasDerivAt_rescaledOrbit`: time-rescaled $2\pi$-periodic uncoupled
  limit cycle $\gamma(\rho) = X(\rho/\Omega)$.
- `Papers.arxiv_1910_03435.appendix_perturbation_deriv`,
  `Papers.arxiv_1910_03435.appendix_perturbation_deriv_partial`,
  `Papers.arxiv_1910_03435.appendix_variational_ode_of_rescaledSol`: perturbation ansatz
  differentiation and end-to-end $\varepsilon \to 0$ Taylor extraction of the $O(\varepsilon)$
  variational equation directly from a smooth family of solutions of
  `IsRescaledDelayedNetworkSol`.
- `Papers.arxiv_1910_03435.IsAppendixAdjointSol`,
  `Papers.arxiv_1910_03435.isAppendixAdjointSol_shift`,
  `Papers.arxiv_1910_03435.appendix_fredholm_orthogonality`,
  `Papers.arxiv_1910_03435.appendix_normalization_iff`,
  `Papers.arxiv_1910_03435.appendix_phaseDrift_repaired`,
  `Papers.arxiv_1910_03435.appendix_phaseDrift_repaired_isBigO`,
  `Papers.arxiv_1910_03435.rescaledNetworkSol_phaseDrift_eq`,
  `Papers.arxiv_1910_03435.fullDelayedPairSol_phaseDrift_eq`,
  `Papers.arxiv_1910_03435.appendix_app9_normalization_counterexample`: adjoint equation,
  Fredholm orthogonality, end-to-end phase-drift derivation from `IsRescaledDelayedNetworkSol`
  and `IsFullDelayedPairSol`, and explicit $\mathbb{R}^2$ counterexample to the literal
  unrescaled normalization factor.
- `Papers.arxiv_1910_03435.appendix_smallDelay_isBigO`,
  `Papers.arxiv_1910_03435.appendix_smallDelay_taylor`,
  `Papers.arxiv_1910_03435.appendix_smallDelay_phaseDrift_isBigO`: small-delay Taylor
  reduction of the coupled network phase equations.

## Source correspondence

Corresponds to Section 1 (Eqs. (10)--(12)) and Appendix A (Eqs. (A.1)--(A.14)) of
`AC_I_arxiv_Final.tex` (`arXiv:1910.03435v4`):
- Eqs. (10) and (A.1): `IsFullDelayedNetworkSol`, `IsRescaledDelayedNetworkSol`,
  `isRescaledDelayedNetworkSol_iff`, `isFullDelayedPairSol_iff_network`.
- Eqs. (A.2) and (A.7): `rescaledOrbit`, `periodic_rescaledOrbit`, `hasDerivAt_rescaledOrbit`.
- Eqs. (A.3)--(A.9): `appendix_perturbation_deriv`, `appendix_perturbation_deriv_partial`,
  `appendix_variational_ode_of_rescaledSol`.
- Eqs. (A.10)--(A.12), (11), and (A.13): `IsAppendixAdjointSol`, `isAppendixAdjointSol_shift`,
  `appendix_fredholm_orthogonality`, `appendix_normalization_iff`, `appendix_phaseDrift_repaired`,
  `appendix_phaseDrift_repaired_isBigO`, `rescaledNetworkSol_phaseDrift_eq`,
  `fullDelayedPairSol_phaseDrift_eq`, `appendix_app9_normalization_counterexample`.
- Eqs. (12) and (A.14): `appendix_smallDelay_isBigO`, `appendix_smallDelay_taylor`,
  `appendix_smallDelay_phaseDrift_isBigO`.

## Formalization notes

- Appendix normalization condition Eq. (A.11) (lines 1724--1726 of `AC_I_arxiv_Final.tex`,
  `arXiv:1910.03435v4`) writes
  $\frac{1}{2\pi} \int_0^{2\pi} Q_i^T(\rho, \varphi_i) \mathbf{F}[\gamma(\rho + \varphi_i)]\,
  d\rho = 1$ for the time-rescaled $2\pi$-periodic orbit $\gamma$ satisfying
  $\gamma'(\rho) = \frac{1}{\Omega} \mathbf{F}(\gamma(\rho))$ (Eq. (A.7)), omitting the factor
  $\frac{1}{\Omega}$ from the time rescaling $\rho \mapsto \Omega\rho$.
  `appendix_phaseDrift_repaired`, `rescaledNetworkSol_phaseDrift_eq`, and
  `fullDelayedPairSol_phaseDrift_eq` prove the repaired extraction under the derivative
  normalization $\frac{1}{2\pi} \int_0^{2\pi} \langle q(\rho), \gamma'(\rho) \rangle\,d\rho = 1$,
  and `appendix_app9_normalization_counterexample` exhibits a smooth planar system on $\mathbb{R}^2$
  with $\Omega = 2$ satisfying Eqs. (A.7), (A.10), and literal Eq. (A.11) where exact Fredholm
  orthogonality forces $\dot{\varphi}_1 = 1/2 \neq 1/4 = \frac{1}{\Omega} H(0)$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Asymptotics RealInnerProductSpace Topology

namespace Papers.arxiv_1910_03435

/-! ### Coupled delayed network and time rescaling -/

section NetworkRescaling

/-- Solution predicate for a network of $n$ identical oscillators with pairwise delayed coupling
matrix $K$:
$\dot{X}_i(\rho) = F(X_i(\rho)) + \varepsilon \sum_{j=1}^n K_{ij} G(X_i(\rho), X_j(\rho - \tau))$.
-/
def IsFullDelayedNetworkSol {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (G : E → E → E) (K : Fin n → Fin n → ℝ) (ε τ : ℝ)
    (X : Fin n → ℝ → E) : Prop :=
  ∀ (i : Fin n) (ρ : ℝ),
    HasDerivAt (X i)
      (F (X i ρ) + ε • ∑ j : Fin n, K i j • G (X i ρ) (X j (ρ - τ))) ρ

theorem isFullDelayedNetworkSol_def {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (G : E → E → E) (K : Fin n → Fin n → ℝ) (ε τ : ℝ) (X : Fin n → ℝ → E) :
    IsFullDelayedNetworkSol F G K ε τ X =
      (∀ (i : Fin n) (ρ : ℝ),
        HasDerivAt (X i)
          (F (X i ρ) + ε • ∑ j : Fin n, K i j • G (X i ρ) (X j (ρ - τ))) ρ) :=
  rfl

@[simp, grind =]
theorem isFullDelayedNetworkSol_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (G : E → E → E) (K : Fin n → Fin n → ℝ) (ε τ : ℝ) (X : Fin n → ℝ → E) :
    IsFullDelayedNetworkSol F G K ε τ X ↔
      ∀ (i : Fin n) (ρ : ℝ),
        HasDerivAt (X i)
          (F (X i ρ) + ε • ∑ j : Fin n, K i j • G (X i ρ) (X j (ρ - τ))) ρ :=
  Iff.rfl

/-- Time-rescaled network of $n$ identical oscillators with unit natural frequency and rescaled
delay $\Omega\tau$:
$\dot{Y}_i(\rho) = \frac{1}{\Omega} F(Y_i(\rho)) +
\frac{\varepsilon}{\Omega} \sum_{j=1}^n K_{ij} G(Y_i(\rho), Y_j(\rho - \Omega\tau))$. -/
def IsRescaledDelayedNetworkSol {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (G : E → E → E) (K : Fin n → Fin n → ℝ) (Ω ε τ : ℝ)
    (Y : Fin n → ℝ → E) : Prop :=
  ∀ (i : Fin n) (ρ : ℝ),
    HasDerivAt (Y i)
      ((1 / Ω) • F (Y i ρ) +
        (ε / Ω) • ∑ j : Fin n, K i j • G (Y i ρ) (Y j (ρ - Ω * τ))) ρ

theorem isRescaledDelayedNetworkSol_def {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : E → E) (G : E → E → E) (K : Fin n → Fin n → ℝ) (Ω ε τ : ℝ)
    (Y : Fin n → ℝ → E) :
    IsRescaledDelayedNetworkSol F G K Ω ε τ Y =
      (∀ (i : Fin n) (ρ : ℝ),
        HasDerivAt (Y i)
          ((1 / Ω) • F (Y i ρ) +
            (ε / Ω) • ∑ j : Fin n, K i j • G (Y i ρ) (Y j (ρ - Ω * τ))) ρ) :=
  rfl

@[simp, grind =]
theorem isRescaledDelayedNetworkSol_iff_eq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : E → E) (G : E → E → E) (K : Fin n → Fin n → ℝ) (Ω ε τ : ℝ)
    (Y : Fin n → ℝ → E) :
    IsRescaledDelayedNetworkSol F G K Ω ε τ Y ↔
      ∀ (i : Fin n) (ρ : ℝ),
        HasDerivAt (Y i)
          ((1 / Ω) • F (Y i ρ) +
            (ε / Ω) • ∑ j : Fin n, K i j • G (Y i ρ) (Y j (ρ - Ω * τ))) ρ :=
  Iff.rfl

/-- Time-rescaling equivalence $\rho \mapsto \Omega\rho$ between `IsFullDelayedNetworkSol` and
`IsRescaledDelayedNetworkSol` whenever $\Omega \neq 0$: $Y_i(\rho) = X_i(\rho / \Omega)$ solves
the rescaled delayed network if and only if $X_i$ solves the original delayed network. -/
theorem isRescaledDelayedNetworkSol_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} {G : E → E → E} {K : Fin n → Fin n → ℝ} {Ω ε τ : ℝ}
    (hΩ : Ω ≠ 0) (X : Fin n → ℝ → E) :
    IsRescaledDelayedNetworkSol F G K Ω ε τ (fun i ρ ↦ X i (ρ / Ω)) ↔
      IsFullDelayedNetworkSol F G K ε τ X := by
  rw [isRescaledDelayedNetworkSol_iff_eq, isFullDelayedNetworkSol_iff]
  have hshift : ∀ ρ : ℝ, (ρ - Ω * τ) / Ω = ρ / Ω - τ := fun ρ ↦ by
    field_simp
  have hvec : ∀ (i : Fin n) (r : ℝ),
      (1 / Ω) • F (X i r) + (ε / Ω) • ∑ j : Fin n, K i j • G (X i r) (X j (r - τ)) =
      (1 / Ω) • (F (X i r) + ε • ∑ j : Fin n, K i j • G (X i r) (X j (r - τ))) := fun i r ↦ by
    rw [smul_add, smul_smul]
    congr 2
    field_simp
  constructor
  · intro h i r
    have hr := h i (Ω * r)
    rw [mul_div_cancel_left₀ r hΩ, hshift, mul_div_cancel_left₀ r hΩ, hvec i r] at hr
    have hmul : HasDerivAt (fun s : ℝ ↦ Ω * s) Ω r := by
      simpa using (hasDerivAt_id r).const_mul Ω
    have hc := hr.scomp r hmul
    have hfun : ((fun ρ : ℝ ↦ X i (ρ / Ω)) ∘ HMul.hMul Ω) = X i := funext fun s ↦ by
      simp [mul_div_cancel_left₀ s hΩ]
    rw [hfun, smul_smul, mul_one_div_cancel hΩ, one_smul] at hc
    exact hc
  · intro h i ρ
    have hdiv : HasDerivAt (fun s : ℝ ↦ s / Ω) (1 / Ω) ρ := by
      simpa using (hasDerivAt_id ρ).div_const Ω
    have hc := (h i (ρ / Ω)).scomp ρ hdiv
    rw [hshift, hvec i (ρ / Ω)]
    exact hc

/-- Exact $n = 2$ equivalence between the pairwise delayed oscillator pair `IsFullDelayedPairSol`
and the general delayed network `IsFullDelayedNetworkSol` with off-diagonal adjacency matrix
$K_{ij} = 1 - \delta_{ij}$. -/
theorem isFullDelayedPairSol_iff_network {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (F : E → E) (G : E → E → E) (ε τ : ℝ) (X₁ X₂ : ℝ → E) :
    IsFullDelayedPairSol F G ε τ X₁ X₂ ↔
      IsFullDelayedNetworkSol F G (fun i j : Fin 2 ↦ if i = j then 0 else 1) ε τ ![X₁, X₂] := by
  rw [isFullDelayedPairSol_iff, isFullDelayedNetworkSol_iff]
  constructor
  · intro h i ρ
    fin_cases i
    · simpa [Fin.sum_univ_two] using (h ρ).1
    · simpa [Fin.sum_univ_two] using (h ρ).2
  · intro h ρ
    refine ⟨?_, ?_⟩
    · simpa [Fin.sum_univ_two] using h 0 ρ
    · simpa [Fin.sum_univ_two] using h 1 ρ

/-- Time-rescaled periodic orbit $\gamma(\rho) = X(\rho / \Omega)$ converting a
$(2\pi / \Omega)$-periodic trajectory $X$ into a $2\pi$-periodic trajectory. -/
noncomputable def rescaledOrbit {E : Type*} (X : ℝ → E) (Ω ρ : ℝ) : E :=
  Dynamics.rescaledPeriodicOrbit X Ω ρ

theorem rescaledOrbit_def {E : Type*} (X : ℝ → E) (Ω : ℝ) :
    rescaledOrbit X Ω = Dynamics.rescaledPeriodicOrbit X Ω :=
  rfl

@[simp, grind =]
theorem rescaledOrbit_apply {E : Type*} (X : ℝ → E) (Ω ρ : ℝ) :
    rescaledOrbit X Ω ρ = X (ρ / Ω) :=
  rfl

/-- If $0 < \Omega$ and $X$ is $(2\pi / \Omega)$-periodic, then `rescaledOrbit X Ω` is
$2\pi$-periodic. -/
theorem periodic_rescaledOrbit {E : Type*} {X : ℝ → E} {Ω : ℝ}
    (hΩ : 0 < Ω) (hX : Function.Periodic X (2 * Real.pi / Ω)) :
    Function.Periodic (rescaledOrbit X Ω) (2 * Real.pi) :=
  Dynamics.periodic_rescaledPeriodicOrbit hΩ hX

/-- Chain-rule derivative $\gamma'(\rho) = \frac{1}{\Omega} F(\gamma(\rho))$ for the time-rescaled
orbit of an uncoupled oscillator solution $X$. -/
theorem hasDerivAt_rescaledOrbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {X : ℝ → E} {Ω ρ : ℝ} (hΩ : Ω ≠ 0)
    (hX : IsUncoupledOscillatorSol F X) :
    HasDerivAt (rescaledOrbit X Ω) ((1 / Ω) • F (rescaledOrbit X Ω ρ)) ρ :=
  Dynamics.hasDerivAt_rescaledPeriodicOrbit hΩ (hX (ρ / Ω))

end NetworkRescaling

/-! ### Perturbation expansion, variational ODE, adjoint, and Fredholm extraction -/

section PerturbationAndFredholm

/-- Exact chain-rule derivative of the perturbation ansatz
$X_i(\rho) = \gamma(\rho + \varphi_i(\varepsilon\rho)) + \varepsilon P_i(\rho, \varepsilon\rho)$
along $\gamma' = \frac{1}{\Omega} F \circ \gamma$. -/
theorem appendix_perturbation_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {γ : ℝ → E} {φ : ℝ → ℝ} {P : ℝ → ℝ → E} {Ω ε ρ : ℝ}
    (hγ : ∀ s : ℝ, HasDerivAt γ ((1 / Ω) • F (γ s)) s)
    (hφ : DifferentiableAt ℝ φ (ε * ρ))
    (hP : DifferentiableAt ℝ (fun r ↦ P r (ε * r)) ρ) :
    HasDerivAt (fun r ↦ γ (r + φ (ε * r)) + ε • P r (ε * r))
      ((1 + ε * deriv φ (ε * ρ)) • ((1 / Ω) • F (γ (ρ + φ (ε * ρ)))) +
        ε • deriv (fun r ↦ P r (ε * r)) ρ) ρ := by
  have h1 : HasDerivAt (fun r : ℝ ↦ ε * r) ε ρ := by
    simpa using (hasDerivAt_id ρ).const_mul ε
  have h2 : HasDerivAt (fun r : ℝ ↦ φ (ε * r)) (deriv φ (ε * ρ) * ε) ρ :=
    hφ.hasDerivAt.comp ρ h1
  have h3 : HasDerivAt (fun r : ℝ ↦ r + φ (ε * r)) (1 + ε * deriv φ (ε * ρ)) ρ :=
    ((hasDerivAt_id ρ).add h2).congr_deriv (by ring)
  have hγ_comp : HasDerivAt (fun r : ℝ ↦ γ (r + φ (ε * r)))
      ((1 + ε * deriv φ (ε * ρ)) • ((1 / Ω) • F (γ (ρ + φ (ε * ρ))))) ρ :=
    (hγ (ρ + φ (ε * ρ))).scomp ρ h3
  exact hγ_comp.add (hP.hasDerivAt.const_smul ε)

/-- Partial-derivative decomposition of $\frac{d}{d\rho}[P(\rho, \varepsilon\rho)] =
\partial_\rho P(\rho, \varepsilon\rho) + \varepsilon \partial_t P(\rho, \varepsilon\rho)$ for
$C^1$ normal deviations $P(\rho, t)$. -/
theorem appendix_perturbation_deriv_partial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ℝ → ℝ → E} (hP : ContDiff ℝ 1 (Function.uncurry P)) (ε ρ : ℝ) :
    HasDerivAt (fun r ↦ P r (ε * r))
      (deriv (fun r ↦ P r (ε * ρ)) ρ + ε • deriv (fun t ↦ P ρ t) (ε * ρ)) ρ := by
  set DP := fderiv ℝ (Function.uncurry P) (ρ, ε * ρ)
  have hDP : HasFDerivAt (Function.uncurry P) DP (ρ, ε * ρ) :=
    (hP.differentiable one_ne_zero (ρ, ε * ρ)).hasFDerivAt
  have h_diag : HasDerivAt (fun r ↦ P r (ε * r)) (DP (1, ε)) ρ := by
    have hmul : HasDerivAt (fun r : ℝ ↦ ε * r) ε ρ := by
      simpa using (hasDerivAt_id ρ).const_mul ε
    have hc := (hasDerivAt_id ρ).hasFDerivAt.prodMk hmul.hasFDerivAt
    simpa [Function.comp_def] using (hDP.comp ρ hc).hasDerivAt
  have h_fst : HasDerivAt (fun r ↦ P r (ε * ρ)) (DP (1, 0)) ρ := by
    have hc := (hasDerivAt_id ρ).hasFDerivAt.prodMk (hasDerivAt_const ρ (ε * ρ)).hasFDerivAt
    simpa [Function.comp_def] using (hDP.comp ρ hc).hasDerivAt
  have h_snd : HasDerivAt (fun t ↦ P ρ t) (DP (0, 1)) (ε * ρ) := by
    have hc := (hasDerivAt_const (ε * ρ) ρ).hasFDerivAt.prodMk
      (hasDerivAt_id (ε * ρ)).hasFDerivAt
    simpa [Function.comp_def] using (hDP.comp (ε * ρ) hc).hasDerivAt
  refine h_diag.congr_deriv ?_
  have hsplit : (1, ε) = (1, (0 : ℝ)) + ε • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, h_fst.deriv, h_snd.deriv]

/-- End-to-end leading-order variational ODE extracted from a family of rescaled delayed network
solutions of the form $Y_i^\varepsilon(\rho) = \gamma(\rho + \varphi_i(\varepsilon\rho))
+ \varepsilon P_i(\rho, \varepsilon\rho, \varepsilon)$ at slow time $t_0 \in \mathbb{R}$, fixed
slow-time delay $\eta = \varepsilon\Omega\tau(\varepsilon)$, and fixed phase lag
$\zeta \equiv \Omega\tau(\varepsilon) \pmod{2\pi}$: assuming $F$ is $C^1$, $G$ is continuous,
each $\varphi_j$ is $C^1$, each $P_j$ is $C^1$ and $2\pi$-periodic in its fast-time argument
$\rho$, $\gamma' = \frac{1}{\Omega} F \circ \gamma$, and $Y^\varepsilon$ solves
`IsRescaledDelayedNetworkSol F G K Ω ε ((ζ + 2πk)/Ω)` for a sequence of nonzero couplings
$\varepsilon_m \to 0$ with $\varepsilon_m (\zeta + 2\pi k_m) = \eta$, dividing the coupled DDE
by $\varepsilon_m$ and letting $m \to \infty$ yields the exact linear non-homogeneous variational
equation
$\partial_\rho y_i(\rho) = \frac{1}{\Omega} DF(\gamma(\rho + \varphi_i(t_0))) y_i(\rho) +
\frac{1}{\Omega}\bigl(\sum_j K_{ij} G(\gamma(\rho + \varphi_i(t_0)), \gamma(\rho - \zeta +
\varphi_j(t_0 - \eta))) - \dot{\varphi}_i(t_0) F(\gamma(\rho + \varphi_i(t_0)))\bigr)$
for $y_i(\rho) = P_i(\rho, t_0, 0)$. -/
theorem appendix_variational_ode_of_rescaledSol {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {G : E → E → E} {K : Fin n → Fin n → ℝ} {γ : ℝ → E}
    {φ : Fin n → ℝ → ℝ} {P : Fin n → ℝ → ℝ → ℝ → E}
    {Ω η ζ t₀ : ℝ} (hΩ : Ω ≠ 0)
    (hF : ContDiff ℝ 1 F) (hG : Continuous (Function.uncurry G))
    (hγ_cont : Continuous γ) (hγ_per : Function.Periodic γ (2 * Real.pi))
    (hγ_ode : ∀ s : ℝ, HasDerivAt γ ((1 / Ω) • F (γ s)) s)
    (hφ : ∀ j : Fin n, ContDiff ℝ 1 (φ j))
    (hP : ∀ j : Fin n, ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ P j q.1 q.2.1 q.2.2))
    (hP_per : ∀ (j : Fin n) (t ε : ℝ), Function.Periodic (fun r ↦ P j r t ε) (2 * Real.pi))
    {εSeq : ℕ → ℝ} {kSeq : ℕ → ℤ}
    (hε_ne : ∀ m, εSeq m ≠ 0)
    (hε_lim : Tendsto εSeq atTop (𝓝 (0 : ℝ)))
    (hη_eq : ∀ m, εSeq m * (ζ + (kSeq m : ℝ) * (2 * Real.pi)) = η)
    (hsol : ∀ m,
      IsRescaledDelayedNetworkSol F G K Ω (εSeq m) ((ζ + (kSeq m : ℝ) * (2 * Real.pi)) / Ω)
        (fun j r ↦ γ (r + φ j (t₀ + εSeq m * r)) + εSeq m • P j r (t₀ + εSeq m * r) (εSeq m)))
    (i : Fin n) (ρ : ℝ) :
    HasDerivAt (fun r ↦ P i r t₀ 0)
      ((1 / Ω) • fderiv ℝ F (γ (ρ + φ i t₀)) (P i ρ t₀ 0) +
        (1 / Ω) • ((∑ j : Fin n,
          K i j • G (γ (ρ + φ i t₀)) (γ (ρ - ζ + φ j (t₀ - η)))) -
          deriv (φ i) t₀ • F (γ (ρ + φ i t₀)))) ρ := by
  have hP0_cd : ContDiff ℝ 1 (fun r : ℝ ↦ P i r t₀ 0) :=
    (hP i).comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
  refine (hP0_cd.differentiable one_ne_zero ρ).hasDerivAt.congr_deriv ?_
  have hDP_cont : Continuous (fun ε : ℝ ↦
      fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ P i q.1 q.2.1 q.2.2) (ρ, t₀ + ε * ρ, ε)) :=
    ((hP i).continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk
        ((continuous_const.add (continuous_id.mul continuous_const)).prodMk continuous_id))
  have hP_d_eq : ∀ ε : ℝ,
      deriv (fun r ↦ P i r (t₀ + ε * r) ε) ρ =
        fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ P i q.1 q.2.1 q.2.2) (ρ, t₀ + ε * ρ, ε) (1, ε, 0) := by
    intro ε
    have hDP := ((hP i).differentiable one_ne_zero (ρ, t₀ + ε * ρ, ε)).hasFDerivAt
    have hlin : HasDerivAt (fun r : ℝ ↦ t₀ + ε * r) ε ρ := by
      simpa using ((hasDerivAt_id ρ).const_mul ε).const_add t₀
    have hc := (hasDerivAt_id ρ).hasFDerivAt.prodMk
      (hlin.hasFDerivAt.prodMk (hasDerivAt_const ρ ε).hasFDerivAt)
    have hcomp := (hDP.comp ρ hc).hasDerivAt
    simpa [Function.comp_def] using hcomp.deriv
  have hP_d_lim : Tendsto (fun m : ℕ ↦ deriv (fun r ↦ P i r (t₀ + εSeq m * r) (εSeq m)) ρ) atTop
      (𝓝 (deriv (fun r ↦ P i r t₀ 0) ρ)) := by
    have h0_eq : deriv (fun r ↦ P i r t₀ 0) ρ =
        fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ P i q.1 q.2.1 q.2.2) (ρ, t₀, 0) (1, 0, 0) := by
      simpa [zero_mul, add_zero] using hP_d_eq 0
    rw [h0_eq]
    have happly_cont : Continuous (fun ε : ℝ ↦
        fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ P i q.1 q.2.1 q.2.2) (ρ, t₀ + ε * ρ, ε) (1, ε, 0)) :=
      hDP_cont.clm_apply (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    have hlim : Tendsto (fun m : ℕ ↦
        fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ P i q.1 q.2.1 q.2.2)
          (ρ, t₀ + εSeq m * ρ, εSeq m) (1, εSeq m, 0)) atTop
        (𝓝 (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ P i q.1 q.2.1 q.2.2)
          (ρ, t₀ + 0 * ρ, 0) (1, 0, 0))) :=
      (happly_cont.tendsto 0).comp hε_lim
    rw [zero_mul, add_zero] at hlim
    exact hlim.congr fun m ↦ (hP_d_eq (εSeq m)).symm
  have hF_quot : Tendsto (fun m : ℕ ↦
      (εSeq m)⁻¹ • (F (γ (ρ + φ i (t₀ + εSeq m * ρ)) +
          εSeq m • P i ρ (t₀ + εSeq m * ρ) (εSeq m)) -
        F (γ (ρ + φ i (t₀ + εSeq m * ρ))))) atTop
      (𝓝 (fderiv ℝ F (γ (ρ + φ i t₀)) (P i ρ t₀ 0))) := by
    let a : ℝ → E := fun ε ↦ γ (ρ + φ i (t₀ + ε * ρ))
    let p : ℝ → E := fun ε ↦ P i ρ (t₀ + ε * ρ) ε
    have ha_cont : Continuous a :=
      hγ_cont.comp (continuous_const.add (((hφ i).continuous).comp
        (continuous_const.add (continuous_id.mul continuous_const))))
    have hp_cont : Continuous p :=
      ((hP i).continuous).comp (continuous_const.prodMk
        ((continuous_const.add (continuous_id.mul continuous_const)).prodMk continuous_id))
    have hF_strict : HasStrictFDerivAt F (fderiv ℝ F (a 0)) (a 0) :=
      hF.hasStrictFDerivAt one_ne_zero
    have h_inner_zero : Tendsto (fun ε : ℝ ↦ (a ε + ε • p ε, a ε)) (𝓝 (0 : ℝ)) (𝓝 (a 0, a 0)) := by
      have h1 : Tendsto (fun ε : ℝ ↦ a ε + ε • p ε) (𝓝 (0 : ℝ)) (𝓝 (a 0 + (0 : ℝ) • p 0)) :=
        (ha_cont.tendsto 0).add (tendsto_id.smul (hp_cont.tendsto 0))
      rw [zero_smul, add_zero] at h1
      exact h1.prodMk_nhds (ha_cont.tendsto 0)
    have ho : (fun ε : ℝ ↦ F (a ε + ε • p ε) - F (a ε) - fderiv ℝ F (a 0) (ε • p ε)) =o[𝓝 (0 : ℝ)]
        (fun ε : ℝ ↦ ε • p ε) := by
      have hcomp := hF_strict.isLittleO.comp_tendsto h_inner_zero
      refine hcomp.congr' (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun ε ↦ ?_)
      · simp [add_sub_cancel_left]
      · simp [add_sub_cancel_left]
    have hbig : (fun ε : ℝ ↦ ε • p ε) =O[𝓝 (0 : ℝ)] id := by
      have hbdd : ∀ᶠ ε in 𝓝 (0 : ℝ), ‖p ε‖ ≤ ‖p 0‖ + 1 :=
        (hp_cont.tendsto 0).norm.eventually (ge_mem_nhds (lt_add_one ‖p 0‖))
      refine Asymptotics.IsBigO.of_bound (‖p 0‖ + 1) (hbdd.mono fun ε hε ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right hε (abs_nonneg ε)
    have ho_seq := (ho.trans_isBigO hbig).comp_tendsto hε_lim
    have hrem_zero : Tendsto (fun m : ℕ ↦
        (εSeq m)⁻¹ • (F (a (εSeq m) + εSeq m • p (εSeq m)) - F (a (εSeq m))) -
          fderiv ℝ F (a 0) (p (εSeq m))) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun m : ℕ ↦
          ‖F (a (εSeq m) + εSeq m • p (εSeq m)) - F (a (εSeq m)) -
            fderiv ℝ F (a 0) (εSeq m • p (εSeq m))‖ / ‖εSeq m‖) atTop (𝓝 0) :=
        ho_seq.norm_norm.tendsto_div_nhds_zero
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine hdiv.congr fun m ↦ ?_
      have hε : εSeq m ≠ 0 := hε_ne m
      rw [map_smul, div_eq_inv_mul, ← norm_inv, ← norm_smul, smul_sub, smul_smul,
        inv_mul_cancel₀ hε, one_smul]
    have hlin_lim : Tendsto (fun m : ℕ ↦ fderiv ℝ F (a 0) (p (εSeq m))) atTop
        (𝓝 (fderiv ℝ F (a 0) (p 0))) :=
      (((fderiv ℝ F (a 0)).continuous.comp hp_cont).tendsto 0).comp hε_lim
    have hsum := hrem_zero.add hlin_lim
    rw [zero_add] at hsum
    have ha0 : a 0 = γ (ρ + φ i t₀) := by simp [a]
    have hp0 : p 0 = P i ρ t₀ 0 := by simp [p]
    rw [ha0, hp0] at hsum
    refine hsum.congr fun m ↦ ?_
    simp [a, p]
  have hRHS_lim : Tendsto (fun m : ℕ ↦
      (1 / Ω) • ((εSeq m)⁻¹ • (F (γ (ρ + φ i (t₀ + εSeq m * ρ)) +
            εSeq m • P i ρ (t₀ + εSeq m * ρ) (εSeq m)) -
          F (γ (ρ + φ i (t₀ + εSeq m * ρ)))) +
        ((∑ j : Fin n, K i j • G (γ (ρ + φ i (t₀ + εSeq m * ρ)) +
              εSeq m • P i ρ (t₀ + εSeq m * ρ) (εSeq m))
            (γ (ρ - ζ + φ j (t₀ + εSeq m * ρ - η)) +
              εSeq m • P j (ρ - ζ) (t₀ + εSeq m * ρ - η) (εSeq m))) -
          deriv (φ i) (t₀ + εSeq m * ρ) • F (γ (ρ + φ i (t₀ + εSeq m * ρ)))))) atTop
      (𝓝 ((1 / Ω) • fderiv ℝ F (γ (ρ + φ i t₀)) (P i ρ t₀ 0) +
        (1 / Ω) • ((∑ j : Fin n, K i j • G (γ (ρ + φ i t₀)) (γ (ρ - ζ + φ j (t₀ - η)))) -
          deriv (φ i) t₀ • F (γ (ρ + φ i t₀))))) := by
    have hsum_lim : Tendsto (fun m : ℕ ↦
        ∑ j : Fin n, K i j • G (γ (ρ + φ i (t₀ + εSeq m * ρ)) +
              εSeq m • P i ρ (t₀ + εSeq m * ρ) (εSeq m))
            (γ (ρ - ζ + φ j (t₀ + εSeq m * ρ - η)) +
              εSeq m • P j (ρ - ζ) (t₀ + εSeq m * ρ - η) (εSeq m))) atTop
        (𝓝 (∑ j : Fin n, K i j • G (γ (ρ + φ i t₀)) (γ (ρ - ζ + φ j (t₀ - η))))) := by
      have hsum_cont : Continuous (fun ε : ℝ ↦
          ∑ j : Fin n, K i j • G (γ (ρ + φ i (t₀ + ε * ρ)) + ε • P i ρ (t₀ + ε * ρ) ε)
            (γ (ρ - ζ + φ j (t₀ + ε * ρ - η)) + ε • P j (ρ - ζ) (t₀ + ε * ρ - η) ε)) := by
        refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
        have hx_cont : Continuous (fun ε : ℝ ↦
            γ (ρ + φ i (t₀ + ε * ρ)) + ε • P i ρ (t₀ + ε * ρ) ε) :=
          (hγ_cont.comp (continuous_const.add (((hφ i).continuous).comp
            (continuous_const.add (continuous_id.mul continuous_const))))).add
            (continuous_id.smul (((hP i).continuous).comp (continuous_const.prodMk
              ((continuous_const.add (continuous_id.mul continuous_const)).prodMk continuous_id))))
        have hy_cont : Continuous (fun ε : ℝ ↦
            γ (ρ - ζ + φ j (t₀ + ε * ρ - η)) + ε • P j (ρ - ζ) (t₀ + ε * ρ - η) ε) :=
          (hγ_cont.comp (continuous_const.add (((hφ j).continuous).comp
            ((continuous_const.add (continuous_id.mul continuous_const)).sub
              continuous_const)))).add
            (continuous_id.smul (((hP j).continuous).comp (continuous_const.prodMk
              (((continuous_const.add (continuous_id.mul continuous_const)).sub
                continuous_const).prodMk continuous_id))))
        exact continuous_const.smul (hG.comp (hx_cont.prodMk hy_cont))
      have ht := (hsum_cont.tendsto 0).comp hε_lim
      simpa [Function.comp_def, zero_mul, add_zero, zero_smul] using ht
    have hdrift_lim : Tendsto (fun m : ℕ ↦
        deriv (φ i) (t₀ + εSeq m * ρ) • F (γ (ρ + φ i (t₀ + εSeq m * ρ)))) atTop
        (𝓝 (deriv (φ i) t₀ • F (γ (ρ + φ i t₀)))) := by
      have h1 : Continuous (fun ε : ℝ ↦ deriv (φ i) (t₀ + ε * ρ) • F (γ (ρ + φ i (t₀ + ε * ρ)))) :=
        (((hφ i).continuous_deriv le_rfl).comp
          (continuous_const.add (continuous_id.mul continuous_const))).smul
          (hF.continuous.comp (hγ_cont.comp (continuous_const.add
            (((hφ i).continuous).comp
              (continuous_const.add (continuous_id.mul continuous_const))))))
      have ht := (h1.tendsto 0).comp hε_lim
      simpa [Function.comp_def, zero_mul, add_zero] using ht
    rw [← smul_add]
    exact (hF_quot.add (hsum_lim.sub hdrift_lim)).const_smul (1 / Ω)
  have hseq_eq : ∀ m : ℕ,
      deriv (fun r ↦ P i r (t₀ + εSeq m * r) (εSeq m)) ρ =
        (1 / Ω) • ((εSeq m)⁻¹ • (F (γ (ρ + φ i (t₀ + εSeq m * ρ)) +
              εSeq m • P i ρ (t₀ + εSeq m * ρ) (εSeq m)) -
            F (γ (ρ + φ i (t₀ + εSeq m * ρ)))) +
          ((∑ j : Fin n, K i j • G (γ (ρ + φ i (t₀ + εSeq m * ρ)) +
                εSeq m • P i ρ (t₀ + εSeq m * ρ) (εSeq m))
              (γ (ρ - ζ + φ j (t₀ + εSeq m * ρ - η)) +
                εSeq m • P j (ρ - ζ) (t₀ + εSeq m * ρ - η) (εSeq m))) -
            deriv (φ i) (t₀ + εSeq m * ρ) • F (γ (ρ + φ i (t₀ + εSeq m * ρ))))) := by
    intro m
    let ε := εSeq m
    have hε : ε ≠ 0 := hε_ne m
    let k := kSeq m
    have htau : Ω * ((ζ + (k : ℝ) * (2 * Real.pi)) / Ω) = ζ + (k : ℝ) * (2 * Real.pi) :=
      mul_div_cancel₀ _ hΩ
    have hφ_shift : ContDiff ℝ 1 (fun s : ℝ ↦ φ i (t₀ + s)) :=
      (hφ i).comp (contDiff_const.add contDiff_id)
    have hP_diff : DifferentiableAt ℝ (fun r ↦ P i r (t₀ + ε * r) ε) ρ := by
      have hcd : ContDiff ℝ 1 (fun r ↦ P i r (t₀ + ε * r) ε) :=
        (hP i).comp (contDiff_id.prodMk
          ((contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk contDiff_const))
      exact hcd.differentiable one_ne_zero ρ
    have hLHS := appendix_perturbation_deriv (φ := fun s ↦ φ i (t₀ + s))
      (P := fun r s ↦ P i r (t₀ + s) ε) hγ_ode (hφ_shift.differentiable one_ne_zero (ε * ρ))
      hP_diff
    have hd_shift : deriv (fun s : ℝ ↦ φ i (t₀ + s)) (ε * ρ) = deriv (φ i) (t₀ + ε * ρ) := by
      have hd := ((hφ i).differentiable one_ne_zero (t₀ + ε * ρ)).hasDerivAt.comp (ε * ρ)
        ((hasDerivAt_id (ε * ρ)).const_add t₀)
      simpa [Function.comp_def] using hd.deriv
    rw [hd_shift] at hLHS
    have hRHS := hsol m i ρ
    have heq_d := hLHS.unique hRHS
    have hsum_eq :
        ∑ j : Fin n, K i j •
          G (γ (ρ + φ i (t₀ + ε * ρ)) + ε • P i ρ (t₀ + ε * ρ) ε)
            (γ (ρ - Ω * ((ζ + (k : ℝ) * (2 * Real.pi)) / Ω) +
                φ j (t₀ + ε * (ρ - Ω * ((ζ + (k : ℝ) * (2 * Real.pi)) / Ω)))) +
              ε • P j (ρ - Ω * ((ζ + (k : ℝ) * (2 * Real.pi)) / Ω))
                (t₀ + ε * (ρ - Ω * ((ζ + (k : ℝ) * (2 * Real.pi)) / Ω))) ε) =
        ∑ j : Fin n, K i j •
          G (γ (ρ + φ i (t₀ + ε * ρ)) + ε • P i ρ (t₀ + ε * ρ) ε)
            (γ (ρ - ζ + φ j (t₀ + ε * ρ - η)) + ε • P j (ρ - ζ) (t₀ + ε * ρ - η) ε) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2
      rw [htau]
      have ht_arg : t₀ + ε * (ρ - (ζ + (k : ℝ) * (2 * Real.pi))) = t₀ + ε * ρ - η := by
        linear_combination -(hη_eq m)
      rw [ht_arg]
      have hγ_arg : ρ - (ζ + (k : ℝ) * (2 * Real.pi)) + φ j (t₀ + ε * ρ - η) =
          (ρ - ζ + φ j (t₀ + ε * ρ - η)) - k • (2 * Real.pi) := by
        rw [zsmul_eq_mul]; ring
      have hP_arg : ρ - (ζ + (k : ℝ) * (2 * Real.pi)) = (ρ - ζ) - k • (2 * Real.pi) := by
        rw [zsmul_eq_mul]; ring
      rw [hγ_arg, hγ_per.sub_zsmul_eq k, hP_arg, (hP_per j _ ε).sub_zsmul_eq k]
    rw [hsum_eq] at heq_d
    have hε_mul : ε • deriv (fun r ↦ P i r (t₀ + ε * r) ε) ρ =
        (1 / Ω) • (F (γ (ρ + φ i (t₀ + ε * ρ)) + ε • P i ρ (t₀ + ε * ρ) ε) -
          F (γ (ρ + φ i (t₀ + ε * ρ)))) +
        (ε / Ω) • ((∑ j : Fin n, K i j • G (γ (ρ + φ i (t₀ + ε * ρ)) + ε • P i ρ (t₀ + ε * ρ) ε)
            (γ (ρ - ζ + φ j (t₀ + ε * ρ - η)) + ε • P j (ρ - ζ) (t₀ + ε * ρ - η) ε)) -
          deriv (φ i) (t₀ + ε * ρ) • F (γ (ρ + φ i (t₀ + ε * ρ)))) := by
      have h1 : (1 + ε * deriv (φ i) (t₀ + ε * ρ)) • ((1 / Ω) • F (γ (ρ + φ i (t₀ + ε * ρ)))) =
          (1 / Ω) • F (γ (ρ + φ i (t₀ + ε * ρ))) +
          (ε / Ω) • (deriv (φ i) (t₀ + ε * ρ) • F (γ (ρ + φ i (t₀ + ε * ρ)))) := by
        rw [add_smul, one_smul, smul_smul, smul_smul]
        congr 1
        ring_nf
      rw [h1] at heq_d
      have h2 := eq_sub_of_add_eq' heq_d
      rw [h2, smul_sub, smul_sub]
      abel
    have hscaled := congrArg (fun v : E ↦ ε⁻¹ • v) hε_mul
    rw [smul_smul, inv_mul_cancel₀ hε, one_smul] at hscaled
    rw [hscaled, smul_add, smul_smul, smul_smul, smul_add, smul_smul]
    congr 1
    · congr 1; ring
    · congr 1; field_simp
  exact tendsto_nhds_unique (hP_d_lim.congr hseq_eq) hRHS_lim

/-- Adjoint linear homogeneous equation
$\frac{dQ}{d\rho} = -\frac{1}{\Omega} [DF(\gamma(\rho + \varphi))]^* Q(\rho)$
along a shifted rescaled orbit $\rho \mapsto \gamma(\rho + \varphi)$. -/
def IsAppendixAdjointSol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E → E) (γ : ℝ → E) (Ω φ : ℝ) (Q : ℝ → E) : Prop :=
  ∀ ρ : ℝ,
    HasDerivAt Q (-((1 / Ω) • (fderiv ℝ F (γ (ρ + φ))).adjoint (Q ρ))) ρ

theorem isAppendixAdjointSol_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E → E) (γ : ℝ → E) (Ω φ : ℝ) (Q : ℝ → E) :
    IsAppendixAdjointSol F γ Ω φ Q =
      (∀ ρ : ℝ,
        HasDerivAt Q (-((1 / Ω) • (fderiv ℝ F (γ (ρ + φ))).adjoint (Q ρ))) ρ) :=
  rfl

@[simp, grind =]
theorem isAppendixAdjointSol_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E → E) (γ : ℝ → E) (Ω φ : ℝ) (Q : ℝ → E) :
    IsAppendixAdjointSol F γ Ω φ Q ↔
      ∀ ρ : ℝ,
        HasDerivAt Q (-((1 / Ω) • (fderiv ℝ F (γ (ρ + φ))).adjoint (Q ρ))) ρ :=
  Iff.rfl

/-- Phase-shift covariance of the adjoint equation: if $q_0(\rho)$ solves the adjoint equation at
phase offset $0$, then $\rho \mapsto q_0(\rho + \varphi)$ solves it at phase offset $\varphi$. -/
theorem isAppendixAdjointSol_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {F : E → E} {γ q₀ : ℝ → E} {Ω : ℝ}
    (hq₀ : IsAppendixAdjointSol F γ Ω 0 q₀) (φ : ℝ) :
    IsAppendixAdjointSol F γ Ω φ (fun ρ ↦ q₀ (ρ + φ)) := by
  intro ρ
  have hshift : HasDerivAt (fun r : ℝ ↦ r + φ) 1 ρ := by
    simpa using (hasDerivAt_id ρ).add_const φ
  have hcomp := (hq₀ (ρ + φ)).scomp ρ hshift
  rw [one_smul, add_zero] at hcomp
  exact hcomp

private theorem adjoint_real_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) (L : E →L[ℝ] E) :
    (c • L).adjoint = c • L.adjoint := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  simp only [FunLike.coe_smul, Pi.smul_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, ContinuousLinearMap.adjoint_inner_left]

/-- Fredholm orthogonality necessity for the $2\pi$-periodic non-homogeneous linearized system:
if $y$ and $q$ are $C^1$ $2\pi$-periodic functions solving $\dot{y}(\rho) = \frac{1}{\Omega}
DF(\gamma(\rho + \varphi)) y(\rho) + b(\rho)$ and the adjoint equation
$\dot{q}(\rho) = -\frac{1}{\Omega} DF(\gamma(\rho + \varphi))^* q(\rho)$, then
$\frac{1}{2\pi} \int_0^{2\pi} \langle q(\rho), b(\rho) \rangle\,d\rho = 0$. -/
theorem appendix_fredholm_orthogonality
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : E → E} {γ y q b : ℝ → E} {Ω φ : ℝ}
    (hF_diff : Differentiable ℝ F)
    (hDF : Continuous (fun ρ ↦ fderiv ℝ F (γ (ρ + φ))))
    (hy_c1 : ContDiff ℝ 1 y) (hy_per : Function.Periodic y (2 * Real.pi))
    (hq_c1 : ContDiff ℝ 1 q) (hq_per : Function.Periodic q (2 * Real.pi))
    (hq_adj : IsAppendixAdjointSol F γ Ω φ q)
    (hy_eq : ∀ ρ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt y ((1 / Ω) • fderiv ℝ F (γ (ρ + φ)) (y ρ) + b ρ) ρ) :
    Dynamics.phaseAverage (fun ρ ↦ ⟪q ρ, b ρ⟫) = 0 := by
  let FΩ : E → E := fun x ↦ (1 / Ω) • F x
  let χ : ℝ → E := fun ρ ↦ γ (ρ + φ)
  have hfderiv_FΩ : ∀ x : E, fderiv ℝ FΩ x = (1 / Ω) • fderiv ℝ F x := fun x ↦
    ((hF_diff x).hasFDerivAt.const_smul (1 / Ω)).fderiv
  have hDFΩ : Continuous (fun ρ ↦ fderiv ℝ FΩ (χ ρ)) := by
    simp_rw [hfderiv_FΩ]
    exact (continuous_const (y := (1 / Ω : ℝ))).smul hDF
  have hq_adj' : ∀ ρ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      Dynamics.periodicAdjointOp FΩ χ q ρ = 0 := by
    intro ρ _
    rw [Dynamics.periodicAdjointOp_apply, hfderiv_FΩ (χ ρ), adjoint_real_smul,
      FunLike.coe_smul, Pi.smul_apply, (hq_adj ρ).deriv]
    abel
  have hy_eq' : ∀ ρ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      Dynamics.periodicVariationalOp FΩ χ y ρ = b ρ := by
    intro ρ hρ
    rw [Dynamics.periodicVariationalOp_apply, hfderiv_FΩ (χ ρ),
      FunLike.coe_smul, Pi.smul_apply, (hy_eq ρ hρ).deriv]
    abel
  have hint0 := Dynamics.integral_inner_eq_zero_of_periodicVariationalOp_eq
    hy_c1 hy_per hq_c1 hq_per hDFΩ hq_adj' hy_eq'
  rw [Dynamics.phaseAverage_def, hint0, mul_zero]

/-- Equivalence between derivative normalization
$\frac{1}{2\pi} \int_0^{2\pi} \langle q(\rho), \gamma'(\rho) \rangle\,d\rho = 1$ and rescaled
vector-field normalization
$\frac{1}{2\pi\Omega} \int_0^{2\pi} \langle q(\rho), F(\gamma(\rho)) \rangle\,d\rho = 1$ along
$\gamma'(\rho) = \frac{1}{\Omega} F(\gamma(\rho))$. -/
theorem appendix_normalization_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {γ q : ℝ → E} {Ω : ℝ}
    (hγ : ∀ ρ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt γ ((1 / Ω) • F (γ ρ)) ρ) :
    Dynamics.phaseAverage (fun ρ ↦ ⟪q ρ, deriv γ ρ⟫) = 1 ↔
      (2 * Real.pi * Ω)⁻¹ * ∫ ρ in (0 : ℝ)..(2 * Real.pi), ⟪q ρ, F (γ ρ)⟫ = 1 := by
  rw [Dynamics.rescaled_normalization_eq_deriv hγ]

private theorem appendix_coupling_average_eq {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : E → E → E} {γ q : ℝ → E}
    (hG_cont : Continuous (Function.uncurry G))
    (hγ_cont : Continuous γ) (hγ_per : Function.Periodic γ (2 * Real.pi))
    (hq_cont : Continuous q) (hq_per : Function.Periodic q (2 * Real.pi))
    (K : Fin n → Fin n → ℝ) (Ω τ : ℝ) (φ φDel : Fin n → ℝ) (i : Fin n) :
    (2 * Real.pi * Ω)⁻¹ * ∫ ρ in (0 : ℝ)..(2 * Real.pi),
        ⟪q (ρ + φ i), ∑ j : Fin n, K i j • G (γ (ρ + φ i)) (γ (ρ - Ω * τ + φDel j))⟫ =
      (1 / Ω) * ∑ j : Fin n, K i j * interactionFunH q γ G (φDel j - φ i - Ω * τ) := by
  have hint_j : ∀ j : Fin n, IntervalIntegrable
      (fun ρ ↦ K i j * ⟪q (ρ + φ i), G (γ (ρ + φ i)) (γ (ρ - Ω * τ + φDel j))⟫)
      volume 0 (2 * Real.pi) := by
    intro j
    have hq_shift : Continuous (fun ρ ↦ q (ρ + φ i)) :=
      hq_cont.comp (continuous_id.add continuous_const)
    have hγ₁ : Continuous (fun ρ ↦ γ (ρ + φ i)) :=
      hγ_cont.comp (continuous_id.add continuous_const)
    have hγ₂ : Continuous (fun ρ ↦ γ (ρ - Ω * τ + φDel j)) :=
      hγ_cont.comp ((continuous_id.sub continuous_const).add continuous_const)
    have hG_comp : Continuous (fun ρ ↦ G (γ (ρ + φ i)) (γ (ρ - Ω * τ + φDel j))) :=
      hG_cont.comp (hγ₁.prodMk hγ₂)
    exact (continuous_const.mul (hq_shift.inner hG_comp)).intervalIntegrable 0 (2 * Real.pi)
  have hinner_sum : (fun ρ ↦
      ⟪q (ρ + φ i), ∑ j : Fin n, K i j • G (γ (ρ + φ i)) (γ (ρ - Ω * τ + φDel j))⟫) =
      fun ρ ↦ ∑ j : Fin n, K i j * ⟪q (ρ + φ i), G (γ (ρ + φ i)) (γ (ρ - Ω * τ + φDel j))⟫ := by
    ext ρ
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right]
  have havg_sum : Dynamics.phaseAverage (fun ρ ↦
      ⟪q (ρ + φ i), ∑ j : Fin n, K i j • G (γ (ρ + φ i)) (γ (ρ - Ω * τ + φDel j))⟫) =
      ∑ j : Fin n, K i j * interactionFunH q γ G (φDel j - φ i - Ω * τ) := by
    rw [hinner_sum, Dynamics.phaseAverage_sum (fun j _ ↦ hint_j j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Dynamics.phaseAverage_smul]
    congr 1
    let g : ℝ → ℝ := fun s ↦ ⟪q s, G (γ s) (γ (s + (φDel j - φ i - Ω * τ)))⟫
    have hg_per : Function.Periodic g (2 * Real.pi) := by
      intro s
      have heq : s + 2 * Real.pi + (φDel j - φ i - Ω * τ) =
          (s + (φDel j - φ i - Ω * τ)) + 2 * Real.pi := by ring
      dsimp [g]
      rw [hq_per s, hγ_per s, heq, hγ_per (s + (φDel j - φ i - Ω * τ))]
    have hg_shift : (fun ρ ↦ ⟪q (ρ + φ i), G (γ (ρ + φ i)) (γ (ρ - Ω * τ + φDel j))⟫) =
        fun ρ ↦ g (ρ + φ i) := by
      ext ρ
      have heq : ρ + φ i + (φDel j - φ i - Ω * τ) = ρ - Ω * τ + φDel j := by ring
      dsimp [g]
      rw [heq]
    rw [hg_shift, hg_per.phaseAverage_add_right (φ i), interactionFunH_apply]
  have hmul : (2 * Real.pi * Ω)⁻¹ * ∫ ρ in (0 : ℝ)..(2 * Real.pi),
      ⟪q (ρ + φ i), ∑ j : Fin n, K i j • G (γ (ρ + φ i)) (γ (ρ - Ω * τ + φDel j))⟫ =
      (1 / Ω) * Dynamics.phaseAverage (fun ρ ↦
        ⟪q (ρ + φ i), ∑ j : Fin n, K i j • G (γ (ρ + φ i)) (γ (ρ - Ω * τ + φDel j))⟫) := by
    rw [Dynamics.phaseAverage_def]
    ring
  rw [hmul, havg_sum]

/-- Repaired phase-drift extraction from Fredholm orthogonality: for a time-rescaled
$2\pi$-periodic orbit $\gamma$ solving $\gamma'(\rho) = \frac{1}{\Omega} F(\gamma(\rho))$
($\Omega \neq 0$) and a $2\pi$-periodic adjoint vector $q$ satisfying the true derivative
normalization $\frac{1}{2\pi} \int_0^{2\pi} \langle q(\rho), \gamma'(\rho) \rangle\,d\rho = 1$
(equivalently $\frac{1}{2\pi\Omega} \int_0^{2\pi} \langle q(\rho), F(\gamma(\rho))
\rangle\,d\rho = 1$), Fredholm orthogonality forces
$\dot{\varphi}_i = \frac{1}{\Omega} \sum_{j=1}^n K_{ij}
  H(\varphi_j(t - \eta) - \varphi_i(t) - \Omega\tau)$. -/
theorem appendix_phaseDrift_repaired {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {G : E → E → E} {γ q : ℝ → E} {Ω τ : ℝ}
    (hΩ : Ω ≠ 0) (hF_cont : Continuous F) (hG_cont : Continuous (Function.uncurry G))
    (hγ_cont : Continuous γ) (hγ_per : Function.Periodic γ (2 * Real.pi))
    (hγ_deriv : ∀ ρ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt γ ((1 / Ω) • F (γ ρ)) ρ)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q (2 * Real.pi))
    (hnorm : Dynamics.phaseAverage (fun ρ ↦ ⟪q ρ, deriv γ ρ⟫) = 1)
    (K : Fin n → Fin n → ℝ) (φ φDel φDot : Fin n → ℝ) (i : Fin n)
    (horth : Dynamics.phaseAverage (fun ρ ↦
      ⟪q (ρ + φ i), (1 / Ω) • ((∑ j : Fin n,
        K i j • G (γ (ρ + φ i)) (γ (ρ - Ω * τ + φDel j))) -
        φDot i • F (γ (ρ + φ i)))⟫) = 0) :
    φDot i = (1 / Ω) * ∑ j : Fin n, K i j * interactionFunH q γ G (φDel j - φ i - Ω * τ) := by
  have hnorm_unshifted :
      (2 * Real.pi * Ω)⁻¹ * ∫ ρ in (0 : ℝ)..(2 * Real.pi), ⟪q ρ, F (γ ρ)⟫ = 1 :=
    (appendix_normalization_iff hγ_deriv).mp hnorm
  have hqF_per : Function.Periodic (fun ρ ↦ ⟪q ρ, F (γ ρ)⟫) (2 * Real.pi) := by
    intro ρ
    dsimp
    rw [hq_per ρ, hγ_per ρ]
  have hnorm_shifted :
      (2 * Real.pi * Ω)⁻¹ * ∫ ρ in (0 : ℝ)..(2 * Real.pi),
        ⟪q (ρ + φ i), F (γ (ρ + φ i))⟫ = 1 := by
    have hshift := hqF_per.phaseAverage_add_right (φ i)
    rw [Dynamics.phaseAverage_def, Dynamics.phaseAverage_def] at hshift
    calc
      (2 * Real.pi * Ω)⁻¹ * ∫ ρ in (0 : ℝ)..(2 * Real.pi), ⟪q (ρ + φ i), F (γ (ρ + φ i))⟫
        = Ω⁻¹ * ((2 * Real.pi)⁻¹ *
            ∫ ρ in (0 : ℝ)..(2 * Real.pi), ⟪q (ρ + φ i), F (γ (ρ + φ i))⟫) := by ring
      _ = Ω⁻¹ * ((2 * Real.pi)⁻¹ * ∫ ρ in (0 : ℝ)..(2 * Real.pi), ⟪q ρ, F (γ ρ)⟫) := by
            rw [hshift]
      _ = (2 * Real.pi * Ω)⁻¹ * ∫ ρ in (0 : ℝ)..(2 * Real.pi), ⟪q ρ, F (γ ρ)⟫ := by ring
      _ = 1 := hnorm_unshifted
  let Kvec : ℝ → E := fun ρ ↦
    ∑ j : Fin n, K i j • G (γ (ρ + φ i)) (γ (ρ - Ω * τ + φDel j))
  have hq_shift : Continuous (fun ρ ↦ q (ρ + φ i)) :=
    hq_cont.comp (continuous_id.add continuous_const)
  have hγ_shift : Continuous (fun ρ ↦ γ (ρ + φ i)) :=
    hγ_cont.comp (continuous_id.add continuous_const)
  have hKvec_cont : Continuous Kvec := by
    fun_prop
  have hintK : IntervalIntegrable (fun ρ ↦ ⟪q (ρ + φ i), Kvec ρ⟫) volume 0 (2 * Real.pi) :=
    (hq_shift.inner hKvec_cont).intervalIntegrable 0 (2 * Real.pi)
  have hintF : IntervalIntegrable (fun ρ ↦ ⟪q (ρ + φ i), F (γ (ρ + φ i))⟫)
      volume 0 (2 * Real.pi) :=
    (hq_shift.inner (hF_cont.comp hγ_shift)).intervalIntegrable 0 (2 * Real.pi)
  have hdrift := Dynamics.phaseDrift_eq_of_rescaled_orthogonality hΩ hnorm_shifted
    (K := Kvec) (φDot := φDot i) horth hintK hintF
  rw [hdrift]
  exact appendix_coupling_average_eq hG_cont hγ_cont hγ_per hq_cont hq_per K Ω τ φ φDel i

/-- End-to-end phase-drift derivation from a smooth family of solutions of the rescaled delayed
network `IsRescaledDelayedNetworkSol`: combining `appendix_variational_ode_of_rescaledSol`,
`isAppendixAdjointSol_shift`, `appendix_fredholm_orthogonality`, and
`appendix_phaseDrift_repaired` yields the exact reduced phase-drift equation
$\dot{\varphi}_i(t_0) = \frac{1}{\Omega} \sum_{j=1}^n K_{ij}
H(\varphi_j(t_0 - \eta) - \varphi_i(t_0) - \zeta)$ with zero intermediate hypothesis gaps. -/
theorem rescaledNetworkSol_phaseDrift_eq {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : E → E} {G : E → E → E} {K : Fin n → Fin n → ℝ} {γ q : ℝ → E}
    {φ : Fin n → ℝ → ℝ} {P : Fin n → ℝ → ℝ → ℝ → E}
    {Ω η ζ t₀ : ℝ} (hΩ : Ω ≠ 0)
    (hF : ContDiff ℝ 1 F) (hG : Continuous (Function.uncurry G))
    (hγ_cont : Continuous γ) (hγ_per : Function.Periodic γ (2 * Real.pi))
    (hγ_ode : ∀ s : ℝ, HasDerivAt γ ((1 / Ω) • F (γ s)) s)
    (hq_c1 : ContDiff ℝ 1 q) (hq_per : Function.Periodic q (2 * Real.pi))
    (hq_adj : IsAppendixAdjointSol F γ Ω 0 q)
    (hnorm : Dynamics.phaseAverage (fun ρ ↦ ⟪q ρ, deriv γ ρ⟫) = 1)
    (hφ : ∀ j : Fin n, ContDiff ℝ 1 (φ j))
    (hP : ∀ j : Fin n, ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ P j q.1 q.2.1 q.2.2))
    (hP_per : ∀ (j : Fin n) (t ε : ℝ), Function.Periodic (fun r ↦ P j r t ε) (2 * Real.pi))
    {εSeq : ℕ → ℝ} {kSeq : ℕ → ℤ}
    (hε_ne : ∀ m, εSeq m ≠ 0)
    (hε_lim : Tendsto εSeq atTop (𝓝 (0 : ℝ)))
    (hη_eq : ∀ m, εSeq m * (ζ + (kSeq m : ℝ) * (2 * Real.pi)) = η)
    (hsol : ∀ m,
      IsRescaledDelayedNetworkSol F G K Ω (εSeq m) ((ζ + (kSeq m : ℝ) * (2 * Real.pi)) / Ω)
        (fun j r ↦ γ (r + φ j (t₀ + εSeq m * r)) + εSeq m • P j r (t₀ + εSeq m * r) (εSeq m)))
    (i : Fin n) :
    deriv (φ i) t₀ =
      (1 / Ω) * ∑ j : Fin n, K i j * interactionFunH q γ G (φ j (t₀ - η) - φ i t₀ - ζ) := by
  have hvar : ∀ ρ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun r ↦ P i r t₀ 0)
        ((1 / Ω) • fderiv ℝ F (γ (ρ + φ i t₀)) (P i ρ t₀ 0) +
          (1 / Ω) • ((∑ j : Fin n,
            K i j • G (γ (ρ + φ i t₀)) (γ (ρ - ζ + φ j (t₀ - η)))) -
            deriv (φ i) t₀ • F (γ (ρ + φ i t₀)))) ρ :=
    fun ρ _ ↦ appendix_variational_ode_of_rescaledSol hΩ hF hG hγ_cont hγ_per hγ_ode hφ hP hP_per
      hε_ne hε_lim hη_eq hsol i ρ
  have hq_shift_c1 : ContDiff ℝ 1 (fun ρ ↦ q (ρ + φ i t₀)) :=
    hq_c1.comp (contDiff_id.add contDiff_const)
  have hq_shift_per : Function.Periodic (fun ρ ↦ q (ρ + φ i t₀)) (2 * Real.pi) := fun ρ ↦ by
    have heq : ρ + 2 * Real.pi + φ i t₀ = (ρ + φ i t₀) + 2 * Real.pi := by ring
    dsimp only; rw [heq, hq_per]
  have hy_c1 : ContDiff ℝ 1 (fun r ↦ P i r t₀ 0) :=
    (hP i).comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
  have hDF : Continuous (fun ρ ↦ fderiv ℝ F (γ (ρ + φ i t₀))) :=
    (hF.continuous_fderiv one_ne_zero).comp (hγ_cont.comp (continuous_id.add continuous_const))
  have horth := appendix_fredholm_orthogonality (hF.differentiable one_ne_zero) hDF hy_c1
    (hP_per i t₀ 0) hq_shift_c1 hq_shift_per (isAppendixAdjointSol_shift hq_adj (φ i t₀)) hvar
  have hΩτ : Ω * (ζ / Ω) = ζ := mul_div_cancel₀ ζ hΩ
  have hdrift := appendix_phaseDrift_repaired (τ := ζ / Ω) hΩ hF.continuous hG hγ_cont hγ_per
    (fun ρ _ ↦ hγ_ode ρ) hq_c1.continuous hq_per hnorm K (fun j ↦ φ j t₀)
    (fun j ↦ φ j (t₀ - η)) (fun j ↦ deriv (φ j) t₀) i (by simpa only [hΩτ] using horth)
  simpa only [hΩτ] using hdrift

/-- End-to-end two-oscillator specialization starting directly from `IsFullDelayedPairSol`:
if a smooth family of solutions of the unrescaled coupled delayed pair `IsFullDelayedPairSol`
satisfies the perturbation expansion along the rescaled orbit
$\gamma(\rho) = \tilde{X}(\rho/\Omega)$, then the slow phase deviations satisfy the reduced
delayed phase-model equations
$\dot{\varphi}_1(t_0) = \frac{1}{\Omega} H(\varphi_2(t_0 - \eta) - \varphi_1(t_0) - \zeta)$ and
$\dot{\varphi}_2(t_0) = \frac{1}{\Omega} H(\varphi_1(t_0 - \eta) - \varphi_2(t_0) - \zeta)$. -/
theorem fullDelayedPairSol_phaseDrift_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : E → E} {G : E → E → E} {γ q : ℝ → E}
    {φ₁ φ₂ : ℝ → ℝ} {P₁ P₂ : ℝ → ℝ → ℝ → E}
    {Ω η ζ t₀ : ℝ} (hΩ : Ω ≠ 0)
    (hF : ContDiff ℝ 1 F) (hG : Continuous (Function.uncurry G))
    (hγ_cont : Continuous γ) (hγ_per : Function.Periodic γ (2 * Real.pi))
    (hγ_ode : ∀ s : ℝ, HasDerivAt γ ((1 / Ω) • F (γ s)) s)
    (hq_c1 : ContDiff ℝ 1 q) (hq_per : Function.Periodic q (2 * Real.pi))
    (hq_adj : IsAppendixAdjointSol F γ Ω 0 q)
    (hnorm : Dynamics.phaseAverage (fun ρ ↦ ⟪q ρ, deriv γ ρ⟫) = 1)
    (hφ₁ : ContDiff ℝ 1 φ₁) (hφ₂ : ContDiff ℝ 1 φ₂)
    (hP₁ : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ P₁ q.1 q.2.1 q.2.2))
    (hP₂ : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ P₂ q.1 q.2.1 q.2.2))
    (hP₁_per : ∀ t ε : ℝ, Function.Periodic (fun r ↦ P₁ r t ε) (2 * Real.pi))
    (hP₂_per : ∀ t ε : ℝ, Function.Periodic (fun r ↦ P₂ r t ε) (2 * Real.pi))
    {εSeq : ℕ → ℝ} {kSeq : ℕ → ℤ}
    (hε_ne : ∀ m, εSeq m ≠ 0)
    (hε_lim : Tendsto εSeq atTop (𝓝 (0 : ℝ)))
    (hη_eq : ∀ m, εSeq m * (ζ + (kSeq m : ℝ) * (2 * Real.pi)) = η)
    (hsol : ∀ m,
      IsFullDelayedPairSol F G (εSeq m) ((ζ + (kSeq m : ℝ) * (2 * Real.pi)) / Ω)
        (fun s ↦ γ (Ω * s + φ₁ (t₀ + εSeq m * (Ω * s))) +
          εSeq m • P₁ (Ω * s) (t₀ + εSeq m * (Ω * s)) (εSeq m))
        (fun s ↦ γ (Ω * s + φ₂ (t₀ + εSeq m * (Ω * s))) +
          εSeq m • P₂ (Ω * s) (t₀ + εSeq m * (Ω * s)) (εSeq m))) :
    deriv φ₁ t₀ = (1 / Ω) * interactionFunH q γ G (φ₂ (t₀ - η) - φ₁ t₀ - ζ) ∧
    deriv φ₂ t₀ = (1 / Ω) * interactionFunH q γ G (φ₁ (t₀ - η) - φ₂ t₀ - ζ) := by
  let K : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
  let φ : Fin 2 → ℝ → ℝ := ![φ₁, φ₂]
  let P : Fin 2 → ℝ → ℝ → ℝ → E := ![P₁, P₂]
  have hφ_all : ∀ j : Fin 2, ContDiff ℝ 1 (φ j) := fun j ↦ by
    fin_cases j <;> assumption
  have hP_all : ∀ j : Fin 2, ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ P j q.1 q.2.1 q.2.2) := fun j ↦ by
    fin_cases j <;> assumption
  have hP_per_all : ∀ (j : Fin 2) (t ε : ℝ), Function.Periodic (fun r ↦ P j r t ε) (2 * Real.pi) :=
    fun j ↦ by fin_cases j <;> assumption
  have hres : ∀ m,
      IsRescaledDelayedNetworkSol F G K Ω (εSeq m) ((ζ + (kSeq m : ℝ) * (2 * Real.pi)) / Ω)
        (fun j r ↦ γ (r + φ j (t₀ + εSeq m * r)) + εSeq m • P j r (t₀ + εSeq m * r) (εSeq m)) := by
    intro m
    have hnet := (isFullDelayedPairSol_iff_network F G (εSeq m)
      ((ζ + (kSeq m : ℝ) * (2 * Real.pi)) / Ω) _ _).mp (hsol m)
    have hresc := (isRescaledDelayedNetworkSol_iff hΩ _).mpr hnet
    have heq_fun : (fun (j : Fin 2) (r : ℝ) ↦
        (![fun s ↦ γ (Ω * s + φ₁ (t₀ + εSeq m * (Ω * s))) +
              εSeq m • P₁ (Ω * s) (t₀ + εSeq m * (Ω * s)) (εSeq m),
          fun s ↦ γ (Ω * s + φ₂ (t₀ + εSeq m * (Ω * s))) +
              εSeq m • P₂ (Ω * s) (t₀ + εSeq m * (Ω * s)) (εSeq m)] j) (r / Ω)) =
        fun j r ↦ γ (r + φ j (t₀ + εSeq m * r)) + εSeq m • P j r (t₀ + εSeq m * r) (εSeq m) := by
      ext j r
      fin_cases j <;> simp [φ, P, mul_div_cancel₀ r hΩ]
    rwa [heq_fun] at hresc
  have h0 := rescaledNetworkSol_phaseDrift_eq hΩ hF hG hγ_cont hγ_per hγ_ode hq_c1 hq_per hq_adj
    hnorm hφ_all hP_all hP_per_all hε_ne hε_lim hη_eq hres 0
  have h1 := rescaledNetworkSol_phaseDrift_eq hΩ hF hG hγ_cont hγ_per hγ_ode hq_c1 hq_per hq_adj
    hnorm hφ_all hP_all hP_per_all hε_ne hε_lim hη_eq hres 1
  exact ⟨by simpa [K, φ, Fin.sum_univ_two] using h0, by simpa [K, φ, Fin.sum_univ_two] using h1⟩

/-- Asymptotic $\mathcal{O}(\varepsilon)$ phase-drift extraction when the Fredholm orthogonality
residual is $\mathcal{O}(\varepsilon)$ as $\varepsilon \to 0$. -/
theorem appendix_phaseDrift_repaired_isBigO {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {G : E → E → E} {γ q : ℝ → E} {Ω τ : ℝ}
    (hΩ : Ω ≠ 0) (hF_cont : Continuous F) (hG_cont : Continuous (Function.uncurry G))
    (hγ_cont : Continuous γ) (hγ_per : Function.Periodic γ (2 * Real.pi))
    (hγ_deriv : ∀ ρ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt γ ((1 / Ω) • F (γ ρ)) ρ)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q (2 * Real.pi))
    (hnorm : Dynamics.phaseAverage (fun ρ ↦ ⟪q ρ, deriv γ ρ⟫) = 1)
    (K : Fin n → Fin n → ℝ) (φ φDel : Fin n → ℝ) (φDot : ℝ → ℝ) (i : Fin n)
    (horth : (fun ε : ℝ ↦ Dynamics.phaseAverage (fun ρ ↦
      ⟪q (ρ + φ i), (1 / Ω) • ((∑ j : Fin n,
        K i j • G (γ (ρ + φ i)) (γ (ρ - Ω * τ + φDel j))) -
        φDot ε • F (γ (ρ + φ i)))⟫)) =O[𝓝 (0 : ℝ)] id) :
    (fun ε : ℝ ↦ φDot ε -
      (1 / Ω) * ∑ j : Fin n, K i j * interactionFunH q γ G (φDel j - φ i - Ω * τ)) =O[𝓝 (0 : ℝ)]
      id := by
  let Kvec : ℝ → E := fun ρ ↦
    ∑ j : Fin n, K i j • G (γ (ρ + φ i)) (γ (ρ - Ω * τ + φDel j))
  have hq_shift : Continuous (fun ρ ↦ q (ρ + φ i)) :=
    hq_cont.comp (continuous_id.add continuous_const)
  have hγ_shift : Continuous (fun ρ ↦ γ (ρ + φ i)) :=
    hγ_cont.comp (continuous_id.add continuous_const)
  have hKvec_cont : Continuous Kvec := by
    fun_prop
  have hintK : IntervalIntegrable (fun ρ ↦ ⟪q (ρ + φ i), Kvec ρ⟫) volume 0 (2 * Real.pi) :=
    (hq_shift.inner hKvec_cont).intervalIntegrable 0 (2 * Real.pi)
  have hintF : IntervalIntegrable (fun ρ ↦ ⟪q (ρ + φ i), F (γ (ρ + φ i))⟫)
      volume 0 (2 * Real.pi) :=
    (hq_shift.inner (hF_cont.comp hγ_shift)).intervalIntegrable 0 (2 * Real.pi)
  have hnorm_unshifted := (appendix_normalization_iff hγ_deriv).mp hnorm
  have hqF_per : Function.Periodic (fun ρ ↦ ⟪q ρ, F (γ ρ)⟫) (2 * Real.pi) := fun ρ ↦ by
    dsimp; rw [hq_per ρ, hγ_per ρ]
  have hnorm_shifted :
      (2 * Real.pi * Ω)⁻¹ * ∫ ρ in (0 : ℝ)..(2 * Real.pi),
        ⟪q (ρ + φ i), F (γ (ρ + φ i))⟫ = 1 := by
    have hshift := hqF_per.phaseAverage_add_right (φ i)
    rw [Dynamics.phaseAverage_def, Dynamics.phaseAverage_def] at hshift
    calc
      (2 * Real.pi * Ω)⁻¹ * ∫ ρ in (0 : ℝ)..(2 * Real.pi), ⟪q (ρ + φ i), F (γ (ρ + φ i))⟫
        = Ω⁻¹ * ((2 * Real.pi)⁻¹ *
            ∫ ρ in (0 : ℝ)..(2 * Real.pi), ⟪q (ρ + φ i), F (γ (ρ + φ i))⟫) := by ring
      _ = Ω⁻¹ * ((2 * Real.pi)⁻¹ * ∫ ρ in (0 : ℝ)..(2 * Real.pi), ⟪q ρ, F (γ ρ)⟫) := by
            rw [hshift]
      _ = (2 * Real.pi * Ω)⁻¹ * ∫ ρ in (0 : ℝ)..(2 * Real.pi), ⟪q ρ, F (γ ρ)⟫ := by ring
      _ = 1 := hnorm_unshifted
  have havg_coup :=
    appendix_coupling_average_eq hG_cont hγ_cont hγ_per hq_cont hq_per K Ω τ φ φDel i
  have hres_eq : ∀ ε : ℝ,
      Dynamics.phaseAverage (fun ρ ↦
        ⟪q (ρ + φ i), (1 / Ω) • (Kvec ρ - φDot ε • F (γ (ρ + φ i)))⟫) =
      ((1 / Ω) * ∑ j : Fin n, K i j * interactionFunH q γ G (φDel j - φ i - Ω * τ)) -
        φDot ε := by
    intro ε
    have hfun : (fun ρ ↦ ⟪q (ρ + φ i), (1 / Ω) • (Kvec ρ - φDot ε • F (γ (ρ + φ i)))⟫) =
        fun ρ ↦ (1 / Ω) * (⟪q (ρ + φ i), Kvec ρ⟫ - φDot ε * ⟪q (ρ + φ i), F (γ (ρ + φ i))⟫) := by
      ext ρ
      rw [inner_smul_right, inner_sub_right, inner_smul_right]
    rw [hfun, Dynamics.phaseAverage_smul,
      Dynamics.phaseAverage_sub hintK (hintF.const_mul (φDot ε)),
      Dynamics.phaseAverage_smul, Dynamics.phaseAverage_def, Dynamics.phaseAverage_def]
    have h1 : (1 / Ω) * ((2 * Real.pi)⁻¹ * ∫ ρ in (0 : ℝ)..(2 * Real.pi), ⟪q (ρ + φ i), Kvec ρ⟫) =
        (2 * Real.pi * Ω)⁻¹ * ∫ ρ in (0 : ℝ)..(2 * Real.pi), ⟪q (ρ + φ i), Kvec ρ⟫ := by
      field_simp [hΩ]
    have h2 : (1 / Ω) * (φDot ε * ((2 * Real.pi)⁻¹ *
        ∫ ρ in (0 : ℝ)..(2 * Real.pi), ⟪q (ρ + φ i), F (γ (ρ + φ i))⟫)) =
        φDot ε * ((2 * Real.pi * Ω)⁻¹ *
          ∫ ρ in (0 : ℝ)..(2 * Real.pi), ⟪q (ρ + φ i), F (γ (ρ + φ i))⟫) := by
      field_simp [hΩ]
    rw [mul_sub, h1, h2, hnorm_shifted, mul_one, havg_coup]
  have hneg := horth.neg_left
  refine hneg.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  change -Dynamics.phaseAverage (fun ρ ↦
      ⟪q (ρ + φ i), (1 / Ω) • (Kvec ρ - φDot ε • F (γ (ρ + φ i)))⟫) =
    φDot ε - (1 / Ω) * ∑ j : Fin n, K i j * interactionFunH q γ G (φDel j - φ i - Ω * τ)
  rw [hres_eq ε]
  ring

private noncomputable def planarVec (f g : ℝ → ℝ) (ρ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![f ρ, g ρ]

private theorem planarVec_eq_smul (f g : ℝ → ℝ) (ρ : ℝ) :
    planarVec f g ρ =
      f ρ • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0] +
      g ρ • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1] := by
  ext i
  fin_cases i <;> simp [planarVec]

private theorem planarVec_inner (f₁ g₁ f₂ g₂ : ℝ → ℝ) (ρ : ℝ) :
    ⟪planarVec f₁ g₁ ρ, planarVec f₂ g₂ ρ⟫ = f₁ ρ * f₂ ρ + g₁ ρ * g₂ ρ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change f₂ ρ * f₁ ρ + g₂ ρ * g₁ ρ = f₁ ρ * f₂ ρ + g₁ ρ * g₂ ρ
  ring

private theorem contDiff_planarVec {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (planarVec f g) := by
  have hfun : planarVec f g = fun ρ ↦
      f ρ • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0] +
      g ρ • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1] := by
    ext ρ i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (planarVec_eq_smul f g ρ)
  rw [hfun]
  exact (hf.smul contDiff_const).add (hg.smul contDiff_const)

private theorem hasDerivAt_planarVec {f g : ℝ → ℝ} {f' g' ρ : ℝ}
    (hf : HasDerivAt f f' ρ) (hg : HasDerivAt g g' ρ) :
    HasDerivAt (planarVec f g)
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![f', g']) ρ := by
  have hfun : planarVec f g = fun r ↦
      f r • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0] +
      g r • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1] := by
    ext r i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (planarVec_eq_smul f g r)
  rw [hfun]
  have hderiv := (hf.smul_const ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0])).add
    (hg.smul_const ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]))
  convert hderiv using 1
  ext i
  fin_cases i <;> simp

/-- Counterexample to the unrescaled normalization condition on $\mathbb{R}^2$: with
$\Omega = 2$, $F(x) = (-2 x_1, 2 x_0)$, $G(x, y) = (0, 2 y_0)$,
$\gamma(\rho) = (\cos\rho, \sin\rho)$, and $q(\rho) = (-\frac{1}{2}\sin\rho, \frac{1}{2}\cos\rho)$,
$\gamma$ and $q$ are smooth $2\pi$-periodic solutions to the rescaled uncoupled ODE and the exact
adjoint equation, and $q$ satisfies the unrescaled normalization
$\frac{1}{2\pi} \int_0^{2\pi} \langle q(\rho), F(\gamma(\rho)) \rangle\,d\rho = 1$ with
$H(0) = \frac{1}{2}$, yet exact Fredholm orthogonality forces
$\dot{\varphi}_1 = \frac{1}{2} \neq \frac{1}{4} = \frac{1}{\Omega} H(0)$. -/
theorem appendix_app9_normalization_counterexample :
    ∃ (Ω : ℝ)
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (γ q : ℝ → EuclideanSpace ℝ (Fin 2)),
      0 < Ω ∧
      ContDiff ℝ ⊤ F ∧
      ContDiff ℝ ⊤ (Function.uncurry G) ∧
      ContDiff ℝ ⊤ γ ∧
      ContDiff ℝ ⊤ q ∧
      Function.Periodic γ (2 * Real.pi) ∧
      (∀ ρ : ℝ, HasDerivAt γ ((1 / Ω) • F (γ ρ)) ρ) ∧
      Function.Periodic q (2 * Real.pi) ∧
      IsAppendixAdjointSol F γ Ω 0 q ∧
      Dynamics.phaseAverage (fun ρ ↦ ⟪q ρ, F (γ ρ)⟫) = 1 ∧
      interactionFunH q γ G 0 = 1 / 2 ∧
      (∀ φDot : ℝ,
        Dynamics.phaseAverage
          (fun ρ ↦ ⟪q ρ, (1 / Ω) • (G (γ ρ) (γ ρ) - φDot • F (γ ρ))⟫) = 0 ↔
          φDot = 1 / 2) ∧
      (1 / 2 : ℝ) ≠ (1 / Ω) * interactionFunH q γ G 0 := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let F_lm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ e ![-2 * x 1, 2 * x 0]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp [e] <;> ring
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i <;> simp [e] <;> ring }
  let F : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    F_lm.toContinuousLinearMap
  let F_adj_lm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun u ↦ e ![2 * u 1, -2 * u 0]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp [e] <;> ring
      map_smul' := fun c u ↦ by
        ext i
        fin_cases i <;> simp [e] <;> ring }
  let F_adj : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    F_adj_lm.toContinuousLinearMap
  have hF_adj : F.adjoint = F_adj := by
    rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    change v.ofLp 0 * (2 * u.ofLp 1) + v.ofLp 1 * (-2 * u.ofLp 0) =
      (-2 * v.ofLp 1) * u.ofLp 0 + (2 * v.ofLp 0) * u.ofLp 1
    ring
  let G_lm : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ e ![0, 2 * p.2 0]
      map_add' := fun p₁ p₂ ↦ by
        ext i
        fin_cases i
        · simp [e]
        · simp [e]; ring
      map_smul' := fun c p ↦ by
        ext i
        fin_cases i
        · simp [e]
        · simp [e]; ring }
  let G_clm : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) :=
    G_lm.toContinuousLinearMap
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x y ↦ G_clm (x, y)
  have hG_uncurry : Function.uncurry G = G_clm := by
    ext ⟨x, y⟩ i
    rfl
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := planarVec Real.cos Real.sin
  let q : ℝ → EuclideanSpace ℝ (Fin 2) :=
    planarVec (fun ρ ↦ -(1 / 2 : ℝ) * Real.sin ρ) (fun ρ ↦ (1 / 2 : ℝ) * Real.cos ρ)
  have hγ_smooth : ContDiff ℝ ⊤ γ :=
    contDiff_planarVec Real.contDiff_cos Real.contDiff_sin
  have hq_smooth : ContDiff ℝ ⊤ q :=
    contDiff_planarVec (contDiff_const.mul Real.contDiff_sin)
      (contDiff_const.mul Real.contDiff_cos)
  have hγ_per : Function.Periodic γ (2 * Real.pi) := fun ρ ↦ by
    simp only [γ, planarVec, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hq_per : Function.Periodic q (2 * Real.pi) := fun ρ ↦ by
    simp only [q, planarVec, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hγ_ode : ∀ ρ : ℝ, HasDerivAt γ ((1 / (2 : ℝ)) • F (γ ρ)) ρ := by
    intro ρ
    have hd := hasDerivAt_planarVec (Real.hasDerivAt_cos ρ) (Real.hasDerivAt_sin ρ)
    convert hd using 1
    ext i
    fin_cases i <;> simp [F, F_lm, γ, planarVec, e]
  have hq_adj : IsAppendixAdjointSol F γ 2 0 q := by
    intro ρ
    have hq₁ : HasDerivAt (fun r : ℝ ↦ -(1 / 2 : ℝ) * Real.sin r)
        (-(1 / 2 : ℝ) * Real.cos ρ) ρ := by
      simpa using (Real.hasDerivAt_sin ρ).const_mul (-(1 / 2 : ℝ))
    have hq₂ : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * Real.cos r)
        (-(1 / 2 : ℝ) * Real.sin ρ) ρ := by
      have h := (Real.hasDerivAt_cos ρ).const_mul (1 / 2 : ℝ)
      exact h.congr_deriv (by ring)
    have hd := hasDerivAt_planarVec hq₁ hq₂
    convert hd using 1
    rw [F.fderiv, hF_adj]
    ext i
    fin_cases i <;> simp [F_adj, F_adj_lm, q, planarVec, e]
  have hqF_eq : ∀ ρ : ℝ, ⟪q ρ, F (γ ρ)⟫ = 1 := by
    intro ρ
    have hF_vec : F (γ ρ) = planarVec (fun r ↦ -2 * Real.sin r) (fun r ↦ 2 * Real.cos r) ρ := by
      ext i
      fin_cases i <;> simp [F, F_lm, γ, planarVec, e]
    rw [hF_vec, planarVec_inner]
    have hcs := Real.sin_sq_add_cos_sq ρ
    linarith
  have hnorm_lit : Dynamics.phaseAverage (fun ρ ↦ ⟪q ρ, F (γ ρ)⟫) = 1 := by
    simp_rw [hqF_eq]
    exact Dynamics.phaseAverage_const 1
  have hqG_eq : ∀ ρ : ℝ, ⟪q ρ, G (γ ρ) (γ ρ)⟫ = Real.cos ρ ^ 2 := by
    intro ρ
    have hG_vec : G (γ ρ) (γ ρ) = planarVec (fun _ ↦ (0 : ℝ)) (fun r ↦ 2 * Real.cos r) ρ := by
      ext i
      fin_cases i <;> simp [G, G_clm, G_lm, γ, planarVec, e]
    rw [hG_vec, planarVec_inner]
    ring
  have hH0 : interactionFunH q γ G 0 = 1 / 2 := by
    rw [interactionFunH_apply]
    simp_rw [add_zero, hqG_eq]
    exact Dynamics.phaseAverage_sq_cos
  have horth_iff : ∀ φDot : ℝ,
      Dynamics.phaseAverage
        (fun ρ ↦ ⟪q ρ, (1 / (2 : ℝ)) • (G (γ ρ) (γ ρ) - φDot • F (γ ρ))⟫) = 0 ↔
        φDot = 1 / 2 := by
    intro φDot
    have hfun : (fun ρ ↦ ⟪q ρ, (1 / (2 : ℝ)) • (G (γ ρ) (γ ρ) - φDot • F (γ ρ))⟫) =
        fun ρ ↦ (1 / 2 : ℝ) * (Real.cos ρ ^ 2 - φDot) := by
      ext ρ
      rw [inner_smul_right, inner_sub_right, inner_smul_right, hqG_eq ρ, hqF_eq ρ, mul_one]
    have hint1 : IntervalIntegrable (fun ρ ↦ Real.cos ρ ^ 2) volume 0 (2 * Real.pi) :=
      (Real.continuous_cos.pow 2).intervalIntegrable 0 (2 * Real.pi)
    have hint2 : IntervalIntegrable (fun _ : ℝ ↦ φDot) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    rw [hfun, Dynamics.phaseAverage_smul, Dynamics.phaseAverage_sub hint1 hint2,
      Dynamics.phaseAverage_sq_cos, Dynamics.phaseAverage_const]
    constructor
    · intro h
      linarith
    · rintro rfl
      norm_num
  refine ⟨2, F, G, γ, q, zero_lt_two, F.contDiff, hG_uncurry ▸ G_clm.contDiff,
    hγ_smooth, hq_smooth, hγ_per, hγ_ode, hq_per, hq_adj, hnorm_lit, hH0, horth_iff, ?_⟩
  rw [hH0]
  norm_num

end PerturbationAndFredholm

/-! ### Small-delay Taylor reduction -/

section SmallDelayReduction

private theorem exists_lipschitz_of_contDiff_periodic {H : ℝ → ℝ}
    (hH_c1 : ContDiff ℝ 1 H) (hH_per : Function.Periodic H (2 * Real.pi)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : ℝ, |H x - H y| ≤ M * |x - y| := by
  have hderiv_cont : Continuous (deriv H) := hH_c1.continuous_deriv le_rfl
  have hderiv_per : Function.Periodic (deriv H) (2 * Real.pi) := by
    intro x
    have hfun : (fun y ↦ H (y + 2 * Real.pi)) = H := funext hH_per
    rw [← deriv_comp_add_const H (2 * Real.pi) x, hfun]
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) (2 * Real.pi)) hderiv_cont.continuousOn
  let M := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hderiv_bdd : ∀ x : ℝ, |deriv H x| ≤ M := by
    intro x
    let k : ℤ := ⌊x / (2 * Real.pi)⌋
    have hk_lo : (k : ℝ) * (2 * Real.pi) ≤ x :=
      (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (x / (2 * Real.pi)))
    have hk_hi : x < ((k : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))
    have hy_mem : x - (k : ℝ) * (2 * Real.pi) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨by linarith, by linarith⟩
    have hy_eq : deriv H (x - (k : ℝ) * (2 * Real.pi)) = deriv H x := by
      simpa [zsmul_eq_mul] using hderiv_per.sub_zsmul_eq k
    rw [← hy_eq]
    exact (hM₀ _ hy_mem).trans (le_max_left M₀ 0)
  refine ⟨M, hM_nonneg, fun x y ↦ ?_⟩
  have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (hH_c1.differentiable one_ne_zero z))
    (fun z _ ↦ by simpa [Real.norm_eq_abs] using hderiv_bdd z)
    (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using hmvt

/-- Small-delay Taylor estimate: for $C^1$ $2\pi$-periodic $H$ and fixed $\alpha = \Omega\tau$,
$H(\varphi - \varepsilon\alpha\omega) - H(\varphi) = \mathcal{O}(\varepsilon)$ as
$\varepsilon \to 0$. -/
theorem appendix_smallDelay_isBigO {H : ℝ → ℝ}
    (hH_c1 : ContDiff ℝ 1 H) (hH_per : Function.Periodic H (2 * Real.pi))
    (φ α ω : ℝ) :
    (fun ε : ℝ ↦ H (φ - ε * α * ω) - H φ) =O[𝓝 (0 : ℝ)] id := by
  obtain ⟨M, _, hLip⟩ := exists_lipschitz_of_contDiff_periodic hH_c1 hH_per
  refine Asymptotics.IsBigO.of_bound (M * |α * ω|) (Eventually.of_forall fun ε ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq]
  have hsub : (φ - ε * α * ω) - φ = -(ε * (α * ω)) := by ring
  calc
    |H (φ - ε * α * ω) - H φ|
      ≤ M * |(φ - ε * α * ω) - φ| := hLip (φ - ε * α * ω) φ
    _ = M * |-(ε * (α * ω))| := by rw [hsub]
    _ = M * |α * ω| * |ε| := by rw [abs_neg, abs_mul]; ring

/-- First-order Taylor expansion of the small-delay phase shift:
$H(\varphi - \varepsilon\alpha\omega) = H(\varphi) - \varepsilon\alpha\omega H'(\varphi) +
o(\varepsilon)$ as $\varepsilon \to 0$. -/
theorem appendix_smallDelay_taylor {H : ℝ → ℝ}
    (hH_c1 : ContDiff ℝ 1 H) (φ α ω : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ H (φ - ε * α * ω)) (-(α * ω) * deriv H φ) 0 ∧
    (fun ε : ℝ ↦ H (φ - ε * α * ω) - (H φ - ε * α * ω * deriv H φ)) =o[𝓝 (0 : ℝ)] id := by
  have harg : HasDerivAt (fun ε : ℝ ↦ φ - ε * α * ω) (-(α * ω)) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ φ - ε * (α * ω)) (-(α * ω)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (α * ω)).const_sub φ
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ ?_)
    ring
  have hH_at : HasDerivAt H (deriv H (φ - (0 : ℝ) * α * ω)) (φ - (0 : ℝ) * α * ω) :=
    (hH_c1.differentiable one_ne_zero _).hasDerivAt
  have hcomp : HasDerivAt (fun ε : ℝ ↦ H (φ - ε * α * ω))
      (-(α * ω) * deriv H φ) 0 := by
    have hc := hH_at.comp (0 : ℝ) harg
    have h0 : φ - (0 : ℝ) * α * ω = φ := by ring
    rw [h0] at hc
    exact hc.congr_deriv (by ring)
  refine ⟨hcomp, ?_⟩
  have hlo := hcomp.isLittleO
  refine hlo.congr' (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun ε ↦ ?_)
  · simp only [sub_zero, zero_mul, smul_eq_mul]
    ring
  · simp

/-- Small-delay reduction of the coupled network phase equations: if $\varphi_j(t - \varepsilon
\Omega\tau) - \varphi_j(t) = \mathcal{O}(\varepsilon)$ as $\varepsilon \to 0$ for each $j$, then
$\frac{1}{\Omega} \sum_{j=1}^n K_{ij} H(\varphi_j(t - \varepsilon\Omega\tau) - \varphi_i(t) -
\Omega\tau) - \frac{1}{\Omega} \sum_{j=1}^n K_{ij} H(\varphi_j(t) - \varphi_i(t) - \Omega\tau) =
\mathcal{O}(\varepsilon)$. -/
theorem appendix_smallDelay_phaseDrift_isBigO {n : ℕ} {H : ℝ → ℝ}
    (hH_c1 : ContDiff ℝ 1 H) (hH_per : Function.Periodic H (2 * Real.pi))
    (Ω τ : ℝ) (K : Fin n → Fin n → ℝ) (φ : Fin n → ℝ) (φDel : Fin n → ℝ → ℝ)
    (hdel : ∀ j : Fin n, (fun ε : ℝ ↦ φDel j ε - φ j) =O[𝓝 (0 : ℝ)] id) (i : Fin n) :
    (fun ε : ℝ ↦
      (1 / Ω) * ∑ j : Fin n, K i j * H (φDel j ε - φ i - Ω * τ) -
      (1 / Ω) * ∑ j : Fin n, K i j * H (φ j - φ i - Ω * τ)) =O[𝓝 (0 : ℝ)] id := by
  obtain ⟨M, _, hLip⟩ := exists_lipschitz_of_contDiff_periodic hH_c1 hH_per
  have hterm : ∀ j : Fin n,
      (fun ε : ℝ ↦ K i j * (H (φDel j ε - φ i - Ω * τ) - H (φ j - φ i - Ω * τ))) =O[𝓝 (0 : ℝ)]
        id := by
    intro j
    have hH_j : (fun ε : ℝ ↦ H (φDel j ε - φ i - Ω * τ) - H (φ j - φ i - Ω * τ)) =O[𝓝 (0 : ℝ)]
        (fun ε : ℝ ↦ φDel j ε - φ j) := by
      refine Asymptotics.IsBigO.of_bound M (Eventually.of_forall fun ε ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have hsub : (φDel j ε - φ i - Ω * τ) - (φ j - φ i - Ω * τ) = φDel j ε - φ j := by ring
      simpa [hsub] using hLip (φDel j ε - φ i - Ω * τ) (φ j - φ i - Ω * τ)
    exact (hH_j.trans (hdel j)).const_mul_left (K i j)
  have hsum : (fun ε : ℝ ↦ ∑ j : Fin n,
      K i j * (H (φDel j ε - φ i - Ω * τ) - H (φ j - φ i - Ω * τ))) =O[𝓝 (0 : ℝ)] id := by
    refine (Asymptotics.IsBigO.sum fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) ↦
      hterm j).congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
    simp only [Finset.sum_apply]
  have hscaled := hsum.const_mul_left (1 / Ω)
  refine hscaled.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end SmallDelayReduction

end Papers.arxiv_1910_03435
