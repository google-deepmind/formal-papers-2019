module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Winter Sinkala, Andrew Otieno,
   "Conservation laws for a mathematical model of HIV transmission", arXiv:1904.02925 (v1),
   https://arxiv.org/abs/1904.02925. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lie Point Symmetries, Adjoint Systems, and Ibragimov's Conservation Theorem

General mathematical framework for first-order ordinary differential equation systems
$F_\alpha(t, u, \dot{u}) = 0$ ($\alpha \in \iota$), corresponding to Sections 2 and 3 of
Sinkala and Otieno (`arXiv:1904.02925v1`).

## Main declarations

* `FirstOrderODE`: a system of first-order differential equations $F_\alpha(t, u, \dot{u}) = 0$.
* `partialT`, `partialU`, `partialDU`, `totalDeriv`, `totalDeriv1`: partial derivative operators
  with respect to independent variable $t$, dependent variables $u^\alpha$, first derivatives
  $\dot{u}^\alpha$, and total derivative operators $D_t$ on zeroth- and first-order jets.
* `PointGenerator`, `prolong1`, `prolongAction1`: infinitesimal generator
  $X = \xi\partial_t + \eta^\alpha\partial_{u^\alpha}$ and its first prolongation $X^{(1)}$.
* `IsPointSymmetryOn`, `HasMultiplierMatrix`: infinitesimal Lie point symmetry invariance
  $X^{(1)}(F_\alpha)|_{F=0} = 0$ and off-shell multiplier representation
  $X^{(1)}(F_\alpha) = \sum_\beta \lambda_\alpha^\beta F_\beta$.
* `formalLagrangian`, `adjointResidual`: formal Lagrangian $L = \sum_\beta v^\beta F_\beta$ and
  Euler–Lagrange adjoint differential equations $F_\alpha^* = \delta L / \delta u^\alpha = 0$
  (including second-order $\ddot{u}$ terms for general first-order ODE systems).
* `IsJointSolutionOn`, `IsFirstOrderJointSolutionOn`: joint solutions $(u, v)$ for general
  and $\ddot{u}$-independent explicit first-order systems.
* `AdjointGenerator`, `adjointProlong`, `extendedLagrangianAction`: extended generator
  $Y = X + \eta_*^\alpha\partial_{v^\alpha}$ on $(t, u, v)$ and its prolongation $Y^{(1)}$.
* `ibragimov_variational_invariance`: off-shell infinitesimal variational invariance
  $Y^{(1)}(L) + L D_t(\xi) = 0$.
* `ibragimovConserved`, `ibragimov_hasDerivAt_conserved_zero_general`,
  `ibragimov_conserved_const_general`, `ibragimov_hasDerivAt_conserved_zero`,
  `ibragimov_conserved_const`: Ibragimov's conserved quantity $C$ and proofs that
  $\frac{d}{dt} C(t, u(t), v(t), \dot{u}(t)) = 0$ along joint solutions for both general and
  explicit first-order ODE systems.

## Source correspondence

* Section 2: Equations (2.1), (2.3), (2.4), (2.8), and (2.10).
* Section 3: Euler–Lagrange equations (3.1), Noether invariance (3.4), adjoint equations (3.7),
  formal Lagrangian (3.8), extended generator (3.10), variational invariance (3.11), adjoint
  prolongation coefficients (3.12), off-shell multiplier condition (3.13), and Noether–Ibragimov
  conserved quantity (3.14).

## Formalization notes

* Specializes the general $r$th-order framework of Sections 2–3 to finite-dimensional first-order
  ODE systems ($n = 1$, $r = 1$) and resolves the multiplier index placement between Equations
  (3.12) and (3.13). See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1904_02925

open scoped BigOperators

section TimePartialOperators

variable {ι : Type*}

/-- Partial derivative $\partial g / \partial t$ of a function $g(t, u)$. -/
@[expose]
noncomputable def partialT (g : ℝ → (ι → ℝ) → ℝ) (t : ℝ) (u : ι → ℝ) : ℝ :=
  deriv (fun s ↦ g s u) t

/-- Partial derivative $\partial H / \partial t$ of a first-order differential function
$H(t, u, \dot{u})$. -/
@[expose]
noncomputable def partialT1 (H : ℝ → (ι → ℝ) → (ι → ℝ) → ℝ) (t : ℝ) (u du : ι → ℝ) : ℝ :=
  deriv (fun s ↦ H s u du) t

/-- Unfolding lemma for `partialT`. -/
theorem partialT_def (g : ℝ → (ι → ℝ) → ℝ) (t : ℝ) (u : ι → ℝ) :
    partialT g t u = deriv (fun s ↦ g s u) t := rfl

/-- Unfolding lemma for `partialT1`. -/
theorem partialT1_def (H : ℝ → (ι → ℝ) → (ι → ℝ) → ℝ) (t : ℝ) (u du : ι → ℝ) :
    partialT1 H t u du = deriv (fun s ↦ H s u du) t := rfl

end TimePartialOperators

section StatePartialOperators

variable {ι : Type*} [DecidableEq ι]

/-- Partial derivative $\partial g / \partial u^\alpha$ of a function $g(t, u)$. -/
@[expose]
noncomputable def partialU (g : ℝ → (ι → ℝ) → ℝ) (α : ι) (t : ℝ) (u : ι → ℝ) : ℝ :=
  deriv (fun r ↦ g t (Function.update u α r)) (u α)

/-- Partial derivative $\partial H / \partial u^\alpha$ of a first-order differential function
$H(t, u, \dot{u})$. -/
@[expose]
noncomputable def partialU1 (H : ℝ → (ι → ℝ) → (ι → ℝ) → ℝ) (α : ι) (t : ℝ) (u du : ι → ℝ) : ℝ :=
  deriv (fun r ↦ H t (Function.update u α r) du) (u α)

/-- Partial derivative $\partial H / \partial \dot{u}^\alpha$ of a first-order differential
function $H(t, u, \dot{u})$. -/
@[expose]
noncomputable def partialDU (H : ℝ → (ι → ℝ) → (ι → ℝ) → ℝ) (α : ι) (t : ℝ) (u du : ι → ℝ) : ℝ :=
  deriv (fun r ↦ H t u (Function.update du α r)) (du α)

/-- Unfolding lemma for `partialU`. -/
theorem partialU_def (g : ℝ → (ι → ℝ) → ℝ) (α : ι) (t : ℝ) (u : ι → ℝ) :
    partialU g α t u = deriv (fun r ↦ g t (Function.update u α r)) (u α) := rfl

/-- Unfolding lemma for `partialU1`. -/
theorem partialU1_def (H : ℝ → (ι → ℝ) → (ι → ℝ) → ℝ) (α : ι) (t : ℝ) (u du : ι → ℝ) :
    partialU1 H α t u du = deriv (fun r ↦ H t (Function.update u α r) du) (u α) := rfl

/-- Unfolding lemma for `partialDU`. -/
theorem partialDU_def (H : ℝ → (ι → ℝ) → (ι → ℝ) → ℝ) (α : ι) (t : ℝ) (u du : ι → ℝ) :
    partialDU H α t u du = deriv (fun r ↦ H t u (Function.update du α r)) (du α) := rfl

private lemma update_eq_add_single (u : ι → ℝ) (α : ι) (r : ℝ) :
    Function.update u α r = u + Pi.single α (r - u α) := by
  ext β
  by_cases h : β = α
  · subst h
    simp
  · simp [Function.update, h]

end StatePartialOperators

section TotalDerivative

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Total derivative operator $D_t(g)(t, u, \dot{u}) = \partial_t g + \sum_\alpha \dot{u}^\alpha
\partial_{u^\alpha} g$ along a first-order jet $(t, u, \dot{u})$. -/
@[expose]
noncomputable def totalDeriv (g : ℝ → (ι → ℝ) → ℝ) (t : ℝ) (u du : ι → ℝ) : ℝ :=
  partialT g t u + ∑ α : ι, du α * partialU g α t u

/-- Unfolding lemma for `totalDeriv`. -/
theorem totalDeriv_def (g : ℝ → (ι → ℝ) → ℝ) (t : ℝ) (u du : ι → ℝ) :
    totalDeriv g t u du = partialT g t u + ∑ α : ι, du α * partialU g α t u := rfl

/-- Chain rule along a differentiable trajectory: $\frac{d}{dt} g(t, u(t)) = D_t(g)(t, u(t),
\dot{u}(t))$. -/
theorem hasDerivAt_comp_totalDeriv {g : ℝ → (ι → ℝ) → ℝ} {u du : ℝ → ι → ℝ} {t : ℝ}
    (hg : DifferentiableAt ℝ (fun p : ℝ × (ι → ℝ) ↦ g p.1 p.2) (t, u t))
    (hu : ∀ α, HasDerivAt (fun s ↦ u s α) (du t α) t) :
    HasDerivAt (fun s ↦ g s (u s)) (totalDeriv g t (u t) (du t)) t := by
  set f : ℝ × (ι → ℝ) → ℝ := fun p ↦ g p.1 p.2
  have hf : HasFDerivAt f (fderiv ℝ f (t, u t)) (t, u t) := hg.hasFDerivAt
  have hu_fderiv : HasFDerivAt u (ContinuousLinearMap.toSpanSingleton ℝ (du t)) t := by
    have hpi : ContinuousLinearMap.toSpanSingleton ℝ (du t) =
        ContinuousLinearMap.pi fun α ↦ ContinuousLinearMap.toSpanSingleton ℝ (du t α) := by
      ext x
      simp [ContinuousLinearMap.toSpanSingleton_apply]
    rw [hpi, hasFDerivAt_pi]
    intro α
    simpa [ContinuousLinearMap.toSpanSingleton_apply] using (hu α).hasFDerivAt
  have hcurve : HasFDerivAt (fun s ↦ (s, u s))
      ((ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.toSpanSingleton ℝ (du t))) t :=
    (hasFDerivAt_id t).prodMk hu_fderiv
  have hcomp : HasDerivAt (fun s ↦ g s (u s)) (fderiv ℝ f (t, u t) (1, du t)) t := by
    have h1 := (hf.comp t hcurve).hasDerivAt
    simpa [f, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply] using h1
  have hpt : partialT g t (u t) = fderiv ℝ f (t, u t) (1, 0) := by
    have h1 : HasDerivAt (fun s ↦ (s, u t)) (1, (0 : ι → ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (u t))
    have hc1 := (hf.comp t h1.hasFDerivAt).hasDerivAt.deriv
    rw [partialT_def]
    simpa [f, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply] using hc1
  have hpu : ∀ α, partialU g α t (u t) = fderiv ℝ f (t, u t) (0, Pi.single α 1) := by
    intro α
    let e : ι → ℝ := Pi.single α 1
    have hupd : HasDerivAt (fun r ↦ u t + (r - u t α) • e) e (u t α) := by
      have hsub : HasDerivAt (fun r : ℝ ↦ r - u t α) 1 (u t α) := (hasDerivAt_id _).sub_const _
      have hsmul : HasDerivAt (fun r : ℝ ↦ (r - u t α) • e) ((1 : ℝ) • e) (u t α) :=
        HasDerivAt.smul_const hsub e
      simpa [one_smul] using hsmul.const_add (u t)
    have hline : HasDerivAt (fun r ↦ (t, Function.update (u t) α r)) (0, e) (u t α) := by
      have hpair := (hasDerivAt_const (u t α) t).prodMk hupd
      have hfun : (fun r ↦ (t, Function.update (u t) α r)) =
          (fun r ↦ (t, u t + (r - u t α) • e)) := by
        funext r
        rw [update_eq_add_single]
        congr 1
        ext β
        simp [e, Pi.single_apply]
      rwa [hfun]
    have hf' : HasFDerivAt f (fderiv ℝ f (t, u t)) (t, Function.update (u t) α (u t α)) := by
      simpa using hf
    have hcu := (hf'.comp (u t α) hline.hasFDerivAt).hasDerivAt.deriv
    rw [partialU_def]
    simpa [f, e, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply] using hcu
  have hdecomp : (1, du t) =
      ((1 : ℝ), (0 : ι → ℝ)) + ∑ α : ι, du t α • (0, Pi.single α (1 : ℝ)) := by
    ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Pi.single_apply]
  have hval : fderiv ℝ f (t, u t) (1, du t) = totalDeriv g t (u t) (du t) := by
    rw [hdecomp, map_add, map_sum, totalDeriv_def, hpt]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_smul, smul_eq_mul, hpu α]
  rwa [hval] at hcomp

/-- Total derivative operator $D_t(H)(t, u, \dot{u}, \ddot{u}) = \partial_t H +
\sum_\alpha \dot{u}^\alpha \partial_{u^\alpha} H +
\sum_\alpha \ddot{u}^\alpha \partial_{\dot{u}^\alpha} H$ along a second-order jet
$(t, u, \dot{u}, \ddot{u})$ (Equation (2.8)). -/
@[expose]
noncomputable def totalDeriv1 (H : ℝ → (ι → ℝ) → (ι → ℝ) → ℝ)
    (t : ℝ) (u du ddu : ι → ℝ) : ℝ :=
  partialT1 H t u du + ∑ α : ι, du α * partialU1 H α t u du +
    ∑ α : ι, ddu α * partialDU H α t u du

/-- Unfolding lemma for `totalDeriv1`. -/
theorem totalDeriv1_def (H : ℝ → (ι → ℝ) → (ι → ℝ) → ℝ) (t : ℝ) (u du ddu : ι → ℝ) :
    totalDeriv1 H t u du ddu =
      partialT1 H t u du + ∑ α : ι, du α * partialU1 H α t u du +
        ∑ α : ι, ddu α * partialDU H α t u du := rfl

/-- Chain rule along a twice-differentiable trajectory:
$\frac{d}{dt} H(t, u(t), \dot{u}(t)) = D_t(H)(t, u(t), \dot{u}(t), \ddot{u}(t))$. -/
theorem hasDerivAt_comp_totalDeriv1 {H : ℝ → (ι → ℝ) → (ι → ℝ) → ℝ}
    {u du ddu : ℝ → ι → ℝ} {t : ℝ}
    (hH : DifferentiableAt ℝ (fun p : ℝ × (ι → ℝ) × (ι → ℝ) ↦ H p.1 p.2.1 p.2.2)
      (t, u t, du t))
    (hu : ∀ α, HasDerivAt (fun s ↦ u s α) (du t α) t)
    (hdu : ∀ α, HasDerivAt (fun s ↦ du s α) (ddu t α) t) :
    HasDerivAt (fun s ↦ H s (u s) (du s)) (totalDeriv1 H t (u t) (du t) (ddu t)) t := by
  set f : ℝ × (ι → ℝ) × (ι → ℝ) → ℝ := fun p ↦ H p.1 p.2.1 p.2.2
  have hf : HasFDerivAt f (fderiv ℝ f (t, u t, du t)) (t, u t, du t) := hH.hasFDerivAt
  have hpi_fderiv : ∀ {v dv : ℝ → ι → ℝ},
      (∀ α, HasDerivAt (fun s ↦ v s α) (dv t α) t) →
      HasFDerivAt v (ContinuousLinearMap.toSpanSingleton ℝ (dv t)) t := by
    intro v dv hv
    have hpi : ContinuousLinearMap.toSpanSingleton ℝ (dv t) =
        ContinuousLinearMap.pi fun α ↦ ContinuousLinearMap.toSpanSingleton ℝ (dv t α) := by
      ext x
      simp [ContinuousLinearMap.toSpanSingleton_apply]
    rw [hpi, hasFDerivAt_pi]
    intro α
    simpa [ContinuousLinearMap.toSpanSingleton_apply] using (hv α).hasFDerivAt
  have hu_fderiv := hpi_fderiv hu
  have hdu_fderiv := hpi_fderiv hdu
  have hcurve : HasFDerivAt (fun s ↦ (s, u s, du s))
      ((ContinuousLinearMap.id ℝ ℝ).prod
        ((ContinuousLinearMap.toSpanSingleton ℝ (du t)).prod
          (ContinuousLinearMap.toSpanSingleton ℝ (ddu t)))) t :=
    (hasFDerivAt_id t).prodMk (hu_fderiv.prodMk hdu_fderiv)
  have hcomp : HasDerivAt (fun s ↦ H s (u s) (du s))
      (fderiv ℝ f (t, u t, du t) (1, du t, ddu t)) t := by
    have h1 := (hf.comp t hcurve).hasDerivAt
    simpa [f, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply] using h1
  have hpt : partialT1 H t (u t) (du t) = fderiv ℝ f (t, u t, du t) (1, 0, 0) := by
    have h1 : HasDerivAt (fun s ↦ (s, u t, du t)) (1, (0 : ι → ℝ), (0 : ι → ℝ)) t :=
      (hasDerivAt_id t).prodMk ((hasDerivAt_const t (u t)).prodMk (hasDerivAt_const t (du t)))
    have hc1 := (hf.comp t h1.hasFDerivAt).hasDerivAt.deriv
    rw [partialT1_def]
    simpa [f, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply] using hc1
  have hpu : ∀ α, partialU1 H α t (u t) (du t) =
      fderiv ℝ f (t, u t, du t) (0, Pi.single α 1, 0) := by
    intro α
    let e : ι → ℝ := Pi.single α 1
    have hupd : HasDerivAt (fun r ↦ u t + (r - u t α) • e) e (u t α) := by
      have hsub : HasDerivAt (fun r : ℝ ↦ r - u t α) 1 (u t α) := (hasDerivAt_id _).sub_const _
      have hsmul : HasDerivAt (fun r : ℝ ↦ (r - u t α) • e) ((1 : ℝ) • e) (u t α) :=
        HasDerivAt.smul_const hsub e
      simpa [one_smul] using hsmul.const_add (u t)
    have hline : HasDerivAt (fun r ↦ (t, Function.update (u t) α r, du t))
        (0, e, 0) (u t α) := by
      have hpair := (hasDerivAt_const (u t α) t).prodMk
        (hupd.prodMk (hasDerivAt_const (u t α) (du t)))
      have hfun : (fun r ↦ (t, Function.update (u t) α r, du t)) =
          (fun r ↦ (t, u t + (r - u t α) • e, du t)) := by
        funext r
        rw [update_eq_add_single]
        congr 2
        ext β
        simp [e, Pi.single_apply]
      rwa [hfun]
    have hf' : HasFDerivAt f (fderiv ℝ f (t, u t, du t))
        (t, Function.update (u t) α (u t α), du t) := by
      simpa using hf
    have hcu := (hf'.comp (u t α) hline.hasFDerivAt).hasDerivAt.deriv
    rw [partialU1_def]
    simpa [f, e, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply] using hcu
  have hpdu : ∀ α, partialDU H α t (u t) (du t) =
      fderiv ℝ f (t, u t, du t) (0, 0, Pi.single α 1) := by
    intro α
    let e : ι → ℝ := Pi.single α 1
    have hupd : HasDerivAt (fun r ↦ du t + (r - du t α) • e) e (du t α) := by
      have hsub : HasDerivAt (fun r : ℝ ↦ r - du t α) 1 (du t α) := (hasDerivAt_id _).sub_const _
      have hsmul : HasDerivAt (fun r : ℝ ↦ (r - du t α) • e) ((1 : ℝ) • e) (du t α) :=
        HasDerivAt.smul_const hsub e
      simpa [one_smul] using hsmul.const_add (du t)
    have hline : HasDerivAt (fun r ↦ (t, u t, Function.update (du t) α r))
        (0, 0, e) (du t α) := by
      have hpair := (hasDerivAt_const (du t α) t).prodMk
        ((hasDerivAt_const (du t α) (u t)).prodMk hupd)
      have hfun : (fun r ↦ (t, u t, Function.update (du t) α r)) =
          (fun r ↦ (t, u t, du t + (r - du t α) • e)) := by
        funext r
        rw [update_eq_add_single]
        congr 2
        ext β
        simp [e, Pi.single_apply]
      rwa [hfun]
    have hf' : HasFDerivAt f (fderiv ℝ f (t, u t, du t))
        (t, u t, Function.update (du t) α (du t α)) := by
      simpa using hf
    have hcu := (hf'.comp (du t α) hline.hasFDerivAt).hasDerivAt.deriv
    rw [partialDU_def]
    simpa [f, e, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply] using hcu
  have hdecomp : (1, du t, ddu t) =
      ((1 : ℝ), (0 : ι → ℝ), (0 : ι → ℝ)) +
        ∑ α : ι, du t α • ((0 : ℝ), Pi.single α (1 : ℝ), (0 : ι → ℝ)) +
        ∑ α : ι, ddu t α • ((0 : ℝ), (0 : ι → ℝ), Pi.single α (1 : ℝ)) := by
    ext
    · simp [Prod.fst_sum]
    · simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    · simp [Prod.snd_sum, Pi.single_apply]
  have hval : fderiv ℝ f (t, u t, du t) (1, du t, ddu t) =
      totalDeriv1 H t (u t) (du t) (ddu t) := by
    rw [hdecomp, map_add, map_add, map_sum, map_sum, totalDeriv1_def, hpt]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_smul, smul_eq_mul, hpu α]
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_smul, smul_eq_mul, hpdu α]
  rwa [hval] at hcomp

end TotalDerivative

section ODEAndSymmetries

variable {ι : Type*}

/-- A system of first-order ordinary differential equations $F_\alpha(t, u, \dot{u}) = 0$
indexed by $\alpha \in \iota$ (Equation (2.1)). -/
structure FirstOrderODE (ι : Type*) where
  /-- Residual functions $F_\alpha(t, u, \dot{u})$ of the differential system. -/
  residual : ι → ℝ → (ι → ℝ) → (ι → ℝ) → ℝ

/-- Algebraic vanishing of all residuals $F_\alpha(t, u, \dot{u}) = 0$ at a jet
$(t, u, \dot{u})$. -/
@[expose]
def FirstOrderODE.IsResidualZero (ode : FirstOrderODE ι) (t : ℝ) (u du : ι → ℝ) : Prop :=
  ∀ α, ode.residual α t u du = 0

/-- Trajectory $u$ with derivative $\dot{u}$ satisfies `ode` at time $t$. -/
@[expose]
def FirstOrderODE.IsSolutionAt (ode : FirstOrderODE ι) (u du : ℝ → ι → ℝ) (t : ℝ) : Prop :=
  (∀ α, HasDerivAt (fun s ↦ u s α) (du t α) t) ∧ ode.IsResidualZero t (u t) (du t)

/-- Trajectory $u$ with derivative $\dot{u}$ satisfies `ode` on a set $S \subseteq \mathbb{R}$. -/
@[expose]
def FirstOrderODE.IsSolutionOn (ode : FirstOrderODE ι) (u du : ℝ → ι → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, ode.IsSolutionAt u du t

/-- Infinitesimal generator
$X = \xi(t, u)\partial_t + \sum_\alpha \eta^\alpha(t, u)\partial_{u^\alpha}$
of a one-parameter Lie group of point transformations (Equation (2.3)). -/
structure PointGenerator (ι : Type*) where
  /-- Infinitesimal generator component $\xi(t, u)$ along the independent variable $t$. -/
  xi : ℝ → (ι → ℝ) → ℝ
  /-- Infinitesimal generator components $\eta^\alpha(t, u)$ along the dependent variables
  $u^\alpha$. -/
  eta : ι → ℝ → (ι → ℝ) → ℝ

section Prolongation

variable [Fintype ι] [DecidableEq ι]

/-- First prolongation coefficient $\zeta^\alpha_t = D_t(\eta^\alpha) - \dot{u}^\alpha D_t(\xi)$
(Equations (4.6)–(4.8)). -/
@[expose]
noncomputable def prolong1 (X : PointGenerator ι) (α : ι) (t : ℝ) (u du : ι → ℝ) : ℝ :=
  totalDeriv (X.eta α) t u du - du α * totalDeriv X.xi t u du

/-- Action $X^{(1)}(H) = \xi \partial_t H + \sum_\alpha \eta^\alpha \partial_{u^\alpha} H +
\sum_\alpha \zeta^\alpha_t \partial_{\dot{u}^\alpha} H$ of the first prolongation $X^{(1)}$
(Equation (4.5)). -/
@[expose]
noncomputable def prolongAction1 (X : PointGenerator ι) (H : ℝ → (ι → ℝ) → (ι → ℝ) → ℝ)
    (t : ℝ) (u du : ι → ℝ) : ℝ :=
  X.xi t u * partialT1 H t u du +
    ∑ α : ι, X.eta α t u * partialU1 H α t u du +
    ∑ α : ι, prolong1 X α t u du * partialDU H α t u du

/-- Unfolding lemma for `prolong1`. -/
theorem prolong1_def (X : PointGenerator ι) (α : ι) (t : ℝ) (u du : ι → ℝ) :
    prolong1 X α t u du = totalDeriv (X.eta α) t u du - du α * totalDeriv X.xi t u du := rfl

/-- Unfolding lemma for `prolongAction1`. -/
theorem prolongAction1_def (X : PointGenerator ι) (H : ℝ → (ι → ℝ) → (ι → ℝ) → ℝ)
    (t : ℝ) (u du : ι → ℝ) :
    prolongAction1 X H t u du =
      X.xi t u * partialT1 H t u du +
        ∑ α : ι, X.eta α t u * partialU1 H α t u du +
        ∑ α : ι, prolong1 X α t u du * partialDU H α t u du := rfl

/-- Infinitesimal invariance criterion $X^{(1)}(F_\alpha)|_{F=0} = 0$ on a domain $D$
(Equations (2.4) and (4.4)). -/
@[expose]
def IsPointSymmetryOn (ode : FirstOrderODE ι) (X : PointGenerator ι)
    (D : Set (ℝ × (ι → ℝ) × (ι → ℝ))) : Prop :=
  ∀ p ∈ D, ode.IsResidualZero p.1 p.2.1 p.2.2 →
    ∀ α, prolongAction1 X (ode.residual α) p.1 p.2.1 p.2.2 = 0

/-- Off-shell linear multiplier representation $X^{(1)}(F_\alpha) = \sum_\beta \lambda_\alpha^\beta
F_\beta$ (Equation (3.13)). -/
@[expose]
def HasMultiplierMatrix (ode : FirstOrderODE ι) (X : PointGenerator ι)
    (lam : ι → ι → ℝ → (ι → ℝ) → (ι → ℝ) → ℝ) (D : Set (ℝ × (ι → ℝ) × (ι → ℝ))) : Prop :=
  ∀ p ∈ D, ∀ α, prolongAction1 X (ode.residual α) p.1 p.2.1 p.2.2 =
    ∑ β : ι, lam α β p.1 p.2.1 p.2.2 * ode.residual β p.1 p.2.1 p.2.2

/-- Any point generator admitting an off-shell multiplier matrix $\lambda_\alpha^\beta$ is an
infinitesimal Lie point symmetry of `ode`. -/
theorem HasMultiplierMatrix.isPointSymmetryOn {ode : FirstOrderODE ι} {X : PointGenerator ι}
    {lam : ι → ι → ℝ → (ι → ℝ) → (ι → ℝ) → ℝ} {D : Set (ℝ × (ι → ℝ) × (ι → ℝ))}
    (h : HasMultiplierMatrix ode X lam D) : IsPointSymmetryOn ode X D := by
  intro p hp hres α
  rw [h p hp α]
  simp [hres _]

/-- Lie bracket $[X, Z]$ of two point transformation generators on $(t, u)$. -/
@[expose]
noncomputable def PointGenerator.lieBracket (X Z : PointGenerator ι) : PointGenerator ι where
  xi t u :=
    X.xi t u * partialT Z.xi t u + ∑ β : ι, X.eta β t u * partialU Z.xi β t u -
      (Z.xi t u * partialT X.xi t u + ∑ β : ι, Z.eta β t u * partialU X.xi β t u)
  eta α t u :=
    X.xi t u * partialT (Z.eta α) t u + ∑ β : ι, X.eta β t u * partialU (Z.eta α) β t u -
      (Z.xi t u * partialT (X.eta α) t u + ∑ β : ι, Z.eta β t u * partialU (X.eta α) β t u)

end Prolongation

end ODEAndSymmetries

section IbragimovTheorem

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Formal Lagrangian $L(t, u, v, \dot{u}) = \sum_\beta v^\beta F_\beta(t, u, \dot{u})$
associated with a first-order ODE system and adjoint variables $v = (v^\beta)_{\beta \in \iota}$
(Equation (3.8)). -/
@[expose]
def formalLagrangian (ode : FirstOrderODE ι) (t : ℝ) (u v du : ι → ℝ) : ℝ :=
  ∑ β : ι, v β * ode.residual β t u du

/-- Adjoint differential equation residual
$F_\alpha^*(t, u, v, \dot{u}, \dot{v}, \ddot{u}) = \frac{\delta(v^\beta F_\beta)}{\delta u^\alpha}$
(Equations (3.7) and (4.1)) for a general first-order ODE system, including the
$-\sum_{\beta,\gamma} v^\beta \ddot{u}^\gamma \partial_{\dot{u}^\gamma}\partial_{\dot{u}^\alpha}
F_\beta$ term via `totalDeriv1`. -/
@[expose]
noncomputable def adjointResidual (ode : FirstOrderODE ι) (α : ι)
    (t : ℝ) (u v du dv ddu : ι → ℝ) : ℝ :=
  ∑ β : ι, v β * partialU1 (ode.residual β) α t u du -
    ∑ β : ι, dv β * partialDU (ode.residual β) α t u du -
    ∑ β : ι, v β *
      totalDeriv1 (fun s w dw ↦ partialDU (ode.residual β) α s w dw) t u du ddu

/-- Vanishing of all adjoint equations
$F_\alpha^*(t, u, v, \dot{u}, \dot{v}, \ddot{u}) = 0$. -/
@[expose]
def IsAdjointResidualZero (ode : FirstOrderODE ι) (t : ℝ)
    (u v du dv ddu : ι → ℝ) : Prop :=
  ∀ α, adjointResidual ode α t u v du dv ddu = 0

/-- Joint solution $(u, v)$ of a general first-order ODE system `ode` and its adjoint system
on $S$, where `du` and `ddu` give $\dot{u}$ and $\ddot{u}$. -/
@[expose]
def IsJointSolutionOn (ode : FirstOrderODE ι) (u du ddu v dv : ℝ → ι → ℝ)
    (S : Set ℝ) : Prop :=
  ode.IsSolutionOn u du S ∧
    ∀ t ∈ S, (∀ α, HasDerivAt (fun s ↦ du s α) (ddu t α) t) ∧
      (∀ α, HasDerivAt (fun s ↦ v s α) (dv t α) t) ∧
      IsAdjointResidualZero ode t (u t) (v t) (du t) (dv t) (ddu t)

/-- Joint $C^1$ solution $(u, v)$ on $S$ for a first-order ODE system whose adjoint equations
hold independently of $\ddot{u}$ (such as explicit systems
$F_\beta(t, u, \dot{u}) = \dot{u}^\beta - f_\beta(t, u)$). -/
@[expose]
def IsFirstOrderJointSolutionOn (ode : FirstOrderODE ι) (u du v dv : ℝ → ι → ℝ)
    (S : Set ℝ) : Prop :=
  ode.IsSolutionOn u du S ∧
    ∀ t ∈ S, (∀ α, HasDerivAt (fun s ↦ v s α) (dv t α) t) ∧
      ∀ ddu : ι → ℝ, IsAdjointResidualZero ode t (u t) (v t) (du t) (dv t) ddu

/-- For an explicit first-order ODE system $F_\beta(t, u, \dot{u}) = \dot{u}^\beta - f_\beta(t, u)$,
`adjointResidual` is independent of $\ddot{u}$ and reduces to
$-\sum_\beta v^\beta \partial_{u^\alpha} f_\beta - \dot{v}^\alpha$. -/
theorem adjointResidual_of_explicit {f : ι → ℝ → (ι → ℝ) → ℝ} (ode : FirstOrderODE ι)
    (hode : ∀ β t u du, ode.residual β t u du = du β - f β t u)
    (α : ι) (t : ℝ) (u v du dv ddu : ι → ℝ) :
    adjointResidual ode α t u v du dv ddu =
      -(∑ β : ι, v β * partialU (f β) α t u) - dv α := by
  have hpartU : ∀ β s w dw, partialU1 (ode.residual β) α s w dw = -partialU (f β) α s w := by
    intro β s w dw
    simp only [partialU1_def, partialU_def, hode]
    have hfun : (fun r ↦ dw β - f β s (Function.update w α r)) =
        (fun r ↦ dw β + (-f β s (Function.update w α r))) := by
      funext r
      ring
    rw [hfun, deriv_const_add]
    exact deriv.neg
  have hpartDU : ∀ β s w dw,
      partialDU (ode.residual β) α s w dw = if β = α then 1 else 0 := by
    intro β s w dw
    simp only [partialDU_def, hode]
    by_cases hβα : β = α
    · subst hβα
      have hfun : (fun r ↦ Function.update dw β r β - f β s w) = (fun r ↦ r - f β s w) := by
        funext r
        simp
      rw [hfun]
      simp
    · have hfun : (fun r ↦ Function.update dw α r β - f β s w) =
          (fun _ ↦ dw β - f β s w) := by
        funext r
        simp [Function.update, hβα]
      rw [hfun, deriv_const, ite_eq_right]
      intro h
      exact absurd h hβα
  simp only [adjointResidual, hpartU, hpartDU]
  have hmid : (∑ β : ι, dv β * if β = α then (1 : ℝ) else 0) = dv α := by simp
  have hlast : (∑ β : ι, v β *
      totalDeriv1 (fun _ _ _ ↦ if β = α then (1 : ℝ) else 0) t u du ddu) = 0 := by
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    have htd : totalDeriv1 (fun _ _ _ ↦ if β = α then (1 : ℝ) else 0) t u du ddu = 0 := by
      simp [totalDeriv1_def, partialT1_def, partialU1_def, partialDU_def]
    rw [htd, mul_zero]
  have hneg : (∑ β : ι, v β * -partialU (f β) α t u) =
      -∑ β : ι, v β * partialU (f β) α t u := by
    simp [Finset.sum_neg_distrib]
  rw [hmid, hlast, hneg, sub_zero]

/-- Any general joint solution of an explicit first-order ODE system is also a $C^1$
first-order joint solution (since `adjointResidual` is independent of $\ddot{u}$). -/
theorem IsJointSolutionOn.toFirstOrderJointSolutionOn
    {f : ι → ℝ → (ι → ℝ) → ℝ} {ode : FirstOrderODE ι}
    (hode : ∀ β t u du, ode.residual β t u du = du β - f β t u)
    {u du ddu v dv : ℝ → ι → ℝ} {S : Set ℝ}
    (hsol : IsJointSolutionOn ode u du ddu v dv S) :
    IsFirstOrderJointSolutionOn ode u du v dv S := by
  refine ⟨hsol.1, fun t ht ↦ ?_⟩
  rcases hsol.2 t ht with ⟨_, hv_deriv, hadj⟩
  refine ⟨hv_deriv, fun ddu' α ↦ ?_⟩
  have h0 := hadj α
  rw [adjointResidual_of_explicit ode hode] at h0 ⊢
  exact h0

/-- Extended symmetry generator $Y = X + \sum_\alpha \eta_*^\alpha(t, u, v)\partial_{v^\alpha}$
acting on the augmented space $(t, u, v)$ (Equations (3.10) and (4.12)). -/
structure AdjointGenerator (ι : Type*) extends PointGenerator ι where
  /-- Extended infinitesimal coefficients $\eta_*^\alpha(t, u, v)$ along the adjoint variables
  $v^\alpha$. -/
  etaStar : ι → ℝ → (ι → ℝ) → (ι → ℝ) → ℝ

/-- Ibragimov's adjoint prolongation formula
$\eta_*^\beta = -[\sum_\alpha \lambda_\alpha^\beta v^\alpha + v^\beta D_t(\xi)]$ (Equation (3.12))
constructed from a point generator $X$ and its off-shell multiplier matrix
$\lambda_\alpha^\beta$. -/
@[expose]
noncomputable def adjointProlong (X : PointGenerator ι)
    (lam : ι → ι → ℝ → (ι → ℝ) → (ι → ℝ) → ℝ) (du : ι → ℝ) : AdjointGenerator ι where
  xi := X.xi
  eta := X.eta
  etaStar β t u v := -(∑ α : ι, lam α β t u du * v α + v β * totalDeriv X.xi t u du)

/-- Action $Y^{(1)}(L)$ of an extended generator $Y$ on the formal Lagrangian
$L = \sum_\alpha v^\alpha F_\alpha(t, u, \dot{u})$. -/
@[expose]
noncomputable def extendedLagrangianAction (ode : FirstOrderODE ι) (Y : AdjointGenerator ι)
    (t : ℝ) (u v du : ι → ℝ) : ℝ :=
  ∑ α : ι, Y.etaStar α t u v * ode.residual α t u du +
    ∑ α : ι, v α * prolongAction1 Y.toPointGenerator (ode.residual α) t u du

/-- **Ibragimov's Variational Invariance Theorem** (Equations (3.4) and (3.11), line 241): when
$X^{(1)}(F_\alpha) = \sum_\beta \lambda_\alpha^\beta F_\beta$, the extended operator $Y$ with
coefficients from Equation (3.12) satisfies $Y^{(1)}(L) + L D_t(\xi) = 0$ identically off-shell. -/
theorem ibragimov_variational_invariance (ode : FirstOrderODE ι) (X : PointGenerator ι)
    (lam : ι → ι → ℝ → (ι → ℝ) → (ι → ℝ) → ℝ) (t : ℝ) (u v du : ι → ℝ)
    (hmult : ∀ α, prolongAction1 X (ode.residual α) t u du =
      ∑ β : ι, lam α β t u du * ode.residual β t u du) :
    extendedLagrangianAction ode (adjointProlong X lam du) t u v du +
      formalLagrangian ode t u v du * totalDeriv X.xi t u du = 0 := by
  simp only [extendedLagrangianAction, adjointProlong, formalLagrangian, hmult]
  have hswap : (∑ α : ι, (∑ β : ι, lam β α t u du * v β) * ode.residual α t u du) =
      ∑ α : ι, v α * ∑ β : ι, lam α β t u du * ode.residual β t u du := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    ring
  calc
    (∑ α : ι, -(∑ β : ι, lam β α t u du * v β + v α * totalDeriv X.xi t u du) *
        ode.residual α t u du) +
      (∑ α : ι, v α * ∑ β : ι, lam α β t u du * ode.residual β t u du) +
      (∑ α : ι, v α * ode.residual α t u du) * totalDeriv X.xi t u du
      = -(∑ α : ι, (∑ β : ι, lam β α t u du * v β) * ode.residual α t u du) -
        (∑ α : ι, v α * totalDeriv X.xi t u du * ode.residual α t u du) +
        (∑ α : ι, v α * ∑ β : ι, lam α β t u du * ode.residual β t u du) +
        (∑ α : ι, v α * ode.residual α t u du * totalDeriv X.xi t u du) := by
          have h1 : (∑ α : ι, -(∑ β : ι, lam β α t u du * v β + v α * totalDeriv X.xi t u du) *
              ode.residual α t u du) =
              -(∑ α : ι, (∑ β : ι, lam β α t u du * v β) * ode.residual α t u du) -
                (∑ α : ι, v α * totalDeriv X.xi t u du * ode.residual α t u du) := by
            rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            ring
          rw [h1, Finset.sum_mul]
    _ = 0 := by
          rw [hswap]
          have hmul : (∑ α : ι, v α * totalDeriv X.xi t u du * ode.residual α t u du) =
              (∑ α : ι, v α * ode.residual α t u du * totalDeriv X.xi t u du) :=
            Finset.sum_congr rfl fun α _ ↦ by ring
          linarith

/-- Noether–Ibragimov conserved quantity $C = L \xi + \sum_\alpha (\eta^\alpha - \xi \dot{u}^\alpha)
\frac{\partial L}{\partial \dot{u}^\alpha}$ for a first-order system (Equations (3.14) and (4.21),
line 375). -/
@[expose]
noncomputable def ibragimovConserved (ode : FirstOrderODE ι) (X : PointGenerator ι)
    (t : ℝ) (u v du : ι → ℝ) : ℝ :=
  formalLagrangian ode t u v du * X.xi t u +
    ∑ α : ι, (X.eta α t u - X.xi t u * du α) *
      ∑ β : ι, v β * partialDU (ode.residual β) α t u du

/-- **Ibragimov's Conservation Theorem (General First-Order Derivative Form)** (Equations (2.10)
and (3.14)): for an arbitrary first-order system $F_\beta(t, u, \dot{u}) = 0$ admitting a point
symmetry $X = (\xi, \eta)$, the total time derivative of the Noether–Ibragimov quantity
$C(t, u(t), v(t), \dot{u}(t))$ vanishes along every twice-differentiable joint solution
$(u, v)$ of the primal and adjoint ODE systems. -/
theorem ibragimov_hasDerivAt_conserved_zero_general
    (ode : FirstOrderODE ι) (X : PointGenerator ι)
    {u du ddu v dv : ℝ → ι → ℝ} {S : Set ℝ}
    (hode_diff : ∀ t ∈ S, ∀ β,
      DifferentiableAt ℝ (fun p : ℝ × (ι → ℝ) × (ι → ℝ) ↦ ode.residual β p.1 p.2.1 p.2.2)
        (t, u t, du t))
    (hpdu_diff : ∀ t ∈ S, ∀ β α,
      DifferentiableAt ℝ
        (fun p : ℝ × (ι → ℝ) × (ι → ℝ) ↦ partialDU (ode.residual β) α p.1 p.2.1 p.2.2)
        (t, u t, du t))
    (hxi_diff : ∀ t ∈ S, DifferentiableAt ℝ (fun p : ℝ × (ι → ℝ) ↦ X.xi p.1 p.2) (t, u t))
    (heta_diff : ∀ t ∈ S, ∀ α, DifferentiableAt ℝ (fun p : ℝ × (ι → ℝ) ↦ X.eta α p.1 p.2) (t, u t))
    (hsol : IsJointSolutionOn ode u du ddu v dv S)
    (hsym : ∀ t ∈ S, ∀ β, prolongAction1 X (ode.residual β) t (u t) (du t) = 0)
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ ibragimovConserved ode X s (u s) (v s) (du s)) 0 t := by
  obtain ⟨hu_sol, hv_sol⟩ := hsol
  obtain ⟨hu_deriv, hres_zero⟩ := hu_sol t ht
  obtain ⟨hdu_deriv, hv_deriv, hadj_zero⟩ := hv_sol t ht
  have hxi_d : HasDerivAt (fun s ↦ X.xi s (u s)) (totalDeriv X.xi t (u t) (du t)) t :=
    hasDerivAt_comp_totalDeriv (hxi_diff t ht) hu_deriv
  have heta_d : ∀ α, HasDerivAt (fun s ↦ X.eta α s (u s)) (totalDeriv (X.eta α) t (u t) (du t)) t :=
    fun α ↦ hasDerivAt_comp_totalDeriv (heta_diff t ht α) hu_deriv
  have hres_d : ∀ β,
      HasDerivAt (fun s ↦ ode.residual β s (u s) (du s))
        (totalDeriv1 (ode.residual β) t (u t) (du t) (ddu t)) t :=
    fun β ↦ hasDerivAt_comp_totalDeriv1 (hode_diff t ht β) hu_deriv hdu_deriv
  have hL_d :
      HasDerivAt (fun s ↦ formalLagrangian ode s (u s) (v s) (du s))
        (∑ β : ι, (dv t β * ode.residual β t (u t) (du t) +
          v t β * totalDeriv1 (ode.residual β) t (u t) (du t) (ddu t))) t := by
    have hterm : ∀ β : ι,
        HasDerivAt (fun s ↦ v s β * ode.residual β s (u s) (du s))
          (dv t β * ode.residual β t (u t) (du t) +
            v t β * totalDeriv1 (ode.residual β) t (u t) (du t) (ddu t)) t :=
      fun β ↦ (hv_deriv β).mul (hres_d β)
    convert (HasDerivAt.sum fun β _ ↦ hterm β) using 1
    funext s
    simp [formalLagrangian]
  have hL_zero : formalLagrangian ode t (u t) (v t) (du t) = 0 := by
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [hres_zero β, mul_zero]
  have hL_d_val :
      (∑ β : ι, (dv t β * ode.residual β t (u t) (du t) +
        v t β * totalDeriv1 (ode.residual β) t (u t) (du t) (ddu t))) =
        ∑ β : ι, v t β * totalDeriv1 (ode.residual β) t (u t) (du t) (ddu t) := by
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hres_zero β, mul_zero, zero_add]
  have hpdu_d : ∀ β α,
      HasDerivAt (fun s ↦ partialDU (ode.residual β) α s (u s) (du s))
        (totalDeriv1 (fun s w dw ↦ partialDU (ode.residual β) α s w dw) t (u t) (du t) (ddu t)) t :=
    fun β α ↦ hasDerivAt_comp_totalDeriv1 (hpdu_diff t ht β α) hu_deriv hdu_deriv
  have hdLdu_d : ∀ α,
      HasDerivAt (fun s ↦ ∑ β : ι, v s β * partialDU (ode.residual β) α s (u s) (du s))
        (∑ β : ι, (dv t β * partialDU (ode.residual β) α t (u t) (du t) +
          v t β * totalDeriv1 (fun s w dw ↦ partialDU (ode.residual β) α s w dw)
            t (u t) (du t) (ddu t))) t := by
    intro α
    have hterm : ∀ β : ι,
        HasDerivAt (fun s ↦ v s β * partialDU (ode.residual β) α s (u s) (du s))
          (dv t β * partialDU (ode.residual β) α t (u t) (du t) +
            v t β * totalDeriv1 (fun s w dw ↦ partialDU (ode.residual β) α s w dw)
              t (u t) (du t) (ddu t)) t :=
      fun β ↦ (hv_deriv β).mul (hpdu_d β α)
    convert (HasDerivAt.sum fun β _ ↦ hterm β) using 1
    funext s
    simp
  have hadj_id : ∀ α,
      (∑ β : ι, (dv t β * partialDU (ode.residual β) α t (u t) (du t) +
        v t β * totalDeriv1 (fun s w dw ↦ partialDU (ode.residual β) α s w dw)
          t (u t) (du t) (ddu t))) =
        ∑ β : ι, v t β * partialU1 (ode.residual β) α t (u t) (du t) := by
    intro α
    have h0 := hadj_zero α
    simp only [adjointResidual] at h0
    have hsplit :
        (∑ β : ι, (dv t β * partialDU (ode.residual β) α t (u t) (du t) +
          v t β * totalDeriv1 (fun s w dw ↦ partialDU (ode.residual β) α s w dw)
            t (u t) (du t) (ddu t))) =
          (∑ β : ι, dv t β * partialDU (ode.residual β) α t (u t) (du t)) +
            ∑ β : ι, v t β * totalDeriv1 (fun s w dw ↦ partialDU (ode.residual β) α s w dw)
              t (u t) (du t) (ddu t) := Finset.sum_add_distrib
    linarith
  have hterm_d : ∀ α : ι,
      HasDerivAt
        (fun s ↦ (X.eta α s (u s) - X.xi s (u s) * du s α) *
          ∑ β : ι, v s β * partialDU (ode.residual β) α s (u s) (du s))
        ((prolong1 X α t (u t) (du t) - X.xi t (u t) * ddu t α) *
          (∑ β : ι, v t β * partialDU (ode.residual β) α t (u t) (du t)) +
          (X.eta α t (u t) - X.xi t (u t) * du t α) *
            ∑ β : ι, v t β * partialU1 (ode.residual β) α t (u t) (du t)) t := by
    intro α
    have hcoeff :
        HasDerivAt (fun s ↦ X.eta α s (u s) - X.xi s (u s) * du s α)
          (prolong1 X α t (u t) (du t) - X.xi t (u t) * ddu t α) t := by
      have h1 := (heta_d α).sub (hxi_d.mul (hdu_deriv α))
      convert h1 using 1
      rw [prolong1_def]
      ring
    have h2 := hdLdu_d α
    rw [hadj_id α] at h2
    exact hcoeff.mul h2
  have hsum_d :
      HasDerivAt
        (fun s ↦ ∑ α : ι, (X.eta α s (u s) - X.xi s (u s) * du s α) *
          ∑ β : ι, v s β * partialDU (ode.residual β) α s (u s) (du s))
        (∑ α : ι, ((prolong1 X α t (u t) (du t) - X.xi t (u t) * ddu t α) *
          (∑ β : ι, v t β * partialDU (ode.residual β) α t (u t) (du t)) +
          (X.eta α t (u t) - X.xi t (u t) * du t α) *
            ∑ β : ι, v t β * partialU1 (ode.residual β) α t (u t) (du t))) t := by
    convert (HasDerivAt.sum fun α _ ↦ hterm_d α) using 1
    funext s
    simp
  have hfirst_d :
      HasDerivAt (fun s ↦ formalLagrangian ode s (u s) (v s) (du s) * X.xi s (u s))
        ((∑ β : ι, v t β * totalDeriv1 (ode.residual β) t (u t) (du t) (ddu t)) *
          X.xi t (u t)) t := by
    rw [hL_d_val] at hL_d
    have hprod := hL_d.mul hxi_d
    rw [hL_zero, zero_mul, add_zero] at hprod
    exact hprod
  have hC_d := hfirst_d.add hsum_d
  have hconserved_eq :
      (fun s ↦ ibragimovConserved ode X s (u s) (v s) (du s)) =
        (fun s ↦ formalLagrangian ode s (u s) (v s) (du s) * X.xi s (u s) +
          ∑ α : ι, (X.eta α s (u s) - X.xi s (u s) * du s α) *
            ∑ β : ι, v s β * partialDU (ode.residual β) α s (u s) (du s)) := rfl
  rw [hconserved_eq]
  convert hC_d using 1
  have hzero_sum : (∑ β : ι, v t β * prolongAction1 X (ode.residual β) t (u t) (du t)) = 0 := by
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [hsym t ht β, mul_zero]
  symm
  calc
    (∑ β : ι, v t β * totalDeriv1 (ode.residual β) t (u t) (du t) (ddu t)) * X.xi t (u t) +
        ∑ α : ι, ((prolong1 X α t (u t) (du t) - X.xi t (u t) * ddu t α) *
          (∑ β : ι, v t β * partialDU (ode.residual β) α t (u t) (du t)) +
          (X.eta α t (u t) - X.xi t (u t) * du t α) *
            ∑ β : ι, v t β * partialU1 (ode.residual β) α t (u t) (du t))
      = ∑ β : ι, v t β * (X.xi t (u t) * partialT1 (ode.residual β) t (u t) (du t)) +
          ∑ β : ι, v t β * (∑ α : ι, X.xi t (u t) * du t α *
            partialU1 (ode.residual β) α t (u t) (du t)) +
          ∑ β : ι, v t β * (∑ α : ι, X.xi t (u t) * ddu t α *
            partialDU (ode.residual β) α t (u t) (du t)) +
          ∑ α : ι, (prolong1 X α t (u t) (du t) *
            ∑ β : ι, v t β * partialDU (ode.residual β) α t (u t) (du t)) -
          ∑ α : ι, (X.xi t (u t) * ddu t α *
            ∑ β : ι, v t β * partialDU (ode.residual β) α t (u t) (du t)) +
          ∑ α : ι, (X.eta α t (u t) *
            ∑ β : ι, v t β * partialU1 (ode.residual β) α t (u t) (du t)) -
          ∑ α : ι, (X.xi t (u t) * du t α *
            ∑ β : ι, v t β * partialU1 (ode.residual β) α t (u t) (du t)) := by
        have h1 :
            (∑ β : ι, v t β * totalDeriv1 (ode.residual β) t (u t) (du t) (ddu t)) * X.xi t (u t) =
              ∑ β : ι, v t β * (X.xi t (u t) * partialT1 (ode.residual β) t (u t) (du t)) +
                ∑ β : ι, v t β * (∑ α : ι, X.xi t (u t) * du t α *
                  partialU1 (ode.residual β) α t (u t) (du t)) +
                ∑ β : ι, v t β * (∑ α : ι, X.xi t (u t) * ddu t α *
                  partialDU (ode.residual β) α t (u t) (du t)) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [totalDeriv1_def, mul_add, mul_add, add_mul, add_mul, Finset.mul_sum,
            Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          congr 1
          · congr 1
            · ring
            · refine Finset.sum_congr rfl fun α _ ↦ by ring
          · refine Finset.sum_congr rfl fun α _ ↦ by ring
        have h2 :
            (∑ α : ι, ((prolong1 X α t (u t) (du t) - X.xi t (u t) * ddu t α) *
              (∑ β : ι, v t β * partialDU (ode.residual β) α t (u t) (du t)) +
              (X.eta α t (u t) - X.xi t (u t) * du t α) *
                ∑ β : ι, v t β * partialU1 (ode.residual β) α t (u t) (du t))) =
              (∑ α : ι, (prolong1 X α t (u t) (du t) *
                ∑ β : ι, v t β * partialDU (ode.residual β) α t (u t) (du t)) -
                ∑ α : ι, (X.xi t (u t) * ddu t α *
                  ∑ β : ι, v t β * partialDU (ode.residual β) α t (u t) (du t))) +
                (∑ α : ι, (X.eta α t (u t) *
                  ∑ β : ι, v t β * partialU1 (ode.residual β) α t (u t) (du t)) -
                  ∑ α : ι, (X.xi t (u t) * du t α *
                    ∑ β : ι, v t β * partialU1 (ode.residual β) α t (u t) (du t))) := by
          rw [Finset.sum_add_distrib]
          congr 1 <;>
          · rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun α _ ↦ by ring
        rw [h1, h2]
        ring
    _ = ∑ β : ι, v t β * prolongAction1 X (ode.residual β) t (u t) (du t) := by
        have hswap_u1 : ∀ c : ι → ℝ,
            (∑ α : ι, c α * ∑ β : ι, v t β * partialU1 (ode.residual β) α t (u t) (du t)) =
              ∑ β : ι, v t β * ∑ α : ι, c α * partialU1 (ode.residual β) α t (u t) (du t) := by
          intro c
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
        have hswap_du : ∀ c : ι → ℝ,
            (∑ α : ι, c α * ∑ β : ι, v t β * partialDU (ode.residual β) α t (u t) (du t)) =
              ∑ β : ι, v t β * ∑ α : ι, c α * partialDU (ode.residual β) α t (u t) (du t) := by
          intro c
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
        have hcancel1 :
            (∑ β : ι, v t β * (∑ α : ι, X.xi t (u t) * du t α *
              partialU1 (ode.residual β) α t (u t) (du t))) =
              ∑ α : ι, (X.xi t (u t) * du t α *
                ∑ β : ι, v t β * partialU1 (ode.residual β) α t (u t) (du t)) :=
          (hswap_u1 (fun α ↦ X.xi t (u t) * du t α)).symm
        have hcancel2 :
            (∑ β : ι, v t β * (∑ α : ι, X.xi t (u t) * ddu t α *
              partialDU (ode.residual β) α t (u t) (du t))) =
              ∑ α : ι, (X.xi t (u t) * ddu t α *
                ∑ β : ι, v t β * partialDU (ode.residual β) α t (u t) (du t)) :=
          (hswap_du (fun α ↦ X.xi t (u t) * ddu t α)).symm
        rw [hcancel1, hcancel2]
        have hact :
            (∑ β : ι, v t β * prolongAction1 X (ode.residual β) t (u t) (du t)) =
              ∑ β : ι, v t β * (X.xi t (u t) * partialT1 (ode.residual β) t (u t) (du t)) +
                ∑ β : ι, v t β * ∑ α : ι, X.eta α t (u t) *
                  partialU1 (ode.residual β) α t (u t) (du t) +
                ∑ β : ι, v t β * ∑ α : ι, prolong1 X α t (u t) (du t) *
                  partialDU (ode.residual β) α t (u t) (du t) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [prolongAction1_def, mul_add, mul_add]
        rw [hact, ← hswap_u1 (fun α ↦ X.eta α t (u t)),
          ← hswap_du (fun α ↦ prolong1 X α t (u t) (du t))]
        ring
    _ = 0 := hzero_sum

/-- **Ibragimov's Conservation Theorem (General Integral / Constancy Form)**: along any convex
time interval $S$ (`Convex ℝ S`), the Noether–Ibragimov conserved quantity $C(t, u(t), v(t),
\dot{u}(t))$ is constant on $S$ for any twice-differentiable joint solution of a general
first-order ODE system. -/
theorem ibragimov_conserved_const_general
    (ode : FirstOrderODE ι) (X : PointGenerator ι)
    {u du ddu v dv : ℝ → ι → ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (hode_diff : ∀ t ∈ S, ∀ β,
      DifferentiableAt ℝ (fun p : ℝ × (ι → ℝ) × (ι → ℝ) ↦ ode.residual β p.1 p.2.1 p.2.2)
        (t, u t, du t))
    (hpdu_diff : ∀ t ∈ S, ∀ β α,
      DifferentiableAt ℝ
        (fun p : ℝ × (ι → ℝ) × (ι → ℝ) ↦ partialDU (ode.residual β) α p.1 p.2.1 p.2.2)
        (t, u t, du t))
    (hxi_diff : ∀ t ∈ S, DifferentiableAt ℝ (fun p : ℝ × (ι → ℝ) ↦ X.xi p.1 p.2) (t, u t))
    (heta_diff : ∀ t ∈ S, ∀ α, DifferentiableAt ℝ (fun p : ℝ × (ι → ℝ) ↦ X.eta α p.1 p.2) (t, u t))
    (hsol : IsJointSolutionOn ode u du ddu v dv S)
    (hsym : ∀ t ∈ S, ∀ β, prolongAction1 X (ode.residual β) t (u t) (du t) = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) :
    ibragimovConserved ode X t₁ (u t₁) (v t₁) (du t₁) =
      ibragimovConserved ode X t₂ (u t₂) (v t₂) (du t₂) := by
  let C : ℝ → ℝ := fun s ↦ ibragimovConserved ode X s (u s) (v s) (du s)
  have hd : ∀ t ∈ S, HasDerivAt C 0 t := fun t ht ↦
    ibragimov_hasDerivAt_conserved_zero_general ode X hode_diff hpdu_diff hxi_diff heta_diff
      hsol hsym ht
  have hle : ∀ a b, a ∈ S → b ∈ S → a ≤ b → C a = C b := by
    intro a b ha hb hab
    have hsub : Set.Icc a b ⊆ S := hS.ordConnected.out ha hb
    have hcont : ContinuousOn C (Set.Icc a b) :=
      fun t ht ↦ (hd t (hsub ht)).differentiableAt.continuousAt.continuousWithinAt
    have hright : ∀ t ∈ Set.Ico a b, HasDerivWithinAt C 0 (Set.Ici t) t :=
      fun t ht ↦ (hd t (hsub (Set.Ico_subset_Icc_self ht))).hasDerivWithinAt
    exact (constant_of_has_deriv_right_zero hcont hright b (Set.right_mem_Icc.mpr hab)).symm
  rcases le_total t₁ t₂ with h12 | h21
  · exact hle t₁ t₂ ht₁ ht₂ h12
  · exact (hle t₂ t₁ ht₂ ht₁ h21).symm

/-- **Ibragimov's Conservation Theorem (Derivative Form)** (Equations (2.10) and (3.14)): for a
first-order system in explicit form $F_\beta(t, u, \dot{u}) = \dot{u}^\beta - f_\beta(t, u)$
admitting a point symmetry $X = (\xi, \eta)$, the total time derivative of the Noether–Ibragimov
quantity $C(t, u(t), v(t), \dot{u}(t))$ vanishes along every $C^1$ joint solution $(u, v)$ of the
primal and adjoint ODE systems. -/
theorem ibragimov_hasDerivAt_conserved_zero
    {f : ι → ℝ → (ι → ℝ) → ℝ} (ode : FirstOrderODE ι)
    (hode : ∀ β t u du, ode.residual β t u du = du β - f β t u)
    (X : PointGenerator ι)
    {u du v dv : ℝ → ι → ℝ} {S : Set ℝ}
    (hf_diff : ∀ t ∈ S, ∀ β, DifferentiableAt ℝ (fun p : ℝ × (ι → ℝ) ↦ f β p.1 p.2) (t, u t))
    (hxi_diff : ∀ t ∈ S, DifferentiableAt ℝ (fun p : ℝ × (ι → ℝ) ↦ X.xi p.1 p.2) (t, u t))
    (heta_diff : ∀ t ∈ S, ∀ α, DifferentiableAt ℝ (fun p : ℝ × (ι → ℝ) ↦ X.eta α p.1 p.2) (t, u t))
    (hsol : IsFirstOrderJointSolutionOn ode u du v dv S)
    (hsym : ∀ t ∈ S, ∀ β, prolongAction1 X (ode.residual β) t (u t) (du t) = 0)
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ ibragimovConserved ode X s (u s) (v s) (du s)) 0 t := by
  obtain ⟨hu_sol, hv_sol⟩ := hsol
  obtain ⟨hu_deriv, hres_zero⟩ := hu_sol t ht
  obtain ⟨hv_deriv, hadj_zero⟩ := hv_sol t ht
  have hpartT : ∀ β s w dw, partialT1 (ode.residual β) s w dw = -partialT (f β) s w := by
    intro β s w dw
    simp only [partialT1_def, partialT_def, hode]
    have hfun : (fun r ↦ dw β - f β r w) = (fun r ↦ dw β + (-f β r w)) := by funext r; ring
    rw [hfun, deriv_const_add]
    exact deriv.neg
  have hpartU : ∀ β α s w dw, partialU1 (ode.residual β) α s w dw = -partialU (f β) α s w := by
    intro β α s w dw
    simp only [partialU1_def, partialU_def, hode]
    have hfun : (fun r ↦ dw β - f β s (Function.update w α r)) =
        (fun r ↦ dw β + (-f β s (Function.update w α r))) := by funext r; ring
    rw [hfun, deriv_const_add]
    exact deriv.neg
  have hpartDU : ∀ β α s w dw, partialDU (ode.residual β) α s w dw = if β = α then 1 else 0 := by
    intro β α s w dw
    simp only [partialDU_def, hode]
    by_cases hβα : β = α
    · subst hβα
      have hfun : (fun r ↦ Function.update dw β r β - f β s w) = (fun r ↦ r - f β s w) := by
        funext r; simp
      rw [hfun]
      simp
    · have hfun : (fun r ↦ Function.update dw α r β - f β s w) = (fun _ ↦ dw β - f β s w) := by
        funext r; simp [Function.update, hβα]
      rw [hfun, deriv_const, ite_eq_right]
      intro h
      exact absurd h hβα
  have hconserved_eq : (fun s ↦ ibragimovConserved ode X s (u s) (v s) (du s)) =
      (fun s ↦ ∑ α : ι, (X.eta α s (u s) - X.xi s (u s) * f α s (u s)) * v s α) := by
    funext s
    simp only [ibragimovConserved, formalLagrangian, hode, hpartDU, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    ring
  rw [hconserved_eq]
  have hxi_d : HasDerivAt (fun s ↦ X.xi s (u s)) (totalDeriv X.xi t (u t) (du t)) t :=
    hasDerivAt_comp_totalDeriv (hxi_diff t ht) hu_deriv
  have heta_d : ∀ α, HasDerivAt (fun s ↦ X.eta α s (u s)) (totalDeriv (X.eta α) t (u t) (du t)) t :=
    fun α ↦ hasDerivAt_comp_totalDeriv (heta_diff t ht α) hu_deriv
  have hf_d : ∀ α, HasDerivAt (fun s ↦ f α s (u s)) (totalDeriv (f α) t (u t) (du t)) t :=
    fun α ↦ hasDerivAt_comp_totalDeriv (hf_diff t ht α) hu_deriv
  have hterm_d : ∀ α : ι,
      HasDerivAt (fun s ↦ (X.eta α s (u s) - X.xi s (u s) * f α s (u s)) * v s α)
        ((totalDeriv (X.eta α) t (u t) (du t) -
          (totalDeriv X.xi t (u t) (du t) * f α t (u t) +
            X.xi t (u t) * totalDeriv (f α) t (u t) (du t))) * v t α +
          (X.eta α t (u t) - X.xi t (u t) * f α t (u t)) * dv t α) t := by
    intro α
    exact ((heta_d α).sub (hxi_d.mul (hf_d α))).mul (hv_deriv α)
  have hsum_d : HasDerivAt
      (fun s ↦ ∑ α : ι, (X.eta α s (u s) - X.xi s (u s) * f α s (u s)) * v s α)
      (∑ α : ι, ((totalDeriv (X.eta α) t (u t) (du t) -
        (totalDeriv X.xi t (u t) (du t) * f α t (u t) +
          X.xi t (u t) * totalDeriv (f α) t (u t) (du t))) * v t α +
        (X.eta α t (u t) - X.xi t (u t) * f α t (u t)) * dv t α)) t := by
    convert (HasDerivAt.sum fun α _ ↦ hterm_d α) using 1
    funext s
    simp only [Finset.sum_apply]
  have hdu_eq : ∀ α, du t α = f α t (u t) := by
    intro α
    have h0 := hres_zero α
    rw [hode] at h0
    linarith
  have hdv_eq : ∀ α, dv t α = -∑ β : ι, v t β * partialU (f β) α t (u t) := by
    intro α
    have h0 := hadj_zero 0 α
    rw [adjointResidual_of_explicit ode hode] at h0
    linarith
  have hprolong_val : ∀ β, prolongAction1 X (ode.residual β) t (u t) (du t) =
      prolong1 X β t (u t) (du t) - X.xi t (u t) * partialT (f β) t (u t) -
        ∑ α : ι, X.eta α t (u t) * partialU (f β) α t (u t) := by
    intro β
    simp only [prolongAction1_def, hpartT, hpartU, hpartDU]
    have hlast : (∑ α : ι, prolong1 X α t (u t) (du t) * if β = α then (1 : ℝ) else 0) =
        prolong1 X β t (u t) (du t) := by simp
    rw [hlast]
    simp_rw [mul_neg, Finset.sum_neg_distrib]
    ring
  have hzero_sum : (∑ β : ι, v t β * prolongAction1 X (ode.residual β) t (u t) (du t)) = 0 := by
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [hsym t ht β, mul_zero]
  convert hsum_d using 1
  symm
  calc
    ∑ α : ι, ((totalDeriv (X.eta α) t (u t) (du t) -
        (totalDeriv X.xi t (u t) (du t) * f α t (u t) +
          X.xi t (u t) * totalDeriv (f α) t (u t) (du t))) * v t α +
        (X.eta α t (u t) - X.xi t (u t) * f α t (u t)) * dv t α)
      = ∑ α : ι, ((prolong1 X α t (u t) (du t) -
          X.xi t (u t) * (partialT (f α) t (u t) +
            ∑ β : ι, f β t (u t) * partialU (f α) β t (u t))) * v t α +
          (X.eta α t (u t) - X.xi t (u t) * f α t (u t)) *
            (-∑ β : ι, v t β * partialU (f β) α t (u t))) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hsum_f : (∑ β : ι, du t β * partialU (f α) β t (u t)) =
            ∑ β : ι, f β t (u t) * partialU (f α) β t (u t) :=
          Finset.sum_congr rfl fun β _ ↦ by rw [hdu_eq β]
        have htd_f : totalDeriv (f α) t (u t) (du t) =
            partialT (f α) t (u t) + ∑ β : ι, f β t (u t) * partialU (f α) β t (u t) := by
          rw [totalDeriv_def, hsum_f]
        have hp1 : prolong1 X α t (u t) (du t) =
            totalDeriv (X.eta α) t (u t) (du t) -
              f α t (u t) * totalDeriv X.xi t (u t) (du t) := by
          rw [prolong1_def, hdu_eq α]
        rw [htd_f, hp1, hdv_eq α]
        ring
    _ = ∑ β : ι, v t β * (prolong1 X β t (u t) (du t) - X.xi t (u t) * partialT (f β) t (u t) -
          ∑ α : ι, X.eta α t (u t) * partialU (f β) α t (u t)) := by
        have hswap1 : (∑ α : ι, (X.eta α t (u t) - X.xi t (u t) * f α t (u t)) *
            (-∑ β : ι, v t β * partialU (f β) α t (u t))) =
            ∑ β : ι, v t β * (-∑ α : ι, (X.eta α t (u t) - X.xi t (u t) * f α t (u t)) *
              partialU (f β) α t (u t)) := by
          simp_rw [mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
          ring
        rw [Finset.sum_add_distrib, hswap1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        have hinner2 :
            v t β * -∑ α : ι, (X.eta α t (u t) - X.xi t (u t) * f α t (u t)) *
              partialU (f β) α t (u t) =
            -(∑ α : ι, v t β * X.eta α t (u t) * partialU (f β) α t (u t)) +
              ∑ α : ι, v t β * X.xi t (u t) * f α t (u t) * partialU (f β) α t (u t) := by
          rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          ring
        have hinner3 :
            v t β * (prolong1 X β t (u t) (du t) - X.xi t (u t) * partialT (f β) t (u t) -
              ∑ α : ι, X.eta α t (u t) * partialU (f β) α t (u t)) =
            v t β * prolong1 X β t (u t) (du t) -
              v t β * X.xi t (u t) * partialT (f β) t (u t) -
              ∑ α : ι, v t β * X.eta α t (u t) * partialU (f β) α t (u t) := by
          rw [mul_sub, mul_sub, Finset.mul_sum]
          refine congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun α _ ↦ by ring)
        have hinner1 :
            (prolong1 X β t (u t) (du t) -
              X.xi t (u t) * (partialT (f β) t (u t) +
                ∑ α : ι, f α t (u t) * partialU (f β) α t (u t))) * v t β =
            v t β * prolong1 X β t (u t) (du t) -
              v t β * X.xi t (u t) * partialT (f β) t (u t) -
              ∑ α : ι, v t β * X.xi t (u t) * f α t (u t) * partialU (f β) α t (u t) := by
          have hsum_eq :
              (∑ α : ι, X.xi t (u t) * (f α t (u t) * partialU (f β) α t (u t)) * v t β) =
              ∑ α : ι, v t β * X.xi t (u t) * f α t (u t) * partialU (f β) α t (u t) :=
            Finset.sum_congr rfl fun α _ ↦ by ring
          rw [sub_mul, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, hsum_eq]
          ring
        rw [hinner1, hinner2, hinner3]
        ring
    _ = ∑ β : ι, v t β * prolongAction1 X (ode.residual β) t (u t) (du t) := by
        refine Finset.sum_congr rfl fun β _ ↦ by rw [hprolong_val β]
    _ = 0 := hzero_sum

/-- **Ibragimov's Conservation Theorem (Integral / Constancy Form)**: along any convex time
interval $S$ (`Convex ℝ S`), the Noether–Ibragimov conserved quantity $C(t, u(t), v(t),
\dot{u}(t))$ is constant on $S$. -/
theorem ibragimov_conserved_const
    {f : ι → ℝ → (ι → ℝ) → ℝ} (ode : FirstOrderODE ι)
    (hode : ∀ β t u du, ode.residual β t u du = du β - f β t u)
    (X : PointGenerator ι)
    {u du v dv : ℝ → ι → ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (hf_diff : ∀ t ∈ S, ∀ β, DifferentiableAt ℝ (fun p : ℝ × (ι → ℝ) ↦ f β p.1 p.2) (t, u t))
    (hxi_diff : ∀ t ∈ S, DifferentiableAt ℝ (fun p : ℝ × (ι → ℝ) ↦ X.xi p.1 p.2) (t, u t))
    (heta_diff : ∀ t ∈ S, ∀ α, DifferentiableAt ℝ (fun p : ℝ × (ι → ℝ) ↦ X.eta α p.1 p.2) (t, u t))
    (hsol : IsFirstOrderJointSolutionOn ode u du v dv S)
    (hsym : ∀ t ∈ S, ∀ β, prolongAction1 X (ode.residual β) t (u t) (du t) = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) :
    ibragimovConserved ode X t₁ (u t₁) (v t₁) (du t₁) =
      ibragimovConserved ode X t₂ (u t₂) (v t₂) (du t₂) := by
  let C : ℝ → ℝ := fun s ↦ ibragimovConserved ode X s (u s) (v s) (du s)
  have hd : ∀ t ∈ S, HasDerivAt C 0 t := fun t ht ↦
    ibragimov_hasDerivAt_conserved_zero ode hode X hf_diff hxi_diff heta_diff hsol hsym ht
  have hle : ∀ a b, a ∈ S → b ∈ S → a ≤ b → C a = C b := by
    intro a b ha hb hab
    have hsub : Set.Icc a b ⊆ S := hS.ordConnected.out ha hb
    have hcont : ContinuousOn C (Set.Icc a b) :=
      fun t ht ↦ (hd t (hsub ht)).differentiableAt.continuousAt.continuousWithinAt
    have hright : ∀ t ∈ Set.Ico a b, HasDerivWithinAt C 0 (Set.Ici t) t :=
      fun t ht ↦ (hd t (hsub (Set.Ico_subset_Icc_self ht))).hasDerivWithinAt
    exact (constant_of_has_deriv_right_zero hcont hright b (Set.right_mem_Icc.mpr hab)).symm
  rcases le_total t₁ t₂ with h12 | h21
  · exact hle t₁ t₂ ht₁ ht₂ h12
  · exact (hle t₂ t₁ ht₂ ht₁ h21).symm

end IbragimovTheorem

end Papers.arxiv_1904_02925
