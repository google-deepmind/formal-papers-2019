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

public import «Papers».arxiv_1904_02925.HIVModel
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lie Point Symmetries, Extended Generators, and Conservation Laws of the HIV Model

Formalization of the three-dimensional Lie point symmetry algebra $L_3 = \langle X_1, X_2, X_3
\rangle$ (Equation (4.9)), extended symmetry generators $Y_1, Y_2, Y_3$ (Equations (4.17)–(4.19)),
variational invariance, and the three conservation laws $C_1, C_2, C_3$ (Equation (4.22)) for
Anderson's HIV/AIDS transmission model from Sinkala and Otieno (`arXiv:1904.02925v1`, Section 4).

## Main declarations

* `genX1`, `genX2`, `genX3`: basis generators $X_1, X_2, X_3$ of the 3-dimensional Lie symmetry
  algebra $L_3$ (Equation (4.9)).
* `lamX1`, `lamX2`, `lamX3`, `hivODE_hasMultiplierMatrix_genX1`,
  `hivODE_hasMultiplierMatrix_genX2`, `hivODE_hasMultiplierMatrix_genX3`: off-shell multiplier
  matrices (Equation (3.13)) establishing `IsPointSymmetryOn` (Equation (4.4)) for each generator.
* `lieBracket_genX1_genX2`, `lieBracket_genX1_genX3`, `lieBracket_genX2_genX3`: Lie algebra
  commutation relations $[X_1, X_2] = 0$, $[X_1, X_3] = -(\mu+\nu) X_3$, and $[X_2, X_3] = -X_3$.
* `extGenY1`, `extGenY2`, `extGenY3`, `extGenY1_variational_invariance`,
  `extGenY2_variational_invariance`, `extGenY3_variational_invariance`: extended generators on
  $(t, u, v)$ via Ibragimov's prolongation formula (Equation (3.12)) and off-shell variational
  invariance $Y_i^{(1)}(L) + L D_t(\xi_i) = 0$.
* `conservedC1`, `conservedC2`, `conservedC3`, `hasDerivAt_conservedC1_zero`,
  `hasDerivAt_conservedC2_zero`, `hasDerivAt_conservedC3_zero`, `conservedC1_const`,
  `conservedC2_const`, `conservedC3_const`: the three conserved quantities (Equation (4.22)) and
  proofs that each has vanishing time derivative and is constant along joint primal-adjoint
  solutions.

## Source correspondence

* Section 4: Lie symmetry basis (Equation (4.9)), extended generators (Equations (4.17)–(4.19)),
  and conservation laws (Equation (4.22)).

## Formalization notes

* In Equation (4.19) (line 364), the coefficient of the adjoint prolongation of $X_3$ prints the
  parameter $c$ in place of the third adjoint variable $v^3$; `extGenY3` uses the true
  Ibragimov prolongation (Equation (3.12)) with $v^3$.
* In the third conservation law of Equation (4.22) (line 383), the denominator prints $(u^1)^2$ in
  place of $u^2$; `conservedC3` states the true conserved quantity with denominator $u^2$.
* See `README.md` (`## Formalization Notes`) for counterexamples and details.
-/

public section

namespace Papers.arxiv_1904_02925

section LieSymmetryAlgebra

/-- Time-translation symmetry generator $X_1 = \partial_t$ (Equation (4.9), line 325). -/
@[expose]
def genX1 : PointGenerator (Fin 3) where
  xi _ _ := 1
  eta _ _ _ := 0

/-- Scaling symmetry generator $X_2 = u^1\partial_{u^1} + u^2\partial_{u^2} + u^3\partial_{u^3}$
(Equation (4.9), line 326). -/
@[expose]
def genX2 : PointGenerator (Fin 3) where
  xi _ _ := 0
  eta α _ u := u α

/-- Nonlinear exponential symmetry generator
$X_3 = e^{-(\mu+\nu)t}\partial_{u^2} + \frac{u^1 + u^3}{u^2} e^{-(\mu+\nu)t}\partial_{u^3}$
(Equation (4.9), lines 327–329). -/
@[expose]
noncomputable def genX3 (p : HIVParameters) : PointGenerator (Fin 3) where
  xi _ _ := 0
  eta
    | 0, _, _ => 0
    | 1, t, _ => Real.exp (-(p.mu + p.nu) * t)
    | 2, t, u => ((u 0 + u 2) / u 1) * Real.exp (-(p.mu + p.nu) * t)

/-- Differentiability of `genX1.xi` everywhere. -/
theorem differentiableAt_genX1_xi (t : ℝ) (u : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × (Fin 3 → ℝ) ↦ genX1.xi q.1 q.2) (t, u) :=
  differentiableAt_const 1

/-- Differentiability of `genX1.eta α` everywhere. -/
theorem differentiableAt_genX1_eta (α : Fin 3) (t : ℝ) (u : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × (Fin 3 → ℝ) ↦ genX1.eta α q.1 q.2) (t, u) :=
  differentiableAt_const 0

/-- Differentiability of `genX2.xi` everywhere. -/
theorem differentiableAt_genX2_xi (t : ℝ) (u : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × (Fin 3 → ℝ) ↦ genX2.xi q.1 q.2) (t, u) :=
  differentiableAt_const 0

/-- Differentiability of `genX2.eta α` everywhere. -/
theorem differentiableAt_genX2_eta (α : Fin 3) (t : ℝ) (u : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × (Fin 3 → ℝ) ↦ genX2.eta α q.1 q.2) (t, u) :=
  (differentiableAt_pi.mp differentiableAt_snd) α

/-- Differentiability of `(genX3 p).xi` everywhere. -/
theorem differentiableAt_genX3_xi (p : HIVParameters) (t : ℝ) (u : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × (Fin 3 → ℝ) ↦ (genX3 p).xi q.1 q.2) (t, u) :=
  differentiableAt_const 0

/-- Differentiability of `(genX3 p).eta α` at any state with `u 1 ≠ 0` ($u^2 \ne 0$). -/
theorem differentiableAt_genX3_eta (p : HIVParameters) (α : Fin 3) (t : ℝ) (u : Fin 3 → ℝ)
    (hu1 : u 1 ≠ 0) :
    DifferentiableAt ℝ (fun q : ℝ × (Fin 3 → ℝ) ↦ (genX3 p).eta α q.1 q.2) (t, u) := by
  have hexp :
      DifferentiableAt ℝ (fun q : ℝ × (Fin 3 → ℝ) ↦ Real.exp (-(p.mu + p.nu) * q.1)) (t, u) :=
    ((differentiableAt_const _).mul differentiableAt_fst).exp
  rcases α with ⟨_ | _ | _ | n, hn⟩
  · exact differentiableAt_const 0
  · exact hexp
  · change DifferentiableAt ℝ (fun q : ℝ × (Fin 3 → ℝ) ↦ (genX3 p).eta 2 q.1 q.2) (t, u)
    have h0 : DifferentiableAt ℝ (fun q : ℝ × (Fin 3 → ℝ) ↦ q.2 0) (t, u) :=
      (differentiableAt_pi.mp differentiableAt_snd) 0
    have h1 : DifferentiableAt ℝ (fun q : ℝ × (Fin 3 → ℝ) ↦ q.2 1) (t, u) :=
      (differentiableAt_pi.mp differentiableAt_snd) 1
    have h2 : DifferentiableAt ℝ (fun q : ℝ × (Fin 3 → ℝ) ↦ q.2 2) (t, u) :=
      (differentiableAt_pi.mp differentiableAt_snd) 2
    have hfun : (fun q : ℝ × (Fin 3 → ℝ) ↦ (genX3 p).eta 2 q.1 q.2) =
        (fun q ↦ (q.2 0 + q.2 2) * (q.2 1)⁻¹ * Real.exp (-(p.mu + p.nu) * q.1)) := by
      funext q
      simp [genX3, div_eq_mul_inv]
    rw [hfun]
    exact ((h0.add h2).mul (h1.inv hu1)).mul hexp
  · omega

private lemma totalDeriv_genX1_xi (t : ℝ) (u du : Fin 3 → ℝ) :
    totalDeriv genX1.xi t u du = 0 := by
  simp [totalDeriv_def, partialT_def, partialU_def, genX1]

private lemma prolong1_genX1 (α : Fin 3) (t : ℝ) (u du : Fin 3 → ℝ) :
    prolong1 genX1 α t u du = 0 := by
  simp [prolong1_def, totalDeriv_def, partialT_def, partialU_def, genX1]

private lemma totalDeriv_genX2_xi (t : ℝ) (u du : Fin 3 → ℝ) :
    totalDeriv genX2.xi t u du = 0 := by
  simp [totalDeriv_def, partialT_def, partialU_def, genX2]

private lemma prolong1_genX2 (α : Fin 3) (t : ℝ) (u du : Fin 3 → ℝ) :
    prolong1 genX2 α t u du = du α := by
  have hpU : ∀ γ β : Fin 3, partialU (genX2.eta γ) β t u = if β = γ then 1 else 0 := by
    intro γ β
    rw [partialU_def]
    by_cases hβγ : β = γ
    · subst hβγ
      have hfun : (fun r ↦ genX2.eta β t (Function.update u β r)) = fun r ↦ r := by
        funext r; simp [genX2]
      rw [hfun]
      simp
    · have hfun : (fun r ↦ genX2.eta γ t (Function.update u β r)) = fun _ ↦ u γ := by
        funext r; simp [genX2, Function.update_of_ne (Ne.symm hβγ)]
      rw [hfun, deriv_const, ite_eq_right]
      intro h
      exact absurd h hβγ
  rw [prolong1_def, totalDeriv_genX2_xi, mul_zero, sub_zero, totalDeriv_def, Fin.sum_univ_three]
  rcases α with ⟨_ | _ | _ | n, hn⟩
  · change partialT (genX2.eta 0) t u +
      (du 0 * partialU (genX2.eta 0) 0 t u + du 1 * partialU (genX2.eta 0) 1 t u +
        du 2 * partialU (genX2.eta 0) 2 t u) = du 0
    simp only [hpU]; simp [partialT_def, genX2]
  · change partialT (genX2.eta 1) t u +
      (du 0 * partialU (genX2.eta 1) 0 t u + du 1 * partialU (genX2.eta 1) 1 t u +
        du 2 * partialU (genX2.eta 1) 2 t u) = du 1
    simp only [hpU]; simp [partialT_def, genX2]
  · change partialT (genX2.eta 2) t u +
      (du 0 * partialU (genX2.eta 2) 0 t u + du 1 * partialU (genX2.eta 2) 1 t u +
        du 2 * partialU (genX2.eta 2) 2 t u) = du 2
    simp only [hpU]; simp [partialT_def, genX2]
  · omega

private lemma totalDeriv_genX3_xi (p : HIVParameters) (t : ℝ) (u du : Fin 3 → ℝ) :
    totalDeriv (genX3 p).xi t u du = 0 := by
  simp [totalDeriv_def, partialT_def, partialU_def, genX3]

private lemma prolong1_genX3_zero (p : HIVParameters) (t : ℝ) (u du : Fin 3 → ℝ) :
    prolong1 (genX3 p) 0 t u du = 0 := by
  simp [prolong1_def, totalDeriv_def, partialT_def, partialU_def, genX3]

private lemma prolong1_genX3_one (p : HIVParameters) (t : ℝ) (u du : Fin 3 → ℝ) :
    prolong1 (genX3 p) 1 t u du = -(p.mu + p.nu) * Real.exp (-(p.mu + p.nu) * t) := by
  rw [prolong1_def, totalDeriv_genX3_xi, mul_zero, sub_zero, totalDeriv_def]
  have hpT : partialT ((genX3 p).eta 1) t u = -(p.mu + p.nu) * Real.exp (-(p.mu + p.nu) * t) := by
    rw [partialT_def]
    have hfun : (fun s ↦ (genX3 p).eta 1 s u) = fun s ↦ Real.exp (-(p.mu + p.nu) * s) := rfl
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-(p.mu + p.nu) * s))
        (Real.exp (-(p.mu + p.nu) * t) * (-(p.mu + p.nu) * 1)) t :=
      (((hasDerivAt_id t).const_mul (-(p.mu + p.nu))).exp)
    rw [hd.deriv]
    ring
  have hpU : ∀ β : Fin 3, partialU ((genX3 p).eta 1) β t u = 0 := by
    intro β
    simp [partialU_def, genX3]
  simp [hpT, hpU]

private lemma partialT_genX3_eta2 (p : HIVParameters) (t : ℝ) (u : Fin 3 → ℝ) :
    partialT ((genX3 p).eta 2) t u =
      -(p.mu + p.nu) * ((u 0 + u 2) / u 1) * Real.exp (-(p.mu + p.nu) * t) := by
  rw [partialT_def]
  have hfun : (fun s ↦ (genX3 p).eta 2 s u) =
      fun s ↦ ((u 0 + u 2) / u 1) * Real.exp (-(p.mu + p.nu) * s) := rfl
  rw [hfun]
  have hd : HasDerivAt (fun s : ℝ ↦ ((u 0 + u 2) / u 1) * Real.exp (-(p.mu + p.nu) * s))
      (((u 0 + u 2) / u 1) * (Real.exp (-(p.mu + p.nu) * t) * (-(p.mu + p.nu) * 1))) t :=
    (((hasDerivAt_id t).const_mul (-(p.mu + p.nu))).exp).const_mul _
  rw [hd.deriv]
  ring

private lemma partialU_genX3_eta2_zero (p : HIVParameters) (t : ℝ) (u : Fin 3 → ℝ) :
    partialU ((genX3 p).eta 2) 0 t u = (1 / u 1) * Real.exp (-(p.mu + p.nu) * t) := by
  rw [partialU_def]
  have hfun : (fun r ↦ (genX3 p).eta 2 t (Function.update u 0 r)) =
      fun r ↦ ((r + u 2) / u 1) * Real.exp (-(p.mu + p.nu) * t) := by
    funext r
    simp [genX3]
  rw [hfun]
  have hd : HasDerivAt (fun r : ℝ ↦ ((r + u 2) / u 1) * Real.exp (-(p.mu + p.nu) * t))
      (((1 / u 1)) * Real.exp (-(p.mu + p.nu) * t)) (u 0) :=
    (((hasDerivAt_id (u 0)).add_const (u 2)).div_const (u 1)).mul_const _
  exact hd.deriv

private lemma partialU_genX3_eta2_one (p : HIVParameters) (t : ℝ) (u : Fin 3 → ℝ) (hu1 : u 1 ≠ 0) :
    partialU ((genX3 p).eta 2) 1 t u =
      -((u 0 + u 2) / (u 1) ^ 2) * Real.exp (-(p.mu + p.nu) * t) := by
  rw [partialU_def]
  have hfun : (fun r ↦ (genX3 p).eta 2 t (Function.update u 1 r)) =
      fun r ↦ ((u 0 + u 2) * r⁻¹) * Real.exp (-(p.mu + p.nu) * t) := by
    funext r
    simp [genX3, div_eq_mul_inv]
  rw [hfun]
  have hd : HasDerivAt (fun r : ℝ ↦ ((u 0 + u 2) * r⁻¹) * Real.exp (-(p.mu + p.nu) * t))
      (((u 0 + u 2) * -(u 1 ^ 2)⁻¹) * Real.exp (-(p.mu + p.nu) * t)) (u 1) :=
    (((hasDerivAt_inv hu1).const_mul (u 0 + u 2)).mul_const _)
  rw [hd.deriv]
  ring

private lemma partialU_genX3_eta2_two (p : HIVParameters) (t : ℝ) (u : Fin 3 → ℝ) :
    partialU ((genX3 p).eta 2) 2 t u = (1 / u 1) * Real.exp (-(p.mu + p.nu) * t) := by
  rw [partialU_def]
  have hfun : (fun r ↦ (genX3 p).eta 2 t (Function.update u 2 r)) =
      fun r ↦ ((u 0 + r) / u 1) * Real.exp (-(p.mu + p.nu) * t) := by
    funext r
    simp [genX3]
  rw [hfun]
  have hd : HasDerivAt (fun r : ℝ ↦ ((u 0 + r) / u 1) * Real.exp (-(p.mu + p.nu) * t))
      (((1 / u 1)) * Real.exp (-(p.mu + p.nu) * t)) (u 2) :=
    (((hasDerivAt_id (u 2)).const_add (u 0)).div_const (u 1)).mul_const _
  exact hd.deriv

private lemma prolong1_genX3_two (p : HIVParameters) (t : ℝ) (u du : Fin 3 → ℝ) (hu1 : u 1 ≠ 0) :
    prolong1 (genX3 p) 2 t u du =
      Real.exp (-(p.mu + p.nu) * t) *
        (-(p.mu + p.nu) * ((u 0 + u 2) / u 1) + (du 0 + du 2) / u 1 -
          ((u 0 + u 2) / (u 1) ^ 2) * du 1) := by
  rw [prolong1_def, totalDeriv_genX3_xi, mul_zero, sub_zero, totalDeriv_def, Fin.sum_univ_three,
    partialT_genX3_eta2, partialU_genX3_eta2_zero, partialU_genX3_eta2_one p t u hu1,
    partialU_genX3_eta2_two]
  ring

/-- Off-shell multiplier matrix $\lambda_\alpha^\beta = 0$ for $X_1$. -/
@[expose]
def lamX1 : Fin 3 → Fin 3 → ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ :=
  fun _ _ _ _ _ ↦ 0

/-- Off-shell multiplier matrix $\lambda_\alpha^\beta = \delta_\alpha^\beta$ for $X_2$. -/
@[expose]
def lamX2 : Fin 3 → Fin 3 → ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ :=
  fun α β _ _ _ ↦ if α = β then 1 else 0

/-- Off-shell multiplier matrix $\lambda_\alpha^\beta$ for $X_3$. -/
@[expose]
noncomputable def lamX3 (p : HIVParameters) :
    Fin 3 → Fin 3 → ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ
  | 2, 0, t, u, _ => Real.exp (-(p.mu + p.nu) * t) / u 1
  | 2, 1, t, u, _ => -(Real.exp (-(p.mu + p.nu) * t) * (u 0 + u 2) / (u 1) ^ 2)
  | 2, 2, t, u, _ => Real.exp (-(p.mu + p.nu) * t) / u 1
  | _, _, _, _, _ => 0

private lemma partialT1_hivODE_zero (p : HIVParameters) (β : Fin 3) (t : ℝ) (u du : Fin 3 → ℝ) :
    partialT1 ((hivODE p).residual β) t u du = 0 := by
  rw [partialT1_def]
  have hfun : (fun s ↦ (hivODE p).residual β s u du) = fun _ ↦ du β - hivRhs p β t u := by
    funext s
    rcases β with ⟨_ | _ | _ | n, hn⟩ <;> simp [hivODE, hivRhs]; omega
  rw [hfun, deriv_const]

/-- Off-shell multiplier identity
$X_1^{(1)}(F_\alpha) = \sum_\beta (\lambda_1)_\alpha^\beta F_\beta$ (Equation (3.13)). -/
theorem hivODE_hasMultiplierMatrix_genX1 (p : HIVParameters) :
    HasMultiplierMatrix (hivODE p) genX1 lamX1 Set.univ := by
  intro q _ α
  simp [prolongAction1_def, partialT1_hivODE_zero, prolong1_def, totalDeriv_def, partialT_def,
    partialU_def, lamX1, genX1]

/-- Off-shell multiplier identity
$X_2^{(1)}(F_\alpha) = \sum_\beta (\lambda_2)_\alpha^\beta F_\beta$ (Equation (3.13)). -/
theorem hivODE_hasMultiplierMatrix_genX2 (p : HIVParameters) :
    HasMultiplierMatrix (hivODE p) genX2 lamX2
      {q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) | totalPop q.2.1 ≠ 0} := by
  intro q hS α
  change totalPop q.2.1 ≠ 0 at hS
  rcases α with ⟨_ | _ | _ | n, hn⟩
  · change prolongAction1 genX2 ((hivODE p).residual 0) q.1 q.2.1 q.2.2 =
      ∑ β : Fin 3, lamX2 0 β q.1 q.2.1 q.2.2 * (hivODE p).residual β q.1 q.2.1 q.2.2
    rw [prolongAction1_def]
    simp_rw [prolong1_genX2]
    simp only [partialT1_hivODE_zero, partialU1_hivODE_eq, partialDU_hivODE_eq, lamX2, genX2,
      Fin.sum_univ_three]
    rw [partialU_hivRhs_0_0 p q.1 q.2.1 hS, partialU_hivRhs_0_1 p q.1 q.2.1 hS,
      partialU_hivRhs_0_2 p q.1 q.2.1 hS, hivODE_residual_zero]
    simp only [↓reduceIte, zero_ne_one, Fin.reduceEq, hivF1, infectionTerm_def]
    rw [totalPop_def] at hS ⊢
    field_simp
    ring
  · change prolongAction1 genX2 ((hivODE p).residual 1) q.1 q.2.1 q.2.2 =
      ∑ β : Fin 3, lamX2 1 β q.1 q.2.1 q.2.2 * (hivODE p).residual β q.1 q.2.1 q.2.2
    rw [prolongAction1_def]
    simp_rw [prolong1_genX2]
    simp only [partialT1_hivODE_zero, partialU1_hivODE_eq, partialDU_hivODE_eq, lamX2, genX2,
      Fin.sum_univ_three]
    rw [partialU_hivRhs_1_0 p q.1 q.2.1 hS, partialU_hivRhs_1_1 p q.1 q.2.1 hS,
      partialU_hivRhs_1_2 p q.1 q.2.1 hS, hivODE_residual_one]
    simp only [↓reduceIte, one_ne_zero, Fin.reduceEq, hivF2, infectionTerm_def]
    rw [totalPop_def] at hS ⊢
    field_simp
    ring
  · change prolongAction1 genX2 ((hivODE p).residual 2) q.1 q.2.1 q.2.2 =
      ∑ β : Fin 3, lamX2 2 β q.1 q.2.1 q.2.2 * (hivODE p).residual β q.1 q.2.1 q.2.2
    rw [prolongAction1_def]
    simp_rw [prolong1_genX2]
    simp only [partialT1_hivODE_zero, partialU1_hivODE_eq, partialDU_hivODE_eq, lamX2, genX2,
      Fin.sum_univ_three]
    rw [partialU_hivRhs_2_0, partialU_hivRhs_2_1, partialU_hivRhs_2_2, hivODE_residual_two]
    simp only [↓reduceIte, Fin.reduceEq, hivF3]
    ring
  · omega

/-- Off-shell multiplier identity
$X_3^{(1)}(F_\alpha) = \sum_\beta (\lambda_3)_\alpha^\beta F_\beta$ (Equation (3.13)). -/
theorem hivODE_hasMultiplierMatrix_genX3 (p : HIVParameters) :
    HasMultiplierMatrix (hivODE p) (genX3 p) (lamX3 p)
      {q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) | totalPop q.2.1 ≠ 0 ∧ q.2.1 1 ≠ 0} := by
  rintro q ⟨hS, hu1⟩ α
  rcases α with ⟨_ | _ | _ | n, hn⟩
  · change prolongAction1 (genX3 p) ((hivODE p).residual 0) q.1 q.2.1 q.2.2 =
      ∑ β : Fin 3, lamX3 p 0 β q.1 q.2.1 q.2.2 * (hivODE p).residual β q.1 q.2.1 q.2.2
    simp only [prolongAction1_def, partialT1_hivODE_zero, partialU1_hivODE_eq, partialDU_hivODE_eq,
      Fin.sum_univ_three]
    rw [partialU_hivRhs_0_0 p q.1 q.2.1 hS, partialU_hivRhs_0_1 p q.1 q.2.1 hS,
      partialU_hivRhs_0_2 p q.1 q.2.1 hS, prolong1_genX3_zero]
    simp only [genX3, lamX3, ↓reduceIte, zero_ne_one, Fin.reduceEq]
    field_simp
    ring
  · change prolongAction1 (genX3 p) ((hivODE p).residual 1) q.1 q.2.1 q.2.2 =
      ∑ β : Fin 3, lamX3 p 1 β q.1 q.2.1 q.2.2 * (hivODE p).residual β q.1 q.2.1 q.2.2
    simp only [prolongAction1_def, partialT1_hivODE_zero, partialU1_hivODE_eq, partialDU_hivODE_eq,
      Fin.sum_univ_three]
    rw [partialU_hivRhs_1_0 p q.1 q.2.1 hS, partialU_hivRhs_1_1 p q.1 q.2.1 hS,
      partialU_hivRhs_1_2 p q.1 q.2.1 hS, prolong1_genX3_one]
    simp only [genX3, lamX3, ↓reduceIte, one_ne_zero, Fin.reduceEq]
    field_simp
    ring
  · change prolongAction1 (genX3 p) ((hivODE p).residual 2) q.1 q.2.1 q.2.2 =
      ∑ β : Fin 3, lamX3 p 2 β q.1 q.2.1 q.2.2 * (hivODE p).residual β q.1 q.2.1 q.2.2
    simp only [prolongAction1_def, partialT1_hivODE_zero, partialU1_hivODE_eq, partialDU_hivODE_eq,
      Fin.sum_univ_three]
    rw [partialU_hivRhs_2_0, partialU_hivRhs_2_1, partialU_hivRhs_2_2,
      prolong1_genX3_two p q.1 q.2.1 q.2.2 hu1, hivODE_residual_zero, hivODE_residual_one,
      hivODE_residual_two]
    simp only [genX3, lamX3, ↓reduceIte, Fin.reduceEq, hivF1, hivF2, hivF3, infectionTerm_def]
    rw [totalPop_def] at hS ⊢
    field_simp
    ring
  · omega

/-- $X_1 = \partial_t$ is an infinitesimal Lie point symmetry of `hivODE` (Equation (4.4)). -/
theorem genX1_isPointSymmetryOn (p : HIVParameters) :
    IsPointSymmetryOn (hivODE p) genX1 Set.univ :=
  (hivODE_hasMultiplierMatrix_genX1 p).isPointSymmetryOn

/-- $X_2 = \sum_\alpha u^\alpha\partial_{u^\alpha}$ is an infinitesimal Lie point symmetry of
`hivODE` (Equation (4.4)). -/
theorem genX2_isPointSymmetryOn (p : HIVParameters) :
    IsPointSymmetryOn (hivODE p) genX2
      {q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) | totalPop q.2.1 ≠ 0} :=
  (hivODE_hasMultiplierMatrix_genX2 p).isPointSymmetryOn

/-- $X_3$ is an infinitesimal Lie point symmetry of `hivODE` (Equation (4.4)). -/
theorem genX3_isPointSymmetryOn (p : HIVParameters) :
    IsPointSymmetryOn (hivODE p) (genX3 p)
      {q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) | totalPop q.2.1 ≠ 0 ∧ q.2.1 1 ≠ 0} :=
  (hivODE_hasMultiplierMatrix_genX3 p).isPointSymmetryOn

/-- Lie bracket $[X_1, X_2] = 0$ in $L_3$. -/
theorem lieBracket_genX1_genX2 (t : ℝ) (u : Fin 3 → ℝ) :
    (PointGenerator.lieBracket genX1 genX2).xi t u = 0 ∧
      ∀ α, (PointGenerator.lieBracket genX1 genX2).eta α t u = 0 := by
  refine ⟨?_, fun α ↦ ?_⟩
  · simp [PointGenerator.lieBracket, partialT_def, partialU_def, genX1, genX2]
  · simp [PointGenerator.lieBracket, partialT_def, partialU_def, genX1, genX2]

/-- Lie bracket $[X_1, X_3] = -(\mu + \nu) X_3$ in $L_3$. -/
theorem lieBracket_genX1_genX3 (p : HIVParameters) (t : ℝ) (u : Fin 3 → ℝ) :
    (PointGenerator.lieBracket genX1 (genX3 p)).xi t u = -(p.mu + p.nu) * (genX3 p).xi t u ∧
      ∀ α, (PointGenerator.lieBracket genX1 (genX3 p)).eta α t u =
        -(p.mu + p.nu) * (genX3 p).eta α t u := by
  refine ⟨?_, fun α ↦ ?_⟩
  · simp [PointGenerator.lieBracket, partialT_def, partialU_def, genX1, genX3]
  · rcases α with ⟨_ | _ | _ | n, hn⟩
    · change (PointGenerator.lieBracket genX1 (genX3 p)).eta 0 t u =
        -(p.mu + p.nu) * (genX3 p).eta 0 t u
      simp [PointGenerator.lieBracket, partialT_def, partialU_def, genX1, genX3]
    · change (PointGenerator.lieBracket genX1 (genX3 p)).eta 1 t u =
        -(p.mu + p.nu) * (genX3 p).eta 1 t u
      simp only [PointGenerator.lieBracket, Fin.sum_univ_three, genX1, one_mul, zero_mul, add_zero]
      have hpT : partialT (fun _ _ ↦ (0 : ℝ)) t u = 0 := by simp [partialT_def]
      have hpU : ∀ β, partialU (fun _ _ ↦ (0 : ℝ)) β t u = 0 := fun β ↦ by simp [partialU_def]
      rw [hpT, hpU 0, hpU 1, hpU 2]
      simp only [mul_zero, add_zero, sub_zero]
      rw [partialT_def]
      have hfun : (fun s ↦ (genX3 p).eta 1 s u) = fun s ↦ Real.exp (-(p.mu + p.nu) * s) := rfl
      rw [hfun]
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-(p.mu + p.nu) * s))
          (Real.exp (-(p.mu + p.nu) * t) * (-(p.mu + p.nu) * 1)) t :=
        (((hasDerivAt_id t).const_mul (-(p.mu + p.nu))).exp)
      rw [hd.deriv]
      simp [genX3]
      ring
    · change (PointGenerator.lieBracket genX1 (genX3 p)).eta 2 t u =
        -(p.mu + p.nu) * (genX3 p).eta 2 t u
      simp only [PointGenerator.lieBracket, Fin.sum_univ_three, genX1, one_mul, zero_mul, add_zero]
      have hpT : partialT (fun _ _ ↦ (0 : ℝ)) t u = 0 := by simp [partialT_def]
      have hpU : ∀ β, partialU (fun _ _ ↦ (0 : ℝ)) β t u = 0 := fun β ↦ by simp [partialU_def]
      rw [hpT, hpU 0, hpU 1, hpU 2]
      simp only [mul_zero, add_zero, sub_zero]
      rw [partialT_genX3_eta2]
      simp [genX3]
      ring
    · omega

/-- Lie bracket $[X_2, X_3] = -X_3$ in $L_3$. -/
theorem lieBracket_genX2_genX3 (p : HIVParameters) (t : ℝ) (u : Fin 3 → ℝ) (hu1 : u 1 ≠ 0) :
    (PointGenerator.lieBracket genX2 (genX3 p)).xi t u = -((genX3 p).xi t u) ∧
      ∀ α, (PointGenerator.lieBracket genX2 (genX3 p)).eta α t u = -((genX3 p).eta α t u) := by
  refine ⟨?_, fun α ↦ ?_⟩
  · simp [PointGenerator.lieBracket, partialT_def, partialU_def, genX2, genX3]
  · have hpU2 : ∀ γ β : Fin 3, partialU (genX2.eta γ) β t u = if β = γ then 1 else 0 := by
      intro γ β
      rw [partialU_def]
      by_cases hβγ : β = γ
      · subst hβγ
        have hfun : (fun r ↦ genX2.eta β t (Function.update u β r)) = fun r ↦ r := by
          funext r; simp [genX2]
        rw [hfun]; simp
      · have hfun : (fun r ↦ genX2.eta γ t (Function.update u β r)) = fun _ ↦ u γ := by
          funext r; simp [genX2, Function.update_of_ne (Ne.symm hβγ)]
        rw [hfun, deriv_const, ite_eq_right]
        intro h; exact absurd h hβγ
    rcases α with ⟨_ | _ | _ | n, hn⟩
    · change (PointGenerator.lieBracket genX2 (genX3 p)).eta 0 t u = -((genX3 p).eta 0 t u)
      simp only [PointGenerator.lieBracket, Fin.sum_univ_three, hpU2]
      simp [partialT_def, partialU_def, genX2, genX3]
    · change (PointGenerator.lieBracket genX2 (genX3 p)).eta 1 t u = -((genX3 p).eta 1 t u)
      simp only [PointGenerator.lieBracket, Fin.sum_univ_three, hpU2]
      simp [partialT_def, partialU_def, genX2, genX3]
    · change (PointGenerator.lieBracket genX2 (genX3 p)).eta 2 t u = -((genX3 p).eta 2 t u)
      simp only [PointGenerator.lieBracket, Fin.sum_univ_three, hpU2]
      rw [partialU_genX3_eta2_zero, partialU_genX3_eta2_one p t u hu1, partialU_genX3_eta2_two]
      simp only [partialT_def, genX2, genX3, ↓reduceIte, Fin.reduceEq, zero_mul, mul_zero,
        add_zero, zero_add]
      field_simp
      ring
    · omega

end LieSymmetryAlgebra

section ExtendedGeneratorsAndConservationLaws

/-- Extended symmetry generator $Y_1 = X_1 = \partial_t$ (Equation (4.17), line 359). -/
@[expose]
def extGenY1 : AdjointGenerator (Fin 3) where
  toPointGenerator := genX1
  etaStar _ _ _ _ := 0

/-- Extended symmetry generator $Y_2 = X_2 - v^1\partial_{v^1} - v^2\partial_{v^2} -
v^3\partial_{v^3}$ (Equation (4.18), line 363). -/
@[expose]
def extGenY2 : AdjointGenerator (Fin 3) where
  toPointGenerator := genX2
  etaStar α _ _ v := -v α

/-- Extended symmetry generator $Y_3$ (Equation (4.19), line 364, with corrected factor $v^3$ in
place of $c$). -/
@[expose]
noncomputable def extGenY3 (p : HIVParameters) : AdjointGenerator (Fin 3) where
  toPointGenerator := genX3 p
  etaStar
    | 0, t, u, v => -Real.exp (-(p.mu + p.nu) * t) * (v 2 / u 1)
    | 1, t, u, v => Real.exp (-(p.mu + p.nu) * t) * (v 2 * (u 0 + u 2) / (u 1) ^ 2)
    | 2, t, u, v => -Real.exp (-(p.mu + p.nu) * t) * (v 2 / u 1)

/-- Ibragimov adjoint prolongation of `genX1` equals `extGenY1`. -/
theorem adjointProlong_genX1_eq (du : Fin 3 → ℝ) :
    adjointProlong genX1 lamX1 du = extGenY1 := by
  simp only [adjointProlong, extGenY1, AdjointGenerator.mk.injEq]
  refine ⟨trivial, ?_⟩
  funext α t u v
  simp [lamX1, totalDeriv_genX1_xi]

/-- Ibragimov adjoint prolongation of `genX2` equals `extGenY2`. -/
theorem adjointProlong_genX2_eq (du : Fin 3 → ℝ) :
    adjointProlong genX2 lamX2 du = extGenY2 := by
  simp only [adjointProlong, extGenY2, AdjointGenerator.mk.injEq]
  refine ⟨trivial, ?_⟩
  funext α t u v
  simp only [lamX2, totalDeriv_genX2_xi, mul_zero, add_zero, Fin.sum_univ_three]
  rcases α with ⟨_ | _ | _ | n, hn⟩ <;> simp; omega

/-- Ibragimov adjoint prolongation of `genX3 p` equals `extGenY3 p`. -/
theorem adjointProlong_genX3_eq (p : HIVParameters) (du : Fin 3 → ℝ) :
    adjointProlong (genX3 p) (lamX3 p) du = extGenY3 p := by
  simp only [adjointProlong, extGenY3, AdjointGenerator.mk.injEq]
  refine ⟨trivial, ?_⟩
  funext α t u v
  rcases α with ⟨_ | _ | _ | n, hn⟩
  · change -(∑ β : Fin 3, lamX3 p β 0 t u du * v β + v 0 * totalDeriv (genX3 p).xi t u du) =
      -Real.exp (-(p.mu + p.nu) * t) * (v 2 / u 1)
    simp [lamX3, totalDeriv_genX3_xi, Fin.sum_univ_three]; ring
  · change -(∑ β : Fin 3, lamX3 p β 1 t u du * v β + v 1 * totalDeriv (genX3 p).xi t u du) =
      Real.exp (-(p.mu + p.nu) * t) * (v 2 * (u 0 + u 2) / (u 1) ^ 2)
    simp [lamX3, totalDeriv_genX3_xi, Fin.sum_univ_three]; ring
  · change -(∑ β : Fin 3, lamX3 p β 2 t u du * v β + v 2 * totalDeriv (genX3 p).xi t u du) =
      -Real.exp (-(p.mu + p.nu) * t) * (v 2 / u 1)
    simp [lamX3, totalDeriv_genX3_xi, Fin.sum_univ_three]; ring
  · omega

/-- Off-shell variational invariance $Y_1^{(1)}(L) + L D_t(\xi_1) = 0$. -/
theorem extGenY1_variational_invariance (p : HIVParameters) (t : ℝ) (u v du : Fin 3 → ℝ) :
    extendedLagrangianAction (hivODE p) extGenY1 t u v du +
      hivLagrangian p t u v du * totalDeriv extGenY1.xi t u du = 0 := by
  rw [← adjointProlong_genX1_eq du]
  exact ibragimov_variational_invariance (hivODE p) genX1 lamX1 t u v du
    (fun α ↦ hivODE_hasMultiplierMatrix_genX1 p (t, u, du) trivial α)

/-- Off-shell variational invariance $Y_2^{(1)}(L) + L D_t(\xi_2) = 0$. -/
theorem extGenY2_variational_invariance (p : HIVParameters) (t : ℝ) (u v du : Fin 3 → ℝ)
    (hS : totalPop u ≠ 0) :
    extendedLagrangianAction (hivODE p) extGenY2 t u v du +
      hivLagrangian p t u v du * totalDeriv extGenY2.xi t u du = 0 := by
  rw [← adjointProlong_genX2_eq du]
  exact ibragimov_variational_invariance (hivODE p) genX2 lamX2 t u v du
    (fun α ↦ hivODE_hasMultiplierMatrix_genX2 p (t, u, du) hS α)

/-- Off-shell variational invariance $Y_3^{(1)}(L) + L D_t(\xi_3) = 0$. -/
theorem extGenY3_variational_invariance (p : HIVParameters) (t : ℝ) (u v du : Fin 3 → ℝ)
    (hS : totalPop u ≠ 0) (hu1 : u 1 ≠ 0) :
    extendedLagrangianAction (hivODE p) (extGenY3 p) t u v du +
      hivLagrangian p t u v du * totalDeriv (extGenY3 p).xi t u du = 0 := by
  rw [← adjointProlong_genX3_eq p du]
  exact ibragimov_variational_invariance (hivODE p) (genX3 p) (lamX3 p) t u v du
    (fun α ↦ hivODE_hasMultiplierMatrix_genX3 p (t, u, du) ⟨hS, hu1⟩ α)

/-- First conserved quantity $C_1$ corresponding to $Y_1$ (Equation (4.22), line 381). -/
@[expose]
noncomputable def conservedC1 (p : HIVParameters) (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * u 1 * p.beta * p.delta * (v 0 - v 1) / totalPop u +
    v 0 * u 0 * p.mu + v 1 * u 1 * (p.mu + p.nu) + v 2 * (u 2 * p.alpha - u 1 * p.nu)

/-- Second conserved quantity $C_2 = v^1 u^1 + v^2 u^2 + v^3 u^3$ corresponding to $Y_2$
(Equation (4.22), line 382). -/
@[expose]
def conservedC2 (u v : Fin 3 → ℝ) : ℝ :=
  v 0 * u 0 + v 1 * u 1 + v 2 * u 2

/-- Third conserved quantity $C_3 = e^{-(\mu+\nu)t}\left(v^2 + \frac{v^3(u^1 + u^3)}{u^2}\right)$
corresponding to $Y_3$ (Equation (4.22), line 383, with corrected denominator $u^2$). -/
@[expose]
noncomputable def conservedC3 (p : HIVParameters) (t : ℝ) (u v : Fin 3 → ℝ) : ℝ :=
  Real.exp (-(p.mu + p.nu) * t) * (v 1 + v 2 * (u 0 + u 2) / u 1)

/-- Off-shell equality between `conservedC1` and `ibragimovConserved` for `genX1`. -/
theorem conservedC1_eq_ibragimovConserved (p : HIVParameters) (t : ℝ) (u v du : Fin 3 → ℝ) :
    conservedC1 p u v = ibragimovConserved (hivODE p) genX1 t u v du := by
  simp only [ibragimovConserved, formalLagrangian, partialDU_hivODE_eq, genX1, Fin.sum_univ_three,
    hivODE_residual_zero, hivODE_residual_one, hivODE_residual_two, hivF1, hivF2, hivF3,
    conservedC1, infectionTerm_def, HIVParameters.delta, HIVParameters.alpha]
  simp only [↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq, mul_one, mul_zero, add_zero,
    zero_add, zero_sub]
  ring

/-- Off-shell equality between `conservedC2` and `ibragimovConserved` for `genX2`. -/
theorem conservedC2_eq_ibragimovConserved (p : HIVParameters) (t : ℝ) (u v du : Fin 3 → ℝ) :
    conservedC2 u v = ibragimovConserved (hivODE p) genX2 t u v du := by
  simp only [ibragimovConserved, formalLagrangian, partialDU_hivODE_eq, genX2, Fin.sum_univ_three,
    conservedC2]
  simp only [↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq, mul_one, mul_zero, add_zero,
    zero_add]
  ring

/-- Off-shell equality between `conservedC3` and `ibragimovConserved` for `genX3 p`. -/
theorem conservedC3_eq_ibragimovConserved (p : HIVParameters) (t : ℝ) (u v du : Fin 3 → ℝ) :
    conservedC3 p t u v = ibragimovConserved (hivODE p) (genX3 p) t u v du := by
  simp only [ibragimovConserved, formalLagrangian, partialDU_hivODE_eq, genX3, Fin.sum_univ_three,
    conservedC3]
  simp only [↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq, mul_one, mul_zero, add_zero,
    zero_add]
  ring

/-- Vanishing time derivative $\frac{d}{dt} C_1(u(t), v(t)) = 0$ along any joint primal-adjoint
solution with nonvanishing total population (Equation (4.22), line 381). -/
theorem hasDerivAt_conservedC1_zero (p : HIVParameters) {u du v dv : ℝ → Fin 3 → ℝ} {S : Set ℝ}
    (hsol : IsFirstOrderJointSolutionOn (hivODE p) u du v dv S)
    (hS : ∀ t ∈ S, totalPop (u t) ≠ 0) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ conservedC1 p (u s) (v s)) 0 t := by
  have hfun : (fun s ↦ conservedC1 p (u s) (v s)) =
      fun s ↦ ibragimovConserved (hivODE p) genX1 s (u s) (v s) (du s) := by
    funext s; exact conservedC1_eq_ibragimovConserved p s (u s) (v s) (du s)
  rw [hfun]
  exact ibragimov_hasDerivAt_conserved_zero (hivODE p) (fun _ _ _ _ ↦ rfl) genX1
    (fun s hs β ↦ differentiableAt_hivRhs p β s (u s) (hS s hs))
    (fun s _ ↦ differentiableAt_genX1_xi s (u s))
    (fun s _ α ↦ differentiableAt_genX1_eta α s (u s))
    hsol
    (fun s hs β ↦ genX1_isPointSymmetryOn p (s, u s, du s) trivial
      ((hsol.1 s hs).2) β)
    ht

/-- Constancy of $C_1(u(t), v(t))$ along any convex time interval (Equation (4.22), line 381). -/
theorem conservedC1_const (p : HIVParameters) {u du v dv : ℝ → Fin 3 → ℝ} {S : Set ℝ}
    (hconv : Convex ℝ S) (hsol : IsFirstOrderJointSolutionOn (hivODE p) u du v dv S)
    (hS : ∀ t ∈ S, totalPop (u t) ≠ 0) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) :
    conservedC1 p (u t₁) (v t₁) = conservedC1 p (u t₂) (v t₂) := by
  rw [conservedC1_eq_ibragimovConserved p t₁ _ _ (du t₁),
    conservedC1_eq_ibragimovConserved p t₂ _ _ (du t₂)]
  exact ibragimov_conserved_const (hivODE p) (fun _ _ _ _ ↦ rfl) genX1 hconv
    (fun s hs β ↦ differentiableAt_hivRhs p β s (u s) (hS s hs))
    (fun s _ ↦ differentiableAt_genX1_xi s (u s))
    (fun s _ α ↦ differentiableAt_genX1_eta α s (u s))
    hsol
    (fun s hs β ↦ genX1_isPointSymmetryOn p (s, u s, du s) trivial
      ((hsol.1 s hs).2) β)
    ht₁ ht₂

/-- Vanishing time derivative $\frac{d}{dt} C_2(u(t), v(t)) = 0$ along any joint primal-adjoint
solution with nonvanishing total population (Equation (4.22), line 382). -/
theorem hasDerivAt_conservedC2_zero (p : HIVParameters) {u du v dv : ℝ → Fin 3 → ℝ} {S : Set ℝ}
    (hsol : IsFirstOrderJointSolutionOn (hivODE p) u du v dv S)
    (hS : ∀ t ∈ S, totalPop (u t) ≠ 0) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ conservedC2 (u s) (v s)) 0 t := by
  have hfun : (fun s ↦ conservedC2 (u s) (v s)) =
      fun s ↦ ibragimovConserved (hivODE p) genX2 s (u s) (v s) (du s) := by
    funext s; exact conservedC2_eq_ibragimovConserved p s (u s) (v s) (du s)
  rw [hfun]
  exact ibragimov_hasDerivAt_conserved_zero (hivODE p) (fun _ _ _ _ ↦ rfl) genX2
    (fun s hs β ↦ differentiableAt_hivRhs p β s (u s) (hS s hs))
    (fun s _ ↦ differentiableAt_genX2_xi s (u s))
    (fun s _ α ↦ differentiableAt_genX2_eta α s (u s))
    hsol
    (fun s hs β ↦ genX2_isPointSymmetryOn p (s, u s, du s) (hS s hs)
      ((hsol.1 s hs).2) β)
    ht

/-- Constancy of $C_2(u(t), v(t))$ along any convex time interval (Equation (4.22), line 382). -/
theorem conservedC2_const (p : HIVParameters) {u du v dv : ℝ → Fin 3 → ℝ} {S : Set ℝ}
    (hconv : Convex ℝ S) (hsol : IsFirstOrderJointSolutionOn (hivODE p) u du v dv S)
    (hS : ∀ t ∈ S, totalPop (u t) ≠ 0) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) :
    conservedC2 (u t₁) (v t₁) = conservedC2 (u t₂) (v t₂) := by
  rw [conservedC2_eq_ibragimovConserved p t₁ _ _ (du t₁),
    conservedC2_eq_ibragimovConserved p t₂ _ _ (du t₂)]
  exact ibragimov_conserved_const (hivODE p) (fun _ _ _ _ ↦ rfl) genX2 hconv
    (fun s hs β ↦ differentiableAt_hivRhs p β s (u s) (hS s hs))
    (fun s _ ↦ differentiableAt_genX2_xi s (u s))
    (fun s _ α ↦ differentiableAt_genX2_eta α s (u s))
    hsol
    (fun s hs β ↦ genX2_isPointSymmetryOn p (s, u s, du s) (hS s hs)
      ((hsol.1 s hs).2) β)
    ht₁ ht₂

/-- Vanishing time derivative $\frac{d}{dt} C_3(t, u(t), v(t)) = 0$ along any joint primal-adjoint
solution with $u^1 + u^2 + u^3 \ne 0$ and $u^2 \ne 0$ (Equation (4.22), line 383). -/
theorem hasDerivAt_conservedC3_zero (p : HIVParameters) {u du v dv : ℝ → Fin 3 → ℝ} {S : Set ℝ}
    (hsol : IsFirstOrderJointSolutionOn (hivODE p) u du v dv S)
    (hS : ∀ t ∈ S, totalPop (u t) ≠ 0) (hu1 : ∀ t ∈ S, u t 1 ≠ 0) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ conservedC3 p s (u s) (v s)) 0 t := by
  have hfun : (fun s ↦ conservedC3 p s (u s) (v s)) =
      fun s ↦ ibragimovConserved (hivODE p) (genX3 p) s (u s) (v s) (du s) := by
    funext s; exact conservedC3_eq_ibragimovConserved p s (u s) (v s) (du s)
  rw [hfun]
  exact ibragimov_hasDerivAt_conserved_zero (hivODE p) (fun _ _ _ _ ↦ rfl) (genX3 p)
    (fun s hs β ↦ differentiableAt_hivRhs p β s (u s) (hS s hs))
    (fun s _ ↦ differentiableAt_genX3_xi p s (u s))
    (fun s hs α ↦ differentiableAt_genX3_eta p α s (u s) (hu1 s hs))
    hsol
    (fun s hs β ↦ genX3_isPointSymmetryOn p (s, u s, du s) ⟨hS s hs, hu1 s hs⟩
      ((hsol.1 s hs).2) β)
    ht

/-- Constancy of $C_3(t, u(t), v(t))$ along any convex time interval (Equation (4.22), line 383). -/
theorem conservedC3_const (p : HIVParameters) {u du v dv : ℝ → Fin 3 → ℝ} {S : Set ℝ}
    (hconv : Convex ℝ S) (hsol : IsFirstOrderJointSolutionOn (hivODE p) u du v dv S)
    (hS : ∀ t ∈ S, totalPop (u t) ≠ 0) (hu1 : ∀ t ∈ S, u t 1 ≠ 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) :
    conservedC3 p t₁ (u t₁) (v t₁) = conservedC3 p t₂ (u t₂) (v t₂) := by
  rw [conservedC3_eq_ibragimovConserved p t₁ _ _ (du t₁),
    conservedC3_eq_ibragimovConserved p t₂ _ _ (du t₂)]
  exact ibragimov_conserved_const (hivODE p) (fun _ _ _ _ ↦ rfl) (genX3 p) hconv
    (fun s hs β ↦ differentiableAt_hivRhs p β s (u s) (hS s hs))
    (fun s _ ↦ differentiableAt_genX3_xi p s (u s))
    (fun s hs α ↦ differentiableAt_genX3_eta p α s (u s) (hu1 s hs))
    hsol
    (fun s hs β ↦ genX3_isPointSymmetryOn p (s, u s, du s) ⟨hS s hs, hu1 s hs⟩
      ((hsol.1 s hs).2) β)
    ht₁ ht₂

end ExtendedGeneratorsAndConservationLaws

end Papers.arxiv_1904_02925
