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

public import «Papers».arxiv_1904_02925.HIVSymmetriesAndLaws

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Joint Primal–Adjoint Solution Witness and Typographical Misprint Counterexamples

Explicit non-degenerate joint solution witness for Anderson's HIV/AIDS transmission ODE system
(Equation (1.1)) and its linear adjoint system (Equation (4.3)), together with machine-checked
counterexamples for the three typographical discrepancies in `arXiv:1904.02925v1` (Equations
(4.22), (4.19), and (4.10)).

## Main declarations

* `witnessParams`, `witnessU`, `witnessDU`, `witnessDDU`, `witnessV`, `witnessDV`,
  `hasDerivAt_witnessDU`, `witness_isJointSolutionOn`, `witness_isFirstOrderJointSolutionOn`:
  explicit exponential joint solution on $\mathbb{R}$ with strictly positive compartment
  populations $u^1(t), u^2(t), u^3(t) > 0$ and non-degenerate parameters
  $(\beta, c, \mu, \nu) = (4, 1, 2, 3)$, establishing joint non-vacuity of all conservation law
  theorems (`conservedC1_const`, `conservedC2_const`, `conservedC3_const`).
* `paperPrintedC3`, `paperPrintedC3_not_conserved`: counterexample on `(witnessU, witnessV)`
  showing that printing $(u^1)^2$ in place of $u^2$ in the denominator of the third conservation
  law of Equation (4.22) (line 383) fails to be conserved ($\frac{d}{dt} C_{3,\text{printed}}(0) =
  \frac{27}{4} \ne 0$).
* `paperPrintedY3`, `paperPrintedY3_not_variational_invariant`: counterexample showing that
  printing $c$ in place of $v^3$ in Equation (4.19) (line 364) violates off-shell variational
  invariance $Y^{(1)}(L) + L D_t(\xi) = 0$.
* `paperPrintedLagrangian`, `paperPrintedLagrangian_ne_hivLagrangian`: counterexample showing the
  two sign misprints in Equation (4.10) (lines 335–337) relative to $v^\beta F_\beta$.

## Source correspondence

* Section 4: Equations (4.10), (4.19), and (4.22).

## Formalization notes

* Formalizes the three counterexamples documented in `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1904_02925

section JointSolutionWitness

/-- Non-degenerate epidemiological parameters $(\beta, c, \mu, \nu) = (4, 1, 2, 3)$ with
$\delta = 1$ and $\alpha = \mu + \beta c = 6$. -/
@[expose]
def witnessParams : HIVParameters where
  beta := 4
  c := 1
  mu := 2
  nu := 3

/-- Explicit primal trajectory $u(t) = (2e^{-3t}, e^{-3t}, e^{-3t})$ solving `hivODE witnessParams`
on all of $\mathbb{R}$. -/
@[expose]
noncomputable def witnessU (t : ℝ) : Fin 3 → ℝ
  | 0 => 2 * Real.exp (-3 * t)
  | 1 => Real.exp (-3 * t)
  | 2 => Real.exp (-3 * t)

/-- Time derivative $\dot{u}(t) = (-6e^{-3t}, -3e^{-3t}, -3e^{-3t})$ of `witnessU`. -/
@[expose]
noncomputable def witnessDU (t : ℝ) : Fin 3 → ℝ
  | 0 => -6 * Real.exp (-3 * t)
  | 1 => -3 * Real.exp (-3 * t)
  | 2 => -3 * Real.exp (-3 * t)

/-- Explicit adjoint trajectory $v(t) = (3e^{3t}, -3e^{3t}, e^{3t})$ solving the adjoint system
(Equation (4.3)) along `witnessU`. -/
@[expose]
noncomputable def witnessV (t : ℝ) : Fin 3 → ℝ
  | 0 => 3 * Real.exp (3 * t)
  | 1 => -3 * Real.exp (3 * t)
  | 2 => Real.exp (3 * t)

/-- Time derivative $\dot{v}(t) = (9e^{3t}, -9e^{3t}, 3e^{3t})$ of `witnessV`. -/
@[expose]
noncomputable def witnessDV (t : ℝ) : Fin 3 → ℝ
  | 0 => 9 * Real.exp (3 * t)
  | 1 => -9 * Real.exp (3 * t)
  | 2 => 3 * Real.exp (3 * t)

/-- Total population along `witnessU` is $4e^{-3t} > 0$ for all $t \in \mathbb{R}$. -/
theorem totalPop_witnessU (t : ℝ) : totalPop (witnessU t) = 4 * Real.exp (-3 * t) := by
  simp only [totalPop_def, witnessU]
  ring

/-- Nonvanishing of `totalPop (witnessU t)` for all $t \in \mathbb{R}$. -/
theorem totalPop_witnessU_ne_zero (t : ℝ) : totalPop (witnessU t) ≠ 0 := by
  rw [totalPop_witnessU]
  exact mul_ne_zero (by norm_num) (Real.exp_ne_zero _)

/-- Positivity of the second compartment $u^2(t) = e^{-3t} > 0$ along `witnessU`. -/
theorem witnessU_one_pos (t : ℝ) : 0 < witnessU t 1 := by
  simp only [witnessU]
  exact Real.exp_pos _

/-- Nonvanishing of $u^2(t)$ along `witnessU`. -/
theorem witnessU_one_ne_zero (t : ℝ) : witnessU t 1 ≠ 0 :=
  (witnessU_one_pos t).ne'

/-- Componentwise derivatives of `witnessU` equal `witnessDU`. -/
theorem hasDerivAt_witnessU (t : ℝ) (α : Fin 3) :
    HasDerivAt (fun s ↦ witnessU s α) (witnessDU t α) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-3 * s)) (Real.exp (-3 * t) * (-3 * 1)) t :=
    ((hasDerivAt_id t).const_mul (-3)).exp
  rcases α with ⟨_ | _ | _ | n, hn⟩
  · change HasDerivAt (fun s ↦ 2 * Real.exp (-3 * s)) (-6 * Real.exp (-3 * t)) t
    convert hexp.const_mul 2 using 1
    ring
  · change HasDerivAt (fun s ↦ Real.exp (-3 * s)) (-3 * Real.exp (-3 * t)) t
    convert hexp using 1
    ring
  · change HasDerivAt (fun s ↦ Real.exp (-3 * s)) (-3 * Real.exp (-3 * t)) t
    convert hexp using 1
    ring
  · omega

/-- Second time derivative $\ddot{u}(t) = (18e^{-3t}, 9e^{-3t}, 9e^{-3t})$ of `witnessU`. -/
@[expose]
noncomputable def witnessDDU (t : ℝ) : Fin 3 → ℝ
  | 0 => 18 * Real.exp (-3 * t)
  | 1 => 9 * Real.exp (-3 * t)
  | 2 => 9 * Real.exp (-3 * t)

/-- Componentwise derivatives of `witnessDU` equal `witnessDDU`. -/
theorem hasDerivAt_witnessDU (t : ℝ) (α : Fin 3) :
    HasDerivAt (fun s ↦ witnessDU s α) (witnessDDU t α) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-3 * s)) (Real.exp (-3 * t) * (-3 * 1)) t :=
    ((hasDerivAt_id t).const_mul (-3)).exp
  rcases α with ⟨_ | _ | _ | n, hn⟩
  · change HasDerivAt (fun s ↦ -6 * Real.exp (-3 * s)) (18 * Real.exp (-3 * t)) t
    convert hexp.const_mul (-6) using 1
    ring
  · change HasDerivAt (fun s ↦ -3 * Real.exp (-3 * s)) (9 * Real.exp (-3 * t)) t
    convert hexp.const_mul (-3) using 1
    ring
  · change HasDerivAt (fun s ↦ -3 * Real.exp (-3 * s)) (9 * Real.exp (-3 * t)) t
    convert hexp.const_mul (-3) using 1
    ring
  · omega

/-- Componentwise derivatives of `witnessV` equal `witnessDV`. -/
theorem hasDerivAt_witnessV (t : ℝ) (α : Fin 3) :
    HasDerivAt (fun s ↦ witnessV s α) (witnessDV t α) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (3 * s)) (Real.exp (3 * t) * (3 * 1)) t :=
    ((hasDerivAt_id t).const_mul 3).exp
  rcases α with ⟨_ | _ | _ | n, hn⟩
  · change HasDerivAt (fun s ↦ 3 * Real.exp (3 * s)) (9 * Real.exp (3 * t)) t
    convert hexp.const_mul 3 using 1
    ring
  · change HasDerivAt (fun s ↦ -3 * Real.exp (3 * s)) (-9 * Real.exp (3 * t)) t
    convert hexp.const_mul (-3) using 1
    ring
  · change HasDerivAt (fun s ↦ Real.exp (3 * s)) (3 * Real.exp (3 * t)) t
    convert hexp using 1
    ring
  · omega

/-- `(witnessU, witnessV)` is a global joint solution on $\mathbb{R}$ of Anderson's HIV model
(Equation (1.1)) and its linear adjoint system (Equation (4.3)). -/
theorem witness_isJointSolutionOn :
    IsJointSolutionOn (hivODE witnessParams) witnessU witnessDU witnessDDU
      witnessV witnessDV Set.univ := by
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · rw [hivODE_isSolutionAt_iff]
    refine ⟨hasDerivAt_witnessU t, ?_, ?_, ?_⟩
    · simp only [witnessDU, witnessU, witnessParams, infectionTerm_def, totalPop_witnessU]
      have hexp : Real.exp (-3 * t) ≠ 0 := Real.exp_ne_zero _
      field_simp
      ring
    · simp only [witnessDU, witnessU, witnessParams, infectionTerm_def, totalPop_witnessU]
      have hexp : Real.exp (-3 * t) ≠ 0 := Real.exp_ne_zero _
      field_simp
      ring
    · simp only [witnessDU, witnessU, witnessParams]
      ring
  · refine ⟨hasDerivAt_witnessDU t, hasDerivAt_witnessV t, fun α ↦ ?_⟩
    have hS : totalPop (witnessU t) ≠ 0 := totalPop_witnessU_ne_zero t
    have hexp : Real.exp (-3 * t) ≠ 0 := Real.exp_ne_zero _
    rcases α with ⟨_ | _ | _ | n, hn⟩
    · change adjointResidual (hivODE witnessParams) 0 t (witnessU t) (witnessV t)
        (witnessDU t) (witnessDV t) (witnessDDU t) = 0
      rw [hivAdjointResidual_zero_eq witnessParams t (witnessU t) (witnessV t)
        (witnessDU t) (witnessDV t) (witnessDDU t) hS]
      simp only [hivAdjointRhs1, witnessParams, witnessU, witnessV, witnessDV, totalPop_witnessU]
      field_simp
      ring
    · change adjointResidual (hivODE witnessParams) 1 t (witnessU t) (witnessV t)
        (witnessDU t) (witnessDV t) (witnessDDU t) = 0
      rw [hivAdjointResidual_one_eq witnessParams t (witnessU t) (witnessV t)
        (witnessDU t) (witnessDV t) (witnessDDU t) hS]
      simp only [hivAdjointRhs2, witnessParams, witnessU, witnessV, witnessDV, totalPop_witnessU]
      field_simp
      ring
    · change adjointResidual (hivODE witnessParams) 2 t (witnessU t) (witnessV t)
        (witnessDU t) (witnessDV t) (witnessDDU t) = 0
      rw [hivAdjointResidual_two_eq witnessParams t (witnessU t) (witnessV t)
        (witnessDU t) (witnessDV t) (witnessDDU t) hS]
      simp only [hivAdjointRhs3, witnessParams, witnessU, witnessV, witnessDV, totalPop_witnessU]
      field_simp
      ring
    · omega

/-- `(witnessU, witnessV)` is a global $C^1$ first-order joint solution on $\mathbb{R}$ of
Anderson's HIV model and its linear adjoint system, establishing non-vacuity of `conservedC1_const`,
`conservedC2_const`, and `conservedC3_const`. -/
theorem witness_isFirstOrderJointSolutionOn :
    IsFirstOrderJointSolutionOn (hivODE witnessParams) witnessU witnessDU
      witnessV witnessDV Set.univ :=
  witness_isJointSolutionOn.toFirstOrderJointSolutionOn (fun _ _ _ _ ↦ rfl)

/-- Evaluation of the three conserved quantities $C_1, C_2, C_3$ along `(witnessU t, witnessV t)`,
illustrating constancy on $\mathbb{R}$ with non-trivial values $C_1 = 12$ and $C_2 = 4$. -/
theorem witness_conserved_values (t : ℝ) :
    conservedC1 witnessParams (witnessU t) (witnessV t) = 12 ∧
      conservedC2 (witnessU t) (witnessV t) = 4 ∧
      conservedC3 witnessParams t (witnessU t) (witnessV t) = 0 := by
  have hexp1 : Real.exp (-3 * t) ≠ 0 := Real.exp_ne_zero _
  have hexp_prod : Real.exp (3 * t) * Real.exp (-3 * t) = 1 := by
    rw [← Real.exp_add]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp only [conservedC1, witnessParams, witnessU, witnessV, totalPop_witnessU]
    have h1 :
        2 * Real.exp (-3 * t) * Real.exp (-3 * t) * 4 * 1 *
          (3 * Real.exp (3 * t) - -3 * Real.exp (3 * t)) / (4 * Real.exp (-3 * t)) +
        3 * Real.exp (3 * t) * (2 * Real.exp (-3 * t)) * 2 +
        -3 * Real.exp (3 * t) * Real.exp (-3 * t) * (2 + 3) +
        Real.exp (3 * t) * (Real.exp (-3 * t) * (2 + 4 * 1) - Real.exp (-3 * t) * 3) =
        12 * (Real.exp (3 * t) * Real.exp (-3 * t)) := by
      field_simp
      ring
    rw [h1, hexp_prod, mul_one]
  · simp only [conservedC2, witnessU, witnessV]
    calc
      3 * Real.exp (3 * t) * (2 * Real.exp (-3 * t)) +
          -3 * Real.exp (3 * t) * Real.exp (-3 * t) +
          Real.exp (3 * t) * Real.exp (-3 * t)
        = 4 * (Real.exp (3 * t) * Real.exp (-3 * t)) := by ring
      _ = 4 := by rw [hexp_prod]; ring
  · simp only [conservedC3, witnessParams, witnessU, witnessV]
    field_simp
    ring

end JointSolutionWitness

section SourceErrataCounterexamples

/-- Formula printed in Equation (4.22) (line 383 of `arXiv:1904.02925v1`) for the third conserved
quantity, printing denominator $(u^1)^2$ (`(u 0) ^ 2`) in place of $u^2$ (`u 1`). -/
@[expose]
noncomputable def paperPrintedC3 (p : HIVParameters) (t : ℝ) (u v : Fin 3 → ℝ) : ℝ :=
  Real.exp (-(p.mu + p.nu) * t) * (v 1 + v 2 * (u 0 + u 2) / (u 0) ^ 2)

/-- **Note 1 counterexample (Equation (4.22), line 383)**: on the genuine joint primal–adjoint
solution `(witnessU, witnessV)` with strictly positive populations, `paperPrintedC3` has time
derivative $\frac{27}{4} \ne 0$ at $t = 0$, so it is not a conserved quantity. -/
theorem paperPrintedC3_not_conserved :
    ¬ HasDerivAt
      (fun s ↦ paperPrintedC3 witnessParams s (witnessU s) (witnessV s)) 0 0 := by
  have hfun : (fun s ↦ paperPrintedC3 witnessParams s (witnessU s) (witnessV s)) =
      fun s ↦ -3 * Real.exp (-2 * s) + (3 / 4 : ℝ) * Real.exp s := by
    funext s
    simp only [paperPrintedC3, witnessParams, witnessU, witnessV]
    have hexp_neg : Real.exp (-3 * s) ≠ 0 := Real.exp_ne_zero _
    have hinv : (Real.exp (-3 * s))⁻¹ = Real.exp (3 * s) := by
      rw [← Real.exp_neg]
      ring_nf
    have hquot : Real.exp (3 * s) * (2 * Real.exp (-3 * s) + Real.exp (-3 * s)) /
        (2 * Real.exp (-3 * s)) ^ 2 = (3 / 4 : ℝ) * (Real.exp (3 * s) * Real.exp (3 * s)) := by
      calc
        Real.exp (3 * s) * (2 * Real.exp (-3 * s) + Real.exp (-3 * s)) /
            (2 * Real.exp (-3 * s)) ^ 2
          = (3 / 4 : ℝ) * Real.exp (3 * s) * (Real.exp (-3 * s))⁻¹ := by
            field_simp
            ring
        _ = (3 / 4 : ℝ) * (Real.exp (3 * s) * Real.exp (3 * s)) := by
            rw [hinv]
            ring
    have he1 : Real.exp (-(2 + 3) * s) * Real.exp (3 * s) = Real.exp (-2 * s) := by
      rw [← Real.exp_add]
      ring_nf
    have he2 : Real.exp (-(2 + 3) * s) * (Real.exp (3 * s) * Real.exp (3 * s)) = Real.exp s := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    calc
      Real.exp (-(2 + 3) * s) * (-3 * Real.exp (3 * s) +
          Real.exp (3 * s) * (2 * Real.exp (-3 * s) + Real.exp (-3 * s)) /
            (2 * Real.exp (-3 * s)) ^ 2)
        = -3 * (Real.exp (-(2 + 3) * s) * Real.exp (3 * s)) +
            (3 / 4 : ℝ) * (Real.exp (-(2 + 3) * s) * (Real.exp (3 * s) * Real.exp (3 * s))) := by
          rw [hquot]
          ring
      _ = -3 * Real.exp (-2 * s) + (3 / 4 : ℝ) * Real.exp s := by
          rw [he1, he2]
  rw [hfun]
  have hd1 : HasDerivAt (fun s : ℝ ↦ -3 * Real.exp (-2 * s)) (3 * 2) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul (-2)).exp).const_mul (-3)
    simpa [id] using h
  have hd2 : HasDerivAt (fun s : ℝ ↦ (3 / 4 : ℝ) * Real.exp s) (3 / 4 : ℝ) 0 := by
    have h := (Real.hasDerivAt_exp (0 : ℝ)).const_mul (3 / 4 : ℝ)
    simpa using h
  intro hzero
  have heq := (hd1.add hd2).unique hzero
  norm_num at heq

/-- Extended generator $Y_3$ as printed in Equation (4.19) (line 364 of `arXiv:1904.02925v1`),
containing parameter $c$ in place of $v^3$ in the adjoint prolongation coefficients. -/
@[expose]
noncomputable def paperPrintedY3 (p : HIVParameters) : AdjointGenerator (Fin 3) where
  toPointGenerator := genX3 p
  etaStar
    | 0, t, u, _ => -Real.exp (-(p.mu + p.nu) * t) * (p.c / u 1)
    | 1, t, u, _ => Real.exp (-(p.mu + p.nu) * t) * (p.c * (u 0 + u 2) / (u 1) ^ 2)
    | 2, t, u, _ => -Real.exp (-(p.mu + p.nu) * t) * (p.c / u 1)

/-- **Note 2 counterexample (Equation (4.19), line 364)**: at $(t, u, v, \dot{u}) =
(0, (2, 1, 1), (3, -3, 2), (1, 0, 0))$ in the intended domain ($u^1+u^2+u^3 = 4 \ne 0$,
$u^2 = 1 \ne 0$), `paperPrintedY3 witnessParams` fails off-shell variational invariance
$Y^{(1)}(L) + L D_t(\xi) = 0$. -/
theorem paperPrintedY3_not_variational_invariant :
    extendedLagrangianAction (hivODE witnessParams) (paperPrintedY3 witnessParams)
        0 ![2, 1, 1] ![3, -3, 2] ![1, 0, 0] +
      hivLagrangian witnessParams 0 ![2, 1, 1] ![3, -3, 2] ![1, 0, 0] *
        totalDeriv (paperPrintedY3 witnessParams).xi 0 ![2, 1, 1] ![1, 0, 0] ≠ 0 := by
  have htrue := extGenY3_variational_invariance witnessParams 0 ![2, 1, 1] ![3, -3, 2] ![1, 0, 0]
    (by norm_num [totalPop_def]) (by norm_num)
  intro hprinted
  have hdiff :
      (extendedLagrangianAction (hivODE witnessParams) (paperPrintedY3 witnessParams)
          0 ![2, 1, 1] ![3, -3, 2] ![1, 0, 0] +
        hivLagrangian witnessParams 0 ![2, 1, 1] ![3, -3, 2] ![1, 0, 0] *
          totalDeriv (paperPrintedY3 witnessParams).xi 0 ![2, 1, 1] ![1, 0, 0]) -
      (extendedLagrangianAction (hivODE witnessParams) (extGenY3 witnessParams)
          0 ![2, 1, 1] ![3, -3, 2] ![1, 0, 0] +
        hivLagrangian witnessParams 0 ![2, 1, 1] ![3, -3, 2] ![1, 0, 0] *
          totalDeriv (extGenY3 witnessParams).xi 0 ![2, 1, 1] ![1, 0, 0]) = 1 := by
    simp [extendedLagrangianAction, paperPrintedY3, extGenY3, hivODE, hivRhs,
      infectionTerm_def, totalPop_def, totalDeriv_def, partialT_def, partialU_def,
      witnessParams, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    norm_num
  rw [hprinted, htrue] at hdiff
  norm_num at hdiff

/-- Formal Lagrangian as printed in Equation (4.10) (lines 335–337 of `arXiv:1904.02925v1`),
exhibiting the two sign misprints relative to $v^\beta F_\beta$. -/
@[expose]
noncomputable def paperPrintedLagrangian (p : HIVParameters) (_ : ℝ)
    (u v du : Fin 3 → ℝ) : ℝ :=
  v 0 * (du 0 - infectionTerm p u + p.mu * u 0) -
    v 1 * (du 1 - infectionTerm p u + (p.nu + p.mu) * u 1) +
    v 2 * (du 2 - p.nu * u 1 + (p.mu + p.beta * p.c) * u 2)

/-- **Note 3 counterexample (Equation (4.10), lines 335–337)**: `paperPrintedLagrangian` disagrees
with the true formal Lagrangian $L = \sum_{\beta=1}^3 v^\beta F_\beta$ (`hivLagrangian`) on the
intended domain ($u^1 + u^2 + u^3 = 4 \ne 0$). -/
theorem paperPrintedLagrangian_ne_hivLagrangian :
    paperPrintedLagrangian witnessParams 0 ![2, 1, 1] ![1, 1, 0] ![0, 0, 0] ≠
      hivLagrangian witnessParams 0 ![2, 1, 1] ![1, 1, 0] ![0, 0, 0] := by
  simp only [paperPrintedLagrangian, hivLagrangian, formalLagrangian, hivODE, hivRhs,
    infectionTerm_def, totalPop_def, witnessParams, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

end SourceErrataCounterexamples

end Papers.arxiv_1904_02925
