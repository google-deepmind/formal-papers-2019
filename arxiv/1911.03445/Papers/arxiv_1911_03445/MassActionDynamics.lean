module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Santiago Schnell, "The
   Quasi-Steady-State Approximations revisited: Timescales, small parameters, singularities, and
   normal forms in enzyme kinetic", arXiv:1911.03445 (v3), https://arxiv.org/abs/1911.03445, DOI:
   https://doi.org/10.1016/j.mbs.2020.108339. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Analysis.ODE.LyapunovComparison
public import PaperLib.Analysis.ODE.MassAction
public import Papers.arxiv_1911_03445.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Irreversible Michaelis--Menten Mass-Action Dynamics, Conservation Laws, and Invariant Box

Connects the irreversible Michaelis--Menten reaction mechanism (Eq. (1), lines 169, 283–286,
638–640) to the canonical Feinberg--Horn--Jackson reaction network
`ODE.michaelisMentenNetwork` ($k_{-2} = 0$), proving exact conservation laws, reduced $(s, c, p)$
and $(p, c)$ ODE equivalence, global forward well-posedness, forward invariance of the nonnegative
orthant and stoichiometric simplex, and the sharp barrier bound $0 \le c(t) \le \lambda < e_0$ for
standard enzyme-assay initial conditions $(s(0), c(0), p(0)) = (s_0, 0, 0)$ (and any initial state
in $[0, s_0] \times [0, \lambda]$):

1. **Canonical reaction network (`MMParams.network`)**: instantiates
   `ODE.michaelisMentenNetwork P.k₁ P.km₁ P.k₂ 0` on `Fin 4` species $(E, S, C, P)$, verifies
   Feinberg deficiency zero, and bridges the full $4$-species drift to the reduced $3$-species
   system Eqs. (5a)--(5c) via total-enzyme conservation $e + c = e_0$.
2. **Reduced trajectory predicates (`IsMMTrajectory`, `IsStandardAssayTrajectory`,
   `IsPCTrajectory`)**: exact ODE solutions on $[0, \infty)$ for $(s, c, p)$ and $(p, c)$,
   equivalence via $s = s_0 - c - p$ Eqs. (27a)--(27b), nonnegativity
   $s, c, p \ge 0$, monotonicity of $p$, and bounds $s + c + p = s_0$, $0 \le p \le s_0$,
   $s + c \le s_0$.
3. **Global forward existence and uniqueness (`MMParams.existsUnique_standardAssay`)**: instantiates
   `ODE.existsUnique_simplex_sol_on_Icc` on `ODE.massSimplex (Fin 3) P.s₀` over every compact
   horizon $[0, T]$ and glues the unique solutions across $[0, \infty)$.
4. **Sharp complex barrier bound (`IsStandardAssayTrajectory.c_le_lam`)**: proves
   $c(t) \le \lambda = c_0(0)$ for all $t \ge 0$ (line 711 & Appendix A.4 line 1925) via
   exit-time monotonicity, together with the sharp contraction bound $2 c(t) + p(t) \le s_0 +
   \lambda$ (line 1949).

## Main declarations

* `Papers.arxiv_1911_03445.MMParams.network`,
  `Papers.arxiv_1911_03445.MMParams.massActionDrift_network`,
  `Papers.arxiv_1911_03445.MMParams.feinbergDeficiency_network`: canonical
  `ODE.MassActionNetwork` model.
* `Papers.arxiv_1911_03445.IsMMTrajectory`,
  `Papers.arxiv_1911_03445.IsStandardAssayTrajectory`,
  `Papers.arxiv_1911_03445.IsPCTrajectory`: reduced $3$-species and $2$-species trajectory
  predicates and their equivalence.
* `Papers.arxiv_1911_03445.IsStandardAssayTrajectory.s_add_c_add_p`,
  `Papers.arxiv_1911_03445.IsStandardAssayTrajectory.nonneg_and_bounds`,
  `Papers.arxiv_1911_03445.IsStandardAssayTrajectory.c_le_lam`,
  `Papers.arxiv_1911_03445.IsStandardAssayTrajectory.two_mul_c_add_p_le`: conservation, orthant
  invariance, complex upper bound $\lambda$, and $2c + p \le s_0 + \lambda$.
* `Papers.arxiv_1911_03445.MMParams.existsUnique_standardAssay`: global existence and
  uniqueness on $[0, \infty)$ for $(s(0), c(0), p(0)) = (s_0, 0, 0)$.

## Source correspondence

* Staged manuscript: `sm_6-preprint.tex` (`arXiv:1911.03445v3`).
* Section 1 (Eq. (1)), Section 2.1 (Eqs. (5a)–(5c)): `MMParams.network`,
  `IsMMTrajectory`, `isMMTrajectory_of_full_network`.
* Section 2.5 (Eqs. (27a)–(27b), line 711) & Appendix A.4 (lines 1925,
  1949): `IsPCTrajectory`, `IsStandardAssayTrajectory.isPCTrajectory`,
  `IsStandardAssayTrajectory.c_le_lam`, `IsStandardAssayTrajectory.two_mul_c_add_p_le`,
  `MMParams.existsUnique_standardAssay`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1911_03445

open Filter Set Topology
open scoped NNReal

/-! ### 1. Connection to `ODE.michaelisMentenNetwork` ($k_{-2} = 0$) -/

namespace MMParams

variable (P : MMParams)

/-- The canonical 4-species Feinberg--Horn--Jackson mass-action network
`ODE.michaelisMentenNetwork P.k₁ P.km₁ P.k₂ 0` representing the irreversible Michaelis--Menten
mechanism $S + E \xrightleftharpoons[k_{-1}]{k_1} C \xrightarrow{k_2} E + P$ (Eq. (1)). -/
@[expose]
def network : ODE.MassActionNetwork (Fin 4) (Fin 3) (Fin 4) ℝ :=
  ODE.michaelisMentenNetwork P.k₁ P.km₁ P.k₂ 0

theorem network_def : P.network = ODE.michaelisMentenNetwork P.k₁ P.km₁ P.k₂ 0 := rfl

/-- Nonnegativity of all reaction rate constants in `P.network`. -/
theorem hasNonnegRates_network : P.network.HasNonnegRates := by
  intro j
  fin_cases j
  · exact P.k₁_pos.le
  · exact P.km₁_nonneg
  · exact P.k₂_pos.le
  · exact le_rfl

/-- Feinberg deficiency zero ($\delta = 3 - 1 - 2 = 0$) of the Michaelis--Menten network. -/
theorem feinbergDeficiency_network : P.network.feinbergDeficiency = 0 :=
  ODE.feinbergDeficiency_michaelisMentenNetwork P.k₁ P.km₁ P.k₂ 0

/-- Explicit 4-species mass-action drift for `P.network` (`0: E, 1: S, 2: C, 3: P`). -/
theorem massActionDrift_network (x : Fin 4 → ℝ) :
    P.network.massActionDrift x =
      ![(P.km₁ + P.k₂) * x 2 - P.k₁ * x 0 * x 1,
        -P.k₁ * x 0 * x 1 + P.km₁ * x 2,
        P.k₁ * x 0 * x 1 - (P.km₁ + P.k₂) * x 2,
        P.k₂ * x 2] := by
  rw [network_def, ODE.massActionDrift_michaelisMentenNetwork]
  ext i
  fin_cases i <;> simp

end MMParams

/-! ### 2. Reduced $(s, c, p)$ and $(p, c)$ Mass-Action Trajectory Predicates -/

/-- Predicate that $(s, c, p) \colon \mathbb{R} \to \mathbb{R}$ solves the reduced 3-species
Michaelis--Menten ODE system Eqs. (5a)--(5c) on $[0, \infty)$:
$\dot{s} = -k_1 (e_0 - c) s + k_{-1} c$, $\dot{c} = k_1 (e_0 - c) s - (k_{-1} + k_2) c$,
$\dot{p} = k_2 c$. -/
structure IsMMTrajectory (P : MMParams) (s c p : ℝ → ℝ) : Prop where
  /-- Right-hand derivative of $s$ on $[0, \infty)$ (Eq. (5a)). -/
  deriv_s : ∀ t ≥ 0, HasDerivAt s (-P.k₁ * (P.e₀ - c t) * s t + P.km₁ * c t) t
  /-- Right-hand derivative of $c$ on $[0, \infty)$ (Eq. (5b)). -/
  deriv_c : ∀ t ≥ 0, HasDerivAt c (P.k₁ * (P.e₀ - c t) * s t - (P.km₁ + P.k₂) * c t) t
  /-- Right-hand derivative of $p$ on $[0, \infty)$ (Eq. (5c)). -/
  deriv_p : ∀ t ≥ 0, HasDerivAt p (P.k₂ * c t) t

/-- Standard enzyme-assay trajectory starting from $(s(0), c(0), p(0)) = (s_0, 0, 0)$ (Section 2.1
& Appendix A.4, line 1925). -/
structure IsStandardAssayTrajectory (P : MMParams) (s c p : ℝ → ℝ) : Prop
    extends IsMMTrajectory P s c p where
  /-- Initial substrate concentration $s(0) = s_0$. -/
  s_zero : s 0 = P.s₀
  /-- Zero initial complex concentration $c(0) = 0$. -/
  c_zero : c 0 = 0
  /-- Zero initial product concentration $p(0) = 0$. -/
  p_zero : p 0 = 0

/-- Reduced $(p, c)$ planar ODE trajectory solving Eqs. (27a)--(27b):
$\dot{c} = k_1 (e_0 - c)(s_0 - c - p) - k_1 K_M c$, $\dot{p} = k_2 c$ on $[0, \infty)$. -/
structure IsPCTrajectory (P : MMParams) (p c : ℝ → ℝ) : Prop where
  /-- Derivative of $c$ in $(p, c)$ coordinates (Eq. (27a)). -/
  deriv_c : ∀ t ≥ 0,
    HasDerivAt c (P.k₁ * (P.e₀ - c t) * (P.s₀ - c t - p t) - P.k₁ * P.KM * c t) t
  /-- Derivative of $p$ in $(p, c)$ coordinates (Eq. (27b)). -/
  deriv_p : ∀ t ≥ 0, HasDerivAt p (P.k₂ * c t) t

/-- Every 4-species trajectory $x \colon \mathbb{R} \to (\mathrm{Fin}\,4 \to \mathbb{R})$ of
`P.network` with initial total enzyme $x_0(0) + x_2(0) = e_0$ conserves $e(t) + c(t) = e_0$,
stays in the nonnegative orthant when $x(0) \ge 0$, and projects to a reduced 3-species
`IsMMTrajectory` $(x_1, x_2, x_3)$ (lines 290–291). -/
theorem isMMTrajectory_of_full_network (P : MMParams) {x : ℝ → Fin 4 → ℝ}
    (hx_deriv : ∀ t ≥ 0, HasDerivAt x (P.network.massActionDrift (x t)) t)
    (henz0 : x 0 0 + x 0 2 = P.e₀) :
    (∀ t ≥ 0, x t 0 + x t 2 = P.e₀) ∧
      IsMMTrajectory P (fun t ↦ x t 1) (fun t ↦ x t 2) (fun t ↦ x t 3) := by
  have hx_cont : ContinuousOn x (Ici 0) := fun t ht ↦
    (hx_deriv t ht).continuousAt.continuousWithinAt
  have henz : ∀ t ≥ 0, x t 0 + x t 2 = P.e₀ := fun t ht ↦ by
    have hcons := P.network.dotProduct_eq_const_of_isStoichiometricFirstIntegral
      (ODE.isStoichiometricFirstIntegral_enzyme_michaelisMentenNetwork P.k₁ P.km₁ P.k₂ 0)
      (hx_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hx_deriv s hs.1.le) t ⟨ht, le_rfl⟩
    simp [dotProduct, Fin.sum_univ_four] at hcons
    exact hcons.trans henz0
  refine ⟨henz, ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
  · have h1 := hasDerivAt_pi.mp (hx_deriv t ht) 1
    rw [P.massActionDrift_network] at h1
    have he : x t 0 = P.e₀ - x t 2 := eq_sub_of_add_eq (henz t ht)
    refine h1.congr_deriv ?_
    simp [he]
  · have h2 := hasDerivAt_pi.mp (hx_deriv t ht) 2
    rw [P.massActionDrift_network] at h2
    have he : x t 0 = P.e₀ - x t 2 := eq_sub_of_add_eq (henz t ht)
    refine h2.congr_deriv ?_
    simp [he]
  · have h3 := hasDerivAt_pi.mp (hx_deriv t ht) 3
    rw [P.massActionDrift_network] at h3
    refine h3.congr_deriv ?_
    simp

/-! ### 3. Conservation, Orthant Invariance, and Sharp Bounds Along Trajectories -/

namespace IsMMTrajectory

variable {P : MMParams} {s c p : ℝ → ℝ}

theorem continuousOn_s (h : IsMMTrajectory P s c p) : ContinuousOn s (Ici 0) :=
  fun t ht ↦ (h.deriv_s t ht).continuousAt.continuousWithinAt

theorem continuousOn_c (h : IsMMTrajectory P s c p) : ContinuousOn c (Ici 0) :=
  fun t ht ↦ (h.deriv_c t ht).continuousAt.continuousWithinAt

theorem continuousOn_p (h : IsMMTrajectory P s c p) : ContinuousOn p (Ici 0) :=
  fun t ht ↦ (h.deriv_p t ht).continuousAt.continuousWithinAt

/-- Substrate-complex-product conservation law $s(t) + c(t) + p(t) = s(0) + c(0) + p(0)$ for all
$t \ge 0$ (Section 2.1, line 291). -/
theorem sum_eq_const (h : IsMMTrajectory P s c p) {t : ℝ} (ht : 0 ≤ t) :
    s t + c t + p t = s 0 + c 0 + p 0 := by
  let g : ℝ → ℝ := fun u ↦ s u + c u + p u
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (((h.continuousOn_s.add h.continuousOn_c).add h.continuousOn_p).mono Icc_subset_Ici_self)
  have hg_deriv : ∀ u ∈ interior (Icc 0 t), HasDerivWithinAt g 0 (interior (Icc 0 t)) u := by
    intro u hu
    rw [interior_Icc] at hu
    have hd := ((h.deriv_s u hu.1.le).fun_add (h.deriv_c u hu.1.le)).fun_add (h.deriv_p u hu.1.le)
    have hzero : (-P.k₁ * (P.e₀ - c u) * s u + P.km₁ * c u) +
        (P.k₁ * (P.e₀ - c u) * s u - (P.km₁ + P.k₂) * c u) + P.k₂ * c u = 0 := by ring
    rw [hzero] at hd
    exact hd.hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hg_cont hg_deriv
    fun _ _ ↦ le_rfl
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hg_cont hg_deriv
    fun _ _ ↦ le_rfl
  exact le_antisymm (hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht) (hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)

/-- Lifting a reduced 3-species `IsMMTrajectory` to a 4-species trajectory of `P.network` via
$e(t) = e_0 - c(t)$, establishing forward nonnegativity $s(t), c(t), p(t) \ge 0$ and
$c(t) \le e_0$ whenever $s(0), c(0), p(0) \ge 0$ and $c(0) \le e_0$. -/
theorem nonneg_and_c_le_e0 (h : IsMMTrajectory P s c p)
    (hs0 : 0 ≤ s 0) (hc0 : 0 ≤ c 0) (hp0 : 0 ≤ p 0) (hce0 : c 0 ≤ P.e₀) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ s t ∧ 0 ≤ c t ∧ 0 ≤ p t ∧ c t ≤ P.e₀ := by
  let x : ℝ → Fin 4 → ℝ := fun u ↦ ![P.e₀ - c u, s u, c u, p u]
  have hx_cont : ContinuousOn x (Ici 0) := by
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · exact continuousOn_const.sub h.continuousOn_c
    · exact h.continuousOn_s
    · exact h.continuousOn_c
    · exact h.continuousOn_p
  have hx_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt x (P.network.massActionDrift (x u)) u := by
    intro u hu
    rw [hasDerivAt_pi, P.massActionDrift_network]
    intro i
    fin_cases i
    · refine ((hasDerivAt_const u P.e₀).fun_sub (h.deriv_c u hu.le)).congr_deriv ?_
      simp [x]
    · refine (h.deriv_s u hu.le).congr_deriv ?_
      simp [x]
    · refine (h.deriv_c u hu.le).congr_deriv ?_
      simp [x]
    · refine (h.deriv_p u hu.le).congr_deriv ?_
      simp [x]
  have hx0 : ∀ i : Fin 4, 0 ≤ x 0 i := fun i ↦ by
    fin_cases i
    · exact sub_nonneg.mpr hce0
    · exact hs0
    · exact hc0
    · exact hp0
  have hnn := P.network.nonneg_along_trajectory_on_Ici P.hasNonnegRates_network hx_cont hx_deriv
    hx0 t ht
  exact ⟨hnn 1, hnn 2, hnn 3, sub_nonneg.mp (hnn 0)⟩

/-- Equivalence between `IsMMTrajectory` with total substrate $s(0) + c(0) + p(0) = s_0$ and
the planar $(p, c)$ system `IsPCTrajectory` (Eqs. (27a)--(27b)). -/
theorem to_isPCTrajectory (h : IsMMTrajectory P s c p) (hsum0 : s 0 + c 0 + p 0 = P.s₀) :
    IsPCTrajectory P p c := by
  refine ⟨fun t ht ↦ ?_, h.deriv_p⟩
  have hsum := (h.sum_eq_const ht).trans hsum0
  have hs_eq : s t = P.s₀ - c t - p t := by linarith
  have hk1KM := P.k₁_mul_KM
  refine (h.deriv_c t ht).congr_deriv ?_
  rw [hs_eq]
  linear_combination c t * hk1KM

end IsMMTrajectory

/-- Conversely, every planar `IsPCTrajectory` $(p, c)$ reconstructs a 3-species `IsMMTrajectory`
by setting $s(t) = s_0 - c(t) - p(t)$. -/
theorem IsPCTrajectory.to_isMMTrajectory {P : MMParams} {p c : ℝ → ℝ}
    (h : IsPCTrajectory P p c) :
    IsMMTrajectory P (fun t ↦ P.s₀ - c t - p t) c p := by
  have hk1KM := P.k₁_mul_KM
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, h.deriv_p⟩
  · have hd := ((hasDerivAt_const t P.s₀).fun_sub (h.deriv_c t ht)).fun_sub (h.deriv_p t ht)
    exact hd.congr_deriv (by linear_combination (c t) * hk1KM)
  · exact (h.deriv_c t ht).congr_deriv (by linear_combination -(c t) * hk1KM)

namespace IsStandardAssayTrajectory

variable {P : MMParams} {s c p : ℝ → ℝ}

/-- Exact substrate conservation $s(t) + c(t) + p(t) = s_0$ for all $t \ge 0$. -/
theorem s_add_c_add_p (h : IsStandardAssayTrajectory P s c p) {t : ℝ} (ht : 0 ≤ t) :
    s t + c t + p t = P.s₀ := by
  rw [h.toIsMMTrajectory.sum_eq_const ht, h.s_zero, h.c_zero, h.p_zero, add_zero, add_zero]

/-- Every standard assay trajectory induces a planar `IsPCTrajectory` with $p(0) = c(0) = 0$. -/
theorem isPCTrajectory (h : IsStandardAssayTrajectory P s c p) : IsPCTrajectory P p c :=
  h.toIsMMTrajectory.to_isPCTrajectory (by simp [h.s_zero, h.c_zero, h.p_zero])

/-- Nonnegativity and simplex bounds $0 \le s(t), c(t), p(t) \le s_0$ and $c(t) \le e_0$ for all
$t \ge 0$. -/
theorem nonneg_and_bounds (h : IsStandardAssayTrajectory P s c p) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ s t ∧ 0 ≤ c t ∧ 0 ≤ p t ∧ s t ≤ P.s₀ ∧ c t ≤ P.e₀ ∧ p t ≤ P.s₀ ∧ s t + c t ≤ P.s₀ := by
  have hs0 : 0 ≤ s 0 := by rw [h.s_zero]; exact P.s₀_pos.le
  have hc0 : 0 ≤ c 0 := by rw [h.c_zero]
  have hp0 : 0 ≤ p 0 := by rw [h.p_zero]
  have hce0 : c 0 ≤ P.e₀ := by rw [h.c_zero]; exact P.e₀_pos.le
  obtain ⟨hs, hc, hp, hce0'⟩ := h.toIsMMTrajectory.nonneg_and_c_le_e0 hs0 hc0 hp0 hce0 ht
  have hsum := h.s_add_c_add_p ht
  exact ⟨hs, hc, hp, by linarith, hce0', by linarith, by linarith⟩

/-- Monotone product accumulation $p(t_1) \le p(t_2)$ for $0 \le t_1 \le t_2$. -/
theorem monotoneOn_p (h : IsStandardAssayTrajectory P s c p) : MonotoneOn p (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) h.continuousOn_p
    (fun t ht ↦ (h.deriv_p t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  have ht0 : 0 ≤ t := interior_subset ht
  rw [(h.deriv_p t ht0).deriv]
  exact mul_nonneg P.k₂_pos.le (h.nonneg_and_bounds ht0).2.1

/-- **Sharp complex upper bound $c(t) \le \lambda = c_0(0)$** for all $t \ge 0$ (Section 2.5,
line 711, & Appendix A.4, line 1925): proved via supremum exit-time and monotonicity on
$[t^*, t]$. -/
theorem c_le_lam (h : IsStandardAssayTrajectory P s c p) {t : ℝ} (ht : 0 ≤ t) :
    c t ≤ P.lam := by
  by_contra hnot
  have hgt : P.lam < c t := not_le.mp hnot
  have hc0_lt : c 0 < P.lam := by rw [h.c_zero]; exact P.lam_pos
  have ht_pos : 0 < t := by
    by_contra ht0
    have heq : t = 0 := le_antisymm (not_lt.mp ht0) ht
    linarith [heq ▸ hgt]
  let S : Set ℝ := {u ∈ Icc 0 t | c u ≤ P.lam}
  have hS_closed : IsClosed S :=
    (h.continuousOn_c.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  let tstar : ℝ := sSup S
  have hmem : tstar ∈ S :=
    hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht⟩, hc0_lt.le⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have htstar_lt : tstar < t := lt_of_le_of_ne hmem.1.2 fun heq ↦ by linarith [heq ▸ hmem.2]
  have hge_lam : ∀ u ∈ Ioc tstar t, P.lam < c u := fun u hu ↦ by
    by_contra hle
    exact (not_le_of_gt hu.1)
      (le_csSup ⟨t, fun _ hs ↦ hs.1.2⟩ ⟨⟨hmem.1.1.trans hu.1.le, hu.2⟩, not_lt.mp hle⟩)
  have hpc := h.isPCTrajectory
  have hanti : AntitoneOn c (Icc tstar t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc tstar t)
      (h.continuousOn_c.mono fun u hu ↦ hmem.1.1.trans hu.1)
      (fun u hu ↦ (hpc.deriv_c u (hmem.1.1.trans (interior_subset hu).1)).hasDerivWithinAt) ?_
    intro u hu
    rw [interior_Icc] at hu
    have hu0 : 0 ≤ u := hmem.1.1.trans hu.1.le
    have hcu_ge : P.lam ≤ c u := (hge_lam u ⟨hu.1, hu.2.le⟩).le
    obtain ⟨_, _, hp_nn, _, hce0, _, _⟩ := h.nonneg_and_bounds hu0
    have he0_nn : 0 ≤ P.e₀ - c u := sub_nonneg.mpr hce0
    have hle_zero : P.k₁ * (P.e₀ - c u) * (P.s₀ - c u - p u) ≤
        P.k₁ * (P.e₀ - c u) * (P.s₀ - c u) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg P.k₁_pos.le he0_nn)
    have hfac := P.cQuad_eq_factored 0 (c u)
    rw [sub_zero, ← P.lam_def] at hfac
    have hc_lt_hPlus : c u ≤ P.hPlus 0 := by
      have hh0 : P.e₀ + P.KM ≤ P.hPlus 0 := P.e₀_add_KM_le_hPlus P.s₀_pos.le
      linarith [P.KM_pos]
    have hprod_nonpos : P.k₁ * (c u - P.lam) * (c u - P.hPlus 0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg P.k₁_pos.le (sub_nonneg.mpr hcu_ge)) (sub_nonpos.mpr hc_lt_hPlus)
    linarith
  have hct_le : c t ≤ c tstar := hanti ⟨le_rfl, htstar_lt.le⟩ ⟨htstar_lt.le, le_rfl⟩ htstar_lt.le
  linarith [hmem.2]

/-- Sharp invariant-region inequality $2 c(t) + p(t) \le s_0 + \lambda$ (Appendix A.4, line 1949),
combining $s + c + p = s_0$, $s \ge 0$, and $c \le \lambda$. -/
theorem two_mul_c_add_p_le (h : IsStandardAssayTrajectory P s c p) {t : ℝ} (ht : 0 ≤ t) :
    2 * c t + p t ≤ P.s₀ + P.lam := by
  have hsum := h.s_add_c_add_p ht
  have hs := (h.nonneg_and_bounds ht).1
  have hc := h.c_le_lam ht
  linarith

end IsStandardAssayTrajectory

/-! ### 4. Global Forward Existence and Uniqueness of the Standard Assay Trajectory -/

namespace MMParams

variable (P : MMParams)

/-- Reduced 3-species autonomous drift on `EuclideanSpace ℝ (Fin 3)` (`0: s, 1: c, 2: p`). -/
@[expose]
noncomputable def reducedSimplexDrift (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    match i with
    | 0 => -P.k₁ * (P.e₀ - x 1) * x 0 + P.km₁ * x 1
    | 1 => P.k₁ * (P.e₀ - x 1) * x 0 - (P.km₁ + P.k₂) * x 1
    | 2 => P.k₂ * x 1

private theorem contDiff_reducedSimplexDrift : ContDiff ℝ 1 P.reducedSimplexDrift := by
  let L : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ fun i : Fin 3 ↦
      match i with
      | 0 => -P.k₁ * (P.e₀ - x 1) * x 0 + P.km₁ * x 1
      | 1 => P.k₁ * (P.e₀ - x 1) * x 0 - (P.km₁ + P.k₂) * x 1
      | 2 => P.k₂ * x 1) := by
    rw [contDiff_pi]
    intro i
    have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hp1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    fin_cases i
    · exact ((contDiff_const.mul (contDiff_const.sub hp1)).mul hp0).add (contDiff_const.mul hp1)
    · exact ((contDiff_const.mul (contDiff_const.sub hp1)).mul hp0).sub (contDiff_const.mul hp1)
    · exact contDiff_const.mul hp1
  exact L.contDiff.comp hpi

/-- **Global forward existence and uniqueness** of the standard enzyme-assay solution
$(s, c, p) \colon \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$ starting at $(s_0, 0, 0)$. -/
theorem existsUnique_standardAssay :
    ∃ s c p : ℝ → ℝ,
      IsStandardAssayTrajectory P s c p ∧
      ∀ s' c' p' : ℝ → ℝ, IsStandardAssayTrajectory P s' c' p' →
        ∀ t ≥ 0, s' t = s t ∧ c' t = c t ∧ p' t = p t := by
  let x₀ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![P.s₀, 0, 0]
  have hx₀ : x₀ ∈ ODE.massSimplex (Fin 3) P.s₀ := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [x₀, P.s₀_pos.le]
    · simp [x₀, Fin.sum_univ_three]
  have hbox_comp : IsCompact (ODE.boxCube (Fin 3) 0 P.s₀) := by
    have hsub : ODE.boxCube (Fin 3) 0 P.s₀ ⊆ Metric.closedBall 0 (3 * P.s₀) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ (3 * P.s₀) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        have h0 := hx 0
        have h1 := hx 1
        have h2 := hx 2
        nlinarith [P.s₀_pos]
      exact (sq_le_sq₀ (norm_nonneg x) (by positivity [P.s₀_pos])).mp hsq
    exact IsCompact.of_isClosed_subset (isCompact_closedBall _ _)
      (ODE.isClosed_boxCube (Fin 3) 0 P.s₀) hsub
  obtain ⟨L, hL⟩ :=
    ((P.contDiff_reducedSimplexDrift.contDiffOn).locallyLipschitzOn convex_univ).mono
      (subset_univ _) |>.exists_lipschitzOnWith_of_compact hbox_comp
  have hcons : ∀ x : EuclideanSpace ℝ (Fin 3), ∑ i : Fin 3, P.reducedSimplexDrift x i = 0 := by
    intro x
    simp [reducedSimplexDrift, Fin.sum_univ_three]
    ring
  have hinward : ∀ x ∈ ODE.boxCube (Fin 3) 0 P.s₀, ∀ i : Fin 3,
      x i = 0 → 0 ≤ P.reducedSimplexDrift x i := by
    intro x hx i hxi
    fin_cases i
    · change 0 ≤ -P.k₁ * (P.e₀ - x 1) * x 0 + P.km₁ * x 1
      change x 0 = 0 at hxi
      rw [hxi, mul_zero, zero_add]
      exact mul_nonneg P.km₁_nonneg (hx 1).1
    · change 0 ≤ P.k₁ * (P.e₀ - x 1) * x 0 - (P.km₁ + P.k₂) * x 1
      change x 1 = 0 at hxi
      rw [hxi, sub_zero, mul_zero, sub_zero]
      exact mul_nonneg (mul_nonneg P.k₁_pos.le P.e₀_pos.le) (hx 0).1
    · change 0 ≤ P.k₂ * x 1
      exact mul_nonneg P.k₂_pos.le (hx 1).1
  have hex_horizon : ∀ N : ℕ, ∃ y : ℝ → EuclideanSpace ℝ (Fin 3),
      ContinuousOn y (Icc 0 (N + 1 : ℝ)) ∧ y 0 = x₀ ∧
      (∀ t ∈ Icc 0 (N + 1 : ℝ), y t ∈ ODE.massSimplex (Fin 3) P.s₀) ∧
      (∀ t ∈ Icc 0 (N + 1 : ℝ),
        HasDerivWithinAt y (P.reducedSimplexDrift (y t)) (Icc 0 (N + 1 : ℝ)) t) ∧
      (∀ t ∈ Ioo 0 (N + 1 : ℝ), HasDerivAt y (P.reducedSimplexDrift (y t)) t) ∧
      ∀ z : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn z (Icc 0 (N + 1 : ℝ)) → z 0 = x₀ →
        (∀ t ∈ Ioo 0 (N + 1 : ℝ), z t ∈ ODE.boxCube (Fin 3) 0 P.s₀) →
        (∀ t ∈ Ioo 0 (N + 1 : ℝ), HasDerivAt z (P.reducedSimplexDrift (z t)) t) →
        EqOn z y (Icc 0 (N + 1 : ℝ)) := fun N ↦
    ODE.existsUnique_simplex_sol_on_Icc (v := fun _ ↦ P.reducedSimplexDrift)
      (by positivity) P.s₀_pos.le hx₀ (fun _ _ ↦ continuousOn_const) (fun _ _ ↦ hL)
      (fun _ _ x _ ↦ hcons x) (fun _ _ ↦ hinward)
  classical
  choose Y hY_cont hY_zero hY_simp hY_dIcc hY_dIoo hY_uniq using hex_horizon
  have hY_agree : ∀ {N M : ℕ}, N ≤ M → EqOn (Y M) (Y N) (Icc 0 (N + 1 : ℝ)) := by
    intro N M hNM
    have hsub : Icc 0 (N + 1 : ℝ) ⊆ Icc 0 (M + 1 : ℝ) :=
      Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right hNM 1)
    have hsub_oo : Ioo 0 (N + 1 : ℝ) ⊆ Ioo 0 (M + 1 : ℝ) :=
      Ioo_subset_Ioo_right (by exact_mod_cast Nat.add_le_add_right hNM 1)
    exact hY_uniq N (Y M) ((hY_cont M).mono hsub) (hY_zero M)
      (fun t ht ↦ ODE.massSimplex_subset_boxCube (Fin 3) P.s₀
        (hY_simp M t (Ioo_subset_Icc_self (hsub_oo ht))))
      (fun t ht ↦ hY_dIoo M t (hsub_oo ht))
  let y : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    if t < 0 then x₀ + t • P.reducedSimplexDrift x₀ else Y (Nat.floor t + 1) t
  have hy_eq : ∀ (N : ℕ) (t : ℝ), 0 ≤ t → t ≤ (N + 1 : ℝ) → y t = Y N t := by
    intro N t ht0 htN
    have hnot : ¬ t < 0 := not_lt.mpr ht0
    dsimp [y]
    split_ifs
    let K := Nat.floor t + 1
    rcases le_total K N with hKN | hNK
    · have htK : t ≤ (K + 1 : ℝ) := by
        have hlt' : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
        dsimp [K]
        push_cast
        linarith
      exact (hY_agree hKN ⟨ht0, htK⟩).symm
    · exact hY_agree hNK ⟨ht0, htN⟩
  have hy0 : y 0 = x₀ := by
    rw [hy_eq 0 0 le_rfl (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) + 1), hY_zero 0]
  have hy_deriv : ∀ t ≥ 0, HasDerivAt y (P.reducedSimplexDrift (y t)) t := by
    intro t ht
    rcases lt_or_eq_of_le ht with ht_pos | rfl
    · let N := Nat.floor t + 1
      have ht_lt : t < (N + 1 : ℝ) := by
        have hlt : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
        dsimp [N]
        push_cast
        linarith
      have hev : y =ᶠ[𝓝 t] Y N := by
        filter_upwards [Ioo_mem_nhds ht_pos ht_lt] with u hu
        exact hy_eq N u hu.1.le hu.2.le
      rw [hy_eq N t ht ht_lt.le]
      exact (hY_dIoo N t ⟨ht_pos, ht_lt⟩).congr_of_eventuallyEq hev
    · have hd_right : HasDerivWithinAt y (P.reducedSimplexDrift (y 0)) (Ici 0) 0 := by
        have h1 : ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
        have hev : Y 0 =ᶠ[𝓝[Icc 0 (((0 : ℕ) : ℝ) + 1)] 0] y :=
          eventually_nhdsWithin_of_forall fun u hu ↦ (hy_eq 0 u hu.1 hu.2).symm
        have hdY : HasDerivWithinAt (Y 0) (P.reducedSimplexDrift (y 0))
            (Icc 0 (((0 : ℕ) : ℝ) + 1)) 0 := by
          have h := hY_dIcc 0 0 ⟨le_rfl, by norm_num⟩
          rwa [hY_zero 0, ← hy0] at h
        have hd0 : HasDerivWithinAt y (P.reducedSimplexDrift (y 0))
            (Icc 0 (((0 : ℕ) : ℝ) + 1)) 0 :=
          hdY.congr_of_eventuallyEq hev.symm (by rw [hy0, hY_zero 0])
        have hmem : Icc (0 : ℝ) (((0 : ℕ) : ℝ) + 1) ∈ 𝓝[Ici (0 : ℝ)] 0 := by
          rw [h1]; exact Icc_mem_nhdsGE zero_lt_one
        exact hd0.mono_of_mem_nhdsWithin hmem
      have hd_left : HasDerivWithinAt y (P.reducedSimplexDrift (y 0)) (Iic 0) 0 := by
        have hlin : HasDerivAt (fun u : ℝ ↦ x₀ + u • P.reducedSimplexDrift x₀)
            (P.reducedSimplexDrift x₀) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (P.reducedSimplexDrift x₀)).const_add x₀
        have heq_Iic : EqOn y (fun u : ℝ ↦ x₀ + u • P.reducedSimplexDrift x₀) (Iic 0) := by
          intro u hu
          rcases lt_or_eq_of_le (mem_Iic.mp hu) with hu_lt | rfl
          · simp [y, hu_lt]
          · simp [hy0]
        rw [hy0]
        exact hlin.hasDerivWithinAt.congr heq_Iic (by simp [hy0])
      have hunion : HasFDerivWithinAt y
          ((1 : ℝ →L[ℝ] ℝ).smulRight (P.reducedSimplexDrift (y 0))) (Iic 0 ∪ Ici 0) 0 :=
        HasFDerivWithinAt.union hd_left hd_right
      rw [Iic_union_Ici] at hunion
      exact hunion.hasFDerivAt_of_univ
  let s : ℝ → ℝ := fun t ↦ y t 0
  let c : ℝ → ℝ := fun t ↦ y t 1
  let p : ℝ → ℝ := fun t ↦ y t 2
  have hproj_deriv : ∀ (i : Fin 3) {t : ℝ}, 0 ≤ t →
      HasDerivAt (fun u ↦ y u i) (P.reducedSimplexDrift (y t) i) t := fun i {t} ht ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hy_deriv t ht)
  have hstd : IsStandardAssayTrajectory P s c p :=
    { deriv_s := fun t ht ↦ by simpa [s, c, reducedSimplexDrift] using hproj_deriv 0 ht
      deriv_c := fun t ht ↦ by simpa [s, c, reducedSimplexDrift] using hproj_deriv 1 ht
      deriv_p := fun t ht ↦ by simpa [c, p, reducedSimplexDrift] using hproj_deriv 2 ht
      s_zero := by simp [s, hy0, x₀]
      c_zero := by simp [c, hy0, x₀]
      p_zero := by simp [p, hy0, x₀] }
  refine ⟨s, c, p, hstd, fun s' c' p' hstd' t ht ↦ ?_⟩
  let N := Nat.floor t + 1
  have htN : t ≤ (N + 1 : ℝ) := by
    have hlt : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
    dsimp [N]
    push_cast
    linarith
  let Lmap : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  let z : ℝ → EuclideanSpace ℝ (Fin 3) := fun u ↦ Lmap ![s' u, c' u, p' u]
  have hz_cont : ContinuousOn z (Icc 0 (N + 1 : ℝ)) := by
    refine Lmap.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact hstd'.continuousOn_s.mono Icc_subset_Ici_self
    · exact hstd'.continuousOn_c.mono Icc_subset_Ici_self
    · exact hstd'.continuousOn_p.mono Icc_subset_Ici_self
  have hz_zero : z 0 = x₀ := by
    ext i
    fin_cases i <;> simp [z, Lmap, x₀, hstd'.s_zero, hstd'.c_zero, hstd'.p_zero]
  have hz_box : ∀ u ∈ Ioo 0 (N + 1 : ℝ), z u ∈ ODE.boxCube (Fin 3) 0 P.s₀ := by
    intro u hu
    obtain ⟨hs_nn, hc_nn, hp_nn, hs_le, _, hp_le, hsc_le⟩ := hstd'.nonneg_and_bounds hu.1.le
    intro i
    fin_cases i
    · exact ⟨by simpa [z, Lmap] using hs_nn, by simpa [z, Lmap] using hs_le⟩
    · exact ⟨by simpa [z, Lmap] using hc_nn, by simpa [z, Lmap] using (by linarith : c' u ≤ P.s₀)⟩
    · exact ⟨by simpa [z, Lmap] using hp_nn, by simpa [z, Lmap] using hp_le⟩
  have hz_deriv : ∀ u ∈ Ioo 0 (N + 1 : ℝ), HasDerivAt z (P.reducedSimplexDrift (z u)) u := by
    intro u hu
    have hpi_d : HasDerivAt (fun r ↦ (![s' r, c' r, p' r] : Fin 3 → ℝ))
        ![-P.k₁ * (P.e₀ - c' u) * s' u + P.km₁ * c' u,
          P.k₁ * (P.e₀ - c' u) * s' u - (P.km₁ + P.k₂) * c' u,
          P.k₂ * c' u] u := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa using hstd'.deriv_s u hu.1.le
      · simpa using hstd'.deriv_c u hu.1.le
      · simpa using hstd'.deriv_p u hu.1.le
    have hcomp := Lmap.hasFDerivAt.comp_hasDerivAt u hpi_d
    refine hcomp.congr_deriv ?_
    ext i
    fin_cases i <;> simp [z, Lmap, reducedSimplexDrift]
  have heq_t : z t = y t :=
    (hY_uniq N z hz_cont hz_zero hz_box hz_deriv ⟨ht, htN⟩).trans (hy_eq N t ht htN).symm
  exact ⟨congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq_t,
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq_t,
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq_t⟩

end MMParams

end Papers.arxiv_1911_03445
