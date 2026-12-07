module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicholas M. Boffi and Jean-Jacques E. Slotine, "Implicit Regularization and Momentum Algorithms in
Nonlinearly Parameterized Adaptive Control and Prediction", arXiv:1912.13154v7 (v7),
https://arxiv.org/abs/1912.13154; Neural Computation (2021) 33(3):590-673,
DOI: 10.1162/neco_a_01360 (https://doi.org/10.1162/neco_a_01360). Copyright (c) 2019-2023 Nicholas
M. Boffi and Jean-Jacques E. Slotine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties per Section 5
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/


public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_1912_13154.SlidingFilter

/-!
# Bregman Divergence Trajectory Calculus, Quadratic Forms, and Nonlinear Parameterizations

This module formalizes Section 2.2 (Assumption 2.2), Section 2.4 (Bregman divergence trajectory
calculus), Section 3.1 (Assumption 3.1), and Appendix E (Assumption E.1) of Boffi and Slotine,
*Implicit Regularization and Momentum Algorithms in Nonlinearly Parameterized Adaptive Control and
Prediction* (`arXiv:1912.13154v7`), verified under standard Lean axioms:

1. **Bregman divergence along trajectories (Section 2.4)**: strong-convexity quadratic lower bound,
   radial unboundedness (`Bornology.cobounded`), strong monotonicity of `gradient ψ`, and exact
   chain-rule time derivatives along differentiable trajectories.
2. **Symmetric positive-definite matrix quadratic forms**: `quadForm`, coercivity, and constant- and
   time-varying-matrix chain rules.
3. **Nonlinear parameterization assumptions (Assumptions 2.2, 3.1, and E.1)**: canonical predicates
   and single-layer generalized linear model specialization (Section 2.2).

All declarations live in `namespace Papers.arxiv_1912_13154`.

## Main declarations

- `bregmanDivergence_ge_strongConvex`, `exists_norm_le_of_tendsto_bregmanDivergence_cobounded`,
  `tendsto_bregmanDivergence_cobounded_of_strongConvexOn`,
  `gradient_strong_monotone_of_strongConvexOn`, `hasDerivAt_bregmanDivergence_right`,
  `hasDerivAt_bregmanDivergence_both`: Bregman bounds and trajectory calculus (Section 2.4).
- `quadForm`, `quadForm_nonneg`, `exists_pos_mul_norm_sq_le_quadForm`, `hasDerivAt_half_quadForm`,
  `hasDerivAt_half_quadForm_timeVarying`: SPD matrix quadratic form calculus.
- `IsTyukinMonotone`, `isTyukinMonotone_of_singleLayer`, `IsTyukinLowerBounded`,
  `IsInvertibleOnTrajectory`: nonlinear parameterization assumptions (Assumptions 2.2, E.1, and
  3.1).

## Source correspondence

All references are to `arXiv:1912.13154v7`:
- Section 2.2 (Assumption 2.2): `IsTyukinMonotone`, `isTyukinMonotone_of_singleLayer`.
- Section 2.4: `hasDerivAt_bregmanDivergence_right`, `hasDerivAt_bregmanDivergence_both`,
  `bregmanDivergence_ge_strongConvex`, `tendsto_bregmanDivergence_cobounded_of_strongConvexOn`,
  `gradient_strong_monotone_of_strongConvexOn`.
- Section 3.1 (Assumption 3.1): `IsInvertibleOnTrajectory`.
- Appendix E (Assumption E.1): `IsTyukinLowerBounded`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_1912_13154

/-! ### 3. Bregman Divergence Time Derivatives and Quadratic Bounds -/

section BregmanBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Strong convexity quadratic lower bound for Bregman divergence**: if `ψ` is `l`-strongly convex
on `univ` and differentiable at `y`, then `(l / 2) * ‖x - y‖^2 ≤ D_ψ(x, y)`. -/
theorem bregmanDivergence_ge_strongConvex {ψ : E → ℝ} {l : ℝ}
    (hψ_sc : StrongConvexOn Set.univ l ψ) {y : E} (hψ_diff : DifferentiableAt ℝ ψ y) (x : E) :
    (l / 2) * ‖x - y‖ ^ 2 ≤ bregmanDivergence ψ x y := by
  rw [hψ_diff.hasFDerivAt.bregmanDivergence_eq x]
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • (x - y)) (x - y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - y)).const_add y
  have hcomp : HasDerivAt (fun t : ℝ ↦ ψ (y + t • (x - y))) (fderiv ℝ ψ y (x - y)) 0 := by
    have h0 : HasFDerivAt ψ (fderiv ℝ ψ y) (y + (0 : ℝ) • (x - y)) := by
      simpa using hψ_diff.hasFDerivAt
    exact h0.comp_hasDerivAt 0 hline
  have hslope : Tendsto (fun t : ℝ ↦ (ψ (y + t • (x - y)) - ψ y) / t) (𝓝[>] 0)
      (𝓝 (fderiv ℝ ψ y (x - y))) := by
    have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ ht ↦ ne_of_gt ht
    have h0 := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left (nhdsWithin_mono 0 hsub)
    refine h0.congr' (Eventually.of_forall fun t ↦ ?_)
    simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (ψ (y + t • (x - y)) - ψ y) / t ≤ ψ x - ψ y - (1 - t) * (l / 2 * ‖x - y‖ ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have h1 := hψ_sc.2 (mem_univ y) (mem_univ x) (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    have hpt : (1 - t) • y + t • x = y + t • (x - y) := by module
    rw [hpt, smul_eq_mul, smul_eq_mul, norm_sub_rev] at h1
    dsimp only at h1
    rw [div_le_iff₀ ht.1]
    nlinarith
  have hlim_rhs : Tendsto (fun t : ℝ ↦ ψ x - ψ y - (1 - t) * (l / 2 * ‖x - y‖ ^ 2)) (𝓝[>] 0)
      (𝓝 (ψ x - ψ y - (l / 2 * ‖x - y‖ ^ 2))) := by
    have hcont : Continuous (fun t : ℝ ↦ ψ x - ψ y - (1 - t) * (l / 2 * ‖x - y‖ ^ 2)) := by
      fun_prop
    have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h0
  have hfinal := le_of_tendsto_of_tendsto hslope hlim_rhs hle_ev
  linarith

/-- **Sublevel-set norm bound from radial unboundedness of `v ↦ D_ψ(a, v)`**:
if `bregmanDivergence ψ a v → +∞` as `‖v‖ → +∞` (`Bornology.cobounded E`), then every sublevel set
`{v | D_ψ(a, v) ≤ C}` is norm-bounded. -/
theorem exists_norm_le_of_tendsto_bregmanDivergence_cobounded {ψ : E → ℝ} {a : E}
    (hcoerc : Tendsto (fun v ↦ bregmanDivergence ψ a v) (Bornology.cobounded E) atTop)
    (C : ℝ) :
    ∃ R ≥ (0 : ℝ), ∀ v : E, bregmanDivergence ψ a v ≤ C → ‖v‖ ≤ R ∧ ‖v - a‖ ≤ R + ‖a‖ := by
  have h1 : {v : E | C + 1 ≤ bregmanDivergence ψ a v} ∈ Bornology.cobounded E :=
    hcoerc (mem_atTop (C + 1))
  have h2 : Bornology.IsBounded {v : E | C + 1 ≤ bregmanDivergence ψ a v}ᶜ :=
    Bornology.isBounded_compl_iff.mpr h1
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp h2
  let R := max R₀ 0
  refine ⟨R, le_max_right _ _, fun v hv ↦ ?_⟩
  have hmem : v ∈ {w : E | C + 1 ≤ bregmanDivergence ψ a w}ᶜ := by
    simp only [mem_compl_iff, Set.mem_ofPred_eq]
    linarith
  have hnv : ‖v‖ ≤ R := (hR₀ v hmem).trans (le_max_left _ _)
  exact ⟨hnv, by linarith [norm_sub_le v a]⟩

/-- **Radial unboundedness of `v ↦ D_ψ(a, v)` under `l`-strong convexity** (`l > 0`):
if `ψ` is `l`-strongly convex on `univ` and everywhere differentiable, then
`bregmanDivergence ψ a v → +∞` along `Bornology.cobounded E`. -/
theorem tendsto_bregmanDivergence_cobounded_of_strongConvexOn {ψ : E → ℝ} {l : ℝ}
    (hl : 0 < l) (hψ_sc : StrongConvexOn Set.univ l ψ)
    (hψ_diff : ∀ v : E, DifferentiableAt ℝ ψ v) (a : E) :
    Tendsto (fun v ↦ bregmanDivergence ψ a v) (Bornology.cobounded E) atTop := by
  rw [tendsto_atTop]
  intro C
  set M := max C 0 + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hCM : C ≤ M := by dsimp [M]; linarith [le_max_left C 0]
  set K := Real.sqrt (2 * M / l) + ‖a‖
  filter_upwards [tendsto_norm_cobounded_atTop (mem_atTop K)] with v hv
  have hdiff_ge : Real.sqrt (2 * M / l) ≤ ‖a - v‖ := by
    have htri : ‖v‖ ≤ ‖a - v‖ + ‖a‖ := by
      calc ‖v‖ = ‖a - (a - v)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖a‖ + ‖a - v‖ := norm_sub_le _ _
        _ = ‖a - v‖ + ‖a‖ := add_comm _ _
    dsimp [K] at hv
    linarith
  have hsq : 2 * M / l ≤ ‖a - v‖ ^ 2 := by
    have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) hdiff_ge
    rwa [← sq, ← sq, Real.sq_sqrt (by positivity)] at h1
  have hmul : M ≤ (l / 2) * ‖a - v‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ l / 2 by positivity)
    have h2 : (l / 2) * (2 * M / l) = M := by field_simp [hl.ne']
    linarith
  exact hCM.trans (hmul.trans (bregmanDivergence_ge_strongConvex hψ_sc (hψ_diff v) a))

end BregmanBounds

section BregmanTrajectories

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Strong monotonicity of `gradient ψ` from `l`-strong convexity**: if `ψ : E → ℝ` is
`l`-strongly convex on `univ` and differentiable at `u` and `w`, then
`l * ‖u - w‖ ^ 2 ≤ ⟪gradient ψ u - gradient ψ w, u - w⟫`. -/
theorem gradient_strong_monotone_of_strongConvexOn {ψ : E → ℝ} {l : ℝ}
    (hψ_sc : StrongConvexOn Set.univ l ψ) {u w : E}
    (hu : DifferentiableAt ℝ ψ u) (hw : DifferentiableAt ℝ ψ w) :
    l * ‖u - w‖ ^ 2 ≤ ⟪gradient ψ u - gradient ψ w, u - w⟫ := by
  have h1 : (l / 2) * ‖u - w‖ ^ 2 ≤ bregmanDivergence ψ u w :=
    bregmanDivergence_ge_strongConvex hψ_sc hw u
  have h2 : (l / 2) * ‖u - w‖ ^ 2 ≤ bregmanDivergence ψ w u := by
    simpa [norm_sub_rev] using bregmanDivergence_ge_strongConvex hψ_sc hu w
  have hsym := hu.hasGradientAt.hasFDerivAt.bregmanDivergence_add_symm
    hw.hasGradientAt.hasFDerivAt
  rw [sub_apply, InnerProductSpace.toDual_apply_apply,
    InnerProductSpace.toDual_apply_apply, ← inner_sub_left] at hsym
  linarith

/-- **Time derivative of Bregman divergence with fixed first argument**:
for a fixed `a : E` and a curve `a_hat : ℝ → E` differentiable at `t`, if `ψ` is differentiable
along `a_hat` and `τ ↦ gradient ψ (a_hat τ)` has derivative `g'` at `t`, then
`d/dt D_ψ(a, a_hat(t)) = ⟪a_hat(t) - a, g'⟫`. -/
theorem hasDerivAt_bregmanDivergence_right {ψ : E → ℝ} {a : E} {a_hat : ℝ → E}
    {v g' : E} {t : ℝ}
    (hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (a_hat τ))
    (ha_deriv : HasDerivAt a_hat v t)
    (hg_deriv : HasDerivAt (fun τ ↦ gradient ψ (a_hat τ)) g' t) :
    HasDerivAt (fun τ ↦ bregmanDivergence ψ a (a_hat τ)) ⟪a_hat t - a, g'⟫ t := by
  have heq : (fun τ ↦ bregmanDivergence ψ a (a_hat τ)) =
      fun τ ↦ ψ a - ψ (a_hat τ) - ⟪gradient ψ (a_hat τ), a - a_hat τ⟫ := by
    ext τ
    rw [(hψ_diff τ).hasGradientAt.hasFDerivAt.bregmanDivergence_eq a,
      InnerProductSpace.toDual_apply_apply]
  rw [heq]
  have h1 : HasDerivAt (fun τ ↦ ψ (a_hat τ)) ⟪gradient ψ (a_hat t), v⟫ t := by
    have hcomp := (hψ_diff t).hasGradientAt.hasFDerivAt.comp_hasDerivAt t ha_deriv
    change HasDerivAt (fun τ ↦ ψ (a_hat τ))
      (InnerProductSpace.toDual ℝ E (gradient ψ (a_hat t)) v) t at hcomp
    rwa [InnerProductSpace.toDual_apply_apply] at hcomp
  have h2 : HasDerivAt (fun τ ↦ ⟪gradient ψ (a_hat τ), a - a_hat τ⟫)
      (⟪gradient ψ (a_hat t), -v⟫ + ⟪g', a - a_hat t⟫) t :=
    hg_deriv.inner ℝ (ha_deriv.const_sub a)
  have h3 := ((hasDerivAt_const t (ψ a)).sub h1).sub h2
  convert h3 using 1
  rw [inner_neg_right, ← neg_sub (a_hat t) a, inner_neg_right, real_inner_comm]
  ring

/-- **Time derivative of Bregman divergence with both arguments moving**:
if `u, w : ℝ → E` are differentiable at `t`, `ψ` is differentiable along `u` and `w`, and
`τ ↦ gradient ψ (w τ)` has derivative `gw'` at `t`, then
`d/dt D_ψ(u(t), w(t)) = ⟪gradient ψ (u t) - gradient ψ (w t), u'⟫ + ⟪w t - u t, gw'⟫`. -/
theorem hasDerivAt_bregmanDivergence_both {ψ : E → ℝ} {u w : ℝ → E}
    {u' w' gw' : E} {t : ℝ}
    (hψ_u : DifferentiableAt ℝ ψ (u t))
    (hψ_w : ∀ τ, DifferentiableAt ℝ ψ (w τ))
    (hu_deriv : HasDerivAt u u' t)
    (hw_deriv : HasDerivAt w w' t)
    (hgw_deriv : HasDerivAt (fun τ ↦ gradient ψ (w τ)) gw' t) :
    HasDerivAt (fun τ ↦ bregmanDivergence ψ (u τ) (w τ))
      (⟪gradient ψ (u t) - gradient ψ (w t), u'⟫ + ⟪w t - u t, gw'⟫) t := by
  have heq : (fun τ ↦ bregmanDivergence ψ (u τ) (w τ)) =
      fun τ ↦ ψ (u τ) - ψ (w τ) - ⟪gradient ψ (w τ), u τ - w τ⟫ := by
    ext τ
    rw [(hψ_w τ).hasGradientAt.hasFDerivAt.bregmanDivergence_eq (u τ),
      InnerProductSpace.toDual_apply_apply]
  rw [heq]
  have h1 : HasDerivAt (fun τ ↦ ψ (u τ)) ⟪gradient ψ (u t), u'⟫ t := by
    have hcomp := hψ_u.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hu_deriv
    change HasDerivAt (fun τ ↦ ψ (u τ))
      (InnerProductSpace.toDual ℝ E (gradient ψ (u t)) u') t at hcomp
    rwa [InnerProductSpace.toDual_apply_apply] at hcomp
  have h2 : HasDerivAt (fun τ ↦ ψ (w τ)) ⟪gradient ψ (w t), w'⟫ t := by
    have hcomp := (hψ_w t).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hw_deriv
    change HasDerivAt (fun τ ↦ ψ (w τ))
      (InnerProductSpace.toDual ℝ E (gradient ψ (w t)) w') t at hcomp
    rwa [InnerProductSpace.toDual_apply_apply] at hcomp
  have h3 : HasDerivAt (fun τ ↦ ⟪gradient ψ (w τ), u τ - w τ⟫)
      (⟪gradient ψ (w t), u' - w'⟫ + ⟪gw', u t - w t⟫) t :=
    hgw_deriv.inner ℝ (hu_deriv.sub hw_deriv)
  have h4 := (h1.sub h2).sub h3
  convert h4 using 1
  rw [inner_sub_left, inner_sub_right, ← neg_sub (w t) (u t), inner_neg_right,
    real_inner_comm gw' (w t - u t)]
  ring

end BregmanTrajectories

/-! ### 4. Symmetric Positive-Definite Matrix Quadratic Forms -/

section QuadForm

variable {p : Type*} [Fintype p]

/-- The quadratic form `xᵀ A x` on `EuclideanSpace ℝ p` for a matrix `A : Matrix p p ℝ`. -/
@[expose]
noncomputable def quadForm (A : Matrix p p ℝ) (x : EuclideanSpace ℝ p) : ℝ :=
  ⟪x, (EuclideanSpace.equiv p ℝ).symm (A.mulVec x.ofLp)⟫

/-- Definitional unfolding of `quadForm`. -/
theorem quadForm_def (A : Matrix p p ℝ) (x : EuclideanSpace ℝ p) :
    quadForm A x = ⟪x, (EuclideanSpace.equiv p ℝ).symm (A.mulVec x.ofLp)⟫ := rfl

@[simp]
theorem quadForm_zero_right (A : Matrix p p ℝ) :
    quadForm A (0 : EuclideanSpace ℝ p) = 0 := by
  simp [quadForm_def]

@[simp]
theorem quadForm_zero_left (x : EuclideanSpace ℝ p) :
    quadForm (0 : Matrix p p ℝ) x = 0 := by
  simp [quadForm_def]

/-- Coordinate sum formula for `quadForm`. -/
theorem quadForm_eq_dotProduct (A : Matrix p p ℝ) (x : EuclideanSpace ℝ p) :
    quadForm A x = star x.ofLp ⬝ᵥ A.mulVec x.ofLp := by
  rw [quadForm_def, PiLp.inner_apply]
  simp only [dotProduct, star_trivial, Matrix.mulVec, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (A *ᵥ x.ofLp) i * x.ofLp i = x.ofLp i * (A *ᵥ x.ofLp) i
  ring

/-- Nonnegativity of `quadForm A x` when `A` is positive semidefinite. -/
theorem quadForm_nonneg {A : Matrix p p ℝ} (hA : A.PosSemidef) (x : EuclideanSpace ℝ p) :
    0 ≤ quadForm A x := by
  rw [quadForm_eq_dotProduct]
  exact hA.dotProduct_mulVec_nonneg x.ofLp

/-- Positive coercivity of `quadForm A x` when `A` is positive definite: there exists `c > 0`
such that `c * ‖x‖^2 ≤ quadForm A x` for all `x`. -/
theorem exists_pos_mul_norm_sq_le_quadForm {A : Matrix p p ℝ} (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ p, c * ‖x‖ ^ 2 ≤ quadForm A x := by
  classical
  by_cases hne : Nonempty p
  · have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ p) 1) := isCompact_sphere 0 1
    have hsp_ne : (Metric.sphere (0 : EuclideanSpace ℝ p) 1).Nonempty := by
      let i0 : p := Classical.arbitrary p
      refine ⟨EuclideanSpace.single i0 (1 : ℝ), ?_⟩
      simp [PiLp.norm_single]
    have hcont : Continuous (quadForm A) := by
      have heq : quadForm A = fun x ↦ ∑ i : p, ∑ j : p, x i * A i j * x j := by
        ext x
        rw [quadForm_eq_dotProduct]
        simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [heq]
      fun_prop
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hcomp.exists_isMinOn hsp_ne hcont.continuousOn
    have hx₀_ne : x₀.ofLp ≠ 0 := by
      intro h0
      have hnorm : ‖x₀‖ = 1 := by simpa [Metric.mem_sphere] using hx₀_mem
      have : x₀ = 0 := by ext i; exact congrFun h0 i
      rw [this, norm_zero] at hnorm
      norm_num at hnorm
    have hc_pos : 0 < quadForm A x₀ := by
      rw [quadForm_eq_dotProduct]
      exact hA.dotProduct_mulVec_pos hx₀_ne
    refine ⟨quadForm A x₀, hc_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · subst hx; simp [quadForm_eq_dotProduct]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : EuclideanSpace ℝ p := ‖x‖⁻¹ • x
      have hy_mem : y ∈ Metric.sphere (0 : EuclideanSpace ℝ p) 1 := by
        simp [y, norm_smul, inv_mul_cancel₀ hxn.ne']
      have hy_le : quadForm A x₀ ≤ quadForm A y := hx₀_min hy_mem
      have hscale : quadForm A y = (‖x‖ ^ 2)⁻¹ * quadForm A x := by
        simp only [quadForm_eq_dotProduct, y, PiLp.smul_apply, smul_eq_mul, star_trivial,
          dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hscale] at hy_le
      have hmul := mul_le_mul_of_nonneg_right hy_le (sq_nonneg ‖x‖)
      have hsimp : (‖x‖ ^ 2)⁻¹ * quadForm A x * ‖x‖ ^ 2 = quadForm A x := by
        rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 hxn.ne'), one_mul]
      linarith
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx0 : x = 0 := by ext i; exact False.elim (hne ⟨i⟩)
    subst hx0
    simp [quadForm_eq_dotProduct]

private lemma inner_mulVec_eq_double_sum (A : Matrix p p ℝ) (x v : EuclideanSpace ℝ p) :
    ⟪x, (EuclideanSpace.equiv p ℝ).symm (A.mulVec v.ofLp)⟫ =
      ∑ i : p, ∑ j : p, x i * A i j * v j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (A *ᵥ v.ofLp) i * x.ofLp i = ∑ j : p, x.ofLp i * A i j * v.ofLp j
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Time derivative of a constant-matrix quadratic form**: if `A` is symmetric (`Aᵀ = A`) and
`x : ℝ → EuclideanSpace ℝ p` has derivative `v` at `t`, then
`d/dt (1/2 * x(t)ᵀ A x(t)) = ⟪x(t), A v⟫`. -/
theorem hasDerivAt_half_quadForm {A : Matrix p p ℝ} (hAsym : Aᵀ = A)
    {x : ℝ → EuclideanSpace ℝ p} {v : EuclideanSpace ℝ p} {t : ℝ}
    (hx : HasDerivAt x v t) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * quadForm A (x τ))
      ⟪x t, (EuclideanSpace.equiv p ℝ).symm (A.mulVec v.ofLp)⟫ t := by
  let L : EuclideanSpace ℝ p →L[ℝ] EuclideanSpace ℝ p :=
    ((EuclideanSpace.equiv p ℝ).symm.toLinearMap.comp
      (A.mulVecLin.comp (EuclideanSpace.equiv p ℝ).toLinearMap)).toContinuousLinearMap
  have hL_apply : ∀ w : EuclideanSpace ℝ p,
      L w = (EuclideanSpace.equiv p ℝ).symm (A.mulVec w.ofLp) := fun _ ↦ rfl
  have hLx : HasDerivAt (fun τ ↦ L (x τ)) (L v) t := L.hasFDerivAt.comp_hasDerivAt t hx
  have hinner : HasDerivAt (fun τ ↦ ⟪x τ, L (x τ)⟫) (⟪x t, L v⟫ + ⟪v, L (x t)⟫) t :=
    hx.inner ℝ hLx
  have hsym : ⟪v, L (x t)⟫ = ⟪x t, L v⟫ := by
    rw [hL_apply, hL_apply, inner_mulVec_eq_double_sum, inner_mulVec_eq_double_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : A j i = A i j := by
      have := congrFun (congrFun hAsym i) j
      simpa [Matrix.transpose_apply] using this
    rw [hij]; ring
  have hq : (fun τ ↦ (1 / 2 : ℝ) * quadForm A (x τ)) = fun τ ↦ (1 / 2 : ℝ) * ⟪x τ, L (x τ)⟫ := by
    ext τ; rfl
  rw [hq]
  refine (hinner.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [hsym, hL_apply]
  ring

/-- **Time derivative of a time-varying symmetric quadratic form**: if `A(t)` is symmetric,
`A` has entrywise derivative `A'` at `t`, and `x` has derivative `v` at `t`, then
`d/dt (1/2 * x(t)ᵀ A(t) x(t)) = ⟪x(t), A(t) v⟫ + 1/2 * x(t)ᵀ A'(t) x(t)`. -/
theorem hasDerivAt_half_quadForm_timeVarying {A A' : ℝ → Matrix p p ℝ}
    {x : ℝ → EuclideanSpace ℝ p} {v : EuclideanSpace ℝ p} {t : ℝ}
    (hAsym : (A t)ᵀ = A t)
    (hA : ∀ i j, HasDerivAt (fun τ ↦ A τ i j) (A' t i j) t)
    (hx : HasDerivAt x v t) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * quadForm (A τ) (x τ))
      (⟪x t, (EuclideanSpace.equiv p ℝ).symm ((A t).mulVec v.ofLp)⟫ +
        (1 / 2 : ℝ) * quadForm (A' t) (x t)) t := by
  have hx_coord : ∀ i : p, HasDerivAt (fun τ ↦ x τ i) (v i) t := fun i ↦ by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hx
    exact h
  have hsum_eq : (fun τ ↦ (1 / 2 : ℝ) * quadForm (A τ) (x τ)) =
      fun τ ↦ (1 / 2 : ℝ) * ∑ i : p, ∑ j : p, x τ i * A τ i j * x τ j := by
    ext τ
    congr 1
    rw [quadForm_def, inner_mulVec_eq_double_sum]
  rw [hsum_eq]
  have hterm : ∀ i j : p, HasDerivAt (fun τ ↦ x τ i * A τ i j * x τ j)
      ((v i * A t i j + x t i * A' t i j) * x t j + x t i * A t i j * v j) t := fun i j ↦
    ((hx_coord i).mul (hA i j)).mul (hx_coord j)
  have hbig : HasDerivAt (fun τ ↦ ∑ i : p, ∑ j : p, x τ i * A τ i j * x τ j)
      (∑ i : p, ∑ j : p,
        ((v i * A t i j + x t i * A' t i j) * x t j + x t i * A t i j * v j)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hterm i j
  refine (hbig.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  have h1 : ⟪x t, (EuclideanSpace.equiv p ℝ).symm ((A t).mulVec v.ofLp)⟫ =
      ∑ i : p, ∑ j : p, x t i * A t i j * v j := inner_mulVec_eq_double_sum (A t) (x t) v
  have h2 : ∑ i : p, ∑ j : p, v i * A t i j * x t j =
      ∑ i : p, ∑ j : p, x t i * A t i j * v j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : A t j i = A t i j := by
      have := congrFun (congrFun hAsym i) j
      simpa [Matrix.transpose_apply] using this
    rw [hij]; ring
  have h3 : quadForm (A' t) (x t) = ∑ i : p, ∑ j : p, x t i * A' t i j * x t j :=
    inner_mulVec_eq_double_sum (A' t) (x t) (x t)
  have hsplit : ∑ i : p, ∑ j : p,
      ((v i * A t i j + x t i * A' t i j) * x t j + x t i * A t i j * v j) =
      (∑ i : p, ∑ j : p, v i * A t i j * x t j) +
      (∑ i : p, ∑ j : p, x t i * A' t i j * x t j) +
      (∑ i : p, ∑ j : p, x t i * A t i j * v j) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hsplit, h1, h2, h3]
  ring

/-- Continuity of `t ↦ quadForm (A t) (w t)` when `A` is entrywise continuous and `w` is
continuous on `s`. -/
theorem continuousOn_quadForm_timeVarying {A : ℝ → Matrix p p ℝ}
    {w : ℝ → EuclideanSpace ℝ p} {s : Set ℝ}
    (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) s)
    (hw : ContinuousOn w s) :
    ContinuousOn (fun t ↦ quadForm (A t) (w t)) s := by
  have heq : (fun t ↦ quadForm (A t) (w t)) =
      fun t ↦ ∑ i : p, ∑ j : p, w t i * A t i j * w t j := by
    ext t
    rw [quadForm_def, inner_mulVec_eq_double_sum]
  rw [heq]
  refine continuousOn_finsetSum Finset.univ fun i _ ↦
    continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
  have hi : ContinuousOn (fun t ↦ w t i) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hw
  have hj : ContinuousOn (fun t ↦ w t j) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hw
  exact (hi.mul (hA i j)).mul hj

/-- Continuity of `t ↦ quadForm A (w t)` for a constant matrix `A` when `w` is continuous on `s`.
-/
theorem continuousOn_quadForm (A : Matrix p p ℝ) {w : ℝ → EuclideanSpace ℝ p} {s : Set ℝ}
    (hw : ContinuousOn w s) :
    ContinuousOn (fun t ↦ quadForm A (w t)) s :=
  continuousOn_quadForm_timeVarying (fun _ _ ↦ continuousOn_const) hw

/-- Derivative of `τ ↦ ‖w τ‖^2` along a differentiable curve `w : ℝ → E` in a real inner product
space. -/
theorem hasDerivAt_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : ℝ → E} {w' : E} {t : ℝ} (hw : HasDerivAt w w' t) :
    HasDerivAt (fun τ ↦ ‖w τ‖ ^ 2) (2 * ⟪w t, w'⟫) t := by
  have hd : HasDerivAt (fun τ ↦ ⟪w τ, w τ⟫) (⟪w t, w'⟫ + ⟪w', w t⟫) t := hw.inner ℝ hw
  have heq : (fun τ ↦ ‖w τ‖ ^ 2) = fun τ ↦ ⟪w τ, w τ⟫ := by
    ext τ; exact (real_inner_self_eq_norm_sq (w τ)).symm
  rw [heq]
  refine hd.congr_deriv ?_
  rw [real_inner_comm w' (w t), two_mul]

/-- Derivative of `τ ↦ (1/2) * ‖w τ‖^2` along a differentiable curve `w : ℝ → E`. -/
theorem hasDerivAt_half_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : ℝ → E} {w' : E} {t : ℝ} (hw : HasDerivAt w w' t) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ‖w τ‖ ^ 2) ⟪w t, w'⟫ t := by
  refine ((hasDerivAt_norm_sq hw).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  ring

end QuadForm

/-! ### 5. Nonlinear Parameterization Predicates -/

section NonlinearParameterization

variable {n p : ℕ}

/-- **Tyukin monotonicity condition** (Assumption 2.2, label: `assmp:tyukin`):
for a dynamics `f : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin p)) → ℝ → ℝ`,
feature vector `α : (EuclideanSpace ℝ (Fin n)) → ℝ → EuclideanSpace ℝ (Fin p)`, true parameters
`a`, and Lipschitz constant `D₁ > 0`, the pair satisfies
`(1) ⟪a_hat - a, α(x, t)⟫ * (f(x, a_hat, t) - f(x, a, t)) ≥ 0` and
`(2) |⟪α(x, t), a_hat - a⟫| ≥ (1 / D₁) * |f(x, a_hat, t) - f(x, a, t)|`. -/
@[expose]
def IsTyukinMonotone
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p))
    (a : EuclideanSpace ℝ (Fin p)) (D₁ : ℝ) : Prop :=
  0 < D₁ ∧
    (∀ x a_hat t, 0 ≤ ⟪a_hat - a, α x t⟫ * (f x a_hat t - f x a t)) ∧
    (∀ x a_hat t, (1 / D₁) * |f x a_hat t - f x a t| ≤ |⟪α x t, a_hat - a⟫|)

theorem isTyukinMonotone_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p))
    (a : EuclideanSpace ℝ (Fin p)) (D₁ : ℝ) :
    IsTyukinMonotone f α a D₁ =
      (0 < D₁ ∧
        (∀ x a_hat t, 0 ≤ ⟪a_hat - a, α x t⟫ * (f x a_hat t - f x a t)) ∧
        (∀ x a_hat t, (1 / D₁) * |f x a_hat t - f x a t| ≤ |⟪α x t, a_hat - a⟫|)) :=
  rfl

theorem isTyukinMonotone_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {α : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {D₁ : ℝ} :
    IsTyukinMonotone f α a D₁ ↔
      0 < D₁ ∧
        (∀ x a_hat t, 0 ≤ ⟪a_hat - a, α x t⟫ * (f x a_hat t - f x a t)) ∧
        (∀ x a_hat t, (1 / D₁) * |f x a_hat t - f x a t| ≤ |⟪α x t, a_hat - a⟫|) :=
  Iff.rfl

/-- Key quadratic consequence of `IsTyukinMonotone`:
`(1 / D₁) * (f(x, a_hat, t) - f(x, a, t))^2 ≤ ⟪a_hat - a, α(x, t)⟫ * (f(x, a_hat, t) - f(x, a, t))`.
-/
theorem IsTyukinMonotone.sq_div_le_mul_inner
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {α : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {D₁ : ℝ}
    (hT : IsTyukinMonotone f α a D₁) (x : EuclideanSpace ℝ (Fin n))
    (a_hat : EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    (1 / D₁) * (f x a_hat t - f x a t) ^ 2 ≤
      ⟪a_hat - a, α x t⟫ * (f x a_hat t - f x a t) := by
  have h1 := hT.2.1 x a_hat t
  have h2 := hT.2.2 x a_hat t
  rw [real_inner_comm] at h2
  have hmul := mul_le_mul_of_nonneg_right h2 (abs_nonneg (f x a_hat t - f x a t))
  rw [mul_assoc, ← sq, sq_abs, ← abs_mul, abs_of_nonneg h1] at hmul
  exact hmul

/-- **Single-layer generalized linear model monotonicity** (Section 2.2, label: `assmp:tyukin`):
any dynamics of the form `f(x, a, t) = λ(x, t) * f_m(x, ⟪φ(x, t), a⟫, t)` with `f_m` monotone
nondecreasing and `L`-Lipschitz in its second argument (`L > 0`) satisfies `IsTyukinMonotone`
with `α(x, t) = λ(x, t) • φ(x, t)` and `D₁ = L`. -/
theorem isTyukinMonotone_of_singleLayer
    {lam : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p)}
    {f_m : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ}
    {L : ℝ} (hL : 0 < L)
    (hmono : ∀ x t u v, u ≤ v → f_m x u t ≤ f_m x v t)
    (hlip : ∀ x t u v, |f_m x u t - f_m x v t| ≤ L * |u - v|)
    (a : EuclideanSpace ℝ (Fin p)) :
    IsTyukinMonotone
      (fun x θ t ↦ lam x t * f_m x ⟪φ x t, θ⟫ t)
      (fun x t ↦ lam x t • φ x t) a L := by
  refine ⟨hL, fun x a_hat t ↦ ?_, fun x a_hat t ↦ ?_⟩
  · have hinner : ⟪a_hat - a, lam x t • φ x t⟫ =
        lam x t * (⟪φ x t, a_hat⟫ - ⟪φ x t, a⟫) := by
      rw [inner_smul_right, real_inner_comm, inner_sub_right]
    rw [hinner, ← mul_sub]
    have hsq : 0 ≤ lam x t ^ 2 := sq_nonneg _
    have hdiff : 0 ≤ (⟪φ x t, a_hat⟫ - ⟪φ x t, a⟫) *
        (f_m x ⟪φ x t, a_hat⟫ t - f_m x ⟪φ x t, a⟫ t) := by
      rcases le_total ⟪φ x t, a⟫ ⟪φ x t, a_hat⟫ with hle | hle
      · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (hmono x t _ _ hle))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
          (sub_nonpos.mpr (hmono x t _ _ hle))
    nlinarith
  · rw [← mul_sub, abs_mul, inner_smul_left, RCLike.conj_to_real, abs_mul, inner_sub_right]
    have h1 := hlip x t ⟪φ x t, a_hat⟫ ⟪φ x t, a⟫
    have h2 : (1 / L) * (|lam x t| * |f_m x ⟪φ x t, a_hat⟫ t - f_m x ⟪φ x t, a⟫ t|) ≤
        (1 / L) * (|lam x t| * (L * |⟪φ x t, a_hat⟫ - ⟪φ x t, a⟫|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (by positivity)
    calc (1 / L) * (|lam x t| * |f_m x ⟪φ x t, a_hat⟫ t - f_m x ⟪φ x t, a⟫ t|)
        ≤ (1 / L) * (|lam x t| * (L * |⟪φ x t, a_hat⟫ - ⟪φ x t, a⟫|)) := h2
      _ = |lam x t| * |⟪φ x t, a_hat⟫ - ⟪φ x t, a⟫| := by field_simp [hL.ne']

/-- **Lower bound assumption for bounded gain forgetting** (Assumption E.1,
label: `assmp:lower_bound`):
`|f(x, a_hat, t) - f(x, a, t)| ≥ D₂ * |⟪α(x, t), a_hat - a⟫|` with `D₂ > 0`. -/
@[expose]
def IsTyukinLowerBounded
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p))
    (a : EuclideanSpace ℝ (Fin p)) (D₂ : ℝ) : Prop :=
  0 < D₂ ∧ ∀ x a_hat t, D₂ * |⟪α x t, a_hat - a⟫| ≤ |f x a_hat t - f x a t|

theorem isTyukinLowerBounded_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p))
    (a : EuclideanSpace ℝ (Fin p)) (D₂ : ℝ) :
    IsTyukinLowerBounded f α a D₂ =
      (0 < D₂ ∧ ∀ x a_hat t, D₂ * |⟪α x t, a_hat - a⟫| ≤ |f x a_hat t - f x a t|) :=
  rfl

theorem isTyukinLowerBounded_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {α : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {D₂ : ℝ} :
    IsTyukinLowerBounded f α a D₂ ↔
      0 < D₂ ∧ ∀ x a_hat t, D₂ * |⟪α x t, a_hat - a⟫| ≤ |f x a_hat t - f x a t| :=
  Iff.rfl

/-- Under both `IsTyukinMonotone` and `IsTyukinLowerBounded`,
`D₂ * ⟪α(x, t), a_hat - a⟫^2 ≤ ⟪a_hat - a, α(x, t)⟫ * (f(x, a_hat, t) - f(x, a, t))`. -/
theorem IsTyukinMonotone.mul_inner_ge_of_lowerBounded
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {α : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {D₁ D₂ : ℝ}
    (hT : IsTyukinMonotone f α a D₁) (hL : IsTyukinLowerBounded f α a D₂)
    (x : EuclideanSpace ℝ (Fin n)) (a_hat : EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    D₂ * ⟪α x t, a_hat - a⟫ ^ 2 ≤
      ⟪a_hat - a, α x t⟫ * (f x a_hat t - f x a t) := by
  have h1 := hT.2.1 x a_hat t
  have h2 := hL.2 x a_hat t
  have hmul := mul_le_mul_of_nonneg_left h2 (abs_nonneg ⟪α x t, a_hat - a⟫)
  have heq1 : |⟪α x t, a_hat - a⟫| * (D₂ * |⟪α x t, a_hat - a⟫|) =
      D₂ * ⟪α x t, a_hat - a⟫ ^ 2 := by
    rw [mul_left_comm, ← sq, sq_abs]
  have heq2 : |⟪α x t, a_hat - a⟫| * |f x a_hat t - f x a t| =
      ⟪a_hat - a, α x t⟫ * (f x a_hat t - f x a t) := by
    rw [real_inner_comm, ← abs_mul, abs_of_nonneg h1]
  linarith

/-- **Trajectory invertibility assumption (Assumption 3.1, label: `assmp:invert`)**:
along a state trajectory `x : ℝ → ℝⁿ`, matching the dynamics at time `t` implies matching the
linear projection `⟪α(x(t), t), θ⟫ = ⟪α(x(t), t), a⟫`. -/
@[expose]
def IsInvertibleOnTrajectory
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ θ t, f (x t) θ t = f (x t) a t → ⟪α (x t) t, θ⟫ = ⟪α (x t) t, a⟫

theorem isInvertibleOnTrajectory_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin p)) :
    IsInvertibleOnTrajectory f α x a =
      (∀ θ t, f (x t) θ t = f (x t) a t → ⟪α (x t) t, θ⟫ = ⟪α (x t) t, a⟫) :=
  rfl

@[simp]
theorem isInvertibleOnTrajectory_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {α : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {a : EuclideanSpace ℝ (Fin p)} :
    IsInvertibleOnTrajectory f α x a ↔
      ∀ θ t, f (x t) θ t = f (x t) a t → ⟪α (x t) t, θ⟫ = ⟪α (x t) t, a⟫ :=
  Iff.rfl

end NonlinearParameterization


end Papers.arxiv_1912_13154
