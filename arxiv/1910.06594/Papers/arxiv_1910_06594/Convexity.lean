module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sunil Tiwari, Masih Fadaki, and Anuj Kumar
Sharma, "Comments on the 'Optimal strategy of deteriorating items with capacity constraints under
two-levels of trade credit policy'", arXiv:1910.06594 (v2), https://arxiv.org/abs/1910.06594.
Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Deriv
public import Papers.arxiv_1910_06594.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Convexity, Decision Rule, and Benchmark Analysis for Case 2 Cost

This module establishes the first- and second-order calculus, convexity, strict convexity, boundary
decision rule, interior global minimizer existence, and numerical benchmark analysis for the
capacity-exceeding Case 2 annual cost function $TC_3(T)$
(`Papers.arxiv_1910_06594.DeterioratingInventory.totalCost3`) in the two-level trade-credit
deteriorating inventory model of `arXiv:1910.06594v2`.

## Main declarations

- `Papers.arxiv_1910_06594.DeterioratingInventory.auxCubic_eq_sum`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.hasDerivAt_auxCubic`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_auxCubic`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_auxCubic_pos`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.strictMonoOn_auxCubic`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.auxCubic_pos`:
  exact derivative, strict monotonicity on $[0, \infty)$, and strict positivity on $(0, \infty)$
  for the auxiliary cubic $f(T) = T^2 + N^2 + I_e(N^2 - T^2 + 2 T^3)$.
- `Papers.arxiv_1910_06594.DeterioratingInventory.hasDerivAt_baseCost3`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_baseCost3`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.hasDerivAt_deriv_baseCost3`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_deriv_baseCost3`: exact first and second
  derivatives of the non-interest cost component `baseCost3`.
- `Papers.arxiv_1910_06594.DeterioratingInventory.hasDerivAt_interestEarnedCase2`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_interestEarnedCase2`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_deriv_interestEarnedCase2`: exact first and
  second derivatives of the Case 2 annual interest earned `interestEarnedCase2`.
- `Papers.arxiv_1910_06594.DeterioratingInventory.hasDerivAt_totalCost3`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_totalCost3`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_deriv_totalCost3_eq_baseCost3_add`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_deriv_totalCost3_nonneg`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_deriv_totalCost3_pos`: exact derivatives
  and second-derivative positivity for `totalCost3`.
- `Papers.arxiv_1910_06594.DeterioratingInventory.convexOn_totalCost3`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.strictConvexOn_totalCost3`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.convexOn_totalCost3_Ioc_delays`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.convexOn_totalCost3_Ioc_depletion`: convexity and
  strict convexity of $TC_3(T)$ on $(0, \infty)$ and on the Case 2 subintervals $(N, M]$ and
  $(T_a, M]$.
- `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_totalCost3_at_supplierDelay`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_totalCost3_at_supplierDelay_pos_iff`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_totalCost3_at_supplierDelay_neg_iff`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_totalCost3_sub_paperTotalCost3Deriv`,
  `DeterioratingInventory.deriv_deriv_totalCost3_sub_paperTotalCost3SecondDeriv`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.existsUnique_minimizer_totalCost3_of_sign_change`:
  exact boundary slope characterization $TC_3'(M) = \frac{\Delta_3}{(\theta M)^2}$, algebraic
  differences with the printed derivative formulas, and unique global minimizer in $(N, M)$ under
  boundary sign change.
- `Papers.arxiv_1910_06594.DeterioratingInventory.benchmark_configuration1_ordering`,
  `DeterioratingInventory.benchmark_decisionDelta3_pos_and_paperDecisionDelta3_neg`,
  `DeterioratingInventory.benchmark_deriv_totalCost3_ne_paperTotalCost3Deriv`,
  `DeterioratingInventory.benchmark_secondDeriv_totalCost3_ne_paperTotalCost3SecondDeriv`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.benchmark_deriv_auxCubic_ne_printed`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.benchmark_exists_unique_minimizer_in_case2`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.benchmark_reported_point_not_minimizer`: exact
  verification and comparison on the Section 5 Row 3 parameter set.

## Source correspondence

- Source preprint: `arXiv:1910.06594v2` (`Optimal_Inventory.tex`):
  - Section 3.3, Lemma 3.2 and Eq. (8):
    `Papers.arxiv_1910_06594.DeterioratingInventory.auxCubic_eq_sum`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.hasDerivAt_auxCubic`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_auxCubic`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_auxCubic_pos`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.strictMonoOn_auxCubic`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.auxCubic_pos`.
  - Section 3.3, Theorem 3.1 and Eq. (7):
    `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_totalCost3`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_deriv_totalCost3_eq_baseCost3_add`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_deriv_totalCost3_nonneg`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_deriv_totalCost3_pos`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.convexOn_totalCost3`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.strictConvexOn_totalCost3`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.convexOn_totalCost3_Ioc_delays`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.convexOn_totalCost3_Ioc_depletion`.
  - Section 4 (Updated Decision rule):
    `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_totalCost3_at_supplierDelay`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_totalCost3_at_supplierDelay_pos_iff`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_totalCost3_at_supplierDelay_neg_iff`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_totalCost3_sub_paperTotalCost3Deriv`,
    `DeterioratingInventory.deriv_deriv_totalCost3_sub_paperTotalCost3SecondDeriv`,
    `DeterioratingInventory.existsUnique_minimizer_totalCost3_of_sign_change`.
  - Section 5, Table 1 (Row 3 benchmark):
    `Papers.arxiv_1910_06594.DeterioratingInventory.benchmark_configuration1_ordering`,
    `DeterioratingInventory.benchmark_decisionDelta3_pos_and_paperDecisionDelta3_neg`,
    `DeterioratingInventory.benchmark_deriv_totalCost3_ne_paperTotalCost3Deriv`,
    `DeterioratingInventory.benchmark_secondDeriv_totalCost3_ne_paperTotalCost3SecondDeriv`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.benchmark_deriv_auxCubic_ne_printed`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.benchmark_exists_unique_minimizer_in_case2`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.benchmark_reported_point_not_minimizer`.
-/

public section

namespace Papers.arxiv_1910_06594.DeterioratingInventory

open Real

/-! ### Part 1: Auxiliary cubic positivity -/

/-- Regrouping of `Papers.arxiv_1910_06594.DeterioratingInventory.auxCubic` into powers of `T` and
`N` with coefficients nonnegative whenever `0 ≤ Ie ≤ 1`. -/
theorem auxCubic_eq_sum (N Ie T : ℝ) :
    auxCubic N Ie T = (1 - Ie) * T ^ 2 + (1 + Ie) * N ^ 2 + 2 * Ie * T ^ 3 := by
  rw [auxCubic_def]
  ring

/-- Exact derivative of `Papers.arxiv_1910_06594.DeterioratingInventory.auxCubic` with respect to
cycle length `T`. -/
theorem hasDerivAt_auxCubic (N Ie T : ℝ) :
    HasDerivAt (auxCubic N Ie) (2 * T * (1 - Ie) + 6 * Ie * T ^ 2) T := by
  have hfun : auxCubic N Ie = fun t ↦ (1 - Ie) * t ^ 2 + (1 + Ie) * N ^ 2 + 2 * Ie * t ^ 3 :=
    funext (auxCubic_eq_sum N Ie)
  rw [hfun]
  have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - Ie) * t ^ 2) ((1 - Ie) * (2 * T ^ (2 - 1) * 1)) T :=
    ((hasDerivAt_id T).pow 2).const_mul (1 - Ie)
  have hd2 : HasDerivAt (fun _ : ℝ ↦ (1 + Ie) * N ^ 2) 0 T :=
    hasDerivAt_const T ((1 + Ie) * N ^ 2)
  have hd3 : HasDerivAt (fun t : ℝ ↦ 2 * Ie * t ^ 3) (2 * Ie * (3 * T ^ (3 - 1) * 1)) T :=
    ((hasDerivAt_id T).pow 3).const_mul (2 * Ie)
  convert (hd1.add hd2).add hd3 using 1
  ring

/-- Explicit formula for the derivative of
`Papers.arxiv_1910_06594.DeterioratingInventory.auxCubic`. -/
theorem deriv_auxCubic (N Ie T : ℝ) :
    deriv (auxCubic N Ie) T = 2 * T * (1 - Ie) + 6 * Ie * T ^ 2 :=
  (hasDerivAt_auxCubic N Ie T).deriv

/-- For positive cycle length `0 < T` and interest rate `0 ≤ Ie < 1`, the derivative of
`Papers.arxiv_1910_06594.DeterioratingInventory.auxCubic` is strictly positive. -/
theorem deriv_auxCubic_pos {N Ie T : ℝ} (hT : 0 < T) (hIe₀ : 0 ≤ Ie) (hIe₁ : Ie < 1) :
    0 < deriv (auxCubic N Ie) T := by
  rw [deriv_auxCubic]
  have h1 : 0 < 2 * T * (1 - Ie) := mul_pos (mul_pos zero_lt_two hT) (sub_pos.mpr hIe₁)
  have h2 : 0 ≤ 6 * Ie * T ^ 2 := by positivity
  linarith

/-- For `0 ≤ Ie < 1`, `Papers.arxiv_1910_06594.DeterioratingInventory.auxCubic` is strictly
increasing on `[0, ∞)`. -/
theorem strictMonoOn_auxCubic {N Ie : ℝ} (hIe₀ : 0 ≤ Ie) (hIe₁ : Ie < 1) :
    StrictMonoOn (auxCubic N Ie) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ fun t ht ↦ ?_
  · have hdiff : Differentiable ℝ (auxCubic N Ie) :=
      fun t ↦ (hasDerivAt_auxCubic N Ie t).differentiableAt
    exact hdiff.continuous.continuousOn
  · rw [interior_Ici] at ht
    exact deriv_auxCubic_pos ht hIe₀ hIe₁

/-- For positive cycle length `0 < T` and interest rate `0 ≤ Ie ≤ 1`,
`Papers.arxiv_1910_06594.DeterioratingInventory.auxCubic` is strictly positive for any customer
credit period `N`. -/
theorem auxCubic_pos {N Ie T : ℝ} (hT : 0 < T) (hIe₀ : 0 ≤ Ie) (hIe₁ : Ie ≤ 1) :
    0 < auxCubic N Ie T := by
  rw [auxCubic_eq_sum]
  rcases eq_or_lt_of_le hIe₁ with rfl | hlt
  · have hT3 : 0 < T ^ 3 := by positivity
    have hN2 : 0 ≤ N ^ 2 := sq_nonneg N
    linarith
  · have h1 : 0 < (1 - Ie) * T ^ 2 := mul_pos (sub_pos.mpr hlt) (sq_pos_of_pos hT)
    have h2 : 0 ≤ (1 + Ie) * N ^ 2 := by positivity
    have h3 : 0 ≤ 2 * Ie * T ^ 3 := by positivity
    linarith

/-! ### Part 2: First and second derivatives and convexity of Case 2 cost -/

private lemma hasDerivAt_mul_exp_sub_exp_add_one (t : ℝ) :
    HasDerivAt (fun x ↦ x * exp x - exp x + 1) (t * exp t) t := by
  have hd : HasDerivAt (fun x ↦ x * exp x) (1 * exp t + t * exp t) t :=
    (hasDerivAt_id t).mul (hasDerivAt_exp t)
  convert (hd.sub (hasDerivAt_exp t)).add (hasDerivAt_const t 1) using 1
  ring

private lemma strictMonoOn_mul_exp_sub_exp_add_one :
    StrictMonoOn (fun x ↦ x * exp x - exp x + 1) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ fun t ht ↦ ?_
  · have hdiff : Differentiable ℝ (fun x ↦ x * exp x - exp x + 1) :=
      fun x ↦ (hasDerivAt_mul_exp_sub_exp_add_one x).differentiableAt
    exact hdiff.continuous.continuousOn
  · rw [interior_Ici] at ht
    rw [(hasDerivAt_mul_exp_sub_exp_add_one t).deriv]
    exact mul_pos ht (exp_pos t)

private lemma mul_exp_sub_exp_add_one_nonneg {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ v * exp v - exp v + 1 := by
  have hmono := strictMonoOn_mul_exp_sub_exp_add_one.monotoneOn
  have h := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hv hv
  simpa using h

private lemma quad_mul_exp_sub_two_pos {u : ℝ} (hu : 0 < u) :
    0 < (u ^ 2 - 2 * u + 2) * exp u - 2 := by
  let g : ℝ → ℝ := fun t ↦ (t ^ 2 - 2 * t + 2) * exp t - 2
  have hg_deriv : ∀ t, HasDerivAt g (t ^ 2 * exp t) t := by
    intro t
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 2 * x + 2) (2 * t ^ (2 - 1) * 1 - 2 * 1 + 0) t :=
      (((hasDerivAt_id' t).pow 2).sub ((hasDerivAt_id' t).const_mul 2)).add (hasDerivAt_const t 2)
    exact ((hp.mul (hasDerivAt_exp t)).sub (hasDerivAt_const t 2)).congr_deriv (by ring)
  have hdiff : Differentiable ℝ g := fun x ↦ (hg_deriv x).differentiableAt
  have hmono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hdiff.continuous.continuousOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hg_deriv t).deriv]
    exact mul_pos (sq_pos_of_pos ht) (exp_pos t)
  have h0 : g 0 = 0 := by
    dsimp [g]
    norm_num
  have hlt := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (le_of_lt hu) hu
  rwa [h0] at hlt

private lemma mul_depletionTime_nonneg {D θ W : ℝ} (hD : 0 < D) (hθ : 0 < θ) (hW : 0 ≤ W) :
    0 ≤ θ * depletionTime D θ W := by
  rw [← exp_le_exp, exp_zero, exp_mul_depletionTime hD hθ hW]
  have hdiv : 0 ≤ θ * W / D := div_nonneg (mul_nonneg hθ.le hW) hD.le
  linarith

/-- Exact first derivative of `Papers.arxiv_1910_06594.DeterioratingInventory.baseCost3` with
respect to cycle length `T` away from `T = 0`. -/
theorem hasDerivAt_baseCost3 {A D k c θ h W T : ℝ}
    (hD : 0 < D) (hθ : 0 < θ) (hW : 0 ≤ W) (hT : T ≠ 0) :
    HasDerivAt (baseCost3 A D k c θ h W)
      (1 / (θ * T) ^ 2 *
        (-θ ^ 2 * A + D * (k + c * θ) * (θ * T * exp (θ * T) - exp (θ * T) + 1) -
          D * (k - h) *
            (θ * depletionTime D θ W * exp (θ * depletionTime D θ W) -
              exp (θ * depletionTime D θ W) + 1)))
      T := by
  let Ta := depletionTime D θ W
  have hexpTa : exp (θ * Ta) = θ * W / D + 1 := exp_mul_depletionTime hD hθ hW
  have hθne : θ ≠ 0 := hθ.ne'
  have hDne : D ≠ 0 := hD.ne'
  have hdenom : θ ^ 2 * T ≠ 0 := mul_ne_zero (pow_ne_zero 2 hθne) hT
  have hW_eq : W = D * (exp (θ * Ta) - 1) / θ := by
    rw [hexpTa]
    field_simp
    ring
  have hfun : baseCost3 A D k c θ h W = fun t ↦
      A / t + (D * (k + c * θ) * (exp (θ * t) - θ * t - 1)) / (θ ^ 2 * t) -
        ((k - h) * (D * (exp (θ * Ta) - θ * Ta - 1) + θ ^ 2 * W * (t - Ta))) / (θ ^ 2 * t) := by
    ext t
    rw [baseCost3_def]
    ring
  rw [hfun]
  have hd1 : HasDerivAt (fun t : ℝ ↦ A / t) ((0 * T - A * 1) / T ^ 2) T :=
    (hasDerivAt_const T A).div (hasDerivAt_id' T) hT
  have hd_exp : HasDerivAt (fun t : ℝ ↦ exp (θ * t) - θ * t - 1)
      (exp (θ * T) * (θ * 1) - θ * 1 - 0) T :=
    ((((hasDerivAt_id' T).const_mul θ).exp).sub ((hasDerivAt_id' T).const_mul θ)).sub
      (hasDerivAt_const T 1)
  have hd2 := (hd_exp.const_mul (D * (k + c * θ))).div
    ((hasDerivAt_id' T).const_mul (θ ^ 2)) hdenom
  have hd_lin : HasDerivAt
      (fun t : ℝ ↦ D * (exp (θ * Ta) - θ * Ta - 1) + θ ^ 2 * W * (t - Ta))
      (0 + θ ^ 2 * W * (1 - 0)) T :=
    (hasDerivAt_const T _).add
      (((hasDerivAt_id' T).sub (hasDerivAt_const T Ta)).const_mul (θ ^ 2 * W))
  have hd3 := (hd_lin.const_mul (k - h)).div ((hasDerivAt_id' T).const_mul (θ ^ 2)) hdenom
  refine ((hd1.add hd2).sub hd3).congr_deriv ?_
  change _ = 1 / (θ * T) ^ 2 *
    (-θ ^ 2 * A + D * (k + c * θ) * (θ * T * exp (θ * T) - exp (θ * T) + 1) -
      D * (k - h) * (θ * Ta * exp (θ * Ta) - exp (θ * Ta) + 1))
  rw [hW_eq]
  field_simp
  ring

/-- Explicit first-derivative formula for
`Papers.arxiv_1910_06594.DeterioratingInventory.baseCost3`. -/
theorem deriv_baseCost3 {A D k c θ h W T : ℝ}
    (hD : 0 < D) (hθ : 0 < θ) (hW : 0 ≤ W) (hT : T ≠ 0) :
    deriv (baseCost3 A D k c θ h W) T =
      1 / (θ * T) ^ 2 *
        (-θ ^ 2 * A + D * (k + c * θ) * (θ * T * exp (θ * T) - exp (θ * T) + 1) -
          D * (k - h) *
            (θ * depletionTime D θ W * exp (θ * depletionTime D θ W) -
              exp (θ * depletionTime D θ W) + 1)) :=
  (hasDerivAt_baseCost3 hD hθ hW hT).deriv

/-- Exact derivative of `deriv (baseCost3 A D k c θ h W)` at `0 < T`. -/
theorem hasDerivAt_deriv_baseCost3 {A D k c θ h W T : ℝ}
    (hD : 0 < D) (hθ : 0 < θ) (hW : 0 ≤ W) (hT : 0 < T) :
    HasDerivAt (deriv (baseCost3 A D k c θ h W))
      (2 * A / T ^ 3 +
        D * (k + c * θ) / (θ ^ 2 * T ^ 3) *
          (θ ^ 2 * T ^ 2 * exp (θ * T) - 2 * θ * T * exp (θ * T) + 2 * exp (θ * T) - 2) +
        2 * D * (k - h) / (θ ^ 2 * T ^ 3) *
          (θ * depletionTime D θ W * exp (θ * depletionTime D θ W) -
            exp (θ * depletionTime D θ W) + 1))
      T := by
  let Ta := depletionTime D θ W
  let C := D * (k - h) * (θ * Ta * exp (θ * Ta) - exp (θ * Ta) + 1)
  let g : ℝ → ℝ := fun t ↦
    (-θ ^ 2 * A + D * (k + c * θ) * (θ * t * exp (θ * t) - exp (θ * t) + 1) - C) / (θ ^ 2 * t ^ 2)
  have hθne : θ ≠ 0 := hθ.ne'
  have hTne : T ≠ 0 := hT.ne'
  have hdenom : θ ^ 2 * T ^ 2 ≠ 0 := by positivity
  have hev : deriv (baseCost3 A D k c θ h W) =ᶠ[nhds T] g := by
    filter_upwards [Ioi_mem_nhds hT] with t ht
    rw [deriv_baseCost3 hD hθ hW ht.ne']
    dsimp [g, C, Ta]
    ring
  have hd_inner : HasDerivAt (fun t : ℝ ↦ θ * t * exp (θ * t) - exp (θ * t) + 1)
      (θ ^ 2 * T * exp (θ * T)) T := by
    have hcomp : HasDerivAt (fun t : ℝ ↦ θ * t * exp (θ * t) - exp (θ * t) + 1)
        (θ * T * exp (θ * T) * (θ * 1)) T :=
      (hasDerivAt_mul_exp_sub_exp_add_one (θ * T)).comp T ((hasDerivAt_id' T).const_mul θ)
    exact hcomp.congr_deriv (by ring)
  have hd_num : HasDerivAt
      (fun t : ℝ ↦ -θ ^ 2 * A + D * (k + c * θ) * (θ * t * exp (θ * t) - exp (θ * t) + 1) - C)
      (0 + D * (k + c * θ) * (θ ^ 2 * T * exp (θ * T)) - 0) T :=
    ((hasDerivAt_const T (-θ ^ 2 * A)).add (hd_inner.const_mul (D * (k + c * θ)))).sub
      (hasDerivAt_const T C)
  have hd_den : HasDerivAt (fun t : ℝ ↦ θ ^ 2 * t ^ 2) (θ ^ 2 * (2 * T ^ (2 - 1) * 1)) T :=
    ((hasDerivAt_id' T).pow 2).const_mul (θ ^ 2)
  have hdg : HasDerivAt g _ T := hd_num.div hd_den hdenom
  refine (hdg.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp [C, Ta]
  field_simp
  ring

/-- Explicit second-derivative formula for
`Papers.arxiv_1910_06594.DeterioratingInventory.baseCost3` on `0 < T`. -/
theorem deriv_deriv_baseCost3 {A D k c θ h W T : ℝ}
    (hD : 0 < D) (hθ : 0 < θ) (hW : 0 ≤ W) (hT : 0 < T) :
    deriv (deriv (baseCost3 A D k c θ h W)) T =
      2 * A / T ^ 3 +
        D * (k + c * θ) / (θ ^ 2 * T ^ 3) *
          (θ ^ 2 * T ^ 2 * exp (θ * T) - 2 * θ * T * exp (θ * T) + 2 * exp (θ * T) - 2) +
        2 * D * (k - h) / (θ ^ 2 * T ^ 3) *
          (θ * depletionTime D θ W * exp (θ * depletionTime D θ W) -
            exp (θ * depletionTime D θ W) + 1) :=
  (hasDerivAt_deriv_baseCost3 hD hθ hW hT).deriv

/-- Exact first derivative of `Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedCase2`
away from `T = 0`. -/
theorem hasDerivAt_interestEarnedCase2 {s D Ie N M T : ℝ} (hT : T ≠ 0) :
    HasDerivAt (interestEarnedCase2 s D Ie N M)
      (D * s * Ie / (2 * T ^ 2) * ((N ^ 2 - T ^ 2) + Ie * (M * (N ^ 2 + T ^ 2) - 2 * T ^ 3)))
      T := by
  have hfun : interestEarnedCase2 s D Ie N M = fun t ↦
      (s * D * Ie * (t ^ 2 - N ^ 2) +
        (2 * s * D * t + s * D * (t ^ 2 - N ^ 2) * Ie) * Ie * (M - t)) / (2 * t) :=
    funext (interestEarnedCase2_def s D Ie N M)
  rw [hfun]
  have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2 - N ^ 2) (2 * T ^ (2 - 1) * 1 - 0) T :=
    ((hasDerivAt_id' T).pow 2).sub (hasDerivAt_const T (N ^ 2))
  have hd_left : HasDerivAt (fun t : ℝ ↦ 2 * s * D * t + s * D * (t ^ 2 - N ^ 2) * Ie)
      (2 * s * D * 1 + s * D * (2 * T ^ (2 - 1) * 1 - 0) * Ie) T :=
    ((hasDerivAt_id' T).const_mul (2 * s * D)).add ((hd_sq.const_mul (s * D)).mul_const Ie)
  have hd_sub : HasDerivAt (fun t : ℝ ↦ M - t) (0 - 1) T :=
    (hasDerivAt_const T M).sub (hasDerivAt_id' T)
  have hd_num := (hd_sq.const_mul (s * D * Ie)).add ((hd_left.mul_const Ie).mul hd_sub)
  have hd_den : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 * 1) T := (hasDerivAt_id' T).const_mul 2
  have h2T : 2 * T ≠ 0 := mul_ne_zero two_ne_zero hT
  refine (hd_num.div hd_den h2T).congr_deriv ?_
  dsimp
  field_simp
  ring

/-- Explicit first-derivative formula for
`Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedCase2`. -/
theorem deriv_interestEarnedCase2 {s D Ie N M T : ℝ} (hT : T ≠ 0) :
    deriv (interestEarnedCase2 s D Ie N M) T =
      D * s * Ie / (2 * T ^ 2) * ((N ^ 2 - T ^ 2) + Ie * (M * (N ^ 2 + T ^ 2) - 2 * T ^ 3)) :=
  (hasDerivAt_interestEarnedCase2 hT).deriv

private lemma hasDerivAt_deriv_interestEarnedCase2 {s D Ie N M T : ℝ} (hT : 0 < T) :
    HasDerivAt (deriv (interestEarnedCase2 s D Ie N M))
      (-(D * s * Ie / T ^ 3 * (N ^ 2 + Ie * (T ^ 3 + M * N ^ 2)))) T := by
  let g : ℝ → ℝ := fun t ↦
    (D * s * Ie * ((N ^ 2 - t ^ 2) + Ie * (M * (N ^ 2 + t ^ 2) - 2 * t ^ 3))) / (2 * t ^ 2)
  have hTne : T ≠ 0 := hT.ne'
  have hdenom : 2 * T ^ 2 ≠ 0 := by positivity
  have hev : deriv (interestEarnedCase2 s D Ie N M) =ᶠ[nhds T] g := by
    filter_upwards [Ioi_mem_nhds hT] with t ht
    rw [deriv_interestEarnedCase2 ht.ne']
    dsimp [g]
    ring
  have hd1 : HasDerivAt (fun t : ℝ ↦ N ^ 2 - t ^ 2) (0 - 2 * T ^ (2 - 1) * 1) T :=
    (hasDerivAt_const T (N ^ 2)).sub ((hasDerivAt_id' T).pow 2)
  have hd2 : HasDerivAt (fun t : ℝ ↦ N ^ 2 + t ^ 2) (0 + 2 * T ^ (2 - 1) * 1) T :=
    (hasDerivAt_const T (N ^ 2)).add ((hasDerivAt_id' T).pow 2)
  have hd3 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 3) (2 * (3 * T ^ (3 - 1) * 1)) T :=
    ((hasDerivAt_id' T).pow 3).const_mul 2
  have hd_num := (hd1.add (((hd2.const_mul M).sub hd3).const_mul Ie)).const_mul (D * s * Ie)
  have hd_den : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (2 * (2 * T ^ (2 - 1) * 1)) T :=
    ((hasDerivAt_id' T).pow 2).const_mul 2
  refine ((hd_num.div hd_den hdenom).congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp [g]
  field_simp
  ring

/-- Explicit second-derivative formula for
`Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedCase2` on `0 < T`. -/
theorem deriv_deriv_interestEarnedCase2 {s D Ie N M T : ℝ} (hT : 0 < T) :
    deriv (deriv (interestEarnedCase2 s D Ie N M)) T =
      -(D * s * Ie / T ^ 3 * (N ^ 2 + Ie * (T ^ 3 + M * N ^ 2))) :=
  (hasDerivAt_deriv_interestEarnedCase2 hT).deriv

/-- Exact first derivative of `Papers.arxiv_1910_06594.DeterioratingInventory.totalCost3` on
`0 < T`. -/
theorem hasDerivAt_totalCost3 {A D k c θ h W s Ie N M T : ℝ}
    (hD : 0 < D) (hθ : 0 < θ) (hW : 0 ≤ W) (hT : 0 < T) :
    HasDerivAt (totalCost3 A D k c θ h W s Ie N M)
      (1 / (θ * T) ^ 2 *
          (-θ ^ 2 * A + D * (k + c * θ) * (θ * T * exp (θ * T) - exp (θ * T) + 1) -
            D * (k - h) *
              (θ * depletionTime D θ W * exp (θ * depletionTime D θ W) -
                exp (θ * depletionTime D θ W) + 1)) -
        D * s * Ie / (2 * T ^ 2) * ((N ^ 2 - T ^ 2) + Ie * (M * (N ^ 2 + T ^ 2) - 2 * T ^ 3)))
      T := by
  have hfun : totalCost3 A D k c θ h W s Ie N M =
      fun t ↦ baseCost3 A D k c θ h W t - interestEarnedCase2 s D Ie N M t :=
    funext (totalCost3_def A D k c θ h W s Ie N M)
  rw [hfun]
  exact (hasDerivAt_baseCost3 hD hθ hW hT.ne').sub (hasDerivAt_interestEarnedCase2 hT.ne')

/-- Explicit first-derivative formula for
`Papers.arxiv_1910_06594.DeterioratingInventory.totalCost3` on `0 < T`. -/
theorem deriv_totalCost3 {A D k c θ h W s Ie N M T : ℝ}
    (hD : 0 < D) (hθ : 0 < θ) (hW : 0 ≤ W) (hT : 0 < T) :
    deriv (totalCost3 A D k c θ h W s Ie N M) T =
      1 / (θ * T) ^ 2 *
          (-θ ^ 2 * A + D * (k + c * θ) * (θ * T * exp (θ * T) - exp (θ * T) + 1) -
            D * (k - h) *
              (θ * depletionTime D θ W * exp (θ * depletionTime D θ W) -
                exp (θ * depletionTime D θ W) + 1)) -
        D * s * Ie / (2 * T ^ 2) * ((N ^ 2 - T ^ 2) + Ie * (M * (N ^ 2 + T ^ 2) - 2 * T ^ 3)) :=
  (hasDerivAt_totalCost3 hD hθ hW hT).deriv

private lemma hasDerivAt_deriv_totalCost3 {A D k c θ h W s Ie N M T : ℝ}
    (hD : 0 < D) (hθ : 0 < θ) (hW : 0 ≤ W) (hT : 0 < T) :
    HasDerivAt (deriv (totalCost3 A D k c θ h W s Ie N M))
      (deriv (deriv (baseCost3 A D k c θ h W)) T +
        D * s * Ie / T ^ 3 * (N ^ 2 + Ie * (T ^ 3 + M * N ^ 2)))
      T := by
  have hev : deriv (totalCost3 A D k c θ h W s Ie N M) =ᶠ[nhds T]
      fun t ↦ deriv (baseCost3 A D k c θ h W) t - deriv (interestEarnedCase2 s D Ie N M) t := by
    filter_upwards [Ioi_mem_nhds hT] with t ht
    rw [deriv_totalCost3 hD hθ hW ht, deriv_baseCost3 hD hθ hW ht.ne',
      deriv_interestEarnedCase2 ht.ne']
  have hd_base : HasDerivAt (deriv (baseCost3 A D k c θ h W))
      (deriv (deriv (baseCost3 A D k c θ h W)) T) T := by
    rw [deriv_deriv_baseCost3 hD hθ hW hT]
    exact hasDerivAt_deriv_baseCost3 hD hθ hW hT
  have hd_sub := hd_base.sub (hasDerivAt_deriv_interestEarnedCase2 (s := s) (D := D)
    (Ie := Ie) (N := N) (M := M) hT)
  refine (hd_sub.congr_of_eventuallyEq hev).congr_deriv ?_
  ring

/-- Decomposition of the second derivative of
`Papers.arxiv_1910_06594.DeterioratingInventory.totalCost3` on `0 < T` into the second derivative
of `baseCost3` plus the Case 2 interest-earned curvature term. -/
theorem deriv_deriv_totalCost3_eq_baseCost3_add {A D k c θ h W s Ie N M T : ℝ}
    (hD : 0 < D) (hθ : 0 < θ) (hW : 0 ≤ W) (hT : 0 < T) :
    deriv (deriv (totalCost3 A D k c θ h W s Ie N M)) T =
      deriv (deriv (baseCost3 A D k c θ h W)) T +
        D * s * Ie / T ^ 3 * (N ^ 2 + Ie * (T ^ 3 + M * N ^ 2)) :=
  (hasDerivAt_deriv_totalCost3 hD hθ hW hT).deriv

/-- Under nonnegative cost and credit parameters with `h ≤ k` and `0 < D`, `0 < θ`, `0 < T`, the
second derivative of `Papers.arxiv_1910_06594.DeterioratingInventory.totalCost3` is nonnegative. -/
theorem deriv_deriv_totalCost3_nonneg {A D k c θ h W s Ie N M T : ℝ}
    (hA : 0 ≤ A) (hD : 0 < D) (hθ : 0 < θ) (hc : 0 ≤ c) (hh : 0 ≤ h) (hkh : h ≤ k)
    (hW : 0 ≤ W) (hs : 0 ≤ s) (hIe : 0 ≤ Ie) (hM : 0 ≤ M) (hT : 0 < T) :
    0 ≤ deriv (deriv (totalCost3 A D k c θ h W s Ie N M)) T := by
  rw [deriv_deriv_totalCost3_eq_baseCost3_add hD hθ hW hT, deriv_deriv_baseCost3 hD hθ hW hT]
  have hk : 0 ≤ k := le_trans hh hkh
  have hkh_sub : 0 ≤ k - h := sub_nonneg.mpr hkh
  have h1 : 0 ≤ 2 * A / T ^ 3 := by positivity
  have hquad_pos := quad_mul_exp_sub_two_pos (mul_pos hθ hT)
  have hquad_eq : ((θ * T) ^ 2 - 2 * (θ * T) + 2) * exp (θ * T) - 2 =
      θ ^ 2 * T ^ 2 * exp (θ * T) - 2 * θ * T * exp (θ * T) + 2 * exp (θ * T) - 2 := by
    ring
  rw [hquad_eq] at hquad_pos
  have h2 : 0 ≤ D * (k + c * θ) / (θ ^ 2 * T ^ 3) *
      (θ ^ 2 * T ^ 2 * exp (θ * T) - 2 * θ * T * exp (θ * T) + 2 * exp (θ * T) - 2) :=
    mul_nonneg (by positivity) hquad_pos.le
  have hTa_term : 0 ≤ θ * depletionTime D θ W * exp (θ * depletionTime D θ W) -
      exp (θ * depletionTime D θ W) + 1 :=
    mul_exp_sub_exp_add_one_nonneg (mul_depletionTime_nonneg hD hθ hW)
  have h3 : 0 ≤ 2 * D * (k - h) / (θ ^ 2 * T ^ 3) *
      (θ * depletionTime D θ W * exp (θ * depletionTime D θ W) -
        exp (θ * depletionTime D θ W) + 1) :=
    mul_nonneg (by positivity) hTa_term
  have h4 : 0 ≤ D * s * Ie / T ^ 3 * (N ^ 2 + Ie * (T ^ 3 + M * N ^ 2)) := by positivity
  linarith

/-- When the ordering cost is strictly positive (`0 < A`), the second derivative of
`Papers.arxiv_1910_06594.DeterioratingInventory.totalCost3` is strictly positive for all
`0 < T`. -/
theorem deriv_deriv_totalCost3_pos {A D k c θ h W s Ie N M T : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hθ : 0 < θ) (hc : 0 ≤ c) (hh : 0 ≤ h) (hkh : h ≤ k)
    (hW : 0 ≤ W) (hs : 0 ≤ s) (hIe : 0 ≤ Ie) (hM : 0 ≤ M) (hT : 0 < T) :
    0 < deriv (deriv (totalCost3 A D k c θ h W s Ie N M)) T := by
  have h0 := deriv_deriv_totalCost3_nonneg (A := 0) (D := D) (k := k) (c := c) (θ := θ) (h := h)
    (W := W) (s := s) (Ie := Ie) (N := N) (M := M) le_rfl hD hθ hc hh hkh hW hs hIe hM hT
  rw [deriv_deriv_totalCost3_eq_baseCost3_add hD hθ hW hT,
    deriv_deriv_baseCost3 hD hθ hW hT] at h0 ⊢
  rw [mul_zero, zero_div, zero_add] at h0
  have hA_term : 0 < 2 * A / T ^ 3 := by positivity
  linarith

/-- Convexity of `Papers.arxiv_1910_06594.DeterioratingInventory.totalCost3` on `(0, ∞)` under
nonnegative cost and trade-credit parameters with `h ≤ k`, `0 < D`, and `0 < θ`. -/
theorem convexOn_totalCost3 {A D k c θ h W s Ie N M : ℝ}
    (hA : 0 ≤ A) (hD : 0 < D) (hθ : 0 < θ) (hc : 0 ≤ c) (hh : 0 ≤ h) (hkh : h ≤ k)
    (hW : 0 ≤ W) (hs : 0 ≤ s) (hIe : 0 ≤ Ie) (hM : 0 ≤ M) :
    ConvexOn ℝ (Set.Ioi 0) (totalCost3 A D k c θ h W s Ie N M) := by
  refine convexOn_of_deriv2_nonneg' (convex_Ioi 0) ?_ ?_ ?_
  · exact fun t ht ↦ (hasDerivAt_totalCost3 hD hθ hW ht).differentiableAt.differentiableWithinAt
  · exact fun t ht ↦
      (hasDerivAt_deriv_totalCost3 hD hθ hW ht).differentiableAt.differentiableWithinAt
  · intro t ht
    simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
    exact deriv_deriv_totalCost3_nonneg hA hD hθ hc hh hkh hW hs hIe hM ht

/-- Strict convexity of `Papers.arxiv_1910_06594.DeterioratingInventory.totalCost3` on `(0, ∞)`
when ordering cost `A` is strictly positive. -/
theorem strictConvexOn_totalCost3 {A D k c θ h W s Ie N M : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hθ : 0 < θ) (hc : 0 ≤ c) (hh : 0 ≤ h) (hkh : h ≤ k)
    (hW : 0 ≤ W) (hs : 0 ≤ s) (hIe : 0 ≤ Ie) (hM : 0 ≤ M) :
    StrictConvexOn ℝ (Set.Ioi 0) (totalCost3 A D k c θ h W s Ie N M) := by
  have hdiff : DifferentiableOn ℝ (totalCost3 A D k c θ h W s Ie N M) (Set.Ioi 0) :=
    fun t ht ↦ (hasDerivAt_totalCost3 hD hθ hW ht).differentiableAt.differentiableWithinAt
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0) hdiff.continuousOn fun t ht ↦ ?_
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
  exact deriv_deriv_totalCost3_pos hA hD hθ hc hh hkh hW hs hIe hM ht

/-- Convexity of `Papers.arxiv_1910_06594.DeterioratingInventory.totalCost3` restricted to the
credit-delay window `(N, M]` for `0 ≤ N` and `0 ≤ M`. -/
theorem convexOn_totalCost3_Ioc_delays {A D k c θ h W s Ie N M : ℝ}
    (hA : 0 ≤ A) (hD : 0 < D) (hθ : 0 < θ) (hc : 0 ≤ c) (hh : 0 ≤ h) (hkh : h ≤ k)
    (hW : 0 ≤ W) (hs : 0 ≤ s) (hIe : 0 ≤ Ie) (hN : 0 ≤ N) (hM : 0 ≤ M) :
    ConvexOn ℝ (Set.Ioc N M) (totalCost3 A D k c θ h W s Ie N M) :=
  (convexOn_totalCost3 hA hD hθ hc hh hkh hW hs hIe hM).subset
    (fun _ ht ↦ lt_of_le_of_lt hN ht.1) (convex_Ioc N M)

/-- Convexity of `Papers.arxiv_1910_06594.DeterioratingInventory.totalCost3` restricted to the
post-depletion credit window `(depletionTime D θ W, M]`. -/
theorem convexOn_totalCost3_Ioc_depletion {A D k c θ h W s Ie N M : ℝ}
    (hA : 0 ≤ A) (hD : 0 < D) (hθ : 0 < θ) (hc : 0 ≤ c) (hh : 0 ≤ h) (hkh : h ≤ k)
    (hW : 0 ≤ W) (hs : 0 ≤ s) (hIe : 0 ≤ Ie) (hM : 0 ≤ M) :
    ConvexOn ℝ (Set.Ioc (depletionTime D θ W) M) (totalCost3 A D k c θ h W s Ie N M) := by
  have hTa : 0 ≤ depletionTime D θ W :=
    nonneg_of_mul_nonneg_right (mul_depletionTime_nonneg hD hθ hW) hθ
  exact (convexOn_totalCost3 hA hD hθ hc hh hkh hW hs hIe hM).subset
    (fun _ ht ↦ lt_of_le_of_lt hTa ht.1) (convex_Ioc (depletionTime D θ W) M)

/-! ### Part 3: Boundary decision threshold and interior global minimizer -/

/-- At the supplier credit boundary `T = M`, the derivative of
`Papers.arxiv_1910_06594.DeterioratingInventory.totalCost3` equals
`decisionDelta3 A D k c θ h W s Ie N M / (θ * M) ^ 2`. -/
theorem deriv_totalCost3_at_supplierDelay {A D k c θ h W s Ie N M : ℝ}
    (hD : 0 < D) (hθ : 0 < θ) (hW : 0 ≤ W) (hM : 0 < M) :
    deriv (totalCost3 A D k c θ h W s Ie N M) M =
      decisionDelta3 A D k c θ h W s Ie N M / (θ * M) ^ 2 := by
  rw [deriv_totalCost3 hD hθ hW hM, decisionDelta3_def]
  have hθne : θ ≠ 0 := hθ.ne'
  have hMne : M ≠ 0 := hM.ne'
  field_simp
  ring

/-- For `0 < D`, `0 < θ`, `0 ≤ W`, and `0 < M`, the boundary slope of `totalCost3` at `M` is
strictly positive if and only if `0 < decisionDelta3 A D k c θ h W s Ie N M`. -/
theorem deriv_totalCost3_at_supplierDelay_pos_iff {A D k c θ h W s Ie N M : ℝ}
    (hD : 0 < D) (hθ : 0 < θ) (hW : 0 ≤ W) (hM : 0 < M) :
    0 < deriv (totalCost3 A D k c θ h W s Ie N M) M ↔
      0 < decisionDelta3 A D k c θ h W s Ie N M := by
  rw [deriv_totalCost3_at_supplierDelay hD hθ hW hM]
  exact div_pos_iff_of_pos_right (sq_pos_of_pos (mul_pos hθ hM))

/-- For `0 < D`, `0 < θ`, `0 ≤ W`, and `0 < M`, the boundary slope of `totalCost3` at `M` is
strictly negative if and only if `decisionDelta3 A D k c θ h W s Ie N M < 0`. -/
theorem deriv_totalCost3_at_supplierDelay_neg_iff {A D k c θ h W s Ie N M : ℝ}
    (hD : 0 < D) (hθ : 0 < θ) (hW : 0 ≤ W) (hM : 0 < M) :
    deriv (totalCost3 A D k c θ h W s Ie N M) M < 0 ↔
      decisionDelta3 A D k c θ h W s Ie N M < 0 := by
  rw [deriv_totalCost3_at_supplierDelay hD hθ hW hM]
  have hden : 0 < (θ * M) ^ 2 := sq_pos_of_pos (mul_pos hθ hM)
  exact div_neg_iff.trans <| by
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact absurd h2 (not_lt_of_gt hden)
      · exact h1
    · intro h1
      exact Or.inr ⟨h1, hden⟩

/-- Exact algebraic difference between the true derivative of
`Papers.arxiv_1910_06594.DeterioratingInventory.totalCost3` and
`Papers.arxiv_1910_06594.DeterioratingInventory.paperTotalCost3Deriv` for `0 < T`. -/
theorem deriv_totalCost3_sub_paperTotalCost3Deriv {A D k c θ h W s Ie N M T : ℝ}
    (hD : 0 < D) (hθ : 0 < θ) (hW : 0 ≤ W) (hT : 0 < T) :
    deriv (totalCost3 A D k c θ h W s Ie N M) T -
        paperTotalCost3Deriv A D k c θ h W s Ie N T =
      D * s * Ie / (2 * T ^ 2) *
        (1 + T * Ie + (1 - M) * (N ^ 2 + T ^ 2) * Ie + 2 * T ^ 3 * Ie) := by
  rw [deriv_totalCost3 hD hθ hW hT, paperTotalCost3Deriv_def]
  ring

/-- Exact algebraic difference between the true second derivative of
`Papers.arxiv_1910_06594.DeterioratingInventory.totalCost3` and
`Papers.arxiv_1910_06594.DeterioratingInventory.paperTotalCost3SecondDeriv` for `0 < T`. -/
theorem deriv_deriv_totalCost3_sub_paperTotalCost3SecondDeriv {A D k c θ h W s Ie N M T : ℝ}
    (hD : 0 < D) (hθ : 0 < θ) (hW : 0 ≤ W) (hT : 0 < T) :
    deriv (deriv (totalCost3 A D k c θ h W s Ie N M)) T -
        paperTotalCost3SecondDeriv A D k c θ h W s Ie N T =
      D * s * Ie / T ^ 3 * (N ^ 2 + Ie * (T ^ 3 + M * N ^ 2)) -
        D * s * Ie / (2 * T ^ 3) * auxCubic N Ie T := by
  rw [deriv_deriv_totalCost3_eq_baseCost3_add hD hθ hW hT, deriv_deriv_baseCost3 hD hθ hW hT,
    paperTotalCost3SecondDeriv_def]
  ring

/-- When `deriv (totalCost3 ...) N < 0` and `0 < decisionDelta3 ...` for `0 < N < M`, there exists
an interior cycle length `Tstar ∈ (N, M)` with vanishing derivative that strictly minimizes
`totalCost3` over all positive cycle lengths `T > 0`. -/
theorem existsUnique_minimizer_totalCost3_of_sign_change {A D k c θ h W s Ie N M : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hθ : 0 < θ) (hc : 0 ≤ c) (hh : 0 ≤ h) (hkh : h ≤ k)
    (hW : 0 ≤ W) (hs : 0 ≤ s) (hIe : 0 ≤ Ie) (hN : 0 < N) (hNM : N < M)
    (hdN : deriv (totalCost3 A D k c θ h W s Ie N M) N < 0)
    (hΔ : 0 < decisionDelta3 A D k c θ h W s Ie N M) :
    ∃ Tstar ∈ Set.Ioo N M,
      deriv (totalCost3 A D k c θ h W s Ie N M) Tstar = 0 ∧
        ∀ T ∈ Set.Ioi 0, T ≠ Tstar →
          totalCost3 A D k c θ h W s Ie N M Tstar <
            totalCost3 A D k c θ h W s Ie N M T := by
  let f := totalCost3 A D k c θ h W s Ie N M
  have hM : 0 < M := hN.trans hNM
  have hdM : 0 < deriv f M :=
    (deriv_totalCost3_at_supplierDelay_pos_iff hD hθ hW hM).mpr hΔ
  have hdiff_deriv : DifferentiableOn ℝ (deriv f) (Set.Icc N M) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hN ht.1
    exact (hasDerivAt_deriv_totalCost3 hD hθ hW ht_pos).differentiableAt.differentiableWithinAt
  have hcont_deriv : ContinuousOn (deriv f) (Set.Icc N M) := hdiff_deriv.continuousOn
  have hmem0 : (0 : ℝ) ∈ Set.Icc (deriv f N) (deriv f M) := ⟨hdN.le, hdM.le⟩
  obtain ⟨Tstar, hTstar_Icc, hTstar_zero⟩ := intermediate_value_Icc hNM.le hcont_deriv hmem0
  have hTstar_ne_N : N ≠ Tstar := by
    intro h_eq
    have hzero : deriv f N = 0 := h_eq ▸ hTstar_zero
    exact lt_irrefl 0 (hzero ▸ hdN)
  have hTstar_ne_M : Tstar ≠ M := by
    intro h_eq
    have hzero : deriv f M = 0 := h_eq ▸ hTstar_zero
    exact lt_irrefl 0 (hzero ▸ hdM)
  have hTstar_Ioo : Tstar ∈ Set.Ioo N M :=
    ⟨lt_of_le_of_ne hTstar_Icc.1 hTstar_ne_N, lt_of_le_of_ne hTstar_Icc.2 hTstar_ne_M⟩
  have hTstar_pos : Tstar ∈ Set.Ioi (0 : ℝ) := hN.trans hTstar_Ioo.1
  have hstrict : StrictConvexOn ℝ (Set.Ioi 0) f :=
    strictConvexOn_totalCost3 hA hD hθ hc hh hkh hW hs hIe hM.le
  have hd_Tstar : HasDerivAt f 0 Tstar := by
    rw [← hTstar_zero]
    exact (hasDerivAt_totalCost3 hD hθ hW hTstar_pos).congr_deriv
      (deriv_totalCost3 hD hθ hW hTstar_pos).symm
  refine ⟨Tstar, hTstar_Ioo, hTstar_zero, fun T hT hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hslope := hstrict.slope_lt_of_hasDerivAt hT hTstar_pos hlt hd_Tstar
    rw [slope_def_field] at hslope
    have hsub : 0 < Tstar - T := sub_pos.mpr hlt
    have hmul : f Tstar - f T < 0 := by
      have := mul_lt_mul_of_pos_right hslope hsub
      rwa [div_mul_cancel₀ _ hsub.ne', zero_mul] at this
    linarith
  · have hslope := hstrict.lt_slope_of_hasDerivAt hTstar_pos hT hgt hd_Tstar
    rw [slope_def_field] at hslope
    have hsub : 0 < T - Tstar := sub_pos.mpr hgt
    have hmul : 0 < f T - f Tstar := (div_pos_iff_of_pos_right hsub).mp hslope
    linarith

/-! ### Part 4: Elementary exponential bounds and benchmark verification -/

private lemma nonneg_of_hasDerivAt_nonneg_Ici {g g' : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg0 : g 0 = 0)
    (hg' : ∀ t, 0 < t → 0 ≤ g' t) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ g v := by
  have hdiff : Differentiable ℝ g := fun x ↦ (hg x).differentiableAt
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hg t).deriv]
    exact hg' t ht
  have h0 : g 0 ≤ g v := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hv hv
  rwa [hg0] at h0

private lemma sq_div_two_le_mul_exp_sub_exp_add_one {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / 2 ≤ u * exp u - exp u + 1 := by
  have h := nonneg_of_hasDerivAt_nonneg_Ici
    (g := fun t ↦ (t * exp t - exp t + 1) - t ^ 2 / 2)
    (g' := fun t ↦ t * (exp t - 1))
    (fun t ↦ ((hasDerivAt_mul_exp_sub_exp_add_one t).sub
      (((hasDerivAt_id' t).pow 2).div_const 2)).congr_deriv (by ring))
    (by norm_num)
    (fun t ht ↦ mul_nonneg ht.le (sub_nonneg.mpr (one_le_exp ht.le))) hu
  linarith

private lemma mul_exp_sub_exp_add_one_le_cubic {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1 / 3) :
    u * exp u - exp u + 1 ≤ u ^ 2 / 2 + u ^ 3 / 2 := by
  let g : ℝ → ℝ := fun t ↦ (t ^ 2 / 2 + t ^ 3 / 2) - (t * exp t - exp t + 1)
  have hg_deriv : ∀ t, HasDerivAt g (t * (1 + 3 / 2 * t - exp t)) t := by
    intro t
    have hd_poly := (((hasDerivAt_id' t).pow 2).div_const 2).add
      (((hasDerivAt_id' t).pow 3).div_const 2)
    exact (hd_poly.sub (hasDerivAt_mul_exp_sub_exp_add_one t)).congr_deriv (by ring)
  have hdiff : Differentiable ℝ g := fun x ↦ (hg_deriv x).differentiableAt
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 3)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3)) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hg_deriv t).deriv]
    have hneg := add_one_le_exp (-t)
    rw [exp_neg] at hneg
    have hexp_pos : 0 < exp t := exp_pos t
    have hmul : (1 - t) * exp t ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hneg hexp_pos.le
      rw [inv_mul_cancel₀ hexp_pos.ne'] at this
      linarith
    have hexp_le : exp t ≤ 3 / 2 := by nlinarith [ht.1, ht.2]
    have hexp_lin : exp t ≤ 1 + 3 / 2 * t := by nlinarith [ht.1, hmul, hexp_le]
    exact mul_nonneg ht.1.le (sub_nonneg.mpr hexp_lin)
  have h0 : g 0 ≤ g u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu₀, hu₁⟩ hu₀
  dsimp [g] at h0
  norm_num at h0
  linarith

private lemma mul_exp_sub_exp_add_one_le_exp_sub_one_sq {v : ℝ} (hv : 0 ≤ v) :
    v * exp v - exp v + 1 ≤ (exp v - 1) ^ 2 / 2 := by
  have h := nonneg_of_hasDerivAt_nonneg_Ici
    (g := fun t ↦ (exp t - 1) ^ 2 / 2 - (t * exp t - exp t + 1))
    (g' := fun t ↦ (exp t - 1 - t) * exp t)
    (fun t ↦ (((((hasDerivAt_exp t).sub (hasDerivAt_const t 1)).pow 2).div_const 2).sub
      (hasDerivAt_mul_exp_sub_exp_add_one t)).congr_deriv (by dsimp; ring))
    (by norm_num)
    (fun t _ ↦ by
      have hlin := add_one_le_exp t
      exact mul_nonneg (by linarith) (exp_pos t).le) hv
  linarith

private lemma exp_sub_one_sub_sq_div_two_le {v : ℝ} (hv : 0 ≤ v) :
    (exp v - 1) - (exp v - 1) ^ 2 / 2 ≤ v := by
  have h := nonneg_of_hasDerivAt_nonneg_Ici
    (g := fun t ↦ t - (exp t - 1) + (exp t - 1) ^ 2 / 2)
    (g' := fun t ↦ (exp t - 1) ^ 2)
    (fun t ↦ by
      have hd1 := (hasDerivAt_exp t).sub (hasDerivAt_const t 1)
      exact (((hasDerivAt_id' t).sub hd1).add ((hd1.pow 2).div_const 2)).congr_deriv
        (by dsimp; ring))
    (by norm_num)
    (fun t _ ↦ sq_nonneg (exp t - 1)) hv
  linarith

private lemma exp_sub_one_cubic_le_mul_exp_sub_exp_add_one {v : ℝ} (hv : 0 ≤ v) :
    (exp v - 1) ^ 2 / 2 - (exp v - 1) ^ 3 / 6 ≤ v * exp v - exp v + 1 := by
  have h := nonneg_of_hasDerivAt_nonneg_Ici
    (g := fun t ↦ (t * exp t - exp t + 1) - ((exp t - 1) ^ 2 / 2 - (exp t - 1) ^ 3 / 6))
    (g' := fun t ↦ (t - ((exp t - 1) - (exp t - 1) ^ 2 / 2)) * exp t)
    (fun t ↦ by
      have hd1 := (hasDerivAt_exp t).sub (hasDerivAt_const t 1)
      have hd2 := ((hd1.pow 2).div_const 2).sub ((hd1.pow 3).div_const 6)
      exact ((hasDerivAt_mul_exp_sub_exp_add_one t).sub hd2).congr_deriv (by dsimp; ring))
    (by norm_num)
    (fun t ht ↦ mul_nonneg (sub_nonneg.mpr (exp_sub_one_sub_sq_div_two_le ht.le)) (exp_pos t).le)
    hv
  linarith

private lemma depletionTime_term_bounds {D θ W : ℝ} (hD : 0 < D) (hθ : 0 < θ) (hW : 0 ≤ W) :
    (θ * W / D) ^ 2 / 2 - (θ * W / D) ^ 3 / 6 ≤
        θ * depletionTime D θ W * exp (θ * depletionTime D θ W) -
          exp (θ * depletionTime D θ W) + 1 ∧
      θ * depletionTime D θ W * exp (θ * depletionTime D θ W) -
          exp (θ * depletionTime D θ W) + 1 ≤
        (θ * W / D) ^ 2 / 2 := by
  have hv : 0 ≤ θ * depletionTime D θ W := mul_depletionTime_nonneg hD hθ hW
  have hexp : exp (θ * depletionTime D θ W) - 1 = θ * W / D := by
    rw [exp_mul_depletionTime hD hθ hW]
    ring
  constructor
  · have hlb := exp_sub_one_cubic_le_mul_exp_sub_exp_add_one hv
    rwa [hexp] at hlb
  · have hub := mul_exp_sub_exp_add_one_le_exp_sub_one_sq hv
    rwa [hexp] at hub

/-- Verification that the benchmark parameter values satisfy the strict ordering
`0 < depletionTime < N < M < creditThreshold` defining the first capacity-exceeding regime. -/
theorem benchmark_configuration1_ordering :
    0 < depletionTime 9000000 (1 / 100000) 144900 ∧
      depletionTime 9000000 (1 / 100000) 144900 < 161 / 10000 ∧
      (161 / 10000 : ℝ) < 165 / 10000 ∧
      (165 / 10000 : ℝ) < creditThreshold 2 9000000 (5 / 1000000) (165 / 10000) := by
  have hD : (0 : ℝ) < 9000000 := by norm_num
  have hθ : (0 : ℝ) < 1 / 100000 := by norm_num
  have hW : (0 : ℝ) ≤ 144900 := by norm_num
  have hexp := exp_mul_depletionTime hD hθ hW
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · have hlt : exp 0 < exp ((1 / 100000 : ℝ) * depletionTime 9000000 (1 / 100000) 144900) := by
      rw [exp_zero, hexp]
      norm_num
    rw [exp_lt_exp] at hlt
    exact pos_of_mul_pos_right hlt hθ.le
  · have hne : (1 / 100000 : ℝ) * (161 / 10000) ≠ 0 := by norm_num
    have hlt1 := add_one_lt_exp hne
    have heq : (1 / 100000 : ℝ) * 144900 / 9000000 + 1 =
        (1 / 100000 : ℝ) * (161 / 10000) + 1 := by norm_num
    have hlt_exp : exp ((1 / 100000 : ℝ) * depletionTime 9000000 (1 / 100000) 144900) <
        exp ((1 / 100000 : ℝ) * (161 / 10000)) := by
      rw [hexp, heq]
      exact hlt1
    rw [exp_lt_exp] at hlt_exp
    exact (mul_lt_mul_iff_right₀ hθ).mp hlt_exp
  · rw [creditThreshold_def]
    norm_num

/-- On the benchmark parameter set, the exact boundary decision threshold `decisionDelta3` is
strictly positive while the printed threshold `paperDecisionDelta3` is strictly negative. -/
theorem benchmark_decisionDelta3_pos_and_paperDecisionDelta3_neg :
    0 < decisionDelta3 (122404585 / 100000) 9000000 (11 / 10) (19999 / 10000) (1 / 100000) 1
          144900 2 (5 / 1000000) (161 / 10000) (165 / 10000) ∧
      paperDecisionDelta3 (122404585 / 100000) 9000000 (11 / 10) (19999 / 10000) (1 / 100000) 1
          144900 2 (5 / 1000000) (161 / 10000) (165 / 10000) < 0 := by
  have hD : (0 : ℝ) < 9000000 := by norm_num
  have hθ : (0 : ℝ) < 1 / 100000 := by norm_num
  have hW : (0 : ℝ) ≤ 144900 := by norm_num
  obtain ⟨hTa_lb, hTa_ub⟩ := depletionTime_term_bounds hD hθ hW
  let u : ℝ := (1 / 100000 : ℝ) * (165 / 10000)
  have hu₀ : 0 ≤ u := by
    dsimp [u]
    norm_num
  have hu₁ : u ≤ 1 / 3 := by
    dsimp [u]
    norm_num
  have hM_lb := sq_div_two_le_mul_exp_sub_exp_add_one hu₀
  have hM_ub := mul_exp_sub_exp_add_one_le_cubic hu₀ hu₁
  dsimp [u] at hM_lb hM_ub
  constructor
  · rw [decisionDelta3_def]
    have hcoeff1 : (0 : ℝ) ≤ 9000000 * (11 / 10 + 19999 / 10000 * (1 / 100000)) := by norm_num
    have hcoeff2 : (0 : ℝ) ≤ 9000000 * (11 / 10 - 1) := by norm_num
    have hm1 := mul_le_mul_of_nonneg_left hM_lb hcoeff1
    have hm2 := mul_le_mul_of_nonneg_left hTa_ub hcoeff2
    norm_num at hm1 hm2 ⊢
    linarith
  · rw [paperDecisionDelta3_def]
    have hcoeff1 : (0 : ℝ) ≤ 9000000 * (11 / 10 + 19999 / 10000 * (1 / 100000)) := by norm_num
    have hcoeff2 : (0 : ℝ) ≤ 9000000 * (11 / 10 - 1) := by norm_num
    have hm1 := mul_le_mul_of_nonneg_left hM_ub hcoeff1
    have hm2 := mul_le_mul_of_nonneg_left hTa_lb hcoeff2
    norm_num at hm1 hm2 ⊢
    linarith

/-- On the benchmark parameter set at `T = 165 / 10000`, the true derivative of `totalCost3`
differs from `paperTotalCost3Deriv`. -/
theorem benchmark_deriv_totalCost3_ne_paperTotalCost3Deriv :
    deriv (totalCost3 (122404585 / 100000) 9000000 (11 / 10) (19999 / 10000) (1 / 100000) 1
        144900 2 (5 / 1000000) (161 / 10000) (165 / 10000)) (165 / 10000) ≠
      paperTotalCost3Deriv (122404585 / 100000) 9000000 (11 / 10) (19999 / 10000) (1 / 100000) 1
        144900 2 (5 / 1000000) (161 / 10000) (165 / 10000) := by
  intro heq
  have hsub := deriv_totalCost3_sub_paperTotalCost3Deriv
    (A := 122404585 / 100000) (D := 9000000) (k := 11 / 10) (c := 19999 / 10000)
    (θ := 1 / 100000) (h := 1) (W := 144900) (s := 2) (Ie := 5 / 1000000)
    (N := 161 / 10000) (M := 165 / 10000) (T := 165 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [heq, sub_self] at hsub
  norm_num at hsub

/-- On the benchmark parameter set at `T = 165 / 10000`, the true second derivative of
`totalCost3` differs from `paperTotalCost3SecondDeriv`. -/
theorem benchmark_secondDeriv_totalCost3_ne_paperTotalCost3SecondDeriv :
    deriv (deriv (totalCost3 (122404585 / 100000) 9000000 (11 / 10) (19999 / 10000) (1 / 100000) 1
        144900 2 (5 / 1000000) (161 / 10000) (165 / 10000))) (165 / 10000) ≠
      paperTotalCost3SecondDeriv (122404585 / 100000) 9000000 (11 / 10) (19999 / 10000)
        (1 / 100000) 1 144900 2 (5 / 1000000) (161 / 10000) (165 / 10000) := by
  intro heq
  have hsub := deriv_deriv_totalCost3_sub_paperTotalCost3SecondDeriv
    (A := 122404585 / 100000) (D := 9000000) (k := 11 / 10) (c := 19999 / 10000)
    (θ := 1 / 100000) (h := 1) (W := 144900) (s := 2) (Ie := 5 / 1000000)
    (N := 161 / 10000) (M := 165 / 10000) (T := 165 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [heq, sub_self, auxCubic_def] at hsub
  norm_num at hsub

/-- At `N = 161 / 10000`, `Ie = 5 / 1000000`, and `T = 165 / 10000`, the derivative of `auxCubic`
differs from the expression omitting the factor `Ie` on `6 * T ^ 2`. -/
theorem benchmark_deriv_auxCubic_ne_printed :
    deriv (auxCubic (161 / 10000) (5 / 1000000)) (165 / 10000) ≠
      2 * (165 / 10000 : ℝ) * (1 - 5 / 1000000) + 6 * (165 / 10000 : ℝ) ^ 2 := by
  rw [deriv_auxCubic]
  norm_num

private lemma benchmark_deriv_totalCost3_at_customerDelay_neg :
    deriv (totalCost3 (122404585 / 100000) 9000000 (11 / 10) (19999 / 10000) (1 / 100000) 1
        144900 2 (5 / 1000000) (161 / 10000) (165 / 10000)) (161 / 10000) < 0 := by
  have hD : (0 : ℝ) < 9000000 := by norm_num
  have hθ : (0 : ℝ) < 1 / 100000 := by norm_num
  have hW : (0 : ℝ) ≤ 144900 := by norm_num
  have hN : (0 : ℝ) < 161 / 10000 := by norm_num
  rw [deriv_totalCost3 hD hθ hW hN]
  obtain ⟨hTa_lb, _⟩ := depletionTime_term_bounds hD hθ hW
  let u : ℝ := (1 / 100000 : ℝ) * (161 / 10000)
  have hu₀ : 0 ≤ u := by
    dsimp [u]
    norm_num
  have hu₁ : u ≤ 1 / 3 := by
    dsimp [u]
    norm_num
  have hN_ub := mul_exp_sub_exp_add_one_le_cubic hu₀ hu₁
  dsimp [u] at hN_ub
  have hcoeff1 : (0 : ℝ) ≤ 9000000 * (11 / 10 + 19999 / 10000 * (1 / 100000)) := by norm_num
  have hcoeff2 : (0 : ℝ) ≤ 9000000 * (11 / 10 - 1) := by norm_num
  have hm1 := mul_le_mul_of_nonneg_left hN_ub hcoeff1
  have hm2 := mul_le_mul_of_nonneg_left hTa_lb hcoeff2
  norm_num at hm1 hm2 ⊢
  linarith

/-- On the benchmark parameter set, `totalCost3` admits an interior critical point
`Tstar ∈ (161 / 10000, 165 / 10000)` that is the unique strict global minimizer over `(0, ∞)`. -/
theorem benchmark_exists_unique_minimizer_in_case2 :
    ∃ Tstar ∈ Set.Ioo (161 / 10000 : ℝ) (165 / 10000),
      deriv (totalCost3 (122404585 / 100000) 9000000 (11 / 10) (19999 / 10000) (1 / 100000) 1
          144900 2 (5 / 1000000) (161 / 10000) (165 / 10000)) Tstar = 0 ∧
        ∀ T ∈ Set.Ioi 0, T ≠ Tstar →
          totalCost3 (122404585 / 100000) 9000000 (11 / 10) (19999 / 10000) (1 / 100000) 1
              144900 2 (5 / 1000000) (161 / 10000) (165 / 10000) Tstar <
            totalCost3 (122404585 / 100000) 9000000 (11 / 10) (19999 / 10000) (1 / 100000) 1
              144900 2 (5 / 1000000) (161 / 10000) (165 / 10000) T :=
  existsUnique_minimizer_totalCost3_of_sign_change
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    benchmark_deriv_totalCost3_at_customerDelay_neg
    benchmark_decisionDelta3_pos_and_paperDecisionDelta3_neg.1

/-- At the cycle length `T = 1000129 / 1000000` on the benchmark parameter set, the derivative of
`totalCost3` is strictly positive and `totalCost3` strictly exceeds its value at `M = 165 / 10000`,
so `1000129 / 1000000` is not a minimizer of `totalCost3` on `(0, ∞)`. -/
theorem benchmark_reported_point_not_minimizer :
    0 < deriv (totalCost3 (122404585 / 100000) 9000000 (11 / 10) (19999 / 10000) (1 / 100000) 1
          144900 2 (5 / 1000000) (161 / 10000) (165 / 10000)) (1000129 / 1000000) ∧
      totalCost3 (122404585 / 100000) 9000000 (11 / 10) (19999 / 10000) (1 / 100000) 1
          144900 2 (5 / 1000000) (161 / 10000) (165 / 10000) (165 / 10000) <
        totalCost3 (122404585 / 100000) 9000000 (11 / 10) (19999 / 10000) (1 / 100000) 1
          144900 2 (5 / 1000000) (161 / 10000) (165 / 10000) (1000129 / 1000000) ∧
      ¬ IsMinOn (totalCost3 (122404585 / 100000) 9000000 (11 / 10) (19999 / 10000) (1 / 100000) 1
          144900 2 (5 / 1000000) (161 / 10000) (165 / 10000)) (Set.Ioi 0) (1000129 / 1000000) := by
  let f := totalCost3 (122404585 / 100000) 9000000 (11 / 10) (19999 / 10000) (1 / 100000) 1
    144900 2 (5 / 1000000) (161 / 10000) (165 / 10000)
  have hD : (0 : ℝ) < 9000000 := by norm_num
  have hθ : (0 : ℝ) < 1 / 100000 := by norm_num
  have hW : (0 : ℝ) ≤ 144900 := by norm_num
  have hM : (0 : ℝ) < 165 / 10000 := by norm_num
  have hTrep : (0 : ℝ) < 1000129 / 1000000 := by norm_num
  have hlt : (165 / 10000 : ℝ) < 1000129 / 1000000 := by norm_num
  have hstrict : StrictConvexOn ℝ (Set.Ioi 0) f :=
    strictConvexOn_totalCost3 (by norm_num) hD hθ (by norm_num) (by norm_num) (by norm_num)
      hW (by norm_num) (by norm_num) hM.le
  have hdM : 0 < deriv f (165 / 10000) :=
    (deriv_totalCost3_at_supplierDelay_pos_iff hD hθ hW hM).mpr
      benchmark_decisionDelta3_pos_and_paperDecisionDelta3_neg.1
  have hdiff : ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ f t :=
    fun t ht ↦ (hasDerivAt_totalCost3 hD hθ hW ht).differentiableAt
  have hd_Trep : 0 < deriv f (1000129 / 1000000) :=
    hdM.trans (hstrict.strictMonoOn_deriv hdiff hM hTrep hlt)
  have hcost_lt : f (165 / 10000) < f (1000129 / 1000000) := by
    have hslope := hstrict.deriv_lt_slope hM hTrep hlt (hdiff _ hM)
    rw [slope_def_field] at hslope
    have hpos_slope : 0 < (f (1000129 / 1000000) - f (165 / 10000)) /
        (1000129 / 1000000 - 165 / 10000) := hdM.trans hslope
    have hsub : (0 : ℝ) < 1000129 / 1000000 - 165 / 10000 := sub_pos.mpr hlt
    have hnum : 0 < f (1000129 / 1000000) - f (165 / 10000) :=
      (div_pos_iff_of_pos_right hsub).mp hpos_slope
    linarith
  refine ⟨hd_Trep, hcost_lt, fun hmin ↦ ?_⟩
  have hle : f (1000129 / 1000000) ≤ f (165 / 10000) := hmin hM
  linarith

end Papers.arxiv_1910_06594.DeterioratingInventory

end
