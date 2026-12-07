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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1910_06594.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inventory Trajectory, Depletion Time, and Cost Components

This module proves the differential-equation characterization and monotonicity properties of the
deteriorating inventory trajectory $I(t)$, the initial order quantity $Q$, the owned-warehouse
depletion time $T_a$, and the annual cost and Case 2 ($N < T \le M$) interest-earned identities for
the two-level trade-credit inventory model in `arXiv:1910.06594v2`.

## Main declarations

- `Papers.arxiv_1910_06594.DeterioratingInventory.creditThreshold_eq_mul`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.creditThreshold_pos`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.creditThreshold_sub_creditThreshold`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.creditThreshold_ne_of_ne_price`: factored form,
  positivity, and unit-price sensitivity of the trade-credit revenue threshold $W^*$.
- `Papers.arxiv_1910_06594.DeterioratingInventory.hasDerivAt_inventoryLevel`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_inventoryLevel`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_inventoryLevel_add_mul`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.inventoryLevel_nonneg`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.inventoryLevel_pos`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.strictAnti_inventoryLevel`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.eq_inventoryLevel_of_hasDerivWithinAt`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.inventoryLevel_ode_iff`: derivative, positivity,
  strict decrease, and uniqueness characterization of $I(t)$ as the unique solution to
  $I'(t) + \theta I(t) = -D$ on $[0, T]$ with terminal boundary condition $I(T) = 0$.
- `Papers.arxiv_1910_06594.DeterioratingInventory.hasDerivAt_orderQuantity`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_orderQuantity`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.orderQuantity_nonneg`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.orderQuantity_pos`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.strictMono_orderQuantity`: derivative, positivity,
  and strict monotonicity of the initial order quantity $Q(T)$.
- `Papers.arxiv_1910_06594.DeterioratingInventory.depletionTime_nonneg`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.depletionTime_pos`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.orderQuantity_depletionTime`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.orderQuantity_eq_iff_eq_depletionTime`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.inventoryLevel_sub_depletionTime`: positivity and
  inverse characterization of the owned-warehouse exhaustion time $T_a$ solving $Q(T_a) = W$ and
  $I(T - T_a) = W$.
- `Papers.arxiv_1910_06594.DeterioratingInventory.deterioratingCost_eq`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.deterioratingCost_eq_integral`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.deterioratingCost_pos`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.deterioratingCost_sub_liaoDeterioratingCost`:
  closed-form, integral representation $\frac{c \theta}{T} \int_0^T I(t)\,dt$, positivity, and
  purchasing-versus-holding unit-cost discrepancy of the annual deteriorating cost.
- `Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedSalesPeriod_eq_integral`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedSalesPeriod_pos`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedPostDepletion_nonneg`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedCase2_eq_add`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedCase2_pos`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedCase2_sub_liaoInterestEarnedCase2`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.totalCost3_eq_formula`: integral derivation,
  positivity, two-period decomposition, compounding correction, and expanded annual cost formula in
  Case 2 ($N < T \le M$).

## Source correspondence

- Source preprint: `arXiv:1910.06594v2` (`Optimal_Inventory.tex`):
  - Section 2 (Notations):
    `Papers.arxiv_1910_06594.DeterioratingInventory.creditThreshold_eq_mul`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.creditThreshold_pos`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.creditThreshold_sub_creditThreshold`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.creditThreshold_ne_of_ne_price`.
  - Section 3 (Model):
    - Inventory differential equation and boundary value problem:
      `Papers.arxiv_1910_06594.DeterioratingInventory.hasDerivAt_inventoryLevel`,
      `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_inventoryLevel`,
      `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_inventoryLevel_add_mul`,
      `Papers.arxiv_1910_06594.DeterioratingInventory.inventoryLevel_nonneg`,
      `Papers.arxiv_1910_06594.DeterioratingInventory.inventoryLevel_pos`,
      `Papers.arxiv_1910_06594.DeterioratingInventory.strictAnti_inventoryLevel`,
      `Papers.arxiv_1910_06594.DeterioratingInventory.eq_inventoryLevel_of_hasDerivWithinAt`,
      `Papers.arxiv_1910_06594.DeterioratingInventory.inventoryLevel_ode_iff`.
    - Eq. (3): `Papers.arxiv_1910_06594.DeterioratingInventory.hasDerivAt_orderQuantity`,
      `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_orderQuantity`,
      `Papers.arxiv_1910_06594.DeterioratingInventory.orderQuantity_nonneg`,
      `Papers.arxiv_1910_06594.DeterioratingInventory.orderQuantity_pos`,
      `Papers.arxiv_1910_06594.DeterioratingInventory.strictMono_orderQuantity`.
    - Eq. (4): `Papers.arxiv_1910_06594.DeterioratingInventory.depletionTime_nonneg`,
      `Papers.arxiv_1910_06594.DeterioratingInventory.depletionTime_pos`,
      `Papers.arxiv_1910_06594.DeterioratingInventory.orderQuantity_depletionTime`,
      `Papers.arxiv_1910_06594.DeterioratingInventory.orderQuantity_eq_iff_eq_depletionTime`,
      `Papers.arxiv_1910_06594.DeterioratingInventory.inventoryLevel_sub_depletionTime`.
  - Section 3.1 (Estimation of total annual cost components) and Figure 1:
    `Papers.arxiv_1910_06594.DeterioratingInventory.deterioratingCost_eq`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.deterioratingCost_eq_integral`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.deterioratingCost_pos`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.deterioratingCost_sub_liaoDeterioratingCost`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedSalesPeriod_eq_integral`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedSalesPeriod_pos`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedPostDepletion_nonneg`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedCase2_eq_add`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedCase2_pos`,
    `DeterioratingInventory.interestEarnedCase2_sub_liaoInterestEarnedCase2`.
  - Section 3.2 (Implications of corrected term on the total annual cost):
    `Papers.arxiv_1910_06594.DeterioratingInventory.totalCost3_eq_formula`.
-/

public section

namespace Papers.arxiv_1910_06594.DeterioratingInventory

open Real

/-! ### Section 2: Trade-credit threshold -/

/-- Factored form `s * D * M * (1 + Ie * M / 2)` of `creditThreshold s D Ie M`. -/
theorem creditThreshold_eq_mul (s D Ie M : ℝ) :
    creditThreshold s D Ie M = s * D * M * (1 + Ie * M / 2) := by
  rw [creditThreshold_def]
  ring

/-- For positive selling price `0 < s`, positive demand `0 < D`, nonnegative interest rate
`0 ≤ Ie`, and positive supplier credit delay `0 < M`, the trade-credit revenue threshold is
strictly positive. -/
theorem creditThreshold_pos {s D Ie M : ℝ} (hs : 0 < s) (hD : 0 < D) (hIe : 0 ≤ Ie)
    (hM : 0 < M) : 0 < creditThreshold s D Ie M := by
  rw [creditThreshold_eq_mul]
  positivity

/-- Difference of trade-credit thresholds evaluated at two unit prices `s` and `p`. -/
theorem creditThreshold_sub_creditThreshold (s p D Ie M : ℝ) :
    creditThreshold s D Ie M - creditThreshold p D Ie M =
      (s - p) * D * M * (1 + Ie * M / 2) := by
  rw [creditThreshold_eq_mul, creditThreshold_eq_mul]
  ring

/-- Distinct unit prices `s ≠ p` yield distinct trade-credit thresholds whenever `D ≠ 0`, `M ≠ 0`,
and `1 + Ie * M / 2 ≠ 0`. -/
theorem creditThreshold_ne_of_ne_price {s p D Ie M : ℝ} (hsp : s ≠ p) (hD : D ≠ 0) (hM : M ≠ 0)
    (hIe : 1 + Ie * M / 2 ≠ 0) :
    creditThreshold s D Ie M ≠ creditThreshold p D Ie M := by
  rw [← sub_ne_zero, creditThreshold_sub_creditThreshold]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hsp) hD) hM) hIe

/-! ### Section 3: Inventory ODE and boundary value problem -/

/-- For nonzero deterioration rate `θ ≠ 0`, the inventory trajectory `inventoryLevel D θ T` has
instantaneous derivative `-D * exp (θ * (T - t))` at every time `t`. -/
theorem hasDerivAt_inventoryLevel {D θ : ℝ} (hθ : θ ≠ 0) (T t : ℝ) :
    HasDerivAt (inventoryLevel D θ T) (-D * exp (θ * (T - t))) t := by
  have hfun : inventoryLevel D θ T = fun u ↦ D / θ * (exp (θ * (T - u)) - 1) :=
    funext (inventoryLevel_def D θ T)
  rw [hfun]
  have hinner : HasDerivAt (fun u ↦ θ * (T - u)) (θ * (0 - 1)) t :=
    ((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul θ
  have hexp : HasDerivAt (fun u ↦ D / θ * (exp (θ * (T - u)) - 1))
      (D / θ * (exp (θ * (T - t)) * (θ * (0 - 1)))) t :=
    (hinner.exp.sub_const 1).const_mul (D / θ)
  convert hexp using 1
  have hcancel : D / θ * θ = D := div_mul_cancel₀ D hθ
  linear_combination exp (θ * (T - t)) * hcancel

/-- For nonzero deterioration rate `θ ≠ 0`, the derivative of `inventoryLevel D θ T` at `t` equals
`-D * exp (θ * (T - t))`. -/
theorem deriv_inventoryLevel {D θ : ℝ} (hθ : θ ≠ 0) (T t : ℝ) :
    deriv (inventoryLevel D θ T) t = -D * exp (θ * (T - t)) :=
  (hasDerivAt_inventoryLevel hθ T t).deriv

/-- For nonzero deterioration rate `θ ≠ 0`, `inventoryLevel D θ T` satisfies the linear
deteriorating-inventory differential equation `deriv I t + θ * I t = -D` for all `t`. -/
theorem deriv_inventoryLevel_add_mul {D θ : ℝ} (hθ : θ ≠ 0) (T t : ℝ) :
    deriv (inventoryLevel D θ T) t + θ * inventoryLevel D θ T t = -D := by
  rw [deriv_inventoryLevel hθ, inventoryLevel_def]
  have hcancel : θ * (D / θ) = D := mul_div_cancel₀ D hθ
  linear_combination (exp (θ * (T - t)) - 1) * hcancel

/-- For nonnegative demand `0 ≤ D`, positive deterioration rate `0 < θ`, and `t ≤ T`, the
inventory level `inventoryLevel D θ T t` is nonnegative. -/
theorem inventoryLevel_nonneg {D θ T t : ℝ} (hD : 0 ≤ D) (hθ : 0 < θ) (ht : t ≤ T) :
    0 ≤ inventoryLevel D θ T t := by
  rw [inventoryLevel_def]
  exact mul_nonneg (div_nonneg hD hθ.le)
    (sub_nonneg.mpr (one_le_exp (mul_nonneg hθ.le (sub_nonneg.mpr ht))))

/-- For positive demand `0 < D`, positive deterioration rate `0 < θ`, and `t < T`, the inventory
level `inventoryLevel D θ T t` is strictly positive. -/
theorem inventoryLevel_pos {D θ T t : ℝ} (hD : 0 < D) (hθ : 0 < θ) (ht : t < T) :
    0 < inventoryLevel D θ T t := by
  rw [inventoryLevel_def]
  exact mul_pos (div_pos hD hθ)
    (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hθ (sub_pos.mpr ht))))

/-- For positive demand `0 < D` and positive deterioration rate `0 < θ`, `inventoryLevel D θ T` is
strictly decreasing in time. -/
theorem strictAnti_inventoryLevel {D θ : ℝ} (hD : 0 < D) (hθ : 0 < θ) (T : ℝ) :
    StrictAnti (inventoryLevel D θ T) := by
  intro t₁ t₂ ht
  rw [inventoryLevel_def, inventoryLevel_def]
  exact mul_lt_mul_of_pos_left
    (sub_lt_sub_right (exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_left ht T) hθ)) 1)
    (div_pos hD hθ)

/-- Uniqueness for the deteriorating-inventory boundary value problem on `[0, T]`: when `θ ≠ 0`
and `0 ≤ T`, any function `I : ℝ → ℝ` having derivative `-θ * I t - D` within `Set.Icc 0 T` at
every `t ∈ Set.Icc 0 T` and satisfying `I T = 0` coincides with `inventoryLevel D θ T` on
`Set.Icc 0 T`. -/
theorem eq_inventoryLevel_of_hasDerivWithinAt {D θ T : ℝ} (hθ : θ ≠ 0) (hT : 0 ≤ T) {I : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt I (-θ * I t - D) (Set.Icc 0 T) t)
    (hbdry : I T = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    I t = inventoryLevel D θ T t := by
  let g : ℝ → ℝ := fun u ↦ exp (θ * u) * (I u + D / θ)
  have hg_deriv : ∀ u ∈ Set.Icc 0 T, HasDerivWithinAt g 0 (Set.Icc 0 T) u := by
    intro u hu
    have hexp : HasDerivWithinAt (fun v ↦ exp (θ * v)) (exp (θ * u) * (θ * 1)) (Set.Icc 0 T) u :=
      (((hasDerivAt_id u).const_mul θ).exp).hasDerivWithinAt
    have hI : HasDerivWithinAt (fun v ↦ I v + D / θ) (-θ * I u - D) (Set.Icc 0 T) u :=
      (hderiv u hu).add_const (D / θ)
    have hmul := hexp.mul hI
    convert hmul using 1
    have hcancel : θ * (D / θ) = D := mul_div_cancel₀ D hθ
    linear_combination -exp (θ * u) * hcancel
  have hT_mem : T ∈ Set.Icc 0 T := Set.right_mem_Icc.mpr hT
  have hnorm := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hg_deriv
    (fun _ _ ↦ by simp) hT_mem ht
  have hgt : g t = g T := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hnorm))
  have hsolve : exp (θ * t) * (I t + D / θ) = exp (θ * T) * (D / θ) := by
    simpa [g, hbdry] using hgt
  have hexp_split : exp (θ * T) = exp (θ * t) * exp (θ * (T - t)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [hexp_split] at hsolve
  have hIt : I t + D / θ = D / θ * exp (θ * (T - t)) := by
    apply mul_left_cancel₀ (exp_ne_zero (θ * t))
    linear_combination hsolve
  rw [inventoryLevel_def]
  linear_combination hIt

/-- Equivalence between the linear deteriorating-inventory boundary value problem on `Set.Icc 0 T`
and pointwise equality with `inventoryLevel D θ T` on `Set.Icc 0 T`, for `θ ≠ 0` and `0 ≤ T`. -/
theorem inventoryLevel_ode_iff {D θ T : ℝ} (hθ : θ ≠ 0) (hT : 0 ≤ T) {I : ℝ → ℝ} :
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt I (-θ * I t - D) (Set.Icc 0 T) t) ∧ I T = 0 ↔
      ∀ t ∈ Set.Icc 0 T, I t = inventoryLevel D θ T t := by
  refine ⟨fun ⟨hderiv, hbdry⟩ t ht ↦ eq_inventoryLevel_of_hasDerivWithinAt hθ hT hderiv hbdry ht,
    fun hI ↦ ⟨fun t ht ↦ ?_, ?_⟩⟩
  · have hval : -D * exp (θ * (T - t)) = -θ * I t - D := by
      have hode := deriv_inventoryLevel_add_mul (D := D) hθ T t
      rw [deriv_inventoryLevel hθ T t, ← hI t ht] at hode
      linear_combination hode
    have hw : HasDerivWithinAt (inventoryLevel D θ T) (-θ * I t - D) (Set.Icc 0 T) t := by
      rw [← hval]
      exact (hasDerivAt_inventoryLevel hθ T t).hasDerivWithinAt
    exact hw.congr (fun u hu ↦ hI u hu) (hI t ht)
  · rw [hI T (Set.right_mem_Icc.mpr hT), inventoryLevel_at_cycle]

/-! ### Section 3: Order quantity -/

/-- For nonzero deterioration rate `θ ≠ 0`, `orderQuantity D θ` has derivative `D * exp (θ * T)`
with respect to cycle length `T`. -/
theorem hasDerivAt_orderQuantity {D θ : ℝ} (hθ : θ ≠ 0) (T : ℝ) :
    HasDerivAt (orderQuantity D θ) (D * exp (θ * T)) T := by
  have hfun : orderQuantity D θ = fun u ↦ D / θ * (exp (θ * u) - 1) :=
    funext (orderQuantity_def D θ)
  rw [hfun]
  have hinner : HasDerivAt (fun u ↦ θ * u) (θ * 1) T := (hasDerivAt_id T).const_mul θ
  have hexp : HasDerivAt (fun u ↦ D / θ * (exp (θ * u) - 1))
      (D / θ * (exp (θ * T) * (θ * 1))) T :=
    (hinner.exp.sub_const 1).const_mul (D / θ)
  convert hexp using 1
  have hcancel : D / θ * θ = D := div_mul_cancel₀ D hθ
  linear_combination -exp (θ * T) * hcancel

/-- For nonzero deterioration rate `θ ≠ 0`, the derivative of `orderQuantity D θ` at `T` equals
`D * exp (θ * T)`. -/
theorem deriv_orderQuantity {D θ : ℝ} (hθ : θ ≠ 0) (T : ℝ) :
    deriv (orderQuantity D θ) T = D * exp (θ * T) :=
  (hasDerivAt_orderQuantity hθ T).deriv

/-- For nonnegative demand `0 ≤ D`, positive deterioration rate `0 < θ`, and nonnegative cycle
length `0 ≤ T`, the initial order quantity is nonnegative. -/
theorem orderQuantity_nonneg {D θ T : ℝ} (hD : 0 ≤ D) (hθ : 0 < θ) (hT : 0 ≤ T) :
    0 ≤ orderQuantity D θ T := by
  rw [← inventoryLevel_zero]
  exact inventoryLevel_nonneg hD hθ hT

/-- For positive demand `0 < D`, positive deterioration rate `0 < θ`, and positive cycle length
`0 < T`, the initial order quantity is strictly positive. -/
theorem orderQuantity_pos {D θ T : ℝ} (hD : 0 < D) (hθ : 0 < θ) (hT : 0 < T) :
    0 < orderQuantity D θ T := by
  rw [← inventoryLevel_zero]
  exact inventoryLevel_pos hD hθ hT

/-- For positive demand `0 < D` and positive deterioration rate `0 < θ`, `orderQuantity D θ` is
strictly increasing in the cycle length `T`. -/
theorem strictMono_orderQuantity {D θ : ℝ} (hD : 0 < D) (hθ : 0 < θ) :
    StrictMono (orderQuantity D θ) := by
  intro T₁ T₂ hT
  rw [orderQuantity_def, orderQuantity_def]
  exact mul_lt_mul_of_pos_left
    (sub_lt_sub_right (exp_lt_exp.mpr (mul_lt_mul_of_pos_left hT hθ)) 1)
    (div_pos hD hθ)

/-! ### Section 3: Owned-warehouse depletion time -/

/-- For positive demand `0 < D`, positive deterioration rate `0 < θ`, and nonnegative capacity
`0 ≤ W`, the owned-warehouse depletion time is nonnegative. -/
theorem depletionTime_nonneg {D θ W : ℝ} (hD : 0 < D) (hθ : 0 < θ) (hW : 0 ≤ W) :
    0 ≤ depletionTime D θ W := by
  rw [depletionTime_def]
  exact mul_nonneg (one_div_nonneg.mpr hθ.le)
    (log_nonneg (le_add_of_nonneg_left (div_nonneg (mul_nonneg hθ.le hW) hD.le)))

/-- For positive demand `0 < D`, positive deterioration rate `0 < θ`, and positive capacity
`0 < W`, the owned-warehouse depletion time is strictly positive. -/
theorem depletionTime_pos {D θ W : ℝ} (hD : 0 < D) (hθ : 0 < θ) (hW : 0 < W) :
    0 < depletionTime D θ W := by
  rw [depletionTime_def]
  exact mul_pos (one_div_pos.mpr hθ)
    (log_pos (lt_add_of_pos_left 1 (div_pos (mul_pos hθ hW) hD)))

/-- At cycle length `depletionTime D θ W`, the initial order quantity equals the owned-warehouse
capacity `W` whenever `0 < D`, `0 < θ`, and `0 ≤ W`. -/
theorem orderQuantity_depletionTime {D θ W : ℝ} (hD : 0 < D) (hθ : 0 < θ) (hW : 0 ≤ W) :
    orderQuantity D θ (depletionTime D θ W) = W := by
  rw [orderQuantity_def, exp_mul_depletionTime hD hθ hW]
  have hθ_ne : θ ≠ 0 := hθ.ne'
  have hD_ne : D ≠ 0 := hD.ne'
  field_simp
  ring

/-- Under `0 < D`, `0 < θ`, and `0 ≤ W`, an initial order quantity `orderQuantity D θ Ta` equals
capacity `W` if and only if `Ta = depletionTime D θ W`. -/
theorem orderQuantity_eq_iff_eq_depletionTime {D θ W Ta : ℝ} (hD : 0 < D) (hθ : 0 < θ)
    (hW : 0 ≤ W) : orderQuantity D θ Ta = W ↔ Ta = depletionTime D θ W := by
  nth_rw 1 [← orderQuantity_depletionTime hD hθ hW]
  exact (strictMono_orderQuantity hD hθ).injective.eq_iff

/-- At time `T - depletionTime D θ W` during any cycle of length `T`, the remaining inventory
equals the owned-warehouse capacity `W` whenever `0 < D`, `0 < θ`, and `0 ≤ W`. -/
theorem inventoryLevel_sub_depletionTime {D θ W : ℝ} (hD : 0 < D) (hθ : 0 < θ) (hW : 0 ≤ W)
    (T : ℝ) : inventoryLevel D θ T (T - depletionTime D θ W) = W := by
  rw [inventoryLevel_def, sub_sub_cancel, ← orderQuantity_def]
  exact orderQuantity_depletionTime hD hθ hW

/-! ### Section 3.1 and Section 3.2: Cost and Case 2 interest components -/

/-- Closed-form expression `c * D / (θ * T) * (exp (θ * T) - θ * T - 1)` for the annual
deteriorating cost when `θ ≠ 0` and `T ≠ 0`. -/
theorem deterioratingCost_eq {c D θ T : ℝ} (hθ : θ ≠ 0) (hT : T ≠ 0) :
    deterioratingCost c D θ T = c * D / (θ * T) * (exp (θ * T) - θ * T - 1) := by
  rw [deterioratingCost_def, orderQuantity_def]
  field_simp
  ring

/-- Integral representation of the annual deteriorating cost as `c * θ / T` times the cumulative
inventory `∫ t in 0..T, inventoryLevel D θ T t` over the cycle `[0, T]`, for `θ ≠ 0` and
`0 < T`. -/
theorem deterioratingCost_eq_integral {c D θ T : ℝ} (hθ : θ ≠ 0) (hT : 0 < T) :
    deterioratingCost c D θ T = c * θ / T * ∫ t in (0 : ℝ)..T, inventoryLevel D θ T t := by
  let G : ℝ → ℝ := fun t ↦ -(1 / θ) * (inventoryLevel D θ T t + D * t)
  have hG : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt G (inventoryLevel D θ T t) t := by
    intro t _
    have hd : HasDerivAt (fun u ↦ inventoryLevel D θ T u + D * u)
        (-D * exp (θ * (T - t)) + D * 1) t :=
      (hasDerivAt_inventoryLevel hθ T t).add ((hasDerivAt_id t).const_mul D)
    have hmul := hd.const_mul (-(1 / θ))
    convert hmul using 1
    rw [inventoryLevel_def]
    field_simp
    ring
  have hcont : Continuous (inventoryLevel D θ T) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_inventoryLevel hθ T t).continuousAt
  have hint : ∫ t in (0 : ℝ)..T, inventoryLevel D θ T t = G T - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable 0 T)
  rw [hint, deterioratingCost_eq hθ hT.ne']
  simp only [G, inventoryLevel_at_cycle, inventoryLevel_zero, orderQuantity_def, mul_zero,
    add_zero, zero_add]
  have hT_ne : T ≠ 0 := hT.ne'
  field_simp
  ring

/-- For positive purchasing cost `0 < c`, positive demand `0 < D`, positive deterioration rate
`0 < θ`, and positive cycle length `0 < T`, the annual deteriorating cost is strictly positive. -/
theorem deterioratingCost_pos {c D θ T : ℝ} (hc : 0 < c) (hD : 0 < D) (hθ : 0 < θ) (hT : 0 < T) :
    0 < deterioratingCost c D θ T := by
  rw [deterioratingCost_eq hθ.ne' hT.ne']
  have hexp : 0 < exp (θ * T) - θ * T - 1 := by
    have hlt := add_one_lt_exp (mul_pos hθ hT).ne'
    linarith
  exact mul_pos (div_pos (mul_pos hc hD) (mul_pos hθ hT)) hexp

/-- Difference between the purchasing-cost-weighted annual deteriorating cost and the
holding-cost-weighted expression `liaoDeterioratingCost` when `θ ≠ 0` and `T ≠ 0`. -/
theorem deterioratingCost_sub_liaoDeterioratingCost {c h D θ T : ℝ} (hθ : θ ≠ 0) (hT : T ≠ 0) :
    deterioratingCost c D θ T - liaoDeterioratingCost h D θ T =
      (c - h) * D / (θ * T) * (exp (θ * T) - θ * T - 1) := by
  rw [deterioratingCost_eq hθ hT, liaoDeterioratingCost_def]
  ring

/-- Integral representation of the annualized sales-period interest earned over `[N, T]` as
`s * Ie / T * ∫ t in N..T, D * t`, for `T ≠ 0`. -/
theorem interestEarnedSalesPeriod_eq_integral {s D Ie N T : ℝ} (hT : T ≠ 0) :
    interestEarnedSalesPeriod s D Ie N T = s * Ie / T * ∫ t in N..T, D * t := by
  let F : ℝ → ℝ := fun t ↦ D * (t * t * (1 / 2))
  have hF : ∀ t ∈ Set.uIcc N T, HasDerivAt F (D * t) t := by
    intro t _
    have hsq : HasDerivAt (fun u : ℝ ↦ u * u * (1 / 2)) ((1 * t + t * 1) * (1 / 2)) t :=
      ((hasDerivAt_id t).mul (hasDerivAt_id t)).mul_const (1 / 2)
    have hmul := hsq.const_mul D
    convert hmul using 1
    ring
  have hcont : Continuous (fun t : ℝ ↦ D * t) := continuous_const.mul continuous_id
  have hint : ∫ t in N..T, D * t = F T - F N :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable N T)
  rw [hint, interestEarnedSalesPeriod_def]
  apply mul_left_cancel₀ hT
  field_simp
  ring

/-- For positive selling price `0 < s`, positive demand `0 < D`, positive interest rate `0 < Ie`,
nonnegative customer credit delay `0 ≤ N`, and `N < T`, the annualized sales-period interest
earned on `[N, T]` is strictly positive. -/
theorem interestEarnedSalesPeriod_pos {s D Ie N T : ℝ} (hs : 0 < s) (hD : 0 < D) (hIe : 0 < Ie)
    (hN : 0 ≤ N) (hNT : N < T) :
    0 < interestEarnedSalesPeriod s D Ie N T := by
  rw [interestEarnedSalesPeriod_def]
  have hT : 0 < T := hN.trans_lt hNT
  have hsum : 0 < D * N + D * T := add_pos_of_nonneg_of_pos (mul_nonneg hD.le hN) (mul_pos hD hT)
  exact div_pos (mul_pos (mul_pos (mul_pos hs hIe) hsum) (sub_pos.mpr hNT)) (mul_pos two_pos hT)

/-- Under nonnegative parameters `0 ≤ s`, `0 ≤ D`, `0 ≤ Ie`, `0 ≤ N ≤ T ≤ M`, and `0 < T`, the
annualized post-depletion interest earned on `[T, M]` is nonnegative. -/
theorem interestEarnedPostDepletion_nonneg {s D Ie N M T : ℝ} (hs : 0 ≤ s) (hD : 0 ≤ D)
    (hIe : 0 ≤ Ie) (hN : 0 ≤ N) (hNT : N ≤ T) (hTM : T ≤ M) (hT : 0 < T) :
    0 ≤ interestEarnedPostDepletion s D Ie N M T := by
  rw [interestEarnedPostDepletion_def]
  have hsq : 0 ≤ T ^ 2 - N ^ 2 := by
    have hfac : T ^ 2 - N ^ 2 = (T - N) * (T + N) := by ring
    rw [hfac]
    exact mul_nonneg (sub_nonneg.mpr hNT) (add_nonneg hT.le hN)
  have hbase : 0 ≤ s * D * T + s * D * Ie * (T ^ 2 - N ^ 2) / 2 :=
    add_nonneg (mul_nonneg (mul_nonneg hs hD) hT.le)
      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs hD) hIe) hsq) zero_le_two)
  exact div_nonneg (mul_nonneg (mul_nonneg hbase (sub_nonneg.mpr hTM)) hIe) hT.le

/-- Decomposition of Case 2 annual interest earned into the sum of active sales-period interest
on `[N, T]` and post-depletion compounded interest on `[T, M]`, when `T ≠ 0`. -/
theorem interestEarnedCase2_eq_add {s D Ie N M T : ℝ} (hT : T ≠ 0) :
    interestEarnedSalesPeriod s D Ie N T + interestEarnedPostDepletion s D Ie N M T =
      interestEarnedCase2 s D Ie N M T := by
  rw [interestEarnedSalesPeriod_def, interestEarnedPostDepletion_def, interestEarnedCase2_def]
  apply mul_left_cancel₀ hT
  field_simp
  ring

/-- In Case 2 (`0 ≤ N < T ≤ M`) with positive selling price `0 < s`, positive demand `0 < D`, and
positive interest rate `0 < Ie`, the combined annual interest earned is strictly positive. -/
theorem interestEarnedCase2_pos {s D Ie N M T : ℝ} (hs : 0 < s) (hD : 0 < D) (hIe : 0 < Ie)
    (hN : 0 ≤ N) (hNT : N < T) (hTM : T ≤ M) :
    0 < interestEarnedCase2 s D Ie N M T := by
  have hT : 0 < T := hN.trans_lt hNT
  rw [← interestEarnedCase2_eq_add hT.ne']
  exact add_pos_of_pos_of_nonneg
    (interestEarnedSalesPeriod_pos hs hD hIe hN hNT)
    (interestEarnedPostDepletion_nonneg hs.le hD.le hIe.le hN hNT.le hTM hT)

/-- Difference between the compounded Case 2 annual interest earned `interestEarnedCase2` and the
uncompounded expression `liaoInterestEarnedCase2`, isolating the compound-interest term
`s * D * (T ^ 2 - N ^ 2) * Ie ^ 2 * (M - T) / (2 * T)` for `T ≠ 0`. -/
theorem interestEarnedCase2_sub_liaoInterestEarnedCase2 {s D Ie N M T : ℝ} (hT : T ≠ 0) :
    interestEarnedCase2 s D Ie N M T - liaoInterestEarnedCase2 s D Ie N M T =
      s * D * (T ^ 2 - N ^ 2) * Ie ^ 2 * (M - T) / (2 * T) := by
  rw [interestEarnedCase2_def, liaoInterestEarnedCase2_def]
  apply mul_left_cancel₀ hT
  field_simp
  ring

/-- Expanded closed-form expression for the Case 2 capacity-exceeding retailer total annual cost
`totalCost3`. -/
theorem totalCost3_eq_formula (A D k c θ h W s Ie N M T : ℝ) :
    totalCost3 A D k c θ h W s Ie N M T =
      A / T + D * (k + c * θ) / (θ ^ 2 * T) * (exp (θ * T) - θ * T - 1) -
        (k - h) / (θ ^ 2 * T) *
          (D * (exp (θ * depletionTime D θ W) - θ * depletionTime D θ W - 1) +
            θ ^ 2 * W * (T - depletionTime D θ W)) -
        1 / (2 * T) *
          (s * D * Ie * (T ^ 2 - N ^ 2) +
            (2 * s * D * T + s * D * (T ^ 2 - N ^ 2) * Ie) * Ie * (M - T)) := by
  rw [totalCost3_def, baseCost3_def, interestEarnedCase2_def]
  ring

end Papers.arxiv_1910_06594.DeterioratingInventory

end
