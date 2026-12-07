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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Definitions for Two-Level Trade-Credit Deteriorating Inventory

This module defines the inventory trajectories, order quantities, owned-warehouse depletion time,
annual cost components, Case 2 interest-earned terms, capacity-exceeding total annual cost
$TC_3(T)$, auxiliary cubic polynomial, and boundary decision threshold $\Delta_3$ for an economic
order quantity model of exponentially deteriorating items under limited owned-warehouse capacity and
two-level permissible delay in payments (`arXiv:1910.06594v2`). Alongside the corrected expressions
and true derivative boundary threshold, we also record the baseline expressions from Liao (2014) and
the intermediate derivative formulas printed in `arXiv:1910.06594v2` for formal comparison.

## Main declarations

- `Papers.arxiv_1910_06594.DeterioratingInventory.creditThreshold`: trade-credit revenue threshold
  $W^* = s D M + \frac{1}{2} s I_e D M^2$.
- `Papers.arxiv_1910_06594.DeterioratingInventory.inventoryLevel`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.orderQuantity`: inventory level
  $I(t) = \frac{D}{\theta}(e^{\theta(T - t)} - 1)$ on $[0, T]$ and initial order size
  $Q = \frac{D}{\theta}(e^{\theta T} - 1)$.
- `Papers.arxiv_1910_06594.DeterioratingInventory.depletionTime`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.exp_mul_depletionTime`: owned-warehouse exhaustion
  time $T_a = \frac{1}{\theta} \ln(\frac{\theta W}{D} + 1)$ and its exponential inversion identity
  $e^{\theta T_a} = \frac{\theta W}{D} + 1$.
- `Papers.arxiv_1910_06594.DeterioratingInventory.deterioratingCost`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.liaoDeterioratingCost`: annual deteriorating cost
  $\frac{c(Q - D T)}{T}$ and the prior holding-cost-weighted expression.
- `Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedSalesPeriod`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedPostDepletion`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedCase2`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.liaoInterestEarnedCase2`: annual interest earned
  on $[N, T]$ and $[T, M]$, their combined Case 2 ($N < T \le M$) annual interest earned, and the
  prior incomplete formula.
- `Papers.arxiv_1910_06594.DeterioratingInventory.baseCost3`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.totalCost3`: non-interest cost part and total
  annual cost $TC_3(T)$ in the capacity-exceeding Case 2 regime.
- `Papers.arxiv_1910_06594.DeterioratingInventory.auxCubic`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.decisionDelta3`: auxiliary cubic
  $f(T) = T^2 + N^2 + I_e(N^2 - T^2 + 2 T^3)$ and exact boundary numerator $\Delta_3$ satisfying
  $TC_3'(M) = \frac{\Delta_3}{(\theta M)^2}$.
- `Papers.arxiv_1910_06594.DeterioratingInventory.paperTotalCost3Deriv`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.paperTotalCost3SecondDeriv`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.paperDecisionDelta3`: printed first-derivative,
  second-derivative, and $\Delta_3$ formulas recorded for algebraic comparison.

## Source correspondence

- Source preprint: `arXiv:1910.06594v2` (`Optimal_Inventory.tex`):
  - Section 2 (Notations): `Papers.arxiv_1910_06594.DeterioratingInventory.creditThreshold`.
  - Section 3, Eq. (3) and Eq. (4):
    `Papers.arxiv_1910_06594.DeterioratingInventory.inventoryLevel`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.orderQuantity`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.depletionTime`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.exp_mul_depletionTime`.
  - Section 3.1 (Estimation of total annual cost components):
    `Papers.arxiv_1910_06594.DeterioratingInventory.deterioratingCost`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.liaoDeterioratingCost`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedSalesPeriod`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedPostDepletion`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedCase2`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.liaoInterestEarnedCase2`.
  - Section 3.2 (Implications of corrected term on the total annual cost):
    `Papers.arxiv_1910_06594.DeterioratingInventory.baseCost3`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.totalCost3`.
  - Section 3.3 and Section 4, Eq. (7), Eq. (8), and Table 1:
    `Papers.arxiv_1910_06594.DeterioratingInventory.auxCubic`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.decisionDelta3`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.paperTotalCost3Deriv`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.paperTotalCost3SecondDeriv`,
    `Papers.arxiv_1910_06594.DeterioratingInventory.paperDecisionDelta3`.
-/

public section

namespace Papers.arxiv_1910_06594.DeterioratingInventory

open Real

/-! ### Section 2: Trade-credit threshold -/

/-- Retailer trade-credit revenue threshold `s * D * M + s * Ie * D * M ^ 2 / 2` in terms of unit
selling price `s`, annual demand rate `D`, interest rate earned `Ie`, and supplier permissible delay
`M`. -/
noncomputable def creditThreshold (s D Ie M : ℝ) : ℝ :=
  s * D * M + s * Ie * D * M ^ 2 / 2

/-- Explicit formula for `Papers.arxiv_1910_06594.DeterioratingInventory.creditThreshold`. -/
theorem creditThreshold_def (s D Ie M : ℝ) :
    creditThreshold s D Ie M = s * D * M + s * Ie * D * M ^ 2 / 2 := by
  rfl

/-- At zero supplier delay `M = 0`, the trade-credit revenue threshold vanishes. -/
@[simp, grind =]
theorem creditThreshold_zero_delay (s D Ie : ℝ) : creditThreshold s D Ie 0 = 0 := by
  simp [creditThreshold_def]

/-- At zero unit selling price `s = 0`, the trade-credit revenue threshold vanishes. -/
@[simp, grind =]
theorem creditThreshold_zero_price (D Ie M : ℝ) : creditThreshold 0 D Ie M = 0 := by
  simp [creditThreshold_def]

/-! ### Section 3: Inventory level, order quantity, and owned-warehouse depletion time -/

/-- Instantaneous inventory level `D / θ * (exp (θ * (T - t)) - 1)` at time `t` during a
replenishment cycle of length `T` under constant demand rate `D` and deterioration rate `θ`. -/
noncomputable def inventoryLevel (D θ T t : ℝ) : ℝ :=
  D / θ * (exp (θ * (T - t)) - 1)

/-- Explicit formula for `Papers.arxiv_1910_06594.DeterioratingInventory.inventoryLevel`. -/
theorem inventoryLevel_def (D θ T t : ℝ) :
    inventoryLevel D θ T t = D / θ * (exp (θ * (T - t)) - 1) := by
  rfl

/-- At the end of the replenishment cycle `t = T`, the inventory level reaches zero. -/
@[simp, grind =]
theorem inventoryLevel_at_cycle (D θ T : ℝ) : inventoryLevel D θ T T = 0 := by
  simp [inventoryLevel_def]

/-- Under zero demand `D = 0`, the inventory level vanishes identically. -/
@[simp, grind =]
theorem inventoryLevel_zero_demand (θ T t : ℝ) : inventoryLevel 0 θ T t = 0 := by
  simp [inventoryLevel_def]

/-- Initial order quantity `D / θ * (exp (θ * T) - 1)` for a replenishment cycle of length `T`
under demand rate `D` and deterioration rate `θ`. -/
noncomputable def orderQuantity (D θ T : ℝ) : ℝ :=
  D / θ * (exp (θ * T) - 1)

/-- Explicit formula for `Papers.arxiv_1910_06594.DeterioratingInventory.orderQuantity`. -/
theorem orderQuantity_def (D θ T : ℝ) :
    orderQuantity D θ T = D / θ * (exp (θ * T) - 1) := by
  rfl

/-- For a zero-length replenishment cycle `T = 0`, the order quantity vanishes. -/
@[simp, grind =]
theorem orderQuantity_zero (D θ : ℝ) : orderQuantity D θ 0 = 0 := by
  simp [orderQuantity_def]

/-- At the start of the cycle `t = 0`, the inventory level equals `orderQuantity D θ T`. -/
@[simp, grind =]
theorem inventoryLevel_zero (D θ T : ℝ) : inventoryLevel D θ T 0 = orderQuantity D θ T := by
  simp [inventoryLevel_def, orderQuantity_def]

/-- Cycle length `1 / θ * log (θ * W / D + 1)` at which an initial inventory equal to owned
warehouse capacity `W` is exhausted under demand rate `D` and deterioration rate `θ`. -/
noncomputable def depletionTime (D θ W : ℝ) : ℝ :=
  1 / θ * log (θ * W / D + 1)

/-- Explicit logarithmic formula for `DeterioratingInventory.depletionTime`. -/
theorem depletionTime_def (D θ W : ℝ) :
    depletionTime D θ W = 1 / θ * log (θ * W / D + 1) := by
  rfl

/-- At zero owned-warehouse capacity `W = 0`, the depletion time vanishes. -/
@[simp, grind =]
theorem depletionTime_zero_capacity (D θ : ℝ) : depletionTime D θ 0 = 0 := by
  simp [depletionTime_def]

/-- For positive demand `0 < D`, positive deterioration rate `0 < θ`, and nonnegative capacity
`0 ≤ W`, exponentiating `θ * depletionTime D θ W` recovers `θ * W / D + 1`. -/
theorem exp_mul_depletionTime {D θ W : ℝ} (hD : 0 < D) (hθ : 0 < θ) (hW : 0 ≤ W) :
    exp (θ * depletionTime D θ W) = θ * W / D + 1 := by
  rw [depletionTime_def, ← mul_assoc, mul_one_div_cancel hθ.ne', one_mul]
  exact exp_log (add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg hθ.le hW) hD.le) zero_lt_one)

/-! ### Section 3.1: Annual deteriorating cost and Case 2 interest earned -/

/-- Annual deteriorating cost `c * (orderQuantity D θ T - D * T) / T` with unit purchasing cost
`c`, demand rate `D`, deterioration rate `θ`, and replenishment cycle length `T`. -/
noncomputable def deterioratingCost (c D θ T : ℝ) : ℝ :=
  c * (orderQuantity D θ T - D * T) / T

/-- Explicit formula for `Papers.arxiv_1910_06594.DeterioratingInventory.deterioratingCost`. -/
theorem deterioratingCost_def (c D θ T : ℝ) :
    deterioratingCost c D θ T = c * (orderQuantity D θ T - D * T) / T := by
  rfl

/-- At zero unit purchasing cost `c = 0`, the annual deteriorating cost vanishes. -/
@[simp, grind =]
theorem deterioratingCost_zero_unitCost (D θ T : ℝ) : deterioratingCost 0 D θ T = 0 := by
  simp [deterioratingCost_def]

/-- Holding-cost-weighted annual deteriorating-cost expression
`D * h * (exp (θ * T) - θ * T - 1) / (θ * T)` using unit holding cost `h` in place of unit
purchasing cost. -/
noncomputable def liaoDeterioratingCost (h D θ T : ℝ) : ℝ :=
  D * h * (exp (θ * T) - θ * T - 1) / (θ * T)

/-- Explicit formula for `Papers.arxiv_1910_06594.DeterioratingInventory.liaoDeterioratingCost`. -/
theorem liaoDeterioratingCost_def (h D θ T : ℝ) :
    liaoDeterioratingCost h D θ T = D * h * (exp (θ * T) - θ * T - 1) / (θ * T) := by
  rfl

/-- Annualized interest earned `s * Ie * (D * N + D * T) * (T - N) / (2 * T)` during the active
sales subinterval `[N, T]` when `N < T ≤ M`. -/
noncomputable def interestEarnedSalesPeriod (s D Ie N T : ℝ) : ℝ :=
  s * Ie * (D * N + D * T) * (T - N) / (2 * T)

/-- Explicit formula for
`Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedSalesPeriod`. -/
theorem interestEarnedSalesPeriod_def (s D Ie N T : ℝ) :
    interestEarnedSalesPeriod s D Ie N T = s * Ie * (D * N + D * T) * (T - N) / (2 * T) := by
  rfl

/-- When the cycle length equals the customer credit period `T = N`, sales-period interest earned
vanishes. -/
@[simp, grind =]
theorem interestEarnedSalesPeriod_self (s D Ie N : ℝ) :
    interestEarnedSalesPeriod s D Ie N N = 0 := by
  simp [interestEarnedSalesPeriod_def]

/-- Annualized interest earned `(s * D * T + s * D * Ie * (T ^ 2 - N ^ 2) / 2) * (M - T) * Ie / T`
on accumulated sales revenue and prior interest over the post-depletion subinterval `[T, M]`. -/
noncomputable def interestEarnedPostDepletion (s D Ie N M T : ℝ) : ℝ :=
  (s * D * T + s * D * Ie * (T ^ 2 - N ^ 2) / 2) * (M - T) * Ie / T

/-- Explicit formula for
`Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedPostDepletion`. -/
theorem interestEarnedPostDepletion_def (s D Ie N M T : ℝ) :
    interestEarnedPostDepletion s D Ie N M T =
      (s * D * T + s * D * Ie * (T ^ 2 - N ^ 2) / 2) * (M - T) * Ie / T := by
  rfl

/-- When the cycle length reaches the supplier credit delay `T = M`, post-depletion interest earned
vanishes. -/
@[simp, grind =]
theorem interestEarnedPostDepletion_at_supplierDelay (s D Ie N M : ℝ) :
    interestEarnedPostDepletion s D Ie N M M = 0 := by
  simp [interestEarnedPostDepletion_def]

/-- Combined annual interest earned in Case 2 (`N < T ≤ M`), summing interest accrued during
`[N, T]` and compounded over `[T, M]`. -/
noncomputable def interestEarnedCase2 (s D Ie N M T : ℝ) : ℝ :=
  (s * D * Ie * (T ^ 2 - N ^ 2) +
    (2 * s * D * T + s * D * (T ^ 2 - N ^ 2) * Ie) * Ie * (M - T)) / (2 * T)

/-- Explicit formula for `Papers.arxiv_1910_06594.DeterioratingInventory.interestEarnedCase2`. -/
theorem interestEarnedCase2_def (s D Ie N M T : ℝ) :
    interestEarnedCase2 s D Ie N M T =
      (s * D * Ie * (T ^ 2 - N ^ 2) +
        (2 * s * D * T + s * D * (T ^ 2 - N ^ 2) * Ie) * Ie * (M - T)) / (2 * T) := by
  rfl

/-- At zero interest rate `Ie = 0`, Case 2 annual interest earned vanishes. -/
@[simp, grind =]
theorem interestEarnedCase2_zero_rate (s D N M T : ℝ) :
    interestEarnedCase2 s D 0 N M T = 0 := by
  simp [interestEarnedCase2_def]

/-- Uncompounded Case 2 annual interest-earned expression
`s * Ie * D * (2 * M * T - N ^ 2 - T ^ 2) / (2 * T)`. -/
noncomputable def liaoInterestEarnedCase2 (s D Ie N M T : ℝ) : ℝ :=
  s * Ie * D * (2 * M * T - N ^ 2 - T ^ 2) / (2 * T)

/-- Explicit formula for `DeterioratingInventory.liaoInterestEarnedCase2`. -/
theorem liaoInterestEarnedCase2_def (s D Ie N M T : ℝ) :
    liaoInterestEarnedCase2 s D Ie N M T =
      s * Ie * D * (2 * M * T - N ^ 2 - T ^ 2) / (2 * T) := by
  rfl

/-! ### Section 3.2: Capacity-exceeding total annual cost in Case 2 -/

/-- Non-interest annual cost component combining ordering, deterioration, rented-warehouse holding,
and owned-warehouse holding costs when the replenishment cycle exceeds owned-warehouse depletion
time (`T > depletionTime D θ W`). -/
noncomputable def baseCost3 (A D k c θ h W T : ℝ) : ℝ :=
  A / T + D * (k + c * θ) / (θ ^ 2 * T) * (exp (θ * T) - θ * T - 1) -
    (k - h) / (θ ^ 2 * T) *
      (D * (exp (θ * depletionTime D θ W) - θ * depletionTime D θ W - 1) +
        θ ^ 2 * W * (T - depletionTime D θ W))

/-- Explicit formula for `Papers.arxiv_1910_06594.DeterioratingInventory.baseCost3`. -/
theorem baseCost3_def (A D k c θ h W T : ℝ) :
    baseCost3 A D k c θ h W T =
      A / T + D * (k + c * θ) / (θ ^ 2 * T) * (exp (θ * T) - θ * T - 1) -
        (k - h) / (θ ^ 2 * T) *
          (D * (exp (θ * depletionTime D θ W) - θ * depletionTime D θ W - 1) +
            θ ^ 2 * W * (T - depletionTime D θ W)) := by
  rfl

/-- Retailer total annual cost `baseCost3 A D k c θ h W T - interestEarnedCase2 s D Ie N M T` in
the capacity-exceeding Case 2 window (`max N (depletionTime D θ W) < T ≤ M`). -/
noncomputable def totalCost3 (A D k c θ h W s Ie N M T : ℝ) : ℝ :=
  baseCost3 A D k c θ h W T - interestEarnedCase2 s D Ie N M T

/-- Explicit decomposition of `Papers.arxiv_1910_06594.DeterioratingInventory.totalCost3` into
`baseCost3` minus `interestEarnedCase2`. -/
theorem totalCost3_def (A D k c θ h W s Ie N M T : ℝ) :
    totalCost3 A D k c θ h W s Ie N M T =
      baseCost3 A D k c θ h W T - interestEarnedCase2 s D Ie N M T := by
  rfl

/-! ### Section 3.3 and Section 4: Auxiliary cubic, decision threshold, and printed formulas -/

/-- Auxiliary cubic polynomial `T ^ 2 + N ^ 2 + Ie * (N ^ 2 - T ^ 2 + 2 * T ^ 3)` appearing in the
second-derivative analysis of Case 2 annual cost. -/
def auxCubic (N Ie T : ℝ) : ℝ :=
  T ^ 2 + N ^ 2 + Ie * (N ^ 2 - T ^ 2 + 2 * T ^ 3)

/-- Explicit polynomial formula for `Papers.arxiv_1910_06594.DeterioratingInventory.auxCubic`. -/
theorem auxCubic_def (N Ie T : ℝ) :
    auxCubic N Ie T = T ^ 2 + N ^ 2 + Ie * (N ^ 2 - T ^ 2 + 2 * T ^ 3) := by
  rfl

/-- At `T = 0`, the auxiliary cubic evaluates to `N ^ 2 * (1 + Ie)`. -/
@[simp, grind =]
theorem auxCubic_zero (N Ie : ℝ) : auxCubic N Ie 0 = N ^ 2 * (1 + Ie) := by
  rw [auxCubic_def]
  ring

/-- Exact boundary decision numerator `Δ₃` such that the derivative of `totalCost3` at `T = M`
equals `decisionDelta3 A D k c θ h W s Ie N M / (θ * M) ^ 2`. -/
noncomputable def decisionDelta3 (A D k c θ h W s Ie N M : ℝ) : ℝ :=
  -θ ^ 2 * A + D * (k + c * θ) * (θ * M * exp (θ * M) - exp (θ * M) + 1) -
    D * (k - h) *
      (θ * depletionTime D θ W * exp (θ * depletionTime D θ W) -
        exp (θ * depletionTime D θ W) + 1) -
    D * s * Ie * θ ^ 2 / 2 * ((N ^ 2 - M ^ 2) * (1 + M * Ie))

/-- Explicit formula for `Papers.arxiv_1910_06594.DeterioratingInventory.decisionDelta3`. -/
theorem decisionDelta3_def (A D k c θ h W s Ie N M : ℝ) :
    decisionDelta3 A D k c θ h W s Ie N M =
      -θ ^ 2 * A + D * (k + c * θ) * (θ * M * exp (θ * M) - exp (θ * M) + 1) -
        D * (k - h) *
          (θ * depletionTime D θ W * exp (θ * depletionTime D θ W) -
            exp (θ * depletionTime D θ W) + 1) -
        D * s * Ie * θ ^ 2 / 2 * ((N ^ 2 - M ^ 2) * (1 + M * Ie)) := by
  rfl

/-- Printed first-derivative expression for the Case 2 capacity-exceeding total annual cost with
respect to cycle length `T`. -/
noncomputable def paperTotalCost3Deriv (A D k c θ h W s Ie N T : ℝ) : ℝ :=
  1 / (θ * T) ^ 2 *
      (-θ ^ 2 * A + D * (k + c * θ) * (θ * T * exp (θ * T) - exp (θ * T) + 1) -
        D * (k - h) *
          (θ * depletionTime D θ W * exp (θ * depletionTime D θ W) -
            exp (θ * depletionTime D θ W) + 1)) -
    D * s * Ie / (2 * T ^ 2) * ((N ^ 2 - T ^ 2) + (1 + T * Ie) + (N ^ 2 + T ^ 2) * Ie)

/-- Explicit formula for
`Papers.arxiv_1910_06594.DeterioratingInventory.paperTotalCost3Deriv`. -/
theorem paperTotalCost3Deriv_def (A D k c θ h W s Ie N T : ℝ) :
    paperTotalCost3Deriv A D k c θ h W s Ie N T =
      1 / (θ * T) ^ 2 *
          (-θ ^ 2 * A + D * (k + c * θ) * (θ * T * exp (θ * T) - exp (θ * T) + 1) -
            D * (k - h) *
              (θ * depletionTime D θ W * exp (θ * depletionTime D θ W) -
                exp (θ * depletionTime D θ W) + 1)) -
        D * s * Ie / (2 * T ^ 2) * ((N ^ 2 - T ^ 2) + (1 + T * Ie) + (N ^ 2 + T ^ 2) * Ie) := by
  rfl

/-- Printed second-derivative expression for the Case 2 capacity-exceeding total annual cost with
respect to cycle length `T`, expressed via `auxCubic N Ie T`. -/
noncomputable def paperTotalCost3SecondDeriv (A D k c θ h W s Ie N T : ℝ) : ℝ :=
  2 * A / T ^ 3 +
    D * (k + c * θ) / (θ ^ 2 * T ^ 3) *
      (θ ^ 2 * T ^ 2 * exp (θ * T) - 2 * θ * T * exp (θ * T) + 2 * exp (θ * T) - 2) +
    2 * D * (k - h) / (θ ^ 2 * T ^ 3) *
      (θ * depletionTime D θ W * exp (θ * depletionTime D θ W) -
        exp (θ * depletionTime D θ W) + 1) +
    D * s * Ie / (2 * T ^ 3) * auxCubic N Ie T

/-- Explicit formula for
`Papers.arxiv_1910_06594.DeterioratingInventory.paperTotalCost3SecondDeriv`. -/
theorem paperTotalCost3SecondDeriv_def (A D k c θ h W s Ie N T : ℝ) :
    paperTotalCost3SecondDeriv A D k c θ h W s Ie N T =
      2 * A / T ^ 3 +
        D * (k + c * θ) / (θ ^ 2 * T ^ 3) *
          (θ ^ 2 * T ^ 2 * exp (θ * T) - 2 * θ * T * exp (θ * T) + 2 * exp (θ * T) - 2) +
        2 * D * (k - h) / (θ ^ 2 * T ^ 3) *
          (θ * depletionTime D θ W * exp (θ * depletionTime D θ W) -
            exp (θ * depletionTime D θ W) + 1) +
        D * s * Ie / (2 * T ^ 3) * auxCubic N Ie T := by
  rfl

/-- Printed boundary decision numerator `Δ₃` at `T = M`. -/
noncomputable def paperDecisionDelta3 (A D k c θ h W s Ie N M : ℝ) : ℝ :=
  -θ ^ 2 * A + D * (k + c * θ) * (θ * M * exp (θ * M) - exp (θ * M) + 1) -
    D * (k - h) *
      (θ * depletionTime D θ W * exp (θ * depletionTime D θ W) -
        exp (θ * depletionTime D θ W) + 1) -
    D * s * Ie * θ ^ 2 / 2 * ((N ^ 2 - M ^ 2) + (1 + M * Ie) + (N ^ 2 + M ^ 2) * Ie)

/-- Explicit formula for
`Papers.arxiv_1910_06594.DeterioratingInventory.paperDecisionDelta3`. -/
theorem paperDecisionDelta3_def (A D k c θ h W s Ie N M : ℝ) :
    paperDecisionDelta3 A D k c θ h W s Ie N M =
      -θ ^ 2 * A + D * (k + c * θ) * (θ * M * exp (θ * M) - exp (θ * M) + 1) -
        D * (k - h) *
          (θ * depletionTime D θ W * exp (θ * depletionTime D θ W) -
            exp (θ * depletionTime D θ W) + 1) -
        D * s * Ie * θ ^ 2 / 2 * ((N ^ 2 - M ^ 2) + (1 + M * Ie) + (N ^ 2 + M ^ 2) * Ie) := by
  rfl

end Papers.arxiv_1910_06594.DeterioratingInventory

end
