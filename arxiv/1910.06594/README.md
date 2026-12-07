# Comments on the "Optimal strategy of deteriorating items with capacity constraints under two-levels of trade credit policy"

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the continuous-time deteriorating-inventory and two-level trade-credit
technical note by Sunil Tiwari, Masih Fadaki, and Anuj Kumar Sharma (`arXiv:1910.06594v2`).

## Formalization Notes

The notes below record three calculation discrepancies identified during the Lean 4 formalization of
Sunil Tiwari, Masih Fadaki, and Anuj Kumar Sharma, *Comments on the "Optimal strategy of
deteriorating items with capacity constraints under two-levels of trade credit policy"*,
`arXiv:1910.06594v2` (`Optimal_Inventory.tex`). Notably, both Lemma 3.2 and the main convexity
result Theorem 3.1 hold as stated under the exact derivatives.

All counterexamples below are proved on `ℝ` using the paper's own Section 5 benchmark parameter set
($\theta = 0.00001$, $D = 9{,}000{,}000$, $A = 1224.04585$, $c = 1.9999$, $s = 2$, $k = 1.1$,
$h = 1$, $I_e = 0.000005$, $I_p = 0.15$, $N = 0.0161$, $M = 0.0165$, $W = 144{,}900$), which
satisfies every standing positivity and Configuration 1 ordering assumption
(`Papers.arxiv_1910_06594.DeterioratingInventory.benchmark_configuration1_ordering`:
$0 < T_a < N < M < W^*$).

---

### 1. First and Second Derivatives of $TC_3(T)$ and Boundary Threshold $\Delta_3$

- **Source location**: `arXiv:1910.06594v2`, `Optimal_Inventory.tex`, Section 3.3 unnumbered
  displays on lines 345–361, Eq. (7) (line 366), and Section 4 unnumbered displays on lines
  412–446.
- **Note**: For the amended Case 2 annual interest-earned term
  $$\mathrm{IE}_2(T) = \frac{s D I_e (T^2 - N^2) + \bigl(2 s D T + s D (T^2 - N^2) I_e\bigr) I_e (M - T)}{2 T},$$
  differentiating $-\mathrm{IE}_2(T)$ with respect to $T > 0$ yields
  $$-\frac{d}{dT}\mathrm{IE}_2(T) = -\frac{D s I_e}{2 T^2}\Bigl((N^2 - T^2)(1 + T I_e) + (N^2 + T^2) I_e (M - T)\Bigr) = -\frac{D s I_e}{2 T^2}\Bigl((N^2 - T^2) + I_e\bigl(M(N^2 + T^2) - 2 T^3\bigr)\Bigr)$$
  and second derivative
  $$-\frac{d^2}{dT^2}\mathrm{IE}_2(T) = \frac{D s I_e}{T^3}\Bigl(N^2(1 + M I_e) + I_e T^3\Bigr) = \frac{D s I_e}{T^3}\Bigl(N^2 + I_e(T^3 + M N^2)\Bigr).$$
  In Section 3.3 and Section 4 (`Optimal_Inventory.tex`, lines 346–355, 366, and 413–446), the
  displayed formulas (`paperTotalCost3Deriv`, `paperTotalCost3SecondDeriv`, `paperDecisionDelta3`)
  replace multiplication with addition in $(N^2 - T^2)(1 + T I_e)$ and omit the post-depletion
  factor $(M - T)$: the interest-earned contribution to $TC_3'(T)$ is written without $M$ as
  $$-\frac{D s I_e}{2 T^2}\Bigl\{(N^2 - T^2) + (1 + T I_e) + (N^2 + T^2) I_e\Bigr\},$$
  the second-derivative contribution in Eq. (7) is written as
  $$\frac{D s I_e}{2 T^3}\Bigl\{T^2 + N^2 + I_e(N^2 - T^2 + 2 T^3)\Bigr\},$$
  and at $T = M$ (where $(M - T)$ vanishes) the numerator $\Delta_3$ in $TC_3'(M) = \frac{\Delta_3}{(\theta M)^2}$ writes
  $(N^2 - M^2) + (1 + M I_e) + (N^2 + M^2) I_e$ in place of the product $(N^2 - M^2)(1 + M I_e)$.
  Because $\frac{D s I_e}{T^3}\bigl(N^2 + I_e(T^3 + M N^2)\bigr) \ge 0$ for all $T > 0$ (and is
  strictly positive whenever $D, s, I_e > 0$), Theorem 3.1 (convexity of $TC_3(T)$ on $T > 0$)
  remains valid as stated.
- **Counterexamples in Lean**:
  - `Papers.arxiv_1910_06594.DeterioratingInventory.benchmark_deriv_totalCost3_ne_paperTotalCost3Deriv`
    and `Papers.arxiv_1910_06594.DeterioratingInventory.benchmark_decisionDelta3_pos_and_paperDecisionDelta3_neg`
    (in `Papers/arxiv_1910_06594/Convexity.lean`), proving on the Section 5 benchmark parameters at
    $T = M = 0.0165$ that `deriv (totalCost3 ...) M ≠ paperTotalCost3Deriv ... M` and that the true
    boundary numerator satisfies `0 < decisionDelta3 ...` whereas `paperDecisionDelta3 ... < 0`.
  - `Papers.arxiv_1910_06594.DeterioratingInventory.benchmark_secondDeriv_totalCost3_ne_paperTotalCost3SecondDeriv`
    (in `Papers/arxiv_1910_06594/Convexity.lean`), proving on the Section 5 benchmark parameters at
    $T = M = 0.0165$ that `deriv (deriv (totalCost3 ...)) M ≠ paperTotalCost3SecondDeriv ... M`.
- **Amended statements in Lean**:
  - `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_totalCost3` and
    `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_deriv_totalCost3_eq_baseCost3_add` (exact
    first and second derivatives of $TC_3(T)$ on $T > 0$).
  - `Papers.arxiv_1910_06594.DeterioratingInventory.convexOn_totalCost3` and
    `Papers.arxiv_1910_06594.DeterioratingInventory.strictConvexOn_totalCost3` (Theorem 3.1 proved
    via the exact second derivative).
  - `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_totalCost3_at_supplierDelay` (exact
    Section 4 identity $TC_3'(M) = \frac{\Delta_3}{(\theta M)^2}$ using
    `Papers.arxiv_1910_06594.DeterioratingInventory.decisionDelta3`).

---

### 2. Intermediate Derivative Expression in the Proof of Lemma 3.2

- **Source location**: `arXiv:1910.06594v2`, `Optimal_Inventory.tex`, Section 3.3, Eq. (8) and
  unnumbered displays in the proof of Lemma 3.2 (lines 376–382).
- **Note**: For $f(T) = T^2 + N^2 + I_e(N^2 - T^2 + 2 T^3)$ (Eq. (8)), lines 380–381 write
  $f'(T) = 2 T - 2 I_e T + 6 T^2 = 2 T(1 - I_e) + 6 T^2$, omitting the factor $I_e$ on $6 T^2$.
  The exact derivative is $f'(T) = 2 T(1 - I_e) + 6 I_e T^2$, which is still strictly positive for
  all $T > 0$ and $0 \le I_e < 1$; moreover, $f(0) = N^2(1 + I_e)$ is nonnegative rather than
  strictly positive when $N = 0$ (requiring $N \ne 0$, e.g., $N > 0$, for strict positivity at
  $T = 0$). Regrouping $f(T) = (1 - I_e) T^2 + (1 + I_e) N^2 + 2 I_e T^3$ shows directly that
  Lemma 3.2 ($f(T) > 0$ for $T > 0$) holds as stated for all $0 \le I_e \le 1$ and arbitrary
  $N \in \mathbb{R}$.
- **Counterexample in Lean**: `Papers.arxiv_1910_06594.DeterioratingInventory.benchmark_deriv_auxCubic_ne_printed`
  (in `Papers/arxiv_1910_06594/Convexity.lean`), proving at the Section 5 parameters $N = 0.0161$,
  $I_e = 0.000005$, $T = 0.0165$ that
  `deriv (auxCubic (161 / 10000) (5 / 1000000)) (165 / 10000) ≠ 2 * (165 / 10000) * (1 - 5 / 1000000) + 6 * (165 / 10000) ^ 2`.
- **Amended statements in Lean**:
  `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_auxCubic`,
  `Papers.arxiv_1910_06594.DeterioratingInventory.deriv_auxCubic_pos`, and
  `Papers.arxiv_1910_06594.DeterioratingInventory.auxCubic_pos`.

---

### 3. Updated Numerical Minimizer in Section 5, Table 1

- **Source location**: `arXiv:1910.06594v2`, `Optimal_Inventory.tex`, Section 5, lines 455–482,
  Table 1.
- **Note**: Evaluating the Section 4 formula on Row 3 of Table 1 led Table 1 to report
  $\Delta_3 \sim 0$ (with the printed expression negative, $\approx -3.80 \times 10^{-9}$) and an
  updated value $T_3^* = 1.000129$ with cost $4{,}936{,}419.16$. Under the exact definition of
  $TC_3(T)$ in Section 3.2, the Section 5 parameters satisfy $TC_3'(0.0161) < 0$ and
  $\Delta_3 \approx +6.97 \times 10^{-10} > 0$ (so $TC_3'(0.0165) > 0$); hence the unique global
  minimizer $T_3^*$ of $TC_3$ on $(0, \infty)$ lies strictly inside the Case 2 interval
  $(N, M) = (0.0161, 0.0165)$ (numerically $T_3^* \approx 0.016457$, with
  $TC_3(T_3^*) \approx 148{,}439.87$), whereas at $T = 1.000129$ one has $TC_3'(1.000129) > 0$ and
  $TC_3(0.0165) < TC_3(1.000129)$.
- **Counterexample in Lean**: `Papers.arxiv_1910_06594.DeterioratingInventory.benchmark_reported_point_not_minimizer`
  (in `Papers/arxiv_1910_06594/Convexity.lean`), proving on the Section 5 benchmark parameters that
  `0 < deriv (totalCost3 ...) (1000129 / 1000000)`,
  `totalCost3 ... (165 / 10000) < totalCost3 ... (1000129 / 1000000)`, and
  `¬ IsMinOn (totalCost3 ...) (Set.Ioi 0) (1000129 / 1000000)`.
- **Amended statement in Lean**:
  `Papers.arxiv_1910_06594.DeterioratingInventory.benchmark_exists_unique_minimizer_in_case2`
  (proving existence of a critical point $T^* \in (0.0161, 0.0165)$ that is the unique strict
  global minimizer of $TC_3$ on $(0, \infty)$).

## Source & Attribution

- **Title**: Comments on the "Optimal strategy of deteriorating items with capacity constraints under two-levels of trade credit policy"
- **Authors**: Sunil Tiwari, Masih Fadaki, and Anuj Kumar Sharma
- **Copyright**: Copyright © 2019 Sunil Tiwari, Masih Fadaki, and Anuj Kumar Sharma (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/1910.06594 (`arXiv:1910.06594v2`, submitted 2019-10-15)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided on an "as-is" and "as-available" basis without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv_1910_06594.lean` and `Papers/arxiv_1910_06594/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:1910.06594v2`, translating the mathematical definitions, differential equations, cost functions, convexity theorems, and numerical benchmark into machine-checked Lean 4 statements and proofs, and documenting and repairing algebraic differentiation discrepancies in Sections 3.3–5. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All results in `Papers/arxiv_1910_06594/` are proved in **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), using no external megatheorem axioms and no open-conjecture
assumptions.

Every explicit mathematical definition, differential equation, cost identity, lemma, theorem,
decision-rule threshold, and numerical benchmark in `arXiv:1910.06594v2` (`Optimal_Inventory.tex`)
is formalized directly over `ℝ`:

- **Explicitly formalized content**:
  - Section 2 updated trade-credit revenue threshold $W^* = s D M + \frac{1}{2} s I_e D M^2$.
  - Section 3 inventory differential equation $\frac{dI(t)}{dt} + \theta I(t) = -D$ on $[0, T]$
    with $I(T) = 0$, existence and uniqueness of its solution $I(t)$, initial order quantity $Q(T)$
    and $\frac{dQ}{dT} = D e^{\theta T}$ (Eq. (3)), and owned-warehouse capacity exhaustion time
    $T_a = \frac{1}{\theta} \ln(\frac{\theta W}{D} + 1)$ (Eq. (4)).
  - Section 3.1 corrected annual deteriorating cost $D_T$ (both closed form and integral form
    $\frac{c \theta}{T} \int_0^T I(t)\,dt$) and corrected two-period Case 2 ($N < T \le M$) annual
    interest earned over $[N, T]$ and $[T, M]$ (Figure 1), together with exact algebraic comparisons
    against the corresponding expressions in Liao et al. (2014).
  - Section 3.2 amended third-window annual cost function $TC_3(T)$ (`totalCost3`). Note that
    Section 3.2 of `arXiv:1910.06594v2` displays the five-interval piecewise layout
    ($TC_1, TC_2, TC_3, TC_4, TC_5$ and $TC_6$) from Liao et al. (2014) schematically to identify
    where $TC_3(T)$ enters, without stating closed-form expressions for $TC_1, TC_4, TC_5, TC_6$;
    accordingly, this formalization defines `baseCost3` and `totalCost3` explicitly and establishes
    convexity on $(0, \infty)$ as well as on both Case 2 subintervals $(N, M]$ and $(T_a, M]$.
  - Section 3.3 positivity of the auxiliary cubic $f(T) = T^2 + N^2 + I_e(N^2 - T^2 + 2 T^3)$ on
    $T > 0$ (Lemma 3.2, Eq. (8)) and convexity and strict convexity of $TC_3(T)$ on $T > 0$
    (Theorem 3.1).
  - Section 4 repaired first-derivative boundary identity $TC_3'(M) = \frac{\Delta_3}{(\theta M)^2}$
    and existence and uniqueness of an interior global minimizer in $(N, M)$ when $TC_3'(N) < 0 < \Delta_3$.
  - Section 5 analysis of the Row 3 of Table 1 parameter set, verifying Configuration 1
    ($0 < T_a < N < M < W^*$), $\Delta_3 > 0$, and existence of a unique global minimizer
    $T_3^* \in (0.0161, 0.0165)$ on $(0, \infty)$ (see `## Formalization Notes` for the
    differentiation discrepancy in Sections 3.3–4 and its effect on Table 1).

## Module Structure

| Module | Paper Sections | Key Declarations (`namespace Papers.arxiv_1910_06594.DeterioratingInventory`) |
|:--- |:--- |:--- |
| [`Papers/arxiv_1910_06594/Defs.lean`](Papers/arxiv_1910_06594/Defs.lean) | Sections 2, 3, 3.1, 3.2, 3.3, 4 | `creditThreshold`, `inventoryLevel`, `orderQuantity`, `depletionTime`, `exp_mul_depletionTime`, `deterioratingCost`, `interestEarnedSalesPeriod`, `interestEarnedPostDepletion`, `interestEarnedCase2`, `baseCost3`, `totalCost3`, `auxCubic`, `decisionDelta3` |
| [`Papers/arxiv_1910_06594/InventoryModel.lean`](Papers/arxiv_1910_06594/InventoryModel.lean) | Sections 2, 3 (Eq. (3), Eq. (4)), 3.1 (Figure 1), 3.2 | `creditThreshold_eq_mul`, `creditThreshold_pos`, `deriv_inventoryLevel_add_mul`, `eq_inventoryLevel_of_hasDerivWithinAt`, `inventoryLevel_ode_iff`, `deriv_orderQuantity`, `orderQuantity_eq_iff_eq_depletionTime`, `deterioratingCost_eq`, `deterioratingCost_eq_integral`, `interestEarnedCase2_eq_add`, `interestEarnedCase2_sub_liaoInterestEarnedCase2`, `totalCost3_eq_formula` |
| [`Papers/arxiv_1910_06594/Convexity.lean`](Papers/arxiv_1910_06594/Convexity.lean) | Sections 3.3 (Theorem 3.1, Lemma 3.2), 4, 5 (Table 1) | `deriv_auxCubic`, `auxCubic_pos`, `deriv_totalCost3`, `deriv_deriv_totalCost3_eq_baseCost3_add`, `convexOn_totalCost3`, `strictConvexOn_totalCost3`, `deriv_totalCost3_at_supplierDelay`, `existsUnique_minimizer_totalCost3_of_sign_change`, `benchmark_configuration1_ordering`, `benchmark_exists_unique_minimizer_in_case2` |
| [`Papers/arxiv_1910_06594.lean`](Papers/arxiv_1910_06594/) | All sections | Umbrella module re-exporting `Defs`, `InventoryModel`, and `Convexity` |

## Verification

Build and verify from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_1910_06594
```
