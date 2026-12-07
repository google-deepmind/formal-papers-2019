module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hesam Mahzoon and Rahim Kargar,
"Further results for a subclass of univalent functions related with differential equation",
arXiv:1901.02408 (v2), https://arxiv.org/abs/1901.02408. Original paper copyright (c) 2019
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.SchlichtSubclasses.Rogosinski
public import Papers.arxiv_1901_02408.Defs

/-!
# Sufficient Conditions, Subordination Characterization, and Sharp Coefficient Bounds for $\Omega$

This module formalizes under standard Lean axioms Sections 4 and 5 of Hesam Mahzoon and Rahim
Kargar, *Further results for a subclass of univalent functions related with differential equation*
(`arXiv:1901.02408v2`), establishing derivative and power-series sufficient conditions, the Möbius
disc-subordination characterization, concrete polynomial witnesses, and sharp Taylor coefficient
bounds for the Peng–Zhong univalent class $\Omega$ (`IsPengZhong`) on `Metric.ball (0 : ℂ) 1`. All
declarations in this module live in `namespace Papers.arxiv_1901_02408`.

Specifically:
1. **Punctured quotient-derivative criterion and sharpness**: if $f \in \mathcal{A}$ satisfies
   $|(f(z)/z)'| < 1 / 2$ for every nonzero $z \in B(0, 1)$, then $f \in \Omega$ (and hence $f$ is
   normalized univalent). The constant $1 / 2$ is optimal, witnessed by the quadratic family
   $\widehat{f}_c(z) = z + c z^2$ (`quadMonomial`), which fails both $\Omega$-membership and
   univalence whenever $|c| > 1 / 2$. Applications include the cubic family
   $f_{\gamma, \beta}(z) = z + \gamma z^2 + \beta z^3$ (`quadCubicPoly`), the concrete cubic
   $\ell(z) = z + z^2 / 5 + z^3 / 8$ (`ellPoly`), and the degree-$n$ monomial perturbations
   $z + a z^n$.
2. **Disc-subordination characterization**: for $f \in \mathcal{A}$, $f \in \Omega$ if and only if
   $z f'(z) - f(z)$ is subordinate to $q_{1/2, 0}(z) = z / 2$
   (`Complex.moebiusDiscSubord (1 / 2) 0`).
3. **Multiplier coefficient criterion and sharp Taylor coefficient bounds**: if $\phi$ is
   holomorphic on $B(0, 1)$ with $\phi(0) = 1$ and $\sum_{n=1}^\infty n |c_n| < 1 / 2$, then
   $z \mapsto z \phi(z)$ belongs to $\Omega$ (illustrated by $\phi_1(z) = 1 - z / 5 - z^2 / 8$,
   `phiOnePoly`). Combining the subordination characterization with Rogosinski's convex
   subordination theorem yields the sharp bound $|a_n| \le \frac{1}{2 (n - 1)}$ for every $f \in
   \Omega$ and $n \ge 2$, attained by $\widetilde{f}_n$ (`pengZhongExtremal n`).

## Main declarations

- **Punctured quotient-derivative criterion and sharpness**:
  `isPengZhong_of_norm_deriv_div_lt_half`, `isSchlicht_of_norm_deriv_div_lt_half`,
  `deriv_div_quadMonomial`, `isPengZhong_quadMonomial_iff`,
  `isPengZhong_quadMonomial_of_norm_lt_half`,
  `not_isPengZhong_and_not_isSchlicht_quadMonomial_of_half_lt`,
  `not_isPengZhong_and_not_isSchlicht_quadMonomial_ofReal_of_half_lt`,
  `exists_not_isPengZhong_of_half_lt`.
- **Polynomial sufficient conditions and subordination characterization**:
  `isPengZhong_quadCubicPoly`, `isPengZhong_ellPoly`, `isSchlicht_ellPoly`,
  `isPengZhong_add_mul_pow_of_lt`, `isPengZhong_add_mul_pow_iff`,
  `isPengZhong_iff_isSubordinate_moebiusDiscSubord`.
- **Multiplier series criterion and sharp Taylor coefficient bounds**:
  `isPengZhong_mul_of_tsum_mul_norm_lt_half`, `isPengZhong_mul_of_tsum_succ_mul_norm_lt_half`,
  `isPengZhong_mul_phiOnePoly`, `isSchlicht_mul_phiOnePoly`, `taylorCoeffZero_mul_deriv_sub`,
  `IsPengZhong.norm_taylorCoeffZero_le`, `norm_taylorCoeffZero_pengZhongExtremal_self`,
  `exists_isPengZhong_norm_taylorCoeffZero_eq`.

## Source correspondence

In `HM-RK.tex` (`arXiv:1901.02408v2`):

- Section 4, Lemma 4.1 (Eqs. (4.1)–(4.2), `lines 247–270`):
  `isPengZhong_of_norm_deriv_div_lt_half`, `isSchlicht_of_norm_deriv_div_lt_half`,
  `deriv_div_quadMonomial`, `isPengZhong_quadMonomial_iff`,
  `isPengZhong_quadMonomial_of_norm_lt_half`,
  `not_isPengZhong_and_not_isSchlicht_quadMonomial_of_half_lt`,
  `not_isPengZhong_and_not_isSchlicht_quadMonomial_ofReal_of_half_lt`,
  `exists_not_isPengZhong_of_half_lt`.
- Section 4, Example 4.1 (`lines 282–284`): `isPengZhong_quadCubicPoly`, `isPengZhong_ellPoly`,
  `isSchlicht_ellPoly`.
- Section 4, Example 4.2 (Eqs. (4.3)–(4.5), `lines 293–315`): `isPengZhong_add_mul_pow_of_lt`,
  `isPengZhong_add_mul_pow_iff`.
- Section 4, Lemma 4.2 (Eqs. (4.6)–(4.7), `lines 318–337`):
  `isPengZhong_iff_isSubordinate_moebiusDiscSubord`.
- Section 5, Theorem 5.1 and example $\phi_1$ (Eq. (5.1), `lines 347–370`):
  `isPengZhong_mul_of_tsum_mul_norm_lt_half`, `isPengZhong_mul_of_tsum_succ_mul_norm_lt_half`,
  `isPengZhong_mul_phiOnePoly`, `isSchlicht_mul_phiOnePoly`.
- Section 5, Lemma 5.1 (`lines 396–398`): formalized in general in
  `PaperLib.Analysis.SchlichtSubclasses.Rogosinski` as
  `Complex.IsSubordinate.rogosinski_norm_taylorCoeffZero_le_one_coeff` and
  `Complex.IsSubordinate.rogosinski_norm_taylorCoeffZero_le`.
- Section 5, Theorem 5.2 (Eqs. (5.3)–(5.4), `lines 400–418`): `taylorCoeffZero_mul_deriv_sub`,
  `IsPengZhong.norm_taylorCoeffZero_le`, `norm_taylorCoeffZero_pengZhongExtremal_self`,
  `exists_isPengZhong_norm_taylorCoeffZero_eq`.

## Formalization Notes

All results in Sections 4 and 5 are formalized directly without statement discrepancies; see
`README.md` under `## Formalization Notes` for notes on other sections.
-/

public section

open Complex PaperLib.Complex Filter Metric Set Topology

namespace Papers.arxiv_1901_02408

/-! ### Section 4: Sufficient conditions and subordination characterization for $\Omega$ -/

section SufficientConditions

/-- **Punctured quotient-derivative criterion for $\Omega$.** If `f` belongs to
`Complex.IsNormalizedAnalytic` and satisfies `‖deriv (fun w ↦ f w / w) z‖ < 1 / 2` at every nonzero
point `z ∈ Metric.ball (0 : ℂ) 1`, then `f` belongs to `IsPengZhong`. -/
theorem isPengZhong_of_norm_deriv_div_lt_half {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → ‖deriv (fun w ↦ f w / w) z‖ < 1 / 2) :
    IsPengZhong f := by
  refine isPengZhong_iff.mpr ⟨hf, fun z hz ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0
    rw [zero_mul, zero_sub, hf.map_zero, neg_zero, norm_zero]
    norm_num
  · rw [← mul_sq_deriv_div_eq hf hz hz0, norm_mul, norm_pow]
    have hsq : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
    have hd_lt : ‖deriv (fun w ↦ f w / w) z‖ < 1 / 2 := h z hz hz0
    calc ‖z‖ ^ 2 * ‖deriv (fun w ↦ f w / w) z‖
        ≤ 1 * ‖deriv (fun w ↦ f w / w) z‖ :=
          mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
      _ < 1 / 2 := by linarith

/-- **Punctured quotient-derivative univalence criterion.** Every normalized analytic function `f`
satisfying `‖deriv (fun w ↦ f w / w) z‖ < 1 / 2` on `Metric.ball (0 : ℂ) 1 \ {0}` is normalized
univalent (`Complex.IsSchlicht`). -/
theorem isSchlicht_of_norm_deriv_div_lt_half {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → ‖deriv (fun w ↦ f w / w) z‖ < 1 / 2) :
    IsSchlicht f :=
  (isPengZhong_of_norm_deriv_div_lt_half hf h).isSchlicht

/-- At every nonzero point `z : ℂ`, the quotient `w ↦ quadMonomial c w / w` has derivative `c`. -/
theorem deriv_div_quadMonomial (c : ℂ) {z : ℂ} (hz : z ≠ 0) :
    deriv (fun w ↦ quadMonomial c w / w) z = c := by
  have hev : (fun w ↦ quadMonomial c w / w) =ᶠ[𝓝 z] fun w ↦ 1 + c * w := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    rw [quadMonomial_apply]
    field_simp [hw]
  have hd : HasDerivAt (fun w ↦ 1 + c * w) c z :=
    ((hasDerivAt_const z (1 : ℂ)).add ((hasDerivAt_id' z).const_mul c)).congr_deriv (by ring)
  rw [hev.deriv_eq, hd.deriv]

private lemma mul_deriv_sub_quadMonomial (c z : ℂ) :
    z * deriv (quadMonomial c) z - quadMonomial c z = c * z ^ 2 := by
  have hd : HasDerivAt (quadMonomial c) (1 + c * (2 * z)) z := by
    rw [quadMonomial_def]
    exact ((hasDerivAt_id' z).add ((hasDerivAt_pow 2 z).const_mul c)).congr_deriv (by norm_num)
  rw [hd.deriv, quadMonomial_apply]
  ring

/-- The quadratic polynomial `quadMonomial c` ($z \mapsto z + c z^2$) belongs to
`IsPengZhong` if and only if `‖c‖ ≤ 1 / 2`. -/
theorem isPengZhong_quadMonomial_iff {c : ℂ} :
    IsPengZhong (quadMonomial c) ↔ ‖c‖ ≤ 1 / 2 := by
  constructor
  · intro hf
    have hz : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      norm_num
    have hz0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
    have hev : dslope (quadMonomial c) 0 =ᶠ[𝓝 (1 / 2 : ℂ)] fun w ↦ quadMonomial c w / w := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
      exact (isNormalizedAnalytic_quadMonomial c).dslope_eq_div hw
    have hle := hf.norm_deriv_dslope_le_half hz
    rwa [hev.deriv_eq, deriv_div_quadMonomial c hz0] at hle
  · intro hc
    refine isPengZhong_iff.mpr ⟨isNormalizedAnalytic_quadMonomial c, fun z hz ↦ ?_⟩
    rw [mul_deriv_sub_quadMonomial, norm_mul, norm_pow]
    have hsq_lt : ‖z‖ ^ 2 < 1 :=
      pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)
    calc ‖c‖ * ‖z‖ ^ 2
        ≤ (1 / 2) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖z‖)
      _ < 1 / 2 := by linarith

/-- When `‖c‖ < 1 / 2`, `quadMonomial c` belongs to `IsPengZhong`. -/
theorem isPengZhong_quadMonomial_of_norm_lt_half {c : ℂ} (hc : ‖c‖ < 1 / 2) :
    IsPengZhong (quadMonomial c) := by
  refine isPengZhong_of_norm_deriv_div_lt_half (isNormalizedAnalytic_quadMonomial c)
    fun _ _ hz0 ↦ ?_
  rwa [deriv_div_quadMonomial c hz0]

/-- **Sharpness of the constant `1 / 2` on the quadratic family.** Whenever `1 / 2 < ‖c‖`,
`quadMonomial c` neither belongs to `IsPengZhong` nor is univalent on
`Metric.ball (0 : ℂ) 1` (`Complex.IsSchlicht`). -/
theorem not_isPengZhong_and_not_isSchlicht_quadMonomial_of_half_lt {c : ℂ} (hc : 1 / 2 < ‖c‖) :
    ¬ IsPengZhong (quadMonomial c) ∧ ¬ IsSchlicht (quadMonomial c) := by
  refine ⟨fun hf ↦ not_le_of_gt hc (isPengZhong_quadMonomial_iff.mp hf), fun hS ↦ ?_⟩
  have hc_pos : 0 < ‖c‖ := by linarith
  have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
  have hcrit_lt : 1 / (2 * ‖c‖) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  let r : ℝ := (1 - 1 / (2 * ‖c‖)) / 2
  have hr_pos : 0 < r := by
    dsimp only [r]
    linarith
  let z₀ : ℂ := -(1 / (2 * c))
  have hz₀_norm : ‖z₀‖ = 1 / (2 * ‖c‖) := by
    simp only [z₀, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat]
  let z₁ : ℂ := z₀ + (r : ℂ)
  let z₂ : ℂ := z₀ - (r : ℂ)
  have hz₁ : z₁ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    calc ‖z₁‖ ≤ ‖z₀‖ + ‖(r : ℂ)‖ := norm_add_le _ _
      _ = 1 / (2 * ‖c‖) + r := by rw [hz₀_norm, norm_real, Real.norm_of_nonneg hr_pos.le]
      _ < 1 := by dsimp only [r]; linarith
  have hz₂ : z₂ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    calc ‖z₂‖ ≤ ‖z₀‖ + ‖(r : ℂ)‖ := norm_sub_le _ _
      _ = 1 / (2 * ‖c‖) + r := by rw [hz₀_norm, norm_real, Real.norm_of_nonneg hr_pos.le]
      _ < 1 := by dsimp only [r]; linarith
  have heq : quadMonomial c z₁ = quadMonomial c z₂ := by
    rw [quadMonomial_apply, quadMonomial_apply]
    dsimp only [z₁, z₂, z₀]
    field_simp [hc_ne]
    ring
  have hne : z₁ ≠ z₂ := by
    intro h12
    have hdiff : z₁ - z₂ = 0 := sub_eq_zero.mpr h12
    have h2r : (2 : ℂ) * (r : ℂ) = 0 := by
      dsimp only [z₁, z₂] at hdiff
      linear_combination hdiff
    have hr0 : (r : ℂ) = 0 := (mul_eq_zero.mp h2r).resolve_left (by norm_num)
    exact hr_pos.ne' (ofReal_eq_zero.mp hr0)
  exact hne (hS.injOn hz₁ hz₂ heq)

/-- Real-parameter specialization: for every real `c > 1 / 2`, `quadMonomial (c : ℂ)` fails
both `IsPengZhong` and `Complex.IsSchlicht`. -/
theorem not_isPengZhong_and_not_isSchlicht_quadMonomial_ofReal_of_half_lt {c : ℝ}
    (hc : 1 / 2 < c) :
    ¬ IsPengZhong (quadMonomial (c : ℂ)) ∧ ¬ IsSchlicht (quadMonomial (c : ℂ)) := by
  apply not_isPengZhong_and_not_isSchlicht_quadMonomial_of_half_lt
  rw [norm_real, Real.norm_of_nonneg (by linarith)]
  exact hc

/-- **Threshold optimality of `1 / 2` in the punctured quotient-derivative criterion.** For every
`M > 1 / 2`, there exists a normalized analytic function `f` satisfying
`‖deriv (fun w ↦ f w / w) z‖ < M` for all nonzero `z ∈ Metric.ball (0 : ℂ) 1` that belongs neither
to `IsPengZhong` nor to `Complex.IsSchlicht`. -/
theorem exists_not_isPengZhong_of_half_lt {M : ℝ} (hM : 1 / 2 < M) :
    ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → ‖deriv (fun w ↦ f w / w) z‖ < M) ∧
      ¬ IsPengZhong f ∧ ¬ IsSchlicht f := by
  let c : ℝ := (1 / 2 + M) / 2
  have hc_gt : 1 / 2 < c := by dsimp only [c]; linarith
  have hc_lt : c < M := by dsimp only [c]; linarith
  have hnot := not_isPengZhong_and_not_isSchlicht_quadMonomial_ofReal_of_half_lt hc_gt
  refine ⟨quadMonomial (c : ℂ), isNormalizedAnalytic_quadMonomial (c : ℂ), fun z _ hz0 ↦ ?_,
    hnot.1, hnot.2⟩
  rw [deriv_div_quadMonomial (c : ℂ) hz0, norm_real, Real.norm_of_nonneg (by linarith)]
  exact hc_lt

/-- **Sufficient condition for the cubic polynomial family `quadCubicPoly`.** Whenever
`‖γ‖ + 2 * ‖β‖ < 1 / 2`, `quadCubicPoly γ β` ($z \mapsto z + \gamma z^2 + \beta z^3$)
belongs to `IsPengZhong`. -/
theorem isPengZhong_quadCubicPoly {γ β : ℂ} (h : ‖γ‖ + 2 * ‖β‖ < 1 / 2) :
    IsPengZhong (quadCubicPoly γ β) := by
  refine isPengZhong_of_norm_deriv_div_lt_half (isNormalizedAnalytic_quadCubicPoly γ β)
    fun z hz hz0 ↦ ?_
  have hev : (fun w ↦ quadCubicPoly γ β w / w) =ᶠ[𝓝 z] fun w ↦ 1 + γ * w + β * w ^ 2 := by
    filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
    rw [quadCubicPoly_apply]
    field_simp [hw]
  have hd : HasDerivAt (fun w ↦ 1 + γ * w + β * w ^ 2) (γ + 2 * β * z) z := by
    have h1 : HasDerivAt (fun w ↦ 1 + γ * w) (0 + γ * 1) z :=
      (hasDerivAt_const z (1 : ℂ)).add ((hasDerivAt_id' z).const_mul γ)
    have h2 : HasDerivAt (fun w ↦ β * w ^ 2) (β * ((2 : ℕ) * z ^ (2 - 1))) z :=
      (hasDerivAt_pow 2 z).const_mul β
    exact (h1.add h2).congr_deriv (by norm_num; ring)
  rw [hev.deriv_eq, hd.deriv]
  have hz_le : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  calc ‖γ + 2 * β * z‖
      ≤ ‖γ‖ + ‖2 * β * z‖ := norm_add_le _ _
    _ = ‖γ‖ + 2 * ‖β‖ * ‖z‖ := by rw [norm_mul, norm_mul, Complex.norm_ofNat]
    _ ≤ ‖γ‖ + 2 * ‖β‖ * 1 :=
        add_le_add_right (mul_le_mul_of_nonneg_left hz_le (by positivity)) ‖γ‖
    _ < 1 / 2 := by linarith

/-- The concrete cubic polynomial $\ell(z) = z + z^2 / 5 + z^3 / 8$ (`ellPoly`) belongs to
`IsPengZhong`. -/
theorem isPengZhong_ellPoly : IsPengZhong ellPoly := by
  rw [ellPoly_eq_quadCubicPoly]
  apply isPengZhong_quadCubicPoly
  norm_num

/-- The concrete cubic polynomial $\ell(z) = z + z^2 / 5 + z^3 / 8$ (`ellPoly`) is
normalized univalent on `Metric.ball (0 : ℂ) 1` (`Complex.IsSchlicht`). -/
theorem isSchlicht_ellPoly : IsSchlicht ellPoly :=
  isPengZhong_ellPoly.isSchlicht

private lemma isNormalizedAnalytic_add_mul_pow {n : ℕ} (hn : 2 ≤ n) (a : ℂ) :
    IsNormalizedAnalytic (fun z : ℂ ↦ z + a * z ^ n) := by
  have hd : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ w + a * w ^ n)
      (1 + a * ((n : ℂ) * z ^ (n - 1))) z :=
    fun z ↦ (hasDerivAt_id' z).add ((hasDerivAt_pow n z).const_mul a)
  refine isNormalizedAnalytic_iff.mpr
    ⟨fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · simp [zero_pow (by omega : n ≠ 0)]
  · rw [(hd 0).deriv, zero_pow (by omega : n - 1 ≠ 0), mul_zero, mul_zero, add_zero]

private lemma mul_deriv_sub_add_mul_pow {n : ℕ} (hn : 2 ≤ n) (a z : ℂ) :
    z * deriv (fun w : ℂ ↦ w + a * w ^ n) z - (z + a * z ^ n) =
      ((n : ℂ) - 1) * a * z ^ n := by
  have hd : HasDerivAt (fun w : ℂ ↦ w + a * w ^ n) (1 + a * ((n : ℂ) * z ^ (n - 1))) z :=
    (hasDerivAt_id' z).add ((hasDerivAt_pow n z).const_mul a)
  have hpow : z * z ^ (n - 1) = z ^ n := mul_pow_sub_one (by omega : n ≠ 0) z
  rw [hd.deriv]
  calc z * (1 + a * ((n : ℂ) * z ^ (n - 1))) - (z + a * z ^ n)
      = a * ((n : ℂ) * (z * z ^ (n - 1)) - z ^ n) := by ring
    _ = ((n : ℂ) - 1) * a * z ^ n := by rw [hpow]; ring

private lemma norm_natCast_sub_one {n : ℕ} (hn : 2 ≤ n) :
    ‖(n : ℂ) - 1‖ = (n : ℝ) - 1 := by
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  rw [show (n : ℂ) - 1 = (((n : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl, norm_real,
    Real.norm_of_nonneg (by linarith)]

/-- **Sufficient condition for degree-`n` monomial perturbations.** For `2 ≤ n` and
`‖a‖ < 1 / (2 * ((n : ℝ) - 1))`, the polynomial `z ↦ z + a * z ^ n` belongs to
`IsPengZhong`. -/
theorem isPengZhong_add_mul_pow_of_lt {n : ℕ} (hn : 2 ≤ n) {a : ℂ}
    (ha : ‖a‖ < 1 / (2 * ((n : ℝ) - 1))) :
    IsPengZhong (fun z ↦ z + a * z ^ n) := by
  refine isPengZhong_of_norm_deriv_div_lt_half (isNormalizedAnalytic_add_mul_pow hn a)
    fun z hz hz0 ↦ ?_
  have hev : (fun w : ℂ ↦ (w + a * w ^ n) / w) =ᶠ[𝓝 z] fun w : ℂ ↦ 1 + a * w ^ (n - 1) := by
    filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
    have hpow : w ^ n = w * w ^ (n - 1) := (mul_pow_sub_one (by omega : n ≠ 0) w).symm
    rw [hpow]
    field_simp [hw]
  have hd : HasDerivAt (fun w : ℂ ↦ 1 + a * w ^ (n - 1))
      (((n : ℂ) - 1) * a * z ^ (n - 2)) z := by
    have hp : HasDerivAt (fun w : ℂ ↦ a * w ^ (n - 1))
        (a * (((n - 1 : ℕ) : ℂ) * z ^ (n - 1 - 1))) z :=
      (hasDerivAt_pow (n - 1) z).const_mul a
    refine ((hasDerivAt_const z (1 : ℂ)).add hp).congr_deriv ?_
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, show n - 1 - 1 = n - 2 by omega]
    ring
  rw [hev.deriv_eq, hd.deriv, norm_mul, norm_mul, norm_pow, norm_natCast_sub_one hn]
  have hn_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow_le : ‖z‖ ^ (n - 2) ≤ 1 :=
    pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
  have hprod_lt : ((n : ℝ) - 1) * ‖a‖ < 1 / 2 := by
    have hmul := mul_lt_mul_of_pos_left ha hn_pos
    rwa [show ((n : ℝ) - 1) * (1 / (2 * ((n : ℝ) - 1))) = 1 / 2 by field_simp [hn_pos.ne']]
      at hmul
  calc ((n : ℝ) - 1) * ‖a‖ * ‖z‖ ^ (n - 2)
      ≤ ((n : ℝ) - 1) * ‖a‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hn_pos.le (norm_nonneg a))
    _ < 1 / 2 := by linarith

/-- **Exact characterization for degree-`n` monomial perturbations.** For `2 ≤ n` and `a : ℂ`, the
polynomial `z ↦ z + a * z ^ n` belongs to `IsPengZhong` if and only if
`‖a‖ ≤ 1 / (2 * ((n : ℝ) - 1))`. -/
theorem isPengZhong_add_mul_pow_iff {n : ℕ} (hn : 2 ≤ n) {a : ℂ} :
    IsPengZhong (fun z ↦ z + a * z ^ n) ↔ ‖a‖ ≤ 1 / (2 * ((n : ℝ) - 1)) := by
  have hn_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  constructor
  · intro hf
    have htend : Tendsto (fun r : ℝ ↦ ((n : ℝ) - 1) * ‖a‖ * r ^ n)
        (𝓝[<] 1) (𝓝 (((n : ℝ) - 1) * ‖a‖ * 1 ^ n)) :=
      ((continuous_const.mul (continuous_pow n)).tendsto 1).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, ((n : ℝ) - 1) * ‖a‖ * r ^ n ≤ 1 / 2 := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr.1.le]
        exact hr.2
      have hlt := hf.norm_mul_deriv_sub_lt hr_mem
      rw [mul_deriv_sub_add_mul_pow hn a (r : ℂ), norm_mul, norm_mul, norm_pow,
        norm_natCast_sub_one hn, norm_real, Real.norm_of_nonneg hr.1.le] at hlt
      exact hlt.le
    have hle : ((n : ℝ) - 1) * ‖a‖ * 1 ^ n ≤ 1 / 2 := le_of_tendsto htend hev
    rw [one_pow, mul_one] at hle
    rw [le_div_iff₀ (by positivity)]
    linarith
  · intro ha
    refine isPengZhong_iff.mpr ⟨isNormalizedAnalytic_add_mul_pow hn a, fun z hz ↦ ?_⟩
    rw [mul_deriv_sub_add_mul_pow hn a z, norm_mul, norm_mul, norm_pow, norm_natCast_sub_one hn]
    have hprod_le : ((n : ℝ) - 1) * ‖a‖ ≤ 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left ha hn_pos.le
      rwa [show ((n : ℝ) - 1) * (1 / (2 * ((n : ℝ) - 1))) = 1 / 2 by field_simp [hn_pos.ne']]
        at hmul
    have hpow_lt : ‖z‖ ^ n < 1 :=
      pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega)
    calc ((n : ℝ) - 1) * ‖a‖ * ‖z‖ ^ n
        ≤ (1 / 2) * ‖z‖ ^ n := mul_le_mul_of_nonneg_right hprod_le (pow_nonneg (norm_nonneg z) n)
      _ < 1 / 2 := by linarith

/-- **Subordination characterization of $\Omega$.** A function `f` in `Complex.IsNormalizedAnalytic`
belongs to `IsPengZhong` if and only if `z ↦ z * deriv f z - f z` is subordinate on
`Metric.ball (0 : ℂ) 1` to `Complex.moebiusDiscSubord (1 / 2) 0` ($z \mapsto z / 2$). -/
theorem isPengZhong_iff_isSubordinate_moebiusDiscSubord {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    IsPengZhong f ↔ IsSubordinate (fun z ↦ z * deriv f z - f z) (moebiusDiscSubord (1 / 2) 0) := by
  have hg_diff : DifferentiableOn ℂ (fun z ↦ z * deriv f z - f z) (Metric.ball 0 1) :=
    (differentiableOn_id.mul (hf.differentiableOn.deriv isOpen_ball)).sub hf.differentiableOn
  rw [isSubordinate_moebiusDiscSubord_zero_iff (by norm_num : (0 : ℝ) < 1 / 2) hg_diff,
    isPengZhong_iff]
  have h0 : (0 : ℂ) * deriv f 0 - f 0 = 0 := by simp [hf.map_zero]
  exact ⟨fun h ↦ ⟨h0, h.2⟩, fun h ↦ ⟨hf, h.2⟩⟩

end SufficientConditions

/-! ### Section 5: Coefficient sufficient condition and sharp coefficient bounds for $\Omega$ -/

section Coefficients

private lemma taylorCoeffZero_deriv (g : ℂ → ℂ) (k : ℕ) :
    taylorCoeffZero (deriv g) k = ((k + 1 : ℕ) : ℂ) * taylorCoeffZero g (k + 1) := by
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ hk1]

/-- **Multiplier Taylor-coefficient sufficient condition for $\Omega$.** If `φ` is complex
differentiable on `Metric.ball (0 : ℂ) 1` with `φ 0 = 1`, the weighted coefficient series
`fun n : ℕ ↦ (n : ℝ) * ‖taylorCoeffZero φ n‖` is summable, and its sum is strictly less than
`1 / 2`, then `z ↦ z * φ z` belongs to `IsPengZhong`. -/
theorem isPengZhong_mul_of_tsum_mul_norm_lt_half {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ0 : φ 0 = 1)
    (hsum : Summable (fun n : ℕ ↦ (n : ℝ) * ‖taylorCoeffZero φ n‖))
    (hlt : (∑' n : ℕ, (n : ℝ) * ‖taylorCoeffZero φ n‖) < 1 / 2) :
    IsPengZhong (fun z ↦ z * φ z) := by
  have hf_norm : IsNormalizedAnalytic (fun z ↦ z * φ z) := by
    refine isNormalizedAnalytic_iff.mpr ⟨differentiableOn_id.mul hφ, by simp, ?_⟩
    have hd : HasDerivAt (fun z ↦ z * φ z) (1 * φ 0 + 0 * deriv φ 0) 0 :=
      (hasDerivAt_id' (0 : ℂ)).fun_mul
        (hφ.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    rw [hd.deriv, hφ0]
    ring
  refine isPengZhong_iff.mpr ⟨hf_norm, fun z hz ↦ ?_⟩
  have hd_prod : HasDerivAt (fun w ↦ w * φ w) (1 * φ z + z * deriv φ z) z :=
    (hasDerivAt_id' z).fun_mul (hφ.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hsub : z * deriv (fun w ↦ w * φ w) z - z * φ z = z ^ 2 * deriv φ z := by
    rw [hd_prod.deriv]
    ring
  have hsum_succ : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖taylorCoeffZero φ (k + 1)‖) :=
    (summable_nat_add_iff 1).mpr hsum
  have htsum_eq : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ‖taylorCoeffZero φ (k + 1)‖) =
      ∑' n : ℕ, (n : ℝ) * ‖taylorCoeffZero φ n‖ := by
    have h0 := hsum.tsum_eq_zero_add
    simpa using h0.symm
  have hdφ_sum : HasSum
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * taylorCoeffZero φ (k + 1) * z ^ k) (deriv φ z) :=
    (hasSum_taylorCoeffZero_mul_pow (hφ.deriv isOpen_ball) hz).congr_fun fun k ↦ by
      rw [taylorCoeffZero_deriv]
  have hterm_le : ∀ k : ℕ,
      ‖((k + 1 : ℕ) : ℂ) * taylorCoeffZero φ (k + 1) * z ^ k‖ ≤
        ((k + 1 : ℕ) : ℝ) * ‖taylorCoeffZero φ (k + 1)‖ := fun k ↦ by
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le)
  have hnorm_sum : Summable
      (fun k : ℕ ↦ ‖((k + 1 : ℕ) : ℂ) * taylorCoeffZero φ (k + 1) * z ^ k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum_succ
  have hdφ_le : ‖deriv φ z‖ ≤ ∑' n : ℕ, (n : ℝ) * ‖taylorCoeffZero φ n‖ := by
    rw [← hdφ_sum.tsum_eq, ← htsum_eq]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hterm_le hsum_succ)
  rw [hsub, norm_mul, norm_pow]
  have hsq_le : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
  calc ‖z‖ ^ 2 * ‖deriv φ z‖
      ≤ 1 * ‖deriv φ z‖ := mul_le_mul_of_nonneg_right hsq_le (norm_nonneg _)
    _ = ‖deriv φ z‖ := one_mul _
    _ ≤ ∑' n : ℕ, (n : ℝ) * ‖taylorCoeffZero φ n‖ := hdφ_le
    _ < 1 / 2 := hlt

/-- **Shifted-index multiplier Taylor-coefficient sufficient condition for $\Omega$.** If `φ` is
complex differentiable on `Metric.ball (0 : ℂ) 1` with `φ 0 = 1`, the positive-index series
`fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero φ (n + 1)‖` ($\sum_{n=1}^\infty n |c_n|$) is
summable, and its sum is strictly less than `1 / 2`, then `z ↦ z * φ z` belongs to
`IsPengZhong`. -/
theorem isPengZhong_mul_of_tsum_succ_mul_norm_lt_half {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ0 : φ 0 = 1)
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero φ (n + 1)‖))
    (hlt : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero φ (n + 1)‖) < 1 / 2) :
    IsPengZhong (fun z ↦ z * φ z) := by
  have hsum0 : Summable (fun n : ℕ ↦ (n : ℝ) * ‖taylorCoeffZero φ n‖) :=
    (summable_nat_add_iff 1).mp hsum
  refine isPengZhong_mul_of_tsum_mul_norm_lt_half hφ hφ0 hsum0 ?_
  have h0 := hsum0.tsum_eq_zero_add
  rw [Nat.cast_zero, zero_mul, zero_add] at h0
  rwa [h0]

/-- For $\phi_1(z) = 1 - z / 5 - z^2 / 8$ (`phiOnePoly`), the product
$z \mapsto z \phi_1(z)$ belongs to `IsPengZhong`. -/
theorem isPengZhong_mul_phiOnePoly : IsPengZhong (fun z ↦ z * phiOnePoly z) := by
  have hφ_diff : DifferentiableOn ℂ phiOnePoly (Metric.ball 0 1) := by
    rw [phiOnePoly_def]
    exact (((differentiable_const (1 : ℂ)).sub (differentiable_id.div_const 5)).sub
      ((differentiable_id.pow 2).div_const 8)).differentiableOn
  have hφ0 : phiOnePoly 0 = 1 := by
    rw [phiOnePoly_apply]
    norm_num
  let c : ℕ → ℂ := fun n ↦
    if n = 0 then 1 else if n = 1 then -(1 / 5) else if n = 2 then -(1 / 8) else 0
  have hc_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ c n * z ^ n) (phiOnePoly z) := fun z _ ↦ by
    have hfin : ∑ n ∈ ({0, 1, 2} : Finset ℕ), c n * z ^ n = phiOnePoly z := by
      rw [phiOnePoly_apply]
      simp [c]
      ring
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [c, hn.1, hn.2.1, hn.2.2]
  have hc_eq : ∀ n : ℕ, taylorCoeffZero phiOnePoly n = c n :=
    taylorCoeffZero_eq_of_hasSum_on_ball hc_sum
  have hg_sum : HasSum (fun n : ℕ ↦ (n : ℝ) * ‖taylorCoeffZero phiOnePoly n‖) (9 / 20 : ℝ) := by
    have hfin : ∑ n ∈ ({1, 2} : Finset ℕ), (n : ℝ) * ‖taylorCoeffZero phiOnePoly n‖ = 9 / 20 := by
      rw [Finset.sum_pair (by decide : 1 ≠ 2), hc_eq 1, hc_eq 2]
      simp only [c]
      norm_num
    rw [← hfin]
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp [hc_eq n, c, hn0, hn.1, hn.2]
  refine isPengZhong_mul_of_tsum_mul_norm_lt_half hφ_diff hφ0 hg_sum.summable ?_
  rw [hg_sum.tsum_eq]
  norm_num

/-- For $\phi_1(z) = 1 - z / 5 - z^2 / 8$ (`phiOnePoly`), the product
$z \mapsto z \phi_1(z)$ is normalized univalent on `Metric.ball (0 : ℂ) 1` (`Complex.IsSchlicht`).
-/
theorem isSchlicht_mul_phiOnePoly : IsSchlicht (fun z ↦ z * phiOnePoly z) :=
  isPengZhong_mul_phiOnePoly.isSchlicht

/-- For every function `f` complex differentiable on `Metric.ball (0 : ℂ) 1` and every `n : ℕ`, the
`n`-th Taylor coefficient at `0` of `z ↦ z * deriv f z - f z` equals
`((n : ℂ) - 1) * taylorCoeffZero f n`. -/
theorem taylorCoeffZero_mul_deriv_sub {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (n : ℕ) :
    taylorCoeffZero (fun z ↦ z * deriv f z - f z) n = ((n : ℂ) - 1) * taylorCoeffZero f n := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ (((m : ℂ) - 1) * taylorCoeffZero f m) * z ^ m)
        (z * deriv f z - f z) := fun z hz ↦ by
    have hdf : HasSum
        (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * taylorCoeffZero f (k + 1) * z ^ k) (deriv f z) :=
      (hasSum_taylorCoeffZero_mul_pow (hf.deriv isOpen_ball) hz).congr_fun fun k ↦ by
        rw [taylorCoeffZero_deriv]
    have hzdf_succ : HasSum
        (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * taylorCoeffZero f (k + 1) * z ^ (k + 1))
        (z * deriv f z) :=
      (hdf.mul_left z).congr_fun fun k ↦ by
        rw [pow_succ']
        ring
    have hzdf : HasSum (fun m : ℕ ↦ (m : ℂ) * taylorCoeffZero f m * z ^ m) (z * deriv f z) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa using hzdf_succ
    exact (hzdf.sub (hasSum_taylorCoeffZero_mul_pow hf hz)).congr_fun fun m ↦ by ring
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum n

/-- **Sharp Taylor coefficient bound for the Peng–Zhong class $\Omega$.** Every function `f` in
`IsPengZhong` satisfies `‖taylorCoeffZero f n‖ ≤ 1 / (2 * ((n : ℝ) - 1))` for all
`2 ≤ n`. -/
theorem IsPengZhong.norm_taylorCoeffZero_le {f : ℂ → ℂ} (hf : IsPengZhong f) {n : ℕ}
    (hn : 2 ≤ n) : ‖taylorCoeffZero f n‖ ≤ 1 / (2 * ((n : ℝ) - 1)) := by
  have hsub : IsSubordinate (fun z ↦ z * deriv f z - f z) (moebiusDiscSubord (1 / 2) 0) :=
    (isPengZhong_iff_isSubordinate_moebiusDiscSubord hf.isNormalizedAnalytic).mp hf
  have hp : DifferentiableOn ℂ (fun z ↦ z * deriv f z - f z) (Metric.ball 0 1) :=
    (differentiableOn_id.mul (hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball)).sub
      hf.isNormalizedAnalytic.differentiableOn
  have hM : (0 : ℝ) < 1 / 2 := by norm_num
  have ha0 : ‖(0 : ℂ)‖ < 1 / 2 := by simp
  have hrog := IsSubordinate.rogosinski_norm_taylorCoeffZero_le hsub (n := n) hp
    (differentiableOn_moebiusDiscSubord hM ha0) (injOn_moebiusDiscSubord hM ha0)
    (moebiusDiscSubord_zero_right hM.ne' 0) (convex_image_moebiusDiscSubord_ball hM ha0) (by omega)
  rw [taylorCoeffZero_mul_deriv_sub hf.isNormalizedAnalytic.differentiableOn n, norm_mul,
    norm_natCast_sub_one hn, deriv_moebiusDiscSubord_zero_left hM.ne', norm_real,
    Real.norm_of_nonneg hM.le] at hrog
  have hn_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- For every `2 ≤ n`, the extremal polynomial `pengZhongExtremal n` attains the modulus
`‖taylorCoeffZero (pengZhongExtremal n) n‖ = 1 / (2 * ((n : ℝ) - 1))`. -/
theorem norm_taylorCoeffZero_pengZhongExtremal_self {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero (pengZhongExtremal n) n‖ = 1 / (2 * ((n : ℝ) - 1)) := by
  rw [taylorCoeffZero_pengZhongExtremal_self hn, norm_div, norm_one, norm_mul,
    Complex.norm_ofNat, norm_natCast_sub_one hn]

/-- **Sharpness of the Taylor coefficient bound on $\Omega$.** For every `2 ≤ n`, there exists a
function `f` in `IsPengZhong` attaining
`‖taylorCoeffZero f n‖ = 1 / (2 * ((n : ℝ) - 1))`. -/
theorem exists_isPengZhong_norm_taylorCoeffZero_eq {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : ℂ → ℂ, IsPengZhong f ∧ ‖taylorCoeffZero f n‖ = 1 / (2 * ((n : ℝ) - 1)) :=
  ⟨pengZhongExtremal n, isPengZhong_pengZhongExtremal hn,
    norm_taylorCoeffZero_pengZhongExtremal_self hn⟩

end Coefficients

end Papers.arxiv_1901_02408
