module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hesam Mahzoon and Rahim Kargar,
"Further results for a subclass of univalent functions related with differential equation",
arXiv:1901.02408 (v2), https://arxiv.org/abs/1901.02408. Original paper copyright (c) 2019
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.SchlichtSubclasses.Subclasses
public import Papers.arxiv_1901_02408.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Inclusion Relations and Radius Theorems for the Peng–Zhong Class $\Omega$

This module formalizes under standard Lean axioms Sections 2 and 3 of Hesam Mahzoon and Rahim
Kargar, *Further results for a subclass of univalent functions related with differential equation*
(`arXiv:1901.02408v2`). All declarations in this module live in `namespace Papers.arxiv_1901_02408`,
establishing:

1. **Extremal examples and non-inclusion between $\Omega$ and $\mathcal{U}$**: univalence of the
   extremal polynomials $\widetilde{f}_n(z) = z + \frac{1}{2(n - 1)} z^n$ for $n \ge 2$, boundedness
   and $\mathcal{U}$-membership of $\widetilde{f}_2$ and $\widetilde{f}_3$ (with the explicit bound
   $|(z / \widetilde{f}_3(z))^2 \widetilde{f}_3'(z) - 1| < 0.56$), the Obradović–Ponnusamy rational
   example $f_1 \in \mathcal{U} \setminus \Omega$ witnessing $\mathcal{U} \not\subseteq \Omega$, and
   `omegaNotClassUWitness` witnessing $\Omega \not\subseteq \mathcal{U}$.
2. **Sharp radius of convexity, starlikeness, and close-to-convexity for $\Omega$**: the Peng–Zhong
   convexity radius $1 / 2$ for $\Omega$ via the infinitesimal Schwarz–Pick inequality, the exact
   degree-$n$ convexity threshold $r_0(n) = (2(n - 1) / n^2)^{1 / (n - 1)}$ of $\widetilde{f}_n$
   with $r_0(2) = 1 / 2$, $\lim_{n \to \infty} r_0(n) = 1$, and non-convexity of
   $\widetilde{f}_2(B(0, r))$ for every $1 / 2 < r \le 1$, together with the global inclusions
   $\Omega \subseteq \mathcal{S}^*$ and $\Omega \subseteq \mathcal{K}_0$.

## Main declarations

- **Section 2**: `isSchlicht_pengZhongExtremal`, `bddAbove_norm_pengZhongExtremal_two`,
  `isAksentievClassU_pengZhongExtremal_two`, `classU_quotient_pengZhongExtremal_three`,
  `norm_classU_expr_pengZhongExtremal_three_lt`,
  `norm_punctured_classU_pengZhongExtremal_three_bounds`,
  `isAksentievClassU_pengZhongExtremal_three`, `exists_isPengZhong_and_isAksentievClassU`,
  `div_classUCounterexample_eq`, `div_classUCounterexample_ne_zero`,
  `classU_expr_classUCounterexample`, `isAksentievClassU_classUCounterexample`,
  `mul_deriv_sub_classUCounterexample`, `not_forall_mul_deriv_sub_classUCounterexample_eq_unsq`,
  `norm_mul_deriv_sub_classUCounterexample_neg_two_thirds`,
  `not_isPengZhong_classUCounterexample`, `not_isAksentievClassU_subset_isPengZhong`,
  `not_isAksentievClassU_omegaNotClassUWitness`, `not_isPengZhong_subset_isAksentievClassU`.
- **Section 3**: `IsPengZhong.re_one_add_mul_deriv_div_pos_of_norm_lt_half`,
  `IsPengZhong.isConvexAnalytic_rescale`, `IsPengZhong.convex_image_ball_of_le_half`,
  `extremalConvexityRadius`, `extremalConvexityRadius_def`, `extremalConvexityRadius_two`,
  `tendsto_extremalConvexityRadius_atTop`, `one_add_mul_deriv_div_pengZhongExtremal`,
  `extremal_convexity_lower_bound_pos_iff`, `re_one_add_mul_deriv_div_pengZhongExtremal_pos`,
  `not_convex_image_pengZhongExtremal_two_of_half_lt`,
  `IsPengZhong.one_sub_div_two_sub_le_re_mul_deriv_div`, `IsPengZhong.isStarlikeUnivalent`,
  `IsPengZhong.isCloseToConvexAnalytic`.

## Source correspondence

In `HM-RK.tex` (`arXiv:1901.02408v2`):

- Section 2, Example 2.1 (`lines 124–134`): `isSchlicht_pengZhongExtremal`.
- Section 2, Example 2.2 (Eq. (2.2), `lines 136–169`): `bddAbove_norm_pengZhongExtremal_two`,
  `isAksentievClassU_pengZhongExtremal_two`, `classU_quotient_pengZhongExtremal_three`,
  `norm_classU_expr_pengZhongExtremal_three_lt`,
  `norm_punctured_classU_pengZhongExtremal_three_bounds`,
  `isAksentievClassU_pengZhongExtremal_three`, `exists_isPengZhong_and_isAksentievClassU`,
  `div_classUCounterexample_eq`, `div_classUCounterexample_ne_zero`,
  `classU_expr_classUCounterexample`, `isAksentievClassU_classUCounterexample`,
  `mul_deriv_sub_classUCounterexample`, `not_forall_mul_deriv_sub_classUCounterexample_eq_unsq`,
  `norm_mul_deriv_sub_classUCounterexample_neg_two_thirds`,
  `not_isPengZhong_classUCounterexample`, `not_isAksentievClassU_subset_isPengZhong`,
  `not_isAksentievClassU_omegaNotClassUWitness`, `not_isPengZhong_subset_isAksentievClassU`.
- Section 3, Example 3.1 (`lines 173–201`):
  `IsPengZhong.re_one_add_mul_deriv_div_pos_of_norm_lt_half`,
  `IsPengZhong.isConvexAnalytic_rescale`, `IsPengZhong.convex_image_ball_of_le_half`,
  `extremalConvexityRadius`, `extremalConvexityRadius_def`, `extremalConvexityRadius_two`,
  `tendsto_extremalConvexityRadius_atTop`, `one_add_mul_deriv_div_pengZhongExtremal`,
  `extremal_convexity_lower_bound_pos_iff`, `re_one_add_mul_deriv_div_pengZhongExtremal_pos`,
  `not_convex_image_pengZhongExtremal_two_of_half_lt`.
- Section 3, Lemma 3.1 (Eq. (3.1), `lines 205–226`):
  `IsPengZhong.one_sub_div_two_sub_le_re_mul_deriv_div`, `IsPengZhong.isStarlikeUnivalent`.
- Section 3, Lemma 3.2 (`lines 229–244`): `IsPengZhong.isCloseToConvexAnalytic`.

## Formalization Notes

Two localized statement discrepancies in Section 2 of `arXiv:1901.02408v2` are addressed here (see
`README.md` under `## Formalization Notes`):
1. **Line 136 ($\Omega \subset \mathcal{U}$)**: Example 2.2 checks
   $\widetilde{f}_2, \widetilde{f}_3 \in \Omega \cap \mathcal{U}$ and $f_1 \in \mathcal{U}
   \setminus \Omega$; evaluating `omegaNotClassUWitness` at $z_0 = 63 / 64$ refutes
   $\Omega \subseteq \mathcal{U}$ (`not_isAksentievClassU_omegaNotClassUWitness`,
   `not_isPengZhong_subset_isAksentievClassU`).
2. **Lines 162 & 166 ($z f_1'(z) - f_1(z)$)**: differentiating $f_1(z) = 2 z / (2 + z + z^3)$ gives
   $-2 (z^2 + 3 z^4) / (2 + z + z^3)^2$ (`mul_deriv_sub_classUCounterexample`) with modulus
   $27 / 14 > 1 / 2$ at $z_0 = -2 / 3$ (`norm_mul_deriv_sub_classUCounterexample_neg_two_thirds`),
   rather than the un-squared denominator
   (`not_forall_mul_deriv_sub_classUCounterexample_eq_unsq`), leaving $f_1 \notin \Omega$ and
   $\mathcal{U} \not\subseteq \Omega$ intact.
-/

public section

open Complex PaperLib.Complex Filter Metric Set Topology

namespace Papers.arxiv_1901_02408

/-! ### Section 2: Extremal functions and inclusion relations between $\Omega$ and $\mathcal{U}$ -/

section InclusionRelations

private lemma natCast_sub_one_ne_zero {n : ℕ} (hn : 2 ≤ n) : ((n : ℂ) - 1) ≠ 0 := by
  intro h0
  have hre := congrArg re h0
  simp only [sub_re, natCast_re, one_re, zero_re] at hre
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma hasDerivAt_pengZhongExtremal_eq (n : ℕ) (z : ℂ) :
    HasDerivAt (pengZhongExtremal n)
      (1 + ((n : ℂ) / (2 * ((n : ℂ) - 1))) * z ^ (n - 1)) z := by
  rw [pengZhongExtremal_def]
  refine ((hasDerivAt_id' z).add ((hasDerivAt_pow n z).const_mul _)).congr_deriv ?_
  ring

private lemma dslope_pengZhongExtremal {n : ℕ} (hn : 2 ≤ n) (z : ℂ) :
    dslope (pengZhongExtremal n) 0 z = 1 + (1 / (2 * ((n : ℂ) - 1))) * z ^ (n - 1) := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [(isNormalizedAnalytic_pengZhongExtremal hn).dslope_zero, zero_pow (by omega), mul_zero,
      add_zero]
  · rw [(isNormalizedAnalytic_pengZhongExtremal hn).dslope_eq_div hz0, pengZhongExtremal_apply,
      ← mul_pow_sub_one (by omega : n ≠ 0) z]
    field_simp [hz0]

/-- For every `2 ≤ n`, the extremal polynomial `pengZhongExtremal n` is normalized
univalent (`Complex.IsSchlicht`) on `Metric.ball (0 : ℂ) 1`. -/
theorem isSchlicht_pengZhongExtremal {n : ℕ} (hn : 2 ≤ n) :
    IsSchlicht (pengZhongExtremal n) :=
  (isPengZhong_pengZhongExtremal hn).isSchlicht

/-- The quadratic extremal polynomial `pengZhongExtremal 2` ($z + z^2 / 2$) is bounded in
norm on `Metric.ball (0 : ℂ) 1`. -/
theorem bddAbove_norm_pengZhongExtremal_two :
    ∃ M : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖pengZhongExtremal 2 z‖ ≤ M := by
  refine ⟨3 / 2, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  have heq : pengZhongExtremal 2 z = z + (1 / 2 : ℂ) * z ^ 2 := by
    rw [pengZhongExtremal_apply]
    norm_num
  rw [heq]
  calc ‖z + (1 / 2 : ℂ) * z ^ 2‖
      ≤ ‖z‖ + ‖(1 / 2 : ℂ) * z ^ 2‖ := norm_add_le _ _
    _ = ‖z‖ + (1 / 2) * ‖z‖ ^ 2 := by
        rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat, norm_pow]
    _ ≤ 3 / 2 := by linarith

/-- The quadratic extremal polynomial `pengZhongExtremal 2` ($z + z^2 / 2$) belongs to the
Aksentiev–Ozaki–Nunokawa class `Complex.IsAksentievClassU`. -/
theorem isAksentievClassU_pengZhongExtremal_two : IsAksentievClassU (pengZhongExtremal 2) := by
  have hn : 2 ≤ 2 := le_rfl
  refine isAksentievClassU_iff.mpr ⟨isNormalizedAnalytic_pengZhongExtremal hn,
    fun z hz ↦ (isPengZhong_pengZhongExtremal hn).dslope_ne_zero hz, fun z hz ↦ ?_⟩
  have hd : deriv (pengZhongExtremal 2) z = 1 + z := by
    rw [(hasDerivAt_pengZhongExtremal_eq 2 z).deriv]; norm_num
  have hdsl : dslope (pengZhongExtremal 2) 0 z = 1 + z / 2 := by
    rw [dslope_pengZhongExtremal hn z]; norm_num; ring
  have hne : 1 + z / 2 ≠ 0 := by
    rw [← hdsl]; exact (isPengZhong_pengZhongExtremal hn).dslope_ne_zero hz
  have halg : deriv (pengZhongExtremal 2) z / (dslope (pengZhongExtremal 2) 0 z) ^ 2 - 1 =
      -(z / 2) ^ 2 / (1 + z / 2) ^ 2 := by
    rw [hd, hdsl, div_sub_one (pow_ne_zero 2 hne)]; congr 1; ring
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have htri : 1 ≤ ‖1 + z / 2‖ + ‖z / 2‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖(1 + z / 2) - z / 2‖ := by ring_nf
      _ ≤ ‖1 + z / 2‖ + ‖z / 2‖ := norm_sub_le _ _
  have hzhalf : ‖z / 2‖ = ‖z‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
  have hlt : ‖z / 2‖ < ‖1 + z / 2‖ := by linarith
  have hpos : 0 < ‖1 + z / 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [halg, norm_div, norm_neg, norm_pow, norm_pow, div_lt_one hpos]
  exact pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero

/-- Explicit rational formula for `(z / pengZhongExtremal 3 z) ^ 2 * deriv (pengZhongExtremal 3) z`
on the punctured unit disc `Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem classU_quotient_pengZhongExtremal_three {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hz0 : z ≠ 0) :
    (z / pengZhongExtremal 3 z) ^ 2 * deriv (pengZhongExtremal 3) z =
      (1 + 3 * z ^ 2 / 4) / (1 + z ^ 2 / 4) ^ 2 := by
  have hn : 2 ≤ 3 := by decide
  have hd : deriv (pengZhongExtremal 3) z = 1 + 3 * z ^ 2 / 4 := by
    rw [(hasDerivAt_pengZhongExtremal_eq 3 z).deriv]; norm_num; ring
  have hdsl : dslope (pengZhongExtremal 3) 0 z = 1 + z ^ 2 / 4 := by
    rw [dslope_pengZhongExtremal hn z]; norm_num; ring
  have hne : 1 + z ^ 2 / 4 ≠ 0 := by
    rw [← hdsl]; exact (isPengZhong_pengZhongExtremal hn).dslope_ne_zero hz
  have hf_eq : pengZhongExtremal 3 z = z * (1 + z ^ 2 / 4) := by
    rw [pengZhongExtremal_apply]; norm_num; ring
  rw [hf_eq, hd]; field_simp [hz0, hne]

/-- Uniform strict bound
`‖deriv (pengZhongExtremal 3) z / dslope (pengZhongExtremal 3) 0 z ^ 2 - 1‖ < 56 / 100`
across `Metric.ball (0 : ℂ) 1`. -/
theorem norm_classU_expr_pengZhongExtremal_three_lt {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv (pengZhongExtremal 3) z / dslope (pengZhongExtremal 3) 0 z ^ 2 - 1‖ < 56 / 100 := by
  have hn : 2 ≤ 3 := by decide
  have hd : deriv (pengZhongExtremal 3) z = 1 + 3 * (z ^ 2 / 4) := by
    rw [(hasDerivAt_pengZhongExtremal_eq 3 z).deriv]; norm_num; ring
  have hdsl : dslope (pengZhongExtremal 3) 0 z = 1 + z ^ 2 / 4 := by
    rw [dslope_pengZhongExtremal hn z]; norm_num; ring
  set w : ℂ := z ^ 2 / 4
  have hne : 1 + w ≠ 0 := by
    rw [← hdsl]; exact (isPengZhong_pengZhongExtremal hn).dslope_ne_zero hz
  have halg : deriv (pengZhongExtremal 3) z / dslope (pengZhongExtremal 3) 0 z ^ 2 - 1 =
      w * (1 - w) / (1 + w) ^ 2 := by
    rw [hd, hdsl, div_sub_one (pow_ne_zero 2 hne)]; congr 1; ring
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsq : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg z) hz1 two_ne_zero
  have hw : ‖w‖ < 1 / 4 := by
    dsimp only [w]
    rw [norm_div, norm_pow, Complex.norm_ofNat]
    linarith
  have h1_sub : ‖1 - w‖ < 5 / 4 := by
    have htri : ‖1 - w‖ ≤ 1 + ‖w‖ := by simpa using norm_sub_le (1 : ℂ) w
    linarith
  have h1_add : 3 / 4 < ‖1 + w‖ := by
    have htri : 1 ≤ ‖1 + w‖ + ‖w‖ := by
      calc (1 : ℝ)
          = ‖(1 : ℂ)‖ := norm_one.symm
        _ = ‖(1 + w) - w‖ := by ring_nf
        _ ≤ ‖1 + w‖ + ‖w‖ := norm_sub_le _ _
    linarith
  have hden_sq : (9 / 16 : ℝ) < ‖1 + w‖ ^ 2 := by nlinarith
  have hnum : ‖w‖ * ‖1 - w‖ < 5 / 16 := by nlinarith [norm_nonneg w, norm_nonneg (1 - w)]
  have hden_pos : 0 < ‖1 + w‖ ^ 2 := by linarith
  rw [halg, norm_div, norm_mul, norm_pow, div_lt_iff₀ hden_pos]
  linarith

/-- Punctured-disc two-sided modulus estimate
`0 ≤ ‖(z / pengZhongExtremal 3 z) ^ 2 * deriv (pengZhongExtremal 3) z - 1‖ < 56 / 100` for
nonzero `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_punctured_classU_pengZhongExtremal_three_bounds {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    0 ≤ ‖(z / pengZhongExtremal 3 z) ^ 2 * deriv (pengZhongExtremal 3) z - 1‖ ∧
      ‖(z / pengZhongExtremal 3 z) ^ 2 * deriv (pengZhongExtremal 3) z - 1‖ < 56 / 100 := by
  refine ⟨norm_nonneg _, ?_⟩
  have hn : 2 ≤ 3 := by decide
  have hf_ne : pengZhongExtremal 3 z ≠ 0 :=
    (isPengZhong_pengZhongExtremal hn).ne_zero_of_ne_zero hz hz0
  have heq : (z / pengZhongExtremal 3 z) ^ 2 * deriv (pengZhongExtremal 3) z =
      deriv (pengZhongExtremal 3) z / dslope (pengZhongExtremal 3) 0 z ^ 2 := by
    rw [(isNormalizedAnalytic_pengZhongExtremal hn).dslope_eq_div hz0]
    field_simp [hz0, hf_ne]
  rw [heq]
  exact norm_classU_expr_pengZhongExtremal_three_lt hz

/-- The cubic extremal polynomial `pengZhongExtremal 3` ($z + z^3 / 4$) belongs to the
Aksentiev–Ozaki–Nunokawa class `Complex.IsAksentievClassU`. -/
theorem isAksentievClassU_pengZhongExtremal_three : IsAksentievClassU (pengZhongExtremal 3) := by
  have hn : 2 ≤ 3 := by decide
  refine isAksentievClassU_iff.mpr ⟨isNormalizedAnalytic_pengZhongExtremal hn,
    fun z hz ↦ (isPengZhong_pengZhongExtremal hn).dslope_ne_zero hz, fun z hz ↦ ?_⟩
  exact (norm_classU_expr_pengZhongExtremal_three_lt hz).trans (by norm_num)

/-- Non-emptiness of the intersection $\Omega \cap \mathcal{U}$: there exists a function belonging
simultaneously to `IsPengZhong` and `Complex.IsAksentievClassU`. -/
theorem exists_isPengZhong_and_isAksentievClassU :
    ∃ f : ℂ → ℂ, IsPengZhong f ∧ IsAksentievClassU f :=
  ⟨pengZhongExtremal 2, isPengZhong_pengZhongExtremal le_rfl,
    isAksentievClassU_pengZhongExtremal_two⟩

private lemma hasDerivAt_classUCounterexample {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt classUCounterexample
      ((1 - z ^ 3) / (1 + (1 / 2 : ℂ) * z + (1 / 2 : ℂ) * z ^ 3) ^ 2) z := by
  have hne := one_add_half_add_half_cube_ne_zero hz
  have hq : HasDerivAt (fun w : ℂ ↦ 1 + (1 / 2 : ℂ) * w + (1 / 2 : ℂ) * w ^ 3)
      ((1 / 2 : ℂ) + (3 / 2 : ℂ) * z ^ 2) z := by
    refine (((hasDerivAt_const z (1 : ℂ)).add
      ((hasDerivAt_id' z).const_mul (1 / 2 : ℂ))).add
        (((hasDerivAt_pow 3 z).const_mul (1 / 2 : ℂ)))).congr_deriv ?_
    ring
  rw [classUCounterexample_def]
  refine ((hasDerivAt_id' z).fun_div hq hne).congr_deriv ?_
  field_simp [hne]
  ring

/-- Reciprocal quotient formula `z / classUCounterexample z = 1 + (1 / 2) * z + (1 / 2) * z ^ 3`
for nonzero `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem div_classUCounterexample_eq {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    z / classUCounterexample z = 1 + (1 / 2 : ℂ) * z + (1 / 2 : ℂ) * z ^ 3 := by
  have hne := one_add_half_add_half_cube_ne_zero hz
  rw [classUCounterexample_apply]
  field_simp [hz0, hne]

/-- The reciprocal quotient `z / classUCounterexample z` is nonvanishing on the punctured unit disc
`Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem div_classUCounterexample_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    z / classUCounterexample z ≠ 0 := by
  rw [div_classUCounterexample_eq hz hz0]
  exact one_add_half_add_half_cube_ne_zero hz

/-- Exact identity `(z / classUCounterexample z) ^ 2 * deriv classUCounterexample z - 1 = -z ^ 3`
for nonzero `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem classU_expr_classUCounterexample {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    (z / classUCounterexample z) ^ 2 * deriv classUCounterexample z - 1 = -z ^ 3 := by
  have hne := one_add_half_add_half_cube_ne_zero hz
  rw [div_classUCounterexample_eq hz hz0, (hasDerivAt_classUCounterexample hz).deriv,
    mul_div_cancel₀ _ (pow_ne_zero 2 hne)]
  ring

/-- `classUCounterexample` belongs to `Complex.IsAksentievClassU`. -/
theorem isAksentievClassU_classUCounterexample : IsAksentievClassU classUCounterexample := by
  rw [isAksentievClassU_iff_punctured]
  refine ⟨isNormalizedAnalytic_classUCounterexample, fun z hz hz0 ↦ ?_⟩
  refine ⟨by rw [classUCounterexample_apply]; exact
    div_ne_zero hz0 (one_add_half_add_half_cube_ne_zero hz), ?_⟩
  rw [classU_expr_classUCounterexample hz hz0, norm_neg, norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)

/-- Exact rational expression
`z * deriv classUCounterexample z - classUCounterexample z =
-2 * (z ^ 2 + 3 * z ^ 4) / (2 + z + z ^ 3) ^ 2` for `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem mul_deriv_sub_classUCounterexample {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * deriv classUCounterexample z - classUCounterexample z =
      -2 * (z ^ 2 + 3 * z ^ 4) / (2 + z + z ^ 3) ^ 2 := by
  have hne := one_add_half_add_half_cube_ne_zero hz
  have hden2 : 2 + z + z ^ 3 ≠ 0 := fun h0 ↦
    hne (by linear_combination (1 / 2 : ℂ) * h0)
  rw [(hasDerivAt_classUCounterexample hz).deriv, classUCounterexample_apply]
  field_simp [hne, hden2]
  ring

/-- Counterexample showing that `z * deriv classUCounterexample z - classUCounterexample z` does
not equal the un-squared quotient `-(z ^ 2 + 3 * z ^ 4) / (2 + z + z ^ 3)` across
`Metric.ball (0 : ℂ) 1`. -/
theorem not_forall_mul_deriv_sub_classUCounterexample_eq_unsq :
    ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      z * deriv classUCounterexample z - classUCounterexample z =
        -(z ^ 2 + 3 * z ^ 4) / (2 + z + z ^ 3) := by
  intro hall
  have hz₀ : (-2 / 3 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have h1 := hall (-2 / 3 : ℂ) hz₀
  rw [mul_deriv_sub_classUCounterexample hz₀] at h1; norm_num at h1

/-- Evaluation of `‖z * deriv classUCounterexample z - classUCounterexample z‖` at `z = -2 / 3`:
`‖(-2 / 3) * deriv classUCounterexample (-2 / 3) - classUCounterexample (-2 / 3)‖ = 27 / 14`. -/
theorem norm_mul_deriv_sub_classUCounterexample_neg_two_thirds :
    ‖(-2 / 3 : ℂ) * deriv classUCounterexample (-2 / 3) - classUCounterexample (-2 / 3)‖ =
      27 / 14 := by
  have hz₀ : (-2 / 3 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  rw [mul_deriv_sub_classUCounterexample hz₀]; norm_num

/-- `classUCounterexample` does not belong to `IsPengZhong`. -/
theorem not_isPengZhong_classUCounterexample : ¬ IsPengZhong classUCounterexample := by
  intro hf
  have hz₀ : (-2 / 3 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hlt := hf.norm_mul_deriv_sub_lt hz₀
  rw [norm_mul_deriv_sub_classUCounterexample_neg_two_thirds] at hlt; norm_num at hlt

/-- The Aksentiev–Ozaki–Nunokawa class $\mathcal{U}$ is not contained in the Peng–Zhong class
$\Omega$: `¬ (∀ f, IsAksentievClassU f → IsPengZhong f)`. -/
theorem not_isAksentievClassU_subset_isPengZhong :
    ¬ (∀ f : ℂ → ℂ, IsAksentievClassU f → IsPengZhong f) := fun h ↦
  not_isPengZhong_classUCounterexample
    (h classUCounterexample isAksentievClassU_classUCounterexample)

/-- `omegaNotClassUWitness` does not belong to `Complex.IsAksentievClassU`, evaluated at
`z₀ = 63 / 64 ∈ Metric.ball (0 : ℂ) 1`. -/
theorem not_isAksentievClassU_omegaNotClassUWitness :
    ¬ IsAksentievClassU omegaNotClassUWitness := by
  intro hf
  set z₀ : ℂ := 63 / 64
  have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num [z₀]
  have hz₀_ne : z₀ ≠ 0 := by norm_num [z₀]
  have hlog_arg : 1 - (20 / 21 : ℂ) * z₀ = ((1 / 16 : ℝ) : ℂ) := by norm_num [z₀]
  have hlog_real : Real.log (1 / 16 : ℝ) = -4 * Real.log 2 := by
    rw [show (1 / 16 : ℝ) = ((2 : ℝ) ^ 4)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; ring
  have hlog_val : Complex.log (1 - (20 / 21 : ℂ) * z₀) = ((-4 * Real.log 2 : ℝ) : ℂ) := by
    rw [hlog_arg, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 1 / 16), hlog_real]
  set q₀ : ℝ := 1237 / 2560 + (41 / 200) * Real.log 2
  have hdsl : dslope omegaNotClassUWitness 0 z₀ = (q₀ : ℂ) := by
    rw [isNormalizedAnalytic_omegaNotClassUWitness.dslope_eq_div hz₀_ne,
      omegaNotClassUWitness_apply, mul_div_cancel_left₀ _ hz₀_ne, hlog_val]
    dsimp only [q₀, z₀]; push_cast; ring
  have hderiv : deriv omegaNotClassUWitness z₀ = ((q₀ + 129 / 512 : ℝ) : ℂ) := by
    have hsub := mul_deriv_sub_omegaNotClassUWitness hz₀
    rw [isNormalizedAnalytic_omegaNotClassUWitness.eq_mul_dslope z₀, hdsl] at hsub
    apply mul_left_cancel₀ hz₀_ne
    calc z₀ * deriv omegaNotClassUWitness z₀
        = z₀ * (q₀ : ℂ) +
            (1 / 2 : ℂ) * z₀ ^ 2 * ((z₀ - (20 / 21 : ℂ)) / (1 - (20 / 21 : ℂ) * z₀)) := by
            linear_combination hsub
      _ = z₀ * ((q₀ + 129 / 512 : ℝ) : ℂ) := by dsimp only [z₀]; push_cast; norm_num; ring
  have hlt := hf.norm_deriv_div_dslope_sq_sub_one_lt hz₀
  rw [hderiv, hdsl, show (((q₀ + 129 / 512 : ℝ) : ℂ) / (q₀ : ℂ) ^ 2 - 1) =
      (((q₀ + 129 / 512) / q₀ ^ 2 - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real] at hlt
  have hL_gt := Real.log_two_gt_d9
  have hL_lt := Real.log_two_lt_d9
  have hq_pos : 0 < q₀ := by dsimp only [q₀]; linarith
  have h2q_lt : 2 * q₀ ^ 2 < q₀ + 129 / 512 := by dsimp only [q₀]; nlinarith
  have htwo_lt : 2 < (q₀ + 129 / 512) / q₀ ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hq_pos)).mpr h2q_lt
  have habs : 1 < |(q₀ + 129 / 512) / q₀ ^ 2 - 1| :=
    (by linarith : 1 < (q₀ + 129 / 512) / q₀ ^ 2 - 1).trans_le (le_abs_self _)
  linarith [Real.norm_eq_abs ((q₀ + 129 / 512) / q₀ ^ 2 - 1)]

/-- The Peng–Zhong class $\Omega$ is not contained in the Aksentiev–Ozaki–Nunokawa class
$\mathcal{U}$: `¬ (∀ f, IsPengZhong f → IsAksentievClassU f)`. -/
theorem not_isPengZhong_subset_isAksentievClassU :
    ¬ (∀ f : ℂ → ℂ, IsPengZhong f → IsAksentievClassU f) := fun h ↦
  not_isAksentievClassU_omegaNotClassUWitness
    (h omegaNotClassUWitness isPengZhong_omegaNotClassUWitness)

end InclusionRelations

/-! ### Section 3: Radius of convexity, starlikeness, and close-to-convexity for $\Omega$ -/

section ConvexityRadius

private lemma norm_deriv_mul_one_sub_norm_sq_le {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ (Metric.ball 0 1))
    (hbdd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖ψ w‖ ≤ 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv ψ z‖ * (1 - ‖z‖ ^ 2) ≤ 1 - ‖ψ z‖ ^ 2 := by
  rcases (hbdd z hz).eq_or_lt with hmax_eq | hlt
  · have hismax : IsMaxOn (norm ∘ ψ) (Metric.ball 0 1) z := fun w hw ↦ by
      simp only [Function.comp_apply, hmax_eq]
      exact hbdd w hw
    have hev : ψ =ᶠ[𝓝 z] fun _ ↦ ψ z :=
      (eq_const_of_exists_max hψ hz hismax).eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    rw [hev.deriv_eq, deriv_const, norm_zero, zero_mul, hmax_eq]
    norm_num
  · have hmaps : MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦ by
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne (hbdd w hw) fun hw_eq ↦ ?_
      have hismax : IsMaxOn (norm ∘ ψ) (Metric.ball 0 1) w := fun u hu ↦ by
        simp only [Function.comp_apply, hw_eq]
        exact hbdd u hu
      have hconst := eq_const_of_exists_max hψ hw hismax hz
      rw [Function.const_apply] at hconst
      linarith [hconst ▸ hw_eq]
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hψ hmaps hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h1ψ : 0 < 1 - ‖ψ z‖ ^ 2 := by nlinarith [norm_nonneg (ψ z)]
    rw [div_le_div_iff₀ h1ψ h1z, one_mul] at hsp
    exact hsp

private lemma mul_deriv_deriv_eq_of_isPengZhong {f : ℂ → ℂ} (hf : IsPengZhong f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * deriv (deriv f) z =
      z * (2 * deriv (dslope f 0) z) +
        (1 / 2 : ℂ) * z ^ 2 * deriv (fun w ↦ 2 * deriv (dslope f 0) w) z := by
  let ψ : ℂ → ℂ := fun w ↦ 2 * deriv (dslope f 0) w
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := hf.isNormalizedAnalytic.differentiableOn
  have hdf_diff : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) := hf_diff.deriv isOpen_ball
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (differentiableOn_const 2).mul
      (hf.isNormalizedAnalytic.differentiableOn_dslope.deriv isOpen_ball)
  have hev : (fun w ↦ w * deriv f w - f w) =ᶠ[𝓝 z] fun w ↦ (1 / 2 : ℂ) * w ^ 2 * ψ w := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [← mul_sq_deriv_dslope_eq hf.isNormalizedAnalytic hw]
    dsimp only [ψ]
    ring
  have hd_lhs : HasDerivAt (fun w ↦ w * deriv f w - f w) (z * deriv (deriv f) z) z := by
    have hf_z := (hf_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdf_z := (hdf_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (((hasDerivAt_id' z).fun_mul hdf_z).sub hf_z).congr_deriv (by ring)
  have hd_rhs : HasDerivAt (fun w ↦ (1 / 2 : ℂ) * w ^ 2 * ψ w)
      (z * ψ z + (1 / 2 : ℂ) * z ^ 2 * deriv ψ z) z := by
    have hsq : HasDerivAt (fun w : ℂ ↦ (1 / 2 : ℂ) * w ^ 2) z z :=
      ((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℂ)).congr_deriv (by ring)
    have hψ_z := (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (hsq.fun_mul hψ_z).congr_deriv (by ring)
  exact hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev)

/-- **Peng–Zhong analytic convexity criterion on `B(0, 1 / 2)`.** Every function `f` in
`IsPengZhong` satisfies `deriv f z ≠ 0` and `0 < (1 + z * f''(z) / f'(z)).re` for every
`z : ℂ` with `‖z‖ < 1 / 2`. -/
theorem IsPengZhong.re_one_add_mul_deriv_div_pos_of_norm_lt_half {f : ℂ → ℂ} (hf : IsPengZhong f)
    {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    deriv f z ≠ 0 ∧ 0 < (1 + z * deriv (deriv f) z / deriv f z).re := by
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    linarith
  let ψ : ℂ → ℂ := fun w ↦ 2 * deriv (dslope f 0) w
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (differentiableOn_const 2).mul
      (hf.isNormalizedAnalytic.differentiableOn_dslope.deriv isOpen_ball)
  have hψ_bdd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖ψ w‖ ≤ 1 := fun w hw ↦ by
    dsimp only [ψ]
    rw [norm_mul, Complex.norm_ofNat]
    linarith [hf.norm_deriv_dslope_le_half hw]
  set r : ℝ := ‖z‖
  set x : ℝ := ‖ψ z‖
  have hr_nn : 0 ≤ r := norm_nonneg z
  have hx_nn : 0 ≤ x := norm_nonneg (ψ z)
  have hx_le : x ≤ 1 := hψ_bdd z hz1
  have hsp : ‖deriv ψ z‖ * (1 - r ^ 2) ≤ 1 - x ^ 2 :=
    norm_deriv_mul_one_sub_norm_sq_le hψ_diff hψ_bdd hz1
  have hdf_eq : deriv f z = 1 + (dslope f 0 z - 1) + (1 / 2 : ℂ) * z * ψ z := by
    have hd := (hf.isNormalizedAnalytic.differentiableOn_dslope.differentiableAt
      (isOpen_ball.mem_nhds hz1)).hasDerivAt
    have hprod : HasDerivAt f (1 * dslope f 0 z + z * deriv (dslope f 0) z) z :=
      ((hasDerivAt_id' z).fun_mul hd).congr_of_eventuallyEq
        (Eventually.of_forall hf.isNormalizedAnalytic.eq_mul_dslope)
    rw [hprod.deriv]
    dsimp only [ψ]
    ring
  have hdf_lower : 1 - (1 / 2) * r - (1 / 2) * r * x ≤ ‖deriv f z‖ := by
    have htri1 : 1 ≤ ‖deriv f z‖ + ‖(dslope f 0 z - 1) + (1 / 2 : ℂ) * z * ψ z‖ := by
      calc (1 : ℝ)
          = ‖(1 : ℂ)‖ := norm_one.symm
        _ = ‖deriv f z - ((dslope f 0 z - 1) + (1 / 2 : ℂ) * z * ψ z)‖ := by
            rw [hdf_eq]; ring_nf
        _ ≤ ‖deriv f z‖ + ‖(dslope f 0 z - 1) + (1 / 2 : ℂ) * z * ψ z‖ := norm_sub_le _ _
    have htri2 : ‖(dslope f 0 z - 1) + (1 / 2 : ℂ) * z * ψ z‖ ≤
        ‖dslope f 0 z - 1‖ + (1 / 2) * r * x := by
      calc ‖(dslope f 0 z - 1) + (1 / 2 : ℂ) * z * ψ z‖
          ≤ ‖dslope f 0 z - 1‖ + ‖(1 / 2 : ℂ) * z * ψ z‖ := norm_add_le _ _
        _ = ‖dslope f 0 z - 1‖ + (1 / 2) * r * x := by
            rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
    linarith [hf.norm_dslope_sub_one_le_half_norm hz1]
  have hzdd_upper : ‖z * deriv (deriv f) z‖ ≤ r * x + (1 / 2) * r ^ 2 * ‖deriv ψ z‖ := by
    have hdd : z * deriv (deriv f) z = z * ψ z + (1 / 2 : ℂ) * z ^ 2 * deriv ψ z :=
      mul_deriv_deriv_eq_of_isPengZhong hf hz1
    rw [hdd]
    calc ‖z * ψ z + (1 / 2 : ℂ) * z ^ 2 * deriv ψ z‖
        ≤ ‖z * ψ z‖ + ‖(1 / 2 : ℂ) * z ^ 2 * deriv ψ z‖ := norm_add_le _ _
      _ = r * x + (1 / 2) * r ^ 2 * ‖deriv ψ z‖ := by
          rw [norm_mul z (ψ z), norm_mul ((1 / 2 : ℂ) * z ^ 2), norm_mul (1 / 2 : ℂ),
            norm_div, norm_one, Complex.norm_ofNat, norm_pow]
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hmul_sp : (1 / 2) * r ^ 2 * ‖deriv ψ z‖ * (1 - r ^ 2) ≤ (1 / 2) * r ^ 2 * (1 - x ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hsp (by positivity : 0 ≤ (1 / 2) * r ^ 2)
    linarith
  have hgap : 0 < 2 * (1 - r ^ 2) * (1 - (1 / 2) * r - (3 / 2) * r * x) - r ^ 2 * (1 - x ^ 2) := by
    have hid : 2 * (1 - r ^ 2) * (1 - (1 / 2) * r - (3 / 2) * r * x) - r ^ 2 * (1 - x ^ 2) =
        2 * (1 - 2 * r) * (1 - r ^ 2) + r * (1 - x) * (3 * (1 - r ^ 2) - r * (1 + x)) := by ring
    rw [hid]
    have hterm1 : 0 < 2 * (1 - 2 * r) * (1 - r ^ 2) := by nlinarith
    have hfactor : 0 ≤ 3 * (1 - r ^ 2) - r * (1 + x) := by nlinarith
    have hterm2 : 0 ≤ r * (1 - x) * (3 * (1 - r ^ 2) - r * (1 + x)) :=
      mul_nonneg (mul_nonneg hr_nn (by linarith)) hfactor
    linarith
  have hstrict : ‖z * deriv (deriv f) z‖ < ‖deriv f z‖ := by
    have hmul_lt : ‖z * deriv (deriv f) z‖ * (1 - r ^ 2) < ‖deriv f z‖ * (1 - r ^ 2) := by
      have h1 : ‖z * deriv (deriv f) z‖ * (1 - r ^ 2) ≤
          (r * x + (1 / 2) * r ^ 2 * ‖deriv ψ z‖) * (1 - r ^ 2) :=
        mul_le_mul_of_nonneg_right hzdd_upper h1r2_pos.le
      have h2 : (1 - (1 / 2) * r - (1 / 2) * r * x) * (1 - r ^ 2) ≤
          ‖deriv f z‖ * (1 - r ^ 2) :=
        mul_le_mul_of_nonneg_right hdf_lower h1r2_pos.le
      linarith
    exact lt_of_mul_lt_mul_right hmul_lt h1r2_pos.le
  have hdf_pos : 0 < ‖deriv f z‖ := (norm_nonneg _).trans_lt hstrict
  have hdf_ne : deriv f z ≠ 0 := norm_pos_iff.mp hdf_pos
  refine ⟨hdf_ne, TauCeti.re_pos_of_norm_sub_one_lt_one ?_⟩
  rw [add_sub_cancel_left, norm_div, div_lt_one hdf_pos]
  exact hstrict

private lemma mapsTo_ofReal_mul_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0]
  exact (mul_le_of_le_one_left (norm_nonneg z) hr1).trans_lt (mem_ball_zero_iff.mp hz)

private lemma hasDerivAt_rescale {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun w ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w)) (deriv f ((r : ℂ) * z)) z := by
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
  have hrz : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := mapsTo_ofReal_mul_ball hr0.le hr1 hz
  have hf_at := (hf.differentiableAt (isOpen_ball.mem_nhds hrz)).hasDerivAt
  have hlin : HasDerivAt (fun w : ℂ ↦ (r : ℂ) * w) (r : ℂ) z :=
    ((hasDerivAt_id' z).const_mul (r : ℂ)).congr_deriv (mul_one _)
  refine ((hf_at.comp z hlin).const_mul (r : ℂ)⁻¹).congr_deriv ?_
  field_simp [hr_ne]

private lemma deriv_deriv_rescale {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (deriv (fun w ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w))) z =
      (r : ℂ) * deriv (deriv f) ((r : ℂ) * z) := by
  have hev : deriv (fun w ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w)) =ᶠ[𝓝 z]
      fun w ↦ deriv f ((r : ℂ) * w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (hasDerivAt_rescale hf hr0 hr1 hw).deriv
  have hrz : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := mapsTo_ofReal_mul_ball hr0.le hr1 hz
  have hdf_at := ((hf.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hrz)).hasDerivAt
  have hlin : HasDerivAt (fun w : ℂ ↦ (r : ℂ) * w) (r : ℂ) z :=
    ((hasDerivAt_id' z).const_mul (r : ℂ)).congr_deriv (mul_one _)
  exact hev.deriv_eq.trans ((hdf_at.comp z hlin).congr_deriv (mul_comm _ _)).deriv

private lemma image_ball_eq_smul_image_rescale (f : ℂ → ℂ) {r : ℝ} (hr0 : 0 < r) :
    f '' Metric.ball 0 r =
      (fun w : ℂ ↦ r • w) '' ((fun z ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * z)) '' Metric.ball 0 1) := by
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
  ext y
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨f ζ * (r : ℂ)⁻¹, ⟨(r : ℂ)⁻¹ * ζ, ?_, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hr0.le,
        inv_mul_lt_iff₀ hr0, mul_one]
      exact mem_ball_zero_iff.mp hζ
    · dsimp only
      rw [← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul, mul_comm]
    · dsimp only
      rw [Complex.real_smul, mul_comm, mul_assoc, inv_mul_cancel₀ hr_ne, mul_one]
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨(r : ℂ) * z, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr0).trans_eq (mul_one r)
    · dsimp only
      rw [Complex.real_smul, ← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul]

private lemma isNormalizedAnalytic_rescale {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    IsNormalizedAnalytic (fun z ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * z)) := by
  refine isNormalizedAnalytic_iff.mpr
    ⟨fun z hz ↦
      (hasDerivAt_rescale hf.differentiableOn hr0 hr1 hz).differentiableAt.differentiableWithinAt,
      by rw [mul_zero, hf.map_zero, mul_zero], ?_⟩
  rw [(hasDerivAt_rescale hf.differentiableOn hr0 hr1 (mem_ball_self one_pos)).deriv, mul_zero,
    hf.deriv_zero]

/-- For every `f` in `IsPengZhong` and every `0 < r ≤ 1 / 2`, the normalized rescaling
`z ↦ r⁻¹ * f (r * z)` belongs to `Complex.IsConvexAnalytic`. -/
theorem IsPengZhong.isConvexAnalytic_rescale {f : ℂ → ℂ} (hf : IsPengZhong f) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1 / 2) :
    IsConvexAnalytic (fun z ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * z)) := by
  have hr1 : r ≤ 1 := hr.trans (by norm_num)
  have hf_diff := hf.isNormalizedAnalytic.differentiableOn
  refine isConvexAnalytic_iff.mpr ⟨isNormalizedAnalytic_rescale hf.isNormalizedAnalytic hr0 hr1,
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hrz_lt : ‖(r : ℂ) * z‖ < 1 / 2 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
      nlinarith [mem_ball_zero_iff.mp hz]
    rw [(hasDerivAt_rescale hf_diff hr0 hr1 hz).deriv]
    exact (hf.re_one_add_mul_deriv_div_pos_of_norm_lt_half hrz_lt).1
  · have hrz_lt : ‖(r : ℂ) * z‖ < 1 / 2 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
      nlinarith [mem_ball_zero_iff.mp hz]
    rw [(hasDerivAt_rescale hf_diff hr0 hr1 hz).deriv, deriv_deriv_rescale hf_diff hr0 hr1 hz,
      show z * ((r : ℂ) * deriv (deriv f) ((r : ℂ) * z)) =
        ((r : ℂ) * z) * deriv (deriv f) ((r : ℂ) * z) by ring]
    exact (hf.re_one_add_mul_deriv_div_pos_of_norm_lt_half hrz_lt).2

/-- **Peng–Zhong convexity radius theorem.** Every function `f` in `IsPengZhong` maps every
open disc `Metric.ball (0 : ℂ) r` of radius `0 ≤ r ≤ 1 / 2` onto a convex subset of `ℂ`. -/
theorem IsPengZhong.convex_image_ball_of_le_half {f : ℂ → ℂ} (hf : IsPengZhong f) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) : Convex ℝ (f '' Metric.ball 0 r) := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · simp [convex_empty]
  · rw [image_ball_eq_smul_image_rescale f hr_pos]
    exact (hf.isConvexAnalytic_rescale hr_pos hr).convex_image_ball.linear_image
      (LinearMap.lsmul ℝ ℂ r)

/-- Degree-`n` convexity radius threshold
$r_0(n) = \left(\frac{2(n - 1)}{n^2}\right)^{1 / (n - 1)}$ of `pengZhongExtremal n`. -/
noncomputable def extremalConvexityRadius (n : ℕ) : ℝ :=
  (2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2) ^ (1 / ((n : ℝ) - 1))

/-- Definitional formula for `extremalConvexityRadius`. -/
theorem extremalConvexityRadius_def (n : ℕ) :
    extremalConvexityRadius n = (2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2) ^ (1 / ((n : ℝ) - 1)) := by
  rfl

/-- At `n = 2`, `extremalConvexityRadius 2` equals `1 / 2`. -/
@[simp, grind =]
theorem extremalConvexityRadius_two : extremalConvexityRadius 2 = 1 / 2 := by
  rw [extremalConvexityRadius_def]
  norm_num

/-- As `n → ∞`, `extremalConvexityRadius n` converges to `1`. -/
theorem tendsto_extremalConvexityRadius_atTop :
    Filter.Tendsto extremalConvexityRadius Filter.atTop (nhds 1) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ -Real.log (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 0) := by
    have hreal := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    have hneg := hreal.neg
    rw [neg_zero] at hneg
    refine hneg.congr fun n ↦ ?_
    simp only [Function.comp_apply, pow_one, one_mul, ← sub_eq_add_neg, neg_div]
  have hexp_arg : Tendsto
      (fun n : ℕ ↦ Real.log (2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2) / ((n : ℝ) - 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlog_div tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_pos : 0 < (n : ℝ) := by linarith
      have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
      have hinv_pos : 0 < ((n : ℝ))⁻¹ := inv_pos.mpr hn_pos
      have hinv_le : ((n : ℝ))⁻¹ ≤ 2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
        rw [inv_eq_one_div, div_le_div_iff₀ hn_pos (sq_pos_of_pos hn_pos)]
        nlinarith
      have hlog_le : -Real.log (n : ℝ) ≤ Real.log (2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2) := by
        rw [← Real.log_inv]
        exact Real.log_le_log hinv_pos hinv_le
      exact div_le_div_of_nonneg_right hlog_le hn1_pos.le
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_pos : 0 < (n : ℝ) := by linarith
      have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
      have harg_pos : 0 < 2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by positivity
      have harg_le : 2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hn_pos)]
        nlinarith
      exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos harg_pos.le harg_le) hn1_pos.le
  have hexp := (Real.continuous_exp.tendsto 0).comp hexp_arg
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have harg_pos : 0 < 2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by positivity
  dsimp only [Function.comp_apply]
  rw [extremalConvexityRadius_def, Real.rpow_def_of_pos harg_pos, mul_one_div]

/-- Exact rational expression for `1 + z * (pengZhongExtremal n)''(z) / (pengZhongExtremal n)'(z)`
on `Metric.ball (0 : ℂ) 1` when `2 ≤ n`. -/
theorem one_add_mul_deriv_div_pengZhongExtremal {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z * deriv (deriv (pengZhongExtremal n)) z / deriv (pengZhongExtremal n) z =
      1 + ((n : ℂ) / 2) * (z ^ (n - 1) / (1 + ((n : ℂ) / (2 * ((n : ℂ) - 1))) * z ^ (n - 1))) := by
  have hd_fun : deriv (pengZhongExtremal n) =
      fun w : ℂ ↦ 1 + ((n : ℂ) / (2 * ((n : ℂ) - 1))) * w ^ (n - 1) :=
    funext fun w ↦ (hasDerivAt_pengZhongExtremal_eq n w).deriv
  have hn1_cast : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn1_ne : (n : ℂ) - 1 ≠ 0 := natCast_sub_one_ne_zero hn
  have hdd : HasDerivAt (deriv (pengZhongExtremal n)) (((n : ℂ) / 2) * z ^ (n - 2)) z := by
    rw [hd_fun]
    refine ((hasDerivAt_const z (1 : ℂ)).add
      ((hasDerivAt_pow (n - 1) z).const_mul ((n : ℂ) / (2 * ((n : ℂ) - 1))))).congr_deriv ?_
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub, hn1_cast]
    field_simp [hn1_ne]
    ring
  have hdf_ne : 1 + ((n : ℂ) / (2 * ((n : ℂ) - 1))) * z ^ (n - 1) ≠ 0 := by
    have hre := (isPengZhong_pengZhongExtremal hn).one_sub_norm_le_re_deriv hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [(hasDerivAt_pengZhongExtremal_eq n z).deriv] at hre
    intro h0
    rw [h0, zero_re] at hre
    linarith
  have hpow : z * z ^ (n - 2) = z ^ (n - 1) := by
    have h := mul_pow_sub_one (by omega : n - 1 ≠ 0) z
    rwa [show n - 1 - 1 = n - 2 by omega] at h
  rw [hdd.deriv, (hasDerivAt_pengZhongExtremal_eq n z).deriv]
  congr 1
  apply mul_right_cancel₀ hdf_ne
  rw [div_mul_cancel₀ _ hdf_ne, mul_assoc, div_mul_cancel₀ _ hdf_ne]
  linear_combination ((n : ℂ) / 2) * hpow

/-- Equivalence between positivity of the radial lower bound
$\phi(r) = 1 - \frac{n}{2} \frac{r^{n - 1}}{1 - \frac{n}{2(n - 1)} r^{n - 1}}$ on `(0, 1)` and
`r < extremalConvexityRadius n` for `2 ≤ n`. -/
theorem extremal_convexity_lower_bound_pos_iff {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    0 < 1 - ((n : ℝ) / 2) * (r ^ (n - 1) / (1 - ((n : ℝ) / (2 * ((n : ℝ) - 1))) * r ^ (n - 1))) ↔
      r < extremalConvexityRadius n := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hrpow_lt : r ^ (n - 1) < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  have hrpow_pos : 0 < r ^ (n - 1) := pow_pos hr0 (n - 1)
  have hcoeff_le : (n : ℝ) / (2 * ((n : ℝ) - 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hden_pos : 0 < 1 - ((n : ℝ) / (2 * ((n : ℝ) - 1))) * r ^ (n - 1) := by
    have hmul : ((n : ℝ) / (2 * ((n : ℝ) - 1))) * r ^ (n - 1) ≤ 1 * r ^ (n - 1) :=
      mul_le_mul_of_nonneg_right hcoeff_le hrpow_pos.le
    linarith
  have halg_iff :
      0 < 1 - ((n : ℝ) / 2) * (r ^ (n - 1) /
          (1 - ((n : ℝ) / (2 * ((n : ℝ) - 1))) * r ^ (n - 1))) ↔
        r ^ (n - 1) < 2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
    rw [sub_pos, ← mul_div_assoc, div_lt_one hden_pos]
    have hsum : ((n : ℝ) / 2 + (n : ℝ) / (2 * ((n : ℝ) - 1))) =
        (n : ℝ) ^ 2 / (2 * ((n : ℝ) - 1)) := by
      field_simp [hn1_pos.ne']
      ring
    constructor <;> intro h
    · have h1 : ((n : ℝ) ^ 2 / (2 * ((n : ℝ) - 1))) * r ^ (n - 1) < 1 := by
        rw [← hsum]
        linarith
      rw [lt_div_iff₀ (sq_pos_of_pos hn_pos)]
      have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * ((n : ℝ) - 1))).mp
        (by simpa [div_mul_eq_mul_div] using h1)
      linarith
    · have h1 : (n : ℝ) ^ 2 * r ^ (n - 1) < 2 * ((n : ℝ) - 1) := by
        have h' := (lt_div_iff₀ (sq_pos_of_pos hn_pos)).mp h
        linarith
      have h2 : ((n : ℝ) ^ 2 / (2 * ((n : ℝ) - 1))) * r ^ (n - 1) < 1 := by
        rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
        exact h1
      rw [← hsum] at h2
      linarith
  have hbase_pos : 0 < 2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by positivity
  have hr0_pos : 0 < extremalConvexityRadius n := by
    rw [extremalConvexityRadius_def]
    exact Real.rpow_pos_of_pos hbase_pos _
  have hr_rpow : r ^ (n - 1) = r ^ ((n : ℝ) - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hr0_rpow : 2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 =
      (extremalConvexityRadius n) ^ ((n : ℝ) - 1) := by
    rw [extremalConvexityRadius_def, ← Real.rpow_mul hbase_pos.le,
      one_div_mul_cancel hn1_pos.ne', Real.rpow_one]
  rw [halg_iff, hr_rpow, hr0_rpow]
  exact Real.rpow_lt_rpow_iff hr0.le hr0_pos.le hn1_pos

private lemma extremalConvexityRadius_lt_one {n : ℕ} (hn : 2 ≤ n) :
    extremalConvexityRadius n < 1 := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hbase_pos : 0 < 2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by positivity
  have hbase_lt : 2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos hn_pos)]
    nlinarith
  rw [extremalConvexityRadius_def]
  exact Real.rpow_lt_one hbase_pos.le hbase_lt (one_div_pos.mpr hn1_pos)

/-- For every `2 ≤ n` and `z : ℂ` with `‖z‖ < extremalConvexityRadius n`,
`0 < (1 + z * (pengZhongExtremal n)''(z) / (pengZhongExtremal n)'(z)).re`. -/
theorem re_one_add_mul_deriv_div_pengZhongExtremal_pos {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : ‖z‖ < extremalConvexityRadius n) :
    0 < (1 + z * deriv (deriv (pengZhongExtremal n)) z / deriv (pengZhongExtremal n) z).re := by
  have hr0_lt_one := extremalConvexityRadius_lt_one hn
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (hz.trans hr0_lt_one)
  by_cases hz0 : z = 0
  · subst hz0
    simp
  · set r : ℝ := ‖z‖
    have hr0 : 0 < r := norm_pos_iff.mpr hz0
    have hr1 : r < 1 := hz.trans hr0_lt_one
    have hphi_pos := (extremal_convexity_lower_bound_pos_iff hn hr0 hr1).mpr hz
    rw [one_add_mul_deriv_div_pengZhongExtremal hn hz_ball]
    set w : ℂ := ((n : ℂ) / 2) * (z ^ (n - 1) / (1 + ((n : ℂ) / (2 * ((n : ℂ) - 1))) * z ^ (n - 1)))
    have hre_ge : 1 - ‖w‖ ≤ (1 + w).re := by
      have hle : (-w).re ≤ ‖-w‖ := re_le_norm (-w)
      rw [neg_re, norm_neg] at hle
      simp only [add_re, one_re]
      linarith
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
    have hc_norm : ‖(n : ℂ) / (2 * ((n : ℂ) - 1))‖ = (n : ℝ) / (2 * ((n : ℝ) - 1)) := by
      have hcast : ((n : ℂ) / (2 * ((n : ℂ) - 1))) =
          (((n : ℝ) / (2 * ((n : ℝ) - 1)) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, norm_real, Real.norm_of_nonneg (by positivity)]
    have hcoeff_le : (n : ℝ) / (2 * ((n : ℝ) - 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hrpow_lt : r ^ (n - 1) < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
    have hden_lb_pos : 0 < 1 - ((n : ℝ) / (2 * ((n : ℝ) - 1))) * r ^ (n - 1) := by
      have hmul : ((n : ℝ) / (2 * ((n : ℝ) - 1))) * r ^ (n - 1) ≤ 1 * r ^ (n - 1) :=
        mul_le_mul_of_nonneg_right hcoeff_le (pow_nonneg hr0.le _)
      linarith
    have hden_ge : 1 - ((n : ℝ) / (2 * ((n : ℝ) - 1))) * r ^ (n - 1) ≤
        ‖1 + ((n : ℂ) / (2 * ((n : ℂ) - 1))) * z ^ (n - 1)‖ := by
      have htri : 1 ≤ ‖1 + ((n : ℂ) / (2 * ((n : ℂ) - 1))) * z ^ (n - 1)‖ +
          ‖((n : ℂ) / (2 * ((n : ℂ) - 1))) * z ^ (n - 1)‖ := by
        calc (1 : ℝ)
            = ‖(1 : ℂ)‖ := norm_one.symm
          _ = ‖(1 + ((n : ℂ) / (2 * ((n : ℂ) - 1))) * z ^ (n - 1)) -
                ((n : ℂ) / (2 * ((n : ℂ) - 1))) * z ^ (n - 1)‖ := by ring_nf
          _ ≤ _ := norm_sub_le _ _
      rw [norm_mul, hc_norm, norm_pow] at htri
      linarith
    have hw_le : ‖w‖ ≤ ((n : ℝ) / 2) *
        (r ^ (n - 1) / (1 - ((n : ℝ) / (2 * ((n : ℝ) - 1))) * r ^ (n - 1))) := by
      dsimp only [w]
      rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_ofNat, norm_div, norm_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div_of_nonneg_left (pow_nonneg hr0.le _) hden_lb_pos hden_ge
    linarith

/-- **Sharpness of the Peng–Zhong convexity radius `1 / 2`.** For every `1 / 2 < r ≤ 1`, the image
`pengZhongExtremal 2 '' Metric.ball 0 r` is not convex over `ℝ`. -/
theorem not_convex_image_pengZhongExtremal_two_of_half_lt {r : ℝ} (hr : 1 / 2 < r)
    (hr1 : r ≤ 1) : ¬ Convex ℝ (pengZhongExtremal 2 '' Metric.ball 0 r) := by
  intro hconv
  have hr0 : 0 < r := by linarith
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
  have hn : 2 ≤ 2 := le_rfl
  have hfS : IsSchlicht (pengZhongExtremal 2) := isSchlicht_pengZhongExtremal hn
  have hf_diff := hfS.isNormalizedAnalytic.differentiableOn
  let g : ℂ → ℂ := fun z ↦ (r : ℂ)⁻¹ * pengZhongExtremal 2 ((r : ℂ) * z)
  have hgS : IsSchlicht g := by
    refine isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr
      ⟨isNormalizedAnalytic_rescale hfS.isNormalizedAnalytic hr0 hr1,
        fun z₁ hz₁ z₂ hz₂ hgeq ↦ ?_⟩
    have hfeq : pengZhongExtremal 2 ((r : ℂ) * z₁) = pengZhongExtremal 2 ((r : ℂ) * z₂) :=
      mul_left_cancel₀ (inv_ne_zero hr_ne) hgeq
    exact mul_left_cancel₀ hr_ne
      (hfS.injOn (mapsTo_ofReal_mul_ball hr0.le hr1 hz₁)
        (mapsTo_ofReal_mul_ball hr0.le hr1 hz₂) hfeq)
  have hg_img : g '' Metric.ball 0 1 =
      (fun w : ℂ ↦ r⁻¹ • w) '' (pengZhongExtremal 2 '' Metric.ball 0 r) := by
    rw [image_ball_eq_smul_image_rescale (pengZhongExtremal 2) hr0, Set.image_image]
    ext y; dsimp only [g]
    simp only [mem_image, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul, exists_eq_right]
  have hg_conv : Convex ℝ (g '' Metric.ball 0 1) := by
    rw [hg_img]; exact hconv.linear_image (LinearMap.lsmul ℝ ℂ r⁻¹)
  have hgC : IsConvexAnalytic g :=
    isConvexAnalytic_iff_isSchlicht_convex_image_ball.mpr ⟨hgS, hg_conv⟩
  set z₀ : ℂ := -1 / (2 * (r : ℂ))
  have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    dsimp only [z₀]
    rw [mem_ball_zero_iff, norm_div, norm_neg, norm_one, norm_mul, Complex.norm_ofNat,
      norm_real, Real.norm_of_nonneg hr0.le, div_lt_one (by linarith)]
    linarith
  have hpos := hgC.re_one_add_mul_deriv_div_pos hz₀
  have hrz₀ : (r : ℂ) * z₀ = (-1 / 2 : ℂ) := by dsimp only [z₀]; field_simp [hr_ne]
  have hrz₀_ball : (-1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  rw [(hasDerivAt_rescale hf_diff hr0 hr1 hz₀).deriv, deriv_deriv_rescale hf_diff hr0 hr1 hz₀,
    show z₀ * ((r : ℂ) * deriv (deriv (pengZhongExtremal 2)) ((r : ℂ) * z₀)) =
      ((r : ℂ) * z₀) * deriv (deriv (pengZhongExtremal 2)) ((r : ℂ) * z₀) by ring,
    hrz₀, one_add_mul_deriv_div_pengZhongExtremal hn hrz₀_ball] at hpos
  norm_num at hpos

end ConvexityRadius

/-! ### Starlikeness and close-to-convexity of $\Omega$ -/

section StarlikeAndCloseToConvex

/-- Sharp real-part lower bound on the logarithmic derivative for `IsPengZhong`: for every
`f` in `IsPengZhong` and nonzero `z ∈ Metric.ball (0 : ℂ) 1`,
`1 - ‖z‖ / (2 - ‖z‖) ≤ (z * deriv f z / f z).re`. -/
theorem IsPengZhong.one_sub_div_two_sub_le_re_mul_deriv_div {f : ℂ → ℂ} (hf : IsPengZhong f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    1 - ‖z‖ / (2 - ‖z‖) ≤ (z * deriv f z / f z).re := by
  have hfz_ne : f z ≠ 0 := hf.ne_zero_of_ne_zero hz hz0
  have hsplit : z * deriv f z / f z = 1 + (z * deriv f z - f z) / f z := by
    field_simp [hfz_ne]
    ring
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h2z_pos : 0 < 2 - ‖z‖ := by linarith
  have hfz_lower : ‖z‖ * ((2 - ‖z‖) / 2) ≤ ‖f z‖ := by
    rw [hf.isNormalizedAnalytic.eq_mul_dslope z, norm_mul]
    exact mul_le_mul_of_nonneg_left (hf.two_sub_norm_div_two_le_norm_dslope hz) hz_pos.le
  have hquot_le : ‖(z * deriv f z - f z) / f z‖ ≤ ‖z‖ / (2 - ‖z‖) := by
    rw [norm_div]
    calc ‖z * deriv f z - f z‖ / ‖f z‖
        ≤ ((1 / 2) * ‖z‖ ^ 2) / (‖z‖ * ((2 - ‖z‖) / 2)) :=
          div_le_div₀ (by positivity) (hf.norm_mul_deriv_sub_le_half_norm_sq hz)
            (by positivity) hfz_lower
      _ = ‖z‖ / (2 - ‖z‖) := by
          field_simp [hz_pos.ne', h2z_pos.ne']
  have hre_ge : 1 - ‖(z * deriv f z - f z) / f z‖ ≤ (1 + (z * deriv f z - f z) / f z).re := by
    have hle : (-((z * deriv f z - f z) / f z)).re ≤ ‖-((z * deriv f z - f z) / f z)‖ :=
      re_le_norm _
    rw [neg_re, norm_neg] at hle
    simp only [add_re, one_re]
    linarith
  rw [hsplit]
  linarith

/-- Every function in the Peng–Zhong class `IsPengZhong` belongs to the starlike univalent
class `Complex.IsStarlikeUnivalent` ($\Omega \subseteq \mathcal{S}^*$). -/
theorem IsPengZhong.isStarlikeUnivalent {f : ℂ → ℂ} (hf : IsPengZhong f) :
    IsStarlikeUnivalent f := by
  rw [isStarlikeUnivalent_iff_re_mul_deriv_div_pos]
  refine ⟨hf.isNormalizedAnalytic, fun z hz hz0 ↦ ⟨hf.ne_zero_of_ne_zero hz hz0, ?_⟩⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h2z_pos : 0 < 2 - ‖z‖ := by linarith
  have hlb_pos : 0 < 1 - ‖z‖ / (2 - ‖z‖) := by
    rw [sub_pos, div_lt_one h2z_pos]
    linarith
  exact hlb_pos.trans_le (hf.one_sub_div_two_sub_le_re_mul_deriv_div hz hz0)

/-- Every function in the Peng–Zhong class `IsPengZhong` belongs to the close-to-convex
univalent class `Complex.IsCloseToConvexAnalytic` ($\Omega \subseteq \mathcal{K}_0$). -/
theorem IsPengZhong.isCloseToConvexAnalytic {f : ℂ → ℂ} (hf : IsPengZhong f) :
    IsCloseToConvexAnalytic f :=
  IsNoshiroWarschawski.isCloseToConvexAnalytic hf.isNoshiroWarschawski

end StarlikeAndCloseToConvex

end Papers.arxiv_1901_02408
