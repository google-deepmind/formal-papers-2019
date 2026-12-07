module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hesam Mahzoon and Rahim Kargar,
"Further results for a subclass of univalent functions related with differential equation",
arXiv:1901.02408 (v2), https://arxiv.org/abs/1901.02408. Original paper copyright (c) 2019
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Prestarlike.Basic

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.SlitPlane

/-!
# The Peng–Zhong Univalent Class $\Omega$, Analytic Estimates, and Extremal Examples

This module formalizes under standard Lean axioms the core definitions, fundamental analytic
estimates, bounded integral representation, and concrete example functions for the Peng–Zhong
subclass $\Omega$ of normalized analytic functions on the open unit disc `Metric.ball (0 : ℂ) 1`
studied in Hesam Mahzoon and Rahim Kargar, *Further results for a subclass of univalent functions
related with differential equation* (`arXiv:1901.02408v2`). All declarations in this module live
in `namespace Papers.arxiv_1901_02408`.

A normalized holomorphic function $f \in \mathcal{A}$ (`Complex.IsNormalizedAnalytic`) belongs to
the Peng–Zhong class $\Omega$ (`IsPengZhong`) when $|z f'(z) - f(z)| < 1 / 2$ for every
$z \in B(0, 1)$. Iterating the Schwarz lemma on $z \mapsto z f'(z) - f(z) = z^2 (f(z)/z)'$ shows
that $|(f(z)/z)'| \le 1 / 2$ throughout $B(0, 1)$, yielding sharp distortion, non-vanishing,
Noshiro–Warschawski univalence, and the bounded holomorphic integral representation
$$f(z) = z + \frac{1}{2} z^2 \int_0^1 \varphi(t z)\, \mathrm{d}t, \qquad |\varphi(z)| \le 1.$$

## Main declarations

- **Peng–Zhong class $\Omega$**: `IsPengZhong`, `isPengZhong_def`, `isPengZhong_iff`,
  `IsPengZhong.isNormalizedAnalytic`, `IsPengZhong.norm_mul_deriv_sub_lt`, `IsPengZhong.congr`,
  `isPengZhong_id`, `not_isPengZhong_const`, `exists_isPengZhong`, `exists_not_isPengZhong`.
- **Quotient-derivative identities and Schwarz–MVT distortion bounds**:
  `mul_sq_deriv_dslope_eq`, `mul_sq_deriv_div_eq`, `IsPengZhong.norm_deriv_dslope_le_half`,
  `IsPengZhong.norm_mul_deriv_sub_le_half_norm_sq`, `IsPengZhong.norm_dslope_sub_one_le_half_norm`,
  `IsPengZhong.two_sub_norm_div_two_le_norm_dslope`, `IsPengZhong.dslope_ne_zero`,
  `IsPengZhong.ne_zero_of_ne_zero`, `IsPengZhong.norm_deriv_sub_one_le_norm`,
  `IsPengZhong.one_sub_norm_le_re_deriv`, `IsPengZhong.isNoshiroWarschawski`,
  `IsPengZhong.isSchlicht`.
- **Bounded integral representation and normalization counterexample**:
  `isPengZhong_iff_exists_bounded_integral_repr`,
  `not_exists_isNormalizedAnalytic_integral_repr_pengZhongExtremal_two`.
- **Concrete extremal, counterexample, and polynomial functions**:
  `pengZhongExtremal`, `isNormalizedAnalytic_pengZhongExtremal`,
  `mul_deriv_sub_pengZhongExtremal`, `isPengZhong_pengZhongExtremal`,
  `taylorCoeffZero_pengZhongExtremal_self`, `classUCounterexample`,
  `one_add_half_add_half_cube_ne_zero`, `isNormalizedAnalytic_classUCounterexample`,
  `omegaNotClassUWitness`, `isNormalizedAnalytic_omegaNotClassUWitness`,
  `mul_deriv_sub_omegaNotClassUWitness`, `isPengZhong_omegaNotClassUWitness`,
  `quadMonomial`, `isNormalizedAnalytic_quadMonomial`, `quadCubicPoly`,
  `isNormalizedAnalytic_quadCubicPoly`, `ellPoly`, `ellPoly_eq_quadCubicPoly`,
  `isNormalizedAnalytic_ellPoly`, `phiOnePoly`.

## Source correspondence

In `HM-RK.tex` (`arXiv:1901.02408v2`):

- Section 1 (`lines 87–91`, definition of $\Omega$): `IsPengZhong`, `isPengZhong_def`,
  `isPengZhong_iff`, `IsPengZhong.isNormalizedAnalytic`, `IsPengZhong.norm_mul_deriv_sub_lt`,
  `IsPengZhong.congr`, `isPengZhong_id`, `not_isPengZhong_const`, `exists_isPengZhong`,
  `exists_not_isPengZhong`.
- Section 2, Example 2.1 (Eq. (2.1), `lines 124–134`): `pengZhongExtremal`,
  `pengZhongExtremal_def`, `pengZhongExtremal_apply`, `isNormalizedAnalytic_pengZhongExtremal`,
  `mul_deriv_sub_pengZhongExtremal`, `isPengZhong_pengZhongExtremal`,
  `taylorCoeffZero_pengZhongExtremal_self`.
- Section 2, Example 2.2 (`lines 136–169`): `classUCounterexample`, `classUCounterexample_def`,
  `classUCounterexample_apply`, `one_add_half_add_half_cube_ne_zero`,
  `isNormalizedAnalytic_classUCounterexample`, `omegaNotClassUWitness`,
  `omegaNotClassUWitness_def`, `omegaNotClassUWitness_apply`,
  `isNormalizedAnalytic_omegaNotClassUWitness`, `mul_deriv_sub_omegaNotClassUWitness`,
  `isPengZhong_omegaNotClassUWitness`.
- Section 3 (Eq. (3.1), `lines 205–244`): `IsPengZhong.norm_deriv_dslope_le_half`,
  `IsPengZhong.norm_mul_deriv_sub_le_half_norm_sq`, `IsPengZhong.norm_dslope_sub_one_le_half_norm`,
  `IsPengZhong.two_sub_norm_div_two_le_norm_dslope`, `IsPengZhong.dslope_ne_zero`,
  `IsPengZhong.ne_zero_of_ne_zero`, `IsPengZhong.norm_deriv_sub_one_le_norm`,
  `IsPengZhong.one_sub_norm_le_re_deriv`, `IsPengZhong.isNoshiroWarschawski`,
  `IsPengZhong.isSchlicht`, `isPengZhong_iff_exists_bounded_integral_repr`,
  `not_exists_isNormalizedAnalytic_integral_repr_pengZhongExtremal_two`.
- Section 4 (Eq. (4.2), `lines 248–284`): `mul_sq_deriv_dslope_eq`, `mul_sq_deriv_div_eq`,
  `quadMonomial`, `quadMonomial_def`, `quadMonomial_apply`, `isNormalizedAnalytic_quadMonomial`,
  `quadCubicPoly`, `quadCubicPoly_def`, `quadCubicPoly_apply`,
  `isNormalizedAnalytic_quadCubicPoly`, `ellPoly`, `ellPoly_def`, `ellPoly_apply`,
  `ellPoly_eq_quadCubicPoly`, `isNormalizedAnalytic_ellPoly`.
- Section 5 (`line 370`): `phiOnePoly`, `phiOnePoly_def`, `phiOnePoly_apply`.

## Formalization Notes

Two localized statement discrepancies in `arXiv:1901.02408v2` touch declarations in this module
(documented in detail in `README.md` under `## Formalization Notes`):

1. **Integral representation kernel class (Eq. (3.1), line 214)**: The proof of Lemma 3.1
   states $\varphi \in \mathcal{A}$ alongside $|\varphi(z)| \le 1$ in
   $f(z) = z + \frac{1}{2} z \int_0^z \varphi(\zeta)\, \mathrm{d}\zeta$. Requiring
   $\varphi \in \mathcal{A}$ ($\varphi(0) = 0$, $\varphi'(0) = 1$) excludes functions in $\Omega$
   with $a_2 \ne 0$, such as $\widetilde{f}_2(z) = z + z^2 / 2$
   (`not_exists_isNormalizedAnalytic_integral_repr_pengZhongExtremal_two`). Replacing
   $\varphi \in \mathcal{A}$ by $\varphi$ holomorphic on $B(0, 1)$ with $|\varphi(z)| \le 1$ (as in
   Peng–Zhong 2017, Eq. (3.4)) gives the exact equivalence
   `isPengZhong_iff_exists_bounded_integral_repr`.
2. **Prose remark before Example 2.2 (`line 136`)**: Line 136 writes that Example 2.2 shows
   $\Omega \subset \mathcal{U}$ and $\mathcal{U} \not\subset \Omega$, whereas Example 2.2 only
   verifies $\widetilde{f}_2, \widetilde{f}_3 \in \Omega \cap \mathcal{U}$ and constructs
   $f_1 \in \mathcal{U} \setminus \Omega$. In fact $\Omega \not\subset \mathcal{U}$: this module
   constructs `omegaNotClassUWitness` and proves that it belongs to $\Omega$
   (`isPengZhong_omegaNotClassUWitness`), providing the witness used downstream to refute
   $\Omega \subseteq \mathcal{U}$.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Papers.arxiv_1901_02408

/-! ### The Peng–Zhong class $\Omega$ -/

section PengZhongClass

/-- The Peng–Zhong class $\Omega$ on `Metric.ball (0 : ℂ) 1`: normalized analytic functions
$f \in \mathcal{A}$ satisfying $|z f'(z) - f(z)| < 1 / 2$ for every $z \in B(0, 1)$. -/
def IsPengZhong (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z * deriv f z - f z‖ < 1 / 2

/-- Definitional formula for `IsPengZhong`. -/
theorem isPengZhong_def (f : ℂ → ℂ) :
    IsPengZhong f ↔
      IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z * deriv f z - f z‖ < 1 / 2 := by
  rfl

/-- Definitional characterization of `IsPengZhong`. -/
@[simp, grind =]
theorem isPengZhong_iff {f : ℂ → ℂ} :
    IsPengZhong f ↔
      IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z * deriv f z - f z‖ < 1 / 2 := by
  rfl

/-- Every function in `IsPengZhong` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsPengZhong.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsPengZhong f) :
    IsNormalizedAnalytic f :=
  hf.1

/-- Every function `f` in `IsPengZhong` satisfies `‖z * deriv f z - f z‖ < 1 / 2` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsPengZhong.norm_mul_deriv_sub_lt {f : ℂ → ℂ} (hf : IsPengZhong f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖z * deriv f z - f z‖ < 1 / 2 :=
  hf.2 z hz

/-- Membership in `IsPengZhong` is preserved under pointwise agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsPengZhong.congr {f₁ f₂ : ℂ → ℂ} (hf : IsPengZhong f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsPengZhong f₂ := by
  refine ⟨hf.isNormalizedAnalytic.congr heq, fun z hz ↦ ?_⟩
  have hderiv : deriv f₁ z = deriv f₂ z :=
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  rw [← hderiv, ← heq hz]
  exact hf.norm_mul_deriv_sub_lt hz

/-- The identity map belongs to `IsPengZhong`. -/
theorem isPengZhong_id : IsPengZhong id := by
  refine ⟨isNormalizedAnalytic_id, fun z _ ↦ ?_⟩
  rw [deriv_id, mul_one, id_eq, sub_self, norm_zero]
  norm_num

/-- No constant function belongs to `IsPengZhong`. -/
theorem not_isPengZhong_const (c : ℂ) : ¬ IsPengZhong (fun _ ↦ c) := fun hf ↦
  not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

/-- Positive non-vacuity witness for `IsPengZhong`. -/
theorem exists_isPengZhong : ∃ f : ℂ → ℂ, IsPengZhong f :=
  ⟨id, isPengZhong_id⟩

/-- Negative non-tautology witness for `IsPengZhong`. -/
theorem exists_not_isPengZhong : ∃ f : ℂ → ℂ, ¬ IsPengZhong f :=
  ⟨fun _ ↦ 0, not_isPengZhong_const 0⟩

end PengZhongClass

/-! ### Fundamental analytic estimates and integral representation for $\Omega$ -/

section AnalyticEstimates

private lemma deriv_eq_dslope_add_mul_deriv_dslope {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv f z = dslope f 0 z + z * deriv (dslope f 0) z := by
  have hd : HasDerivAt (dslope f 0) (deriv (dslope f 0) z) z :=
    (hf.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hprod : HasDerivAt (fun w ↦ w * dslope f 0 w)
      (1 * dslope f 0 z + z * deriv (dslope f 0) z) z :=
    (hasDerivAt_id z).fun_mul hd
  rw [show (fun w ↦ w * dslope f 0 w) = f from funext fun w ↦ (hf.eq_mul_dslope w).symm,
    one_mul] at hprod
  exact hprod.deriv

/-- Difference-quotient derivative identity on `Metric.ball (0 : ℂ) 1`: for every normalized
analytic function `f` and `z ∈ Metric.ball (0 : ℂ) 1`,
`z ^ 2 * deriv (dslope f 0) z = z * deriv f z - f z`. -/
theorem mul_sq_deriv_dslope_eq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z ^ 2 * deriv (dslope f 0) z = z * deriv f z - f z := by
  rw [deriv_eq_dslope_add_mul_deriv_dslope hf hz, hf.eq_mul_dslope z]
  ring

/-- Punctured quotient-derivative identity on `Metric.ball (0 : ℂ) 1 \ {0}`: for every normalized
analytic function `f` and nonzero `z ∈ Metric.ball (0 : ℂ) 1`,
`z ^ 2 * deriv (fun w ↦ f w / w) z = z * deriv f z - f z`. -/
theorem mul_sq_deriv_div_eq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    z ^ 2 * deriv (fun w ↦ f w / w) z = z * deriv f z - f z := by
  have hev : (fun w ↦ f w / w) =ᶠ[𝓝 z] dslope f 0 := by
    filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
    exact (hf.dslope_eq_div hw).symm
  rw [hev.deriv_eq, mul_sq_deriv_dslope_eq hf hz]

private lemma dslope_id_mul_zero {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (fun w ↦ w * ψ w) 0 z = ψ z := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same]
    have hd : HasDerivAt (fun w ↦ w * ψ w) (1 * ψ 0 + 0 * deriv ψ 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).fun_mul (hψ.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    simpa using hd.deriv
  · rw [dslope_of_ne _ hz0, slope_def_field]
    simp [mul_div_cancel_left₀ _ hz0]

/-- Iterated Schwarz bound on `Metric.ball (0 : ℂ) 1`: for every `f` in `IsPengZhong` and
every `z ∈ Metric.ball (0 : ℂ) 1`, `‖deriv (dslope f 0) z‖ ≤ 1 / 2`. -/
theorem IsPengZhong.norm_deriv_dslope_le_half {f : ℂ → ℂ} (hf : IsPengZhong f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖deriv (dslope f 0) z‖ ≤ 1 / 2 := by
  let h : ℂ → ℂ := deriv (dslope f 0)
  have hh : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn_dslope.deriv isOpen_ball
  let h₁ : ℂ → ℂ := fun w ↦ w * h w
  have hh₁ : DifferentiableOn ℂ h₁ (Metric.ball 0 1) := differentiableOn_id.mul hh
  let h₂ : ℂ → ℂ := fun w ↦ w * h₁ w
  have hh₂ : DifferentiableOn ℂ h₂ (Metric.ball 0 1) := differentiableOn_id.mul hh₁
  have hmaps₂ : Set.MapsTo h₂ (Metric.ball 0 1) (Metric.closedBall (h₂ 0) (1 / 2)) := by
    intro w hw
    simp only [h₂, h₁, h, zero_mul, mem_closedBall_zero_iff]
    have heq : w * (w * deriv (dslope f 0) w) = w * deriv f w - f w := by
      rw [← mul_assoc, ← sq, mul_sq_deriv_dslope_eq hf.isNormalizedAnalytic hw]
    rw [heq]
    exact (hf.norm_mul_deriv_sub_lt hw).le
  have hmaps₁ : Set.MapsTo h₁ (Metric.ball 0 1) (Metric.closedBall (h₁ 0) (1 / 2)) := by
    intro w hw
    simp only [h₁, zero_mul, mem_closedBall_zero_iff]
    have hle := norm_dslope_le_div_of_mapsTo_ball hh₂ hmaps₂ hw
    rwa [dslope_id_mul_zero hh₁ hw, div_one] at hle
  have hle := norm_dslope_le_div_of_mapsTo_ball hh₁ hmaps₁ hz
  rwa [dslope_id_mul_zero hh hz, div_one] at hle

/-- Quadratic Schwarz refinement on `Metric.ball (0 : ℂ) 1`: for every `f` in `IsPengZhong`
and `z ∈ Metric.ball (0 : ℂ) 1`, `‖z * deriv f z - f z‖ ≤ (1 / 2) * ‖z‖ ^ 2`. -/
theorem IsPengZhong.norm_mul_deriv_sub_le_half_norm_sq {f : ℂ → ℂ} (hf : IsPengZhong f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖z * deriv f z - f z‖ ≤ (1 / 2) * ‖z‖ ^ 2 := by
  rw [← mul_sq_deriv_dslope_eq hf.isNormalizedAnalytic hz, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hf.norm_deriv_dslope_le_half hz) (sq_nonneg ‖z‖)

/-- Difference-quotient distortion bound: for every `f` in `IsPengZhong` and
`z ∈ Metric.ball (0 : ℂ) 1`, `‖dslope f 0 z - 1‖ ≤ (1 / 2) * ‖z‖`. -/
theorem IsPengZhong.norm_dslope_sub_one_le_half_norm {f : ℂ → ℂ} (hf : IsPengZhong f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖dslope f 0 z - 1‖ ≤ (1 / 2) * ‖z‖ := by
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (fun w hw ↦ hf.isNormalizedAnalytic.differentiableOn_dslope.differentiableAt
      (isOpen_ball.mem_nhds hw))
    (fun w hw ↦ hf.norm_deriv_dslope_le_half hw) (convex_ball (0 : ℂ) 1)
    (mem_ball_self one_pos) hz
  simpa [dslope_same, hf.isNormalizedAnalytic.deriv_zero] using hmvt

/-- Lower modulus bound on `dslope f 0`: for every `f` in `IsPengZhong` and
`z ∈ Metric.ball (0 : ℂ) 1`, `(2 - ‖z‖) / 2 ≤ ‖dslope f 0 z‖`. -/
theorem IsPengZhong.two_sub_norm_div_two_le_norm_dslope {f : ℂ → ℂ} (hf : IsPengZhong f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : (2 - ‖z‖) / 2 ≤ ‖dslope f 0 z‖ := by
  have htri : 1 - ‖dslope f 0 z‖ ≤ ‖dslope f 0 z - 1‖ := by
    calc 1 - ‖dslope f 0 z‖
        = ‖(1 : ℂ)‖ - ‖dslope f 0 z‖ := by rw [norm_one]
      _ ≤ ‖(1 : ℂ) - dslope f 0 z‖ := norm_sub_norm_le 1 (dslope f 0 z)
      _ = ‖dslope f 0 z - 1‖ := norm_sub_rev 1 (dslope f 0 z)
  linarith [hf.norm_dslope_sub_one_le_half_norm hz]

/-- For every `f` in `IsPengZhong`, `dslope f 0` is nonvanishing on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsPengZhong.dslope_ne_zero {f : ℂ → ℂ} (hf : IsPengZhong f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := by
  apply norm_pos_iff.mp
  linarith [hf.two_sub_norm_div_two_le_norm_dslope hz, mem_ball_zero_iff.mp hz]

/-- Every function in `IsPengZhong` has no nonzero zeros in `Metric.ball (0 : ℂ) 1`. -/
theorem IsPengZhong.ne_zero_of_ne_zero {f : ℂ → ℂ} (hf : IsPengZhong f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) : f z ≠ 0 := by
  rw [hf.isNormalizedAnalytic.eq_mul_dslope z]
  exact mul_ne_zero hz0 (hf.dslope_ne_zero hz)

/-- Derivative distortion bound: for every `f` in `IsPengZhong` and
`z ∈ Metric.ball (0 : ℂ) 1`, `‖deriv f z - 1‖ ≤ ‖z‖`. -/
theorem IsPengZhong.norm_deriv_sub_one_le_norm {f : ℂ → ℂ} (hf : IsPengZhong f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖deriv f z - 1‖ ≤ ‖z‖ := by
  have hrew : deriv f z - 1 = (dslope f 0 z - 1) + z * deriv (dslope f 0) z := by
    rw [deriv_eq_dslope_add_mul_deriv_dslope hf.isNormalizedAnalytic hz]
    ring
  rw [hrew]
  calc ‖(dslope f 0 z - 1) + z * deriv (dslope f 0) z‖
      ≤ ‖dslope f 0 z - 1‖ + ‖z * deriv (dslope f 0) z‖ := norm_add_le _ _
    _ = ‖dslope f 0 z - 1‖ + ‖z‖ * ‖deriv (dslope f 0) z‖ := by rw [norm_mul]
    _ ≤ (1 / 2) * ‖z‖ + ‖z‖ * (1 / 2) :=
        add_le_add (hf.norm_dslope_sub_one_le_half_norm hz)
          (mul_le_mul_of_nonneg_left (hf.norm_deriv_dslope_le_half hz) (norm_nonneg z))
    _ = ‖z‖ := by ring

/-- Real-part lower bound on the derivative: for every `f` in `IsPengZhong` and
`z ∈ Metric.ball (0 : ℂ) 1`, `1 - ‖z‖ ≤ (deriv f z).re`. -/
theorem IsPengZhong.one_sub_norm_le_re_deriv {f : ℂ → ℂ} (hf : IsPengZhong f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - ‖z‖ ≤ (deriv f z).re := by
  have hre : 1 - (deriv f z).re ≤ ‖deriv f z - 1‖ := by
    calc 1 - (deriv f z).re
        = (1 - deriv f z).re := by simp
      _ ≤ ‖1 - deriv f z‖ := re_le_norm (1 - deriv f z)
      _ = ‖deriv f z - 1‖ := norm_sub_rev 1 (deriv f z)
  linarith [hf.norm_deriv_sub_one_le_norm hz]

/-- Every function in `IsPengZhong` belongs to the Noshiro–Warschawski class
`Complex.IsNoshiroWarschawski`. -/
theorem IsPengZhong.isNoshiroWarschawski {f : ℂ → ℂ} (hf : IsPengZhong f) :
    IsNoshiroWarschawski f :=
  isNoshiroWarschawski_iff_deriv_re_pos.mpr
    ⟨hf.isNormalizedAnalytic, fun z hz ↦ by
      linarith [hf.one_sub_norm_le_re_deriv hz, mem_ball_zero_iff.mp hz]⟩

/-- Every function in `IsPengZhong` is normalized univalent (`Complex.IsSchlicht`). -/
theorem IsPengZhong.isSchlicht {f : ℂ → ℂ} (hf : IsPengZhong f) : IsSchlicht f :=
  hf.isNoshiroWarschawski.isSchlicht

private lemma ofReal_mul_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)

private lemma sub_eq_mul_integral_of_hasDerivAt_ball {P φ : ℂ → ℂ}
    (hφ : ContinuousOn φ (Metric.ball 0 1))
    (hP : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt P (φ w) w)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    P z - P 0 = z * ∫ t in (0 : ℝ)..1, φ ((t : ℂ) * z) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ P ((s : ℂ) * z)) (z * φ ((t : ℂ) * z)) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const z
    exact ((hP _ (ofReal_mul_mem_ball hz ht)).scomp t hlin).congr_deriv (by simp [smul_eq_mul])
  have hint_φ : IntervalIntegrable (fun t : ℝ ↦ φ ((t : ℂ) * z)) volume 0 1 :=
    (hφ.comp (continuous_ofReal.mul continuous_const).continuousOn
      fun _ ht ↦ ofReal_mul_mem_ball hz ht).intervalIntegrable_of_Icc zero_le_one
  have hint : IntervalIntegrable (fun t : ℝ ↦ z * φ ((t : ℂ) * z)) volume 0 1 :=
    hint_φ.const_mul z
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul,
    intervalIntegral.integral_const_mul] at hftc
  exact hftc.symm

/-- **Peng–Zhong bounded integral representation.** A function `f : ℂ → ℂ` belongs to
`IsPengZhong` if and only if `f` is complex differentiable on `Metric.ball (0 : ℂ) 1` and
there exists a holomorphic function `φ` on `Metric.ball (0 : ℂ) 1` bounded in norm by `1` such that
`f z = z + (1 / 2) * z ^ 2 * ∫ t in (0 : ℝ)..1, φ (t * z)` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem isPengZhong_iff_exists_bounded_integral_repr {f : ℂ → ℂ} :
    IsPengZhong f ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ ≤ 1) ∧
          ∀ z ∈ Metric.ball (0 : ℂ) 1,
            f z = z + (1 / 2 : ℂ) * z ^ 2 * ∫ t in (0 : ℝ)..1, φ ((t : ℂ) * z) := by
  constructor
  · intro hf
    refine ⟨hf.isNormalizedAnalytic.differentiableOn, fun z ↦ 2 * deriv (dslope f 0) z,
      (differentiableOn_const 2).mul
        (hf.isNormalizedAnalytic.differentiableOn_dslope.deriv isOpen_ball),
      fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [norm_mul, Complex.norm_ofNat]
      linarith [hf.norm_deriv_dslope_le_half hz]
    · have hftc := sub_eq_mul_integral_of_hasDerivAt_ball
        (hf.isNormalizedAnalytic.differentiableOn_dslope.deriv isOpen_ball).continuousOn
        (fun w hw ↦ (hf.isNormalizedAnalytic.differentiableOn_dslope.differentiableAt
          (isOpen_ball.mem_nhds hw)).hasDerivAt) hz
      rw [hf.isNormalizedAnalytic.dslope_zero] at hftc
      have hmul : ∫ t in (0 : ℝ)..1, (2 : ℂ) * deriv (dslope f 0) ((t : ℂ) * z) =
          2 * ∫ t in (0 : ℝ)..1, deriv (dslope f 0) ((t : ℂ) * z) :=
        intervalIntegral.integral_const_mul 2 _
      rw [hmul, show (1 / 2 : ℂ) * z ^ 2 *
          (2 * ∫ t in (0 : ℝ)..1, deriv (dslope f 0) ((t : ℂ) * z)) =
          z * (z * ∫ t in (0 : ℝ)..1, deriv (dslope f 0) ((t : ℂ) * z)) by ring,
        ← hftc, hf.isNormalizedAnalytic.eq_mul_dslope z]
      ring
  · rintro ⟨hf_diff, φ, hφ_diff, hφ_le, hrep⟩
    obtain ⟨P, hP0, hP⟩ := hφ_diff.isExactOn_ball.with_val_at 0 0
    have heq_P : Set.EqOn f (fun z ↦ z + (1 / 2 : ℂ) * z * P z) (Metric.ball 0 1) := fun z hz ↦ by
      have hPz := sub_eq_mul_integral_of_hasDerivAt_ball hφ_diff.continuousOn hP hz
      rw [hP0, sub_zero] at hPz
      rw [hrep z hz, show (1 / 2 : ℂ) * z ^ 2 * ∫ t in (0 : ℝ)..1, φ ((t : ℂ) * z) =
        (1 / 2 : ℂ) * z * (z * ∫ t in (0 : ℝ)..1, φ ((t : ℂ) * z)) by ring, ← hPz]
    have hderiv_f : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        deriv f z = 1 + (1 / 2 : ℂ) * P z + (1 / 2 : ℂ) * z * φ z := fun z hz ↦ by
      have hd_g : HasDerivAt (fun w ↦ w + (1 / 2 : ℂ) * w * P w)
          (1 + (((1 / 2 : ℂ) * 1) * P z + ((1 / 2 : ℂ) * z) * φ z)) z :=
        (hasDerivAt_id z).add (((hasDerivAt_id z).const_mul (1 / 2 : ℂ)).fun_mul (hP z hz))
      rw [(heq_P.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq, hd_g.deriv]
      ring
    refine ⟨isNormalizedAnalytic_iff.mpr ⟨hf_diff, ?_, ?_⟩, fun z hz ↦ ?_⟩
    · rw [heq_P (mem_ball_self one_pos)]
      dsimp only
      ring
    · rw [hderiv_f 0 (mem_ball_self one_pos), hP0]
      ring
    · have hsub : z * deriv f z - f z = (1 / 2 : ℂ) * z ^ 2 * φ z := by
        rw [hderiv_f z hz, heq_P hz]
        dsimp only
        ring
      rw [hsub, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_ofNat, norm_pow]
      have hsq_lt : ‖z‖ ^ 2 < 1 := by
        simpa using pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide : 2 ≠ 0)
      have hφ_z : ‖φ z‖ ≤ 1 := hφ_le z hz
      have hprod_le : ‖z‖ ^ 2 * ‖φ z‖ ≤ ‖z‖ ^ 2 :=
        mul_le_of_le_one_right (sq_nonneg ‖z‖) hφ_z
      linarith

end AnalyticEstimates

/-! ### Concrete extremal, counterexample, and polynomial functions -/

section ConcreteExamples

/-- The Peng–Zhong degree-`n` extremal polynomial
$\widetilde{f}_n(z) = z + \frac{1}{2 (n - 1)} z^n$. -/
noncomputable def pengZhongExtremal (n : ℕ) (z : ℂ) : ℂ :=
  z + (1 / (2 * ((n : ℂ) - 1))) * z ^ n

/-- Definitional formula for `pengZhongExtremal n` as a function `ℂ → ℂ`. -/
theorem pengZhongExtremal_def (n : ℕ) :
    pengZhongExtremal n = fun z : ℂ ↦ z + (1 / (2 * ((n : ℂ) - 1))) * z ^ n := by
  rfl

/-- Pointwise evaluation formula for `pengZhongExtremal`. -/
@[simp, grind =]
theorem pengZhongExtremal_apply (n : ℕ) (z : ℂ) :
    pengZhongExtremal n z = z + (1 / (2 * ((n : ℂ) - 1))) * z ^ n := by
  rfl

private lemma hasDerivAt_pengZhongExtremal (n : ℕ) (z : ℂ) :
    HasDerivAt (pengZhongExtremal n)
      (1 + (1 / (2 * ((n : ℂ) - 1))) * ((n : ℂ) * z ^ (n - 1))) z := by
  rw [pengZhongExtremal_def]
  exact (hasDerivAt_id' z).add ((hasDerivAt_pow n z).const_mul _)

/-- For every `2 ≤ n`, `pengZhongExtremal n` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_pengZhongExtremal {n : ℕ} (hn : 2 ≤ n) :
    IsNormalizedAnalytic (pengZhongExtremal n) := by
  refine isNormalizedAnalytic_iff.mpr
    ⟨fun z _ ↦ (hasDerivAt_pengZhongExtremal n z).differentiableAt.differentiableWithinAt,
      ?_, ?_⟩
  · rw [pengZhongExtremal_apply, zero_pow (by omega), mul_zero, add_zero]
  · rw [(hasDerivAt_pengZhongExtremal n 0).deriv, zero_pow (by omega), mul_zero, mul_zero, add_zero]

/-- Exact differential expression `z * (pengZhongExtremal n)'(z) - pengZhongExtremal n z = z^n / 2`
for `2 ≤ n`. -/
theorem mul_deriv_sub_pengZhongExtremal {n : ℕ} (hn : 2 ≤ n) (z : ℂ) :
    z * deriv (pengZhongExtremal n) z - pengZhongExtremal n z = (1 / 2 : ℂ) * z ^ n := by
  have hn1_ne : (n : ℂ) - 1 ≠ 0 := by
    intro h0
    have hre := congrArg re h0
    simp only [sub_re, natCast_re, one_re, zero_re] at hre
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow : z * z ^ (n - 1) = z ^ n := mul_pow_sub_one (by omega : n ≠ 0) z
  rw [(hasDerivAt_pengZhongExtremal n z).deriv, pengZhongExtremal_apply]
  calc z * (1 + 1 / (2 * ((n : ℂ) - 1)) * ((n : ℂ) * z ^ (n - 1))) -
        (z + 1 / (2 * ((n : ℂ) - 1)) * z ^ n)
      = 1 / (2 * ((n : ℂ) - 1)) * ((n : ℂ) * (z * z ^ (n - 1)) - z ^ n) := by ring
    _ = 1 / (2 * ((n : ℂ) - 1)) * (((n : ℂ) - 1) * z ^ n) := by rw [hpow]; ring
    _ = (1 / 2 : ℂ) * z ^ n := by field_simp [hn1_ne]

/-- For every `2 ≤ n`, `pengZhongExtremal n` belongs to the Peng–Zhong class
`IsPengZhong`. -/
theorem isPengZhong_pengZhongExtremal {n : ℕ} (hn : 2 ≤ n) :
    IsPengZhong (pengZhongExtremal n) := by
  refine ⟨isNormalizedAnalytic_pengZhongExtremal hn, fun z hz ↦ ?_⟩
  rw [mul_deriv_sub_pengZhongExtremal hn z, norm_mul, norm_div, norm_one, Complex.norm_ofNat,
    norm_pow]
  have hpow : ‖z‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega)
  linarith

/-- For every `2 ≤ n`, the `n`-th Taylor coefficient at `0` of `pengZhongExtremal n` equals
`1 / (2 * (n - 1))`. -/
theorem taylorCoeffZero_pengZhongExtremal_self {n : ℕ} (hn : 2 ≤ n) :
    taylorCoeffZero (pengZhongExtremal n) n = 1 / (2 * ((n : ℂ) - 1)) := by
  let a : ℕ → ℂ := fun k ↦
    if k = 1 then 1 else if k = n then 1 / (2 * ((n : ℂ) - 1)) else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * z ^ k) (pengZhongExtremal n z) := fun z _ ↦ by
    have hfin : ∑ k ∈ ({1, n} : Finset ℕ), a k * z ^ k = pengZhongExtremal n z := by
      rw [Finset.sum_pair (by omega : 1 ≠ n)]
      simp [a, show n ≠ 1 by omega]
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [a, hk.1, hk.2]
  rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum n]
  simp [a, show n ≠ 1 by omega]

/-- **Normalization counterexample for the integral representation kernel.** There is no normalized
analytic function `φ` (`IsNormalizedAnalytic φ`) bounded by `1` on `Metric.ball (0 : ℂ) 1`
representing `pengZhongExtremal 2` via
`pengZhongExtremal 2 z = z + (1 / 2) * z ^ 2 * ∫ t in (0 : ℝ)..1, φ (t * z)`. -/
theorem not_exists_isNormalizedAnalytic_integral_repr_pengZhongExtremal_two :
    ¬ ∃ φ : ℂ → ℂ, IsNormalizedAnalytic φ ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ ≤ 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        pengZhongExtremal 2 z = z + (1 / 2 : ℂ) * z ^ 2 * ∫ t in (0 : ℝ)..1, φ ((t : ℂ) * z) := by
  rintro ⟨φ, hφA, hφ_le, hrep⟩
  have hmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.closedBall 0 1) := fun w hw ↦
    mem_closedBall_zero_iff.mpr (hφ_le w hw)
  have hschwarz : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖φ w‖ ≤ ‖w‖ := fun w hw ↦
    norm_le_norm_of_mapsTo_ball hφA.differentiableOn hmaps hφA.map_zero (mem_ball_zero_iff.mp hw)
  have hz₀ : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have heval := hrep (1 / 2 : ℂ) hz₀
  rw [pengZhongExtremal_apply] at heval
  have hint_eq : ∫ t in (0 : ℝ)..1, φ ((t : ℂ) * (1 / 2 : ℂ)) = 1 := by
    norm_num at heval
    linear_combination -8 * heval
  have hnorm_le :
      ‖∫ t in (0 : ℝ)..1, φ ((t : ℂ) * (1 / 2 : ℂ))‖ ≤ (1 / 2 : ℝ) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have htw_norm : ‖(t : ℂ) * (1 / 2 : ℂ)‖ = t / 2 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1.le, norm_div, norm_one, Complex.norm_ofNat]
      ring
    have htw_mem : (t : ℂ) * (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, htw_norm]
      linarith [ht.2]
    exact (hschwarz _ htw_mem).trans (by rw [htw_norm]; linarith [ht.2])
  rw [hint_eq, norm_one] at hnorm_le
  norm_num at hnorm_le

/-- Obradović–Ponnusamy rational function $f_1(z) = \frac{z}{1 + z / 2 + z^3 / 2}$ witnessing
$\mathcal{U} \not\subseteq \Omega$. -/
noncomputable def classUCounterexample (z : ℂ) : ℂ :=
  z / (1 + (1 / 2 : ℂ) * z + (1 / 2 : ℂ) * z ^ 3)

/-- Definitional formula for `classUCounterexample` as a function `ℂ → ℂ`. -/
theorem classUCounterexample_def :
    classUCounterexample = fun z : ℂ ↦ z / (1 + (1 / 2 : ℂ) * z + (1 / 2 : ℂ) * z ^ 3) := by
  rfl

/-- Pointwise evaluation formula for `classUCounterexample`. -/
@[simp, grind =]
theorem classUCounterexample_apply (z : ℂ) :
    classUCounterexample z = z / (1 + (1 / 2 : ℂ) * z + (1 / 2 : ℂ) * z ^ 3) := by
  rfl

/-- The denominator `1 + (1 / 2) * z + (1 / 2) * z ^ 3` of `classUCounterexample` is
nonvanishing on `Metric.ball (0 : ℂ) 1`. -/
theorem one_add_half_add_half_cube_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + (1 / 2 : ℂ) * z + (1 / 2 : ℂ) * z ^ 3 ≠ 0 := by
  intro h0
  have heq : (1 / 2 : ℂ) * z + (1 / 2 : ℂ) * z ^ 3 = -1 := by linear_combination h0
  have hnorm : ‖(1 / 2 : ℂ) * z + (1 / 2 : ℂ) * z ^ 3‖ = 1 := by rw [heq, norm_neg, norm_one]
  have htri : ‖(1 / 2 : ℂ) * z + (1 / 2 : ℂ) * z ^ 3‖ ≤ (1 / 2) * ‖z‖ + (1 / 2) * ‖z‖ ^ 3 := by
    calc ‖(1 / 2 : ℂ) * z + (1 / 2 : ℂ) * z ^ 3‖
        ≤ ‖(1 / 2 : ℂ) * z‖ + ‖(1 / 2 : ℂ) * z ^ 3‖ := norm_add_le _ _
      _ = (1 / 2) * ‖z‖ + (1 / 2) * ‖z‖ ^ 3 := by
          rw [norm_mul, norm_mul, norm_pow, norm_div, norm_one, Complex.norm_ofNat]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz3 : ‖z‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg z) hz1 (by decide)
  linarith

/-- `classUCounterexample` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_classUCounterexample :
    IsNormalizedAnalytic classUCounterexample := by
  let q : ℂ → ℂ := fun z ↦ 1 + (1 / 2 : ℂ) * z + (1 / 2 : ℂ) * z ^ 3
  have hq_diff : Differentiable ℂ q :=
    ((differentiable_const 1).add (differentiable_id.const_mul _)).add
      ((differentiable_id.pow 3).const_mul _)
  refine isNormalizedAnalytic_iff.mpr ⟨differentiableOn_id.div hq_diff.differentiableOn
    (fun _ hz ↦ one_add_half_add_half_cube_ne_zero hz), ?_, ?_⟩
  · simp [classUCounterexample_apply]
  · have hq0 : q 0 = 1 := by simp [q]
    have hd : HasDerivAt classUCounterexample ((1 * q 0 - 0 * deriv q 0) / q 0 ^ 2) 0 := by
      rw [classUCounterexample_def]
      exact (hasDerivAt_id' (0 : ℂ)).fun_div (hq_diff (0 : ℂ)).hasDerivAt (by norm_num)
    rw [hd.deriv, hq0]
    norm_num

/-- Analytic function $w(z) = z \left(1 - \frac{21}{40} z - \frac{41}{800} \log\left(1 -
\frac{20}{21} z\right)\right)$ belonging to `IsPengZhong` and witnessing
$\Omega \not\subseteq \mathcal{U}$. -/
noncomputable def omegaNotClassUWitness (z : ℂ) : ℂ :=
  z * (1 - (21 / 40 : ℂ) * z - (41 / 800 : ℂ) * Complex.log (1 - (20 / 21 : ℂ) * z))

/-- Definitional formula for `omegaNotClassUWitness` as a function `ℂ → ℂ`. -/
theorem omegaNotClassUWitness_def :
    omegaNotClassUWitness = fun z : ℂ ↦
      z * (1 - (21 / 40 : ℂ) * z - (41 / 800 : ℂ) * Complex.log (1 - (20 / 21 : ℂ) * z)) := by
  rfl

/-- Pointwise evaluation formula for `omegaNotClassUWitness`. -/
@[simp, grind =]
theorem omegaNotClassUWitness_apply (z : ℂ) :
    omegaNotClassUWitness z =
      z * (1 - (21 / 40 : ℂ) * z - (41 / 800 : ℂ) * Complex.log (1 - (20 / 21 : ℂ) * z)) := by
  rfl

private lemma one_sub_twenty_div_twentyOne_mem_slitPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - (20 / 21 : ℂ) * z ∈ slitPlane := by
  refine Or.inl (TauCeti.re_pos_of_norm_sub_one_lt_one ?_)
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [show 1 - (20 / 21 : ℂ) * z - 1 = -((20 / 21 : ℂ) * z) by ring, norm_neg, norm_mul,
    norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
  linarith [norm_nonneg z]

private lemma one_sub_twenty_div_twentyOne_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - (20 / 21 : ℂ) * z ≠ 0 :=
  slitPlane_ne_zero (one_sub_twenty_div_twentyOne_mem_slitPlane hz)

private lemma hasDerivAt_omegaNotClassUWitness_quotient {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt
      (fun w : ℂ ↦ 1 - (21 / 40 : ℂ) * w - (41 / 800 : ℂ) * Complex.log (1 - (20 / 21 : ℂ) * w))
      ((1 / 2 : ℂ) * ((z - (20 / 21 : ℂ)) / (1 - (20 / 21 : ℂ) * z))) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 - (20 / 21 : ℂ) * w) (-(20 / 21 : ℂ)) z := by
    simpa using ((hasDerivAt_id' z).const_mul (20 / 21 : ℂ)).const_sub (1 : ℂ)
  have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - (20 / 21 : ℂ) * w))
      (-(20 / 21 : ℂ) / (1 - (20 / 21 : ℂ) * z)) z := by
    refine ((Complex.hasDerivAt_log (one_sub_twenty_div_twentyOne_mem_slitPlane hz)).comp z
      hlin).congr_deriv ?_
    ring
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 - (21 / 40 : ℂ) * w) (-(21 / 40 : ℂ)) z := by
    simpa using ((hasDerivAt_id' z).const_mul (21 / 40 : ℂ)).const_sub (1 : ℂ)
  refine (h1.sub (hlog.const_mul (41 / 800 : ℂ))).congr_deriv ?_
  have hne := one_sub_twenty_div_twentyOne_ne_zero hz
  apply mul_right_cancel₀ hne
  calc (-(21 / 40 : ℂ) - 41 / 800 * (-(20 / 21 : ℂ) / (1 - 20 / 21 * z))) * (1 - 20 / 21 * z)
      = -(21 / 40 : ℂ) * (1 - 20 / 21 * z) -
          41 / 800 * (-(20 / 21 : ℂ) / (1 - 20 / 21 * z) * (1 - 20 / 21 * z)) := by ring
    _ = -(21 / 40 : ℂ) * (1 - 20 / 21 * z) - 41 / 800 * -(20 / 21 : ℂ) := by
          rw [div_mul_cancel₀ _ hne]
    _ = 1 / 2 * (z - 20 / 21) := by ring
    _ = 1 / 2 * ((z - 20 / 21) / (1 - 20 / 21 * z) * (1 - 20 / 21 * z)) := by
          rw [div_mul_cancel₀ _ hne]
    _ = 1 / 2 * ((z - 20 / 21) / (1 - 20 / 21 * z)) * (1 - 20 / 21 * z) := by ring

private lemma hasDerivAt_omegaNotClassUWitness {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt omegaNotClassUWitness
      ((1 - (21 / 40 : ℂ) * z - (41 / 800 : ℂ) * Complex.log (1 - (20 / 21 : ℂ) * z)) +
        (1 / 2 : ℂ) * z * ((z - (20 / 21 : ℂ)) / (1 - (20 / 21 : ℂ) * z))) z := by
  rw [omegaNotClassUWitness_def]
  exact ((hasDerivAt_id' z).fun_mul (hasDerivAt_omegaNotClassUWitness_quotient hz)).congr_deriv
    (by ring)

/-- `omegaNotClassUWitness` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_omegaNotClassUWitness :
    IsNormalizedAnalytic omegaNotClassUWitness := by
  refine isNormalizedAnalytic_iff.mpr
    ⟨fun z hz ↦ (hasDerivAt_omegaNotClassUWitness hz).differentiableAt.differentiableWithinAt,
      ?_, ?_⟩
  · simp [omegaNotClassUWitness_apply]
  · rw [(hasDerivAt_omegaNotClassUWitness (mem_ball_self one_pos)).deriv]
    simp

/-- Exact differential expression for `omegaNotClassUWitness` on `Metric.ball (0 : ℂ) 1`:
`z * w'(z) - w(z) = (1 / 2) * z ^ 2 * ((z - 20 / 21) / (1 - (20 / 21) * z))`. -/
theorem mul_deriv_sub_omegaNotClassUWitness {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * deriv omegaNotClassUWitness z - omegaNotClassUWitness z =
      (1 / 2 : ℂ) * z ^ 2 * ((z - (20 / 21 : ℂ)) / (1 - (20 / 21 : ℂ) * z)) := by
  rw [(hasDerivAt_omegaNotClassUWitness hz).deriv, omegaNotClassUWitness_apply]
  ring

/-- `omegaNotClassUWitness` belongs to the Peng–Zhong class `IsPengZhong`. -/
theorem isPengZhong_omegaNotClassUWitness : IsPengZhong omegaNotClassUWitness := by
  refine ⟨isNormalizedAnalytic_omegaNotClassUWitness, fun z hz ↦ ?_⟩
  rw [mul_deriv_sub_omegaNotClassUWitness hz, norm_mul, norm_mul, norm_div, norm_one,
    Complex.norm_ofNat, norm_pow]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hnsq_z : normSq z < 1 := by
    rw [normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg z) hz1 (by decide)
  have hmob_sq : normSq (z - (20 / 21 : ℂ)) < normSq (1 - (20 / 21 : ℂ) * z) := by
    have hid : normSq (1 - (20 / 21 : ℂ) * z) - normSq (z - (20 / 21 : ℂ)) =
        (41 / 441 : ℝ) * (1 - normSq z) := by
      simp only [normSq_apply, sub_re, sub_im, one_re, one_im, mul_re, mul_im]
      norm_num
      ring
    linarith
  have hden_pos : 0 < ‖1 - (20 / 21 : ℂ) * z‖ :=
    norm_pos_iff.mpr (one_sub_twenty_div_twentyOne_ne_zero hz)
  have hmob_lt : ‖(z - (20 / 21 : ℂ)) / (1 - (20 / 21 : ℂ) * z)‖ < 1 := by
    rw [norm_div, div_lt_one hden_pos, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    exact hmob_sq
  have hsq_le : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  have hmob_nn : 0 ≤ ‖(z - (20 / 21 : ℂ)) / (1 - (20 / 21 : ℂ) * z)‖ := norm_nonneg _
  nlinarith

/-- Normalized quadratic polynomial $\widehat{f}_c(z) = z + c z^2$. -/
def quadMonomial (c z : ℂ) : ℂ := z + c * z ^ 2

/-- Definitional formula for `quadMonomial c` as a function `ℂ → ℂ`. -/
theorem quadMonomial_def (c : ℂ) : quadMonomial c = fun z : ℂ ↦ z + c * z ^ 2 := by
  rfl

/-- Pointwise evaluation formula for `quadMonomial`. -/
@[simp, grind =]
theorem quadMonomial_apply (c z : ℂ) : quadMonomial c z = z + c * z ^ 2 := by
  rfl

/-- For every `c : ℂ`, `quadMonomial c` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_quadMonomial (c : ℂ) : IsNormalizedAnalytic (quadMonomial c) := by
  have hd : ∀ z : ℂ, HasDerivAt (quadMonomial c) (1 + c * ((2 : ℕ) * z ^ (2 - 1))) z := fun z ↦ by
    rw [quadMonomial_def]
    exact (hasDerivAt_id' z).add ((hasDerivAt_pow 2 z).const_mul c)
  refine isNormalizedAnalytic_iff.mpr
    ⟨fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · simp [quadMonomial_apply]
  · rw [(hd 0).deriv]
    norm_num

/-- Normalized cubic polynomial $f_{\gamma, \beta}(z) = z + \gamma z^2 + \beta z^3$. -/
def quadCubicPoly (γ β z : ℂ) : ℂ := z + γ * z ^ 2 + β * z ^ 3

/-- Definitional formula for `quadCubicPoly γ β` as a function `ℂ → ℂ`. -/
theorem quadCubicPoly_def (γ β : ℂ) :
    quadCubicPoly γ β = fun z : ℂ ↦ z + γ * z ^ 2 + β * z ^ 3 := by
  rfl

/-- Pointwise evaluation formula for `quadCubicPoly`. -/
@[simp, grind =]
theorem quadCubicPoly_apply (γ β z : ℂ) :
    quadCubicPoly γ β z = z + γ * z ^ 2 + β * z ^ 3 := by
  rfl

/-- For every `γ, β : ℂ`, `quadCubicPoly γ β` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_quadCubicPoly (γ β : ℂ) :
    IsNormalizedAnalytic (quadCubicPoly γ β) := by
  have hd : ∀ z : ℂ, HasDerivAt (quadCubicPoly γ β)
      (1 + γ * ((2 : ℕ) * z ^ (2 - 1)) + β * ((3 : ℕ) * z ^ (3 - 1))) z := fun z ↦ by
    rw [quadCubicPoly_def]
    exact ((hasDerivAt_id' z).add ((hasDerivAt_pow 2 z).const_mul γ)).add
      ((hasDerivAt_pow 3 z).const_mul β)
  refine isNormalizedAnalytic_iff.mpr
    ⟨fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · simp [quadCubicPoly_apply]
  · rw [(hd 0).deriv]
    norm_num

/-- Concrete cubic polynomial $\ell(z) = z + z^2 / 5 + z^3 / 8$ belonging to $\Omega$. -/
noncomputable def ellPoly (z : ℂ) : ℂ := z + z ^ 2 / 5 + z ^ 3 / 8

/-- Definitional formula for `ellPoly` as a function `ℂ → ℂ`. -/
theorem ellPoly_def : ellPoly = fun z : ℂ ↦ z + z ^ 2 / 5 + z ^ 3 / 8 := by
  rfl

/-- Pointwise evaluation formula for `ellPoly`. -/
@[simp, grind =]
theorem ellPoly_apply (z : ℂ) : ellPoly z = z + z ^ 2 / 5 + z ^ 3 / 8 := by
  rfl

/-- Identification `ellPoly = quadCubicPoly (1 / 5) (1 / 8)`. -/
theorem ellPoly_eq_quadCubicPoly : ellPoly = quadCubicPoly (1 / 5) (1 / 8) := by
  ext z
  rw [ellPoly_apply, quadCubicPoly_apply]
  ring

/-- `ellPoly` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_ellPoly : IsNormalizedAnalytic ellPoly := by
  rw [ellPoly_eq_quadCubicPoly]
  exact isNormalizedAnalytic_quadCubicPoly _ _

/-- Concrete quadratic multiplier $\phi_1(z) = 1 - z / 5 - z^2 / 8$ whose product $z \phi_1(z)$
belongs to $\Omega$. -/
noncomputable def phiOnePoly (z : ℂ) : ℂ := 1 - z / 5 - z ^ 2 / 8

/-- Definitional formula for `phiOnePoly` as a function `ℂ → ℂ`. -/
theorem phiOnePoly_def : phiOnePoly = fun z : ℂ ↦ 1 - z / 5 - z ^ 2 / 8 := by
  rfl

/-- Pointwise evaluation formula for `phiOnePoly`. -/
@[simp, grind =]
theorem phiOnePoly_apply (z : ℂ) : phiOnePoly z = 1 - z / 5 - z ^ 2 / 8 := by
  rfl

end ConcreteExamples

end Papers.arxiv_1901_02408
