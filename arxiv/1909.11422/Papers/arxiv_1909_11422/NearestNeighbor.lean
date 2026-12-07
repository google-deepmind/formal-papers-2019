module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaushlendra Pandey, Harpreet S. Dhillon,
   Abhishek K. Gupta, "On the Contact and Nearest-Neighbor Distance Distributions for the
   n-Dimensional Matern Cluster Process", arXiv:1909.11422 (v3),
   https://arxiv.org/abs/1909.11422. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1909_11422.BallIntersection
public import Papers.arxiv_1909_11422.MaternCluster
public import Papers.arxiv_1909_11422.ClosedFormIntegrals
public import Papers.arxiv_1909_11422.ContactDistance

import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Nearest-Neighbor Distance Distribution and Bounds for the Matérn Cluster Process

Formalizes Section IV (`Nearest neighbor distance distribution`) and Appendices C and D of the
$n$-dimensional Matérn cluster process paper under standard Lean axioms: exact nearest-neighbor
distance CDF (`nndCDF`), reduced-Palm probability derivation, closed-form simplification for
$r > 2 r_{\mathrm{d}}$, closed-form upper/lower bounds (`nndUpperBound1`, `nndLowerBound1`),
counterexample to the printed second upper-bound formula
(`erratum_secondNndUpperBound_formula_false`), and the repaired second upper bound
(`nndUpperBound2`).

## Main declarations

* `nndCDF`: exact nearest-neighbor distance CDF $F_{R_{\mathrm{N}}}(r)$.
* `toReal_one_sub_maternReducedPalm_voidProb_ball_eq_nndCDF`: Theorem 4 derivation from the
  reduced Palm distribution of the Matérn cluster process.
* `nndCDF_eq_of_two_mul_le`, `nndCDF_eq_of_two_mul_lt`: Corollary 1 closed-form simplification for
  $r > 2 r_{\mathrm{d}}$ (and $r \ge 2 r_{\mathrm{d}}$).
* `nndUpperBound1`, `nndLowerBound1`, `nndCDF_le_nndUpperBound1`, `nndLowerBound1_le_nndCDF`:
  Theorem 5 piecewise closed-form upper and lower bounds.
* `nndUpperBound2PaperFormula`, `erratum_secondNndUpperBound_formula_false`, `nndUpperBound2`,
  `nndCDF_le_nndUpperBound2`: counterexample to the printed second upper bound and repaired
  second upper bound.

## Source correspondence (`Arxiv_version_1.tex`)

* `363-374` (Theorem 4, Eq. (6)), `526-591` (Appendix C):
  `nndCDF`, `toReal_one_sub_maternReducedPalm_voidProb_ball_eq_nndCDF`.
* `376-384` (Corollary 1, Eq. (7)): `nndCDF_eq_of_two_mul_le`, `nndCDF_eq_of_two_mul_lt`.
* `386-404` (Theorem 5), `592-626` (Appendix D):
  `nndUpperBound1`, `nndLowerBound1`, `nndCDF_eq_split`, `nndUpperBound1_eq_integral`,
  `nndLowerBound1_eq_integral`, `nndCDF_le_nndUpperBound1`, `nndLowerBound1_le_nndCDF`.
* `405-408` (Section IV second NND upper bound): `nndUpperBound2PaperFormula`,
  `erratum_secondNndUpperBound_formula_false`, `nndUpperBound2`, `nndCDF_le_nndUpperBound2`.

## Formalization Notes

* **Second NND upper bound (`Arxiv_version_1.tex:405-408`, Section IV)**: the printed expression
  $1 - (1 - \overline{F_{R_{\mathrm{C}}}}(r))(1 - e^{-\lambda_{\mathrm{d}} v_n \beta^n(r)})$
  falls strictly below the repaired upper bound `nndUpperBound2` whenever
  $\lambda_{\mathrm{d}} v_n \beta^n(r) > \ln 2$, and falls strictly below $F_{R_{\mathrm{N}}}(r)$
  whenever $(1 - F_{R_{\mathrm{C}}}(r)) \frac{n}{r_{\mathrm{d}}^n} \int_0^{r_{\mathrm{d}}}
  e^{-\lambda_{\mathrm{d}} \mathcal{A}(r, r_{\mathrm{d}}, x)} x^{n-1}\,\mathrm{d}x <
  (1 - \overline{F_{R_{\mathrm{C}}}}(r))(1 - e^{-\lambda_{\mathrm{d}} v_n \beta^n(r)})$ (for
  example, when $n = 1$ and $r \ge 2 r_{\mathrm{d}}$, whenever
  $m = 2 \lambda_{\mathrm{d}} r_{\mathrm{d}} > \ln 2$, as witnessed at
  $(n, \lambda_{\mathrm{p}}, \lambda_{\mathrm{d}}, r_{\mathrm{d}}, r) = (1, 1, 1, 1, 3)$). The
  repaired bound replaces $1 - e^{-\lambda_{\mathrm{d}} v_n \beta^n(r)}$ by
  $e^{-\lambda_{\mathrm{d}} v_n \beta^n(r)}$.
* **Appendix D proof-prose typos (`Arxiv_version_1.tex:619-621`)**: writes $b(r) = r_{\mathrm{d}}$
  instead of $r + r_{\mathrm{d}}$ and $\gamma((i+1)/n - 1, \cdot)$ instead of
  $\gamma((i+1)/n, \cdot)$ before printing the correct formula in lines 622–623 and Theorem 5.
-/

public section

noncomputable section

namespace Papers.arxiv_1909_11422

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Nearest-Neighbor Distance CDF and Closed-Form Bounds -/

/-- Exact nearest-neighbor distance CDF $F_{R_{\mathrm{N}}}(r)$ of an $n$-dimensional Matérn
cluster process with parent intensity `lamP`, daughter intensity `lamD`, and cluster radius
`rd`. -/
def nndCDF (n : ℕ) (lamP lamD rd r : ℝ) : ℝ :=
  1 - (1 - contactCDF n lamP lamD rd r) * (n : ℝ) * (rd ^ n)⁻¹ *
    ∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1)
/-- Definitional equality for `nndCDF`. -/
theorem nndCDF_def : nndCDF = fun n lamP lamD rd r ↦
    1 - (1 - contactCDF n lamP lamD rd r) * (n : ℝ) * (rd ^ n)⁻¹ *
      ∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) := by rfl
/-- Evaluation lemma for `nndCDF`. -/
@[simp, grind =] theorem nndCDF_apply (n : ℕ) (lamP lamD rd r : ℝ) :
    nndCDF n lamP lamD rd r = 1 - (1 - contactCDF n lamP lamD rd r) * (n : ℝ) * (rd ^ n)⁻¹ *
      ∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) := by rfl

/-- First closed-form upper bound on the nearest-neighbor distance CDF (Theorem 5). -/
def nndUpperBound1 (n : ℕ) (lamP lamD rd r : ℝ) : ℝ :=
  if r ≤ 2 * rd then
    1 - (1 - contactUpperBound1 n lamP lamD rd r) * (rd ^ n)⁻¹ *
      (Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) * |r - rd| ^ n +
        ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - k) * ((n.factorial : ℝ) / (k.factorial : ℝ)) *
          (lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1)) ^ ((k : ℝ) - (n : ℝ)) *
          (Real.exp (-(lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1) * r)) * rd ^ k -
            Real.exp (-(lamD * 2 ^ n * betaRadius r rd ^ n)) * |r - rd| ^ k))
  else
    1 - (1 - contactUpperBound1 n lamP lamD rd r) * Real.exp (-meanDaughterCount n lamD rd)
/-- Definitional equality for `nndUpperBound1`. -/
theorem nndUpperBound1_def : nndUpperBound1 = fun n lamP lamD rd r ↦
    if r ≤ 2 * rd then
      1 - (1 - contactUpperBound1 n lamP lamD rd r) * (rd ^ n)⁻¹ *
        (Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) * |r - rd| ^ n +
          ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - k) *
            ((n.factorial : ℝ) / (k.factorial : ℝ)) *
            (lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1)) ^ ((k : ℝ) - (n : ℝ)) *
            (Real.exp (-(lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1) * r)) * rd ^ k -
              Real.exp (-(lamD * 2 ^ n * betaRadius r rd ^ n)) * |r - rd| ^ k))
    else
      1 - (1 - contactUpperBound1 n lamP lamD rd r) * Real.exp (-meanDaughterCount n lamD rd) := by
  rfl
/-- Evaluation lemma for `nndUpperBound1`. -/
theorem nndUpperBound1_apply (n : ℕ) (lamP lamD rd r : ℝ) :
    nndUpperBound1 n lamP lamD rd r =
      if r ≤ 2 * rd then
        1 - (1 - contactUpperBound1 n lamP lamD rd r) * (rd ^ n)⁻¹ *
          (Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) * |r - rd| ^ n +
            ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - k) *
              ((n.factorial : ℝ) / (k.factorial : ℝ)) *
              (lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1)) ^ ((k : ℝ) - (n : ℝ)) *
              (Real.exp (-(lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1) * r)) * rd ^ k -
                Real.exp (-(lamD * 2 ^ n * betaRadius r rd ^ n)) * |r - rd| ^ k))
      else
        1 - (1 - contactUpperBound1 n lamP lamD rd r) * Real.exp (-meanDaughterCount n lamD rd) :=
          by rfl
/-- Evaluation of `nndUpperBound1` in the overlap regime `r ≤ 2 * rd`. -/
@[simp, grind =] theorem nndUpperBound1_of_le (n : ℕ) (lamP lamD : ℝ) {rd r : ℝ}
    (hr : r ≤ 2 * rd) :
    nndUpperBound1 n lamP lamD rd r =
      1 - (1 - contactUpperBound1 n lamP lamD rd r) * (rd ^ n)⁻¹ *
        (Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) * |r - rd| ^ n +
          ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - k) *
            ((n.factorial : ℝ) / (k.factorial : ℝ)) *
            (lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1)) ^ ((k : ℝ) - (n : ℝ)) *
            (Real.exp (-(lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1) * r)) * rd ^ k -
              Real.exp (-(lamD * 2 ^ n * betaRadius r rd ^ n)) * |r - rd| ^ k)) := by
  rw [nndUpperBound1_apply, ite_eq_left hr]
/-- Evaluation of `nndUpperBound1` in the far regime `2 * rd < r`. -/
@[simp, grind =] theorem nndUpperBound1_of_gt (n : ℕ) (lamP lamD : ℝ) {rd r : ℝ}
    (hr : 2 * rd < r) :
    nndUpperBound1 n lamP lamD rd r =
      1 - (1 - contactUpperBound1 n lamP lamD rd r) * Real.exp (-meanDaughterCount n lamD rd) := by
  rw [nndUpperBound1_apply, ite_eq_right (not_le.mpr hr)]

/-- First closed-form lower bound on the nearest-neighbor distance CDF (Theorem 5). -/
def nndLowerBound1 (n : ℕ) (lamP lamD rd r : ℝ) : ℝ :=
  if r ≤ 2 * rd then
    1 - (1 - contactLowerBound1 n lamP lamD rd r) * (rd ^ n)⁻¹ *
      (Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) * |r - rd| ^ n +
        ∑ i ∈ Finset.range n, (Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i * (r + rd) ^ (n - 1 - i) *
          ((lamD * Metric.unitBallVolume n)⁻¹ * 2 ^ n) ^ (((i : ℝ) + 1) / (n : ℝ)) *
          (TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
              (lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) -
            TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
              (lamD * Metric.unitBallVolume n * (2 : ℝ) ^ (-(n : ℤ)) * r ^ n)))
  else
    1 - (1 - contactLowerBound1 n lamP lamD rd r) * Real.exp (-meanDaughterCount n lamD rd)
/-- Definitional equality for `nndLowerBound1`. -/
theorem nndLowerBound1_def : nndLowerBound1 = fun n lamP lamD rd r ↦
    if r ≤ 2 * rd then
      1 - (1 - contactLowerBound1 n lamP lamD rd r) * (rd ^ n)⁻¹ *
        (Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) * |r - rd| ^ n +
          ∑ i ∈ Finset.range n, (Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i *
            (r + rd) ^ (n - 1 - i) *
            ((lamD * Metric.unitBallVolume n)⁻¹ * 2 ^ n) ^ (((i : ℝ) + 1) / (n : ℝ)) *
            (TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
                (lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) -
              TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
                (lamD * Metric.unitBallVolume n * (2 : ℝ) ^ (-(n : ℤ)) * r ^ n)))
    else
      1 - (1 - contactLowerBound1 n lamP lamD rd r) * Real.exp (-meanDaughterCount n lamD rd) := by
  rfl
/-- Evaluation lemma for `nndLowerBound1`. -/
theorem nndLowerBound1_apply (n : ℕ) (lamP lamD rd r : ℝ) :
    nndLowerBound1 n lamP lamD rd r =
      if r ≤ 2 * rd then
        1 - (1 - contactLowerBound1 n lamP lamD rd r) * (rd ^ n)⁻¹ *
          (Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) * |r - rd| ^ n +
            ∑ i ∈ Finset.range n, (Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i *
              (r + rd) ^ (n - 1 - i) *
              ((lamD * Metric.unitBallVolume n)⁻¹ * 2 ^ n) ^ (((i : ℝ) + 1) / (n : ℝ)) *
              (TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
                  (lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) -
                TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
                  (lamD * Metric.unitBallVolume n * (2 : ℝ) ^ (-(n : ℤ)) * r ^ n)))
      else
        1 - (1 - contactLowerBound1 n lamP lamD rd r) * Real.exp (-meanDaughterCount n lamD rd) :=
          by rfl
/-- Evaluation of `nndLowerBound1` in the overlap regime `r ≤ 2 * rd`. -/
@[simp, grind =] theorem nndLowerBound1_of_le (n : ℕ) (lamP lamD : ℝ) {rd r : ℝ}
    (hr : r ≤ 2 * rd) :
    nndLowerBound1 n lamP lamD rd r =
      1 - (1 - contactLowerBound1 n lamP lamD rd r) * (rd ^ n)⁻¹ *
        (Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) * |r - rd| ^ n +
          ∑ i ∈ Finset.range n, (Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i *
            (r + rd) ^ (n - 1 - i) *
            ((lamD * Metric.unitBallVolume n)⁻¹ * 2 ^ n) ^ (((i : ℝ) + 1) / (n : ℝ)) *
            (TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
                (lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) -
              TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
                (lamD * Metric.unitBallVolume n * (2 : ℝ) ^ (-(n : ℤ)) * r ^ n))) := by
  rw [nndLowerBound1_apply, ite_eq_left hr]
/-- Evaluation of `nndLowerBound1` in the far regime `2 * rd < r`. -/
@[simp, grind =] theorem nndLowerBound1_of_gt (n : ℕ) (lamP lamD : ℝ) {rd r : ℝ}
    (hr : 2 * rd < r) :
    nndLowerBound1 n lamP lamD rd r =
      1 - (1 - contactLowerBound1 n lamP lamD rd r) * Real.exp (-meanDaughterCount n lamD rd) := by
  rw [nndLowerBound1_apply, ite_eq_right (not_le.mpr hr)]

/-- Literal second NND upper-bound formula printed in `Arxiv_version_1.tex:407` (refuted by
`erratum_secondNndUpperBound_formula_false`). -/
def nndUpperBound2PaperFormula (n : ℕ) (lamP lamD rd r : ℝ) : ℝ :=
  1 - (1 - contactUpperBound1 n lamP lamD rd r) *
    (1 - Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n))
/-- Definitional equality for `nndUpperBound2PaperFormula`. -/
theorem nndUpperBound2PaperFormula_def : nndUpperBound2PaperFormula = fun n lamP lamD rd r ↦
    1 - (1 - contactUpperBound1 n lamP lamD rd r) *
      (1 - Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n)) := by rfl
/-- Evaluation lemma for `nndUpperBound2PaperFormula`. -/
@[simp, grind =] theorem nndUpperBound2PaperFormula_apply (n : ℕ) (lamP lamD rd r : ℝ) :
    nndUpperBound2PaperFormula n lamP lamD rd r =
      1 - (1 - contactUpperBound1 n lamP lamD rd r) *
        (1 - Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n)) := by rfl

/-- Repaired second closed-form upper bound on the nearest-neighbor distance CDF:
$1 - (1 - \overline{F_{R_{\mathrm{C}}}}(r)) e^{-\lambda_{\mathrm{d}} v_n \beta^n(r)}$. -/
def nndUpperBound2 (n : ℕ) (lamP lamD rd r : ℝ) : ℝ :=
  1 - (1 - contactUpperBound1 n lamP lamD rd r) *
    Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n)
/-- Definitional equality for `nndUpperBound2`. -/
theorem nndUpperBound2_def : nndUpperBound2 = fun n lamP lamD rd r ↦
    1 - (1 - contactUpperBound1 n lamP lamD rd r) *
      Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) := by rfl
/-- Evaluation lemma for `nndUpperBound2`. -/
@[simp, grind =] theorem nndUpperBound2_apply (n : ℕ) (lamP lamD rd r : ℝ) :
    nndUpperBound2 n lamP lamD rd r =
      1 - (1 - contactUpperBound1 n lamP lamD rd r) *
        Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) := by rfl

/-! ### Basic Properties of `nndCDF` -/

private lemma continuous_nndIntegrand (n : ℕ) (lamD rd r : ℝ) :
    Continuous fun x ↦ Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) :=
  (Real.continuous_exp.comp (continuous_const.mul (continuous_ballInterVol_dist n r rd))).mul
    (continuous_pow (n - 1))

private lemma mul_intervalIntegral_pow {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    (n : ℝ) * ∫ x in a..b, x ^ (n - 1) = b ^ n - a ^ n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_pow, Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel,
    mul_div_cancel₀ _ hn0]

private lemma abs_sub_le_of_le_two_mul {rd r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 2 * rd) :
    |r - rd| ≤ rd := by
  rw [abs_le]; constructor <;> linarith

private lemma ballInterVol_le_ball_right {n : ℕ} (hn : 1 ≤ n) (r : ℝ) {rd : ℝ} (hrd : 0 ≤ rd)
    (x : ℝ) : ballInterVol n r rd x ≤ Metric.unitBallVolume n * rd ^ n := by
  rcases le_total r 0 with hr | hr
  · rw [ballInterVol_of_nonpos_left hr rd x]
    exact mul_nonneg (Metric.unitBallVolume_pos n).le (pow_nonneg hrd n)
  · exact (ballInterVol_le_ball hn hr hrd x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (betaRadius_nonneg hr hrd) (betaRadius_le_right r rd) n)
      (Metric.unitBallVolume_pos n).le)

private lemma mul_integral_exp_neg_le_pow {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a ≤ b)
    (ha : 0 ≤ a) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x ∈ Icc a b, 0 ≤ f x) :
    (n : ℝ) * ∫ x in a..b, Real.exp (-f x) * x ^ (n - 1) ≤ b ^ n - a ^ n := by
  have hI : ∫ x in a..b, Real.exp (-f x) * x ^ (n - 1) ≤ ∫ x in a..b, x ^ (n - 1) :=
    intervalIntegral.integral_mono_on hab
      (((Real.continuous_exp.comp hf_cont.neg).mul (continuous_pow (n - 1))).intervalIntegrable
        _ _) ((continuous_pow (n - 1)).intervalIntegrable _ _) fun x hx ↦
        mul_le_of_le_one_left (pow_nonneg (ha.trans hx.1) _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf_nonneg x hx)))
  have h := mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg n)
  rwa [mul_intervalIntegral_pow hn a b] at h

private lemma mul_integral_exp_neg_pow_pos {n : ℕ} (hn : 1 ≤ n) {a b M : ℝ} (hab : a < b)
    (ha : 0 ≤ a) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_le : ∀ x ∈ Icc a b, f x ≤ M) :
    0 < (n : ℝ) * ∫ x in a..b, Real.exp (-f x) * x ^ (n - 1) := by
  have hc : 0 < Real.exp (-M) := Real.exp_pos _
  have hI : Real.exp (-M) * ∫ x in a..b, x ^ (n - 1) ≤
      ∫ x in a..b, Real.exp (-f x) * x ^ (n - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab.le
      ((continuous_const.mul (continuous_pow (n - 1))).intervalIntegrable _ _)
      (((Real.continuous_exp.comp hf_cont.neg).mul (continuous_pow (n - 1))).intervalIntegrable
        _ _) fun x hx ↦
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (hf_le x hx)))
          (pow_nonneg (ha.trans hx.1) _)
  have hpow : 0 < b ^ n - a ^ n := sub_pos.mpr (pow_lt_pow_left₀ hab ha (by omega))
  have hmul : 0 < Real.exp (-M) * (b ^ n - a ^ n) := mul_pos hc hpow
  have hle : Real.exp (-M) * (b ^ n - a ^ n) ≤
      (n : ℝ) * ∫ x in a..b, Real.exp (-f x) * x ^ (n - 1) := by
    rw [← mul_intervalIntegral_pow hn a b, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg n)
  exact hmul.trans_le hle

/-- At radius `r = 0`, the nearest-neighbor distance CDF vanishes whenever `1 ≤ n` and `rd ≠ 0`. -/
theorem nndCDF_zero_r {n : ℕ} (hn : 1 ≤ n) (lamP lamD : ℝ) {rd : ℝ} (hrd : rd ≠ 0) :
    nndCDF n lamP lamD rd 0 = 0 := by
  rw [nndCDF_apply, contactCDF_zero_r, sub_zero, one_mul]
  have hint : ∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n 0 rd x) * x ^ (n - 1) =
      ∫ x in (0 : ℝ)..rd, x ^ (n - 1) :=
    intervalIntegral.integral_congr fun x _ ↦ by simp
  have hpow : (n : ℝ) * ∫ x in (0 : ℝ)..rd, x ^ (n - 1) = rd ^ n := by
    rw [mul_intervalIntegral_pow hn 0 rd, zero_pow (by omega : n ≠ 0), sub_zero]
  rw [hint, show (n : ℝ) * (rd ^ n)⁻¹ * ∫ x in (0 : ℝ)..rd, x ^ (n - 1) =
      (rd ^ n)⁻¹ * ((n : ℝ) * ∫ x in (0 : ℝ)..rd, x ^ (n - 1)) by ring,
    hpow, inv_mul_cancel₀ (pow_ne_zero n hrd), sub_self]

/-- Nonnegativity of `nndCDF` for `1 ≤ n` and `0 ≤ lamP, lamD, rd, r`. -/
theorem nndCDF_nonneg {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd r : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) (hr : 0 ≤ r) :
    0 ≤ nndCDF n lamP lamD rd r := by
  rcases hrd.eq_or_lt with rfl | hrd_pos
  · simp [nndCDF_apply, zero_pow (by omega : n ≠ 0)]
  rw [nndCDF_apply, sub_nonneg]
  have hnI : (n : ℝ) * ∫ x in (0 : ℝ)..rd,
      Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) ≤ rd ^ n := by
    have h := mul_integral_exp_neg_le_pow hn hrd (f := fun x ↦ lamD * ballInterVol n r rd x)
      le_rfl (continuous_const.mul (continuous_ballInterVol_dist n r rd))
      fun x _ ↦ mul_nonneg hlamD (ballInterVol_nonneg n r rd x)
    simp_rw [← neg_mul] at h
    simpa [zero_pow (by omega : n ≠ 0)] using h
  have hfrac : (n : ℝ) * (rd ^ n)⁻¹ * ∫ x in (0 : ℝ)..rd,
      Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) ≤ 1 := by
    rw [show (n : ℝ) * (rd ^ n)⁻¹ * ∫ x in (0 : ℝ)..rd,
        Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) =
      (rd ^ n)⁻¹ * ((n : ℝ) * ∫ x in (0 : ℝ)..rd,
        Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1)) by ring]
    calc (rd ^ n)⁻¹ * ((n : ℝ) * ∫ x in (0 : ℝ)..rd,
          Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1))
        ≤ (rd ^ n)⁻¹ * rd ^ n := mul_le_mul_of_nonneg_left hnI (by positivity)
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero n hrd_pos.ne')
  have hfrac0 : 0 ≤ (n : ℝ) * (rd ^ n)⁻¹ * ∫ x in (0 : ℝ)..rd,
      Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hrd fun x hx ↦
      mul_nonneg (Real.exp_pos _).le (pow_nonneg hx.1 _))
  have hc1 : 1 - contactCDF n lamP lamD rd r ≤ 1 :=
    sub_le_self _ (contactCDF_nonneg hlamP hlamD hrd hr)
  rw [show (1 - contactCDF n lamP lamD rd r) * (n : ℝ) * (rd ^ n)⁻¹ *
      ∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) =
    (1 - contactCDF n lamP lamD rd r) * ((n : ℝ) * (rd ^ n)⁻¹ *
      ∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1)) by ring]
  exact (mul_le_mul hc1 hfrac hfrac0 zero_le_one).trans_eq (mul_one 1)

/-- Strict upper bound `nndCDF n lamP lamD rd r < 1` for `1 ≤ n` and `0 < rd`. -/
theorem nndCDF_lt_one {n : ℕ} (hn : 1 ≤ n) (lamP lamD : ℝ) {rd : ℝ} (hrd : 0 < rd) (r : ℝ) :
    nndCDF n lamP lamD rd r < 1 := by
  rw [nndCDF_apply, sub_lt_self_iff]
  have hpos := mul_integral_exp_neg_pow_pos hn hrd le_rfl
    (M := |lamD| * (Metric.unitBallVolume n * rd ^ n))
    (f := fun x ↦ lamD * ballInterVol n r rd x)
    (continuous_const.mul (continuous_ballInterVol_dist n r rd)) fun x _ ↦
      (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg (ballInterVol_nonneg n r rd x)]
        exact mul_le_mul_of_nonneg_left (ballInterVol_le_ball_right hn r hrd.le x) (abs_nonneg _))
  simp_rw [← neg_mul] at hpos
  have hc : 0 < 1 - contactCDF n lamP lamD rd r := sub_pos.mpr (contactCDF_lt_one _ _ _ _ _)
  rw [show (1 - contactCDF n lamP lamD rd r) * (n : ℝ) * (rd ^ n)⁻¹ *
      ∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) =
    (1 - contactCDF n lamP lamD rd r) * ((rd ^ n)⁻¹ * ((n : ℝ) *
      ∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1))) by ring]
  exact mul_pos hc (mul_pos (by positivity) hpos)

/-- Monotonicity of `nndCDF` in the radius `r` on `[0, ∞)`. -/
theorem nndCDF_mono_r {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd r₁ r₂ : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) (hr₁ : 0 ≤ r₁) (hrr : r₁ ≤ r₂) :
    nndCDF n lamP lamD rd r₁ ≤ nndCDF n lamP lamD rd r₂ := by
  rcases hrd.eq_or_lt with rfl | hrd_pos
  · simp [nndCDF_apply, zero_pow (by omega : n ≠ 0)]
  have hint_le : ∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r₂ rd x) * x ^ (n - 1) ≤
      ∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r₁ rd x) * x ^ (n - 1) :=
    intervalIntegral.integral_mono_on hrd
      ((continuous_nndIntegrand n lamD rd r₂).intervalIntegrable _ _)
      ((continuous_nndIntegrand n lamD rd r₁).intervalIntegrable _ _) fun x hx ↦
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (ballInterVol_mono_r n rd x hrr) (neg_nonpos.mpr hlamD)))
          (pow_nonneg hx.1 _)
  have hint_nonneg : 0 ≤ ∫ x in (0 : ℝ)..rd,
      Real.exp (-lamD * ballInterVol n r₂ rd x) * x ^ (n - 1) :=
    intervalIntegral.integral_nonneg hrd fun x hx ↦
      mul_nonneg (Real.exp_pos _).le (pow_nonneg hx.1 _)
  have h1c_le : 1 - contactCDF n lamP lamD rd r₂ ≤ 1 - contactCDF n lamP lamD rd r₁ :=
    sub_le_sub_left (contactCDF_mono_r hlamP hlamD hrd_pos.le hr₁ hrr) 1
  have h1c_nonneg : 0 ≤ 1 - contactCDF n lamP lamD rd r₂ :=
    sub_nonneg.mpr (contactCDF_lt_one _ _ _ _ _).le
  rw [nndCDF_apply, nndCDF_apply]
  exact sub_le_sub_left (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1c_le (Nat.cast_nonneg n)) (by positivity))
    hint_le hint_nonneg (mul_nonneg (mul_nonneg (h1c_nonneg.trans h1c_le) (Nat.cast_nonneg n))
      (by positivity))) 1

/-! ### Exact Nearest-Neighbor Distance Distribution and $r > 2 r_{\mathrm{d}}$ Corollary -/

/-- **Theorem 4 (Eq. (6))**: The nearest-neighbor distance CDF
computed via the reduced Palm kernel at the origin agrees with `nndCDF`. -/
theorem toReal_one_sub_maternReducedPalm_voidProb_ball_eq_nndCDF {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin n) × Measure (EuclideanSpace ℝ (Fin n)))}
    {lamP lamD : ℝ≥0} {rd r : ℝ} (hlamD : 0 < lamD) (hrd : 0 < rd) (hr : 0 ≤ r)
    (hM : IsMaternClusterProcess P M lamP lamD rd) :
    1 - ((maternReducedPalmKernel P M lamD rd 0).voidProb id (Metric.ball 0 r)).toReal =
      nndCDF n lamP lamD rd r := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := ⟨⟨axisUnitVec n hn, 0, axisUnitVec_ne_zero n hn⟩⟩
  let g : ℝ → ℝ := fun y ↦ Real.exp (-(lamD : ℝ) * ballInterVol n r rd y)
  let f : ℝ → ℝ := (Iio rd).indicator g
  have hcongr : ∀ x : E,
      (Metric.ball (0 : E) rd).indicator
        (fun z ↦ Real.exp (-(lamD : ℝ) * volume.real (Metric.ball (0 : E) rd ∩ Metric.ball z r)))
        x = f ‖x‖ := fun x ↦ by
    by_cases hx : x ∈ Metric.ball (0 : E) rd
    · have hnorm : ‖x‖ < rd := by rwa [Metric.mem_ball, dist_zero_right] at hx
      dsimp only [f, g]
      rw [indicator_of_mem hx, indicator_of_mem (mem_Iio.mpr hnorm),
        ballInterVol_eq_volume_real_ball_inter_ball hn 0 x rd r,
        ballInterVol_comm n rd r (dist 0 x), dist_zero_left]
    · have hnorm : ¬ ‖x‖ < rd := by rwa [Metric.mem_ball, dist_zero_right] at hx
      dsimp only [f]
      rw [indicator_of_notMem hx, indicator_of_notMem (mem_Iio.not.mpr hnorm)]
  have hpol := MeasureTheory.integral_fun_norm_addHaar (volume : Measure E) f
  rw [show Module.finrank ℝ E = n from finrank_euclideanSpace_fin,
    show (volume : Measure E).real (Metric.ball 0 1) = Metric.unitBallVolume n from
      Metric.volume_real_unitBall_euclideanSpace n, nsmul_eq_mul] at hpol
  simp_rw [smul_eq_mul] at hpol
  have hIoi : ∫ y in Ioi (0 : ℝ), y ^ (n - 1) * f y =
      ∫ y in (0 : ℝ)..rd, Real.exp (-(lamD : ℝ) * ballInterVol n r rd y) * y ^ (n - 1) := by
    have hmul_ind : (fun y : ℝ ↦ y ^ (n - 1) * f y) =
        (Iio rd).indicator (fun y ↦ y ^ (n - 1) * g y) := by
      ext y; by_cases hy : y < rd <;> simp [f, hy]
    rw [hmul_ind, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hrd.le]
    exact intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
  have hball_int : ∫ y in Metric.ball (0 : E) rd,
      Real.exp (-(lamD : ℝ) * volume.real (Metric.ball (0 : E) rd ∩ Metric.ball y r)) ∂volume =
      (n : ℝ) * Metric.unitBallVolume n *
        ∫ y in (0 : ℝ)..rd, Real.exp (-(lamD : ℝ) * ballInterVol n r rd y) * y ^ (n - 1) := by
    rw [← integral_indicator measurableSet_ball]; simp_rw [hcongr]; rw [hpol, hIoi, mul_assoc]
  have hvoid : (P.voidProb (PaperLib.ProbabilityTheory.neymanScottProcess M)
      (Metric.ball 0 r)).toReal = 1 - contactCDF n lamP lamD rd r := by
    linarith [one_sub_toReal_voidProb_ball_eq_contactCDF hn hrd.le hr hM]
  have hvol_pos : (0 : ℝ) < Metric.unitBallVolume n := Metric.unitBallVolume_pos n
  rw [toReal_one_sub_maternReducedPalm_voidProb_ball hlamD hM r, hvoid, hball_int,
    Metric.volume_real_ball_euclideanSpace_of_pos n hrd, mul_inv, nndCDF_apply]
  congr 1
  have hvn0 : Metric.unitBallVolume n ≠ 0 := hvol_pos.ne'
  calc (1 - contactCDF n lamP lamD rd r) * ((Metric.unitBallVolume n)⁻¹ * (rd ^ n)⁻¹ *
        ((n : ℝ) * Metric.unitBallVolume n *
          ∫ y in (0 : ℝ)..rd, Real.exp (-(lamD : ℝ) * ballInterVol n r rd y) * y ^ (n - 1)))
      = (1 - contactCDF n lamP lamD rd r) * (n : ℝ) * (rd ^ n)⁻¹ *
          ((Metric.unitBallVolume n)⁻¹ * Metric.unitBallVolume n) *
          ∫ y in (0 : ℝ)..rd, Real.exp (-(lamD : ℝ) * ballInterVol n r rd y) * y ^ (n - 1) := by
        ring
    _ = (1 - contactCDF n lamP lamD rd r) * (n : ℝ) * (rd ^ n)⁻¹ *
          ∫ y in (0 : ℝ)..rd, Real.exp (-(lamD : ℝ) * ballInterVol n r rd y) * y ^ (n - 1) := by
        rw [inv_mul_cancel₀ hvn0, mul_one]

/-- Closed-form nearest-neighbor distance CDF for `2 * rd ≤ r` (Corollary 1, Eq. (7)). -/
theorem nndCDF_eq_of_two_mul_le {n : ℕ} (hn : 1 ≤ n) (lamP lamD : ℝ) {rd r : ℝ}
    (hrd : 0 < rd) (hr : 2 * rd ≤ r) :
    nndCDF n lamP lamD rd r =
      1 - (1 - contactCDF n lamP lamD rd r) * Real.exp (-meanDaughterCount n lamD rd) := by
  have hr0 : 0 ≤ r := by linarith
  have hrr : rd ≤ r := by linarith
  have hint : ∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) =
      Real.exp (-meanDaughterCount n lamD rd) * ∫ x in (0 : ℝ)..rd, x ^ (n - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hrd.le] at hx
    have hle : x ≤ |r - rd| := by rw [abs_of_nonneg (by linarith)]; linarith [hx.2]
    rw [ballInterVol_of_le_abs_sub hn hr0 hrd.le hx.1 hle, betaRadius_apply, min_eq_right hrr,
      meanDaughterCount_def]
    congr 2; ring
  have hpow : (n : ℝ) * ∫ x in (0 : ℝ)..rd, x ^ (n - 1) = rd ^ n := by
    rw [mul_intervalIntegral_pow hn 0 rd, zero_pow (by omega : n ≠ 0), sub_zero]
  have hrd0 : rd ^ n ≠ 0 := pow_ne_zero n hrd.ne'
  rw [nndCDF_apply, hint,
    show (1 - contactCDF n lamP lamD rd r) * (n : ℝ) * (rd ^ n)⁻¹ *
        (Real.exp (-meanDaughterCount n lamD rd) * ∫ x in (0 : ℝ)..rd, x ^ (n - 1)) =
      (1 - contactCDF n lamP lamD rd r) * Real.exp (-meanDaughterCount n lamD rd) *
        ((rd ^ n)⁻¹ * ((n : ℝ) * ∫ x in (0 : ℝ)..rd, x ^ (n - 1))) by ring,
    hpow, inv_mul_cancel₀ hrd0, mul_one]

/-- Closed-form nearest-neighbor distance CDF for `2 * rd < r` (Corollary 1, Eq. (7)). -/
theorem nndCDF_eq_of_two_mul_lt {n : ℕ} (hn : 1 ≤ n) (lamP lamD : ℝ) {rd r : ℝ}
    (hrd : 0 < rd) (hr : 2 * rd < r) :
    nndCDF n lamP lamD rd r =
      1 - (1 - contactCDF n lamP lamD rd r) * Real.exp (-meanDaughterCount n lamD rd) :=
  nndCDF_eq_of_two_mul_le hn lamP lamD hrd hr.le

/-! ### Closed-Form Upper and Lower Bounds (Theorem 5) -/

/-- Split-integral representation of `nndCDF` separating `[0, |r - rd|]` and `[|r - rd|, rd]`. -/
theorem nndCDF_eq_split {n : ℕ} (hn : 1 ≤ n) (lamP lamD : ℝ) {rd r : ℝ}
    (hrd : 0 ≤ rd) (hr0 : 0 ≤ r) :
    nndCDF n lamP lamD rd r =
      1 - (1 - contactCDF n lamP lamD rd r) * (rd ^ n)⁻¹ *
        (Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) * |r - rd| ^ n +
          (n : ℝ) * ∫ x in |r - rd|..rd,
            Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1)) := by
  set I₁ := ∫ x in (0 : ℝ)..|r - rd|,
    Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1)
  set I₂ := ∫ x in |r - rd|..rd,
    Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1)
  have h1 : (n : ℝ) * I₁ =
      Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) * |r - rd| ^ n := by
    have hcongr : I₁ = Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) *
        ∫ x in (0 : ℝ)..|r - rd|, x ^ (n - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (abs_nonneg _)] at hx
      rw [ballInterVol_of_le_abs_sub hn hr0 hrd hx.1 hx.2, ← mul_assoc (-lamD)]
    rw [hcongr, mul_left_comm, mul_intervalIntegral_pow hn 0 |r - rd|,
      zero_pow (by omega : n ≠ 0), sub_zero]
  have hadj : I₁ + I₂ = ∫ x in (0 : ℝ)..rd,
      Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((continuous_nndIntegrand n lamD rd r).intervalIntegrable (μ := volume) 0 |r - rd|)
      ((continuous_nndIntegrand n lamD rd r).intervalIntegrable (μ := volume) |r - rd| rd)
  rw [nndCDF_apply, ← hadj,
    show (1 - contactCDF n lamP lamD rd r) * (n : ℝ) * (rd ^ n)⁻¹ * (I₁ + I₂) =
      (1 - contactCDF n lamP lamD rd r) * (rd ^ n)⁻¹ * ((n : ℝ) * I₁ + (n : ℝ) * I₂) by ring,
    h1]

/-- Integral representation of `nndUpperBound1` in the overlap regime `r ≤ 2 * rd`. -/
theorem nndUpperBound1_eq_integral {n : ℕ} (hn : 1 ≤ n) (lamP : ℝ) {lamD rd r : ℝ}
    (hlamD : 0 < lamD) (hrd : 0 < rd) (hr : 0 < r) (hle : r ≤ 2 * rd) :
    nndUpperBound1 n lamP lamD rd r =
      1 - (1 - contactUpperBound1 n lamP lamD rd r) * (rd ^ n)⁻¹ *
        (Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) * |r - rd| ^ n +
          (n : ℝ) * ∫ x in |r - rd|..rd,
            Real.exp (-lamD * ((2 * betaRadius r rd) ^ (n - 1) * (r + rd - x))) *
              x ^ (n - 1)) := by
  let c : ℝ := lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1)
  have hc : 0 < c := mul_pos (mul_pos hlamD (by positivity)) (pow_pos (betaRadius_pos hr hrd) _)
  have hub := intervalIntegral_ub_nnd hn hc r rd
  have hmul : ∀ x, -c * (r + rd - x) =
      -lamD * ((2 * betaRadius r rd) ^ (n - 1) * (r + rd - x)) := fun x ↦ by
    dsimp only [c]; rw [mul_pow]; ring
  have hcr : -c * r = -(lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1) * r) := by
    dsimp only [c]; ring
  have hbeta : -c * (2 * min r rd) = -(lamD * 2 ^ n * betaRadius r rd ^ n) := by
    have hpow2 : (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    have hpowb : betaRadius r rd ^ n = betaRadius r rd ^ (n - 1) * betaRadius r rd := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    dsimp only [c]; rw [← betaRadius_apply, hpow2, hpowb]; ring
  have hsum : ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - k) *
      ((n.factorial : ℝ) / (k.factorial : ℝ)) * c ^ ((k : ℝ) - (n : ℝ)) *
      (Real.exp (-(lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1) * r)) * rd ^ k -
        Real.exp (-(lamD * 2 ^ n * betaRadius r rd ^ n)) * |r - rd| ^ k) =
      (n.factorial : ℝ) * ∑ k ∈ Finset.range n,
        ((-1 : ℝ) ^ (n - 1 - k) / (k.factorial : ℝ)) * c ^ ((k : ℝ) - (n : ℝ)) *
          (rd ^ k * Real.exp (-c * r) - |r - rd| ^ k * Real.exp (-c * (2 * min r rd))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcr, hbeta]; ring
  simp_rw [hmul] at hub
  rw [nndUpperBound1_of_le n lamP lamD hle]; dsimp only [c] at hsum hub
  rw [hsum, ← hub]

/-- Integral representation of `nndLowerBound1` in the overlap regime `r ≤ 2 * rd`. -/
theorem nndLowerBound1_eq_integral {n : ℕ} (hn : 1 ≤ n) (lamP : ℝ) {lamD rd r : ℝ}
    (hlamD : 0 < lamD) (hrd : 0 < rd) (hr : 0 ≤ r) (hle : r ≤ 2 * rd) :
    nndLowerBound1 n lamP lamD rd r =
      1 - (1 - contactLowerBound1 n lamP lamD rd r) * (rd ^ n)⁻¹ *
        (Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) * |r - rd| ^ n +
          (n : ℝ) * ∫ x in |r - rd|..rd,
            Real.exp (-(lamD * Metric.unitBallVolume n / 2 ^ n) * (r + rd - x) ^ n) *
              x ^ (n - 1)) := by
  have hsum : ∑ i ∈ Finset.range n, (Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i *
      (r + rd) ^ (n - 1 - i) *
      ((lamD * Metric.unitBallVolume n)⁻¹ * 2 ^ n) ^ (((i : ℝ) + 1) / (n : ℝ)) *
      (TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
          (lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) -
        TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
          (lamD * Metric.unitBallVolume n * (2 : ℝ) ^ (-(n : ℤ)) * r ^ n)) =
      ∑ i ∈ Finset.range n, ((Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i * (r + rd) ^ (n - 1 - i) *
        ((lamD * Metric.unitBallVolume n)⁻¹ * (2 : ℝ) ^ n) ^ (((i : ℝ) + 1) / (n : ℝ))) *
        (TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
            (lamD * Metric.unitBallVolume n * (min r rd) ^ n) -
          TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
            (lamD * Metric.unitBallVolume n * (2 : ℝ) ^ (-(n : ℤ)) * r ^ n)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [betaRadius_apply]
  rw [nndLowerBound1_of_le n lamP lamD hle, hsum,
    ← intervalIntegral_lb_nnd hn hlamD (Metric.unitBallVolume_pos n) hr hrd.le]

/-- **Theorem 5 (upper bound)**: `nndCDF ≤ nndUpperBound1` for all `0 ≤ r`, `0 < rd`, `0 < lamD`,
and `0 ≤ lamP`. -/
theorem nndCDF_le_nndUpperBound1 {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd r : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) (hr : 0 ≤ r) :
    nndCDF n lamP lamD rd r ≤ nndUpperBound1 n lamP lamD rd r := by
  rcases lt_or_ge (2 * rd) r with hgt | hle
  · rw [nndCDF_eq_of_two_mul_lt hn lamP lamD hrd hgt, nndUpperBound1_of_gt n lamP lamD hgt]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (contactCDF_le_contactUpperBound1 hn hlamP hlamD hrd hr) 1)
      (Real.exp_pos _).le) 1
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [nndCDF_zero_r hn lamP lamD hrd.ne', nndUpperBound1_of_le n lamP lamD hle]
    have hcu : contactUpperBound1 n lamP lamD rd 0 = 0 := by
      have h0 : 0 ≤ contactUpperBound1 n lamP lamD rd 0 :=
        contactUpperBound1_nonneg hn hlamP hlamD hrd le_rfl
      have h1 : contactUpperBound1 n lamP lamD rd 0 ≤ 0 := by
        have hbox := contactCDF_le_contactUpperBound1 hn hlamP hlamD hrd le_rfl
        rw [contactCDF_zero_r] at hbox
        rw [contactUpperBound1_apply]
        have hsum0 : ∑ k ∈ Finset.range n, ((-1 : ℝ) ^ (n - 1 - k) / (k.factorial : ℝ)) *
            (lamD * 2 ^ (n - 1) * betaRadius 0 rd ^ (n - 1)) ^ ((k : ℝ) - (n : ℝ)) *
            ((0 + rd) ^ k - |0 - rd| ^ k * Real.exp (-(2 ^ n * lamD * betaRadius 0 rd ^ n))) =
            0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkn : (k : ℝ) - (n : ℝ) ≠ 0 :=
            sub_ne_zero.mpr (Nat.cast_injective.ne (Finset.mem_range.mp hk).ne)
          rcases eq_or_ne (n - 1) 0 with h1 | h1
          · have hk0 : k = 0 := by have := Finset.mem_range.mp hk; omega
            have hn1 : n = 1 := by omega
            subst hk0; subst hn1; simp [betaRadius_apply, min_eq_left hrd.le]
          · simp [betaRadius_apply, min_eq_left hrd.le, zero_pow h1, Real.zero_rpow hkn]
        rw [hsum0]
        simp [betaRadius_apply, min_eq_left hrd.le, abs_of_pos hrd, zero_pow (by omega : n ≠ 0)]
      linarith
    have hsum0 : ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - k) *
        ((n.factorial : ℝ) / (k.factorial : ℝ)) *
        (lamD * 2 ^ (n - 1) * betaRadius 0 rd ^ (n - 1)) ^ ((k : ℝ) - (n : ℝ)) *
        (Real.exp (-(lamD * 2 ^ (n - 1) * betaRadius 0 rd ^ (n - 1) * 0)) * rd ^ k -
          Real.exp (-(lamD * 2 ^ n * betaRadius 0 rd ^ n)) * |0 - rd| ^ k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : (k : ℝ) - (n : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (Nat.cast_injective.ne (Finset.mem_range.mp hk).ne)
      rcases eq_or_ne (n - 1) 0 with h1 | h1
      · have hk0 : k = 0 := by have := Finset.mem_range.mp hk; omega
        have hn1 : n = 1 := by omega
        subst hk0; subst hn1; simp [betaRadius_apply, min_eq_left hrd.le]
      · simp [betaRadius_apply, min_eq_left hrd.le, zero_pow h1, Real.zero_rpow hkn]
    rw [hcu, hsum0, add_zero, sub_zero, one_mul, betaRadius_apply, min_eq_left hrd.le,
      zero_sub, abs_neg, abs_of_pos hrd, zero_pow (by omega : n ≠ 0), mul_zero,
      Real.exp_zero, one_mul, inv_mul_cancel₀ (pow_ne_zero n hrd.ne'), sub_self]
  rw [nndCDF_eq_split hn lamP lamD hrd.le hr,
    nndUpperBound1_eq_integral hn lamP hlamD hrd hr_pos hle]
  have hcont_ub : Continuous fun x ↦
      Real.exp (-lamD * ((2 * betaRadius r rd) ^ (n - 1) * (r + rd - x))) * x ^ (n - 1) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul
      (continuous_const.sub continuous_id)))).mul (continuous_pow (n - 1))
  have hint_le : ∫ x in |r - rd|..rd,
      Real.exp (-lamD * ((2 * betaRadius r rd) ^ (n - 1) * (r + rd - x))) * x ^ (n - 1) ≤
      ∫ x in |r - rd|..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) :=
    intervalIntegral.integral_mono_on (abs_sub_le_of_le_two_mul hr hle)
      (hcont_ub.intervalIntegrable _ _)
      ((continuous_nndIntegrand n lamD rd r).intervalIntegrable _ _) fun x hx ↦
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (ballInterVol_le_box hn hr hrd.le (hx.2.trans (le_add_of_nonneg_left hr)))
          (neg_nonpos.mpr hlamD.le))) (pow_nonneg ((abs_nonneg _).trans hx.1) _)
  have hmul_le := mul_le_mul_of_nonneg_left hint_le (Nat.cast_nonneg n)
  have hbr_le : Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) * |r - rd| ^ n +
      (n : ℝ) * ∫ x in |r - rd|..rd,
        Real.exp (-lamD * ((2 * betaRadius r rd) ^ (n - 1) * (r + rd - x))) * x ^ (n - 1) ≤
      Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) * |r - rd| ^ n +
      (n : ℝ) * ∫ x in |r - rd|..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) := by
    linarith
  have hbr_nonneg : 0 ≤ Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) *
      |r - rd| ^ n + (n : ℝ) * ∫ x in |r - rd|..rd,
        Real.exp (-lamD * ((2 * betaRadius r rd) ^ (n - 1) * (r + rd - x))) * x ^ (n - 1) :=
    add_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (abs_nonneg _) n))
      (mul_nonneg (Nat.cast_nonneg n) (intervalIntegral.integral_nonneg
        (abs_sub_le_of_le_two_mul hr hle) fun x hx ↦
          mul_nonneg (Real.exp_pos _).le (pow_nonneg ((abs_nonneg _).trans hx.1) _)))
  have h1c_le : 1 - contactUpperBound1 n lamP lamD rd r ≤ 1 - contactCDF n lamP lamD rd r :=
    sub_le_sub_left (contactCDF_le_contactUpperBound1 hn hlamP hlamD hrd hr) 1
  have h1c_nonneg : 0 ≤ 1 - contactUpperBound1 n lamP lamD rd r :=
    sub_nonneg.mpr (contactUpperBound1_lt_one _ _ _ _ _).le
  rw [mul_assoc _ (rd ^ n)⁻¹, mul_assoc _ (rd ^ n)⁻¹]
  exact sub_le_sub_left (mul_le_mul h1c_le
    (mul_le_mul_of_nonneg_left hbr_le (by positivity))
    (mul_nonneg (by positivity) hbr_nonneg) (h1c_nonneg.trans h1c_le)) 1

/-- **Theorem 5 (lower bound)**: `nndLowerBound1 ≤ nndCDF` for all `0 ≤ r`, `0 < rd`, `0 < lamD`,
and `0 ≤ lamP`. -/
theorem nndLowerBound1_le_nndCDF {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd r : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) (hr : 0 ≤ r) :
    nndLowerBound1 n lamP lamD rd r ≤ nndCDF n lamP lamD rd r := by
  rcases lt_or_ge (2 * rd) r with hgt | hle
  · rw [nndLowerBound1_of_gt n lamP lamD hgt, nndCDF_eq_of_two_mul_lt hn lamP lamD hrd hgt]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (contactLowerBound1_le_contactCDF hn hlamP hlamD hrd hr) 1)
      (Real.exp_pos _).le) 1
  rw [nndLowerBound1_eq_integral hn lamP hlamD hrd hr hle,
    nndCDF_eq_split hn lamP lamD hrd.le hr]
  have hcont_lb : Continuous fun x ↦
      Real.exp (-(lamD * Metric.unitBallVolume n / 2 ^ n) * (r + rd - x) ^ n) * x ^ (n - 1) :=
    (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_const.sub continuous_id).pow n))).mul (continuous_pow (n - 1))
  have hint_le : ∫ x in |r - rd|..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) ≤
      ∫ x in |r - rd|..rd,
        Real.exp (-(lamD * Metric.unitBallVolume n / 2 ^ n) * (r + rd - x) ^ n) *
          x ^ (n - 1) :=
    intervalIntegral.integral_mono_on (abs_sub_le_of_le_two_mul hr hle)
      ((continuous_nndIntegrand n lamD rd r).intervalIntegrable _ _)
      (hcont_lb.intervalIntegrable _ _) fun x hx ↦
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
          rw [show -(lamD * Metric.unitBallVolume n / 2 ^ n) * (r + rd - x) ^ n =
            -lamD * (Metric.unitBallVolume n / 2 ^ n * (r + rd - x) ^ n) by ring]
          exact mul_le_mul_of_nonpos_left (ballInterVol_ge_inscribedBall hn hx.1
            (hx.2.trans (le_add_of_nonneg_left hr))) (neg_nonpos.mpr hlamD.le)))
          (pow_nonneg ((abs_nonneg _).trans hx.1) _)
  have hmul_le := mul_le_mul_of_nonneg_left hint_le (Nat.cast_nonneg n)
  have hbr_le : Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) * |r - rd| ^ n +
      (n : ℝ) * ∫ x in |r - rd|..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) ≤
      Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) * |r - rd| ^ n +
      (n : ℝ) * ∫ x in |r - rd|..rd,
        Real.exp (-(lamD * Metric.unitBallVolume n / 2 ^ n) * (r + rd - x) ^ n) *
          x ^ (n - 1) := by
    linarith
  have hbr_nonneg : 0 ≤ Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) *
      |r - rd| ^ n + (n : ℝ) * ∫ x in |r - rd|..rd,
        Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) :=
    add_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (abs_nonneg _) n))
      (mul_nonneg (Nat.cast_nonneg n) (intervalIntegral.integral_nonneg
        (abs_sub_le_of_le_two_mul hr hle) fun x hx ↦
          mul_nonneg (Real.exp_pos _).le (pow_nonneg ((abs_nonneg _).trans hx.1) _)))
  have h1c_le : 1 - contactCDF n lamP lamD rd r ≤ 1 - contactLowerBound1 n lamP lamD rd r :=
    sub_le_sub_left (contactLowerBound1_le_contactCDF hn hlamP hlamD hrd hr) 1
  have h1c_nonneg : 0 ≤ 1 - contactCDF n lamP lamD rd r :=
    sub_nonneg.mpr (contactCDF_lt_one _ _ _ _ _).le
  rw [mul_assoc _ (rd ^ n)⁻¹, mul_assoc _ (rd ^ n)⁻¹]
  exact sub_le_sub_left (mul_le_mul h1c_le
    (mul_le_mul_of_nonneg_left hbr_le (by positivity))
    (mul_nonneg (by positivity) hbr_nonneg) (h1c_nonneg.trans h1c_le)) 1

/-- Nonnegativity of `nndLowerBound1` for `1 ≤ n`, `0 ≤ lamP`, `0 < lamD, rd`, `0 ≤ r`. -/
theorem nndLowerBound1_nonneg {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd r : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) (hr : 0 ≤ r) :
    0 ≤ nndLowerBound1 n lamP lamD rd r := by
  have hc0 : 0 ≤ 1 - contactLowerBound1 n lamP lamD rd r :=
    sub_nonneg.mpr (contactLowerBound1_lt_one _ _ _ _ _).le
  have hc1 : 1 - contactLowerBound1 n lamP lamD rd r ≤ 1 :=
    sub_le_self _ (contactLowerBound1_nonneg hn hlamP hlamD hrd hr)
  rcases lt_or_ge (2 * rd) r with hgt | hle
  · rw [nndLowerBound1_of_gt n lamP lamD hgt, sub_nonneg]
    have hexp : Real.exp (-meanDaughterCount n lamD rd) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (meanDaughterCount_nonneg n hlamD.le hrd.le))
    exact (mul_le_mul hc1 hexp (Real.exp_pos _).le zero_le_one).trans_eq (mul_one 1)
  rw [nndLowerBound1_eq_integral hn lamP hlamD hrd hr hle, sub_nonneg]
  have hvn := (Metric.unitBallVolume_pos n).le
  have hnI := mul_integral_exp_neg_le_pow hn (abs_sub_le_of_le_two_mul hr hle)
    (abs_nonneg _) (f := fun x ↦ (lamD * Metric.unitBallVolume n / 2 ^ n) * (r + rd - x) ^ n)
    (by fun_prop) fun x hx ↦
      mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr (hx.2.trans
        (le_add_of_nonneg_left hr))) n)
  simp_rw [← neg_mul] at hnI
  have hexp_le : Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) ≤ 1 := by
    rw [Real.exp_le_one_iff, show -lamD * Metric.unitBallVolume n * betaRadius r rd ^ n =
      -(lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) by ring, neg_nonpos]
    exact mul_nonneg (mul_nonneg hlamD.le hvn) (pow_nonneg (betaRadius_nonneg hr hrd.le) n)
  have hbr_le : Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) * |r - rd| ^ n +
      (n : ℝ) * ∫ x in |r - rd|..rd,
        Real.exp (-(lamD * Metric.unitBallVolume n / 2 ^ n) * (r + rd - x) ^ n) *
          x ^ (n - 1) ≤ rd ^ n := by
    have hmul := mul_le_of_le_one_right (pow_nonneg (abs_nonneg (r - rd)) n) hexp_le
    linarith
  have hbr_nonneg : 0 ≤ Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) *
      |r - rd| ^ n + (n : ℝ) * ∫ x in |r - rd|..rd,
        Real.exp (-(lamD * Metric.unitBallVolume n / 2 ^ n) * (r + rd - x) ^ n) *
          x ^ (n - 1) :=
    add_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (abs_nonneg _) n))
      (mul_nonneg (Nat.cast_nonneg n) (intervalIntegral.integral_nonneg
        (abs_sub_le_of_le_two_mul hr hle) fun x hx ↦
          mul_nonneg (Real.exp_pos _).le (pow_nonneg ((abs_nonneg _).trans hx.1) _)))
  have hfrac : (rd ^ n)⁻¹ * (Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) *
      |r - rd| ^ n + (n : ℝ) * ∫ x in |r - rd|..rd,
        Real.exp (-(lamD * Metric.unitBallVolume n / 2 ^ n) * (r + rd - x) ^ n) *
          x ^ (n - 1)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hbr_le (by positivity)).trans_eq
      (inv_mul_cancel₀ (pow_ne_zero n hrd.ne'))
  rw [mul_assoc _ (rd ^ n)⁻¹]
  exact (mul_le_mul hc1 hfrac (mul_nonneg (by positivity) hbr_nonneg) zero_le_one).trans_eq
    (mul_one 1)

/-- Nonnegativity of `nndUpperBound1` for `1 ≤ n`, `0 ≤ lamP`, `0 < lamD, rd`, `0 ≤ r`. -/
theorem nndUpperBound1_nonneg {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd r : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) (hr : 0 ≤ r) :
    0 ≤ nndUpperBound1 n lamP lamD rd r :=
  (nndLowerBound1_nonneg hn hlamP hlamD hrd hr).trans
    ((nndLowerBound1_le_nndCDF hn hlamP hlamD hrd hr).trans
      (nndCDF_le_nndUpperBound1 hn hlamP hlamD hrd hr))

/-- Strict upper bound `nndLowerBound1 n lamP lamD rd r < 1`. -/
theorem nndLowerBound1_lt_one {n : ℕ} (hn : 1 ≤ n) (lamP : ℝ) {lamD rd r : ℝ}
    (hlamD : 0 < lamD) (hrd : 0 < rd) (hr : 0 ≤ r) :
    nndLowerBound1 n lamP lamD rd r < 1 := by
  have hc : 0 < 1 - contactLowerBound1 n lamP lamD rd r :=
    sub_pos.mpr (contactLowerBound1_lt_one _ _ _ _ _)
  rcases lt_or_ge (2 * rd) r with hgt | hle
  · rw [nndLowerBound1_of_gt n lamP lamD hgt, sub_lt_self_iff]
    exact mul_pos hc (Real.exp_pos _)
  rw [nndLowerBound1_eq_integral hn lamP hlamD hrd hr hle, sub_lt_self_iff,
    mul_assoc _ (rd ^ n)⁻¹]
  refine mul_pos hc (mul_pos (by positivity) ?_)
  rcases eq_or_lt_of_le (abs_nonneg (r - rd)) with h0 | hpos
  · have hlt : |r - rd| < rd := by linarith
    have hvn := (Metric.unitBallVolume_pos n).le
    have hint_pos := mul_integral_exp_neg_pow_pos hn hlt (abs_nonneg _)
      (M := (lamD * Metric.unitBallVolume n / 2 ^ n) * (r + rd) ^ n)
      (f := fun x ↦ (lamD * Metric.unitBallVolume n / 2 ^ n) * (r + rd - x) ^ n)
      (by fun_prop) fun x hx ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (sub_nonneg.mpr (hx.2.trans (le_add_of_nonneg_left hr)))
          (sub_le_self _ ((abs_nonneg _).trans hx.1)) n) (by positivity)
    simp_rw [← neg_mul] at hint_pos
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Real.exp_pos _).le (pow_nonneg (abs_nonneg _) n))
      hint_pos
  · exact add_pos_of_pos_of_nonneg (mul_pos (Real.exp_pos _) (pow_pos hpos n))
      (mul_nonneg (Nat.cast_nonneg n) (intervalIntegral.integral_nonneg
        (abs_sub_le_of_le_two_mul hr hle) fun x hx ↦
          mul_nonneg (Real.exp_pos _).le (pow_nonneg ((abs_nonneg _).trans hx.1) _)))

/-- Strict upper bound `nndUpperBound1 n lamP lamD rd r < 1`. -/
theorem nndUpperBound1_lt_one {n : ℕ} (hn : 1 ≤ n) (lamP : ℝ) {lamD rd r : ℝ}
    (hlamD : 0 < lamD) (hrd : 0 < rd) (hr : 0 ≤ r) :
    nndUpperBound1 n lamP lamD rd r < 1 := by
  have hc : 0 < 1 - contactUpperBound1 n lamP lamD rd r :=
    sub_pos.mpr (contactUpperBound1_lt_one _ _ _ _ _)
  rcases lt_or_ge (2 * rd) r with hgt | hle
  · rw [nndUpperBound1_of_gt n lamP lamD hgt, sub_lt_self_iff]
    exact mul_pos hc (Real.exp_pos _)
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [nndUpperBound1_of_le n lamP lamD hle]
    have hsum0 : ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - k) *
        ((n.factorial : ℝ) / (k.factorial : ℝ)) *
        (lamD * 2 ^ (n - 1) * betaRadius 0 rd ^ (n - 1)) ^ ((k : ℝ) - (n : ℝ)) *
        (Real.exp (-(lamD * 2 ^ (n - 1) * betaRadius 0 rd ^ (n - 1) * 0)) * rd ^ k -
          Real.exp (-(lamD * 2 ^ n * betaRadius 0 rd ^ n)) * |0 - rd| ^ k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : (k : ℝ) - (n : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (Nat.cast_injective.ne (Finset.mem_range.mp hk).ne)
      rcases eq_or_ne (n - 1) 0 with h1 | h1
      · have hk0 : k = 0 := by have := Finset.mem_range.mp hk; omega
        have hn1 : n = 1 := by omega
        subst hk0; subst hn1; simp [betaRadius_apply, min_eq_left hrd.le]
      · simp [betaRadius_apply, min_eq_left hrd.le, zero_pow h1, Real.zero_rpow hkn]
    rw [hsum0, add_zero, sub_lt_self_iff, betaRadius_apply, min_eq_left hrd.le, zero_sub,
      abs_neg, abs_of_pos hrd, zero_pow (by omega : n ≠ 0), mul_zero, Real.exp_zero,
      one_mul, mul_assoc _ (rd ^ n)⁻¹, inv_mul_cancel₀ (pow_ne_zero n hrd.ne'), mul_one]
    exact hc
  rw [nndUpperBound1_eq_integral hn lamP hlamD hrd hr_pos hle, sub_lt_self_iff,
    mul_assoc _ (rd ^ n)⁻¹]
  refine mul_pos hc (mul_pos (by positivity) ?_)
  rcases eq_or_lt_of_le (abs_nonneg (r - rd)) with h0 | hpos
  · have hlt : |r - rd| < rd := by linarith
    have hbr := betaRadius_nonneg hr hrd.le
    have hint_pos := mul_integral_exp_neg_pow_pos hn hlt (abs_nonneg _)
      (M := lamD * ((2 * betaRadius r rd) ^ (n - 1) * (r + rd)))
      (f := fun x ↦ lamD * ((2 * betaRadius r rd) ^ (n - 1) * (r + rd - x)))
      (by fun_prop) fun x hx ↦
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (sub_le_self _ ((abs_nonneg _).trans hx.1))
          (pow_nonneg (mul_nonneg zero_le_two hbr) _)) hlamD.le
    simp_rw [← neg_mul] at hint_pos
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Real.exp_pos _).le (pow_nonneg (abs_nonneg _) n))
      hint_pos
  · exact add_pos_of_pos_of_nonneg (mul_pos (Real.exp_pos _) (pow_pos hpos n))
      (mul_nonneg (Nat.cast_nonneg n) (intervalIntegral.integral_nonneg
        (abs_sub_le_of_le_two_mul hr hle) fun x hx ↦
          mul_nonneg (Real.exp_pos _).le (pow_nonneg ((abs_nonneg _).trans hx.1) _)))

/-! ### Second NND Upper Bound Counterexample and Repair -/

/-- **Second NND upper bound counterexample (`Arxiv_version_1.tex:405-408`, Section IV)**: at
`n = 1`, `lamP = 1`, `lamD = 1`, `rd = 1`, `r = 3`, the literal formula
`nndUpperBound2PaperFormula` is strictly less than `nndCDF`, refuting universal validity of
`nndUpperBound2PaperFormula` as an upper bound under all standing positivity hypotheses. -/
theorem erratum_secondNndUpperBound_formula_false :
    nndUpperBound2PaperFormula 1 1 1 1 3 < nndCDF 1 1 1 1 3 ∧
      ¬ (∀ n : ℕ, ∀ lamP lamD rd r : ℝ,
        1 ≤ n → 0 < lamP → 0 < lamD → 0 < rd → 0 < r →
          nndCDF n lamP lamD rd r ≤ nndUpperBound2PaperFormula n lamP lamD rd r) := by
  have hc_eq : contactUpperBound1 1 1 1 1 3 = contactCDF 1 1 1 1 3 := by
    rw [contactUpperBound1_eq_integral le_rfl 1 one_pos one_pos (by norm_num),
      contactCDF_eq_split le_rfl 1 1 zero_le_one (by norm_num)]
    have hint : ∫ x in |(3 : ℝ) - 1|..(3 + 1),
        Real.exp (-1 * ((2 * betaRadius 3 1) ^ (1 - 1) * (3 + 1 - x))) * x ^ (1 - 1) =
        ∫ x in |(3 : ℝ) - 1|..(3 + 1),
          Real.exp (-1 * ballInterVol 1 3 1 x) * x ^ (1 - 1) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : |(3 : ℝ) - 1| ≤ 3 + 1)] at hx
      have hx0 : 0 ≤ x := (abs_nonneg _).trans hx.1
      have hmin : 3 + 1 - x ≤ 2 * betaRadius 3 1 := by
        rw [betaRadius_apply]
        have habs : |(3 : ℝ) - 1| = 2 := by norm_num
        linarith [hx.1, min_eq_right (by norm_num : (1 : ℝ) ≤ 3)]
      rw [ballInterVol_one_of_le_add (by norm_num) zero_le_one hx0 hx.2,
        min_eq_left hmin, show 1 - 1 = 0 from rfl, pow_zero, one_mul]
    rw [hint]
  have hn_eq : nndCDF 1 1 1 1 3 =
      1 - (1 - contactUpperBound1 1 1 1 1 3) * Real.exp (-2) := by
    rw [nndCDF_eq_of_two_mul_le le_rfl 1 1 one_pos (by norm_num), hc_eq, meanDaughterCount_def,
      Metric.unitBallVolume_one]
    norm_num
  have hp_eq : nndUpperBound2PaperFormula 1 1 1 1 3 =
      1 - (1 - contactUpperBound1 1 1 1 1 3) * (1 - Real.exp (-2)) := by
    rw [nndUpperBound2PaperFormula_apply, Metric.unitBallVolume_one, betaRadius_apply]
    norm_num
  have hexp_lt : Real.exp (-2) < 1 - Real.exp (-2) := by
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have he2 : (2 : ℝ) < Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have hlt_half : Real.exp (-2) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2)]
      linarith
    linarith
  have hc1 : 0 < 1 - contactUpperBound1 1 1 1 1 3 :=
    sub_pos.mpr (contactUpperBound1_lt_one 1 1 1 1 3)
  have hstrict : nndUpperBound2PaperFormula 1 1 1 1 3 < nndCDF 1 1 1 1 3 := by
    rw [hp_eq, hn_eq]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left hexp_lt hc1) 1
  exact ⟨hstrict, fun h ↦
    not_le_of_gt hstrict (h 1 1 1 1 3 le_rfl one_pos one_pos one_pos (by norm_num))⟩

/-- Repaired second upper bound on the nearest-neighbor distance CDF: `nndCDF ≤ nndUpperBound2`
for all `1 ≤ n`, `0 ≤ lamP, lamD, r`, and `0 < rd`. -/
theorem nndCDF_le_nndUpperBound2 {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd r : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) (hr : 0 ≤ r) :
    nndCDF n lamP lamD rd r ≤ nndUpperBound2 n lamP lamD rd r := by
  have hint_ge : (rd ^ n / (n : ℝ)) *
      Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) ≤
      ∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul_pow : (n : ℝ) * ∫ x in (0 : ℝ)..rd, x ^ (n - 1) = rd ^ n := by
      rw [mul_intervalIntegral_pow hn 0 rd, zero_pow (by omega : n ≠ 0), sub_zero]
    have hpow : rd ^ n / (n : ℝ) = ∫ x in (0 : ℝ)..rd, x ^ (n - 1) := by
      rw [← hmul_pow, mul_div_cancel_left₀ _ hn0]
    rw [hpow, mul_comm, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hrd.le
      ((continuous_const.mul (continuous_pow (n - 1))).intervalIntegrable _ _)
      ((continuous_nndIntegrand n lamD rd r).intervalIntegrable _ _) fun x hx ↦ ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pow_nonneg hx.1 _)
    rw [show -lamD * Metric.unitBallVolume n * betaRadius r rd ^ n =
      -lamD * (Metric.unitBallVolume n * betaRadius r rd ^ n) by ring]
    exact mul_le_mul_of_nonpos_left (ballInterVol_le_ball hn hr hrd.le x) (neg_nonpos.mpr hlamD.le)
  have hfrac_ge : Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) ≤
      (n : ℝ) * (rd ^ n)⁻¹ *
        ∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrd0 : rd ^ n ≠ 0 := pow_ne_zero n hrd.ne'
    calc Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n)
        = (n : ℝ) * (rd ^ n)⁻¹ * ((rd ^ n / (n : ℝ)) *
            Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n)) := by
          field_simp [hn0, hrd0]
      _ ≤ (n : ℝ) * (rd ^ n)⁻¹ *
            ∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) :=
          mul_le_mul_of_nonneg_left hint_ge (by positivity)
  have h1c_le : 1 - contactUpperBound1 n lamP lamD rd r ≤ 1 - contactCDF n lamP lamD rd r :=
    sub_le_sub_left (contactCDF_le_contactUpperBound1 hn hlamP hlamD hrd hr) 1
  have h1c_nonneg : 0 ≤ 1 - contactUpperBound1 n lamP lamD rd r :=
    sub_nonneg.mpr (contactUpperBound1_lt_one _ _ _ _ _).le
  have hprod := mul_le_mul h1c_le hfrac_ge (Real.exp_pos _).le (h1c_nonneg.trans h1c_le)
  rw [nndCDF_apply, nndUpperBound2_apply]
  linarith

end Papers.arxiv_1909_11422

end
