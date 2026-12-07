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
public import Papers.arxiv_1909_11422.ContactDistance
public import Papers.arxiv_1909_11422.NearestNeighbor

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Contact and Nearest-Neighbor Distance PDFs for the Matérn Cluster Process

Formalizes Appendix F (`Analysis of the PDFs of Contact and Nearest Neighbor Distance`,
`Arxiv_version_1.tex:738-788`) of the $n$-dimensional Matérn cluster process paper under standard
Lean axioms: the exact contact distance PDF (`contactPDF`), the exact nearest-neighbor distance
PDF (`nndPDF`), parametric Leibniz differentiation theorems (`hasDerivAt_contactCDF`,
`hasDerivAt_nndCDF`), closed-form $r \ge 2 r_{\mathrm{d}}$ simplification
(`nndPDF_eq_of_two_mul_le`, `nndPDF_eq_of_two_mul_lt`), nonnegativity, total mass $1$ on
$(0, \infty)$, and Appendix E scaling.

## Main declarations

* `contactPDF`: exact contact distance PDF $f_{R_{\mathrm{C}}}(r)$.
* `nndPDF`: exact nearest-neighbor distance PDF $f_{R_{\mathrm{N}}}(r)$.
* `hasDerivAt_contactCDF`: Leibniz parametric differentiation proving
  `HasDerivAt (contactCDF n lamP lamD rd) (contactPDF n lamP lamD rd r) r` for $1 \le n$ and
  $r, r_{\mathrm{d}} > 0$.
* `hasDerivAt_nndCDF`: parametric differentiation proving
  `HasDerivAt (nndCDF n lamP lamD rd) (nndPDF n lamP lamD rd r) r` for $1 \le n$ and
  $r, r_{\mathrm{d}} > 0$.
* `nndPDF_eq_of_two_mul_le`, `nndPDF_eq_of_two_mul_lt`: $f_{R_{\mathrm{N}}}(r) =
  f_{R_{\mathrm{C}}}(r) e^{-m}$ when $r \ge 2 r_{\mathrm{d}}$ (and $r > 2 r_{\mathrm{d}}$).
* `integrableOn_Ioi_contactPDF`, `integral_Ioi_contactPDF`, `integrableOn_Ioi_nndPDF`,
  `integral_Ioi_nndPDF`: unit total mass on $(0, \infty)$ under positive parameters.
* `contactPDF_scaling`, `nndPDF_scaling`: scaling under
  `(lamP * k ^ n, lamD * k ^ n, rd / k, r / k)`.

## Source correspondence (`Arxiv_version_1.tex`)

* `739-758` (Appendix F, Eq. (16)): `contactPDF`, `hasDerivAt_contactCDF`.
* `767-788` (Appendix F): `nndPDF`, `hasDerivAt_nndCDF`, `nndPDF_eq_of_two_mul_le`,
  `nndPDF_eq_of_two_mul_lt`.

## Formalization Notes

None for Appendix F (`contactPDF` and `nndPDF` hold verbatim; in line 746, `dx` is omitted inside
the derivative bracket before appearing in lines 749-758).
-/

public section

noncomputable section

namespace Papers.arxiv_1909_11422

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Exact PDF Definitions -/

/-- Exact contact distance probability density function $f_{R_{\mathrm{C}}}(r)$ of an
$n$-dimensional Matérn cluster process (`Arxiv_version_1.tex:756-757`). -/
def contactPDF (n : ℕ) (lamP lamD rd r : ℝ) : ℝ :=
  (n : ℝ) * Metric.unitBallVolume n * lamP * lamD *
    Real.exp (-Metric.unitBallVolume n * (n : ℝ) * lamP *
      ∫ x in (0 : ℝ)..(r + rd),
        (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)) *
    ∫ x in (0 : ℝ)..(r + rd),
      sphereSliceArea n rd x r * Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1)

/-- Definitional equality for `contactPDF`. -/
theorem contactPDF_def : contactPDF = fun (n : ℕ) (lamP lamD rd r : ℝ) ↦
    (n : ℝ) * Metric.unitBallVolume n * lamP * lamD *
      Real.exp (-Metric.unitBallVolume n * (n : ℝ) * lamP *
        ∫ x in (0 : ℝ)..(r + rd),
          (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)) *
      ∫ x in (0 : ℝ)..(r + rd),
        sphereSliceArea n rd x r * Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) := by
  rfl

/-- Evaluation lemma for `contactPDF`. -/
@[simp, grind =] theorem contactPDF_apply (n : ℕ) (lamP lamD rd r : ℝ) :
    contactPDF n lamP lamD rd r =
      (n : ℝ) * Metric.unitBallVolume n * lamP * lamD *
        Real.exp (-Metric.unitBallVolume n * (n : ℝ) * lamP *
          ∫ x in (0 : ℝ)..(r + rd),
            (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)) *
        ∫ x in (0 : ℝ)..(r + rd),
          sphereSliceArea n rd x r * Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) := by
  rfl

/-- Exact nearest-neighbor distance probability density function $f_{R_{\mathrm{N}}}(r)$ of an
$n$-dimensional Matérn cluster process (`Arxiv_version_1.tex:776-787`). -/
def nndPDF (n : ℕ) (lamP lamD rd r : ℝ) : ℝ :=
  (n : ℝ) * contactPDF n lamP lamD rd r * (rd ^ n)⁻¹ *
    (∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1)) +
  (n : ℝ) * lamD * (1 - contactCDF n lamP lamD rd r) * (rd ^ n)⁻¹ *
    (∫ x in (0 : ℝ)..rd,
      sphereSliceArea n rd x r * Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1))

/-- Definitional equality for `nndPDF`. -/
theorem nndPDF_def : nndPDF = fun (n : ℕ) (lamP lamD rd r : ℝ) ↦
    (n : ℝ) * contactPDF n lamP lamD rd r * (rd ^ n)⁻¹ *
      (∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1)) +
    (n : ℝ) * lamD * (1 - contactCDF n lamP lamD rd r) * (rd ^ n)⁻¹ *
      (∫ x in (0 : ℝ)..rd,
        sphereSliceArea n rd x r * Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1)) := by
  rfl

/-- Evaluation lemma for `nndPDF`. -/
@[simp, grind =] theorem nndPDF_apply (n : ℕ) (lamP lamD rd r : ℝ) :
    nndPDF n lamP lamD rd r =
      (n : ℝ) * contactPDF n lamP lamD rd r * (rd ^ n)⁻¹ *
        (∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1)) +
      (n : ℝ) * lamD * (1 - contactCDF n lamP lamD rd r) * (rd ^ n)⁻¹ *
        (∫ x in (0 : ℝ)..rd,
          sphereSliceArea n rd x r * Real.exp (-lamD * ballInterVol n r rd x) *
            x ^ (n - 1)) := by
  rfl

/-! ### Helper Lemmas on `sphereSliceArea` and Parametric Differentiation -/

private lemma sphereSliceArea_of_add_le (n : ℕ) {rd x r : ℝ} (hx : 0 ≤ x)
    (hadd : r + rd ≤ x) : sphereSliceArea n rd x r = 0 := by
  by_cases hn : 1 ≤ n
  · rw [sphereSliceArea_of_one_le hn]
    have hdisj : Metric.ball (x • axisUnitVec n hn) rd ∩
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r = ∅ := by
      ext y; simp only [mem_inter_iff, mem_ball, mem_sphere, dist_zero_right,
        mem_empty_iff_false, iff_false, not_and]
      intro hy1 hy2
      have hdist : dist (0 : EuclideanSpace ℝ (Fin n)) (x • axisUnitVec n hn) = x := by
        rw [dist_zero_smul_axisUnitVec, abs_of_nonneg hx]
      linarith [dist_triangle (0 : EuclideanSpace ℝ (Fin n)) y (x • axisUnitVec n hn),
        dist_zero_left y]
    rw [hdisj, measureReal_empty]
  · simp [show n = 0 by omega]

private lemma sphereSliceArea_of_le_sub (n : ℕ) {rd x r : ℝ} (hrd : 0 ≤ rd)
    (hx0 : 0 ≤ x) (hx : x ≤ rd) (hr : 2 * rd ≤ r) : sphereSliceArea n rd x r = 0 := by
  by_cases hn : 1 ≤ n
  · rw [sphereSliceArea_of_one_le hn]
    have hdisj : Metric.ball (x • axisUnitVec n hn) rd ∩
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r = ∅ := by
      ext y; simp only [mem_inter_iff, mem_ball, mem_sphere, dist_zero_right,
        mem_empty_iff_false, iff_false, not_and]
      intro hy1 hy2
      have hdist : dist (0 : EuclideanSpace ℝ (Fin n)) (x • axisUnitVec n hn) = |x| :=
        dist_zero_smul_axisUnitVec n hn x
      have hx_abs : |x| ≤ rd := abs_le.mpr ⟨by linarith, hx⟩
      have h0y : dist (0 : EuclideanSpace ℝ (Fin n)) y = r := by rw [dist_zero_left, hy2]
      linarith [dist_triangle (0 : EuclideanSpace ℝ (Fin n)) (x • axisUnitVec n hn) y,
        dist_comm y (x • axisUnitVec n hn)]
    rw [hdisj, measureReal_empty]
  · simp [show n = 0 by omega]

private lemma measurable_sphereSliceArea {n : ℕ} (hn : 1 ≤ n) (rd : ℝ) {r : ℝ} (hr : 0 < r) :
    Measurable fun x ↦ sphereSliceArea n rd x r := by
  let E := EuclideanSpace ℝ (Fin n)
  let e₀ := axisUnitVec n hn
  let μs : Measure E := (μHE[n - 1] : Measure E).restrict (Metric.sphere (0 : E) r)
  have hfin : μs Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    have hsph := TauCeti.euclideanHausdorffMeasure_sphere (0 : E) hr
    rw [finrank_euclideanSpace_fin] at hsph
    rw [hsph]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) measure_ball_lt_top)
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have : IsFiniteMeasure μs := ⟨hfin⟩
  let T : Set (ℝ × E) := {q | dist q.2 (q.1 • e₀) < rd}
  have hT_open : IsOpen T :=
    isOpen_lt (continuous_snd.dist (continuous_fst.smul continuous_const)) continuous_const
  have hmeas_int : Measurable fun x : ℝ ↦ ∫⁻ y : E, T.indicator (1 : ℝ × E → ℝ≥0∞) (x, y) ∂μs :=
    (measurable_const.indicator hT_open.measurableSet).lintegral_prod_right'
  have heq : (fun x ↦ sphereSliceArea n rd x r) =
      fun x ↦ (∫⁻ y : E, T.indicator (1 : ℝ × E → ℝ≥0∞) (x, y) ∂μs).toReal := by
    ext x
    have hind : (fun y : E ↦ T.indicator (1 : ℝ × E → ℝ≥0∞) (x, y)) =
        (Metric.ball (x • e₀) rd).indicator 1 := by
      ext y; by_cases h : dist y (x • e₀) < rd <;> simp [T, h, Metric.mem_ball]
    rw [hind, lintegral_indicator_one Metric.isOpen_ball.measurableSet,
      Measure.restrict_apply Metric.isOpen_ball.measurableSet, sphereSliceArea_of_one_le hn,
      Measure.real_def]
  rw [heq]
  exact hmeas_int.ennreal_toReal

private lemma continuous_contactIntegrand (n : ℕ) (lamD rd r : ℝ) :
    Continuous fun x ↦ (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1) :=
  (continuous_const.sub (Real.continuous_exp.comp
    (continuous_const.mul (continuous_ballInterVol_dist n r rd)))).mul (continuous_pow (n - 1))

private lemma continuous_nndIntegrand (n : ℕ) (lamD rd r : ℝ) :
    Continuous fun x ↦ Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) :=
  (Real.continuous_exp.comp (continuous_const.mul (continuous_ballInterVol_dist n r rd))).mul
    (continuous_pow (n - 1))

private lemma abs_exp_sub_exp_le {M a b : ℝ} (ha : a ∈ Icc (-M) M) (hb : b ∈ Icc (-M) M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  let K : ℝ≥0 := ⟨Real.exp M, (Real.exp_pos M).le⟩
  have hlip : LipschitzOnWith K Real.exp (Icc (-M) M) :=
    (convex_Icc (-M) M).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) fun u hu ↦ by
        change (‖Real.exp u‖₊ : ℝ) ≤ (K : ℝ)
        rw [coe_nnNorm, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr hu.2
  have hdist := hlip.dist_le_mul a ha b hb
  rw [Real.dist_eq, Real.dist_eq] at hdist
  exact hdist

private lemma ballInterVol_le_right {n : ℕ} (hn : 1 ≤ n) (ρ : ℝ) {rd : ℝ} (hrd : 0 ≤ rd)
    (x : ℝ) : ballInterVol n ρ rd x ≤ Metric.unitBallVolume n * rd ^ n := by
  rcases le_total ρ 0 with hρ | hρ
  · rw [ballInterVol_of_nonpos_left hρ rd x]
    exact mul_nonneg (Metric.unitBallVolume_pos n).le (pow_nonneg hrd n)
  · exact (ballInterVol_le_ball hn hρ hrd x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (betaRadius_nonneg hρ hrd) (betaRadius_le_right ρ rd) n)
      (Metric.unitBallVolume_pos n).le)

private lemma neg_mul_ballInterVol_mem_Icc {n : ℕ} (hn : 1 ≤ n) (lamD ρ : ℝ) {rd : ℝ}
    (hrd : 0 ≤ rd) (x : ℝ) :
    -lamD * ballInterVol n ρ rd x ∈
      Icc (-(|lamD| * (Metric.unitBallVolume n * rd ^ n)))
        (|lamD| * (Metric.unitBallVolume n * rd ^ n)) := by
  rw [mem_Icc, ← abs_le, abs_mul, abs_neg, abs_of_nonneg (ballInterVol_nonneg n ρ rd x)]
  exact mul_le_mul_of_nonneg_left (ballInterVol_le_right hn ρ hrd x) (abs_nonneg lamD)

private lemma lipschitzOnWith_exp_neg_mul_ballInterVol {n : ℕ} (hn : 1 ≤ n) (lamD : ℝ)
    {rd R : ℝ} (hrd : 0 ≤ rd) (hR : 0 ≤ R) (x : ℝ) :
    LipschitzOnWith
      (Real.nnabs (Real.exp (|lamD| * (Metric.unitBallVolume n * rd ^ n)) * |lamD| *
        ((n : ℝ) * Metric.unitBallVolume n * R ^ (n - 1))))
      (fun ρ ↦ Real.exp (-lamD * ballInterVol n ρ rd x)) (Icc 0 R) := by
  let M : ℝ := |lamD| * (Metric.unitBallVolume n * rd ^ n)
  let L : ℝ := (n : ℝ) * Metric.unitBallVolume n * R ^ (n - 1)
  have hω : 0 ≤ Metric.unitBallVolume n := (Metric.unitBallVolume_pos n).le
  have hC : 0 ≤ Real.exp M * |lamD| * L := by positivity
  refine LipschitzOnWith.of_dist_le_mul fun ρ₁ hρ₁ ρ₂ hρ₂ ↦ ?_
  rw [Real.coe_nnabs, abs_of_nonneg hC, Real.dist_eq, Real.dist_eq]
  have hexp := abs_exp_sub_exp_le (neg_mul_ballInterVol_mem_Icc hn lamD ρ₁ hrd x)
    (neg_mul_ballInterVol_mem_Icc hn lamD ρ₂ hrd x)
  have hvol := by simpa only [abs_sub_comm] using ballInterVol_abs_sub_le hn hρ₂ hρ₁ rd x
  calc |Real.exp (-lamD * ballInterVol n ρ₁ rd x) - Real.exp (-lamD * ballInterVol n ρ₂ rd x)|
      ≤ Real.exp M * |-lamD * ballInterVol n ρ₁ rd x - (-lamD * ballInterVol n ρ₂ rd x)| := hexp
    _ = Real.exp M * (|lamD| * |ballInterVol n ρ₁ rd x - ballInterVol n ρ₂ rd x|) := by
        rw [← mul_sub, abs_mul, abs_neg]
    _ ≤ Real.exp M * (|lamD| * (L * |ρ₁ - ρ₂|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvol (abs_nonneg lamD))
          (Real.exp_pos M).le
    _ = Real.exp M * |lamD| * L * |ρ₁ - ρ₂| := by ring

private lemma hasDerivAt_integral_contact_inner {n : ℕ} (hn : 1 ≤ n) (lamD : ℝ) {rd r : ℝ}
    (hrd : 0 < rd) (hr : 0 < r) :
    HasDerivAt
      (fun ρ ↦ ∫ x in (0 : ℝ)..(ρ + rd),
        (1 - Real.exp (-lamD * ballInterVol n ρ rd x)) * x ^ (n - 1))
      (lamD * ∫ x in (0 : ℝ)..(r + rd),
        sphereSliceArea n rd x r * Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1)) r := by
  let ε : ℝ := min (r / 2) (1 / 2)
  have hε : 0 < ε := lt_min (half_pos hr) (by norm_num)
  let s : Set ℝ := Metric.ball r ε
  let R : ℝ := r + 1 + rd
  have hR : 0 ≤ R := by linarith
  have hs_sub : s ⊆ Icc 0 R := fun ρ hρ ↦ by
    have hlt := abs_lt.mp (by simpa [s, Metric.mem_ball, Real.dist_eq] using hρ : |ρ - r| < ε)
    exact ⟨by linarith [min_le_left (r / 2) (1 / 2)], by linarith [min_le_right (r / 2) (1 / 2)]⟩
  have hρ_add_le (ρ : ℝ) (hρ : ρ ∈ s) : 0 ≤ ρ + rd ∧ ρ + rd ≤ R := by
    have hlt := abs_lt.mp (by simpa [s, Metric.mem_ball, Real.dist_eq] using hρ : |ρ - r| < ε)
    exact ⟨by linarith [min_le_left (r / 2) (1 / 2)], by linarith [min_le_right (r / 2) (1 / 2)]⟩
  let F : ℝ → ℝ → ℝ := fun ρ x ↦ (1 - Real.exp (-lamD * ballInterVol n ρ rd x)) * x ^ (n - 1)
  let F' : ℝ → ℝ := fun x ↦
    lamD * sphereSliceArea n rd x r * Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1)
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioc 0 R)
  have hF_meas : ∀ᶠ ρ in 𝓝 r, AEStronglyMeasurable (F ρ) μ :=
    Eventually.of_forall fun ρ ↦ (continuous_contactIntegrand n lamD rd ρ).aestronglyMeasurable
  have hF_int : Integrable (F r) μ :=
    ((continuous_contactIntegrand n lamD rd r).continuousOn.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hF'_meas : AEStronglyMeasurable F' μ :=
    (((measurable_const.mul (measurable_sphereSliceArea hn rd hr)).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_ballInterVol_dist n r rd))).measurable).mul
      (continuous_pow (n - 1)).measurable).aestronglyMeasurable
  let C : ℝ := Real.exp (|lamD| * (Metric.unitBallVolume n * rd ^ n)) * |lamD| *
    ((n : ℝ) * Metric.unitBallVolume n * R ^ (n - 1)) * R ^ (n - 1)
  have hω : 0 ≤ Metric.unitBallVolume n := (Metric.unitBallVolume_pos n).le
  have hC : 0 ≤ C := by positivity
  have h_lipsch : ∀ᵐ x ∂μ, LipschitzOnWith (Real.nnabs C) (F · x) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    refine LipschitzOnWith.of_dist_le_mul fun ρ₁ hρ₁ ρ₂ hρ₂ ↦ ?_
    have hlip := (lipschitzOnWith_exp_neg_mul_ballInterVol hn lamD hrd.le hR x).dist_le_mul
      ρ₁ (hs_sub hρ₁) ρ₂ (hs_sub hρ₂)
    rw [Real.coe_nnabs, abs_of_nonneg hC, Real.dist_eq, Real.dist_eq]
    have hx_pow : 0 ≤ x ^ (n - 1) ∧ x ^ (n - 1) ≤ R ^ (n - 1) :=
      ⟨pow_nonneg hx.1.le _, pow_le_pow_left₀ hx.1.le hx.2 _⟩
    have hF_diff : |F ρ₁ x - F ρ₂ x| =
        |Real.exp (-lamD * ballInterVol n ρ₁ rd x) -
          Real.exp (-lamD * ballInterVol n ρ₂ rd x)| * x ^ (n - 1) := by
      dsimp only [F]
      rw [show (1 - Real.exp (-lamD * ballInterVol n ρ₁ rd x)) * x ^ (n - 1) -
          (1 - Real.exp (-lamD * ballInterVol n ρ₂ rd x)) * x ^ (n - 1) =
        -(Real.exp (-lamD * ballInterVol n ρ₁ rd x) -
          Real.exp (-lamD * ballInterVol n ρ₂ rd x)) * x ^ (n - 1) by ring,
        abs_mul, abs_neg, abs_of_nonneg hx_pow.1]
    rw [hF_diff]
    rw [Real.coe_nnabs, abs_of_nonneg (by positivity), Real.dist_eq, Real.dist_eq] at hlip
    calc |Real.exp (-lamD * ballInterVol n ρ₁ rd x) -
            Real.exp (-lamD * ballInterVol n ρ₂ rd x)| * x ^ (n - 1)
        ≤ (Real.exp (|lamD| * (Metric.unitBallVolume n * rd ^ n)) * |lamD| *
            ((n : ℝ) * Metric.unitBallVolume n * R ^ (n - 1)) * |ρ₁ - ρ₂|) * R ^ (n - 1) :=
          mul_le_mul hlip hx_pow.2 hx_pow.1 (by positivity)
      _ = C * |ρ₁ - ρ₂| := by dsimp only [C]; ring
  have hbound_int : Integrable (fun _ : ℝ ↦ C) μ :=
    integrableOn_const (by simp : volume (Ioc (0 : ℝ) R) < ∞).ne
  have h_diff : ∀ᵐ x ∂μ, HasDerivAt (F · x) (F' x) r := by
    have hne1 : ∀ᵐ x ∂μ, x ≠ |r - rd| :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton |r - rd|))
    have hne2 : ∀ᵐ x ∂μ, x ≠ r + rd :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (r + rd)))
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1, hne2] with x hx h1 h2
    have hV := hasDerivAt_ballInterVol_of_ne hn hr hrd hx.1 h1 h2
    have hexp := (hV.const_mul (-lamD)).exp
    have h1sub := (hasDerivAt_const r (1 : ℝ)).fun_sub hexp
    refine (h1sub.mul_const (x ^ (n - 1))).congr_deriv ?_
    dsimp only [F']
    ring
  obtain ⟨hF'_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_lip
    (Metric.ball_mem_nhds r hε) hF_meas hF_int hF'_meas h_lipsch hbound_int h_diff
  have heq : (fun ρ ↦ ∫ x in Ioc (0 : ℝ) R, F ρ x) =ᶠ[𝓝 r]
      fun ρ ↦ ∫ x in (0 : ℝ)..(ρ + rd), F ρ x := by
    filter_upwards [Metric.ball_mem_nhds r hε] with ρ hρ
    obtain ⟨hlo, hhi⟩ := hρ_add_le ρ hρ
    have htail : ∫ x in (ρ + rd)..R, F ρ x = 0 := by
      rw [intervalIntegral.integral_of_le hhi]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      dsimp only [F]
      rw [ballInterVol_of_add_le hx.1.le]
      simp
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((continuous_contactIntegrand n lamD rd ρ).intervalIntegrable (μ := volume) 0 (ρ + rd))
      ((continuous_contactIntegrand n lamD rd ρ).intervalIntegrable (μ := volume) (ρ + rd) R)
    change (∫ x in (0 : ℝ)..(ρ + rd), F ρ x) + ∫ x in (ρ + rd)..R, F ρ x =
      ∫ x in (0 : ℝ)..R, F ρ x at hadd
    rw [htail, add_zero] at hadd
    rw [← intervalIntegral.integral_of_le hR, hadd]
  have hF'_eq : ∫ x in Ioc (0 : ℝ) R, F' x = lamD * ∫ x in (0 : ℝ)..(r + rd),
      sphereSliceArea n rd x r * Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) := by
    have hlo : 0 ≤ r + rd := by linarith
    have hhi : r + rd ≤ R := by dsimp only [R]; linarith
    have hF'_on : IntegrableOn F' (Ioc 0 R) volume := hF'_int
    have hI1 : IntervalIntegrable F' volume 0 (r + rd) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hlo).mpr
        (hF'_on.mono_set (Ioc_subset_Ioc_right hhi))
    have hI2 : IntervalIntegrable F' volume (r + rd) R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hhi).mpr
        (hF'_on.mono_set (Ioc_subset_Ioc_left hlo))
    have htail : ∫ x in (r + rd)..R, F' x = 0 := by
      rw [intervalIntegral.integral_of_le hhi]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      dsimp only [F']
      rw [sphereSliceArea_of_add_le n (hlo.trans hx.1.le) hx.1.le]
      simp
    rw [← intervalIntegral.integral_of_le hR,
      ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, htail, add_zero,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [F']
    ring
  rw [hF'_eq] at hderiv
  exact hderiv.congr_of_eventuallyEq heq.symm

/-! ### Differentiability of `contactCDF` and `nndCDF` (Appendix F) -/

/-- **Appendix F (Contact PDF derivative, Eq. (16))**: For `1 ≤ n`, `0 < rd`, and `0 < r`,
`contactPDF` is the derivative of `contactCDF` with respect to `r`. -/
theorem hasDerivAt_contactCDF {n : ℕ} (hn : 1 ≤ n) (lamP lamD : ℝ) {rd r : ℝ}
    (hrd : 0 < rd) (hr : 0 < r) :
    HasDerivAt (contactCDF n lamP lamD rd) (contactPDF n lamP lamD rd r) r := by
  have hinner := hasDerivAt_integral_contact_inner hn lamD hrd hr
  have hexp := (hinner.const_mul (-Metric.unitBallVolume n * (n : ℝ) * lamP)).exp
  have heq : ∀ ρ, contactCDF n lamP lamD rd ρ =
      1 - Real.exp (-Metric.unitBallVolume n * (n : ℝ) * lamP *
        ∫ x in (0 : ℝ)..(ρ + rd),
          (1 - Real.exp (-lamD * ballInterVol n ρ rd x)) * x ^ (n - 1)) :=
    fun ρ ↦ contactCDF_apply n lamP lamD rd ρ
  refine (((hasDerivAt_const r (1 : ℝ)).fun_sub hexp).congr_of_eventuallyEq
    (Eventually.of_forall heq)).congr_deriv ?_
  rw [contactPDF_apply]
  ring

/-- For `1 ≤ n`, `0 < rd`, and `0 < r`, `contactCDF` is differentiable at `r`. -/
theorem differentiableAt_contactCDF {n : ℕ} (hn : 1 ≤ n) (lamP lamD : ℝ) {rd r : ℝ}
    (hrd : 0 < rd) (hr : 0 < r) : DifferentiableAt ℝ (contactCDF n lamP lamD rd) r :=
  (hasDerivAt_contactCDF hn lamP lamD hrd hr).differentiableAt

/-- For `1 ≤ n`, `0 < rd`, and `0 < r`, `deriv (contactCDF n lamP lamD rd) r` equals
`contactPDF n lamP lamD rd r`. -/
theorem deriv_contactCDF {n : ℕ} (hn : 1 ≤ n) (lamP lamD : ℝ) {rd r : ℝ}
    (hrd : 0 < rd) (hr : 0 < r) :
    deriv (contactCDF n lamP lamD rd) r = contactPDF n lamP lamD rd r :=
  (hasDerivAt_contactCDF hn lamP lamD hrd hr).deriv

private lemma hasDerivAt_integral_nnd_inner {n : ℕ} (hn : 1 ≤ n) (lamD : ℝ) {rd r : ℝ}
    (hrd : 0 < rd) (hr : 0 < r) :
    HasDerivAt
      (fun ρ ↦ ∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n ρ rd x) * x ^ (n - 1))
      (-lamD * ∫ x in (0 : ℝ)..rd,
        sphereSliceArea n rd x r * Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1)) r := by
  let ε : ℝ := min (r / 2) (1 / 2)
  have hε : 0 < ε := lt_min (half_pos hr) (by norm_num)
  let s : Set ℝ := Metric.ball r ε
  let R : ℝ := r + 1
  have hR : 0 ≤ R := by linarith
  have hs_sub : s ⊆ Icc 0 R := fun ρ hρ ↦ by
    have hlt := abs_lt.mp (by simpa [s, Metric.mem_ball, Real.dist_eq] using hρ : |ρ - r| < ε)
    exact ⟨by linarith [min_le_left (r / 2) (1 / 2)], by linarith [min_le_right (r / 2) (1 / 2)]⟩
  let G : ℝ → ℝ → ℝ := fun ρ x ↦ Real.exp (-lamD * ballInterVol n ρ rd x) * x ^ (n - 1)
  let G' : ℝ → ℝ := fun x ↦
    -lamD * sphereSliceArea n rd x r * Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1)
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioc 0 rd)
  have hG_meas : ∀ᶠ ρ in 𝓝 r, AEStronglyMeasurable (G ρ) μ :=
    Eventually.of_forall fun ρ ↦ (continuous_nndIntegrand n lamD rd ρ).aestronglyMeasurable
  have hG_int : Integrable (G r) μ :=
    ((continuous_nndIntegrand n lamD rd r).continuousOn.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hG'_meas : AEStronglyMeasurable G' μ :=
    (((measurable_const.mul (measurable_sphereSliceArea hn rd hr)).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_ballInterVol_dist n r rd))).measurable).mul
      (continuous_pow (n - 1)).measurable).aestronglyMeasurable
  let C : ℝ := Real.exp (|lamD| * (Metric.unitBallVolume n * rd ^ n)) * |lamD| *
    ((n : ℝ) * Metric.unitBallVolume n * R ^ (n - 1)) * rd ^ (n - 1)
  have hω : 0 ≤ Metric.unitBallVolume n := (Metric.unitBallVolume_pos n).le
  have hC : 0 ≤ C := by positivity
  have h_lipsch : ∀ᵐ x ∂μ, LipschitzOnWith (Real.nnabs C) (G · x) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    refine LipschitzOnWith.of_dist_le_mul fun ρ₁ hρ₁ ρ₂ hρ₂ ↦ ?_
    have hlip := (lipschitzOnWith_exp_neg_mul_ballInterVol hn lamD hrd.le hR x).dist_le_mul
      ρ₁ (hs_sub hρ₁) ρ₂ (hs_sub hρ₂)
    rw [Real.coe_nnabs, abs_of_nonneg hC, Real.dist_eq, Real.dist_eq]
    have hx_pow : 0 ≤ x ^ (n - 1) ∧ x ^ (n - 1) ≤ rd ^ (n - 1) :=
      ⟨pow_nonneg hx.1.le _, pow_le_pow_left₀ hx.1.le hx.2 _⟩
    have hG_diff : |G ρ₁ x - G ρ₂ x| =
        |Real.exp (-lamD * ballInterVol n ρ₁ rd x) -
          Real.exp (-lamD * ballInterVol n ρ₂ rd x)| * x ^ (n - 1) := by
      dsimp only [G]
      rw [← sub_mul, abs_mul, abs_of_nonneg hx_pow.1]
    rw [hG_diff]
    rw [Real.coe_nnabs, abs_of_nonneg (by positivity), Real.dist_eq, Real.dist_eq] at hlip
    calc |Real.exp (-lamD * ballInterVol n ρ₁ rd x) -
            Real.exp (-lamD * ballInterVol n ρ₂ rd x)| * x ^ (n - 1)
        ≤ (Real.exp (|lamD| * (Metric.unitBallVolume n * rd ^ n)) * |lamD| *
            ((n : ℝ) * Metric.unitBallVolume n * R ^ (n - 1)) * |ρ₁ - ρ₂|) * rd ^ (n - 1) :=
          mul_le_mul hlip hx_pow.2 hx_pow.1 (by positivity)
      _ = C * |ρ₁ - ρ₂| := by dsimp only [C]; ring
  have hbound_int : Integrable (fun _ : ℝ ↦ C) μ :=
    integrableOn_const (by simp : volume (Ioc (0 : ℝ) rd) < ∞).ne
  have h_diff : ∀ᵐ x ∂μ, HasDerivAt (G · x) (G' x) r := by
    have hne1 : ∀ᵐ x ∂μ, x ≠ |r - rd| :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton |r - rd|))
    have hne2 : ∀ᵐ x ∂μ, x ≠ r + rd :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (r + rd)))
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1, hne2] with x hx h1 h2
    have hV := hasDerivAt_ballInterVol_of_ne hn hr hrd hx.1 h1 h2
    have hexp := (hV.const_mul (-lamD)).exp
    refine (hexp.mul_const (x ^ (n - 1))).congr_deriv ?_
    dsimp only [G']
    ring
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_lip
    (Metric.ball_mem_nhds r hε) hG_meas hG_int hG'_meas h_lipsch hbound_int h_diff
  have heq : (fun ρ ↦ ∫ x in Ioc (0 : ℝ) rd, G ρ x) =
      fun ρ ↦ ∫ x in (0 : ℝ)..rd, G ρ x := by
    ext ρ; rw [intervalIntegral.integral_of_le hrd.le]
  have hG'_eq : ∫ x in Ioc (0 : ℝ) rd, G' x = -lamD * ∫ x in (0 : ℝ)..rd,
      sphereSliceArea n rd x r * Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) := by
    rw [← intervalIntegral.integral_of_le hrd.le, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [G']
    ring
  rw [heq, hG'_eq] at hderiv
  exact hderiv

/-- **Appendix F (Nearest-neighbor PDF derivative)**: For `1 ≤ n`, `0 < rd`, and `0 < r`, `nndPDF`
is the derivative of `nndCDF` with respect to `r`. -/
theorem hasDerivAt_nndCDF {n : ℕ} (hn : 1 ≤ n) (lamP lamD : ℝ) {rd r : ℝ}
    (hrd : 0 < rd) (hr : 0 < r) :
    HasDerivAt (nndCDF n lamP lamD rd) (nndPDF n lamP lamD rd r) r := by
  have hc := hasDerivAt_contactCDF hn lamP lamD hrd hr
  have hi := hasDerivAt_integral_nnd_inner hn lamD hrd hr
  have h1c : HasDerivAt (fun ρ ↦ 1 - contactCDF n lamP lamD rd ρ) (-contactPDF n lamP lamD rd r)
      r := by simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub hc
  have hprod := (h1c.mul_const ((n : ℝ) * (rd ^ n)⁻¹)).fun_mul hi
  have heq : ∀ ρ, nndCDF n lamP lamD rd ρ =
      1 - (1 - contactCDF n lamP lamD rd ρ) * ((n : ℝ) * (rd ^ n)⁻¹) *
        ∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n ρ rd x) * x ^ (n - 1) :=
    fun ρ ↦ by rw [nndCDF_apply]; ring
  refine (((hasDerivAt_const r (1 : ℝ)).fun_sub hprod).congr_of_eventuallyEq
    (Eventually.of_forall heq)).congr_deriv ?_
  rw [nndPDF_apply]
  ring

/-- For `1 ≤ n`, `0 < rd`, and `0 < r`, `nndCDF` is differentiable at `r`. -/
theorem differentiableAt_nndCDF {n : ℕ} (hn : 1 ≤ n) (lamP lamD : ℝ) {rd r : ℝ}
    (hrd : 0 < rd) (hr : 0 < r) : DifferentiableAt ℝ (nndCDF n lamP lamD rd) r :=
  (hasDerivAt_nndCDF hn lamP lamD hrd hr).differentiableAt

/-- For `1 ≤ n`, `0 < rd`, and `0 < r`, `deriv (nndCDF n lamP lamD rd) r` equals
`nndPDF n lamP lamD rd r`. -/
theorem deriv_nndCDF {n : ℕ} (hn : 1 ≤ n) (lamP lamD : ℝ) {rd r : ℝ}
    (hrd : 0 < rd) (hr : 0 < r) :
    deriv (nndCDF n lamP lamD rd) r = nndPDF n lamP lamD rd r :=
  (hasDerivAt_nndCDF hn lamP lamD hrd hr).deriv

/-! ### Closed-Form $r \ge 2 r_{\mathrm{d}}$ Simplification and Nonnegativity -/

private lemma mul_intervalIntegral_pow {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    (n : ℝ) * ∫ x in a..b, x ^ (n - 1) = b ^ n - a ^ n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_pow, Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel,
    mul_div_cancel₀ _ hn0]

/-- Closed-form nearest-neighbor distance PDF for `2 * rd ≤ r`:
$f_{R_{\mathrm{N}}}(r) = f_{R_{\mathrm{C}}}(r) e^{-m}$ (`Arxiv_version_1.tex:784-787`). -/
theorem nndPDF_eq_of_two_mul_le {n : ℕ} (hn : 1 ≤ n) (lamP lamD : ℝ) {rd r : ℝ}
    (hrd : 0 < rd) (hr : 2 * rd ≤ r) :
    nndPDF n lamP lamD rd r =
      contactPDF n lamP lamD rd r * Real.exp (-meanDaughterCount n lamD rd) := by
  have hr0 : 0 ≤ r := by linarith
  have hrr : rd ≤ r := by linarith
  have hI1 : ∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) =
      Real.exp (-meanDaughterCount n lamD rd) * ∫ x in (0 : ℝ)..rd, x ^ (n - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hrd.le] at hx
    have hle : x ≤ |r - rd| := by rw [abs_of_nonneg (by linarith)]; linarith [hx.2]
    rw [ballInterVol_of_le_abs_sub hn hr0 hrd.le hx.1 hle, betaRadius_apply, min_eq_right hrr,
      meanDaughterCount_def]
    congr 2; ring
  have hI2 : ∫ x in (0 : ℝ)..rd,
      sphereSliceArea n rd x r * Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) = 0 := by
    rw [intervalIntegral.integral_of_le hrd.le]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [sphereSliceArea_of_le_sub n hrd.le hx.1.le hx.2 hr]
    ring
  have hpow : (n : ℝ) * ∫ x in (0 : ℝ)..rd, x ^ (n - 1) = rd ^ n := by
    rw [mul_intervalIntegral_pow hn 0 rd, zero_pow (by omega : n ≠ 0), sub_zero]
  have hrd0 : rd ^ n ≠ 0 := pow_ne_zero n hrd.ne'
  rw [nndPDF_apply, hI1, hI2, mul_zero, add_zero,
    show (n : ℝ) * contactPDF n lamP lamD rd r * (rd ^ n)⁻¹ *
        (Real.exp (-meanDaughterCount n lamD rd) * ∫ x in (0 : ℝ)..rd, x ^ (n - 1)) =
      contactPDF n lamP lamD rd r * Real.exp (-meanDaughterCount n lamD rd) *
        ((rd ^ n)⁻¹ * ((n : ℝ) * ∫ x in (0 : ℝ)..rd, x ^ (n - 1))) by ring,
    hpow, inv_mul_cancel₀ hrd0, mul_one]

/-- Closed-form nearest-neighbor distance PDF for `2 * rd < r` (`Arxiv_version_1.tex:784-787`). -/
theorem nndPDF_eq_of_two_mul_lt {n : ℕ} (hn : 1 ≤ n) (lamP lamD : ℝ) {rd r : ℝ}
    (hrd : 0 < rd) (hr : 2 * rd < r) :
    nndPDF n lamP lamD rd r =
      contactPDF n lamP lamD rd r * Real.exp (-meanDaughterCount n lamD rd) :=
  nndPDF_eq_of_two_mul_le hn lamP lamD hrd hr.le

/-- Nonnegativity of `contactPDF` for `0 ≤ lamP, lamD, rd, r`. -/
theorem contactPDF_nonneg {n : ℕ} {lamP lamD rd r : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) (hr : 0 ≤ r) :
    0 ≤ contactPDF n lamP lamD rd r := by
  have hint : 0 ≤ ∫ x in (0 : ℝ)..(r + rd),
      sphereSliceArea n rd x r * Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) :=
    intervalIntegral.integral_nonneg (add_nonneg hr hrd) fun x hx ↦
      mul_nonneg (mul_nonneg (sphereSliceArea_nonneg n rd x r) (Real.exp_pos _).le)
        (pow_nonneg hx.1 _)
  have hvn := (Metric.unitBallVolume_pos n).le
  rw [contactPDF_apply]
  positivity

/-- Nonnegativity of `nndPDF` for `0 ≤ lamP, lamD, rd, r`. -/
theorem nndPDF_nonneg {n : ℕ} {lamP lamD rd r : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) (hr : 0 ≤ r) :
    0 ≤ nndPDF n lamP lamD rd r := by
  have hint1 : 0 ≤ ∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) :=
    intervalIntegral.integral_nonneg hrd fun x hx ↦
      mul_nonneg (Real.exp_pos _).le (pow_nonneg hx.1 _)
  have hint2 : 0 ≤ ∫ x in (0 : ℝ)..rd,
      sphereSliceArea n rd x r * Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) :=
    intervalIntegral.integral_nonneg hrd fun x hx ↦
      mul_nonneg (mul_nonneg (sphereSliceArea_nonneg n rd x r) (Real.exp_pos _).le)
        (pow_nonneg hx.1 _)
  have hc_pos : 0 ≤ 1 - contactCDF n lamP lamD rd r :=
    sub_nonneg.mpr (contactCDF_lt_one _ _ _ _ _).le
  have hpdf := contactPDF_nonneg (n := n) hlamP hlamD hrd hr
  have hinv : 0 ≤ (rd ^ n)⁻¹ := inv_nonneg.mpr (pow_nonneg hrd n)
  rw [nndPDF_apply]
  exact add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hpdf) hinv) hint1)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hlamD) hc_pos) hinv)
      hint2)

/-! ### Continuity at $0^+$, Asymptotics as $r \to \infty$, and Unit Total Mass on $(0, \infty)$ -/

/-- Right-continuity of `contactCDF` at `0` for `1 ≤ n` and `0 ≤ rd`. -/
theorem continuousWithinAt_contactCDF_zero {n : ℕ} (hn : 1 ≤ n) (lamP lamD : ℝ) {rd : ℝ}
    (hrd : 0 ≤ rd) : ContinuousWithinAt (contactCDF n lamP lamD rd) (Ici 0) 0 := by
  rw [ContinuousWithinAt, contactCDF_zero_r]
  have hbound : ∀ r ∈ Ici (0 : ℝ),
      |∫ x in (0 : ℝ)..(r + rd),
        (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)| ≤
      (Real.exp (|lamD| * Metric.unitBallVolume n * r ^ n) * |lamD| * Metric.unitBallVolume n *
        r ^ n) * ((r + rd) ^ n / (n : ℝ)) := by
    intro r hr
    have hr0 : 0 ≤ r := hr
    have hM : 0 ≤ |lamD| * Metric.unitBallVolume n * r ^ n := by
      have := (Metric.unitBallVolume_pos n).le; positivity
    have hint_le : ∫ x in (0 : ℝ)..(r + rd),
        ‖(1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)‖ ≤
        (Real.exp (|lamD| * Metric.unitBallVolume n * r ^ n) * |lamD| * Metric.unitBallVolume n *
          r ^ n) * ∫ x in (0 : ℝ)..(r + rd), x ^ (n - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (add_nonneg hr0 hrd)
        ((continuous_contactIntegrand n lamD rd r).norm.intervalIntegrable _ _)
        ((continuous_const.mul (continuous_pow (n - 1))).intervalIntegrable _ _) fun x hx ↦ ?_
      have hvol : ballInterVol n r rd x ≤ Metric.unitBallVolume n * r ^ n :=
        (ballInterVol_le_ball hn hr0 hrd x).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (betaRadius_nonneg hr0 hrd) (betaRadius_le_left r rd) n)
          (Metric.unitBallVolume_pos n).le)
      have ha : 0 ∈ Icc (-(|lamD| * Metric.unitBallVolume n * r ^ n))
          (|lamD| * Metric.unitBallVolume n * r ^ n) := ⟨neg_nonpos.mpr hM, hM⟩
      have hb : -lamD * ballInterVol n r rd x ∈
          Icc (-(|lamD| * Metric.unitBallVolume n * r ^ n))
            (|lamD| * Metric.unitBallVolume n * r ^ n) := by
        rw [mem_Icc, ← abs_le, abs_mul, abs_neg, abs_of_nonneg (ballInterVol_nonneg n r rd x)]
        exact (mul_le_mul_of_nonneg_left hvol (abs_nonneg lamD)).trans_eq (by ring)
      have hexp := abs_exp_sub_exp_le ha hb
      rw [Real.exp_zero, zero_sub, abs_neg, abs_mul, abs_neg,
        abs_of_nonneg (ballInterVol_nonneg n r rd x)] at hexp
      have hdiff_le : |1 - Real.exp (-lamD * ballInterVol n r rd x)| ≤
          Real.exp (|lamD| * Metric.unitBallVolume n * r ^ n) * |lamD| * Metric.unitBallVolume n *
            r ^ n :=
        hexp.trans <| (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvol (abs_nonneg lamD))
          (Real.exp_pos _).le).trans_eq (by ring)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx.1 _)]
      exact mul_le_mul_of_nonneg_right hdiff_le (pow_nonneg hx.1 _)
    have hpow : ∫ x in (0 : ℝ)..(r + rd), x ^ (n - 1) = (r + rd) ^ n / (n : ℝ) := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← mul_div_cancel_left₀ (∫ x in (0 : ℝ)..(r + rd), x ^ (n - 1)) hn0,
        mul_intervalIntegral_pow hn 0 (r + rd), zero_pow (by omega : n ≠ 0), sub_zero]
    calc |∫ x in (0 : ℝ)..(r + rd),
            (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)|
        = ‖∫ x in (0 : ℝ)..(r + rd),
            (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in (0 : ℝ)..(r + rd),
            ‖(1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (add_nonneg hr0 hrd)
      _ ≤ (Real.exp (|lamD| * Metric.unitBallVolume n * r ^ n) * |lamD| * Metric.unitBallVolume n *
            r ^ n) * ((r + rd) ^ n / (n : ℝ)) := by rwa [← hpow]
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[≥] 0) (𝓝 0) := continuousWithinAt_id
  have hrpow : Tendsto (fun r : ℝ ↦ r ^ n) (𝓝[≥] 0) (𝓝 0) := by
    simpa [zero_pow (by omega : n ≠ 0)] using hid.pow n
  have hlim_bound : Tendsto (fun r : ℝ ↦ (Real.exp (|lamD| * Metric.unitBallVolume n * r ^ n) *
      |lamD| * Metric.unitBallVolume n * r ^ n) * ((r + rd) ^ n / (n : ℝ))) (𝓝[≥] 0) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ ↦ (Real.exp (|lamD| * Metric.unitBallVolume n * r ^ n) *
        |lamD| * Metric.unitBallVolume n * r ^ n) * ((r + rd) ^ n / (n : ℝ))) (𝓝[≥] 0)
        (𝓝 ((Real.exp (|lamD| * Metric.unitBallVolume n * 0) * |lamD| *
          Metric.unitBallVolume n * 0) * ((0 + rd) ^ n / (n : ℝ)))) :=
      (((((Real.continuous_exp.continuousAt.tendsto.comp
        (hrpow.const_mul (|lamD| * Metric.unitBallVolume n))).mul_const |lamD|).mul_const
        (Metric.unitBallVolume n)).mul hrpow)).mul
        (((hid.add_const rd).pow n).div_const (n : ℝ))
    simpa using ht
  have hint_tendsto : Tendsto (fun r ↦ ∫ x in (0 : ℝ)..(r + rd),
      (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)) (𝓝[≥] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim_bound.neg) hlim_bound
      (eventually_mem_nhdsWithin.mono fun r hr ↦ neg_le_of_abs_le (hbound r hr))
      (eventually_mem_nhdsWithin.mono fun r hr ↦ le_of_abs_le (hbound r hr))
  have hc_tendsto : Tendsto (fun r ↦ 1 - Real.exp (-Metric.unitBallVolume n * (n : ℝ) * lamP *
      ∫ x in (0 : ℝ)..(r + rd),
        (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1))) (𝓝[≥] 0) (𝓝 0) := by
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp
      (hint_tendsto.const_mul (-Metric.unitBallVolume n * (n : ℝ) * lamP))).const_sub 1
  exact hc_tendsto.congr fun r ↦ (contactCDF_apply n lamP lamD rd r).symm

/-- Right-continuity of `nndCDF` at `0` for `1 ≤ n` and `0 < rd`. -/
theorem continuousWithinAt_nndCDF_zero {n : ℕ} (hn : 1 ≤ n) (lamP lamD : ℝ) {rd : ℝ}
    (hrd : 0 < rd) : ContinuousWithinAt (nndCDF n lamP lamD rd) (Ici 0) 0 := by
  rw [ContinuousWithinAt, nndCDF_zero_r hn lamP lamD hrd.ne']
  have hdiff_bound : ∀ r ∈ Ici (0 : ℝ),
      |(∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1)) -
        ∫ x in (0 : ℝ)..rd, x ^ (n - 1)| ≤
      (Real.exp (|lamD| * Metric.unitBallVolume n * r ^ n) * |lamD| * Metric.unitBallVolume n *
        r ^ n) * (rd ^ n / (n : ℝ)) := by
    intro r hr
    have hr0 : 0 ≤ r := hr
    have hM : 0 ≤ |lamD| * Metric.unitBallVolume n * r ^ n := by
      have := (Metric.unitBallVolume_pos n).le; positivity
    have hsub : (∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1)) -
        (∫ x in (0 : ℝ)..rd, x ^ (n - 1)) =
        ∫ x in (0 : ℝ)..rd, (Real.exp (-lamD * ballInterVol n r rd x) - 1) * x ^ (n - 1) := by
      rw [← intervalIntegral.integral_sub
        ((continuous_nndIntegrand n lamD rd r).intervalIntegrable _ _)
        ((continuous_pow (n - 1)).intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    have hint_le : ∫ x in (0 : ℝ)..rd,
        ‖(Real.exp (-lamD * ballInterVol n r rd x) - 1) * x ^ (n - 1)‖ ≤
        (Real.exp (|lamD| * Metric.unitBallVolume n * r ^ n) * |lamD| * Metric.unitBallVolume n *
          r ^ n) * ∫ x in (0 : ℝ)..rd, x ^ (n - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hrd.le
        (((Real.continuous_exp.comp (continuous_const.mul (continuous_ballInterVol_dist n r rd))
          |>.sub continuous_const).mul (continuous_pow (n - 1))).norm.intervalIntegrable _ _)
        ((continuous_const.mul (continuous_pow (n - 1))).intervalIntegrable _ _) fun x hx ↦ ?_
      have hvol : ballInterVol n r rd x ≤ Metric.unitBallVolume n * r ^ n :=
        (ballInterVol_le_ball hn hr0 hrd.le x).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (betaRadius_nonneg hr0 hrd.le) (betaRadius_le_left r rd) n)
          (Metric.unitBallVolume_pos n).le)
      have ha : -lamD * ballInterVol n r rd x ∈
          Icc (-(|lamD| * Metric.unitBallVolume n * r ^ n))
            (|lamD| * Metric.unitBallVolume n * r ^ n) := by
        rw [mem_Icc, ← abs_le, abs_mul, abs_neg, abs_of_nonneg (ballInterVol_nonneg n r rd x)]
        exact (mul_le_mul_of_nonneg_left hvol (abs_nonneg lamD)).trans_eq (by ring)
      have hb : 0 ∈ Icc (-(|lamD| * Metric.unitBallVolume n * r ^ n))
          (|lamD| * Metric.unitBallVolume n * r ^ n) := ⟨neg_nonpos.mpr hM, hM⟩
      have hexp := abs_exp_sub_exp_le ha hb
      rw [Real.exp_zero, sub_zero, abs_mul, abs_neg,
        abs_of_nonneg (ballInterVol_nonneg n r rd x)] at hexp
      have hdiff_le : |Real.exp (-lamD * ballInterVol n r rd x) - 1| ≤
          Real.exp (|lamD| * Metric.unitBallVolume n * r ^ n) * |lamD| * Metric.unitBallVolume n *
            r ^ n :=
        hexp.trans <| (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvol (abs_nonneg lamD))
          (Real.exp_pos _).le).trans_eq (by ring)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx.1 _)]
      exact mul_le_mul_of_nonneg_right hdiff_le (pow_nonneg hx.1 _)
    have hpow : ∫ x in (0 : ℝ)..rd, x ^ (n - 1) = rd ^ n / (n : ℝ) := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← mul_div_cancel_left₀ (∫ x in (0 : ℝ)..rd, x ^ (n - 1)) hn0,
        mul_intervalIntegral_pow hn 0 rd, zero_pow (by omega : n ≠ 0), sub_zero]
    rw [hsub]
    calc |∫ x in (0 : ℝ)..rd, (Real.exp (-lamD * ballInterVol n r rd x) - 1) * x ^ (n - 1)|
        = ‖∫ x in (0 : ℝ)..rd,
            (Real.exp (-lamD * ballInterVol n r rd x) - 1) * x ^ (n - 1)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in (0 : ℝ)..rd,
            ‖(Real.exp (-lamD * ballInterVol n r rd x) - 1) * x ^ (n - 1)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hrd.le
      _ ≤ (Real.exp (|lamD| * Metric.unitBallVolume n * r ^ n) * |lamD| * Metric.unitBallVolume n *
            r ^ n) * (rd ^ n / (n : ℝ)) := by rwa [← hpow]
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[≥] 0) (𝓝 0) := continuousWithinAt_id
  have hrpow : Tendsto (fun r : ℝ ↦ r ^ n) (𝓝[≥] 0) (𝓝 0) := by
    simpa [zero_pow (by omega : n ≠ 0)] using hid.pow n
  have hlim_bound : Tendsto (fun r : ℝ ↦ (Real.exp (|lamD| * Metric.unitBallVolume n * r ^ n) *
      |lamD| * Metric.unitBallVolume n * r ^ n) * (rd ^ n / (n : ℝ))) (𝓝[≥] 0) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ ↦ (Real.exp (|lamD| * Metric.unitBallVolume n * r ^ n) *
        |lamD| * Metric.unitBallVolume n * r ^ n) * (rd ^ n / (n : ℝ))) (𝓝[≥] 0)
        (𝓝 ((Real.exp (|lamD| * Metric.unitBallVolume n * 0) * |lamD| *
          Metric.unitBallVolume n * 0) * (rd ^ n / (n : ℝ)))) :=
      (((((Real.continuous_exp.continuousAt.tendsto.comp
        (hrpow.const_mul (|lamD| * Metric.unitBallVolume n))).mul_const |lamD|).mul_const
        (Metric.unitBallVolume n)).mul hrpow)).mul_const _
    simpa using ht
  have hint_diff : Tendsto (fun r ↦
      (∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1)) -
        ∫ x in (0 : ℝ)..rd, x ^ (n - 1)) (𝓝[≥] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim_bound.neg) hlim_bound
      (eventually_mem_nhdsWithin.mono fun r hr ↦ neg_le_of_abs_le (hdiff_bound r hr))
      (eventually_mem_nhdsWithin.mono fun r hr ↦ le_of_abs_le (hdiff_bound r hr))
  have hint_tendsto : Tendsto
      (fun r ↦ ∫ x in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1))
      (𝓝[≥] 0) (𝓝 (∫ x in (0 : ℝ)..rd, x ^ (n - 1))) := by
    simpa using hint_diff.add_const (∫ x in (0 : ℝ)..rd, x ^ (n - 1))
  have hc := continuousWithinAt_contactCDF_zero hn lamP lamD hrd.le
  rw [ContinuousWithinAt, contactCDF_zero_r] at hc
  have h1c := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hc
  have hprod := ((h1c.mul_const (n : ℝ)).mul_const (rd ^ n)⁻¹).mul hint_tendsto
  have hpow : (1 - (0 : ℝ)) * (n : ℝ) * (rd ^ n)⁻¹ * ∫ x in (0 : ℝ)..rd, x ^ (n - 1) = 1 := by
    have : (1 - (0 : ℝ)) * (n : ℝ) * (rd ^ n)⁻¹ * ∫ x in (0 : ℝ)..rd, x ^ (n - 1) =
        (rd ^ n)⁻¹ * ((n : ℝ) * ∫ x in (0 : ℝ)..rd, x ^ (n - 1)) := by ring
    rw [this, mul_intervalIntegral_pow hn 0 rd, zero_pow (by omega : n ≠ 0), sub_zero,
      inv_mul_cancel₀ (pow_ne_zero n hrd.ne')]
  have hfin := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hprod
  rw [hpow, sub_self] at hfin
  exact hfin.congr fun r ↦ (nndCDF_apply n lamP lamD rd r).symm

/-- For `1 ≤ n` and `0 < lamP, lamD, rd`, `contactCDF` tends to `1` as `r → ∞`. -/
theorem tendsto_contactCDF_atTop_one {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd : ℝ}
    (hlamP : 0 < lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) :
    Tendsto (contactCDF n lamP lamD rd) atTop (𝓝 1) := by
  let vn := Metric.unitBallVolume n
  have hvn : 0 < vn := Metric.unitBallVolume_pos n
  let c : ℝ := 1 - Real.exp (-lamD * vn * rd ^ n)
  have hc : 0 < c := by
    rw [sub_pos, Real.exp_lt_one_iff, neg_mul, neg_mul, neg_lt_zero]
    positivity
  have hlb_tendsto : Tendsto (fun r ↦ 1 - Real.exp (-vn * lamP * (r - rd) ^ n * c))
      atTop (𝓝 1) := by
    have hsub : Tendsto (fun r : ℝ ↦ r - rd) atTop atTop := by
      simpa only [sub_eq_add_neg, id_eq] using
        tendsto_atTop_add_const_right atTop (-rd) tendsto_id
    have hpow : Tendsto (fun r : ℝ ↦ (r - rd) ^ n) atTop atTop :=
      (tendsto_pow_atTop (by omega : n ≠ 0)).comp hsub
    have harg : Tendsto (fun r : ℝ ↦ -(vn * lamP * c * (r - rd) ^ n)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (by positivity) hpow)
    have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-vn * lamP * (r - rd) ^ n * c)) atTop (𝓝 0) := by
      have heq : (fun r : ℝ ↦ Real.exp (-vn * lamP * (r - rd) ^ n * c)) =
          fun r ↦ Real.exp (-(vn * lamP * c * (r - rd) ^ n)) := by
        ext r; congr 1; ring
      rw [heq]
      exact Real.tendsto_exp_atBot.comp harg
    simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub hexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tendsto tendsto_const_nhds ?_ ?_
  · refine (eventually_ge_atTop rd).mono fun r hr ↦ ?_
    refine (le_trans ?_ (contactLowerBound2_le_contactCDF hn hlamP.le hlamD.le hrd.le
      (hrd.le.trans hr)))
    rw [contactLowerBound2_apply, betaRadius_apply, min_eq_right hr,
      abs_of_nonneg (sub_nonneg.mpr hr)]
    refine le_of_eq ?_; congr 2; dsimp only [vn, c]; ring
  · exact Eventually.of_forall fun r ↦ (contactCDF_lt_one n lamP lamD rd r).le

/-- For `1 ≤ n` and `0 < lamP, lamD, rd`, `nndCDF` tends to `1` as `r → ∞`. -/
theorem tendsto_nndCDF_atTop_one {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd : ℝ}
    (hlamP : 0 < lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) :
    Tendsto (nndCDF n lamP lamD rd) atTop (𝓝 1) := by
  have hc := tendsto_contactCDF_atTop_one hn hlamP hlamD hrd
  have hlim : Tendsto (fun r ↦ 1 - (1 - contactCDF n lamP lamD rd r) *
      Real.exp (-meanDaughterCount n lamD rd)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hc).mul_const _)
  refine hlim.congr' ((eventually_gt_atTop (2 * rd)).mono fun r hr ↦ ?_)
  exact (nndCDF_eq_of_two_mul_lt hn lamP lamD hrd hr).symm

/-- Integrability of `contactPDF` on `(0, ∞)`. -/
theorem integrableOn_Ioi_contactPDF {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd : ℝ}
    (hlamP : 0 < lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) :
    IntegrableOn (contactPDF n lamP lamD rd) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg
    (continuousWithinAt_contactCDF_zero hn lamP lamD hrd.le)
    (fun _ hr ↦ hasDerivAt_contactCDF hn lamP lamD hrd hr)
    (fun _ hr ↦ contactPDF_nonneg hlamP.le hlamD.le hrd.le (le_of_lt hr))
    (tendsto_contactCDF_atTop_one hn hlamP hlamD hrd)

/-- Total integral of `contactPDF` on `(0, ∞)` is `1`. -/
theorem integral_Ioi_contactPDF {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd : ℝ}
    (hlamP : 0 < lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) :
    ∫ r in Ioi (0 : ℝ), contactPDF n lamP lamD rd r = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg
    (continuousWithinAt_contactCDF_zero hn lamP lamD hrd.le)
    (fun _ hr ↦ hasDerivAt_contactCDF hn lamP lamD hrd hr)
    (fun _ hr ↦ contactPDF_nonneg hlamP.le hlamD.le hrd.le (le_of_lt hr))
    (tendsto_contactCDF_atTop_one hn hlamP hlamD hrd)
  rwa [contactCDF_zero_r, sub_zero] at h

/-- Integrability of `nndPDF` on `(0, ∞)`. -/
theorem integrableOn_Ioi_nndPDF {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd : ℝ}
    (hlamP : 0 < lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) :
    IntegrableOn (nndPDF n lamP lamD rd) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg
    (continuousWithinAt_nndCDF_zero hn lamP lamD hrd)
    (fun _ hr ↦ hasDerivAt_nndCDF hn lamP lamD hrd hr)
    (fun _ hr ↦ nndPDF_nonneg hlamP.le hlamD.le hrd.le (le_of_lt hr))
    (tendsto_nndCDF_atTop_one hn hlamP hlamD hrd)

/-- Total integral of `nndPDF` on `(0, ∞)` is `1`. -/
theorem integral_Ioi_nndPDF {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd : ℝ}
    (hlamP : 0 < lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) :
    ∫ r in Ioi (0 : ℝ), nndPDF n lamP lamD rd r = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg
    (continuousWithinAt_nndCDF_zero hn lamP lamD hrd)
    (fun _ hr ↦ hasDerivAt_nndCDF hn lamP lamD hrd hr)
    (fun _ hr ↦ nndPDF_nonneg hlamP.le hlamD.le hrd.le (le_of_lt hr))
    (tendsto_nndCDF_atTop_one hn hlamP hlamD hrd)
  rwa [nndCDF_zero_r hn lamP lamD hrd.ne', sub_zero] at h

/-! ### Scaling Laws for `contactPDF` and `nndPDF` (Appendix E) -/

private lemma integral_exp_contact_scaling {n : ℕ} (hn : 1 ≤ n) (lamD rd r : ℝ) {k : ℝ}
    (hk : 0 < k) :
    k ^ n * ∫ x in (0 : ℝ)..(r / k + rd / k),
        (1 - Real.exp (-(lamD * k ^ n) * ballInterVol n (r / k) (rd / k) x)) * x ^ (n - 1) =
      ∫ y in (0 : ℝ)..(r + rd),
        (1 - Real.exp (-lamD * ballInterVol n r rd y)) * y ^ (n - 1) := by
  have hk0 : k ≠ 0 := hk.ne'
  have hdiv : (0 : ℝ) / k = 0 ∧ (r + rd) / k = r / k + rd / k := ⟨zero_div k, add_div r rd k⟩
  have heq : ∫ x in (0 : ℝ)..(r / k + rd / k),
      (1 - Real.exp (-(lamD * k ^ n) * ballInterVol n (r / k) (rd / k) x)) * x ^ (n - 1) =
      k⁻¹ * ∫ y in (0 : ℝ)..(r + rd),
        (1 - Real.exp (-(lamD * k ^ n) * ballInterVol n (r / k) (rd / k) (y / k))) *
          (y / k) ^ (n - 1) := by
    conv_lhs => rw [← hdiv.2, ← hdiv.1, ← intervalIntegral.inv_mul_integral_comp_div]
  rw [heq]
  have hcongr : ∫ y in (0 : ℝ)..(r + rd),
      (1 - Real.exp (-(lamD * k ^ n) * ballInterVol n (r / k) (rd / k) (y / k))) *
        (y / k) ^ (n - 1) =
      (k ^ (n - 1))⁻¹ * ∫ y in (0 : ℝ)..(r + rd),
        (1 - Real.exp (-lamD * ballInterVol n r rd y)) * y ^ (n - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [ballInterVol_div_scaling n r rd y hk, div_pow]
    have hkn0 : k ^ n ≠ 0 := pow_ne_zero n hk0
    have h1 : -(lamD * k ^ n) * (ballInterVol n r rd y / k ^ n) =
        -lamD * ballInterVol n r rd y := by
      field_simp
    rw [h1]
    ring
  rw [hcongr]
  have hpow : k ^ n = k * k ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [hpow]
  have hk1 : k ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hk0
  field_simp

private lemma contactCDF_scaling_aux {n : ℕ} (hn : 1 ≤ n) (lamP lamD rd r : ℝ) {k : ℝ}
    (hk : 0 < k) :
    contactCDF n (lamP * k ^ n) (lamD * k ^ n) (rd / k) (r / k) =
      contactCDF n lamP lamD rd r := by
  rw [contactCDF_apply, contactCDF_apply, ← integral_exp_contact_scaling hn lamD rd r hk]
  congr 2
  ring

/-- Scaling of `contactPDF`: increasing intensities by `k ^ n` and scaling radii by `1 / k`
multiplies `contactPDF` by `k`. -/
theorem contactPDF_scaling {n : ℕ} (hn : 1 ≤ n) (lamP lamD rd r : ℝ) {k : ℝ} (hk : 0 < k) :
    contactPDF n (lamP * k ^ n) (lamD * k ^ n) (rd / k) (r / k) =
      k * contactPDF n lamP lamD rd r := by
  have hk0 : k ≠ 0 := hk.ne'
  have hdiv : (0 : ℝ) / k = 0 ∧ (r + rd) / k = r / k + rd / k := ⟨zero_div k, add_div r rd k⟩
  have hint2 : k ^ (2 * n - 1) * ∫ x in (0 : ℝ)..(r / k + rd / k),
      sphereSliceArea n (rd / k) x (r / k) *
        Real.exp (-(lamD * k ^ n) * ballInterVol n (r / k) (rd / k) x) * x ^ (n - 1) =
      ∫ y in (0 : ℝ)..(r + rd),
        sphereSliceArea n rd y r * Real.exp (-lamD * ballInterVol n r rd y) * y ^ (n - 1) := by
    have heq : ∫ x in (0 : ℝ)..(r / k + rd / k), sphereSliceArea n (rd / k) x (r / k) *
        Real.exp (-(lamD * k ^ n) * ballInterVol n (r / k) (rd / k) x) * x ^ (n - 1) =
        k⁻¹ * ∫ y in (0 : ℝ)..(r + rd), sphereSliceArea n (rd / k) (y / k) (r / k) *
          Real.exp (-(lamD * k ^ n) * ballInterVol n (r / k) (rd / k) (y / k)) *
          (y / k) ^ (n - 1) := by
      conv_lhs => rw [← hdiv.2, ← hdiv.1, ← intervalIntegral.inv_mul_integral_comp_div]
    rw [heq]
    have hcongr : ∫ y in (0 : ℝ)..(r + rd), sphereSliceArea n (rd / k) (y / k) (r / k) *
        Real.exp (-(lamD * k ^ n) * ballInterVol n (r / k) (rd / k) (y / k)) *
        (y / k) ^ (n - 1) =
        (k ^ (n - 1) * k ^ (n - 1))⁻¹ * ∫ y in (0 : ℝ)..(r + rd),
          sphereSliceArea n rd y r * Real.exp (-lamD * ballInterVol n r rd y) * y ^ (n - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [sphereSliceArea_scaling n rd y r hk, ballInterVol_div_scaling n r rd y hk, div_pow]
      have hkn0 : k ^ n ≠ 0 := pow_ne_zero n hk0
      have h1 : -(lamD * k ^ n) * (ballInterVol n r rd y / k ^ n) =
          -lamD * ballInterVol n r rd y := by
        field_simp
      rw [h1]
      ring
    rw [hcongr]
    have hpow : k ^ (2 * n - 1) = k * (k ^ (n - 1) * k ^ (n - 1)) := by
      rw [← pow_add, ← pow_succ']
      congr 1
      omega
    have hk1 : k ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hk0
    rw [hpow]
    field_simp
  have hpow2 : k ^ n * k ^ n = k * k ^ (2 * n - 1) := by
    rw [← pow_add, ← pow_succ']
    congr 1
    omega
  rw [contactPDF_apply, contactPDF_apply,
    show -Metric.unitBallVolume n * (n : ℝ) * (lamP * k ^ n) * ∫ x in (0 : ℝ)..(r / k + rd / k),
        (1 - Real.exp (-(lamD * k ^ n) * ballInterVol n (r / k) (rd / k) x)) * x ^ (n - 1) =
      -Metric.unitBallVolume n * (n : ℝ) * lamP * (k ^ n * ∫ x in (0 : ℝ)..(r / k + rd / k),
        (1 - Real.exp (-(lamD * k ^ n) * ballInterVol n (r / k) (rd / k) x)) * x ^ (n - 1)) by
      ring,
    integral_exp_contact_scaling hn lamD rd r hk]
  let J := ∫ x in (0 : ℝ)..(r / k + rd / k), sphereSliceArea n (rd / k) x (r / k) *
    Real.exp (-(lamD * k ^ n) * ballInterVol n (r / k) (rd / k) x) * x ^ (n - 1)
  have hJ : (n : ℝ) * Metric.unitBallVolume n * (lamP * k ^ n) * (lamD * k ^ n) *
      Real.exp (-Metric.unitBallVolume n * (n : ℝ) * lamP * ∫ x in (0 : ℝ)..(r + rd),
        (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)) * J =
      k * ((n : ℝ) * Metric.unitBallVolume n * lamP * lamD *
        Real.exp (-Metric.unitBallVolume n * (n : ℝ) * lamP * ∫ x in (0 : ℝ)..(r + rd),
          (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)) *
        (k ^ (2 * n - 1) * J)) := by
    calc (n : ℝ) * Metric.unitBallVolume n * (lamP * k ^ n) * (lamD * k ^ n) *
          Real.exp (-Metric.unitBallVolume n * (n : ℝ) * lamP * ∫ x in (0 : ℝ)..(r + rd),
            (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)) * J
        = (k ^ n * k ^ n) * ((n : ℝ) * Metric.unitBallVolume n * lamP * lamD *
            Real.exp (-Metric.unitBallVolume n * (n : ℝ) * lamP * ∫ x in (0 : ℝ)..(r + rd),
              (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)) * J) := by ring
      _ = (k * k ^ (2 * n - 1)) * ((n : ℝ) * Metric.unitBallVolume n * lamP * lamD *
            Real.exp (-Metric.unitBallVolume n * (n : ℝ) * lamP * ∫ x in (0 : ℝ)..(r + rd),
              (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)) * J) := by
          rw [hpow2]
      _ = k * ((n : ℝ) * Metric.unitBallVolume n * lamP * lamD *
            Real.exp (-Metric.unitBallVolume n * (n : ℝ) * lamP * ∫ x in (0 : ℝ)..(r + rd),
              (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)) *
            (k ^ (2 * n - 1) * J)) := by ring
  change (n : ℝ) * Metric.unitBallVolume n * (lamP * k ^ n) * (lamD * k ^ n) *
      Real.exp (-Metric.unitBallVolume n * (n : ℝ) * lamP * ∫ x in (0 : ℝ)..(r + rd),
        (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)) * J =
    k * ((n : ℝ) * Metric.unitBallVolume n * lamP * lamD *
      Real.exp (-Metric.unitBallVolume n * (n : ℝ) * lamP * ∫ x in (0 : ℝ)..(r + rd),
        (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)) *
      ∫ y in (0 : ℝ)..(r + rd),
        sphereSliceArea n rd y r * Real.exp (-lamD * ballInterVol n r rd y) * y ^ (n - 1))
  rw [hJ, ← hint2]

/-- Scaling of `nndPDF`: increasing intensities by `k ^ n` and scaling radii by `1 / k`
multiplies `nndPDF` by `k`. -/
theorem nndPDF_scaling {n : ℕ} (hn : 1 ≤ n) (lamP lamD rd r : ℝ) {k : ℝ} (hk : 0 < k) :
    nndPDF n (lamP * k ^ n) (lamD * k ^ n) (rd / k) (r / k) =
      k * nndPDF n lamP lamD rd r := by
  have hk0 : k ≠ 0 := hk.ne'
  have hdiv : (0 : ℝ) / k = 0 := zero_div k
  have hI1 : ∫ x in (0 : ℝ)..(rd / k),
      Real.exp (-(lamD * k ^ n) * ballInterVol n (r / k) (rd / k) x) * x ^ (n - 1) =
      (k ^ n)⁻¹ *
        ∫ y in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd y) * y ^ (n - 1) := by
    have heq : ∫ x in (0 : ℝ)..(rd / k),
        Real.exp (-(lamD * k ^ n) * ballInterVol n (r / k) (rd / k) x) * x ^ (n - 1) =
        k⁻¹ * ∫ y in (0 : ℝ)..rd,
          Real.exp (-(lamD * k ^ n) * ballInterVol n (r / k) (rd / k) (y / k)) *
            (y / k) ^ (n - 1) := by
      conv_lhs => rw [← hdiv, ← intervalIntegral.inv_mul_integral_comp_div]
    rw [heq]
    have hcongr : ∫ y in (0 : ℝ)..rd,
        Real.exp (-(lamD * k ^ n) * ballInterVol n (r / k) (rd / k) (y / k)) *
          (y / k) ^ (n - 1) =
        (k ^ (n - 1))⁻¹ * ∫ y in (0 : ℝ)..rd,
          Real.exp (-lamD * ballInterVol n r rd y) * y ^ (n - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [ballInterVol_div_scaling n r rd y hk, div_pow]
      have hkn0 : k ^ n ≠ 0 := pow_ne_zero n hk0
      have h1 : -(lamD * k ^ n) * (ballInterVol n r rd y / k ^ n) =
          -lamD * ballInterVol n r rd y := by
        field_simp
      rw [h1]
      ring
    rw [hcongr]
    have hpow : k ^ n = k * k ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have hk1 : k ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hk0
    rw [hpow]
    field_simp
  have hI2 : ∫ x in (0 : ℝ)..(rd / k),
      sphereSliceArea n (rd / k) x (r / k) *
        Real.exp (-(lamD * k ^ n) * ballInterVol n (r / k) (rd / k) x) * x ^ (n - 1) =
      (k ^ (2 * n - 1))⁻¹ * ∫ y in (0 : ℝ)..rd,
        sphereSliceArea n rd y r * Real.exp (-lamD * ballInterVol n r rd y) * y ^ (n - 1) := by
    have heq : ∫ x in (0 : ℝ)..(rd / k), sphereSliceArea n (rd / k) x (r / k) *
        Real.exp (-(lamD * k ^ n) * ballInterVol n (r / k) (rd / k) x) * x ^ (n - 1) =
        k⁻¹ * ∫ y in (0 : ℝ)..rd, sphereSliceArea n (rd / k) (y / k) (r / k) *
          Real.exp (-(lamD * k ^ n) * ballInterVol n (r / k) (rd / k) (y / k)) *
          (y / k) ^ (n - 1) := by
      conv_lhs => rw [← hdiv, ← intervalIntegral.inv_mul_integral_comp_div]
    rw [heq]
    have hcongr : ∫ y in (0 : ℝ)..rd, sphereSliceArea n (rd / k) (y / k) (r / k) *
        Real.exp (-(lamD * k ^ n) * ballInterVol n (r / k) (rd / k) (y / k)) *
        (y / k) ^ (n - 1) =
        (k ^ (n - 1) * k ^ (n - 1))⁻¹ * ∫ y in (0 : ℝ)..rd,
          sphereSliceArea n rd y r * Real.exp (-lamD * ballInterVol n r rd y) * y ^ (n - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [sphereSliceArea_scaling n rd y r hk, ballInterVol_div_scaling n r rd y hk, div_pow]
      have hkn0 : k ^ n ≠ 0 := pow_ne_zero n hk0
      have h1 : -(lamD * k ^ n) * (ballInterVol n r rd y / k ^ n) =
          -lamD * ballInterVol n r rd y := by
        field_simp
      rw [h1]
      ring
    rw [hcongr]
    have hpow : k ^ (2 * n - 1) = k * (k ^ (n - 1) * k ^ (n - 1)) := by
      rw [← pow_add, ← pow_succ']
      congr 1
      omega
    have hk1 : k ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hk0
    rw [hpow]
    field_simp
  have hpow2 : k ^ n * k ^ n = k * k ^ (2 * n - 1) := by
    rw [← pow_add, ← pow_succ']
    congr 1
    omega
  have hkn0 : k ^ n ≠ 0 := pow_ne_zero n hk0
  have hkn2 : k ^ (2 * n - 1) ≠ 0 := pow_ne_zero (2 * n - 1) hk0
  have hrd_inv : ((rd / k) ^ n)⁻¹ = k ^ n * (rd ^ n)⁻¹ := by
    rw [div_pow, inv_div, div_eq_mul_inv]
  rw [nndPDF_apply, nndPDF_apply, contactPDF_scaling hn lamP lamD rd r hk,
    contactCDF_scaling_aux hn lamP lamD rd r hk, hrd_inv, hI1, hI2]
  have hterm1 : (n : ℝ) * (k * contactPDF n lamP lamD rd r) * (k ^ n * (rd ^ n)⁻¹) *
      ((k ^ n)⁻¹ * ∫ y in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd y) * y ^ (n - 1)) =
      k * ((n : ℝ) * contactPDF n lamP lamD rd r * (rd ^ n)⁻¹ *
        ∫ y in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd y) * y ^ (n - 1)) := by
    calc (n : ℝ) * (k * contactPDF n lamP lamD rd r) * (k ^ n * (rd ^ n)⁻¹) *
          ((k ^ n)⁻¹ * ∫ y in (0 : ℝ)..rd,
            Real.exp (-lamD * ballInterVol n r rd y) * y ^ (n - 1))
        = (k ^ n * (k ^ n)⁻¹) * (k * ((n : ℝ) * contactPDF n lamP lamD rd r * (rd ^ n)⁻¹ *
            ∫ y in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd y) * y ^ (n - 1))) := by
          ring
      _ = _ := by rw [mul_inv_cancel₀ hkn0, one_mul]
  let J2 : ℝ := ∫ y in (0 : ℝ)..rd,
    sphereSliceArea n rd y r * Real.exp (-lamD * ballInterVol n r rd y) * y ^ (n - 1)
  have hterm2 : (n : ℝ) * (lamD * k ^ n) * (1 - contactCDF n lamP lamD rd r) *
      (k ^ n * (rd ^ n)⁻¹) * ((k ^ (2 * n - 1))⁻¹ * J2) =
      k * ((n : ℝ) * lamD * (1 - contactCDF n lamP lamD rd r) * (rd ^ n)⁻¹ * J2) := by
    calc (n : ℝ) * (lamD * k ^ n) * (1 - contactCDF n lamP lamD rd r) *
          (k ^ n * (rd ^ n)⁻¹) * ((k ^ (2 * n - 1))⁻¹ * J2)
        = ((k ^ n * k ^ n) * (k ^ (2 * n - 1))⁻¹) *
            ((n : ℝ) * lamD * (1 - contactCDF n lamP lamD rd r) * (rd ^ n)⁻¹ * J2) := by ring
      _ = ((k * k ^ (2 * n - 1)) * (k ^ (2 * n - 1))⁻¹) *
            ((n : ℝ) * lamD * (1 - contactCDF n lamP lamD rd r) * (rd ^ n)⁻¹ * J2) := by
          rw [hpow2]
      _ = k * ((k ^ (2 * n - 1) * (k ^ (2 * n - 1))⁻¹) *
            ((n : ℝ) * lamD * (1 - contactCDF n lamP lamD rd r) * (rd ^ n)⁻¹ * J2)) := by ring
      _ = k * ((n : ℝ) * lamD * (1 - contactCDF n lamP lamD rd r) * (rd ^ n)⁻¹ * J2) := by
          rw [mul_inv_cancel₀ hkn2, one_mul]
  rw [hterm1, hterm2, ← mul_add]

end Papers.arxiv_1909_11422

end
