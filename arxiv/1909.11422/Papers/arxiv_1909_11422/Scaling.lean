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
public import Papers.arxiv_1909_11422.PDFs
public import PaperLib.Probability.Cdf.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Scaling Invariance and Functional CDF Bridges (Appendix E)

Formalizes the Appendix E parameter scaling law (Eq. (15), `Arxiv_version_1.tex:635-642`) for the
$n$-dimensional Matérn cluster process under standard Lean axioms, together with the zero-extended
functional CDF bridge (`ProbabilityTheory.IsCdf`) for the exact contact and nearest-neighbor
distance distributions.

## Main declarations

* `meanDaughterCount_scaling`, `betaRadius_div_scaling`: elementary scaling identities under
  `(lamP * k ^ n, lamD * k ^ n, rd / k, r / k)`.
* `contactCDF_scaling`, `contactUpperBound1_scaling`, `contactLowerBound1_scaling`,
  `contactUpperBound2_scaling`, `contactLowerBound2_scaling`: scaling invariance of the exact
  contact distance CDF and all four closed-form bounds.
* `nndCDF_scaling`, `nndUpperBound1_scaling`, `nndLowerBound1_scaling`, `nndUpperBound2_scaling`:
  scaling invariance of the exact nearest-neighbor distance CDF and its closed-form bounds.
* `cdfZeroExt`, `isCdf_cdfZeroExt_contactCDF`, `isCdf_cdfZeroExt_nndCDF`: zero extension on
  `(-∞, 0)` and proofs that `cdfZeroExt (contactCDF ...)` and `cdfZeroExt (nndCDF ...)` are
  genuine `ProbabilityTheory.IsCdf` distribution functions.

## Source correspondence (`Arxiv_version_1.tex`)

* `635-642` (Appendix E, Eq. (15)): `meanDaughterCount_scaling`, `contactCDF_scaling`,
  `contactUpperBound1_scaling`, `contactLowerBound1_scaling`, `contactUpperBound2_scaling`,
  `contactLowerBound2_scaling`, `nndCDF_scaling`, `nndUpperBound1_scaling`,
  `nndLowerBound1_scaling`, `nndUpperBound2_scaling`.
* `643-661` (Appendix E, CDF foundation for K-S distance): `cdfZeroExt`,
  `isCdf_cdfZeroExt_contactCDF`, `isCdf_cdfZeroExt_nndCDF`.

## Formalization Notes

None for the scaling laws in Appendix E.
-/

public section

noncomputable section

namespace Papers.arxiv_1909_11422

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Scaling Invariance of CDFs and Closed-Form Bounds (Appendix E, Eq. (15)) -/

/-- Rescaling `(lamD * k ^ n, rd / k)` preserves `meanDaughterCount`. -/
theorem meanDaughterCount_scaling (n : ℕ) (lamD rd : ℝ) {k : ℝ} (hk : k ≠ 0) :
    meanDaughterCount n (lamD * k ^ n) (rd / k) = meanDaughterCount n lamD rd := by
  have hkn : k ^ n ≠ 0 := pow_ne_zero n hk
  rw [meanDaughterCount_def, meanDaughterCount_def, div_pow]
  field_simp

/-- Rescaling `(r / k, rd / k)` scales `betaRadius` by `1 / k` for `k > 0`. -/
theorem betaRadius_div_scaling (r rd : ℝ) {k : ℝ} (hk : 0 < k) :
    betaRadius (r / k) (rd / k) = betaRadius r rd / k := by
  rw [betaRadius_apply, betaRadius_apply]
  rcases le_total r rd with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hk.le)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hk.le)]

private lemma inv_rpow_nat_mul_rpow_sub {k : ℝ} (hk : 0 < k) {j n : ℕ} :
    k ^ ((j : ℝ) - (n : ℝ)) * (k ^ j)⁻¹ = (k ^ n)⁻¹ := by
  have hpowj : (k ^ j)⁻¹ = k ^ (-((j : ℝ))) := by
    rw [← Real.rpow_natCast k j, ← Real.rpow_neg hk.le]
  have hpown : (k ^ n)⁻¹ = k ^ (-((n : ℝ))) := by
    rw [← Real.rpow_natCast k n, ← Real.rpow_neg hk.le]
  rw [hpowj, hpown, ← Real.rpow_add hk]
  congr 1
  ring

private lemma inv_rpow_sub_nat_mul_rpow_add_div {k : ℝ} (hk : 0 < k) {i n : ℕ} (hi : i < n) :
    (k ^ (n - 1 - i))⁻¹ * ((k ^ n)⁻¹) ^ (((i : ℝ) + 1) / (n : ℝ)) = (k ^ n)⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (k ^ (n - 1 - i))⁻¹ = k ^ (-(((n - 1 - i : ℕ) : ℝ))) := by
    rw [← Real.rpow_natCast k (n - 1 - i), ← Real.rpow_neg hk.le]
  have h2 : ((k ^ n)⁻¹) ^ (((i : ℝ) + 1) / (n : ℝ)) = k ^ (-((i : ℝ) + 1)) := by
    rw [← Real.rpow_natCast k n, ← Real.rpow_neg hk.le, ← Real.rpow_mul hk.le]
    congr 1
    field_simp [hn0]
  have hn_cast : ((n - 1 - i : ℕ) : ℝ) = (n : ℝ) - 1 - (i : ℝ) := by
    have hle1 : 1 ≤ n := by omega
    have hle2 : i ≤ n - 1 := by omega
    rw [Nat.cast_sub hle2, Nat.cast_sub hle1, Nat.cast_one]
  have hn_inv : (k ^ n)⁻¹ = k ^ (-((n : ℝ))) := by
    rw [← Real.rpow_natCast k n, ← Real.rpow_neg hk.le]
  rw [h1, h2, hn_inv, ← Real.rpow_add hk, hn_cast]
  congr 1
  ring

/-- **Appendix E (Eq. (15))**: exact contact CDF `contactCDF` is invariant under
`(lamP * k ^ n, lamD * k ^ n, rd / k, r / k)`. -/
theorem contactCDF_scaling {n : ℕ} (hn : 1 ≤ n) (lamP lamD rd r : ℝ) {k : ℝ} (hk : 0 < k) :
    contactCDF n (lamP * k ^ n) (lamD * k ^ n) (rd / k) (r / k) =
      contactCDF n lamP lamD rd r := by
  have hk0 : k ≠ 0 := hk.ne'
  have hdiv : (0 : ℝ) / k = 0 ∧ (r + rd) / k = r / k + rd / k := ⟨zero_div k, add_div r rd k⟩
  have hint : k ^ n * ∫ x in (0 : ℝ)..(r / k + rd / k),
      (1 - Real.exp (-(lamD * k ^ n) * ballInterVol n (r / k) (rd / k) x)) * x ^ (n - 1) =
      ∫ y in (0 : ℝ)..(r + rd),
        (1 - Real.exp (-lamD * ballInterVol n r rd y)) * y ^ (n - 1) := by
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
    have hk1 : k ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hk0
    rw [hpow]
    field_simp
  rw [contactCDF_apply, contactCDF_apply,
    show -Metric.unitBallVolume n * (n : ℝ) * (lamP * k ^ n) *
        ∫ x in (0 : ℝ)..(r / k + rd / k),
          (1 - Real.exp (-(lamD * k ^ n) * ballInterVol n (r / k) (rd / k) x)) * x ^ (n - 1) =
      -Metric.unitBallVolume n * (n : ℝ) * lamP * (k ^ n * ∫ x in (0 : ℝ)..(r / k + rd / k),
        (1 - Real.exp (-(lamD * k ^ n) * ballInterVol n (r / k) (rd / k) x)) * x ^ (n - 1)) by
      ring,
    hint]

/-- **Appendix E (Eq. (15))**: first contact CDF upper bound `contactUpperBound1` is invariant
under `(lamP * k ^ n, lamD * k ^ n, rd / k, r / k)`. -/
theorem contactUpperBound1_scaling {n : ℕ} (hn : 1 ≤ n) (lamP : ℝ) {lamD rd r k : ℝ}
    (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) (hr : 0 ≤ r) (hk : 0 < k) :
    contactUpperBound1 n (lamP * k ^ n) (lamD * k ^ n) (rd / k) (r / k) =
      contactUpperBound1 n lamP lamD rd r := by
  have hk0 : k ≠ 0 := hk.ne'
  have hkn0 : k ^ n ≠ 0 := pow_ne_zero n hk0
  have hk1 : k ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hk0
  have hpow : k ^ n = k * k ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hbeta := betaRadius_div_scaling r rd hk
  have hbr_nn : 0 ≤ betaRadius r rd := betaRadius_nonneg hr hrd
  have hexp1 : -(lamD * k ^ n) * Metric.unitBallVolume n * betaRadius (r / k) (rd / k) ^ n =
      -lamD * Metric.unitBallVolume n * betaRadius r rd ^ n := by
    rw [hbeta, div_pow]; field_simp
  have hexp2 : -(2 ^ n * (lamD * k ^ n) * betaRadius (r / k) (rd / k) ^ n) =
      -(2 ^ n * lamD * betaRadius r rd ^ n) := by
    rw [hbeta, div_pow]; field_simp
  have hbase : lamD * k ^ n * 2 ^ (n - 1) * betaRadius (r / k) (rd / k) ^ (n - 1) =
      k * (lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1)) := by
    rw [hbeta, div_pow, hpow]; field_simp
  have hsum : ∑ j ∈ Finset.range n,
      ((-1 : ℝ) ^ (n - 1 - j) / (j.factorial : ℝ)) *
        (lamD * k ^ n * 2 ^ (n - 1) * betaRadius (r / k) (rd / k) ^ (n - 1)) ^
          ((j : ℝ) - (n : ℝ)) *
        ((r / k + rd / k) ^ j - |r / k - rd / k| ^ j *
          Real.exp (-(2 ^ n * (lamD * k ^ n) * betaRadius (r / k) (rd / k) ^ n))) =
      (k ^ n)⁻¹ * ∑ j ∈ Finset.range n,
        ((-1 : ℝ) ^ (n - 1 - j) / (j.factorial : ℝ)) *
          (lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1)) ^ ((j : ℝ) - (n : ℝ)) *
          ((r + rd) ^ j - |r - rd| ^ j *
            Real.exp (-(2 ^ n * lamD * betaRadius r rd ^ n))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hbase, hexp2, Real.mul_rpow hk.le (by positivity), ← add_div, ← sub_div, abs_div,
      abs_of_pos hk, div_pow, div_pow, div_eq_mul_inv ((r + rd) ^ j),
      div_eq_mul_inv (|r - rd| ^ j)]
    calc ((-1 : ℝ) ^ (n - 1 - j) / (j.factorial : ℝ)) *
          (k ^ ((j : ℝ) - (n : ℝ)) *
            (lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1)) ^ ((j : ℝ) - (n : ℝ))) *
          ((r + rd) ^ j * (k ^ j)⁻¹ -
            |r - rd| ^ j * (k ^ j)⁻¹ * Real.exp (-(2 ^ n * lamD * betaRadius r rd ^ n)))
        = (k ^ ((j : ℝ) - (n : ℝ)) * (k ^ j)⁻¹) *
            (((-1 : ℝ) ^ (n - 1 - j) / (j.factorial : ℝ)) *
              (lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1)) ^ ((j : ℝ) - (n : ℝ)) *
              ((r + rd) ^ j - |r - rd| ^ j *
                Real.exp (-(2 ^ n * lamD * betaRadius r rd ^ n)))) := by ring
      _ = (k ^ n)⁻¹ * _ := by rw [inv_rpow_nat_mul_rpow_sub hk]
  rw [contactUpperBound1_apply, contactUpperBound1_apply, hsum, hexp1, ← add_div, ← sub_div,
    abs_div, abs_of_pos hk, div_pow, div_pow, div_eq_mul_inv ((r + rd) ^ n),
    div_eq_mul_inv (|r - rd| ^ n)]
  set S : ℝ := ∑ j ∈ Finset.range n,
    ((-1 : ℝ) ^ (n - 1 - j) / (j.factorial : ℝ)) *
      (lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1)) ^ ((j : ℝ) - (n : ℝ)) *
      ((r + rd) ^ j - |r - rd| ^ j * Real.exp (-(2 ^ n * lamD * betaRadius r rd ^ n)))
  have hmul : -Metric.unitBallVolume n * (lamP * k ^ n) *
      ((r + rd) ^ n * (k ^ n)⁻¹ - |r - rd| ^ n * (k ^ n)⁻¹ *
          Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) -
        (n.factorial : ℝ) * ((k ^ n)⁻¹ * S)) =
      (k ^ n * (k ^ n)⁻¹) * (-Metric.unitBallVolume n * lamP *
        ((r + rd) ^ n -
          |r - rd| ^ n * Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) -
          (n.factorial : ℝ) * S)) := by ring
  rw [hmul, mul_inv_cancel₀ hkn0, one_mul]

/-- **Appendix E (Eq. (15))**: first contact CDF lower bound `contactLowerBound1` is invariant
under `(lamP * k ^ n, lamD * k ^ n, rd / k, r / k)`. -/
theorem contactLowerBound1_scaling (n : ℕ) (lamP lamD rd r : ℝ) {k : ℝ} (hk : 0 < k) :
    contactLowerBound1 n (lamP * k ^ n) (lamD * k ^ n) (rd / k) (r / k) =
      contactLowerBound1 n lamP lamD rd r := by
  have hkn0 : k ^ n ≠ 0 := pow_ne_zero n hk.ne'
  have hbeta := betaRadius_div_scaling r rd hk
  have hexp1 : -(lamD * k ^ n) * Metric.unitBallVolume n * betaRadius (r / k) (rd / k) ^ n =
      -lamD * Metric.unitBallVolume n * betaRadius r rd ^ n := by
    rw [hbeta, div_pow]; field_simp
  have hgam1 : lamD * k ^ n * Metric.unitBallVolume n * (r / k + rd / k) ^ n =
      lamD * Metric.unitBallVolume n * (r + rd) ^ n := by
    rw [← add_div, div_pow]; field_simp
  have hgam2 : lamD * k ^ n * Metric.unitBallVolume n * betaRadius (r / k) (rd / k) ^ n =
      lamD * Metric.unitBallVolume n * betaRadius r rd ^ n := by
    rw [hbeta, div_pow]; field_simp
  rw [contactLowerBound1_apply, contactLowerBound1_apply, hexp1]
  simp_rw [hgam1, hgam2]
  rw [← add_div, ← sub_div, abs_div, abs_of_pos hk, div_pow, div_pow]
  congr 2
  field_simp

/-- **Appendix E**: second contact CDF upper bound `contactUpperBound2` is invariant under
`(lamP * k ^ n, lamD * k ^ n, rd / k, r / k)`. -/
theorem contactUpperBound2_scaling (n : ℕ) (lamP lamD rd r : ℝ) {k : ℝ} (hk : 0 < k) :
    contactUpperBound2 n (lamP * k ^ n) (lamD * k ^ n) (rd / k) (r / k) =
      contactUpperBound2 n lamP lamD rd r := by
  have hkn0 : k ^ n ≠ 0 := pow_ne_zero n hk.ne'
  have hbeta := betaRadius_div_scaling r rd hk
  rw [contactUpperBound2_apply, contactUpperBound2_apply, hbeta, ← add_div, div_pow, div_pow]
  congr 2
  field_simp

/-- **Appendix E**: second contact CDF lower bound `contactLowerBound2` is invariant under
`(lamP * k ^ n, lamD * k ^ n, rd / k, r / k)`. -/
theorem contactLowerBound2_scaling (n : ℕ) (lamP lamD rd r : ℝ) {k : ℝ} (hk : 0 < k) :
    contactLowerBound2 n (lamP * k ^ n) (lamD * k ^ n) (rd / k) (r / k) =
      contactLowerBound2 n lamP lamD rd r := by
  have hkn0 : k ^ n ≠ 0 := pow_ne_zero n hk.ne'
  have hbeta := betaRadius_div_scaling r rd hk
  rw [contactLowerBound2_apply, contactLowerBound2_apply, hbeta, ← sub_div, abs_div,
    abs_of_pos hk, div_pow, div_pow]
  congr 2
  field_simp

/-- **Appendix E (Eq. (15))**: exact nearest-neighbor CDF `nndCDF` is invariant under
`(lamP * k ^ n, lamD * k ^ n, rd / k, r / k)`. -/
theorem nndCDF_scaling {n : ℕ} (hn : 1 ≤ n) (lamP lamD rd r : ℝ) {k : ℝ} (hk : 0 < k) :
    nndCDF n (lamP * k ^ n) (lamD * k ^ n) (rd / k) (r / k) =
      nndCDF n lamP lamD rd r := by
  have hk0 : k ≠ 0 := hk.ne'
  have hdiv : (0 : ℝ) / k = 0 := zero_div k
  have hkn0 : k ^ n ≠ 0 := pow_ne_zero n hk0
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
  have hrd_inv : ((rd / k) ^ n)⁻¹ = k ^ n * (rd ^ n)⁻¹ := by
    rw [div_pow, inv_div, div_eq_mul_inv]
  rw [nndCDF_apply, nndCDF_apply, contactCDF_scaling hn lamP lamD rd r hk, hrd_inv, hI1]
  congr 1
  calc (1 - contactCDF n lamP lamD rd r) * (n : ℝ) * (k ^ n * (rd ^ n)⁻¹) *
        ((k ^ n)⁻¹ * ∫ y in (0 : ℝ)..rd,
          Real.exp (-lamD * ballInterVol n r rd y) * y ^ (n - 1))
      = (k ^ n * (k ^ n)⁻¹) * ((1 - contactCDF n lamP lamD rd r) * (n : ℝ) * (rd ^ n)⁻¹ *
          ∫ y in (0 : ℝ)..rd, Real.exp (-lamD * ballInterVol n r rd y) * y ^ (n - 1)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hkn0, one_mul]

/-- **Appendix E (Eq. (15))**: first nearest-neighbor CDF upper bound `nndUpperBound1` is invariant
under `(lamP * k ^ n, lamD * k ^ n, rd / k, r / k)`. -/
theorem nndUpperBound1_scaling {n : ℕ} (hn : 1 ≤ n) (lamP : ℝ) {lamD rd r k : ℝ}
    (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) (hr : 0 ≤ r) (hk : 0 < k) :
    nndUpperBound1 n (lamP * k ^ n) (lamD * k ^ n) (rd / k) (r / k) =
      nndUpperBound1 n lamP lamD rd r := by
  have hk0 : k ≠ 0 := hk.ne'
  have hkn0 : k ^ n ≠ 0 := pow_ne_zero n hk0
  have hk1 : k ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hk0
  have hpow : k ^ n = k * k ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rcases le_or_gt r (2 * rd) with hle | hgt
  · have hle' : r / k ≤ 2 * (rd / k) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hle hk.le
    rw [nndUpperBound1_of_le _ _ _ hle', nndUpperBound1_of_le _ _ _ hle,
      contactUpperBound1_scaling hn lamP hlamD hrd hr hk]
    have hbeta := betaRadius_div_scaling r rd hk
    have hbr_nn : 0 ≤ betaRadius r rd := betaRadius_nonneg hr hrd
    have hexp0 : -(lamD * k ^ n) * Metric.unitBallVolume n * betaRadius (r / k) (rd / k) ^ n =
        -lamD * Metric.unitBallVolume n * betaRadius r rd ^ n := by
      rw [hbeta, div_pow]; field_simp
    have hexp1 : -(lamD * k ^ n * 2 ^ (n - 1) * betaRadius (r / k) (rd / k) ^ (n - 1) * (r / k)) =
        -(lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1) * r) := by
      rw [hbeta, div_pow, hpow]; field_simp
    have hexp2 : -(lamD * k ^ n * 2 ^ n * betaRadius (r / k) (rd / k) ^ n) =
        -(lamD * 2 ^ n * betaRadius r rd ^ n) := by
      rw [hbeta, div_pow]; field_simp
    have hbase : lamD * k ^ n * 2 ^ (n - 1) * betaRadius (r / k) (rd / k) ^ (n - 1) =
        k * (lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1)) := by
      rw [hbeta, div_pow, hpow]; field_simp
    have hsum : ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - j) *
        ((n.factorial : ℝ) / (j.factorial : ℝ)) *
        (lamD * k ^ n * 2 ^ (n - 1) * betaRadius (r / k) (rd / k) ^ (n - 1)) ^
          ((j : ℝ) - (n : ℝ)) *
        (Real.exp (-(lamD * k ^ n * 2 ^ (n - 1) *
            betaRadius (r / k) (rd / k) ^ (n - 1) * (r / k))) * (rd / k) ^ j -
          Real.exp (-(lamD * k ^ n * 2 ^ n * betaRadius (r / k) (rd / k) ^ n)) *
            |r / k - rd / k| ^ j) =
        (k ^ n)⁻¹ * ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - j) *
          ((n.factorial : ℝ) / (j.factorial : ℝ)) *
          (lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1)) ^ ((j : ℝ) - (n : ℝ)) *
          (Real.exp (-(lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1) * r)) * rd ^ j -
            Real.exp (-(lamD * 2 ^ n * betaRadius r rd ^ n)) * |r - rd| ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hexp1, hbase, hexp2, Real.mul_rpow hk.le (by positivity), ← sub_div, abs_div,
        abs_of_pos hk, div_pow, div_pow, div_eq_mul_inv (rd ^ j), div_eq_mul_inv (|r - rd| ^ j)]
      calc (-1 : ℝ) ^ (n - 1 - j) * ((n.factorial : ℝ) / (j.factorial : ℝ)) *
            (k ^ ((j : ℝ) - (n : ℝ)) *
              (lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1)) ^ ((j : ℝ) - (n : ℝ))) *
            (Real.exp (-(lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1) * r)) *
                (rd ^ j * (k ^ j)⁻¹) -
              Real.exp (-(lamD * 2 ^ n * betaRadius r rd ^ n)) * (|r - rd| ^ j * (k ^ j)⁻¹))
          = (k ^ ((j : ℝ) - (n : ℝ)) * (k ^ j)⁻¹) *
              ((-1 : ℝ) ^ (n - 1 - j) * ((n.factorial : ℝ) / (j.factorial : ℝ)) *
                (lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1)) ^ ((j : ℝ) - (n : ℝ)) *
                (Real.exp (-(lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1) * r)) * rd ^ j -
                  Real.exp (-(lamD * 2 ^ n * betaRadius r rd ^ n)) * |r - rd| ^ j)) := by ring
        _ = (k ^ n)⁻¹ * _ := by rw [inv_rpow_nat_mul_rpow_sub hk]
    have hrd_inv : ((rd / k) ^ n)⁻¹ = k ^ n * (rd ^ n)⁻¹ := by
      rw [div_pow, inv_div, div_eq_mul_inv]
    rw [hrd_inv, hsum, hexp0, ← sub_div, abs_div, abs_of_pos hk, div_pow, div_eq_mul_inv]
    set S : ℝ := ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - j) *
      ((n.factorial : ℝ) / (j.factorial : ℝ)) *
      (lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1)) ^ ((j : ℝ) - (n : ℝ)) *
      (Real.exp (-(lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1) * r)) * rd ^ j -
        Real.exp (-(lamD * 2 ^ n * betaRadius r rd ^ n)) * |r - rd| ^ j)
    have hmul : 1 - (1 - contactUpperBound1 n lamP lamD rd r) * (k ^ n * (rd ^ n)⁻¹) *
        (Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) *
            (|r - rd| ^ n * (k ^ n)⁻¹) + (k ^ n)⁻¹ * S) =
        1 - (1 - contactUpperBound1 n lamP lamD rd r) * (rd ^ n)⁻¹ *
          ((k ^ n * (k ^ n)⁻¹) *
            (Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) * |r - rd| ^ n +
              S)) := by ring
    rw [hmul, mul_inv_cancel₀ hkn0, one_mul]
  · have hgt' : 2 * (rd / k) < r / k := by
      rw [← mul_div_assoc]
      exact div_lt_div_of_pos_right hgt hk
    rw [nndUpperBound1_of_gt _ _ _ hgt', nndUpperBound1_of_gt _ _ _ hgt,
      contactUpperBound1_scaling hn lamP hlamD hrd hr hk, meanDaughterCount_scaling n lamD rd hk0]

/-- **Appendix E (Eq. (15))**: first nearest-neighbor CDF lower bound `nndLowerBound1` is invariant
under `(lamP * k ^ n, lamD * k ^ n, rd / k, r / k)`. -/
theorem nndLowerBound1_scaling (n : ℕ) (lamP : ℝ) {lamD rd r k : ℝ}
    (hlamD : 0 ≤ lamD) (hk : 0 < k) :
    nndLowerBound1 n (lamP * k ^ n) (lamD * k ^ n) (rd / k) (r / k) =
      nndLowerBound1 n lamP lamD rd r := by
  have hk0 : k ≠ 0 := hk.ne'
  have hkn0 : k ^ n ≠ 0 := pow_ne_zero n hk0
  rcases le_or_gt r (2 * rd) with hle | hgt
  · have hle' : r / k ≤ 2 * (rd / k) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hle hk.le
    rw [nndLowerBound1_of_le _ _ _ hle', nndLowerBound1_of_le _ _ _ hle,
      contactLowerBound1_scaling n lamP lamD rd r hk]
    have hbeta := betaRadius_div_scaling r rd hk
    have hexp0 : -(lamD * k ^ n) * Metric.unitBallVolume n * betaRadius (r / k) (rd / k) ^ n =
        -lamD * Metric.unitBallVolume n * betaRadius r rd ^ n := by
      rw [hbeta, div_pow]; field_simp
    have hgam1 : lamD * k ^ n * Metric.unitBallVolume n * betaRadius (r / k) (rd / k) ^ n =
        lamD * Metric.unitBallVolume n * betaRadius r rd ^ n := by
      rw [hbeta, div_pow]; field_simp
    have hgam2 : lamD * k ^ n * Metric.unitBallVolume n * (2 : ℝ) ^ (-(n : ℤ)) * (r / k) ^ n =
        lamD * Metric.unitBallVolume n * (2 : ℝ) ^ (-(n : ℤ)) * r ^ n := by
      rw [div_pow]; field_simp
    have hsum : ∑ i ∈ Finset.range n, (Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i *
        (r / k + rd / k) ^ (n - 1 - i) *
        ((lamD * k ^ n * Metric.unitBallVolume n)⁻¹ * 2 ^ n) ^ (((i : ℝ) + 1) / (n : ℝ)) *
        (TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
            (lamD * k ^ n * Metric.unitBallVolume n * betaRadius (r / k) (rd / k) ^ n) -
          TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
            (lamD * k ^ n * Metric.unitBallVolume n * (2 : ℝ) ^ (-(n : ℤ)) * (r / k) ^ n)) =
        (k ^ n)⁻¹ * ∑ i ∈ Finset.range n, (Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i *
          (r + rd) ^ (n - 1 - i) *
          ((lamD * Metric.unitBallVolume n)⁻¹ * 2 ^ n) ^ (((i : ℝ) + 1) / (n : ℝ)) *
          (TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
              (lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) -
            TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
              (lamD * Metric.unitBallVolume n * (2 : ℝ) ^ (-(n : ℤ)) * r ^ n)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hfac_eq : (lamD * k ^ n * Metric.unitBallVolume n)⁻¹ * 2 ^ n =
          (k ^ n)⁻¹ * ((lamD * Metric.unitBallVolume n)⁻¹ * 2 ^ n) := by
        rw [mul_inv, mul_inv]; ring
      have hpos_fac : 0 ≤ (lamD * Metric.unitBallVolume n)⁻¹ * 2 ^ n :=
        mul_nonneg (inv_nonneg.mpr (mul_nonneg hlamD (Metric.unitBallVolume_pos n).le))
          (by positivity)
      rw [hgam1, hgam2, hfac_eq,
        Real.mul_rpow (inv_nonneg.mpr (pow_nonneg hk.le n)) hpos_fac,
        ← add_div, div_pow, div_eq_mul_inv]
      calc (Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i *
            ((r + rd) ^ (n - 1 - i) * (k ^ (n - 1 - i))⁻¹) *
            (((k ^ n)⁻¹) ^ (((i : ℝ) + 1) / (n : ℝ)) *
              ((lamD * Metric.unitBallVolume n)⁻¹ * 2 ^ n) ^ (((i : ℝ) + 1) / (n : ℝ))) *
            (TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
                (lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) -
              TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
                (lamD * Metric.unitBallVolume n * (2 : ℝ) ^ (-(n : ℤ)) * r ^ n))
          = ((k ^ (n - 1 - i))⁻¹ * ((k ^ n)⁻¹) ^ (((i : ℝ) + 1) / (n : ℝ))) *
              ((Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i * (r + rd) ^ (n - 1 - i) *
                ((lamD * Metric.unitBallVolume n)⁻¹ * 2 ^ n) ^ (((i : ℝ) + 1) / (n : ℝ)) *
                (TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
                    (lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) -
                  TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
                    (lamD * Metric.unitBallVolume n * (2 : ℝ) ^ (-(n : ℤ)) * r ^ n))) := by ring
        _ = (k ^ n)⁻¹ * _ := by rw [inv_rpow_sub_nat_mul_rpow_add_div hk hi_lt]
    have hrd_inv : ((rd / k) ^ n)⁻¹ = k ^ n * (rd ^ n)⁻¹ := by
      rw [div_pow, inv_div, div_eq_mul_inv]
    rw [hrd_inv, hsum, hexp0, ← sub_div, abs_div, abs_of_pos hk, div_pow, div_eq_mul_inv]
    set S : ℝ := ∑ i ∈ Finset.range n, (Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i *
      (r + rd) ^ (n - 1 - i) *
      ((lamD * Metric.unitBallVolume n)⁻¹ * 2 ^ n) ^ (((i : ℝ) + 1) / (n : ℝ)) *
      (TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
          (lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) -
        TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
          (lamD * Metric.unitBallVolume n * (2 : ℝ) ^ (-(n : ℤ)) * r ^ n))
    have hmul : 1 - (1 - contactLowerBound1 n lamP lamD rd r) * (k ^ n * (rd ^ n)⁻¹) *
        (Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) *
            (|r - rd| ^ n * (k ^ n)⁻¹) + (k ^ n)⁻¹ * S) =
        1 - (1 - contactLowerBound1 n lamP lamD rd r) * (rd ^ n)⁻¹ *
          ((k ^ n * (k ^ n)⁻¹) *
            (Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) * |r - rd| ^ n +
              S)) := by ring
    rw [hmul, mul_inv_cancel₀ hkn0, one_mul]
  · have hgt' : 2 * (rd / k) < r / k := by
      rw [← mul_div_assoc]
      exact div_lt_div_of_pos_right hgt hk
    rw [nndLowerBound1_of_gt _ _ _ hgt', nndLowerBound1_of_gt _ _ _ hgt,
      contactLowerBound1_scaling n lamP lamD rd r hk, meanDaughterCount_scaling n lamD rd hk0]

/-- **Appendix E**: repaired second nearest-neighbor CDF upper bound `nndUpperBound2` is
invariant under `(lamP * k ^ n, lamD * k ^ n, rd / k, r / k)`. -/
theorem nndUpperBound2_scaling {n : ℕ} (hn : 1 ≤ n) (lamP : ℝ) {lamD rd r k : ℝ}
    (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) (hr : 0 ≤ r) (hk : 0 < k) :
    nndUpperBound2 n (lamP * k ^ n) (lamD * k ^ n) (rd / k) (r / k) =
      nndUpperBound2 n lamP lamD rd r := by
  have hkn0 : k ^ n ≠ 0 := pow_ne_zero n hk.ne'
  rw [nndUpperBound2_apply, nndUpperBound2_apply,
    contactUpperBound1_scaling hn lamP hlamD hrd hr hk, betaRadius_div_scaling r rd hk, div_pow]
  congr 2
  field_simp

/-! ### Zero-Extended CDF Bridge to `ProbabilityTheory.IsCdf` -/

/-- Zero-extension of a nonnegative-support distribution function `F` to all of `ℝ`. -/
def cdfZeroExt (F : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 ≤ r then F r else 0

/-- Definitional equality for `cdfZeroExt`. -/
theorem cdfZeroExt_def : cdfZeroExt = fun F r ↦ if 0 ≤ r then F r else 0 := by rfl

/-- Evaluation lemma for `cdfZeroExt`. -/
@[simp, grind =] theorem cdfZeroExt_apply (F : ℝ → ℝ) (r : ℝ) :
    cdfZeroExt F r = if 0 ≤ r then F r else 0 := by rfl

/-- On `[0, ∞)`, `cdfZeroExt F` agrees with `F`. -/
theorem cdfZeroExt_of_nonneg (F : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) : cdfZeroExt F r = F r := by
  rw [cdfZeroExt_apply, ite_eq_left hr]

/-- On `(-∞, 0)`, `cdfZeroExt F` vanishes. -/
theorem cdfZeroExt_of_neg (F : ℝ → ℝ) {r : ℝ} (hr : r < 0) : cdfZeroExt F r = 0 := by
  rw [cdfZeroExt_apply, ite_eq_right (not_le.mpr hr)]

private theorem isCdf_cdfZeroExt_of_spec {F : ℝ → ℝ}
    (hnn : ∀ r, 0 ≤ r → 0 ≤ F r)
    (hmono : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → F r₁ ≤ F r₂)
    (hright0 : ContinuousWithinAt F (Ici 0) 0)
    (hcont_pos : ∀ x, 0 < x → ContinuousAt F x)
    (htop : Tendsto F atTop (𝓝 1)) :
    ProbabilityTheory.IsCdf (cdfZeroExt F) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r₁ r₂ hrr
    rcases le_or_gt 0 r₁ with hr₁ | hr₁ <;> rcases le_or_gt 0 r₂ with hr₂ | hr₂
    · rw [cdfZeroExt_of_nonneg F hr₁, cdfZeroExt_of_nonneg F hr₂]; exact hmono r₁ r₂ hr₁ hrr
    · exact absurd (hr₁.trans hrr) hr₂.not_ge
    · rw [cdfZeroExt_of_neg F hr₁, cdfZeroExt_of_nonneg F hr₂]; exact hnn r₂ hr₂
    · rw [cdfZeroExt_of_neg F hr₁, cdfZeroExt_of_neg F hr₂]
  · intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hev : cdfZeroExt F =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        (eventually_lt_nhds hx).mono fun y hy ↦ cdfZeroExt_of_neg F hy
      exact ((continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x).congr
        hev.symm).continuousWithinAt
    · have hev : cdfZeroExt F =ᶠ[𝓝[≥] 0] F :=
        eventually_mem_nhdsWithin.mono fun y hy ↦ cdfZeroExt_of_nonneg F hy
      rw [ContinuousWithinAt, cdfZeroExt_of_nonneg F le_rfl]
      exact hright0.tendsto.congr' hev.symm
    · have hev : cdfZeroExt F =ᶠ[𝓝 x] F :=
        (eventually_gt_nhds hx).mono fun y hy ↦ cdfZeroExt_of_nonneg F hy.le
      exact ((hcont_pos x hx).congr hev.symm).continuousWithinAt
  · refine tendsto_const_nhds.congr' ?_
    exact (eventually_lt_atBot (0 : ℝ)).mono fun y hy ↦ (cdfZeroExt_of_neg F hy).symm
  · refine htop.congr' ?_
    exact (eventually_ge_atTop (0 : ℝ)).mono fun y hy ↦ (cdfZeroExt_of_nonneg F hy).symm

/-- For `1 ≤ n` and `0 < lamP, lamD, rd`, the zero-extension of `contactCDF` is a genuine
functional CDF (`ProbabilityTheory.IsCdf`). -/
theorem isCdf_cdfZeroExt_contactCDF {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd : ℝ}
    (hlamP : 0 < lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) :
    ProbabilityTheory.IsCdf (cdfZeroExt (contactCDF n lamP lamD rd)) :=
  isCdf_cdfZeroExt_of_spec
    (fun _ hr ↦ contactCDF_nonneg hlamP.le hlamD.le hrd.le hr)
    (fun _ _ hr₁ hrr ↦ contactCDF_mono_r hlamP.le hlamD.le hrd.le hr₁ hrr)
    (continuousWithinAt_contactCDF_zero hn lamP lamD hrd.le)
    (fun _ hx ↦ (hasDerivAt_contactCDF hn lamP lamD hrd hx).continuousAt)
    (tendsto_contactCDF_atTop_one hn hlamP hlamD hrd)

/-- For `1 ≤ n` and `0 < lamP, lamD, rd`, the zero-extension of `nndCDF` is a genuine
functional CDF (`ProbabilityTheory.IsCdf`). -/
theorem isCdf_cdfZeroExt_nndCDF {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd : ℝ}
    (hlamP : 0 < lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) :
    ProbabilityTheory.IsCdf (cdfZeroExt (nndCDF n lamP lamD rd)) :=
  isCdf_cdfZeroExt_of_spec
    (fun _ hr ↦ nndCDF_nonneg hn hlamP.le hlamD.le hrd.le hr)
    (fun _ _ hr₁ hrr ↦ nndCDF_mono_r hn hlamP.le hlamD.le hrd.le hr₁ hrr)
    (continuousWithinAt_nndCDF_zero hn lamP lamD hrd)
    (fun _ hx ↦ (hasDerivAt_nndCDF hn lamP lamD hrd hx).continuousAt)
    (tendsto_nndCDF_atTop_one hn hlamP hlamD hrd)

end Papers.arxiv_1909_11422

end
