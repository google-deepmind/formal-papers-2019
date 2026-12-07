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
public import Papers.arxiv_1909_11422.Scaling
public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import TauCeti.Probability.Density

/-!
# Goodness-of-Bounds Metrics (Appendix E)

Formalizes the three quantitative goodness-of-bounds metrics of Appendix E (`On the Goodness of
Derived Bounds`, `Arxiv_version_1.tex:643-681`) for the $n$-dimensional Matérn cluster process
under standard Lean axioms:

1. **Metric (A) Kolmogorov–Smirnov distance**: bridges `ksDistOnNonneg` to
   `ProbabilityTheory.kolmogorovSmirnovDist`, defines the four KS bound deviations
   (`ksDistContactUpper`, `ksDistContactLower`, `ksDistNNDUpper`, `ksDistNNDLower`), and proves
   bounds in `[0, 1]`, scaling invariance, reparametrization under varying $\lambda_{\mathrm{p}}$,
   and invariance of $\sup_{r_{\mathrm{d}} > 0} D^{\mathrm{KS}}$.
2. **Metric (B) Mean deviation**: defines the expected absolute CDF deviations
   (`avgDevContactUpper`, `avgDevContactLower`, `avgDevNNDUpper`, `avgDevNNDLower`), proving
   nonnegativity, domination by the KS distance and `1`, and scaling invariance.
3. **Metric (C) Kullback–Leibler distance**: defines `klDivDensity`, bridges it to Mathlib's
   `InformationTheory.klDiv` (and Gibbs nonnegativity) via Radon–Nikodym densities on $(0, \infty)$,
   defines the four paper KL distances (`klDivContactUpperPDF`, `klDivContactLowerPDF`,
   `klDivNNDUpperPDF`, `klDivNNDLowerPDF`) following `Arxiv_version_1.tex:676-679` verbatim (which
   pairs subscript `C,U` / `N,U` with `\underline{f}` and `C,L` / `N,L` with `\overline{f}`), and
   proves scaling invariance together with non-vacuity and strict positivity witnesses.

## Source correspondence (`Arxiv_version_1.tex`)

* `643-661` (Appendix E, K-S distance): `ksDistOnNonneg_eq_kolmogorovSmirnovDist`,
  `ksDistContactUpper`, `ksDistContactLower`, `ksDistNNDUpper`, `ksDistNNDLower`,
  `ksDistContactUpper_reparam`, `iSup_ksDistContactUpper_eq`, `iSup_ksDistContactLower_eq`,
  `iSup_ksDistNNDUpper_eq`, `iSup_ksDistNNDLower_eq`.
* `663-672` (Appendix E, Mean deviation): `avgDevContactUpper`, `avgDevContactLower`,
  `avgDevNNDUpper`, `avgDevNNDLower`, and `_nonneg` / `_le_ksDist` / `_le_one` / `_scaling`
  theorems.
* `673-681` (Appendix E, K-L distance): `klDivDensity`, `klDivDensity_eq_toReal_klDiv`,
  `klDivDensity_nonneg`, `contactUpperPDF`, `contactLowerPDF`, `nndUpperPDF`, `nndLowerPDF`,
  `klDivContactUpperPDF`, `klDivContactLowerPDF`, `klDivNNDUpperPDF`, `klDivNNDLowerPDF`, scaling
  theorems, and instantiation witnesses (`klDivDensity_contactPDF_self`,
  `klDivDensity_exp_pos_witness`).

## Formalization Notes

* `Arxiv_version_1.tex:676-679` swaps the bound-PDF annotations relative to subscripts `U`/`L`,
  defining $D^{\mathrm{K-L}}_{C,U}$ and $D^{\mathrm{K-L}}_{N,U}$ with $\underline{f}$
  (`contactLowerPDF`, `nndLowerPDF`) and $D^{\mathrm{K-L}}_{C,L}$ and $D^{\mathrm{K-L}}_{N,L}$
  with $\overline{f}$ (`contactUpperPDF`, `nndUpperPDF`); formalized verbatim per the printed
  displays.
-/

public section

noncomputable section

namespace Papers.arxiv_1909_11422

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Metric (A): Kolmogorov–Smirnov Distance (Appendix E) -/

/-- Kolmogorov–Smirnov uniform distance on `[0, ∞)` between two distribution functions `F` and
`G`. -/
def ksDistOnNonneg (F G : ℝ → ℝ) : ℝ :=
  sSup (Set.range fun r : Ici (0 : ℝ) ↦ |F r.1 - G r.1|)

/-- Definitional equality for `ksDistOnNonneg`. -/
theorem ksDistOnNonneg_def :
    ksDistOnNonneg = fun F G ↦ sSup (Set.range fun r : Ici (0 : ℝ) ↦ |F r.1 - G r.1|) := by
  rfl

/-- Evaluation lemma for `ksDistOnNonneg`. -/
@[simp, grind =] theorem ksDistOnNonneg_apply (F G : ℝ → ℝ) :
    ksDistOnNonneg F G = sSup (Set.range fun r : Ici (0 : ℝ) ↦ |F r.1 - G r.1|) := by rfl

/-- `ksDistOnNonneg` is nonnegative. -/
theorem ksDistOnNonneg_nonneg (F G : ℝ → ℝ) : 0 ≤ ksDistOnNonneg F G := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨r, rfl⟩
  exact abs_nonneg _

/-- Uniform pointwise bound on `[0, ∞)` implies `ksDistOnNonneg F G ≤ c`. -/
theorem ksDistOnNonneg_le_of_forall {F G : ℝ → ℝ} {c : ℝ}
    (h : ∀ r : ℝ, 0 ≤ r → |F r - G r| ≤ c) : ksDistOnNonneg F G ≤ c := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨r, rfl⟩
  exact h r.1 r.2

/-- Pointwise evaluation bound: `|F r - G r| ≤ ksDistOnNonneg F G` for `0 ≤ r`, whenever
`r ↦ |F r - G r|` is bounded above on `[0, ∞)`. -/
theorem abs_sub_le_ksDistOnNonneg {F G : ℝ → ℝ}
    (hbdd : BddAbove (Set.range fun r : Ici (0 : ℝ) ↦ |F r.1 - G r.1|))
    {r : ℝ} (hr : 0 ≤ r) : |F r - G r| ≤ ksDistOnNonneg F G :=
  le_csSup hbdd ⟨⟨r, hr⟩, rfl⟩

/-- Bridge to `PaperLib`'s `ProbabilityTheory.kolmogorovSmirnovDist`: when `cdfZeroExt F` and
`cdfZeroExt G` satisfy `ProbabilityTheory.IsCdf`, `ksDistOnNonneg F G` equals the
Kolmogorov–Smirnov distance between their Lebesgue–Stieltjes probability measures. -/
theorem ksDistOnNonneg_eq_kolmogorovSmirnovDist {F G : ℝ → ℝ}
    (hF : ProbabilityTheory.IsCdf (cdfZeroExt F))
    (hG : ProbabilityTheory.IsCdf (cdfZeroExt G)) :
    ksDistOnNonneg F G = ProbabilityTheory.kolmogorovSmirnovDist
      hF.toStieltjesFunction.measure hG.toStieltjesFunction.measure := by
  let μ := hF.toStieltjesFunction.measure
  let ν := hG.toStieltjesFunction.measure
  have hμ : (cdf μ : ℝ → ℝ) = cdfZeroExt F := hF.cdf_measure
  have hν : (cdf ν : ℝ → ℝ) = cdfZeroExt G := hG.cdf_measure
  have hbdd : BddAbove (Set.range fun r : Ici (0 : ℝ) ↦ |F r.1 - G r.1|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨r, rfl⟩
    have hFr : F r.1 ∈ Icc (0 : ℝ) 1 := by
      have h := hF.mem_Icc r.1
      rwa [cdfZeroExt_of_nonneg F r.2] at h
    have hGr : G r.1 ∈ Icc (0 : ℝ) 1 := by
      have h := hG.mem_Icc r.1
      rwa [cdfZeroExt_of_nonneg G r.2] at h
    exact abs_sub_le_iff.mpr ⟨by linarith [hFr.2, hGr.1], by linarith [hGr.2, hFr.1]⟩
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨r, rfl⟩
    have hpt := ProbabilityTheory.abs_cdf_sub_le_kolmogorovSmirnovDist μ ν r.1
    simpa only [hμ, hν, cdfZeroExt_of_nonneg _ r.2] using hpt
  · rw [ProbabilityTheory.kolmogorovSmirnovDist_le_iff]
    intro t
    rw [hμ, hν]
    rcases le_or_gt 0 t with ht | ht
    · rw [cdfZeroExt_of_nonneg F ht, cdfZeroExt_of_nonneg G ht]
      exact abs_sub_le_ksDistOnNonneg hbdd ht
    · rw [cdfZeroExt_of_neg F ht, cdfZeroExt_of_neg G ht, sub_self, abs_zero]
      exact ksDistOnNonneg_nonneg F G

/-- Instantiation of `ksDistOnNonneg_eq_kolmogorovSmirnovDist` on the exact contact and
nearest-neighbor distance distributions. -/
theorem ksDistOnNonneg_contactCDF_nndCDF_eq_kolmogorovSmirnovDist {n : ℕ} (hn : 1 ≤ n)
    {lamP lamD rd : ℝ} (hlamP : 0 < lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) :
    ksDistOnNonneg (contactCDF n lamP lamD rd) (nndCDF n lamP lamD rd) =
      ProbabilityTheory.kolmogorovSmirnovDist
        (isCdf_cdfZeroExt_contactCDF hn hlamP hlamD hrd).toStieltjesFunction.measure
        (isCdf_cdfZeroExt_nndCDF hn hlamP hlamD hrd).toStieltjesFunction.measure :=
  ksDistOnNonneg_eq_kolmogorovSmirnovDist
    (isCdf_cdfZeroExt_contactCDF hn hlamP hlamD hrd)
    (isCdf_cdfZeroExt_nndCDF hn hlamP hlamD hrd)

/-- Rescaling invariance of `ksDistOnNonneg` under `r ↦ r / k` for `0 < k`. -/
theorem ksDistOnNonneg_scaling {F F' G G' : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hF : ∀ r : ℝ, 0 ≤ r → F' (r / k) = F r) (hG : ∀ r : ℝ, 0 ≤ r → G' (r / k) = G r) :
    ksDistOnNonneg F' G' = ksDistOnNonneg F G := by
  rw [ksDistOnNonneg_apply, ksDistOnNonneg_apply]
  congr 1
  ext v
  simp only [Set.mem_range, Subtype.exists]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨k * y, mul_nonneg hk.le hy, ?_⟩
    have h1 := hF (k * y) (mul_nonneg hk.le hy)
    have h2 := hG (k * y) (mul_nonneg hk.le hy)
    rw [mul_div_cancel_left₀ _ hk.ne'] at h1 h2
    rw [h1, h2]
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r / k, div_nonneg hr hk.le, by rw [hF r hr, hG r hr]⟩

/-- K-S distance $D^{\mathrm{KS}}_{C,U}$ between exact contact CDF and `contactUpperBound1`
(`Arxiv_version_1.tex:646`). -/
def ksDistContactUpper (n : ℕ) (lamP lamD rd : ℝ) : ℝ :=
  ksDistOnNonneg (contactCDF n lamP lamD rd) (contactUpperBound1 n lamP lamD rd)
/-- Definitional equality for `ksDistContactUpper`. -/
theorem ksDistContactUpper_def : ksDistContactUpper = fun n lamP lamD rd ↦
    ksDistOnNonneg (contactCDF n lamP lamD rd) (contactUpperBound1 n lamP lamD rd) := by rfl
/-- Evaluation lemma for `ksDistContactUpper`. -/
@[simp, grind =] theorem ksDistContactUpper_apply (n : ℕ) (lamP lamD rd : ℝ) :
    ksDistContactUpper n lamP lamD rd =
      ksDistOnNonneg (contactCDF n lamP lamD rd) (contactUpperBound1 n lamP lamD rd) := by rfl

/-- K-S distance $D^{\mathrm{KS}}_{C,L}$ between exact contact CDF and `contactLowerBound1`
(`Arxiv_version_1.tex:647`). -/
def ksDistContactLower (n : ℕ) (lamP lamD rd : ℝ) : ℝ :=
  ksDistOnNonneg (contactCDF n lamP lamD rd) (contactLowerBound1 n lamP lamD rd)
/-- Definitional equality for `ksDistContactLower`. -/
theorem ksDistContactLower_def : ksDistContactLower = fun n lamP lamD rd ↦
    ksDistOnNonneg (contactCDF n lamP lamD rd) (contactLowerBound1 n lamP lamD rd) := by rfl
/-- Evaluation lemma for `ksDistContactLower`. -/
@[simp, grind =] theorem ksDistContactLower_apply (n : ℕ) (lamP lamD rd : ℝ) :
    ksDistContactLower n lamP lamD rd =
      ksDistOnNonneg (contactCDF n lamP lamD rd) (contactLowerBound1 n lamP lamD rd) := by rfl

/-- K-S distance $D^{\mathrm{KS}}_{N,U}$ between exact NND CDF and `nndUpperBound1`
(`Arxiv_version_1.tex:659`). -/
def ksDistNNDUpper (n : ℕ) (lamP lamD rd : ℝ) : ℝ :=
  ksDistOnNonneg (nndCDF n lamP lamD rd) (nndUpperBound1 n lamP lamD rd)
/-- Definitional equality for `ksDistNNDUpper`. -/
theorem ksDistNNDUpper_def : ksDistNNDUpper = fun n lamP lamD rd ↦
    ksDistOnNonneg (nndCDF n lamP lamD rd) (nndUpperBound1 n lamP lamD rd) := by rfl
/-- Evaluation lemma for `ksDistNNDUpper`. -/
@[simp, grind =] theorem ksDistNNDUpper_apply (n : ℕ) (lamP lamD rd : ℝ) :
    ksDistNNDUpper n lamP lamD rd =
      ksDistOnNonneg (nndCDF n lamP lamD rd) (nndUpperBound1 n lamP lamD rd) := by rfl

/-- K-S distance $D^{\mathrm{KS}}_{N,L}$ between exact NND CDF and `nndLowerBound1`
(`Arxiv_version_1.tex:660`). -/
def ksDistNNDLower (n : ℕ) (lamP lamD rd : ℝ) : ℝ :=
  ksDistOnNonneg (nndCDF n lamP lamD rd) (nndLowerBound1 n lamP lamD rd)
/-- Definitional equality for `ksDistNNDLower`. -/
theorem ksDistNNDLower_def : ksDistNNDLower = fun n lamP lamD rd ↦
    ksDistOnNonneg (nndCDF n lamP lamD rd) (nndLowerBound1 n lamP lamD rd) := by rfl
/-- Evaluation lemma for `ksDistNNDLower`. -/
@[simp, grind =] theorem ksDistNNDLower_apply (n : ℕ) (lamP lamD rd : ℝ) :
    ksDistNNDLower n lamP lamD rd =
      ksDistOnNonneg (nndCDF n lamP lamD rd) (nndLowerBound1 n lamP lamD rd) := by rfl

/-- `ksDistContactUpper` is nonnegative. -/
theorem ksDistContactUpper_nonneg (n : ℕ) (lamP lamD rd : ℝ) :
    0 ≤ ksDistContactUpper n lamP lamD rd := ksDistOnNonneg_nonneg _ _

/-- `ksDistContactLower` is nonnegative. -/
theorem ksDistContactLower_nonneg (n : ℕ) (lamP lamD rd : ℝ) :
    0 ≤ ksDistContactLower n lamP lamD rd := ksDistOnNonneg_nonneg _ _

/-- `ksDistNNDUpper` is nonnegative. -/
theorem ksDistNNDUpper_nonneg (n : ℕ) (lamP lamD rd : ℝ) :
    0 ≤ ksDistNNDUpper n lamP lamD rd := ksDistOnNonneg_nonneg _ _

/-- `ksDistNNDLower` is nonnegative. -/
theorem ksDistNNDLower_nonneg (n : ℕ) (lamP lamD rd : ℝ) :
    0 ≤ ksDistNNDLower n lamP lamD rd := ksDistOnNonneg_nonneg _ _

/-- `ksDistContactUpper` is bounded above by `1`. -/
theorem ksDistContactUpper_le_one {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) :
    ksDistContactUpper n lamP lamD rd ≤ 1 :=
  ksDistOnNonneg_le_of_forall fun r hr ↦ abs_sub_le_iff.mpr
    ⟨by linarith [contactCDF_lt_one n lamP lamD rd r,
        contactUpperBound1_nonneg hn hlamP hlamD hrd hr],
      by linarith [contactUpperBound1_lt_one n lamP lamD rd r,
        contactCDF_nonneg (n := n) hlamP hlamD.le hrd.le hr]⟩

/-- `ksDistContactLower` is bounded above by `1`. -/
theorem ksDistContactLower_le_one {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) :
    ksDistContactLower n lamP lamD rd ≤ 1 :=
  ksDistOnNonneg_le_of_forall fun r hr ↦ abs_sub_le_iff.mpr
    ⟨by linarith [contactCDF_lt_one n lamP lamD rd r,
        contactLowerBound1_nonneg hn hlamP hlamD hrd hr],
      by linarith [contactLowerBound1_lt_one n lamP lamD rd r,
        contactCDF_nonneg (n := n) hlamP hlamD.le hrd.le hr]⟩

/-- `ksDistNNDUpper` is bounded above by `1`. -/
theorem ksDistNNDUpper_le_one {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) :
    ksDistNNDUpper n lamP lamD rd ≤ 1 :=
  ksDistOnNonneg_le_of_forall fun r hr ↦ abs_sub_le_iff.mpr
    ⟨by linarith [nndCDF_lt_one hn lamP lamD hrd r, nndUpperBound1_nonneg hn hlamP hlamD hrd hr],
      by linarith [nndUpperBound1_lt_one hn lamP hlamD hrd hr,
        nndCDF_nonneg hn hlamP hlamD.le hrd.le hr]⟩

/-- `ksDistNNDLower` is bounded above by `1`. -/
theorem ksDistNNDLower_le_one {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) :
    ksDistNNDLower n lamP lamD rd ≤ 1 :=
  ksDistOnNonneg_le_of_forall fun r hr ↦ abs_sub_le_iff.mpr
    ⟨by linarith [nndCDF_lt_one hn lamP lamD hrd r, nndLowerBound1_nonneg hn hlamP hlamD hrd hr],
      by linarith [nndLowerBound1_lt_one hn lamP hlamD hrd hr,
        nndCDF_nonneg hn hlamP hlamD.le hrd.le hr]⟩

/-- **Appendix E (`Arxiv_version_1.tex:651`)**: scaling invariance of `ksDistContactUpper`. -/
theorem ksDistContactUpper_scaling {n : ℕ} (hn : 1 ≤ n) (lamP : ℝ) {lamD rd k : ℝ}
    (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) (hk : 0 < k) :
    ksDistContactUpper n (lamP * k ^ n) (lamD * k ^ n) (rd / k) =
      ksDistContactUpper n lamP lamD rd :=
  ksDistOnNonneg_scaling hk
    (fun r _ ↦ contactCDF_scaling hn lamP lamD rd r hk)
    (fun _ hr ↦ contactUpperBound1_scaling hn lamP hlamD hrd hr hk)

/-- **Appendix E (`Arxiv_version_1.tex:652`)**: scaling invariance of `ksDistContactLower`. -/
theorem ksDistContactLower_scaling {n : ℕ} (hn : 1 ≤ n) (lamP lamD rd : ℝ) {k : ℝ} (hk : 0 < k) :
    ksDistContactLower n (lamP * k ^ n) (lamD * k ^ n) (rd / k) =
      ksDistContactLower n lamP lamD rd :=
  ksDistOnNonneg_scaling hk
    (fun r _ ↦ contactCDF_scaling hn lamP lamD rd r hk)
    (fun r _ ↦ contactLowerBound1_scaling n lamP lamD rd r hk)

/-- **Appendix E**: scaling invariance of `ksDistNNDUpper`. -/
theorem ksDistNNDUpper_scaling {n : ℕ} (hn : 1 ≤ n) (lamP : ℝ) {lamD rd k : ℝ}
    (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) (hk : 0 < k) :
    ksDistNNDUpper n (lamP * k ^ n) (lamD * k ^ n) (rd / k) =
      ksDistNNDUpper n lamP lamD rd :=
  ksDistOnNonneg_scaling hk
    (fun r _ ↦ nndCDF_scaling hn lamP lamD rd r hk)
    (fun _ hr ↦ nndUpperBound1_scaling hn lamP hlamD hrd hr hk)

/-- **Appendix E**: scaling invariance of `ksDistNNDLower`. -/
theorem ksDistNNDLower_scaling {n : ℕ} (hn : 1 ≤ n) (lamP : ℝ) {lamD rd k : ℝ}
    (hlamD : 0 ≤ lamD) (hk : 0 < k) :
    ksDistNNDLower n (lamP * k ^ n) (lamD * k ^ n) (rd / k) =
      ksDistNNDLower n lamP lamD rd :=
  ksDistOnNonneg_scaling hk
    (fun r _ ↦ nndCDF_scaling hn lamP lamD rd r hk)
    (fun _ _ ↦ nndLowerBound1_scaling n lamP hlamD hk)

private lemma rpow_inv_nat_pow {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    (a ^ ((n : ℝ)⁻¹)) ^ n = a := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, inv_mul_cancel₀ hn0, Real.rpow_one]

private lemma reparam_density_scaling {n : ℕ} (hn : 1 ≤ n) (m : ℝ) {l1 l2 rd : ℝ}
    (hl1 : 0 < l1) (hl2 : 0 < l2) (hrd : 0 < rd) :
    let k := (l2 / l1) ^ ((n : ℝ)⁻¹)
    0 < k ∧ l1 * k ^ n = l2 ∧
      (m / (Metric.unitBallVolume n * rd ^ n)) * k ^ n =
        m / (Metric.unitBallVolume n * (rd / k) ^ n) := by
  dsimp only
  set k := (l2 / l1) ^ ((n : ℝ)⁻¹)
  have hk : 0 < k := Real.rpow_pos_of_pos (div_pos hl2 hl1) _
  have hkn : k ^ n = l2 / l1 := rpow_inv_nat_pow hn (div_pos hl2 hl1).le
  have hlamP : l1 * k ^ n = l2 := by rw [hkn]; field_simp [hl1.ne']
  have hvn0 : Metric.unitBallVolume n ≠ 0 := (Metric.unitBallVolume_pos n).ne'
  have hrd0 : rd ^ n ≠ 0 := pow_ne_zero n hrd.ne'
  have hkn0 : k ^ n ≠ 0 := pow_ne_zero n hk.ne'
  refine ⟨hk, hlamP, ?_⟩
  rw [div_pow]; field_simp

private lemma iSup_eq_of_reparam {D : ℝ → ℝ → ℝ}
    (hbdd : ∀ lamP : ℝ, 0 < lamP → BddAbove (Set.range fun rd : Ioi (0 : ℝ) ↦ D lamP rd.1))
    (hrep : ∀ (lamP₁ lamP₂ rd : ℝ), 0 < lamP₁ → 0 < lamP₂ → 0 < rd →
      ∃ k : ℝ, 0 < k ∧ D lamP₁ rd = D lamP₂ (rd / k))
    {lamP₁ lamP₂ : ℝ} (h1 : 0 < lamP₁) (h2 : 0 < lamP₂) :
    (⨆ rd : Ioi (0 : ℝ), D lamP₁ rd.1) = ⨆ rd : Ioi (0 : ℝ), D lamP₂ rd.1 := by
  refine le_antisymm (ciSup_le fun rd ↦ ?_) (ciSup_le fun rd ↦ ?_)
  · obtain ⟨k, hk, heq⟩ := hrep lamP₁ lamP₂ rd.1 h1 h2 rd.2
    rw [heq]
    exact le_ciSup (hbdd lamP₂ h2) ⟨rd.1 / k, div_pos rd.2 hk⟩
  · obtain ⟨k, hk, heq⟩ := hrep lamP₂ lamP₁ rd.1 h2 h1 rd.2
    rw [heq]
    exact le_ciSup (hbdd lamP₁ h1) ⟨rd.1 / k, div_pos rd.2 hk⟩

/-- **Appendix E (`Arxiv_version_1.tex:654-656`)**: reparametrization identity showing that
`ksDistContactUpper` at `(lamP₂, rd / (lamP₂ / lamP₁) ^ (1 / n))` equals `ksDistContactUpper` at
`(lamP₁, rd)` with fixed `m`. -/
theorem ksDistContactUpper_reparam {n : ℕ} (hn : 1 ≤ n) {lamP₁ lamP₂ m rd : ℝ}
    (h1 : 0 < lamP₁) (h2 : 0 < lamP₂) (hm : 0 ≤ m) (hrd : 0 < rd) :
    let k := (lamP₂ / lamP₁) ^ ((n : ℝ)⁻¹)
    ksDistContactUpper n lamP₂ (m / (Metric.unitBallVolume n * (rd / k) ^ n)) (rd / k) =
      ksDistContactUpper n lamP₁ (m / (Metric.unitBallVolume n * rd ^ n)) rd := by
  dsimp only
  obtain ⟨hk, hlamP, hlamD⟩ := reparam_density_scaling hn m h1 h2 hrd
  have hres := ksDistContactUpper_scaling hn lamP₁
    (lamD := m / (Metric.unitBallVolume n * rd ^ n))
    (by have := Metric.unitBallVolume_pos n; positivity) hrd.le hk
  rw [hlamP, hlamD] at hres
  exact hres

/-- **Appendix E (`Arxiv_version_1.tex:655-656`)**: $\sup_{r_{\mathrm{d}} > 0}
D^{\mathrm{KS}}_{C,U}(r_{\mathrm{d}}, \lambda_{\mathrm{p}}, m)$ is independent of
$\lambda_{\mathrm{p}} > 0$. -/
theorem iSup_ksDistContactUpper_eq {n : ℕ} (hn : 1 ≤ n) {m lamP₁ lamP₂ : ℝ}
    (hm : 0 < m) (h1 : 0 < lamP₁) (h2 : 0 < lamP₂) :
    (⨆ rd : Ioi (0 : ℝ),
        ksDistContactUpper n lamP₁ (m / (Metric.unitBallVolume n * rd.1 ^ n)) rd.1) =
      ⨆ rd : Ioi (0 : ℝ),
        ksDistContactUpper n lamP₂ (m / (Metric.unitBallVolume n * rd.1 ^ n)) rd.1 := by
  refine iSup_eq_of_reparam (D := fun lamP rd ↦
      ksDistContactUpper n lamP (m / (Metric.unitBallVolume n * rd ^ n)) rd)
    (fun lamP hP ↦ ⟨1, fun _ ⟨rd, h⟩ ↦ h ▸ ksDistContactUpper_le_one hn hP.le
      (div_pos hm (mul_pos (Metric.unitBallVolume_pos n) (pow_pos rd.2 n))) rd.2⟩)
    (fun l1 l2 rd hl1 hl2 hrd ↦ ?_) h1 h2
  exact ⟨(l2 / l1) ^ ((n : ℝ)⁻¹), Real.rpow_pos_of_pos (div_pos hl2 hl1) _,
    (ksDistContactUpper_reparam hn hl1 hl2 hm.le hrd).symm⟩

/-- **Appendix E**: $\sup_{r_{\mathrm{d}} > 0} D^{\mathrm{KS}}_{C,L}(r_{\mathrm{d}},
\lambda_{\mathrm{p}}, m)$ is independent of $\lambda_{\mathrm{p}} > 0$. -/
theorem iSup_ksDistContactLower_eq {n : ℕ} (hn : 1 ≤ n) {m lamP₁ lamP₂ : ℝ}
    (hm : 0 < m) (h1 : 0 < lamP₁) (h2 : 0 < lamP₂) :
    (⨆ rd : Ioi (0 : ℝ),
        ksDistContactLower n lamP₁ (m / (Metric.unitBallVolume n * rd.1 ^ n)) rd.1) =
      ⨆ rd : Ioi (0 : ℝ),
        ksDistContactLower n lamP₂ (m / (Metric.unitBallVolume n * rd.1 ^ n)) rd.1 := by
  refine iSup_eq_of_reparam (D := fun lamP rd ↦
      ksDistContactLower n lamP (m / (Metric.unitBallVolume n * rd ^ n)) rd)
    (fun lamP hP ↦ ⟨1, fun _ ⟨rd, h⟩ ↦ h ▸ ksDistContactLower_le_one hn hP.le
      (div_pos hm (mul_pos (Metric.unitBallVolume_pos n) (pow_pos rd.2 n))) rd.2⟩)
    (fun l1 l2 rd hl1 hl2 hrd ↦ ?_) h1 h2
  obtain ⟨hk, hlamP, hlamD⟩ := reparam_density_scaling hn m hl1 hl2 hrd
  have hres := ksDistContactLower_scaling hn l1 (m / (Metric.unitBallVolume n * rd ^ n)) rd hk
  rw [hlamP, hlamD] at hres
  exact ⟨_, hk, hres.symm⟩

/-- **Appendix E**: $\sup_{r_{\mathrm{d}} > 0} D^{\mathrm{KS}}_{N,U}(r_{\mathrm{d}},
\lambda_{\mathrm{p}}, m)$ is independent of $\lambda_{\mathrm{p}} > 0$. -/
theorem iSup_ksDistNNDUpper_eq {n : ℕ} (hn : 1 ≤ n) {m lamP₁ lamP₂ : ℝ}
    (hm : 0 < m) (h1 : 0 < lamP₁) (h2 : 0 < lamP₂) :
    (⨆ rd : Ioi (0 : ℝ),
        ksDistNNDUpper n lamP₁ (m / (Metric.unitBallVolume n * rd.1 ^ n)) rd.1) =
      ⨆ rd : Ioi (0 : ℝ),
        ksDistNNDUpper n lamP₂ (m / (Metric.unitBallVolume n * rd.1 ^ n)) rd.1 := by
  refine iSup_eq_of_reparam (D := fun lamP rd ↦
      ksDistNNDUpper n lamP (m / (Metric.unitBallVolume n * rd ^ n)) rd)
    (fun lamP hP ↦ ⟨1, fun _ ⟨rd, h⟩ ↦ h ▸ ksDistNNDUpper_le_one hn hP.le
      (div_pos hm (mul_pos (Metric.unitBallVolume_pos n) (pow_pos rd.2 n))) rd.2⟩)
    (fun l1 l2 rd hl1 hl2 hrd ↦ ?_) h1 h2
  obtain ⟨hk, hlamP, hlamD⟩ := reparam_density_scaling hn m hl1 hl2 hrd
  have hres := ksDistNNDUpper_scaling hn l1 (lamD := m / (Metric.unitBallVolume n * rd ^ n))
    (by have := Metric.unitBallVolume_pos n; positivity) hrd.le hk
  rw [hlamP, hlamD] at hres
  exact ⟨_, hk, hres.symm⟩

/-- **Appendix E**: $\sup_{r_{\mathrm{d}} > 0} D^{\mathrm{KS}}_{N,L}(r_{\mathrm{d}},
\lambda_{\mathrm{p}}, m)$ is independent of $\lambda_{\mathrm{p}} > 0$. -/
theorem iSup_ksDistNNDLower_eq {n : ℕ} (hn : 1 ≤ n) {m lamP₁ lamP₂ : ℝ}
    (hm : 0 < m) (h1 : 0 < lamP₁) (h2 : 0 < lamP₂) :
    (⨆ rd : Ioi (0 : ℝ),
        ksDistNNDLower n lamP₁ (m / (Metric.unitBallVolume n * rd.1 ^ n)) rd.1) =
      ⨆ rd : Ioi (0 : ℝ),
        ksDistNNDLower n lamP₂ (m / (Metric.unitBallVolume n * rd.1 ^ n)) rd.1 := by
  refine iSup_eq_of_reparam (D := fun lamP rd ↦
      ksDistNNDLower n lamP (m / (Metric.unitBallVolume n * rd ^ n)) rd)
    (fun lamP hP ↦ ⟨1, fun _ ⟨rd, h⟩ ↦ h ▸ ksDistNNDLower_le_one hn hP.le
      (div_pos hm (mul_pos (Metric.unitBallVolume_pos n) (pow_pos rd.2 n))) rd.2⟩)
    (fun l1 l2 rd hl1 hl2 hrd ↦ ?_) h1 h2
  obtain ⟨hk, hlamP, hlamD⟩ := reparam_density_scaling hn m hl1 hl2 hrd
  have hres := ksDistNNDLower_scaling hn l1 (lamD := m / (Metric.unitBallVolume n * rd ^ n))
    (rd := rd) (by have := Metric.unitBallVolume_pos n; positivity) hk
  rw [hlamP, hlamD] at hres
  exact ⟨_, hk, hres.symm⟩

/-! ### Metric (B): Average (Mean) Deviation (Appendix E) -/

/-- Mean deviation $D^{\mathrm{Avg}}_{C,U}$ of the contact upper bound
(`Arxiv_version_1.tex:666`). -/
def avgDevContactUpper (n : ℕ) (lamP lamD rd : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ),
    |contactCDF n lamP lamD rd r - contactUpperBound1 n lamP lamD rd r| *
      contactPDF n lamP lamD rd r
/-- Definitional equality for `avgDevContactUpper`. -/
theorem avgDevContactUpper_def : avgDevContactUpper = fun n lamP lamD rd ↦
    ∫ r in Ioi (0 : ℝ),
      |contactCDF n lamP lamD rd r - contactUpperBound1 n lamP lamD rd r| *
        contactPDF n lamP lamD rd r := by rfl
/-- Evaluation lemma for `avgDevContactUpper`. -/
@[simp, grind =] theorem avgDevContactUpper_apply (n : ℕ) (lamP lamD rd : ℝ) :
    avgDevContactUpper n lamP lamD rd =
      ∫ r in Ioi (0 : ℝ),
        |contactCDF n lamP lamD rd r - contactUpperBound1 n lamP lamD rd r| *
          contactPDF n lamP lamD rd r := by rfl

/-- Mean deviation $D^{\mathrm{Avg}}_{C,L}$ of the contact lower bound
(`Arxiv_version_1.tex:667`). -/
def avgDevContactLower (n : ℕ) (lamP lamD rd : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ),
    |contactCDF n lamP lamD rd r - contactLowerBound1 n lamP lamD rd r| *
      contactPDF n lamP lamD rd r
/-- Definitional equality for `avgDevContactLower`. -/
theorem avgDevContactLower_def : avgDevContactLower = fun n lamP lamD rd ↦
    ∫ r in Ioi (0 : ℝ),
      |contactCDF n lamP lamD rd r - contactLowerBound1 n lamP lamD rd r| *
        contactPDF n lamP lamD rd r := by rfl
/-- Evaluation lemma for `avgDevContactLower`. -/
@[simp, grind =] theorem avgDevContactLower_apply (n : ℕ) (lamP lamD rd : ℝ) :
    avgDevContactLower n lamP lamD rd =
      ∫ r in Ioi (0 : ℝ),
        |contactCDF n lamP lamD rd r - contactLowerBound1 n lamP lamD rd r| *
          contactPDF n lamP lamD rd r := by rfl

/-- Mean deviation $D^{\mathrm{Avg}}_{N,U}$ of the NND upper bound (`Arxiv_version_1.tex:668`). -/
def avgDevNNDUpper (n : ℕ) (lamP lamD rd : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ),
    |nndCDF n lamP lamD rd r - nndUpperBound1 n lamP lamD rd r| *
      nndPDF n lamP lamD rd r
/-- Definitional equality for `avgDevNNDUpper`. -/
theorem avgDevNNDUpper_def : avgDevNNDUpper = fun n lamP lamD rd ↦
    ∫ r in Ioi (0 : ℝ),
      |nndCDF n lamP lamD rd r - nndUpperBound1 n lamP lamD rd r| *
        nndPDF n lamP lamD rd r := by rfl
/-- Evaluation lemma for `avgDevNNDUpper`. -/
@[simp, grind =] theorem avgDevNNDUpper_apply (n : ℕ) (lamP lamD rd : ℝ) :
    avgDevNNDUpper n lamP lamD rd =
      ∫ r in Ioi (0 : ℝ),
        |nndCDF n lamP lamD rd r - nndUpperBound1 n lamP lamD rd r| *
          nndPDF n lamP lamD rd r := by rfl

/-- Mean deviation $D^{\mathrm{Avg}}_{N,L}$ of the NND lower bound (`Arxiv_version_1.tex:669`). -/
def avgDevNNDLower (n : ℕ) (lamP lamD rd : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ),
    |nndCDF n lamP lamD rd r - nndLowerBound1 n lamP lamD rd r| *
      nndPDF n lamP lamD rd r
/-- Definitional equality for `avgDevNNDLower`. -/
theorem avgDevNNDLower_def : avgDevNNDLower = fun n lamP lamD rd ↦
    ∫ r in Ioi (0 : ℝ),
      |nndCDF n lamP lamD rd r - nndLowerBound1 n lamP lamD rd r| *
        nndPDF n lamP lamD rd r := by rfl
/-- Evaluation lemma for `avgDevNNDLower`. -/
@[simp, grind =] theorem avgDevNNDLower_apply (n : ℕ) (lamP lamD rd : ℝ) :
    avgDevNNDLower n lamP lamD rd =
      ∫ r in Ioi (0 : ℝ),
        |nndCDF n lamP lamD rd r - nndLowerBound1 n lamP lamD rd r| *
          nndPDF n lamP lamD rd r := by rfl

private lemma measurable_betaRadius (rd : ℝ) : Measurable fun r ↦ betaRadius r rd := by
  simp_rw [betaRadius_apply]
  exact (continuous_id.min continuous_const).measurable

private lemma measurable_abs_sub (rd : ℝ) : Measurable fun r : ℝ ↦ |r - rd| :=
  continuous_abs.measurable.comp (measurable_id.sub measurable_const)

private lemma measurable_add_const (rd : ℝ) : Measurable fun r : ℝ ↦ r + rd :=
  measurable_id.add measurable_const

private lemma measurable_contactUpperBound1 (n : ℕ) (lamP lamD rd : ℝ) :
    Measurable (contactUpperBound1 n lamP lamD rd) := by
  have hbr := measurable_betaRadius rd
  have had := measurable_add_const rd
  have hab := measurable_abs_sub rd
  have hm : ∀ k : ℕ, Measurable fun r : ℝ ↦
      ((-1 : ℝ) ^ (n - 1 - k) / (k.factorial : ℝ)) *
        (lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1)) ^ ((k : ℝ) - (n : ℝ)) *
        ((r + rd) ^ k - |r - rd| ^ k * Real.exp (-(2 ^ n * lamD * betaRadius r rd ^ n))) := by
    intro k
    refine (measurable_const.mul ((measurable_const.mul (hbr.pow_const (n - 1))).pow_const _)).mul
      ((had.pow_const k).sub ((hab.pow_const k).mul ?_))
    exact (measurable_const.mul (hbr.pow_const n)).neg.exp
  rw [contactUpperBound1_def]
  refine measurable_const.sub (Measurable.exp (measurable_const.mul ?_))
  refine ((had.pow_const n).sub ((hab.pow_const n).mul ?_)).sub
    (measurable_const.mul (Finset.measurable_sum (Finset.range n) fun k _ ↦ hm k))
  exact (measurable_const.mul (hbr.pow_const n)).exp

private lemma measurable_contactLowerBound1 (n : ℕ) (lamP lamD rd : ℝ) :
    Measurable (contactLowerBound1 n lamP lamD rd) := by
  have hbr := measurable_betaRadius rd
  have had := measurable_add_const rd
  have hab := measurable_abs_sub rd
  have hm : ∀ i : ℕ, Measurable fun r : ℝ ↦
      (Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i * (2 : ℝ) ^ (i + 1) *
        (lamD * Metric.unitBallVolume n * (r + rd) ^ n) ^ (-(((i : ℝ) + 1) / (n : ℝ))) *
        TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
          (lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) := fun i ↦
    (measurable_const.mul ((measurable_const.mul (had.pow_const n)).pow_const _)).mul
      ((TauCeti.continuous_lowerIncompleteGamma _).measurable.comp
        (measurable_const.mul (hbr.pow_const n)))
  rw [contactLowerBound1_def]
  refine measurable_const.sub (Measurable.exp (measurable_const.mul ?_))
  refine ((had.pow_const n).sub ((hab.pow_const n).mul ?_)).sub
    ((had.pow_const n).mul (Finset.measurable_sum (Finset.range n) fun i _ ↦ hm i))
  exact (measurable_const.mul (hbr.pow_const n)).exp

private lemma measurable_nndUpperBound1 (n : ℕ) (lamP lamD rd : ℝ) :
    Measurable (nndUpperBound1 n lamP lamD rd) := by
  have hbr := measurable_betaRadius rd
  have hab := measurable_abs_sub rd
  have hc := measurable_contactUpperBound1 n lamP lamD rd
  have h1 : Measurable fun r : ℝ ↦
      1 - (1 - contactUpperBound1 n lamP lamD rd r) * (rd ^ n)⁻¹ *
        (Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) * |r - rd| ^ n +
          ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - k) *
            ((n.factorial : ℝ) / (k.factorial : ℝ)) *
            (lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1)) ^ ((k : ℝ) - (n : ℝ)) *
            (Real.exp (-(lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1) * r)) * rd ^ k -
              Real.exp (-(lamD * 2 ^ n * betaRadius r rd ^ n)) * |r - rd| ^ k)) := by
    have hs : ∀ k : ℕ, Measurable fun r : ℝ ↦
        (-1 : ℝ) ^ (n - 1 - k) * ((n.factorial : ℝ) / (k.factorial : ℝ)) *
          (lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1)) ^ ((k : ℝ) - (n : ℝ)) *
          (Real.exp (-(lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1) * r)) * rd ^ k -
            Real.exp (-(lamD * 2 ^ n * betaRadius r rd ^ n)) * |r - rd| ^ k) := fun k ↦
      (measurable_const.mul ((measurable_const.mul (hbr.pow_const (n - 1))).pow_const _)).mul
        ((((((measurable_const.mul (hbr.pow_const (n - 1))).mul measurable_id).neg.exp).mul_const
          _)).sub (((measurable_const.mul (hbr.pow_const n)).neg.exp).mul (hab.pow_const k)))
    refine measurable_const.sub (((measurable_const.sub hc).mul_const _).mul ?_)
    refine (((measurable_const.mul (hbr.pow_const n)).exp).mul (hab.pow_const n)).add
      (Finset.measurable_sum (Finset.range n) fun k _ ↦ hs k)
  have h2 : Measurable fun r : ℝ ↦
      1 - (1 - contactUpperBound1 n lamP lamD rd r) * Real.exp (-meanDaughterCount n lamD rd) :=
    measurable_const.sub ((measurable_const.sub hc).mul_const _)
  rw [nndUpperBound1_def]
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) h1 h2

private lemma measurable_nndLowerBound1 (n : ℕ) (lamP lamD rd : ℝ) :
    Measurable (nndLowerBound1 n lamP lamD rd) := by
  have hbr := measurable_betaRadius rd
  have had := measurable_add_const rd
  have hab := measurable_abs_sub rd
  have hc := measurable_contactLowerBound1 n lamP lamD rd
  have h1 : Measurable fun r : ℝ ↦
      1 - (1 - contactLowerBound1 n lamP lamD rd r) * (rd ^ n)⁻¹ *
        (Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) * |r - rd| ^ n +
          ∑ i ∈ Finset.range n, (Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i *
            (r + rd) ^ (n - 1 - i) *
            ((lamD * Metric.unitBallVolume n)⁻¹ * 2 ^ n) ^ (((i : ℝ) + 1) / (n : ℝ)) *
            (TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
                (lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) -
              TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
                (lamD * Metric.unitBallVolume n * (2 : ℝ) ^ (-(n : ℤ)) * r ^ n))) := by
    have hs : ∀ i : ℕ, Measurable fun r : ℝ ↦
        (Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i * (r + rd) ^ (n - 1 - i) *
          ((lamD * Metric.unitBallVolume n)⁻¹ * 2 ^ n) ^ (((i : ℝ) + 1) / (n : ℝ)) *
          (TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
              (lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) -
            TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
              (lamD * Metric.unitBallVolume n * (2 : ℝ) ^ (-(n : ℤ)) * r ^ n)) := fun i ↦
      (((measurable_const.mul (had.pow_const (n - 1 - i))).mul_const _).mul
        (((TauCeti.continuous_lowerIncompleteGamma _).measurable.comp
          (measurable_const.mul (hbr.pow_const n))).sub
          ((TauCeti.continuous_lowerIncompleteGamma _).measurable.comp
            (measurable_const.mul (measurable_id.pow_const n)))))
    refine measurable_const.sub (((measurable_const.sub hc).mul_const _).mul ?_)
    refine (((measurable_const.mul (hbr.pow_const n)).exp).mul (hab.pow_const n)).add
      (Finset.measurable_sum (Finset.range n) fun i _ ↦ hs i)
  have h2 : Measurable fun r : ℝ ↦
      1 - (1 - contactLowerBound1 n lamP lamD rd r) * Real.exp (-meanDaughterCount n lamD rd) :=
    measurable_const.sub ((measurable_const.sub hc).mul_const _)
  rw [nndLowerBound1_def]
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) h1 h2

/-- `avgDevContactUpper` is nonnegative. -/
theorem avgDevContactUpper_nonneg {n : ℕ} {lamP lamD rd : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) :
    0 ≤ avgDevContactUpper n lamP lamD rd :=
  setIntegral_nonneg measurableSet_Ioi fun _ hr ↦
    mul_nonneg (abs_nonneg _) (contactPDF_nonneg hlamP hlamD hrd hr.le)

/-- `avgDevContactLower` is nonnegative. -/
theorem avgDevContactLower_nonneg {n : ℕ} {lamP lamD rd : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) :
    0 ≤ avgDevContactLower n lamP lamD rd :=
  setIntegral_nonneg measurableSet_Ioi fun _ hr ↦
    mul_nonneg (abs_nonneg _) (contactPDF_nonneg hlamP hlamD hrd hr.le)

/-- `avgDevNNDUpper` is nonnegative. -/
theorem avgDevNNDUpper_nonneg {n : ℕ} {lamP lamD rd : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) :
    0 ≤ avgDevNNDUpper n lamP lamD rd :=
  setIntegral_nonneg measurableSet_Ioi fun _ hr ↦
    mul_nonneg (abs_nonneg _) (nndPDF_nonneg hlamP hlamD hrd hr.le)

/-- `avgDevNNDLower` is nonnegative. -/
theorem avgDevNNDLower_nonneg {n : ℕ} {lamP lamD rd : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) :
    0 ≤ avgDevNNDLower n lamP lamD rd :=
  setIntegral_nonneg measurableSet_Ioi fun _ hr ↦
    mul_nonneg (abs_nonneg _) (nndPDF_nonneg hlamP hlamD hrd hr.le)

private lemma avgDev_le_ksDist_aux {F G f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ioi 0) volume)
    (hf_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ f r)
    (hf_mass : ∫ r in Ioi (0 : ℝ), f r = 1)
    (hF_meas : AEStronglyMeasurable F (volume.restrict (Ioi 0)))
    (hG_meas : Measurable G)
    (hbdd : BddAbove (Set.range fun r : Ici (0 : ℝ) ↦ |F r.1 - G r.1|))
    (hle1 : ∀ r ∈ Ioi (0 : ℝ), |F r - G r| ≤ 1) :
    (∫ r in Ioi (0 : ℝ), |F r - G r| * f r) ≤ ksDistOnNonneg F G := by
  have hint : IntegrableOn (fun r ↦ |F r - G r| * f r) (Ioi 0) volume := by
    refine hf_int.mono' ((hF_meas.sub hG_meas.aestronglyMeasurable).norm.mul hf_int.1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hf_nn r hr)]
    exact mul_le_of_le_one_left (hf_nn r hr) (hle1 r hr)
  calc ∫ r in Ioi (0 : ℝ), |F r - G r| * f r
      ≤ ∫ r in Ioi (0 : ℝ), ksDistOnNonneg F G * f r := by
        refine setIntegral_mono_on hint (hf_int.const_mul _) measurableSet_Ioi fun r hr ↦ ?_
        exact mul_le_mul_of_nonneg_right (abs_sub_le_ksDistOnNonneg hbdd hr.le) (hf_nn r hr)
    _ = ksDistOnNonneg F G * ∫ r in Ioi (0 : ℝ), f r := by rw [integral_const_mul]
    _ = ksDistOnNonneg F G := by rw [hf_mass, mul_one]

/-- Mean deviation `avgDevContactUpper` is bounded above by the K-S distance
`ksDistContactUpper`. -/
theorem avgDevContactUpper_le_ksDist {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd : ℝ}
    (hlamP : 0 < lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) :
    avgDevContactUpper n lamP lamD rd ≤ ksDistContactUpper n lamP lamD rd := by
  have hF_meas : AEStronglyMeasurable (contactCDF n lamP lamD rd) (volume.restrict (Ioi 0)) :=
    (ContinuousOn.aestronglyMeasurable (fun r hr ↦
      (hasDerivAt_contactCDF hn lamP lamD hrd hr).continuousAt.continuousWithinAt)
      measurableSet_Ioi)
  have hle1 : ∀ r : ℝ, 0 ≤ r →
      |contactCDF n lamP lamD rd r - contactUpperBound1 n lamP lamD rd r| ≤ 1 := fun r hr ↦
    abs_sub_le_iff.mpr ⟨by linarith [contactCDF_lt_one n lamP lamD rd r,
      contactUpperBound1_nonneg hn hlamP.le hlamD hrd hr],
      by linarith [contactUpperBound1_lt_one n lamP lamD rd r,
      contactCDF_nonneg (n := n) hlamP.le hlamD.le hrd.le hr]⟩
  exact avgDev_le_ksDist_aux (integrableOn_Ioi_contactPDF hn hlamP hlamD hrd)
    (fun _ hr ↦ contactPDF_nonneg hlamP.le hlamD.le hrd.le hr.le)
    (integral_Ioi_contactPDF hn hlamP hlamD hrd) hF_meas
    (measurable_contactUpperBound1 n lamP lamD rd)
    ⟨1, fun _ ⟨r, h⟩ ↦ h ▸ hle1 r.1 r.2⟩ fun r hr ↦ hle1 r hr.le

/-- `avgDevContactUpper` is bounded above by `1`. -/
theorem avgDevContactUpper_le_one {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd : ℝ}
    (hlamP : 0 < lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) :
    avgDevContactUpper n lamP lamD rd ≤ 1 :=
  (avgDevContactUpper_le_ksDist hn hlamP hlamD hrd).trans
    (ksDistContactUpper_le_one hn hlamP.le hlamD hrd)

/-- Mean deviation `avgDevContactLower` is bounded above by the K-S distance
`ksDistContactLower`. -/
theorem avgDevContactLower_le_ksDist {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd : ℝ}
    (hlamP : 0 < lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) :
    avgDevContactLower n lamP lamD rd ≤ ksDistContactLower n lamP lamD rd := by
  have hF_meas : AEStronglyMeasurable (contactCDF n lamP lamD rd) (volume.restrict (Ioi 0)) :=
    (ContinuousOn.aestronglyMeasurable (fun r hr ↦
      (hasDerivAt_contactCDF hn lamP lamD hrd hr).continuousAt.continuousWithinAt)
      measurableSet_Ioi)
  have hle1 : ∀ r : ℝ, 0 ≤ r →
      |contactCDF n lamP lamD rd r - contactLowerBound1 n lamP lamD rd r| ≤ 1 := fun r hr ↦
    abs_sub_le_iff.mpr ⟨by linarith [contactCDF_lt_one n lamP lamD rd r,
      contactLowerBound1_nonneg hn hlamP.le hlamD hrd hr],
      by linarith [contactLowerBound1_lt_one n lamP lamD rd r,
      contactCDF_nonneg (n := n) hlamP.le hlamD.le hrd.le hr]⟩
  exact avgDev_le_ksDist_aux (integrableOn_Ioi_contactPDF hn hlamP hlamD hrd)
    (fun _ hr ↦ contactPDF_nonneg hlamP.le hlamD.le hrd.le hr.le)
    (integral_Ioi_contactPDF hn hlamP hlamD hrd) hF_meas
    (measurable_contactLowerBound1 n lamP lamD rd)
    ⟨1, fun _ ⟨r, h⟩ ↦ h ▸ hle1 r.1 r.2⟩ fun r hr ↦ hle1 r hr.le

/-- `avgDevContactLower` is bounded above by `1`. -/
theorem avgDevContactLower_le_one {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd : ℝ}
    (hlamP : 0 < lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) :
    avgDevContactLower n lamP lamD rd ≤ 1 :=
  (avgDevContactLower_le_ksDist hn hlamP hlamD hrd).trans
    (ksDistContactLower_le_one hn hlamP.le hlamD hrd)

/-- Mean deviation `avgDevNNDUpper` is bounded above by the K-S distance `ksDistNNDUpper`. -/
theorem avgDevNNDUpper_le_ksDist {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd : ℝ}
    (hlamP : 0 < lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) :
    avgDevNNDUpper n lamP lamD rd ≤ ksDistNNDUpper n lamP lamD rd := by
  have hF_meas : AEStronglyMeasurable (nndCDF n lamP lamD rd) (volume.restrict (Ioi 0)) :=
    (ContinuousOn.aestronglyMeasurable (fun r hr ↦
      (hasDerivAt_nndCDF hn lamP lamD hrd hr).continuousAt.continuousWithinAt)
      measurableSet_Ioi)
  have hle1 : ∀ r : ℝ, 0 ≤ r →
      |nndCDF n lamP lamD rd r - nndUpperBound1 n lamP lamD rd r| ≤ 1 := fun r hr ↦
    abs_sub_le_iff.mpr ⟨by linarith [nndCDF_lt_one hn lamP lamD hrd r,
      nndUpperBound1_nonneg hn hlamP.le hlamD hrd hr],
      by linarith [nndUpperBound1_lt_one hn lamP hlamD hrd hr,
      nndCDF_nonneg hn hlamP.le hlamD.le hrd.le hr]⟩
  exact avgDev_le_ksDist_aux (integrableOn_Ioi_nndPDF hn hlamP hlamD hrd)
    (fun _ hr ↦ nndPDF_nonneg hlamP.le hlamD.le hrd.le hr.le)
    (integral_Ioi_nndPDF hn hlamP hlamD hrd) hF_meas
    (measurable_nndUpperBound1 n lamP lamD rd)
    ⟨1, fun _ ⟨r, h⟩ ↦ h ▸ hle1 r.1 r.2⟩ fun r hr ↦ hle1 r hr.le

/-- `avgDevNNDUpper` is bounded above by `1`. -/
theorem avgDevNNDUpper_le_one {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd : ℝ}
    (hlamP : 0 < lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) :
    avgDevNNDUpper n lamP lamD rd ≤ 1 :=
  (avgDevNNDUpper_le_ksDist hn hlamP hlamD hrd).trans
    (ksDistNNDUpper_le_one hn hlamP.le hlamD hrd)

/-- Mean deviation `avgDevNNDLower` is bounded above by the K-S distance `ksDistNNDLower`. -/
theorem avgDevNNDLower_le_ksDist {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd : ℝ}
    (hlamP : 0 < lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) :
    avgDevNNDLower n lamP lamD rd ≤ ksDistNNDLower n lamP lamD rd := by
  have hF_meas : AEStronglyMeasurable (nndCDF n lamP lamD rd) (volume.restrict (Ioi 0)) :=
    (ContinuousOn.aestronglyMeasurable (fun r hr ↦
      (hasDerivAt_nndCDF hn lamP lamD hrd hr).continuousAt.continuousWithinAt)
      measurableSet_Ioi)
  have hle1 : ∀ r : ℝ, 0 ≤ r →
      |nndCDF n lamP lamD rd r - nndLowerBound1 n lamP lamD rd r| ≤ 1 := fun r hr ↦
    abs_sub_le_iff.mpr ⟨by linarith [nndCDF_lt_one hn lamP lamD hrd r,
      nndLowerBound1_nonneg hn hlamP.le hlamD hrd hr],
      by linarith [nndLowerBound1_lt_one hn lamP hlamD hrd hr,
      nndCDF_nonneg hn hlamP.le hlamD.le hrd.le hr]⟩
  exact avgDev_le_ksDist_aux (integrableOn_Ioi_nndPDF hn hlamP hlamD hrd)
    (fun _ hr ↦ nndPDF_nonneg hlamP.le hlamD.le hrd.le hr.le)
    (integral_Ioi_nndPDF hn hlamP hlamD hrd) hF_meas
    (measurable_nndLowerBound1 n lamP lamD rd)
    ⟨1, fun _ ⟨r, h⟩ ↦ h ▸ hle1 r.1 r.2⟩ fun r hr ↦ hle1 r hr.le

/-- `avgDevNNDLower` is bounded above by `1`. -/
theorem avgDevNNDLower_le_one {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd : ℝ}
    (hlamP : 0 < lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) :
    avgDevNNDLower n lamP lamD rd ≤ 1 :=
  (avgDevNNDLower_le_ksDist hn hlamP hlamD hrd).trans
    (ksDistNNDLower_le_one hn hlamP.le hlamD hrd)

private lemma avgDev_scaling_aux {F F' G G' f f' : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hF : ∀ r ∈ Ioi (0 : ℝ), F' (r / k) = F r)
    (hG : ∀ r ∈ Ioi (0 : ℝ), G' (r / k) = G r)
    (hf : ∀ r ∈ Ioi (0 : ℝ), f' (r / k) = k * f r) :
    (∫ y in Ioi (0 : ℝ), |F' y - G' y| * f' y) = ∫ r in Ioi (0 : ℝ), |F r - G r| * f r := by
  have hcov := integral_comp_mul_left_Ioi' (fun y ↦ |F' y - G' y| * f' y) 0 (inv_pos.mpr hk)
  rw [mul_zero] at hcov
  rw [← hcov, smul_eq_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [← div_eq_inv_mul r k, hF r hr, hG r hr, hf r hr]
  have hk0 : k ≠ 0 := hk.ne'
  field_simp

/-- **Appendix E**: scaling invariance of `avgDevContactUpper`. -/
theorem avgDevContactUpper_scaling {n : ℕ} (hn : 1 ≤ n) (lamP : ℝ) {lamD rd k : ℝ}
    (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) (hk : 0 < k) :
    avgDevContactUpper n (lamP * k ^ n) (lamD * k ^ n) (rd / k) =
      avgDevContactUpper n lamP lamD rd :=
  avgDev_scaling_aux hk (fun r _ ↦ contactCDF_scaling hn lamP lamD rd r hk)
    (fun _ hr ↦ contactUpperBound1_scaling hn lamP hlamD hrd hr.le hk)
    (fun r _ ↦ contactPDF_scaling hn lamP lamD rd r hk)

/-- **Appendix E**: scaling invariance of `avgDevContactLower`. -/
theorem avgDevContactLower_scaling {n : ℕ} (hn : 1 ≤ n) (lamP lamD rd : ℝ) {k : ℝ}
    (hk : 0 < k) :
    avgDevContactLower n (lamP * k ^ n) (lamD * k ^ n) (rd / k) =
      avgDevContactLower n lamP lamD rd :=
  avgDev_scaling_aux hk (fun r _ ↦ contactCDF_scaling hn lamP lamD rd r hk)
    (fun r _ ↦ contactLowerBound1_scaling n lamP lamD rd r hk)
    (fun r _ ↦ contactPDF_scaling hn lamP lamD rd r hk)

/-- **Appendix E**: scaling invariance of `avgDevNNDUpper`. -/
theorem avgDevNNDUpper_scaling {n : ℕ} (hn : 1 ≤ n) (lamP : ℝ) {lamD rd k : ℝ}
    (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) (hk : 0 < k) :
    avgDevNNDUpper n (lamP * k ^ n) (lamD * k ^ n) (rd / k) =
      avgDevNNDUpper n lamP lamD rd :=
  avgDev_scaling_aux hk (fun r _ ↦ nndCDF_scaling hn lamP lamD rd r hk)
    (fun _ hr ↦ nndUpperBound1_scaling hn lamP hlamD hrd hr.le hk)
    (fun r _ ↦ nndPDF_scaling hn lamP lamD rd r hk)

/-- **Appendix E**: scaling invariance of `avgDevNNDLower`. -/
theorem avgDevNNDLower_scaling {n : ℕ} (hn : 1 ≤ n) (lamP : ℝ) {lamD rd k : ℝ}
    (hlamD : 0 ≤ lamD) (hk : 0 < k) :
    avgDevNNDLower n (lamP * k ^ n) (lamD * k ^ n) (rd / k) =
      avgDevNNDLower n lamP lamD rd :=
  avgDev_scaling_aux hk (fun r _ ↦ nndCDF_scaling hn lamP lamD rd r hk)
    (fun _ _ ↦ nndLowerBound1_scaling n lamP hlamD hk)
    (fun r _ ↦ nndPDF_scaling hn lamP lamD rd r hk)

/-! ### Metric (C): K-L Distance and Mathlib `InformationTheory.klDiv` Bridge (Appendix E) -/

/-- Kullback–Leibler divergence between two real densities `f` and `g` on `(0, ∞)`
(`Arxiv_version_1.tex:676-679`). -/
def klDivDensity (f g : ℝ → ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), f r * Real.log (f r / g r)
/-- Definitional equality for `klDivDensity`. -/
theorem klDivDensity_def : klDivDensity = fun f g ↦
    ∫ r in Ioi (0 : ℝ), f r * Real.log (f r / g r) := by rfl
/-- Evaluation lemma for `klDivDensity`. -/
@[simp, grind =] theorem klDivDensity_apply (f g : ℝ → ℝ) :
    klDivDensity f g = ∫ r in Ioi (0 : ℝ), f r * Real.log (f r / g r) := by rfl

/-- Bridge to Mathlib's `InformationTheory.klDiv`: for nonnegative densities `f, g` on `(0, ∞)`
of unit total mass with `f r ≠ 0 → 0 < g r` a.e. and integrable log-likelihood ratio,
`klDivDensity f g` equals `(InformationTheory.klDiv μ ν).toReal` for the induced probability
measures `μ, ν = (volume.restrict (Ioi 0)).withDensity (ENNReal.ofReal ∘ ·)`. -/
theorem klDivDensity_eq_toReal_klDiv {f g : ℝ → ℝ}
    (hf_meas : AEMeasurable f (volume.restrict (Ioi 0)))
    (hg_meas : AEMeasurable g (volume.restrict (Ioi 0)))
    (hf_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ f r) (hg_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ g r)
    (hf_int : IntegrableOn f (Ioi 0) volume) (hg_int : IntegrableOn g (Ioi 0) volume)
    (hf_mass : ∫ r in Ioi (0 : ℝ), f r = 1) (hg_mass : ∫ r in Ioi (0 : ℝ), g r = 1)
    (hg_pos : ∀ᵐ r ∂(volume.restrict (Ioi 0)), f r ≠ 0 → 0 < g r)
    (hlog_int : IntegrableOn (fun r ↦ f r * Real.log (f r / g r)) (Ioi 0) volume) :
    let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
    let μ : Measure ℝ := μ₀.withDensity fun r ↦ ENNReal.ofReal (f r)
    let ν : Measure ℝ := μ₀.withDensity fun r ↦ ENNReal.ofReal (g r)
    klDivDensity f g = (InformationTheory.klDiv μ ν).toReal := by
  dsimp only
  let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  let μ : Measure ℝ := μ₀.withDensity fun r ↦ ENNReal.ofReal (f r)
  let ν : Measure ℝ := μ₀.withDensity fun r ↦ ENNReal.ofReal (g r)
  have hf_ae : 0 ≤ᵐ[μ₀] f := (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hf_nn)
  have hg_ae : 0 ≤ᵐ[μ₀] g := (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hg_nn)
  have hμ_univ : μ Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int hf_ae, hf_mass, ENNReal.ofReal_one]
  have hν_univ : ν Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int hg_ae, hg_mass, ENNReal.ofReal_one]
  have hμ_prob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hμν : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_
    rw [withDensity_apply _ hs] at hνs ⊢
    rw [lintegral_eq_zero_iff'
      (hg_meas.ennreal_ofReal.mono_ac Measure.restrict_le_self.absolutelyContinuous)] at hνs
    rw [lintegral_eq_zero_iff'
      (hf_meas.ennreal_ofReal.mono_ac Measure.restrict_le_self.absolutelyContinuous)]
    have hg_pos_s : ∀ᵐ r ∂(μ₀.restrict s), f r ≠ 0 → 0 < g r :=
      ae_mono Measure.restrict_le_self hg_pos
    have hg_s : ∀ᵐ r ∂(μ₀.restrict s), 0 ≤ g r := ae_mono Measure.restrict_le_self hg_ae
    filter_upwards [hνs, hg_pos_s, hg_s] with r hr hrpos _
    have hgr0 : g r ≤ 0 := ENNReal.ofReal_eq_zero.mp hr
    by_cases hfz : f r = 0
    · simp [hfz]
    · exact absurd hgr0 (hrpos hfz).not_ge
  have hwith : ν.withDensity (fun r ↦ ENNReal.ofReal (f r / g r)) = μ := by
    have hm_g : AEMeasurable (fun r ↦ ENNReal.ofReal (g r)) μ₀ := hg_meas.ennreal_ofReal
    have hm_fg : AEMeasurable (fun r ↦ ENNReal.ofReal (f r / g r)) μ₀ :=
      (hf_meas.div hg_meas).ennreal_ofReal
    rw [← withDensity_mul₀ hm_g hm_fg]
    refine withDensity_congr_ae ?_
    filter_upwards [hf_ae, hg_ae, hg_pos] with r hfr hgr hrpos
    simp only [Pi.mul_apply]
    by_cases hfz : f r = 0
    · simp [hfz]
    · have hgp : 0 < g r := hrpos hfz
      rw [← ENNReal.ofReal_mul hgr, mul_div_cancel₀ _ hgp.ne']
  have hrn : μ.rnDeriv ν =ᵐ[μ] fun r ↦ ENNReal.ofReal (f r / g r) := by
    have hm_fg : AEMeasurable (fun r ↦ ENNReal.ofReal (f r / g r)) ν :=
      (hf_meas.div hg_meas).ennreal_ofReal.mono_ac (withDensity_absolutelyContinuous _ _)
    have hν_eq : μ.rnDeriv ν =ᵐ[ν] fun r ↦ ENNReal.ofReal (f r / g r) := by
      conv_lhs => rw [← hwith]
      exact Measure.rnDeriv_withDensity₀ ν hm_fg
    exact hμν.ae_eq hν_eq
  have hllr : llr μ ν =ᵐ[μ] fun r ↦ Real.log (f r / g r) := by
    have hfg_ae : ∀ᵐ r ∂μ, 0 ≤ f r / g r := by
      have hae0 : ∀ᵐ r ∂μ₀, 0 ≤ f r / g r := by
        filter_upwards [hf_ae, hg_ae] with _ hfr hgr using div_nonneg hfr hgr
      exact (withDensity_absolutelyContinuous _ _).ae_le hae0
    filter_upwards [hrn, hfg_ae] with r hr hnn
    rw [llr, hr, ENNReal.toReal_ofReal hnn]
  have h_int_llr : Integrable (llr μ ν) μ := by
    rw [integrable_congr hllr, TauCeti.Probability.integrable_withDensity_ofReal_iff hf_meas hf_ae]
    exact hlog_int
  rw [InformationTheory.toReal_klDiv_of_measure_eq hμν (by rw [hμ_univ, hν_univ]),
    integral_congr_ae hllr, TauCeti.Probability.integral_withDensity_ofReal hf_meas hf_ae]
  simp [klDivDensity_apply, smul_eq_mul]

/-- Gibbs' inequality for `klDivDensity`: nonnegative for probability densities on `(0, ∞)`. -/
theorem klDivDensity_nonneg {f g : ℝ → ℝ}
    (hf_meas : AEMeasurable f (volume.restrict (Ioi 0)))
    (hg_meas : AEMeasurable g (volume.restrict (Ioi 0)))
    (hf_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ f r) (hg_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ g r)
    (hf_int : IntegrableOn f (Ioi 0) volume) (hg_int : IntegrableOn g (Ioi 0) volume)
    (hf_mass : ∫ r in Ioi (0 : ℝ), f r = 1) (hg_mass : ∫ r in Ioi (0 : ℝ), g r = 1)
    (hg_pos : ∀ᵐ r ∂(volume.restrict (Ioi 0)), f r ≠ 0 → 0 < g r)
    (hlog_int : IntegrableOn (fun r ↦ f r * Real.log (f r / g r)) (Ioi 0) volume) :
    0 ≤ klDivDensity f g := by
  rw [klDivDensity_eq_toReal_klDiv hf_meas hg_meas hf_nn hg_nn hf_int hg_int hf_mass hg_mass
    hg_pos hlog_int]
  exact ENNReal.toReal_nonneg

/-- Radial PDF of `contactUpperBound1` (`\overline{f_{R_{\mathrm{C}}}}(r)`). -/
def contactUpperPDF (n : ℕ) (lamP lamD rd r : ℝ) : ℝ :=
  deriv (contactUpperBound1 n lamP lamD rd) r
/-- Definitional equality for `contactUpperPDF`. -/
theorem contactUpperPDF_def : contactUpperPDF = fun n lamP lamD rd r ↦
    deriv (contactUpperBound1 n lamP lamD rd) r := by rfl
/-- Evaluation lemma for `contactUpperPDF`. -/
@[simp, grind =] theorem contactUpperPDF_apply (n : ℕ) (lamP lamD rd r : ℝ) :
    contactUpperPDF n lamP lamD rd r = deriv (contactUpperBound1 n lamP lamD rd) r := by rfl

/-- Radial PDF of `contactLowerBound1` (`\underline{f_{R_{\mathrm{C}}}}(r)`). -/
def contactLowerPDF (n : ℕ) (lamP lamD rd r : ℝ) : ℝ :=
  deriv (contactLowerBound1 n lamP lamD rd) r
/-- Definitional equality for `contactLowerPDF`. -/
theorem contactLowerPDF_def : contactLowerPDF = fun n lamP lamD rd r ↦
    deriv (contactLowerBound1 n lamP lamD rd) r := by rfl
/-- Evaluation lemma for `contactLowerPDF`. -/
@[simp, grind =] theorem contactLowerPDF_apply (n : ℕ) (lamP lamD rd r : ℝ) :
    contactLowerPDF n lamP lamD rd r = deriv (contactLowerBound1 n lamP lamD rd) r := by rfl

/-- Radial PDF of `nndUpperBound1` (`\overline{f_{R_{\mathrm{N}}}}(r)`). -/
def nndUpperPDF (n : ℕ) (lamP lamD rd r : ℝ) : ℝ :=
  deriv (nndUpperBound1 n lamP lamD rd) r
/-- Definitional equality for `nndUpperPDF`. -/
theorem nndUpperPDF_def : nndUpperPDF = fun n lamP lamD rd r ↦
    deriv (nndUpperBound1 n lamP lamD rd) r := by rfl
/-- Evaluation lemma for `nndUpperPDF`. -/
@[simp, grind =] theorem nndUpperPDF_apply (n : ℕ) (lamP lamD rd r : ℝ) :
    nndUpperPDF n lamP lamD rd r = deriv (nndUpperBound1 n lamP lamD rd) r := by rfl

/-- Radial PDF of `nndLowerBound1` (`\underline{f_{R_{\mathrm{N}}}}(r)`). -/
def nndLowerPDF (n : ℕ) (lamP lamD rd r : ℝ) : ℝ :=
  deriv (nndLowerBound1 n lamP lamD rd) r
/-- Definitional equality for `nndLowerPDF`. -/
theorem nndLowerPDF_def : nndLowerPDF = fun n lamP lamD rd r ↦
    deriv (nndLowerBound1 n lamP lamD rd) r := by rfl
/-- Evaluation lemma for `nndLowerPDF`. -/
@[simp, grind =] theorem nndLowerPDF_apply (n : ℕ) (lamP lamD rd r : ℝ) :
    nndLowerPDF n lamP lamD rd r = deriv (nndLowerBound1 n lamP lamD rd) r := by rfl

private lemma deriv_scaling_of_Ioi_eq {F F' : ℝ → ℝ} {k r : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hF : ∀ ρ : ℝ, 0 < ρ → F' (ρ / k) = F ρ) :
    deriv F' (r / k) = k * deriv F r := by
  have hev : F' =ᶠ[𝓝 (r / k)] fun y ↦ F (k * y) := by
    refine Filter.Eventually.mono (isOpen_Ioi.mem_nhds (div_pos hr hk)) fun y hy ↦ ?_
    have hky : 0 < k * y := mul_pos hk hy
    have h1 := hF (k * y) hky
    rwa [mul_div_cancel_left₀ _ hk.ne'] at h1
  rw [hev.deriv_eq, deriv_comp_mul_left k F (r / k), smul_eq_mul, mul_div_cancel₀ _ hk.ne']

/-- **Appendix E**: scaling law `contactUpperPDF` multiplies by `k` under rescaling. -/
theorem contactUpperPDF_scaling {n : ℕ} (hn : 1 ≤ n) (lamP : ℝ) {lamD rd r k : ℝ}
    (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) (hr : 0 < r) (hk : 0 < k) :
    contactUpperPDF n (lamP * k ^ n) (lamD * k ^ n) (rd / k) (r / k) =
      k * contactUpperPDF n lamP lamD rd r :=
  deriv_scaling_of_Ioi_eq hk hr fun _ hρ ↦ contactUpperBound1_scaling hn lamP hlamD hrd hρ.le hk

/-- **Appendix E**: scaling law `contactLowerPDF` multiplies by `k` under rescaling. -/
theorem contactLowerPDF_scaling (n : ℕ) (lamP lamD rd : ℝ) {r k : ℝ}
    (hr : 0 < r) (hk : 0 < k) :
    contactLowerPDF n (lamP * k ^ n) (lamD * k ^ n) (rd / k) (r / k) =
      k * contactLowerPDF n lamP lamD rd r :=
  deriv_scaling_of_Ioi_eq hk hr fun ρ _ ↦ contactLowerBound1_scaling n lamP lamD rd ρ hk

/-- **Appendix E**: scaling law `nndUpperPDF` multiplies by `k` under rescaling. -/
theorem nndUpperPDF_scaling {n : ℕ} (hn : 1 ≤ n) (lamP : ℝ) {lamD rd r k : ℝ}
    (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) (hr : 0 < r) (hk : 0 < k) :
    nndUpperPDF n (lamP * k ^ n) (lamD * k ^ n) (rd / k) (r / k) =
      k * nndUpperPDF n lamP lamD rd r :=
  deriv_scaling_of_Ioi_eq hk hr fun _ hρ ↦ nndUpperBound1_scaling hn lamP hlamD hrd hρ.le hk

/-- **Appendix E**: scaling law `nndLowerPDF` multiplies by `k` under rescaling. -/
theorem nndLowerPDF_scaling (n : ℕ) (lamP : ℝ) {lamD rd r k : ℝ}
    (hlamD : 0 ≤ lamD) (hr : 0 < r) (hk : 0 < k) :
    nndLowerPDF n (lamP * k ^ n) (lamD * k ^ n) (rd / k) (r / k) =
      k * nndLowerPDF n lamP lamD rd r :=
  deriv_scaling_of_Ioi_eq hk hr fun _ _ ↦ nndLowerBound1_scaling n lamP hlamD hk

/-- K-L distance $D^{\mathrm{K-L}}_{C,U}$ (`Arxiv_version_1.tex:676`, verbatim using
`contactLowerPDF` in the denominator as printed). -/
def klDivContactUpperPDF (n : ℕ) (lamP lamD rd : ℝ) : ℝ :=
  klDivDensity (contactPDF n lamP lamD rd) (contactLowerPDF n lamP lamD rd)
/-- Definitional equality for `klDivContactUpperPDF`. -/
theorem klDivContactUpperPDF_def : klDivContactUpperPDF = fun n lamP lamD rd ↦
    klDivDensity (contactPDF n lamP lamD rd) (contactLowerPDF n lamP lamD rd) := by rfl
/-- Evaluation lemma for `klDivContactUpperPDF`. -/
@[simp, grind =] theorem klDivContactUpperPDF_apply (n : ℕ) (lamP lamD rd : ℝ) :
    klDivContactUpperPDF n lamP lamD rd =
      klDivDensity (contactPDF n lamP lamD rd) (contactLowerPDF n lamP lamD rd) := by rfl

/-- K-L distance $D^{\mathrm{K-L}}_{C,L}$ (`Arxiv_version_1.tex:677`, verbatim using
`contactUpperPDF` in the denominator as printed). -/
def klDivContactLowerPDF (n : ℕ) (lamP lamD rd : ℝ) : ℝ :=
  klDivDensity (contactPDF n lamP lamD rd) (contactUpperPDF n lamP lamD rd)
/-- Definitional equality for `klDivContactLowerPDF`. -/
theorem klDivContactLowerPDF_def : klDivContactLowerPDF = fun n lamP lamD rd ↦
    klDivDensity (contactPDF n lamP lamD rd) (contactUpperPDF n lamP lamD rd) := by rfl
/-- Evaluation lemma for `klDivContactLowerPDF`. -/
@[simp, grind =] theorem klDivContactLowerPDF_apply (n : ℕ) (lamP lamD rd : ℝ) :
    klDivContactLowerPDF n lamP lamD rd =
      klDivDensity (contactPDF n lamP lamD rd) (contactUpperPDF n lamP lamD rd) := by rfl

/-- K-L distance $D^{\mathrm{K-L}}_{N,U}$ (`Arxiv_version_1.tex:678`, verbatim using
`nndLowerPDF` in the denominator as printed). -/
def klDivNNDUpperPDF (n : ℕ) (lamP lamD rd : ℝ) : ℝ :=
  klDivDensity (nndPDF n lamP lamD rd) (nndLowerPDF n lamP lamD rd)
/-- Definitional equality for `klDivNNDUpperPDF`. -/
theorem klDivNNDUpperPDF_def : klDivNNDUpperPDF = fun n lamP lamD rd ↦
    klDivDensity (nndPDF n lamP lamD rd) (nndLowerPDF n lamP lamD rd) := by rfl
/-- Evaluation lemma for `klDivNNDUpperPDF`. -/
@[simp, grind =] theorem klDivNNDUpperPDF_apply (n : ℕ) (lamP lamD rd : ℝ) :
    klDivNNDUpperPDF n lamP lamD rd =
      klDivDensity (nndPDF n lamP lamD rd) (nndLowerPDF n lamP lamD rd) := by rfl

/-- K-L distance $D^{\mathrm{K-L}}_{N,L}$ (`Arxiv_version_1.tex:679`, verbatim using
`nndUpperPDF` in the denominator as printed). -/
def klDivNNDLowerPDF (n : ℕ) (lamP lamD rd : ℝ) : ℝ :=
  klDivDensity (nndPDF n lamP lamD rd) (nndUpperPDF n lamP lamD rd)
/-- Definitional equality for `klDivNNDLowerPDF`. -/
theorem klDivNNDLowerPDF_def : klDivNNDLowerPDF = fun n lamP lamD rd ↦
    klDivDensity (nndPDF n lamP lamD rd) (nndUpperPDF n lamP lamD rd) := by rfl
/-- Evaluation lemma for `klDivNNDLowerPDF`. -/
@[simp, grind =] theorem klDivNNDLowerPDF_apply (n : ℕ) (lamP lamD rd : ℝ) :
    klDivNNDLowerPDF n lamP lamD rd =
      klDivDensity (nndPDF n lamP lamD rd) (nndUpperPDF n lamP lamD rd) := by rfl

/-- Scaling invariance of `klDivDensity` when both densities scale by `k > 0`. -/
theorem klDivDensity_scaling {f f' g g' : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hf : ∀ r ∈ Ioi (0 : ℝ), f' (r / k) = k * f r)
    (hg : ∀ r ∈ Ioi (0 : ℝ), g' (r / k) = k * g r) :
    klDivDensity f' g' = klDivDensity f g := by
  have hcov := integral_comp_mul_left_Ioi'
    (fun y ↦ f' y * Real.log (f' y / g' y)) 0 (inv_pos.mpr hk)
  rw [mul_zero] at hcov
  rw [klDivDensity_apply, klDivDensity_apply, ← hcov, smul_eq_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [← div_eq_inv_mul r k, hf r hr, hg r hr, mul_div_mul_left _ _ hk.ne']
  have hk0 : k ≠ 0 := hk.ne'
  field_simp

/-- **Appendix E**: scaling invariance of `klDivContactUpperPDF`. -/
theorem klDivContactUpperPDF_scaling {n : ℕ} (hn : 1 ≤ n) (lamP lamD rd : ℝ) {k : ℝ}
    (hk : 0 < k) :
    klDivContactUpperPDF n (lamP * k ^ n) (lamD * k ^ n) (rd / k) =
      klDivContactUpperPDF n lamP lamD rd :=
  klDivDensity_scaling hk
    (fun r _ ↦ contactPDF_scaling hn lamP lamD rd r hk)
    (fun _ hr ↦ contactLowerPDF_scaling n lamP lamD rd hr hk)

/-- **Appendix E**: scaling invariance of `klDivContactLowerPDF`. -/
theorem klDivContactLowerPDF_scaling {n : ℕ} (hn : 1 ≤ n) (lamP : ℝ) {lamD rd k : ℝ}
    (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) (hk : 0 < k) :
    klDivContactLowerPDF n (lamP * k ^ n) (lamD * k ^ n) (rd / k) =
      klDivContactLowerPDF n lamP lamD rd :=
  klDivDensity_scaling hk
    (fun r _ ↦ contactPDF_scaling hn lamP lamD rd r hk)
    (fun _ hr ↦ contactUpperPDF_scaling hn lamP hlamD hrd hr hk)

/-- **Appendix E**: scaling invariance of `klDivNNDUpperPDF`. -/
theorem klDivNNDUpperPDF_scaling {n : ℕ} (hn : 1 ≤ n) (lamP : ℝ) {lamD rd k : ℝ}
    (hlamD : 0 ≤ lamD) (hk : 0 < k) :
    klDivNNDUpperPDF n (lamP * k ^ n) (lamD * k ^ n) (rd / k) =
      klDivNNDUpperPDF n lamP lamD rd :=
  klDivDensity_scaling hk
    (fun r _ ↦ nndPDF_scaling hn lamP lamD rd r hk)
    (fun _ hr ↦ nndLowerPDF_scaling n lamP hlamD hr hk)

/-- **Appendix E**: scaling invariance of `klDivNNDLowerPDF`. -/
theorem klDivNNDLowerPDF_scaling {n : ℕ} (hn : 1 ≤ n) (lamP : ℝ) {lamD rd k : ℝ}
    (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) (hk : 0 < k) :
    klDivNNDLowerPDF n (lamP * k ^ n) (lamD * k ^ n) (rd / k) =
      klDivNNDLowerPDF n lamP lamD rd :=
  klDivDensity_scaling hk
    (fun r _ ↦ nndPDF_scaling hn lamP lamD rd r hk)
    (fun _ hr ↦ nndUpperPDF_scaling hn lamP hlamD hrd hr hk)

/-! ### Non-Vacuity Witnesses for `klDivDensity_eq_toReal_klDiv` -/

/-- Instantiation witness of `klDivDensity_eq_toReal_klDiv` on `contactPDF` itself (`0` KL). -/
theorem klDivDensity_contactPDF_self {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd : ℝ}
    (hlamP : 0 < lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) :
    let f := contactPDF n lamP lamD rd
    let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
    let μ : Measure ℝ := μ₀.withDensity fun r ↦ ENNReal.ofReal (f r)
    klDivDensity f f = (InformationTheory.klDiv μ μ).toReal ∧ klDivDensity f f = 0 := by
  dsimp only
  have hf_int := integrableOn_Ioi_contactPDF hn hlamP hlamD hrd
  have hf_meas : AEMeasurable (contactPDF n lamP lamD rd) (volume.restrict (Ioi 0)) :=
    hf_int.aestronglyMeasurable.aemeasurable
  have hf_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ contactPDF n lamP lamD rd r :=
    fun _ hr ↦ contactPDF_nonneg hlamP.le hlamD.le hrd.le hr.le
  have hf_mass := integral_Ioi_contactPDF hn hlamP hlamD hrd
  have hf_pos : ∀ᵐ r ∂(volume.restrict (Ioi 0)),
      contactPDF n lamP lamD rd r ≠ 0 → 0 < contactPDF n lamP lamD rd r :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr hne ↦
      lt_of_le_of_ne (hf_nn r hr) hne.symm)
  have hlog : IntegrableOn (fun r ↦ contactPDF n lamP lamD rd r *
      Real.log (contactPDF n lamP lamD rd r / contactPDF n lamP lamD rd r)) (Ioi 0) volume := by
    refine (integrableOn_zero (μ := volume) (s := Ioi 0)).congr_fun (fun r _ ↦ ?_)
      measurableSet_Ioi
    simp
  refine ⟨klDivDensity_eq_toReal_klDiv hf_meas hf_meas hf_nn hf_nn hf_int hf_int hf_mass hf_mass
    hf_pos hlog, ?_⟩
  rw [klDivDensity_apply]
  refine setIntegral_eq_zero_of_forall_eq_zero fun r _ ↦ ?_
  simp

/-- Strict non-vacuity witness of `klDivDensity_eq_toReal_klDiv` on two distinct probability
densities `r ↦ exp (-r)` and `r ↦ 2 * exp (-2 * r)` on `(0, ∞)`, giving `1 - log 2 > 0`.
-/
theorem klDivDensity_exp_pos_witness :
    let f : ℝ → ℝ := fun r ↦ Real.exp (-r)
    let g : ℝ → ℝ := fun r ↦ 2 * Real.exp (-2 * r)
    let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
    let μ : Measure ℝ := μ₀.withDensity fun r ↦ ENNReal.ofReal (f r)
    let ν : Measure ℝ := μ₀.withDensity fun r ↦ ENNReal.ofReal (g r)
    klDivDensity f g = (InformationTheory.klDiv μ ν).toReal ∧
      klDivDensity f g = 1 - Real.log 2 ∧ 0 < klDivDensity f g := by
  dsimp only
  let f : ℝ → ℝ := fun r ↦ Real.exp (-r)
  let g : ℝ → ℝ := fun r ↦ 2 * Real.exp (-2 * r)
  have hf_meas : AEMeasurable f (volume.restrict (Ioi 0)) := by fun_prop
  have hg_meas : AEMeasurable g (volume.restrict (Ioi 0)) := by fun_prop
  have hf_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ f r := fun _ _ ↦ (Real.exp_pos _).le
  have hg_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ g r := fun _ _ ↦ by positivity
  have hf_lim : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-x)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have hf_cont : ContinuousWithinAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Ici 0) 0 :=
    (by fun_prop : Continuous fun x : ℝ ↦ 1 - Real.exp (-x)).continuousAt.continuousWithinAt
  have hf_deriv : ∀ r : ℝ,
      HasDerivAt (fun x ↦ 1 - Real.exp (-x)) (Real.exp (-r)) r := fun r ↦ by
    simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_neg r).exp
  have hf_int : IntegrableOn f (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg hf_cont (fun r _ ↦ hf_deriv r)
      (fun _ _ ↦ (Real.exp_pos _).le) hf_lim
  have hf_mass : ∫ r in Ioi (0 : ℝ), f r = 1 := by
    rw [show (1 : ℝ) = 1 - (1 - Real.exp (-(0 : ℝ))) by simp]
    exact integral_Ioi_of_hasDerivAt_of_nonneg hf_cont (fun r _ ↦ hf_deriv r)
      (fun _ _ ↦ (Real.exp_pos _).le) hf_lim
  have hg_deriv : ∀ r : ℝ,
      HasDerivAt (fun x ↦ 1 - Real.exp (-2 * x)) (2 * Real.exp (-2 * r)) r := fun r ↦ by
    have h1 : HasDerivAt (fun x ↦ Real.exp (-2 * x)) (Real.exp (-2 * r) * (-2 * 1)) r :=
      ((hasDerivAt_id r).const_mul (-2 : ℝ)).exp
    refine ((hasDerivAt_const r (1 : ℝ)).fun_sub h1).congr_deriv ?_
    ring
  have hg_lim : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-2 * x)) atTop (𝓝 1) := by
    have harg : Tendsto (fun x : ℝ ↦ -2 * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_exp_atBot.comp harg)
  have hg_cont : ContinuousWithinAt (fun x : ℝ ↦ 1 - Real.exp (-2 * x)) (Ici 0) 0 :=
    (by fun_prop : Continuous fun x : ℝ ↦ 1 - Real.exp (-2 * x)).continuousAt.continuousWithinAt
  have hg_int : IntegrableOn g (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg hg_cont (fun r _ ↦ hg_deriv r)
      (fun _ _ ↦ by positivity) hg_lim
  have hg_mass : ∫ r in Ioi (0 : ℝ), g r = 1 := by
    rw [show (1 : ℝ) = 1 - (1 - Real.exp (-2 * (0 : ℝ))) by simp]
    exact integral_Ioi_of_hasDerivAt_of_nonneg hg_cont (fun r _ ↦ hg_deriv r)
      (fun _ _ ↦ by positivity) hg_lim
  have hrexp_deriv : ∀ r : ℝ,
      HasDerivAt (fun x ↦ 1 - (x + 1) * Real.exp (-x)) (r * Real.exp (-r)) r := fun r ↦ by
    have h1 : HasDerivAt (fun x ↦ (x + 1) * Real.exp (-x))
        (1 * Real.exp (-r) + (r + 1) * (Real.exp (-r) * -1)) r :=
      ((hasDerivAt_id r).add_const 1).mul ((hasDerivAt_neg r).exp)
    refine ((hasDerivAt_const r (1 : ℝ)).fun_sub h1).congr_deriv ?_
    ring
  have hrexp_lim : Tendsto (fun x : ℝ ↦ 1 - (x + 1) * Real.exp (-x)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hsum : Tendsto (fun x : ℝ ↦ (x + 1) * Real.exp (-x)) atTop (𝓝 0) := by
      simpa [add_mul] using h1.add h2
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsum
  have hrexp_cont : ContinuousWithinAt (fun x : ℝ ↦ 1 - (x + 1) * Real.exp (-x)) (Ici 0) 0 :=
    (by fun_prop : Continuous fun x : ℝ ↦ 1 - (x + 1) * Real.exp (-x))
      |>.continuousAt.continuousWithinAt
  have hrexp_int : IntegrableOn (fun r ↦ r * Real.exp (-r)) (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg hrexp_cont (fun r _ ↦ hrexp_deriv r)
      (fun _ hr ↦ mul_nonneg (le_of_lt hr) (Real.exp_pos _).le) hrexp_lim
  have hrexp_mass : ∫ r in Ioi (0 : ℝ), r * Real.exp (-r) = 1 := by
    rw [show (1 : ℝ) = 1 - (1 - ((0 : ℝ) + 1) * Real.exp (-(0 : ℝ))) by simp]
    exact integral_Ioi_of_hasDerivAt_of_nonneg hrexp_cont (fun r _ ↦ hrexp_deriv r)
      (fun _ hr ↦ mul_nonneg (le_of_lt hr) (Real.exp_pos _).le) hrexp_lim
  have heq_fun : ∀ r : ℝ,
      f r * Real.log (f r / g r) = r * Real.exp (-r) - Real.log 2 * f r := fun r ↦ by
    dsimp only [f, g]
    have hdiv : Real.exp (-r) / (2 * Real.exp (-2 * r)) = Real.exp r / 2 := by
      rw [show -2 * r = -r + -r by ring, Real.exp_add, Real.exp_neg]; field_simp
    rw [hdiv, Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp]
    ring
  have hlog_int : IntegrableOn (fun r ↦ f r * Real.log (f r / g r)) (Ioi 0) volume :=
    (hrexp_int.sub (hf_int.const_mul (Real.log 2))).congr_fun (fun r _ ↦ (heq_fun r).symm)
      measurableSet_Ioi
  have hkl_val : klDivDensity f g = 1 - Real.log 2 := by
    rw [klDivDensity_apply, setIntegral_congr_fun measurableSet_Ioi (fun r _ ↦ heq_fun r),
      integral_sub hrexp_int (hf_int.const_mul (Real.log 2)), integral_const_mul, hrexp_mass,
      hf_mass, mul_one]
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp zero_lt_two]
    linarith [Real.add_one_lt_exp (one_ne_zero)]
  refine ⟨klDivDensity_eq_toReal_klDiv hf_meas hg_meas hf_nn hg_nn hf_int hg_int hf_mass hg_mass
    (Eventually.of_forall fun _ _ ↦ by positivity) hlog_int, hkl_val, by linarith⟩

end Papers.arxiv_1909_11422

end
