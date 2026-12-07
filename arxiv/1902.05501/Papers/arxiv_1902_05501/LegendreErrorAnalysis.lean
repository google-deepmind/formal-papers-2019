module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Carley, "Closed-form evaluation of
   potential integrals in the Boundary Element Method", arXiv:1902.05501,
   https://arxiv.org/abs/1902.05501. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiBernstein
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Error Analysis of the $1/R$ Legendre Expansion

Formalizes Section 2 ("Integration of the $1/R$ potential", Eqs. (4)–(7)) of Michael Carley,
*Closed-form evaluation of potential integrals in the Boundary Element Method*,
`arXiv:1902.05501v1` (`Manuscript.tex`, lines 219–441).

## Main declarations

* **Radial parametrization and angle geometry**: `rParam`, `Rmid`, `RDist`, `cosPhi`, `phiAngle`,
  with the exact distance identity `RDist_rParam_sq` and trigonometric evaluations `cos_phiAngle`
  and `sin_phiAngle`.
* **Exact Legendre generating series and rigorous truncation remainder**: `legendreInvRSum`,
  `invRRemainder`, `invR_eq_tsum_legendre`, `invRRemainder_eq_tsum_tail`, the uniform geometric
  bound `abs_invRRemainder_le_geometric`, and the Stieltjes–Bernstein bound
  `abs_invRRemainder_le_bernstein` via `Polynomial.sin_rpow_half_mul_abs_legendre_le_bernstein`.
* **Asymptotic tail approximation and amplitude envelope**: `asympTailSeries`, `asympTailClosed`,
  `asympTrigTailSeries`, `asympErrorEstimate`, `errorEnvelope`, proving the exact complex series
  summation `asympTailSeries_eq_asympTailClosed`, the trigonometric correspondence
  `asympTailSeries_im_eq_asympTrigTailSeries`, the exact denominator and modulus identities
  `norm_sq_one_sub_mul_cos_mul_exp` and `norm_asympTailClosed_eq_errorEnvelope`, and the $t = 1$
  specialization `errorEnvelope_at_one`.
* **Quadrature order selection criterion**: `rParamAtMin`, `tendsto_errorEnvelope_atTop`,
  `exists_errorEnvelope_lt`, and `requiredLegendreOrder` with optimality specification lemmas.

## Source correspondence

* `Manuscript.tex`, Section 2 (`sec:analysis:switch`, Eqs. (4)–(7), lines 219–441) and Section 4
  (`sec:testing`, lines 882–995):
  - Figure 1 (`fig:analysis:laplace`, lines 228–233): $1/R$ Laplace potential over a triangle.
  - Figure 2 (`fig:error`, lines 270–289): `rParam`, `Rmid`, `RDist`, `cosPhi`, `phiAngle`,
    `RDist_rParam_sq`, `rParam_div_RDist_zero_eq_one`.
  - Eq. (4) (lines 290–310): `legendreInvRSum`, `invRRemainder`, `invR_eq_tsum_legendre`,
    `invRRemainder_eq_tsum_tail`.
  - Eq. (5) (`equ:error`, lines 311–352): `legendreAsympTerm`, `asympTailSeries`, `asympTailClosed`,
    `asympTrigTailSeries`, `asympErrorEstimate`.
  - Eqs. (6)–(7) (`equ:error:abs`, `equ:error:abs:1`, lines 357–383): `errorEnvelope`,
    `norm_asympTailClosed_eq_errorEnvelope`, `abs_asympErrorEstimate_le_errorEnvelope`,
    `errorEnvelope_at_one`.
  - Figures 3–4 (`fig:error:check`, `fig:error:Q`, lines 390–408): `benchmark_geometry_nonvacuous`,
    `errorEnvelope_lt_paperLine350ErrorExpr`.
  - Lines 410–425: `rParamAtMin`, `exists_errorEnvelope_lt`, and `requiredLegendreOrder`.

## Formalization notes

* Section 2, Eq. (5) (`equ:error`, line 350): the closed-form geometric-series numerator is printed
  as $(t\cos\phi\,\mathrm{e}^{\phi})^{Q+1}$ without the imaginary unit $\mathrm{j}$, whereas the
  preceding sum on line 345 sums $(t\cos\phi\,\mathrm{e}^{\mathrm{j}\phi})^q$. We formalize the
  consistent expression in `asympErrorEstimate`, record the printed expression as
  `paperLine350ErrorExpr` (`paperLine350TailClosed`), prove `norm_paperLine350TailClosed_eq`
  showing its modulus carries an extra factor $\mathrm{e}^{(Q+1)\phi}$ over `errorEnvelope`, and
  verify the difference (`paperLine350ErrorExpr_ne_asympErrorEstimate`,
  `errorEnvelope_lt_paperLine350ErrorExpr`) at $r_{\mathrm{mid}} = 1/2$, $z = 1/10$, $t = 1$,
  $Q = 5$.
* Section 2 (line 417): line 417 writes $t = (r_{\mathrm{mid}} - r_{\min}) / \overline{r}$
  (where $\overline{r}$ is not introduced until Section 3.1) rather than
  $(r_{\mathrm{mid}} - r_{\min}) / r_{\mathrm{mid}}$, which is required by
  $r = r_{\mathrm{mid}} - t r_{\mathrm{mid}}$ (line 279) and $t = 1$ at $r_{\min} = 0$ (line 374);
  `rParamAtMin` uses $(r_{\mathrm{mid}} - r_{\min}) / r_{\mathrm{mid}}$.
-/

public section

noncomputable section

open scoped Real Topology

namespace Papers.arxiv_1902_05501

-- ## 1. Parametrization and distance identity

/-- Linear parametrization $r(t) = r_{\mathrm{mid}} - t r_{\mathrm{mid}}$ over $[0, r_{\max}]$. -/
def rParam (rmid t : ℝ) : ℝ := rmid - t * rmid

/-- Definitional unfolding of `rParam`. -/
lemma rParam_def (rmid t : ℝ) : rParam rmid t = rmid - t * rmid := by rfl

/-- Evaluation of `rParam` at `t = 0`. -/
@[simp, grind =] theorem rParam_zero (rmid : ℝ) : rParam rmid 0 = rmid := by
  simp [rParam_def]

/-- Evaluation of `rParam` at `t = 1`. -/
@[simp, grind =] theorem rParam_one (rmid : ℝ) : rParam rmid 1 = 0 := by
  simp [rParam_def]

/-- Evaluation of `rParam` at `t = -1`. -/
@[simp, grind =] theorem rParam_neg_one (rmid : ℝ) : rParam rmid (-1) = 2 * rmid := by
  rw [rParam_def]; ring

/-- Nonnegativity of `rParam rmid t` when `0 ≤ rmid` and `t ∈ [-1, 1]`. -/
theorem rParam_nonneg_of_mem_Icc {rmid t : ℝ} (hrmid : 0 ≤ rmid) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ rParam rmid t := by
  rw [rParam_def, show rmid - t * rmid = (1 - t) * rmid by ring]
  exact mul_nonneg (sub_nonneg.mpr ht.2) hrmid

/-- Range inclusion `rParam rmid t ∈ [0, 2 * rmid]` for `0 ≤ rmid` and `t ∈ [-1, 1]`. -/
theorem rParam_mem_Icc {rmid t : ℝ} (hrmid : 0 ≤ rmid) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    rParam rmid t ∈ Set.Icc 0 (2 * rmid) := by
  refine ⟨rParam_nonneg_of_mem_Icc hrmid ht, ?_⟩
  rw [rParam_def]; nlinarith [ht.1]

/-- Midpoint distance $R_{\mathrm{mid}} = \sqrt{r_{\mathrm{mid}}^2 + z^2}$. -/
def Rmid (rmid z : ℝ) : ℝ := Real.sqrt (rmid ^ 2 + z ^ 2)

/-- Definitional unfolding of `Rmid`. -/
lemma Rmid_def (rmid z : ℝ) : Rmid rmid z = Real.sqrt (rmid ^ 2 + z ^ 2) := by rfl

/-- Nonnegativity of `Rmid`. -/
theorem Rmid_nonneg (rmid z : ℝ) : 0 ≤ Rmid rmid z := Real.sqrt_nonneg _

/-- Strict positivity of `Rmid` when `0 < rmid`. -/
theorem Rmid_pos {rmid : ℝ} (hrmid : 0 < rmid) (z : ℝ) : 0 < Rmid rmid z :=
  Real.sqrt_pos.mpr (by positivity)

/-- Squared midpoint distance `Rmid rmid z ^ 2 = rmid ^ 2 + z ^ 2`. -/
@[simp, grind =] theorem Rmid_sq (rmid z : ℝ) : Rmid rmid z ^ 2 = rmid ^ 2 + z ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Midpoint distance in the element plane `z = 0` for `0 ≤ rmid`. -/
@[simp, grind =] theorem Rmid_zero_right {rmid : ℝ} (hrmid : 0 ≤ rmid) : Rmid rmid 0 = rmid := by
  rw [Rmid_def, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hrmid]

/-- Radial distance $R(r, z) = \sqrt{r^2 + z^2}$. -/
def RDist (r z : ℝ) : ℝ := Real.sqrt (r ^ 2 + z ^ 2)

/-- Definitional unfolding of `RDist`. -/
lemma RDist_def (r z : ℝ) : RDist r z = Real.sqrt (r ^ 2 + z ^ 2) := by rfl

/-- Nonnegativity of `RDist`. -/
theorem RDist_nonneg (r z : ℝ) : 0 ≤ RDist r z := Real.sqrt_nonneg _

/-- Squared distance `RDist r z ^ 2 = r ^ 2 + z ^ 2`. -/
@[simp, grind =] theorem RDist_sq (r z : ℝ) : RDist r z ^ 2 = r ^ 2 + z ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Strict positivity of `RDist` when `r ≠ 0 ∨ z ≠ 0`. -/
theorem RDist_pos_of_ne_zero {r z : ℝ} (h : r ≠ 0 ∨ z ≠ 0) : 0 < RDist r z := by
  rw [RDist_def, Real.sqrt_pos]
  rcases h with hr | hz
  · positivity
  · positivity

/-- Cosine parameter $\cos\phi = r_{\mathrm{mid}} / R_{\mathrm{mid}}$. -/
def cosPhi (rmid z : ℝ) : ℝ := rmid / Rmid rmid z

/-- Definitional unfolding of `cosPhi`. -/
lemma cosPhi_def (rmid z : ℝ) : cosPhi rmid z = rmid / Rmid rmid z := by rfl

/-- Nonnegativity of `cosPhi` when `0 ≤ rmid`. -/
theorem cosPhi_nonneg {rmid : ℝ} (hrmid : 0 ≤ rmid) (z : ℝ) : 0 ≤ cosPhi rmid z :=
  div_nonneg hrmid (Rmid_nonneg rmid z)

/-- Strict positivity of `cosPhi` when `0 < rmid`. -/
theorem cosPhi_pos {rmid : ℝ} (hrmid : 0 < rmid) (z : ℝ) : 0 < cosPhi rmid z :=
  div_pos hrmid (Rmid_pos hrmid z)

/-- Upper bound `cosPhi rmid z ≤ 1` for `0 ≤ rmid`. -/
theorem cosPhi_le_one {rmid : ℝ} (hrmid : 0 ≤ rmid) (z : ℝ) : cosPhi rmid z ≤ 1 := by
  rw [cosPhi_def]
  refine div_le_one_of_le₀ ?_ (Rmid_nonneg rmid z)
  calc rmid = Real.sqrt (rmid ^ 2) := (Real.sqrt_sq hrmid).symm
    _ ≤ Real.sqrt (rmid ^ 2 + z ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg z])

/-- Strict upper bound `cosPhi rmid z < 1` when `0 < rmid` and `z ≠ 0`. -/
theorem cosPhi_lt_one {rmid z : ℝ} (hrmid : 0 < rmid) (hz : z ≠ 0) : cosPhi rmid z < 1 := by
  rw [cosPhi_def, div_lt_one (Rmid_pos hrmid z)]
  calc rmid = Real.sqrt (rmid ^ 2) := (Real.sqrt_sq hrmid.le).symm
    _ < Real.sqrt (rmid ^ 2 + z ^ 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg rmid) (by linarith [sq_pos_of_ne_zero hz])

/-- Interval membership `cosPhi rmid z ∈ [-1, 1]` for `0 ≤ rmid`. -/
theorem cosPhi_mem_Icc {rmid : ℝ} (hrmid : 0 ≤ rmid) (z : ℝ) :
    cosPhi rmid z ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨by linarith [cosPhi_nonneg hrmid z], cosPhi_le_one hrmid z⟩

/-- In-plane evaluation `cosPhi rmid 0 = 1` for `0 < rmid`. -/
@[simp, grind =] theorem cosPhi_zero_right {rmid : ℝ} (hrmid : 0 < rmid) : cosPhi rmid 0 = 1 := by
  rw [cosPhi_def, Rmid_zero_right hrmid.le, div_self hrmid.ne']

/-- Elevation angle $\phi = \arccos(r_{\mathrm{mid}} / R_{\mathrm{mid}})$. -/
def phiAngle (rmid z : ℝ) : ℝ := Real.arccos (cosPhi rmid z)

/-- Definitional unfolding of `phiAngle`. -/
lemma phiAngle_def (rmid z : ℝ) : phiAngle rmid z = Real.arccos (cosPhi rmid z) := by rfl

/-- Cosine of `phiAngle rmid z` recovers `cosPhi rmid z` for `0 ≤ rmid`. -/
@[simp, grind =] theorem cos_phiAngle {rmid : ℝ} (hrmid : 0 ≤ rmid) (z : ℝ) :
    Real.cos (phiAngle rmid z) = cosPhi rmid z :=
  Real.cos_arccos (cosPhi_mem_Icc hrmid z).1 (cosPhi_mem_Icc hrmid z).2

/-- Range inclusion `phiAngle rmid z ∈ [0, π]`. -/
theorem phiAngle_mem_Icc (rmid z : ℝ) : phiAngle rmid z ∈ Set.Icc 0 π :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- Strict acute angle `phiAngle rmid z ∈ (0, π / 2)` for `0 < rmid` and `z ≠ 0`. -/
theorem phiAngle_mem_Ioo {rmid z : ℝ} (hrmid : 0 < rmid) (hz : z ≠ 0) :
    phiAngle rmid z ∈ Set.Ioo 0 (π / 2) := by
  rw [phiAngle_def]
  exact ⟨Real.arccos_pos.mpr (cosPhi_lt_one hrmid hz),
    Real.arccos_lt_pi_div_two.mpr (cosPhi_pos hrmid z)⟩

/-- Sine of `phiAngle rmid z` equals `|z| / Rmid rmid z` for `0 < rmid`. -/
theorem sin_phiAngle {rmid : ℝ} (hrmid : 0 < rmid) (z : ℝ) :
    Real.sin (phiAngle rmid z) = |z| / Rmid rmid z := by
  rw [phiAngle_def, Real.sin_arccos, cosPhi_def]
  have hR : 0 < Rmid rmid z := Rmid_pos hrmid z
  have h1 : 1 - (rmid / Rmid rmid z) ^ 2 = (|z| / Rmid rmid z) ^ 2 := by
    rw [div_pow, div_pow, sq_abs, Rmid_sq]
    have hsq : rmid ^ 2 + z ^ 2 ≠ 0 := by positivity
    field_simp [hR.ne', hsq]; ring
  rw [h1, Real.sqrt_sq (div_nonneg (abs_nonneg z) hR.le)]

/-- Strict positivity of `Real.sin (phiAngle rmid z)` when `0 < rmid` and `z ≠ 0`. -/
theorem sin_phiAngle_pos {rmid z : ℝ} (hrmid : 0 < rmid) (hz : z ≠ 0) :
    0 < Real.sin (phiAngle rmid z) := by
  rw [sin_phiAngle hrmid z]
  exact div_pos (abs_pos.mpr hz) (Rmid_pos hrmid z)

/-- In-plane evaluation `phiAngle rmid 0 = 0` for `0 < rmid`. -/
@[simp, grind =] theorem phiAngle_zero_right {rmid : ℝ} (hrmid : 0 < rmid) :
    phiAngle rmid 0 = 0 := by
  rw [phiAngle_def, cosPhi_zero_right hrmid, Real.arccos_one]

/-- Exact algebraic distance identity
$R^2 = R_{\mathrm{mid}}^2 (1 - 2\cos^2\phi\, t + (t\cos\phi)^2)$. -/
theorem RDist_rParam_sq (rmid z t : ℝ) :
    RDist (rParam rmid t) z ^ 2 =
      Rmid rmid z ^ 2 * (1 - 2 * cosPhi rmid z ^ 2 * t + (t * cosPhi rmid z) ^ 2) := by
  rw [RDist_sq, rParam_def, cosPhi_def]
  by_cases hR : Rmid rmid z = 0
  · have hsum : rmid ^ 2 + z ^ 2 = 0 := by
      have hsq := Rmid_sq rmid z
      rw [hR, zero_pow two_ne_zero] at hsq
      exact hsq.symm
    have hrmid : rmid = 0 := by nlinarith [sq_nonneg rmid, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg rmid, sq_nonneg z]
    simp [hrmid, hz]
  · rw [div_pow, mul_pow, div_pow, Rmid_sq] at *
    have hsq : rmid ^ 2 + z ^ 2 ≠ 0 := by
      rw [← Rmid_sq]; exact pow_ne_zero 2 hR
    field_simp [hsq]; ring

/-- Distance factorization `R = Rmid * √(1 - 2(t cos φ) cos φ + (t cos φ)^2)`. -/
theorem RDist_rParam_eq (rmid z t : ℝ) :
    RDist (rParam rmid t) z =
      Rmid rmid z *
        Real.sqrt (1 - 2 * (t * cosPhi rmid z) * cosPhi rmid z + (t * cosPhi rmid z) ^ 2) := by
  have hsq : RDist (rParam rmid t) z ^ 2 =
      Rmid rmid z ^ 2 *
        (1 - 2 * (t * cosPhi rmid z) * cosPhi rmid z + (t * cosPhi rmid z) ^ 2) := by
    rw [RDist_rParam_sq]; ring
  have hrhs_nn : 0 ≤ 1 - 2 * (t * cosPhi rmid z) * cosPhi rmid z + (t * cosPhi rmid z) ^ 2 := by
    rcases eq_or_ne (Rmid rmid z) 0 with hR | hR
    · have hsum : rmid ^ 2 + z ^ 2 = 0 := by
        have := Rmid_sq rmid z; rw [hR, zero_pow two_ne_zero] at this; exact this.symm
      have hrmid : rmid = 0 := by nlinarith [sq_nonneg rmid, sq_nonneg z]
      simp [cosPhi_def, hrmid]
    · have hpos : 0 < Rmid rmid z ^ 2 := sq_pos_of_ne_zero hR
      nlinarith [RDist_sq (rParam rmid t) z, hsq]
  calc RDist (rParam rmid t) z
      = Real.sqrt (RDist (rParam rmid t) z ^ 2) := (Real.sqrt_sq (RDist_nonneg _ _)).symm
    _ = Real.sqrt (Rmid rmid z ^ 2 *
          (1 - 2 * (t * cosPhi rmid z) * cosPhi rmid z + (t * cosPhi rmid z) ^ 2)) := by rw [hsq]
    _ = Real.sqrt (Rmid rmid z ^ 2) *
          Real.sqrt (1 - 2 * (t * cosPhi rmid z) * cosPhi rmid z + (t * cosPhi rmid z) ^ 2) :=
        Real.sqrt_mul (sq_nonneg _) _
    _ = Rmid rmid z *
          Real.sqrt (1 - 2 * (t * cosPhi rmid z) * cosPhi rmid z + (t * cosPhi rmid z) ^ 2) := by
        rw [Real.sqrt_sq (Rmid_nonneg _ _)]

/-- When `z = 0`, `0 < rmid`, and `t < 1`, the ratio `r / R` equals `1`. -/
theorem rParam_div_RDist_zero_eq_one {rmid t : ℝ} (hrmid : 0 < rmid) (ht : t < 1) :
    rParam rmid t / RDist (rParam rmid t) 0 = 1 := by
  have hr : 0 < rParam rmid t := by rw [rParam_def]; nlinarith
  rw [RDist_def, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr.le, div_self hr.ne']

-- ## 2. Exact Legendre generating series, remainder, and rigorous bounds

/-- Partial sum up to degree `Q` of the Legendre generating series for $1 / R$. -/
def legendreInvRSum (rmid z t : ℝ) (Q : ℕ) : ℝ :=
  (Rmid rmid z)⁻¹ *
    ∑ q ∈ Finset.range (Q + 1),
      (t * cosPhi rmid z) ^ q * (Polynomial.legendre q).eval (cosPhi rmid z)

/-- Definitional unfolding of `legendreInvRSum`. -/
lemma legendreInvRSum_def (rmid z t : ℝ) (Q : ℕ) :
    legendreInvRSum rmid z t Q =
      (Rmid rmid z)⁻¹ *
        ∑ q ∈ Finset.range (Q + 1),
          (t * cosPhi rmid z) ^ q * (Polynomial.legendre q).eval (cosPhi rmid z) := by rfl

/-- Evaluation of `legendreInvRSum` at `t = 0`. -/
@[simp, grind =] theorem legendreInvRSum_zero_t (rmid z : ℝ) (Q : ℕ) :
    legendreInvRSum rmid z 0 Q = (Rmid rmid z)⁻¹ := by
  rw [legendreInvRSum_def, Finset.sum_eq_single 0]
  · simp
  · intro q _ hq; simp [hq]
  · simp

/-- Exact truncation remainder $\varepsilon_Q = 1/R - \sum_{q=0}^Q \cdots$. -/
def invRRemainder (rmid z t : ℝ) (Q : ℕ) : ℝ :=
  (RDist (rParam rmid t) z)⁻¹ - legendreInvRSum rmid z t Q

/-- Definitional unfolding of `invRRemainder`. -/
lemma invRRemainder_def (rmid z t : ℝ) (Q : ℕ) :
    invRRemainder rmid z t Q = (RDist (rParam rmid t) z)⁻¹ - legendreInvRSum rmid z t Q := by rfl

/-- Evaluation of `invRRemainder` at `t = 0`. -/
@[simp, grind =] theorem invRRemainder_zero_t (rmid z : ℝ) (Q : ℕ) :
    invRRemainder rmid z 0 Q = 0 := by
  rw [invRRemainder_def, legendreInvRSum_zero_t, rParam_zero, RDist_def, Rmid_def, sub_self]

/-- Off-plane bound `|t * cosPhi rmid z| < 1` for `0 < rmid`, `z ≠ 0`, and `t ∈ [-1, 1]`. -/
theorem abs_mul_cosPhi_lt_one {rmid z t : ℝ} (hrmid : 0 < rmid) (hz : z ≠ 0)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) : |t * cosPhi rmid z| < 1 := by
  rw [abs_mul, abs_of_pos (cosPhi_pos hrmid z)]
  have htabs : |t| ≤ 1 := abs_le.mpr ht
  calc |t| * cosPhi rmid z ≤ 1 * cosPhi rmid z :=
      mul_le_mul_of_nonneg_right htabs (cosPhi_nonneg hrmid.le z)
    _ = cosPhi rmid z := one_mul _
    _ < 1 := cosPhi_lt_one hrmid hz

/-- Summability of the Legendre generating series for $1 / R$. -/
theorem summable_legendre_invR_term {rmid z t : ℝ} (hrmid : 0 ≤ rmid)
    (ht : |t * cosPhi rmid z| < 1) :
    Summable fun q : ℕ ↦ (t * cosPhi rmid z) ^ q * (Polynomial.legendre q).eval (cosPhi rmid z) :=
  Polynomial.summable_pow_mul_legendre ht (cosPhi_mem_Icc hrmid z)

/-- Exact Legendre generating series expansion of $1 / R$ when `0 < rmid` and
`|t * cosPhi rmid z| < 1`. -/
theorem invR_eq_tsum_legendre {rmid z t : ℝ} (hrmid : 0 < rmid)
    (ht : |t * cosPhi rmid z| < 1) :
    (RDist (rParam rmid t) z)⁻¹ =
      (Rmid rmid z)⁻¹ *
        ∑' q : ℕ, (t * cosPhi rmid z) ^ q * (Polynomial.legendre q).eval (cosPhi rmid z) := by
  rw [RDist_rParam_eq, mul_inv,
    Polynomial.tsum_pow_mul_legendre ht (cosPhi_mem_Icc hrmid.le z)]

/-- Exact Legendre generating series expansion of $1 / R$ for `0 < rmid`, `z ≠ 0`, and
`t ∈ [-1, 1]`. -/
theorem invR_eq_tsum_legendre_of_mem_Icc {rmid z t : ℝ} (hrmid : 0 < rmid) (hz : z ≠ 0)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (RDist (rParam rmid t) z)⁻¹ =
      (Rmid rmid z)⁻¹ *
        ∑' q : ℕ, (t * cosPhi rmid z) ^ q * (Polynomial.legendre q).eval (cosPhi rmid z) :=
  invR_eq_tsum_legendre hrmid (abs_mul_cosPhi_lt_one hrmid hz ht)

/-- Shifted tail series representation of the truncation remainder $\varepsilon_Q$. -/
theorem invRRemainder_eq_tsum_tail {rmid z t : ℝ} (hrmid : 0 < rmid)
    (ht : |t * cosPhi rmid z| < 1) (Q : ℕ) :
    invRRemainder rmid z t Q =
      (Rmid rmid z)⁻¹ *
        ∑' q : ℕ,
          (t * cosPhi rmid z) ^ (q + Q + 1) *
            (Polynomial.legendre (q + Q + 1)).eval (cosPhi rmid z) := by
  rw [invRRemainder_def, invR_eq_tsum_legendre hrmid ht, legendreInvRSum_def, ← mul_sub]
  congr 1
  have hs := summable_legendre_invR_term hrmid.le ht
  rw [← hs.sum_add_tsum_nat_add (Q + 1), add_sub_cancel_left]
  refine tsum_congr fun q ↦ ?_
  rw [show q + (Q + 1) = q + Q + 1 by omega]

/-- Unconditional uniform geometric bound on `|invRRemainder rmid z t Q|` from `|P_q(x)| ≤ 1`. -/
theorem abs_invRRemainder_le_geometric {rmid z t : ℝ} (hrmid : 0 < rmid)
    (ht : |t * cosPhi rmid z| < 1) (Q : ℕ) :
    |invRRemainder rmid z t Q| ≤
      (Rmid rmid z)⁻¹ * (|t * cosPhi rmid z| ^ (Q + 1) / (1 - |t * cosPhi rmid z|)) := by
  rw [invRRemainder_eq_tsum_tail hrmid ht Q, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Rmid_nonneg rmid z))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Rmid_nonneg rmid z))
  set r : ℝ := |t * cosPhi rmid z|
  have hr0 : 0 ≤ r := abs_nonneg _
  have hs : Summable fun q : ℕ ↦
      (t * cosPhi rmid z) ^ (q + Q + 1) * (Polynomial.legendre (q + Q + 1)).eval (cosPhi rmid z) :=
    (summable_nat_add_iff (Q + 1)).mpr (summable_legendre_invR_term hrmid.le ht)
  have hgeom : Summable fun q : ℕ ↦ r ^ (Q + 1) * r ^ q :=
    (summable_geometric_of_lt_one hr0 ht).mul_left _
  have hnorm : ‖∑' q : ℕ, (t * cosPhi rmid z) ^ (q + Q + 1) *
      (Polynomial.legendre (q + Q + 1)).eval (cosPhi rmid z)‖ ≤ ∑' q : ℕ, r ^ (Q + 1) * r ^ q := by
    refine (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum (fun q ↦ ?_) hgeom)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, ← pow_add, show Q + 1 + q = q + Q + 1 by omega]
    exact (mul_le_mul_of_nonneg_left
      (Polynomial.abs_legendre_eval_le_one (q + Q + 1) (cosPhi_mem_Icc hrmid.le z))
      (pow_nonneg hr0 _)).trans_eq (mul_one _)
  rw [Real.norm_eq_abs] at hnorm
  refine hnorm.trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 ht, ← div_eq_mul_inv]

private lemma jacobiPoly_zero_zero_eq_legendre (n : ℕ) :
    Polynomial.jacobiPoly ℝ 0 0 n = Polynomial.legendre n := by
  have hreg : ∀ k < n, (k : ℝ) + n + 0 + 0 + 1 ≠ 0 := fun k _ ↦ by positivity
  have hode : (1 - Polynomial.X ^ 2) * (Polynomial.legendre n).derivative.derivative +
      (Polynomial.C ((0 : ℝ) - 0) - Polynomial.C ((0 : ℝ) + 0 + 2) * Polynomial.X) *
        (Polynomial.legendre n).derivative +
      Polynomial.C ((n : ℝ) * ((n : ℝ) + 0 + 0 + 1)) * Polynomial.legendre n = 0 := by
    have hL := Polynomial.legendre_ode n
    rw [Function.iterate_succ_apply', Function.iterate_one] at hL
    simp only [sub_self, map_zero, zero_add, add_zero, zero_sub]
    calc (1 - Polynomial.X ^ 2) * (Polynomial.legendre n).derivative.derivative +
          (-(Polynomial.C (2 : ℝ) * Polynomial.X)) * (Polynomial.legendre n).derivative +
          Polynomial.C ((n : ℝ) * ((n : ℝ) + 1)) * Polynomial.legendre n
        = (1 - Polynomial.X ^ 2) * (Polynomial.legendre n).derivative.derivative -
            Polynomial.C (2 : ℝ) * Polynomial.X * (Polynomial.legendre n).derivative +
            Polynomial.C ((n : ℝ) * (n + 1)) * Polynomial.legendre n := by ring
      _ = 0 := hL
  have hmul := Polynomial.eq_C_mul_jacobiPoly_of_ode (0 : ℝ) 0 n hreg
    (Polynomial.natDegree_legendre n).le hode
  have hev := congrArg (Polynomial.eval 1) hmul
  rw [Polynomial.legendre_eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_one_jacobiPoly, zero_add, Ring.choose_natCast, Nat.choose_self,
    Nat.cast_one, mul_one] at hev
  rw [← hev, map_one, one_mul] at hmul
  exact hmul.symm

/-- Pointwise Stieltjes–Bernstein bound on $|P_n(\cos\phi)|$ for $n \ge 1$, $0 < r_{\mathrm{mid}}$,
and $z \ne 0$. -/
theorem abs_legendre_eval_cosPhi_le {rmid z : ℝ} (hrmid : 0 < rmid) (hz : z ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    |(Polynomial.legendre n).eval (cosPhi rmid z)| ≤
      Real.sqrt (2 / (Real.pi * (n : ℝ) * Real.sin (phiAngle rmid z))) := by
  have hsin_pos : 0 < Real.sin (phiAngle rmid z) := sin_phiAngle_pos hrmid hz
  have hjb := Polynomial.sin_rpow_half_mul_abs_legendre_le_bernstein hn
    (phiAngle_mem_Icc rmid z)
  rw [jacobiPoly_zero_zero_eq_legendre, cos_phiAngle hrmid.le, ← Real.sqrt_eq_rpow] at hjb
  have hsqrt_sin : 0 < Real.sqrt (Real.sin (phiAngle rmid z)) := Real.sqrt_pos.mpr hsin_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrpow : (n : ℝ) ^ (-1 / 2 : ℝ) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow]
  rw [hrpow] at hjb
  have hdiv := div_le_div_of_nonneg_right hjb hsqrt_sin.le
  rw [mul_div_cancel_left₀ _ hsqrt_sin.ne'] at hdiv
  refine hdiv.trans_eq ?_
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_mul Real.pi_pos.le]
  field_simp [hsqrt_sin.ne', (Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Rigorous Bernstein upper bound on `|invRRemainder rmid z t Q|` directly incorporating the
Stieltjes–Bernstein factor $(2 / (\pi (Q + 1) \sin\phi))^{1/2}$. -/
theorem abs_invRRemainder_le_bernstein {rmid z t : ℝ} (hrmid : 0 < rmid) (hz : z ≠ 0)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (Q : ℕ) :
    |invRRemainder rmid z t Q| ≤
      (Rmid rmid z)⁻¹ *
        Real.sqrt (2 / (Real.pi * ((Q : ℝ) + 1) * Real.sin (phiAngle rmid z))) *
        (|t * cosPhi rmid z| ^ (Q + 1) / (1 - |t * cosPhi rmid z|)) := by
  have htabs : |t * cosPhi rmid z| < 1 := abs_mul_cosPhi_lt_one hrmid hz ht
  have hsin_pos : 0 < Real.sin (phiAngle rmid z) := sin_phiAngle_pos hrmid hz
  rw [invRRemainder_eq_tsum_tail hrmid htabs Q, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Rmid_nonneg rmid z)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Rmid_nonneg rmid z))
  set r : ℝ := |t * cosPhi rmid z|
  set B : ℝ := Real.sqrt (2 / (Real.pi * ((Q : ℝ) + 1) * Real.sin (phiAngle rmid z)))
  have hr0 : 0 ≤ r := abs_nonneg _
  have hs : Summable fun q : ℕ ↦
      (t * cosPhi rmid z) ^ (q + Q + 1) * (Polynomial.legendre (q + Q + 1)).eval (cosPhi rmid z) :=
    (summable_nat_add_iff (Q + 1)).mpr (summable_legendre_invR_term hrmid.le htabs)
  have hgeom : Summable fun q : ℕ ↦ (B * r ^ (Q + 1)) * r ^ q :=
    (summable_geometric_of_lt_one hr0 htabs).mul_left _
  have hnorm : ‖∑' q : ℕ, (t * cosPhi rmid z) ^ (q + Q + 1) *
      (Polynomial.legendre (q + Q + 1)).eval (cosPhi rmid z)‖ ≤
      ∑' q : ℕ, (B * r ^ (Q + 1)) * r ^ q := by
    refine (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum (fun q ↦ ?_) hgeom)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hP := abs_legendre_eval_cosPhi_le hrmid hz (n := q + Q + 1) (by omega)
    have hle :
        Real.sqrt (2 / (Real.pi * ((q + Q + 1 : ℕ) : ℝ) * Real.sin (phiAngle rmid z))) ≤ B := by
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left zero_le_two ?_ ?_)
      · positivity
      · refine mul_le_mul_of_nonneg_right ?_ hsin_pos.le
        refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) q]
    calc r ^ (q + Q + 1) * |(Polynomial.legendre (q + Q + 1)).eval (cosPhi rmid z)|
        ≤ r ^ (q + Q + 1) * B := mul_le_mul_of_nonneg_left (hP.trans hle) (pow_nonneg hr0 _)
      _ = (B * r ^ (Q + 1)) * r ^ q := by
          rw [show q + Q + 1 = (Q + 1) + q by omega, pow_add]; ring
  rw [Real.norm_eq_abs] at hnorm
  refine hnorm.trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 htabs]
  ring

-- ## 3. Asymptotic tail approximation, Eq. (5) comparison, and amplitude envelope

/-- Large-order asymptotic term for $P_q(\cos\phi)$. -/
def legendreAsympTerm (φ : ℝ) (q : ℕ) : ℝ :=
  Real.sqrt (2 / (Real.pi * (q : ℝ) * Real.sin φ)) *
    Real.cos (((q : ℝ) + 1 / 2) * φ - Real.pi / 4)

/-- Definitional unfolding of `legendreAsympTerm`. -/
lemma legendreAsympTerm_def (φ : ℝ) (q : ℕ) :
    legendreAsympTerm φ q =
      Real.sqrt (2 / (Real.pi * (q : ℝ) * Real.sin φ)) *
        Real.cos (((q : ℝ) + 1 / 2) * φ - Real.pi / 4) := by rfl

/-- Trigonometric reduction of `legendreAsympTerm` to a sine-cosine sum. -/
theorem legendreAsympTerm_eq (φ : ℝ) (q : ℕ) :
    legendreAsympTerm φ q =
      (Real.sqrt (Real.pi * (q : ℝ) * Real.sin φ))⁻¹ *
        (Real.cos (((q : ℝ) + 1 / 2) * φ) + Real.sin (((q : ℝ) + 1 / 2) * φ)) := by
  rw [legendreAsympTerm_def, Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four,
    Real.sqrt_div zero_le_two, div_eq_mul_inv]
  have h2 : Real.sqrt 2 * (Real.cos (((q : ℝ) + 1 / 2) * φ) * (Real.sqrt 2 / 2) +
      Real.sin (((q : ℝ) + 1 / 2) * φ) * (Real.sqrt 2 / 2)) =
      Real.cos (((q : ℝ) + 1 / 2) * φ) + Real.sin (((q : ℝ) + 1 / 2) * φ) := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    linear_combination
      (Real.cos (((q : ℝ) + 1 / 2) * φ) + Real.sin (((q : ℝ) + 1 / 2) * φ)) / 2 * hsq
  calc Real.sqrt 2 * (Real.sqrt (Real.pi * (q : ℝ) * Real.sin φ))⁻¹ *
        (Real.cos (((q : ℝ) + 1 / 2) * φ) * (Real.sqrt 2 / 2) +
          Real.sin (((q : ℝ) + 1 / 2) * φ) * (Real.sqrt 2 / 2))
      = (Real.sqrt (Real.pi * (q : ℝ) * Real.sin φ))⁻¹ *
          (Real.sqrt 2 * (Real.cos (((q : ℝ) + 1 / 2) * φ) * (Real.sqrt 2 / 2) +
            Real.sin (((q : ℝ) + 1 / 2) * φ) * (Real.sqrt 2 / 2))) := by ring
    _ = _ := by rw [h2]

/-- Complex geometric tail series in the asymptotic error approximation. -/
def asympTailSeries (Rmid_val φ t : ℝ) (Q : ℕ) : ℂ :=
  ((1 + Complex.I : ℂ) / (Rmid_val : ℂ)) *
    (Complex.exp (Complex.I * (φ : ℂ) / 2) /
      (Real.sqrt (Real.pi * ((Q : ℝ) + 1) * Real.sin φ) : ℂ)) *
    ∑' q : ℕ, ((t : ℂ) * Real.cos φ * Complex.exp (Complex.I * (φ : ℂ))) ^ (q + Q + 1)

/-- Definitional unfolding of `asympTailSeries`. -/
lemma asympTailSeries_def (Rmid_val φ t : ℝ) (Q : ℕ) :
    asympTailSeries Rmid_val φ t Q =
      ((1 + Complex.I : ℂ) / (Rmid_val : ℂ)) *
        (Complex.exp (Complex.I * (φ : ℂ) / 2) /
          (Real.sqrt (Real.pi * ((Q : ℝ) + 1) * Real.sin φ) : ℂ)) *
        ∑' q : ℕ, ((t : ℂ) * Real.cos φ * Complex.exp (Complex.I * (φ : ℂ))) ^ (q + Q + 1) := by
  rfl

/-- Evaluation of `asympTailSeries` at `t = 0`. -/
@[simp, grind =] theorem asympTailSeries_zero_t (Rmid_val φ : ℝ) (Q : ℕ) :
    asympTailSeries Rmid_val φ 0 Q = 0 := by
  simp [asympTailSeries_def]

/-- Closed-form complex sum for the repaired asymptotic error expression. -/
def asympTailClosed (Rmid_val φ t : ℝ) (Q : ℕ) : ℂ :=
  ((1 + Complex.I : ℂ) / (Rmid_val : ℂ)) *
    (Complex.exp (Complex.I * (φ : ℂ) / 2) /
      (Real.sqrt (Real.pi * ((Q : ℝ) + 1) * Real.sin φ) : ℂ)) *
    (((t : ℂ) * Real.cos φ * Complex.exp (Complex.I * (φ : ℂ))) ^ (Q + 1) /
      (1 - (t : ℂ) * Real.cos φ * Complex.exp (Complex.I * (φ : ℂ))))

/-- Definitional unfolding of `asympTailClosed`. -/
lemma asympTailClosed_def (Rmid_val φ t : ℝ) (Q : ℕ) :
    asympTailClosed Rmid_val φ t Q =
      ((1 + Complex.I : ℂ) / (Rmid_val : ℂ)) *
        (Complex.exp (Complex.I * (φ : ℂ) / 2) /
          (Real.sqrt (Real.pi * ((Q : ℝ) + 1) * Real.sin φ) : ℂ)) *
        (((t : ℂ) * Real.cos φ * Complex.exp (Complex.I * (φ : ℂ))) ^ (Q + 1) /
          (1 - (t : ℂ) * Real.cos φ * Complex.exp (Complex.I * (φ : ℂ)))) := by rfl

/-- Evaluation of `asympTailClosed` at `t = 0`. -/
@[simp, grind =] theorem asympTailClosed_zero_t (Rmid_val φ : ℝ) (Q : ℕ) :
    asympTailClosed Rmid_val φ 0 Q = 0 := by
  simp [asympTailClosed_def]

/-- Repaired real asymptotic error estimate given by the imaginary part of `asympTailClosed`. -/
def asympErrorEstimate (Rmid_val φ t : ℝ) (Q : ℕ) : ℝ :=
  (asympTailClosed Rmid_val φ t Q).im

/-- Definitional unfolding of `asympErrorEstimate`. -/
lemma asympErrorEstimate_def (Rmid_val φ t : ℝ) (Q : ℕ) :
    asympErrorEstimate Rmid_val φ t Q = (asympTailClosed Rmid_val φ t Q).im := by rfl

/-- Evaluation of `asympErrorEstimate` at `t = 0`. -/
@[simp, grind =] theorem asympErrorEstimate_zero_t (Rmid_val φ : ℝ) (Q : ℕ) :
    asympErrorEstimate Rmid_val φ 0 Q = 0 := by
  simp [asympErrorEstimate_def]

/-- Real trigonometric tail series corresponding to replacing $q^{1/2}$ by $(Q+1)^{1/2}$ in the
asymptotic remainder expansion. -/
def asympTrigTailSeries (Rmid_val φ t : ℝ) (Q : ℕ) : ℝ :=
  Rmid_val⁻¹ * (Real.sqrt (Real.pi * ((Q : ℝ) + 1) * Real.sin φ))⁻¹ *
    ∑' q : ℕ,
      (t * Real.cos φ) ^ (q + Q + 1) *
        (Real.cos ((((q + Q + 1 : ℕ) : ℝ) + 1 / 2) * φ) +
          Real.sin ((((q + Q + 1 : ℕ) : ℝ) + 1 / 2) * φ))

/-- Definitional unfolding of `asympTrigTailSeries`. -/
lemma asympTrigTailSeries_def (Rmid_val φ t : ℝ) (Q : ℕ) :
    asympTrigTailSeries Rmid_val φ t Q =
      Rmid_val⁻¹ * (Real.sqrt (Real.pi * ((Q : ℝ) + 1) * Real.sin φ))⁻¹ *
        ∑' q : ℕ,
          (t * Real.cos φ) ^ (q + Q + 1) *
            (Real.cos ((((q + Q + 1 : ℕ) : ℝ) + 1 / 2) * φ) +
              Real.sin ((((q + Q + 1 : ℕ) : ℝ) + 1 / 2) * φ)) := by rfl

/-- Evaluation of `asympTrigTailSeries` at `t = 0`. -/
@[simp, grind =] theorem asympTrigTailSeries_zero_t (Rmid_val φ : ℝ) (Q : ℕ) :
    asympTrigTailSeries Rmid_val φ 0 Q = 0 := by
  simp [asympTrigTailSeries_def]

/-- Shifted geometric tail identity `∑' q, w ^ (q + Q + 1) = w ^ (Q + 1) / (1 - w)`
for `‖w‖ < 1`. -/
theorem tsum_pow_add_succ {w : ℂ} (hw : ‖w‖ < 1) (Q : ℕ) :
    ∑' q : ℕ, w ^ (q + Q + 1) = w ^ (Q + 1) / (1 - w) := by
  have hcon : (fun q : ℕ ↦ w ^ (q + Q + 1)) = fun q : ℕ ↦ w ^ (Q + 1) * w ^ q := by
    ext q; rw [← pow_add, add_comm (Q + 1) q, add_assoc]
  rw [hcon, tsum_mul_left, tsum_geometric_of_norm_lt_one hw, div_eq_mul_inv]

/-- Norm of `t * cos φ * exp (I * φ)` equals `|t * cos φ|`. -/
theorem norm_mul_cos_mul_exp (t φ : ℝ) :
    ‖(t : ℂ) * Real.cos φ * Complex.exp (Complex.I * (φ : ℂ))‖ = |t * Real.cos φ| := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, ← abs_mul, mul_comm Complex.I (φ : ℂ), Complex.norm_exp_ofReal_mul_I,
    mul_one]

/-- Exact equality between the complex asymptotic tail series and its closed form whenever
`|t * Real.cos φ| < 1`. -/
theorem asympTailSeries_eq_asympTailClosed (Rmid_val φ : ℝ) {t : ℝ}
    (ht : |t * Real.cos φ| < 1) (Q : ℕ) :
    asympTailSeries Rmid_val φ t Q = asympTailClosed Rmid_val φ t Q := by
  rw [asympTailSeries_def, asympTailClosed_def, tsum_pow_add_succ]
  rwa [norm_mul_cos_mul_exp]

/-- Termwise trigonometric identity equating the imaginary part of `asympTailSeries` to
`asympTrigTailSeries`. -/
theorem asympTailSeries_im_eq_asympTrigTailSeries (Rmid_val φ : ℝ) {t : ℝ}
    (ht : |t * Real.cos φ| < 1) (Q : ℕ) :
    (asympTailSeries Rmid_val φ t Q).im = asympTrigTailSeries Rmid_val φ t Q := by
  set w : ℂ := (t : ℂ) * Real.cos φ * Complex.exp (Complex.I * (φ : ℂ))
  have hw : ‖w‖ < 1 := by simpa [w] using (norm_mul_cos_mul_exp t φ).trans_lt ht
  have hs_w : Summable fun q : ℕ ↦ w ^ (q + Q + 1) := by
    have hcon : (fun q : ℕ ↦ w ^ (q + Q + 1)) = fun q : ℕ ↦ w ^ (Q + 1) * w ^ q := by
      ext q; rw [← pow_add, add_comm (Q + 1) q, add_assoc]
    rw [hcon]
    exact (summable_geometric_of_norm_lt_one hw).mul_left _
  set a : ℂ := (1 + Complex.I : ℂ) * Complex.exp (Complex.I * (φ : ℂ) / 2)
  set c : ℝ := Rmid_val⁻¹ * (Real.sqrt (Real.pi * ((Q : ℝ) + 1) * Real.sin φ))⁻¹
  have hfac : asympTailSeries Rmid_val φ t Q = (c : ℂ) * ∑' q : ℕ, a * w ^ (q + Q + 1) := by
    rw [asympTailSeries_def, tsum_mul_left]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, c, a, div_eq_mul_inv]
    ring
  have hs_aw : Summable fun q : ℕ ↦ a * w ^ (q + Q + 1) := hs_w.mul_left a
  rw [hfac, Complex.im_ofReal_mul, ← Complex.imCLM_apply, Complex.imCLM.map_tsum hs_aw]
  dsimp only [c]
  rw [asympTrigTailSeries_def]
  congr 1
  refine tsum_congr fun q ↦ ?_
  set θ : ℝ := (((q + Q + 1 : ℕ) : ℝ) + 1 / 2) * φ
  have hpow : a * w ^ (q + Q + 1) =
      (((t * Real.cos φ) ^ (q + Q + 1) : ℝ) : ℂ) *
        ((1 + Complex.I : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    dsimp only [a, w]
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul]
    have hexp : Complex.exp (Complex.I * (φ : ℂ) / 2) *
        Complex.exp (((q + Q + 1 : ℕ) : ℂ) * (Complex.I * (φ : ℂ))) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp only [θ]
      push_cast
      ring
    calc (1 + Complex.I : ℂ) * Complex.exp (Complex.I * (φ : ℂ) / 2) *
          (((t : ℂ) ^ (q + Q + 1) * (Real.cos φ : ℂ) ^ (q + Q + 1)) *
            Complex.exp (((q + Q + 1 : ℕ) : ℂ) * (Complex.I * (φ : ℂ))))
        = (((t * Real.cos φ) ^ (q + Q + 1) : ℝ) : ℂ) *
            ((1 + Complex.I : ℂ) * (Complex.exp (Complex.I * (φ : ℂ) / 2) *
              Complex.exp (((q + Q + 1 : ℕ) : ℂ) * (Complex.I * (φ : ℂ))))) := by
            simp only [Complex.ofReal_pow, Complex.ofReal_mul]; ring
      _ = _ := by rw [hexp]
  rw [hpow, Complex.imCLM_apply, Complex.im_ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Equality between `asympErrorEstimate` and `asympTrigTailSeries` when `|t * Real.cos φ| < 1`. -/
theorem asympErrorEstimate_eq_asympTrigTailSeries (Rmid_val φ : ℝ) {t : ℝ}
    (ht : |t * Real.cos φ| < 1) (Q : ℕ) :
    asympErrorEstimate Rmid_val φ t Q = asympTrigTailSeries Rmid_val φ t Q := by
  rw [asympErrorEstimate_def, ← asympTailSeries_eq_asympTailClosed Rmid_val φ ht Q,
    asympTailSeries_im_eq_asympTrigTailSeries Rmid_val φ ht Q]

/-- Literal complex expression in the source equation before taking the imaginary part, with
$\mathrm{e}^{\phi}$ in place of $\mathrm{e}^{\mathrm{j}\phi}$ in the numerator. -/
def paperLine350TailClosed (Rmid_val φ t : ℝ) (Q : ℕ) : ℂ :=
  ((1 + Complex.I : ℂ) / (Rmid_val : ℂ)) *
    (Complex.exp (Complex.I * (φ : ℂ) / 2) /
      (Real.sqrt (Real.pi * ((Q : ℝ) + 1) * Real.sin φ) : ℂ)) *
    (((t : ℂ) * Real.cos φ * Real.exp φ) ^ (Q + 1) /
      (1 - (t : ℂ) * Real.cos φ * Complex.exp (Complex.I * (φ : ℂ))))

/-- Definitional unfolding of `paperLine350TailClosed`. -/
lemma paperLine350TailClosed_def (Rmid_val φ t : ℝ) (Q : ℕ) :
    paperLine350TailClosed Rmid_val φ t Q =
      ((1 + Complex.I : ℂ) / (Rmid_val : ℂ)) *
        (Complex.exp (Complex.I * (φ : ℂ) / 2) /
          (Real.sqrt (Real.pi * ((Q : ℝ) + 1) * Real.sin φ) : ℂ)) *
        (((t : ℂ) * Real.cos φ * Real.exp φ) ^ (Q + 1) /
          (1 - (t : ℂ) * Real.cos φ * Complex.exp (Complex.I * (φ : ℂ)))) := by rfl

/-- Literal real error expression from the source closed form (`paperLine350TailClosed.im`). -/
def paperLine350ErrorExpr (Rmid_val φ t : ℝ) (Q : ℕ) : ℝ :=
  (paperLine350TailClosed Rmid_val φ t Q).im

/-- Definitional unfolding of `paperLine350ErrorExpr`. -/
lemma paperLine350ErrorExpr_def (Rmid_val φ t : ℝ) (Q : ℕ) :
    paperLine350ErrorExpr Rmid_val φ t Q = (paperLine350TailClosed Rmid_val φ t Q).im := by rfl

/-- Evaluation of `paperLine350ErrorExpr` at `t = 0`. -/
@[simp, grind =] theorem paperLine350ErrorExpr_zero_t (Rmid_val φ : ℝ) (Q : ℕ) :
    paperLine350ErrorExpr Rmid_val φ 0 Q = 0 := by
  simp [paperLine350ErrorExpr_def, paperLine350TailClosed_def]

/-- Amplitude envelope $E_Q$ of the asymptotic error estimate. -/
def errorEnvelope (Rmid_val φ t : ℝ) (Q : ℕ) : ℝ :=
  Rmid_val⁻¹ * Real.sqrt (2 / (Real.pi * Real.sin φ)) *
    (|t| ^ (Q + 1) / Real.sqrt ((Q : ℝ) + 1)) *
    (Real.cos φ ^ (Q + 1) / Real.sqrt ((1 - t) ^ 2 * Real.cos φ ^ 2 + Real.sin φ ^ 2))

/-- Definitional unfolding of `errorEnvelope`. -/
lemma errorEnvelope_def (Rmid_val φ t : ℝ) (Q : ℕ) :
    errorEnvelope Rmid_val φ t Q =
      Rmid_val⁻¹ * Real.sqrt (2 / (Real.pi * Real.sin φ)) *
        (|t| ^ (Q + 1) / Real.sqrt ((Q : ℝ) + 1)) *
        (Real.cos φ ^ (Q + 1) / Real.sqrt ((1 - t) ^ 2 * Real.cos φ ^ 2 + Real.sin φ ^ 2)) := by rfl

/-- Evaluation of `errorEnvelope` at `t = 0`. -/
@[simp, grind =] theorem errorEnvelope_zero_t (Rmid_val φ : ℝ) (Q : ℕ) :
    errorEnvelope Rmid_val φ 0 Q = 0 := by
  simp [errorEnvelope_def]

/-- Exact squared denominator identity
$\|1 - t \cos\phi\, \mathrm{e}^{\mathrm{j}\phi}\|^2 = (1 - t)^2\cos^2\phi + \sin^2\phi$. -/
theorem norm_sq_one_sub_mul_cos_mul_exp (t φ : ℝ) :
    ‖1 - (t : ℂ) * Real.cos φ * Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2 =
      (1 - t) ^ 2 * Real.cos φ ^ 2 + Real.sin φ ^ 2 := by
  have hre : (1 - (t : ℂ) * Real.cos φ * Complex.exp (Complex.I * (φ : ℂ))).re =
      1 - t * Real.cos φ ^ 2 := by
    rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    ring
  have him : (1 - (t : ℂ) * Real.cos φ * Complex.exp (Complex.I * (φ : ℂ))).im =
      -(t * Real.cos φ * Real.sin φ) := by
    rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    ring
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him, ← sq, ← sq]
  linear_combination -(Real.sin_sq_add_cos_sq φ) +
    t ^ 2 * Real.cos φ ^ 2 * (Real.sin_sq_add_cos_sq φ)

/-- Nonvanishing of `1 - t * cos φ * exp (I * φ)` when `sin φ ≠ 0`. -/
theorem one_sub_mul_cos_mul_exp_ne_zero (t : ℝ) {φ : ℝ} (hsin : Real.sin φ ≠ 0) :
    1 - (t : ℂ) * Real.cos φ * Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 := by
  intro h0
  have hsq := norm_sq_one_sub_mul_cos_mul_exp t φ
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  have hpos : 0 < (1 - t) ^ 2 * Real.cos φ ^ 2 + Real.sin φ ^ 2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_ne_zero hsin)
  linarith

private lemma norm_one_add_I : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
  have hsq : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.I_re, Complex.add_im, Complex.one_im,
      Complex.I_im]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma norm_exp_I_mul_div_two (φ : ℝ) :
    ‖Complex.exp (Complex.I * (φ : ℂ) / 2)‖ = 1 := by
  rw [show Complex.I * (φ : ℂ) / 2 = ((φ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Exact modulus identity `‖asympTailClosed Rmid_val φ t Q‖ = errorEnvelope Rmid_val φ t Q`
for `0 < Rmid_val` and `φ ∈ (0, π / 2)`. -/
theorem norm_asympTailClosed_eq_errorEnvelope {Rmid_val φ : ℝ} (hR : 0 < Rmid_val)
    (hφ : φ ∈ Set.Ioo 0 (π / 2)) (t : ℝ) (Q : ℕ) :
    ‖asympTailClosed Rmid_val φ t Q‖ = errorEnvelope Rmid_val φ t Q := by
  have hsin_pos : 0 < Real.sin φ :=
    Real.sin_pos_of_mem_Ioo ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩
  have hcos_pos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hnorm_denom : ‖1 - (t : ℂ) * Real.cos φ * Complex.exp (Complex.I * (φ : ℂ))‖ =
      Real.sqrt ((1 - t) ^ 2 * Real.cos φ ^ 2 + Real.sin φ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_one_sub_mul_cos_mul_exp]
  rw [asympTailClosed_def, norm_mul, norm_mul, norm_div, norm_div, norm_div, norm_one_add_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_exp_I_mul_div_two,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), norm_pow,
    norm_mul_cos_mul_exp, abs_mul, abs_of_pos hcos_pos, mul_pow, hnorm_denom, errorEnvelope_def]
  have hsqrt_split : Real.sqrt 2 / Real.sqrt (Real.pi * ((Q : ℝ) + 1) * Real.sin φ) =
      Real.sqrt (2 / (Real.pi * Real.sin φ)) / Real.sqrt ((Q : ℝ) + 1) := by
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ Real.pi * ((Q : ℝ) + 1)),
      Real.sqrt_mul Real.pi_pos.le]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hq : Real.sqrt ((Q : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs : Real.sqrt (Real.sin φ) ≠ 0 := (Real.sqrt_pos.mpr hsin_pos).ne'
    field_simp [hpi, hq, hs]
  calc Real.sqrt 2 / Rmid_val * (1 / Real.sqrt (Real.pi * ((Q : ℝ) + 1) * Real.sin φ)) *
        (|t| ^ (Q + 1) * Real.cos φ ^ (Q + 1) /
          Real.sqrt ((1 - t) ^ 2 * Real.cos φ ^ 2 + Real.sin φ ^ 2))
      = Rmid_val⁻¹ * (Real.sqrt 2 / Real.sqrt (Real.pi * ((Q : ℝ) + 1) * Real.sin φ)) *
          |t| ^ (Q + 1) *
          (Real.cos φ ^ (Q + 1) / Real.sqrt ((1 - t) ^ 2 * Real.cos φ ^ 2 + Real.sin φ ^ 2)) := by
          ring
    _ = _ := by rw [hsqrt_split]; ring

/-- Amplitude envelope bound
`|asympErrorEstimate Rmid_val φ t Q| ≤ errorEnvelope Rmid_val φ t Q`. -/
theorem abs_asympErrorEstimate_le_errorEnvelope {Rmid_val φ : ℝ} (hR : 0 < Rmid_val)
    (hφ : φ ∈ Set.Ioo 0 (π / 2)) (t : ℝ) (Q : ℕ) :
    |asympErrorEstimate Rmid_val φ t Q| ≤ errorEnvelope Rmid_val φ t Q := by
  rw [asympErrorEstimate_def, ← norm_asympTailClosed_eq_errorEnvelope hR hφ t Q]
  exact Complex.abs_im_le_norm _

/-- Nonnegativity of `errorEnvelope` for `0 ≤ Rmid_val` and `φ ∈ [0, π / 2]`. -/
theorem errorEnvelope_nonneg {Rmid_val φ : ℝ} (hR : 0 ≤ Rmid_val)
    (hφ : φ ∈ Set.Icc 0 (π / 2)) (t : ℝ) (Q : ℕ) :
    0 ≤ errorEnvelope Rmid_val φ t Q := by
  have hcos : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  rw [errorEnvelope_def]
  positivity

/-- Specialization of `errorEnvelope` at `t = 1` for `φ ∈ (0, π)`. -/
theorem errorEnvelope_at_one (Rmid_val : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 π) (Q : ℕ) :
    errorEnvelope Rmid_val φ 1 Q =
      Rmid_val⁻¹ * Real.sqrt (2 / (Real.pi * Real.sin φ ^ 3)) *
        (Real.cos φ ^ (Q + 1) / Real.sqrt ((Q : ℝ) + 1)) := by
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_mem_Ioo hφ
  rw [errorEnvelope_def, abs_one, one_pow, sub_self, zero_pow two_ne_zero, zero_mul, zero_add,
    Real.sqrt_sq hsin_pos.le]
  have hsqrt : Real.sqrt (2 / (Real.pi * Real.sin φ)) / Real.sin φ =
      Real.sqrt (2 / (Real.pi * Real.sin φ ^ 3)) := by
    calc Real.sqrt (2 / (Real.pi * Real.sin φ)) / Real.sin φ
        = Real.sqrt (2 / (Real.pi * Real.sin φ)) / Real.sqrt (Real.sin φ ^ 2) := by
            conv_lhs => rhs; rw [← Real.sqrt_sq hsin_pos.le]
      _ = Real.sqrt (2 / (Real.pi * Real.sin φ) / Real.sin φ ^ 2) :=
            (Real.sqrt_div (by positivity) (Real.sin φ ^ 2)).symm
      _ = Real.sqrt (2 / (Real.pi * Real.sin φ ^ 3)) := by
            congr 1; rw [div_div, mul_assoc, ← pow_succ']
  calc Rmid_val⁻¹ * Real.sqrt (2 / (Real.pi * Real.sin φ)) * (1 / Real.sqrt ((Q : ℝ) + 1)) *
        (Real.cos φ ^ (Q + 1) / Real.sin φ)
      = Rmid_val⁻¹ * (Real.sqrt (2 / (Real.pi * Real.sin φ)) / Real.sin φ) *
          (Real.cos φ ^ (Q + 1) / Real.sqrt ((Q : ℝ) + 1)) := by ring
    _ = _ := by rw [hsqrt]

/-- Spurious exponential blowup factor in the modulus of the literal closed-form numerator:
`‖paperLine350TailClosed‖ = (exp φ) ^ (Q + 1) * errorEnvelope`. -/
theorem norm_paperLine350TailClosed_eq {Rmid_val φ : ℝ} (hR : 0 < Rmid_val)
    (hφ : φ ∈ Set.Ioo 0 (π / 2)) (t : ℝ) (Q : ℕ) :
    ‖paperLine350TailClosed Rmid_val φ t Q‖ =
      Real.exp φ ^ (Q + 1) * errorEnvelope Rmid_val φ t Q := by
  have hexp :
      ‖((t : ℂ) * Real.cos φ * Real.exp φ) ^ (Q + 1)‖ =
        Real.exp φ ^ (Q + 1) *
          ‖((t : ℂ) * Real.cos φ * Complex.exp (Complex.I * (φ : ℂ))) ^ (Q + 1)‖ := by
    simp only [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    rw [mul_comm Complex.I (φ : ℂ), Complex.norm_exp_ofReal_mul_I]
    ring
  rw [← norm_asympTailClosed_eq_errorEnvelope hR hφ t Q, paperLine350TailClosed_def,
    asympTailClosed_def]
  simp only [norm_mul, norm_div, hexp]
  ring

/-- For every `t ≠ 0`, `0 < Rmid_val`, and `φ ∈ (0, π / 2)`, the literal closed form strictly
exceeds the true amplitude envelope `errorEnvelope`. -/
theorem errorEnvelope_lt_norm_paperLine350TailClosed {Rmid_val φ t : ℝ} (hR : 0 < Rmid_val)
    (hφ : φ ∈ Set.Ioo 0 (π / 2)) (ht : t ≠ 0) (Q : ℕ) :
    errorEnvelope Rmid_val φ t Q < ‖paperLine350TailClosed Rmid_val φ t Q‖ := by
  have hsin_pos : 0 < Real.sin φ :=
    Real.sin_pos_of_mem_Ioo ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩
  have hcos_pos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hE_pos : 0 < errorEnvelope Rmid_val φ t Q := by
    rw [errorEnvelope_def]
    have htabs : 0 < |t| := abs_pos.mpr ht
    positivity
  have hexp_gt : 1 < Real.exp φ ^ (Q + 1) := one_lt_pow₀ (Real.one_lt_exp_iff.mpr hφ.1) (by omega)
  rw [norm_paperLine350TailClosed_eq hR hφ t Q]
  exact lt_mul_of_one_lt_left hE_pos hexp_gt

private lemma one_sub_cos_mul_exp_I (φ : ℝ) :
    1 - (1 : ℂ) * Real.cos φ * Complex.exp (Complex.I * (φ : ℂ)) =
      -Complex.I * (Real.sin φ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
  rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h1 : (1 : ℂ) - ((Real.cos φ : ℝ) : ℂ) ^ 2 = ((Real.sin φ : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast (by linarith [Real.sin_sq_add_cos_sq φ] : 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2)
  have h2 : (-Complex.I * (Real.sin φ : ℂ) * (Real.cos φ + Real.sin φ * Complex.I)) =
      ((Real.sin φ : ℝ) : ℂ) ^ 2 - Complex.I * Real.cos φ * Real.sin φ := by
    calc -Complex.I * (Real.sin φ : ℂ) * (Real.cos φ + Real.sin φ * Complex.I)
        = -(Complex.I * Complex.I) * ((Real.sin φ : ℝ) : ℂ) ^ 2 -
            Complex.I * Real.cos φ * Real.sin φ := by ring
      _ = ((Real.sin φ : ℝ) : ℂ) ^ 2 - Complex.I * Real.cos φ * Real.sin φ := by
          rw [Complex.I_mul_I]; ring
  rw [h2, ← h1]
  ring

private lemma paperLine350ErrorExpr_at_one (Rmid_val : ℝ) {φ : ℝ} (hsin : Real.sin φ ≠ 0) (Q : ℕ) :
    paperLine350ErrorExpr Rmid_val φ 1 Q =
      Rmid_val⁻¹ * (Real.sqrt (Real.pi * ((Q : ℝ) + 1) * Real.sin φ))⁻¹ *
        ((Real.cos φ * Real.exp φ) ^ (Q + 1) / Real.sin φ) *
        (Real.cos (φ / 2) + Real.sin (φ / 2)) := by
  rw [paperLine350ErrorExpr_def, paperLine350TailClosed_def, Complex.ofReal_one,
    one_sub_cos_mul_exp_I]
  have hsinC : (Real.sin φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hexp_ne : Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hdiv_exp : Complex.exp (Complex.I * (φ : ℂ) / 2) /
      (-Complex.I * (Real.sin φ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
      Complex.I * ((Real.sin φ : ℂ)⁻¹) * Complex.exp (-((φ / 2 : ℝ) : ℂ) * Complex.I) := by
    have hexp_mul : Complex.exp (Complex.I * (φ : ℂ) / 2) =
        Complex.exp (-((φ / 2 : ℝ) : ℂ) * Complex.I) * Complex.exp (Complex.I * (φ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp_mul]
    field_simp [hsinC, hexp_ne, Complex.I_ne_zero]
    rw [Complex.I_sq]
  set r : ℝ :=
    Rmid_val⁻¹ * (Real.sqrt (Real.pi * ((Q : ℝ) + 1) * Real.sin φ))⁻¹ *
      ((Real.cos φ * Real.exp φ) ^ (Q + 1) / Real.sin φ)
  have hrew :
      ((1 + Complex.I : ℂ) / (Rmid_val : ℂ)) *
        (Complex.exp (Complex.I * (φ : ℂ) / 2) /
          (Real.sqrt (Real.pi * ((Q : ℝ) + 1) * Real.sin φ) : ℂ)) *
        (((1 : ℂ) * Real.cos φ * Real.exp φ) ^ (Q + 1) /
          (-Complex.I * (Real.sin φ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) =
      (r : ℂ) *
        ((1 + Complex.I : ℂ) * Complex.I * Complex.exp (-((φ / 2 : ℝ) : ℂ) * Complex.I)) := by
    dsimp only [r]
    have hm :
        ((1 + Complex.I : ℂ) / (Rmid_val : ℂ)) *
          (Complex.exp (Complex.I * (φ : ℂ) / 2) /
            (Real.sqrt (Real.pi * ((Q : ℝ) + 1) * Real.sin φ) : ℂ)) *
          (((1 : ℂ) * Real.cos φ * Real.exp φ) ^ (Q + 1) /
            (-Complex.I * (Real.sin φ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) =
        (Rmid_val : ℂ)⁻¹ * (Real.sqrt (Real.pi * ((Q : ℝ) + 1) * Real.sin φ) : ℂ)⁻¹ *
          ((Real.cos φ * Real.exp φ : ℝ) : ℂ) ^ (Q + 1) * (1 + Complex.I : ℂ) *
          (Complex.exp (Complex.I * (φ : ℂ) / 2) /
            (-Complex.I * (Real.sin φ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) := by
      simp only [Complex.ofReal_mul, div_eq_mul_inv]; ring
    rw [hm, hdiv_exp]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, div_eq_mul_inv]
    ring
  rw [hrew, Complex.im_ofReal_mul, show (-((φ / 2 : ℝ) : ℂ) * Complex.I) =
      ((-(φ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Real.cos_neg, Real.sin_neg, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.mul_re, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  dsimp only [r]; ring

/-- Concrete counterexample on Carley's Figure 3–4 test parameters (`rmid = 1/2`, `z = 1/10`,
`t = 1`, `Q = 5`): the literal closed-form expression strictly exceeds `errorEnvelope`. -/
theorem errorEnvelope_lt_paperLine350ErrorExpr :
    errorEnvelope (Rmid (1 / 2) (1 / 10)) (phiAngle (1 / 2) (1 / 10)) 1 5 <
      paperLine350ErrorExpr (Rmid (1 / 2) (1 / 10)) (phiAngle (1 / 2) (1 / 10)) 1 5 := by
  let rmid : ℝ := 1 / 2
  let z : ℝ := 1 / 10
  let Rmid_val := Rmid rmid z
  let φ := phiAngle rmid z
  change errorEnvelope Rmid_val φ 1 5 < paperLine350ErrorExpr Rmid_val φ 1 5
  have hrmid : 0 < rmid := by norm_num [rmid]
  have hz : z ≠ 0 := by norm_num [z]
  have hφ : φ ∈ Set.Ioo 0 (π / 2) := phiAngle_mem_Ioo hrmid hz
  have hsin_pos : 0 < Real.sin φ := sin_phiAngle_pos hrmid hz
  have hcos_pos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hR_pos : 0 < Rmid_val := Rmid_pos hrmid z
  have hR_sq : Rmid_val ^ 2 = 26 / 100 := by
    dsimp only [Rmid_val]; rw [Rmid_sq]; norm_num [rmid, z]
  have hsin_sq : Real.sin φ ^ 2 = 1 / 26 := by
    rw [sin_phiAngle hrmid z, div_pow, sq_abs, hR_sq]; norm_num [z]
  have hsin_gt : (1 / 6 : ℝ) < Real.sin φ := by
    rw [← Real.sqrt_sq hsin_pos.le, hsin_sq, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hlt : Real.sqrt 26 < 6 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    exact (one_div_lt_one_div (by norm_num) (Real.sqrt_pos.mpr (by norm_num))).mpr hlt
  have hsin_lt_phi : Real.sin φ < φ := Real.sin_lt hφ.1
  have hexp_gt : (7 / 6 : ℝ) < Real.exp φ := by
    linarith [Real.add_one_lt_exp hφ.1.ne']
  have hpow_gt : (2 : ℝ) < Real.exp φ ^ 6 := by
    have h76 : (2 : ℝ) < (7 / 6 : ℝ) ^ 6 := by norm_num
    exact h76.trans (pow_lt_pow_left₀ hexp_gt (by positivity) (by norm_num))
  have hcs_gt : (1 : ℝ) < Real.cos (φ / 2) + Real.sin (φ / 2) := by
    have hc_nn : 0 ≤ Real.cos (φ / 2) + Real.sin (φ / 2) :=
      add_nonneg
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩)
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1])
          (by linarith [hφ.2, Real.pi_pos]))
    have hsq : 1 < (Real.cos (φ / 2) + Real.sin (φ / 2)) ^ 2 := by
      have h2 := Real.sin_two_mul (φ / 2)
      rw [show 2 * (φ / 2) = φ by ring] at h2
      nlinarith [Real.sin_sq_add_cos_sq (φ / 2), hsin_pos]
    nlinarith [hc_nn]
  have hsqrt2_lt : Real.sqrt 2 < Real.exp φ ^ 6 * (Real.cos (φ / 2) + Real.sin (φ / 2)) := by
    have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hmul : (2 : ℝ) < Real.exp φ ^ 6 * (Real.cos (φ / 2) + Real.sin (φ / 2)) := by nlinarith
    exact hsqrt2.trans hmul
  rw [errorEnvelope_at_one Rmid_val ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩ 5,
    paperLine350ErrorExpr_at_one Rmid_val hsin_pos.ne' 5]
  simp only [Nat.cast_ofNat]
  have hpref_pos :
      0 < Rmid_val⁻¹ * (Real.sqrt (Real.pi * ((5 : ℝ) + 1) * Real.sin φ))⁻¹ *
        (Real.cos φ ^ 6 / Real.sin φ) := by positivity
  have hE_eq :
      Rmid_val⁻¹ * Real.sqrt (2 / (Real.pi * Real.sin φ ^ 3)) *
        (Real.cos φ ^ (5 + 1) / Real.sqrt ((5 : ℝ) + 1)) =
      (Rmid_val⁻¹ * (Real.sqrt (Real.pi * ((5 : ℝ) + 1) * Real.sin φ))⁻¹ *
        (Real.cos φ ^ 6 / Real.sin φ)) * Real.sqrt 2 := by
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul Real.pi_pos.le,
      show Real.sin φ ^ 3 = Real.sin φ * Real.sin φ ^ 2 by ring,
      Real.sqrt_mul hsin_pos.le, Real.sqrt_sq hsin_pos.le,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ Real.pi * ((5 : ℝ) + 1)),
      Real.sqrt_mul Real.pi_pos.le]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h6 : Real.sqrt ((5 : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs : Real.sqrt (Real.sin φ) ≠ 0 := (Real.sqrt_pos.mpr hsin_pos).ne'
    field_simp [hR_pos.ne', hsin_pos.ne', hpi, h6, hs]
  have hP_eq :
      Rmid_val⁻¹ * (Real.sqrt (Real.pi * ((5 : ℝ) + 1) * Real.sin φ))⁻¹ *
        ((Real.cos φ * Real.exp φ) ^ (5 + 1) / Real.sin φ) *
        (Real.cos (φ / 2) + Real.sin (φ / 2)) =
      (Rmid_val⁻¹ * (Real.sqrt (Real.pi * ((5 : ℝ) + 1) * Real.sin φ))⁻¹ *
        (Real.cos φ ^ 6 / Real.sin φ)) *
        (Real.exp φ ^ 6 * (Real.cos (φ / 2) + Real.sin (φ / 2))) := by
    rw [mul_pow]; ring
  rw [hE_eq, hP_eq]
  exact mul_lt_mul_of_pos_left hsqrt2_lt hpref_pos

/-- Refutation of the printed closed-form equality on Carley's Figure 3–4 test parameters:
`paperLine350ErrorExpr ≠ asympErrorEstimate`. -/
theorem paperLine350ErrorExpr_ne_asympErrorEstimate :
    paperLine350ErrorExpr (Rmid (1 / 2) (1 / 10)) (phiAngle (1 / 2) (1 / 10)) 1 5 ≠
      asympErrorEstimate (Rmid (1 / 2) (1 / 10)) (phiAngle (1 / 2) (1 / 10)) 1 5 := by
  intro h_eq
  have hrmid : (0 : ℝ) < 1 / 2 := by norm_num
  have hz : (1 / 10 : ℝ) ≠ 0 := by norm_num
  have h1 := errorEnvelope_lt_paperLine350ErrorExpr
  have h2 := (le_abs_self _).trans
    (abs_asympErrorEstimate_le_errorEnvelope (Rmid_pos hrmid (1 / 10))
      (phiAngle_mem_Ioo hrmid hz) 1 5)
  linarith

-- ## 4. Adaptive quadrature order selection criterion

/-- Parameter $t$ corresponding to the minimum radius $r_{\min}$ via
$t = (r_{\mathrm{mid}} - r_{\min}) / r_{\mathrm{mid}}$. -/
def rParamAtMin (rmid rmin : ℝ) : ℝ := (rmid - rmin) / rmid

/-- Definitional unfolding of `rParamAtMin`. -/
lemma rParamAtMin_def (rmid rmin : ℝ) : rParamAtMin rmid rmin = (rmid - rmin) / rmid := by rfl

/-- Recovery of `rmin` under `rParam` when `rmid ≠ 0`. -/
theorem rParam_rParamAtMin {rmid : ℝ} (hrmid : rmid ≠ 0) (rmin : ℝ) :
    rParam rmid (rParamAtMin rmid rmin) = rmin := by
  rw [rParam_def, rParamAtMin_def]
  field_simp [hrmid]; ring

/-- Value `rParamAtMin rmid 0 = 1` when the triangle encloses the origin (`rmin = 0`). -/
@[simp, grind =] theorem rParamAtMin_zero {rmid : ℝ} (hrmid : rmid ≠ 0) :
    rParamAtMin rmid 0 = 1 := by
  rw [rParamAtMin_def, sub_zero, div_self hrmid]

/-- Interval membership `rParamAtMin rmid rmin ∈ [-1, 1]` for `0 < rmid` and
`0 ≤ rmin ≤ 2 * rmid`. -/
theorem rParamAtMin_mem_Icc {rmid rmin : ℝ} (hrmid : 0 < rmid) (h0 : 0 ≤ rmin)
    (h2 : rmin ≤ 2 * rmid) : rParamAtMin rmid rmin ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [rParamAtMin_def, Set.mem_Icc, le_div_iff₀ hrmid, div_le_iff₀ hrmid]
  exact ⟨by linarith, by linarith⟩

/-- Exponential decay of `errorEnvelope Rmid_val φ t Q` to `0` as `Q → ∞` whenever
`|t * cos φ| < 1`. -/
theorem tendsto_errorEnvelope_atTop (Rmid_val φ : ℝ) {t : ℝ} (ht : |t * Real.cos φ| < 1) :
    Filter.Tendsto (fun Q : ℕ ↦ errorEnvelope Rmid_val φ t Q) Filter.atTop (𝓝 0) := by
  set C : ℝ :=
    Rmid_val⁻¹ * Real.sqrt (2 / (Real.pi * Real.sin φ)) /
      Real.sqrt ((1 - t) ^ 2 * Real.cos φ ^ 2 + Real.sin φ ^ 2)
  have hle :
      ∀ Q : ℕ, ‖errorEnvelope Rmid_val φ t Q‖ ≤ |C| * |t * Real.cos φ| ^ (Q + 1) := fun Q ↦ by
    rw [Real.norm_eq_abs, errorEnvelope_def]
    have hq1 : (1 : ℝ) ≤ Real.sqrt ((Q : ℝ) + 1) :=
      Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) Q])
    have hrew : Rmid_val⁻¹ * Real.sqrt (2 / (Real.pi * Real.sin φ)) *
          (|t| ^ (Q + 1) / Real.sqrt ((Q : ℝ) + 1)) *
          (Real.cos φ ^ (Q + 1) / Real.sqrt ((1 - t) ^ 2 * Real.cos φ ^ 2 + Real.sin φ ^ 2)) =
        C * (|t| ^ (Q + 1) * Real.cos φ ^ (Q + 1)) / Real.sqrt ((Q : ℝ) + 1) := by
      dsimp only [C]; ring
    rw [hrew, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)), abs_mul, abs_mul,
      abs_pow, abs_abs, abs_pow, ← mul_pow, ← abs_mul]
    exact div_le_self (mul_nonneg (abs_nonneg C) (pow_nonneg (abs_nonneg _) _)) hq1
  have hpow :
      Filter.Tendsto (fun Q : ℕ ↦ |C| * |t * Real.cos φ| ^ (Q + 1)) Filter.atTop (𝓝 0) := by
    have hbase := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) ht
    have hshift : Filter.Tendsto (fun Q : ℕ ↦ |t * Real.cos φ| ^ (Q + 1)) Filter.atTop (𝓝 0) :=
      hbase.comp (Filter.tendsto_add_atTop_nat 1)
    simpa using hshift.const_mul |C|
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hle hpow)

/-- Existence of a polynomial order `Q` achieving `errorEnvelope Rmid_val φ t Q < ε` for every
positive tolerance `ε > 0` whenever `|t * cos φ| < 1`. -/
theorem exists_errorEnvelope_lt (Rmid_val φ : ℝ) {t ε : ℝ} (ht : |t * Real.cos φ| < 1)
    (hε : 0 < ε) :
    ∃ Q : ℕ, errorEnvelope Rmid_val φ t Q < ε :=
  ((tendsto_errorEnvelope_atTop Rmid_val φ ht).eventually (Iio_mem_nhds hε)).exists

/-- Existence of a polynomial order `Q` with strictly positive `errorEnvelope Rmid_val φ t Q < ε`
in the nondegenerate off-plane regime (`0 < Rmid_val`, `φ ∈ (0, π / 2)`, `t ≠ 0`). -/
theorem exists_pos_and_errorEnvelope_lt {Rmid_val φ t ε : ℝ} (hR : 0 < Rmid_val)
    (hφ : φ ∈ Set.Ioo 0 (π / 2)) (ht0 : t ≠ 0) (ht : |t * Real.cos φ| < 1) (hε : 0 < ε) :
    ∃ Q : ℕ, 0 < errorEnvelope Rmid_val φ t Q ∧ errorEnvelope Rmid_val φ t Q < ε := by
  have hsin : 0 < Real.sin φ :=
    Real.sin_pos_of_mem_Ioo ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩
  have hcos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  obtain ⟨Q, hQ⟩ := exists_errorEnvelope_lt Rmid_val φ ht hε
  refine ⟨Q, ?_, hQ⟩
  rw [errorEnvelope_def]
  have htabs : 0 < |t| := abs_pos.mpr ht0
  positivity

/-- Minimum Legendre polynomial order `Q ≥ 1` for which `errorEnvelope Rmid_val φ t Q < ε`
(matching `Manuscript.tex:418-420`, testing $Q = 1, 2, \dots$), returning `1` if no such order
exists. -/
def requiredLegendreOrder (Rmid_val φ t ε : ℝ) : ℕ :=
  @dite ℕ (∃ Q : ℕ, 1 ≤ Q ∧ errorEnvelope Rmid_val φ t Q < ε) (Classical.propDecidable _)
    (fun h ↦ @Nat.find (fun Q : ℕ ↦ 1 ≤ Q ∧ errorEnvelope Rmid_val φ t Q < ε)
      (fun _ ↦ Classical.propDecidable _) h)
    (fun _ ↦ 1)

/-- Definitional unfolding of `requiredLegendreOrder`. -/
lemma requiredLegendreOrder_def (Rmid_val φ t ε : ℝ) :
    requiredLegendreOrder Rmid_val φ t ε =
      @dite ℕ (∃ Q : ℕ, 1 ≤ Q ∧ errorEnvelope Rmid_val φ t Q < ε) (Classical.propDecidable _)
        (fun h ↦ @Nat.find (fun Q : ℕ ↦ 1 ≤ Q ∧ errorEnvelope Rmid_val φ t Q < ε)
          (fun _ ↦ Classical.propDecidable _) h)
        (fun _ ↦ 1) := by rfl

/-- `requiredLegendreOrder` is always at least `1`
(matching the 1-based search $Q = 1, 2, \dots$). -/
theorem one_le_requiredLegendreOrder (Rmid_val φ t ε : ℝ) :
    1 ≤ requiredLegendreOrder Rmid_val φ t ε := by
  rw [requiredLegendreOrder_def]
  split_ifs with h
  · exact (@Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) h).1
  · exact le_rfl

/-- Compatibility alias for `one_le_requiredLegendreOrder`: when the `Q = 0` error envelope fails
to meet `ε`, `requiredLegendreOrder` is at least `1`. -/
theorem one_le_requiredLegendreOrder_of_le (Rmid_val φ : ℝ) {t ε : ℝ}
    (_ht : |t * Real.cos φ| < 1) (_hε : 0 < ε) (_h0 : ε ≤ errorEnvelope Rmid_val φ t 0) :
    1 ≤ requiredLegendreOrder Rmid_val φ t ε :=
  one_le_requiredLegendreOrder Rmid_val φ t ε

/-- Upper bound `requiredLegendreOrder Rmid_val φ t ε ≤ Q` whenever `1 ≤ Q` and
`errorEnvelope ... Q < ε`. -/
theorem requiredLegendreOrder_le_of_lt {Rmid_val φ t ε : ℝ} {Q : ℕ} (hQ1 : 1 ≤ Q)
    (hQ : errorEnvelope Rmid_val φ t Q < ε) :
    requiredLegendreOrder Rmid_val φ t ε ≤ Q := by
  have h : ∃ Q' : ℕ, 1 ≤ Q' ∧ errorEnvelope Rmid_val φ t Q' < ε := ⟨Q, hQ1, hQ⟩
  rw [requiredLegendreOrder_def, dite_eq_left_of_eq_true (eq_true h)]
  exact @Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) h Q ⟨hQ1, hQ⟩

private lemma exists_ge_one_errorEnvelope_lt (Rmid_val φ : ℝ) {t ε : ℝ}
    (ht : |t * Real.cos φ| < 1) (hε : 0 < ε) :
    ∃ Q : ℕ, 1 ≤ Q ∧ errorEnvelope Rmid_val φ t Q < ε :=
  (((tendsto_errorEnvelope_atTop Rmid_val φ ht).eventually (Iio_mem_nhds hε)).and
    (Filter.eventually_ge_atTop 1)).exists.imp fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩

/-- Specification of `requiredLegendreOrder`: the selected order meets the tolerance `ε`. -/
theorem requiredLegendreOrder_spec (Rmid_val φ : ℝ) {t ε : ℝ} (ht : |t * Real.cos φ| < 1)
    (hε : 0 < ε) :
    errorEnvelope Rmid_val φ t (requiredLegendreOrder Rmid_val φ t ε) < ε := by
  have h : ∃ Q : ℕ, 1 ≤ Q ∧ errorEnvelope Rmid_val φ t Q < ε :=
    exists_ge_one_errorEnvelope_lt Rmid_val φ ht hε
  rw [requiredLegendreOrder_def, dite_eq_left_of_eq_true (eq_true h)]
  exact (@Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) h).2

/-- Minimality of `requiredLegendreOrder`: every smaller positive order `1 ≤ Q` has
`ε ≤ errorEnvelope ... Q`. -/
theorem requiredLegendreOrder_min (Rmid_val φ : ℝ) {t ε : ℝ} (ht : |t * Real.cos φ| < 1)
    (hε : 0 < ε) :
    ∀ Q, 1 ≤ Q → Q < requiredLegendreOrder Rmid_val φ t ε →
      ε ≤ errorEnvelope Rmid_val φ t Q := by
  have h : ∃ Q : ℕ, 1 ≤ Q ∧ errorEnvelope Rmid_val φ t Q < ε :=
    exists_ge_one_errorEnvelope_lt Rmid_val φ ht hε
  rw [requiredLegendreOrder_def, dite_eq_left_of_eq_true (eq_true h)]
  intro Q hQ1 hQ
  have hnot := @Nat.find_min _ (fun _ ↦ Classical.propDecidable _) h Q hQ
  exact not_lt.mp fun hlt ↦ hnot ⟨hQ1, hlt⟩

/-- Exponential convergence of the exact truncation remainder `invRRemainder rmid z t Q` to `0` as
`Q → ∞` for `0 < rmid`, `z ≠ 0`, and `t ∈ [-1, 1]`. -/
theorem tendsto_invRRemainder_atTop {rmid z t : ℝ} (hrmid : 0 < rmid) (hz : z ≠ 0)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    Filter.Tendsto (fun Q : ℕ ↦ invRRemainder rmid z t Q) Filter.atTop (𝓝 0) := by
  have htabs : |t * cosPhi rmid z| < 1 := abs_mul_cosPhi_lt_one hrmid hz ht
  set C : ℝ := (Rmid rmid z)⁻¹ / (1 - |t * cosPhi rmid z|)
  have hle :
      ∀ Q : ℕ, ‖invRRemainder rmid z t Q‖ ≤ C * |t * cosPhi rmid z| ^ (Q + 1) := fun Q ↦ by
    rw [Real.norm_eq_abs]
    refine (abs_invRRemainder_le_geometric hrmid htabs Q).trans_eq ?_
    dsimp only [C]; ring
  have hpow :
      Filter.Tendsto (fun Q : ℕ ↦ C * |t * cosPhi rmid z| ^ (Q + 1)) Filter.atTop (𝓝 0) := by
    have hbase := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) htabs
    have hshift :
        Filter.Tendsto (fun Q : ℕ ↦ |t * cosPhi rmid z| ^ (Q + 1)) Filter.atTop (𝓝 0) :=
      hbase.comp (Filter.tendsto_add_atTop_nat 1)
    simpa using hshift.const_mul C
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hle hpow)

/-- Non-vacuity witness on the benchmark geometry (`rmid = 1/2`, `z = 1/10`, `t = 1`): all
hypotheses of the generating series, Stieltjes–Bernstein remainder bound, and asymptotic envelope
hold jointly with a strictly positive, nontrivial error envelope. -/
theorem benchmark_geometry_nonvacuous :
    let rmid : ℝ := 1 / 2
    let z : ℝ := 1 / 10
    let Rmid_val := Rmid rmid z
    let φ := phiAngle rmid z
    0 < Rmid_val ∧ φ ∈ Set.Ioo 0 (π / 2) ∧ |1 * cosPhi rmid z| < 1 ∧
      0 < errorEnvelope Rmid_val φ 1 32 ∧
      (RDist (rParam rmid 1) z)⁻¹ =
        Rmid_val⁻¹ *
          ∑' q : ℕ, (1 * cosPhi rmid z) ^ q * (Polynomial.legendre q).eval (cosPhi rmid z) ∧
      ‖asympTailClosed Rmid_val φ 1 32‖ = errorEnvelope Rmid_val φ 1 32 := by
  intro rmid z Rmid_val φ
  have hrmid : 0 < rmid := by norm_num [rmid]
  have hz : z ≠ 0 := by norm_num [z]
  have ht : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hR : 0 < Rmid_val := Rmid_pos hrmid z
  have hφ : φ ∈ Set.Ioo 0 (π / 2) := phiAngle_mem_Ioo hrmid hz
  have hsin : 0 < Real.sin φ := sin_phiAngle_pos hrmid hz
  have hcos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  refine ⟨hR, hφ, abs_mul_cosPhi_lt_one hrmid hz ht, ?_,
    invR_eq_tsum_legendre_of_mem_Icc hrmid hz ht,
    norm_asympTailClosed_eq_errorEnvelope hR hφ 1 32⟩
  rw [errorEnvelope_at_one Rmid_val ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩ 32]
  positivity

end Papers.arxiv_1902_05501

end
