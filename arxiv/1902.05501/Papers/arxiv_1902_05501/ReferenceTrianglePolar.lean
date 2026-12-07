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

public import Papers.arxiv_1902_05501.ElementaryIntegrals
public import Papers.arxiv_1902_05501.LegendreErrorAnalysis
public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Euclidean.Volume.Measure

import Papers.arxiv_1902_05501.OriginSubtriangleDecomposition
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Reference Triangle Polar Geometry and Subtriangle Polar Fubini Theorem

Formalizes the reference-triangle polar geometry of Section 3.1 (`sec:analysis:basic`, Figure 7
`fig:analysis:tri`, and Eqs. (8a)–(8c)) of Michael Carley, *Closed-form evaluation of potential
integrals in the Boundary Element Method*, `arXiv:1902.05501v1`, and establishes the exact 2D
polar Fubini bridge from origin-anchored subtriangles (`TriangleDecomposition.lean`) to iterated
polar integrals over $\theta \in [-\phi, \Theta - \phi]$ and $r \in [0, \overline{r}(\theta)]$.

## Main declarations

* **Reference triangle parameters**: `refTriPhi`, `refTriPerpDist`, `rBarPolar`
  ($\overline{r}(\theta) = s / \cos\theta$ in the altitude-aligned polar frame
  $\theta \in [-\phi, \Theta - \phi]$ used in line 512 and Eqs. (8a)–(8c)),
  `paperLine505RBarPolar` (the unshifted Figure 7 / line 505 expression
  $s / \cos(\theta - \phi)$ for $\theta \in [0, \Theta]$), `slantHeightS`, `alphaParam`,
  `RBarPolar`.
* **Endpoint and radical identities**: `refTriPhi_mem_Ioo`, `sub_refTriPhi_mem_Ioo`,
  `refTriPerpDist_pos`, `rBarPolar_neg_phi`, `rBarPolar_sub_phi`, `RBarPolar_sq`,
  `RBarPolar_eq_RDist`, `RBarPolar_sub_abs_eq`, and `erratum_line505_rBarPolar_counterexample`.
* **2D subtriangle polar Fubini bridge**: `altPerpUnit`, `altTangentUnit`,
  `integral_convexHull_originSubtriangle_eq_polar`, and `integral_convexHull_radial_eq_polar`.

## Formalization notes

* Section 3.1 (Figure 7 and Eqs. (8a)–(8c)): in Figure 7 and line 505 of `Manuscript.tex`, the
  polar angle $\theta$ is measured from the $r_1$ edge over $[0, \Theta]$, where
  $\overline{r}(\theta) = s / \cos(\theta - \phi)$ holds identically (recovering $r_1$ at
  $\theta = 0$ and $r_2$ at $\theta = \Theta$). Starting at line 512
  ($\overline{R} = S\Delta / \cos\theta$) and Eqs. (8a)–(8c) ($\theta \in [-\phi, \Theta - \phi]$),
  the paper implicitly shifts the angle by $\theta \mapsto \theta - \phi$ to measure from the
  perpendicular altitude $s$, under which $\overline{r}(\theta) = s / \cos\theta$. We adopt this
  altitude-aligned frame in `rBarPolar`, and `erratum_line505_rBarPolar_counterexample` checks on
  $(r_1, r_2, \Theta) = (1, 1, \pi/3)$ that evaluating the unshifted Figure 7 expression
  `paperLine505RBarPolar` at the shifted lower limit $\theta = -\phi$ yields $\sqrt{3} \neq r_1$.
-/

public section

open EuclideanGeometry MeasureTheory Real Set
open scoped Matrix Real RealInnerProductSpace

namespace Papers.arxiv_1902_05501

noncomputable section

/-! ### 1. Reference triangle polar definitions and algebraic identities -/

/-- Reference angle $\phi = \arctan((r_1 - r_2 \cos\Theta) / (r_2 \sin\Theta))$ locating the
altitude perpendicular to the opposite edge of a reference triangle with side lengths $r_1, r_2$
and included angle $\Theta$. -/
def refTriPhi (r₁ r₂ Θ : ℝ) : ℝ :=
  Real.arctan ((r₁ - r₂ * Real.cos Θ) / (r₂ * Real.sin Θ))

/-- Definitional unfolding of `refTriPhi`. -/
lemma refTriPhi_def (r₁ r₂ Θ : ℝ) :
    refTriPhi r₁ r₂ Θ = Real.arctan ((r₁ - r₂ * Real.cos Θ) / (r₂ * Real.sin Θ)) := by rfl

/-- Perpendicular altitude distance $s = r_1 \cos\phi$ from the origin to the opposite edge. -/
def refTriPerpDist (r₁ r₂ Θ : ℝ) : ℝ :=
  r₁ * Real.cos (refTriPhi r₁ r₂ Θ)

/-- Definitional unfolding of `refTriPerpDist`. -/
lemma refTriPerpDist_def (r₁ r₂ Θ : ℝ) :
    refTriPerpDist r₁ r₂ Θ = r₁ * Real.cos (refTriPhi r₁ r₂ Θ) := by rfl

/-- Polar boundary radius $\overline{r}(\theta) = s / \cos\theta$ of the opposite edge
in the altitude-aligned polar frame $\theta \in [-\phi, \Theta - \phi]$. -/
def rBarPolar (s θ : ℝ) : ℝ := s / Real.cos θ

/-- Definitional unfolding of `rBarPolar`. -/
lemma rBarPolar_def (s θ : ℝ) : rBarPolar s θ = s / Real.cos θ := by rfl

@[simp, grind =] lemma rBarPolar_zero_right (s : ℝ) : rBarPolar s 0 = s := by
  simp [rBarPolar_def]

@[simp, grind =] lemma rBarPolar_neg_right (s θ : ℝ) : rBarPolar s (-θ) = rBarPolar s θ := by
  simp [rBarPolar_def]

/-- Unshifted polar boundary radius $s / \cos(\theta - \phi)$ from Figure 7 and Section 3.1
(line 505) for $\theta \in [0, \Theta]$ measured from the $r_1$ edge. -/
def paperLine505RBarPolar (s φ θ : ℝ) : ℝ := s / Real.cos (θ - φ)

/-- Definitional unfolding of `paperLine505RBarPolar`. -/
lemma paperLine505RBarPolar_def (s φ θ : ℝ) :
    paperLine505RBarPolar s φ θ = s / Real.cos (θ - φ) := by rfl

/-- Slant height $S = \sqrt{s^2 + z^2}$ from the field point $(0, 0, z)$ to the foot of the
altitude on the opposite edge. -/
def slantHeightS (s z : ℝ) : ℝ := Real.sqrt (s ^ 2 + z ^ 2)

/-- Definitional unfolding of `slantHeightS`. -/
lemma slantHeightS_def (s z : ℝ) : slantHeightS s z = Real.sqrt (s ^ 2 + z ^ 2) := by rfl

lemma slantHeightS_nonneg (s z : ℝ) : 0 ≤ slantHeightS s z := Real.sqrt_nonneg _

lemma slantHeightS_pos {s : ℝ} (hs : 0 < s) (z : ℝ) : 0 < slantHeightS s z :=
  Real.sqrt_pos.mpr (by positivity)

@[simp, grind =] lemma slantHeightS_sq (s z : ℝ) : slantHeightS s z ^ 2 = s ^ 2 + z ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Eccentricity ratio $\alpha = |z| / S \in [0, 1)$ satisfying $\alpha^2 = z^2 / S^2$. -/
def alphaParam (s z : ℝ) : ℝ := |z| / slantHeightS s z

/-- Definitional unfolding of `alphaParam`. -/
lemma alphaParam_def (s z : ℝ) : alphaParam s z = |z| / slantHeightS s z := by rfl

lemma alphaParam_nonneg (s z : ℝ) : 0 ≤ alphaParam s z :=
  div_nonneg (abs_nonneg z) (slantHeightS_nonneg s z)

lemma alphaParam_pos {s z : ℝ} (hs : 0 < s) (hz : z ≠ 0) : 0 < alphaParam s z :=
  div_pos (abs_pos.mpr hz) (slantHeightS_pos hs z)

lemma alphaParam_lt_one {s : ℝ} (hs : 0 < s) (z : ℝ) : alphaParam s z < 1 := by
  rw [alphaParam_def, div_lt_one (slantHeightS_pos hs z)]
  calc |z| = Real.sqrt (z ^ 2) := (Real.sqrt_sq_eq_abs z).symm
    _ < Real.sqrt (s ^ 2 + z ^ 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg z) (by linarith [sq_pos_of_pos hs])

lemma alphaParam_sq (s z : ℝ) : alphaParam s z ^ 2 = z ^ 2 / slantHeightS s z ^ 2 := by
  rw [alphaParam_def, div_pow, sq_abs]

lemma alphaPrime_alphaParam {s : ℝ} (hs : 0 < s) (z : ℝ) :
    alphaPrime (alphaParam s z) = s / slantHeightS s z := by
  have hS := slantHeightS_pos hs z
  rw [alphaPrime_def, alphaParam_sq, slantHeightS_sq, ← Real.sqrt_sq (div_pos hs hS).le]
  congr 1
  rw [div_pow, slantHeightS_sq]
  have hsq : s ^ 2 + z ^ 2 ≠ 0 := by positivity
  field_simp [hsq]; ring

/-- Boundary slant distance $\overline{R}(\theta) = S \Delta(\theta) / \cos\theta$. -/
def RBarPolar (s z θ : ℝ) : ℝ :=
  slantHeightS s z * deltaFactor (alphaParam s z) θ / Real.cos θ

/-- Definitional unfolding of `RBarPolar`. -/
lemma RBarPolar_def (s z θ : ℝ) :
    RBarPolar s z θ = slantHeightS s z * deltaFactor (alphaParam s z) θ / Real.cos θ := by rfl

/-- Exact algebraic identity $\overline{R}(\theta)^2 = \overline{r}(\theta)^2 + z^2$. -/
theorem RBarPolar_sq {s : ℝ} (hs : 0 < s) (z : ℝ) {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    RBarPolar s z θ ^ 2 = rBarPolar s θ ^ 2 + z ^ 2 := by
  have hS := slantHeightS_pos hs z
  have hα0 := alphaParam_nonneg s z
  have hα1 := alphaParam_lt_one hs z
  rw [RBarPolar_def, rBarPolar_def, div_pow, mul_pow, div_pow, slantHeightS_sq,
    deltaFactor_sq hα0 hα1 θ, alphaParam_sq, slantHeightS_sq]
  have hsq : s ^ 2 + z ^ 2 ≠ 0 := by positivity
  have htrig := Real.sin_sq_add_cos_sq θ
  field_simp [hcos, hsq]
  linear_combination -z ^ 2 * htrig

/-- Exact distance evaluation $\overline{R}(\theta) = R(\overline{r}(\theta), z)$ for
$\theta \in (-\pi/2, \pi/2)$ and $0 < s$. -/
theorem RBarPolar_eq_RDist {s : ℝ} (hs : 0 < s) (z : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    RBarPolar s z θ = RDist (rBarPolar s θ) z := by
  have hcos := Real.cos_pos_of_mem_Ioo hθ
  have hnn : 0 ≤ RBarPolar s z θ := by
    rw [RBarPolar_def]
    exact div_nonneg (mul_nonneg (slantHeightS_nonneg s z)
      (deltaFactor_pos (alphaParam_nonneg s z) (alphaParam_lt_one hs z) θ).le) hcos.le
  rw [RDist_def, ← RBarPolar_sq hs z hcos.ne', Real.sqrt_sq hnn]

/-- Exact radical difference $\overline{R}(\theta) - |z| = S(\Delta / \cos\theta - \alpha)$. -/
theorem RBarPolar_sub_abs_eq {s : ℝ} (hs : 0 < s) (z θ : ℝ) :
    RBarPolar s z θ - |z| =
      slantHeightS s z * (secDeltaRatio (alphaParam s z) θ - alphaParam s z) := by
  have hS := (slantHeightS_pos hs z).ne'
  rw [RBarPolar_def, secDeltaRatio_def, alphaParam_def]
  field_simp [hS]

/-! ### 2. Reference triangle trigonometric identities and coordinate-shift check -/

/-- `refTriPhi r₁ r₂ Θ` lies strictly in `(-π / 2, π / 2)`. -/
theorem refTriPhi_mem_Ioo (r₁ r₂ Θ : ℝ) : refTriPhi r₁ r₂ Θ ∈ Ioo (-(π / 2)) (π / 2) :=
  ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

private lemma oppSideSq_pos {r₁ r₂ Θ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hΘ0 : 0 < Θ)
    (hΘπ : Θ < π) : 0 < r₁ ^ 2 - 2 * r₁ * r₂ * Real.cos Θ + r₂ ^ 2 := by
  have hsin := Real.sin_pos_of_mem_Ioo ⟨hΘ0, hΘπ⟩
  have hcos_ne : Real.cos Θ ≠ 1 := fun h1 ↦ by nlinarith [Real.sin_sq_add_cos_sq Θ]
  have hcos : Real.cos Θ < 1 := lt_of_le_of_ne (Real.cos_le_one Θ) hcos_ne
  have h1 : 0 < (r₁ - r₂) ^ 2 + 2 * r₁ * r₂ * (1 - Real.cos Θ) := by positivity
  linarith

private lemma cos_refTriPhi_eq {r₁ r₂ Θ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hΘ0 : 0 < Θ)
    (hΘπ : Θ < π) :
    Real.cos (refTriPhi r₁ r₂ Θ) =
      r₂ * Real.sin Θ / Real.sqrt (r₁ ^ 2 - 2 * r₁ * r₂ * Real.cos Θ + r₂ ^ 2) := by
  have hsin : 0 < Real.sin Θ := Real.sin_pos_of_mem_Ioo ⟨hΘ0, hΘπ⟩
  have hd_pos : 0 < Real.sqrt (r₁ ^ 2 - 2 * r₁ * r₂ * Real.cos Θ + r₂ ^ 2) :=
    Real.sqrt_pos.mpr (oppSideSq_pos hr₁ hr₂ hΘ0 hΘπ)
  have hd_sq : Real.sqrt (r₁ ^ 2 - 2 * r₁ * r₂ * Real.cos Θ + r₂ ^ 2) ^ 2 =
      r₁ ^ 2 - 2 * r₁ * r₂ * Real.cos Θ + r₂ ^ 2 :=
    Real.sq_sqrt (oppSideSq_pos hr₁ hr₂ hΘ0 hΘπ).le
  rw [refTriPhi_def, Real.cos_arctan]
  have hsq_eq : 1 + ((r₁ - r₂ * Real.cos Θ) / (r₂ * Real.sin Θ)) ^ 2 =
      (Real.sqrt (r₁ ^ 2 - 2 * r₁ * r₂ * Real.cos Θ + r₂ ^ 2) / (r₂ * Real.sin Θ)) ^ 2 := by
    rw [div_pow, div_pow, hd_sq]
    have htrig := Real.sin_sq_add_cos_sq Θ
    field_simp [hr₂.ne', hsin.ne']
    linear_combination r₂ ^ 2 * htrig
  rw [hsq_eq, Real.sqrt_sq (div_nonneg hd_pos.le (mul_nonneg hr₂.le hsin.le)), one_div_div]

private lemma sin_refTriPhi_eq {r₁ r₂ Θ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hΘ0 : 0 < Θ)
    (hΘπ : Θ < π) :
    Real.sin (refTriPhi r₁ r₂ Θ) =
      (r₁ - r₂ * Real.cos Θ) / Real.sqrt (r₁ ^ 2 - 2 * r₁ * r₂ * Real.cos Θ + r₂ ^ 2) := by
  have hsin : 0 < Real.sin Θ := Real.sin_pos_of_mem_Ioo ⟨hΘ0, hΘπ⟩
  have hd_pos : 0 < Real.sqrt (r₁ ^ 2 - 2 * r₁ * r₂ * Real.cos Θ + r₂ ^ 2) :=
    Real.sqrt_pos.mpr (oppSideSq_pos hr₁ hr₂ hΘ0 hΘπ)
  rw [refTriPhi_def, Real.sin_arctan]
  have hcos_eq := cos_refTriPhi_eq hr₁ hr₂ hΘ0 hΘπ
  rw [refTriPhi_def, Real.cos_arctan] at hcos_eq
  have hinv : (Real.sqrt (1 + ((r₁ - r₂ * Real.cos Θ) / (r₂ * Real.sin Θ)) ^ 2))⁻¹ =
      r₂ * Real.sin Θ / Real.sqrt (r₁ ^ 2 - 2 * r₁ * r₂ * Real.cos Θ + r₂ ^ 2) := by
    simpa [one_div] using hcos_eq
  rw [div_eq_mul_inv, hinv]
  field_simp [hr₂.ne', hsin.ne', hd_pos.ne']

private lemma cos_sub_refTriPhi_eq {r₁ r₂ Θ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hΘ0 : 0 < Θ)
    (hΘπ : Θ < π) :
    Real.cos (Θ - refTriPhi r₁ r₂ Θ) =
      r₁ * Real.sin Θ / Real.sqrt (r₁ ^ 2 - 2 * r₁ * r₂ * Real.cos Θ + r₂ ^ 2) := by
  have hd_pos : 0 < Real.sqrt (r₁ ^ 2 - 2 * r₁ * r₂ * Real.cos Θ + r₂ ^ 2) :=
    Real.sqrt_pos.mpr (oppSideSq_pos hr₁ hr₂ hΘ0 hΘπ)
  rw [Real.cos_sub, cos_refTriPhi_eq hr₁ hr₂ hΘ0 hΘπ, sin_refTriPhi_eq hr₁ hr₂ hΘ0 hΘπ]
  field_simp [hd_pos.ne']; ring

/-- When $r_1, r_2 > 0$ and $\Theta \in (0, \pi)$, the upper angular limit $\Theta - \phi$ lies
strictly in $(-\pi/2, \pi/2)$. -/
theorem sub_refTriPhi_mem_Ioo {r₁ r₂ Θ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hΘ0 : 0 < Θ)
    (hΘπ : Θ < π) : Θ - refTriPhi r₁ r₂ Θ ∈ Ioo (-(π / 2)) (π / 2) := by
  have hφ := refTriPhi_mem_Ioo r₁ r₂ Θ
  have hsin : 0 < Real.sin Θ := Real.sin_pos_of_mem_Ioo ⟨hΘ0, hΘπ⟩
  have hd_pos : 0 < Real.sqrt (r₁ ^ 2 - 2 * r₁ * r₂ * Real.cos Θ + r₂ ^ 2) :=
    Real.sqrt_pos.mpr (oppSideSq_pos hr₁ hr₂ hΘ0 hΘπ)
  have hcos_pos : 0 < Real.cos (Θ - refTriPhi r₁ r₂ Θ) := by
    rw [cos_sub_refTriPhi_eq hr₁ hr₂ hΘ0 hΘπ]; positivity
  refine ⟨by linarith [hφ.2], ?_⟩
  by_contra hge
  push Not at hge
  have hle_pi : Θ - refTriPhi r₁ r₂ Θ ≤ π + π / 2 := by linarith [hφ.1]
  have hcos_le : Real.cos (Θ - refTriPhi r₁ r₂ Θ) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hge hle_pi
  linarith

/-- Strict positivity of the altitude distance $s = r_1 \cos\phi$ for $r_1 > 0$. -/
theorem refTriPerpDist_pos {r₁ : ℝ} (hr₁ : 0 < r₁) (r₂ Θ : ℝ) : 0 < refTriPerpDist r₁ r₂ Θ :=
  mul_pos hr₁ (Real.cos_pos_of_mem_Ioo (refTriPhi_mem_Ioo r₁ r₂ Θ))

/-- At the lower angular limit $\theta = -\phi$, the altitude-aligned polar boundary radius
$\overline{r}(-\phi) = s / \cos(-\phi)$ recovers the first side length $r_1$. -/
theorem rBarPolar_neg_phi (r₁ r₂ Θ : ℝ) :
    rBarPolar (refTriPerpDist r₁ r₂ Θ) (-refTriPhi r₁ r₂ Θ) = r₁ := by
  have hcos : Real.cos (refTriPhi r₁ r₂ Θ) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo (refTriPhi_mem_Ioo r₁ r₂ Θ)).ne'
  rw [rBarPolar_neg_right, rBarPolar_def, refTriPerpDist_def, mul_div_cancel_right₀ _ hcos]

/-- At the upper angular limit $\theta = \Theta - \phi$, the altitude-aligned polar boundary radius
$\overline{r}(\Theta - \phi) = s / \cos(\Theta - \phi)$ recovers the second side length $r_2$. -/
theorem rBarPolar_sub_phi {r₁ r₂ Θ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hΘ0 : 0 < Θ)
    (hΘπ : Θ < π) :
    rBarPolar (refTriPerpDist r₁ r₂ Θ) (Θ - refTriPhi r₁ r₂ Θ) = r₂ := by
  have hsin : 0 < Real.sin Θ := Real.sin_pos_of_mem_Ioo ⟨hΘ0, hΘπ⟩
  have hd_pos : 0 < Real.sqrt (r₁ ^ 2 - 2 * r₁ * r₂ * Real.cos Θ + r₂ ^ 2) :=
    Real.sqrt_pos.mpr (oppSideSq_pos hr₁ hr₂ hΘ0 hΘπ)
  rw [rBarPolar_def, refTriPerpDist_def, cos_refTriPhi_eq hr₁ hr₂ hΘ0 hΘπ,
    cos_sub_refTriPhi_eq hr₁ hr₂ hΘ0 hΘπ]
  field_simp [hr₁.ne', hsin.ne', hd_pos.ne']
  have hfac : r₁ * (r₁ - r₂ * 2 * Real.cos Θ) + r₂ ^ 2 =
      r₁ ^ 2 - 2 * r₁ * r₂ * Real.cos Θ + r₂ ^ 2 := by ring
  rw [hfac, div_self hd_pos.ne']

/-- Coordinate-shift check on an equilateral reference triangle
$(r_1, r_2, \Theta) = (1, 1, \pi/3)$: evaluating the unshifted Figure 7 / line 505 expression
`paperLine505RBarPolar` at the shifted lower integration limit $\theta = -\phi = -\pi/6$ of
Eqs. (8a)–(8c) gives $\sqrt{3} \neq 1 = r_1$, whereas the altitude-aligned `rBarPolar` gives
$1$. -/
theorem erratum_line505_rBarPolar_counterexample :
    let r₁ : ℝ := 1
    let r₂ : ℝ := 1
    let Θ : ℝ := π / 3
    let φ := refTriPhi r₁ r₂ Θ
    let s := refTriPerpDist r₁ r₂ Θ
    paperLine505RBarPolar s φ (-φ) = Real.sqrt 3 ∧
      paperLine505RBarPolar s φ (-φ) ≠ r₁ ∧
      rBarPolar s (-φ) = r₁ := by
  intro r₁ r₂ Θ φ s
  have hφ : φ = π / 6 := by
    dsimp only [φ, r₁, r₂, Θ]; rw [refTriPhi_def]
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    have harg : (1 - 1 * (1 / 2)) / (1 * (Real.sqrt 3 / 2)) = Real.sqrt 3 / 3 := by
      rw [div_eq_div_iff (by positivity) three_ne_zero]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt zero_le_three
      linear_combination -(1 / 2 : ℝ) * h3
    have htan : Real.tan (π / 6) = Real.sqrt 3 / 3 := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_six, Real.cos_pi_div_six,
        div_eq_div_iff (by positivity) three_ne_zero]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt zero_le_three
      linear_combination -(1 / 2 : ℝ) * h3
    rw [harg, ← htan, Real.arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])]
  have hs : s = Real.sqrt 3 / 2 := by
    dsimp only [s]; rw [refTriPerpDist_def]
    rw [← show φ = refTriPhi r₁ r₂ Θ from rfl, hφ, Real.cos_pi_div_six]; dsimp only [r₁]; ring
  have hcos_neg : Real.cos (-(π / 6) - π / 6) = 1 / 2 := by
    rw [show -(π / 6) - π / 6 = -(π / 3) by ring, Real.cos_neg, Real.cos_pi_div_three]
  have hlit : paperLine505RBarPolar s φ (-φ) = Real.sqrt 3 := by
    rw [paperLine505RBarPolar_def, hs, hφ, hcos_neg]; ring
  refine ⟨hlit, ?_, rBarPolar_neg_phi r₁ r₂ Θ⟩
  rw [hlit]
  intro heq
  have hsq : Real.sqrt 3 ^ 2 = (1 : ℝ) ^ 2 := by rw [heq]
  rw [Real.sq_sqrt zero_le_three] at hsq
  norm_num at hsq

/-! ### 3. 2D origin-anchored subtriangle polar Fubini bridge -/

/-- Outward unit normal vector $u_\perp$ from the origin to the opposite edge $P_1 P_2$ of a
positively oriented origin-anchored triangle $(0, P_1, P_2)$. -/
def altPerpUnit (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ‖P₂ - P₁‖⁻¹ • !₂[P₂ 1 - P₁ 1, -(P₂ 0 - P₁ 0)]

/-- Unit tangent vector $v_\perp$ along the opposite edge $P_1 \to P_2$. -/
def altTangentUnit (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ‖P₂ - P₁‖⁻¹ • (P₂ - P₁)

lemma altPerpUnit_def (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    altPerpUnit P₁ P₂ = ‖P₂ - P₁‖⁻¹ • !₂[P₂ 1 - P₁ 1, -(P₂ 0 - P₁ 0)] := by rfl

lemma altTangentUnit_def (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    altTangentUnit P₁ P₂ = ‖P₂ - P₁‖⁻¹ • (P₂ - P₁) := by rfl

private lemma norm_altPerpVec (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖(!₂[P₂ 1 - P₁ 1, -(P₂ 0 - P₁ 0)] : EuclideanSpace ℝ (Fin 2))‖ = ‖P₂ - P₁‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
  ring

lemma inner_altPerpUnit_self {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} (hne : P₂ - P₁ ≠ 0) :
    ⟪altPerpUnit P₁ P₂, altPerpUnit P₁ P₂⟫ = 1 := by
  have hn : ‖P₂ - P₁‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  rw [altPerpUnit, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_altPerpVec]
  field_simp [hn]

lemma inner_altTangentUnit_self {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} (hne : P₂ - P₁ ≠ 0) :
    ⟪altTangentUnit P₁ P₂, altTangentUnit P₁ P₂⟫ = 1 := by
  have hn : ‖P₂ - P₁‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  rw [altTangentUnit, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hn]

lemma inner_altPerpUnit_altTangentUnit (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    ⟪altPerpUnit P₁ P₂, altTangentUnit P₁ P₂⟫ = 0 := by
  rw [altPerpUnit, altTangentUnit, real_inner_smul_left, real_inner_smul_right,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply, RCLike.inner_apply,
    conj_trivial]
  ring

/-- Polar basis map `(r, θ) ↦ (r cos θ) • u⊥ + (r sin θ) • v⊥` in `ℝ²`. -/
def polarBasisMap (u v : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (p.1 * Real.cos p.2) • u + (p.1 * Real.sin p.2) • v

lemma polarBasisMap_def (u v : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) :
    polarBasisMap u v p = (p.1 * Real.cos p.2) • u + (p.1 * Real.sin p.2) • v := by rfl

lemma norm_polarBasisMap {u v : EuclideanSpace ℝ (Fin 2)} (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1)
    (huv : ⟪u, v⟫ = 0) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖polarBasisMap u v (r, θ)‖ = r := by
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  have hsq : ‖polarBasisMap u v (r, θ)‖ ^ 2 = r ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, polarBasisMap, inner_add_left, inner_add_right,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, hu, hv, huv, hvu]
    have htrig := Real.sin_sq_add_cos_sq θ
    linear_combination r ^ 2 * htrig
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hr]

private lemma areaForm_polarBasisMap {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} (hne : P₂ - P₁ ≠ 0)
    (r θ : ℝ) :
    stdPlaneOrientation.areaForm (altPerpUnit P₁ P₂)
        (polarBasisMap (altPerpUnit P₁ P₂) (altTangentUnit P₁ P₂) (r, θ)) = r * Real.sin θ ∧
      stdPlaneOrientation.areaForm
        (polarBasisMap (altPerpUnit P₁ P₂) (altTangentUnit P₁ P₂) (r, θ))
        (altTangentUnit P₁ P₂) = r * Real.cos θ := by
  have hn : ‖P₂ - P₁‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hnorm_sq : (P₂ 0 - P₁ 0) ^ 2 + (P₂ 1 - P₁ 1) ^ 2 = ‖P₂ - P₁‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  constructor
  · simp only [polarBasisMap, altPerpUnit, altTangentUnit, stdPlaneOrientation_areaForm_apply,
      PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply,
      smul_eq_mul]
    field_simp [hn]
    linear_combination (r * Real.sin θ) * hnorm_sq
  · simp only [polarBasisMap, altPerpUnit, altTangentUnit, stdPlaneOrientation_areaForm_apply,
      PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply,
      smul_eq_mul]
    field_simp [hn]
    linear_combination (r * Real.cos θ) * hnorm_sq

private lemma areaForm_altPerpUnit_altTangentUnit {P₁ P₂ : EuclideanSpace ℝ (Fin 2)}
    (hne : P₂ - P₁ ≠ 0) :
    stdPlaneOrientation.areaForm (altPerpUnit P₁ P₂) (altTangentUnit P₁ P₂) = 1 := by
  have h := (areaForm_polarBasisMap hne 1 (π / 2)).1
  simpa [polarBasisMap] using h

private lemma areaForm_pos_polar_bounds {P₁ P₂ : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < stdPlaneOrientation.areaForm P₁ P₂) :
    P₂ - P₁ ≠ 0 ∧ 0 < ‖P₁‖ ∧ 0 < ‖P₂‖ ∧ |⟪P₁, P₂⟫ / (‖P₁‖ * ‖P₂‖)| < 1 := by
  have hne : P₂ - P₁ ≠ 0 := by
    intro h0; have : P₂ = P₁ := sub_eq_zero.mp h0; subst this; simp at hpos
  have hr₁ : 0 < ‖P₁‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hpos
  have hr₂ : 0 < ‖P₂‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hpos
  have hcs : |⟪P₁, P₂⟫ / (‖P₁‖ * ‖P₂‖)| < 1 := by
    rw [abs_div, abs_of_pos (mul_pos hr₁ hr₂), div_lt_one (mul_pos hr₁ hr₂)]
    have hsq : ⟪P₁, P₂⟫ ^ 2 < (‖P₁‖ * ‖P₂‖) ^ 2 := by
      rw [stdPlaneOrientation_areaForm_apply] at hpos
      rw [mul_pow, PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      nlinarith [sq_pos_of_pos hpos, mul_pos hr₁ hr₂]
    nlinarith [abs_nonneg ⟪P₁, P₂⟫, sq_abs ⟪P₁, P₂⟫, mul_pos hr₁ hr₂]
  exact ⟨hne, hr₁, hr₂, hcs⟩

private lemma P₁_eq_polarBasisMap {P₁ P₂ : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < stdPlaneOrientation.areaForm P₁ P₂) :
    let r₁ := ‖P₁‖
    let r₂ := ‖P₂‖
    let Θ := Real.arccos (⟪P₁, P₂⟫ / (r₁ * r₂))
    let φ := refTriPhi r₁ r₂ Θ
    P₁ = polarBasisMap (altPerpUnit P₁ P₂) (altTangentUnit P₁ P₂) (r₁, -φ) := by
  intro r₁ r₂ Θ φ
  obtain ⟨hne, (hr₁ : 0 < r₁), (hr₂ : 0 < r₂), hcs⟩ := areaForm_pos_polar_bounds hpos
  have hn_pos : 0 < ‖P₂ - P₁‖ := norm_pos_iff.mpr hne
  have hΘ0 : 0 < Θ := Real.arccos_pos.mpr (abs_lt.mp hcs).2
  have hΘπ : Θ < π := Real.arccos_lt_pi.mpr (abs_lt.mp hcs).1
  have hcosΘ : Real.cos Θ = ⟪P₁, P₂⟫ / (r₁ * r₂) :=
    Real.cos_arccos (abs_le.mp hcs.le).1 (abs_le.mp hcs.le).2
  have hsinΘ_pos : 0 < Real.sin Θ := Real.sin_pos_of_mem_Ioo ⟨hΘ0, hΘπ⟩
  have hsinΘ_sq : Real.sin Θ ^ 2 = (stdPlaneOrientation.areaForm P₁ P₂ / (r₁ * r₂)) ^ 2 := by
    have hid : ⟪P₁, P₂⟫ ^ 2 + stdPlaneOrientation.areaForm P₁ P₂ ^ 2 = (r₁ * r₂) ^ 2 := by
      dsimp only [r₁, r₂]
      rw [mul_pow, real_inner_fin2_eq, stdPlaneOrientation_areaForm_apply,
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      ring
    rw [Real.sin_sq, hcosΘ, div_pow, div_pow]
    have hden : (r₁ * r₂) ^ 2 ≠ 0 := by positivity
    field_simp [hden]; linarith
  have hsinΘ : Real.sin Θ = stdPlaneOrientation.areaForm P₁ P₂ / (r₁ * r₂) := by
    have hnn : 0 ≤ stdPlaneOrientation.areaForm P₁ P₂ / (r₁ * r₂) :=
      div_nonneg hpos.le (mul_nonneg hr₁.le hr₂.le)
    rw [← Real.sqrt_sq hsinΘ_pos.le, hsinΘ_sq, Real.sqrt_sq hnn]
  have hd_sq : r₁ ^ 2 - 2 * r₁ * r₂ * Real.cos Θ + r₂ ^ 2 = ‖P₂ - P₁‖ ^ 2 := by
    rw [hcosΘ]
    have h1 : r₁ ^ 2 - 2 * r₁ * r₂ * (⟪P₁, P₂⟫ / (r₁ * r₂)) + r₂ ^ 2 =
        r₁ ^ 2 - 2 * ⟪P₁, P₂⟫ + r₂ ^ 2 := by
      field_simp [hr₁.ne', hr₂.ne']
    rw [h1]
    dsimp only [r₁, r₂]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, real_inner_fin2_eq,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [PiLp.sub_apply]; ring
  have hd_eq : Real.sqrt (r₁ ^ 2 - 2 * r₁ * r₂ * Real.cos Θ + r₂ ^ 2) = ‖P₂ - P₁‖ := by
    rw [hd_sq, Real.sqrt_sq (norm_nonneg _)]
  have hcosφ : Real.cos φ = stdPlaneOrientation.areaForm P₁ P₂ / (r₁ * ‖P₂ - P₁‖) := by
    dsimp only [φ]
    rw [cos_refTriPhi_eq hr₁ hr₂ hΘ0 hΘπ, hd_eq, hsinΘ]
    field_simp [hr₁.ne', hr₂.ne', hn_pos.ne']
  have hsinφ : Real.sin φ = (r₁ ^ 2 - ⟪P₁, P₂⟫) / (r₁ * ‖P₂ - P₁‖) := by
    dsimp only [φ]
    rw [sin_refTriPhi_eq hr₁ hr₂ hΘ0 hΘπ, hd_eq, hcosΘ]
    field_simp [hr₁.ne', hr₂.ne', hn_pos.ne']
  have hnorm_sq : (P₂ 0 - P₁ 0) ^ 2 + (P₂ 1 - P₁ 1) ^ 2 = ‖P₂ - P₁‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  have hr₁_sq : r₁ ^ 2 = P₁ 0 ^ 2 + P₁ 1 ^ 2 := by
    dsimp only [r₁]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  ext i
  simp only [polarBasisMap, Real.cos_neg, Real.sin_neg, hcosφ, hsinφ, hr₁_sq, altPerpUnit,
    altTangentUnit, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    stdPlaneOrientation_areaForm_apply, real_inner_fin2_eq]
  fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hr₁.ne', hn_pos.ne']
      rw [← hnorm_sq]; ring
where
  real_inner_fin2_eq (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma P₂_eq_polarBasisMap {P₁ P₂ : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < stdPlaneOrientation.areaForm P₁ P₂) :
    let r₁ := ‖P₁‖
    let r₂ := ‖P₂‖
    let Θ := Real.arccos (⟪P₁, P₂⟫ / (r₁ * r₂))
    let φ := refTriPhi r₁ r₂ Θ
    P₂ = polarBasisMap (altPerpUnit P₁ P₂) (altTangentUnit P₁ P₂) (r₂, Θ - φ) := by
  intro r₁ r₂ Θ φ
  obtain ⟨hne, (hr₁ : 0 < r₁), (hr₂ : 0 < r₂), hcs⟩ := areaForm_pos_polar_bounds hpos
  have hn_pos : 0 < ‖P₂ - P₁‖ := norm_pos_iff.mpr hne
  have hΘ0 : 0 < Θ := Real.arccos_pos.mpr (abs_lt.mp hcs).2
  have hΘπ : Θ < π := Real.arccos_lt_pi.mpr (abs_lt.mp hcs).1
  have hcosΘ : Real.cos Θ = ⟪P₁, P₂⟫ / (r₁ * r₂) :=
    Real.cos_arccos (abs_le.mp hcs.le).1 (abs_le.mp hcs.le).2
  have hsinΘ_sq : Real.sin Θ ^ 2 = (stdPlaneOrientation.areaForm P₁ P₂ / (r₁ * r₂)) ^ 2 := by
    have hid : ⟪P₁, P₂⟫ ^ 2 + stdPlaneOrientation.areaForm P₁ P₂ ^ 2 = (r₁ * r₂) ^ 2 := by
      dsimp only [r₁, r₂]
      rw [mul_pow, PiLp.inner_apply, Fin.sum_univ_two, stdPlaneOrientation_areaForm_apply,
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [Real.sin_sq, hcosΘ, div_pow, div_pow]
    have hden : (r₁ * r₂) ^ 2 ≠ 0 := by positivity
    field_simp [hden]; linarith
  have hsinΘ : Real.sin Θ = stdPlaneOrientation.areaForm P₁ P₂ / (r₁ * r₂) := by
    have hnn : 0 ≤ stdPlaneOrientation.areaForm P₁ P₂ / (r₁ * r₂) :=
      div_nonneg hpos.le (mul_nonneg hr₁.le hr₂.le)
    rw [← Real.sqrt_sq (Real.sin_pos_of_mem_Ioo ⟨hΘ0, hΘπ⟩).le, hsinΘ_sq, Real.sqrt_sq hnn]
  have hd_sq : r₁ ^ 2 - 2 * r₁ * r₂ * Real.cos Θ + r₂ ^ 2 = ‖P₂ - P₁‖ ^ 2 := by
    rw [hcosΘ]
    have h1 : r₁ ^ 2 - 2 * r₁ * r₂ * (⟪P₁, P₂⟫ / (r₁ * r₂)) + r₂ ^ 2 =
        r₁ ^ 2 - 2 * ⟪P₁, P₂⟫ + r₂ ^ 2 := by
      field_simp [hr₁.ne', hr₂.ne']
    rw [h1]
    dsimp only [r₁, r₂]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]; ring
  have hd_eq : Real.sqrt (r₁ ^ 2 - 2 * r₁ * r₂ * Real.cos Θ + r₂ ^ 2) = ‖P₂ - P₁‖ := by
    rw [hd_sq, Real.sqrt_sq (norm_nonneg _)]
  have hcos_sub : Real.cos (Θ - φ) = stdPlaneOrientation.areaForm P₁ P₂ / (r₂ * ‖P₂ - P₁‖) := by
    dsimp only [φ]
    rw [cos_sub_refTriPhi_eq hr₁ hr₂ hΘ0 hΘπ, hd_eq, hsinΘ]
    field_simp [hr₁.ne', hr₂.ne', hn_pos.ne']
  have hsin_sub : Real.sin (Θ - φ) = (r₂ ^ 2 - ⟪P₁, P₂⟫) / (r₂ * ‖P₂ - P₁‖) := by
    dsimp only [φ]
    rw [Real.sin_sub, sin_refTriPhi_eq hr₁ hr₂ hΘ0 hΘπ, cos_refTriPhi_eq hr₁ hr₂ hΘ0 hΘπ,
      hd_eq, hcosΘ, hsinΘ]
    have hid : ⟪P₁, P₂⟫ ^ 2 + stdPlaneOrientation.areaForm P₁ P₂ ^ 2 = (r₁ * r₂) ^ 2 := by
      dsimp only [r₁, r₂]
      rw [mul_pow, PiLp.inner_apply, Fin.sum_univ_two, stdPlaneOrientation_areaForm_apply,
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]; ring
    field_simp [hr₁.ne', hr₂.ne', hn_pos.ne']
    linear_combination hid
  have hnorm_sq : (P₂ 0 - P₁ 0) ^ 2 + (P₂ 1 - P₁ 1) ^ 2 = ‖P₂ - P₁‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  have hr₂_sq : r₂ ^ 2 = P₂ 0 ^ 2 + P₂ 1 ^ 2 := by
    dsimp only [r₂]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  ext i
  simp only [polarBasisMap, hcos_sub, hsin_sub, hr₂_sq, altPerpUnit, altTangentUnit, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    stdPlaneOrientation_areaForm_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    conj_trivial]
  fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hr₂.ne', hn_pos.ne']
      rw [← hnorm_sq]; ring

private lemma mem_convexHull_origin_iff_polar {P₁ P₂ : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < stdPlaneOrientation.areaForm P₁ P₂) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioo (-π) π) :
    let r₁ := ‖P₁‖
    let r₂ := ‖P₂‖
    let Θ := Real.arccos (⟪P₁, P₂⟫ / (r₁ * r₂))
    let φ := refTriPhi r₁ r₂ Θ
    let s := refTriPerpDist r₁ r₂ Θ
    polarBasisMap (altPerpUnit P₁ P₂) (altTangentUnit P₁ P₂) (r, θ) ∈
        convexHull ℝ (Set.range ![0, P₁, P₂]) ↔
      θ ∈ Icc (-φ) (Θ - φ) ∧ r ∈ Icc 0 (rBarPolar s θ) := by
  intro r₁ r₂ Θ φ s
  obtain ⟨hne, hr₁, hr₂, hcs⟩ := areaForm_pos_polar_bounds hpos
  have hΘ0 : 0 < Θ := Real.arccos_pos.mpr (abs_lt.mp hcs).2
  have hΘπ : Θ < π := Real.arccos_lt_pi.mpr (abs_lt.mp hcs).1
  have hφ_Ioo : φ ∈ Ioo (-(π / 2)) (π / 2) := refTriPhi_mem_Ioo r₁ r₂ Θ
  have hΘφ_Ioo : Θ - φ ∈ Ioo (-(π / 2)) (π / 2) := sub_refTriPhi_mem_Ioo hr₁ hr₂ hΘ0 hΘπ
  have hs_pos : 0 < s := refTriPerpDist_pos hr₁ r₂ Θ
  set u := altPerpUnit P₁ P₂
  set v := altTangentUnit P₁ P₂
  set y := polarBasisMap u v (r, θ)
  have hP₁ : P₁ = polarBasisMap u v (r₁, -φ) := P₁_eq_polarBasisMap hpos
  have hP₂ : P₂ = polarBasisMap u v (r₂, Θ - φ) := P₂_eq_polarBasisMap hpos
  have hs_eq : s = r₁ * Real.cos (-φ) := by rw [Real.cos_neg]; rfl
  have hs_eq₂ : s = r₂ * Real.cos (Θ - φ) := by
    have hrb := rBarPolar_sub_phi hr₁ hr₂ hΘ0 hΘπ
    rw [rBarPolar_def] at hrb
    exact (div_eq_iff (Real.cos_pos_of_mem_Ioo hΘφ_Ioo).ne').mp hrb
  have harea_uv : u 0 * v 1 - u 1 * v 0 = 1 := by
    simpa [u, v, stdPlaneOrientation_areaForm_apply] using areaForm_altPerpUnit_altTangentUnit hne
  have hdet1 : stdPlaneOrientation.areaForm P₁ y = r₁ * r * Real.sin (θ + φ) := by
    rw [hP₁]
    simp only [y, polarBasisMap, stdPlaneOrientation_areaForm_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Real.sin_add, Real.cos_neg, Real.sin_neg]
    linear_combination (r₁ * r * (Real.sin θ * Real.cos φ + Real.cos θ * Real.sin φ)) * harea_uv
  have hdet2 : stdPlaneOrientation.areaForm y P₂ = r₂ * r * Real.sin (Θ - φ - θ) := by
    rw [hP₂]
    rw [Real.sin_sub (Θ - φ) θ]
    simp only [y, polarBasisMap, stdPlaneOrientation_areaForm_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    linear_combination (r₂ * r * (Real.sin (Θ - φ) * Real.cos θ - Real.cos (Θ - φ) * Real.sin θ)) *
      harea_uv
  have hdet_edge : stdPlaneOrientation.areaForm (P₁ - y) (P₂ - y) =
      stdPlaneOrientation.areaForm P₁ P₂ - stdPlaneOrientation.areaForm P₁ y -
        stdPlaneOrientation.areaForm y P₂ := by
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
  have hdet_edge_val : stdPlaneOrientation.areaForm (P₁ - y) (P₂ - y) =
      stdPlaneOrientation.areaForm P₁ P₂ * (1 - r * Real.cos θ / s) := by
    rw [hdet_edge, hdet1, hdet2, Real.sin_add, Real.sin_sub]
    have harea : stdPlaneOrientation.areaForm P₁ P₂ =
        s * (r₁ * Real.sin φ + r₂ * Real.sin (Θ - φ)) := by
      have hid : stdPlaneOrientation.areaForm P₁ P₂ =
          stdPlaneOrientation.areaForm (polarBasisMap u v (r₁, -φ))
            (polarBasisMap u v (r₂, Θ - φ)) := by rw [← hP₁, ← hP₂]
      rw [hid]
      simp only [polarBasisMap, stdPlaneOrientation_areaForm_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, Real.cos_neg, Real.sin_neg]
      have h1 : r₁ * Real.cos φ = s := rfl
      have h2 : r₂ * Real.cos (Θ - φ) = s := hs_eq₂.symm
      linear_combination
        (r₁ * r₂ * (Real.cos φ * Real.sin (Θ - φ) + Real.sin φ * Real.cos (Θ - φ))) * harea_uv +
        (r₂ * Real.sin (Θ - φ)) * h1 + (r₁ * Real.sin φ) * h2
    rw [harea]
    field_simp [hs_pos.ne']
    have h12 : r₁ * Real.cos φ = r₂ * Real.cos (Θ - φ) :=
      (rfl : r₁ * Real.cos φ = s).trans hs_eq₂
    calc s * (r₁ * Real.sin φ + r₂ * Real.sin (Θ - φ)) -
            r₁ * r * (Real.sin θ * Real.cos φ + Real.sin φ * Real.cos θ) -
            r₂ * r * (Real.sin (Θ - φ) * Real.cos θ - Real.sin θ * Real.cos (Θ - φ))
        = (r₁ * Real.sin φ + r₂ * Real.sin (Θ - φ)) * (s - r * Real.cos θ) -
            r * Real.sin θ * (r₁ * Real.cos φ - r₂ * Real.cos (Θ - φ)) := by ring
      _ = (r₁ * Real.sin φ + r₂ * Real.sin (Θ - φ)) * (s - r * Real.cos θ) := by
          rw [h12, sub_self, mul_zero, sub_zero]
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨S, w, hw0, hw1, hwy⟩
    have hind : AffineIndependent ℝ ![0, P₁, P₂] :=
      (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent 0 P₁ P₂).mp
        (by simpa using hpos.ne')
    set d := stdPlaneOrientation.areaForm P₁ P₂
    let w' : Fin 3 → ℝ :=
      ![stdPlaneOrientation.areaForm (P₁ - y) (P₂ - y) / d,
        stdPlaneOrientation.areaForm y P₂ / d,
        stdPlaneOrientation.areaForm P₁ y / d]
    have hw'_sum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w' i = 1 := by
      simp only [Fin.sum_univ_three, w', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← add_div, ← add_div, div_eq_one_iff_eq hpos.ne', hdet_edge]
      ring
    have hwy' : Finset.univ.affineCombination ℝ ![0, P₁, P₂] w' = y := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw'_sum, Fin.sum_univ_three]
      ext j
      simp only [w', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_zero,
        zero_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hpos.ne']
      simp only [d, stdPlaneOrientation_areaForm_apply]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> ring
    have hind_eq := hind.indicator_eq_of_affineCombination_eq Finset.univ S w' w hw'_sum hw1
      (hwy'.trans hwy.symm)
    have hnn0 : 0 ≤ w' 0 := by
      have h := congrFun hind_eq 0
      simp only [Finset.coe_univ, Set.indicator_apply, Set.mem_univ, ↓reduceIte] at h
      rw [h]; split_ifs with h0 <;> [exact hw0 0 h0; exact le_rfl]
    have hnn1 : 0 ≤ w' 1 := by
      have h := congrFun hind_eq 1
      simp only [Finset.coe_univ, Set.indicator_apply, Set.mem_univ, ↓reduceIte] at h
      rw [h]; split_ifs with h1 <;> [exact hw0 1 h1; exact le_rfl]
    have hnn2 : 0 ≤ w' 2 := by
      have h := congrFun hind_eq 2
      simp only [Finset.coe_univ, Set.indicator_apply, Set.mem_univ, ↓reduceIte] at h
      rw [h]; split_ifs with h2 <;> [exact hw0 2 h2; exact le_rfl]
    have hsin1 : 0 ≤ Real.sin (θ + φ) := by
      have h2 := (div_nonneg_iff.mp hnn2).resolve_right (fun h ↦ not_le.mpr hpos h.2)
      rw [hdet1] at h2
      exact nonneg_of_mul_nonneg_right h2.1 (mul_pos hr₁ hr)
    have hsin2 : 0 ≤ Real.sin (Θ - φ - θ) := by
      have h1 := (div_nonneg_iff.mp hnn1).resolve_right (fun h ↦ not_le.mpr hpos h.2)
      rw [hdet2] at h1
      exact nonneg_of_mul_nonneg_right h1.1 (mul_pos hr₂ hr)
    have hθ_lo : -φ ≤ θ := by
      by_contra hlt; push Not at hlt
      by_cases hgt : -π < θ + φ
      · have hsin_neg : Real.sin (θ + φ) < 0 :=
          Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) hgt
        linarith
      · push Not at hgt
        have hsin2_neg : Real.sin (Θ - φ - θ) < 0 := by
          rw [← Real.sin_sub_two_pi]
          exact Real.sin_neg_of_neg_of_neg_pi_lt
            (by linarith [hθ.1, hΘφ_Ioo.2, pi_pos]) (by linarith [hΘ0])
        linarith
    have hθ_hi : θ ≤ Θ - φ := by
      by_contra hlt; push Not at hlt
      by_cases hgt : -π < Θ - φ - θ
      · have hsin_neg : Real.sin (Θ - φ - θ) < 0 :=
          Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) hgt
        linarith
      · push Not at hgt
        have hsin1_neg : Real.sin (θ + φ) < 0 := by
          rw [← Real.sin_sub_two_pi]
          exact Real.sin_neg_of_neg_of_neg_pi_lt
            (by linarith [hθ.2, hφ_Ioo.2, pi_pos]) (by linarith [hΘ0])
        linarith
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le (neg_lt_neg hφ_Ioo.2) hθ_lo,
        lt_of_le_of_lt hθ_hi hΘφ_Ioo.2⟩
    have hr_hi : r ≤ rBarPolar s θ := by
      have h0 := (div_nonneg_iff.mp hnn0).resolve_right (fun h ↦ not_le.mpr hpos h.2)
      rw [hdet_edge_val] at h0
      have h1 : 0 ≤ 1 - r * Real.cos θ / s := nonneg_of_mul_nonneg_right h0.1 hpos
      rw [rBarPolar_def, le_div_iff₀ hcos_pos]
      have := (div_le_one hs_pos).mp (sub_nonneg.mp h1)
      linarith
    exact ⟨⟨hθ_lo, hθ_hi⟩, ⟨hr.le, hr_hi⟩⟩
  · rintro ⟨⟨hθ_lo, hθ_hi⟩, ⟨_, hr_hi⟩⟩
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le (neg_lt_neg hφ_Ioo.2) hθ_lo,
        lt_of_le_of_lt hθ_hi hΘφ_Ioo.2⟩
    have hsin1 : 0 ≤ Real.sin (θ + φ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [hθ_hi, hΘφ_Ioo.2, hφ_Ioo.2])
    have hsin2 : 0 ≤ Real.sin (Θ - φ - θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [hθ_lo, hΘφ_Ioo.2, hφ_Ioo.2])
    set d := stdPlaneOrientation.areaForm P₁ P₂
    let w : Fin 3 → ℝ :=
      ![stdPlaneOrientation.areaForm (P₁ - y) (P₂ - y) / d,
        stdPlaneOrientation.areaForm y P₂ / d,
        stdPlaneOrientation.areaForm P₁ y / d]
    have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
      simp only [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← add_div, ← add_div, div_eq_one_iff_eq hpos.ne', hdet_edge]
      ring
    refine ⟨Finset.univ, w, fun i _ ↦ ?_, hw_sum, ?_⟩
    · fin_cases i
      · simp only [w]
        refine div_nonneg ?_ hpos.le
        rw [hdet_edge_val]
        refine mul_nonneg hpos.le (sub_nonneg.mpr ((div_le_one hs_pos).mpr ?_))
        rw [rBarPolar_def, le_div_iff₀ hcos_pos] at hr_hi
        exact hr_hi
      · simp only [w]
        refine div_nonneg ?_ hpos.le
        rw [hdet2]; positivity
      · simp only [w]
        refine div_nonneg ?_ hpos.le
        rw [hdet1]; positivity
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three]
      ext j
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_zero,
        zero_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hpos.ne']
      simp only [d, stdPlaneOrientation_areaForm_apply]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> ring

private def orthonormalBasisOfUnitOrth {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1) (huv : ⟪u, v⟫ = 0) :
    OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  let hon : Orthonormal ℝ ![u, v] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, hu, hv, huv];
      (rw [real_inner_comm]; exact huv)
  OrthonormalBasis.mk hon <| by
    refine (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin, finrank_euclideanSpace_fin]

private def polarBasisMeasEquiv {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1) (huv : ⟪u, v⟫ = 0) :
    (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  let b := orthonormalBasisOfUnitOrth hu hv huv
  ((MeasurableEquiv.finTwoArrow).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))).trans
    b.repr.symm.toHomeomorph.toMeasurableEquiv

private lemma polarBasisMeasEquiv_apply {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1) (huv : ⟪u, v⟫ = 0) (q : ℝ × ℝ) :
    polarBasisMeasEquiv hu hv huv q = q.1 • u + q.2 • v := by
  let b := orthonormalBasisOfUnitOrth hu hv huv
  have hb0 : b 0 = u := by simp [b, orthonormalBasisOfUnitOrth]
  have hb1 : b 1 = v := by simp [b, orthonormalBasisOfUnitOrth]
  let z : EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.toLp 2 (Fin 2 → ℝ) ((MeasurableEquiv.finTwoArrow).symm q)
  have hval : polarBasisMeasEquiv hu hv huv q = b.repr.symm z := rfl
  rw [hval]
  have hrepr := b.sum_repr' (b.repr.symm z)
  rw [Fin.sum_univ_two, hb0, hb1] at hrepr
  have hc0 : ⟪u, b.repr.symm z⟫ = q.1 := by
    rw [← hb0, ← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]; rfl
  have hc1 : ⟪v, b.repr.symm z⟫ = q.2 := by
    rw [← hb1, ← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]; rfl
  rw [hc0, hc1] at hrepr
  exact hrepr.symm

private lemma measurePreserving_polarBasisMeasEquiv {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1) (huv : ⟪u, v⟫ = 0) :
    MeasurePreserving (polarBasisMeasEquiv hu hv huv) volume volume := by
  let b := orthonormalBasisOfUnitOrth hu hv huv
  have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm
  have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have h3 : MeasurePreserving b.repr.symm.toHomeomorph.toMeasurableEquiv volume volume :=
    b.repr.symm.measurePreserving
  exact (h1.trans h2).trans h3

/-- **2D subtriangle polar Fubini theorem**: for any positively oriented origin-anchored
triangle `(0, P₁, P₂)` in `ℝ²` and any continuous integrand `g`, the planar Lebesgue integral
over `convexHull ℝ (Set.range ![0, P₁, P₂])` equals the iterated polar integral over
`θ ∈ [-φ, Θ - φ]` and `r ∈ [0, rBarPolar s θ]`. -/
theorem integral_convexHull_originSubtriangle_eq_polar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} (hpos : 0 < stdPlaneOrientation.areaForm P₁ P₂)
    {g : EuclideanSpace ℝ (Fin 2) → E}
    (hg : ContinuousOn g (convexHull ℝ (Set.range ![0, P₁, P₂]))) :
    let r₁ := ‖P₁‖
    let r₂ := ‖P₂‖
    let Θ := Real.arccos (⟪P₁, P₂⟫ / (r₁ * r₂))
    let φ := refTriPhi r₁ r₂ Θ
    let s := refTriPerpDist r₁ r₂ Θ
    ∫ y in convexHull ℝ (Set.range ![0, P₁, P₂]), g y =
      ∫ θ in (-φ)..(Θ - φ), ∫ r in (0 : ℝ)..(rBarPolar s θ),
        r • g (polarBasisMap (altPerpUnit P₁ P₂) (altTangentUnit P₁ P₂) (r, θ)) := by
  intro r₁ r₂ Θ φ s
  obtain ⟨hne, hr₁, hr₂, hcs⟩ := areaForm_pos_polar_bounds hpos
  have hΘ0 : 0 < Θ := Real.arccos_pos.mpr (abs_lt.mp hcs).2
  have hΘπ : Θ < π := Real.arccos_lt_pi.mpr (abs_lt.mp hcs).1
  have hφ_Ioo := refTriPhi_mem_Ioo r₁ r₂ Θ
  have hΘφ_Ioo := sub_refTriPhi_mem_Ioo hr₁ hr₂ hΘ0 hΘπ
  have hs_pos : 0 < s := refTriPerpDist_pos hr₁ r₂ Θ
  have hlo_le_hi : -φ ≤ Θ - φ := by linarith
  set u := altPerpUnit P₁ P₂
  set v := altTangentUnit P₁ P₂
  have hu := inner_altPerpUnit_self hne
  have hv := inner_altTangentUnit_self hne
  have huv := inner_altPerpUnit_altTangentUnit P₁ P₂
  set e := polarBasisMeasEquiv hu hv huv
  have hemp := measurePreserving_polarBasisMeasEquiv hu hv huv
  set K : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (Set.range ![0, P₁, P₂])
  have hK_comp : IsCompact K := (Set.finite_range _).isCompact_convexHull ℝ
  have hint_K : IntegrableOn g K := hg.integrableOn_compact hK_comp
  have hint_ind : Integrable (K.indicator g) := hint_K.integrable_indicator hK_comp.measurableSet
  have hcomp_eq : ∀ p : ℝ × ℝ, e (polarCoord.symm p) = polarBasisMap u v p := fun p ↦ by
    rw [polarBasisMeasEquiv_apply, polarBasisMap]; rfl
  have hstep1 : ∫ y in K, g y =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, p.1 • K.indicator g (polarBasisMap u v p) := by
    rw [← integral_indicator hK_comp.measurableSet, ← hemp.integral_comp',
      ← integral_comp_polarCoord_symm, polarCoord_target]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ ↦ ?_
    exact congrArg (fun x ↦ p.1 • K.indicator g x) (hcomp_eq p)
  set D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ Icc (-φ) (Θ - φ) ∧ p.1 ∈ Icc 0 (rBarPolar s p.2)}
  have hD_meas : MeasurableSet D := by
    have hm1 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Icc (-φ) (Θ - φ)} :=
      measurable_snd measurableSet_Icc
    have hm2 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1} :=
      isClosed_le continuous_const continuous_fst |>.measurableSet
    have hm3 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ rBarPolar s p.2} := by
      have hmeas : Measurable (fun p : ℝ × ℝ ↦ rBarPolar s p.2) :=
        measurable_const.div (Real.measurable_cos.comp measurable_snd)
      exact measurableSet_le measurable_fst hmeas
    exact hm1.inter (hm2.inter hm3)
  have hEqOn : EqOn (fun p : ℝ × ℝ ↦ p.1 • K.indicator g (polarBasisMap u v p))
      (D.indicator fun p : ℝ × ℝ ↦ p.1 • g (polarBasisMap u v p))
      (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    dsimp only
    have hmem := mem_convexHull_origin_iff_polar hpos hr hθ
    by_cases h : θ ∈ Icc (-φ) (Θ - φ) ∧ r ∈ Icc 0 (rBarPolar s θ)
    · have hK_mem : polarBasisMap u v (r, θ) ∈ K := by
        dsimp only [K, u, v, r₁, r₂, Θ, φ, s] at hmem ⊢; exact hmem.mpr h
      have hD_mem : (r, θ) ∈ D := h
      rw [Set.indicator_of_mem hK_mem, Set.indicator_of_mem hD_mem]
    · have hK_nmem : polarBasisMap u v (r, θ) ∉ K := by
        dsimp only [K, u, v, r₁, r₂, Θ, φ, s] at hmem ⊢; exact fun hm ↦ h (hmem.mp hm)
      have hD_nmem : (r, θ) ∉ D := h
      rw [Set.indicator_of_notMem hK_nmem, Set.indicator_of_notMem hD_nmem, smul_zero]
  have hae : (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) ∩ D =ᵐ[volume] D := by
    have hsub : D ⊆ Ioi (0 : ℝ) ×ˢ Ioo (-π) π ∪ {p : ℝ × ℝ | p.1 = 0} := by
      rintro ⟨r, θ⟩ ⟨hθ_icc, hr_icc⟩
      rcases eq_or_lt_of_le hr_icc.1 with rfl | hr_pos
      · exact Or.inr rfl
      · refine Or.inl ⟨hr_pos, ?_, ?_⟩
        · linarith [hθ_icc.1, hφ_Ioo.2, Real.pi_pos]
        · linarith [hθ_icc.2, hΘφ_Ioo.2, Real.pi_pos]
    have hnull : volume {p : ℝ × ℝ | p.1 = 0} = 0 := by
      change volume (LinearMap.ker (LinearMap.fst ℝ ℝ ℝ) : Set (ℝ × ℝ)) = 0
      refine Measure.addHaar_submodule volume _ fun htop ↦ ?_
      have : (1, 0) ∈ LinearMap.ker (LinearMap.fst ℝ ℝ ℝ) := by rw [htop]; trivial
      simp at this
    refine ae_iff.mpr (measure_mono_null (fun p hp ↦ ?_) hnull)
    by_cases hpD : p ∈ D
    · rcases hsub hpD with h1 | h2
      · exact False.elim (hp ⟨fun h ↦ h.2, fun h ↦ ⟨h1, h⟩⟩)
      · exact h2
    · exact False.elim (hp ⟨fun h ↦ False.elim (hpD h.2), fun h ↦ False.elim (hpD h)⟩)
  have hstep2 :
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, p.1 • K.indicator g (polarBasisMap u v p) =
      ∫ p in D, p.1 • g (polarBasisMap u v p) := by
    rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hEqOn,
      setIntegral_indicator hD_meas, setIntegral_congr_set hae]
  have hint_D : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • g (polarBasisMap u v p)) D := by
    have hint_pull : Integrable (fun p : ℝ × ℝ ↦ p.1 • K.indicator g (polarBasisMap u v p))
        (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-π) π)) := by
      have h1 : Integrable (K.indicator g ∘ e) volume :=
        (hemp.integrable_comp_emb e.measurableEmbedding).mpr hint_ind
      have h2 := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
        (μ := volume) polarCoord.open_target.measurableSet
        (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
        polarCoord.symm.injOn (K.indicator g ∘ e)).mp
        (by simpa only [OpenPartialHomeomorph.symm_image_target_eq_source] using h1.integrableOn)
      refine h2.congr (ae_restrict_of_forall_mem polarCoord.open_target.measurableSet fun p hp ↦ ?_)
      dsimp only [Function.comp_def]
      rw [det_fderivPolarCoordSymm, abs_of_pos hp.1, hcomp_eq]
    have hint_D_ind : Integrable (D.indicator fun p : ℝ × ℝ ↦ p.1 • g (polarBasisMap u v p))
        (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-π) π)) :=
      hint_pull.congr (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioo) hEqOn)
    have hint_D_sub : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • g (polarBasisMap u v p))
        ((Ioi (0 : ℝ) ×ˢ Ioo (-π) π) ∩ D) := by
      change Integrable (fun p : ℝ × ℝ ↦ p.1 • g (polarBasisMap u v p))
        (volume.restrict ((Ioi (0 : ℝ) ×ˢ Ioo (-π) π) ∩ D))
      rw [inter_comm, ← Measure.restrict_restrict hD_meas]
      exact (integrable_indicator_iff hD_meas).mp hint_D_ind
    exact IntegrableOn.congr_set_ae hint_D_sub hae.symm
  have hcomm : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)) volume volume :=
    Measure.measurePreserving_swap
  set D' : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ Icc (-φ) (Θ - φ) ∧ q.2 ∈ Icc 0 (rBarPolar s q.1)}
  have hD'_eq : (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)) ⁻¹' D = D' := by
    ext ⟨θ, r⟩; simp [D, D', MeasurableEquiv.prodComm]
  have hD'_meas : MeasurableSet D' := by
    have hm1 : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Icc (-φ) (Θ - φ)} :=
      measurable_fst measurableSet_Icc
    have hm2 : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.2} :=
      isClosed_le continuous_const continuous_snd |>.measurableSet
    have hm3 : MeasurableSet {q : ℝ × ℝ | q.2 ≤ rBarPolar s q.1} := by
      have hmeas : Measurable (fun q : ℝ × ℝ ↦ rBarPolar s q.1) :=
        measurable_const.div (Real.measurable_cos.comp measurable_fst)
      exact measurableSet_le measurable_snd hmeas
    exact hm1.inter (hm2.inter hm3)
  have hstep3 : ∫ p in D, p.1 • g (polarBasisMap u v p) =
      ∫ θ in (-φ)..(Θ - φ), ∫ r in (0 : ℝ)..(rBarPolar s θ), r • g (polarBasisMap u v (r, θ)) := by
    rw [← hcomm.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding _ D, hD'_eq]
    have hint_D' : IntegrableOn (fun q : ℝ × ℝ ↦ q.2 • g (polarBasisMap u v (q.2, q.1))) D' := by
      rw [← hD'_eq]
      exact
        (hcomm.integrableOn_comp_preimage MeasurableEquiv.prodComm.measurableEmbedding).mpr hint_D
    have hfib : ∫ q in D', q.2 • g (polarBasisMap u v (q.2, q.1)) =
        ∫ θ in Icc (-φ) (Θ - φ), ∫ r in Icc 0 (rBarPolar s θ),
          r • g (polarBasisMap u v (r, θ)) := by
      rw [← integral_indicator hD'_meas, Measure.volume_eq_prod,
        integral_prod _ (hint_D'.integrable_indicator hD'_meas),
        ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      dsimp only
      by_cases hθ : θ ∈ Icc (-φ) (Θ - φ)
      · rw [Set.indicator_of_mem hθ, ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
        by_cases hr : r ∈ Icc 0 (rBarPolar s θ)
        · have hq : (θ, r) ∈ D' := ⟨hθ, hr⟩
          simp [Set.indicator_of_mem hq, Set.indicator_of_mem hr]
        · have hq : (θ, r) ∉ D' := fun h ↦ hr h.2
          simp [Set.indicator_of_notMem hq, Set.indicator_of_notMem hr]
      · rw [Set.indicator_of_notMem hθ]
        have hzero : (fun r ↦ D'.indicator (fun q : ℝ × ℝ ↦ q.2 • g (polarBasisMap u v (q.2, q.1)))
            (θ, r)) = fun _ ↦ 0 := by
          ext r
          have hq : (θ, r) ∉ D' := fun h ↦ hθ h.1
          simp [Set.indicator_of_notMem hq]
        rw [hzero, integral_zero]
    change ∫ q : ℝ × ℝ in D', q.2 • g (polarBasisMap u v (q.2, q.1)) = _
    rw [hfib, intervalIntegral.integral_of_le hlo_le_hi, setIntegral_congr_set Ioc_ae_eq_Icc.symm]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
    have hθ_icc : θ ∈ Icc (-φ) (Θ - φ) := ⟨hθ.1.le, hθ.2⟩
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le (neg_lt_neg hφ_Ioo.2) hθ_icc.1,
        lt_of_le_of_lt hθ_icc.2 hΘφ_Ioo.2⟩
    have hrbar_nn : 0 ≤ rBarPolar s θ := div_nonneg hs_pos.le hcos_pos.le
    rw [intervalIntegral.integral_of_le hrbar_nn, setIntegral_congr_set Ioc_ae_eq_Icc.symm]
  rw [hstep1, hstep2, hstep3]

/-- Specialization of `integral_convexHull_originSubtriangle_eq_polar` to a radial integrand
`y ↦ h ‖y‖`. -/
theorem integral_convexHull_radial_eq_polar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} (hpos : 0 < stdPlaneOrientation.areaForm P₁ P₂)
    {h : ℝ → E} (hh : ContinuousOn h (Icc 0 (max ‖P₁‖ ‖P₂‖))) :
    let r₁ := ‖P₁‖
    let r₂ := ‖P₂‖
    let Θ := Real.arccos (⟪P₁, P₂⟫ / (r₁ * r₂))
    let φ := refTriPhi r₁ r₂ Θ
    let s := refTriPerpDist r₁ r₂ Θ
    ∫ y in convexHull ℝ (Set.range ![0, P₁, P₂]), h ‖y‖ =
      ∫ θ in (-φ)..(Θ - φ), ∫ r in (0 : ℝ)..(rBarPolar s θ), r • h r := by
  intro r₁ r₂ Θ φ s
  obtain ⟨hne, hr₁, hr₂, hcs⟩ := areaForm_pos_polar_bounds hpos
  have hΘ0 : 0 < Θ := Real.arccos_pos.mpr (abs_lt.mp hcs).2
  have hΘπ : Θ < π := Real.arccos_lt_pi.mpr (abs_lt.mp hcs).1
  have hφ_Ioo := refTriPhi_mem_Ioo r₁ r₂ Θ
  have hΘφ_Ioo := sub_refTriPhi_mem_Ioo hr₁ hr₂ hΘ0 hΘπ
  have hs_pos : 0 < s := refTriPerpDist_pos hr₁ r₂ Θ
  have hmaps : MapsTo (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖)
      (convexHull ℝ (Set.range ![0, P₁, P₂])) (Icc 0 (max ‖P₁‖ ‖P₂‖)) := by
    intro y hy
    refine ⟨norm_nonneg y, ?_⟩
    have hmax := norm_le_triangleMaxDist ![0, P₁, P₂] hy
    rw [triangleMaxDist_eq_sup'] at hmax
    have h0 : ‖(![0, P₁, P₂] : Fin 3 → EuclideanSpace ℝ (Fin 2)) 0‖ ≤ max ‖P₁‖ ‖P₂‖ := by
      simp [le_max_of_le_left (norm_nonneg P₁)]
    have h1 : ‖(![0, P₁, P₂] : Fin 3 → EuclideanSpace ℝ (Fin 2)) 1‖ ≤ max ‖P₁‖ ‖P₂‖ :=
      le_max_left _ _
    have h2 : ‖(![0, P₁, P₂] : Fin 3 → EuclideanSpace ℝ (Fin 2)) 2‖ ≤ max ‖P₁‖ ‖P₂‖ :=
      le_max_right _ _
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 3 ↦ ‖(![0, P₁, P₂] : Fin 3 → EuclideanSpace ℝ (Fin 2)) i‖) ≤
        max ‖P₁‖ ‖P₂‖ := by
      rw [Finset.sup'_le_iff]
      intro i _; fin_cases i <;> assumption
    exact hmax.trans hsup
  have hg : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ h ‖y‖)
      (convexHull ℝ (Set.range ![0, P₁, P₂])) :=
    hh.comp continuous_norm.continuousOn hmaps
  rw [integral_convexHull_originSubtriangle_eq_polar hpos hg]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le (by linarith)] at hθ
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le (neg_lt_neg hφ_Ioo.2) hθ.1,
      lt_of_le_of_lt hθ.2 hΘφ_Ioo.2⟩
  have hrbar_nn : 0 ≤ rBarPolar s θ := div_nonneg hs_pos.le hcos_pos.le
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [Set.uIcc_of_le hrbar_nn] at hr
  rw [norm_polarBasisMap (inner_altPerpUnit_self hne) (inner_altTangentUnit_self hne)
    (inner_altPerpUnit_altTangentUnit P₁ P₂) hr.1 θ]

end

end Papers.arxiv_1902_05501

end
