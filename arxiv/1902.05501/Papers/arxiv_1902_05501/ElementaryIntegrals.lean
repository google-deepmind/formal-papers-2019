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

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Elementary Trigonometric and Pseudo-Elliptic Integrals

Formalization of Appendix A ("Basic integrals") of Michael Carley, "Closed-form evaluation of
potential integrals in the Boundary Element Method" (`arXiv:1902.05501`).

## Main declarations

* `alphaPrime`, `deltaFactor`, `secDeltaRatio`, `tanAlgFactor`: core parameter $\alpha' =
  \sqrt{1 - \alpha^2}$, $\Delta(\alpha, \theta) = \sqrt{1 - \alpha^2 \sin^2 \theta}$, the ratio
  $\Delta / \cos \theta$, and the algebraic factor $1 + {\alpha'}^2 u^2$.
* `integral_sub_alpha_pow_mul_zpow`, `erratum_binomial_integrand_counterexample`,
  `erratum_binomial_integral_counterexample`: repaired binomial expansion of
  $(\Delta / \cos \theta - \alpha)^q (\Delta / \cos \theta)^{-s}$ and counterexamples to the
  exponent discrepancy in the source paper.
* `integral_secDeltaRatio_zpow_rec`, `integral_tanAlgFactor_rec`,
  `integral_tanAlgFactor_neg_one`, `integral_tanAlgFactor_neg_half`: first family reduction and
  algebraic recursion/seed integrals via $u = \tan \theta$.
* `integral_secDeltaRatio_neg_three`, `integral_secDeltaRatio_neg_two`,
  `integral_secDeltaRatio_neg_one`, `integral_secDeltaRatio_zero_neg_three`,
  `integral_secDeltaRatio_zero_neg_two`, `integral_secDeltaRatio_zero_neg_one`,
  `erratum_first_seed_neg_three_deriv_counterexample`,
  `erratum_first_seed_neg_three_integral_counterexample`: first family seed integrals for
  $0 < \alpha < 1$ and $\alpha = 0$, including the repaired $1/\alpha^3$ factor at $n = -3$.
* `integral_secDeltaRatio_zpow_mul_tan_rec`, `integral_secDeltaRatio_neg_three_mul_tan`,
  `integral_secDeltaRatio_neg_two_mul_tan`, `integral_secDeltaRatio_neg_one_mul_tan`,
  `integral_secDeltaRatio_zero_mul_tan`, `integral_secDeltaRatio_zero_neg_three_mul_tan`,
  `integral_secDeltaRatio_zero_neg_two_mul_tan`, `integral_secDeltaRatio_zero_neg_one_mul_tan`:
  second family reduction and seed integrals for $0 < \alpha < 1$ and $\alpha = 0$.

## Source correspondence

* Appendix A (`sec:basic:integrals`, "Basic integrals", Eqs. (22)–(33)) of `arXiv:1902.05501v1`:
  - Eq. (22) (lines 1025–1045): binomial expansion of
    $(\Delta/\cos\theta - \alpha)^q (\Delta/\cos\theta)^{-s}$.
  - Eqs. (23)–(26) (`equ:basic:one`, lines 1053–1090): first-family reduction and algebraic
    recursion/seeds via $u = \tan\theta$.
  - Eqs. (27)–(32) (lines 1091–1132): first-family trigonometric seeds for $0 < \alpha < 1$ and
    $\alpha = 0$.
  - Eq. (33) (`equ:basic:tan`, lines 1136–1204) and unnumbered seeds: second-family reduction and
    seeds for $0 < \alpha < 1$ and $\alpha = 0$.

## Formalization notes

* Appendix A, Eq. (22) (binomial expansion exponent): the printed sum writes
  $(-\alpha)^q (\Delta / \cos\theta)^{q - s}$ instead of
  $(-\alpha)^{q - u} (\Delta / \cos\theta)^{u - s}$ (`integral_sub_alpha_pow_mul_zpow_alt`,
  equivalently $(-\alpha)^u (\Delta / \cos\theta)^{q - u - s}$ in
  `integral_sub_alpha_pow_mul_zpow`).
* Appendix A, Eq. (27) (first-family seed for $n = -3$, $0 < \alpha < 1$): the printed formula
  writes $\arcsin(\alpha \sin\theta) / \alpha$ instead of $\arcsin(\alpha \sin\theta) / \alpha^3$
  (`integral_secDeltaRatio_neg_three`).
-/

public section

open Filter Finset MeasureTheory Real Set
open scoped Real Interval Topology

namespace Papers.arxiv_1902_05501

noncomputable section

/-! ### 1. Core quantities and domain positivity lemmas -/

/-- The complementary eccentricity parameter $\alpha' = \sqrt{1 - \alpha^2}$. -/
def alphaPrime (α : ℝ) : ℝ := √(1 - α ^ 2)

/-- Unfolding identity for `alphaPrime`. -/
lemma alphaPrime_def (α : ℝ) : alphaPrime α = √(1 - α ^ 2) := by rfl

@[simp, grind =] lemma alphaPrime_zero : alphaPrime 0 = 1 := by simp [alphaPrime]
@[simp, grind =] lemma alphaPrime_one : alphaPrime 1 = 0 := by simp [alphaPrime]
@[simp, grind =] lemma alphaPrime_neg (α : ℝ) : alphaPrime (-α) = alphaPrime α := by
  simp [alphaPrime]

/-- The elliptic radical $\Delta(\alpha, \theta) = \sqrt{1 - \alpha^2 \sin^2 \theta}$. -/
def deltaFactor (α θ : ℝ) : ℝ := √(1 - α ^ 2 * Real.sin θ ^ 2)

/-- Unfolding identity for `deltaFactor`. -/
lemma deltaFactor_def (α θ : ℝ) : deltaFactor α θ = √(1 - α ^ 2 * Real.sin θ ^ 2) := by rfl

@[simp, grind =] lemma deltaFactor_zero_left (θ : ℝ) : deltaFactor 0 θ = 1 := by simp [deltaFactor]
@[simp, grind =] lemma deltaFactor_zero_right (α : ℝ) : deltaFactor α 0 = 1 := by
  simp [deltaFactor]
@[simp, grind =] lemma deltaFactor_neg_left (α θ : ℝ) : deltaFactor (-α) θ = deltaFactor α θ := by
  simp [deltaFactor]
@[simp, grind =] lemma deltaFactor_neg_right (α θ : ℝ) : deltaFactor α (-θ) = deltaFactor α θ := by
  simp [deltaFactor]

/-- The secant-weighted radical $\Delta(\alpha, \theta) / \cos \theta$. -/
def secDeltaRatio (α θ : ℝ) : ℝ := deltaFactor α θ / Real.cos θ

/-- Unfolding identity for `secDeltaRatio`. -/
lemma secDeltaRatio_def (α θ : ℝ) : secDeltaRatio α θ = deltaFactor α θ / Real.cos θ := by rfl

@[simp, grind =] lemma secDeltaRatio_zero_right (α : ℝ) : secDeltaRatio α 0 = 1 := by
  simp [secDeltaRatio]
@[simp, grind =] lemma secDeltaRatio_neg_left (α θ : ℝ) :
    secDeltaRatio (-α) θ = secDeltaRatio α θ := by simp [secDeltaRatio]
@[simp, grind =] lemma secDeltaRatio_neg_right (α θ : ℝ) :
    secDeltaRatio α (-θ) = secDeltaRatio α θ := by simp [secDeltaRatio]

/-- The tangent-substituted quadratic factor $1 + {\alpha'}^2 u^2$. -/
def tanAlgFactor (α' u : ℝ) : ℝ := 1 + α' ^ 2 * u ^ 2

/-- Unfolding identity for `tanAlgFactor`. -/
lemma tanAlgFactor_def (α' u : ℝ) : tanAlgFactor α' u = 1 + α' ^ 2 * u ^ 2 := by rfl

@[simp, grind =] lemma tanAlgFactor_zero_left (u : ℝ) : tanAlgFactor 0 u = 1 := by
  simp [tanAlgFactor]
@[simp, grind =] lemma tanAlgFactor_zero_right (α' : ℝ) : tanAlgFactor α' 0 = 1 := by
  simp [tanAlgFactor]
@[simp, grind =] lemma tanAlgFactor_neg_left (α' u : ℝ) :
    tanAlgFactor (-α') u = tanAlgFactor α' u := by simp [tanAlgFactor]
@[simp, grind =] lemma tanAlgFactor_neg_right (α' u : ℝ) :
    tanAlgFactor α' (-u) = tanAlgFactor α' u := by simp [tanAlgFactor]

lemma uIcc_subset_Ioo_pi_div_two {a b : ℝ} (ha : a ∈ Ioo (-(π / 2)) (π / 2))
    (hb : b ∈ Ioo (-(π / 2)) (π / 2)) : [[a, b]] ⊆ Ioo (-(π / 2)) (π / 2) := by
  intro θ hθ
  rw [Set.mem_uIcc] at hθ
  rcases hθ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact ⟨lt_of_lt_of_le (by first | exact ha.1 | exact hb.1) h1,
      lt_of_le_of_lt h2 (by first | exact hb.2 | exact ha.2)⟩

lemma alphaPrime_sq {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) : alphaPrime α ^ 2 = 1 - α ^ 2 := by
  rw [alphaPrime_def, Real.sq_sqrt (by nlinarith)]

lemma alphaPrime_pos {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) : 0 < alphaPrime α :=
  Real.sqrt_pos.2 (by nlinarith)

lemma alphaPrime_le_one (α : ℝ) : alphaPrime α ≤ 1 := by
  rw [alphaPrime_def, Real.sqrt_le_one]; linarith [sq_nonneg α]

lemma alphaPrime_lt_one {α : ℝ} (hα0 : 0 < α) : alphaPrime α < 1 := by
  rw [alphaPrime_def, Real.sqrt_lt' one_pos]; nlinarith

lemma sin_sq_lt_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    Real.sin θ ^ 2 < 1 := by
  have hcos := Real.cos_pos_of_mem_Ioo hθ; nlinarith [Real.sin_sq_add_cos_sq θ]

lemma abs_mul_sin_lt_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (θ : ℝ) :
    |α * Real.sin θ| < 1 := by
  rw [abs_mul, abs_of_nonneg hα0]
  exact lt_of_le_of_lt (mul_le_of_le_one_right hα0 (Real.abs_sin_le_one θ)) hα1

lemma one_sub_sq_mul_sin_sq_pos {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (θ : ℝ) :
    0 < 1 - α ^ 2 * Real.sin θ ^ 2 := by
  have h1 : α ^ 2 < 1 := by nlinarith
  nlinarith [Real.sin_sq_le_one θ]

lemma deltaFactor_pos {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (θ : ℝ) : 0 < deltaFactor α θ :=
  Real.sqrt_pos.2 (one_sub_sq_mul_sin_sq_pos hα0 hα1 θ)

lemma deltaFactor_sq {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (θ : ℝ) :
    deltaFactor α θ ^ 2 = 1 - α ^ 2 * Real.sin θ ^ 2 :=
  Real.sq_sqrt (one_sub_sq_mul_sin_sq_pos hα0 hα1 θ).le

lemma deltaFactor_sub_alphaPrime_pos {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) : 0 < deltaFactor α θ - alphaPrime α := by
  rw [sub_pos, ← sq_lt_sq₀ (alphaPrime_pos hα0.le hα1).le (deltaFactor_pos hα0.le hα1 θ).le,
    alphaPrime_sq hα0.le hα1, deltaFactor_sq hα0.le hα1 θ]
  have hsin := sin_sq_lt_one_of_mem_Ioo hθ
  nlinarith [sq_pos_of_pos hα0]

lemma deltaFactor_add_alphaPrime_pos {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (θ : ℝ) :
    0 < deltaFactor α θ + alphaPrime α :=
  add_pos (deltaFactor_pos hα0 hα1 θ) (alphaPrime_pos hα0 hα1)

lemma deltaFactor_sub_alphaPrime_mul_abs_sin_pos {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    0 < deltaFactor α θ - alphaPrime α * |Real.sin θ| := by
  rw [sub_pos, ← sq_lt_sq₀ (mul_nonneg (alphaPrime_pos hα0 hα1).le (abs_nonneg _))
    (deltaFactor_pos hα0 hα1 θ).le, mul_pow, sq_abs, alphaPrime_sq hα0 hα1,
    deltaFactor_sq hα0 hα1 θ]
  have hcos := Real.cos_pos_of_mem_Ioo hθ; nlinarith [Real.sin_sq_add_cos_sq θ]

lemma deltaFactor_add_alphaPrime_mul_sin_pos {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    0 < deltaFactor α θ + alphaPrime α * Real.sin θ := by
  have h := deltaFactor_sub_alphaPrime_mul_abs_sin_pos hα0 hα1 hθ
  have ha := (alphaPrime_pos hα0 hα1).le; nlinarith [neg_le_abs (Real.sin θ)]

lemma deltaFactor_sub_alphaPrime_mul_sin_pos {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    0 < deltaFactor α θ - alphaPrime α * Real.sin θ := by
  have h := deltaFactor_sub_alphaPrime_mul_abs_sin_pos hα0 hα1 hθ
  have ha := (alphaPrime_pos hα0 hα1).le; nlinarith [le_abs_self (Real.sin θ)]

lemma mul_cos_add_deltaFactor_pos {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) : 0 < α * Real.cos θ + deltaFactor α θ :=
  add_pos_of_nonneg_of_pos (mul_nonneg hα0 (Real.cos_pos_of_mem_Ioo hθ).le)
    (deltaFactor_pos hα0 hα1 θ)

lemma secDeltaRatio_pos {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) : 0 < secDeltaRatio α θ :=
  div_pos (deltaFactor_pos hα0 hα1 θ) (Real.cos_pos_of_mem_Ioo hθ)

lemma tanAlgFactor_pos (α' u : ℝ) : 0 < tanAlgFactor α' u := by
  rw [tanAlgFactor_def]; positivity

lemma one_le_tanAlgFactor (α' u : ℝ) : 1 ≤ tanAlgFactor α' u := by
  rw [tanAlgFactor_def]; linarith [mul_nonneg (sq_nonneg α') (sq_nonneg u)]

lemma sqrt_tanAlgFactor_add_mul_pos (α' u : ℝ) : 0 < √(tanAlgFactor α' u) + α' * u := by
  have hsq : (α' * u) ^ 2 < tanAlgFactor α' u := by rw [tanAlgFactor_def, mul_pow]; linarith
  have habs : |α' * u| < √(tanAlgFactor α' u) := by
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_lt_sqrt_iff (by positivity)]; exact hsq
  linarith [neg_le_abs (α' * u)]

lemma secDeltaRatio_sq_eq_tanAlgFactor {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    secDeltaRatio α θ ^ 2 = tanAlgFactor (alphaPrime α) (Real.tan θ) := by
  have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'
  rw [secDeltaRatio_def, div_pow, deltaFactor_sq hα0 hα1 θ, tanAlgFactor_def,
    alphaPrime_sq hα0 hα1, Real.tan_eq_sin_div_cos]
  have htrig := Real.sin_sq_add_cos_sq θ
  field_simp [hcos]; linear_combination -htrig

lemma secDeltaRatio_eq_sqrt_tanAlgFactor {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    secDeltaRatio α θ = √(tanAlgFactor (alphaPrime α) (Real.tan θ)) := by
  rw [← Real.sqrt_sq (secDeltaRatio_pos hα0 hα1 hθ).le,
    secDeltaRatio_sq_eq_tanAlgFactor hα0 hα1 hθ]

lemma one_le_secDeltaRatio {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) : 1 ≤ secDeltaRatio α θ := by
  rw [secDeltaRatio_eq_sqrt_tanAlgFactor hα0 hα1 hθ]
  exact Real.le_sqrt_of_sq_le (by simpa using one_le_tanAlgFactor (alphaPrime α) (Real.tan θ))

lemma continuous_deltaFactor (α : ℝ) : Continuous (deltaFactor α) := by
  unfold deltaFactor; fun_prop

private lemma continuousOn_secDeltaRatio (α : ℝ) :
    ContinuousOn (secDeltaRatio α) (Ioo (-(π / 2)) (π / 2)) :=
  (continuous_deltaFactor α).continuousOn.div Real.continuous_cos.continuousOn fun _ hθ ↦
    (Real.cos_pos_of_mem_Ioo hθ).ne'

private lemma continuousOn_secDeltaRatio_zpow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (m : ℤ) :
    ContinuousOn (fun θ ↦ secDeltaRatio α θ ^ m) (Ioo (-(π / 2)) (π / 2)) :=
  (continuousOn_secDeltaRatio α).zpow₀ m fun _ hθ ↦ Or.inl (secDeltaRatio_pos hα0 hα1 hθ).ne'

private lemma intervalIntegrable_secDeltaRatio_zpow {α a b : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (m : ℤ) (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    IntervalIntegrable (fun θ ↦ secDeltaRatio α θ ^ m) volume a b :=
  ((continuousOn_secDeltaRatio_zpow hα0 hα1 m).mono
    (uIcc_subset_Ioo_pi_div_two ha hb)).intervalIntegrable

private lemma intervalIntegrable_secDeltaRatio_zpow_mul_tan {α a b : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (m : ℤ) (ha : a ∈ Ioo (-(π / 2)) (π / 2))
    (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    IntervalIntegrable (fun θ ↦ secDeltaRatio α θ ^ m * (Real.sin θ / Real.cos θ))
      volume a b :=
  (((continuousOn_secDeltaRatio_zpow hα0 hα1 m).mul
    (Real.continuous_sin.continuousOn.div Real.continuous_cos.continuousOn fun _ hθ ↦
      (Real.cos_pos_of_mem_Ioo hθ).ne')).mono
    (uIcc_subset_Ioo_pi_div_two ha hb)).intervalIntegrable

/-! ### 2. Repaired binomial expansion and counterexample -/

/-- Repaired binomial expansion for the integrand $(\Delta / \cos\theta - \alpha)^q
(\Delta / \cos\theta)^{-s}$. -/
lemma binomial_expansion_integrand {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) (q : ℕ) (s : ℤ) :
    (secDeltaRatio α θ - α) ^ q * secDeltaRatio α θ ^ (-s) =
      ∑ u ∈ Finset.range (q + 1),
        (q.choose u : ℝ) * (-α) ^ u * secDeltaRatio α θ ^ ((q : ℤ) - u - s) := by
  have hx := (secDeltaRatio_pos hα0 hα1 hθ).ne'
  rw [sub_eq_add_neg, add_comm, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have huq : u ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hu)
  have hpow : secDeltaRatio α θ ^ (q - u) * secDeltaRatio α θ ^ (-s) =
      secDeltaRatio α θ ^ ((q : ℤ) - u - s) := by
    rw [← zpow_natCast, ← zpow_add₀ hx]; congr 1; omega
  rw [← hpow]; ring

/-- Equivalent binomial expansion indexed by powers of $\Delta / \cos\theta$. -/
lemma binomial_expansion_integrand_alt {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) (q : ℕ) (s : ℤ) :
    (secDeltaRatio α θ - α) ^ q * secDeltaRatio α θ ^ (-s) =
      ∑ u ∈ Finset.range (q + 1),
        (q.choose u : ℝ) * (-α) ^ (q - u) * secDeltaRatio α θ ^ ((u : ℤ) - s) := by
  have hx := (secDeltaRatio_pos hα0 hα1 hθ).ne'
  rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hpow : secDeltaRatio α θ ^ u * secDeltaRatio α θ ^ (-s) =
      secDeltaRatio α θ ^ ((u : ℤ) - s) := by
    rw [← zpow_natCast, ← zpow_add₀ hx, sub_eq_add_neg]
  rw [← hpow]; ring

/-- Repaired interval integral binomial expansion for $(\Delta / \cos\theta - \alpha)^q
(\Delta / \cos\theta)^{-s}$. -/
theorem integral_sub_alpha_pow_mul_zpow {α a b : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (q : ℕ) (s : ℤ) :
    ∫ θ in a..b, (secDeltaRatio α θ - α) ^ q * secDeltaRatio α θ ^ (-s) =
      ∑ u ∈ Finset.range (q + 1),
        (q.choose u : ℝ) * (-α) ^ u *
          ∫ θ in a..b, secDeltaRatio α θ ^ ((q : ℤ) - u - s) := by
  rw [intervalIntegral.integral_congr fun θ hθ ↦
    binomial_expansion_integrand hα0 hα1 (uIcc_subset_Ioo_pi_div_two ha hb hθ) q s]
  rw [intervalIntegral.integral_finsetSum
    (f := fun u θ ↦ (q.choose u : ℝ) * (-α) ^ u * secDeltaRatio α θ ^ ((q : ℤ) - u - s))
    (fun u _ ↦ (intervalIntegrable_secDeltaRatio_zpow hα0 hα1 ((q : ℤ) - u - s) ha hb).const_mul _)]
  exact Finset.sum_congr rfl fun u _ ↦ intervalIntegral.integral_const_mul _ _

/-- Equivalent interval integral binomial expansion indexed by powers of $\Delta / \cos\theta$. -/
theorem integral_sub_alpha_pow_mul_zpow_alt {α a b : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (q : ℕ) (s : ℤ) :
    ∫ θ in a..b, (secDeltaRatio α θ - α) ^ q * secDeltaRatio α θ ^ (-s) =
      ∑ u ∈ Finset.range (q + 1),
        (q.choose u : ℝ) * (-α) ^ (q - u) *
          ∫ θ in a..b, secDeltaRatio α θ ^ ((u : ℤ) - s) := by
  rw [intervalIntegral.integral_congr fun θ hθ ↦
    binomial_expansion_integrand_alt hα0 hα1 (uIcc_subset_Ioo_pi_div_two ha hb hθ) q s]
  rw [intervalIntegral.integral_finsetSum
    (f := fun u θ ↦ (q.choose u : ℝ) * (-α) ^ (q - u) * secDeltaRatio α θ ^ ((u : ℤ) - s))
    (fun u _ ↦ (intervalIntegrable_secDeltaRatio_zpow hα0 hα1 ((u : ℤ) - s) ha hb).const_mul _)]
  exact Finset.sum_congr rfl fun u _ ↦ intervalIntegral.integral_const_mul _ _

/-- Pointwise counterexample to the source binomial exponent at $\alpha = 1/2$, $q = 1$, $s = 0$,
and $\theta = 0$. -/
theorem erratum_binomial_integrand_counterexample :
    (secDeltaRatio (1 / 2) 0 - (1 / 2 : ℝ)) ^ 1 * secDeltaRatio (1 / 2) 0 ^ (-(0 : ℤ)) ≠
      ∑ u ∈ Finset.range (1 + 1),
        ((1 : ℕ).choose u : ℝ) * (-(1 / 2 : ℝ)) ^ 1 *
          secDeltaRatio (1 / 2) 0 ^ ((1 : ℤ) - 0) := by
  simp [Finset.sum_range_succ]; norm_num

/-- Definite integral counterexample to the un-repaired binomial formula on $[0, \pi / 4]$ at
$\alpha = 1/2$, $q = 1$, $s = 0$. -/
theorem erratum_binomial_integral_counterexample :
    ∫ θ in (0 : ℝ)..(π / 4),
      (secDeltaRatio (1 / 2) θ - (1 / 2 : ℝ)) ^ 1 * secDeltaRatio (1 / 2) θ ^ (-(0 : ℤ)) ≠
      ∑ u ∈ Finset.range (1 + 1),
        ((1 : ℕ).choose u : ℝ) * (-(1 / 2 : ℝ)) ^ 1 *
          ∫ θ in (0 : ℝ)..(π / 4), secDeltaRatio (1 / 2) θ ^ ((1 : ℤ) - 0) := by
  have ha : (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], by positivity⟩
  have hb : (π / 4 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hsub : Icc (0 : ℝ) (π / 4) ⊆ Ioo (-(π / 2)) (π / 2) := by
    rw [← uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 4)]; exact uIcc_subset_Ioo_pi_div_two ha hb
  have hpos_lhs :
      0 < ∫ θ in (0 : ℝ)..(π / 4), (secDeltaRatio (1 / 2) θ - 1 / 2) := by
    refine intervalIntegral.integral_pos (by positivity)
      (((continuousOn_secDeltaRatio (1 / 2)).mono hsub).sub continuousOn_const) ?_
      ⟨0, left_mem_Icc.2 (by positivity), by norm_num⟩
    intro θ hθ
    have h1 := one_le_secDeltaRatio (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (hsub ⟨hθ.1.le, hθ.2⟩)
    linarith
  have hpos_int : 0 < ∫ θ in (0 : ℝ)..(π / 4), secDeltaRatio (1 / 2) θ := by
    refine intervalIntegral.integral_pos (by positivity)
      ((continuousOn_secDeltaRatio (1 / 2)).mono hsub) ?_
      ⟨0, left_mem_Icc.2 (by positivity), by simp⟩
    intro θ hθ
    have h1 := one_le_secDeltaRatio (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (hsub ⟨hθ.1.le, hθ.2⟩)
    linarith
  simp only [neg_zero, zpow_zero, mul_one, pow_one, sub_zero, zpow_one, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, zero_add,
    one_mul]
  linarith

/-! ### 3. First family reductions and algebraic integrals -/

/-- Pointwise reduction identity for $(\Delta / \cos\theta)^n$. -/
lemma secDeltaRatio_zpow_integrand_rec {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) (n : ℤ) :
    secDeltaRatio α θ ^ n =
      α ^ 2 * secDeltaRatio α θ ^ (n - 2) +
        alphaPrime α ^ 2 *
          (tanAlgFactor (alphaPrime α) (Real.tan θ) ^ (((n : ℝ) - 2) / 2) *
            (1 / Real.cos θ ^ 2)) := by
  have hxpos := secDeltaRatio_pos hα0 hα1 hθ
  have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hsq_split : secDeltaRatio α θ ^ (2 : ℤ) =
      α ^ 2 + alphaPrime α ^ 2 * (1 / Real.cos θ ^ 2) := by
    have htrig := Real.sin_sq_add_cos_sq θ
    rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, secDeltaRatio_def, div_pow,
      deltaFactor_sq hα0 hα1 θ, alphaPrime_sq hα0 hα1]
    field_simp [hcos]; linear_combination -α ^ 2 * htrig
  have hrpow :
      tanAlgFactor (alphaPrime α) (Real.tan θ) ^ (((n : ℝ) - 2) / 2) =
        secDeltaRatio α θ ^ (n - 2) := by
    rw [← secDeltaRatio_sq_eq_tanAlgFactor hα0 hα1 hθ, ← Real.rpow_two (secDeltaRatio α θ),
      ← Real.rpow_mul hxpos.le]
    have hexp : (2 : ℝ) * (((n : ℝ) - 2) / 2) = ((n - 2 : ℤ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_intCast]
  calc secDeltaRatio α θ ^ n = secDeltaRatio α θ ^ (n - 2) * secDeltaRatio α θ ^ (2 : ℤ) := by
        rw [← zpow_add₀ hxpos.ne']; congr 1; omega
    _ = secDeltaRatio α θ ^ (n - 2) * (α ^ 2 + alphaPrime α ^ 2 * (1 / Real.cos θ ^ 2)) := by
        rw [hsq_split]
    _ = _ := by rw [hrpow]; ring

/-- First family reduction formula transforming $(\Delta/\cos\theta)^n$ via $u = \tan\theta$. -/
theorem integral_secDeltaRatio_zpow_rec {α a b : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (n : ℤ)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    ∫ θ in a..b, secDeltaRatio α θ ^ n =
      α ^ 2 * (∫ θ in a..b, secDeltaRatio α θ ^ (n - 2)) +
        alphaPrime α ^ 2 *
          ∫ u in Real.tan a..Real.tan b,
            tanAlgFactor (alphaPrime α) u ^ (((n : ℝ) - 2) / 2) := by
  have hsub := uIcc_subset_Ioo_pi_div_two ha hb
  rw [intervalIntegral.integral_congr fun θ hθ ↦
    secDeltaRatio_zpow_integrand_rec hα0 hα1 (hsub hθ) n]
  have hint1 : IntervalIntegrable (fun θ ↦ α ^ 2 * secDeltaRatio α θ ^ (n - 2)) volume a b :=
    (intervalIntegrable_secDeltaRatio_zpow hα0 hα1 (n - 2) ha hb).const_mul _
  have htan_cont : ContinuousOn (fun θ ↦ 1 / Real.cos θ ^ 2) [[a, b]] :=
    continuousOn_const.div (Real.continuous_cos.continuousOn.pow 2) fun θ hθ ↦
      pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne'
  have hg_cont : Continuous (fun u ↦ tanAlgFactor (alphaPrime α) u ^ (((n : ℝ) - 2) / 2)) :=
    (by unfold tanAlgFactor; fun_prop : Continuous (tanAlgFactor (alphaPrime α))).rpow_const
      fun u ↦ Or.inl (tanAlgFactor_pos (alphaPrime α) u).ne'
  have hint2 : IntervalIntegrable
      (fun θ ↦ alphaPrime α ^ 2 *
        (tanAlgFactor (alphaPrime α) (Real.tan θ) ^ (((n : ℝ) - 2) / 2) *
          (1 / Real.cos θ ^ 2))) volume a b := by
    refine ContinuousOn.intervalIntegrable
      (continuousOn_const.mul ((hg_cont.comp_continuousOn ?_).mul htan_cont))
    exact Real.continuousOn_tan.mono fun θ hθ ↦ by
      simp only [Set.mem_ofPred_eq]; exact (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne'
  have hsubst := intervalIntegral.integral_comp_mul_deriv
    (fun θ hθ ↦ Real.hasDerivAt_tan_of_mem_Ioo (hsub hθ)) htan_cont hg_cont
  dsimp only [Function.comp_def] at hsubst
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hsubst]

private lemma hasDerivAt_tanAlgFactor (α' u : ℝ) :
    HasDerivAt (tanAlgFactor α') (2 * α' ^ 2 * u) u := by
  unfold tanAlgFactor
  convert ((hasDerivAt_const u 1).add ((hasDerivAt_pow 2 u).const_mul (α' ^ 2))) using 1; ring

/-- Derivative identity for the algebraic recursion of $(1 + {\alpha'}^2 u^2)^{(n+2)/2}$. -/
lemma hasDerivAt_tanAlgFactor_rec (α' : ℝ) {n : ℤ} (hn : n + 3 ≠ 0) (u : ℝ) :
    HasDerivAt
      (fun t ↦ t / ((n : ℝ) + 3) * tanAlgFactor α' t ^ (((n : ℝ) + 2) / 2))
      (tanAlgFactor α' u ^ (((n : ℝ) + 2) / 2) -
        ((n : ℝ) + 2) / ((n : ℝ) + 3) * tanAlgFactor α' u ^ ((n : ℝ) / 2)) u := by
  have hn3 : (n : ℝ) + 3 ≠ 0 := by exact_mod_cast hn
  have hpos := tanAlgFactor_pos α' u
  have hd2 : HasDerivAt (fun t ↦ tanAlgFactor α' t ^ (((n : ℝ) + 2) / 2))
      ((((n : ℝ) + 2) / 2) * tanAlgFactor α' u ^ (((n : ℝ) + 2) / 2 - 1) *
        (2 * α' ^ 2 * u)) u :=
    (((hasDerivAt_tanAlgFactor α' u).rpow_const
      (p := ((n : ℝ) + 2) / 2) (Or.inl hpos.ne')).congr_deriv (by ring))
  have hd := ((hasDerivAt_id u).div_const ((n : ℝ) + 3)).mul hd2
  have hexp1 : ((n : ℝ) + 2) / 2 - 1 = (n : ℝ) / 2 := by ring
  have hexp2 : tanAlgFactor α' u ^ (((n : ℝ) + 2) / 2) =
      tanAlgFactor α' u ^ ((n : ℝ) / 2) * tanAlgFactor α' u := by
    rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
  refine hd.congr_deriv ?_
  rw [hexp1, hexp2, tanAlgFactor_def, id_eq]; field_simp [hn3]; ring

/-- Algebraic recursion integral for $\int_{u_0}^{u_1} (1 + {\alpha'}^2 u^2)^{(n+2)/2}\,\mathrm{d}u$
when $n + 3 \neq 0$. -/
theorem integral_tanAlgFactor_rec (α' : ℝ) {n : ℤ} (hn : n + 3 ≠ 0) (u₀ u₁ : ℝ) :
    ∫ u in u₀..u₁, tanAlgFactor α' u ^ (((n : ℝ) + 2) / 2) =
      (u₁ / ((n : ℝ) + 3) * tanAlgFactor α' u₁ ^ (((n : ℝ) + 2) / 2) -
        u₀ / ((n : ℝ) + 3) * tanAlgFactor α' u₀ ^ (((n : ℝ) + 2) / 2)) +
        ((n : ℝ) + 2) / ((n : ℝ) + 3) * ∫ u in u₀..u₁, tanAlgFactor α' u ^ ((n : ℝ) / 2) := by
  have hc1 : Continuous (fun u ↦ tanAlgFactor α' u ^ (((n : ℝ) + 2) / 2)) :=
    (by unfold tanAlgFactor; fun_prop : Continuous (tanAlgFactor α')).rpow_const
      fun u ↦ Or.inl (tanAlgFactor_pos α' u).ne'
  have hc2 : Continuous (fun u ↦ tanAlgFactor α' u ^ ((n : ℝ) / 2)) :=
    (by unfold tanAlgFactor; fun_prop : Continuous (tanAlgFactor α')).rpow_const
      fun u ↦ Or.inl (tanAlgFactor_pos α' u).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_tanAlgFactor_rec α' hn u)
    ((hc1.sub (continuous_const.mul hc2)).intervalIntegrable u₀ u₁)
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable u₀ u₁)
    ((hc2.const_mul (((n : ℝ) + 2) / ((n : ℝ) + 3))).intervalIntegrable u₀ u₁),
    intervalIntegral.integral_const_mul] at hftc
  linarith

/-- Derivative of $\arctan(\alpha' u) / \alpha'$ equals $(1 + {\alpha'}^2 u^2)^{-1}$. -/
lemma hasDerivAt_tanAlgFactor_neg_one {α' : ℝ} (hα' : α' ≠ 0) (u : ℝ) :
    HasDerivAt (fun t ↦ Real.arctan (α' * t) / α') (tanAlgFactor α' u ^ (-1 : ℝ)) u := by
  have hlin : HasDerivAt (fun t ↦ α' * t) α' u := by simpa using (hasDerivAt_id u).const_mul α'
  refine (hlin.arctan.div_const α').congr_deriv ?_
  rw [Real.rpow_neg_one, tanAlgFactor_def]; field_simp [hα']

/-- Algebraic seed integral for $\int_{u_0}^{u_1} (1 + {\alpha'}^2 u^2)^{-1}\,\mathrm{d}u$. -/
theorem integral_tanAlgFactor_neg_one {α' : ℝ} (hα' : 0 < α') (u₀ u₁ : ℝ) :
    ∫ u in u₀..u₁, tanAlgFactor α' u ^ ((-2 : ℝ) / 2) =
      Real.arctan (α' * u₁) / α' - Real.arctan (α' * u₀) / α' := by
  have hneg : ((-2 : ℝ) / 2) = (-1 : ℝ) := by norm_num
  simp_rw [hneg]
  have hc : Continuous (fun u ↦ tanAlgFactor α' u ^ (-1 : ℝ)) :=
    (by unfold tanAlgFactor; fun_prop : Continuous (tanAlgFactor α')).rpow_const
      fun u ↦ Or.inl (tanAlgFactor_pos α' u).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_tanAlgFactor_neg_one hα'.ne' u) (hc.intervalIntegrable u₀ u₁)

/-- Derivative of $\log(\sqrt{1 + {\alpha'}^2 u^2} + \alpha' u) / \alpha'$ equals
$(1 + {\alpha'}^2 u^2)^{-1/2}$. -/
lemma hasDerivAt_tanAlgFactor_neg_half {α' : ℝ} (hα' : α' ≠ 0) (u : ℝ) :
    HasDerivAt (fun t ↦ Real.log (√(tanAlgFactor α' t) + α' * t) / α')
      (tanAlgFactor α' u ^ (-(1 / 2 : ℝ))) u := by
  have hpos := tanAlgFactor_pos α' u
  have hsum := sqrt_tanAlgFactor_add_mul_pos α' u
  have hsqrt := (hasDerivAt_tanAlgFactor α' u).sqrt hpos.ne'
  have hlin : HasDerivAt (fun t ↦ α' * t) α' u := by simpa using (hasDerivAt_id u).const_mul α'
  have hlog : HasDerivAt (fun t ↦ Real.log (√(tanAlgFactor α' t) + α' * t))
      ((2 * α' ^ 2 * u / (2 * √(tanAlgFactor α' u)) + α') /
        (√(tanAlgFactor α' u) + α' * u)) u :=
    (hsqrt.add hlin).log hsum.ne'
  refine (hlog.div_const α').congr_deriv ?_
  rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
  have hsne : √(tanAlgFactor α' u) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  field_simp [hα', hsum.ne', hsne]; ring

/-- Algebraic seed integral for $\int_{u_0}^{u_1} (1 + {\alpha'}^2 u^2)^{-1/2}\,\mathrm{d}u$. -/
theorem integral_tanAlgFactor_neg_half {α' : ℝ} (hα' : 0 < α') (u₀ u₁ : ℝ) :
    ∫ u in u₀..u₁, tanAlgFactor α' u ^ (-(1 / 2 : ℝ)) =
      Real.log (√(tanAlgFactor α' u₁) + α' * u₁) / α' -
        Real.log (√(tanAlgFactor α' u₀) + α' * u₀) / α' := by
  have hc : Continuous (fun u ↦ tanAlgFactor α' u ^ (-(1 / 2 : ℝ))) :=
    (by unfold tanAlgFactor; fun_prop : Continuous (tanAlgFactor α')).rpow_const
      fun u ↦ Or.inl (tanAlgFactor_pos α' u).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_tanAlgFactor_neg_half hα'.ne' u) (hc.intervalIntegrable u₀ u₁)

/-! ### 4. First family seeds (Eqs. (27)–(32)) -/

lemma hasDerivAt_deltaFactor {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (θ : ℝ) :
    HasDerivAt (deltaFactor α) (-(α ^ 2 * Real.sin θ * Real.cos θ) / deltaFactor α θ) θ := by
  have hsq : HasDerivAt (fun t ↦ 1 - α ^ 2 * Real.sin t ^ 2)
      (0 - α ^ 2 * (2 * Real.sin θ ^ (2 - 1) * Real.cos θ)) θ :=
    (hasDerivAt_const θ 1).sub (((Real.hasDerivAt_sin θ).pow 2).const_mul (α ^ 2))
  have hd := hsq.sqrt (one_sub_sq_mul_sin_sq_pos hα0 hα1 θ).ne'
  change HasDerivAt (deltaFactor α) _ θ at hd
  refine hd.congr_deriv ?_
  have hne := (deltaFactor_pos hα0 hα1 θ).ne'
  rw [deltaFactor_def] at hne ⊢; field_simp [hne]; ring

lemma hasDerivAt_arcsin_mul_sin {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (θ : ℝ) :
    HasDerivAt (fun t ↦ Real.arcsin (α * Real.sin t)) (α * Real.cos θ / deltaFactor α θ) θ := by
  have hlt := abs_lt.1 (abs_mul_sin_lt_one hα0 hα1 θ)
  have hlin : HasDerivAt (fun t ↦ α * Real.sin t) (α * Real.cos θ) θ := by
    simpa using (Real.hasDerivAt_sin θ).const_mul α
  refine ((Real.hasDerivAt_arcsin (by linarith) (by linarith)).comp θ hlin).congr_deriv ?_
  rw [deltaFactor_def, show 1 - (α * Real.sin θ) ^ 2 = 1 - α ^ 2 * Real.sin θ ^ 2 by ring]; ring

private lemma hasDerivAt_sin_div_deltaFactor {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (θ : ℝ) :
    HasDerivAt (fun t ↦ Real.sin t / deltaFactor α t) (Real.cos θ / deltaFactor α θ ^ 3) θ := by
  have hdpos := (deltaFactor_pos hα0 hα1 θ).ne'
  refine ((Real.hasDerivAt_sin θ).div (hasDerivAt_deltaFactor hα0 hα1 θ) hdpos).congr_deriv ?_
  have hdsq := deltaFactor_sq hα0 hα1 θ
  field_simp [hdpos]; linear_combination Real.cos θ * hdsq

/-- Repaired derivative for the $n = -3$ first family seed ($0 < \alpha < 1$): the $\arcsin$ term
carries $1 / \alpha^3$. -/
lemma hasDerivAt_secDeltaRatio_neg_three {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt
      (fun t ↦ -(alphaPrime α ^ 2 / α ^ 2) * (Real.sin t / deltaFactor α t) +
        Real.arcsin (α * Real.sin t) / α ^ 3)
      (secDeltaRatio α θ ^ (-3 : ℤ)) θ := by
  have hd1 := (hasDerivAt_sin_div_deltaFactor hα0.le hα1 θ).const_mul (-(alphaPrime α ^ 2 / α ^ 2))
  have hd2 := (hasDerivAt_arcsin_mul_sin hα0.le hα1 θ).div_const (α ^ 3)
  refine (hd1.add hd2).congr_deriv ?_
  have hα := hα0.ne'; have hdpos := (deltaFactor_pos hα0.le hα1 θ).ne'
  have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hap := alphaPrime_sq hα0.le hα1; have hdsq := deltaFactor_sq hα0.le hα1 θ
  have htrig := Real.sin_sq_add_cos_sq θ
  rw [secDeltaRatio_def, show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast, div_pow, inv_div]
  field_simp [hα, hdpos, hcos]
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := eq_sub_of_add_eq htrig
  rw [hdsq, hap, hsin_sq]; ring

/-- Repaired $n = -3$ first family seed integral for $0 < \alpha < 1$. -/
theorem integral_secDeltaRatio_neg_three {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    ∫ θ in a..b, secDeltaRatio α θ ^ (-3 : ℤ) =
      (-(alphaPrime α ^ 2 / α ^ 2) * (Real.sin b / deltaFactor α b) +
        Real.arcsin (α * Real.sin b) / α ^ 3) -
      (-(alphaPrime α ^ 2 / α ^ 2) * (Real.sin a / deltaFactor α a) +
        Real.arcsin (α * Real.sin a) / α ^ 3) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hθ ↦ hasDerivAt_secDeltaRatio_neg_three hα0 hα1 (uIcc_subset_Ioo_pi_div_two ha hb hθ))
    (intervalIntegrable_secDeltaRatio_zpow hα0.le hα1 (-3) ha hb)

/-- Counterexample showing that the derivative of the source paper's $n = -3$ formula (with
$1 / \alpha$ instead of $1 / \alpha^3$) at $\alpha = 1/2$, $\theta = 0$ is $-2 \neq 1$. -/
theorem erratum_first_seed_neg_three_deriv_counterexample :
    deriv
      (fun t ↦ -(alphaPrime (1 / 2) ^ 2 / (1 / 2) ^ 2) * (Real.sin t / deltaFactor (1 / 2) t) +
        Real.arcsin ((1 / 2) * Real.sin t) / (1 / 2)) 0 ≠
      secDeltaRatio (1 / 2) 0 ^ (-3 : ℤ) := by
  have hd : HasDerivAt
      (fun t ↦ -(alphaPrime (1 / 2) ^ 2 / (1 / 2) ^ 2) * (Real.sin t / deltaFactor (1 / 2) t) +
        Real.arcsin ((1 / 2) * Real.sin t) / (1 / 2))
      (-(alphaPrime (1 / 2) ^ 2 / (1 / 2) ^ 2) * (Real.cos 0 / deltaFactor (1 / 2) 0 ^ 3) +
        (1 / 2 : ℝ) * Real.cos 0 / deltaFactor (1 / 2) 0 / (1 / 2)) 0 :=
    ((hasDerivAt_sin_div_deltaFactor (by norm_num) (by norm_num) 0).const_mul _).add
      ((hasDerivAt_arcsin_mul_sin (by norm_num) (by norm_num) 0).div_const _)
  rw [hd.deriv]
  have hap : alphaPrime (1 / 2) ^ 2 = 3 / 4 := by
    rw [alphaPrime_sq (by norm_num) (by norm_num)]; norm_num
  simp only [Real.cos_zero, deltaFactor_zero_right, one_pow, div_one, secDeltaRatio_zero_right,
    one_zpow, hap]
  norm_num

/-- Counterexample showing that the source paper's $n = -3$ antiderivative formula fails as a
definite integral on $[0, \pi / 6]$ at $\alpha = 1/2$. -/
theorem erratum_first_seed_neg_three_integral_counterexample :
    let F : ℝ → ℝ := fun t ↦
      -(alphaPrime (1 / 2) ^ 2 / (1 / 2) ^ 2) * (Real.sin t / deltaFactor (1 / 2) t) +
        Real.arcsin ((1 / 2) * Real.sin t) / (1 / 2)
    ∫ θ in (0 : ℝ)..(π / 6), secDeltaRatio (1 / 2) θ ^ (-3 : ℤ) ≠ F (π / 6) - F 0 := by
  intro F
  have ha : (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], by positivity⟩
  have hb : (π / 6 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hsub : Icc (0 : ℝ) (π / 6) ⊆ Ioo (-(π / 2)) (π / 2) := by
    rw [← uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 6)]; exact uIcc_subset_Ioo_pi_div_two ha hb
  have hint_pos : 0 < ∫ θ in (0 : ℝ)..(π / 6), secDeltaRatio (1 / 2) θ ^ (-3 : ℤ) := by
    refine intervalIntegral.integral_pos (by positivity)
      ((continuousOn_secDeltaRatio_zpow (by norm_num) (by norm_num) (-3)).mono hsub)
      (fun θ hθ ↦ (zpow_pos (secDeltaRatio_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) (hsub ⟨hθ.1.le, hθ.2⟩)) (-3)).le)
      ⟨0, left_mem_Icc.2 (by positivity), by simp⟩
  have hap : alphaPrime (1 / 2) ^ 2 = 3 / 4 := by
    rw [alphaPrime_sq (by norm_num) (by norm_num)]; norm_num
  have hd_lt : deltaFactor (1 / 2) (π / 6) < 1 := by
    rw [deltaFactor_def, Real.sin_pi_div_six, Real.sqrt_lt' one_pos]; norm_num
  have hd_pos := deltaFactor_pos (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (π / 6)
  have hsin_half : (1 / 4 : ℝ) < Real.sin (1 / 2) := by
    have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 2); linarith
  have harcsin : Real.arcsin (1 / 4) < 1 / 2 := by
    rw [← Real.arcsin_sin (by linarith [pi_pos] : -(π / 2) ≤ 1 / 2)
      (by linarith [two_le_pi] : (1 / 2 : ℝ) ≤ π / 2)]
    exact Real.arcsin_lt_arcsin (by norm_num) hsin_half (Real.sin_le_one _)
  have hF0 : F 0 = 0 := by simp [F]
  have hF_neg : F (π / 6) - F 0 < 0 := by
    rw [hF0, sub_zero]; dsimp only [F]; rw [hap, Real.sin_pi_div_six]
    have hterm1 : (3 / 4 / (1 / 2) ^ 2) * ((1 / 2) / deltaFactor (1 / 2) (π / 6)) > 3 / 2 := by
      have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1 / 2) hd_pos hd_lt; linarith
    linarith
  linarith

/-- Derivative for the $n = -2$ first family seed ($0 < \alpha < 1$). -/
lemma hasDerivAt_secDeltaRatio_neg_two {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt
      (fun t ↦ t / α ^ 2 - alphaPrime α / α ^ 2 * Real.arctan (alphaPrime α * Real.tan t))
      (secDeltaRatio α θ ^ (-2 : ℤ)) θ := by
  have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have htan := (Real.hasDerivAt_tan_of_mem_Ioo hθ).const_mul (alphaPrime α)
  refine (((hasDerivAt_id θ).div_const (α ^ 2)).sub
    (htan.arctan.const_mul (alphaPrime α / α ^ 2))).congr_deriv ?_
  have hα := hα0.ne'; have hdpos := (deltaFactor_pos hα0.le hα1 θ).ne'
  have hap := alphaPrime_sq hα0.le hα1; have hdsq := deltaFactor_sq hα0.le hα1 θ
  have htrig := Real.sin_sq_add_cos_sq θ
  have htan_sq : 1 + (alphaPrime α * Real.tan θ) ^ 2 = deltaFactor α θ ^ 2 / Real.cos θ ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, mul_div_assoc', div_pow, mul_pow, hap, hdsq]
    field_simp [hcos]; linear_combination htrig
  rw [secDeltaRatio_def, show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, div_pow, inv_div,
    htan_sq]
  field_simp [hα, hdpos, hcos]; linear_combination hdsq - hap - α ^ 2 * htrig

/-- First family $n = -2$ seed integral for $0 < \alpha < 1$. -/
theorem integral_secDeltaRatio_neg_two {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    ∫ θ in a..b, secDeltaRatio α θ ^ (-2 : ℤ) =
      (b / α ^ 2 - alphaPrime α / α ^ 2 * Real.arctan (alphaPrime α * Real.tan b)) -
      (a / α ^ 2 - alphaPrime α / α ^ 2 * Real.arctan (alphaPrime α * Real.tan a)) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hθ ↦ hasDerivAt_secDeltaRatio_neg_two hα0 hα1 (uIcc_subset_Ioo_pi_div_two ha hb hθ))
    (intervalIntegrable_secDeltaRatio_zpow hα0.le hα1 (-2) ha hb)

/-- Derivative for the $n = -1$ first family seed ($0 < \alpha < 1$). -/
lemma hasDerivAt_secDeltaRatio_neg_one {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (fun t ↦ Real.arcsin (α * Real.sin t) / α) (secDeltaRatio α θ ^ (-1 : ℤ)) θ := by
  refine ((hasDerivAt_arcsin_mul_sin hα0.le hα1 θ).div_const α).congr_deriv ?_
  have hα := hα0.ne'; have hdpos := (deltaFactor_pos hα0.le hα1 θ).ne'
  have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'
  rw [secDeltaRatio_def, zpow_neg_one, inv_div]; field_simp [hα, hdpos, hcos]

/-- First family $n = -1$ seed integral for $0 < \alpha < 1$. -/
theorem integral_secDeltaRatio_neg_one {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    ∫ θ in a..b, secDeltaRatio α θ ^ (-1 : ℤ) =
      Real.arcsin (α * Real.sin b) / α - Real.arcsin (α * Real.sin a) / α :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hθ ↦ hasDerivAt_secDeltaRatio_neg_one hα0 hα1 (uIcc_subset_Ioo_pi_div_two ha hb hθ))
    (intervalIntegrable_secDeltaRatio_zpow hα0.le hα1 (-1) ha hb)

/-- Derivative for the $n = -3$ first family seed at $\alpha = 0$. -/
lemma hasDerivAt_secDeltaRatio_zero_neg_three (θ : ℝ) :
    HasDerivAt (fun t ↦ Real.sin t - Real.sin t ^ 3 / 3) (secDeltaRatio 0 θ ^ (-3 : ℤ)) θ := by
  refine ((Real.hasDerivAt_sin θ).sub (((Real.hasDerivAt_sin θ).pow 3).div_const 3)).congr_deriv ?_
  have htrig := Real.sin_sq_add_cos_sq θ
  rw [secDeltaRatio_def, deltaFactor_zero_left, show (-3 : ℤ) = -(3 : ℕ) by rfl,
    zpow_neg, zpow_natCast, div_pow, one_pow, inv_div, div_one]
  linear_combination -Real.cos θ * htrig

/-- First family $n = -3$ seed integral at $\alpha = 0$. -/
theorem integral_secDeltaRatio_zero_neg_three {a b : ℝ} (ha : a ∈ Ioo (-(π / 2)) (π / 2))
    (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    ∫ θ in a..b, secDeltaRatio 0 θ ^ (-3 : ℤ) =
      (Real.sin b - Real.sin b ^ 3 / 3) - (Real.sin a - Real.sin a ^ 3 / 3) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hasDerivAt_secDeltaRatio_zero_neg_three θ)
    (intervalIntegrable_secDeltaRatio_zpow le_rfl zero_lt_one (-3) ha hb)

/-- Derivative for the $n = -2$ first family seed at $\alpha = 0$. -/
lemma hasDerivAt_secDeltaRatio_zero_neg_two (θ : ℝ) :
    HasDerivAt (fun t ↦ Real.sin t * Real.cos t / 2 + t / 2)
      (secDeltaRatio 0 θ ^ (-2 : ℤ)) θ := by
  refine ((((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).div_const 2).add
    ((hasDerivAt_id θ).div_const 2)).congr_deriv ?_
  have htrig := Real.sin_sq_add_cos_sq θ
  rw [secDeltaRatio_def, deltaFactor_zero_left, show (-2 : ℤ) = -(2 : ℕ) by rfl,
    zpow_neg, zpow_natCast, div_pow, one_pow, inv_div, div_one]
  linear_combination -(1 / 2 : ℝ) * htrig

/-- First family $n = -2$ seed integral at $\alpha = 0$. -/
theorem integral_secDeltaRatio_zero_neg_two {a b : ℝ} (ha : a ∈ Ioo (-(π / 2)) (π / 2))
    (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    ∫ θ in a..b, secDeltaRatio 0 θ ^ (-2 : ℤ) =
      (Real.sin b * Real.cos b / 2 + b / 2) - (Real.sin a * Real.cos a / 2 + a / 2) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hasDerivAt_secDeltaRatio_zero_neg_two θ)
    (intervalIntegrable_secDeltaRatio_zpow le_rfl zero_lt_one (-2) ha hb)

/-- Derivative for the $n = -1$ first family seed at $\alpha = 0$. -/
lemma hasDerivAt_secDeltaRatio_zero_neg_one (θ : ℝ) :
    HasDerivAt Real.sin (secDeltaRatio 0 θ ^ (-1 : ℤ)) θ := by
  refine (Real.hasDerivAt_sin θ).congr_deriv ?_
  rw [secDeltaRatio_def, deltaFactor_zero_left, zpow_neg_one, inv_div, div_one]

/-- First family $n = -1$ seed integral at $\alpha = 0$. -/
theorem integral_secDeltaRatio_zero_neg_one {a b : ℝ} (ha : a ∈ Ioo (-(π / 2)) (π / 2))
    (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    ∫ θ in a..b, secDeltaRatio 0 θ ^ (-1 : ℤ) = Real.sin b - Real.sin a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hasDerivAt_secDeltaRatio_zero_neg_one θ)
    (intervalIntegrable_secDeltaRatio_zpow le_rfl zero_lt_one (-1) ha hb)

/-! ### 5. Second family reductions and seeds -/

private lemma hasDerivAt_secDeltaRatio {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (secDeltaRatio α)
      (alphaPrime α ^ 2 * Real.sin θ / (deltaFactor α θ * Real.cos θ ^ 2)) θ := by
  have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'; have hdpos := (deltaFactor_pos hα0 hα1 θ).ne'
  have hap := alphaPrime_sq hα0 hα1; have hdsq := deltaFactor_sq hα0 hα1 θ
  have htrig := Real.sin_sq_add_cos_sq θ
  refine ((hasDerivAt_deltaFactor hα0 hα1 θ).div (Real.hasDerivAt_cos θ) hcos).congr_deriv ?_
  field_simp [hdpos, hcos]
  linear_combination Real.sin θ * hdsq - Real.sin θ * hap - α ^ 2 * Real.sin θ * htrig

/-- Derivative identity for the second family recursion ($n \neq 0$). -/
lemma hasDerivAt_secDeltaRatio_zpow_div {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {n : ℤ}
    (hn : n ≠ 0) (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (fun t ↦ secDeltaRatio α t ^ n / (n : ℝ))
      (secDeltaRatio α θ ^ n * (Real.sin θ / Real.cos θ) -
        α ^ 2 * (secDeltaRatio α θ ^ (n - 2) * (Real.sin θ / Real.cos θ))) θ := by
  have hx := secDeltaRatio_pos hα0 hα1 hθ; have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hdpos := (deltaFactor_pos hα0 hα1 θ).ne'; have hn_r : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hcomp := ((hasDerivAt_zpow n (secDeltaRatio α θ) (Or.inl hx.ne')).comp θ
    (hasDerivAt_secDeltaRatio hα0 hα1 hθ)).div_const (n : ℝ)
  refine hcomp.congr_deriv ?_
  have hn1 : secDeltaRatio α θ ^ (n - 1) =
      secDeltaRatio α θ ^ (n - 2) * (deltaFactor α θ / Real.cos θ) := by
    rw [← secDeltaRatio_def, ← zpow_add_one₀ hx.ne']; congr 1; omega
  have hn0 : secDeltaRatio α θ ^ n =
      secDeltaRatio α θ ^ (n - 2) * (deltaFactor α θ / Real.cos θ) ^ 2 := by
    rw [← secDeltaRatio_def, ← zpow_natCast, ← zpow_add₀ hx.ne']; congr 1; omega
  have hap := alphaPrime_sq hα0 hα1; have hdsq := deltaFactor_sq hα0 hα1 θ
  have htrig := Real.sin_sq_add_cos_sq θ
  rw [hn1, hn0]; field_simp [hn_r, hdpos, hcos]
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := eq_sub_of_add_eq htrig
  rw [hdsq, hap, hsin_sq]; ring

/-- Second family recursion integral for $(\Delta / \cos\theta)^n \tan\theta$ ($n \neq 0$). -/
theorem integral_secDeltaRatio_zpow_mul_tan_rec {α a b : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {n : ℤ} (hn : n ≠ 0) (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    ∫ θ in a..b, secDeltaRatio α θ ^ n * (Real.sin θ / Real.cos θ) =
      α ^ 2 * (∫ θ in a..b, secDeltaRatio α θ ^ (n - 2) * (Real.sin θ / Real.cos θ)) +
        (secDeltaRatio α b ^ n / (n : ℝ) - secDeltaRatio α a ^ n / (n : ℝ)) := by
  have hint1 := intervalIntegrable_secDeltaRatio_zpow_mul_tan hα0 hα1 n ha hb
  have hint2 := (intervalIntegrable_secDeltaRatio_zpow_mul_tan hα0 hα1 (n - 2) ha hb).const_mul
    (α ^ 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hθ ↦ hasDerivAt_secDeltaRatio_zpow_div hα0 hα1 hn
      (uIcc_subset_Ioo_pi_div_two ha hb hθ))
    (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  exact sub_eq_iff_eq_add'.mp hftc

lemma hasDerivAt_log_mul_cos_add_deltaFactor {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (fun t ↦ Real.log (α * Real.cos t + deltaFactor α t))
      (-(α * Real.sin θ / deltaFactor α θ)) θ := by
  have hpos := mul_cos_add_deltaFactor_pos hα0 hα1 hθ; have hdpos := deltaFactor_pos hα0 hα1 θ
  have hd := (((Real.hasDerivAt_cos θ).const_mul α).add (hasDerivAt_deltaFactor hα0 hα1 θ)).log
    hpos.ne'
  refine hd.congr_deriv ?_
  dsimp only [Pi.add_apply]
  field_simp [hdpos.ne', hpos.ne']; ring

/-- Derivative for the $n = -3$ second family seed ($0 < \alpha < 1$). -/
lemma hasDerivAt_secDeltaRatio_neg_three_mul_tan {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt
      (fun t ↦ Real.cos t / (α ^ 2 * deltaFactor α t) -
        Real.log (α * Real.cos t + deltaFactor α t) / α ^ 3)
      (secDeltaRatio α θ ^ (-3 : ℤ) * (Real.sin θ / Real.cos θ)) θ := by
  have hdpos := (deltaFactor_pos hα0.le hα1 θ).ne'
  have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'; have hα := hα0.ne'
  have hd1 := (Real.hasDerivAt_cos θ).div
    ((hasDerivAt_deltaFactor hα0.le hα1 θ).const_mul (α ^ 2)) (mul_ne_zero (pow_ne_zero 2 hα) hdpos)
  have hd2 := (hasDerivAt_log_mul_cos_add_deltaFactor hα0.le hα1 hθ).div_const (α ^ 3)
  refine (hd1.sub hd2).congr_deriv ?_
  have hdsq := deltaFactor_sq hα0.le hα1 θ; have htrig := Real.sin_sq_add_cos_sq θ
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := eq_sub_of_add_eq htrig
  rw [secDeltaRatio_def, show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast, div_pow, inv_div]
  field_simp [hα, hdpos, hcos]
  rw [hdsq, hsin_sq]; ring

/-- Second family $n = -3$ seed integral for $0 < \alpha < 1$. -/
theorem integral_secDeltaRatio_neg_three_mul_tan {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    ∫ θ in a..b, secDeltaRatio α θ ^ (-3 : ℤ) * (Real.sin θ / Real.cos θ) =
      (Real.cos b / (α ^ 2 * deltaFactor α b) -
        Real.log (α * Real.cos b + deltaFactor α b) / α ^ 3) -
      (Real.cos a / (α ^ 2 * deltaFactor α a) -
        Real.log (α * Real.cos a + deltaFactor α a) / α ^ 3) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hθ ↦ hasDerivAt_secDeltaRatio_neg_three_mul_tan hα0 hα1
      (uIcc_subset_Ioo_pi_div_two ha hb hθ))
    (intervalIntegrable_secDeltaRatio_zpow_mul_tan hα0.le hα1 (-3) ha hb)

/-- Derivative for the $n = -2$ second family seed ($0 < \alpha < 1$). -/
lemma hasDerivAt_secDeltaRatio_neg_two_mul_tan {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (fun t ↦ -Real.log (deltaFactor α t) / α ^ 2)
      (secDeltaRatio α θ ^ (-2 : ℤ) * (Real.sin θ / Real.cos θ)) θ := by
  have hdpos := (deltaFactor_pos hα0.le hα1 θ).ne'
  have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'
  refine ((((hasDerivAt_deltaFactor hα0.le hα1 θ).log hdpos).neg).div_const (α ^ 2)).congr_deriv ?_
  rw [secDeltaRatio_def, show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, div_pow, inv_div]
  field_simp [hα0.ne', hdpos, hcos]

/-- Second family $n = -2$ seed integral for $0 < \alpha < 1$. -/
theorem integral_secDeltaRatio_neg_two_mul_tan {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    ∫ θ in a..b, secDeltaRatio α θ ^ (-2 : ℤ) * (Real.sin θ / Real.cos θ) =
      -Real.log (deltaFactor α b) / α ^ 2 - (-Real.log (deltaFactor α a) / α ^ 2) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hθ ↦ hasDerivAt_secDeltaRatio_neg_two_mul_tan hα0 hα1
      (uIcc_subset_Ioo_pi_div_two ha hb hθ))
    (intervalIntegrable_secDeltaRatio_zpow_mul_tan hα0.le hα1 (-2) ha hb)

/-- Derivative for the $n = -1$ second family seed ($0 < \alpha < 1$). -/
lemma hasDerivAt_secDeltaRatio_neg_one_mul_tan {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (fun t ↦ -Real.log (α * Real.cos t + deltaFactor α t) / α)
      (secDeltaRatio α θ ^ (-1 : ℤ) * (Real.sin θ / Real.cos θ)) θ := by
  have hdpos := (deltaFactor_pos hα0.le hα1 θ).ne'
  have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'
  refine ((hasDerivAt_log_mul_cos_add_deltaFactor hα0.le hα1 hθ).neg.div_const α).congr_deriv ?_
  rw [secDeltaRatio_def, zpow_neg_one, inv_div]; field_simp [hα0.ne', hdpos, hcos]

/-- Second family $n = -1$ seed integral for $0 < \alpha < 1$. -/
theorem integral_secDeltaRatio_neg_one_mul_tan {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    ∫ θ in a..b, secDeltaRatio α θ ^ (-1 : ℤ) * (Real.sin θ / Real.cos θ) =
      -Real.log (α * Real.cos b + deltaFactor α b) / α -
        (-Real.log (α * Real.cos a + deltaFactor α a) / α) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hθ ↦ hasDerivAt_secDeltaRatio_neg_one_mul_tan hα0 hα1
      (uIcc_subset_Ioo_pi_div_two ha hb hθ))
    (intervalIntegrable_secDeltaRatio_zpow_mul_tan hα0.le hα1 (-1) ha hb)

/-- Derivative for the $n = 0$ second family seed ($0 \le \alpha < 1$). -/
lemma hasDerivAt_secDeltaRatio_zero_mul_tan (α : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (fun t ↦ -Real.log (Real.cos t))
      (secDeltaRatio α θ ^ (0 : ℤ) * (Real.sin θ / Real.cos θ)) θ := by
  have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'
  refine ((Real.hasDerivAt_cos θ).log hcos).neg.congr_deriv ?_
  rw [zpow_zero, one_mul]; ring

/-- Second family $n = 0$ seed integral for $0 \le \alpha < 1$. -/
theorem integral_secDeltaRatio_zero_mul_tan {α a b : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    ∫ θ in a..b, secDeltaRatio α θ ^ (0 : ℤ) * (Real.sin θ / Real.cos θ) =
      -Real.log (Real.cos b) - (-Real.log (Real.cos a)) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hθ ↦ hasDerivAt_secDeltaRatio_zero_mul_tan α (uIcc_subset_Ioo_pi_div_two ha hb hθ))
    (intervalIntegrable_secDeltaRatio_zpow_mul_tan hα0 hα1 0 ha hb)

/-- Derivative for the $n = -3$ second family seed at $\alpha = 0$. -/
lemma hasDerivAt_secDeltaRatio_zero_neg_three_mul_tan {θ : ℝ}
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (fun t ↦ -Real.cos t ^ 3 / 3)
      (secDeltaRatio 0 θ ^ (-3 : ℤ) * (Real.sin θ / Real.cos θ)) θ := by
  have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'
  refine (((Real.hasDerivAt_cos θ).pow 3).neg.div_const 3).congr_deriv ?_
  rw [secDeltaRatio_def, deltaFactor_zero_left, show (-3 : ℤ) = -(3 : ℕ) by rfl,
    zpow_neg, zpow_natCast, div_pow, one_pow, inv_div]
  field_simp [hcos]; ring

/-- Second family $n = -3$ seed integral at $\alpha = 0$. -/
theorem integral_secDeltaRatio_zero_neg_three_mul_tan {a b : ℝ}
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    ∫ θ in a..b, secDeltaRatio 0 θ ^ (-3 : ℤ) * (Real.sin θ / Real.cos θ) =
      -Real.cos b ^ 3 / 3 - (-Real.cos a ^ 3 / 3) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hθ ↦ hasDerivAt_secDeltaRatio_zero_neg_three_mul_tan
      (uIcc_subset_Ioo_pi_div_two ha hb hθ))
    (intervalIntegrable_secDeltaRatio_zpow_mul_tan le_rfl zero_lt_one (-3) ha hb)

/-- Derivative for the $n = -2$ second family seed at $\alpha = 0$. -/
lemma hasDerivAt_secDeltaRatio_zero_neg_two_mul_tan {θ : ℝ}
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (fun t ↦ Real.sin t ^ 2 / 2)
      (secDeltaRatio 0 θ ^ (-2 : ℤ) * (Real.sin θ / Real.cos θ)) θ := by
  have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'
  refine (((Real.hasDerivAt_sin θ).pow 2).div_const 2).congr_deriv ?_
  rw [secDeltaRatio_def, deltaFactor_zero_left, show (-2 : ℤ) = -(2 : ℕ) by rfl,
    zpow_neg, zpow_natCast, div_pow, one_pow, inv_div]
  field_simp [hcos]; ring

/-- Second family $n = -2$ seed integral at $\alpha = 0$. -/
theorem integral_secDeltaRatio_zero_neg_two_mul_tan {a b : ℝ}
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    ∫ θ in a..b, secDeltaRatio 0 θ ^ (-2 : ℤ) * (Real.sin θ / Real.cos θ) =
      Real.sin b ^ 2 / 2 - Real.sin a ^ 2 / 2 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hθ ↦ hasDerivAt_secDeltaRatio_zero_neg_two_mul_tan (uIcc_subset_Ioo_pi_div_two ha hb hθ))
    (intervalIntegrable_secDeltaRatio_zpow_mul_tan le_rfl zero_lt_one (-2) ha hb)

/-- Derivative for the $n = -1$ second family seed at $\alpha = 0$. -/
lemma hasDerivAt_secDeltaRatio_zero_neg_one_mul_tan {θ : ℝ}
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (fun t ↦ -Real.cos t)
      (secDeltaRatio 0 θ ^ (-1 : ℤ) * (Real.sin θ / Real.cos θ)) θ := by
  have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'
  refine (Real.hasDerivAt_cos θ).neg.congr_deriv ?_
  rw [secDeltaRatio_def, deltaFactor_zero_left, zpow_neg_one, inv_div]; field_simp [hcos]

/-- Second family $n = -1$ seed integral at $\alpha = 0$. -/
theorem integral_secDeltaRatio_zero_neg_one_mul_tan {a b : ℝ}
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    ∫ θ in a..b, secDeltaRatio 0 θ ^ (-1 : ℤ) * (Real.sin θ / Real.cos θ) =
      -Real.cos b - (-Real.cos a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hθ ↦ hasDerivAt_secDeltaRatio_zero_neg_one_mul_tan (uIcc_subset_Ioo_pi_div_two ha hb hθ))
    (intervalIntegrable_secDeltaRatio_zpow_mul_tan le_rfl zero_lt_one (-1) ha hb)

end

end Papers.arxiv_1902_05501
