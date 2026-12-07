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

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polynomial Exponential Approximations and Chebyshev Economization

Formalizes the complex exponential polynomial approximation theory of Section 3.1 (Eq. (9),
`equ:exp:approx`) and Section 3.3 (`sec:analysis:exp`, lines 825–851) of Michael Carley,
*"Closed-form evaluation of potential integrals in the Boundary Element Method"*
(`arXiv:1902.05501v1`):

* **Truncated Taylor series (`taylorExpCoeff`, `norm_cexp_sub_taylorExp_le`,
  `tendsto_taylorExp_bound_atTop`)**: uniform error bound
  $\|e^{i x} - \sum_{q=0}^Q \frac{i^q}{q!} x^q\| \le \frac{M^{Q+1}}{(Q+1)!} e^M$ on $[0, M]$
  and convergence to $0$ as $Q \to \infty$.
* **Real $\cos/\sin$ splitting (`norm_cexp_sub_poly_of_cos_sin_le`)**: combining real degree-`Q`
  polynomial approximations of $\cos x$ and $\sin x$ into a complex polynomial approximation of
  $e^{i x}$ with additive error bound $\varepsilon_c + \varepsilon_s$.
* **Acton's Chebyshev economization (`abs_eval_T_le_one`, `chebyshevEconPoly`,
  `natDegree_chebyshevEconPoly_le`, `abs_sub_chebyshevEconPoly_le`,
  `exists_chebyshevEcon_cos_sin_cexp_le`)**: constructive conversion of degree-`N` polynomial
  approximations of $\cos x$ and $\sin x$ on $[0, M]$ into shifted Chebyshev expansions and
  economized degree-`≤ Q` approximations of $e^{i x}$ (`acton90`, pp. 291–296).
-/

public section

namespace Papers.arxiv_1902_05501

open Filter MeasureTheory Set
open scoped Real Topology

/-- Taylor polynomial coefficients $e_q = i^q / q!$ of $\exp(i x)$ (Eq. (9), `equ:exp:approx`). -/
noncomputable def taylorExpCoeff (q : ℕ) : ℂ :=
  Complex.I ^ q / (Nat.factorial q : ℂ)

lemma taylorExpCoeff_def (q : ℕ) :
    taylorExpCoeff q = Complex.I ^ q / (Nat.factorial q : ℂ) := by rfl

private lemma continuous_taylor_real_sum :
    ∀ (n : ℕ), Continuous (fun y : ℝ ↦ ∑ m ∈ Finset.range n, y ^ m / (Nat.factorial m : ℝ))
  | 0 => by simp [continuous_const]
  | n + 1 =>
      ((continuous_taylor_real_sum n).add ((continuous_id.pow n).div_const _)).congr
        fun y ↦ (Finset.sum_range_succ (fun m ↦ y ^ m / (Nat.factorial m : ℝ)) n).symm

private lemma hasDerivAt_taylor_real_sum :
    ∀ (n : ℕ) (y : ℝ),
      HasDerivAt (fun t : ℝ ↦ ∑ m ∈ Finset.range (n + 1), t ^ m / (Nat.factorial m : ℝ))
        (∑ m ∈ Finset.range n, y ^ m / (Nat.factorial m : ℝ)) y
  | 0, y => by simpa using hasDerivAt_const y (1 : ℝ)
  | n + 1, y => by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
          (((n + 1 : ℕ) : ℝ) * y ^ n / (Nat.factorial (n + 1) : ℝ)) y :=
        (hasDerivAt_pow (n + 1) y).div_const _
      have hfac : (((n + 1 : ℕ) : ℝ) * y ^ n / (Nat.factorial (n + 1) : ℝ)) =
          y ^ n / (Nat.factorial n : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        field_simp [hn1]
      rw [hfac] at hp
      exact (((hasDerivAt_taylor_real_sum n y).add hp).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦
          Finset.sum_range_succ (fun m ↦ t ^ m / (Nat.factorial m : ℝ)) (n + 1))).congr_deriv
        (Finset.sum_range_succ (fun m ↦ y ^ m / (Nat.factorial m : ℝ)) n).symm

private lemma real_exp_sub_sum_le :
    ∀ (n : ℕ) {x : ℝ}, 0 ≤ x →
      Real.exp x - ∑ m ∈ Finset.range n, x ^ m / (Nat.factorial m : ℝ) ≤
        x ^ n / (Nat.factorial n : ℝ) * Real.exp x
  | 0, x, _ => by simp
  | n + 1, x, hx0 => by
    have hcont_lhs : Continuous (fun y : ℝ ↦
        Real.exp y - ∑ m ∈ Finset.range n, y ^ m / (Nat.factorial m : ℝ)) :=
      Real.continuous_exp.sub (continuous_taylor_real_sum n)
    have hftc :
        ∫ y in (0 : ℝ)..x, (Real.exp y - ∑ m ∈ Finset.range n, y ^ m / (Nat.factorial m : ℝ)) =
          Real.exp x - ∑ m ∈ Finset.range (n + 1), x ^ m / (Nat.factorial m : ℝ) := by
      have hd : ∀ y ∈ uIcc (0 : ℝ) x,
          HasDerivAt
            (fun t : ℝ ↦ Real.exp t - ∑ m ∈ Finset.range (n + 1), t ^ m / (Nat.factorial m : ℝ))
            (Real.exp y - ∑ m ∈ Finset.range n, y ^ m / (Nat.factorial m : ℝ)) y := fun y _ ↦
        (Real.hasDerivAt_exp y).sub (hasDerivAt_taylor_real_sum n y)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_lhs.intervalIntegrable 0 x)]
      simp [Finset.sum_range_succ']
    have hrhs :
        ∫ y in (0 : ℝ)..x, y ^ n / (Nat.factorial n : ℝ) * Real.exp x =
          x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) * Real.exp x := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_pow,
        zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hn1]; push_cast; ring
    rw [← hftc, ← hrhs]
    refine intervalIntegral.integral_mono_on hx0
      (hcont_lhs.intervalIntegrable 0 x)
      ((((continuous_id.pow n).div_const _).mul continuous_const).intervalIntegrable 0 x)
      fun y hy ↦ ?_
    exact (real_exp_sub_sum_le n hy.1).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy.2)
        (div_nonneg (pow_nonneg hy.1 _) (Nat.cast_nonneg _)))

/-- Uniform remainder bound for the $Q$-th Taylor polynomial of $e^{i x}$ on $[0, M]$
(`sec:analysis:exp`, line 829):
$\|e^{i x} - \sum_{q=0}^Q \frac{i^q}{q!} x^q\| \le \frac{M^{Q+1}}{(Q+1)!} e^M$. -/
theorem norm_cexp_sub_taylorExp_le {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) (Q : ℕ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) -
      ∑ q ∈ Finset.range (Q + 1), taylorExpCoeff q * (x : ℂ) ^ q‖ ≤
      M ^ (Q + 1) / (Nat.factorial (Q + 1) : ℝ) * Real.exp M := by
  have hsum : ∑ q ∈ Finset.range (Q + 1), taylorExpCoeff q * (x : ℂ) ^ q =
      ∑ q ∈ Finset.range (Q + 1), (Complex.I * (x : ℂ)) ^ q / (Nat.factorial q : ℂ) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [taylorExpCoeff_def, mul_pow]; ring
  rw [hsum]
  have hbound := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (Complex.I * (x : ℂ)) (Q + 1)
  have hnorm : ‖Complex.I * (x : ℂ)‖ = x := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
  rw [hnorm] at hbound
  have hM : 0 ≤ M := le_trans hx0 hxM
  calc ‖Complex.exp (Complex.I * (x : ℂ)) -
        ∑ m ∈ Finset.range (Q + 1), (Complex.I * (x : ℂ)) ^ m / (Nat.factorial m : ℂ)‖
      ≤ Real.exp x - ∑ m ∈ Finset.range (Q + 1), x ^ m / (Nat.factorial m : ℝ) := hbound
    _ ≤ x ^ (Q + 1) / (Nat.factorial (Q + 1) : ℝ) * Real.exp x :=
        real_exp_sub_sum_le (Q + 1) hx0
    _ ≤ M ^ (Q + 1) / (Nat.factorial (Q + 1) : ℝ) * Real.exp M := by
        gcongr

/-- Convergence of the Taylor exponential remainder bound to $0$ as $Q \to \infty$. -/
theorem tendsto_taylorExp_bound_atTop (M : ℝ) :
    Tendsto (fun Q : ℕ ↦ M ^ (Q + 1) / (Nat.factorial (Q + 1) : ℝ) * Real.exp M)
      atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ M ^ n / (Nat.factorial n : ℝ)) atTop (nhds 0) :=
    (Real.summable_pow_div_factorial M).tendsto_atTop_zero
  have h2 := (h1.comp (tendsto_add_atTop_nat 1)).mul_const (Real.exp M)
  simpa using h2

/-- **Complex exponential approximation from real $\cos/\sin$ polynomial approximations**
(Eq. (9) `equ:exp:approx`, lines 577–579 & Section 3.3 `sec:analysis:exp`, lines 839–844):
if $e_q = c_q + i s_q$ where $| \cos x - \sum_{q=0}^Q c_q x^q | \le \varepsilon_c$ and
$| \sin x - \sum_{q=0}^Q s_q x^q | \le \varepsilon_s$, then
$\| e^{i x} - \sum_{q=0}^Q e_q x^q \| \le \varepsilon_c + \varepsilon_s$. -/
theorem norm_cexp_sub_poly_of_cos_sin_le {c s : ℕ → ℝ} {x ε_c ε_s : ℝ} (Q : ℕ)
    (hc : |Real.cos x - ∑ q ∈ Finset.range (Q + 1), c q * x ^ q| ≤ ε_c)
    (hs : |Real.sin x - ∑ q ∈ Finset.range (Q + 1), s q * x ^ q| ≤ ε_s) :
    ‖Complex.exp (Complex.I * (x : ℂ)) -
      ∑ q ∈ Finset.range (Q + 1), ((c q : ℂ) + Complex.I * (s q : ℂ)) * (x : ℂ) ^ q‖ ≤
      ε_c + ε_s := by
  have hexp : Complex.exp (Complex.I * (x : ℂ)) =
      (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I]; simp [mul_comm]
  have hsum :
      ∑ q ∈ Finset.range (Q + 1), ((c q : ℂ) + Complex.I * (s q : ℂ)) * (x : ℂ) ^ q =
        ((∑ q ∈ Finset.range (Q + 1), c q * x ^ q : ℝ) : ℂ) +
          Complex.I * ((∑ q ∈ Finset.range (Q + 1), s q * x ^ q : ℝ) : ℂ) := by
    push_cast
    simp only [add_mul]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  have hdiff :
      ((Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ)) -
        (((∑ q ∈ Finset.range (Q + 1), c q * x ^ q : ℝ) : ℂ) +
          Complex.I * ((∑ q ∈ Finset.range (Q + 1), s q * x ^ q : ℝ) : ℂ)) =
        ((Real.cos x - ∑ q ∈ Finset.range (Q + 1), c q * x ^ q : ℝ) : ℂ) +
          Complex.I * ((Real.sin x - ∑ q ∈ Finset.range (Q + 1), s q * x ^ q : ℝ) : ℂ) := by
    push_cast; ring
  rw [hexp, hsum, hdiff]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact add_le_add hc hs

/-- Uniform unit bound for Chebyshev polynomials of the first kind on $[-1, 1]$:
$|T_d(u)| \le 1$. -/
theorem abs_eval_T_le_one (d : ℕ) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ d).eval u| ≤ 1 := by
  have hcos : Real.cos (Real.arccos u) = u := Real.cos_arccos hu.1 hu.2
  rw [← hcos, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

private lemma exists_chebyshev_expansion :
    ∀ (N : ℕ) (p : Polynomial ℝ), p.natDegree ≤ N →
      ∃ c : Fin (N + 1) → ℝ,
        p = ∑ j : Fin (N + 1), Polynomial.C (c j) * Polynomial.Chebyshev.T ℝ j
  | 0, p, hp => by
      refine ⟨fun _ ↦ p.coeff 0, ?_⟩
      rw [Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, Polynomial.Chebyshev.T_zero, mul_one]
      exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
  | N + 1, p, hp => by
      let d : ℕ := N + 1
      have hdegT : (Polynomial.Chebyshev.T ℝ d).natDegree = d := by simp
      have hleadT : (Polynomial.Chebyshev.T ℝ d).coeff d ≠ 0 := by
        have h : (Polynomial.Chebyshev.T ℝ d).leadingCoeff ≠ 0 := by
          rw [Polynomial.Chebyshev.leadingCoeff_T]; positivity
        rwa [Polynomial.leadingCoeff, hdegT] at h
      let a : ℝ := p.coeff d / (Polynomial.Chebyshev.T ℝ d).coeff d
      let p' : Polynomial ℝ := p - Polynomial.C a * Polynomial.Chebyshev.T ℝ d
      have hp' : p'.natDegree ≤ N := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro m hm
        have hm' : N + 1 ≤ m := hm
        rcases eq_or_lt_of_le hm' with rfl | hgt
        · simp only [p', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          exact sub_eq_zero.mpr (div_mul_cancel₀ _ (by simpa [d] using hleadT)).symm
        · have hp0 : p.coeff m = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hgt)
          have hT0 : (Polynomial.Chebyshev.T ℝ d).coeff m = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdegT]; exact hgt)
          simp [p', hp0, hT0]
      obtain ⟨c', hc'⟩ := exists_chebyshev_expansion N p' hp'
      refine ⟨Fin.snoc c' a, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]
      rw [← hc']
      dsimp only [p', d]
      ring

/-- Shifted Chebyshev economized polynomial of degree `≤ Q` on $[0, M]$ (`acton90`, pp. 291–296;
`sec:analysis:exp` lines 839–851). -/
noncomputable def chebyshevEconPoly (M : ℝ) (c : ℕ → ℝ) (Q : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (Q + 1),
    Polynomial.C (c j) *
      (Polynomial.Chebyshev.T ℝ j).comp (Polynomial.C (2 / M) * Polynomial.X - 1)

lemma chebyshevEconPoly_def (M : ℝ) (c : ℕ → ℝ) (Q : ℕ) :
    chebyshevEconPoly M c Q =
      ∑ j ∈ Finset.range (Q + 1),
        Polynomial.C (c j) *
          (Polynomial.Chebyshev.T ℝ j).comp (Polynomial.C (2 / M) * Polynomial.X - 1) := by rfl

lemma natDegree_chebyshevEconPoly_le (M : ℝ) (c : ℕ → ℝ) (Q : ℕ) :
    (chebyshevEconPoly M c Q).natDegree ≤ Q := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hjQ : j ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_comp_le).trans ?_
  have hT : (Polynomial.Chebyshev.T ℝ j).natDegree = j := by simp
  have hlin : (Polynomial.C (2 / M) * Polynomial.X - 1).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    exact max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp)
  exact (Nat.mul_le_mul_left _ hlin).trans (by simpa [hT] using hjQ)

/-- **Acton's Chebyshev economization truncation bound on $[0, M]$** (`sec:analysis:exp`,
lines 839–851): truncating a Chebyshev expansion of degree `N` on $[0, M]$ to degree `Q ≤ N`
incurs uniform error at most the sum of the discarded Chebyshev coefficients
$\sum_{j=Q+1}^N |c_j|$. -/
theorem abs_sub_chebyshevEconPoly_le {M : ℝ} (hM : 0 < M) {p : Polynomial ℝ}
    {c : ℕ → ℝ} {Q N : ℕ} (hQN : Q ≤ N)
    (hp : ∀ x ∈ Icc (0 : ℝ) M,
      p.eval x =
        ∑ j ∈ Finset.range (N + 1), c j * (Polynomial.Chebyshev.T ℝ j).eval (2 / M * x - 1)) :
    ∀ x ∈ Icc (0 : ℝ) M,
      |p.eval x - (chebyshevEconPoly M c Q).eval x| ≤
        ∑ j ∈ Finset.Ico (Q + 1) (N + 1), |c j| := by
  intro x hx
  have hu : 2 / M * x - 1 ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> [nlinarith [div_nonneg zero_le_two hM.le, hx.1];
      nlinarith [show 2 / M * x ≤ 2 by rw [div_mul_eq_mul_div, div_le_iff₀ hM]; linarith [hx.2]]]
  have hecon : (chebyshevEconPoly M c Q).eval x =
      ∑ j ∈ Finset.range (Q + 1), c j * (Polynomial.Chebyshev.T ℝ j).eval (2 / M * x - 1) := by
    simp only [chebyshevEconPoly, ← Polynomial.coe_evalRingHom, map_sum]; simp
  have hsdiff : Finset.range (N + 1) \ Finset.range (Q + 1) = Finset.Ico (Q + 1) (N + 1) := by
    ext j; simp; omega
  rw [hp x hx, hecon, ← Finset.sum_sdiff (Finset.range_mono (Nat.succ_le_succ hQN)),
    hsdiff, add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_eval_T_le_one j hu)

/-- **Constructive Chebyshev economization for $\exp(i x)$** (`sec:analysis:exp`, lines 839–851):
given any degree-`N` polynomial approximations `p_c, p_s` of $\cos x$ and $\sin x$ on $[0, M]$
with errors $\le \varepsilon_c, \varepsilon_s$ and any economized order $Q \le N$, there exist
Chebyshev expansions `c, s` of `p_c, p_s` such that the economized polynomials
`q_c = chebyshevEconPoly M c Q`, `q_s = chebyshevEconPoly M s Q` have `natDegree ≤ Q` and yield
a degree-`≤ Q` complex polynomial approximating $\exp(i x)$ on $[0, M]$ within
$\varepsilon_c + \varepsilon_s + \sum_{j=Q+1}^N (|c_j| + |s_j|)$. -/
theorem exists_chebyshevEcon_cos_sin_cexp_le {M ε_c ε_s : ℝ} (hM : 0 < M)
    {p_c p_s : Polynomial ℝ} {Q N : ℕ} (hQN : Q ≤ N)
    (hpc_deg : p_c.natDegree ≤ N) (hps_deg : p_s.natDegree ≤ N)
    (hc : ∀ x ∈ Icc (0 : ℝ) M, |Real.cos x - p_c.eval x| ≤ ε_c)
    (hs : ∀ x ∈ Icc (0 : ℝ) M, |Real.sin x - p_s.eval x| ≤ ε_s) :
    ∃ (c s : ℕ → ℝ),
      let q_c := chebyshevEconPoly M c Q
      let q_s := chebyshevEconPoly M s Q
      chebyshevEconPoly M c N = p_c ∧ chebyshevEconPoly M s N = p_s ∧
      q_c.natDegree ≤ Q ∧ q_s.natDegree ≤ Q ∧
        ∀ x ∈ Icc (0 : ℝ) M,
          ‖Complex.exp (Complex.I * (x : ℂ)) -
            ∑ q ∈ Finset.range (Q + 1),
              ((q_c.coeff q : ℂ) + Complex.I * (q_s.coeff q : ℂ)) * (x : ℂ) ^ q‖ ≤
            ε_c + ε_s + ∑ j ∈ Finset.Ico (Q + 1) (N + 1), (|c j| + |s j|) := by
  let L : Polynomial ℝ := Polynomial.C (M / 2) * (Polynomial.X + 1)
  let L_inv : Polynomial ℝ := Polynomial.C (2 / M) * Polynomial.X - 1
  have hL_deg : L.natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hL_comp : L.comp L_inv = Polynomial.X := by
    simp only [L, L_inv, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.one_comp]
    rw [sub_add_cancel, ← mul_assoc, ← Polynomial.C_mul]
    have hM2 : M / 2 * (2 / M) = 1 := by field_simp [hM.ne']
    rw [hM2, Polynomial.C_1, one_mul]
  have hexpand : ∀ (p : Polynomial ℝ), p.natDegree ≤ N →
      ∃ c : ℕ → ℝ, chebyshevEconPoly M c N = p := fun p hp_deg ↦ by
    obtain ⟨cF, hcF⟩ := exists_chebyshev_expansion N (p.comp L)
      ((Polynomial.natDegree_comp_le).trans ((Nat.mul_le_mul hp_deg hL_deg).trans_eq (mul_one N)))
    let c : ℕ → ℝ := fun j ↦ if h : j < N + 1 then cF ⟨j, h⟩ else 0
    refine ⟨c, ?_⟩
    have hcomp :
        p = (∑ j : Fin (N + 1), Polynomial.C (cF j) * Polynomial.Chebyshev.T ℝ j).comp L_inv := by
      rw [← hcF, Polynomial.comp_assoc, hL_comp, Polynomial.comp_X]
    rw [hcomp, Polynomial.sum_comp, chebyshevEconPoly_def,
      ← Fin.sum_univ_eq_sum_range (fun j ↦
        Polynomial.C (c j) * (Polynomial.Chebyshev.T ℝ j).comp L_inv) (N + 1)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp]
    dsimp only [c]
    split
    · rfl
    · exact absurd j.isLt ‹_›
  obtain ⟨c, hc_eq⟩ := hexpand p_c hpc_deg
  obtain ⟨s, hs_eq⟩ := hexpand p_s hps_deg
  have hrep_c : ∀ x ∈ Icc (0 : ℝ) M,
      p_c.eval x =
        ∑ j ∈ Finset.range (N + 1), c j * (Polynomial.Chebyshev.T ℝ j).eval (2 / M * x - 1) := by
    intro x _
    rw [← hc_eq, chebyshevEconPoly_def]
    simp only [← Polynomial.coe_evalRingHom, map_sum]; simp
  have hrep_s : ∀ x ∈ Icc (0 : ℝ) M,
      p_s.eval x =
        ∑ j ∈ Finset.range (N + 1), s j * (Polynomial.Chebyshev.T ℝ j).eval (2 / M * x - 1) := by
    intro x _
    rw [← hs_eq, chebyshevEconPoly_def]
    simp only [← Polynomial.coe_evalRingHom, map_sum]; simp
  refine ⟨c, s, hc_eq, hs_eq,
    natDegree_chebyshevEconPoly_le M c Q, natDegree_chebyshevEconPoly_le M s Q, fun x hx ↦ ?_⟩
  let q_c := chebyshevEconPoly M c Q
  let q_s := chebyshevEconPoly M s Q
  have hc_q : |Real.cos x - ∑ q ∈ Finset.range (Q + 1), q_c.coeff q * x ^ q| ≤
      ε_c + ∑ j ∈ Finset.Ico (Q + 1) (N + 1), |c j| := by
    rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_chebyshevEconPoly_le M c Q))]
    exact (abs_sub_le _ _ _).trans
      (add_le_add (hc x hx) (abs_sub_chebyshevEconPoly_le hM hQN hrep_c x hx))
  have hs_q : |Real.sin x - ∑ q ∈ Finset.range (Q + 1), q_s.coeff q * x ^ q| ≤
      ε_s + ∑ j ∈ Finset.Ico (Q + 1) (N + 1), |s j| := by
    rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_chebyshevEconPoly_le M s Q))]
    exact (abs_sub_le _ _ _).trans
      (add_le_add (hs x hx) (abs_sub_chebyshevEconPoly_le hM hQN hrep_s x hx))
  refine (norm_cexp_sub_poly_of_cos_sin_le Q hc_q hs_q).trans_eq ?_
  rw [Finset.sum_add_distrib]; ring

end Papers.arxiv_1902_05501
