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

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Nat.Choose.Sum

/-!
# Closed-Form Bounding Integrals for the Matérn Cluster Process

This file establishes the exact closed-form interval-integral identities used to derive the
upper and lower CDF bounds for the contact distance and nearest-neighbor distance of an
$n$-dimensional Matérn cluster process under standard Lean axioms.

## Main declarations

- `intervalIntegral_exp_neg_mul_sub_mul_pow`: closed-form evaluation of
  `n * ∫ x in u..v, Real.exp (-c * (b - x)) * x ^ (n - 1)` via factorial telescoping.
- `intervalIntegral_exp_neg_mul_sub_mul_pow_rpow`: real-exponent variant of the same identity
  for `0 < c`.
- `intervalIntegral_ub_contact`, `intervalIntegral_ub_nnd`: specializations to the upper-bound
  integration intervals `[|r - rd|, r + rd]` and `[|r - rd|, rd]`.
- `intervalIntegral_exp_neg_mul_sub_pow_mul_pow`: closed-form evaluation of
  `n * ∫ x in u..v, Real.exp (-δ * (b - x) ^ n) * x ^ (n - 1)` in terms of the lower
  incomplete gamma function `TauCeti.lowerIncompleteGamma`.
- `intervalIntegral_lb_contact`, `intervalIntegral_lb_nnd`: specializations to the lower-bound
  integration intervals `[|r - rd|, r + rd]` and `[|r - rd|, rd]`.

## Source correspondence (`arXiv:1909.11422v3`)

- Upper-bound exponential-power factorial integral: Appendix B, Eq. (4) in Theorem 2, and
  Appendix D for Theorem 5.
- Lower-bound incomplete-gamma integral: Appendix B, Eq. (5) in Theorem 2, and Appendix D
  for Theorem 5.

## Formalization Notes

None.
-/

namespace Papers.arxiv_1909_11422

public section

/-! ### Exponential-power factorial integrals -/

private noncomputable def expPowCoeff (n : ℕ) (c : ℝ) (k : ℕ) : ℝ :=
  ((-1 : ℝ) ^ (n - 1 - k) / (k.factorial : ℝ)) * c ^ ((k : ℤ) - (n : ℤ))

private noncomputable def expPowAntideriv (n : ℕ) (c b x : ℝ) : ℝ :=
  (n.factorial : ℝ) * ∑ k ∈ Finset.range n,
    expPowCoeff n c k * x ^ k * Real.exp (-c * (b - x))

private lemma hasDerivAt_expPowAntideriv
    {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c ≠ 0) (b x : ℝ) :
    HasDerivAt (expPowAntideriv n c b)
      ((n : ℝ) * Real.exp (-c * (b - x)) * x ^ (n - 1)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ -c * (b - y)) c x := by
    simpa [mul_neg, neg_neg] using (((hasDerivAt_id x).const_sub b).const_mul (-c))
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-c * (b - y)))
      (Real.exp (-c * (b - x)) * c) x := hlin.exp
  have hterm : ∀ k ∈ Finset.range n,
      HasDerivAt (fun y : ℝ ↦ expPowCoeff n c k * y ^ k * Real.exp (-c * (b - y)))
        (expPowCoeff n c k * ((k : ℝ) * x ^ (k - 1)) * Real.exp (-c * (b - x)) +
          expPowCoeff n c k * x ^ k * (Real.exp (-c * (b - x)) * c)) x := fun k _ ↦
    (((hasDerivAt_pow k x).const_mul (expPowCoeff n c k)).mul hexp)
  have hsum : HasDerivAt (expPowAntideriv n c b)
      ((n.factorial : ℝ) * ∑ k ∈ Finset.range n,
        (expPowCoeff n c k * ((k : ℝ) * x ^ (k - 1)) * Real.exp (-c * (b - x)) +
          expPowCoeff n c k * x ^ k * (Real.exp (-c * (b - x)) * c))) x := by
    change HasDerivAt (fun y : ℝ ↦ (n.factorial : ℝ) * ∑ k ∈ Finset.range n,
        expPowCoeff n c k * y ^ k * Real.exp (-c * (b - y))) _ x
    exact (HasDerivAt.fun_sum hterm).const_mul (n.factorial : ℝ)
  refine hsum.congr_deriv ?_
  set m : ℕ := n - 1
  have hmn : m + 1 = n := Nat.sub_add_cancel hn
  have hzero : expPowCoeff n c 0 * (((0 : ℕ) : ℝ) * x ^ (0 - 1)) *
      Real.exp (-c * (b - x)) = 0 := by
    simp
  have hcancel : ∀ j ∈ Finset.range m,
      expPowCoeff n c (j + 1) * (((j + 1 : ℕ) : ℝ) * x ^ (j + 1 - 1)) *
        Real.exp (-c * (b - x)) =
      -(expPowCoeff n c j * x ^ j * (Real.exp (-c * (b - x)) * c)) := by
    intro j hj
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hpow_neg : (-1 : ℝ) ^ (n - 1 - (j + 1)) = -((-1 : ℝ) ^ (n - 1 - j)) := by
      have hsub : n - 1 - j = (n - 1 - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    have hzpow : c ^ (((j + 1 : ℕ) : ℤ) - (n : ℤ)) = c ^ ((j : ℤ) - (n : ℤ)) * c := by
      have hexp_eq : (((j + 1 : ℕ) : ℤ) - (n : ℤ)) = ((j : ℤ) - (n : ℤ)) + 1 := by
        push_cast
        ring
      rw [hexp_eq, zpow_add_one₀ hc]
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have hfac : ((j + 1 : ℕ) : ℝ) / ((j + 1).factorial : ℝ) = 1 / (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp [hj1]
    simp only [expPowCoeff, Nat.add_sub_cancel]
    calc
      ((-1 : ℝ) ^ (n - 1 - (j + 1)) / ((j + 1).factorial : ℝ)) *
            c ^ (((j + 1 : ℕ) : ℤ) - (n : ℤ)) *
          (((j + 1 : ℕ) : ℝ) * x ^ j) * Real.exp (-c * (b - x))
          = ((-1 : ℝ) ^ (n - 1 - (j + 1))) *
              (((j + 1 : ℕ) : ℝ) / ((j + 1).factorial : ℝ)) *
              c ^ (((j + 1 : ℕ) : ℤ) - (n : ℤ)) * x ^ j * Real.exp (-c * (b - x)) := by
            ring
      _ = -((-1 : ℝ) ^ (n - 1 - j)) * (1 / (j.factorial : ℝ)) *
            (c ^ ((j : ℤ) - (n : ℤ)) * c) * x ^ j * Real.exp (-c * (b - x)) := by
          rw [hpow_neg, hfac, hzpow]
      _ = -(((-1 : ℝ) ^ (n - 1 - j) / (j.factorial : ℝ)) *
            c ^ ((j : ℤ) - (n : ℤ)) * x ^ j * (Real.exp (-c * (b - x)) * c)) := by
          ring
  have hlast : expPowCoeff n c m * x ^ m * (Real.exp (-c * (b - x)) * c) =
      (1 / (m.factorial : ℝ)) * Real.exp (-c * (b - x)) * x ^ m := by
    have hsub : n - 1 - m = 0 := by omega
    have hpow_z : ((m : ℤ) - (n : ℤ)) = -1 := by omega
    simp only [expPowCoeff, hsub, pow_zero, hpow_z, zpow_neg_one]
    calc
      (1 / (m.factorial : ℝ)) * c⁻¹ * x ^ m * (Real.exp (-c * (b - x)) * c)
          = (1 / (m.factorial : ℝ)) * (c⁻¹ * c) * Real.exp (-c * (b - x)) * x ^ m := by
            ring
      _ = (1 / (m.factorial : ℝ)) * Real.exp (-c * (b - x)) * x ^ m := by
          rw [inv_mul_cancel₀ hc, mul_one]
  rw [Finset.sum_add_distrib]
  conv_lhs =>
    arg 2; arg 1; arg 1; rw [← hmn]
  conv_lhs =>
    arg 2; arg 2; arg 1; rw [← hmn]
  rw [Finset.sum_range_succ', Finset.sum_range_succ, hzero, add_zero,
    Finset.sum_congr rfl hcancel, Finset.sum_neg_distrib, hlast]
  have hm_fac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hfac_n : (n.factorial : ℝ) = (n : ℝ) * (m.factorial : ℝ) := by
    conv_lhs => rw [← hmn, Nat.factorial_succ]
    push_cast [hmn]
    ring
  calc
    (n.factorial : ℝ) * (-∑ j ∈ Finset.range m,
          expPowCoeff n c j * x ^ j * (Real.exp (-c * (b - x)) * c) +
        (∑ j ∈ Finset.range m,
          expPowCoeff n c j * x ^ j * (Real.exp (-c * (b - x)) * c) +
          (1 / (m.factorial : ℝ)) * Real.exp (-c * (b - x)) * x ^ m))
        = (n.factorial : ℝ) * ((1 / (m.factorial : ℝ)) * Real.exp (-c * (b - x)) * x ^ m) := by
          ring
    _ = ((n : ℝ) * (m.factorial : ℝ)) *
          ((1 / (m.factorial : ℝ)) * Real.exp (-c * (b - x)) * x ^ (n - 1)) := by
        rw [hfac_n]
    _ = (n : ℝ) * Real.exp (-c * (b - x)) * x ^ (n - 1) := by
        field_simp [hm_fac]

/-- Closed-form evaluation of `n * ∫ x in u..v, exp (-c * (b - x)) * x ^ (n - 1)` for
`1 ≤ n` and `c ≠ 0` by factorial telescoping of its antiderivative. -/
theorem intervalIntegral_exp_neg_mul_sub_mul_pow
    {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c ≠ 0) (b u v : ℝ) :
    (n : ℝ) * ∫ x in u..v, Real.exp (-c * (b - x)) * x ^ (n - 1) =
      (n.factorial : ℝ) * ∑ k ∈ Finset.range n,
        ((-1 : ℝ) ^ (n - 1 - k) / (k.factorial : ℝ)) * c ^ ((k : ℤ) - (n : ℤ)) *
          (v ^ k * Real.exp (-c * (b - v)) - u ^ k * Real.exp (-c * (b - u))) := by
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ (n : ℝ) * Real.exp (-c * (b - x)) * x ^ (n - 1)) MeasureTheory.volume u v := by
    have hcont : Continuous (fun x : ℝ ↦ (n : ℝ) * Real.exp (-c * (b - x)) * x ^ (n - 1)) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id)))).mul (continuous_pow (n - 1))
    exact hcont.intervalIntegrable u v
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_expPowAntideriv hn hc b x) hint
  have hmul : (n : ℝ) * ∫ x in u..v, Real.exp (-c * (b - x)) * x ^ (n - 1) =
      ∫ x in u..v, (n : ℝ) * Real.exp (-c * (b - x)) * x ^ (n - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1 with x
    ring
  rw [hmul, hftc]
  simp only [expPowAntideriv, expPowCoeff, ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg ((n.factorial : ℝ) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  ring

/-- Real-exponent variant of `intervalIntegral_exp_neg_mul_sub_mul_pow` for `0 < c`. -/
theorem intervalIntegral_exp_neg_mul_sub_mul_pow_rpow
    {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) (b u v : ℝ) :
    (n : ℝ) * ∫ x in u..v, Real.exp (-c * (b - x)) * x ^ (n - 1) =
      (n.factorial : ℝ) * ∑ k ∈ Finset.range n,
        ((-1 : ℝ) ^ (n - 1 - k) / (k.factorial : ℝ)) * c ^ ((k : ℝ) - (n : ℝ)) *
          (v ^ k * Real.exp (-c * (b - v)) - u ^ k * Real.exp (-c * (b - u))) := by
  rw [intervalIntegral_exp_neg_mul_sub_mul_pow hn hc.ne' b u v]
  refine congrArg ((n.factorial : ℝ) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hrpow : c ^ ((k : ℤ) - (n : ℤ)) = c ^ ((k : ℝ) - (n : ℝ)) := by
    rw [← Real.rpow_intCast c ((k : ℤ) - (n : ℤ))]
    push_cast
    rfl
  rw [hrpow]

private lemma add_sub_abs_sub_eq_two_mul_min (r rd : ℝ) :
    r + rd - |r - rd| = 2 * min r rd := by
  rcases le_total r rd with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
    ring

/-- Specialization of `intervalIntegral_exp_neg_mul_sub_mul_pow_rpow` to the contact-distance
upper-bound interval `[|r - rd|, r + rd]`. -/
theorem intervalIntegral_ub_contact
    {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) (r rd : ℝ) :
    (n : ℝ) * ∫ x in |r - rd|..(r + rd), Real.exp (-c * (r + rd - x)) * x ^ (n - 1) =
      (n.factorial : ℝ) * ∑ k ∈ Finset.range n,
        ((-1 : ℝ) ^ (n - 1 - k) / (k.factorial : ℝ)) * c ^ ((k : ℝ) - (n : ℝ)) *
          ((r + rd) ^ k - |r - rd| ^ k * Real.exp (-c * (2 * min r rd))) := by
  rw [intervalIntegral_exp_neg_mul_sub_mul_pow_rpow hn hc (r + rd) |r - rd| (r + rd)]
  simp [add_sub_abs_sub_eq_two_mul_min]

/-- Specialization of `intervalIntegral_exp_neg_mul_sub_mul_pow_rpow` to the
nearest-neighbor-distance upper-bound interval `[|r - rd|, rd]`. -/
theorem intervalIntegral_ub_nnd
    {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) (r rd : ℝ) :
    (n : ℝ) * ∫ x in |r - rd|..rd, Real.exp (-c * (r + rd - x)) * x ^ (n - 1) =
      (n.factorial : ℝ) * ∑ k ∈ Finset.range n,
        ((-1 : ℝ) ^ (n - 1 - k) / (k.factorial : ℝ)) * c ^ ((k : ℝ) - (n : ℝ)) *
          (rd ^ k * Real.exp (-c * r) -
            |r - rd| ^ k * Real.exp (-c * (2 * min r rd))) := by
  rw [intervalIntegral_exp_neg_mul_sub_mul_pow_rpow hn hc (r + rd) |r - rd| rd]
  have hsub : r + rd - rd = r := by ring
  rw [hsub, add_sub_abs_sub_eq_two_mul_min]

/-! ### Power-exponential incomplete-gamma integrals -/

private noncomputable def gammaPowCoeff (n : ℕ) (δ b : ℝ) (i : ℕ) : ℝ :=
  (Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i * b ^ (n - 1 - i) *
    δ ^ (-(((i : ℝ) + 1) / (n : ℝ)))

private noncomputable def gammaPowAntideriv (n : ℕ) (δ b x : ℝ) : ℝ :=
  -∑ i ∈ Finset.range n,
    gammaPowCoeff n δ b i *
      TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ)) (δ * (b - x) ^ n)

private lemma continuous_gammaPowAntideriv (n : ℕ) (δ b : ℝ) :
    Continuous (gammaPowAntideriv n δ b) := by
  unfold gammaPowAntideriv
  fun_prop

private lemma hasDerivAt_gammaPowAntideriv
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) {b x : ℝ} (hxb : x < b) :
    HasDerivAt (gammaPowAntideriv n δ b)
      ((n : ℝ) * Real.exp (-δ * (b - x) ^ n) * x ^ (n - 1)) x := by
  set t : ℝ := b - x
  have ht : 0 < t := sub_pos.mpr hxb
  have hy : 0 < δ * t ^ n := mul_pos hδ (pow_pos ht n)
  have h_inner : HasDerivAt (fun z : ℝ ↦ δ * (b - z) ^ n)
      (-(n : ℝ) * δ * t ^ (n - 1)) x := by
    have hpow := ((hasDerivAt_id x).const_sub b).pow n
    refine (hpow.const_mul δ).congr_deriv ?_
    change δ * ((n : ℝ) * t ^ (n - 1) * (-1)) = -(n : ℝ) * δ * t ^ (n - 1)
    ring
  have hterm : ∀ i ∈ Finset.range n,
      HasDerivAt
        (fun z : ℝ ↦ gammaPowCoeff n δ b i *
          TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ)) (δ * (b - z) ^ n))
        (-((n : ℝ) * Real.exp (-δ * t ^ n) *
          ((-t) ^ i * b ^ (n - 1 - i) * ((Nat.choose (n - 1) i : ℝ))))) x := by
    intro i _
    set s : ℝ := ((i : ℝ) + 1) / (n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hs : 0 < s := div_pos (by positivity) hn_pos
    have hgamma := (TauCeti.hasDerivAt_lowerIncompleteGamma hs hy).comp x h_inner
    refine (hgamma.const_mul (gammaPowCoeff n δ b i)).congr_deriv ?_
    have hrpow_t : (t ^ n) ^ (s - 1) * t ^ (n - 1) = t ^ i := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hexp1 : (n : ℝ) * (s - 1) = (i : ℝ) + 1 - (n : ℝ) := by
        dsimp only [s]
        field_simp [hn_ne]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn, Nat.cast_one]
      rw [← Real.rpow_natCast t n, ← Real.rpow_mul ht.le, hexp1,
        ← Real.rpow_natCast t (n - 1), hcast, ← Real.rpow_add ht]
      have hexp2 : (i : ℝ) + 1 - (n : ℝ) + ((n : ℝ) - 1) = (i : ℝ) := by ring
      rw [hexp2, Real.rpow_natCast]
    have hrpow_d : δ ^ (-s) * (δ ^ (s - 1) * δ) = 1 := by
      conv_lhs => rhs; rhs; rw [← Real.rpow_one δ]
      rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
      have hexp0 : -s + (s - 1 + 1) = 0 := by ring
      rw [hexp0, Real.rpow_zero]
    have hneg_pow : (-1 : ℝ) ^ i * t ^ i = (-t) ^ i := by
      rw [← mul_pow]
      simp
    calc
      gammaPowCoeff n δ b i *
          (((δ * t ^ n) ^ (s - 1) * Real.exp (-(δ * t ^ n))) * (-(n : ℝ) * δ * t ^ (n - 1)))
          = (Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i * b ^ (n - 1 - i) *
              (δ ^ (-s) * (δ ^ (s - 1) * δ)) *
              ((t ^ n) ^ (s - 1) * t ^ (n - 1)) *
              (-(n : ℝ) * Real.exp (-(δ * t ^ n))) := by
            rw [Real.mul_rpow hδ.le (pow_nonneg ht.le n)]
            dsimp only [gammaPowCoeff, s]
            ring
      _ = (Nat.choose (n - 1) i : ℝ) * ((-1 : ℝ) ^ i * t ^ i) * b ^ (n - 1 - i) *
            (-(n : ℝ) * Real.exp (-δ * t ^ n)) := by
          rw [hrpow_d, hrpow_t, mul_one, neg_mul]
          ring
      _ = -((n : ℝ) * Real.exp (-δ * t ^ n) *
            ((-t) ^ i * b ^ (n - 1 - i) * (Nat.choose (n - 1) i : ℝ))) := by
          rw [hneg_pow]
          ring
  have hsum : HasDerivAt (gammaPowAntideriv n δ b)
      (-∑ i ∈ Finset.range n,
        -((n : ℝ) * Real.exp (-δ * t ^ n) *
          ((-t) ^ i * b ^ (n - 1 - i) * (Nat.choose (n - 1) i : ℝ)))) x := by
    change HasDerivAt (fun y : ℝ ↦ -∑ i ∈ Finset.range n,
        gammaPowCoeff n δ b i *
          TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ)) (δ * (b - y) ^ n)) _ x
    exact (HasDerivAt.fun_sum hterm).fun_neg
  refine hsum.congr_deriv ?_
  rw [Finset.sum_neg_distrib, neg_neg, ← Finset.mul_sum]
  have hbin : ∑ i ∈ Finset.range n,
      (-t) ^ i * b ^ (n - 1 - i) * (Nat.choose (n - 1) i : ℝ) = x ^ (n - 1) := by
    have hmn : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    conv_lhs => arg 1; rw [← hmn]
    rw [← _root_.add_pow (-t) b (n - 1)]
    have htx : -t + b = x := by
      dsimp only [t]
      ring
    rw [htx]
  rw [hbin]

/-- Closed-form evaluation of `n * ∫ x in u..v, exp (-δ * (b - x) ^ n) * x ^ (n - 1)` for
`1 ≤ n`, `0 < δ`, `u ≤ b`, and `v ≤ b` in terms of `TauCeti.lowerIncompleteGamma`. -/
theorem intervalIntegral_exp_neg_mul_sub_pow_mul_pow
    {n : ℕ} (hn : 1 ≤ n) {δ b u v : ℝ} (hδ : 0 < δ) (hub : u ≤ b) (hvb : v ≤ b) :
    (n : ℝ) * ∫ x in u..v, Real.exp (-δ * (b - x) ^ n) * x ^ (n - 1) =
      ∑ i ∈ Finset.range n,
        ((Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i * b ^ (n - 1 - i) *
          δ ^ (-(((i : ℝ) + 1) / (n : ℝ)))) *
          (TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ)) (δ * (b - u) ^ n) -
            TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ)) (δ * (b - v) ^ n)) := by
  have hint : ∀ a c : ℝ, IntervalIntegrable
      (fun x : ℝ ↦ (n : ℝ) * Real.exp (-δ * (b - x) ^ n) * x ^ (n - 1))
      MeasureTheory.volume a c := fun a c ↦
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_const.sub continuous_id).pow n)))).mul
      (continuous_pow (n - 1))).intervalIntegrable a c
  have hmul : (n : ℝ) * ∫ x in u..v, Real.exp (-δ * (b - x) ^ n) * x ^ (n - 1) =
      ∫ x in u..v, (n : ℝ) * Real.exp (-δ * (b - x) ^ n) * x ^ (n - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1 with x
    ring
  have hftc : ∫ x in u..v, (n : ℝ) * Real.exp (-δ * (b - x) ^ n) * x ^ (n - 1) =
      gammaPowAntideriv n δ b v - gammaPowAntideriv n δ b u := by
    rcases le_total u v with huv | hvu
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
        (continuous_gammaPowAntideriv n δ b).continuousOn
        (fun x hx ↦ hasDerivAt_gammaPowAntideriv hn hδ (lt_of_lt_of_le hx.2 hvb))
        (hint u v)
    · rw [intervalIntegral.integral_symm,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hvu
          (continuous_gammaPowAntideriv n δ b).continuousOn
          (fun x hx ↦ hasDerivAt_gammaPowAntideriv hn hδ (lt_of_lt_of_le hx.2 hub))
          (hint v u)]
      ring
  rw [hmul, hftc]
  simp only [gammaPowAntideriv, gammaPowCoeff, neg_sub_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Specialization of `intervalIntegral_exp_neg_mul_sub_pow_mul_pow` to the contact-distance
lower-bound interval `[|r - rd|, r + rd]`. -/
theorem intervalIntegral_lb_contact
    {n : ℕ} (hn : 1 ≤ n) {lamd vn r rd : ℝ}
    (hlamd : 0 < lamd) (hvn : 0 < vn) (hr : 0 ≤ r) (hrd : 0 < rd) :
    (n : ℝ) * ∫ x in |r - rd|..(r + rd),
        Real.exp (-(lamd * vn / 2 ^ n) * (r + rd - x) ^ n) * x ^ (n - 1) =
      (r + rd) ^ n * ∑ i ∈ Finset.range n,
        ((Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i * (2 : ℝ) ^ (i + 1) *
          (lamd * vn * (r + rd) ^ n) ^ (-(((i : ℝ) + 1) / (n : ℝ)))) *
          TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
            (lamd * vn * (min r rd) ^ n) := by
  have hδ : 0 < lamd * vn / 2 ^ n := div_pos (mul_pos hlamd hvn) (by positivity)
  have hub : |r - rd| ≤ r + rd := by
    calc
      |r - rd| ≤ |r| + |rd| := abs_sub r rd
      _ = r + rd := by rw [abs_of_nonneg hr, abs_of_nonneg hrd.le]
  rw [intervalIntegral_exp_neg_mul_sub_pow_mul_pow hn hδ hub le_rfl]
  have harg1 : (lamd * vn / 2 ^ n) * (r + rd - |r - rd|) ^ n =
      lamd * vn * (min r rd) ^ n := by
    rw [add_sub_abs_sub_eq_two_mul_min, mul_pow]
    field_simp
  have harg2 : (lamd * vn / 2 ^ n) * (r + rd - (r + rd)) ^ n = 0 := by
    have hn0 : n ≠ 0 := by omega
    simp [hn0]
  rw [harg1, harg2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < n := Finset.mem_range.mp hi
  have hg0 : TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ)) 0 = 0 :=
    TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right _ le_rfl
  rw [hg0, sub_zero]
  set s : ℝ := ((i : ℝ) + 1) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlv : 0 < lamd * vn := mul_pos hlamd hvn
  have hsum_pos : 0 < r + rd := add_pos_of_nonneg_of_pos hr hrd
  have hpow2 : ((2 : ℝ) ^ n) ^ s = (2 : ℝ) ^ (i + 1) := by
    have hexp : (n : ℝ) * s = ((i + 1 : ℕ) : ℝ) := by
      dsimp only [s]
      push_cast
      field_simp [hn_pos.ne']
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul zero_le_two, hexp, Real.rpow_natCast]
  have hpow_r : (r + rd) ^ n * ((r + rd) ^ n) ^ (-s) = (r + rd) ^ (n - 1 - i) := by
    have hexp : (n : ℝ) + (n : ℝ) * (-s) = ((n - 1 - i : ℕ) : ℝ) := by
      have hi1 : i + 1 ≤ n := hi_lt
      have hcast : ((n - 1 - i : ℕ) : ℝ) = (n : ℝ) - ((i : ℝ) + 1) := by
        have hsub : n - 1 - i = n - (i + 1) := by omega
        rw [hsub, Nat.cast_sub hi1]
        push_cast
        ring
      dsimp only [s]
      rw [hcast]
      field_simp [hn_pos.ne']
      ring
    conv_lhs =>
      rw [← Real.rpow_natCast (r + rd) n, ← Real.rpow_mul hsum_pos.le,
        ← Real.rpow_add hsum_pos, hexp, Real.rpow_natCast]
  have hrpow_delta : (lamd * vn / (2 : ℝ) ^ n) ^ (-s) =
      (2 : ℝ) ^ (i + 1) * (lamd * vn) ^ (-s) := by
    rw [Real.rpow_neg hδ.le, ← Real.inv_rpow hδ.le, inv_div,
      Real.div_rpow (by positivity) hlv.le, hpow2, div_eq_mul_inv, ← Real.rpow_neg hlv.le]
  have hrpow_prod : (lamd * vn * (r + rd) ^ n) ^ (-s) =
      (lamd * vn) ^ (-s) * ((r + rd) ^ n) ^ (-s) :=
    Real.mul_rpow hlv.le (pow_nonneg hsum_pos.le n)
  rw [hrpow_delta, hrpow_prod]
  calc
    (Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i * (r + rd) ^ (n - 1 - i) *
        ((2 : ℝ) ^ (i + 1) * (lamd * vn) ^ (-s)) *
        TauCeti.lowerIncompleteGamma s (lamd * vn * (min r rd) ^ n)
        = (Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i *
            ((r + rd) ^ n * ((r + rd) ^ n) ^ (-s)) *
            ((2 : ℝ) ^ (i + 1) * (lamd * vn) ^ (-s)) *
            TauCeti.lowerIncompleteGamma s (lamd * vn * (min r rd) ^ n) := by
          rw [hpow_r]
    _ = (r + rd) ^ n * (((Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i * (2 : ℝ) ^ (i + 1) *
          ((lamd * vn) ^ (-s) * ((r + rd) ^ n) ^ (-s))) *
          TauCeti.lowerIncompleteGamma s (lamd * vn * (min r rd) ^ n)) := by
        ring

/-- Specialization of `intervalIntegral_exp_neg_mul_sub_pow_mul_pow` to the
nearest-neighbor-distance lower-bound interval `[|r - rd|, rd]`. -/
theorem intervalIntegral_lb_nnd
    {n : ℕ} (hn : 1 ≤ n) {lamd vn r rd : ℝ}
    (hlamd : 0 < lamd) (hvn : 0 < vn) (hr : 0 ≤ r) (hrd : 0 ≤ rd) :
    (n : ℝ) * ∫ x in |r - rd|..rd,
        Real.exp (-(lamd * vn / 2 ^ n) * (r + rd - x) ^ n) * x ^ (n - 1) =
      ∑ i ∈ Finset.range n,
        ((Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i * (r + rd) ^ (n - 1 - i) *
          ((lamd * vn)⁻¹ * (2 : ℝ) ^ n) ^ (((i : ℝ) + 1) / (n : ℝ))) *
          (TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
              (lamd * vn * (min r rd) ^ n) -
            TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
              (lamd * vn * (2 : ℝ) ^ (-(n : ℤ)) * r ^ n)) := by
  have hδ : 0 < lamd * vn / 2 ^ n := div_pos (mul_pos hlamd hvn) (by positivity)
  have hub : |r - rd| ≤ r + rd := by
    calc
      |r - rd| ≤ |r| + |rd| := abs_sub r rd
      _ = r + rd := by rw [abs_of_nonneg hr, abs_of_nonneg hrd]
  have hvb : rd ≤ r + rd := le_add_of_nonneg_left hr
  rw [intervalIntegral_exp_neg_mul_sub_pow_mul_pow hn hδ hub hvb]
  have harg1 : (lamd * vn / 2 ^ n) * (r + rd - |r - rd|) ^ n =
      lamd * vn * (min r rd) ^ n := by
    rw [add_sub_abs_sub_eq_two_mul_min, mul_pow]
    field_simp
  have harg2 : (lamd * vn / 2 ^ n) * (r + rd - rd) ^ n =
      lamd * vn * (2 : ℝ) ^ (-(n : ℤ)) * r ^ n := by
    have hsub : r + rd - rd = r := by ring
    rw [hsub, zpow_neg, zpow_natCast]
    ring
  rw [harg1, harg2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrpow : (lamd * vn / (2 : ℝ) ^ n) ^ (-(((i : ℝ) + 1) / (n : ℝ))) =
      ((lamd * vn)⁻¹ * (2 : ℝ) ^ n) ^ (((i : ℝ) + 1) / (n : ℝ)) := by
    rw [Real.rpow_neg hδ.le, ← Real.inv_rpow hδ.le, inv_div, div_eq_inv_mul, mul_comm]
  rw [hrpow]

end

end Papers.arxiv_1909_11422
