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

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Contact Distance Distribution and Bounds for the Matérn Cluster Process

Formalizes Section III (`Contact Distance Distribution`) of the $n$-dimensional Matérn cluster
process paper under standard Lean axioms: exact contact CDF (`contactCDF`), split-integral
representation, 1-D and 2-D specializations, closed-form upper/lower bounds
(`contactUpperBound1`, `contactLowerBound1`, `contactUpperBound2`, `contactLowerBound2`),
and small- and large-cluster-radius asymptotics ($r_{\mathrm{d}} \to 0^+$ and
$r_{\mathrm{d}} \to \infty$).

## Source correspondence (`Arxiv_version_1.tex`)

* `218-235` (Theorem 1, Eq. (2)): `contactProb_ball_eq_contactCDF`, `contactCDF_eq_split`.
* `236-260` (Section III Special Cases 1 & 2, Eq. (3)): `contactCDF_one`, `contactCDF_two`.
* `268-316` (Theorem 2, Eqs. (4)–(5)): `contactUpperBound1_eq_integral`,
  `contactLowerBound1_eq_integral`, `contactCDF_le_contactUpperBound1`,
  `contactLowerBound1_le_contactCDF`.
* `319-339` (Theorem 3): `contactCDF_le_contactUpperBound2`,
  `contactLowerBound2_le_contactCDF`.
* `340-353` (Section III-B asymptotics): `tendsto_contactUpperBound1_nhdsGT_zero`,
  `tendsto_contactLowerBound1_nhdsGT_zero`, `tendsto_contactCDF_nhdsGT_zero`,
  `tendsto_contactUpperBound2_atTop`, `tendsto_contactLowerBound2_atTop`,
  `tendsto_contactCDF_atTop`.

## Formalization Notes

* All theorem statements in Section III hold verbatim; minor proof-sketch typos appear in the
  proof prose (`Arxiv_version_1.tex:336-339` writes extra `\lambda_d` and `r+r_d \le x` instead
  of `x \le r+r_d`; `Arxiv_version_1.tex:491` writes `(-1)^{n-k}` instead of `(-1)^{n-1-k}`;
  `Arxiv_version_1.tex:507-517` omits `2^{-n}` in the change-of-variables substitution).
-/

public section

noncomputable section

namespace Papers.arxiv_1909_11422

open Filter MeasureTheory Metric PaperLib.ProbabilityTheory ProbabilityTheory Set
  TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Contact Distance CDF and Closed-Form Bounds -/

/-- Exact contact distance CDF $F_{R_{\mathrm{c}}}(r)$ of an $n$-dimensional Matérn cluster
process with parent intensity `lamP`, daughter intensity `lamD`, and cluster radius `rd`. -/
def contactCDF (n : ℕ) (lamP lamD rd r : ℝ) : ℝ :=
  1 - Real.exp (-Metric.unitBallVolume n * (n : ℝ) * lamP *
    ∫ x in (0 : ℝ)..(r + rd), (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1))
/-- Definitional equality for `contactCDF`. -/
theorem contactCDF_def : contactCDF = fun n lamP lamD rd r ↦
    1 - Real.exp (-Metric.unitBallVolume n * (n : ℝ) * lamP * ∫ x in (0 : ℝ)..(r + rd),
      (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)) := by rfl
/-- Evaluation lemma for `contactCDF`. -/
@[simp, grind =] theorem contactCDF_apply (n : ℕ) (lamP lamD rd r : ℝ) :
    contactCDF n lamP lamD rd r = 1 - Real.exp (-Metric.unitBallVolume n * (n : ℝ) * lamP *
      ∫ x in (0 : ℝ)..(r + rd),
        (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)) := by rfl

/-- First closed-form upper bound on the contact distance CDF from the bounding box. -/
def contactUpperBound1 (n : ℕ) (lamP lamD rd r : ℝ) : ℝ :=
  1 - Real.exp (-Metric.unitBallVolume n * lamP * ((r + rd) ^ n -
    |r - rd| ^ n * Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) -
    (n.factorial : ℝ) * ∑ k ∈ Finset.range n, ((-1 : ℝ) ^ (n - 1 - k) / (k.factorial : ℝ)) *
      (lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1)) ^ ((k : ℝ) - (n : ℝ)) *
      ((r + rd) ^ k - |r - rd| ^ k * Real.exp (-(2 ^ n * lamD * betaRadius r rd ^ n)))))
/-- Definitional equality for `contactUpperBound1`. -/
theorem contactUpperBound1_def : contactUpperBound1 = fun n lamP lamD rd r ↦
    1 - Real.exp (-Metric.unitBallVolume n * lamP * ((r + rd) ^ n -
      |r - rd| ^ n * Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) -
      (n.factorial : ℝ) * ∑ k ∈ Finset.range n, ((-1 : ℝ) ^ (n - 1 - k) / (k.factorial : ℝ)) *
        (lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1)) ^ ((k : ℝ) - (n : ℝ)) *
        ((r + rd) ^ k - |r - rd| ^ k * Real.exp (-(2 ^ n * lamD * betaRadius r rd ^ n))))) := by
  rfl
/-- Evaluation lemma for `contactUpperBound1`. -/
@[simp, grind =] theorem contactUpperBound1_apply (n : ℕ) (lamP lamD rd r : ℝ) :
    contactUpperBound1 n lamP lamD rd r = 1 - Real.exp (-Metric.unitBallVolume n * lamP *
      ((r + rd) ^ n - |r - rd| ^ n * Real.exp (-lamD * Metric.unitBallVolume n *
        betaRadius r rd ^ n) - (n.factorial : ℝ) * ∑ k ∈ Finset.range n,
        ((-1 : ℝ) ^ (n - 1 - k) / (k.factorial : ℝ)) * (lamD * 2 ^ (n - 1) *
          betaRadius r rd ^ (n - 1)) ^ ((k : ℝ) - (n : ℝ)) * ((r + rd) ^ k - |r - rd| ^ k *
            Real.exp (-(2 ^ n * lamD * betaRadius r rd ^ n))))) := by rfl

/-- First closed-form lower bound on the contact distance CDF from the inscribed ball. -/
def contactLowerBound1 (n : ℕ) (lamP lamD rd r : ℝ) : ℝ :=
  1 - Real.exp (-Metric.unitBallVolume n * lamP * ((r + rd) ^ n -
    |r - rd| ^ n * Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) -
    (r + rd) ^ n * ∑ i ∈ Finset.range n, (Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i *
      (2 : ℝ) ^ (i + 1) * (lamD * Metric.unitBallVolume n * (r + rd) ^ n) ^
        (-(((i : ℝ) + 1) / (n : ℝ))) * TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
          (lamD * Metric.unitBallVolume n * betaRadius r rd ^ n)))
/-- Definitional equality for `contactLowerBound1`. -/
theorem contactLowerBound1_def : contactLowerBound1 = fun n lamP lamD rd r ↦
    1 - Real.exp (-Metric.unitBallVolume n * lamP * ((r + rd) ^ n -
      |r - rd| ^ n * Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) -
      (r + rd) ^ n * ∑ i ∈ Finset.range n, (Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i *
        (2 : ℝ) ^ (i + 1) * (lamD * Metric.unitBallVolume n * (r + rd) ^ n) ^
          (-(((i : ℝ) + 1) / (n : ℝ))) * TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
            (lamD * Metric.unitBallVolume n * betaRadius r rd ^ n))) := by rfl
/-- Evaluation lemma for `contactLowerBound1`. -/
@[simp, grind =] theorem contactLowerBound1_apply (n : ℕ) (lamP lamD rd r : ℝ) :
    contactLowerBound1 n lamP lamD rd r = 1 - Real.exp (-Metric.unitBallVolume n * lamP *
      ((r + rd) ^ n - |r - rd| ^ n * Real.exp (-lamD * Metric.unitBallVolume n *
        betaRadius r rd ^ n) - (r + rd) ^ n * ∑ i ∈ Finset.range n,
        (Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i * (2 : ℝ) ^ (i + 1) *
          (lamD * Metric.unitBallVolume n * (r + rd) ^ n) ^ (-(((i : ℝ) + 1) / (n : ℝ))) *
          TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
            (lamD * Metric.unitBallVolume n * betaRadius r rd ^ n))) := by rfl

/-- Second closed-form upper bound on the contact distance CDF. -/
def contactUpperBound2 (n : ℕ) (lamP lamD rd r : ℝ) : ℝ :=
  1 - Real.exp (-Metric.unitBallVolume n * lamP * ((r + rd) ^ n *
    (1 - Real.exp (-Metric.unitBallVolume n * lamD * betaRadius r rd ^ n))))
/-- Definitional equality for `contactUpperBound2`. -/
theorem contactUpperBound2_def : contactUpperBound2 = fun n lamP lamD rd r ↦
    1 - Real.exp (-Metric.unitBallVolume n * lamP * ((r + rd) ^ n *
      (1 - Real.exp (-Metric.unitBallVolume n * lamD * betaRadius r rd ^ n)))) := by rfl
/-- Evaluation lemma for `contactUpperBound2`. -/
@[simp, grind =] theorem contactUpperBound2_apply (n : ℕ) (lamP lamD rd r : ℝ) :
    contactUpperBound2 n lamP lamD rd r = 1 - Real.exp (-Metric.unitBallVolume n * lamP *
      ((r + rd) ^ n * (1 - Real.exp (-Metric.unitBallVolume n * lamD *
        betaRadius r rd ^ n)))) := by rfl

/-- Second closed-form lower bound on the contact distance CDF. -/
def contactLowerBound2 (n : ℕ) (lamP lamD rd r : ℝ) : ℝ :=
  1 - Real.exp (-Metric.unitBallVolume n * lamP * (|r - rd| ^ n *
    (1 - Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n))))
/-- Definitional equality for `contactLowerBound2`. -/
theorem contactLowerBound2_def : contactLowerBound2 = fun n lamP lamD rd r ↦
    1 - Real.exp (-Metric.unitBallVolume n * lamP * (|r - rd| ^ n *
      (1 - Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n)))) := by rfl
/-- Evaluation lemma for `contactLowerBound2`. -/
@[simp, grind =] theorem contactLowerBound2_apply (n : ℕ) (lamP lamD rd r : ℝ) :
    contactLowerBound2 n lamP lamD rd r = 1 - Real.exp (-Metric.unitBallVolume n * lamP *
      (|r - rd| ^ n * (1 - Real.exp (-lamD * Metric.unitBallVolume n *
        betaRadius r rd ^ n)))) := by rfl

/-! ### Basic Properties of `contactCDF` -/

private lemma continuous_contactIntegrand (n : ℕ) (lamD rd r : ℝ) :
    Continuous fun x ↦ (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1) :=
  (continuous_const.sub (Real.continuous_exp.comp
    (continuous_const.mul (continuous_ballInterVol_dist n r rd)))).mul (continuous_pow (n - 1))

private lemma continuous_splitIntegrand (n : ℕ) (lamD rd r : ℝ) :
    Continuous fun x ↦ Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) :=
  (Real.continuous_exp.comp (continuous_const.mul (continuous_ballInterVol_dist n r rd))).mul
    (continuous_pow (n - 1))

private lemma mul_intervalIntegral_pow {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    (n : ℝ) * ∫ x in a..b, x ^ (n - 1) = b ^ n - a ^ n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_pow, Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel,
    mul_div_cancel₀ _ hn0]

private lemma abs_sub_le_add_of_nonneg {r rd : ℝ} (hr : 0 ≤ r) (hrd : 0 ≤ rd) :
    |r - rd| ≤ r + rd :=
  (abs_sub r rd).trans_eq (by rw [abs_of_nonneg hr, abs_of_nonneg hrd])

private lemma neg_unitBallVolume_mul_nonpos (n : ℕ) {lamP : ℝ} (hlamP : 0 ≤ lamP) :
    -Metric.unitBallVolume n * lamP ≤ 0 := by
  rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg (Metric.unitBallVolume_pos n).le hlamP)

private lemma one_sub_exp_sub_mono {n : ℕ} {lamP A B I₁ I₂ : ℝ} (hlamP : 0 ≤ lamP)
    (hI : I₁ ≤ I₂) :
    1 - Real.exp (-Metric.unitBallVolume n * lamP * (A - B - (n : ℝ) * I₂)) ≤
      1 - Real.exp (-Metric.unitBallVolume n * lamP * (A - B - (n : ℝ) * I₁)) := by
  have hmul := mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg n)
  exact sub_le_sub_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith)
    (neg_unitBallVolume_mul_nonpos n hlamP))) 1

private lemma mul_integral_exp_neg_pow_le {n : ℕ} (hn : 1 ≤ n) {rd r : ℝ} (hrd : 0 ≤ rd)
    (hr : 0 ≤ r) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ x ∈ Icc |r - rd| (r + rd), 0 ≤ f x) :
    (n : ℝ) * ∫ x in |r - rd|..(r + rd), Real.exp (-f x) * x ^ (n - 1) ≤
      (r + rd) ^ n - |r - rd| ^ n := by
  have hI : ∫ x in |r - rd|..(r + rd), Real.exp (-f x) * x ^ (n - 1) ≤
      ∫ x in |r - rd|..(r + rd), x ^ (n - 1) :=
    intervalIntegral.integral_mono_on (abs_sub_le_add_of_nonneg hr hrd)
      (((Real.continuous_exp.comp hf_cont.neg).mul (continuous_pow (n - 1))).intervalIntegrable
        _ _) ((continuous_pow (n - 1)).intervalIntegrable _ _) fun x hx ↦
        mul_le_of_le_one_left (pow_nonneg ((abs_nonneg _).trans hx.1) _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf_nonneg x hx)))
  have h := mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg n)
  rwa [mul_intervalIntegral_pow hn |r - rd| (r + rd)] at h

/-- At radius `r = 0`, the contact CDF vanishes. -/
theorem contactCDF_zero_r (n : ℕ) (lamP lamD rd : ℝ) :
    contactCDF n lamP lamD rd 0 = 0 := by simp [contactCDF_apply]

/-- Nonnegativity of `contactCDF` for `0 ≤ lamP, lamD, rd, r`. -/
theorem contactCDF_nonneg {n : ℕ} {lamP lamD rd r : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) (hr : 0 ≤ r) :
    0 ≤ contactCDF n lamP lamD rd r := by
  rw [contactCDF_apply, sub_nonneg, Real.exp_le_one_iff]
  have hint : 0 ≤ ∫ x in (0 : ℝ)..(r + rd),
      (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1) :=
    intervalIntegral.integral_nonneg (add_nonneg hr hrd) fun x hx ↦ mul_nonneg (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlamD)
        (ballInterVol_nonneg n r rd x)))) (pow_nonneg hx.1 _)
  have hneg : -Metric.unitBallVolume n * (n : ℝ) * lamP ≤ 0 := by
    have : 0 ≤ Metric.unitBallVolume n * (n : ℝ) * lamP :=
      mul_nonneg (mul_nonneg (Metric.unitBallVolume_pos n).le (Nat.cast_nonneg n)) hlamP
    linarith
  exact mul_nonpos_of_nonpos_of_nonneg hneg hint

/-- Strict upper bound `contactCDF n lamP lamD rd r < 1`. -/
theorem contactCDF_lt_one (n : ℕ) (lamP lamD rd r : ℝ) : contactCDF n lamP lamD rd r < 1 := by
  rw [contactCDF_apply]; exact sub_lt_self 1 (Real.exp_pos _)

/-- Monotonicity of `contactCDF` in the radius `r` on `[0, ∞)`. -/
theorem contactCDF_mono_r {n : ℕ} {lamP lamD rd r₁ r₂ : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) (hr₁ : 0 ≤ r₁) (hrr : r₁ ≤ r₂) :
    contactCDF n lamP lamD rd r₁ ≤ contactCDF n lamP lamD rd r₂ := by
  have h1 : ∫ x in (0 : ℝ)..(r₁ + rd),
        (1 - Real.exp (-lamD * ballInterVol n r₁ rd x)) * x ^ (n - 1) ≤
      ∫ x in (0 : ℝ)..(r₁ + rd),
        (1 - Real.exp (-lamD * ballInterVol n r₂ rd x)) * x ^ (n - 1) :=
    intervalIntegral.integral_mono_on (add_nonneg hr₁ hrd)
      ((continuous_contactIntegrand n lamD rd r₁).intervalIntegrable _ _)
      ((continuous_contactIntegrand n lamD rd r₂).intervalIntegrable _ _) fun x hx ↦
        mul_le_mul_of_nonneg_right (sub_le_sub_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (ballInterVol_mono_r n rd x hrr) (neg_nonpos.mpr hlamD))) 1)
          (pow_nonneg hx.1 _)
  have h2 : 0 ≤ ∫ x in (r₁ + rd)..(r₂ + rd),
      (1 - Real.exp (-lamD * ballInterVol n r₂ rd x)) * x ^ (n - 1) :=
    intervalIntegral.integral_nonneg (by linarith) fun x hx ↦ mul_nonneg (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlamD)
        (ballInterVol_nonneg n r₂ rd x)))) (pow_nonneg ((add_nonneg hr₁ hrd).trans hx.1) _)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_contactIntegrand n lamD rd r₂).intervalIntegrable (μ := volume) 0 (r₁ + rd))
    ((continuous_contactIntegrand n lamD rd r₂).intervalIntegrable (μ := volume)
      (r₁ + rd) (r₂ + rd))
  have hneg : -Metric.unitBallVolume n * (n : ℝ) * lamP ≤ 0 := by
    have : 0 ≤ Metric.unitBallVolume n * (n : ℝ) * lamP :=
      mul_nonneg (mul_nonneg (Metric.unitBallVolume_pos n).le (Nat.cast_nonneg n)) hlamP
    linarith
  rw [contactCDF_apply, contactCDF_apply]
  exact sub_le_sub_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) hneg)) 1

/-! ### Exact Contact Distance Distribution and Split Form -/

/-- Real-valued ball void complement equals `contactCDF`. -/
theorem one_sub_toReal_voidProb_ball_eq_contactCDF {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin n) × Measure (EuclideanSpace ℝ (Fin n)))}
    {lamP lamD : ℝ≥0} {rd r : ℝ} (hrd : 0 ≤ rd) (hr : 0 ≤ r)
    (hM : IsMaternClusterProcess P M lamP lamD rd) :
    1 - (P.voidProb (neymanScottProcess M) (Metric.ball 0 r)).toReal =
      contactCDF n lamP lamD rd r := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := ⟨⟨axisUnitVec n hn, 0, axisUnitVec_ne_zero n hn⟩⟩
  let f : ℝ → ℝ := fun y ↦ 1 - Real.exp (-(lamD : ℝ) * ballInterVol n r rd y)
  let g : ℝ → ℝ := fun y ↦ y ^ (n - 1) * f y
  have hcongr : ∀ x : E,
      (1 - Real.exp (-(lamD : ℝ) * volume.real (Metric.ball (0 : E) rd ∩ Metric.ball x r))) =
        f ‖x‖ := fun x ↦ by
    dsimp only [f]
    rw [ballInterVol_eq_volume_real_ball_inter_ball hn 0 x rd r,
      ballInterVol_comm n rd r (dist 0 x), dist_zero_left]
  have hpol := MeasureTheory.integral_fun_norm_addHaar (volume : Measure E) f
  rw [show Module.finrank ℝ E = n from finrank_euclideanSpace_fin,
    show (volume : Measure E).real (Metric.ball 0 1) = Metric.unitBallVolume n from
      Metric.volume_real_unitBall_euclideanSpace n, nsmul_eq_mul] at hpol
  simp_rw [smul_eq_mul] at hpol
  have hIoc : IntegrableOn g (Ioc 0 (r + rd)) volume :=
    ((continuous_pow (n - 1)).mul (continuous_const.sub (Real.continuous_exp.comp
      (continuous_const.mul (continuous_ballInterVol_dist n r rd))))).continuousOn.integrableOn_Icc
      |>.mono_set Ioc_subset_Icc_self
  have hIoi_hi : IntegrableOn g (Ioi (r + rd)) volume :=
    (integrableOn_zero (μ := volume) (s := Ioi (r + rd))).congr_fun
      (fun y hy ↦ by dsimp only [g, f]; rw [ballInterVol_of_add_le (mem_Ioi.mp hy).le]; simp)
      measurableSet_Ioi
  have htail : ∫ y in Ioi (r + rd), g y = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
      dsimp only [g, f]; rw [ballInterVol_of_add_le (mem_Ioi.mp hy).le]; simp
  have hIoi_eq : ∫ y in Ioi (0 : ℝ), g y = ∫ y in (0 : ℝ)..(r + rd), f y * y ^ (n - 1) := by
    rw [(Ioc_union_Ioi_eq_Ioi (add_nonneg hr hrd)).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc hIoi_hi, htail, add_zero,
      ← intervalIntegral.integral_of_le (add_nonneg hr hrd)]
    exact intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
  rw [toReal_contactProb_ball_eq_exp_integral_inter hn hM r]
  simp_rw [hcongr]; rw [hpol, hIoi_eq, contactCDF_apply]; congr 2; ring

/-- Exact contact distance CDF for an $n$-dimensional Matérn cluster process. -/
theorem contactProb_ball_eq_contactCDF {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin n) × Measure (EuclideanSpace ℝ (Fin n)))}
    {lamP lamD : ℝ≥0} {rd r : ℝ} (hrd : 0 ≤ rd) (hr : 0 ≤ r)
    (hM : IsMaternClusterProcess P M lamP lamD rd) :
    (P.sphericalContact (neymanScottProcess M) 0 r).toReal = contactCDF n lamP lamD rd r ∧
      1 - (P.voidProb (neymanScottProcess M) (Metric.ball 0 r)).toReal =
        contactCDF n lamP lamD rd r :=
  have h2 := one_sub_toReal_voidProb_ball_eq_contactCDF hn hrd hr hM
  ⟨(toReal_sphericalContact_matern_eq_one_sub_voidProb_ball hn hM r).trans h2, h2⟩

/-- Split-integral representation of `contactCDF` separating `[0, |r - rd|]` and
`[|r - rd|, r + rd]`. -/
theorem contactCDF_eq_split {n : ℕ} (hn : 1 ≤ n) (lamP lamD : ℝ) {rd r : ℝ}
    (hrd : 0 ≤ rd) (hr : 0 ≤ r) :
    contactCDF n lamP lamD rd r =
      1 - Real.exp (-Metric.unitBallVolume n * lamP * ((r + rd) ^ n -
        |r - rd| ^ n * Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) -
        (n : ℝ) * ∫ x in |r - rd|..(r + rd),
          Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1))) := by
  set I₁ := ∫ x in (0 : ℝ)..|r - rd|,
    (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)
  set I₂ := ∫ x in |r - rd|..(r + rd),
    (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)
  have h1 : (n : ℝ) * I₁ = |r - rd| ^ n -
      |r - rd| ^ n * Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) := by
    have hcongr : I₁ = (1 - Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n)) *
        ∫ x in (0 : ℝ)..|r - rd|, x ^ (n - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (abs_nonneg _)] at hx
      rw [ballInterVol_of_le_abs_sub hn hr hrd hx.1 hx.2, ← mul_assoc (-lamD)]
    rw [hcongr, mul_left_comm, mul_intervalIntegral_pow hn 0 |r - rd|,
      zero_pow (by omega : n ≠ 0), sub_zero]
    ring
  have h2 : (n : ℝ) * I₂ = (r + rd) ^ n - |r - rd| ^ n -
      (n : ℝ) * ∫ x in |r - rd|..(r + rd),
        Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) := by
    have hsub : I₂ = (∫ x in |r - rd|..(r + rd), x ^ (n - 1)) -
        ∫ x in |r - rd|..(r + rd), Real.exp (-lamD * ballInterVol n r rd x) * x ^ (n - 1) := by
      rw [← intervalIntegral.integral_sub ((continuous_pow (n - 1)).intervalIntegrable _ _)
        ((continuous_splitIntegrand n lamD rd r).intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hsub, mul_sub, mul_intervalIntegral_pow hn |r - rd| (r + rd)]
  have hadj : I₁ + I₂ = ∫ x in (0 : ℝ)..(r + rd),
      (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((continuous_contactIntegrand n lamD rd r).intervalIntegrable (μ := volume) 0 |r - rd|)
      ((continuous_contactIntegrand n lamD rd r).intervalIntegrable (μ := volume)
        |r - rd| (r + rd))
  rw [contactCDF_apply, ← hadj]; congr 2
  rw [show -Metric.unitBallVolume n * (n : ℝ) * lamP * (I₁ + I₂) =
      -Metric.unitBallVolume n * lamP * ((n : ℝ) * I₁ + (n : ℝ) * I₂) by ring, h1, h2]
  ring

/-! ### Special Cases ($n = 1$ and $n = 2$) -/

/-- Exact closed-form contact distance CDF in dimension `n = 1` for `0 < lamD` and `0 ≤ rd, r`. -/
theorem contactCDF_one {lamP lamD rd r : ℝ} (hlamD : 0 < lamD) (hrd : 0 ≤ rd) (hr : 0 ≤ r) :
    contactCDF 1 lamP lamD rd r = 1 - Real.exp (-2 * lamP * ((r + rd) -
      |r - rd| * Real.exp (-lamD * 2 * betaRadius r rd) +
      (Real.exp (-lamD * 2 * betaRadius r rd) - 1) / lamD)) := by
  rw [contactCDF_eq_split le_rfl lamP lamD hrd hr, Metric.unitBallVolume_one]
  have hint : ∫ x in |r - rd|..(r + rd), Real.exp (-lamD * ballInterVol 1 r rd x) * x ^ (1 - 1) =
      ∫ x in |r - rd|..(r + rd), Real.exp (-lamD * (r + rd - x)) * x ^ (1 - 1) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (abs_sub_le_add_of_nonneg hr hrd)] at hx
    rw [ballInterVol_one_of_le_add hr hrd ((abs_nonneg _).trans hx.1) hx.2, min_eq_left]
    linarith [add_sub_abs_sub_eq_two_mul_betaRadius r rd, hx.1]
  have hub := intervalIntegral_ub_contact (n := 1) le_rfl hlamD r rd
  rw [hint]
  simp only [Nat.cast_one, one_mul, Nat.factorial_one, Finset.range_one, Finset.sum_singleton,
    Nat.sub_self, pow_zero, Nat.factorial_zero, div_one, Nat.cast_zero, zero_sub,
    Real.rpow_neg_one, one_mul, betaRadius_apply] at hub ⊢
  rw [hub]; have hlamD0 : lamD ≠ 0 := hlamD.ne'; congr 2; field_simp; ring

/-- Exact integral formula for the contact distance CDF in dimension `n = 2` for `0 < rd, r`. -/
theorem contactCDF_two {lamP lamD rd r : ℝ} (hrd : 0 < rd) (hr : 0 < r) :
    contactCDF 2 lamP lamD rd r =
      1 - Real.exp (-Real.pi * lamP * ((r + rd) ^ 2 -
        |r - rd| ^ 2 * Real.exp (-lamD * Real.pi * betaRadius r rd ^ 2) -
        2 * ∫ x in |r - rd|..(r + rd), Real.exp (-lamD *
          (rd ^ 2 * Real.arccos ((x ^ 2 + rd ^ 2 - r ^ 2) / (2 * x * rd)) +
            r ^ 2 * Real.arccos ((x ^ 2 + r ^ 2 - rd ^ 2) / (2 * x * r)) -
            (1 / 2) * Real.sqrt (((rd + r) ^ 2 - x ^ 2) * (x ^ 2 - (rd - r) ^ 2)))) * x)) := by
  rw [contactCDF_eq_split (by norm_num : 1 ≤ 2) lamP lamD hrd.le hr.le,
    Metric.unitBallVolume_two]
  have hae : ∀ᵐ x ∂volume, x ≠ r + rd := compl_mem_ae_iff.mpr (measure_singleton _)
  have hint : ∫ x in |r - rd|..(r + rd),
      Real.exp (-lamD * ballInterVol 2 r rd x) * x ^ (2 - 1) =
      ∫ x in |r - rd|..(r + rd), Real.exp (-lamD *
        (rd ^ 2 * Real.arccos ((x ^ 2 + rd ^ 2 - r ^ 2) / (2 * x * rd)) +
          r ^ 2 * Real.arccos ((x ^ 2 + r ^ 2 - rd ^ 2) / (2 * x * r)) -
          (1 / 2) * Real.sqrt (((rd + r) ^ 2 - x ^ 2) * (x ^ 2 - (rd - r) ^ 2)))) * x := by
    refine intervalIntegral.integral_congr_ae (hae.mono fun x hne hx ↦ ?_)
    rw [Set.uIoc_of_le (abs_sub_le_add_of_nonneg hr.le hrd.le)] at hx
    rw [ballInterVol_fin_two hr hrd hx.1 (lt_of_le_of_ne hx.2 hne), show 2 - 1 = 1 from rfl,
      pow_one]
  rw [hint]; norm_num

/-! ### Closed-Form Upper and Lower Bounds (Theorem 2 & Theorem 3) -/

/-- Integral form of `contactUpperBound1` for `1 ≤ n` and `0 < lamD, rd, r`. -/
theorem contactUpperBound1_eq_integral {n : ℕ} (hn : 1 ≤ n) (lamP : ℝ) {lamD rd r : ℝ}
    (hlamD : 0 < lamD) (hrd : 0 < rd) (hr : 0 < r) :
    contactUpperBound1 n lamP lamD rd r =
      1 - Real.exp (-Metric.unitBallVolume n * lamP * ((r + rd) ^ n -
        |r - rd| ^ n * Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) -
        (n : ℝ) * ∫ x in |r - rd|..(r + rd),
          Real.exp (-lamD * ((2 * betaRadius r rd) ^ (n - 1) * (r + rd - x))) *
            x ^ (n - 1))) := by
  let c : ℝ := lamD * 2 ^ (n - 1) * betaRadius r rd ^ (n - 1)
  have hc : 0 < c := mul_pos (mul_pos hlamD (by positivity)) (pow_pos (betaRadius_pos hr hrd) _)
  have hub := intervalIntegral_ub_contact hn hc r rd
  have hmul : ∀ x, -c * (r + rd - x) =
      -lamD * ((2 * betaRadius r rd) ^ (n - 1) * (r + rd - x)) := fun x ↦ by
    dsimp only [c]; rw [mul_pow]; ring
  have hbeta : -c * (2 * min r rd) = -(2 ^ n * lamD * betaRadius r rd ^ n) := by
    have hpow2 : (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    have hpowb : betaRadius r rd ^ n = betaRadius r rd ^ (n - 1) * betaRadius r rd := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    dsimp only [c]; rw [← betaRadius_apply, hpow2, hpowb]; ring
  simp_rw [hmul, hbeta] at hub; rw [contactUpperBound1_apply, ← hub]

/-- Integral form of `contactLowerBound1` for `1 ≤ n`, `0 < lamD, rd`, and `0 ≤ r`. -/
theorem contactLowerBound1_eq_integral {n : ℕ} (hn : 1 ≤ n) (lamP : ℝ) {lamD rd r : ℝ}
    (hlamD : 0 < lamD) (hrd : 0 < rd) (hr : 0 ≤ r) :
    contactLowerBound1 n lamP lamD rd r =
      1 - Real.exp (-Metric.unitBallVolume n * lamP * ((r + rd) ^ n -
        |r - rd| ^ n * Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) -
        (n : ℝ) * ∫ x in |r - rd|..(r + rd),
          Real.exp (-(lamD * Metric.unitBallVolume n / 2 ^ n) * (r + rd - x) ^ n) *
            x ^ (n - 1))) := by
  have hsum : (r + rd) ^ n * ∑ i ∈ Finset.range n,
      (Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i * (2 : ℝ) ^ (i + 1) *
        (lamD * Metric.unitBallVolume n * (r + rd) ^ n) ^ (-(((i : ℝ) + 1) / (n : ℝ))) *
        TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
          (lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) =
      (r + rd) ^ n * ∑ i ∈ Finset.range n,
        ((Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i * (2 : ℝ) ^ (i + 1) *
          (lamD * Metric.unitBallVolume n * (r + rd) ^ n) ^ (-(((i : ℝ) + 1) / (n : ℝ)))) *
          TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ))
            (lamD * Metric.unitBallVolume n * (min r rd) ^ n) := by
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [betaRadius_apply]
  rw [contactLowerBound1_apply, hsum,
    ← intervalIntegral_lb_contact hn hlamD (Metric.unitBallVolume_pos n) hr hrd]

/-- Upper bound `contactCDF ≤ contactUpperBound1`. -/
theorem contactCDF_le_contactUpperBound1 {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd r : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) (hr : 0 ≤ r) :
    contactCDF n lamP lamD rd r ≤ contactUpperBound1 n lamP lamD rd r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [contactCDF_zero_r, contactUpperBound1_apply]
    have h0 : (0 + rd) ^ n - |0 - rd| ^ n *
        Real.exp (-lamD * Metric.unitBallVolume n * betaRadius 0 rd ^ n) = 0 := by
      simp [betaRadius_apply, min_eq_left hrd.le, abs_of_pos hrd, zero_pow (by omega : n ≠ 0)]
    have hsum : ∑ k ∈ Finset.range n, ((-1 : ℝ) ^ (n - 1 - k) / (k.factorial : ℝ)) *
        (lamD * 2 ^ (n - 1) * betaRadius 0 rd ^ (n - 1)) ^ ((k : ℝ) - (n : ℝ)) *
        ((0 + rd) ^ k - |0 - rd| ^ k * Real.exp (-(2 ^ n * lamD * betaRadius 0 rd ^ n))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : (k : ℝ) - (n : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (Nat.cast_injective.ne (Finset.mem_range.mp hk).ne)
      rcases eq_or_ne (n - 1) 0 with h1 | h1
      · have hk0 : k = 0 := by have := Finset.mem_range.mp hk; omega
        have hn1 : n = 1 := by omega
        subst hk0; subst hn1; simp [betaRadius_apply, min_eq_left hrd.le]
      · simp [betaRadius_apply, min_eq_left hrd.le, zero_pow h1, Real.zero_rpow hkn]
    rw [h0, hsum]; simp
  · rw [contactCDF_eq_split hn lamP lamD hrd.le hr,
      contactUpperBound1_eq_integral hn lamP hlamD hrd hr_pos]
    have hcont : Continuous fun x ↦
        Real.exp (-lamD * ((2 * betaRadius r rd) ^ (n - 1) * (r + rd - x))) * x ^ (n - 1) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul
        (continuous_const.sub continuous_id)))).mul (continuous_pow (n - 1))
    refine one_sub_exp_sub_mono hlamP (intervalIntegral.integral_mono_on
      (abs_sub_le_add_of_nonneg hr hrd.le) (hcont.intervalIntegrable _ _)
      ((continuous_splitIntegrand n lamD rd r).intervalIntegrable _ _) fun x hx ↦
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (ballInterVol_le_box hn hr hrd.le hx.2) (neg_nonpos.mpr hlamD.le)))
          (pow_nonneg ((abs_nonneg _).trans hx.1) _))

/-- Lower bound `contactLowerBound1 ≤ contactCDF`. -/
theorem contactLowerBound1_le_contactCDF {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd r : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) (hr : 0 ≤ r) :
    contactLowerBound1 n lamP lamD rd r ≤ contactCDF n lamP lamD rd r := by
  rw [contactLowerBound1_eq_integral hn lamP hlamD hrd hr,
    contactCDF_eq_split hn lamP lamD hrd.le hr]
  have hcont : Continuous fun x ↦
      Real.exp (-(lamD * Metric.unitBallVolume n / 2 ^ n) * (r + rd - x) ^ n) * x ^ (n - 1) :=
    (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_const.sub continuous_id).pow n))).mul (continuous_pow (n - 1))
  refine one_sub_exp_sub_mono hlamP (intervalIntegral.integral_mono_on
    (abs_sub_le_add_of_nonneg hr hrd.le)
    ((continuous_splitIntegrand n lamD rd r).intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    fun x hx ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (pow_nonneg ((abs_nonneg _).trans hx.1) _))
  rw [show -(lamD * Metric.unitBallVolume n / 2 ^ n) * (r + rd - x) ^ n =
    -lamD * (Metric.unitBallVolume n / 2 ^ n * (r + rd - x) ^ n) by ring]
  exact mul_le_mul_of_nonpos_left (ballInterVol_ge_inscribedBall hn hx.1 hx.2)
    (neg_nonpos.mpr hlamD.le)

/-- Nonnegativity of `contactLowerBound1`. -/
theorem contactLowerBound1_nonneg {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd r : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) (hr : 0 ≤ r) :
    0 ≤ contactLowerBound1 n lamP lamD rd r := by
  rw [contactLowerBound1_eq_integral hn lamP hlamD hrd hr, sub_nonneg, Real.exp_le_one_iff]
  have hvn := (Metric.unitBallVolume_pos n).le
  have hnI := mul_integral_exp_neg_pow_le hn hrd.le hr
    (f := fun x ↦ (lamD * Metric.unitBallVolume n / 2 ^ n) * (r + rd - x) ^ n)
    (by fun_prop) fun x hx ↦ mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hx.2) n)
  simp_rw [← neg_mul] at hnI
  have hexp_le : Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) ≤ 1 := by
    rw [Real.exp_le_one_iff, show -lamD * Metric.unitBallVolume n * betaRadius r rd ^ n =
      -(lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) by ring, neg_nonpos]
    have hbeta := betaRadius_nonneg hr hrd.le; positivity
  have hmul_le := mul_le_of_le_one_right (pow_nonneg (abs_nonneg (r - rd)) n) hexp_le
  exact mul_nonpos_of_nonpos_of_nonneg (neg_unitBallVolume_mul_nonpos n hlamP) (by linarith)

/-- Nonnegativity of `contactUpperBound1`. -/
theorem contactUpperBound1_nonneg {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd r : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 < lamD) (hrd : 0 < rd) (hr : 0 ≤ r) :
    0 ≤ contactUpperBound1 n lamP lamD rd r :=
  (contactLowerBound1_nonneg hn hlamP hlamD hrd hr).trans
    ((contactLowerBound1_le_contactCDF hn hlamP hlamD hrd hr).trans
      (contactCDF_le_contactUpperBound1 hn hlamP hlamD hrd hr))

/-- Strict upper bound `contactLowerBound1 n lamP lamD rd r < 1`. -/
theorem contactLowerBound1_lt_one (n : ℕ) (lamP lamD rd r : ℝ) :
    contactLowerBound1 n lamP lamD rd r < 1 := by
  rw [contactLowerBound1_apply]; exact sub_lt_self 1 (Real.exp_pos _)

/-- Strict upper bound `contactUpperBound1 n lamP lamD rd r < 1`. -/
theorem contactUpperBound1_lt_one (n : ℕ) (lamP lamD rd r : ℝ) :
    contactUpperBound1 n lamP lamD rd r < 1 := by
  rw [contactUpperBound1_apply]; exact sub_lt_self 1 (Real.exp_pos _)

/-- Second upper bound `contactCDF ≤ contactUpperBound2`. -/
theorem contactCDF_le_contactUpperBound2 {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd r : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) (hr : 0 ≤ r) :
    contactCDF n lamP lamD rd r ≤ contactUpperBound2 n lamP lamD rd r := by
  let c : ℝ := 1 - Real.exp (-Metric.unitBallVolume n * lamD * betaRadius r rd ^ n)
  have hint : ∫ x in (0 : ℝ)..(r + rd),
        (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1) ≤
      c * ∫ x in (0 : ℝ)..(r + rd), x ^ (n - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (add_nonneg hr hrd)
      ((continuous_contactIntegrand n lamD rd r).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_pow (n - 1))).intervalIntegrable _ _) fun x hx ↦
        mul_le_mul_of_nonneg_right (sub_le_sub_left (Real.exp_le_exp.mpr ?_) 1)
          (pow_nonneg hx.1 _)
    rw [show -Metric.unitBallVolume n * lamD * betaRadius r rd ^ n =
      -lamD * (Metric.unitBallVolume n * betaRadius r rd ^ n) by ring]
    exact mul_le_mul_of_nonpos_left (ballInterVol_le_ball hn hr hrd x) (neg_nonpos.mpr hlamD)
  have hmul : (n : ℝ) * ∫ x in (0 : ℝ)..(r + rd),
      (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1) ≤ (r + rd) ^ n * c := by
    calc (n : ℝ) * ∫ x in (0 : ℝ)..(r + rd),
          (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)
        ≤ (n : ℝ) * (c * ∫ x in (0 : ℝ)..(r + rd), x ^ (n - 1)) :=
          mul_le_mul_of_nonneg_left hint (Nat.cast_nonneg n)
      _ = (r + rd) ^ n * c := by
          rw [mul_left_comm, mul_intervalIntegral_pow hn 0 (r + rd),
            zero_pow (by omega : n ≠ 0), sub_zero, mul_comm]
  rw [contactCDF_apply, contactUpperBound2_apply,
    show -Metric.unitBallVolume n * (n : ℝ) * lamP * ∫ x in (0 : ℝ)..(r + rd),
        (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1) =
      (-Metric.unitBallVolume n * lamP) * ((n : ℝ) * ∫ x in (0 : ℝ)..(r + rd),
        (1 - Real.exp (-lamD * ballInterVol n r rd x)) * x ^ (n - 1)) by ring]
  exact sub_le_sub_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hmul (neg_unitBallVolume_mul_nonpos n hlamP))) 1

/-- Second lower bound `contactLowerBound2 ≤ contactCDF`. -/
theorem contactLowerBound2_le_contactCDF {n : ℕ} (hn : 1 ≤ n) {lamP lamD rd r : ℝ}
    (hlamP : 0 ≤ lamP) (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) (hr : 0 ≤ r) :
    contactLowerBound2 n lamP lamD rd r ≤ contactCDF n lamP lamD rd r := by
  rw [contactLowerBound2_apply, contactCDF_eq_split hn lamP lamD hrd hr]
  have hnI := mul_integral_exp_neg_pow_le hn hrd hr (f := fun x ↦ lamD * ballInterVol n r rd x)
    (continuous_const.mul (continuous_ballInterVol_dist n r rd))
    fun x _ ↦ mul_nonneg hlamD (ballInterVol_nonneg n r rd x)
  simp_rw [← neg_mul] at hnI
  have hge : |r - rd| ^ n * (1 - Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n)) ≤
      (r + rd) ^ n - |r - rd| ^ n *
        Real.exp (-lamD * Metric.unitBallVolume n * betaRadius r rd ^ n) -
      (n : ℝ) * ∫ x in |r - rd|..(r + rd), Real.exp (-lamD * ballInterVol n r rd x) *
        x ^ (n - 1) := by
    rw [mul_sub, mul_one]; linarith
  exact sub_le_sub_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hge
    (neg_unitBallVolume_mul_nonpos n hlamP))) 1

/-! ### Section III-B: Asymptotics as $r_{\mathrm{d}} \to 0^+$ and $r_{\mathrm{d}} \to \infty$ -/

/-- Small-cluster-radius ($r_{\mathrm{d}} \to 0^+$) limiting contact distance CDF
$g_0(r) = 1 - \exp(-v_n \lambda_{\mathrm{p}} r^n (1 - e^{-m}))$. -/
def g0 (n : ℕ) (lamP m r : ℝ) : ℝ :=
  1 - Real.exp (-Metric.unitBallVolume n * lamP * r ^ n * (1 - Real.exp (-m)))
/-- Definitional equality for `g0`. -/
theorem g0_def : g0 = fun n lamP m r ↦
    1 - Real.exp (-Metric.unitBallVolume n * lamP * r ^ n * (1 - Real.exp (-m))) := by rfl
/-- Evaluation lemma for `g0`. -/
@[simp, grind =] theorem g0_apply (n : ℕ) (lamP m r : ℝ) : g0 n lamP m r =
    1 - Real.exp (-Metric.unitBallVolume n * lamP * r ^ n * (1 - Real.exp (-m))) := by rfl

/-- Large-cluster-radius ($r_{\mathrm{d}} \to \infty$) limiting contact distance CDF
$g_{\infty}(r) = 1 - \exp(-m v_n \lambda_{\mathrm{p}} r^n)$. -/
def gInf (n : ℕ) (lamP m r : ℝ) : ℝ :=
  1 - Real.exp (-m * Metric.unitBallVolume n * lamP * r ^ n)
/-- Definitional equality for `gInf`. -/
theorem gInf_def : gInf = fun n lamP m r ↦
    1 - Real.exp (-m * Metric.unitBallVolume n * lamP * r ^ n) := by rfl
/-- Evaluation lemma for `gInf`. -/
@[simp, grind =] theorem gInf_apply (n : ℕ) (lamP m r : ℝ) : gInf n lamP m r =
    1 - Real.exp (-m * Metric.unitBallVolume n * lamP * r ^ n) := by rfl

private lemma tendsto_finset_sum {ι α : Type*} {s : Finset ι} {f : ι → α → ℝ} {l : Filter α}
    {c : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_rpow_nhdsGT_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun rd : ℝ ↦ rd ^ q) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun rd : ℝ ↦ rd ^ q) (𝓝 0) (𝓝 (0 ^ q)) :=
    (Real.continuous_rpow_const hq.le).tendsto 0
  rw [Real.zero_rpow hq.ne'] at ht
  exact ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

private lemma tendsto_bracket_nhdsGT_zero {n : ℕ} {lamP m r : ℝ} {S : ℝ → ℝ}
    (hS : Tendsto S (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun rd ↦ 1 - Real.exp (-Metric.unitBallVolume n * lamP *
      ((r + rd) ^ n - (r - rd) ^ n * Real.exp (-m) - S rd))) (𝓝[>] 0) (𝓝 (g0 n lamP m r)) := by
  have hid : Tendsto (fun rd : ℝ ↦ rd) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
  have hbr : Tendsto (fun rd ↦ (r + rd) ^ n - (r - rd) ^ n * Real.exp (-m) - S rd) (𝓝[>] 0)
      (𝓝 (r ^ n - r ^ n * Real.exp (-m) - 0)) := by
    simpa only [add_zero, sub_zero] using (((hid.const_add r).pow n).sub
      (((hid.const_sub r).pow n).mul_const (Real.exp (-m)))).sub hS
  have hg0 : g0 n lamP m r =
      1 - Real.exp (-Metric.unitBallVolume n * lamP * (r ^ n - r ^ n * Real.exp (-m) - 0)) := by
    rw [g0_apply]; congr 2; ring
  rw [hg0]
  exact ((Real.continuous_exp.continuousAt.tendsto.comp
    (hbr.const_mul (-Metric.unitBallVolume n * lamP))).const_sub 1).congr'
    (Eventually.of_forall fun _ ↦ rfl)

/-- As $r_{\mathrm{d}} \to 0^+$ with mean daughter count $m > 0$ fixed, `contactUpperBound1`
converges to `g0`. -/
theorem tendsto_contactUpperBound1_nhdsGT_zero {n : ℕ} (hn : 1 ≤ n) {lamP m r : ℝ}
    (hm : 0 < m) (hr : 0 < r) :
    Tendsto (fun rd ↦ contactUpperBound1 n lamP (m / (Metric.unitBallVolume n * rd ^ n)) rd r)
      (𝓝[>] 0) (𝓝 (g0 n lamP m r)) := by
  set vn := Metric.unitBallVolume n; have hvn : 0 < vn := Metric.unitBallVolume_pos n
  let C : ℝ := m * 2 ^ (n - 1) / vn; have hC : 0 < C := by positivity
  let S : ℝ → ℝ := fun rd ↦ (n.factorial : ℝ) * ∑ k ∈ Finset.range n,
    ((-1 : ℝ) ^ (n - 1 - k) / (k.factorial : ℝ)) *
      (C ^ ((k : ℝ) - (n : ℝ)) * rd ^ ((n : ℝ) - (k : ℝ))) *
      ((r + rd) ^ k - (r - rd) ^ k * Real.exp (-(2 ^ n * m / vn)))
  have hev : (fun rd ↦ contactUpperBound1 n lamP (m / (vn * rd ^ n)) rd r) =ᶠ[𝓝[>] 0]
      fun rd ↦ 1 - Real.exp (-vn * lamP * ((r + rd) ^ n - (r - rd) ^ n * Real.exp (-m) -
        S rd)) := by
    refine (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (eventually_lt_nhds hr))).mono
      fun rd ⟨hrd0, hrdr⟩ ↦ ?_
    have hrd_pos : 0 < rd := hrd0; have hrdn : rd ^ n ≠ 0 := pow_ne_zero n hrd_pos.ne'
    have hvn0 : vn ≠ 0 := hvn.ne'; have hrd1 : rd ^ (n - 1) ≠ 0 := pow_ne_zero _ hrd_pos.ne'
    have hpowrd : rd ^ n = rd ^ (n - 1) * rd := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    simp only [contactUpperBound1_apply, betaRadius_apply, min_eq_right hrdr.le,
      abs_of_pos (sub_pos.mpr hrdr), S]
    rw [show -(m / (vn * rd ^ n)) * vn * rd ^ n = -m by field_simp,
      show -(2 ^ n * (m / (vn * rd ^ n)) * rd ^ n) = -(2 ^ n * m / vn) by field_simp,
      show (m / (vn * rd ^ n)) * 2 ^ (n - 1) * rd ^ (n - 1) = C / rd by
        dsimp only [C]; rw [hpowrd]; have := hrd_pos.ne'; field_simp]
    congr 5; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (C / rd) ^ ((k : ℝ) - (n : ℝ)) = C ^ ((k : ℝ) - (n : ℝ)) * rd ^ ((n : ℝ) - (k : ℝ))
      by rw [Real.div_rpow hC.le hrd_pos.le, div_eq_mul_inv, ← Real.rpow_neg hrd_pos.le, neg_sub]]
  have hid : Tendsto (fun rd : ℝ ↦ rd) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
  have hS : Tendsto S (𝓝[>] 0) (𝓝 0) := by
    rw [show (0 : ℝ) = (n.factorial : ℝ) * ∑ _ ∈ Finset.range n, (0 : ℝ) by simp]
    refine (tendsto_finset_sum fun k hk ↦ ?_).const_mul _
    have hk_lt : (k : ℝ) < n := Nat.cast_lt.mpr (Finset.mem_range.mp hk)
    simpa using ((((tendsto_rpow_nhdsGT_zero (by linarith : 0 < (n : ℝ) - (k : ℝ))).const_mul
      (C ^ ((k : ℝ) - (n : ℝ)))).const_mul ((-1 : ℝ) ^ (n - 1 - k) / (k.factorial : ℝ))).mul
        (((hid.const_add r).pow k).sub
          (((hid.const_sub r).pow k).mul_const (Real.exp (-(2 ^ n * m / vn))))))
  exact (tendsto_bracket_nhdsGT_zero hS).congr' hev.symm

/-- As $r_{\mathrm{d}} \to 0^+$ with mean daughter count $m > 0$ fixed, `contactLowerBound1`
converges to `g0`. -/
theorem tendsto_contactLowerBound1_nhdsGT_zero {n : ℕ} (hn : 1 ≤ n) {lamP m r : ℝ}
    (hm : 0 < m) (hr : 0 < r) :
    Tendsto (fun rd ↦ contactLowerBound1 n lamP (m / (Metric.unitBallVolume n * rd ^ n)) rd r)
      (𝓝[>] 0) (𝓝 (g0 n lamP m r)) := by
  set vn := Metric.unitBallVolume n; have hvn : 0 < vn := Metric.unitBallVolume_pos n
  let S : ℝ → ℝ := fun rd ↦ (r + rd) ^ n * ∑ i ∈ Finset.range n,
    (Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i * (2 : ℝ) ^ (i + 1) *
      ((m * (r + rd) ^ n) ^ (-(((i : ℝ) + 1) / (n : ℝ))) * rd ^ ((i : ℝ) + 1)) *
      TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ)) m
  have hev : (fun rd ↦ contactLowerBound1 n lamP (m / (vn * rd ^ n)) rd r) =ᶠ[𝓝[>] 0]
      fun rd ↦ 1 - Real.exp (-vn * lamP * ((r + rd) ^ n - (r - rd) ^ n * Real.exp (-m) -
        S rd)) := by
    refine (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (eventually_lt_nhds hr))).mono
      fun rd ⟨hrd0, hrdr⟩ ↦ ?_
    have hrd_pos : 0 < rd := hrd0; have hrdn : rd ^ n ≠ 0 := pow_ne_zero n hrd_pos.ne'
    have hvn0 : vn ≠ 0 := hvn.ne'
    simp only [contactLowerBound1_apply, betaRadius_apply, min_eq_right hrdr.le,
      abs_of_pos (sub_pos.mpr hrdr), S]
    rw [show -(m / (vn * rd ^ n)) * vn * rd ^ n = -m by field_simp,
      show m / (vn * rd ^ n) * vn * rd ^ n = m by field_simp,
      show m / (vn * rd ^ n) * vn * (r + rd) ^ n = (m * (r + rd) ^ n) / rd ^ n by field_simp]
    congr 5; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrpow_rd : (rd ^ n) ^ (((i : ℝ) + 1) / (n : ℝ)) = rd ^ ((i : ℝ) + 1) := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← Real.rpow_natCast rd n, ← Real.rpow_mul hrd_pos.le, mul_div_cancel₀ _ hn0]
    rw [show ((m * (r + rd) ^ n) / rd ^ n) ^ (-(((i : ℝ) + 1) / (n : ℝ))) =
        (m * (r + rd) ^ n) ^ (-(((i : ℝ) + 1) / (n : ℝ))) * rd ^ ((i : ℝ) + 1) by
      rw [Real.div_rpow (by positivity) (pow_nonneg hrd_pos.le n), div_eq_mul_inv,
        ← Real.rpow_neg (pow_nonneg hrd_pos.le n), neg_neg, hrpow_rd]]
  have hid : Tendsto (fun rd : ℝ ↦ rd) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
  have hS : Tendsto S (𝓝[>] 0) (𝓝 0) := by
    have hsum : Tendsto (fun rd ↦ ∑ i ∈ Finset.range n,
        (Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i * (2 : ℝ) ^ (i + 1) *
          ((m * (r + rd) ^ n) ^ (-(((i : ℝ) + 1) / (n : ℝ))) * rd ^ ((i : ℝ) + 1)) *
          TauCeti.lowerIncompleteGamma (((i : ℝ) + 1) / (n : ℝ)) m) (𝓝[>] 0) (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _ ∈ Finset.range n, 0 by simp]
      refine tendsto_finset_sum fun i _ ↦ ?_
      have hbase : Tendsto (fun rd ↦ m * (r + rd) ^ n) (𝓝[>] 0) (𝓝 (m * r ^ n)) := by
        simpa using ((hid.const_add r).pow n).const_mul m
      have hrpow1 : Tendsto (fun rd ↦ (m * (r + rd) ^ n) ^ (-(((i : ℝ) + 1) / (n : ℝ))))
          (𝓝[>] 0) (𝓝 ((m * r ^ n) ^ (-(((i : ℝ) + 1) / (n : ℝ))))) :=
        (Real.continuousAt_rpow_const (m * r ^ n) (-(((i : ℝ) + 1) / (n : ℝ)))
          (Or.inl (by positivity))).tendsto.comp hbase
      simpa using ((hrpow1.mul (tendsto_rpow_nhdsGT_zero (by positivity))).const_mul
        ((Nat.choose (n - 1) i : ℝ) * (-1 : ℝ) ^ i * (2 : ℝ) ^ (i + 1))).mul_const _
    simpa using ((hid.const_add r).pow n).mul hsum
  exact (tendsto_bracket_nhdsGT_zero hS).congr' hev.symm

/-- As $r_{\mathrm{d}} \to 0^+$ with mean daughter count $m > 0$ fixed, `contactCDF` converges to
`g0` by the squeeze theorem. -/
theorem tendsto_contactCDF_nhdsGT_zero {n : ℕ} (hn : 1 ≤ n) {lamP m r : ℝ}
    (hlamP : 0 ≤ lamP) (hm : 0 < m) (hr : 0 < r) :
    Tendsto (fun rd ↦ contactCDF n lamP (m / (Metric.unitBallVolume n * rd ^ n)) rd r)
      (𝓝[>] 0) (𝓝 (g0 n lamP m r)) := by
  have hvn := Metric.unitBallVolume_pos n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_contactLowerBound1_nhdsGT_zero hn hm hr)
    (tendsto_contactUpperBound1_nhdsGT_zero hn hm hr) ?_ ?_
  · exact eventually_mem_nhdsWithin.mono fun rd (hrd : 0 < rd) ↦
      contactLowerBound1_le_contactCDF hn hlamP (div_pos hm (by positivity)) hrd hr.le
  · exact eventually_mem_nhdsWithin.mono fun rd (hrd : 0 < rd) ↦
      contactCDF_le_contactUpperBound1 hn hlamP (div_pos hm (by positivity)) hrd hr.le

private lemma tendsto_one_sub_exp_neg_div :
    Tendsto (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-1) 0 := by
    simpa using (hasDerivAt_neg (0 : ℝ)).exp
  have hslope : Tendsto (fun u : ℝ ↦ (Real.exp (-u) - 1) / u) (𝓝[≠] 0) (𝓝 (-1)) := by
    simpa [div_eq_inv_mul] using hd.tendsto_slope_zero
  have h1 : Tendsto (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (𝓝[≠] 0) (𝓝 (-(-1))) :=
    hslope.neg.congr fun u ↦ by ring
  simpa using h1

private lemma tendsto_bound2_atTop {n : ℕ} (hn : 1 ≤ n) {lamP m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    {g : ℝ → ℝ} (hg : Tendsto (fun rd ↦ g rd * (m * (r / rd) ^ n)) atTop (𝓝 (m * r ^ n))) :
    Tendsto (fun rd ↦ 1 - Real.exp (-Metric.unitBallVolume n * lamP * (g rd *
      (1 - Real.exp (-Metric.unitBallVolume n * (m / (Metric.unitBallVolume n * rd ^ n)) *
        r ^ n))))) atTop (𝓝 (gInf n lamP m r)) := by
  let vn := Metric.unitBallVolume n; have hvn : 0 < vn := Metric.unitBallVolume_pos n
  let t : ℝ → ℝ := fun rd ↦ m * (r / rd) ^ n
  have ht0 : Tendsto t atTop (𝓝 0) := by
    have hr_div : Tendsto (fun rd : ℝ ↦ r / rd) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [t, show n ≠ 0 by omega] using (hr_div.pow n).const_mul m
  have hratio : Tendsto (fun rd ↦ (1 - Real.exp (-t rd)) / t rd) atTop (𝓝 1) :=
    tendsto_one_sub_exp_neg_div.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hrd ↦
        (by dsimp only [t]; positivity : 0 < t _).ne'))
  have hev : (fun rd ↦ 1 - Real.exp (-vn * lamP * (g rd * (1 - Real.exp (-vn *
      (m / (vn * rd ^ n)) * r ^ n))))) =ᶠ[atTop] fun rd ↦ 1 - Real.exp (-vn * lamP *
        (g rd * t rd * ((1 - Real.exp (-t rd)) / t rd))) := by
    refine (eventually_gt_atTop (0 : ℝ)).mono fun rd hrd ↦ ?_
    dsimp only; have hvn0 : vn ≠ 0 := hvn.ne'; have hrdn : rd ^ n ≠ 0 := pow_ne_zero n hrd.ne'
    have ht_ne : t rd ≠ 0 := mul_ne_zero hm.ne' (pow_ne_zero n (div_ne_zero hr.ne' hrd.ne'))
    rw [show -vn * (m / (vn * rd ^ n)) * r ^ n = -(t rd) by
      dsimp only [t]; rw [div_pow]; field_simp, mul_assoc (g rd), mul_div_cancel₀ _ ht_ne]
  have hlim : Tendsto (fun rd ↦ 1 - Real.exp (-vn * lamP *
      (g rd * t rd * ((1 - Real.exp (-t rd)) / t rd)))) atTop (𝓝 (gInf n lamP m r)) := by
    have hgInf : gInf n lamP m r = 1 - Real.exp (-vn * lamP * (m * r ^ n * 1)) := by
      rw [gInf_apply]; congr 2; ring
    rw [hgInf]
    exact ((Real.continuous_exp.continuousAt.tendsto.comp
      ((hg.mul hratio).const_mul (-vn * lamP))).const_sub 1).congr'
      (Eventually.of_forall fun _ ↦ rfl)
  exact hlim.congr' hev.symm

/-- As $r_{\mathrm{d}} \to \infty$ with mean daughter count $m \ge 0$ fixed, `contactUpperBound2`
converges to `gInf`. -/
theorem tendsto_contactUpperBound2_atTop {n : ℕ} (hn : 1 ≤ n) {lamP m r : ℝ}
    (hm : 0 ≤ m) (hr : 0 < r) :
    Tendsto (fun rd ↦ contactUpperBound2 n lamP (m / (Metric.unitBallVolume n * rd ^ n)) rd r)
      atTop (𝓝 (gInf n lamP m r)) := by
  rcases hm.eq_or_lt with rfl | hm_pos
  · simp [contactUpperBound2_apply, gInf_apply]
  have hr_div : Tendsto (fun rd : ℝ ↦ r / rd) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hev : (fun rd ↦ (r + rd) ^ n * (m * (r / rd) ^ n)) =ᶠ[atTop]
      fun rd ↦ m * r ^ n * (r / rd + 1) ^ n :=
    (eventually_gt_atTop (0 : ℝ)).mono fun rd hrd ↦ by
      dsimp only; have hrd0 : rd ≠ 0 := hrd.ne'
      rw [show r / rd + 1 = (r + rd) / rd by field_simp, div_pow, div_pow]; ring
  have hlim : Tendsto (fun rd ↦ m * r ^ n * (r / rd + 1) ^ n) atTop (𝓝 (m * r ^ n)) := by
    simpa using ((hr_div.add_const 1).pow n).const_mul (m * r ^ n)
  refine (tendsto_bound2_atTop hn hm_pos hr (hlim.congr' hev.symm)).congr' ?_
  exact (eventually_gt_atTop r).mono fun rd hrd ↦ by
    simp only [contactUpperBound2_apply, betaRadius_apply, min_eq_left hrd.le]

/-- As $r_{\mathrm{d}} \to \infty$ with mean daughter count $m \ge 0$ fixed, `contactLowerBound2`
converges to `gInf`. -/
theorem tendsto_contactLowerBound2_atTop {n : ℕ} (hn : 1 ≤ n) {lamP m r : ℝ}
    (hm : 0 ≤ m) (hr : 0 < r) :
    Tendsto (fun rd ↦ contactLowerBound2 n lamP (m / (Metric.unitBallVolume n * rd ^ n)) rd r)
      atTop (𝓝 (gInf n lamP m r)) := by
  rcases hm.eq_or_lt with rfl | hm_pos
  · simp [contactLowerBound2_apply, gInf_apply]
  have hr_div : Tendsto (fun rd : ℝ ↦ r / rd) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hev : (fun rd ↦ (rd - r) ^ n * (m * (r / rd) ^ n)) =ᶠ[atTop]
      fun rd ↦ m * r ^ n * (1 - r / rd) ^ n :=
    (eventually_gt_atTop (0 : ℝ)).mono fun rd hrd ↦ by
      dsimp only; have hrd0 : rd ≠ 0 := hrd.ne'
      rw [show 1 - r / rd = (rd - r) / rd by field_simp, div_pow, div_pow]; ring
  have hlim : Tendsto (fun rd ↦ m * r ^ n * (1 - r / rd) ^ n) atTop (𝓝 (m * r ^ n)) := by
    simpa using ((hr_div.const_sub 1).pow n).const_mul (m * r ^ n)
  refine (tendsto_bound2_atTop hn hm_pos hr (hlim.congr' hev.symm)).congr' ?_
  refine (eventually_gt_atTop r).mono fun rd hrd ↦ ?_
  simp only [contactLowerBound2_apply, betaRadius_apply, min_eq_left hrd.le,
    abs_sub_comm r rd, abs_of_pos (sub_pos.mpr hrd)]
  rw [show -(m / (Metric.unitBallVolume n * rd ^ n)) * Metric.unitBallVolume n * r ^ n =
    -Metric.unitBallVolume n * (m / (Metric.unitBallVolume n * rd ^ n)) * r ^ n by ring]

/-- As $r_{\mathrm{d}} \to \infty$ with mean daughter count $m \ge 0$ fixed, `contactCDF`
converges to `gInf` by the squeeze theorem. -/
theorem tendsto_contactCDF_atTop {n : ℕ} (hn : 1 ≤ n) {lamP m r : ℝ}
    (hlamP : 0 ≤ lamP) (hm : 0 ≤ m) (hr : 0 < r) :
    Tendsto (fun rd ↦ contactCDF n lamP (m / (Metric.unitBallVolume n * rd ^ n)) rd r)
      atTop (𝓝 (gInf n lamP m r)) := by
  have hvn := Metric.unitBallVolume_pos n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_contactLowerBound2_atTop hn hm hr)
    (tendsto_contactUpperBound2_atTop hn hm hr) ?_ ?_
  · exact (eventually_ge_atTop (0 : ℝ)).mono fun rd hrd ↦
      contactLowerBound2_le_contactCDF hn hlamP (div_nonneg hm (by positivity)) hrd hr.le
  · exact (eventually_ge_atTop (0 : ℝ)).mono fun rd hrd ↦
      contactCDF_le_contactUpperBound2 hn hlamP (div_nonneg hm (by positivity)) hrd hr.le

end Papers.arxiv_1909_11422

end
