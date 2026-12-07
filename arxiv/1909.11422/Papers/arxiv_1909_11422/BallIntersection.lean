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

public import PaperLib.Geometry.Euclidean.BallIntersection
public import PaperLib.Geometry.Sphere.CapVolume
public import TauCeti.Geometry.Euclidean.Volume.Polar
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Intersection Volume of Two $n$-Dimensional Euclidean Balls

Volume, $n = 1, 2$ formulas, Appendix E scaling, Appendix B bounds (Figure 2), radial slice area,
Lipschitz continuity, and Appendix F radial derivative in `EuclideanSpace ℝ (Fin n)`, under
standard Lean axioms.

## Source correspondence (`Arxiv_version_1.tex`)
* `178-181`, `236-259`, `458-502` (Appendix B, Figure 2), `635-640` (Appendix E, Eq. (15)),
  `743-758` (Appendix F): `betaRadius`, `ballInterVol`,
  `ballInterVol_one`, `ballInterVol_fin_two`, `ballInterVol_div_scaling`, `ballInterVol_le_box`,
  `ballInterVol_ge_inscribedBall`, `sphereSliceArea`,
  `ballInterVol_eq_intervalIntegral_sphereSliceArea`, `hasDerivAt_ballInterVol_of_ne`.

## Formalization Notes
* `Arxiv_version_1.tex:501` writes the inscribed ball center coordinate as `(r + r_d - x) / 2`;
  the true center touching both boundaries `x - r_d` and `r` is `((r - r_d + x) / 2) • e₀` with
  radius `(r + r_d - x) / 2`, leaving the lower bound `ballInterVol_ge_inscribedBall` intact.
-/

public section

noncomputable section

namespace Papers.arxiv_1909_11422

open EuclideanGeometry Filter MeasureTheory Metric Module Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

/-! ### Core Definitions and Basic API -/

/-- Minimum radius $\beta(r) = \min(r, r_{\mathrm{d}})$. -/
def betaRadius (r r_d : ℝ) : ℝ := min r r_d
/-- Definitional equality for `betaRadius`. -/
theorem betaRadius_def : betaRadius = fun r r_d ↦ min r r_d := by rfl
/-- Evaluation lemma for `betaRadius`. -/
@[simp, grind =] theorem betaRadius_apply (r r_d : ℝ) : betaRadius r r_d = min r r_d := by rfl
/-- Nonnegativity of `betaRadius`. -/
theorem betaRadius_nonneg {r r_d : ℝ} (hr : 0 ≤ r) (hrd : 0 ≤ r_d) :
    0 ≤ betaRadius r r_d := le_min hr hrd
/-- Strict positivity of `betaRadius`. -/
theorem betaRadius_pos {r r_d : ℝ} (hr : 0 < r) (hrd : 0 < r_d) :
    0 < betaRadius r r_d := lt_min hr hrd
/-- `betaRadius r r_d ≤ r`. -/
theorem betaRadius_le_left (r r_d : ℝ) : betaRadius r r_d ≤ r := min_le_left r r_d
/-- `betaRadius r r_d ≤ r_d`. -/
theorem betaRadius_le_right (r r_d : ℝ) : betaRadius r r_d ≤ r_d := min_le_right r r_d
/-- Symmetry of `betaRadius`. -/
theorem betaRadius_comm (r r_d : ℝ) : betaRadius r r_d = betaRadius r_d r := min_comm r r_d

/-- Identity $r + r_{\mathrm{d}} - |r - r_{\mathrm{d}}| = 2 \min(r, r_{\mathrm{d}})$. -/
theorem add_sub_abs_sub_eq_two_mul_betaRadius (r r_d : ℝ) :
    r + r_d - |r - r_d| = 2 * betaRadius r r_d := by
  rw [betaRadius_apply]; rcases le_total r r_d with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- First standard coordinate unit vector in `EuclideanSpace ℝ (Fin n)` for `1 ≤ n`. -/
def axisUnitVec (n : ℕ) (hn : 1 ≤ n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single ⟨0, hn⟩ 1
/-- Definitional equality for `axisUnitVec`. -/
theorem axisUnitVec_def (n : ℕ) (hn : 1 ≤ n) :
    axisUnitVec n hn = EuclideanSpace.single ⟨0, hn⟩ 1 := by rfl
/-- Coordinate evaluation of `axisUnitVec`. -/
@[simp, grind =] theorem axisUnitVec_apply (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    axisUnitVec n hn i = if i = ⟨0, hn⟩ then 1 else 0 := by
  rw [axisUnitVec_def]; exact PiLp.single_apply 2 ℝ ⟨0, hn⟩ 1 i
/-- `axisUnitVec n hn` has unit Euclidean norm. -/
@[simp, grind =] theorem norm_axisUnitVec (n : ℕ) (hn : 1 ≤ n) :
    ‖axisUnitVec n hn‖ = 1 := by rw [axisUnitVec_def]; simp
/-- `axisUnitVec n hn` is nonzero. -/
theorem axisUnitVec_ne_zero (n : ℕ) (hn : 1 ≤ n) : axisUnitVec n hn ≠ 0 := fun h ↦ by
  have := norm_axisUnitVec n hn; simp [h] at this
/-- Distance from `0` to `x • axisUnitVec n hn` equals `|x|`. -/
theorem dist_zero_smul_axisUnitVec (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    dist (0 : EuclideanSpace ℝ (Fin n)) (x • axisUnitVec n hn) = |x| := by
  rw [dist_zero_left, norm_smul, Real.norm_eq_abs, norm_axisUnitVec, mul_one]

/-- Volume $\mathcal{A}(r, r_{\mathrm{d}}, x)$ of `ball 0 r ∩ ball (x • axisUnitVec n hn) r_d`
in `EuclideanSpace ℝ (Fin n)` (and `0` for `n = 0`). -/
def ballInterVol (n : ℕ) (r r_d x : ℝ) : ℝ :=
  if hn : 1 ≤ n then volume.real
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ Metric.ball (x • axisUnitVec n hn) r_d)
  else 0
/-- Definitional equality for `ballInterVol`. -/
theorem ballInterVol_def : ballInterVol = fun n r r_d x ↦ if hn : 1 ≤ n then volume.real
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ Metric.ball (x • axisUnitVec n hn) r_d)
    else 0 := by rfl
/-- Evaluation of `ballInterVol` for `1 ≤ n`. -/
theorem ballInterVol_of_one_le {n : ℕ} (hn : 1 ≤ n) (r r_d x : ℝ) :
    ballInterVol n r r_d x = volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩
      Metric.ball (x • axisUnitVec n hn) r_d) := by
  rw [ballInterVol_def]; dsimp only; split_ifs; rfl
/-- In dimension `0`, `ballInterVol` vanishes. -/
@[simp, grind =] theorem ballInterVol_zero_dim (r r_d x : ℝ) : ballInterVol 0 r r_d x = 0 := by
  rw [ballInterVol_def]; simp
/-- Nonnegativity of `ballInterVol`. -/
theorem ballInterVol_nonneg (n : ℕ) (r r_d x : ℝ) : 0 ≤ ballInterVol n r r_d x := by
  rw [ballInterVol_def]; dsimp only; split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
/-- `ballInterVol` vanishes when `r ≤ 0`. -/
theorem ballInterVol_of_nonpos_left {n : ℕ} {r : ℝ} (hr : r ≤ 0) (r_d x : ℝ) :
    ballInterVol n r r_d x = 0 := by
  rw [ballInterVol_def]; dsimp only; split_ifs <;> simp [Metric.ball_eq_empty.mpr hr]
/-- `ballInterVol` vanishes when `r_d ≤ 0`. -/
theorem ballInterVol_of_nonpos_right {n : ℕ} (r : ℝ) {r_d : ℝ} (hrd : r_d ≤ 0) (x : ℝ) :
    ballInterVol n r r_d x = 0 := by
  rw [ballInterVol_def]; dsimp only; split_ifs <;> simp [Metric.ball_eq_empty.mpr hrd]
/-- At `r = 0`, `ballInterVol` vanishes. -/
@[simp, grind =] theorem ballInterVol_zero_left (n : ℕ) (r_d x : ℝ) :
    ballInterVol n 0 r_d x = 0 := ballInterVol_of_nonpos_left le_rfl r_d x
/-- At `r_d = 0`, `ballInterVol` vanishes. -/
@[simp, grind =] theorem ballInterVol_zero_right (n : ℕ) (r x : ℝ) :
    ballInterVol n r 0 x = 0 := ballInterVol_of_nonpos_right r le_rfl x

private lemma volume_real_ball_eq {n : ℕ} (hn : 1 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 ≤ r) : volume.real (Metric.ball c r) = Metric.unitBallVolume n * r ^ n := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Metric.ball_zero, zero_pow (by omega : n ≠ 0)]
  · rw [Measure.addHaar_real_ball_center volume c r,
      Metric.volume_real_ball_euclideanSpace_of_pos n hr_pos]

private lemma pow_sub_pow_le : ∀ (n : ℕ) {a b R : ℝ}, 0 ≤ a → a ≤ b → b ≤ R →
    b ^ n - a ^ n ≤ (n : ℝ) * R ^ (n - 1) * (b - a)
  | 0, _, _, _, _, _, _ => by simp
  | 1, _, _, _, _, _, _ => by simp
  | n + 2, a, b, R, ha, hab, hbR => by
    have ih := pow_sub_pow_le (n + 1) ha hab hbR
    have h1 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (ha.trans hab) hbR (n + 1)) (sub_nonneg.mpr hab)
    have h2 := mul_le_mul (hab.trans hbR) ih
      (sub_nonneg.mpr (pow_le_pow_left₀ ha hab (n + 1))) (ha.trans (hab.trans hbR))
    push_cast at h2 ⊢
    linarith [show b ^ (n + 2) - a ^ (n + 2) =
        b ^ (n + 1) * (b - a) + a * (b ^ (n + 1) - a ^ (n + 1)) by ring,
      show R * ((n + 1 : ℝ) * R ^ n * (b - a)) = (n + 1 : ℝ) * R ^ (n + 1) * (b - a) by ring]

/-! ### Rotational/Translational Invariance and Boundary Cases -/

/-- Translational and rotational invariance: for `1 ≤ n` and `x₁, x₂ ∈ EuclideanSpace ℝ (Fin n)`,
`volume.real (Metric.ball x₁ r ∩ Metric.ball x₂ r_d) = ballInterVol n r r_d (dist x₁ x₂)`. -/
theorem ballInterVol_eq_volume_real_ball_inter_ball {n : ℕ} (hn : 1 ≤ n)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (r r_d : ℝ) : volume.real
      (Metric.ball x₁ r ∩ Metric.ball x₂ r_d) = ballInterVol n r r_d (dist x₁ x₂) := by
  rw [ballInterVol_of_one_le hn]
  rcases le_or_gt r 0 with hr | hr; · simp [Metric.ball_eq_empty.mpr hr]
  rcases le_or_gt r_d 0 with hrd | hrd; · simp [Metric.ball_eq_empty.mpr hrd]
  have hd : dist (0 : EuclideanSpace ℝ (Fin n)) (dist x₁ x₂ • axisUnitVec n hn) = dist x₁ x₂ := by
    rw [dist_zero_smul_axisUnitVec, abs_of_nonneg dist_nonneg]
  rcases le_or_gt (dist x₁ x₂) |r - r_d| with hle | hgt
  · rw [volume_real_ball_inter_ball_of_le_abs_sub hn hr.le hrd.le hle,
      volume_real_ball_inter_ball_of_le_abs_sub hn hr.le hrd.le (by rwa [hd])]
  rcases le_or_gt (r + r_d) (dist x₁ x₂) with hadd | hlt
  · rw [volume_real_ball_inter_ball_of_add_le hr.le hrd.le hadd,
      volume_real_ball_inter_ball_of_add_le hr.le hrd.le (by rwa [hd])]
  · rw [volume_real_ball_inter_ball_of_lt hn hr hrd hgt hlt,
      volume_real_ball_inter_ball_of_lt hn hr hrd (by rwa [hd]) (by rwa [hd]), hd]

/-- `ballInterVol` depends on `x` only through `|x|`. -/
theorem ballInterVol_abs (n : ℕ) (r r_d x : ℝ) :
    ballInterVol n r r_d |x| = ballInterVol n r r_d x := by
  by_cases hn : 1 ≤ n <;> [skip; simp [show n = 0 by omega]]
  simpa only [dist_zero_smul_axisUnitVec, ← ballInterVol_of_one_le hn] using
    (ballInterVol_eq_volume_real_ball_inter_ball hn 0 (x • axisUnitVec n hn) r r_d).symm

/-- Symmetry of `ballInterVol` under negating `x`. -/
theorem ballInterVol_neg_dist (n : ℕ) (r r_d x : ℝ) :
    ballInterVol n r r_d (-x) = ballInterVol n r r_d x := by
  rw [← ballInterVol_abs, abs_neg, ballInterVol_abs]

/-- Symmetry of `ballInterVol` in the two radii `r` and `r_d`. -/
theorem ballInterVol_comm (n : ℕ) (r r_d x : ℝ) :
    ballInterVol n r r_d x = ballInterVol n r_d r x := by
  by_cases hn : 1 ≤ n <;> [skip; simp [show n = 0 by omega]]
  rw [← ballInterVol_abs n r r_d x, ← ballInterVol_abs n r_d r x]
  have h1 := ballInterVol_eq_volume_real_ball_inter_ball hn 0 (x • axisUnitVec n hn) r r_d
  have h2 := ballInterVol_eq_volume_real_ball_inter_ball hn (x • axisUnitVec n hn) 0 r_d r
  rw [dist_zero_smul_axisUnitVec] at h1; rw [dist_comm, dist_zero_smul_axisUnitVec] at h2
  rw [← h1, ← h2, inter_comm]

/-- When `0 ≤ x ≤ |r - r_d|`,
`ballInterVol n r r_d x = Metric.unitBallVolume n * betaRadius r r_d ^ n`. -/
theorem ballInterVol_of_le_abs_sub {n : ℕ} (hn : 1 ≤ n) {r r_d x : ℝ} (hr : 0 ≤ r)
    (hrd : 0 ≤ r_d) (hx0 : 0 ≤ x) (hx : x ≤ |r - r_d|) :
    ballInterVol n r r_d x = Metric.unitBallVolume n * betaRadius r r_d ^ n := by
  rw [ballInterVol_of_one_le hn, betaRadius_apply]
  exact volume_real_ball_inter_ball_of_le_abs_sub hn hr hrd
    (by rwa [dist_zero_smul_axisUnitVec, abs_of_nonneg hx0])

/-- When `r + r_d ≤ x`, `ballInterVol n r r_d x = 0`. -/
theorem ballInterVol_of_add_le {n : ℕ} {r r_d x : ℝ} (hx : r + r_d ≤ x) :
    ballInterVol n r r_d x = 0 := by
  by_cases hn : 1 ≤ n <;> [skip; simp [show n = 0 by omega]]
  rcases le_or_gt r 0 with hr | hr; · exact ballInterVol_of_nonpos_left hr r_d x
  rcases le_or_gt r_d 0 with hrd | hrd; · exact ballInterVol_of_nonpos_right r hrd x
  rw [ballInterVol_of_one_le hn]
  exact volume_real_ball_inter_ball_of_add_le hr.le hrd.le
    (by rw [dist_zero_smul_axisUnitVec, abs_of_nonneg (by linarith)]; exact hx)

/-- Upper bound `ballInterVol n r r_d x ≤ Metric.unitBallVolume n * betaRadius r r_d ^ n`. -/
theorem ballInterVol_le_ball {n : ℕ} (hn : 1 ≤ n) {r r_d : ℝ} (hr : 0 ≤ r) (hrd : 0 ≤ r_d)
    (x : ℝ) : ballInterVol n r r_d x ≤ Metric.unitBallVolume n * betaRadius r r_d ^ n := by
  rw [ballInterVol_of_one_le hn, betaRadius_apply]; rcases le_total r r_d with h | h
  · rw [min_eq_left h, ← volume_real_ball_eq hn (0 : EuclideanSpace ℝ (Fin n)) hr]
    exact measureReal_mono inter_subset_left measure_ball_lt_top.ne
  · rw [min_eq_right h, ← volume_real_ball_eq hn (x • axisUnitVec n hn) hrd]
    exact measureReal_mono inter_subset_right measure_ball_lt_top.ne

/-- Monotonicity of `ballInterVol n r r_d x` in `r`. -/
theorem ballInterVol_mono_r (n : ℕ) (r_d x : ℝ) :
    Monotone fun r ↦ ballInterVol n r r_d x := fun _ _ hr ↦ by
  dsimp only; by_cases hn : 1 ≤ n <;> [skip; simp [show n = 0 by omega]]
  rw [ballInterVol_of_one_le hn, ballInterVol_of_one_le hn]
  exact measureReal_mono (inter_subset_inter_left _ (Metric.ball_subset_ball hr))
    (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left))

/-- Monotonicity of `ballInterVol n r r_d x` in `r_d`. -/
theorem ballInterVol_mono_r_d (n : ℕ) (r x : ℝ) :
    Monotone fun r_d ↦ ballInterVol n r r_d x := fun _ _ hr ↦ by
  dsimp only; rw [ballInterVol_comm n r _ x, ballInterVol_comm n r _ x]
  exact ballInterVol_mono_r n r x hr

/-- Uniform global Lipschitz bound on `x ↦ ballInterVol n r r_d x` for `r_d ≥ 0`. -/
theorem ballInterVol_abs_sub_dist_le (n : ℕ) (r : ℝ) {r_d : ℝ} (hrd : 0 ≤ r_d) (x₁ x₂ : ℝ) :
    |ballInterVol n r r_d x₁ - ballInterVol n r r_d x₂| ≤
      (n : ℝ) * Metric.unitBallVolume n * r_d ^ (n - 1) * |x₁ - x₂| := by
  classical
  by_cases hn : 1 ≤ n <;> [skip; simp [show n = 0 by omega]]
  let e₀ := axisUnitVec n hn
  have hdiff (y₁ y₂ : ℝ) : ballInterVol n r r_d y₁ - ballInterVol n r r_d y₂ ≤
      (n : ℝ) * Metric.unitBallVolume n * r_d ^ (n - 1) * |y₁ - y₂| := by
    let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 r
    let A₁ := Metric.ball (y₁ • e₀) r_d; let A₂ := Metric.ball (y₂ • e₀) r_d
    let δ := |y₁ - y₂|; let a := max 0 (r_d - δ)
    have har : a ≤ r_d := max_le hrd (by linarith [abs_nonneg (y₁ - y₂)])
    have hsub : B ∩ A₁ ⊆ (B ∩ A₂) ∪ (A₁ \ Metric.ball (y₁ • e₀) a) := fun z ⟨hzB, hz1⟩ ↦
      if hz2 : z ∈ A₂ then Or.inl ⟨hzB, hz2⟩ else Or.inr ⟨hz1, fun hza ↦ hz2 <| by
        rw [Metric.mem_ball] at hza ⊢
        have hdc : dist (y₁ • e₀) (y₂ • e₀) = δ := by
          rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, norm_axisUnitVec, mul_one]
        rcases lt_max_iff.mp hza with h0 | h0 <;> [linarith [dist_nonneg (x := z) (y := y₁ • e₀)];
          linarith [dist_triangle z (y₁ • e₀) (y₂ • e₀)]]⟩
    have h12 : volume.real (B ∩ A₁) ≤ volume.real (B ∩ A₂) +
        volume.real (A₁ \ Metric.ball (y₁ • e₀) a) := (measureReal_mono hsub
      (measure_union_lt_top ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top)
        ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top)).ne).trans
        (measureReal_union_le _ _)
    have hω := (Metric.unitBallVolume_pos n).le
    have h3 : volume.real (A₁ \ Metric.ball (y₁ • e₀) a) ≤
        (n : ℝ) * Metric.unitBallVolume n * r_d ^ (n - 1) * δ := by
      rw [measureReal_sdiff (Metric.ball_subset_ball har) measurableSet_ball
          measure_ball_lt_top.ne, volume_real_ball_eq hn _ hrd,
        volume_real_ball_eq hn _ (le_max_left _ _), ← mul_sub]
      refine (mul_le_mul_of_nonneg_left ((pow_sub_pow_le n (le_max_left _ _) har le_rfl).trans
        (mul_le_mul_of_nonneg_left (by linarith [le_max_right 0 (r_d - δ)] : r_d - a ≤ δ)
          (by positivity))) hω).trans_eq (by ring)
    rw [ballInterVol_of_one_le hn, ballInterVol_of_one_le hn]; linarith
  exact abs_sub_le_iff.mpr ⟨hdiff x₁ x₂, by simpa only [abs_sub_comm] using hdiff x₂ x₁⟩

/-- Continuity of `x ↦ ballInterVol n r r_d x`. -/
theorem continuous_ballInterVol_dist (n : ℕ) (r r_d : ℝ) :
    Continuous fun x ↦ ballInterVol n r r_d x := by
  rcases le_or_gt r_d 0 with hrd | hrd
  · simpa [funext (ballInterVol_of_nonpos_right r hrd)] using continuous_const
  · have hω := (Metric.unitBallVolume_pos n).le
    refine (LipschitzWith.of_dist_le_mul (K := ⟨(n : ℝ) * Metric.unitBallVolume n * r_d ^ (n - 1),
      by positivity⟩) fun x₁ x₂ ↦ ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]; exact ballInterVol_abs_sub_dist_le n r hrd.le x₁ x₂

/-- Measurability of `x ↦ ballInterVol n r r_d x`. -/
theorem measurable_ballInterVol_dist (n : ℕ) (r r_d : ℝ) :
    Measurable fun x ↦ ballInterVol n r r_d x := (continuous_ballInterVol_dist n r r_d).measurable

/-! ### Special Cases ($n = 1$ and $n = 2$) -/

private lemma norm_euclideanFinOne (y : EuclideanSpace ℝ (Fin 1)) : ‖y‖ = |y 0| :=
  (sq_eq_sq₀ (norm_nonneg y) (abs_nonneg (y 0))).mp <| by
    rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]

/-- Exact 1-D intersection length for `x ≥ 0`:
`ballInterVol 1 r r_d x = max 0 (min (r + r_d - x) (2 * betaRadius r r_d))`. -/
theorem ballInterVol_one (r r_d : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ballInterVol 1 r r_d x = max 0 (min (r + r_d - x) (2 * betaRadius r r_d)) := by
  rw [ballInterVol_of_one_le le_rfl]
  let a := max (-r) (x - r_d); let b := min r (x + r_d); let e₀ := axisUnitVec 1 le_rfl
  let B : Set (Fin 1 → ℝ) := Set.pi Set.univ (fun _ ↦ Ioo a b)
  have hpre : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r ∩ Metric.ball (x • e₀) r_d =
      WithLp.ofLp ⁻¹' B := by
    ext y; simp only [Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero,
      Set.mem_preimage, B, Set.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_one,
      mem_Ioo, a, b, max_lt_iff, lt_min_iff]
    rw [norm_euclideanFinOne y, show ‖y - x • e₀‖ = |y 0 - x| by
      simpa [e₀] using norm_euclideanFinOne (y - x • e₀), abs_lt, abs_lt]
    constructor <;> rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have hba : b - a = min (r + r_d - x) (2 * betaRadius r r_d) := by
    dsimp only [a, b]; rw [betaRadius_apply]; simp only [min_def, max_def]; split_ifs <;> linarith
  rw [← hba, hpre, Measure.real_def, (PiLp.volume_preserving_ofLp (Fin 1)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet]
  change (volume (Set.pi Set.univ (fun _ : Fin 1 ↦ Ioo a b))).toReal = max 0 (b - a)
  rw [Real.volume_pi_Ioo, Fin.prod_univ_one, ENNReal.toReal_ofReal', max_comm]

/-- Exact 1-D intersection length for `0 ≤ x ≤ r + r_d`. -/
theorem ballInterVol_one_of_le_add {r r_d x : ℝ} (hr : 0 ≤ r) (hrd : 0 ≤ r_d) (hx0 : 0 ≤ x)
    (hx : x ≤ r + r_d) : ballInterVol 1 r r_d x = min (r + r_d - x) (2 * betaRadius r r_d) := by
  rw [ballInterVol_one r r_d hx0,
    max_eq_right (le_min (sub_nonneg.mpr hx) (mul_nonneg two_pos.le (betaRadius_nonneg hr hrd)))]

/-- Exact 2-D intersection area for `0 < r, r_d` and `|r - r_d| < x < r + r_d`. -/
theorem ballInterVol_fin_two {r r_d x : ℝ} (hr : 0 < r) (hrd : 0 < r_d)
    (hx1 : |r - r_d| < x) (hx2 : x < r + r_d) :
    ballInterVol 2 r r_d x =
      r_d ^ 2 * Real.arccos ((x ^ 2 + r_d ^ 2 - r ^ 2) / (2 * x * r_d)) +
        r ^ 2 * Real.arccos ((x ^ 2 + r ^ 2 - r_d ^ 2) / (2 * x * r)) -
          (1 / 2) * Real.sqrt (((r_d + r) ^ 2 - x ^ 2) * (x ^ 2 - (r_d - r) ^ 2)) := by
  have hd : dist (0 : EuclideanSpace ℝ (Fin 2)) (x • axisUnitVec 2 (by norm_num)) = x := by
    rw [dist_zero_smul_axisUnitVec, abs_of_nonneg ((abs_nonneg _).trans hx1.le)]
  rw [ballInterVol_of_one_le (by norm_num), volume_real_ball_inter_ball_fin_two hr hrd
    (by rwa [hd]) (by rwa [hd]), hd, add_comm (r ^ 2 * Real.arccos _)]
  congr 2; ring_nf

/-! ### Scaling Homogeneity (Appendix E) -/

private lemma smul_inv_ball_eq {n : ℕ} (hn : 1 ≤ n) {x r_d k : ℝ} (hk : 0 < k) :
    Metric.ball ((x / k) • axisUnitVec n hn) (r_d / k) =
      k⁻¹ • Metric.ball (x • axisUnitVec n hn) r_d := by
  ext y; simp only [Metric.mem_ball, dist_eq_norm, Set.mem_smul_set_iff_inv_smul_mem₀
    (inv_ne_zero hk.ne'), inv_inv]
  rw [show k • y - x • axisUnitVec n hn = k • (y - (x / k) • axisUnitVec n hn) by
    rw [smul_sub, smul_smul, mul_div_cancel₀ _ hk.ne'], norm_smul, Real.norm_of_nonneg hk.le,
    mul_comm, lt_div_iff₀ hk]

/-- Homogeneity of `ballInterVol` under positive scaling `k > 0`. -/
theorem ballInterVol_div_scaling (n : ℕ) (r r_d x : ℝ) {k : ℝ} (hk : 0 < k) :
    ballInterVol n (r / k) (r_d / k) (x / k) = ballInterVol n r r_d x / k ^ n := by
  by_cases hn : 1 ≤ n <;> [skip; simp [show n = 0 by omega]]
  rw [ballInterVol_of_one_le hn, ballInterVol_of_one_le hn, smul_inv_ball_eq hn hk,
    show Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / k) =
      k⁻¹ • Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r by
      simpa only [zero_div, zero_smul] using smul_inv_ball_eq hn (x := 0) (r_d := r) hk,
    ← Set.smul_set_inter₀ (inv_ne_zero hk.ne'), Measure.real_def,
    Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hk.le), finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hk.le) n),
    ← Measure.real_def, inv_pow, div_eq_inv_mul]

/-! ### Appendix B / Figure 2 Bounds -/

/-- Hyperrectangle upper bound on `ballInterVol` for `1 ≤ n`, `0 ≤ r, r_d`, `x ≤ r + r_d`. -/
theorem ballInterVol_le_box {n : ℕ} (hn : 1 ≤ n) {r r_d x : ℝ} (hr : 0 ≤ r) (hrd : 0 ≤ r_d)
    (hx : x ≤ r + r_d) :
    ballInterVol n r r_d x ≤ (2 * betaRadius r r_d) ^ (n - 1) * (r + r_d - x) := by
  rw [ballInterVol_of_one_le hn]
  let i₀ : Fin n := ⟨0, hn⟩; let e₀ := axisUnitVec n hn
  let a : Fin n → ℝ := fun j ↦ if j = i₀ then x - r_d else -betaRadius r r_d
  let b : Fin n → ℝ := fun j ↦ if j = i₀ then r else betaRadius r r_d
  let box : Set (Fin n → ℝ) := Set.pi Set.univ fun j ↦ Ioo (a j) (b j)
  have hle (z : EuclideanSpace ℝ (Fin n)) (k : Fin n) : |z k| ≤ ‖z‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z k
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ Metric.ball (x • e₀) r_d ⊆
      @WithLp.ofLp 2 (Fin n → ℝ) ⁻¹' box := fun y ⟨hy1, hy2⟩ j _ ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hy1; rw [Metric.mem_ball, dist_eq_norm] at hy2
    by_cases hj : j = i₀
    · subst hj; simp only [a, b, ite_true, mem_Ioo]; rw [← norm_sub_rev] at hy2
      exact ⟨by linarith [(by simpa [e₀, i₀] using le_abs_self (x - y i₀) :
        x - y i₀ ≤ |(x • e₀ - y) i₀|).trans_lt ((hle _ i₀).trans_lt hy2)],
        (le_abs_self _).trans_lt ((hle y i₀).trans_lt hy1)⟩
    · simp only [a, b, hj, ite_false, mem_Ioo, betaRadius_apply]
      exact abs_lt.mp (lt_min ((hle y j).trans_lt hy1)
        (by simpa [e₀, i₀, hj] using (hle (y - x • e₀) j).trans_lt hy2))
  have hab : a ≤ b := fun j ↦ by
    by_cases hj : j = i₀ <;> simp only [a, b, hj, ite_true, ite_false] <;>
      linarith [betaRadius_nonneg hr hrd]
  have hbox : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hmp := (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage hbox.nullMeasurableSet
  refine (measureReal_mono hsub ?_).trans_eq ?_
  · rw [hmp, Real.volume_pi_Ioo]; exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
  rw [Measure.real_def, hmp, Real.volume_pi_Ioo_toReal hab, ← Finset.mul_prod_erase Finset.univ _
    (Finset.mem_univ i₀), show b i₀ - a i₀ = r + r_d - x by simp only [a, b, ite_true]; ring,
    Finset.prod_congr rfl (fun j hj ↦ show b j - a j = 2 * betaRadius r r_d by
      simp only [a, b, (Finset.mem_erase.mp hj).1, ite_false]; ring), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin, mul_comm]

/-- Inscribed-ball lower bound on `ballInterVol` for `1 ≤ n` and `|r - r_d| ≤ x ≤ r + r_d`. -/
theorem ballInterVol_ge_inscribedBall {n : ℕ} (hn : 1 ≤ n) {r r_d x : ℝ} (hx1 : |r - r_d| ≤ x)
    (hx2 : x ≤ r + r_d) :
    Metric.unitBallVolume n / 2 ^ n * (r + r_d - x) ^ n ≤ ballInterVol n r r_d x := by
  rcases eq_or_lt_of_le hx2 with rfl | hx2_lt
  · simp [zero_pow (by omega : n ≠ 0), ballInterVol_nonneg]
  rw [ballInterVol_of_one_le hn]
  let e₀ := axisUnitVec n hn; let c := ((r - r_d + x) / 2) • e₀; let ρ := (r + r_d - x) / 2
  have hρ : 0 < ρ := by dsimp only [ρ]; linarith
  have habs := abs_le.mp hx1
  have hsub : Metric.ball c ρ ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ Metric.ball (x • e₀) r_d := by
    intro y hy; rw [Metric.mem_ball] at hy
    have hc0 : dist c 0 = (r - r_d + x) / 2 := by
      rw [dist_zero_right, norm_smul, norm_axisUnitVec, mul_one,
        Real.norm_of_nonneg (by linarith [habs.1])]
    have hcx : dist c (x • e₀) = (x + r_d - r) / 2 := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, norm_axisUnitVec, mul_one, Real.norm_eq_abs,
        show (r - r_d + x) / 2 - x = -((x + r_d - r) / 2) by ring, abs_neg,
        abs_of_nonneg (by linarith [habs.2])]
    dsimp only [ρ] at hy; constructor
    · rw [Metric.mem_ball, dist_zero_right]; linarith [dist_triangle y c 0, dist_zero_right y]
    · rw [Metric.mem_ball]; linarith [dist_triangle y c (x • e₀)]
  rw [show Metric.unitBallVolume n / 2 ^ n * (r + r_d - x) ^ n =
      Metric.unitBallVolume n * ρ ^ n by dsimp only [ρ]; rw [div_pow]; ring,
    ← volume_real_ball_eq hn c hρ.le]
  exact measureReal_mono hsub ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne

/-! ### Radial Slice Area, Uniform Lipschitz Bound, and Radial Derivative (Appendix F) -/

/-- `(n - 1)`-dimensional Hausdorff measure of `ball (x • axisUnitVec n hn) r_d ∩ sphere 0 r`. -/
def sphereSliceArea (n : ℕ) (r_d x r : ℝ) : ℝ :=
  if hn : 1 ≤ n then (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).real
    (Metric.ball (x • axisUnitVec n hn) r_d ∩ Metric.sphere 0 r) else 0
/-- Definitional equality for `sphereSliceArea`. -/
theorem sphereSliceArea_def : sphereSliceArea = fun n r_d x r ↦ if hn : 1 ≤ n then
    (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).real
      (Metric.ball (x • axisUnitVec n hn) r_d ∩ Metric.sphere 0 r) else 0 := by rfl
/-- Evaluation of `sphereSliceArea` for `1 ≤ n`. -/
theorem sphereSliceArea_of_one_le {n : ℕ} (hn : 1 ≤ n) (r_d x r : ℝ) :
    sphereSliceArea n r_d x r = (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).real
      (Metric.ball (x • axisUnitVec n hn) r_d ∩ Metric.sphere 0 r) := by
  rw [sphereSliceArea_def]; dsimp only; split_ifs; rfl
/-- In dimension `0`, `sphereSliceArea` vanishes. -/
@[simp, grind =] theorem sphereSliceArea_zero_dim (r_d x r : ℝ) :
    sphereSliceArea 0 r_d x r = 0 := by
  rw [sphereSliceArea_def]; simp
/-- Nonnegativity of `sphereSliceArea`. -/
theorem sphereSliceArea_nonneg (n : ℕ) (r_d x r : ℝ) : 0 ≤ sphereSliceArea n r_d x r := by
  rw [sphereSliceArea_def]; dsimp only; split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
/-- `sphereSliceArea` vanishes when `r_d ≤ 0`. -/
theorem sphereSliceArea_of_nonpos_left (n : ℕ) {r_d : ℝ} (hrd : r_d ≤ 0) (x r : ℝ) :
    sphereSliceArea n r_d x r = 0 := by
  rw [sphereSliceArea_def]; dsimp only; split_ifs <;> simp [Metric.ball_eq_empty.mpr hrd]
/-- `sphereSliceArea` vanishes when `r < 0`. -/
theorem sphereSliceArea_of_neg_right (n : ℕ) (r_d x : ℝ) {r : ℝ} (hr : r < 0) :
    sphereSliceArea n r_d x r = 0 := by
  rw [sphereSliceArea_def]; dsimp only; split_ifs <;> simp [Metric.sphere_eq_empty_of_neg hr]

private lemma hausdorff_sphere_real {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.sphere 0 r) =
        (n : ℝ) * Metric.unitBallVolume n * r ^ (n - 1) ∧
      (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))) (Metric.sphere 0 r) ≠ ⊤ := by
  have hsph := TauCeti.euclideanHausdorffMeasure_sphere (0 : EuclideanSpace ℝ (Fin n)) hr
  rw [finrank_euclideanSpace_fin] at hsph
  refine ⟨by rw [Measure.real_def, hsph]; simp [← Measure.real_def,
      Metric.volume_real_unitBall_euclideanSpace, hr.le],
    by rw [hsph]; exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n)
      measure_ball_lt_top.ne) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)⟩

/-- Upper bound on `sphereSliceArea n r_d x r` for `r > 0`. -/
theorem sphereSliceArea_le (n : ℕ) (r_d x : ℝ) {r : ℝ} (hr : 0 < r) :
    sphereSliceArea n r_d x r ≤ (n : ℝ) * Metric.unitBallVolume n * r ^ (n - 1) := by
  by_cases hn : 1 ≤ n <;> [skip; simp [show n = 0 by omega]]
  obtain ⟨hreal, hfin⟩ := hausdorff_sphere_real (n := n) hr
  rw [sphereSliceArea_of_one_le hn, ← hreal]; exact measureReal_mono inter_subset_right hfin

/-- Homogeneity of `sphereSliceArea` under positive scaling `k > 0`. -/
theorem sphereSliceArea_scaling (n : ℕ) (r_d x r : ℝ) {k : ℝ} (hk : 0 < k) :
    sphereSliceArea n (r_d / k) (x / k) (r / k) = sphereSliceArea n r_d x r / k ^ (n - 1) := by
  by_cases hn : 1 ≤ n <;> [skip; simp [show n = 0 by omega]]
  have hsph : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) (r / k) =
      k⁻¹ • Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r := by
    ext y; simp only [Metric.mem_sphere, dist_zero_right, Set.mem_smul_set_iff_inv_smul_mem₀
      (inv_ne_zero hk.ne'), inv_inv, norm_smul, Real.norm_of_nonneg hk.le]
    rw [mul_comm, eq_div_iff hk.ne']
  rw [sphereSliceArea_of_one_le hn, sphereSliceArea_of_one_le hn, smul_inv_ball_eq hn hk, hsph,
    ← Set.smul_set_inter₀ (inv_ne_zero hk.ne'), Measure.real_def,
    Measure.euclideanHausdorffMeasure_smul₀ (n - 1) (inv_ne_zero hk.ne'), ENNReal.toReal_smul,
    NNReal.smul_def, smul_eq_mul, NNReal.coe_pow, coe_nnNorm,
    Real.norm_of_nonneg (inv_nonneg.mpr hk.le), inv_pow, div_eq_inv_mul, ← Measure.real_def]

private lemma setIntegral_indicator_sphere {n : ℕ} (hn : 1 ≤ n) (r_d x ρ : ℝ) :
    ∫ y in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ, (Metric.ball
      (x • axisUnitVec n hn) r_d).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) y ∂μHE[n - 1] =
        sphereSliceArea n r_d x ρ := by
  rw [integral_indicator_one measurableSet_ball, measureReal_restrict_apply measurableSet_ball,
    sphereSliceArea_of_one_le hn]

/-- For `1 ≤ n`, `sphereSliceArea n r_d x` is integrable on `Ioi 0`. -/
theorem integrableOn_Ioi_sphereSliceArea {n : ℕ} (hn : 1 ≤ n) (r_d x : ℝ) :
    IntegrableOn (sphereSliceArea n r_d x) (Ioi 0) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball (x • axisUnitVec n hn) r_d
  have hint := TauCeti.integrableOn_Ioi_setIntegral_sphere (0 : EuclideanSpace ℝ (Fin n))
    ((integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne) :
      Integrable (S.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) volume)
  rw [finrank_euclideanSpace_fin] at hint
  exact hint.congr_fun (fun ρ _ ↦ setIntegral_indicator_sphere hn r_d x ρ) measurableSet_Ioi

/-- Polar-slice integral representation: for `1 ≤ n` and `0 ≤ r`,
`ballInterVol n r r_d x = ∫ ρ in (0 : ℝ)..r, sphereSliceArea n r_d x ρ`. -/
theorem ballInterVol_eq_intervalIntegral_sphereSliceArea {n : ℕ} (hn : 1 ≤ n) (r_d x : ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    ballInterVol n r r_d x = ∫ ρ in (0 : ℝ)..r, sphereSliceArea n r_d x ρ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨axisUnitVec n hn, 0, axisUnitVec_ne_zero n hn⟩⟩
  let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball (x • axisUnitVec n hn) r_d
  have hpol := TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere
    (0 : EuclideanSpace ℝ (Fin n)) r (((integrable_indicator_iff measurableSet_ball).2
      (integrableOn_const measure_ball_lt_top.ne) :
      Integrable (S.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) volume).integrableOn)
  rw [finrank_euclideanSpace_fin, integral_indicator_one measurableSet_ball,
    measureReal_restrict_apply measurableSet_ball, inter_comm, ← ballInterVol_of_one_le hn,
    setIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦
      setIntegral_indicator_sphere hn r_d x ρ] at hpol
  rw [intervalIntegral.integral_of_le hr]; exact hpol.trans (setIntegral_congr_set Ioo_ae_eq_Ioc)

/-- Uniform monotonicity and volume-increment bound in the first radius: for `1 ≤ n` and
`0 ≤ r₁ ≤ r₂`. -/
theorem ballInterVol_sub_le_mul_abs {n : ℕ} (hn : 1 ≤ n) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hrr : r₁ ≤ r₂) (r_d x : ℝ) :
    0 ≤ ballInterVol n r₂ r_d x - ballInterVol n r₁ r_d x ∧
      ballInterVol n r₂ r_d x - ballInterVol n r₁ r_d x ≤
        Metric.unitBallVolume n * (r₂ ^ n - r₁ ^ n) := by
  refine ⟨sub_nonneg.mpr (ballInterVol_mono_r n r_d x hrr), ?_⟩
  rw [ballInterVol_of_one_le hn, ballInterVol_of_one_le hn, ← measureReal_sdiff
    (inter_subset_inter_left _ (Metric.ball_subset_ball hrr))
    (measurableSet_ball.inter measurableSet_ball)
    (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)),
    ← show volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ Metric.ball 0 r₁) =
        Metric.unitBallVolume n * (r₂ ^ n - r₁ ^ n) by
      rw [measureReal_sdiff (Metric.ball_subset_ball hrr) measurableSet_ball
        measure_ball_lt_top.ne, volume_real_ball_eq hn 0 (hr₁.trans hrr),
        volume_real_ball_eq hn 0 hr₁]; ring]
  exact measureReal_mono (fun y ⟨⟨hy2, _⟩, hy1⟩ ↦ ⟨hy2, fun h1 ↦ hy1 ⟨h1, ‹_›⟩⟩)
    (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset))

/-- Uniform Lipschitz bound in `r` on `[0, R]`, independent of `r_d` and `x`. -/
theorem ballInterVol_abs_sub_le {n : ℕ} (hn : 1 ≤ n) {R r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Icc 0 R)
    (hr₂ : r₂ ∈ Icc 0 R) (r_d x : ℝ) :
    |ballInterVol n r₂ r_d x - ballInterVol n r₁ r_d x| ≤
      (n : ℝ) * Metric.unitBallVolume n * R ^ (n - 1) * |r₂ - r₁| := by
  have aux {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbR : b ≤ R) :
      ballInterVol n b r_d x - ballInterVol n a r_d x ≤
        (n : ℝ) * Metric.unitBallVolume n * R ^ (n - 1) * (b - a) :=
    (ballInterVol_sub_le_mul_abs hn ha hab r_d x).2.trans <| (mul_le_mul_of_nonneg_left
      (pow_sub_pow_le n ha hab hbR) (Metric.unitBallVolume_pos n).le).trans_eq (by ring)
  rcases le_total r₁ r₂ with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (ballInterVol_mono_r n r_d x h)),
      abs_of_nonneg (sub_nonneg.mpr h)]; exact aux hr₁.1 h hr₂.2
  · rw [abs_sub_comm, abs_sub_comm r₂ r₁, abs_of_nonneg (sub_nonneg.mpr
      (ballInterVol_mono_r n r_d x h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux hr₂.1 h hr₁.2

/-- Continuity of `r ↦ ballInterVol n r r_d x` on `ℝ`. -/
theorem continuous_ballInterVol_left (n : ℕ) (r_d x : ℝ) :
    Continuous fun r ↦ ballInterVol n r r_d x := by
  by_cases hn : 1 ≤ n <;> [skip; simp [show n = 0 by omega, continuous_const]]
  have hnonneg : ContinuousOn (fun r ↦ ballInterVol n r r_d x) (Ici 0) := by
    rw [Metric.continuousOn_iff]; intro r hr ε hε
    let C : ℝ := (n : ℝ) * Metric.unitBallVolume n * (r + 1) ^ (n - 1) + 1
    have := (Metric.unitBallVolume_pos n).le; have : 0 ≤ r + 1 := by linarith [mem_Ici.mp hr]
    have hC : 0 < C := by positivity
    refine ⟨min 1 (ε / C), lt_min one_pos (div_pos hε hC), fun s hs hd ↦ ?_⟩
    rw [Real.dist_eq] at hd ⊢
    have hle := ballInterVol_abs_sub_le hn (R := r + 1) ⟨hr, by linarith⟩
      ⟨hs, by linarith [(abs_lt.mp (hd.trans_le (min_le_left _ _))).2]⟩ r_d x
    exact (hle.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_left (hd.trans_le (min_le_right _ _)) hC).trans_eq
        (mul_div_cancel₀ _ hC.ne'))
  have hcont := hnonneg.union_of_isClosed (continuousOn_const.congr fun r hr ↦
    ballInterVol_of_nonpos_left hr r_d x) isClosed_Ici isClosed_Iic
  rwa [show Ici (0 : ℝ) ∪ Iic 0 = univ from by ext r; simp, continuousOn_univ] at hcont

/-- Continuity of `r_d ↦ ballInterVol n r r_d x` on `ℝ`. -/
theorem continuous_ballInterVol_right (n : ℕ) (r x : ℝ) :
    Continuous fun r_d ↦ ballInterVol n r r_d x := by
  simpa only [ballInterVol_comm n r _ x] using continuous_ballInterVol_left n r x

private lemma volume_cone_eq_zero {m : ℕ} {t : ℝ} (ht : t ^ 2 < 1) :
    volume {y : EuclideanSpace ℝ (Fin (m + 1)) | y 0 = t * ‖y‖} = 0 := by
  let K : Set (EuclideanSpace ℝ (Fin (m + 1))) := {y | y 0 = t * ‖y‖}
  let e₁ := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
  let Φ := e₁.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)
  have hS : MeasurableSet (Φ '' K) := Φ.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_eq_fun (PiLp.continuous_apply 2 _ 0).measurable
      (continuous_const.mul continuous_norm).measurable)
  have hmp : MeasurePreserving Φ volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove _ 0).comp (PiLp.volume_preserving_ofLp _)
  change volume K = 0
  rw [← Φ.preimage_image K, hmp.measure_preimage hS.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm hS]
  have hslice (v : Fin m → ℝ) : volume ((fun a : ℝ ↦ (a, v)) ⁻¹' (Φ '' K)) = 0 := by
    let c := Real.sqrt (t ^ 2 * (∑ j : Fin m, (v j) ^ 2) / (1 - t ^ 2))
    refine measure_mono_null (fun a ha ↦ ?_)
      (measure_union_null (measure_singleton c) (measure_singleton (-c)))
    simp only [Set.mem_preimage, Φ.image_eq_preimage_symm, mem_ofPred_eq, K] at ha
    let y := Φ.symm (a, v)
    have hns : ‖y‖ ^ 2 = a ^ 2 + ∑ j : Fin m, (v j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp [y, Φ, e₁, Real.norm_eq_abs, sq_abs]
    have hca : a * a = c * c := by
      have ha1 : a = t * ‖y‖ := by simpa [y, Φ, e₁] using ha
      rw [← sq, ← sq, Real.sq_sqrt (div_nonneg (by positivity) (sub_pos.mpr ht).le),
        eq_div_iff (sub_pos.mpr ht).ne']
      nlinarith [show a ^ 2 = t ^ 2 * ‖y‖ ^ 2 by rw [ha1, mul_pow]]
    exact mul_self_eq_mul_self_iff.mp hca
  simp [hslice]

private lemma toSphere_hyperplane_eq_zero {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ^ 2 < 1) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          ⟪(u : EuclideanSpace ℝ (Fin n)), axisUnitVec n hn⟫ = t} = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let H : Set (Metric.sphere (0 : E) 1) := {u | ⟪(u : E), axisUnitVec (m + 1) hn⟫ = t}
  rw [Measure.toSphere_apply' (volume : Measure E) (measurableSet_eq_fun
    ((continuous_subtype_val).inner continuous_const).measurable measurable_const)]
  have hsub : Ioo (0 : ℝ) 1 • (((↑) : Metric.sphere (0 : E) 1 → E) '' H) ⊆
      {y : E | y 0 = t * ‖y‖} := by
    rintro _ ⟨s, hs, _, ⟨u, hu, rfl⟩, rfl⟩
    have hu0 : (u : E) 0 = t := by
      have h1 : ⟪(u : EuclideanSpace ℝ (Fin (m + 1))), axisUnitVec (m + 1) hn⟫ = t := hu
      rwa [axisUnitVec_def, EuclideanSpace.inner_single_right, one_mul, conj_trivial] at h1
    change (s • (u : E)) 0 = t * ‖s • (u : E)‖
    rw [PiLp.smul_apply, smul_eq_mul, hu0, norm_smul, Real.norm_of_nonneg hs.1.le,
      mem_sphere_zero_iff_norm.mp u.2, mul_one, mul_comm]
  rw [measure_mono_null hsub (volume_cone_eq_zero ht), mul_zero]

private lemma continuousAt_sphereSliceArea_of_overlap {n : ℕ} (hn : 1 ≤ n) {r r_d x : ℝ}
    (hr : 0 < r) (hrd : 0 < r_d) (hx : 0 < x) (hx1 : |r - r_d| < x) (hx2 : x < r + r_d) :
    ContinuousAt (sphereSliceArea n r_d x) r := by
  let E := EuclideanSpace ℝ (Fin n); let e₀ := axisUnitVec n hn
  let t : ℝ → ℝ := fun ρ ↦ (ρ ^ 2 + x ^ 2 - r_d ^ 2) / (2 * ρ * x)
  let F : ℝ → Metric.sphere (0 : E) 1 → ℝ := fun ρ u ↦
    ({u : Metric.sphere (0 : E) 1 | t ρ < ⟪(u : E), e₀⟫}).indicator 1 u
  have heq : sphereSliceArea n r_d x =ᶠ[𝓝 r]
      fun ρ ↦ ρ ^ (n - 1) * ∫ u, F ρ u ∂(volume : Measure E).toSphere := by
    filter_upwards [eventually_gt_nhds hr] with ρ hρ
    have hres := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := E)
    rw [finrank_euclideanSpace_fin] at hres
    rw [← setIntegral_indicator_sphere hn r_d x ρ,
      TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (n - 1) (0 : E) hρ
        ((Metric.ball (x • e₀) r_d).indicator (1 : E → ℝ)), smul_eq_mul, hres,
      (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    have hmem : 0 + ρ • (u : E) ∈ Metric.ball (x • e₀) r_d ↔ t ρ < ⟪(u : E), e₀⟫ := by
      rw [zero_add, Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hrd.le,
        norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hρ.le,
        Real.norm_of_nonneg hx.le, mem_sphere_zero_iff_norm.mp u.2, norm_axisUnitVec,
        mul_one, mul_one, real_inner_smul_left, real_inner_smul_right]
      dsimp only [t]; rw [div_lt_iff₀ (by positivity)]; constructor <;> intro h <;> linarith
    dsimp only [F]; by_cases h : t ρ < ⟪(u : E), e₀⟫
    · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h]
  have ht_cont : ContinuousAt t r := by fun_prop (disch := positivity)
  have htr_sq : t r ^ 2 < 1 := by
    have habs := abs_lt.mp hx1; dsimp only [t]
    rw [sq_lt_one_iff_abs_lt_one, abs_lt, lt_div_iff₀ (by positivity),
      div_lt_iff₀ (by positivity)]
    constructor
    · nlinarith [mul_pos (by linarith [habs.2] : 0 < r + x - r_d)
        (by linarith : 0 < r + x + r_d)]
    · nlinarith [mul_pos (by linarith [habs.1] : 0 < r_d - r + x)
        (by linarith : 0 < r_d + r - x)]
  have hlim : ∀ᵐ u ∂(volume : Measure E).toSphere,
      Tendsto (fun ρ ↦ F ρ u) (𝓝 r) (𝓝 (F r u)) := by
    rw [ae_iff]; refine measure_mono_null (fun u hu ↦ ?_) (toSphere_hyperplane_eq_zero hn htr_sq)
    by_contra hne; change ⟪(u : E), e₀⟫ ≠ t r at hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hu (tendsto_const_nhds.congr' ((ht_cont.eventually (eventually_gt_nhds h)).mono
        fun ρ hρ ↦ by dsimp only [F]; rw [Set.indicator_of_notMem (not_lt.mpr h.le),
          Set.indicator_of_notMem (not_lt.mpr hρ.le)]))
    · exact hu (tendsto_const_nhds.congr' ((ht_cont.eventually (eventually_lt_nhds h)).mono
        fun ρ hρ ↦ by dsimp only [F]; rw [Set.indicator_of_mem h, Set.indicator_of_mem hρ]))
  rw [ContinuousAt, heq.self_of_nhds]
  exact ((continuousAt_id.pow (n - 1)).tendsto.mul
    (MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Filter.Eventually.of_forall fun ρ ↦ (measurable_const.indicator (measurableSet_lt
        measurable_const ((continuous_subtype_val).inner continuous_const).measurable))
        |>.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun u ↦
        (norm_indicator_le_norm_self (1 : Metric.sphere (0 : E) 1 → ℝ) u).trans_eq (by simp))
      (integrable_const (1 : ℝ)) hlim)).congr' heq.symm

/-- Radial derivative of `ballInterVol n · r_d x` for `1 ≤ n`, `r, r_d, x > 0` with
`x ≠ |r - r_d|` and `x ≠ r + r_d`. -/
theorem hasDerivAt_ballInterVol_of_ne {n : ℕ} (hn : 1 ≤ n) {r r_d x : ℝ} (hr : 0 < r)
    (hrd : 0 < r_d) (hx : 0 < x) (hne1 : x ≠ |r - r_d|) (hne2 : x ≠ r + r_d) :
    HasDerivAt (fun ρ ↦ ballInterVol n ρ r_d x) (sphereSliceArea n r_d x r) r := by
  let E := EuclideanSpace ℝ (Fin n); let e₀ := axisUnitVec n hn
  have hdisj (h : r_d + x < r ∨ r + r_d < x) :
      Metric.ball (x • e₀) r_d ∩ Metric.sphere (0 : E) r = ∅ := by
    ext y; simp only [Set.mem_inter_iff, Metric.mem_ball, Metric.mem_sphere, dist_zero_right,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hy2
    have hd : dist 0 (x • e₀) = x := by rw [dist_zero_smul_axisUnitVec, abs_of_pos hx]
    rcases h with h | h <;> linarith [dist_triangle y (x • e₀) 0, dist_triangle 0 y (x • e₀),
      dist_zero_right y, dist_comm (x • e₀) 0, dist_comm 0 y]
  rcases lt_or_gt_of_ne hne2 with hlt_add | hgt_add
  · rcases lt_or_gt_of_ne hne1 with hlt_abs | hgt_abs
    · rcases le_total r r_d with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hlt_abs
        have hsub : Metric.sphere (0 : E) r ⊆ Metric.ball (x • e₀) r_d := fun y hy ↦ by
          rw [Metric.mem_sphere, dist_zero_right] at hy; rw [Metric.mem_ball]
          have hd0 : dist 0 (x • e₀) = x := by rw [dist_zero_smul_axisUnitVec, abs_of_pos hx]
          linarith [dist_triangle y 0 (x • e₀), dist_zero_right y]
        rw [show sphereSliceArea n r_d x r = Metric.unitBallVolume n * ((n : ℝ) * r ^ (n - 1)) by
          rw [sphereSliceArea_of_one_le hn, inter_eq_right.mpr hsub,
            (hausdorff_sphere_real (n := n) hr).1]; ring]
        exact ((hasDerivAt_pow n r).const_mul (Metric.unitBallVolume n)).congr_of_eventuallyEq
          ((eventually_gt_nhds hr).and (eventually_lt_nhds (by linarith : r < r_d - x)) |>.mono
            fun ρ ⟨hρ0, hρhi⟩ ↦ by dsimp only; rw [ballInterVol_of_le_abs_sub hn hρ0.le hrd.le
              hx.le (by rw [abs_of_nonpos (sub_nonpos.mpr (by linarith))]; linarith),
              betaRadius_apply, min_eq_left (by linarith)])
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hlt_abs
        rw [show sphereSliceArea n r_d x r = 0 by
          rw [sphereSliceArea_of_one_le hn, hdisj (Or.inl (by linarith)), measureReal_empty]]
        exact (hasDerivAt_const r (Metric.unitBallVolume n * r_d ^ n)).congr_of_eventuallyEq
          ((eventually_gt_nhds (by linarith : r_d + x < r)).mono fun ρ hρlo ↦ by
            dsimp only; rw [ballInterVol_of_le_abs_sub hn (hrd.le.trans (by linarith)) hrd.le
              hx.le (by rw [abs_of_nonneg (sub_nonneg.mpr (by linarith))]; linarith),
              betaRadius_apply, min_eq_right (by linarith)])
    · have hint_Ioi := integrableOn_Ioi_sphereSliceArea hn r_d x
      exact (intervalIntegral.integral_hasDerivAt_right
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr
          (hint_Ioi.mono_set Ioc_subset_Ioi_self))
        ⟨Ioi 0, Ioi_mem_nhds hr, hint_Ioi.aestronglyMeasurable⟩
        (continuousAt_sphereSliceArea_of_overlap hn hr hrd hx hgt_abs hlt_add))
        |>.congr_of_eventuallyEq ((eventually_gt_nhds hr).mono fun ρ hρ ↦
          ballInterVol_eq_intervalIntegral_sphereSliceArea hn r_d x hρ.le)
  · rw [show sphereSliceArea n r_d x r = 0 by
      rw [sphereSliceArea_of_one_le hn, hdisj (Or.inr hgt_add), measureReal_empty]]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      ((eventually_lt_nhds (by linarith : r < x - r_d)).mono fun ρ hρ ↦
        ballInterVol_of_add_le (by linarith))

end Papers.arxiv_1909_11422

end
