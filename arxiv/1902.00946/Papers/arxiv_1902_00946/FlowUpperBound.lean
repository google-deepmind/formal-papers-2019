module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Como, Rosario Maggistro,
   "Distributed Dynamic Pricing of Multiscale Transportation Networks", arXiv:1902.00946,
   https://arxiv.org/abs/1902.00946. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_00946.ClosedLoopODE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Eventual Flow Upper Bounds and Scalar Trajectory Calculus

This module formalizes scalar absolute-value trajectory integral helpers, discrete multi-step
trapping lemmas, and the uniform eventual link-flow upper bound `flowUpperBound φ o d lam` across
arbitrary positive slow time-scale parameters `η > 0` for Giacomo Como and Rosario Maggistro,
*Distributed Dynamic Pricing of Multiscale Transportation Networks* (`arXiv:1902.00946v3`), under
standard Lean axioms.

## Main declarations

* **Scalar trajectory calculus and multi-step trapping**:
  `Papers.arxiv_1902_00946.mul_abs_sub_eq_integral`,
  `Papers.arxiv_1902_00946.eventually_le_of_step_drop`.
* **Global eventual link-flow bound across arbitrary `η > 0`**:
  `Papers.arxiv_1902_00946.maxZeroSlope`,
  `Papers.arxiv_1902_00946.flowUpperBound`,
  `Papers.arxiv_1902_00946.flowUpperBound_pos`,
  `Papers.arxiv_1902_00946.le_flowUpperBound`,
  `Papers.arxiv_1902_00946.eventually_flowVec_le_flowUpperBound`.

## Source correspondence

`tolls_TAC_rev_2_submitted_Arxiv.tex` (`arXiv:1902.00946v3`):

* Section III, Theorem 1 (lines 1123–1137) and Section IV.1 (`η ≥ η*`
  asymptotic boundedness across arbitrary `η > 0`): `flowUpperBound`, `flowUpperBound_pos`,
  `le_flowUpperBound`, `eventually_flowVec_le_flowUpperBound`.

## Formalization Notes

In `tolls_TAC_rev_2_submitted_Arxiv.tex` (`arXiv:1902.00946v3`, Section 4.1, line 1659), the
argument for `η ≥ η*` writes `y_i(t) ∈ [0, \tilde{C}_i]` for all `η > 0`, whereas Lemma 5 only
bounds `y_i(t)` by `\tilde{C}_i < C_i` when `η < η*`. Establishing
`eventually_flowVec_le_flowUpperBound` directly from mass conservation and outgoing routing lower
bounds provides a valid finite eventual bound `flowUpperBound φ o d lam` for every `η > 0`,
including links with infinite flow capacity.
-/

public section

namespace Papers.arxiv_1902_00946

open Filter Finset MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### 1. Scalar Trajectory Calculus and Discrete Multi-Step Trapping Helpers -/

section ScalarAndStepHelpers

/-- Algebraic identity `Real.sign r * r = |r|`. -/
lemma sign_mul_self (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Real.sign_of_neg hr, abs_of_neg hr]; ring
  · simp
  · rw [Real.sign_of_pos hr, abs_of_pos hr, one_mul]

/-- Bound `|Real.sign r| ≤ 1`. -/
lemma abs_sign_le_one' (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]

/-- Sign-product upper bound `Real.sign s * r ≤ |r|`. -/
lemma sign_mul_le_abs' (s r : ℝ) : Real.sign s * r ≤ |r| :=
  (le_abs_self _).trans <| by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_sign_le_one' s) (abs_nonneg r)).trans_eq (one_mul _)

/-- Comparison between the Euclidean norm and the $\ell_1$ coordinate sum on `EuclideanSpace`. -/
lemma norm_le_sum_abs_eucl {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ ∑ i : ι, |x i| := by
  have hsum_nn : 0 ≤ ∑ i : ι, |x i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsq : ‖x‖ ^ 2 ≤ (∑ i : ι, |x i|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j ↦ |x j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
      (abs_nonneg _)
  nlinarith [norm_nonneg x]

/-- Derivative of `r ↦ exp (α * (r - u))`. -/
lemma hasDerivAt_exp_mul_sub (α u s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (α * (r - u))) (α * Real.exp (α * (s - u))) s := by
  simpa only [mul_one, mul_comm (Real.exp _)] using
    (((hasDerivAt_id' s).sub_const u).const_mul α).exp

/-- Closed-form interval integral `∫ s in u..t, exp (α * (s - u))` for `α ≠ 0`. -/
lemma intervalIntegral_exp_mul_sub {α u t : ℝ} (hα : α ≠ 0) :
    (∫ s in u..t, Real.exp (α * (s - u))) = α⁻¹ * (Real.exp (α * (t - u)) - 1) := by
  have hderiv : ∀ r ∈ Set.uIcc u t,
      HasDerivAt (fun τ ↦ α⁻¹ * Real.exp (α * (τ - u))) (Real.exp (α * (r - u))) r := by
    intro r _
    refine ((hasDerivAt_exp_mul_sub α u r).const_mul α⁻¹).congr_deriv ?_
    rw [← mul_assoc, inv_mul_cancel₀ hα, one_mul]
  have hint : IntervalIntegrable (fun s ↦ Real.exp (α * (s - u))) volume u t :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable (μ := volume)
      u t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [mul_sub]

/-- Monotonicity of interval integrals of a nonnegative function under subinterval inclusion. -/
lemma integral_subinterval_le_of_nonneg {f : ℝ → ℝ} {A a b B : ℝ}
    (hAa : A ≤ a) (hab : a ≤ b) (hbB : b ≤ B)
    (hint : ∀ p q, A ≤ p → p ≤ q → q ≤ B → IntervalIntegrable f volume p q)
    (hnn : ∀ s ∈ Set.Icc A B, 0 ≤ f s) :
    (∫ s in a..b, f s) ≤ ∫ s in A..B, f s := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hint A a le_rfl hAa (hab.trans hbB)) (hint a b hAa hab hbB)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hint A b le_rfl (hAa.trans hab) hbB) (hint b B (hAa.trans hab) hbB le_rfl)
  have hnn1 : 0 ≤ ∫ s in A..a, f s :=
    intervalIntegral.integral_nonneg hAa fun s hs ↦ hnn s ⟨hs.1, hs.2.trans (hab.trans hbB)⟩
  have hnn2 : 0 ≤ ∫ s in b..B, f s :=
    intervalIntegral.integral_nonneg hbB fun s hs ↦ hnn s ⟨(hAa.trans hab).trans hs.1, hs.2⟩
  linarith

/-- Monotonicity of interval integrals from pointwise comparison on the open interval `(a, b)`. -/
lemma integral_mono_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hle : ∀ s ∈ Set.Ioo a b, f s ≤ g s) :
    (∫ s in a..b, f s) ≤ ∫ s in a..b, g s := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · classical
    let fm : ℝ → ℝ := fun s ↦ if s ∈ Set.Ioo a b then f s else g s
    have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc a b → fm s = f s := by
      rw [Set.uIoc_of_le hlt.le]
      have hI : (Set.Ioc a b : Set ℝ) =ᵐ[volume] Set.Ioo a b := Ioo_ae_eq_Ioc.symm
      filter_upwards [hI] with s hs hmem
      have hmem' : s ∈ Set.Ioo a b := hs.mp hmem
      dsimp only [fm]
      split_ifs
      rfl
    have hfm_int : IntervalIntegrable fm volume a b :=
      hf.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (hae.mono fun _ h hm ↦ (h hm).symm))
    rw [← intervalIntegral.integral_congr_ae hae]
    exact intervalIntegral.integral_mono_on hlt.le hfm_int hg fun s _ ↦ by
      dsimp [fm]; split_ifs with hs <;> [exact hle s hs; exact le_rfl]

/-- Interval integrability of a pointwise finite sum `x ↦ ∑ i ∈ s, f i x`. -/
lemma intervalIntegrable_finsetSum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  have heq : (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i :=
    funext fun x ↦ (Finset.sum_apply x s f).symm
  exact heq ▸ IntervalIntegrable.sum s h

private lemma hasDerivAt_finsetSum {ι : Type*} (s : Finset ι) {f f' : ι → ℝ → ℝ} {x : ℝ}
    (h : ∀ i ∈ s, HasDerivAt (f i) (f' i x) x) :
    HasDerivAt (fun r ↦ ∑ i ∈ s, f i r) (∑ i ∈ s, f' i x) x :=
  (HasDerivAt.sum h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r ↦ (Finset.sum_apply r s f).symm)

/-- Absolute continuity on `[u, t]` of products `m s * |g s|` and `m s * g s` for Lipschitz `m`
and `g`. -/
lemma ac_of_lipschitz_pair {u t : ℝ} (hut : u ≤ t) {m m' g g' : ℝ → ℝ}
    (hm_bdd : ∃ C, ∀ s ∈ Set.Icc u t, |m' s| ≤ C)
    (hm_deriv : ∀ s ∈ Set.Icc u t, HasDerivWithinAt m (m' s) (Set.Icc u t) s)
    (hg_bdd : ∃ C, ∀ s ∈ Set.Icc u t, |g' s| ≤ C)
    (hg_deriv : ∀ s ∈ Set.Icc u t, HasDerivWithinAt g (g' s) (Set.Icc u t) s) :
    AbsolutelyContinuousOnInterval (fun s ↦ m s * |g s|) u t ∧
      AbsolutelyContinuousOnInterval (fun s ↦ m s * g s) u t := by
  obtain ⟨Cm', hCm'⟩ := hm_bdd
  obtain ⟨Cg', hCg'⟩ := hg_bdd
  have hm_cont : ContinuousOn m (Set.Icc u t) := fun s hs ↦ (hm_deriv s hs).continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Icc u t) := fun s hs ↦ (hg_deriv s hs).continuousWithinAt
  obtain ⟨Cm, hCm⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_cont
  obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  let Km : ℝ≥0 := Real.toNNReal (max Cm' 0)
  let Kg : ℝ≥0 := Real.toNNReal (max Cg' 0)
  have hlip_m : LipschitzOnWith Km m (Set.Icc u t) :=
    (convex_Icc u t).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hm_deriv fun s hs ↦ by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_max_right Cm' 0), coe_nnNorm,
        Real.norm_eq_abs]
      exact (hCm' s hs).trans (le_max_left Cm' 0)
  have hlip_g : LipschitzOnWith Kg g (Set.Icc u t) :=
    (convex_Icc u t).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hg_deriv fun s hs ↦ by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_max_right Cg' 0), coe_nnNorm,
        Real.norm_eq_abs]
      exact (hCg' s hs).trans (le_max_left Cg' 0)
  let Bm : ℝ := max Cm 0
  let Bg : ℝ := max Cg 0
  let Kq : ℝ := (Km : ℝ) * Bg + Bm * (Kg : ℝ)
  have hKq_nn : 0 ≤ Kq := by positivity
  have mk_ac : ∀ (h : ℝ → ℝ), (∀ s ∈ Set.Icc u t, |h s| ≤ Bg) →
      (∀ x ∈ Set.Icc u t, ∀ y ∈ Set.Icc u t, |h x - h y| ≤ (Kg : ℝ) * dist x y) →
      AbsolutelyContinuousOnInterval (fun s ↦ m s * h s) u t := by
    intro h hh_b hh_l
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal Kq) fun x hx y hy ↦ ?_)
      |>.absolutelyContinuousOnInterval
    rw [Set.uIcc_of_le hut] at hx hy
    rw [Real.coe_toNNReal Kq hKq_nn, Real.dist_eq]
    have hdm : |m x - m y| ≤ (Km : ℝ) * dist x y := by
      simpa only [Real.dist_eq] using hlip_m.dist_le_mul x hx y hy
    have hmy : |m y| ≤ Bm := (Real.norm_eq_abs _ ▸ hCm y hy).trans (le_max_left Cm 0)
    calc |m x * h x - m y * h y|
        = |(m x - m y) * h x + m y * (h x - h y)| := by ring_nf
      _ ≤ |m x - m y| * |h x| + |m y| * |h x - h y| := by
          simpa only [abs_mul] using abs_add_le ((m x - m y) * h x) (m y * (h x - h y))
      _ ≤ ((Km : ℝ) * dist x y) * Bg + Bm * ((Kg : ℝ) * dist x y) :=
          add_le_add (mul_le_mul hdm (hh_b x hx) (abs_nonneg _) (by positivity))
            (mul_le_mul hmy (hh_l x hx y hy) (abs_nonneg _) (le_max_right Cm 0))
      _ = Kq * dist x y := by dsimp [Kq]; ring
  refine ⟨mk_ac (fun s ↦ |g s|)
      (fun s hs ↦ (abs_abs (g s)).symm ▸ (Real.norm_eq_abs _ ▸ hCg s hs).trans (le_max_left Cg 0))
      (fun x hx y hy ↦ (abs_abs_sub_abs_le_abs_sub _ _).trans
        (by simpa only [Real.dist_eq] using hlip_g.dist_le_mul x hx y hy)),
    mk_ac g (fun s hs ↦ (Real.norm_eq_abs _ ▸ hCg s hs).trans (le_max_left Cg 0))
      (fun x hx y hy ↦ by simpa only [Real.dist_eq] using hlip_g.dist_le_mul x hx y hy)⟩

/-- Fundamental theorem of calculus identity for weighted absolute values `s ↦ m s * |g s|` on
`[u, t]`. -/
lemma mul_abs_sub_eq_integral {u t : ℝ} (hut : u ≤ t) {m m' g g' : ℝ → ℝ}
    (hm_nn : ∀ s ∈ Set.Icc u t, 0 ≤ m s)
    (hm_bdd : ∃ C, ∀ s ∈ Set.Icc u t, |m' s| ≤ C)
    (hm_deriv : ∀ s ∈ Set.Icc u t, HasDerivWithinAt m (m' s) (Set.Icc u t) s)
    (hg_bdd : ∃ C, ∀ s ∈ Set.Icc u t, |g' s| ≤ C)
    (hg_deriv : ∀ s ∈ Set.Icc u t, HasDerivWithinAt g (g' s) (Set.Icc u t) s) :
    m t * |g t| - m u * |g u| =
        (∫ s in u..t, (m' s * |g s| + m s * Real.sign (g s) * g' s)) ∧
      IntervalIntegrable (fun s ↦ m' s * |g s| + m s * Real.sign (g s) * g' s) volume u t := by
  rcases eq_or_lt_of_le hut with rfl | hlt
  · simp [IntervalIntegrable.refl]
  · have hac := (ac_of_lipschitz_pair hut hm_bdd hm_deriv hg_bdd hg_deriv).1
    let q : ℝ → ℝ := fun s ↦ m s * |g s|
    obtain ⟨p, q_pos, hp, hq_pos, hpq⟩ :=
      hac.boundedVariationOn.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
    have hae_diff : ∀ᵐ s ∂volume, s ∈ Set.Ioo u t → DifferentiableAt ℝ q s := by
      filter_upwards [hp.ae_differentiableWithinAt_of_mem,
        hq_pos.ae_differentiableWithinAt_of_mem] with s hps hqs hs
      have hmem : s ∈ Set.uIcc u t := by
        rw [Set.uIcc_of_le hlt.le]; exact Set.Ioo_subset_Icc_self hs
      have hnhds : Set.uIcc u t ∈ 𝓝 s := by
        rw [Set.uIcc_of_le hlt.le]; exact Icc_mem_nhds hs.1 hs.2
      dsimp only [q]
      simpa [hpq] using ((hps hmem).differentiableAt hnhds).sub ((hqs hmem).differentiableAt hnhds)
    have hderiv_Ioo : ∀ s ∈ Set.Ioo u t, DifferentiableAt ℝ q s →
        deriv q s = m' s * |g s| + m s * Real.sign (g s) * g' s := by
      intro s hs hdiff
      have hnhds : Set.Icc u t ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
      have hdm : HasDerivAt m (m' s) s := (hm_deriv s (Set.Ioo_subset_Icc_self hs)).hasDerivAt hnhds
      have hdg : HasDerivAt g (g' s) s := (hg_deriv s (Set.Ioo_subset_Icc_self hs)).hasDerivAt hnhds
      rcases lt_trichotomy (g s) 0 with hneg | hzero | hpos
      · have hev : q =ᶠ[𝓝 s] fun r ↦ m r * (- g r) := by
          filter_upwards [hdg.continuousAt.eventually (gt_mem_nhds hneg)] with r hr
          dsimp [q]; rw [abs_of_neg hr]
        rw [((hdm.mul hdg.neg).congr_of_eventuallyEq hev).deriv, abs_of_neg hneg,
          Real.sign_of_neg hneg]
        simp only [Pi.neg_apply]; ring
      · rw [hzero, abs_zero, Real.sign_zero, mul_zero, mul_zero, zero_mul, add_zero]
        have hmin : IsLocalMin q s := by
          filter_upwards [hnhds] with r hr
          dsimp [q]; rw [hzero, abs_zero, mul_zero]
          exact mul_nonneg (hm_nn r hr) (abs_nonneg _)
        exact hdiff.hasDerivAt.deriv.trans (hmin.hasDerivAt_eq_zero hdiff.hasDerivAt)
      · have hev : q =ᶠ[𝓝 s] fun r ↦ m r * g r := by
          filter_upwards [hdg.continuousAt.eventually (lt_mem_nhds hpos)] with r hr
          dsimp [q]; rw [abs_of_pos hr]
        rw [((hdm.mul hdg).congr_of_eventuallyEq hev).deriv, abs_of_pos hpos,
          Real.sign_of_pos hpos]
        ring
    have hae_Ioc : ∀ᵐ s ∂volume, s ∈ Set.uIoc u t →
        deriv q s = m' s * |g s| + m s * Real.sign (g s) * g' s := by
      rw [Set.uIoc_of_le hlt.le]
      filter_upwards [(Ioo_ae_eq_Ioc : (Set.Ioo u t : Set ℝ) =ᵐ[volume] Set.Ioc u t).symm,
        hae_diff] with s hs hdiff hmem
      have hs_oo := hs.mp hmem
      exact hderiv_Ioo s hs_oo (hdiff hs_oo)
    exact ⟨hac.integral_deriv_eq_sub.symm.trans (intervalIntegral.integral_congr_ae hae_Ioc),
      hac.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hae_Ioc)⟩

/-- Discrete step-drop eventual trapping: if `f` grows by at most `M` over intervals of length
at most `Δ` and drops by at least `δ > 0` across every step `[u, u + Δ]` starting at `f u ≥ B`,
then eventually `f t ≤ B + 2 * M`. -/
lemma eventually_le_of_step_drop {f : ℝ → ℝ} {t₀ Δ B δ M : ℝ}
    (ht₀ : 0 ≤ t₀) (hΔ : 0 < Δ) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hgrowth : ∀ a b, t₀ ≤ a → a ≤ b → b - a ≤ Δ → f b - f a ≤ M)
    (hdrop : ∀ u ≥ t₀, B ≤ f u → f (u + Δ) ≤ f u - δ) :
    ∃ t₁ ≥ t₀, ∀ t ≥ t₁, f t ≤ B + 2 * M := by
  let K : ℕ := Nat.ceil (max 0 ((f t₀ - B) / δ)) + 1
  have hex_hit : ∃ k ≤ K, f (t₀ + (k : ℝ) * Δ) ≤ B := by
    by_contra hnone
    push Not at hnone
    have hdesc : ∀ k ≤ K, f (t₀ + (k : ℝ) * Δ) ≤ f t₀ - (k : ℝ) * δ := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_le : k ≤ K := Nat.le_of_succ_le hk
        have hu_ge : t₀ ≤ t₀ + (k : ℝ) * Δ :=
          le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hΔ.le)
        have hd := hdrop (t₀ + (k : ℝ) * Δ) hu_ge (hnone k hk_le).le
        have hstep : t₀ + ((k + 1 : ℕ) : ℝ) * Δ = t₀ + (k : ℝ) * Δ + Δ := by push_cast; ring
        rw [hstep, Nat.cast_add, Nat.cast_one]
        linarith [ih hk_le]
    have hK_gt := hnone K le_rfl
    have hK_le := hdesc K le_rfl
    have hK_cast : (f t₀ - B) / δ + 1 ≤ (K : ℝ) := by
      dsimp [K]; push_cast
      linarith [(le_max_right 0 ((f t₀ - B) / δ)).trans (Nat.le_ceil _)]
    have hmul := mul_le_mul_of_nonneg_right hK_cast hδ.le
    rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at hmul
    linarith
  obtain ⟨k₀, _, hk₀_B⟩ := hex_hit
  let t₁ : ℝ := t₀ + (k₀ : ℝ) * Δ
  have ht₁_ge : t₀ ≤ t₁ := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k₀) hΔ.le)
  have hgrid : ∀ n : ℕ, f (t₁ + (n : ℝ) * Δ) ≤ B + M := by
    intro n
    induction n with
    | zero => simpa [t₁] using hk₀_B.trans (by linarith)
    | succ n ih =>
      let u_n : ℝ := t₁ + (n : ℝ) * Δ
      have hu_n : t₀ ≤ u_n :=
        ht₁_ge.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hΔ.le))
      have hstep : t₁ + ((n + 1 : ℕ) : ℝ) * Δ = u_n + Δ := by dsimp [u_n]; push_cast; ring
      rw [hstep]
      by_cases hB : B ≤ f u_n
      · linarith [hdrop u_n hu_n hB]
      · linarith [hgrowth u_n (u_n + Δ) hu_n (by linarith) (by linarith)]
  refine ⟨t₁, ht₁_ge, fun t ht ↦ ?_⟩
  let n : ℕ := Nat.floor ((t - t₁) / Δ)
  let u_n : ℝ := t₁ + (n : ℝ) * Δ
  have hfl_le : (n : ℝ) * Δ ≤ t - t₁ :=
    (le_div_iff₀ hΔ).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) hΔ.le))
  have hlt_fl : t - t₁ < ((n : ℝ) + 1) * Δ := (div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one _)
  have hu_n : t₀ ≤ u_n :=
    ht₁_ge.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hΔ.le))
  have hg := hgrowth u_n t hu_n (by dsimp [u_n]; linarith) (by dsimp [u_n]; linarith)
  have hnn := ht₀
  linarith [hgrid n, hnn]

end ScalarAndStepHelpers

/-! ### 2. Global Eventual Flow Bound Across Arbitrary `η > 0` -/

section GlobalFlowUpperBound

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]

/-- Maximum initial link flow-density slope across the network (clamped below at `1`). -/
noncomputable def maxZeroSlope (φ : Link Q → ℝ → ℝ) (o d : V)
    [IsTrafficNetwork Q o d] : ℝ :=
  max 1 (Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr (IsTrafficNetwork.nonempty_link (o := o) (d := d)))
    fun e ↦ derivWithin (φ e) (Set.Ici 0) 0)

/-- Definitional expansion of `maxZeroSlope`. -/
theorem maxZeroSlope_def (φ : Link Q → ℝ → ℝ) (o d : V) [IsTrafficNetwork Q o d] :
    maxZeroSlope φ o d = max 1 (Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr (IsTrafficNetwork.nonempty_link (o := o) (d := d)))
      fun e ↦ derivWithin (φ e) (Set.Ici 0) 0) := by rfl

/-- `1 ≤ maxZeroSlope φ o d`. -/
lemma one_le_maxZeroSlope (φ : Link Q → ℝ → ℝ) (o d : V) [IsTrafficNetwork Q o d] :
    1 ≤ maxZeroSlope φ o d := le_max_left _ _

/-- Strict positivity `0 < maxZeroSlope φ o d`. -/
lemma maxZeroSlope_pos (φ : Link Q → ℝ → ℝ) (o d : V) [IsTrafficNetwork Q o d] :
    0 < maxZeroSlope φ o d := zero_lt_one.trans_le (one_le_maxZeroSlope φ o d)

/-- Global linkwise Lipschitz bound `|φ e x₁ - φ e x₂| ≤ maxZeroSlope φ o d * |x₁ - x₂|` on
`[0, ∞)`. -/
lemma abs_flow_sub_le_maxZeroSlope {φ : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)]
    (o d : V) [IsTrafficNetwork Q o d] {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (e : Link Q) :
    |φ e x₁ - φ e x₂| ≤ maxZeroSlope φ o d * |x₁ - x₂| :=
  (abs_sub_le_derivWithin_zero_mul_abs_sub hx₁ hx₂).trans
    (mul_le_mul_of_nonneg_right
      ((Finset.le_sup' (fun j ↦ derivWithin (φ j) (Set.Ici 0) 0) (Finset.mem_univ e)).trans
        (le_max_right _ _)) (abs_nonneg _))

private lemma flow_le_maxZeroSlope_mul {φ : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)]
    (o d : V) [IsTrafficNetwork Q o d] {u : ℝ} (hu : 0 ≤ u) (e : Link Q) :
    φ e u ≤ maxZeroSlope φ o d * u := by
  have h := abs_flow_sub_le_maxZeroSlope (φ := φ) o d hu le_rfl e
  rwa [IsFlowDensity.map_zero (φ := φ e), sub_zero, sub_zero, abs_of_nonneg (flowDensity_nonneg hu),
    abs_of_nonneg hu] at h

private noncomputable def infCapLinks (φ : Link Q → ℝ → ℝ) : Finset (Link Q) :=
  Finset.univ.filter fun e : Link Q ↦ linkCapacity (φ e) = ⊤

private noncomputable def finCapLinks (φ : Link Q → ℝ → ℝ) : Finset (Link Q) :=
  Finset.univ.filter fun e : Link Q ↦ linkCapacity (φ e) ≠ ⊤

private noncomputable def infCapInflowBound (φ : Link Q → ℝ → ℝ) (lam : ℝ) : ℝ :=
  max lam 0 + ∑ j ∈ finCapLinks φ, (linkCapacity (φ j)).toReal

private lemma infCapInflowBound_nonneg (φ : Link Q → ℝ → ℝ) (lam : ℝ) :
    0 ≤ infCapInflowBound φ lam :=
  add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

private noncomputable def infCapStepThreshold (φ : Link Q → ℝ → ℝ) (o d : V)
    [IsTrafficNetwork Q o d] (lam r : ℝ) : ℝ :=
  let E : ℝ := Fintype.card (Link Q)
  let B : ℝ := (max (Fintype.card V) (Fintype.card (Link Q)) : ℝ)
  let L₀ : ℝ := maxZeroSlope φ o d
  let M_D : ℝ := (E + 1) * infCapInflowBound φ lam + 1
  let Y : ℝ := B * (M_D + E * (1 + L₀) * r + 1)
  max r (∑ j ∈ infCapLinks φ, Real.exp (L₀ * (E + 1)) * invFlowDensity (φ j) Y)

private noncomputable def infCapBackR (φ : Link Q → ℝ → ℝ) (o d : V)
    [IsTrafficNetwork Q o d] (lam : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => infCapStepThreshold φ o d lam (infCapBackR φ o d lam k)

private lemma one_le_infCapBackR (φ : Link Q → ℝ → ℝ) (o d : V) [IsTrafficNetwork Q o d]
    (lam : ℝ) : ∀ k, 1 ≤ infCapBackR φ o d lam k
  | 0 => le_rfl
  | k + 1 => (one_le_infCapBackR φ o d lam k).trans (le_max_left _ _)

private noncomputable def infCapThreshold (φ : Link Q → ℝ → ℝ) (o d : V)
    [IsTrafficNetwork Q o d] (lam : ℝ) (m : ℕ) : ℝ :=
  infCapBackR φ o d lam (Fintype.card (Link Q) - m)

/-- Uniform eventual link-flow upper bound depending only on `(Q, φ, o, d, lam)` and independent
of `η`, `ωLink`, `h`, `x₀`, and `z₀`. -/
noncomputable def flowUpperBound (φ : Link Q → ℝ → ℝ) (o d : V)
    [IsTrafficNetwork Q o d] (lam : ℝ) : ℝ :=
  let E : ℝ := Fintype.card (Link Q)
  maxZeroSlope φ o d *
      (E * infCapThreshold φ o d lam 0 + 2 * (E + 1) * infCapInflowBound φ lam) +
    infCapInflowBound φ lam

/-- `flowUpperBound φ o d lam` is strictly positive. -/
theorem flowUpperBound_pos (φ : Link Q → ℝ → ℝ) (o d : V)
    [IsTrafficNetwork Q o d] (lam : ℝ) :
    0 < flowUpperBound φ o d lam := by
  dsimp only [flowUpperBound]
  have hE : (0 : ℝ) < Fintype.card (Link Q) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (IsTrafficNetwork.nonempty_link (o := o) (d := d)))
  have hR : 0 < infCapThreshold φ o d lam 0 :=
    zero_lt_one.trans_le (one_le_infCapBackR φ o d lam _)
  have hI : 0 ≤ infCapInflowBound φ lam := infCapInflowBound_nonneg φ lam
  have hL : 0 < maxZeroSlope φ o d := maxZeroSlope_pos φ o d
  positivity

/-- `lam` is bounded above by `flowUpperBound φ o d lam`. -/
theorem le_flowUpperBound (φ : Link Q → ℝ → ℝ) (o d : V)
    [IsTrafficNetwork Q o d] (lam : ℝ) :
    lam ≤ flowUpperBound φ o d lam := by
  dsimp only [flowUpperBound]
  have hE : (0 : ℝ) ≤ Fintype.card (Link Q) := Nat.cast_nonneg _
  have hR : 0 ≤ infCapThreshold φ o d lam 0 :=
    zero_le_one.trans (one_le_infCapBackR φ o d lam _)
  have hI : 0 ≤ infCapInflowBound φ lam := infCapInflowBound_nonneg φ lam
  have hL : 0 ≤ maxZeroSlope φ o d := (maxZeroSlope_pos φ o d).le
  have hlam_le : lam ≤ infCapInflowBound φ lam :=
    (le_max_left lam 0).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
  have hnonneg : 0 ≤ maxZeroSlope φ o d *
      ((Fintype.card (Link Q) : ℝ) * infCapThreshold φ o d lam 0 +
        2 * ((Fintype.card (Link Q) : ℝ) + 1) * infCapInflowBound φ lam) := by positivity
  linarith

section FlowUpperBoundTrajectory

variable [DecidableEq V] [∀ u v, DecidableEq (Q u v)]

private lemma sum_infCapLinks_flowDrift_le {o d : V}
    {φ : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 ≤ lam)
    {x : EuclideanSpace ℝ (Link Q)} (hx : ∀ e, 0 ≤ x e)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : ∀ γ, 0 ≤ z γ) :
    let y := flowVec φ x
    (∑ i ∈ infCapLinks φ, flowDrift Q o d lam y z i) ≤
      infCapInflowBound φ lam -
        ∑ j ∈ infCapLinks φ, y j *
          (1 - ∑ i ∈ (infCapLinks φ).filter (fun e ↦ e.1 = j.2.1), localChoice Q o d z i) := by
  intro y
  have hy_nn : ∀ e, 0 ≤ y e := fun e ↦ by
    dsimp [y]; rw [flowVec_apply]; exact flowDensity_nonneg (hx e)
  have hsub_sum_le : ∀ v : V,
      ∑ i ∈ (infCapLinks φ).filter (fun e ↦ e.1 = v), localChoice Q o d z i ≤ 1 := fun v ↦ by
    have hsub : (infCapLinks φ).filter (fun e ↦ e.1 = v) ⊆ outLinks Q v := fun e he ↦
      mem_outLinks_iff.mpr (Finset.mem_filter.mp he).2
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ localChoice_nonneg hz i
    by_cases hne : (outLinks Q v).Nonempty
    · exact hle.trans_eq (sum_outLinks_localChoice z hne)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty] at hle
      exact hle.trans zero_le_one
  have hexpand : (∑ i ∈ infCapLinks φ, flowDrift Q o d lam y z i) =
      (∑ i ∈ infCapLinks φ, localChoice Q o d z i * (if i.1 = o then lam else 0)) +
        (∑ i ∈ infCapLinks φ, localChoice Q o d z i * ∑ j ∈ inLinks Q i.1, y j) -
        ∑ j ∈ infCapLinks φ, y j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [flowDrift_apply]; ring
  have hsrc : (∑ i ∈ infCapLinks φ, localChoice Q o d z i * (if i.1 = o then lam else 0)) ≤
      max lam 0 := by
    have hrew : (∑ i ∈ infCapLinks φ, localChoice Q o d z i * (if i.1 = o then lam else 0)) =
        (∑ i ∈ (infCapLinks φ).filter (fun e ↦ e.1 = o), localChoice Q o d z i) * lam := by
      rw [Finset.sum_filter, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [hrew]
    exact (mul_le_of_le_one_left hlam (hsub_sum_le o)).trans (le_max_left lam 0)
  have hswap : (∑ i ∈ infCapLinks φ, localChoice Q o d z i * ∑ j ∈ inLinks Q i.1, y j) =
      ∑ j : Link Q, y j *
        ∑ i ∈ (infCapLinks φ).filter (fun e ↦ e.1 = j.2.1), localChoice Q o d z i := by
    simp_rw [inLinks_def, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h1 h2 h3
    · ring
    · exact (h2 h1.symm).elim
    · exact (h1 h3.symm).elim
    · rfl
  let g : Link Q → ℝ := fun j ↦
    y j * ∑ i ∈ (infCapLinks φ).filter (fun e ↦ e.1 = j.2.1), localChoice Q o d z i
  have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun e : Link Q ↦ linkCapacity (φ e) = ⊤) g).symm
  change (∑ j : Link Q, g j) = (∑ j ∈ infCapLinks φ, g j) + ∑ j ∈ finCapLinks φ, g j at hpart
  have hfin_le : (∑ j ∈ finCapLinks φ, g j) ≤
      ∑ j ∈ finCapLinks φ, (linkCapacity (φ j)).toReal := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_fin : linkCapacity (φ j) ≠ ⊤ := (Finset.mem_filter.mp hj).2
    have hy_sub : y j ∈ subCapacity (linkCapacity (φ j)) := by
      dsimp [y]; rw [flowVec_apply]; exact mem_subCapacity_of_nonneg (hx j)
    rw [subCapacity_eq_Ico hj_fin] at hy_sub
    dsimp [g]
    exact (mul_le_of_le_one_right (hy_nn j) (hsub_sum_le j.2.1)).trans hy_sub.2.le
  have hinf_comb : (∑ j ∈ infCapLinks φ, g j) - (∑ j ∈ infCapLinks φ, y j) =
      - ∑ j ∈ infCapLinks φ, y j *
          (1 - ∑ i ∈ (infCapLinks φ).filter (fun e ↦ e.1 = j.2.1), localChoice Q o d z i) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [g]; ring
  rw [hexpand, hswap, hpart]
  dsimp only [infCapInflowBound]
  linarith

private lemma density_exp_persistence {o d : V} [IsTrafficNetwork Q o d]
    {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)] {lam η : ℝ} (hlam : 0 ≤ lam)
    {h : AdmissiblePerturbation Q (netCap φ) o d lam}
    {x₀ : EuclideanSpace ℝ (Link Q)} {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    {x : ℝ → EuclideanSpace ℝ (Link Q)} {z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (j : Link Q) :
    Real.exp (- maxZeroSlope φ o d * (s - r)) * x r j ≤ x s j := by
  rcases eq_or_lt_of_le hrs with rfl | hlt
  · simp
  · let L₀ := maxZeroSlope φ o d
    let q : ℝ → ℝ := fun τ ↦ Real.exp (L₀ * (τ - r)) * x τ j
    have hq_cont : ContinuousOn q (Set.Icc r s) :=
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn
          (htraj.continuousOn_x.mono fun _ (hτ : _ ∈ Set.Icc r s) ↦ hr.trans hτ.1))
    have hq_deriv : ∀ τ ∈ Set.Ioo r s, ∃ d_τ : ℝ, 0 ≤ d_τ ∧ HasDerivAt q d_τ τ := by
      intro τ hτ
      have hτ_pos : 0 < τ := lt_of_le_of_lt hr hτ.1
      have hdx : HasDerivAt (fun ξ ↦ x ξ j)
          (flowDrift Q o d lam (flowVec φ (x τ)) (z τ) j) τ := by
        simpa [Function.comp_def] using
          HasFDerivAt.hasDerivAt ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp τ
            (htraj.hasDerivAt_x hτ_pos).hasFDerivAt)
      have hdq := ((hasDerivAt_exp_mul_sub L₀ r τ).mul hdx).congr_deriv
        (show L₀ * Real.exp (L₀ * (τ - r)) * x τ j +
            Real.exp (L₀ * (τ - r)) * flowDrift Q o d lam (flowVec φ (x τ)) (z τ) j =
          Real.exp (L₀ * (τ - r)) *
            (L₀ * x τ j + flowDrift Q o d lam (flowVec φ (x τ)) (z τ) j) by ring)
      refine ⟨_, mul_nonneg (Real.exp_pos _).le ?_, hdq⟩
      have hdrift_ge : - flowVec φ (x τ) j ≤ flowDrift Q o d lam (flowVec φ (x τ)) (z τ) j := by
        rw [flowDrift_apply]
        have hz_nn : ∀ γ, 0 ≤ z τ γ := fun γ ↦ (htraj.z_pos hτ_pos.le γ).le
        have hin_nn : 0 ≤ (if j.1 = o then lam else 0) +
            ∑ k ∈ inLinks Q j.1, flowVec φ (x τ) k :=
          add_nonneg (by split_ifs <;> [exact hlam; exact le_rfl])
            (Finset.sum_nonneg fun k _ ↦ by
              rw [flowVec_apply]; exact flowDensity_nonneg (htraj.x_nonneg hτ_pos.le k))
        linarith [mul_nonneg (localChoice_nonneg hz_nn j) hin_nn]
      have hy_le : flowVec φ (x τ) j ≤ L₀ * x τ j := by
        rw [flowVec_apply]; exact flow_le_maxZeroSlope_mul o d (htraj.x_nonneg hτ_pos.le j) j
      linarith
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope q hlt hq_cont
      fun τ hτ ↦ let ⟨_, _, hd⟩ := hq_deriv τ hτ; hd.differentiableAt.differentiableWithinAt
    obtain ⟨d_c, hd_nn, hdc⟩ := hq_deriv c hc
    rw [hdc.deriv, eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
    have hqr_le : x r j ≤ Real.exp (L₀ * (s - r)) * x s j := by
      have h1 : q r ≤ q s := by nlinarith [hlt]
      simpa [q] using h1
    have hmul := mul_le_mul_of_nonneg_left hqr_le (Real.exp_pos (- L₀ * (s - r))).le
    rwa [← mul_assoc, ← Real.exp_add, show - L₀ * (s - r) + L₀ * (s - r) = 0 by ring,
      Real.exp_zero, one_mul] at hmul

/-- **Uniform eventual flow upper bound across arbitrary `η > 0`**: along any closed-loop
trajectory `(x, z)` with `0 ≤ lam`, all link flows `flowVec φ (x t) e` eventually enter and remain
below `flowUpperBound φ o d lam` (which depends only on `Q`, `φ`, `o`, `d`, `lam`). -/
theorem eventually_flowVec_le_flowUpperBound {o d : V} [IsTrafficNetwork Q o d]
    {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)] {lam η : ℝ} (hlam : 0 ≤ lam)
    {h : AdmissiblePerturbation Q (netCap φ) o d lam}
    {x₀ : EuclideanSpace ℝ (Link Q)} {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    {x : ℝ → EuclideanSpace ℝ (Link Q)} {z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z) :
    ∃ T_b ≥ (0 : ℝ), ∀ t ≥ T_b, ∀ e : Link Q, flowVec φ (x t) e ≤ flowUpperBound φ o d lam := by
  let E_nat : ℕ := Fintype.card (Link Q)
  have hE_pos : 0 < E_nat :=
    Fintype.card_pos_iff.mpr (IsTrafficNetwork.nonempty_link (o := o) (d := d))
  let E : ℝ := E_nat
  let B : ℝ := (max (Fintype.card V) E_nat : ℝ)
  have hB1 : 1 ≤ B := by
    dsimp only [B]
    exact (Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨o⟩)).trans
      (le_max_left (Fintype.card V : ℝ) (E_nat : ℝ))
  have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  let L₀ : ℝ := maxZeroSlope φ o d
  have hL₀_pos : 0 < L₀ := maxZeroSlope_pos φ o d
  let I_max : ℝ := infCapInflowBound φ lam
  have hI_nn : 0 ≤ I_max := infCapInflowBound_nonneg φ lam
  have hfin_bound : ∀ t ≥ 0, ∀ e ∈ finCapLinks φ,
      flowVec φ (x t) e ≤ flowUpperBound φ o d lam := by
    intro t ht e he
    have he_fin : linkCapacity (φ e) ≠ ⊤ := (Finset.mem_filter.mp he).2
    have hsub := htraj.flowVec_mem_subCapacity ht e
    rw [subCapacity_eq_Ico he_fin] at hsub
    have hle_I : (linkCapacity (φ e)).toReal ≤ I_max :=
      (Finset.single_le_sum (f := fun j ↦ (linkCapacity (φ j)).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) he).trans
        (le_add_of_nonneg_left (le_max_right lam 0))
    have hR0 : 1 ≤ infCapThreshold φ o d lam 0 := one_le_infCapBackR φ o d lam _
    have hE1 : 1 ≤ E := Nat.one_le_cast.mpr hE_pos
    have hL1 : 1 ≤ L₀ := one_le_maxZeroSlope φ o d
    have hnn : 0 ≤ L₀ * (E * infCapThreshold φ o d lam 0 + 2 * (E + 1) * I_max) := by positivity
    dsimp only [flowUpperBound]
    linarith [hsub.2]
  by_cases hEinf_ne : (infCapLinks φ).Nonempty
  · let X_inf : ℝ → ℝ := fun t ↦ ∑ i ∈ infCapLinks φ, x t i
    let D_inf : ℝ → ℝ := fun s ↦ ∑ j ∈ infCapLinks φ, flowVec φ (x s) j *
      (1 - ∑ i ∈ (infCapLinks φ).filter (fun e ↦ e.1 = j.2.1), localChoice Q o d (z s) i)
    have hD_nn : ∀ s ≥ 0, 0 ≤ D_inf s := fun s hs ↦ by
      refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (sub_nonneg.mpr ?_)
      · rw [flowVec_apply]; exact flowDensity_nonneg (htraj.x_nonneg hs j)
      · have hz_nn : ∀ γ, 0 ≤ z s γ := fun γ ↦ (htraj.z_pos hs γ).le
        have hsub : (infCapLinks φ).filter (fun e ↦ e.1 = j.2.1) ⊆ outLinks Q j.2.1 :=
          fun e he ↦ mem_outLinks_iff.mpr (Finset.mem_filter.mp he).2
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun i _ _ ↦ localChoice_nonneg hz_nn i
        by_cases hne : (outLinks Q j.2.1).Nonempty
        · exact hle.trans_eq (sum_outLinks_localChoice (z s) hne)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty] at hle
          exact hle.trans zero_le_one
    have hD_cont : ContinuousOn D_inf (Set.Ici 0) := by
      refine continuousOn_finsetSum _ fun j _ ↦ ?_
      have hyj : ContinuousOn (fun s ↦ flowVec φ (x s) j) (Set.Ici 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn htraj.continuousOn_flowVec
      have hG : ContinuousOn (fun s ↦ localChoice Q o d (z s)) (Set.Ici 0) :=
        (contDiffOn_localChoice o d).continuousOn.comp htraj.continuousOn_z
          fun _ hs ↦ htraj.z_pos hs
      exact hyj.mul (continuousOn_const.sub (continuousOn_finsetSum _ fun i _ ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hG))
    have hX_int_bound : ∀ a b, 0 ≤ a → a ≤ b →
        X_inf b - X_inf a ≤ (b - a) * I_max - ∫ s in a..b, D_inf s := by
      intro a b ha hab
      have hsub_Ici : Set.Icc a b ⊆ Set.Ici 0 := fun _ hs ↦ ha.trans hs.1
      have hcont_d : ContinuousOn
          (fun s ↦ ∑ i ∈ infCapLinks φ, flowDrift Q o d lam (flowVec φ (x s)) (z s) i)
          (Set.Icc a b) :=
        continuousOn_finsetSum _ fun i _ ↦
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
            (htraj.continuousOn_deriv_x.mono hsub_Ici)
      have hderiv : ∀ s ∈ Set.Ioo a b,
          HasDerivAt (fun r ↦ ∑ i ∈ infCapLinks φ, x r i)
            (∑ i ∈ infCapLinks φ, flowDrift Q o d lam (flowVec φ (x s)) (z s) i) s :=
        fun s hs ↦ hasDerivAt_finsetSum (infCapLinks φ)
          (f := fun i r ↦ x r i)
          (f' := fun i r ↦ flowDrift Q o d lam (flowVec φ (x r)) (z r) i)
          fun i _ ↦ by
            simpa [Function.comp_def] using
              HasFDerivAt.hasDerivAt ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp s
                (htraj.hasDerivAt_x (lt_of_le_of_lt ha hs.1)).hasFDerivAt)
      have hftc : X_inf b - X_inf a =
          ∫ s in a..b, ∑ i ∈ infCapLinks φ, flowDrift Q o d lam (flowVec φ (x s)) (z s) i :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
          (continuousOn_finsetSum _ fun i _ ↦
            (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
              (htraj.continuousOn_x.mono hsub_Ici))
          hderiv (hcont_d.intervalIntegrable_of_Icc hab)).symm
      rw [hftc]
      have h2 : IntervalIntegrable D_inf volume a b :=
        (hD_cont.mono hsub_Ici).intervalIntegrable_of_Icc hab
      have hmono := intervalIntegral.integral_mono_on hab
        (hcont_d.intervalIntegrable_of_Icc hab)
        ((intervalIntegrable_const (c := I_max)).sub h2) fun s hs ↦
          sum_infCapLinks_flowDrift_le hlam (htraj.x_nonneg (ha.trans hs.1))
            (fun γ ↦ (htraj.z_pos (ha.trans hs.1) γ).le)
      rwa [intervalIntegral.integral_sub (intervalIntegrable_const (c := I_max)) h2,
        intervalIntegral.integral_const, smul_eq_mul] at hmono
    let R : ℕ → ℝ := infCapThreshold φ o d lam
    let ΔT : ℝ := E + 1
    have hΔT_pos : 0 < ΔT := by dsimp [ΔT, E]; positivity
    let M_D : ℝ := ΔT * I_max + 1
    have hR_step : ∀ m < E_nat, R m = infCapStepThreshold φ o d lam (R (m + 1)) := fun m hm ↦ by
      dsimp [R, infCapThreshold]
      rw [show E_nat - m = (E_nat - (m + 1)) + 1 by omega, infCapBackR]
    have hR_ge1 : ∀ m, 1 ≤ R m := fun _ ↦ one_le_infCapBackR φ o d lam _
    have hR_flow : ∀ m < E_nat, ∀ j ∈ infCapLinks φ,
        B * (M_D + E * (1 + L₀) * R (m + 1) + 1) ≤ φ j (Real.exp (- L₀ * ΔT) * R m) := by
      intro m hm j hj
      let Y_m : ℝ := B * (M_D + E * (1 + L₀) * R (m + 1) + 1)
      have hYm_nn : 0 ≤ Y_m := by have := hR_ge1 (m + 1); dsimp [Y_m, M_D]; positivity
      have hYm_sub : ∀ k ∈ infCapLinks φ, Y_m ∈ subCapacity (linkCapacity (φ k)) := fun k hk ↦ by
        rw [(Finset.mem_filter.mp hk).2, subCapacity_top]; exact hYm_nn
      have hsingle : Real.exp (L₀ * ΔT) * invFlowDensity (φ j) Y_m ≤ R m :=
        (Finset.single_le_sum (f := fun k ↦ Real.exp (L₀ * ΔT) * invFlowDensity (φ k) Y_m)
          (fun k hk ↦ mul_nonneg (Real.exp_pos _).le (invFlowDensity_nonneg (hYm_sub k hk)))
          hj).trans (by rw [hR_step m hm]; exact le_max_right _ _)
      have hexp_le : invFlowDensity (φ j) Y_m ≤ Real.exp (- L₀ * ΔT) * R m := by
        have hmul := mul_le_mul_of_nonneg_left hsingle (Real.exp_pos (- L₀ * ΔT)).le
        rwa [← mul_assoc, ← Real.exp_add, show - L₀ * ΔT + L₀ * ΔT = 0 by ring,
          Real.exp_zero, one_mul] at hmul
      calc Y_m = φ j (invFlowDensity (φ j) Y_m) := (flow_apply_invFlowDensity (hYm_sub j hj)).symm
        _ ≤ φ j (Real.exp (- L₀ * ΔT) * R m) :=
            (IsFlowDensity.strictMonoOn (φ := φ j)).monotoneOn
              (invFlowDensity_nonneg (hYm_sub j hj))
              (mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (hR_ge1 m))) hexp_le
    have hdrop : ∀ u ≥ 0, E * R 0 ≤ X_inf u → X_inf (u + ΔT) ≤ X_inf u - 1 := by
      intro u hu hXu
      by_contra hnot_drop
      have hMD_bound : (∫ s in u..(u + ΔT), D_inf s) ≤ M_D := by
        have hint := hX_int_bound u (u + ΔT) hu (by linarith)
        rw [show u + ΔT - u = ΔT by ring] at hint
        dsimp [M_D]; linarith
      classical
      let F : ℕ → Finset (Link Q) := fun m ↦
        (infCapLinks φ).filter fun j ↦ ∃ r ∈ Set.Icc u (u + m), R m ≤ x r j
      have hF0_ne : (F 0).Nonempty := by
        by_contra hF0_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hF0_empty
        have hsum_lt : X_inf u < ∑ _ ∈ infCapLinks φ, R 0 :=
          Finset.sum_lt_sum_of_nonempty hEinf_ne fun j hj ↦ by
            by_contra hge
            have hmem : j ∈ F 0 :=
              Finset.mem_filter.mpr ⟨hj, u, ⟨le_rfl, by simp⟩, not_lt.mp hge⟩
            rw [hF0_empty] at hmem; exact Finset.notMem_empty j hmem
        rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
        have hcard_le : ((infCapLinks φ).card : ℝ) ≤ E :=
          Nat.cast_le.mpr (Finset.card_le_univ _)
        linarith [mul_le_mul_of_nonneg_right hcard_le (zero_le_one.trans (hR_ge1 0))]
      have hF_sub : ∀ m < E_nat, F m ⊆ F (m + 1) := fun m hm j hj ↦ by
        obtain ⟨hj_inf, r, hr, hxr⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hj_inf, r, ⟨hr.1, hr.2.trans (by push_cast; linarith)⟩,
          (by rw [hR_step m hm]; exact le_max_left _ _ : R (m + 1) ≤ R m).trans hxr⟩
      have hF_strict : ∀ m < E_nat, (F m).Nonempty → F (m + 1) ≠ F m := by
        intro m hm hFm_ne hFeq
        let Rest := infCapLinks φ \ F m
        let Y_m : ℝ := B * (M_D + E * (1 + L₀) * R (m + 1) + 1)
        let a_m : ℝ := u + m
        let b_m : ℝ := u + m + 1
        have hab_m : a_m ≤ b_m := by dsimp [a_m, b_m]; linarith
        have ha_nn : 0 ≤ a_m := add_nonneg hu (Nat.cast_nonneg m)
        have hm1_le : (m : ℝ) + 1 ≤ E := by
          simpa [E] using (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hm)
        have hpoint : ∀ s ∈ Set.Icc a_m b_m,
            B⁻¹ * Y_m ≤ D_inf s + ∑ i ∈ Rest,
              (flowDrift Q o d lam (flowVec φ (x s)) (z s) i + flowVec φ (x s) i) := by
          intro s hs
          have hs_nn : 0 ≤ s := ha_nn.trans hs.1
          have hz_nn : ∀ γ, 0 ≤ z s γ := fun γ ↦ (htraj.z_pos hs_nn γ).le
          obtain ⟨j₀, hj₀, hgj₀⟩ := Finset.exists_mem_eq_sup' hFm_ne
            (fun j ↦ 1 - ∑ i ∈ (F m).filter (fun e ↦ e.1 = j.2.1), localChoice Q o d (z s) i)
          have hB_le : B⁻¹ ≤ 1 - ∑ i ∈ (F m).filter (fun e ↦ e.1 = j₀.2.1),
              localChoice Q o d (z s) i := hgj₀ ▸ lemma_l1_multigraph hz_nn hFm_ne
          obtain ⟨hj₀_inf, r₀, hr₀, hxr₀⟩ := Finset.mem_filter.mp hj₀
          have hx_pers : Real.exp (- L₀ * ΔT) * R m ≤ x s j₀ := by
            have h1 := density_exp_persistence hlam htraj (hu.trans hr₀.1) (hr₀.2.trans hs.1) j₀
            have hexp_m : Real.exp (- L₀ * ΔT) ≤ Real.exp (- L₀ * (s - r₀)) :=
              Real.exp_le_exp.mpr (by dsimp [ΔT, b_m] at hs ⊢; nlinarith [hr₀.1, hs.2])
            exact (mul_le_mul hexp_m hxr₀ (zero_le_one.trans (hR_ge1 m))
              (Real.exp_pos _).le).trans h1
          have hy_ge : Y_m ≤ flowVec φ (x s) j₀ := by
            rw [flowVec_apply]
            exact (hR_flow m hm j₀ hj₀_inf).trans <|
              (IsFlowDensity.strictMonoOn (φ := φ j₀)).monotoneOn
                (mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (hR_ge1 m)))
                (htraj.x_nonneg hs_nn j₀) hx_pers
          have hy_nn : 0 ≤ flowVec φ (x s) j₀ := by
            rw [flowVec_apply]; exact flowDensity_nonneg (htraj.x_nonneg hs_nn j₀)
          have hsplit_G : 1 - (∑ i ∈ (F m).filter (fun e ↦ e.1 = j₀.2.1),
                localChoice Q o d (z s) i) =
              (1 - ∑ i ∈ (infCapLinks φ).filter (fun e ↦ e.1 = j₀.2.1),
                localChoice Q o d (z s) i) +
                ∑ i ∈ Rest.filter (fun e ↦ e.1 = j₀.2.1), localChoice Q o d (z s) i := by
            have hpart := Finset.sum_filter_add_sum_filter_not
              ((infCapLinks φ).filter (fun e ↦ e.1 = j₀.2.1))
              (fun e ↦ e ∈ F m) (fun i ↦ localChoice Q o d (z s) i)
            have hf1 : ((infCapLinks φ).filter (fun e ↦ e.1 = j₀.2.1)).filter
                (fun e ↦ e ∈ F m) = (F m).filter (fun e ↦ e.1 = j₀.2.1) := by
              ext e; simp only [Finset.mem_filter]
              exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h2, h1⟩,
                fun ⟨h2, h1⟩ ↦ ⟨⟨(Finset.mem_filter.mp h2).1, h1⟩, h2⟩⟩
            have hf2 : ((infCapLinks φ).filter (fun e ↦ e.1 = j₀.2.1)).filter
                (fun e ↦ e ∉ F m) = Rest.filter (fun e ↦ e.1 = j₀.2.1) := by
              ext e; simp only [Rest, Finset.mem_filter, Finset.mem_sdiff]; tauto
            rw [hf1, hf2] at hpart; linarith
          have hD_part : flowVec φ (x s) j₀ *
              (1 - ∑ i ∈ (infCapLinks φ).filter (fun e ↦ e.1 = j₀.2.1),
                localChoice Q o d (z s) i) ≤ D_inf s := by
            refine Finset.single_le_sum
              (f := fun j ↦ flowVec φ (x s) j *
                (1 - ∑ i ∈ (infCapLinks φ).filter (fun e ↦ e.1 = j.2.1),
                  localChoice Q o d (z s) i))
              (fun j _ ↦ mul_nonneg ?_ (sub_nonneg.mpr ?_)) hj₀_inf
            · rw [flowVec_apply]; exact flowDensity_nonneg (htraj.x_nonneg hs_nn j)
            · have hsub : (infCapLinks φ).filter (fun e ↦ e.1 = j.2.1) ⊆ outLinks Q j.2.1 :=
                fun e he ↦ mem_outLinks_iff.mpr (Finset.mem_filter.mp he).2
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
                fun i _ _ ↦ localChoice_nonneg hz_nn i
              by_cases hne : (outLinks Q j.2.1).Nonempty
              · exact hle.trans_eq (sum_outLinks_localChoice (z s) hne)
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty] at hle
                exact hle.trans zero_le_one
          have hRest_part : flowVec φ (x s) j₀ *
              (∑ i ∈ Rest.filter (fun e ↦ e.1 = j₀.2.1), localChoice Q o d (z s) i) ≤
              ∑ i ∈ Rest, (flowDrift Q o d lam (flowVec φ (x s)) (z s) i + flowVec φ (x s) i) := by
            rw [Finset.mul_sum]
            have hterm_nn : ∀ i : Link Q,
                0 ≤ flowDrift Q o d lam (flowVec φ (x s)) (z s) i + flowVec φ (x s) i := fun i ↦ by
              rw [flowDrift_apply, sub_add_cancel]
              refine mul_nonneg (localChoice_nonneg hz_nn i)
                (add_nonneg (by split_ifs <;> [exact hlam; exact le_rfl])
                  (Finset.sum_nonneg fun k _ ↦ ?_))
              rw [flowVec_apply]; exact flowDensity_nonneg (htraj.x_nonneg hs_nn k)
            refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Rest)
                fun i _ _ ↦ hterm_nn i)
            have hj₀_in : j₀ ∈ inLinks Q i.1 :=
              mem_inLinks_iff.mpr (Finset.mem_filter.mp hi).2.symm
            rw [flowDrift_apply, sub_add_cancel, mul_comm]
            refine mul_le_mul_of_nonneg_left ?_ (localChoice_nonneg hz_nn i)
            have hsingle : flowVec φ (x s) j₀ ≤ ∑ k ∈ inLinks Q i.1, flowVec φ (x s) k :=
              Finset.single_le_sum (fun k _ ↦ by
                rw [flowVec_apply]; exact flowDensity_nonneg (htraj.x_nonneg hs_nn k)) hj₀_in
            have hsrc_nn : 0 ≤ if i.1 = o then lam else 0 := by
              split_ifs <;> [exact hlam; exact le_rfl]
            linarith
          calc B⁻¹ * Y_m ≤ B⁻¹ * flowVec φ (x s) j₀ :=
                mul_le_mul_of_nonneg_left hy_ge (inv_pos.mpr hB_pos).le
            _ ≤ flowVec φ (x s) j₀ *
                (1 - ∑ i ∈ (F m).filter (fun e ↦ e.1 = j₀.2.1), localChoice Q o d (z s) i) := by
                rw [mul_comm]; exact mul_le_mul_of_nonneg_left hB_le hy_nn
            _ = flowVec φ (x s) j₀ *
                  (1 - ∑ i ∈ (infCapLinks φ).filter (fun e ↦ e.1 = j₀.2.1),
                    localChoice Q o d (z s) i) +
                flowVec φ (x s) j₀ *
                  (∑ i ∈ Rest.filter (fun e ↦ e.1 = j₀.2.1), localChoice Q o d (z s) i) := by
                rw [hsplit_G, mul_add]
            _ ≤ D_inf s + ∑ i ∈ Rest,
                (flowDrift Q o d lam (flowVec φ (x s)) (z s) i + flowVec φ (x s) i) :=
                add_le_add hD_part hRest_part
        have hsub_ab : Set.Icc a_m b_m ⊆ Set.Ici 0 := fun _ hs ↦ ha_nn.trans hs.1
        have hD_int_m : IntervalIntegrable D_inf volume a_m b_m :=
          (hD_cont.mono hsub_ab).intervalIntegrable_of_Icc hab_m
        have hRest_cont : ∀ i : Link Q, ContinuousOn
            (fun s ↦ flowDrift Q o d lam (flowVec φ (x s)) (z s) i + flowVec φ (x s) i)
            (Set.Icc a_m b_m) := fun i ↦
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
            htraj.continuousOn_deriv_x).add
            ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
              htraj.continuousOn_flowVec)).mono hsub_ab
        have hRest_int_m : IntervalIntegrable
            (fun s ↦ ∑ i ∈ Rest,
              (flowDrift Q o d lam (flowVec φ (x s)) (z s) i + flowVec φ (x s) i))
            volume a_m b_m :=
          intervalIntegrable_finsetSum' Rest fun i _ ↦
            (hRest_cont i).intervalIntegrable_of_Icc hab_m
        have hint_le := intervalIntegral.integral_mono_on hab_m
          (intervalIntegrable_const (c := B⁻¹ * Y_m)) (hD_int_m.add hRest_int_m) hpoint
        rw [intervalIntegral.integral_const, show b_m - a_m = 1 by dsimp [a_m, b_m]; ring,
          one_smul, intervalIntegral.integral_add hD_int_m hRest_int_m,
          intervalIntegral.integral_finsetSum fun i _ ↦
            (hRest_cont i).intervalIntegrable_of_Icc hab_m] at hint_le
        have hD_sub : (∫ s in a_m..b_m, D_inf s) ≤ M_D :=
          (integral_subinterval_le_of_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg m))
            hab_m (by dsimp [b_m, ΔT]; linarith)
            (fun p q hp hpq _ ↦
              (hD_cont.mono fun _ (hs : _ ∈ Set.Icc p q) ↦
                hu.trans (hp.trans hs.1)).intervalIntegrable_of_Icc hpq)
            fun s hs ↦ hD_nn s (hu.trans hs.1)).trans hMD_bound
        have hRest_each : ∀ i ∈ Rest,
            (∫ s in a_m..b_m,
              (flowDrift Q o d lam (flowVec φ (x s)) (z s) i + flowVec φ (x s) i)) ≤
              (1 + L₀) * R (m + 1) := by
          intro i hi
          have hi_inf : i ∈ infCapLinks φ := (Finset.mem_sdiff.mp hi).1
          have hi_not : i ∉ F (m + 1) := hFeq ▸ (Finset.mem_sdiff.mp hi).2
          have hxi_lt : ∀ s ∈ Set.Icc a_m b_m, x s i < R (m + 1) := by
            intro s hs
            by_contra hge
            have hs_lo : u ≤ s := by
              dsimp [a_m] at hs
              linarith [hs.1, Nat.cast_nonneg (α := ℝ) m]
            have hs_hi : s ≤ u + ((m + 1 : ℕ) : ℝ) := by
              dsimp [b_m] at hs
              push_cast
              linarith [hs.2]
            exact hi_not (Finset.mem_filter.mpr ⟨hi_inf, s, ⟨hs_lo, hs_hi⟩, not_lt.mp hge⟩)
          have hd_int : IntervalIntegrable
              (fun s ↦ flowDrift Q o d lam (flowVec φ (x s)) (z s) i) volume a_m b_m :=
            (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
              htraj.continuousOn_deriv_x).mono hsub_ab).intervalIntegrable_of_Icc hab_m
          have hy_int : IntervalIntegrable (fun s ↦ flowVec φ (x s) i) volume a_m b_m :=
            (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
              htraj.continuousOn_flowVec).mono hsub_ab).intervalIntegrable_of_Icc hab_m
          rw [intervalIntegral.integral_add hd_int hy_int]
          have hftc_i : (∫ s in a_m..b_m, flowDrift Q o d lam (flowVec φ (x s)) (z s) i) =
              x b_m i - x a_m i := by
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab_m
              (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
                htraj.continuousOn_x).mono hsub_ab) (fun s hs ↦ ?_) hd_int
            simpa [Function.comp_def] using
              HasFDerivAt.hasDerivAt ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp s
                (htraj.hasDerivAt_x (lt_of_le_of_lt ha_nn hs.1)).hasFDerivAt)
          have hy_le_int : (∫ s in a_m..b_m, flowVec φ (x s) i) ≤ L₀ * R (m + 1) := by
            have hm_int := intervalIntegral.integral_mono_on hab_m hy_int
              (intervalIntegrable_const (c := L₀ * R (m + 1))) fun s hs ↦ by
                rw [flowVec_apply]
                exact (flow_le_maxZeroSlope_mul o d (htraj.x_nonneg (ha_nn.trans hs.1) i) i).trans
                  (mul_le_mul_of_nonneg_left (hxi_lt s hs).le hL₀_pos.le)
            simpa [a_m, b_m] using hm_int
          rw [hftc_i]
          linarith [(hxi_lt b_m ⟨hab_m, le_rfl⟩).le, htraj.x_nonneg ha_nn i]
        have hRest_sum : (∑ i ∈ Rest, ∫ s in a_m..b_m,
              (flowDrift Q o d lam (flowVec φ (x s)) (z s) i + flowVec φ (x s) i)) ≤
            E * (1 + L₀) * R (m + 1) := by
          calc (∑ i ∈ Rest, _) ≤ ∑ _ ∈ Rest, (1 + L₀) * R (m + 1) := Finset.sum_le_sum hRest_each
            _ = (Rest.card : ℝ) * ((1 + L₀) * R (m + 1)) := by simp [nsmul_eq_mul]
            _ ≤ E * ((1 + L₀) * R (m + 1)) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _))
                  (mul_nonneg (by linarith) (zero_le_one.trans (hR_ge1 (m + 1))))
            _ = E * (1 + L₀) * R (m + 1) := by ring
        have hBY : B⁻¹ * Y_m = M_D + E * (1 + L₀) * R (m + 1) + 1 := by
          dsimp [Y_m]; rw [inv_mul_cancel_left₀ hB_pos.ne']
        linarith
      have hcard : ∀ m ≤ E_nat, m + 1 ≤ (F m).card := by
        intro m hm
        induction m with
        | zero => exact Finset.card_pos.mpr hF0_ne
        | succ m ih =>
          have hm_card : m + 1 ≤ (F m).card := ih (Nat.le_of_succ_le hm)
          have hFm_ne : (F m).Nonempty := Finset.card_pos.mp ((Nat.zero_lt_succ m).trans_le hm_card)
          have hlt_c := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hF_sub m hm, (hF_strict m hm hFm_ne).symm⟩)
          omega
      have hFE := hcard E_nat le_rfl
      have hle_univ : (F E_nat).card ≤ E_nat := Finset.card_le_univ _
      omega
    have hgrowth : ∀ a b, 0 ≤ a → a ≤ b → b - a ≤ ΔT → X_inf b - X_inf a ≤ ΔT * I_max := by
      intro a b ha hab hba
      have hint := hX_int_bound a b ha hab
      have hD_pos_int : 0 ≤ ∫ s in a..b, D_inf s :=
        intervalIntegral.integral_nonneg hab fun s hs ↦ hD_nn s (ha.trans hs.1)
      nlinarith [mul_le_mul_of_nonneg_right hba hI_nn]
    obtain ⟨T_b, hTb_nn, hTb⟩ := eventually_le_of_step_drop le_rfl hΔT_pos zero_lt_one
      (mul_nonneg hΔT_pos.le hI_nn) hgrowth hdrop
    refine ⟨T_b, hTb_nn, fun t ht e ↦ ?_⟩
    by_cases he_inf : e ∈ infCapLinks φ
    · have ht_nn : 0 ≤ t := hTb_nn.trans ht
      have hxe_le : x t e ≤ E * R 0 + 2 * (ΔT * I_max) :=
        (Finset.single_le_sum (fun i _ ↦ htraj.x_nonneg ht_nn i) he_inf).trans (hTb t ht)
      calc flowVec φ (x t) e = φ e (x t e) := flowVec_apply φ (x t) e
        _ ≤ L₀ * x t e := flow_le_maxZeroSlope_mul o d (htraj.x_nonneg ht_nn e) e
        _ ≤ L₀ * (E * R 0 + 2 * (ΔT * I_max)) := mul_le_mul_of_nonneg_left hxe_le hL₀_pos.le
        _ ≤ flowUpperBound φ o d lam := by dsimp [flowUpperBound, E, R, ΔT, L₀, I_max]; linarith
    · exact hfin_bound t (hTb_nn.trans ht) e <| by
        simp only [infCapLinks, finCapLinks, Finset.mem_filter, Finset.mem_univ, true_and]
          at he_inf ⊢
        exact he_inf
  · refine ⟨0, le_rfl, fun t ht e ↦ hfin_bound t ht e ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty] at hEinf_ne
    have hnot : e ∉ infCapLinks φ := hEinf_ne ▸ Finset.notMem_empty e
    simp only [infCapLinks, finCapLinks, Finset.mem_filter, Finset.mem_univ, true_and] at hnot ⊢
    exact hnot

end FlowUpperBoundTrajectory

end GlobalFlowUpperBound

end Papers.arxiv_1902_00946
