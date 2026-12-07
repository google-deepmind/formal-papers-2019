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

public import Papers.arxiv_1902_00946.SlowScalePotential

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Multiscale Closed-Loop Stability, Theorem 1, Corollary 1, and Zero-Throughput Decay

This module packages the main global stabilization theorems of Giacomo Como and Rosario Maggistro,
*Distributed Dynamic Pricing of Multiscale Transportation Networks* (`arXiv:1902.00946v3`), under
standard Lean axioms:

1. **Zero-throughput (`lam = 0`) well-posedness and global exponential decay**: `IsZeroFlowTraj`,
   global forward existence and uniqueness on `[0, ∞)`, `socialOptimum_zero_lam`, and
   `theorem_main_zero_lam` via the smooth M-matrix weights `cyclicLyapWeight Q o d 0`.
2. **Main global stabilization theorem**: general admissible perturbations
   (`theorem_main_admissible`), capacity-safe slack-entropy barrier perturbations across the entire
   sub-min-cut regime `[0, minCutCapacity)` (`theorem_main_barrier_of_pos`, `theorem_main_barrier`),
   explicit logit best-response dynamics when `lam < min_e C_e` (`theorem_main_logit_of_pos`,
   `theorem_main_logit`), and direct decentralized policy statement (`theorem_main_lipschitz`).
3. **Dynamic and constant marginal cost pricing**:
   global stabilization around `socialOptimum Q φ o d lam` under both barrier and logit best
   responses (`corollary_marginalCost_barrier`, `corollary_marginalCost_logit`,
   `corollary_constMarginalCost_barrier`, `corollary_constMarginalCost_logit`).

## Main declarations

* `Papers.arxiv_1902_00946.IsZeroFlowTraj`,
  `Papers.arxiv_1902_00946.exists_zeroFlowTraj`,
  `Papers.arxiv_1902_00946.zeroFlowTraj_eqOn_Ici`,
  `Papers.arxiv_1902_00946.socialOptimum_zero_lam`,
  `Papers.arxiv_1902_00946.theorem_main_zero_lam`.
* `Papers.arxiv_1902_00946.theorem_main_admissible`,
  `Papers.arxiv_1902_00946.theorem_main_barrier_of_pos`,
  `Papers.arxiv_1902_00946.theorem_main_barrier`,
  `Papers.arxiv_1902_00946.theorem_main_logit_of_pos`,
  `Papers.arxiv_1902_00946.theorem_main_logit`,
  `Papers.arxiv_1902_00946.theorem_main_lipschitz`.
* `Papers.arxiv_1902_00946.corollary_marginalCost_barrier_of_pos`,
  `Papers.arxiv_1902_00946.corollary_marginalCost_barrier`,
  `Papers.arxiv_1902_00946.corollary_marginalCost_logit_of_pos`,
  `Papers.arxiv_1902_00946.corollary_marginalCost_logit`,
  `Papers.arxiv_1902_00946.corollary_constMarginalCost_barrier_of_pos`,
  `Papers.arxiv_1902_00946.corollary_constMarginalCost_barrier`,
  `Papers.arxiv_1902_00946.corollary_constMarginalCost_logit_of_pos`,
  `Papers.arxiv_1902_00946.corollary_constMarginalCost_logit`.

## Source correspondence

`tolls_TAC_rev_2_submitted_Arxiv.tex` (`arXiv:1902.00946v3`):

* Section III, Theorem 1 (Eq. (27), lines 1123–1137) and Section IV–IV.1:
  `theorem_main_zero_lam`, `theorem_main_admissible`, `theorem_main_barrier_of_pos`,
  `theorem_main_barrier`, `theorem_main_logit_of_pos`, `theorem_main_logit`,
  `theorem_main_lipschitz`.
* Section III, Corollary 1 (Eqs. (28)–(29), lines 1153–1193) and Remark 4 (Eq. (30),
  lines 1194–1204): `corollary_marginalCost_barrier`, `corollary_marginalCost_logit`,
  `corollary_constMarginalCost_barrier`, `corollary_constMarginalCost_logit`.

## Formalization Notes

See `README.md#formalization-notes` (§§3–6): (1) logit best-response `negEntropyPerturbation`
requires `ENNReal.ofReal lam < netCap φ e` for every link `e`, whereas `barrierEntropyPerturbation`
covers the full sub-min-cut range `0 < lam < minCutCapacity Q (netCap φ) o d`; (2) dynamic
marginal cost tolls satisfy local Lipschitz regularity `IsLocallyLipschitzLink` and strict
monotonicity of perceived cost `latencyReal + marginalCostTollLink` unconditionally without global
Lipschitz continuity on `feasibleFlows` or monotonicity of `marginalCostTollLink` alone; and
(3) in the zero-throughput case `lam = 0`, `openPathPrefs` is empty (`z ≡ 0`), and `IsZeroFlowTraj`
establishes global well-posedness and exponential convergence of `flowVec φ (x t)` to `0`.
-/

public section

namespace Papers.arxiv_1902_00946

open Filter Finset Metric Set
open scoped ENNReal NNReal Topology

/-! ### 1. Zero-Throughput (`lam = 0`) Well-Posedness and Exponential Decay -/

section ZeroThroughput

variable {V : Type*}

/-- Global forward trajectory predicate on `[0, ∞)` for the zero-throughput (`lam = 0`, `z ≡ 0`)
physical link-density ODE `x'(t) = flowDrift Q o d 0 (flowVec φ (x t)) 0`. -/
def IsZeroFlowTraj {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (φ : Link Q → ℝ → ℝ) (o d : V)
    (x₀ : EuclideanSpace ℝ (Link Q)) (x : ℝ → EuclideanSpace ℝ (Link Q)) : Prop :=
  x 0 = x₀ ∧ (∀ t ≥ 0, ∀ e, 0 ≤ x t e) ∧
    ∀ t ≥ 0, HasDerivWithinAt x (flowDrift Q o d 0 (flowVec φ (x t)) 0) (Set.Ici 0) t

/-- Definitional expansion of `IsZeroFlowTraj`. -/
theorem isZeroFlowTraj_def {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (φ : Link Q → ℝ → ℝ) (o d : V)
    (x₀ : EuclideanSpace ℝ (Link Q)) (x : ℝ → EuclideanSpace ℝ (Link Q)) :
    IsZeroFlowTraj φ o d x₀ x = (x 0 = x₀ ∧ (∀ t ≥ 0, ∀ e, 0 ≤ x t e) ∧
      ∀ t ≥ 0, HasDerivWithinAt x (flowDrift Q o d 0 (flowVec φ (x t)) 0) (Set.Ici 0) t) := by rfl

@[simp, grind =]
theorem isZeroFlowTraj_iff {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {φ : Link Q → ℝ → ℝ} {o d : V}
    {x₀ : EuclideanSpace ℝ (Link Q)} {x : ℝ → EuclideanSpace ℝ (Link Q)} :
    IsZeroFlowTraj φ o d x₀ x ↔ x 0 = x₀ ∧ (∀ t ≥ 0, ∀ e, 0 ≤ x t e) ∧
      ∀ t ≥ 0, HasDerivWithinAt x (flowDrift Q o d 0 (flowVec φ (x t)) 0) (Set.Ici 0) t := by rfl

namespace IsZeroFlowTraj

variable {Q : V → V → Type*} [Fintype V] [DecidableEq V]
  [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {φ : Link Q → ℝ → ℝ} {o d : V}
  {x₀ : EuclideanSpace ℝ (Link Q)} {x : ℝ → EuclideanSpace ℝ (Link Q)}

/-- Initial link density `x 0 = x₀`. -/
theorem x_zero (htraj : IsZeroFlowTraj φ o d x₀ x) : x 0 = x₀ := htraj.1

/-- Nonnegativity `0 ≤ x t e` along a zero-throughput trajectory for `t ≥ 0`. -/
theorem x_nonneg (htraj : IsZeroFlowTraj φ o d x₀ x) {t : ℝ} (ht : 0 ≤ t) (e : Link Q) :
    0 ≤ x t e := htraj.2.1 t ht e

/-- Within-`[0, ∞)` derivative of `x` at `t ≥ 0`. -/
theorem hasDerivWithinAt (htraj : IsZeroFlowTraj φ o d x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt x (flowDrift Q o d 0 (flowVec φ (x t)) 0) (Set.Ici 0) t :=
  htraj.2.2 t ht

/-- Two-sided derivative `HasDerivAt` of `x` at every interior time `t > 0`. -/
theorem hasDerivAt (htraj : IsZeroFlowTraj φ o d x₀ x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (flowDrift Q o d 0 (flowVec φ (x t)) 0) t :=
  (htraj.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Continuity of `x` on `[0, ∞)`. -/
theorem continuousOn (htraj : IsZeroFlowTraj φ o d x₀ x) : ContinuousOn x (Set.Ici 0) :=
  fun _ ht ↦ (htraj.hasDerivWithinAt ht).continuousWithinAt

/-- Continuity of `t ↦ flowVec φ (x t)` on `[0, ∞)`. -/
theorem continuousOn_flowVec [∀ e, IsFlowDensity (φ e)]
    (htraj : IsZeroFlowTraj φ o d x₀ x) :
    ContinuousOn (fun t ↦ flowVec φ (x t)) (Set.Ici 0) :=
  (Papers.arxiv_1902_00946.continuousOn_flowVec φ).comp htraj.continuousOn
    fun _ ht ↦ htraj.x_nonneg ht

end IsZeroFlowTraj

private def clampNonnegZero {ι : Type*} (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun e ↦ max (x e) 0

@[simp]
private lemma clampNonnegZero_apply {ι : Type*} (x : EuclideanSpace ℝ ι) (e : ι) :
    clampNonnegZero x e = max (x e) 0 := rfl

private lemma clampNonnegZero_nonneg {ι : Type*} (x : EuclideanSpace ℝ ι) (e : ι) :
    0 ≤ clampNonnegZero x e := le_max_right _ _

private lemma clampNonnegZero_of_nonneg {ι : Type*} {x : EuclideanSpace ℝ ι}
    (hx : ∀ e, 0 ≤ x e) : clampNonnegZero x = x := by
  ext e; exact max_eq_left (hx e)

private lemma lipschitzWith_clampNonnegZero {ι : Type*} [Fintype ι] :
    LipschitzWith 1 (clampNonnegZero (ι := ι)) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq : ‖clampNonnegZero x₁ - clampNonnegZero x₂‖ ^ 2 ≤ ‖x₁ - x₂‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hle : |max (x₁ e) 0 - max (x₂ e) 0| ≤ |x₁ e - x₂ e| := by
      cases le_total (x₁ e) 0 <;> cases le_total (x₂ e) 0 <;>
        simp only [max_eq_left, max_eq_right, *] <;>
        exact abs_le.mpr ⟨by linarith [le_abs_self (x₁ e - x₂ e), neg_abs_le (x₁ e - x₂ e)],
          by linarith [le_abs_self (x₁ e - x₂ e), neg_abs_le (x₁ e - x₂ e)]⟩
    simpa only [PiLp.sub_apply, clampNonnegZero_apply, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) hle 2
  nlinarith [norm_nonneg (clampNonnegZero x₁ - clampNonnegZero x₂), norm_nonneg (x₁ - x₂)]

private lemma abs_coord_le_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (e : ι) :
    |x e| ≤ ‖x‖ := by
  have hsq : |x e| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sq_abs]
    exact Finset.single_le_sum (f := fun j ↦ (x j) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e)
  nlinarith [abs_nonneg (x e), norm_nonneg x]

private noncomputable def zeroFlowField {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (φ : Link Q → ℝ → ℝ) (o d : V)
    (x : EuclideanSpace ℝ (Link Q)) : EuclideanSpace ℝ (Link Q) :=
  flowDrift Q o d 0 (flowVec φ (clampNonnegZero x)) 0

private lemma locallyLipschitzOn_zeroFlowField {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (φ : Link Q → ℝ → ℝ)
    [∀ e, IsFlowDensity (φ e)] (o d : V) :
    LocallyLipschitzOn Set.univ (zeroFlowField φ o d) := by
  let K_φ : ℝ≥0 := Finset.univ.sup fun e ↦ Real.toNNReal (derivWithin (φ e) (Set.Ici 0) 0)
  let N : ℝ := (Fintype.card (Link Q) : ℝ)
  let C_tot : ℝ := N * (N + 1) * (K_φ : ℝ)
  intro _ _
  refine ⟨Real.toNNReal C_tot, Set.univ, univ_mem,
    LipschitzOnWith.of_dist_le_mul fun x₁ _ x₂ _ ↦ ?_⟩
  rw [Real.coe_toNNReal C_tot (by positivity), dist_eq_norm, dist_eq_norm]
  let y₁ := flowVec φ (clampNonnegZero x₁)
  let y₂ := flowVec φ (clampNonnegZero x₂)
  have hy_d : ‖y₁ - y₂‖ ≤ (K_φ : ℝ) * ‖x₁ - x₂‖ := by
    have h1 := (lipschitzOnWith_flowVec φ).dist_le_mul _ (clampNonnegZero_nonneg x₁) _
      (clampNonnegZero_nonneg x₂)
    have h2 := lipschitzWith_clampNonnegZero.dist_le_mul x₁ x₂
    rw [dist_eq_norm, dist_eq_norm] at h1 h2
    exact h1.trans (mul_le_mul_of_nonneg_left (by simpa using h2) (NNReal.coe_nonneg _))
  have hcoord : ∀ i : Link Q, |flowDrift Q o d 0 y₁ 0 i - flowDrift Q o d 0 y₂ 0 i| ≤
      (N + 1) * ‖y₁ - y₂‖ := fun i ↦ by
    have hdiff : flowDrift Q o d 0 y₁ 0 i - flowDrift Q o d 0 y₂ 0 i =
        localChoice Q o d 0 i * (∑ j ∈ inLinks Q i.1, (y₁ j - y₂ j)) - (y₁ i - y₂ i) := by
      simp only [flowDrift_apply, ite_self, zero_add, Finset.sum_sub_distrib]; ring
    have hG_nn : 0 ≤ localChoice Q o d 0 i := localChoice_nonneg (fun _ ↦ le_rfl) i
    have hG_le : localChoice Q o d 0 i ≤ 1 := localChoice_le_one (fun _ ↦ le_rfl) i
    have hsum : |∑ j ∈ inLinks Q i.1, (y₁ j - y₂ j)| ≤ N * ‖y₁ - y₂‖ := by
      calc |∑ j ∈ inLinks Q i.1, (y₁ j - y₂ j)|
          ≤ ∑ j ∈ inLinks Q i.1, |y₁ j - y₂ j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ inLinks Q i.1, ‖y₁ - y₂‖ :=
            Finset.sum_le_sum fun j _ ↦ abs_coord_le_norm (y₁ - y₂) j
        _ = ((inLinks Q i.1).card : ℝ) * ‖y₁ - y₂‖ := by simp [nsmul_eq_mul]
        _ ≤ N * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Finset.card_le_univ _)) (norm_nonneg _)
    calc |flowDrift Q o d 0 y₁ 0 i - flowDrift Q o d 0 y₂ 0 i|
        ≤ |localChoice Q o d 0 i * ∑ j ∈ inLinks Q i.1, (y₁ j - y₂ j)| + |y₁ i - y₂ i| := by
          rw [hdiff]; exact abs_sub _ _
      _ = localChoice Q o d 0 i * |∑ j ∈ inLinks Q i.1, (y₁ j - y₂ j)| + |y₁ i - y₂ i| := by
          rw [abs_mul, abs_of_nonneg hG_nn]
      _ ≤ 1 * (N * ‖y₁ - y₂‖) + ‖y₁ - y₂‖ :=
          add_le_add (mul_le_mul hG_le hsum (abs_nonneg _) zero_le_one)
            (abs_coord_le_norm (y₁ - y₂) i)
      _ = (N + 1) * ‖y₁ - y₂‖ := by ring
  calc ‖zeroFlowField φ o d x₁ - zeroFlowField φ o d x₂‖
      ≤ ∑ i : Link Q, |flowDrift Q o d 0 y₁ 0 i - flowDrift Q o d 0 y₂ 0 i| :=
        norm_le_sum_abs_eucl _
    _ ≤ ∑ _ : Link Q, (N + 1) * ‖y₁ - y₂‖ := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = N * ((N + 1) * ‖y₁ - y₂‖) := by simp [N, nsmul_eq_mul]
    _ ≤ N * ((N + 1) * ((K_φ : ℝ) * ‖x₁ - x₂‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_d (by positivity)) (by positivity)
    _ = C_tot * ‖x₁ - x₂‖ := by dsimp [C_tot]; ring

/-- Global forward existence of the zero-throughput (`lam = 0`, `z ≡ 0`) physical density
trajectory on `[0, ∞)` for any initial density `x₀ ≥ 0`. -/
theorem exists_zeroFlowTraj {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {x₀ : EuclideanSpace ℝ (Link Q)}
    (hx₀ : ∀ e, 0 ≤ x₀ e) :
    ∃ x : ℝ → EuclideanSpace ℝ (Link Q), IsZeroFlowTraj φ o d x₀ x := by
  let v := zeroFlowField φ o d
  have hv_lip : LocallyLipschitzOn Set.univ v := locallyLipschitzOn_zeroFlowField φ o d
  have hnn_Ico : ∀ {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Link Q)},
      ODE.IsForwardODESolIco v Set.univ x₀ T x → ∀ t ∈ Set.Ico 0 T, ∀ e, 0 ≤ x t e := by
    intro T x hx t ht e
    by_contra hneg_not
    have hxt_neg : x t e < 0 := not_le.mp hneg_not
    have ht_pos : 0 < t := by
      rcases ht.1.eq_or_lt with rfl | hpos
      · rw [hx.apply_zero] at hxt_neg; exact absurd hxt_neg (not_lt.mpr (hx₀ e))
      · exact hpos
    let f : ℝ → ℝ := fun s ↦ x s e
    have hf_cont : ContinuousOn f (Set.Icc 0 t) :=
      (EuclideanSpace.proj e).continuous.comp_continuousOn
        (hx.continuousOn.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩)
    let S : Set ℝ := Set.Icc 0 t ∩ f ⁻¹' Set.Ici 0
    have hS_closed : IsClosed S := hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have h0S : (0 : ℝ) ∈ S :=
      ⟨⟨le_rfl, ht_pos.le⟩, show 0 ≤ x 0 e by rw [hx.apply_zero]; exact hx₀ e⟩
    have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
    let tStar : ℝ := sSup S
    have htStar_mem : tStar ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
    have hftStar_nn : 0 ≤ f tStar := htStar_mem.2
    have htStar_lt : tStar < t := lt_of_le_of_ne htStar_mem.1.2 fun heq ↦ by
      rw [heq] at hftStar_nn; exact hxt_neg.not_ge hftStar_nn
    have hf_neg_Ioo : ∀ s ∈ Set.Ioo tStar t, f s < 0 := fun s hs ↦ by
      by_contra hs_nn
      exact hs.1.not_ge (le_csSup hS_bdd ⟨⟨htStar_mem.1.1.trans hs.1.le, hs.2.le⟩, not_lt.mp hs_nn⟩)
    have hf_deriv_nn : ∀ s ∈ Set.Ioo tStar t, ∃ d_s : ℝ, 0 ≤ d_s ∧ HasDerivAt f d_s s := by
      intro s hs
      have hs_Ioo : s ∈ Set.Ioo 0 T := ⟨lt_of_le_of_lt htStar_mem.1.1 hs.1, hs.2.trans ht.2⟩
      have hdf : HasDerivAt f ((v (x s)) e) s := by
        let projE : EuclideanSpace ℝ (Link Q) →L[ℝ] ℝ := EuclideanSpace.proj e
        exact ((projE.hasFDerivAt.comp s
          (hx.hasDerivAt hs_Ioo).hasFDerivAt).hasDerivAt).congr_deriv (by simp [projE])
      refine ⟨(v (x s)) e, ?_, hdf⟩
      let y_s := flowVec φ (clampNonnegZero (x s))
      have hy_nn : ∀ j, 0 ≤ y_s j := fun j ↦ by
        dsimp [y_s]; rw [flowVec_apply]; exact flowDensity_nonneg (clampNonnegZero_nonneg _ j)
      have hy_zero : y_s e = 0 := by
        dsimp [y_s]; rw [flowVec_apply, clampNonnegZero_apply, max_eq_right (hf_neg_Ioo s hs).le,
          IsFlowDensity.map_zero (φ := φ e)]
      exact flowDrift_nonneg_of_eq_zero le_rfl hy_nn (fun _ ↦ le_rfl) hy_zero
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f htStar_lt
      (hf_cont.mono (Set.Icc_subset_Icc_left htStar_mem.1.1))
      fun s hs ↦ let ⟨_, _, hd⟩ := hf_deriv_nn s hs; hd.differentiableAt.differentiableWithinAt
    obtain ⟨d_c, hd_nn, hdc⟩ := hf_deriv_nn c hc
    rw [hdc.deriv] at hslope
    have hneg_slope : (f t - f tStar) / (t - tStar) < 0 :=
      div_neg_of_neg_of_pos (by linarith [hftStar_nn, hxt_neg]) (sub_pos.mpr htStar_lt)
    linarith
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hv_lip (Set.mem_univ x₀) with
    ⟨x, hx_glob, _⟩ | ⟨T_max, _, x, _, hx_max, _, hexit⟩
  · have hnn_glob : ∀ t ≥ 0, ∀ e, 0 ≤ x t e := fun t ht e ↦
      hnn_Ico (hx_glob.restrict_Ico (by linarith : 0 < t + 1)) t ⟨ht, by linarith⟩ e
    refine ⟨x, hx_glob.apply_zero, hnn_glob, fun t ht ↦ ?_⟩
    simpa [v, zeroFlowField, clampNonnegZero_of_nonneg (hnn_glob t ht)] using
      hx_glob.hasDerivWithinAt ht
  · exfalso
    let S₀ : ℝ := ∑ e : Link Q, x₀ e
    have hx_sum_le : ∀ t ∈ Set.Ico 0 T_max, ∑ e : Link Q, x t e ≤ S₀ := by
      intro t ht
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · simp [S₀, hx_max.apply_zero]
      · let sumX : EuclideanSpace ℝ (Link Q) →L[ℝ] ℝ := ∑ e : Link Q, EuclideanSpace.proj e
        let q : ℝ → ℝ := fun s ↦ sumX (x s)
        have hq_cont : ContinuousOn q (Set.Icc 0 t) :=
          sumX.continuous.comp_continuousOn
            (hx_max.continuousOn.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩)
        have hq_deriv : ∀ s ∈ Set.Ioo 0 t, ∃ d_s : ℝ, d_s ≤ 0 ∧ HasDerivAt q d_s s := by
          intro s hs
          have hs_Ioo : s ∈ Set.Ioo 0 T_max := ⟨hs.1, hs.2.trans ht.2⟩
          have hdq : HasDerivAt q (sumX (v (x s))) s :=
            ((sumX.hasFDerivAt.comp s
              (hx_max.hasDerivAt hs_Ioo).hasFDerivAt).hasDerivAt).congr_deriv (by simp)
          have hle0 : sumX (v (x s)) ≤ 0 := by
            have hsum_eq : sumX (v (x s)) =
                ∑ j : Link Q, flowDrift Q o d 0 (flowVec φ (clampNonnegZero (x s))) 0 j := by
              simp [sumX, v, zeroFlowField]
            rw [hsum_eq]
            exact sum_flowDrift_le_lam 0
              (fun j ↦ by rw [flowVec_apply]; exact flowDensity_nonneg (clampNonnegZero_nonneg _ j))
              0
          exact ⟨sumX (v (x s)), hle0, hdq⟩
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope q ht_pos hq_cont
          fun s hs ↦ let ⟨_, _, hd⟩ := hq_deriv s hs; hd.differentiableAt.differentiableWithinAt
        obtain ⟨_, hd_np, hdc⟩ := hq_deriv c hc
        rw [hdc.deriv, sub_zero, eq_div_iff ht_pos.ne'] at hslope
        have hq0 : q 0 = S₀ := by simp [q, sumX, S₀, hx_max.apply_zero]
        have hqt : q t = ∑ e : Link Q, x t e := by simp [q, sumX]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hd_np ht_pos.le]
    have hx_mem : ∀ t ∈ Set.Ico 0 T_max, x t ∈ Metric.closedBall 0 S₀ := fun t ht ↦ by
      rw [mem_closedBall_zero_iff]
      calc ‖x t‖ ≤ ∑ e : Link Q, |x t e| := norm_le_sum_abs_eucl (x t)
        _ = ∑ e : Link Q, x t e :=
            Finset.sum_congr rfl fun e _ ↦ abs_of_nonneg (hnn_Ico hx_max t ht e)
        _ ≤ S₀ := hx_sum_le t ht
    obtain ⟨t₀, ht₀, hout⟩ :=
      hexit (Metric.closedBall 0 S₀) (isCompact_closedBall 0 S₀) (Set.subset_univ _)
    exact hout t₀ ⟨le_rfl, ht₀.2⟩ (hx_mem t₀ ht₀)

/-- Uniqueness of global zero-throughput trajectories on `[0, ∞)` sharing initial density `x₀`. -/
theorem zeroFlowTraj_eqOn_Ici {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V}
    {φ : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)] {x₀ : EuclideanSpace ℝ (Link Q)}
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Link Q)}
    (h₁ : IsZeroFlowTraj φ o d x₀ x₁) (h₂ : IsZeroFlowTraj φ o d x₀ x₂) :
    EqOn x₁ x₂ (Set.Ici 0) := by
  have hv_lip : LocallyLipschitzOn Set.univ (zeroFlowField φ o d) :=
    locallyLipschitzOn_zeroFlowField φ o d
  have to_sol : ∀ {x : ℝ → EuclideanSpace ℝ (Link Q)}, IsZeroFlowTraj φ o d x₀ x →
      ODE.IsGlobalForwardODESol (zeroFlowField φ o d) Set.univ x₀ x := fun h ↦
    ⟨h.x_zero, fun _ _ ↦ trivial, fun t ht ↦ by
      simpa [zeroFlowField, clampNonnegZero_of_nonneg (h.x_nonneg ht)] using h.hasDerivWithinAt ht⟩
  exact ODE.eqOn_Ici_of_locallyLipschitzOn hv_lip (to_sol h₁) (to_sol h₂)

/-- Zero throughput lies strictly below `minCutCapacity Q (netCap φ) o d`. -/
theorem ofReal_zero_lt_minCutCapacity {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] (o d : V)
    [IsTrafficNetwork Q o d] :
    ENNReal.ofReal 0 < minCutCapacity Q (netCap φ) o d := by
  classical
  refine (nonempty_feasiblePathPrefs_iff_lt_minCutCapacity le_rfl (netCap_pos φ)).mp ?_
  refine ⟨0, (mem_feasiblePathPrefs_iff Q (netCap φ) o d 0 0).mpr
    ⟨(mem_pathSimplex_iff Q o d 0 0).mpr ⟨fun _ ↦ le_rfl, by simp⟩, ?_⟩⟩
  simpa using zero_mem_feasibleFlows (netCap_pos φ)

/-- At zero throughput `lam = 0`, the unique social optimum flow is `0`. -/
@[simp]
theorem socialOptimum_zero_lam {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] (o d : V)
    [IsTrafficNetwork Q o d] :
    socialOptimum Q φ o d 0 = 0 := by
  classical
  refine (socialOptimum_eq_iff φ le_rfl (ofReal_zero_lt_minCutCapacity φ o d) 0).mpr
    ⟨zero_mem_feasibleFlows (netCap_pos φ), ?_, fun y hy ↦ ?_⟩
  · simp [isEqFlow_iff]
  · change totalLatencyReal φ 0 ≤ totalLatencyReal φ y
    rw [totalLatencyReal_zero]
    exact totalLatencyReal_nonneg φ hy.1

/-- **Zero-throughput (`lam = 0`) global exponential convergence**: for any initial density
`x₀ ≥ 0`, there exists a `[0, ∞)`-unique global trajectory `x` satisfying `IsZeroFlowTraj`
whose link flows `flowVec φ (x t)` decay exponentially (`≤ M * exp (-α * t)`) to
`0 = wardropEq Q φ ωLink o d 0 = socialOptimum Q φ o d 0`. -/
theorem theorem_main_zero_lam {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (φ ωLink : Link Q → ℝ → ℝ)
    [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d]
    (x₀ : EuclideanSpace ℝ (Link Q)) (hx₀ : ∀ e, 0 ≤ x₀ e) :
    wardropEq Q φ ωLink o d 0 = 0 ∧ socialOptimum Q φ o d 0 = 0 ∧
      ∃ x : ℝ → EuclideanSpace ℝ (Link Q), IsZeroFlowTraj φ o d x₀ x ∧
        (∀ x', IsZeroFlowTraj φ o d x₀ x' → EqOn x' x (Set.Ici 0)) ∧
        ∃ α > 0, ∃ M ≥ 0, (∀ t ≥ 0, ‖flowVec φ (x t)‖ ≤ M * Real.exp (-α * t)) ∧
          Filter.Tendsto (fun t ↦ flowVec φ (x t)) Filter.atTop (𝓝 0) := by
  refine ⟨wardropEq_zero_lam φ ωLink o d, socialOptimum_zero_lam φ o d, ?_⟩
  obtain ⟨x, hx⟩ := exists_zeroFlowTraj (o := o) (d := d) φ hx₀
  refine ⟨x, hx, fun x' hx' ↦ zeroFlowTraj_eqOn_Ici hx' hx, ?_⟩
  let S₀ : ℝ := ∑ e : Link Q, x₀ e
  have hS₀_nn : 0 ≤ S₀ := Finset.sum_nonneg fun e _ ↦ hx₀ e
  have hx_sum_le : ∀ t ≥ 0, ∑ e : Link Q, x t e ≤ S₀ := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [S₀, hx.x_zero]
    · let sumX : EuclideanSpace ℝ (Link Q) →L[ℝ] ℝ := ∑ e : Link Q, EuclideanSpace.proj e
      let q : ℝ → ℝ := fun s ↦ sumX (x s)
      have hq_cont : ContinuousOn q (Set.Icc 0 t) :=
        sumX.continuous.comp_continuousOn (hx.continuousOn.mono fun _ hs ↦ hs.1)
      have hq_deriv : ∀ s ∈ Set.Ioo 0 t, ∃ d_s : ℝ, d_s ≤ 0 ∧ HasDerivAt q d_s s := fun s hs ↦ by
        have hdq : HasDerivAt q (sumX (flowDrift Q o d 0 (flowVec φ (x s)) 0)) s :=
          ((sumX.hasFDerivAt.comp s (hx.hasDerivAt hs.1).hasFDerivAt).hasDerivAt).congr_deriv
            (by simp)
        have hle0 : sumX (flowDrift Q o d 0 (flowVec φ (x s)) 0) ≤ 0 := by
          have hval : sumX (flowDrift Q o d 0 (flowVec φ (x s)) 0) =
              ∑ j : Link Q, flowDrift Q o d 0 (flowVec φ (x s)) 0 j := by simp [sumX]
          rw [hval]; exact sum_flowDrift_le_lam 0
            (fun j ↦ by rw [flowVec_apply]; exact flowDensity_nonneg (hx.x_nonneg hs.1.le j)) 0
        exact ⟨sumX (flowDrift Q o d 0 (flowVec φ (x s)) 0), hle0, hdq⟩
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope q ht_pos hq_cont
        fun s hs ↦ let ⟨_, _, hd⟩ := hq_deriv s hs; hd.differentiableAt.differentiableWithinAt
      obtain ⟨_, hd_np, hdc⟩ := hq_deriv c hc
      rw [hdc.deriv, sub_zero, eq_div_iff ht_pos.ne'] at hslope
      have hq0 : q 0 = S₀ := by simp [q, sumX, S₀, hx.x_zero]
      have hqt : q t = ∑ e : Link Q, x t e := by simp [q, sumX]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hd_np ht_pos.le]
  have hx_le : ∀ t ≥ 0, ∀ e : Link Q, x t e ≤ S₀ := fun t ht e ↦
    (Finset.single_le_sum (fun j _ ↦ hx.x_nonneg ht j) (Finset.mem_univ e)).trans
      (hx_sum_le t ht)
  have hE_ne : (Finset.univ : Finset (Link Q)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (IsTrafficNetwork.nonempty_link (o := o) (d := d))
  let κ : ℝ := Finset.univ.inf' hE_ne fun e ↦ derivWithin (φ e) (Set.Ici 0) S₀
  have hκ_pos : 0 < κ := (Finset.lt_inf'_iff hE_ne).mpr fun e _ ↦
    derivWithin_pos_of_isFlowDensity hS₀_nn
  have hφ_low : ∀ (e : Link Q) {u : ℝ}, 0 ≤ u → u ≤ S₀ → κ * u ≤ φ e u := by
    intro e u hu0 huS
    rcases hu0.eq_or_lt with rfl | hu_pos
    · rw [mul_zero, IsFlowDensity.map_zero (φ := φ e)]
    · have hcont : ContinuousOn (φ e) (Set.Icc 0 u) :=
        (IsFlowDensity.contDiffOn (φ := φ e)).continuousOn.mono fun _ hs ↦ hs.1
      have hdiff : DifferentiableOn ℝ (φ e) (Set.Ioo 0 u) := fun c hc ↦
        ((hasDerivWithinAt_of_isFlowDensity hc.1.le).hasDerivAt
          (Ici_mem_nhds hc.1)).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (φ e) hu_pos hcont hdiff
      have hdc : deriv (φ e) c = derivWithin (φ e) (Set.Ici 0) c :=
        (derivWithin_of_mem_nhds (Ici_mem_nhds hc.1)).symm
      have hanti : derivWithin (φ e) (Set.Ici 0) S₀ ≤ derivWithin (φ e) (Set.Ici 0) c :=
        (strictAntiOn_derivWithin_of_isFlowDensity (φ := φ e)).antitoneOn hc.1.le hS₀_nn
          (hc.2.le.trans huS)
      have hle_slope : κ ≤ φ e u / u := by
        have hslope' : deriv (φ e) c = φ e u / u := by
          simpa [IsFlowDensity.map_zero (φ := φ e)] using hslope
        rw [← hslope', hdc]
        exact (Finset.inf'_le (fun j ↦ derivWithin (φ j) (Set.Ici 0) S₀)
          (Finset.mem_univ e)).trans hanti
      have hmul := (le_div_iff₀ hu_pos).mp hle_slope
      linarith
  have h0_sim : (0 : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) ∈ pathSimplex Q o d 0 :=
    (mem_pathSimplex_iff Q o d 0 0).mpr ⟨fun _ ↦ le_rfl, by simp⟩
  let w : Link Q → ℝ := cyclicLyapWeight Q o d 0
  obtain ⟨hw_bnd, hw_margin⟩ := cyclicLyapWeight_spec h0_sim
  obtain ⟨e₀⟩ := IsTrafficNetwork.nonempty_link (Q := Q) (o := o) (d := d)
  have hC_pos : 0 < cyclicLyapBound Q :=
    (zero_lt_one.trans_le (hw_bnd e₀).1).trans_le (hw_bnd e₀).2
  let α : ℝ := κ / cyclicLyapBound Q
  have hα_pos : 0 < α := div_pos hκ_pos hC_pos
  let wSum : EuclideanSpace ℝ (Link Q) →L[ℝ] ℝ := ∑ e : Link Q, w e • EuclideanSpace.proj e
  let L : ℝ → ℝ := fun s ↦ Real.exp (α * s) * wSum (x s)
  have hwSum_apply : ∀ z : EuclideanSpace ℝ (Link Q), wSum z = ∑ e : Link Q, w e * z e := fun z ↦ by
    simp [wSum]
  have hLyap_decay : ∀ t ≥ 0, L t ≤ L 0 := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_pos
    · exact le_rfl
    · have hL_cont : ContinuousOn L (Set.Icc 0 t) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (wSum.continuous.comp_continuousOn (hx.continuousOn.mono fun _ hs ↦ hs.1))
      have hL_deriv : ∀ s ∈ Set.Ioo 0 t, ∃ d_s : ℝ, d_s ≤ 0 ∧ HasDerivAt L d_s s := fun s hs ↦ by
        have hs0 : 0 ≤ s := hs.1.le
        have hd_w : HasDerivAt (fun r ↦ wSum (x r))
            (∑ i : Link Q, w i * flowDrift Q o d 0 (flowVec φ (x s)) 0 i) s := by
          have hd : HasDerivAt (fun r ↦ wSum (x r))
              (wSum (flowDrift Q o d 0 (flowVec φ (x s)) 0)) s :=
            ((wSum.hasFDerivAt.comp s
              (hx.hasDerivAt hs.1).hasFDerivAt).hasDerivAt).congr_deriv (by simp)
          simpa [hwSum_apply] using hd
        have hd_exp : HasDerivAt (fun r : ℝ ↦ Real.exp (α * r)) (α * Real.exp (α * s)) s := by
          simpa only [mul_one, mul_comm (Real.exp _)] using ((hasDerivAt_id' s).const_mul α).exp
        have hdL : HasDerivAt L (Real.exp (α * s) *
            (α * wSum (x s) + ∑ i : Link Q, w i * flowDrift Q o d 0 (flowVec φ (x s)) 0 i)) s :=
          (hd_exp.mul hd_w).congr_deriv (by ring)
        have hswap : (∑ i : Link Q, w i * localChoice Q o d 0 i *
              ∑ j ∈ inLinks Q i.1, φ j (x s j)) =
            ∑ j : Link Q, φ j (x s j) *
              ∑ i ∈ outLinks Q j.2.1, localChoice Q o d 0 i * w i := by
          simp_rw [inLinks_def, outLinks_def, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with h1 h2 h3
          · ring
          · exact (h2 h1.symm).elim
          · exact (h1 h3.symm).elim
          · rfl
        have hdrift_eq : (∑ i : Link Q, w i * flowDrift Q o d 0 (flowVec φ (x s)) 0 i) =
            - ∑ j : Link Q, φ j (x s j) *
              (w j - ∑ i ∈ outLinks Q j.2.1, localChoice Q o d 0 i * w i) := by
          have h1 : (∑ i : Link Q, w i * flowDrift Q o d 0 (flowVec φ (x s)) 0 i) =
              (∑ i : Link Q, w i * localChoice Q o d 0 i * ∑ j ∈ inLinks Q i.1, φ j (x s j)) -
                ∑ j : Link Q, φ j (x s j) * w j := by
            simp only [flowDrift_apply, flowVec_apply, ite_self, zero_add, mul_sub,
              Finset.sum_sub_distrib]
            congr 1
            · exact Finset.sum_congr rfl fun _ _ ↦ by ring
            · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          rw [h1, hswap, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hdrift_le : (∑ i : Link Q, w i * flowDrift Q o d 0 (flowVec φ (x s)) 0 i) ≤
            - (α * wSum (x s)) := by
          rw [hdrift_eq, hwSum_apply]
          have hstep1 : - ∑ j : Link Q, φ j (x s j) *
                (w j - ∑ i ∈ outLinks Q j.2.1, localChoice Q o d 0 i * w i) ≤
              - ∑ j : Link Q, φ j (x s j) := by
            rw [neg_le_neg_iff]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw_margin j)
              (flowDensity_nonneg (hx.x_nonneg hs0 j))
          have hstep2 : ∑ j : Link Q, α * (w j * x s j) ≤ ∑ j : Link Q, φ j (x s j) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            calc α * (w j * x s j)
                = (α * w j) * x s j := by ring
              _ ≤ (α * cyclicLyapBound Q) * x s j := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hw_bnd j).2 hα_pos.le) (hx.x_nonneg hs0 j)
              _ = κ * x s j := by dsimp [α]; rw [div_mul_cancel₀ _ hC_pos.ne']
              _ ≤ φ j (x s j) := hφ_low j (hx.x_nonneg hs0 j) (hx_le s hs0 j)
          rw [← Finset.mul_sum] at hstep2
          linarith
        exact ⟨_, mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith), hdL⟩
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope L ht_pos hL_cont
        fun s hs ↦ let ⟨_, _, hd⟩ := hL_deriv s hs; hd.differentiableAt.differentiableWithinAt
      obtain ⟨_, hd_np, hdc⟩ := hL_deriv c hc
      rw [hdc.deriv, sub_zero, eq_div_iff ht_pos.ne'] at hslope
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hd_np ht_pos.le]
  let M : ℝ := maxZeroSlope φ o d * ∑ e : Link Q, w e * x₀ e
  have hM_nn : 0 ≤ M := mul_nonneg (maxZeroSlope_pos φ o d).le
    (Finset.sum_nonneg fun e _ ↦ mul_nonneg (zero_le_one.trans (hw_bnd e).1) (hx₀ e))
  have hdecay : ∀ t ≥ 0, ‖flowVec φ (x t)‖ ≤ M * Real.exp (-α * t) := fun t ht ↦ by
    have hsum_x : ∑ e : Link Q, x t e ≤ Real.exp (-α * t) * ∑ e : Link Q, w e * x₀ e := by
      have h1 : ∑ e : Link Q, x t e ≤ wSum (x t) := by
        rw [hwSum_apply]
        exact Finset.sum_le_sum fun e _ ↦ by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw_bnd e).1 (hx.x_nonneg ht e)
      have hLt := hLyap_decay t ht
      dsimp only [L] at hLt
      rw [mul_zero, Real.exp_zero, one_mul, hx.x_zero] at hLt
      have hmul := mul_le_mul_of_nonneg_left hLt (Real.exp_pos (-α * t)).le
      have hexp_cancel : Real.exp (-α * t) * (Real.exp (α * t) * wSum (x t)) = wSum (x t) := by
        rw [← mul_assoc, ← Real.exp_add, show -α * t + α * t = 0 by ring, Real.exp_zero, one_mul]
      rw [hexp_cancel, hwSum_apply x₀] at hmul
      exact h1.trans hmul
    calc ‖flowVec φ (x t)‖
        ≤ ∑ e : Link Q, |flowVec φ (x t) e| := norm_le_sum_abs_eucl _
      _ = ∑ e : Link Q, φ e (x t e) := Finset.sum_congr rfl fun e _ ↦ by
          rw [flowVec_apply, abs_of_nonneg (flowDensity_nonneg (hx.x_nonneg ht e))]
      _ ≤ ∑ e : Link Q, maxZeroSlope φ o d * x t e := Finset.sum_le_sum fun e _ ↦ by
          have h := abs_flow_sub_le_maxZeroSlope (φ := φ) o d (hx.x_nonneg ht e) le_rfl e
          rwa [IsFlowDensity.map_zero (φ := φ e), sub_zero, sub_zero,
            abs_of_nonneg (flowDensity_nonneg (hx.x_nonneg ht e)),
            abs_of_nonneg (hx.x_nonneg ht e)] at h
      _ = maxZeroSlope φ o d * ∑ e : Link Q, x t e := (Finset.mul_sum _ _ _).symm
      _ ≤ M * Real.exp (-α * t) := by
          dsimp [M]; linarith [mul_le_mul_of_nonneg_left hsum_x (maxZeroSlope_pos φ o d).le]
  refine ⟨α, hα_pos, M, hM_nn, hdecay, ?_⟩
  have hexp_tend : Filter.Tendsto (fun t : ℝ ↦ M * Real.exp (-α * t)) Filter.atTop (𝓝 0) := by
    have hbot := (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα_pos)
      Filter.tendsto_id)
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hbot)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tend
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hdecay t ht)

end ZeroThroughput

/-! ### 2. Main Global Stabilization Theorem (Theorem 1) -/

section TheoremMain

variable {V : Type*}

/-- **Theorem 1 (label: `theorem:main`, general admissible perturbation form)**: for `0 < lam`
strictly below `minCutCapacity`, locally Lipschitz `ωLink` with nonnegative tolls and strictly
increasing perceived link cost, and any vanishing admissible perturbation family `hFam` exhausting
`feasiblePathPrefs`, every `(β, η, x₀, z₀)` admits a `[0, ∞)`-unique closed-loop trajectory `(x, z)`
tracking `perturbedEqFlow φ ωLink (hFam β hβ)` within `δbar η → 0` (`η → 0`), while the
perturbed equilibria converge to `wardropEq Q φ ωLink o d lam` as `β → ∞`. -/
theorem theorem_main_admissible {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    (φ ωLink : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 < lam)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d)
    (hLip : IsLocallyLipschitzLink φ ωLink)
    (hnonneg : ∀ e, ∀ s ∈ subCapacity (linkCapacity (φ e)), 0 ≤ ωLink e s)
    (hstrict : ∀ e, StrictMonoOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (hFam : ∀ β : ℝ, 0 < β → AdmissiblePerturbation Q (netCap φ) o d lam)
    (hvanish : Filter.Tendsto (fun β : ℝ ↦ if hβ : 0 < β then
        sSup (insert 0 ((fun z ↦ |(hFam β hβ).toFun z|) '' (hFam β hβ).dom)) else 0)
      Filter.atTop (𝓝 0))
    (hexhaust : ∀ z ∈ feasiblePathPrefs Q (netCap φ) o d lam,
      ∃ z_approx : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d),
        (∀ β (hβ : 0 < β), z_approx β ∈ (hFam β hβ).dom) ∧
          Filter.Tendsto z_approx Filter.atTop (𝓝 z)) :
    (∀ (β : ℝ) (hβ : 0 < β), ∃ δbar : ℝ → ℝ, (∀ r, 0 ≤ δbar r) ∧ Monotone δbar ∧
        Filter.Tendsto δbar (𝓝 0) (𝓝 0) ∧
        ∀ {η : ℝ}, 0 < η →
        ∀ {x₀ : EuclideanSpace ℝ (Link Q)} (_ : ∀ e, 0 ≤ x₀ e)
          {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
          (_ : z₀ ∈ openPathPrefs Q (netCap φ) o d lam),
          ∃ (x : ℝ → EuclideanSpace ℝ (Link Q))
            (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
            IsClosedLoopTraj φ ωLink (hFam β hβ) η x₀ z₀ x z ∧
              (∀ x' z', IsClosedLoopTraj φ ωLink (hFam β hβ) η x₀ z₀ x' z' →
                EqOn x' x (Set.Ici 0) ∧ EqOn z' z (Set.Ici 0)) ∧
              Filter.limsup (fun t ↦ ‖flowVec φ (x t) -
                perturbedEqFlow φ ωLink (hFam β hβ)‖) Filter.atTop ≤ δbar η) ∧
      Filter.Tendsto
        (fun β : ℝ ↦ if hβ : 0 < β then perturbedEqFlow φ ωLink (hFam β hβ) else 0)
        Filter.atTop (𝓝 (wardropEq Q φ ωLink o d lam)) := by
  refine ⟨fun β hβ ↦ ?_, tendsto_perturbedEqFlow_wardropEq_of_family hlam hlt
    hLip.continuousOn hnonneg hstrict hFam hvanish hexhaust⟩
  obtain ⟨δbar, hδ_nn, hδ_mono, hδ_tend, hlimsup⟩ :=
    limsup_norm_flowVec_sub_perturbedEqFlow_le φ ωLink hlam.le (hFam β hβ) hLip
      fun e ↦ (hstrict e).monotoneOn
  refine ⟨δbar, hδ_nn, hδ_mono, hδ_tend, fun {η} hη {x₀} hx₀ {z₀} hz₀ ↦ ?_⟩
  obtain ⟨x, z, htraj⟩ := exists_closedLoopTraj hlam.le hη (hFam β hβ) hLip hx₀ hz₀
  exact ⟨x, z, htraj, fun x' z' h' ↦ closedLoopTraj_eqOn_Ici hLip h' htraj,
    hlimsup hη x₀ z₀ x z htraj⟩

/-- **Theorem 1 (label: `theorem:main`, slack-entropy barrier form for
`0 < lam < minCutCapacity`)**: across the entire positive sub-min-cut throughput regime (including
when `min_e C_e ≤ lam`), `barrierEntropyPerturbation` furnishes globally well-posed closed-loop
trajectories converging within `δbar η → 0` of `perturbedEqFlowBarrier φ ωLink o d lam β`, and
`perturbedEqFlowBarrier → wardropEq` as `β → ∞`. -/
theorem theorem_main_barrier_of_pos {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    (φ ωLink : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 < lam)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d)
    (hLip : IsLocallyLipschitzLink φ ωLink)
    (hnonneg : ∀ e, ∀ s ∈ subCapacity (linkCapacity (φ e)), 0 ≤ ωLink e s)
    (hstrict : ∀ e, StrictMonoOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e)))) :
    (∀ (β : ℝ) (hβ : 0 < β), ∃ δbar : ℝ → ℝ, (∀ r, 0 ≤ δbar r) ∧ Monotone δbar ∧
        Filter.Tendsto δbar (𝓝 0) (𝓝 0) ∧
        ∀ {η : ℝ}, 0 < η →
        ∀ {x₀ : EuclideanSpace ℝ (Link Q)} (_ : ∀ e, 0 ≤ x₀ e)
          {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
          (_ : z₀ ∈ openPathPrefs Q (netCap φ) o d lam),
          ∃ (x : ℝ → EuclideanSpace ℝ (Link Q))
            (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
            IsClosedLoopTraj φ ωLink
                (barrierEntropyPerturbation hlam (netCap_pos φ) hlt hβ) η x₀ z₀ x z ∧
              (∀ x' z', IsClosedLoopTraj φ ωLink
                  (barrierEntropyPerturbation hlam (netCap_pos φ) hlt hβ) η x₀ z₀ x' z' →
                EqOn x' x (Set.Ici 0) ∧ EqOn z' z (Set.Ici 0)) ∧
              Filter.limsup (fun t ↦ ‖flowVec φ (x t) -
                perturbedEqFlowBarrier φ ωLink o d lam β‖) Filter.atTop ≤ δbar η) ∧
      Filter.Tendsto (perturbedEqFlowBarrier φ ωLink o d lam) Filter.atTop
        (𝓝 (wardropEq Q φ ωLink o d lam)) := by
  refine ⟨fun β hβ ↦ ?_, tendsto_perturbedEqFlowBarrier_wardropEq hlam.le hlt hLip.continuousOn
    hnonneg hstrict⟩
  let h := barrierEntropyPerturbation hlam (netCap_pos φ) hlt hβ
  obtain ⟨δbar, hδ_nn, hδ_mono, hδ_tend, hlimsup⟩ :=
    limsup_norm_flowVec_sub_perturbedEqFlow_le φ ωLink hlam.le h hLip
      fun e ↦ (hstrict e).monotoneOn
  refine ⟨δbar, hδ_nn, hδ_mono, hδ_tend, fun {η} hη {x₀} hx₀ {z₀} hz₀ ↦ ?_⟩
  obtain ⟨x, z, htraj⟩ := exists_closedLoopTraj hlam.le hη h hLip hx₀ hz₀
  refine ⟨x, z, htraj, fun x' z' h' ↦ closedLoopTraj_eqOn_Ici hLip h' htraj, ?_⟩
  simpa [h, perturbedEqFlowBarrier_of_pos hlam hlt hβ] using hlimsup hη x₀ z₀ x z htraj

/-- **Theorem 1 (label: `theorem:main`, label: `limiteperturbazioni`, complete
`0 ≤ lam < minCutCapacity` slack-entropy barrier form)**: combines zero-throughput exponential
stabilization (`lam = 0`) and positive-throughput singular-perturbation stabilization
(`0 < lam < minCutCapacity`) with uniform zero-noise convergence
`perturbedEqFlowBarrier → wardropEq` as `β → ∞`. -/
theorem theorem_main_barrier {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    (φ ωLink : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 ≤ lam)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d)
    (hLip : IsLocallyLipschitzLink φ ωLink)
    (hnonneg : ∀ e, ∀ s ∈ subCapacity (linkCapacity (φ e)), 0 ≤ ωLink e s)
    (hstrict : ∀ e, StrictMonoOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e)))) :
    Filter.Tendsto (perturbedEqFlowBarrier φ ωLink o d lam) Filter.atTop
        (𝓝 (wardropEq Q φ ωLink o d lam)) ∧
      (∀ (hlam_pos : 0 < lam) (β : ℝ) (hβ : 0 < β), ∃ δbar : ℝ → ℝ,
        (∀ r, 0 ≤ δbar r) ∧ Monotone δbar ∧ Filter.Tendsto δbar (𝓝 0) (𝓝 0) ∧
        ∀ {η : ℝ}, 0 < η →
        ∀ {x₀ : EuclideanSpace ℝ (Link Q)} (_ : ∀ e, 0 ≤ x₀ e)
          {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
          (_ : z₀ ∈ openPathPrefs Q (netCap φ) o d lam),
          ∃ (x : ℝ → EuclideanSpace ℝ (Link Q))
            (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
            IsClosedLoopTraj φ ωLink
                (barrierEntropyPerturbation hlam_pos (netCap_pos φ) hlt hβ) η x₀ z₀ x z ∧
              (∀ x' z', IsClosedLoopTraj φ ωLink
                  (barrierEntropyPerturbation hlam_pos (netCap_pos φ) hlt hβ) η x₀ z₀ x' z' →
                EqOn x' x (Set.Ici 0) ∧ EqOn z' z (Set.Ici 0)) ∧
              Filter.limsup (fun t ↦ ‖flowVec φ (x t) -
                perturbedEqFlowBarrier φ ωLink o d lam β‖) Filter.atTop ≤ δbar η) ∧
      (lam = 0 → ∀ x₀ : EuclideanSpace ℝ (Link Q), (∀ e, 0 ≤ x₀ e) →
        wardropEq Q φ ωLink o d 0 = 0 ∧
          ∃ x : ℝ → EuclideanSpace ℝ (Link Q), IsZeroFlowTraj φ o d x₀ x ∧
            (∀ x', IsZeroFlowTraj φ o d x₀ x' → EqOn x' x (Set.Ici 0)) ∧
            ∃ α > 0, ∃ M ≥ 0, (∀ t ≥ 0, ‖flowVec φ (x t)‖ ≤ M * Real.exp (-α * t)) ∧
              Filter.Tendsto (fun t ↦ flowVec φ (x t)) Filter.atTop (𝓝 0)) := by
  refine ⟨tendsto_perturbedEqFlowBarrier_wardropEq hlam hlt hLip.continuousOn hnonneg hstrict,
    fun hlam_pos ↦ (theorem_main_barrier_of_pos φ ωLink hlam_pos hlt hLip hnonneg hstrict).1,
    fun _ x₀ hx₀ ↦ ?_⟩
  obtain ⟨hW0, _, hrest⟩ := theorem_main_zero_lam φ ωLink (o := o) (d := d) x₀ hx₀
  exact ⟨hW0, hrest⟩

/-- **Theorem 1 (label: `theorem:main`, explicit logit best-response form for `0 < lam`,
`∀ e, ENNReal.ofReal lam < netCap φ e`)**: when throughput lies strictly below every link's
capacity, the closed-loop `z`-dynamics uses the explicit softmax `logitBR Q o d lam β` on
`openPathPrefs` and globally stabilizes around `perturbedEqFlowNegEntropy φ ωLink o d lam β →
wardropEq`. -/
theorem theorem_main_logit_of_pos {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    (φ ωLink : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 < lam)
    (hC : ∀ e, ENNReal.ofReal lam < netCap φ e) (hLip : IsLocallyLipschitzLink φ ωLink)
    (hnonneg : ∀ e, ∀ s ∈ subCapacity (linkCapacity (φ e)), 0 ≤ ωLink e s)
    (hstrict : ∀ e, StrictMonoOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e)))) :
    (∀ (β : ℝ) (hβ : 0 < β), ∃ δbar : ℝ → ℝ, (∀ r, 0 ≤ δbar r) ∧ Monotone δbar ∧
        Filter.Tendsto δbar (𝓝 0) (𝓝 0) ∧
        ∀ {η : ℝ}, 0 < η →
        ∀ {x₀ : EuclideanSpace ℝ (Link Q)} (_ : ∀ e, 0 ≤ x₀ e)
          {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
          (_ : z₀ ∈ openPathPrefs Q (netCap φ) o d lam),
          ∃ (x : ℝ → EuclideanSpace ℝ (Link Q))
            (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
            IsClosedLoopTraj φ ωLink (negEntropyPerturbation o d hlam hβ hC) η x₀ z₀ x z ∧
              (∀ t ≥ 0, HasDerivWithinAt z (η • (logitBR Q o d lam β
                (latencyVec φ (flowVec φ (x t)))
                (decentralizedPolicy ωLink (flowVec φ (x t))) - z t)) (Set.Ici 0) t) ∧
              (∀ x' z', IsClosedLoopTraj φ ωLink (negEntropyPerturbation o d hlam hβ hC)
                  η x₀ z₀ x' z' →
                EqOn x' x (Set.Ici 0) ∧ EqOn z' z (Set.Ici 0)) ∧
              Filter.limsup (fun t ↦ ‖flowVec φ (x t) -
                perturbedEqFlowNegEntropy φ ωLink o d lam β‖) Filter.atTop ≤ δbar η) ∧
      Filter.Tendsto (perturbedEqFlowNegEntropy φ ωLink o d lam) Filter.atTop
        (𝓝 (wardropEq Q φ ωLink o d lam)) := by
  refine ⟨fun β hβ ↦ ?_, tendsto_perturbedEqFlowNegEntropy_wardropEq hlam.le hC hLip.continuousOn
    hnonneg hstrict⟩
  let h := negEntropyPerturbation o d hlam hβ hC
  obtain ⟨δbar, hδ_nn, hδ_mono, hδ_tend, hlimsup⟩ :=
    limsup_norm_flowVec_sub_perturbedEqFlow_le φ ωLink hlam.le h hLip
      fun e ↦ (hstrict e).monotoneOn
  refine ⟨δbar, hδ_nn, hδ_mono, hδ_tend, fun {η} hη {x₀} hx₀ {z₀} hz₀ ↦ ?_⟩
  obtain ⟨x, z, htraj⟩ := exists_closedLoopTraj hlam.le hη h hLip hx₀ hz₀
  refine ⟨x, z, htraj, fun t ht ↦ ?_, fun x' z' h' ↦ closedLoopTraj_eqOn_Ici hLip h' htraj, ?_⟩
  · simpa [h, perturbedBR_negEntropyPerturbation o d hlam hβ hC] using htraj.hasDerivWithinAt_z ht
  · simpa [h, perturbedEqFlowNegEntropy_of_pos hlam hβ hC] using hlimsup hη x₀ z₀ x z htraj

/-- **Theorem 1 (label: `theorem:main`, complete `0 ≤ lam`, `∀ e, ENNReal.ofReal lam < netCap φ e`
explicit logit best-response form)**. -/
theorem theorem_main_logit {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    (φ ωLink : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 ≤ lam)
    (hC : ∀ e, ENNReal.ofReal lam < netCap φ e) (hLip : IsLocallyLipschitzLink φ ωLink)
    (hnonneg : ∀ e, ∀ s ∈ subCapacity (linkCapacity (φ e)), 0 ≤ ωLink e s)
    (hstrict : ∀ e, StrictMonoOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e)))) :
    Filter.Tendsto (perturbedEqFlowNegEntropy φ ωLink o d lam) Filter.atTop
        (𝓝 (wardropEq Q φ ωLink o d lam)) ∧
      (∀ (hlam_pos : 0 < lam) (β : ℝ) (hβ : 0 < β), ∃ δbar : ℝ → ℝ,
        (∀ r, 0 ≤ δbar r) ∧ Monotone δbar ∧ Filter.Tendsto δbar (𝓝 0) (𝓝 0) ∧
        ∀ {η : ℝ}, 0 < η →
        ∀ {x₀ : EuclideanSpace ℝ (Link Q)} (_ : ∀ e, 0 ≤ x₀ e)
          {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
          (_ : z₀ ∈ openPathPrefs Q (netCap φ) o d lam),
          ∃ (x : ℝ → EuclideanSpace ℝ (Link Q))
            (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
            IsClosedLoopTraj φ ωLink (negEntropyPerturbation o d hlam_pos hβ hC) η x₀ z₀ x z ∧
              (∀ t ≥ 0, HasDerivWithinAt z (η • (logitBR Q o d lam β
                (latencyVec φ (flowVec φ (x t)))
                (decentralizedPolicy ωLink (flowVec φ (x t))) - z t)) (Set.Ici 0) t) ∧
              (∀ x' z', IsClosedLoopTraj φ ωLink (negEntropyPerturbation o d hlam_pos hβ hC)
                  η x₀ z₀ x' z' →
                EqOn x' x (Set.Ici 0) ∧ EqOn z' z (Set.Ici 0)) ∧
              Filter.limsup (fun t ↦ ‖flowVec φ (x t) -
                perturbedEqFlowNegEntropy φ ωLink o d lam β‖) Filter.atTop ≤ δbar η) ∧
      (lam = 0 → ∀ x₀ : EuclideanSpace ℝ (Link Q), (∀ e, 0 ≤ x₀ e) →
        wardropEq Q φ ωLink o d 0 = 0 ∧
          ∃ x : ℝ → EuclideanSpace ℝ (Link Q), IsZeroFlowTraj φ o d x₀ x ∧
            (∀ x', IsZeroFlowTraj φ o d x₀ x' → EqOn x' x (Set.Ici 0)) ∧
            ∃ α > 0, ∃ M ≥ 0, (∀ t ≥ 0, ‖flowVec φ (x t)‖ ≤ M * Real.exp (-α * t)) ∧
              Filter.Tendsto (fun t ↦ flowVec φ (x t)) Filter.atTop (𝓝 0)) := by
  refine ⟨tendsto_perturbedEqFlowNegEntropy_wardropEq hlam hC hLip.continuousOn hnonneg hstrict,
    fun hlam_pos ↦ (theorem_main_logit_of_pos φ ωLink hlam_pos hC hLip hnonneg hstrict).1,
    fun _ x₀ hx₀ ↦ ?_⟩
  obtain ⟨hW0, _, hrest⟩ := theorem_main_zero_lam φ ωLink (o := o) (d := d) x₀ hx₀
  exact ⟨hW0, hrest⟩

/-- Extracting linkwise toll functions `ωLink` from a Lipschitz monotone decentralized pricing
policy `ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)` on `feasibleFlows (netCap φ)`.
-/
theorem exists_decentralizedLink_of_lipschitzOnWith {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] {φ : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)]
    {ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)} {K : ℝ≥0}
    (hpol : IsPricingPolicy (netCap φ) ω) (hmono : IsMonotonePricing (netCap φ) ω)
    (hdec : IsDecentralizedPricing (netCap φ) ω)
    (hLip : LipschitzOnWith K ω (feasibleFlows (netCap φ))) :
    ∃ ωLink : Link Q → ℝ → ℝ,
      (∀ y ∈ feasibleFlows (netCap φ), ω y = decentralizedPolicy ωLink y) ∧
        IsLocallyLipschitzLink φ ωLink ∧
        (∀ e, ∀ s ∈ subCapacity (linkCapacity (φ e)), 0 ≤ ωLink e s) ∧
        (∀ e, MonotoneOn (ωLink e) (subCapacity (linkCapacity (φ e)))) ∧
        (∀ e, StrictMonoOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
          (subCapacity (linkCapacity (φ e)))) := by
  classical
  let singleMap : Link Q → ℝ →L[ℝ] EuclideanSpace ℝ (Link Q) := fun e ↦
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single e 1)
  have hsingle_apply : ∀ e s e', singleMap e s e' = if e' = e then s else 0 := fun e s e' ↦ by
    simp [singleMap, PiLp.smul_apply, PiLp.single_apply]
  have hsingle_mem : ∀ e, ∀ s ∈ subCapacity (linkCapacity (φ e)),
      singleMap e s ∈ feasibleFlows (netCap φ) := by
    intro e s hs
    rw [mem_feasibleFlows_netCap_iff]
    intro e'
    rw [hsingle_apply]
    split_ifs with he'
    · subst he'; exact hs
    · exact zero_mem_subCapacity linkCapacity_pos
  let ωLink : Link Q → ℝ → ℝ := fun e s ↦ ω (singleMap e s) e
  obtain ⟨ω₀, hω₀⟩ := (isDecentralizedPricing_iff (netCap φ) ω).mp hdec
  have hagrees : ∀ y ∈ feasibleFlows (netCap φ), ω y = decentralizedPolicy ωLink y := by
    intro y hy
    ext e
    have hy_sub : y e ∈ subCapacity (linkCapacity (φ e)) :=
      (mem_feasibleFlows_netCap_iff φ y).mp hy e
    have h1 := hω₀ y hy e
    have h2 := hω₀ (singleMap e (y e)) (hsingle_mem e (y e) hy_sub) e
    simp only [hsingle_apply, ↓reduceIte] at h2
    simp [ωLink, h1, h2]
  have hLip_dec : LipschitzOnWith K (decentralizedPolicy ωLink) (feasibleFlows (netCap φ)) :=
    fun y₁ hy₁ y₂ hy₂ ↦ by
      rw [← hagrees y₁ hy₁, ← hagrees y₂ hy₂]; exact hLip hy₁ hy₂
  have hmono_link : ∀ e, MonotoneOn (ωLink e) (subCapacity (linkCapacity (φ e))) := by
    intro e s₁ hs₁ s₂ hs₂ hs12
    refine ((isMonotonePricing_iff (netCap φ) ω).mp hmono) (singleMap e s₂)
      (hsingle_mem e s₂ hs₂) (singleMap e s₁) (hsingle_mem e s₁ hs₁) (fun e' ↦ ?_) e
    simp only [hsingle_apply]
    split_ifs <;> [exact hs12; exact le_rfl]
  exact ⟨ωLink, hagrees, isLocallyLipschitzLink_of_lipschitzOnWith_decentralizedPolicy hLip_dec,
    fun e s hs ↦ ((isPricingPolicy_iff (netCap φ) ω).mp hpol) (singleMap e s)
      (hsingle_mem e s hs) e,
    hmono_link, fun e ↦ strictMonoOn_latencyReal_add (hmono_link e)⟩

/-- **Theorem 1 (label: `theorem:main`, direct policy-operator form)**: stated directly on a
Lipschitz-continuous monotone decentralized feedback pricing policy
`ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)` for `0 ≤ lam < minCutCapacity`,
delivering the unique generalized Wardrop equilibrium `yW` (`IsGenWardropEq φ ω o d lam yW`),
global trajectory well-posedness and `δbar` tracking (with `ω (flowVec φ (x t))` in the `z`-ODE)
for `0 < lam`, exponential zero-flow decay for `lam = 0`, and `lim_{β → ∞} y^{(ω,β)} = yW`. -/
theorem theorem_main_lipschitz {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)]
    {ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)} {K : ℝ≥0} {lam : ℝ}
    (hlam : 0 ≤ lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d)
    (hpol : IsPricingPolicy (netCap φ) ω) (hmono : IsMonotonePricing (netCap φ) ω)
    (hdec : IsDecentralizedPricing (netCap φ) ω)
    (hLip_ω : LipschitzOnWith K ω (feasibleFlows (netCap φ))) :
    ∃ (ωLink : Link Q → ℝ → ℝ) (yW : EuclideanSpace ℝ (Link Q)),
      (∀ y ∈ feasibleFlows (netCap φ), ω y = decentralizedPolicy ωLink y) ∧
        IsGenWardropEq φ ω o d lam yW ∧
        (∀ y', IsGenWardropEq φ ω o d lam y' → y' = yW) ∧
        Filter.Tendsto (perturbedEqFlowBarrier φ ωLink o d lam) Filter.atTop (𝓝 yW) ∧
        (∀ (hlam_pos : 0 < lam) (β : ℝ) (hβ : 0 < β), ∃ δbar : ℝ → ℝ,
          (∀ r, 0 ≤ δbar r) ∧ Monotone δbar ∧ Filter.Tendsto δbar (𝓝 0) (𝓝 0) ∧
          ∀ {η : ℝ}, 0 < η →
          ∀ {x₀ : EuclideanSpace ℝ (Link Q)} (_ : ∀ e, 0 ≤ x₀ e)
            {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
            (_ : z₀ ∈ openPathPrefs Q (netCap φ) o d lam),
            ∃ (x : ℝ → EuclideanSpace ℝ (Link Q))
              (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
              IsClosedLoopTraj φ ωLink
                  (barrierEntropyPerturbation hlam_pos (netCap_pos φ) hlt hβ) η x₀ z₀ x z ∧
                (∀ t ≥ 0, HasDerivWithinAt z (η • (perturbedBR
                  (barrierEntropyPerturbation hlam_pos (netCap_pos φ) hlt hβ)
                  (latencyVec φ (flowVec φ (x t))) (ω (flowVec φ (x t))) - z t)) (Set.Ici 0) t) ∧
                (∀ x' z', IsClosedLoopTraj φ ωLink
                    (barrierEntropyPerturbation hlam_pos (netCap_pos φ) hlt hβ) η x₀ z₀ x' z' →
                  EqOn x' x (Set.Ici 0) ∧ EqOn z' z (Set.Ici 0)) ∧
                Filter.limsup (fun t ↦ ‖flowVec φ (x t) -
                  perturbedEqFlowBarrier φ ωLink o d lam β‖) Filter.atTop ≤ δbar η) ∧
        (lam = 0 → yW = 0 ∧ ∀ x₀ : EuclideanSpace ℝ (Link Q), (∀ e, 0 ≤ x₀ e) →
          ∃ x : ℝ → EuclideanSpace ℝ (Link Q), IsZeroFlowTraj φ o d x₀ x ∧
            (∀ x', IsZeroFlowTraj φ o d x₀ x' → EqOn x' x (Set.Ici 0)) ∧
            ∃ α > 0, ∃ M ≥ 0, (∀ t ≥ 0, ‖flowVec φ (x t)‖ ≤ M * Real.exp (-α * t)) ∧
              Filter.Tendsto (fun t ↦ flowVec φ (x t)) Filter.atTop (𝓝 0)) := by
  obtain ⟨ωLink, hagrees, hLip, hnn, _, hstrict⟩ :=
    exists_decentralizedLink_of_lipschitzOnWith hpol hmono hdec hLip_ω
  let yW := wardropEq Q φ ωLink o d lam
  have hyW_dec : IsGenWardropEq φ (decentralizedPolicy ωLink) o d lam yW :=
    (wardropEq_spec hlam hlt hLip.continuousOn hnn hstrict).1
  have hyW : IsGenWardropEq φ ω o d lam yW := (isGenWardropEq_congr_policy hagrees).mpr hyW_dec
  have hyW_uniq : ∀ y', IsGenWardropEq φ ω o d lam y' → y' = yW := fun y' hy' ↦
    ((wardropEq_eq_iff hlam hlt hLip.continuousOn hnn hstrict y').mpr
      ((isGenWardropEq_congr_policy hagrees).mp hy')).symm
  obtain ⟨htend, hpos, hzero⟩ :=
    theorem_main_barrier φ ωLink hlam hlt hLip hnn hstrict
  refine ⟨ωLink, yW, hagrees, hyW, hyW_uniq, htend, fun hlam_pos β hβ ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨δbar, hδ_nn, hδ_mono, hδ_tend, htraj_fn⟩ := hpos hlam_pos β hβ
    refine ⟨δbar, hδ_nn, hδ_mono, hδ_tend, fun {η} hη {x₀} hx₀ {z₀} hz₀ ↦ ?_⟩
    obtain ⟨x, z, htraj, huniq, hlim⟩ := htraj_fn hη hx₀ hz₀
    refine ⟨x, z, htraj, fun t ht ↦ ?_, huniq, hlim⟩
    have hag := hagrees (flowVec φ (x t)) (flowVec_mem_feasibleFlows φ (htraj.x_nonneg ht))
    simpa [hag] using htraj.hasDerivWithinAt_z ht
  · refine ⟨?_, fun x₀ hx₀ ↦ (hzero h0 x₀ hx₀).2⟩
    subst h0; exact wardropEq_zero_lam φ ωLink o d

end TheoremMain

/-! ### 3. Dynamic and Constant Marginal Cost Tolls (Corollary 1 and Remark 4) -/

section CorollaryAndRemark4

variable {V : Type*} [Fintype V] [DecidableEq V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
  [∀ u v, DecidableEq (Q u v)]

/-- **Corollary 1 (label: `Corollary`, barrier form for `0 < lam < minCutCapacity`)**: dynamic
feedback marginal cost tolls `fun e ↦ marginalCostTollLink (φ e)` globally stabilize the closed-loop
network dynamics around `socialOptimum Q φ o d lam`. -/
theorem corollary_marginalCost_barrier_of_pos {o d : V} [IsTrafficNetwork Q o d]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 < lam)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d) :
    (∀ (β : ℝ) (hβ : 0 < β), ∃ δbar : ℝ → ℝ, (∀ r, 0 ≤ δbar r) ∧ Monotone δbar ∧
        Filter.Tendsto δbar (𝓝 0) (𝓝 0) ∧
        ∀ {η : ℝ}, 0 < η →
        ∀ {x₀ : EuclideanSpace ℝ (Link Q)} (_ : ∀ e, 0 ≤ x₀ e)
          {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
          (_ : z₀ ∈ openPathPrefs Q (netCap φ) o d lam),
          ∃ (x : ℝ → EuclideanSpace ℝ (Link Q))
            (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
            IsClosedLoopTraj φ (fun e ↦ marginalCostTollLink (φ e))
                (barrierEntropyPerturbation hlam (netCap_pos φ) hlt hβ) η x₀ z₀ x z ∧
              (∀ x' z', IsClosedLoopTraj φ (fun e ↦ marginalCostTollLink (φ e))
                  (barrierEntropyPerturbation hlam (netCap_pos φ) hlt hβ) η x₀ z₀ x' z' →
                EqOn x' x (Set.Ici 0) ∧ EqOn z' z (Set.Ici 0)) ∧
              Filter.limsup (fun t ↦ ‖flowVec φ (x t) -
                perturbedEqFlowBarrier φ (fun e ↦ marginalCostTollLink (φ e)) o d lam β‖)
                Filter.atTop ≤ δbar η) ∧
      Filter.Tendsto
        (perturbedEqFlowBarrier φ (fun e ↦ marginalCostTollLink (φ e)) o d lam)
        Filter.atTop (𝓝 (socialOptimum Q φ o d lam)) := by
  rw [← wardropEq_marginalCostTollLink_eq_socialOptimum φ hlam.le hlt]
  exact theorem_main_barrier_of_pos φ (fun e ↦ marginalCostTollLink (φ e)) hlam hlt
    (isLocallyLipschitzLink_marginalCostTollLink φ) (fun _ _ hs ↦ marginalCostTollLink_nonneg hs)
    (fun _ ↦ strictMonoOn_latencyReal_add_marginalCostTollLink)

/-- **Corollary 1 (label: `Corollary`, label: `limitealsocial`, full `0 ≤ lam < minCutCapacity`
barrier form)**: dynamic feedback marginal cost tolls globally stabilize the closed-loop network
dynamics around `socialOptimum Q φ o d lam` across `[0, minCutCapacity)`. -/
theorem corollary_marginalCost_barrier {o d : V} [IsTrafficNetwork Q o d]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 ≤ lam)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d) :
    Filter.Tendsto
        (perturbedEqFlowBarrier φ (fun e ↦ marginalCostTollLink (φ e)) o d lam)
        Filter.atTop (𝓝 (socialOptimum Q φ o d lam)) ∧
      (∀ (hlam_pos : 0 < lam) (β : ℝ) (hβ : 0 < β), ∃ δbar : ℝ → ℝ,
        (∀ r, 0 ≤ δbar r) ∧ Monotone δbar ∧ Filter.Tendsto δbar (𝓝 0) (𝓝 0) ∧
        ∀ {η : ℝ}, 0 < η →
        ∀ {x₀ : EuclideanSpace ℝ (Link Q)} (_ : ∀ e, 0 ≤ x₀ e)
          {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
          (_ : z₀ ∈ openPathPrefs Q (netCap φ) o d lam),
          ∃ (x : ℝ → EuclideanSpace ℝ (Link Q))
            (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
            IsClosedLoopTraj φ (fun e ↦ marginalCostTollLink (φ e))
                (barrierEntropyPerturbation hlam_pos (netCap_pos φ) hlt hβ) η x₀ z₀ x z ∧
              (∀ x' z', IsClosedLoopTraj φ (fun e ↦ marginalCostTollLink (φ e))
                  (barrierEntropyPerturbation hlam_pos (netCap_pos φ) hlt hβ) η x₀ z₀ x' z' →
                EqOn x' x (Set.Ici 0) ∧ EqOn z' z (Set.Ici 0)) ∧
              Filter.limsup (fun t ↦ ‖flowVec φ (x t) -
                perturbedEqFlowBarrier φ (fun e ↦ marginalCostTollLink (φ e)) o d lam β‖)
                Filter.atTop ≤ δbar η) ∧
      (lam = 0 → socialOptimum Q φ o d 0 = 0 ∧
        ∀ x₀ : EuclideanSpace ℝ (Link Q), (∀ e, 0 ≤ x₀ e) →
          ∃ x : ℝ → EuclideanSpace ℝ (Link Q), IsZeroFlowTraj φ o d x₀ x ∧
            (∀ x', IsZeroFlowTraj φ o d x₀ x' → EqOn x' x (Set.Ici 0)) ∧
            ∃ α > 0, ∃ M ≥ 0, (∀ t ≥ 0, ‖flowVec φ (x t)‖ ≤ M * Real.exp (-α * t)) ∧
              Filter.Tendsto (fun t ↦ flowVec φ (x t)) Filter.atTop (𝓝 0)) := by
  have hm := theorem_main_barrier φ (fun e ↦ marginalCostTollLink (φ e)) hlam hlt
    (isLocallyLipschitzLink_marginalCostTollLink φ) (fun _ _ hs ↦ marginalCostTollLink_nonneg hs)
    (fun _ ↦ strictMonoOn_latencyReal_add_marginalCostTollLink)
  rw [wardropEq_marginalCostTollLink_eq_socialOptimum φ hlam hlt] at hm
  refine ⟨hm.1, hm.2.1, fun h0 ↦ ⟨socialOptimum_zero_lam φ o d, fun x₀ hx₀ ↦ (hm.2.2 h0 x₀ hx₀).2⟩⟩

/-- **Corollary 1 (label: `Corollary`, explicit logit form for `0 < lam`,
`∀ e, ENNReal.ofReal lam < netCap φ e`)**. -/
theorem corollary_marginalCost_logit_of_pos {o d : V} [IsTrafficNetwork Q o d]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 < lam)
    (hC : ∀ e, ENNReal.ofReal lam < netCap φ e) :
    (∀ (β : ℝ) (hβ : 0 < β), ∃ δbar : ℝ → ℝ, (∀ r, 0 ≤ δbar r) ∧ Monotone δbar ∧
        Filter.Tendsto δbar (𝓝 0) (𝓝 0) ∧
        ∀ {η : ℝ}, 0 < η →
        ∀ {x₀ : EuclideanSpace ℝ (Link Q)} (_ : ∀ e, 0 ≤ x₀ e)
          {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
          (_ : z₀ ∈ openPathPrefs Q (netCap φ) o d lam),
          ∃ (x : ℝ → EuclideanSpace ℝ (Link Q))
            (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
            IsClosedLoopTraj φ (fun e ↦ marginalCostTollLink (φ e))
                (negEntropyPerturbation o d hlam hβ hC) η x₀ z₀ x z ∧
              (∀ t ≥ 0, HasDerivWithinAt z (η • (logitBR Q o d lam β
                (latencyVec φ (flowVec φ (x t)))
                (decentralizedPolicy (fun e ↦ marginalCostTollLink (φ e))
                  (flowVec φ (x t))) - z t)) (Set.Ici 0) t) ∧
              (∀ x' z', IsClosedLoopTraj φ (fun e ↦ marginalCostTollLink (φ e))
                  (negEntropyPerturbation o d hlam hβ hC) η x₀ z₀ x' z' →
                EqOn x' x (Set.Ici 0) ∧ EqOn z' z (Set.Ici 0)) ∧
              Filter.limsup (fun t ↦ ‖flowVec φ (x t) -
                perturbedEqFlowNegEntropy φ (fun e ↦ marginalCostTollLink (φ e)) o d lam β‖)
                Filter.atTop ≤ δbar η) ∧
      Filter.Tendsto
        (perturbedEqFlowNegEntropy φ (fun e ↦ marginalCostTollLink (φ e)) o d lam)
        Filter.atTop (𝓝 (socialOptimum Q φ o d lam)) := by
  have hm := theorem_main_logit_of_pos (o := o) (d := d) φ
    (fun e ↦ marginalCostTollLink (φ e)) hlam hC
    (isLocallyLipschitzLink_marginalCostTollLink φ) (fun _ _ hs ↦ marginalCostTollLink_nonneg hs)
    (fun _ ↦ strictMonoOn_latencyReal_add_marginalCostTollLink)
  have hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d := by
    refine (nonempty_feasiblePathPrefs_iff_lt_minCutCapacity hlam.le (netCap_pos φ)).mp ?_
    rw [(feasiblePathPrefs_eq_pathSimplex_iff (netCap φ) o d hlam.le).mpr hC]
    exact nonempty_pathSimplex o d hlam.le
  rwa [wardropEq_marginalCostTollLink_eq_socialOptimum φ hlam.le hlt] at hm

/-- **Corollary 1 (label: `Corollary`, full `0 ≤ lam` explicit logit form)**. -/
theorem corollary_marginalCost_logit {o d : V} [IsTrafficNetwork Q o d]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 ≤ lam)
    (hC : ∀ e, ENNReal.ofReal lam < netCap φ e) :
    Filter.Tendsto
        (perturbedEqFlowNegEntropy φ (fun e ↦ marginalCostTollLink (φ e)) o d lam)
        Filter.atTop (𝓝 (socialOptimum Q φ o d lam)) ∧
      (∀ (hlam_pos : 0 < lam) (β : ℝ) (hβ : 0 < β), ∃ δbar : ℝ → ℝ,
        (∀ r, 0 ≤ δbar r) ∧ Monotone δbar ∧ Filter.Tendsto δbar (𝓝 0) (𝓝 0) ∧
        ∀ {η : ℝ}, 0 < η →
        ∀ {x₀ : EuclideanSpace ℝ (Link Q)} (_ : ∀ e, 0 ≤ x₀ e)
          {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
          (_ : z₀ ∈ openPathPrefs Q (netCap φ) o d lam),
          ∃ (x : ℝ → EuclideanSpace ℝ (Link Q))
            (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
            IsClosedLoopTraj φ (fun e ↦ marginalCostTollLink (φ e))
                (negEntropyPerturbation o d hlam_pos hβ hC) η x₀ z₀ x z ∧
              (∀ t ≥ 0, HasDerivWithinAt z (η • (logitBR Q o d lam β
                (latencyVec φ (flowVec φ (x t)))
                (decentralizedPolicy (fun e ↦ marginalCostTollLink (φ e))
                  (flowVec φ (x t))) - z t)) (Set.Ici 0) t) ∧
              (∀ x' z', IsClosedLoopTraj φ (fun e ↦ marginalCostTollLink (φ e))
                  (negEntropyPerturbation o d hlam_pos hβ hC) η x₀ z₀ x' z' →
                EqOn x' x (Set.Ici 0) ∧ EqOn z' z (Set.Ici 0)) ∧
              Filter.limsup (fun t ↦ ‖flowVec φ (x t) -
                perturbedEqFlowNegEntropy φ (fun e ↦ marginalCostTollLink (φ e)) o d lam β‖)
                Filter.atTop ≤ δbar η) ∧
      (lam = 0 → socialOptimum Q φ o d 0 = 0 ∧
        ∀ x₀ : EuclideanSpace ℝ (Link Q), (∀ e, 0 ≤ x₀ e) →
          ∃ x : ℝ → EuclideanSpace ℝ (Link Q), IsZeroFlowTraj φ o d x₀ x ∧
            (∀ x', IsZeroFlowTraj φ o d x₀ x' → EqOn x' x (Set.Ici 0)) ∧
            ∃ α > 0, ∃ M ≥ 0, (∀ t ≥ 0, ‖flowVec φ (x t)‖ ≤ M * Real.exp (-α * t)) ∧
              Filter.Tendsto (fun t ↦ flowVec φ (x t)) Filter.atTop (𝓝 0)) := by
  have hm := theorem_main_logit (o := o) (d := d) φ (fun e ↦ marginalCostTollLink (φ e)) hlam hC
    (isLocallyLipschitzLink_marginalCostTollLink φ) (fun _ _ hs ↦ marginalCostTollLink_nonneg hs)
    (fun _ ↦ strictMonoOn_latencyReal_add_marginalCostTollLink)
  have hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d := by
    refine (nonempty_feasiblePathPrefs_iff_lt_minCutCapacity hlam (netCap_pos φ)).mp ?_
    rw [(feasiblePathPrefs_eq_pathSimplex_iff (netCap φ) o d hlam).mpr hC]
    exact nonempty_pathSimplex o d hlam
  rw [wardropEq_marginalCostTollLink_eq_socialOptimum φ hlam hlt] at hm
  refine ⟨hm.1, hm.2.1, fun h0 ↦ ⟨socialOptimum_zero_lam φ o d, fun x₀ hx₀ ↦ (hm.2.2 h0 x₀ hx₀).2⟩⟩

omit [∀ u v, DecidableEq (Q u v)] in
private lemma constMarginalTollLink_hyps {o d : V} [IsTrafficNetwork Q o d]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 ≤ lam)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d) :
    IsLocallyLipschitzLink φ (constMarginalTollLink Q φ o d lam) ∧
      (∀ e, ∀ s ∈ subCapacity (linkCapacity (φ e)), 0 ≤ constMarginalTollLink Q φ o d lam e s) ∧
      (∀ e, StrictMonoOn (fun s ↦ latencyReal (φ e) s + constMarginalTollLink Q φ o d lam e s)
        (subCapacity (linkCapacity (φ e)))) := by
  have hy_sub : ∀ e, socialOptimum Q φ o d lam e ∈ subCapacity (linkCapacity (φ e)) :=
    (mem_feasibleFlows_netCap_iff φ _).mp (socialOptimum_mem_feasibleFlows φ hlam hlt)
  exact ⟨isLocallyLipschitzLink_constMarginalTollLink φ o d lam,
    fun e _ _ ↦ by rw [constMarginalTollLink_apply]; exact marginalCostTollLink_nonneg (hy_sub e),
    fun e ↦ by
      rw [show constMarginalTollLink Q φ o d lam e =
        fun _ ↦ marginalCostTollLink (φ e) (socialOptimum Q φ o d lam e) from
        funext (constMarginalTollLink_apply Q φ o d lam e)]
      exact strictMonoOn_latencyReal_add monotoneOn_const⟩

/-- **Remark 4 (label: `rem`, barrier form for `0 < lam < minCutCapacity`)**: precomputed constant
marginal cost tolls `constMarginalTollLink Q φ o d lam` (fixed to the nominal `lam`) also achieve
global closed-loop stabilization around `socialOptimum Q φ o d lam`. -/
theorem corollary_constMarginalCost_barrier_of_pos {o d : V} [IsTrafficNetwork Q o d]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 < lam)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d) :
    (∀ (β : ℝ) (hβ : 0 < β), ∃ δbar : ℝ → ℝ, (∀ r, 0 ≤ δbar r) ∧ Monotone δbar ∧
        Filter.Tendsto δbar (𝓝 0) (𝓝 0) ∧
        ∀ {η : ℝ}, 0 < η →
        ∀ {x₀ : EuclideanSpace ℝ (Link Q)} (_ : ∀ e, 0 ≤ x₀ e)
          {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
          (_ : z₀ ∈ openPathPrefs Q (netCap φ) o d lam),
          ∃ (x : ℝ → EuclideanSpace ℝ (Link Q))
            (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
            IsClosedLoopTraj φ (constMarginalTollLink Q φ o d lam)
                (barrierEntropyPerturbation hlam (netCap_pos φ) hlt hβ) η x₀ z₀ x z ∧
              (∀ x' z', IsClosedLoopTraj φ (constMarginalTollLink Q φ o d lam)
                  (barrierEntropyPerturbation hlam (netCap_pos φ) hlt hβ) η x₀ z₀ x' z' →
                EqOn x' x (Set.Ici 0) ∧ EqOn z' z (Set.Ici 0)) ∧
              Filter.limsup (fun t ↦ ‖flowVec φ (x t) -
                perturbedEqFlowBarrier φ (constMarginalTollLink Q φ o d lam) o d lam β‖)
                Filter.atTop ≤ δbar η) ∧
      Filter.Tendsto
        (perturbedEqFlowBarrier φ (constMarginalTollLink Q φ o d lam) o d lam)
        Filter.atTop (𝓝 (socialOptimum Q φ o d lam)) := by
  obtain ⟨hLip, hnn, hstrict⟩ := constMarginalTollLink_hyps φ hlam.le hlt
  rw [← wardropEq_constMarginalTollLink_eq_socialOptimum φ hlam.le hlt]
  exact theorem_main_barrier_of_pos φ (constMarginalTollLink Q φ o d lam) hlam hlt hLip hnn hstrict

/-- **Remark 4 (label: `rem`, full `0 ≤ lam < minCutCapacity` barrier form)** for precomputed
constant marginal cost tolls `constMarginalTollLink Q φ o d lam`. -/
theorem corollary_constMarginalCost_barrier {o d : V} [IsTrafficNetwork Q o d]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 ≤ lam)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d) :
    Filter.Tendsto
        (perturbedEqFlowBarrier φ (constMarginalTollLink Q φ o d lam) o d lam)
        Filter.atTop (𝓝 (socialOptimum Q φ o d lam)) ∧
      (∀ (hlam_pos : 0 < lam) (β : ℝ) (hβ : 0 < β), ∃ δbar : ℝ → ℝ,
        (∀ r, 0 ≤ δbar r) ∧ Monotone δbar ∧ Filter.Tendsto δbar (𝓝 0) (𝓝 0) ∧
        ∀ {η : ℝ}, 0 < η →
        ∀ {x₀ : EuclideanSpace ℝ (Link Q)} (_ : ∀ e, 0 ≤ x₀ e)
          {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
          (_ : z₀ ∈ openPathPrefs Q (netCap φ) o d lam),
          ∃ (x : ℝ → EuclideanSpace ℝ (Link Q))
            (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
            IsClosedLoopTraj φ (constMarginalTollLink Q φ o d lam)
                (barrierEntropyPerturbation hlam_pos (netCap_pos φ) hlt hβ) η x₀ z₀ x z ∧
              (∀ x' z', IsClosedLoopTraj φ (constMarginalTollLink Q φ o d lam)
                  (barrierEntropyPerturbation hlam_pos (netCap_pos φ) hlt hβ) η x₀ z₀ x' z' →
                EqOn x' x (Set.Ici 0) ∧ EqOn z' z (Set.Ici 0)) ∧
              Filter.limsup (fun t ↦ ‖flowVec φ (x t) -
                perturbedEqFlowBarrier φ (constMarginalTollLink Q φ o d lam) o d lam β‖)
                Filter.atTop ≤ δbar η) ∧
      (lam = 0 → socialOptimum Q φ o d 0 = 0 ∧
        ∀ x₀ : EuclideanSpace ℝ (Link Q), (∀ e, 0 ≤ x₀ e) →
          ∃ x : ℝ → EuclideanSpace ℝ (Link Q), IsZeroFlowTraj φ o d x₀ x ∧
            (∀ x', IsZeroFlowTraj φ o d x₀ x' → EqOn x' x (Set.Ici 0)) ∧
            ∃ α > 0, ∃ M ≥ 0, (∀ t ≥ 0, ‖flowVec φ (x t)‖ ≤ M * Real.exp (-α * t)) ∧
              Filter.Tendsto (fun t ↦ flowVec φ (x t)) Filter.atTop (𝓝 0)) := by
  obtain ⟨hLip, hnn, hstrict⟩ := constMarginalTollLink_hyps φ hlam hlt
  have hm := theorem_main_barrier φ (constMarginalTollLink Q φ o d lam) hlam hlt hLip hnn hstrict
  rw [wardropEq_constMarginalTollLink_eq_socialOptimum φ hlam hlt] at hm
  refine ⟨hm.1, hm.2.1, fun h0 ↦ ⟨socialOptimum_zero_lam φ o d, fun x₀ hx₀ ↦ (hm.2.2 h0 x₀ hx₀).2⟩⟩

/-- **Remark 4 (label: `rem`, explicit logit form for `0 < lam`,
`∀ e, ENNReal.ofReal lam < netCap φ e`)** for precomputed constant marginal cost tolls. -/
theorem corollary_constMarginalCost_logit_of_pos {o d : V} [IsTrafficNetwork Q o d]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 < lam)
    (hC : ∀ e, ENNReal.ofReal lam < netCap φ e) :
    (∀ (β : ℝ) (hβ : 0 < β), ∃ δbar : ℝ → ℝ, (∀ r, 0 ≤ δbar r) ∧ Monotone δbar ∧
        Filter.Tendsto δbar (𝓝 0) (𝓝 0) ∧
        ∀ {η : ℝ}, 0 < η →
        ∀ {x₀ : EuclideanSpace ℝ (Link Q)} (_ : ∀ e, 0 ≤ x₀ e)
          {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
          (_ : z₀ ∈ openPathPrefs Q (netCap φ) o d lam),
          ∃ (x : ℝ → EuclideanSpace ℝ (Link Q))
            (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
            IsClosedLoopTraj φ (constMarginalTollLink Q φ o d lam)
                (negEntropyPerturbation o d hlam hβ hC) η x₀ z₀ x z ∧
              (∀ t ≥ 0, HasDerivWithinAt z (η • (logitBR Q o d lam β
                (latencyVec φ (flowVec φ (x t)))
                (decentralizedPolicy (constMarginalTollLink Q φ o d lam)
                  (flowVec φ (x t))) - z t)) (Set.Ici 0) t) ∧
              (∀ x' z', IsClosedLoopTraj φ (constMarginalTollLink Q φ o d lam)
                  (negEntropyPerturbation o d hlam hβ hC) η x₀ z₀ x' z' →
                EqOn x' x (Set.Ici 0) ∧ EqOn z' z (Set.Ici 0)) ∧
              Filter.limsup (fun t ↦ ‖flowVec φ (x t) -
                perturbedEqFlowNegEntropy φ (constMarginalTollLink Q φ o d lam) o d lam β‖)
                Filter.atTop ≤ δbar η) ∧
      Filter.Tendsto
        (perturbedEqFlowNegEntropy φ (constMarginalTollLink Q φ o d lam) o d lam)
        Filter.atTop (𝓝 (socialOptimum Q φ o d lam)) := by
  have hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d := by
    refine (nonempty_feasiblePathPrefs_iff_lt_minCutCapacity hlam.le (netCap_pos φ)).mp ?_
    rw [(feasiblePathPrefs_eq_pathSimplex_iff (netCap φ) o d hlam.le).mpr hC]
    exact nonempty_pathSimplex o d hlam.le
  obtain ⟨hLip, hnn, hstrict⟩ := constMarginalTollLink_hyps φ hlam.le hlt
  have hm := theorem_main_logit_of_pos (o := o) (d := d) φ
    (constMarginalTollLink Q φ o d lam) hlam hC hLip hnn hstrict
  rwa [wardropEq_constMarginalTollLink_eq_socialOptimum φ hlam.le hlt] at hm

/-- **Remark 4 (label: `rem`, full `0 ≤ lam` explicit logit form)** for precomputed constant
marginal cost tolls. -/
theorem corollary_constMarginalCost_logit {o d : V} [IsTrafficNetwork Q o d]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 ≤ lam)
    (hC : ∀ e, ENNReal.ofReal lam < netCap φ e) :
    Filter.Tendsto
        (perturbedEqFlowNegEntropy φ (constMarginalTollLink Q φ o d lam) o d lam)
        Filter.atTop (𝓝 (socialOptimum Q φ o d lam)) ∧
      (∀ (hlam_pos : 0 < lam) (β : ℝ) (hβ : 0 < β), ∃ δbar : ℝ → ℝ,
        (∀ r, 0 ≤ δbar r) ∧ Monotone δbar ∧ Filter.Tendsto δbar (𝓝 0) (𝓝 0) ∧
        ∀ {η : ℝ}, 0 < η →
        ∀ {x₀ : EuclideanSpace ℝ (Link Q)} (_ : ∀ e, 0 ≤ x₀ e)
          {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
          (_ : z₀ ∈ openPathPrefs Q (netCap φ) o d lam),
          ∃ (x : ℝ → EuclideanSpace ℝ (Link Q))
            (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
            IsClosedLoopTraj φ (constMarginalTollLink Q φ o d lam)
                (negEntropyPerturbation o d hlam_pos hβ hC) η x₀ z₀ x z ∧
              (∀ t ≥ 0, HasDerivWithinAt z (η • (logitBR Q o d lam β
                (latencyVec φ (flowVec φ (x t)))
                (decentralizedPolicy (constMarginalTollLink Q φ o d lam)
                  (flowVec φ (x t))) - z t)) (Set.Ici 0) t) ∧
              (∀ x' z', IsClosedLoopTraj φ (constMarginalTollLink Q φ o d lam)
                  (negEntropyPerturbation o d hlam_pos hβ hC) η x₀ z₀ x' z' →
                EqOn x' x (Set.Ici 0) ∧ EqOn z' z (Set.Ici 0)) ∧
              Filter.limsup (fun t ↦ ‖flowVec φ (x t) -
                perturbedEqFlowNegEntropy φ (constMarginalTollLink Q φ o d lam) o d lam β‖)
                Filter.atTop ≤ δbar η) ∧
      (lam = 0 → socialOptimum Q φ o d 0 = 0 ∧
        ∀ x₀ : EuclideanSpace ℝ (Link Q), (∀ e, 0 ≤ x₀ e) →
          ∃ x : ℝ → EuclideanSpace ℝ (Link Q), IsZeroFlowTraj φ o d x₀ x ∧
            (∀ x', IsZeroFlowTraj φ o d x₀ x' → EqOn x' x (Set.Ici 0)) ∧
            ∃ α > 0, ∃ M ≥ 0, (∀ t ≥ 0, ‖flowVec φ (x t)‖ ≤ M * Real.exp (-α * t)) ∧
              Filter.Tendsto (fun t ↦ flowVec φ (x t)) Filter.atTop (𝓝 0)) := by
  have hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d := by
    refine (nonempty_feasiblePathPrefs_iff_lt_minCutCapacity hlam (netCap_pos φ)).mp ?_
    rw [(feasiblePathPrefs_eq_pathSimplex_iff (netCap φ) o d hlam).mpr hC]
    exact nonempty_pathSimplex o d hlam
  obtain ⟨hLip, hnn, hstrict⟩ := constMarginalTollLink_hyps φ hlam hlt
  have hm := theorem_main_logit (o := o) (d := d) φ (constMarginalTollLink Q φ o d lam) hlam hC
    hLip hnn hstrict
  rw [wardropEq_constMarginalTollLink_eq_socialOptimum φ hlam hlt] at hm
  refine ⟨hm.1, hm.2.1, fun h0 ↦ ⟨socialOptimum_zero_lam φ o d, fun x₀ hx₀ ↦ (hm.2.2 h0 x₀ hx₀).2⟩⟩

end CorollaryAndRemark4

end Papers.arxiv_1902_00946
