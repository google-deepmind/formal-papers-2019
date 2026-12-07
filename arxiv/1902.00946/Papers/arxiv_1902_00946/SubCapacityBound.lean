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

public import Papers.arxiv_1902_00946.FlowUpperBound

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Eventual and Global Sub-Capacity Link-Flow Bounds (Lemma 5)

This module formalizes the uniform eventual sub-capacity link-flow threshold `tildeC`, the
trajectory-wise derivative/Lipschitz bounds on density errors, and the general (possibly cyclic)
multigraph Lemma 5 (`lemma_limitatezzay` and `lemma_limitatezzay_traj`) for Giacomo Como and
Rosario Maggistro, *Distributed Dynamic Pricing of Multiscale Transportation Networks*
(`arXiv:1902.00946v3`), under standard Lean axioms.

## Main declarations

* **Sub-capacity link-flow threshold and inverse-derivative bound**:
  `Papers.arxiv_1902_00946.tildeC`,
  `Papers.arxiv_1902_00946.tildeC_def`,
  `Papers.arxiv_1902_00946.overlineC_lt_tildeC`,
  `Papers.arxiv_1902_00946.tildeC_pos`,
  `Papers.arxiv_1902_00946.tildeC_mem_subCapacity`,
  `Papers.arxiv_1902_00946.maxInvDerivEq`,
  `Papers.arxiv_1902_00946.maxInvDerivEq_pos`,
  `Papers.arxiv_1902_00946.inv_derivWithin_le_maxInvDerivEq`,
  `Papers.arxiv_1902_00946.u_vec_hasDeriv_and_bdd`.
* **Eventual and global sub-capacity link-flow bounds (Lemma 5)**:
  `Papers.arxiv_1902_00946.lemma_limitatezzay`,
  `Papers.arxiv_1902_00946.lemma_limitatezzay_traj`.

## Source correspondence

`tolls_TAC_rev_2_submitted_Arxiv.tex` (`arXiv:1902.00946v3`):

* Section IV, Lemma 5 (lines 1403–1460): `tildeC`, `tildeC_pos`,
  `tildeC_mem_subCapacity`, `overlineC_lt_tildeC`, `lemma_limitatezzay`,
  `lemma_limitatezzay_traj`.

## Formalization Notes

In `tolls_TAC_rev_2_submitted_Arxiv.tex` (`arXiv:1902.00946v3`, Section IV, Lemma 5,
lines 1403–1409 and 1440–1460):
1. The proof invokes a uniform constant `\varsigma > 0` satisfying
   `\nabla_x W(x, z)' H(y, z) \le -\varsigma V(y, z)` from Lemma 3, which
   does not hold for unweighted `W` (`not_forall_gradW_x_dot_flowDrift_le_neg_pos_mul_lyapV`).
   `lemma_limitatezzay` recovers Lemma 5 across arbitrary (possibly cyclic) multigraphs via
   multi-step propagation of positive and negative density-error parts using `lemma_l1_multigraph`.
2. Because `x(0)` ranges over all of `\mathbb{R}_+^{\mathcal{E}}` and
   `\sup_{x_i \ge 0} \varphi_i(x_i) = C_i`, no initial-condition-independent bound
   `y_i(0) \le \tilde{C}_i < C_i` holds at `t = 0`
   (`not_exists_uniform_subCapacity_bound_initial_density_braessQ`). Thus `lemma_limitatezzay`
   establishes the uniform `\tilde{C}_i < C_i` bound eventually for `t \ge t_1`, while
   `lemma_limitatezzay_traj` gives a trajectory-dependent `hatC e < C_e` for all `t \ge 0`.
-/

public section

namespace Papers.arxiv_1902_00946

open Filter Finset MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### 1. Signed-Part Trajectory Calculus Helpers -/

section SignedPartHelpers

private noncomputable def signedPart (ε r : ℝ) : ℝ := (|r| + ε * r) / 2

private lemma signedPart_nonneg {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (r : ℝ) :
    0 ≤ signedPart ε r := by
  dsimp [signedPart]
  rcases hε with rfl | rfl <;> [linarith [neg_abs_le r]; linarith [le_abs_self r]]

private lemma signedPart_le_abs {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (r : ℝ) :
    signedPart ε r ≤ |r| := by
  dsimp [signedPart]
  rcases hε with rfl | rfl <;> [linarith [le_abs_self r]; linarith [neg_abs_le r]]

private lemma signedPart_add_neg (r : ℝ) : signedPart 1 r + signedPart (-1) r = |r| := by
  dsimp [signedPart]; ring

private lemma pos_of_sign_eq_one {r : ℝ} (h : Real.sign r = 1) : 0 < r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Real.sign_of_neg hr] at h; norm_num at h
  · rw [Real.sign_zero] at h; norm_num at h
  · exact hr

private lemma neg_of_sign_eq_neg_one {r : ℝ} (h : Real.sign r = -1) : r < 0 := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · exact hr
  · rw [Real.sign_zero] at h; norm_num at h
  · rw [Real.sign_of_pos hr] at h; norm_num at h

private lemma mul_signedPart_sub_eq_integral (ε : ℝ) {u t : ℝ} (hut : u ≤ t)
    {m m' g g' : ℝ → ℝ} (hm_nn : ∀ s ∈ Set.Icc u t, 0 ≤ m s)
    (hm_bdd : ∃ C, ∀ s ∈ Set.Icc u t, |m' s| ≤ C)
    (hm_deriv : ∀ s ∈ Set.Icc u t, HasDerivWithinAt m (m' s) (Set.Icc u t) s)
    (hg_bdd : ∃ C, ∀ s ∈ Set.Icc u t, |g' s| ≤ C)
    (hg_deriv : ∀ s ∈ Set.Icc u t, HasDerivWithinAt g (g' s) (Set.Icc u t) s) :
    m t * signedPart ε (g t) - m u * signedPart ε (g u) =
        (∫ s in u..t, (m' s * signedPart ε (g s) +
          m s * ((Real.sign (g s) + ε) / 2) * g' s)) ∧
      IntervalIntegrable
        (fun s ↦ m' s * signedPart ε (g s) + m s * ((Real.sign (g s) + ε) / 2) * g' s)
        volume u t := by
  rcases eq_or_lt_of_le hut with rfl | hlt
  · simp [IntervalIntegrable.refl]
  · obtain ⟨habs_eq, habs_int⟩ :=
      mul_abs_sub_eq_integral hut hm_nn hm_bdd hm_deriv hg_bdd hg_deriv
    have hac_lin := (ac_of_lipschitz_pair hut hm_bdd hm_deriv hg_bdd hg_deriv).2
    have hae_lin : ∀ᵐ s ∂volume, s ∈ Set.uIoc u t →
        deriv (fun r ↦ m r * g r) s = m' s * g s + m s * g' s := by
      rw [Set.uIoc_of_le hlt.le]
      filter_upwards [Ioo_ae_eq_Ioc.symm] with s hs hmem
      have hs' := hs.mp hmem
      have hnhds : Set.Icc u t ∈ 𝓝 s := Icc_mem_nhds hs'.1 hs'.2
      exact (((hm_deriv s (Set.Ioo_subset_Icc_self hs')).hasDerivAt hnhds).mul
        ((hg_deriv s (Set.Ioo_subset_Icc_self hs')).hasDerivAt hnhds)).deriv
    have hlin_eq : m t * g t - m u * g u = ∫ s in u..t, (m' s * g s + m s * g' s) :=
      hac_lin.integral_deriv_eq_sub.symm.trans (intervalIntegral.integral_congr_ae hae_lin)
    have hlin_int : IntervalIntegrable (fun s ↦ m' s * g s + m s * g' s) volume u t :=
      hac_lin.intervalIntegrable_deriv.congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).2 hae_lin)
    have hfn : (fun s ↦ m' s * signedPart ε (g s) +
          m s * ((Real.sign (g s) + ε) / 2) * g' s) =
        (fun s ↦ (1 / 2 : ℝ) * (m' s * |g s| + m s * Real.sign (g s) * g' s) +
          (ε / 2) * (m' s * g s + m s * g' s)) := by
      ext s; dsimp [signedPart]; ring
    rw [hfn]
    refine ⟨?_, (habs_int.const_mul (1 / 2)).add (hlin_int.const_mul (ε / 2))⟩
    rw [intervalIntegral.integral_add (habs_int.const_mul _) (hlin_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← habs_eq,
      ← hlin_eq]
    dsimp [signedPart]; ring

end SignedPartHelpers

/-! ### 2. Eventual and Global Sub-Capacity Link-Flow Bounds (Lemma 5) -/

section SubCapacityFlowBound

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
  [∀ u v, DecidableEq (Q u v)]

/-- Uniform sub-capacity link-flow threshold `\tilde{C}_e = φ_e(φ_e⁻¹(\overline{C}_e) + 1)`
associated with `(φ, h)` (independent of `η`, `ωLink`, `x₀`, `z₀`). -/
noncomputable def tildeC (φ : Link Q → ℝ → ℝ) {o d : V} {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) (e : Link Q) : ℝ :=
  φ e (invFlowDensity (φ e) (overlineC φ h e) + 1)

/-- Definitional expansion of `tildeC`. -/
theorem tildeC_def (φ : Link Q → ℝ → ℝ) {o d : V} {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) (e : Link Q) :
    tildeC φ h e = φ e (invFlowDensity (φ e) (overlineC φ h e) + 1) := by rfl

/-- `overlineC φ h e` is strictly below `tildeC φ h e` on every link `e`. -/
theorem overlineC_lt_tildeC (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V} {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) (e : Link Q) :
    overlineC φ h e < tildeC φ h e := by
  have hc := overlineC_mem_subCapacity φ h e
  have hlhs := (flow_apply_invFlowDensity hc).symm
  rw [tildeC_def]
  conv_lhs => rw [hlhs]
  exact IsFlowDensity.strictMonoOn (φ := φ e) (invFlowDensity_nonneg hc)
    (add_nonneg (invFlowDensity_nonneg hc) zero_le_one) (lt_add_one _)

/-- `tildeC φ h e` is strictly positive on every link `e`. -/
theorem tildeC_pos (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V} {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) (e : Link Q) :
    0 < tildeC φ h e :=
  (overlineC_pos φ h e).trans (overlineC_lt_tildeC φ h e)

/-- `tildeC φ h e` belongs to `subCapacity (linkCapacity (φ e))` on every link `e`. -/
theorem tildeC_mem_subCapacity (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V}
    {lam : ℝ} (h : AdmissiblePerturbation Q (netCap φ) o d lam) (e : Link Q) :
    tildeC φ h e ∈ subCapacity (linkCapacity (φ e)) := by
  rw [tildeC_def]
  exact mem_subCapacity_of_nonneg
    (add_nonneg (invFlowDensity_nonneg (overlineC_mem_subCapacity φ h e)) zero_le_one)

/-- Maximum inverse flow-density derivative `(φ_i'(φ_i⁻¹(\overline{C}_i)))⁻¹` across links. -/
noncomputable def maxInvDerivEq (φ : Link Q → ℝ → ℝ) {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (h : AdmissiblePerturbation Q (netCap φ) o d lam) : ℝ :=
  Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr (IsTrafficNetwork.nonempty_link (o := o) (d := d)))
    fun i ↦ (derivWithin (φ i) (Set.Ici 0) (invFlowDensity (φ i) (overlineC φ h i)))⁻¹

/-- Strict positivity `0 < maxInvDerivEq φ h`. -/
lemma maxInvDerivEq_pos (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V}
    [IsTrafficNetwork Q o d] {lam : ℝ} (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    0 < maxInvDerivEq φ h := by
  rw [maxInvDerivEq, Finset.lt_sup'_iff]
  obtain ⟨e₀⟩ := IsTrafficNetwork.nonempty_link (Q := Q) (o := o) (d := d)
  exact ⟨e₀, Finset.mem_univ e₀,
    inv_pos.mpr (derivWithin_pos_of_isFlowDensity
      (invFlowDensity_nonneg (overlineC_mem_subCapacity φ h e₀)))⟩

/-- Uniform inverse-derivative bound `(φ_i'(x_i^z))⁻¹ ≤ maxInvDerivEq φ h` whenever
`eqFlow Q o d z ≤ overlineC φ h`. -/
lemma inv_derivWithin_le_maxInvDerivEq {φ : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)]
    {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz_nn : ∀ γ, 0 ≤ z γ)
    (hle : ∀ e, eqFlow Q o d z e ≤ overlineC φ h e) (i : Link Q) :
    (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d z i))⁻¹ ≤ maxInvDerivEq φ h :=
  (inv_derivWithin_eqDensity_le (eqFlow_nonneg hz_nn i) (hle i)
    (overlineC_mem_subCapacity φ h i)).trans
    (Finset.le_sup'
      (fun j ↦ (derivWithin (φ j) (Set.Ici 0) (invFlowDensity (φ j) (overlineC φ h j)))⁻¹)
      (Finset.mem_univ i))

private noncomputable def minSecantSlope (φ : Link Q → ℝ → ℝ) {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (h : AdmissiblePerturbation Q (netCap φ) o d lam) : ℝ :=
  Finset.univ.inf'
    (Finset.univ_nonempty_iff.mpr (IsTrafficNetwork.nonempty_link (o := o) (d := d)))
    fun i ↦ derivWithin (φ i) (Set.Ici 0) (invFlowDensity (φ i) (overlineC φ h i) + 1)

private lemma minSecantSlope_pos (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V}
    [IsTrafficNetwork Q o d] {lam : ℝ} (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    0 < minSecantSlope φ h := by
  rw [minSecantSlope, Finset.lt_inf'_iff]
  exact fun i _ ↦ derivWithin_pos_of_isFlowDensity
    (add_nonneg (invFlowDensity_nonneg (overlineC_mem_subCapacity φ h i)) zero_le_one)

private lemma signedPart_flow_le_maxZeroSlope {φ : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)]
    {o d : V} [IsTrafficNetwork Q o d] {lam ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {x : EuclideanSpace ℝ (Link Q)} (hx : ∀ i, 0 ≤ x i)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam) (i : Link Q) :
    signedPart ε (flowVec φ x i - eqFlow Q o d z i) ≤
      maxZeroSlope φ o d * signedPart ε (x i - eqDensity φ o d z i) := by
  let u := x i - eqDensity φ o d z i
  let δ := flowVec φ x i - eqFlow Q o d z i
  have hsign : Real.sign u = Real.sign δ := by
    dsimp [u, δ]; rw [flowVec_apply]
    exact sign_sub_eqDensity_eq_sign_flow_sub (hx i)
      (eqFlow_mem_subCapacity_of_mem_feasiblePathPrefs hz i)
  have habs_le : |δ| ≤ maxZeroSlope φ o d * |u| := by
    dsimp [u, δ]; rw [flowVec_apply, ← flow_eqDensity_eq_eqFlow hz i]
    exact abs_flow_sub_le_maxZeroSlope o d (hx i) (eqDensity_nonneg hz i) i
  by_cases hpos : 0 < ε * u
  · have hpos_δ : 0 < ε * δ := by
      rcases hε with rfl | rfl
      · rw [one_mul] at hpos ⊢
        have hs := Real.sign_of_pos hpos; rw [hsign] at hs; exact pos_of_sign_eq_one hs
      · rw [neg_one_mul, neg_pos] at hpos ⊢
        have hs := Real.sign_of_neg hpos; rw [hsign] at hs; exact neg_of_sign_eq_neg_one hs
    have hu_eq : signedPart ε u = |u| := by
      dsimp [signedPart]
      rcases hε with rfl | rfl
      · rw [one_mul] at hpos ⊢; rw [abs_of_pos hpos]; ring
      · rw [neg_one_mul, neg_pos] at hpos; rw [abs_of_neg hpos]; ring
    have hδ_eq : signedPart ε δ = |δ| := by
      dsimp [signedPart]
      rcases hε with rfl | rfl
      · rw [one_mul] at hpos_δ ⊢; rw [abs_of_pos hpos_δ]; ring
      · rw [neg_one_mul, neg_pos] at hpos_δ; rw [abs_of_neg hpos_δ]; ring
    rw [hu_eq, hδ_eq]; exact habs_le
  · push Not at hpos
    have hnp_δ : ε * δ ≤ 0 := by
      by_contra hgt; push Not at hgt
      rcases hε with rfl | rfl
      · rw [one_mul] at hgt hpos
        have hs := Real.sign_of_pos hgt; rw [← hsign] at hs
        linarith [pos_of_sign_eq_one hs]
      · rw [neg_one_mul, neg_pos] at hgt
        rw [neg_one_mul] at hpos
        have hs := Real.sign_of_neg hgt; rw [← hsign] at hs
        linarith [neg_of_sign_eq_neg_one hs]
    have hδ0 : signedPart ε δ = 0 := by
      dsimp [signedPart]
      rcases hε with rfl | rfl
      · rw [one_mul] at hnp_δ ⊢; rw [abs_of_nonpos hnp_δ]; ring
      · rw [neg_one_mul] at hnp_δ; rw [abs_of_nonneg (by linarith)]; ring
    rw [hδ0]
    exact mul_nonneg (maxZeroSlope_pos φ o d).le (signedPart_nonneg hε u)

private lemma minSecantSlope_mul_le_signedPart_flow {φ : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)]
    {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {x : EuclideanSpace ℝ (Link Q)} (hx : ∀ i, 0 ≤ x i)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ feasiblePathPrefs Q (netCap φ) o d lam)
    (hle : ∀ e, eqFlow Q o d z e ≤ overlineC φ h e)
    {c : ℝ} (hc_pos : 0 < c) (hc_le1 : c ≤ 1) (j : Link Q)
    (hc_u : c ≤ signedPart ε (x j - eqDensity φ o d z j)) :
    minSecantSlope φ h * c ≤ signedPart ε (flowVec φ x j - eqFlow Q o d z j) := by
  let x_z : ℝ := eqDensity φ o d z j
  let x_star : ℝ := invFlowDensity (φ j) (overlineC φ h j)
  have hz_feas : z ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam := by
    rwa [netCap_def] at hz
  have hxz_nn : 0 ≤ x_z := eqDensity_nonneg hz_feas j
  have hxz_le : x_z ≤ x_star :=
    eqDensity_le_invFlowDensity
      (eqFlow_nonneg (((mem_pathSimplex_iff Q o d lam z).mp
        (((mem_feasiblePathPrefs_iff Q _ o d lam z).mp hz_feas).1)).1) j)
      (hle j) (overlineC_mem_subCapacity φ h j)
  have hφ_xz : φ j x_z = eqFlow Q o d z j := flow_eqDensity_eq_eqFlow hz_feas j
  have hκ_le : minSecantSlope φ h ≤ derivWithin (φ j) (Set.Ici 0) (x_star + 1) :=
    Finset.inf'_le _ (Finset.mem_univ j)
  have hsecant : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ x_star + 1 →
      minSecantSlope φ h * (b - a) ≤ φ j b - φ j a := by
    intro a b ha hab hb
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (φ j) hab
      ((IsFlowDensity.contDiffOn (φ := φ j)).continuousOn.mono fun _ hξ ↦ ha.trans hξ.1)
      fun ξ hξ ↦ (((IsFlowDensity.contDiffOn (φ := φ j)).differentiableOn (by norm_num)) ξ
        (ha.trans hξ.1.le)).differentiableAt
        (Ici_mem_nhds (lt_of_le_of_lt ha hξ.1)) |>.differentiableWithinAt
    have hξ_pos : 0 < ξ := lt_of_le_of_lt ha hξ.1
    have hd_eq : deriv (φ j) ξ = derivWithin (φ j) (Set.Ici 0) ξ :=
      (derivWithin_of_mem_nhds (Ici_mem_nhds hξ_pos)).symm
    have hd_ge : minSecantSlope φ h ≤ deriv (φ j) ξ :=
      hκ_le.trans <| hd_eq ▸
        (strictAntiOn_derivWithin_of_isFlowDensity (φ := φ j)).antitoneOn hξ_pos.le
          (add_nonneg (invFlowDensity_nonneg (overlineC_mem_subCapacity φ h j)) zero_le_one)
          (hξ.2.le.trans hb)
    rwa [hslope, le_div_iff₀ (sub_pos.mpr hab)] at hd_ge
  rcases hε with rfl | rfl
  · have hu_ge : c ≤ x j - x_z := by
      dsimp [signedPart] at hc_u
      have hpos : 0 < x j - x_z := by
        by_contra hnp; rw [abs_of_nonpos (not_lt.mp hnp)] at hc_u; linarith
      rw [one_mul, abs_of_pos hpos] at hc_u; linarith
    have hφ_ge : φ j (x_z + c) ≤ φ j (x j) :=
      (IsFlowDensity.strictMonoOn (φ := φ j)).monotoneOn (add_nonneg hxz_nn hc_pos.le) (hx j)
        (by linarith)
    have hmvt := hsecant (a := x_z) (b := x_z + c) hxz_nn (by linarith) (by linarith)
    have hδ_ge : minSecantSlope φ h * c ≤ flowVec φ x j - eqFlow Q o d z j := by
      rw [flowVec_apply, ← hφ_xz]; linarith
    dsimp [signedPart]
    linarith [le_abs_self (flowVec φ x j - eqFlow Q o d z j)]
  · have hu_ge : c ≤ x_z - x j := by
      dsimp [signedPart] at hc_u
      have hneg : x j - x_z < 0 := by
        by_contra hnn; rw [abs_of_nonneg (not_lt.mp hnn)] at hc_u; linarith
      rw [abs_of_neg hneg] at hc_u; linarith
    have hmvt := hsecant (a := x j) (b := x_z) (hx j) (by linarith) (hxz_le.trans (by linarith))
    have hδ_ge : minSecantSlope φ h * c ≤ eqFlow Q o d z j - flowVec φ x j := by
      rw [flowVec_apply, ← hφ_xz]
      nlinarith [(minSecantSlope_pos φ h).le]
    dsimp [signedPart]
    linarith [neg_abs_le (flowVec φ x j - eqFlow Q o d z j)]

private noncomputable def eta1Star {o d : V} [IsTrafficNetwork Q o d]
    (φ : Link Q → ℝ → ℝ) {lam : ℝ} (h : AdmissiblePerturbation Q (netCap φ) o d lam) : ℝ :=
  let E_nat : ℕ := Fintype.card (Link Q)
  let E : ℝ := E_nat
  let B : ℝ := (max (Fintype.card V) E_nat : ℝ)
  let L₀ : ℝ := maxZeroSlope φ o d
  let ℓ : ℝ := maxInvDerivEq φ h
  let κ : ℝ := minSecantSlope φ h
  let θ_pers : ℝ := Real.exp (- L₀ * (E + 1))
  let ρ : ℝ := min (1 / 2) ((B⁻¹ * κ * (θ_pers / 2)) / (4 * E * (1 + L₀)))
  let α_E : ℝ := (4 * E)⁻¹ * ρ ^ E_nat
  let μ_E : ℝ := min ((θ_pers / 2) * α_E) ((1 / 2) * (B⁻¹ * κ * (θ_pers / 2) * α_E))
  min (μ_E / (8 * (lam + 1) * ℓ * E * (E + 1))) (1 / (8 * (lam + 1) * ℓ * E * (E + 1)))

private lemma eta1Star_pos {o d : V} [IsTrafficNetwork Q o d]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 ≤ lam)
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    0 < eta1Star φ h := by
  dsimp only [eta1Star]
  have hE : (0 : ℝ) < Fintype.card (Link Q) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (IsTrafficNetwork.nonempty_link (o := o) (d := d)))
  have hB : (0 : ℝ) < (max (Fintype.card V) (Fintype.card (Link Q)) : ℝ) :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨o⟩)).trans_le
      (le_max_left (Fintype.card V : ℝ) (Fintype.card (Link Q) : ℝ))
  have hL₀ : 0 < maxZeroSlope φ o d := maxZeroSlope_pos φ o d
  have hℓ : 0 < maxInvDerivEq φ h := maxInvDerivEq_pos φ h
  have hκ : 0 < minSecantSlope φ h := minSecantSlope_pos φ h
  have hθ : 0 < Real.exp (- maxZeroSlope φ o d * ((Fintype.card (Link Q) : ℝ) + 1)) :=
    Real.exp_pos _
  have hρ : 0 < min (1 / 2 : ℝ)
      (((max (Fintype.card V) (Fintype.card (Link Q)) : ℝ)⁻¹ * minSecantSlope φ h *
        (Real.exp (- maxZeroSlope φ o d * ((Fintype.card (Link Q) : ℝ) + 1)) / 2)) /
        (4 * (Fintype.card (Link Q) : ℝ) * (1 + maxZeroSlope φ o d))) :=
    lt_min (by norm_num) (by positivity)
  have hlam1 : 0 < lam + 1 := by linarith
  exact lt_min (by positivity) (by positivity)

section CyclicLemma5Proof

variable [DecidableEq V]

private lemma neg_gradW_x_dot_flowDrift_eq {φ : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)]
    {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    {x : EuclideanSpace ℝ (Link Q)} (hx : ∀ i, 0 ≤ x i)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam) :
    let y := flowVec φ x;
    let δ : Link Q → ℝ := fun i ↦ y i - eqFlow Q o d z i;
    let σ : Link Q → ℝ := fun i ↦ Real.sign (x i - eqDensity φ o d z i);
    - gradWXDot φ o d x (flowDrift Q o d lam y z) z =
      (∑ j ∈ inLinks Q d, |δ j|) +
        ∑ j ∈ Finset.univ.filter (fun e : Link Q ↦ e.2.1 ≠ d),
          ∑ i ∈ outLinks Q j.2.1, localChoice Q o d z i * (|δ j| - σ i * δ j) := by
  intro y δ σ
  have hz_sim := ((mem_feasiblePathPrefs_iff Q _ o d lam z).mp hz).1
  have hσ_eq : ∀ i : Link Q, σ i = Real.sign (δ i) := fun i ↦ by
    dsimp [σ, δ, y]; rw [flowVec_apply]
    exact sign_sub_eqDensity_eq_sign_flow_sub (hx i)
      (eqFlow_mem_subCapacity_of_mem_feasiblePathPrefs hz i)
  have hdrift : ∀ i : Link Q,
      flowDrift Q o d lam y z i =
        localChoice Q o d z i * (∑ k ∈ inLinks Q i.1, δ k) - δ i := fun i ↦ by
    have hfix := localChoice_mul_inflow_eq_eqFlow hz_sim i
    dsimp [δ]; rw [flowDrift_apply, Finset.sum_sub_distrib]; linear_combination hfix
  have hgrad : gradWXDot φ o d x (flowDrift Q o d lam y z) z =
      (∑ i : Link Q, ∑ j ∈ inLinks Q i.1, localChoice Q o d z i * (σ i * δ j)) -
        ∑ j : Link Q, |δ j| := by
    rw [gradW_x_dot_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change σ i * flowDrift Q o d lam y z i = _
    rw [hdrift i, mul_sub, Finset.mul_sum, Finset.mul_sum, show σ i * δ i = |δ i| by
      rw [hσ_eq i, sign_mul_self]]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hswap : (∑ i : Link Q, ∑ j ∈ inLinks Q i.1, localChoice Q o d z i * (σ i * δ j)) =
      ∑ j : Link Q, ∑ i ∈ outLinks Q j.2.1, localChoice Q o d z i * (σ i * δ j) := by
    simp_rw [inLinks_def, outLinks_def, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i.1 = j.2.1
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hgrad, hswap]
  have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun e : Link Q ↦ e.2.1 = d)
    (fun j ↦ |δ j| - ∑ i ∈ outLinks Q j.2.1, localChoice Q o d z i * (σ i * δ j))).symm
  rw [show - ((∑ j : Link Q, ∑ i ∈ outLinks Q j.2.1, localChoice Q o d z i * (σ i * δ j)) -
      ∑ j : Link Q, |δ j|) =
      ∑ j : Link Q, (|δ j| - ∑ i ∈ outLinks Q j.2.1, localChoice Q o d z i * (σ i * δ j)) by
    rw [neg_sub, Finset.sum_sub_distrib], hpart]
  congr 1
  · rw [← inLinks_def]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [mem_inLinks_iff.mp hj, outLinks_sink_eq_empty (o := o), Finset.sum_empty, sub_zero]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne := outLinks_nonempty_of_ne_sink (o := o) (Finset.mem_filter.mp hj).2
      (Or.inr ⟨j, Or.inr rfl⟩)
    conv_lhs =>
      rw [show |δ j| = ∑ i ∈ outLinks Q j.2.1, localChoice Q o d z i * |δ j| by
        rw [← Finset.sum_mul, sum_outLinks_localChoice z hne, one_mul]]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_subset_inLinks_dissipation_le {φ : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)]
    {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    {x : EuclideanSpace ℝ (Link Q)} (hx : ∀ i, 0 ≤ x i)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam)
    (S : Finset (Link Q)) :
    let y := flowVec φ x;
    let δ : Link Q → ℝ := fun i ↦ y i - eqFlow Q o d z i;
    let σ : Link Q → ℝ := fun i ↦ Real.sign (x i - eqDensity φ o d z i);
    (∑ i ∈ S, ∑ k ∈ inLinks Q i.1, localChoice Q o d z i * (|δ k| - σ i * δ k)) ≤
      - gradWXDot φ o d x (flowDrift Q o d lam y z) z := by
  intro y δ σ
  have hz_nn : ∀ γ, 0 ≤ z γ :=
    ((mem_pathSimplex_iff Q o d lam z).mp (((mem_feasiblePathPrefs_iff Q _ o d lam z).mp hz).1)).1
  have hterm_nn : ∀ i j : Link Q, 0 ≤ localChoice Q o d z i * (|δ j| - σ i * δ j) := fun i j ↦
    mul_nonneg (localChoice_nonneg hz_nn i) (sub_nonneg.mpr (sign_mul_le_abs' _ _))
  rw [neg_gradW_x_dot_flowDrift_eq hx hz]
  have hswap : (∑ i ∈ S, ∑ k ∈ inLinks Q i.1, localChoice Q o d z i * (|δ k| - σ i * δ k)) =
      ∑ j : Link Q, ∑ i ∈ (outLinks Q j.2.1).filter (fun e ↦ e ∈ S),
        localChoice Q o d z i * (|δ j| - σ i * δ j) := by
    simp_rw [inLinks_def, outLinks_def, Finset.filter_filter, Finset.sum_filter]
    trans ∑ i : Link Q, if i ∈ S then ∑ k : Link Q,
        if k.2.1 = i.1 then localChoice Q o d z i * (|δ k| - σ i * δ k) else 0 else 0
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    · trans ∑ i : Link Q, ∑ k : Link Q,
          if i ∈ S ∧ k.2.1 = i.1 then localChoice Q o d z i * (|δ k| - σ i * δ k) else 0
      · exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ S <;> simp [hi]
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          simp only [and_comm, eq_comm]
  have hrestrict : (∑ j : Link Q, ∑ i ∈ (outLinks Q j.2.1).filter (fun e ↦ e ∈ S),
        localChoice Q o d z i * (|δ j| - σ i * δ j)) =
      ∑ j ∈ Finset.univ.filter (fun e : Link Q ↦ e.2.1 ≠ d),
        ∑ i ∈ (outLinks Q j.2.1).filter (fun e ↦ e ∈ S),
          localChoice Q o d z i * (|δ j| - σ i * δ j) := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    intro j _ hj_not
    have hjd : j.2.1 = d := by
      by_contra hne; exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    rw [hjd, outLinks_sink_eq_empty (o := o), Finset.filter_empty, Finset.sum_empty]
  rw [hswap, hrestrict]
  have hle_second : (∑ j ∈ Finset.univ.filter (fun e : Link Q ↦ e.2.1 ≠ d),
        ∑ i ∈ (outLinks Q j.2.1).filter (fun e ↦ e ∈ S),
          localChoice Q o d z i * (|δ j| - σ i * δ j)) ≤
      ∑ j ∈ Finset.univ.filter (fun e : Link Q ↦ e.2.1 ≠ d),
        ∑ i ∈ outLinks Q j.2.1, localChoice Q o d z i * (|δ j| - σ i * δ j) :=
    Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦ hterm_nn i j
  linarith [Finset.sum_nonneg fun j (_ : j ∈ inLinks Q d) ↦ abs_nonneg (δ j)]

/-- Along a closed-loop trajectory `(x, z)` with `eqFlow Q o d (z s) ≤ overlineC φ h` on `[a, b]`,
the density error `r ↦ x r i - eqDensity φ o d (z r) i` is differentiable within `[a, b]` with
uniformly bounded derivative. -/
lemma u_vec_hasDeriv_and_bdd {o d : V} [IsTrafficNetwork Q o d]
    {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)] {lam η : ℝ}
    {h : AdmissiblePerturbation Q (netCap φ) o d lam}
    {x₀ : EuclideanSpace ℝ (Link Q)} {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    {x : ℝ → EuclideanSpace ℝ (Link Q)} {z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z)
    {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b)
    (h_ov : ∀ s ∈ Set.Icc a b, ∀ e, eqFlow Q o d (z s) e ≤ overlineC φ h e) (i : Link Q) :
    let z' : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d) := fun s ↦
      η • (perturbedBR h (latencyVec φ (flowVec φ (x s)))
        (decentralizedPolicy ωLink (flowVec φ (x s))) - z s);
    let u' : ℝ → ℝ := fun s ↦ flowDrift Q o d lam (flowVec φ (x s)) (z s) i -
      (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ * eqFlow Q o d (z' s) i;
    (∀ s ∈ Set.Icc a b,
      HasDerivWithinAt (fun r ↦ x r i - eqDensity φ o d (z r) i) (u' s) (Set.Icc a b) s) ∧
      ∃ C, ∀ s ∈ Set.Icc a b, |u' s| ≤ C := by
  intro z' u'
  have hz_feas : ∀ r ∈ Set.Icc a b,
      z r ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam := fun r hr ↦ by
    simpa [netCap_def] using htraj.z_mem_feasiblePathPrefs (ha.trans hr.1)
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · obtain ⟨hdx, hdz⟩ := htraj.hasDerivWithinAt_Icc ha hs
    have hdxi : HasDerivWithinAt (fun r ↦ x r i)
        (flowDrift Q o d lam (flowVec φ (x s)) (z s) i) (Set.Icc a b) s := by
      simpa [Function.comp_def] using
        HasFDerivWithinAt.hasDerivWithinAt
          ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt s hdx)
    exact hdxi.sub (hasDerivWithinAt_eqDensity_comp hs hz_feas hdz i)
  · have hx'_cont : ContinuousOn
        (fun s ↦ flowDrift Q o d lam (flowVec φ (x s)) (z s) i) (Set.Icc a b) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
        (htraj.continuousOn_deriv_x.mono fun _ (hs : _ ∈ Set.Icc a b) ↦ ha.trans hs.1)
    obtain ⟨Cx, hCx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx'_cont
    have hF_sim : ∀ s, perturbedBR h (latencyVec φ (flowVec φ (x s)))
        (decentralizedPolicy ωLink (flowVec φ (x s))) ∈ pathSimplex Q o d lam :=
      fun _ ↦ h.dom_subset_pathSimplex (perturbedBR_mem_dom h _ _)
    have hlam_nn : 0 ≤ lam := ((mem_pathSimplex_iff Q o d lam _).mp (hF_sim a)).2 ▸
      Finset.sum_nonneg fun γ _ ↦ ((mem_pathSimplex_iff Q o d lam _).mp (hF_sim a)).1 γ
    refine ⟨max Cx 0 + maxInvDerivEq φ h * (2 * lam * |η|), fun s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := ha.trans hs.1
    have hinv_nn : 0 ≤ (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ :=
      (inv_pos.mpr (derivWithin_pos_of_isFlowDensity (eqDensity_nonneg (hz_feas s hs) i))).le
    have hinv_le : (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ ≤
        maxInvDerivEq φ h :=
      inv_derivWithin_le_maxInvDerivEq h (fun γ ↦ (htraj.z_pos hs0 γ).le) (h_ov s hs) i
    have heq_le : |eqFlow Q o d (z' s) i| ≤ 2 * lam * |η| := by
      dsimp [z']; rw [map_smul, PiLp.smul_apply, smul_eq_mul, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg η)
      have hz_sim := htraj.z_mem_pathSimplex hs0
      rw [map_sub, PiLp.sub_apply]
      exact abs_sub_le_iff.mpr
        ⟨by linarith [eqFlow_le_lam (hF_sim s) i,
            eqFlow_nonneg (((mem_pathSimplex_iff Q o d lam _).mp hz_sim).1) i],
          by linarith [eqFlow_le_lam hz_sim i,
            eqFlow_nonneg (((mem_pathSimplex_iff Q o d lam _).mp (hF_sim s)).1) i]⟩
    have hx_b : |flowDrift Q o d lam (flowVec φ (x s)) (z s) i| ≤ max Cx 0 :=
      (Real.norm_eq_abs _ ▸ hCx s hs).trans (le_max_left Cx 0)
    have hp_b : |(derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ *
          eqFlow Q o d (z' s) i| ≤ maxInvDerivEq φ h * (2 * lam * |η|) := by
      rw [abs_mul, abs_of_nonneg hinv_nn]
      exact mul_le_mul hinv_le heq_le (abs_nonneg _) (maxInvDerivEq_pos φ h).le
    exact (abs_sub _ _).trans (add_le_add hx_b hp_b)

/-- **Lemma 5 (label: `limitatezzay`, uniform eventual sub-capacity link-flow and $\ell_1$
Lyapunov bound)**: on any (possibly cyclic) multigraph traffic network with `0 ≤ lam`, there exists
`η₁_star > 0` (independent of `ωLink`, `x₀`, `z₀`) such that for every `0 < η < η₁_star`, any
`t₀ ≥ 0` above which `eqFlow Q o d (z t) e ≤ overlineC φ h e`, and every closed-loop trajectory
`(x, z)`, there exists `t₁ ≥ t₀` such that `lyapW φ o d (x t) (z t) ≤ 1` and
`flowVec φ (x t) e ≤ tildeC φ h e` for all `t ≥ t₁` and all links `e`. -/
theorem lemma_limitatezzay {o d : V} [IsTrafficNetwork Q o d]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 ≤ lam)
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    ∃ η₁_star > (0 : ℝ), ∀ {η : ℝ}, 0 < η → η < η₁_star →
      ∀ {t₀ : ℝ}, 0 ≤ t₀ →
      ∀ (ωLink : Link Q → ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Link Q))
        (z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d))
        (x : ℝ → EuclideanSpace ℝ (Link Q))
        (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
        IsClosedLoopTraj φ ωLink h η x₀ z₀ x z →
        (∀ t ≥ t₀, ∀ e : Link Q, eqFlow Q o d (z t) e ≤ overlineC φ h e) →
        ∃ t₁ ≥ t₀, ∀ t ≥ t₁,
          lyapW φ o d (x t) (z t) ≤ 1 ∧ ∀ e : Link Q, flowVec φ (x t) e ≤ tildeC φ h e := by
  refine ⟨eta1Star φ h, eta1Star_pos φ hlam h,
    fun {η} hη hη_lt {t₀} ht₀ ωLink x₀ z₀ x z htraj ht₀_bound ↦ ?_⟩
  let E_nat : ℕ := Fintype.card (Link Q)
  have hE_pos : 0 < E_nat :=
    Fintype.card_pos_iff.mpr (IsTrafficNetwork.nonempty_link (o := o) (d := d))
  let E : ℝ := E_nat
  have hE1 : 1 ≤ E := Nat.one_le_cast.mpr hE_pos
  let B : ℝ := (max (Fintype.card V) E_nat : ℝ)
  have hB1 : 1 ≤ B := by
    dsimp only [B]
    exact (Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨o⟩)).trans
      (le_max_left (Fintype.card V : ℝ) (E_nat : ℝ))
  have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  let L₀ : ℝ := maxZeroSlope φ o d
  have hL₀_pos : 0 < L₀ := maxZeroSlope_pos φ o d
  let ℓ : ℝ := maxInvDerivEq φ h
  have hℓ_pos : 0 < ℓ := maxInvDerivEq_pos φ h
  let κ : ℝ := minSecantSlope φ h
  have hκ_pos : 0 < κ := minSecantSlope_pos φ h
  let ΔT : ℝ := E + 1
  have hΔT_pos : 0 < ΔT := by dsimp [ΔT]; positivity
  let θ_pers : ℝ := Real.exp (- L₀ * ΔT)
  have hθ_pos : 0 < θ_pers := Real.exp_pos _
  let ρ : ℝ := min (1 / 2) ((B⁻¹ * κ * (θ_pers / 2)) / (4 * E * (1 + L₀)))
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ_le_half : ρ ≤ 1 / 2 := min_le_left _ _
  let α : ℕ → ℝ := fun m ↦ (4 * E)⁻¹ * ρ ^ m
  have hα_pos : ∀ m, 0 < α m := fun m ↦ by dsimp [α]; positivity
  have hα_le1 : ∀ m, α m ≤ 1 := fun m ↦
    (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hρ_pos.le (hρ_le_half.trans (by norm_num)))).trans
      (inv_le_one_of_one_le₀ (by linarith))
  have hα_anti : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → α m₂ ≤ α m₁ := fun hm ↦
    mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hρ_pos.le (hρ_le_half.trans (by norm_num)) hm) (by positivity)
  let μ_E : ℝ := min ((θ_pers / 2) * α E_nat) ((1 / 2) * (B⁻¹ * κ * (θ_pers / 2) * α E_nat))
  have hμ_pos : 0 < μ_E := lt_min (by positivity) (by positivity)
  have hη_bound_μ : 2 * lam * ℓ * E * ΔT * η < μ_E / 4 := by
    have hmul := (lt_div_iff₀ (show 0 < 8 * (lam + 1) * ℓ * E * ΔT by positivity)).mp
      (hη_lt.trans_le (min_le_left _ _))
    nlinarith [show 0 ≤ 2 * ℓ * E * ΔT * η by positivity]
  have hη_bound_quarter : 2 * lam * ℓ * E * ΔT * η < 1 / 4 := by
    have hmul := (lt_div_iff₀ (show 0 < 8 * (lam + 1) * ℓ * E * ΔT by positivity)).mp
      (hη_lt.trans_le (min_le_right _ _))
    nlinarith [show 0 ≤ 2 * ℓ * E * ΔT * η by positivity]
  let F_br : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d) := fun s ↦
    perturbedBR h (latencyVec φ (flowVec φ (x s))) (decentralizedPolicy ωLink (flowVec φ (x s)))
  let z' : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d) := fun s ↦ η • (F_br s - z s)
  let x' : ℝ → EuclideanSpace ℝ (Link Q) := fun s ↦ flowDrift Q o d lam (flowVec φ (x s)) (z s)
  let u_vec : Link Q → ℝ → ℝ := fun i s ↦ x s i - eqDensity φ o d (z s) i
  let u' : Link Q → ℝ → ℝ := fun i s ↦ x' s i -
    (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ * eqFlow Q o d (z' s) i
  let D_W : ℝ → ℝ := fun s ↦ - gradWXDot φ o d (x s) (x' s) (z s)
  have hz_feas : ∀ s ≥ 0, z s ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam :=
    fun s hs ↦ by simpa [netCap_def] using htraj.z_mem_feasiblePathPrefs hs
  have hDW_nn : ∀ s ≥ 0, 0 ≤ D_W s := fun s hs ↦ by
    dsimp [D_W, x']; rw [flowVec_def]
    exact neg_nonneg.mpr (gradW_x_dot_flowDrift_nonpos (htraj.x_nonneg hs) (hz_feas s hs))
  have hDW_int : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable D_W volume a b := fun a b ha hab ↦ by
    have hsub : Set.Icc a b ⊆ Set.Ici 0 := fun _ hs ↦ ha.trans hs.1
    have hint := intervalIntegrable_gradWeightedW_x_dot (fun _ : Link Q ↦ (1 : ℝ)) hab
      (htraj.continuousOn_x.mono hsub) (htraj.continuousOn_deriv_x.mono hsub)
      (htraj.continuousOn_z.mono hsub) fun s hs ↦ hz_feas s (hsub hs)
    simp_rw [gradWeightedW_x_dot_one] at hint
    dsimp only [D_W, x']
    exact hint.neg
  have hslow_le : ∀ s ≥ t₀, ∀ i : Link Q,
      |(derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ * eqFlow Q o d (z' s) i| ≤
        2 * lam * ℓ * η := by
    intro s hs i
    have hs0 : 0 ≤ s := ht₀.trans hs
    have hinv_nn : 0 ≤ (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ :=
      (inv_pos.mpr (derivWithin_pos_of_isFlowDensity (eqDensity_nonneg (hz_feas s hs0) i))).le
    have hinv_le := inv_derivWithin_le_maxInvDerivEq h (fun γ ↦ (htraj.z_pos hs0 γ).le)
      (ht₀_bound s hs) i
    have hF_sim : F_br s ∈ pathSimplex Q o d lam := h.dom_subset_pathSimplex
      (perturbedBR_mem_dom h (latencyVec φ (flowVec φ (x s)))
        (decentralizedPolicy ωLink (flowVec φ (x s))))
    have hz_sim := htraj.z_mem_pathSimplex hs0
    have hF_le : eqFlow Q o d (F_br s) i ≤ lam := eqFlow_le_lam hF_sim i
    have hF_nn : 0 ≤ eqFlow Q o d (F_br s) i :=
      eqFlow_nonneg (((mem_pathSimplex_iff Q o d lam _).mp hF_sim).1) i
    have hz_le : eqFlow Q o d (z s) i ≤ lam := eqFlow_le_lam hz_sim i
    have hz_nn : 0 ≤ eqFlow Q o d (z s) i :=
      eqFlow_nonneg (((mem_pathSimplex_iff Q o d lam _).mp hz_sim).1) i
    have heq_le : |eqFlow Q o d (z' s) i| ≤ 2 * lam * η := by
      dsimp [z']; rw [map_smul, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hη, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hη.le
      rw [map_sub, PiLp.sub_apply]
      exact abs_sub_le_iff.mpr
        ⟨by linarith only [hF_le, hz_nn, hlam], by linarith only [hz_le, hF_nn, hlam]⟩
    rw [abs_mul, abs_of_nonneg hinv_nn]
    exact (mul_le_mul hinv_le heq_le (abs_nonneg _) hℓ_pos.le).trans_eq (by ring)
  have hW_int_bound : ∀ a b, t₀ ≤ a → a ≤ b →
      lyapW φ o d (x b) (z b) - lyapW φ o d (x a) (z a) ≤
        - (∫ s in a..b, D_W s) + 2 * lam * ℓ * E * (b - a) * η := by
    intro a b ha hab
    have hcoord : ∀ i : Link Q,
        |u_vec i b| - |u_vec i a| = (∫ s in a..b, Real.sign (u_vec i s) * u' i s) ∧
          IntervalIntegrable (fun s ↦ Real.sign (u_vec i s) * u' i s) volume a b := fun i ↦ by
      obtain ⟨hd, hbdd⟩ := u_vec_hasDeriv_and_bdd (ωLink := ωLink) htraj (ht₀.trans ha) hab
        (fun s hs ↦ ht₀_bound s (ha.trans hs.1)) i
      simpa only [one_mul, zero_mul, zero_add] using mul_abs_sub_eq_integral hab
        (fun _ _ ↦ zero_le_one) ⟨0, fun _ _ ↦ by simp⟩
        (fun s _ ↦ hasDerivWithinAt_const s _ 1) hbdd hd
    rw [lyapW_def, lyapW_def, ← Finset.sum_sub_distrib]
    have hsum_eq : ∑ i : Link Q, (|u_vec i b| - |u_vec i a|) =
        ∫ s in a..b, ∑ i : Link Q, Real.sign (u_vec i s) * u' i s :=
      (Finset.sum_congr rfl fun i _ ↦ (hcoord i).1).trans
        (intervalIntegral.integral_finsetSum fun i _ ↦ (hcoord i).2).symm
    change ∑ i : Link Q, (|u_vec i b| - |u_vec i a|) ≤ _
    rw [hsum_eq]
    have hlhs_int := intervalIntegrable_finsetSum' Finset.univ fun i _ ↦ (hcoord i).2
    have hneg_int : IntervalIntegrable (fun s ↦ - D_W s) volume a b :=
      (hDW_int a b (ht₀.trans ha) hab).neg
    have hrhs_int := hneg_int.add (intervalIntegrable_const (c := 2 * lam * ℓ * E * η))
    have hmono := intervalIntegral.integral_mono_on hab hlhs_int hrhs_int fun s hs ↦ by
      change (∑ i : Link Q, Real.sign (u_vec i s) * u' i s) ≤ - D_W s + 2 * lam * ℓ * E * η
      have hsplit : (∑ i : Link Q, Real.sign (u_vec i s) * u' i s) =
          gradWXDot φ o d (x s) (x' s) (z s) +
            ∑ i : Link Q, (- Real.sign (u_vec i s)) *
              ((derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ *
                eqFlow Q o d (z' s) i) := by
        rw [gradW_x_dot_def, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp [u', u_vec]; ring
      rw [hsplit]
      have hp_sum : (∑ i : Link Q, (- Real.sign (u_vec i s)) *
            ((derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ *
              eqFlow Q o d (z' s) i)) ≤ 2 * lam * ℓ * E * η := by
        calc (∑ i : Link Q, _) ≤ ∑ _ : Link Q, 2 * lam * ℓ * η := Finset.sum_le_sum fun i _ ↦ by
              rw [← Real.sign_neg]
              exact (sign_mul_le_abs' _ _).trans (hslow_le s (ha.trans hs.1) i)
          _ = (E_nat : ℝ) * (2 * lam * ℓ * η) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
          _ = 2 * lam * ℓ * E * η := by dsimp [E]; ring
      dsimp only [D_W] at *; linarith only [hp_sum]
    rw [intervalIntegral.integral_add hneg_int intervalIntegrable_const,
      intervalIntegral.integral_neg, intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith only [hmono]
  have hpart_ring : ∀ (ε : ℝ) (s : ℝ) (hs : 0 ≤ s) (i : Link Q),
      let δ : Link Q → ℝ := fun k ↦ flowVec φ (x s) k - eqFlow Q o d (z s) k;
      let σ_i := Real.sign (u_vec i s);
      ((σ_i + ε) / 2) * (x' s i) =
        localChoice Q o d (z s) i * (∑ k ∈ inLinks Q i.1, signedPart ε (δ k)) -
          signedPart ε (δ i) -
          (1 / 2) * ∑ k ∈ inLinks Q i.1, localChoice Q o d (z s) i * (|δ k| - σ_i * δ k) := by
    intro ε s hs i δ σ_i
    have hdrift : x' s i = localChoice Q o d (z s) i * (∑ k ∈ inLinks Q i.1, δ k) - δ i := by
      dsimp [x', δ]; rw [flowDrift_apply, Finset.sum_sub_distrib]
      linear_combination localChoice_mul_inflow_eq_eqFlow (htraj.z_mem_pathSimplex hs) i
    have hσ_eq : σ_i = Real.sign (δ i) := by
      dsimp [σ_i, u_vec, δ]; rw [flowVec_apply]
      exact sign_sub_eqDensity_eq_sign_flow_sub (htraj.x_nonneg hs i)
        (eqFlow_mem_subCapacity_of_mem_feasiblePathPrefs (hz_feas s hs) i)
    have hself : σ_i * δ i = |δ i| := by rw [hσ_eq, sign_mul_self]
    rw [hdrift]
    have hsum_k : localChoice Q o d (z s) i * (∑ k ∈ inLinks Q i.1, signedPart ε (δ k)) -
        (1 / 2) * (∑ k ∈ inLinks Q i.1, localChoice Q o d (z s) i * (|δ k| - σ_i * δ k)) =
        ((σ_i + ε) / 2) * (localChoice Q o d (z s) i * ∑ k ∈ inLinks Q i.1, δ k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp [signedPart]; ring
    dsimp [signedPart, δ] at hself hsum_k ⊢
    linear_combination - hsum_k - ((1 : ℝ) / 2) * hself
  have hhalf_DW : ∀ {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {u : ℝ} (hu : t₀ ≤ u),
      (1 / 4 : ℝ) ≤ (∑ i : Link Q, signedPart ε (u_vec i u)) →
      μ_E / 2 ≤ ∫ s in u..(u + ΔT), D_W s := by
    intro ε hε u hu hsum_quarter
    have habs_factor : ∀ r : ℝ, |(Real.sign r + ε) / 2| ≤ 1 := fun r ↦ by
      rw [abs_div, Nat.abs_ofNat, div_le_one (by norm_num)]
      rcases hε with rfl | rfl
      · exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [abs_sign_le_one' r])
      · exact (abs_add_le _ _).trans (by rw [abs_neg, abs_one]; linarith only [abs_sign_le_one' r])
    by_contra hDW_small
    push Not at hDW_small
    have hpers : ∀ i : Link Q, ∀ r τ, u ≤ r → r ≤ τ → τ ≤ u + ΔT →
        θ_pers * signedPart ε (u_vec i r) - (1 / 2) * (∫ s in u..(u + ΔT), D_W s) -
          2 * lam * ℓ * ΔT * η ≤ signedPart ε (u_vec i τ) := by
      intro i r τ hur hrτ hτu
      have hr0 : 0 ≤ r := ht₀.trans (hu.trans hur)
      let m_fn : ℝ → ℝ := fun s ↦ Real.exp (L₀ * (s - r))
      let m'_fn : ℝ → ℝ := fun s ↦ L₀ * m_fn s
      obtain ⟨hu_d, hu_b⟩ := u_vec_hasDeriv_and_bdd (ωLink := ωLink) htraj hr0 hrτ
        (fun s hs ↦ ht₀_bound s (hu.trans (hur.trans hs.1))) i
      have hm_d : ∀ s ∈ Set.Icc r τ, HasDerivWithinAt m_fn (m'_fn s) (Set.Icc r τ) s :=
        fun s _ ↦ (hasDerivAt_exp_mul_sub L₀ r s).hasDerivWithinAt
      have hm_b : ∃ C, ∀ s ∈ Set.Icc r τ, |m'_fn s| ≤ C :=
        ⟨L₀ * Real.exp (L₀ * (τ - r)), fun s hs ↦ by
          dsimp [m'_fn, m_fn]; rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [hs.2]) hL₀_pos.le))
            hL₀_pos.le⟩
      obtain ⟨heq_p, hint_p⟩ := mul_signedPart_sub_eq_integral ε hrτ
        (fun _ _ ↦ (Real.exp_pos _).le) hm_b hm_d hu_b hu_d
      have hexp_le : ∀ s ∈ Set.Icc r τ, m_fn s ≤ m_fn τ := fun s hs ↦
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [hs.2]) hL₀_pos.le)
      have hrhs_int : IntervalIntegrable
          (fun s ↦ m_fn τ * (- (1 / 2) * D_W s - 2 * lam * ℓ * η)) volume r τ :=
        (((hDW_int r τ hr0 hrτ).const_mul (- (1 / 2))).sub
          intervalIntegrable_const).const_mul (m_fn τ)
      have hge_int := intervalIntegral.integral_mono_on hrτ hrhs_int hint_p fun s hs ↦ by
        have hs0 : 0 ≤ s := hr0.trans hs.1
        have hz_nn : ∀ γ, 0 ≤ z s γ := fun γ ↦ (htraj.z_pos hs0 γ).le
        have hfast := hpart_ring ε s hs0 i
        have hdiss : ∑ k ∈ inLinks Q i.1, localChoice Q o d (z s) i *
            (|flowVec φ (x s) k - eqFlow Q o d (z s) k| -
              Real.sign (u_vec i s) * (flowVec φ (x s) k - eqFlow Q o d (z s) k)) ≤ D_W s := by
          have hd := sum_subset_inLinks_dissipation_le (htraj.x_nonneg hs0) (hz_feas s hs0) {i}
          dsimp only [D_W, x', u_vec]
          simpa only [Finset.sum_singleton] using hd
        have hlip_i := signedPart_flow_le_maxZeroSlope hε (htraj.x_nonneg hs0) (hz_feas s hs0) i
        have hin_nn : 0 ≤ localChoice Q o d (z s) i *
            ∑ k ∈ inLinks Q i.1, signedPart ε (flowVec φ (x s) k - eqFlow Q o d (z s) k) :=
          mul_nonneg (localChoice_nonneg hz_nn i)
            (Finset.sum_nonneg fun _ _ ↦ signedPart_nonneg hε _)
        have hslow_i : - (((Real.sign (u_vec i s) + ε) / 2) *
              ((derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ *
                eqFlow Q o d (z' s) i)) ≥ - (2 * lam * ℓ * η) := by
          have habs : |((Real.sign (u_vec i s) + ε) / 2) *
              ((derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ *
                eqFlow Q o d (z' s) i)| ≤ 2 * lam * ℓ * η := by
            rw [abs_mul]
            exact (mul_le_mul (habs_factor _) (hslow_le s (hu.trans (hur.trans hs.1)) i)
              (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          linarith only [le_abs_self (((Real.sign (u_vec i s) + ε) / 2) *
            ((derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ *
              eqFlow Q o d (z' s) i)), habs]
        have hbrack : - (1 / 2) * D_W s - 2 * lam * ℓ * η ≤
            L₀ * signedPart ε (u_vec i s) + ((Real.sign (u_vec i s) + ε) / 2) * u' i s := by
          have hexp_u' : ((Real.sign (u_vec i s) + ε) / 2) * u' i s =
              ((Real.sign (u_vec i s) + ε) / 2) * x' s i -
                ((Real.sign (u_vec i s) + ε) / 2) *
                  ((derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ *
                    eqFlow Q o d (z' s) i) := by
            dsimp [u']; ring
          dsimp only at hfast
          dsimp only [u_vec] at hlip_i hdiss ⊢
          linarith only [hexp_u', hfast, hlip_i, hin_nn, hdiss, hslow_i]
        have hnp : - (1 / 2) * D_W s - 2 * lam * ℓ * η ≤ 0 := by
          have h2 : 0 ≤ 2 * lam * ℓ * η := by positivity
          linarith only [hDW_nn s hs0, h2]
        calc m_fn τ * (- (1 / 2) * D_W s - 2 * lam * ℓ * η)
            ≤ m_fn s * (- (1 / 2) * D_W s - 2 * lam * ℓ * η) :=
              mul_le_mul_of_nonpos_right (hexp_le s hs) hnp
          _ ≤ m_fn s * (L₀ * signedPart ε (u_vec i s) +
                ((Real.sign (u_vec i s) + ε) / 2) * u' i s) :=
              mul_le_mul_of_nonneg_left hbrack (Real.exp_pos _).le
          _ = m'_fn s * signedPart ε (u_vec i s) +
                m_fn s * ((Real.sign (u_vec i s) + ε) / 2) * u' i s := by dsimp [m'_fn]; ring
      rw [← heq_p, show Real.exp (L₀ * (r - r)) = 1 by simp, one_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub ((hDW_int r τ hr0 hrτ).const_mul _)
          intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        smul_eq_mul] at hge_int
      have hdiv := mul_le_mul_of_nonneg_left hge_int (Real.exp_pos (- L₀ * (τ - r))).le
      have h1 : Real.exp (- L₀ * (τ - r)) * m_fn τ = 1 := by
        dsimp [m_fn]; rw [← Real.exp_add, show - L₀ * (τ - r) + L₀ * (τ - r) = 0 by ring,
          Real.exp_zero]
      have hθ_le : θ_pers ≤ Real.exp (- L₀ * (τ - r)) :=
        Real.exp_le_exp.mpr (by dsimp [ΔT] at hτu ⊢; nlinarith only [hur, hτu, hL₀_pos])
      have hDW_sub : (∫ s in r..τ, D_W s) ≤ ∫ s in u..(u + ΔT), D_W s :=
        integral_subinterval_le_of_nonneg hur hrτ hτu
          (fun p q hp hpq _ ↦ hDW_int p q (ht₀.trans (hu.trans hp)) hpq)
          fun s hs ↦ hDW_nn s (ht₀.trans (hu.trans hs.1))
      have hlen_le : (τ - r) * (2 * lam * ℓ * η) ≤ ΔT * (2 * lam * ℓ * η) :=
        mul_le_mul_of_nonneg_right (by linarith only [hur, hτu]) (by positivity)
      have hmul_lhs : Real.exp (- L₀ * (τ - r)) *
          (m_fn τ * signedPart ε (u_vec i τ) - signedPart ε (u_vec i r)) =
          signedPart ε (u_vec i τ) - Real.exp (- L₀ * (τ - r)) * signedPart ε (u_vec i r) := by
        rw [mul_sub, ← mul_assoc, h1, one_mul]
      have hmul_rhs : Real.exp (- L₀ * (τ - r)) *
          (m_fn τ * (- (1 / 2) * (∫ s in r..τ, D_W s) - (τ - r) * (2 * lam * ℓ * η))) =
          - (1 / 2) * (∫ s in r..τ, D_W s) - (τ - r) * (2 * lam * ℓ * η) := by
        rw [← mul_assoc, h1, one_mul]
      rw [hmul_lhs, hmul_rhs] at hdiv
      have hθ_part : θ_pers * signedPart ε (u_vec i r) ≤
          Real.exp (- L₀ * (τ - r)) * signedPart ε (u_vec i r) :=
        mul_le_mul_of_nonneg_right hθ_le (signedPart_nonneg hε _)
      linarith only [hdiv, hθ_part, hDW_sub, hlen_le]
    classical
    let F : ℕ → Finset (Link Q) := fun m ↦
      Finset.univ.filter fun j ↦ ∃ r ∈ Set.Icc u (u + m), α m ≤ signedPart ε (u_vec j r)
    have hF0_ne : (F 0).Nonempty := by
      by_contra hF0_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hF0_empty
      have hsum_lt : (∑ j : Link Q, signedPart ε (u_vec j u)) < ∑ _ : Link Q, α 0 :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr
          (IsTrafficNetwork.nonempty_link (o := o) (d := d))) fun j _ ↦ by
          by_contra hge
          have hmem : j ∈ F 0 := Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, u, ⟨le_rfl, by simp⟩, not_lt.mp hge⟩
          rw [hF0_empty] at hmem; exact Finset.notMem_empty j hmem
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
      have hEα0 : E * α 0 = 1 / 4 := by dsimp [α]; rw [pow_zero, mul_one]; field_simp
      linarith only [hsum_quarter, hsum_lt, hEα0]
    have hF_sub : ∀ m < E_nat, F m ⊆ F (m + 1) := fun m _ j hj ↦ by
      obtain ⟨_, r, hr, hxr⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, r,
        ⟨hr.1, hr.2.trans (by push_cast; linarith)⟩, (hα_anti (Nat.le_succ m)).trans hxr⟩
    have hF_strict : ∀ m < E_nat, (F m).Nonempty → F (m + 1) ≠ F m := by
      intro m hm hFm_ne hFeq
      let Rest := Finset.univ \ F m
      let c_m : ℝ := (θ_pers / 2) * α m
      have hcm_pos : 0 < c_m := by dsimp [c_m]; positivity
      have hcm_le1 : c_m ≤ 1 := by
        have hθ1 : θ_pers ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc c_m ≤ (1 / 2) * 1 := mul_le_mul (by linarith) (hα_le1 m) (hα_pos m).le (by norm_num)
          _ ≤ 1 := by norm_num
      let a_m : ℝ := u + m
      let b_m : ℝ := u + m + 1
      have hab_m : a_m ≤ b_m := by dsimp [a_m, b_m]; linarith
      have hm1_le : (m : ℝ) + 1 ≤ E := by
        simpa [E] using (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hm)
      have hb_le_uΔ : b_m ≤ u + ΔT := by dsimp [b_m, ΔT]; linarith only [hm1_le]
      have hpers_Fm : ∀ j ∈ F m, ∀ s ∈ Set.Icc a_m b_m,
          κ * c_m ≤ signedPart ε (flowVec φ (x s) j - eqFlow Q o d (z s) j) := by
        intro j hj s hs
        obtain ⟨_, r₀, hr₀, hαr₀⟩ := Finset.mem_filter.mp hj
        have hps := hpers j r₀ s hr₀.1 (hr₀.2.trans hs.1) (hs.2.trans hb_le_uΔ)
        have hsmall_err : (1 / 2) * (∫ τ in u..(u + ΔT), D_W τ) + 2 * lam * ℓ * ΔT * η ≤
            (θ_pers / 2) * α m := by
          have hη_s : 2 * lam * ℓ * ΔT * η ≤ 2 * lam * ℓ * E * ΔT * η := by
            have : 0 ≤ 2 * lam * ℓ * ΔT * η := by positivity
            nlinarith only [hE1, this]
          have hμ_le : μ_E ≤ (θ_pers / 2) * α m :=
            (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hα_anti hm.le) (by positivity))
          linarith only [hDW_small, hη_s, hμ_le, hη_bound_μ, hμ_pos]
        have hcm_u : c_m ≤ signedPart ε (u_vec j s) := by
          have hθ_r : θ_pers * α m ≤ θ_pers * signedPart ε (u_vec j r₀) :=
            mul_le_mul_of_nonneg_left hαr₀ hθ_pos.le
          dsimp [c_m]; linarith only [hps, hsmall_err, hθ_r]
        have hs_ge_t0 : t₀ ≤ s :=
          hu.trans ((le_add_of_nonneg_right (Nat.cast_nonneg m)).trans hs.1)
        exact minSecantSlope_mul_le_signedPart_flow h hε (htraj.x_nonneg (ht₀.trans hs_ge_t0))
          (htraj.z_mem_feasiblePathPrefs (ht₀.trans hs_ge_t0)) (ht₀_bound s hs_ge_t0)
          hcm_pos hcm_le1 j hcm_u
      have hDW_am_le : (∫ s in a_m..b_m, D_W s) ≤ ∫ s in u..(u + ΔT), D_W s :=
        integral_subinterval_le_of_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg m))
          hab_m hb_le_uΔ (fun p q hp hpq _ ↦ hDW_int p q (ht₀.trans (hu.trans hp)) hpq)
          fun s hs ↦ hDW_nn s (ht₀.trans (hu.trans hs.1))
      by_cases hex_sink : ∃ j₀ ∈ F m, j₀.2.1 = d
      · obtain ⟨j₀, hj₀, hjd⟩ := hex_sink
        have hpt : ∀ s ∈ Set.Icc a_m b_m, B⁻¹ * κ * c_m ≤ D_W s := fun s hs ↦ by
          have hs0 : 0 ≤ s := ht₀.trans (hu.trans ((le_add_of_nonneg_right
            (Nat.cast_nonneg m)).trans hs.1))
          have h1 : B⁻¹ * (κ * c_m) ≤ κ * c_m :=
            mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hB1)
          have h2 : signedPart ε (flowVec φ (x s) j₀ - eqFlow Q o d (z s) j₀) ≤ D_W s := by
            dsimp [D_W, x']; rw [neg_gradW_x_dot_flowDrift_eq (htraj.x_nonneg hs0) (hz_feas s hs0)]
            have hle_in : |flowVec φ (x s) j₀ - eqFlow Q o d (z s) j₀| ≤
                ∑ j ∈ inLinks Q d, |flowVec φ (x s) j - eqFlow Q o d (z s) j| :=
              Finset.single_le_sum (f := fun j ↦ |flowVec φ (x s) j - eqFlow Q o d (z s) j|)
                (fun _ _ ↦ abs_nonneg _) (mem_inLinks_iff.mpr hjd)
            have hnn_rest : 0 ≤ ∑ j ∈ Finset.univ.filter (fun e : Link Q ↦ e.2.1 ≠ d),
                ∑ i ∈ outLinks Q j.2.1, localChoice Q o d (z s) i *
                  (|flowVec φ (x s) j - eqFlow Q o d (z s) j| -
                    Real.sign (u_vec i s) * (flowVec φ (x s) j - eqFlow Q o d (z s) j)) :=
              Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
                mul_nonneg (localChoice_nonneg (fun γ ↦ (htraj.z_pos hs0 γ).le) i)
                  (sub_nonneg.mpr (sign_mul_le_abs' _ _))
            linarith only [hle_in, hnn_rest,
              signedPart_le_abs hε (flowVec φ (x s) j₀ - eqFlow Q o d (z s) j₀)]
          calc B⁻¹ * κ * c_m = B⁻¹ * (κ * c_m) := mul_assoc _ _ _
            _ ≤ κ * c_m := h1
            _ ≤ D_W s := (hpers_Fm j₀ hj₀ s hs).trans h2
        have hint := intervalIntegral.integral_mono_on hab_m intervalIntegrable_const
          (hDW_int a_m b_m (ht₀.trans (hu.trans (le_add_of_nonneg_right (Nat.cast_nonneg m))))
            hab_m) hpt
        rw [intervalIntegral.integral_const, show b_m - a_m = 1 by dsimp [a_m, b_m]; ring,
          one_smul] at hint
        have hμ_le : μ_E ≤ (1 / 2) * (B⁻¹ * κ * c_m) := by
          calc μ_E ≤ (1 / 2) * (B⁻¹ * κ * (θ_pers / 2) * α E_nat) := min_le_right _ _
            _ ≤ (1 / 2) * (B⁻¹ * κ * (θ_pers / 2) * α m) := by
                have h0 : 0 ≤ (1 / 2 : ℝ) * (B⁻¹ * κ * (θ_pers / 2)) := by positivity
                nlinarith only [hα_anti hm.le, h0]
            _ = (1 / 2) * (B⁻¹ * κ * c_m) := by dsimp [c_m]; ring
        linarith only [hint, hDW_am_le, hDW_small, hμ_le, hμ_pos]
      · push Not at hex_sink
        have hcoord_rest : ∀ i : Link Q,
            signedPart ε (u_vec i b_m) - signedPart ε (u_vec i a_m) =
              (∫ s in a_m..b_m, ((Real.sign (u_vec i s) + ε) / 2) * u' i s) ∧
              IntervalIntegrable (fun s ↦ ((Real.sign (u_vec i s) + ε) / 2) * u' i s)
                volume a_m b_m := fun i ↦ by
          have ha0 : 0 ≤ a_m :=
            ht₀.trans (hu.trans (le_add_of_nonneg_right (Nat.cast_nonneg m)))
          obtain ⟨hu_d, hu_b⟩ := u_vec_hasDeriv_and_bdd (ωLink := ωLink) htraj ha0 hab_m
            (fun s hs ↦ ht₀_bound s (hu.trans ((le_add_of_nonneg_right (Nat.cast_nonneg m)).trans
              hs.1))) i
          simpa only [one_mul, zero_mul, zero_add] using mul_signedPart_sub_eq_integral ε hab_m
            (fun _ _ ↦ zero_le_one) ⟨0, fun _ _ ↦ by simp⟩
            (fun s _ ↦ hasDerivWithinAt_const s _ 1) hu_b hu_d
        have hpart_cont : ∀ i : Link Q,
            ContinuousOn (fun s ↦ L₀ * signedPart ε (u_vec i s)) (Set.Icc a_m b_m) := fun i ↦ by
          have ha0 : 0 ≤ a_m :=
            ht₀.trans (hu.trans (le_add_of_nonneg_right (Nat.cast_nonneg m)))
          obtain ⟨hu_d, _⟩ := u_vec_hasDeriv_and_bdd (ωLink := ωLink) htraj ha0 hab_m
            (fun s hs ↦ ht₀_bound s (hu.trans ((le_add_of_nonneg_right (Nat.cast_nonneg m)).trans
              hs.1))) i
          have huc : ContinuousOn (u_vec i) (Set.Icc a_m b_m) :=
            fun s hs ↦ (hu_d s hs).continuousWithinAt
          exact continuousOn_const.mul
            ((huc.abs.add (continuousOn_const.mul huc)).div_const 2)
        have hpt : ∀ s ∈ Set.Icc a_m b_m,
            B⁻¹ * κ * c_m ≤
              (∑ i ∈ Rest, (((Real.sign (u_vec i s) + ε) / 2) * u' i s +
                L₀ * signedPart ε (u_vec i s))) +
                (1 / 2) * D_W s + 2 * lam * ℓ * E * η := by
          intro s hs
          have hs_t0 : t₀ ≤ s :=
            hu.trans ((le_add_of_nonneg_right (Nat.cast_nonneg m)).trans hs.1)
          have hs0 : 0 ≤ s := ht₀.trans hs_t0
          have hz_nn : ∀ γ, 0 ≤ z s γ := fun γ ↦ (htraj.z_pos hs0 γ).le
          obtain ⟨j₀, hj₀, hgj₀⟩ := Finset.exists_mem_eq_sup' hFm_ne
            (fun j ↦ 1 - ∑ i ∈ (F m).filter (fun e ↦ e.1 = j.2.1), localChoice Q o d (z s) i)
          have hB_le : B⁻¹ ≤ 1 - ∑ i ∈ (F m).filter (fun e ↦ e.1 = j₀.2.1),
              localChoice Q o d (z s) i := hgj₀ ▸ lemma_l1_multigraph hz_nn hFm_ne
          have hne_out := outLinks_nonempty_of_ne_sink (o := o) (hex_sink j₀ hj₀)
            (Or.inr ⟨j₀, Or.inr rfl⟩)
          have h1_out := sum_outLinks_localChoice (z s) hne_out
          have hrest_G : 1 - (∑ i ∈ (F m).filter (fun e ↦ e.1 = j₀.2.1),
                localChoice Q o d (z s) i) =
              ∑ i ∈ Rest.filter (fun e ↦ e.1 = j₀.2.1), localChoice Q o d (z s) i := by
            have hp := Finset.sum_filter_add_sum_filter_not (outLinks Q j₀.2.1)
              (fun e ↦ e ∈ F m) (fun i ↦ localChoice Q o d (z s) i)
            have hf1 : (outLinks Q j₀.2.1).filter (fun e ↦ e ∈ F m) =
                (F m).filter (fun e ↦ e.1 = j₀.2.1) := by ext e; simp [and_comm]
            have hf2 : (outLinks Q j₀.2.1).filter (fun e ↦ e ∉ F m) =
                Rest.filter (fun e ↦ e.1 = j₀.2.1) := by
              ext e; simp [Rest, Finset.mem_sdiff, and_comm]
            rw [hf1, hf2] at hp; linarith only [hp, h1_out]
          let d_j₀ := signedPart ε (flowVec φ (x s) j₀ - eqFlow Q o d (z s) j₀)
          have hdj₀_ge : κ * c_m ≤ d_j₀ := hpers_Fm j₀ hj₀ s hs
          have hroute_le : d_j₀ * (∑ i ∈ Rest.filter (fun e ↦ e.1 = j₀.2.1),
                localChoice Q o d (z s) i) ≤
              ∑ i ∈ Rest, localChoice Q o d (z s) i *
                ∑ k ∈ inLinks Q i.1, signedPart ε (flowVec φ (x s) k - eqFlow Q o d (z s) k) := by
            rw [Finset.mul_sum]
            refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Rest) fun i _ _ ↦
                mul_nonneg (localChoice_nonneg hz_nn i)
                  (Finset.sum_nonneg fun _ _ ↦ signedPart_nonneg hε _))
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum
                (f := fun k ↦ signedPart ε (flowVec φ (x s) k - eqFlow Q o d (z s) k))
                (fun _ _ ↦ signedPart_nonneg hε _)
                (mem_inLinks_iff.mpr (Finset.mem_filter.mp hi).2.symm))
              (localChoice_nonneg hz_nn i)
          have hdiss_Rest :=
            sum_subset_inLinks_dissipation_le (htraj.x_nonneg hs0) (hz_feas s hs0) Rest
          have heach_Rest : ∀ i ∈ Rest,
              localChoice Q o d (z s) i *
                  (∑ k ∈ inLinks Q i.1, signedPart ε (flowVec φ (x s) k - eqFlow Q o d (z s) k)) ≤
                (((Real.sign (u_vec i s) + ε) / 2) * u' i s + L₀ * signedPart ε (u_vec i s)) +
                  (1 / 2) * (∑ k ∈ inLinks Q i.1, localChoice Q o d (z s) i *
                    (|flowVec φ (x s) k - eqFlow Q o d (z s) k| -
                      Real.sign (u_vec i s) * (flowVec φ (x s) k - eqFlow Q o d (z s) k))) +
                  2 * lam * ℓ * η := fun i _ ↦ by
            have hfast := hpart_ring ε s hs0 i
            have hlip_i : signedPart ε (flowVec φ (x s) i - eqFlow Q o d (z s) i) ≤
                L₀ * signedPart ε (u_vec i s) :=
              signedPart_flow_le_maxZeroSlope hε (htraj.x_nonneg hs0) (hz_feas s hs0) i
            have habs_s : |((Real.sign (u_vec i s) + ε) / 2) *
                ((derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ *
                  eqFlow Q o d (z' s) i)| ≤ 2 * lam * ℓ * η := by
              rw [abs_mul]
              exact (mul_le_mul (habs_factor _) (hslow_le s hs_t0 i) (abs_nonneg _)
                zero_le_one).trans_eq (one_mul _)
            have hexp_u' : ((Real.sign (u_vec i s) + ε) / 2) * u' i s =
                ((Real.sign (u_vec i s) + ε) / 2) * x' s i -
                  ((Real.sign (u_vec i s) + ε) / 2) *
                    ((derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ *
                      eqFlow Q o d (z' s) i) := by dsimp [u']; ring
            dsimp only at hfast
            linarith only [hfast, hlip_i, hexp_u', habs_s,
              le_abs_self (((Real.sign (u_vec i s) + ε) / 2) *
                ((derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ *
                  eqFlow Q o d (z' s) i))]
          have hsum_R := Finset.sum_le_sum heach_Rest
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul] at hsum_R
          have hcard_R : (Rest.card : ℝ) * (2 * lam * ℓ * η) ≤ 2 * lam * ℓ * E * η := by
            have hc : (Rest.card : ℝ) ≤ E := Nat.cast_le.mpr (Finset.card_le_univ _)
            nlinarith [show 0 ≤ 2 * lam * ℓ * η by positivity]
          have hlhs_step : B⁻¹ * κ * c_m ≤ d_j₀ *
              (∑ i ∈ Rest.filter (fun e ↦ e.1 = j₀.2.1), localChoice Q o d (z s) i) := by
            rw [← hrest_G]
            calc B⁻¹ * κ * c_m = B⁻¹ * (κ * c_m) := mul_assoc _ _ _
              _ ≤ B⁻¹ * d_j₀ := mul_le_mul_of_nonneg_left hdj₀_ge (inv_pos.mpr hB_pos).le
              _ ≤ d_j₀ * (1 - ∑ i ∈ (F m).filter (fun e ↦ e.1 = j₀.2.1),
                    localChoice Q o d (z s) i) := by
                  rw [mul_comm]; exact mul_le_mul_of_nonneg_left hB_le (signedPart_nonneg hε _)
          dsimp only [D_W, x', u_vec] at hsum_R hdiss_Rest ⊢
          linarith only [hlhs_step, hroute_le, hsum_R, hdiss_Rest, hcard_R]
        have ha0 : 0 ≤ a_m :=
          ht₀.trans (hu.trans (le_add_of_nonneg_right (Nat.cast_nonneg m)))
        have hR_each_int : ∀ i ∈ Rest, IntervalIntegrable
            (fun s ↦ ((Real.sign (u_vec i s) + ε) / 2) * u' i s +
              L₀ * signedPart ε (u_vec i s))
            volume a_m b_m := fun i _ ↦
          (hcoord_rest i).2.add ((hpart_cont i).intervalIntegrable_of_Icc hab_m)
        have hR_sum_int := intervalIntegrable_finsetSum' Rest hR_each_int
        have hDW_half_int := (hDW_int a_m b_m ha0 hab_m).const_mul (1 / 2)
        have hint := intervalIntegral.integral_mono_on hab_m intervalIntegrable_const
          ((hR_sum_int.add hDW_half_int).add intervalIntegrable_const) hpt
        rw [intervalIntegral.integral_const, show b_m - a_m = 1 by dsimp [a_m, b_m]; ring,
          one_smul, intervalIntegral.integral_add (hR_sum_int.add hDW_half_int)
            intervalIntegrable_const,
          intervalIntegral.integral_add hR_sum_int hDW_half_int,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
          show b_m - a_m = 1 by dsimp [a_m, b_m]; ring, one_smul,
          intervalIntegral.integral_finsetSum hR_each_int] at hint
        have hRest_int_bound : ∀ i ∈ Rest,
            (∫ s in a_m..b_m,
              (((Real.sign (u_vec i s) + ε) / 2) * u' i s + L₀ * signedPart ε (u_vec i s))) ≤
              (1 + L₀) * α (m + 1) := by
          intro i hi
          have hi_not : i ∉ F (m + 1) := hFeq ▸ (Finset.mem_sdiff.mp hi).2
          have hlt_α : ∀ s ∈ Set.Icc a_m b_m, signedPart ε (u_vec i s) < α (m + 1) := by
            intro s hs
            by_contra hge
            have hs_lo : u ≤ s := by
              dsimp [a_m] at hs
              linarith only [hs.1, Nat.cast_nonneg (α := ℝ) m]
            have hs_hi : s ≤ u + ((m + 1 : ℕ) : ℝ) := by
              dsimp [b_m] at hs
              push_cast
              linarith only [hs.2]
            exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, s, ⟨hs_lo, hs_hi⟩,
              not_lt.mp hge⟩)
          rw [intervalIntegral.integral_add (hcoord_rest i).2
            ((hpart_cont i).intervalIntegrable_of_Icc hab_m), ← (hcoord_rest i).1]
          have hm_p := intervalIntegral.integral_mono_on hab_m
            ((hpart_cont i).intervalIntegrable_of_Icc hab_m)
            (intervalIntegrable_const (μ := volume) (c := L₀ * α (m + 1))) fun s hs ↦
              mul_le_mul_of_nonneg_left (hlt_α s hs).le hL₀_pos.le
          rw [intervalIntegral.integral_const, show b_m - a_m = 1 by dsimp [a_m, b_m]; ring,
            one_smul] at hm_p
          linarith only [hm_p, (hlt_α b_m ⟨hab_m, le_rfl⟩).le, signedPart_nonneg hε (u_vec i a_m)]
        have hRest_tot : (∑ i ∈ Rest, ∫ s in a_m..b_m,
              (((Real.sign (u_vec i s) + ε) / 2) * u' i s + L₀ * signedPart ε (u_vec i s))) ≤
            (1 / 4) * (B⁻¹ * κ * c_m) := by
          have h1 : (∑ i ∈ Rest, ∫ s in a_m..b_m,
                (((Real.sign (u_vec i s) + ε) / 2) * u' i s + L₀ * signedPart ε (u_vec i s))) ≤
              E * (1 + L₀) * α (m + 1) := by
            calc (∑ i ∈ Rest, ∫ s in a_m..b_m,
                  (((Real.sign (u_vec i s) + ε) / 2) * u' i s + L₀ * signedPart ε (u_vec i s)))
                ≤ ∑ _ ∈ Rest, (1 + L₀) * α (m + 1) := Finset.sum_le_sum hRest_int_bound
              _ = (Rest.card : ℝ) * ((1 + L₀) * α (m + 1)) := by simp [nsmul_eq_mul]
              _ ≤ E * ((1 + L₀) * α (m + 1)) :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _))
                    (mul_nonneg (by linarith only [hL₀_pos]) (hα_pos (m + 1)).le)
              _ = E * (1 + L₀) * α (m + 1) := by ring
          have hα_succ : α (m + 1) = ρ * α m := by dsimp [α]; rw [pow_succ]; ring
          have hρ_bound : ρ ≤ (B⁻¹ * κ * (θ_pers / 2)) / (4 * E * (1 + L₀)) := min_le_right _ _
          have hden_pos : 0 < 4 * E * (1 + L₀) := by positivity
          have hmul_ρ := (le_div_iff₀ hden_pos).mp hρ_bound
          have h2 : E * (1 + L₀) * α (m + 1) ≤ (1 / 4) * (B⁻¹ * κ * c_m) := by
            rw [hα_succ]
            have := mul_le_mul_of_nonneg_right hmul_ρ (hα_pos m).le
            dsimp [c_m]; linarith only [this]
          exact h1.trans h2
        have hμ_le : μ_E ≤ (1 / 2) * (B⁻¹ * κ * c_m) := by
          calc μ_E ≤ (1 / 2) * (B⁻¹ * κ * (θ_pers / 2) * α E_nat) := min_le_right _ _
            _ ≤ (1 / 2) * (B⁻¹ * κ * (θ_pers / 2) * α m) := by
                have h0 : 0 ≤ (1 / 2 : ℝ) * (B⁻¹ * κ * (θ_pers / 2)) := by positivity
                nlinarith only [hα_anti hm.le, h0]
            _ = (1 / 2) * (B⁻¹ * κ * c_m) := by dsimp [c_m]; ring
        have hη_s : 2 * lam * ℓ * E * η ≤ 2 * lam * ℓ * E * ΔT * η := by
          have : 0 ≤ 2 * lam * ℓ * E * η := by positivity
          dsimp [ΔT]; nlinarith only [hE1, this]
        linarith only [hint, hRest_tot, hDW_am_le, hDW_small, hμ_le, hη_bound_μ, hη_s, hμ_pos]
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
  have hdrop : ∀ u ≥ t₀, 1 / 2 ≤ lyapW φ o d (x u) (z u) →
      lyapW φ o d (x (u + ΔT)) (z (u + ΔT)) ≤ lyapW φ o d (x u) (z u) - μ_E / 4 := by
    intro u hu hWu
    have hsum_parts : (∑ i : Link Q, signedPart 1 (u_vec i u)) +
        (∑ i : Link Q, signedPart (-1) (u_vec i u)) = lyapW φ o d (x u) (z u) := by
      rw [← Finset.sum_add_distrib, lyapW_def]
      exact Finset.sum_congr rfl fun i _ ↦ signedPart_add_neg (u_vec i u)
    have hDW_ge : μ_E / 2 ≤ ∫ s in u..(u + ΔT), D_W s := by
      by_cases hp1 : (1 / 4 : ℝ) ≤ ∑ i : Link Q, signedPart 1 (u_vec i u)
      · exact hhalf_DW (Or.inl rfl) hu hp1
      · exact hhalf_DW (Or.inr rfl) hu (by linarith only [hWu, hsum_parts, hp1])
    have hW_step := hW_int_bound u (u + ΔT) hu (by linarith only [hΔT_pos])
    rw [show u + ΔT - u = ΔT by ring] at hW_step
    linarith only [hW_step, hDW_ge, hη_bound_μ]
  have hgrowth : ∀ a b, t₀ ≤ a → a ≤ b → b - a ≤ ΔT →
      lyapW φ o d (x b) (z b) - lyapW φ o d (x a) (z a) ≤ 1 / 4 := by
    intro a b ha hab hba
    have hW_ab := hW_int_bound a b ha hab
    have hDW_pos : 0 ≤ ∫ s in a..b, D_W s :=
      intervalIntegral.integral_nonneg hab fun s hs ↦ hDW_nn s (ht₀.trans (ha.trans hs.1))
    have hpert_le : 2 * lam * ℓ * E * (b - a) * η ≤ 2 * lam * ℓ * E * ΔT * η := by
      have : 0 ≤ 2 * lam * ℓ * E * η := by positivity
      nlinarith only [hba, this]
    linarith only [hW_ab, hDW_pos, hpert_le, hη_bound_quarter]
  obtain ⟨t₁, ht₁_ge, ht₁⟩ := eventually_le_of_step_drop ht₀ hΔT_pos (by positivity)
    (by norm_num) hgrowth hdrop
  refine ⟨t₁, ht₁_ge, fun t ht ↦ ?_⟩
  have hWt : lyapW φ o d (x t) (z t) ≤ 1 := (ht₁ t ht).trans_eq (by norm_num)
  refine ⟨hWt, fun e ↦ ?_⟩
  have ht_t0 : t₀ ≤ t := ht₁_ge.trans ht
  have ht0_nn : 0 ≤ t := ht₀.trans ht_t0
  have hxz_le : eqDensity φ o d (z t) e ≤ invFlowDensity (φ e) (overlineC φ h e) :=
    eqDensity_le_invFlowDensity
      (eqFlow_nonneg (fun γ ↦ (htraj.z_pos ht0_nn γ).le) e)
      (ht₀_bound t ht_t0 e) (overlineC_mem_subCapacity φ h e)
  have hxe_le : x t e ≤ invFlowDensity (φ e) (overlineC φ h e) + 1 := by
    have habs := (abs_sub_eqDensity_le_lyapW φ o d (x t) (z t) e).trans hWt
    have hsub : x t e - eqDensity φ o d (z t) e ≤ 1 := (abs_le.mp habs).2
    linarith only [hsub, hxz_le]
  rw [flowVec_apply, tildeC_def]
  exact (IsFlowDensity.strictMonoOn (φ := φ e)).monotoneOn (htraj.x_nonneg ht0_nn e)
    (add_nonneg (invFlowDensity_nonneg (overlineC_mem_subCapacity φ h e)) zero_le_one) hxe_le

/-- **Lemma 5 (label: `limitatezzay`, global `[0, ∞)` trajectory sub-capacity link-flow bound)**:
for `0 < η < η₁_star`, along any closed-loop trajectory `(x, z)` there exist strictly positive
sub-capacity link bounds `hatC e` bounding `flowVec φ (x t) e` for all `t ≥ 0` and all links `e`.
-/
theorem lemma_limitatezzay_traj {o d : V} [IsTrafficNetwork Q o d]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 ≤ lam)
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    ∃ η₁_star > (0 : ℝ), ∀ {η : ℝ}, 0 < η → η < η₁_star →
      ∀ (ωLink : Link Q → ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Link Q))
        (z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d))
        (x : ℝ → EuclideanSpace ℝ (Link Q))
        (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
        IsClosedLoopTraj φ ωLink h η x₀ z₀ x z →
        ∃ hatC : Link Q → ℝ,
          (∀ e, 0 < hatC e ∧ hatC e ∈ subCapacity (linkCapacity (φ e))) ∧
            ∀ t ≥ 0, ∀ e : Link Q, flowVec φ (x t) e ≤ hatC e := by
  obtain ⟨η₁_star, hη₁_pos, hlim5⟩ := lemma_limitatezzay φ hlam h
  refine ⟨η₁_star, hη₁_pos, fun {η} hη hη_lt ωLink x₀ z₀ x z htraj ↦ ?_⟩
  obtain ⟨t₀, ht₀_nn, ht₀_b⟩ := lemma_limitatezzafpi φ hlam hη h
  obtain ⟨t₁, ht₁_ge, ht₁_b⟩ :=
    hlim5 hη hη_lt ht₀_nn ωLink x₀ z₀ x z htraj (ht₀_b ωLink x₀ z₀ x z htraj)
  have ht₁_nn : 0 ≤ t₁ := ht₀_nn.trans ht₁_ge
  have hex_max : ∀ e : Link Q,
      ∃ s_e ∈ Set.Icc 0 t₁, IsMaxOn (fun t ↦ flowVec φ (x t) e) (Set.Icc 0 t₁) s_e := fun e ↦
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, ht₁_nn⟩
      (((EuclideanSpace.proj (𝕜 := ℝ) e).continuous.comp_continuousOn
        htraj.continuousOn_flowVec).mono Set.Icc_subset_Ici_self)
  choose s_max hs_mem hs_max using hex_max
  refine ⟨fun e ↦ max (tildeC φ h e) (flowVec φ (x (s_max e)) e), ⟨fun e ↦ ⟨?_, ?_⟩, ?_⟩⟩
  · exact (tildeC_pos φ h e).trans_le (le_max_left _ _)
  · dsimp only
    rcases le_total (tildeC φ h e) (flowVec φ (x (s_max e)) e) with hle | hle
    · rw [max_eq_right hle]; exact htraj.flowVec_mem_subCapacity (hs_mem e).1 e
    · rw [max_eq_left hle]; exact tildeC_mem_subCapacity φ h e
  · intro t ht e
    by_cases ht_le : t ≤ t₁
    · exact (hs_max e ⟨ht, ht_le⟩).trans (le_max_right _ _)
    · exact ((ht₁_b t (le_of_not_ge ht_le)).2 e).trans (le_max_left _ _)

end CyclicLemma5Proof

end SubCapacityFlowBound

end Papers.arxiv_1902_00946
