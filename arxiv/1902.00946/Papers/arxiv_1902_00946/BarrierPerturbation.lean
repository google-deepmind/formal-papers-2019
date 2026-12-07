module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Como, Rosario Maggistro,
   "Distributed Dynamic Pricing of Multiscale Transportation Networks", arXiv:1902.00946 (v3),
   https://arxiv.org/abs/1902.00946. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_00946.BestResponse

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.Compact

/-!
# Slack-Entropy Barrier Perturbations for Arbitrary Sub-Min-Cut Throughput

This module constructs a capacity-respecting family of admissible perturbations
(`Papers.arxiv_1902_00946.barrierEntropyPerturbation`) for every positive throughput
`0 < lam` strictly below the minimum `o`–`d` cut capacity `minCutCapacity Q C o d` in
Giacomo Como and Rosario Maggistro, *Distributed Dynamic Pricing of Multiscale Transportation
Networks* (`arXiv:1902.00946v3`), under standard Lean axioms.

When `min_e C_e ≤ lam < minCutCapacity Q C o d`, the full path simplex `pathSimplex Q o d lam`
is not contained in `feasiblePathPrefs Q C o d lam`, so pure path negative entropy on
`pathSimplex` does not stay within link capacities. Adding a link-slack negative-entropy barrier on
tightened polytopes `\mathcal{Z}_\beta \subset \mathcal{Z}` (using the finite effective link cap
`effLinkCap C lam e = (C e ⊓ ENNReal.ofReal (lam + 1)).toReal`, which agrees with `(C e).toReal`
whenever `C e ≤ lam + 1` and strictly dominates every simplex link flow `≤ lam` when `C e = ⊤`)
yields a smooth, strongly convex, boundary-steep admissible perturbation family satisfying both
uniform `O(β⁻¹)` vanishing and domain exhaustion `\mathcal{Z}_\beta \to \overline{\mathcal{Z}}`
as `β → +∞`.

## Main declarations

* `Papers.arxiv_1902_00946.effLinkCap`, `Papers.arxiv_1902_00946.barrierRef`,
  `Papers.arxiv_1902_00946.barrierRefSlack`, `Papers.arxiv_1902_00946.barrierEps`,
  `Papers.arxiv_1902_00946.barrierBound`:
  finite effective link capacities, canonical interior reference preference, positive link-capacity
  slacks, `O(β⁻¹)` margin schedule, and tightened link-capacity thresholds.
* `Papers.arxiv_1902_00946.barrierDom`, `Papers.arxiv_1902_00946.barrierIntDom`,
  `Papers.arxiv_1902_00946.barrierEntropy`,
  `Papers.arxiv_1902_00946.barrierEntropyPerturbation`:
  closed convex capacity-safe polytopes, relative interiors, slack-entropy objective, and
  packaged `AdmissiblePerturbation` with strong convexity modulus `(β * lam)⁻¹`.
* `Papers.arxiv_1902_00946.exists_abs_barrierEntropy_le_div`,
  `Papers.arxiv_1902_00946.tendsto_sSup_abs_barrierEntropy_atTop`:
  uniform `O(β⁻¹)` bound and supremum vanishing as `β → +∞`.
* `Papers.arxiv_1902_00946.barrierApprox`,
  `Papers.arxiv_1902_00946.barrierApprox_mem_barrierIntDom`,
  `Papers.arxiv_1902_00946.barrierApprox_mem_barrierDom`,
  `Papers.arxiv_1902_00946.tendsto_barrierApprox_atTop`,
  `Papers.arxiv_1902_00946.exists_seq_mem_barrierDom_tendsto`:
  explicit convex contraction approximating any `z ∈ closure (feasiblePathPrefs Q C o d lam)`
  from inside `barrierIntDom Q C o d lam β` as `β → +∞`.

## Source correspondence

Formalized from `tolls_TAC_rev_2_submitted_Arxiv.tex`
(`arXiv:1902.00946v3`):
* General admissible-perturbation framework (Section IV, Eq. (33), lines 1245–1255):
  `barrierEntropyPerturbation`.
* Vanishing perturbation family and domain exhaustion `\mathcal{Z}_\beta \to \overline{\mathcal{Z}}`
  in the zero-noise Wardrop limit (Section IV, Lemma 9, Eq. (50), lines 1554–1585):
  `exists_abs_barrierEntropy_le_div`, `tendsto_sSup_abs_barrierEntropy_atTop`,
  `barrierApprox_mem_barrierDom`, `tendsto_barrierApprox_atTop`,
  `exists_seq_mem_barrierDom_tendsto`.

## Formalization notes

See `Papers.arxiv_1902_00946.BestResponse` (`Formalization notes`): `barrierEntropyPerturbation`
instantiates `AdmissiblePerturbation` on compact capacity-safe polytopes inside
`feasiblePathPrefs Q C o d lam` across the full sub-min-cut regime
`0 < lam < minCutCapacity Q C o d`, including networks with `min_e C_e ≤ lam`.
-/

public section

namespace Papers.arxiv_1902_00946

open Filter Finset Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

section BarrierPerturbation

variable {V : Type*}

/-- Elementary bound `|x * log x| ≤ max 1 (M * |log M|)` for `0 ≤ x ≤ M`. -/
private lemma abs_mul_log_le_max_barrier {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    |x * Real.log x| ≤ max 1 (M * |Real.log M|) := by
  have hlow : -1 ≤ x * Real.log x := by
    have h := Real.negMulLog_le_one_sub_self hx0
    rw [Real.negMulLog_eq_neg] at h; linarith
  rw [abs_le]
  refine ⟨by linarith [le_max_left 1 (M * |Real.log M|)], ?_⟩
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (Real.mul_log_nonpos hx0 hx1).trans (zero_le_one.trans (le_max_left _ _))
  · have hlog_le : Real.log x ≤ |Real.log M| :=
      (Real.log_le_log (zero_lt_one.trans hx1) hxM).trans (le_abs_self _)
    exact (mul_le_mul hxM hlog_le (Real.log_nonneg hx1.le) (hx0.trans hxM)).trans
      (le_max_right _ _)

/-- Monotonicity of `Real.log` on `(0, ∞)` in symmetric product form. -/
private lemma log_sub_mul_sub_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (Real.log x - Real.log y) * (x - y) := by
  rcases le_total y x with hxy | hxy
  · exact mul_nonneg (sub_nonneg.2 (Real.log_le_log hy hxy)) (sub_nonneg.2 hxy)
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.2 (Real.log_le_log hx hxy)) (sub_nonpos.2 hxy)

/-- Strong monotonicity of `Real.log` on `(0, M]`: `M⁻¹ * (x - y)² ≤ (log x - log y) * (x - y)`. -/
private lemma inv_mul_sq_le_log_sub_mul_sub_barrier {x y M : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxM : x ≤ M) (hyM : y ≤ M) :
    M⁻¹ * (x - y) ^ 2 ≤ (Real.log x - Real.log y) * (x - y) := by
  wlog hxy : y ≤ x generalizing x y
  · calc M⁻¹ * (x - y) ^ 2 = M⁻¹ * (y - x) ^ 2 := by ring
      _ ≤ (Real.log y - Real.log x) * (y - x) := this hy hx hyM hxM (le_of_not_ge hxy)
      _ = (Real.log x - Real.log y) * (x - y) := by ring
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Real.log hlt
      (Real.continuousOn_log.mono fun z hz ↦ (hy.trans_le hz.1).ne')
      (fun z hz ↦ (Real.differentiableAt_log (hy.trans hz.1).ne').differentiableWithinAt)
    rw [Real.deriv_log] at hslope
    calc M⁻¹ * (x - y) ^ 2
        ≤ c⁻¹ * (x - y) ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (hy.trans hc.1) (hc.2.le.trans hxM)) (sq_nonneg _)
      _ = ((Real.log x - Real.log y) / (x - y)) * (x - y) ^ 2 := by rw [hslope]
      _ = (Real.log x - Real.log y) * (x - y) := by field_simp [(sub_pos.2 hlt).ne']

/-- Pointwise steepness lower bound `-1 - u₀ - u₀ * log u ≤ (log u + 1) * (u - u₀)` for `u > 0`. -/
private lemma neg_one_sub_mul_log_le_barrier {u u₀ : ℝ} (hu : 0 < u) :
    -1 - u₀ - u₀ * Real.log u ≤ (Real.log u + 1) * (u - u₀) := by
  have h := Real.negMulLog_le_one_sub_self hu.le
  rw [Real.negMulLog_eq_neg] at h
  linarith [show (Real.log u + 1) * (u - u₀) = u * Real.log u + u - u₀ - u₀ * Real.log u by ring]

/-- Margin schedule `ε(β) = (2 (1 + β))⁻¹ ∈ (0, 1/2)` governing the capacity-barrier
tightening as `β → +∞`. -/
noncomputable def barrierEps (β : ℝ) : ℝ :=
  (2 * (1 + β))⁻¹

/-- Definitional expansion of `barrierEps`. -/
theorem barrierEps_def (β : ℝ) : barrierEps β = (2 * (1 + β))⁻¹ := by rfl

/-- For `0 < β`, `barrierEps β` is strictly positive. -/
theorem barrierEps_pos {β : ℝ} (hβ : 0 < β) : 0 < barrierEps β := by
  rw [barrierEps_def]; positivity

/-- For `0 < β`, `barrierEps β < 1 / 2`. -/
theorem barrierEps_lt_half {β : ℝ} (hβ : 0 < β) : barrierEps β < 1 / 2 := by
  rw [barrierEps_def, one_div]
  exact inv_strictAnti₀ (by norm_num) (by linarith)

/-- For `0 < β`, `2 * barrierEps β < 1`. -/
theorem two_mul_barrierEps_lt_one {β : ℝ} (hβ : 0 < β) : 2 * barrierEps β < 1 := by
  linarith [barrierEps_lt_half hβ]

/-- As `β → +∞`, `barrierEps β → 0`. -/
theorem tendsto_barrierEps_atTop :
    Filter.Tendsto barrierEps Filter.atTop (𝓝 0) := by
  have hlin : Filter.Tendsto (fun β : ℝ ↦ 2 * (1 + β)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num)
      (Filter.tendsto_atTop_add_const_left _ 1 Filter.tendsto_id)
  exact tendsto_inv_atTop_zero.comp hlin

/-- Finite effective link capacity `(C e ⊓ ENNReal.ofReal (lam + 1)).toReal`, which equals
`(C e).toReal` whenever `C e ≤ ENNReal.ofReal (lam + 1)` and equals `lam + 1` on infinite-capacity
links (strictly above every flow `≤ lam` on `pathSimplex Q o d lam`). -/
noncomputable def effLinkCap {Q : V → V → Type*} (C : Link Q → ℝ≥0∞) (lam : ℝ) (e : Link Q) : ℝ :=
  (C e ⊓ ENNReal.ofReal (lam + 1)).toReal

/-- Definitional expansion of `effLinkCap`. -/
theorem effLinkCap_def {Q : V → V → Type*} (C : Link Q → ℝ≥0∞) (lam : ℝ) (e : Link Q) :
    effLinkCap C lam e = (C e ⊓ ENNReal.ofReal (lam + 1)).toReal := by rfl

private lemma inf_ofReal_add_one_ne_top {Q : V → V → Type*} (C : Link Q → ℝ≥0∞) (lam : ℝ)
    (e : Link Q) : C e ⊓ ENNReal.ofReal (lam + 1) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top inf_le_right

/-- `ENNReal.ofReal (effLinkCap C lam e)` never exceeds the true link capacity `C e`. -/
theorem ofReal_effLinkCap_le {Q : V → V → Type*} (C : Link Q → ℝ≥0∞) (lam : ℝ) (e : Link Q) :
    ENNReal.ofReal (effLinkCap C lam e) ≤ C e := by
  rw [effLinkCap_def, ENNReal.ofReal_toReal (inf_ofReal_add_one_ne_top C lam e)]
  exact inf_le_left

section NetworkBarrier

variable {Q : V → V → Type*} [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
  [∀ u v, DecidableEq (Q u v)]

/-- Canonical strictly positive feasible path preference in `openPathPrefs Q C o d lam` when
`0 < lam`, `∀ e, 0 < C e`, and `ENNReal.ofReal lam < minCutCapacity Q C o d` (defaulting to `0`
outside that regime). -/
noncomputable def barrierRef (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) [IsTrafficNetwork Q o d]
    (lam : ℝ) : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) := by
  classical
  exact if h : 0 < lam ∧ (∀ e, 0 < C e) ∧ ENNReal.ofReal lam < minCutCapacity Q C o d then
    (nonempty_openPathPrefs_of_pos_of_lt_minCutCapacity h.1 h.2.1 h.2.2).some
  else 0

/-- Under sub-min-cut feasibility, `barrierRef Q C o d lam` belongs to
`openPathPrefs Q C o d lam`. -/
theorem barrierRef_mem_openPathPrefs {C : Link Q → ℝ≥0∞} {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (hlam : 0 < lam) (hC : ∀ e, 0 < C e)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q C o d) :
    barrierRef Q C o d lam ∈ openPathPrefs Q C o d lam := by
  classical
  simp only [barrierRef, hlam, hC, hlt, imp_true_iff, and_self, ↓reduceDIte]
  exact (nonempty_openPathPrefs_of_pos_of_lt_minCutCapacity hlam hC hlt).some_mem

/-- Effective link-capacity slack `effLinkCap C lam e - eqFlow Q o d (barrierRef Q C o d lam) e`
of the canonical interior reference point on link `e`. -/
noncomputable def barrierRefSlack (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) [IsTrafficNetwork Q o d]
    (lam : ℝ) (e : Link Q) : ℝ :=
  effLinkCap C lam e - eqFlow Q o d (barrierRef Q C o d lam) e

/-- Definitional expansion of `barrierRefSlack`. -/
theorem barrierRefSlack_def (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) [IsTrafficNetwork Q o d]
    (lam : ℝ) (e : Link Q) :
    barrierRefSlack Q C o d lam e =
      effLinkCap C lam e - eqFlow Q o d (barrierRef Q C o d lam) e := by rfl

/-- For every link `e`, `barrierRefSlack Q C o d lam e` is strictly positive under sub-min-cut
feasibility. -/
theorem barrierRefSlack_pos {C : Link Q → ℝ≥0∞} {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hlam : 0 < lam) (hC : ∀ e, 0 < C e) (hlt : ENNReal.ofReal lam < minCutCapacity Q C o d)
    (e : Link Q) : 0 < barrierRefSlack Q C o d lam e := by
  have hrefO := (mem_openPathPrefs_iff Q C o d lam _).1 (barrierRef_mem_openPathPrefs hlam hC hlt)
  have hrefP := (mem_feasiblePathPrefs_iff Q C o d lam _).1 hrefO.1
  have hrefF := (mem_feasibleFlows_iff C _).1 hrefP.2 e
  have hlt_add : ENNReal.ofReal (eqFlow Q o d (barrierRef Q C o d lam) e) <
      ENNReal.ofReal (lam + 1) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      ((eqFlow_le_lam hrefP.1 e).trans_lt (by linarith))
  have hlt_inf : ENNReal.ofReal (eqFlow Q o d (barrierRef Q C o d lam) e) <
      C e ⊓ ENNReal.ofReal (lam + 1) := lt_inf_iff.2 ⟨hrefF.2, hlt_add⟩
  rw [barrierRefSlack_def, effLinkCap_def]
  exact sub_pos.2
    ((ENNReal.ofReal_lt_iff_lt_toReal hrefF.1 (inf_ofReal_add_one_ne_top C lam e)).1 hlt_inf)

/-- Tightened link-capacity threshold `effLinkCap C lam e - barrierEps β * barrierRefSlack ... e`
on link `e`. -/
noncomputable def barrierBound (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) [IsTrafficNetwork Q o d]
    (lam β : ℝ) (e : Link Q) : ℝ :=
  effLinkCap C lam e - barrierEps β * barrierRefSlack Q C o d lam e

/-- Definitional expansion of `barrierBound`. -/
theorem barrierBound_def (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) [IsTrafficNetwork Q o d]
    (lam β : ℝ) (e : Link Q) :
    barrierBound Q C o d lam β e =
      effLinkCap C lam e - barrierEps β * barrierRefSlack Q C o d lam e := by rfl

/-- For `0 < β`, `barrierBound Q C o d lam β e < effLinkCap C lam e` on every link `e`. -/
theorem barrierBound_lt_effLinkCap {C : Link Q → ℝ≥0∞} {o d : V} [IsTrafficNetwork Q o d]
    {lam β : ℝ} (hlam : 0 < lam) (hC : ∀ e, 0 < C e)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q C o d) (hβ : 0 < β) (e : Link Q) :
    barrierBound Q C o d lam β e < effLinkCap C lam e := by
  rw [barrierBound_def]
  linarith [mul_pos (barrierEps_pos hβ) (barrierRefSlack_pos hlam hC hlt e)]

/-- For `0 < β`, the reference flow `eqFlow Q o d (barrierRef Q C o d lam) e` lies strictly below
`barrierBound Q C o d lam β e` on every link `e`. -/
theorem eqFlow_barrierRef_lt_barrierBound {C : Link Q → ℝ≥0∞} {o d : V} [IsTrafficNetwork Q o d]
    {lam β : ℝ} (hlam : 0 < lam) (hC : ∀ e, 0 < C e)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q C o d) (hβ : 0 < β) (e : Link Q) :
    eqFlow Q o d (barrierRef Q C o d lam) e < barrierBound Q C o d lam β e := by
  have hslack := barrierRefSlack_pos hlam hC hlt e
  have h1eps : 0 < 1 - barrierEps β := by linarith [barrierEps_lt_half hβ]
  have hdiff : barrierBound Q C o d lam β e - eqFlow Q o d (barrierRef Q C o d lam) e =
      (1 - barrierEps β) * barrierRefSlack Q C o d lam e := by
    rw [barrierBound_def, barrierRefSlack_def]; ring
  linarith [mul_pos h1eps hslack]

/-- For `0 < β`, `barrierBound Q C o d lam β e` is strictly positive on every link `e`. -/
theorem barrierBound_pos {C : Link Q → ℝ≥0∞} {o d : V} [IsTrafficNetwork Q o d] {lam β : ℝ}
    (hlam : 0 < lam) (hC : ∀ e, 0 < C e) (hlt : ENNReal.ofReal lam < minCutCapacity Q C o d)
    (hβ : 0 < β) (e : Link Q) :
    0 < barrierBound Q C o d lam β e := by
  have hrefO := (mem_openPathPrefs_iff Q C o d lam _).1 (barrierRef_mem_openPathPrefs hlam hC hlt)
  have hrefF := (mem_feasibleFlows_iff C _).1
    (((mem_feasiblePathPrefs_iff Q C o d lam _).1 hrefO.1).2) e
  exact hrefF.1.trans_lt (eqFlow_barrierRef_lt_barrierBound hlam hC hlt hβ e)

/-- For `0 < β`, `ENNReal.ofReal (barrierBound Q C o d lam β e) < C e` on every link `e`. -/
theorem ofReal_barrierBound_lt {C : Link Q → ℝ≥0∞} {o d : V} [IsTrafficNetwork Q o d]
    {lam β : ℝ} (hlam : 0 < lam) (hC : ∀ e, 0 < C e)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q C o d) (hβ : 0 < β) (e : Link Q) :
    ENNReal.ofReal (barrierBound Q C o d lam β e) < C e := by
  have hpos := barrierBound_pos hlam hC hlt hβ e
  have hlt_eff := barrierBound_lt_effLinkCap hlam hC hlt hβ e
  exact ((ENNReal.ofReal_lt_ofReal_iff (hpos.trans hlt_eff)).2 hlt_eff).trans_le
    (ofReal_effLinkCap_le C lam e)

/-- Closed convex capacity-safe domain `\mathcal{Z}_\beta = \{z ∈ S_λ : ∀ e, y^z_e ≤ B_{β,e}\}`. -/
def barrierDom (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) [IsTrafficNetwork Q o d]
    (lam β : ℝ) : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :=
  {z ∈ pathSimplex Q o d lam | ∀ e, eqFlow Q o d z e ≤ barrierBound Q C o d lam β e}

/-- Definitional expansion of `barrierDom`. -/
theorem barrierDom_def (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) [IsTrafficNetwork Q o d]
    (lam β : ℝ) :
    barrierDom Q C o d lam β =
      {z ∈ pathSimplex Q o d lam | ∀ e, eqFlow Q o d z e ≤ barrierBound Q C o d lam β e} := by rfl

@[simp, grind =]
theorem mem_barrierDom_iff (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) [IsTrafficNetwork Q o d]
    (lam β : ℝ) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    z ∈ barrierDom Q C o d lam β ↔
      z ∈ pathSimplex Q o d lam ∧ ∀ e, eqFlow Q o d z e ≤ barrierBound Q C o d lam β e := by rfl

/-- Relative interior `\mathcal{Z}_\beta^\circ` where path preferences and link slacks are
strictly positive. -/
def barrierIntDom (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) [IsTrafficNetwork Q o d]
    (lam β : ℝ) : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :=
  {z ∈ pathSimplex Q o d lam |
    (∀ γ, 0 < z γ) ∧ ∀ e, eqFlow Q o d z e < barrierBound Q C o d lam β e}

/-- Definitional expansion of `barrierIntDom`. -/
theorem barrierIntDom_def (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) [IsTrafficNetwork Q o d]
    (lam β : ℝ) :
    barrierIntDom Q C o d lam β =
      {z ∈ pathSimplex Q o d lam |
        (∀ γ, 0 < z γ) ∧ ∀ e, eqFlow Q o d z e < barrierBound Q C o d lam β e} := by rfl

@[simp, grind =]
theorem mem_barrierIntDom_iff (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) [IsTrafficNetwork Q o d]
    (lam β : ℝ) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    z ∈ barrierIntDom Q C o d lam β ↔
      z ∈ pathSimplex Q o d lam ∧
        (∀ γ, 0 < z γ) ∧ ∀ e, eqFlow Q o d z e < barrierBound Q C o d lam β e := by rfl

/-- The reference point `barrierRef Q C o d lam` lies in `barrierIntDom Q C o d lam β` for all
`β > 0`. -/
theorem barrierRef_mem_barrierIntDom {C : Link Q → ℝ≥0∞} {o d : V} [IsTrafficNetwork Q o d]
    {lam β : ℝ} (hlam : 0 < lam) (hC : ∀ e, 0 < C e)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q C o d) (hβ : 0 < β) :
    barrierRef Q C o d lam ∈ barrierIntDom Q C o d lam β := by
  have hrefO := (mem_openPathPrefs_iff Q C o d lam _).1 (barrierRef_mem_openPathPrefs hlam hC hlt)
  have hrefS := ((mem_feasiblePathPrefs_iff Q C o d lam _).1 hrefO.1).1
  exact ⟨hrefS, hrefO.2, eqFlow_barrierRef_lt_barrierBound hlam hC hlt hβ⟩

/-- Slack-entropy barrier objective combining path negative entropy and link-slack negative entropy
(`0 * log 0 = 0`). -/
noncomputable def barrierEntropy (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) [IsTrafficNetwork Q o d]
    (lam β : ℝ) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) : ℝ :=
  β⁻¹ * ((∑ γ, z γ * Real.log (z γ)) +
    ∑ e, (barrierBound Q C o d lam β e - eqFlow Q o d z e) *
      Real.log (barrierBound Q C o d lam β e - eqFlow Q o d z e))

/-- Definitional expansion of `barrierEntropy`. -/
theorem barrierEntropy_def (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) [IsTrafficNetwork Q o d]
    (lam β : ℝ) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    barrierEntropy Q C o d lam β z =
      β⁻¹ * ((∑ γ, z γ * Real.log (z γ)) +
        ∑ e, (barrierBound Q C o d lam β e - eqFlow Q o d z e) *
          Real.log (barrierBound Q C o d lam β e - eqFlow Q o d z e)) := by rfl

/-- `barrierEntropy Q C o d lam β` is globally continuous on
`EuclideanSpace ℝ (TauCeti.SimplePath Q o d)`. -/
theorem continuous_barrierEntropy (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) [IsTrafficNetwork Q o d]
    (lam β : ℝ) : Continuous (barrierEntropy Q C o d lam β) := by
  refine continuous_const.mul ((continuous_finsetSum Finset.univ fun γ _ ↦
    Real.Continuous.mul_log (EuclideanSpace.proj γ).continuous).add
    (continuous_finsetSum Finset.univ fun e _ ↦ ?_))
  exact Real.Continuous.mul_log (continuous_const.sub
    ((EuclideanSpace.proj e).continuous.comp (eqFlow Q o d).continuous))

/-- Link-slack cost vector whose `pathCost` image gives the link-barrier gradient contribution. -/
private noncomputable def barrierLinkGrad (C : Link Q → ℝ≥0∞) (o d : V) [IsTrafficNetwork Q o d]
    (lam β : ℝ) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    EuclideanSpace ℝ (Link Q) :=
  WithLp.toLp 2 fun e ↦ -(Real.log (barrierBound Q C o d lam β e - eqFlow Q o d z e) + 1)

/-- Raw ambient gradient of `barrierEntropy Q C o d lam β`. -/
private noncomputable def barrierRawGrad (C : Link Q → ℝ≥0∞) (o d : V) [IsTrafficNetwork Q o d]
    (lam β : ℝ) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    EuclideanSpace ℝ (TauCeti.SimplePath Q o d) :=
  β⁻¹ • (WithLp.toLp 2 (fun γ ↦ Real.log (z γ) + 1) +
    pathCost Q o d (barrierLinkGrad C o d lam β z))

/-- Ambient Fréchet derivative of `barrierEntropy` at any point with positive path coordinates and
positive link slacks. -/
private theorem hasFDerivAt_barrierEntropy (C : Link Q → ℝ≥0∞) (o d : V) [IsTrafficNetwork Q o d]
    (lam β : ℝ) {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz_pos : ∀ γ, 0 < z γ)
    (hz_slack : ∀ e, eqFlow Q o d z e < barrierBound Q C o d lam β e) :
    HasFDerivAt (barrierEntropy Q C o d lam β)
      (innerSL ℝ (barrierRawGrad C o d lam β z)) z := by
  let projP : TauCeti.SimplePath Q o d →
      (EuclideanSpace ℝ (TauCeti.SimplePath Q o d) →L[ℝ] ℝ) := EuclideanSpace.proj
  let projL : Link Q → (EuclideanSpace ℝ (Link Q) →L[ℝ] ℝ) := EuclideanSpace.proj
  have hd_path : HasFDerivAt (fun w : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) ↦
      ∑ γ, w γ * Real.log (w γ))
      (∑ γ, (Real.log (z γ) + 1) • projP γ) z := by
    refine HasFDerivAt.fun_sum fun γ _ ↦ ?_
    simpa [Function.comp_def, projP] using
      (Real.hasDerivAt_mul_log (hz_pos γ).ne').comp_hasFDerivAt z (projP γ).hasFDerivAt
  have hd_link : HasFDerivAt (fun w : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) ↦
      ∑ e, (barrierBound Q C o d lam β e - eqFlow Q o d w e) *
        Real.log (barrierBound Q C o d lam β e - eqFlow Q o d w e))
      (∑ e, (-(Real.log (barrierBound Q C o d lam β e - eqFlow Q o d z e) + 1)) •
        ((projL e).comp (eqFlow Q o d))) z := by
    refine HasFDerivAt.fun_sum fun e _ ↦ ?_
    have hslack_ne : barrierBound Q C o d lam β e - eqFlow Q o d z e ≠ 0 :=
      (sub_pos.2 (hz_slack e)).ne'
    have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) ↦
        barrierBound Q C o d lam β e - eqFlow Q o d w e)
        (-((projL e).comp (eqFlow Q o d))) z :=
      (((projL e).comp (eqFlow Q o d)).hasFDerivAt (x := z)).const_sub
        (barrierBound Q C o d lam β e)
    refine ((Real.hasDerivAt_mul_log hslack_ne).comp_hasFDerivAt z hlin).congr_fderiv ?_
    ext v
    simp only [smul_apply, neg_apply, ContinuousLinearMap.comp_apply, projL,
      EuclideanSpace.coe_proj, smul_eq_mul]
    ring
  refine ((hd_path.add hd_link).const_mul β⁻¹).congr_fderiv ?_
  ext v
  rw [innerSL_apply_apply, barrierRawGrad, real_inner_smul_left, inner_add_left,
    inner_pathCost_left]
  simp only [smul_apply, add_apply, sum_apply, ContinuousLinearMap.comp_apply, projP, projL,
    EuclideanSpace.coe_proj, smul_eq_mul]
  congr 1
  congr 1
  · simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  · simp only [barrierLinkGrad, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Convexity of `barrierDom Q C o d lam β`. -/
theorem convex_barrierDom (C : Link Q → ℝ≥0∞) (o d : V) [IsTrafficNetwork Q o d] (lam β : ℝ) :
    Convex ℝ (barrierDom Q C o d lam β) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  refine ⟨convex_pathSimplex Q o d lam hz₁.1 hz₂.1 ha hb hab, fun e ↦ ?_⟩
  have heq : eqFlow Q o d (a • z₁ + b • z₂) e =
      a * eqFlow Q o d z₁ e + b * eqFlow Q o d z₂ e := by simp [map_add, map_smul]
  rw [heq]
  calc a * eqFlow Q o d z₁ e + b * eqFlow Q o d z₂ e
      ≤ a * barrierBound Q C o d lam β e + b * barrierBound Q C o d lam β e :=
        add_le_add (mul_le_mul_of_nonneg_left (hz₁.2 e) ha)
          (mul_le_mul_of_nonneg_left (hz₂.2 e) hb)
    _ = barrierBound Q C o d lam β e := by rw [← add_mul, hab, one_mul]

/-- Capacity-respecting slack-entropy admissible perturbation `h_β` on `barrierDom Q C o d lam β`
for arbitrary sub-min-cut throughput `0 < lam < minCutCapacity Q C o d` and `0 < β`. -/
noncomputable def barrierEntropyPerturbation {C : Link Q → ℝ≥0∞} {o d : V}
    [IsTrafficNetwork Q o d] {lam β : ℝ}
    (hlam : 0 < lam) (hC : ∀ e, 0 < C e) (hlt : ENNReal.ofReal lam < minCutCapacity Q C o d)
    (hβ : 0 < β) :
    AdmissiblePerturbation Q C o d lam where
  dom := barrierDom Q C o d lam β
  intDom := barrierIntDom Q C o d lam β
  toFun := barrierEntropy Q C o d lam β
  projGrad z := simplexProj (TauCeti.SimplePath Q o d) (barrierRawGrad C o d lam β z)
  strongConvexModulus := (β * lam)⁻¹
  dom_subset := by
    intro z hz
    have hzS := (mem_pathSimplex_iff Q o d lam z).1 hz.1
    rw [mem_feasiblePathPrefs_iff, mem_feasibleFlows_iff]
    exact ⟨hz.1, fun e ↦ ⟨eqFlow_nonneg hzS.1 e,
      (ENNReal.ofReal_le_ofReal (hz.2 e)).trans_lt (ofReal_barrierBound_lt hlam hC hlt hβ e)⟩⟩
  isClosed_dom := by
    have hset : barrierDom Q C o d lam β = pathSimplex Q o d lam ∩
        ⋂ e : Link Q, {z | eqFlow Q o d z e ≤ barrierBound Q C o d lam β e} := by
      ext z; simp [barrierDom]
    rw [hset]
    exact (isClosed_pathSimplex Q o d lam).inter (isClosed_iInter fun e ↦
      isClosed_Iic.preimage ((EuclideanSpace.proj e).continuous.comp (eqFlow Q o d).continuous))
  convex_dom := convex_barrierDom C o d lam β
  intDom_subset_dom := fun _ hz ↦ ⟨hz.1, fun e ↦ (hz.2.2 e).le⟩
  intDom_subset_open := by
    intro z hz
    have hzS := (mem_pathSimplex_iff Q o d lam z).1 hz.1
    rw [mem_openPathPrefs_iff, mem_feasiblePathPrefs_iff, mem_feasibleFlows_iff]
    exact ⟨⟨hz.1, fun e ↦ ⟨eqFlow_nonneg hzS.1 e,
      (ENNReal.ofReal_le_ofReal (hz.2.2 e).le).trans_lt
        (ofReal_barrierBound_lt hlam hC hlt hβ e)⟩⟩, hz.2.1⟩
  intDom_nonempty := ⟨barrierRef Q C o d lam, barrierRef_mem_barrierIntDom hlam hC hlt hβ⟩
  convex_intDom := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    refine ⟨convex_pathSimplex Q o d lam hz₁.1 hz₂.1 ha hb hab, fun γ ↦ ?_, fun e ↦ ?_⟩
    · rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_add] at hab; subst hab; simpa using hz₂.2.1 γ
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hz₁.2.1 γ)) (mul_nonneg hb (hz₂.2.1 γ).le)
    · have heq : eqFlow Q o d (a • z₁ + b • z₂) e =
          a * eqFlow Q o d z₁ e + b * eqFlow Q o d z₂ e := by simp [map_add, map_smul]
      rw [heq]
      rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_add] at hab; subst hab; simpa using hz₂.2.2 e
      · calc a * eqFlow Q o d z₁ e + b * eqFlow Q o d z₂ e
            < a * barrierBound Q C o d lam β e + b * barrierBound Q C o d lam β e :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hz₁.2.2 e) ha')
                (mul_le_mul_of_nonneg_left (hz₂.2.2 e).le hb)
          _ = barrierBound Q C o d lam β e := by rw [← add_mul, hab, one_mul]
  segment_mem_intDom := by
    intro z hz z₀ hz₀ t ht
    have h1t : 0 < 1 - t := sub_pos.2 ht.2
    have hzS := (mem_pathSimplex_iff Q o d lam z).1 hz.1
    refine ⟨convex_pathSimplex Q o d lam hz.1 hz₀.1 h1t.le ht.1.le (by ring),
      fun γ ↦ add_pos_of_nonneg_of_pos (mul_nonneg h1t.le (hzS.1 γ)) (mul_pos ht.1 (hz₀.2.1 γ)),
      fun e ↦ ?_⟩
    have heq : eqFlow Q o d ((1 - t) • z + t • z₀) e =
        (1 - t) * eqFlow Q o d z e + t * eqFlow Q o d z₀ e := by simp [map_add, map_smul]
    rw [heq]
    calc (1 - t) * eqFlow Q o d z e + t * eqFlow Q o d z₀ e
        < (1 - t) * barrierBound Q C o d lam β e + t * barrierBound Q C o d lam β e :=
          add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hz.2 e) h1t.le)
            (mul_lt_mul_of_pos_left (hz₀.2.2 e) ht.1)
      _ = barrierBound Q C o d lam β e := by ring
  isOpen_rel := by
    let projP : TauCeti.SimplePath Q o d →
        (EuclideanSpace ℝ (TauCeti.SimplePath Q o d) →L[ℝ] ℝ) := EuclideanSpace.proj
    let projL : Link Q → (EuclideanSpace ℝ (Link Q) →L[ℝ] ℝ) := EuclideanSpace.proj
    let U₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) := ⋂ γ, {z | 0 < z γ}
    let U₂ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :=
      ⋂ e, {z | eqFlow Q o d z e < barrierBound Q C o d lam β e}
    have hU₁ : IsOpen U₁ := isOpen_iInter_of_finite fun γ ↦ isOpen_Ioi.preimage (projP γ).continuous
    have hU₂ : IsOpen U₂ := isOpen_iInter_of_finite fun e ↦
      isOpen_Iio.preimage ((projL e).continuous.comp (eqFlow Q o d).continuous)
    refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ?_, ?_⟩
    · ext z
      simp only [barrierIntDom, Set.mem_inter_iff, U₁, U₂, Set.mem_iInter, Set.mem_ofPred_eq]
      tauto
    · refine ContDiffOn.const_smul β⁻¹ ((ContDiffOn.sum fun γ _ ↦ ?_).add
        (ContDiffOn.sum fun e _ ↦ ?_))
      · have hproj : ContDiffOn ℝ 2
            (fun z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) ↦ z γ) (U₁ ∩ U₂) :=
          (projP γ).contDiff.contDiffOn
        exact hproj.mul (Real.contDiffOn_log.comp hproj fun z hz ↦
          (Set.mem_iInter.1 hz.1 γ).ne')
      · have hslack : ContDiffOn ℝ 2
            (fun z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) ↦
              barrierBound Q C o d lam β e - eqFlow Q o d z e) (U₁ ∩ U₂) :=
          contDiffOn_const.sub (((projL e).comp (eqFlow Q o d)).contDiff.contDiffOn)
        exact hslack.mul (Real.contDiffOn_log.comp hslack fun z hz ↦
          (sub_pos.2 (Set.mem_iInter.1 hz.2 e)).ne')
  continuousOn_toFun := (continuous_barrierEntropy Q C o d lam β).continuousOn
  projGrad_mem_zeroSum := fun _ ↦ simplexProj_idem _ _
  continuousOn_projGrad := by
    have hpath : ContinuousOn
        (fun z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) ↦
          WithLp.toLp 2 fun γ ↦ Real.log (z γ) + 1)
        (barrierIntDom Q C o d lam β) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : TauCeti.SimplePath Q o d ↦ ℝ)).symm.continuous.comp_continuousOn
        (continuousOn_pi.2 fun γ ↦ ?_)
      exact (Real.continuousOn_log.comp (EuclideanSpace.proj γ).continuous.continuousOn
        fun z hz ↦ (hz.2.1 γ).ne').add continuousOn_const
    have hlink : ContinuousOn (barrierLinkGrad C o d lam β) (barrierIntDom Q C o d lam β) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Link Q ↦ ℝ)).symm.continuous.comp_continuousOn
        (continuousOn_pi.2 fun e ↦ ?_)
      have hslack_cont : ContinuousOn
          (fun z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) ↦
            barrierBound Q C o d lam β e - eqFlow Q o d z e)
          (barrierIntDom Q C o d lam β) :=
        continuousOn_const.sub
          (((EuclideanSpace.proj e).continuous.comp (eqFlow Q o d).continuous).continuousOn)
      exact ((Real.continuousOn_log.comp hslack_cont fun z hz ↦
        (sub_pos.2 (hz.2.2 e)).ne').add continuousOn_const).neg
    have hraw : ContinuousOn (barrierRawGrad C o d lam β) (barrierIntDom Q C o d lam β) :=
      ContinuousOn.const_smul (hpath.add ((pathCost Q o d).continuous.comp_continuousOn hlink)) β⁻¹
    exact (simplexProj (TauCeti.SimplePath Q o d)).continuous.comp_continuousOn hraw
  hasFDerivWithinAt_intDom := by
    intro z hz
    have hzS := (mem_pathSimplex_iff Q o d lam z).1 hz.1
    exact hasFDerivWithinAt_simplexProj_of_hasFDerivAt
      (hasFDerivAt_barrierEntropy C o d lam β hz.2.1 hz.2.2)
      fun w hw ↦ ((mem_pathSimplex_iff Q o d lam w).1 hw.1).2.trans hzS.2.symm
  strongConvex_pos := by positivity
  strictConvexOn_toFun := by
    refine ⟨convex_barrierDom C o d lam β, fun z₁ hz₁ z₂ hz₂ hne a b ha hb hab ↦ ?_⟩
    have hz₁S := (mem_pathSimplex_iff Q o d lam z₁).1 hz₁.1
    have hz₂S := (mem_pathSimplex_iff Q o d lam z₂).1 hz₂.1
    obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀, z₁ γ₀ ≠ z₂ γ₀ := by
      by_contra hall; push Not at hall; exact hne (by ext γ; exact hall γ)
    rw [barrierEntropy_def, barrierEntropy_def, barrierEntropy_def, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← mul_assoc, mul_comm a β⁻¹, mul_comm b β⁻¹, mul_assoc, mul_assoc, ← mul_add]
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.2 hβ)
    have hpath_lt : ∑ γ, (a • z₁ + b • z₂) γ * Real.log ((a • z₁ + b • z₂) γ) <
        a * ∑ γ, z₁ γ * Real.log (z₁ γ) + b * ∑ γ, z₂ γ * Real.log (z₂ γ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_lt_sum (fun γ _ ↦ ?_) ⟨γ₀, Finset.mem_univ γ₀, ?_⟩
      · simpa [smul_eq_mul] using Real.convexOn_mul_log.2 (hz₁S.1 γ) (hz₂S.1 γ) ha.le hb.le hab
      · simpa [smul_eq_mul] using
          Real.strictConvexOn_mul_log.2 (hz₁S.1 γ₀) (hz₂S.1 γ₀) hγ₀ ha hb hab
    have hlink_le :
        (∑ e, (barrierBound Q C o d lam β e - eqFlow Q o d (a • z₁ + b • z₂) e) *
            Real.log (barrierBound Q C o d lam β e - eqFlow Q o d (a • z₁ + b • z₂) e)) ≤
        a * (∑ e, (barrierBound Q C o d lam β e - eqFlow Q o d z₁ e) *
            Real.log (barrierBound Q C o d lam β e - eqFlow Q o d z₁ e)) +
        b * (∑ e, (barrierBound Q C o d lam β e - eqFlow Q o d z₂ e) *
            Real.log (barrierBound Q C o d lam β e - eqFlow Q o d z₂ e)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      have hs₁ : 0 ≤ barrierBound Q C o d lam β e - eqFlow Q o d z₁ e := sub_nonneg.2 (hz₁.2 e)
      have hs₂ : 0 ≤ barrierBound Q C o d lam β e - eqFlow Q o d z₂ e := sub_nonneg.2 (hz₂.2 e)
      have haff : barrierBound Q C o d lam β e - eqFlow Q o d (a • z₁ + b • z₂) e =
          a * (barrierBound Q C o d lam β e - eqFlow Q o d z₁ e) +
            b * (barrierBound Q C o d lam β e - eqFlow Q o d z₂ e) := by
        simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc barrierBound Q C o d lam β e - (a * eqFlow Q o d z₁ e + b * eqFlow Q o d z₂ e)
            = (a + b) * barrierBound Q C o d lam β e -
                (a * eqFlow Q o d z₁ e + b * eqFlow Q o d z₂ e) := by rw [hab, one_mul]
          _ = a * (barrierBound Q C o d lam β e - eqFlow Q o d z₁ e) +
                b * (barrierBound Q C o d lam β e - eqFlow Q o d z₂ e) := by ring
      rw [haff]
      simpa [smul_eq_mul] using Real.convexOn_mul_log.2 hs₁ hs₂ ha.le hb.le hab
    linarith
  strongMono_projGrad := by
    intro z₁ hz₁ z₂ hz₂
    have hz₁S := (mem_pathSimplex_iff Q o d lam z₁).1 hz₁.1
    have hz₂S := (mem_pathSimplex_iff Q o d lam z₂).1 hz₂.1
    have hsum : ∑ γ, z₁ γ = ∑ γ, z₂ γ := hz₁S.2.trans hz₂S.2.symm
    rw [← map_sub, inner_simplexProj_eq_inner_of_sum_eq _ _ _ _ hsum]
    have hdecomp : barrierRawGrad C o d lam β z₁ - barrierRawGrad C o d lam β z₂ =
        β⁻¹ • ((WithLp.toLp 2 (fun γ ↦ Real.log (z₁ γ) + 1) -
          WithLp.toLp 2 (fun γ ↦ Real.log (z₂ γ) + 1)) +
          pathCost Q o d (barrierLinkGrad C o d lam β z₁ - barrierLinkGrad C o d lam β z₂)) := by
      simp [barrierRawGrad, ← smul_sub, ← map_sub, add_sub_add_comm]
    rw [hdecomp, real_inner_smul_left, inner_add_left, inner_pathCost_left, map_sub]
    have hpath_mono : lam⁻¹ * ‖z₁ - z₂‖ ^ 2 ≤
        ⟪WithLp.toLp 2 (fun γ ↦ Real.log (z₁ γ) + 1) -
          WithLp.toLp 2 (fun γ ↦ Real.log (z₂ γ) + 1), z₁ - z₂⟫ := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_le_sum fun γ _ ↦ ?_
      have h := inv_mul_sq_le_log_sub_mul_sub_barrier (hz₁.2.1 γ) (hz₂.2.1 γ)
        (coord_le_of_mem_pathSimplex hz₁.1 γ) (coord_le_of_mem_pathSimplex hz₂.1 γ)
      linarith [show (z₁ γ - z₂ γ) * (Real.log (z₁ γ) + 1 - (Real.log (z₂ γ) + 1)) =
        (Real.log (z₁ γ) - Real.log (z₂ γ)) * (z₁ γ - z₂ γ) by ring]
    have hlink_nn : 0 ≤ ⟪barrierLinkGrad C o d lam β z₁ - barrierLinkGrad C o d lam β z₂,
        eqFlow Q o d z₁ - eqFlow Q o d z₂⟫ := by
      simp only [barrierLinkGrad, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply,
        conj_trivial]
      refine Finset.sum_nonneg fun e _ ↦ ?_
      have hnn := log_sub_mul_sub_nonneg (sub_pos.2 (hz₁.2.2 e)) (sub_pos.2 (hz₂.2.2 e))
      linarith [show (eqFlow Q o d z₁ e - eqFlow Q o d z₂ e) *
        (-(Real.log (barrierBound Q C o d lam β e - eqFlow Q o d z₁ e) + 1) -
          -(Real.log (barrierBound Q C o d lam β e - eqFlow Q o d z₂ e) + 1)) =
        (Real.log (barrierBound Q C o d lam β e - eqFlow Q o d z₁ e) -
          Real.log (barrierBound Q C o d lam β e - eqFlow Q o d z₂ e)) *
        ((barrierBound Q C o d lam β e - eqFlow Q o d z₁ e) -
          (barrierBound Q C o d lam β e - eqFlow Q o d z₂ e)) by ring]
    calc (β * lam)⁻¹ * ‖z₁ - z₂‖ ^ 2
        = β⁻¹ * (lam⁻¹ * ‖z₁ - z₂‖ ^ 2) := by rw [mul_inv_rev, mul_comm lam⁻¹ β⁻¹, mul_assoc]
      _ ≤ β⁻¹ * (⟪WithLp.toLp 2 (fun γ ↦ Real.log (z₁ γ) + 1) -
            WithLp.toLp 2 (fun γ ↦ Real.log (z₂ γ) + 1), z₁ - z₂⟫ +
          ⟪barrierLinkGrad C o d lam β z₁ - barrierLinkGrad C o d lam β z₂,
            eqFlow Q o d z₁ - eqFlow Q o d z₂⟫) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hβ.le)
  tendsto_inner_projGrad_atTop := by
    classical
    intro z hz z₀ hz₀
    have hzS := (mem_pathSimplex_iff Q o d lam z).1 hz.1.1
    have hz₀S := (mem_pathSimplex_iff Q o d lam z₀).1 hz₀.1
    let s : Link Q → EuclideanSpace ℝ (TauCeti.SimplePath Q o d) → ℝ :=
      fun e w ↦ barrierBound Q C o d lam β e - eqFlow Q o d w e
    have hinner_eq : ∀ w ∈ barrierIntDom Q C o d lam β,
        ⟪simplexProj (TauCeti.SimplePath Q o d) (barrierRawGrad C o d lam β w), w - z₀⟫ =
          β⁻¹ * ((∑ γ, (Real.log (w γ) + 1) * (w γ - z₀ γ)) +
            ∑ e, (Real.log (s e w) + 1) * (s e w - s e z₀)) := by
      intro w hw
      have hwS := (mem_pathSimplex_iff Q o d lam w).1 hw.1
      have hsum : ∑ γ, w γ = ∑ γ, z₀ γ := hwS.2.trans hz₀S.2.symm
      rw [inner_simplexProj_eq_inner_of_sum_eq _ _ _ _ hsum, barrierRawGrad,
        real_inner_smul_left, inner_add_left, inner_pathCost_left, map_sub]
      congr 1
      congr 1
      · simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp only [barrierLinkGrad, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply,
          conj_trivial, s]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hpath_const : ∀ w ∈ barrierIntDom Q C o d lam β, ∀ γ,
        -1 - z₀ γ - z₀ γ * Real.log lam ≤ (Real.log (w γ) + 1) * (w γ - z₀ γ) := by
      intro w hw γ
      have hlog_le : Real.log (w γ) ≤ Real.log lam :=
        Real.log_le_log (hw.2.1 γ) (coord_le_of_mem_pathSimplex hw.1 γ)
      nlinarith [neg_one_sub_mul_log_le_barrier (u₀ := z₀ γ) (hw.2.1 γ), hz₀.2.1 γ]
    have hlink_const : ∀ w ∈ barrierIntDom Q C o d lam β, ∀ e,
        -1 - s e z₀ - s e z₀ * Real.log (barrierBound Q C o d lam β e) ≤
          (Real.log (s e w) + 1) * (s e w - s e z₀) := by
      intro w hw e
      have hwS := (mem_pathSimplex_iff Q o d lam w).1 hw.1
      have hsw_pos : 0 < s e w := sub_pos.2 (hw.2.2 e)
      have hsz₀_pos : 0 < s e z₀ := sub_pos.2 (hz₀.2.2 e)
      have hsw_le : s e w ≤ barrierBound Q C o d lam β e := by
        dsimp [s]; linarith [eqFlow_nonneg hwS.1 e]
      have hlog_le : Real.log (s e w) ≤ Real.log (barrierBound Q C o d lam β e) :=
        Real.log_le_log hsw_pos hsw_le
      nlinarith [neg_one_sub_mul_log_le_barrier (u₀ := s e z₀) hsw_pos]
    have hbd : (∃ γ₁, z γ₁ ≤ 0) ∨ ∃ e₁, s e₁ z ≤ 0 := by
      by_contra hnot; push Not at hnot
      exact hz.2 ⟨hz.1.1, hnot.1, fun e ↦ sub_pos.1 (hnot.2 e)⟩
    rcases hbd with ⟨γ₁, hγ₁_le⟩ | ⟨e₁, hs₁_le⟩
    · have hγ₁_zero : z γ₁ = 0 := le_antisymm hγ₁_le (hzS.1 γ₁)
      have hproj_gt : Filter.Tendsto
          (fun w : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) ↦ w γ₁)
          (nhdsWithin z (barrierIntDom Q C o d lam β)) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact hγ₁_zero ▸ ((EuclideanSpace.proj γ₁).continuous.continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds)
        · filter_upwards [self_mem_nhdsWithin] with w hw
          exact hw.2.1 γ₁
      have hterm_top : Filter.Tendsto
          (fun w : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) ↦
            -1 - z₀ γ₁ - z₀ γ₁ * Real.log (w γ₁))
          (nhdsWithin z (barrierIntDom Q C o d lam β)) Filter.atTop := by
        have hmul := Filter.tendsto_neg_atBot_atTop.comp
          ((Real.tendsto_log_nhdsGT_zero.comp hproj_gt).const_mul_atBot (hz₀.2.1 γ₁))
        simpa [sub_eq_add_neg, add_assoc] using
          tendsto_const_nhds (x := -1 - z₀ γ₁).add_atTop hmul
      let C_rest : ℝ :=
        (∑ γ ∈ Finset.univ.erase γ₁, (-1 - z₀ γ - z₀ γ * Real.log lam)) +
          ∑ e, (-1 - s e z₀ - s e z₀ * Real.log (barrierBound Q C o d lam β e))
      have hsum_top := (hterm_top.atTop_add (tendsto_const_nhds (x := C_rest))).const_mul_atTop
        (inv_pos.2 hβ)
      refine Filter.tendsto_atTop_mono' _ ?_ hsum_top
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [hinner_eq w hw]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hβ.le)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ γ₁), add_assoc]
      exact add_le_add (neg_one_sub_mul_log_le_barrier (hw.2.1 γ₁))
        (add_le_add (Finset.sum_le_sum fun γ _ ↦ hpath_const w hw γ)
          (Finset.sum_le_sum fun e _ ↦ hlink_const w hw e))
    · have hs₁_zero : s e₁ z = 0 := le_antisymm hs₁_le (sub_nonneg.2 (hz.1.2 e₁))
      have hs₁_cont : Continuous fun w : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) ↦ s e₁ w :=
        continuous_const.sub ((EuclideanSpace.proj e₁).continuous.comp (eqFlow Q o d).continuous)
      have hs₁_gt : Filter.Tendsto
          (fun w : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) ↦ s e₁ w)
          (nhdsWithin z (barrierIntDom Q C o d lam β)) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact hs₁_zero ▸ (hs₁_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        · filter_upwards [self_mem_nhdsWithin] with w hw
          exact sub_pos.2 (hw.2.2 e₁)
      have hsz₀_pos : 0 < s e₁ z₀ := sub_pos.2 (hz₀.2.2 e₁)
      have hterm_top : Filter.Tendsto
          (fun w : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) ↦
            -1 - s e₁ z₀ - s e₁ z₀ * Real.log (s e₁ w))
          (nhdsWithin z (barrierIntDom Q C o d lam β)) Filter.atTop := by
        have hmul := Filter.tendsto_neg_atBot_atTop.comp
          ((Real.tendsto_log_nhdsGT_zero.comp hs₁_gt).const_mul_atBot hsz₀_pos)
        simpa [sub_eq_add_neg, add_assoc] using
          tendsto_const_nhds (x := -1 - s e₁ z₀).add_atTop hmul
      let C_rest : ℝ :=
        (∑ γ, (-1 - z₀ γ - z₀ γ * Real.log lam)) +
          ∑ e ∈ Finset.univ.erase e₁,
            (-1 - s e z₀ - s e z₀ * Real.log (barrierBound Q C o d lam β e))
      have hsum_top := (hterm_top.atTop_add (tendsto_const_nhds (x := C_rest))).const_mul_atTop
        (inv_pos.2 hβ)
      refine Filter.tendsto_atTop_mono' _ ?_ hsum_top
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [hinner_eq w hw]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hβ.le)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₁)]
      have h1 := Finset.sum_le_sum fun γ (_ : γ ∈ Finset.univ) ↦ hpath_const w hw γ
      have h2 := neg_one_sub_mul_log_le_barrier (u₀ := s e₁ z₀) (sub_pos.2 (hw.2.2 e₁))
      have h3 := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ.erase e₁) ↦ hlink_const w hw e
      dsimp [C_rest]; linarith

@[simp]
theorem barrierEntropyPerturbation_dom {C : Link Q → ℝ≥0∞} {o d : V}
    [IsTrafficNetwork Q o d] {lam β : ℝ}
    (hlam : 0 < lam) (hC : ∀ e, 0 < C e) (hlt : ENNReal.ofReal lam < minCutCapacity Q C o d)
    (hβ : 0 < β) :
    (barrierEntropyPerturbation hlam hC hlt hβ).dom = barrierDom Q C o d lam β := by rfl

@[simp]
theorem barrierEntropyPerturbation_intDom {C : Link Q → ℝ≥0∞} {o d : V}
    [IsTrafficNetwork Q o d] {lam β : ℝ}
    (hlam : 0 < lam) (hC : ∀ e, 0 < C e) (hlt : ENNReal.ofReal lam < minCutCapacity Q C o d)
    (hβ : 0 < β) :
    (barrierEntropyPerturbation hlam hC hlt hβ).intDom = barrierIntDom Q C o d lam β := by rfl

@[simp]
theorem barrierEntropyPerturbation_toFun {C : Link Q → ℝ≥0∞} {o d : V}
    [IsTrafficNetwork Q o d] {lam β : ℝ}
    (hlam : 0 < lam) (hC : ∀ e, 0 < C e) (hlt : ENNReal.ofReal lam < minCutCapacity Q C o d)
    (hβ : 0 < β) :
    (barrierEntropyPerturbation hlam hC hlt hβ).toFun = barrierEntropy Q C o d lam β := by rfl

@[simp]
theorem barrierEntropyPerturbation_strongConvex_modulus {C : Link Q → ℝ≥0∞} {o d : V}
    [IsTrafficNetwork Q o d] {lam β : ℝ}
    (hlam : 0 < lam) (hC : ∀ e, 0 < C e) (hlt : ENNReal.ofReal lam < minCutCapacity Q C o d)
    (hβ : 0 < β) :
    (barrierEntropyPerturbation hlam hC hlt hβ).strongConvexModulus = (β * lam)⁻¹ := by rfl

/-- Uniform `O(β⁻¹)` bound on `barrierEntropy` across `barrierDom Q C o d lam β` with a constant
`M ≥ 0` independent of `β > 0` and `z`. -/
theorem exists_abs_barrierEntropy_le_div {C : Link Q → ℝ≥0∞} {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (hlam : 0 < lam) (hC : ∀ e, 0 < C e)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q C o d) :
    ∃ M ≥ 0, ∀ β > 0, ∀ z ∈ barrierDom Q C o d lam β,
      |barrierEntropy Q C o d lam β z| ≤ M / β := by
  let M : ℝ := (Fintype.card (TauCeti.SimplePath Q o d) : ℝ) * max 1 (lam * |Real.log lam|) +
    ∑ e : Link Q, max 1 (effLinkCap C lam e * |Real.log (effLinkCap C lam e)|)
  have hM_nn : 0 ≤ M :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (le_max_left _ _)))
      (Finset.sum_nonneg fun _ _ ↦ zero_le_one.trans (le_max_left _ _))
  refine ⟨M, hM_nn, fun β hβ z hz ↦ ?_⟩
  have hzS := (mem_pathSimplex_iff Q o d lam z).1 hz.1
  rw [barrierEntropy_def, abs_mul, abs_of_pos (inv_pos.2 hβ), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hβ.le
  · calc |∑ γ, z γ * Real.log (z γ)|
        ≤ ∑ γ, |z γ * Real.log (z γ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : TauCeti.SimplePath Q o d, max 1 (lam * |Real.log lam|) :=
          Finset.sum_le_sum fun γ _ ↦
            abs_mul_log_le_max_barrier (hzS.1 γ) (coord_le_of_mem_pathSimplex hz.1 γ)
      _ = (Fintype.card (TauCeti.SimplePath Q o d) : ℝ) * max 1 (lam * |Real.log lam|) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  · calc |∑ e, (barrierBound Q C o d lam β e - eqFlow Q o d z e) *
            Real.log (barrierBound Q C o d lam β e - eqFlow Q o d z e)|
        ≤ ∑ e, |(barrierBound Q C o d lam β e - eqFlow Q o d z e) *
            Real.log (barrierBound Q C o d lam β e - eqFlow Q o d z e)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e : Link Q, max 1 (effLinkCap C lam e * |Real.log (effLinkCap C lam e)|) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          have hs_nn : 0 ≤ barrierBound Q C o d lam β e - eqFlow Q o d z e := sub_nonneg.2 (hz.2 e)
          have hs_le : barrierBound Q C o d lam β e - eqFlow Q o d z e ≤ effLinkCap C lam e := by
            linarith [barrierBound_lt_effLinkCap hlam hC hlt hβ e, eqFlow_nonneg hzS.1 e]
          exact abs_mul_log_le_max_barrier hs_nn hs_le

/-- The supremum of `|barrierEntropy Q C o d lam β z|` over `z ∈ barrierDom Q C o d lam β` tends
to `0` as `β → +∞`. -/
theorem tendsto_sSup_abs_barrierEntropy_atTop {C : Link Q → ℝ≥0∞} {o d : V}
    [IsTrafficNetwork Q o d] {lam : ℝ}
    (hlam : 0 < lam) (hC : ∀ e, 0 < C e) (hlt : ENNReal.ofReal lam < minCutCapacity Q C o d) :
    Filter.Tendsto
      (fun β : ℝ ↦
        sSup ((fun z ↦ |barrierEntropy Q C o d lam β z|) '' barrierDom Q C o d lam β))
      Filter.atTop (𝓝 0) := by
  obtain ⟨M, -, hM⟩ := exists_abs_barrierEntropy_le_div hlam hC hlt
  have hup : Filter.Tendsto (fun β : ℝ ↦ M / β) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    have href_dom : barrierRef Q C o d lam ∈ barrierDom Q C o d lam β :=
      (barrierEntropyPerturbation hlam hC hlt hβ).intDom_subset_dom
        (barrierRef_mem_barrierIntDom hlam hC hlt hβ)
    have hmem : |barrierEntropy Q C o d lam β (barrierRef Q C o d lam)| ∈
        (fun z ↦ |barrierEntropy Q C o d lam β z|) '' barrierDom Q C o d lam β :=
      ⟨barrierRef Q C o d lam, href_dom, rfl⟩
    have hbdd : BddAbove ((fun z ↦ |barrierEntropy Q C o d lam β z|) ''
        barrierDom Q C o d lam β) :=
      ⟨M / β, by rintro _ ⟨z, hz, rfl⟩; exact hM β hβ z hz⟩
    exact (abs_nonneg _).trans (le_csSup hbdd hmem)
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    have href_dom : barrierRef Q C o d lam ∈ barrierDom Q C o d lam β :=
      (barrierEntropyPerturbation hlam hC hlt hβ).intDom_subset_dom
        (barrierRef_mem_barrierIntDom hlam hC hlt hβ)
    have hne : ((fun z ↦ |barrierEntropy Q C o d lam β z|) '' barrierDom Q C o d lam β).Nonempty :=
      ⟨_, barrierRef Q C o d lam, href_dom, rfl⟩
    exact csSup_le hne (by rintro _ ⟨z, hz, rfl⟩; exact hM β hβ z hz)

/-- Convex contraction `(1 - 2 ε(β)) z + 2 ε(β) zRef` approximating any point
`z ∈ closure (feasiblePathPrefs Q C o d lam)` from inside `barrierIntDom Q C o d lam β`. -/
noncomputable def barrierApprox (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) [IsTrafficNetwork Q o d]
    (lam β : ℝ) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    EuclideanSpace ℝ (TauCeti.SimplePath Q o d) :=
  (1 - 2 * barrierEps β) • z + (2 * barrierEps β) • barrierRef Q C o d lam

/-- Definitional expansion of `barrierApprox`. -/
theorem barrierApprox_def (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) [IsTrafficNetwork Q o d]
    (lam β : ℝ) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    barrierApprox Q C o d lam β z =
      (1 - 2 * barrierEps β) • z + (2 * barrierEps β) • barrierRef Q C o d lam := by rfl

/-- For every `z ∈ closure (feasiblePathPrefs Q C o d lam)` and `0 < β`,
`barrierApprox Q C o d lam β z` belongs to `barrierIntDom Q C o d lam β`. -/
theorem barrierApprox_mem_barrierIntDom {C : Link Q → ℝ≥0∞} {o d : V} [IsTrafficNetwork Q o d]
    {lam β : ℝ} (hlam : 0 < lam) (hC : ∀ e, 0 < C e)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q C o d) (hβ : 0 < β)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ closure (feasiblePathPrefs Q C o d lam)) :
    barrierApprox Q C o d lam β z ∈ barrierIntDom Q C o d lam β := by
  have hrefO := (mem_openPathPrefs_iff Q C o d lam _).1 (barrierRef_mem_openPathPrefs hlam hC hlt)
  have hrefS := ((mem_feasiblePathPrefs_iff Q C o d lam _).1 hrefO.1).1
  have hne : (feasiblePathPrefs Q C o d lam).Nonempty := ⟨barrierRef Q C o d lam, hrefO.1⟩
  rw [closure_feasiblePathPrefs_eq hne] at hz
  have hzS := (mem_pathSimplex_iff Q o d lam z).1 hz.1
  have ht_pos : 0 < 2 * barrierEps β := mul_pos (by norm_num) (barrierEps_pos hβ)
  have ht_lt : 2 * barrierEps β < 1 := two_mul_barrierEps_lt_one hβ
  have h1t : 0 < 1 - 2 * barrierEps β := sub_pos.2 ht_lt
  refine ⟨convex_pathSimplex Q o d lam hz.1 hrefS h1t.le ht_pos.le (by ring),
    fun γ ↦ add_pos_of_nonneg_of_pos (mul_nonneg h1t.le (hzS.1 γ)) (mul_pos ht_pos (hrefO.2 γ)),
    fun e ↦ ?_⟩
  have hz_le_inf : ENNReal.ofReal (eqFlow Q o d z e) ≤ C e ⊓ ENNReal.ofReal (lam + 1) :=
    le_inf (hz.2 e) (ENNReal.ofReal_le_ofReal ((eqFlow_le_lam hz.1 e).trans (by linarith)))
  have hz_le : eqFlow Q o d z e ≤ effLinkCap C lam e :=
    (ENNReal.ofReal_le_iff_le_toReal (inf_ofReal_add_one_ne_top C lam e)).1 hz_le_inf
  have hslack_pos : 0 < barrierRefSlack Q C o d lam e := barrierRefSlack_pos hlam hC hlt e
  have heps_pos : 0 < barrierEps β := barrierEps_pos hβ
  have heq : eqFlow Q o d (barrierApprox Q C o d lam β z) e =
      (1 - 2 * barrierEps β) * eqFlow Q o d z e +
        (2 * barrierEps β) * eqFlow Q o d (barrierRef Q C o d lam) e := by
    simp [barrierApprox_def, map_add, map_smul]
  rw [heq, barrierBound_def]
  have href_eq : eqFlow Q o d (barrierRef Q C o d lam) e =
      effLinkCap C lam e - barrierRefSlack Q C o d lam e := by
    rw [barrierRefSlack_def]; ring
  rw [href_eq]
  linarith [mul_le_mul_of_nonneg_left hz_le h1t.le, mul_pos heps_pos hslack_pos]

/-- For every `z ∈ closure (feasiblePathPrefs Q C o d lam)` and `0 < β`,
`barrierApprox Q C o d lam β z` belongs to `barrierDom Q C o d lam β`. -/
theorem barrierApprox_mem_barrierDom {C : Link Q → ℝ≥0∞} {o d : V} [IsTrafficNetwork Q o d]
    {lam β : ℝ} (hlam : 0 < lam) (hC : ∀ e, 0 < C e)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q C o d) (hβ : 0 < β)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ closure (feasiblePathPrefs Q C o d lam)) :
    barrierApprox Q C o d lam β z ∈ barrierDom Q C o d lam β :=
  (barrierEntropyPerturbation hlam hC hlt hβ).intDom_subset_dom
    (barrierApprox_mem_barrierIntDom hlam hC hlt hβ hz)

/-- As `β → +∞`, `barrierApprox Q C o d lam β z` converges to `z` for every `z`. -/
theorem tendsto_barrierApprox_atTop (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) [IsTrafficNetwork Q o d]
    (lam : ℝ) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    Filter.Tendsto (fun β : ℝ ↦ barrierApprox Q C o d lam β z) Filter.atTop (𝓝 z) := by
  have h2eps : Filter.Tendsto (fun β : ℝ ↦ 2 * barrierEps β) Filter.atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul tendsto_barrierEps_atTop
  have h1 : Filter.Tendsto (fun β : ℝ ↦ (1 - 2 * barrierEps β) • z)
      Filter.atTop (𝓝 ((1 - (0 : ℝ)) • z)) :=
    (tendsto_const_nhds.sub h2eps).smul_const z
  have h2 : Filter.Tendsto (fun β : ℝ ↦ (2 * barrierEps β) • barrierRef Q C o d lam)
      Filter.atTop (𝓝 ((0 : ℝ) • barrierRef Q C o d lam)) :=
    h2eps.smul_const _
  simpa [barrierApprox_def] using h1.add h2

/-- Sequential domain exhaustion `\mathcal{Z}_{\beta_k} \to \overline{\mathcal{Z}}`: for any
diverging positive sequence `βseq → +∞` and any `z ∈ closure (feasiblePathPrefs Q C o d lam)`,
there exists a sequence `zseq k ∈ barrierDom Q C o d lam (βseq k)` converging to `z`. -/
theorem exists_seq_mem_barrierDom_tendsto {C : Link Q → ℝ≥0∞} {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (hlam : 0 < lam) (hC : ∀ e, 0 < C e)
    (hlt : ENNReal.ofReal lam < minCutCapacity Q C o d)
    {βseq : ℕ → ℝ} (hβ_pos : ∀ k, 0 < βseq k)
    (hβ_top : Filter.Tendsto βseq Filter.atTop Filter.atTop)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ closure (feasiblePathPrefs Q C o d lam)) :
    ∃ zseq : ℕ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d),
      (∀ k, zseq k ∈ barrierDom Q C o d lam (βseq k)) ∧
        Filter.Tendsto zseq Filter.atTop (𝓝 z) :=
  ⟨fun k ↦ barrierApprox Q C o d lam (βseq k) z,
    fun k ↦ barrierApprox_mem_barrierDom hlam hC hlt (hβ_pos k) hz,
    (tendsto_barrierApprox_atTop Q C o d lam z).comp hβ_top⟩

end NetworkBarrier

end BarrierPerturbation

end Papers.arxiv_1902_00946
