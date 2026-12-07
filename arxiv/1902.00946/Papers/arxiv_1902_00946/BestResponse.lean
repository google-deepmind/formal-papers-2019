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

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_1902_00946.Latency
public import Papers.arxiv_1902_00946.Network

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Admissible Perturbations, Perturbed Best Response, and Logit Best Response

This module formalizes the general admissible perturbation framework, perturbed best-response
mappings, and explicit negative-entropy / logit best responses for Giacomo Como and Rosario
Maggistro, *Distributed Dynamic Pricing of Multiscale Transportation Networks*
(`arXiv:1902.00946v3`), under standard Lean axioms. Capacity-respecting slack-entropy barrier
perturbations for arbitrary sub-min-cut throughput are constructed in
`Papers.arxiv_1902_00946.BarrierPerturbation`.

## Main declarations

* **Simplex projection & admissible perturbations**: `simplexProj_const`, `norm_simplexProj_le`,
  `hasFDerivWithinAt_simplexProj_of_hasFDerivAt`, `AdmissiblePerturbation`,
  `AdmissiblePerturbation.exists_compact_convex_sublevel_projGrad`,
  `AdmissiblePerturbation.existsUnique_isMinOn_add`,
  `AdmissiblePerturbation.mem_intDom_of_isMinOn_add`,
  `AdmissiblePerturbation.projGrad_eq_neg_of_isMinOn_add`.
* **General perturbed best response**: `perturbedBR`, `perturbedBR_mem_intDom`, `perturbedBR_le`,
  `projGrad_perturbedBR`, `eq_perturbedBR_iff_projGrad_eq`,
  `inner_add_projGrad_perturbedBR_sub`, `norm_perturbedBR_sub_le`, `lipschitzWith_perturbedBR`,
  `continuous_perturbedBR`.
* **Negative entropy & logit best response**: `negEntropy`, `abs_negEntropy_le`, `logitBR`,
  `logitBR_apply_eq_mul_softmax`, `logitBR_pos`, `logitBR_mem_pathSimplex`,
  `iSup_eqFlow_logitBR_eq_lam`, `feasiblePathPrefs_eq_pathSimplex_iff`,
  `exists_logitBR_notMem_feasiblePathPrefs_of_lt_lam`,
  `closure_range_logitBR_subset_feasiblePathPrefs_iff`, `negEntropyPerturbation`,
  `perturbedBR_negEntropyPerturbation`.

## Source correspondence

Formalized from `tolls_TAC_rev_2_submitted_Arxiv.tex`
(`arXiv:1902.00946v3`): projected gradient (`\tilde{\nabla} f = \Phi \nabla f`, lines 626–628);
logit best response (Section II.3, Eqs. (17)–(18), lines 885–898); negative entropy
and admissible perturbations (Section IV, Eqs. (31)–(33), lines 1235–1255); compact sublevels,
interior minimizers, and Bregman dissipation (lines 1461–1472, 1568–1580, 1626–1645).

## Formalization notes

In `tolls_TAC_rev_2_submitted_Arxiv.tex` (`arXiv:1902.00946v3`, Section II.3, Eq. (18),
line 889 and Section IV, Eq. (32), lines 1240–1248): for `lam ≥ 0` and `β > 0`,
`⨆_{l ≥ 0} eqFlow (logitBR Q o d lam β l 0) e = lam` on every link `e`
(`iSup_eqFlow_logitBR_eq_lam`), so `feasiblePathPrefs Q C o d lam = pathSimplex Q o d lam` if
and only if `∀ e, ENNReal.ofReal lam < C e` (`feasiblePathPrefs_eq_pathSimplex_iff`). When
`min_e C_e ≤ lam < minCutCapacity Q C o d`, `AdmissiblePerturbation` applies via the
slack-entropy barrier family in `Papers.arxiv_1902_00946.BarrierPerturbation`.
-/

public section

namespace Papers.arxiv_1902_00946

open Filter Finset Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-! ### 1. Simplex Projection Helpers and Admissible Perturbations -/

section SimplexProjHelpers

/-- On a nonempty finite index type `α`, `simplexProj α` annihilates constant vectors. -/
theorem simplexProj_const (α : Type*) [Fintype α] [Nonempty α] (c : ℝ) :
    simplexProj α (WithLp.toLp 2 fun _ ↦ c) = 0 := by
  ext i; simp [simplexProj_apply, Finset.sum_const, nsmul_eq_mul]

/-- Orthogonal projection `simplexProj α` is norm-nonincreasing (`‖Φ v‖ ≤ ‖v‖`). -/
theorem norm_simplexProj_le (α : Type*) [Fintype α] (v : EuclideanSpace ℝ α) :
    ‖simplexProj α v‖ ≤ ‖v‖ := by
  by_cases hv : ‖simplexProj α v‖ = 0
  · rw [hv]; exact norm_nonneg v
  · have hpos : 0 < ‖simplexProj α v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    have hsq : ‖simplexProj α v‖ ^ 2 ≤ ‖v‖ * ‖simplexProj α v‖ := by
      calc ‖simplexProj α v‖ ^ 2
          = ⟪simplexProj α v, simplexProj α v⟫ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪v, simplexProj α (simplexProj α v)⟫ := inner_simplexProj_left α v _
        _ = ⟪v, simplexProj α v⟫ := by rw [simplexProj_idem]
        _ ≤ ‖v‖ * ‖simplexProj α v‖ := real_inner_le_norm v (simplexProj α v)
    nlinarith

/-- On any subset `s` of `{w | ∑ i, w i = ∑ i, z i}`, an ambient Fréchet derivative `innerSL ℝ g`
at `z` induces a within-`s` Fréchet derivative with gradient `simplexProj α g`. -/
theorem hasFDerivWithinAt_simplexProj_of_hasFDerivAt {α : Type*} [Fintype α]
    {f : EuclideanSpace ℝ α → ℝ} {g z : EuclideanSpace ℝ α} {s : Set (EuclideanSpace ℝ α)}
    (hf : HasFDerivAt f (innerSL ℝ g) z) (hsum : ∀ w ∈ s, ∑ i, w i = ∑ i, z i) :
    HasFDerivWithinAt f (innerSL ℝ (simplexProj α g)) s z := by
  let u : EuclideanSpace ℝ α := simplexProj α g - g
  let f₁ : EuclideanSpace ℝ α → ℝ := fun w ↦ f w + (innerSL ℝ u w - innerSL ℝ u z)
  have hf₁ : HasFDerivWithinAt f₁ (innerSL ℝ g + innerSL ℝ u) s z :=
    hf.hasFDerivWithinAt.add (((innerSL ℝ u).hasFDerivAt.sub_const _).hasFDerivWithinAt)
  have hL : innerSL ℝ g + innerSL ℝ u = innerSL ℝ (simplexProj α g) := by
    ext w; simp [u, innerSL_apply_apply]
  rw [hL] at hf₁
  refine hf₁.congr (fun w hw ↦ ?_) (by simp [f₁])
  have heq : ⟪simplexProj α g, w - z⟫ = ⟪g, w - z⟫ :=
    inner_simplexProj_eq_inner_of_sum_eq α g w z (hsum w hw)
  have hzero : innerSL ℝ u w - innerSL ℝ u z = 0 := by
    rw [innerSL_apply_apply, innerSL_apply_apply, ← inner_sub_right, inner_sub_left, heq,
      sub_self]
  dsimp only [f₁]; rw [hzero, add_zero]

end SimplexProjHelpers

section AdmissiblePerturbations

variable {V : Type*}

/-- An admissible perturbation `h : \mathcal{Z}_h → ℝ` on a closed convex subset `\mathcal{Z}_h`
of `feasiblePathPrefs Q C o d lam`, with relative interior `\mathcal{Z}_h^\circ`, projected
gradient `\tilde{\nabla} h = \Phi \nabla h`, strong convexity modulus `\mu > 0`, twice continuous
differentiability on an ambient open neighborhood of `\mathcal{Z}_h^\circ`, and boundary steepness
towards `\mathcal{Z}_h \setminus \mathcal{Z}_h^\circ`. -/
structure AdmissiblePerturbation (Q : V → V → Type*) [Fintype V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (C : Link Q → ℝ≥0∞) (o d : V) (lam : ℝ) where
  /-- Closed convex domain `\mathcal{Z}_h ⊆ \mathcal{Z}`. -/
  dom : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))
  /-- Relative interior `\mathcal{Z}_h^\circ` in `pathSimplex Q o d lam`. -/
  intDom : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))
  /-- Perturbation function `h : \mathcal{Z}_h → ℝ`. -/
  toFun : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) → ℝ
  /-- Projected gradient `\tilde{\nabla} h(z) = \Phi \nabla h(z)`. -/
  projGrad :
    EuclideanSpace ℝ (TauCeti.SimplePath Q o d) → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)
  /-- Strong monotonicity modulus `\mu > 0` of `projGrad` on `intDom`. -/
  strongConvexModulus : ℝ
  /-- `\mathcal{Z}_h` is contained in `feasiblePathPrefs Q C o d lam`. -/
  dom_subset : dom ⊆ feasiblePathPrefs Q C o d lam
  /-- `\mathcal{Z}_h` is closed. -/
  isClosed_dom : IsClosed dom
  /-- `\mathcal{Z}_h` is convex. -/
  convex_dom : Convex ℝ dom
  /-- `\mathcal{Z}_h^\circ` is contained in `\mathcal{Z}_h`. -/
  intDom_subset_dom : intDom ⊆ dom
  /-- `\mathcal{Z}_h^\circ` consists of strictly positive feasible path preferences. -/
  intDom_subset_open : intDom ⊆ openPathPrefs Q C o d lam
  /-- `\mathcal{Z}_h^\circ` is nonempty. -/
  intDom_nonempty : intDom.Nonempty
  /-- `\mathcal{Z}_h^\circ` is convex. -/
  convex_intDom : Convex ℝ intDom
  /-- Open segments from any point of `dom` to any point of `intDom` lie in `intDom`. -/
  segment_mem_intDom :
    ∀ z ∈ dom, ∀ z₀ ∈ intDom, ∀ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) • z + t • z₀ ∈ intDom
  /-- `intDom` is relatively open in `pathSimplex` on an open set `U` where `toFun` is `C^2`. -/
  isOpen_rel :
    ∃ U, IsOpen U ∧ intDom = U ∩ pathSimplex Q o d lam ∧ ContDiffOn ℝ 2 toFun U
  /-- `toFun` is continuous on `dom`. -/
  continuousOn_toFun : ContinuousOn toFun dom
  /-- `projGrad z` lies in the zero-sum subspace. -/
  projGrad_mem_zeroSum : ∀ z, simplexProj (TauCeti.SimplePath Q o d) (projGrad z) = projGrad z
  /-- `projGrad` is continuous on `intDom`. -/
  continuousOn_projGrad : ContinuousOn projGrad intDom
  /-- Within-`dom` Fréchet differentiability of `toFun` with gradient `projGrad z` on `intDom`. -/
  hasFDerivWithinAt_intDom : ∀ z ∈ intDom, HasFDerivWithinAt toFun (innerSL ℝ (projGrad z)) dom z
  /-- Strict positivity of `strongConvexModulus`. -/
  strongConvex_pos : 0 < strongConvexModulus
  /-- Strict convexity of `toFun` on `dom`. -/
  strictConvexOn_toFun : StrictConvexOn ℝ dom toFun
  /-- Strong monotonicity of `projGrad` on `intDom`. -/
  strongMono_projGrad :
    ∀ z₁ ∈ intDom, ∀ z₂ ∈ intDom,
      strongConvexModulus * ‖z₁ - z₂‖ ^ 2 ≤ ⟪projGrad z₁ - projGrad z₂, z₁ - z₂⟫
  /-- Inward boundary steepness of `projGrad` at every boundary point `z ∈ dom \ intDom`. -/
  tendsto_inner_projGrad_atTop :
    ∀ z ∈ dom \ intDom, ∀ z₀ ∈ intDom,
      Filter.Tendsto (fun w ↦ ⟪projGrad w, w - z₀⟫) (nhdsWithin z intDom) Filter.atTop

section AdmissiblePerturbationAPI

variable {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
  {C : Link Q → ℝ≥0∞} {o d : V} {lam : ℝ} (h : AdmissiblePerturbation Q C o d lam)

/-- The domain `h.dom` of an admissible perturbation is nonempty. -/
theorem AdmissiblePerturbation.dom_nonempty : h.dom.Nonempty :=
  h.intDom_nonempty.mono h.intDom_subset_dom

/-- Every point of `h.dom` belongs to `pathSimplex Q o d lam`. -/
theorem AdmissiblePerturbation.dom_subset_pathSimplex : h.dom ⊆ pathSimplex Q o d lam :=
  fun _ hz ↦ ((mem_feasiblePathPrefs_iff Q C o d lam _).1 (h.dom_subset hz)).1

/-- The domain `h.dom` of an admissible perturbation is bounded. -/
theorem AdmissiblePerturbation.isBounded_dom : Bornology.IsBounded h.dom :=
  (isBounded_feasiblePathPrefs Q C o d lam).subset h.dom_subset

/-- The domain `h.dom` of an admissible perturbation is compact. -/
theorem AdmissiblePerturbation.isCompact_dom : IsCompact h.dom :=
  Metric.isCompact_iff_isClosed_bounded.2 ⟨h.isClosed_dom, h.isBounded_dom⟩

/-- The coordinates of `h.projGrad z` sum to zero. -/
theorem AdmissiblePerturbation.sum_projGrad_eq_zero
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    ∑ γ, h.projGrad z γ = 0 := by
  rw [← h.projGrad_mem_zeroSum z]
  exact sum_simplexProj (TauCeti.SimplePath Q o d) (h.projGrad z)

/-- `h.intDom` is relatively open in the affine hyperplane `{z | ∑ γ, z γ = lam}`. -/
theorem AdmissiblePerturbation.exists_isOpen_inter_sum_eq :
    ∃ U' : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
      IsOpen U' ∧ h.intDom = U' ∩ {z | ∑ γ, z γ = lam} := by
  obtain ⟨U, hU, hint, -⟩ := h.isOpen_rel
  let P : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) := ⋂ γ, {z | 0 < z γ}
  have hP : IsOpen P := isOpen_iInter_of_finite fun γ ↦
    isOpen_Ioi.preimage (EuclideanSpace.proj γ).continuous
  refine ⟨U ∩ P, hU.inter hP, Set.ext fun z ↦ ⟨fun hz ↦ ?_, fun ⟨⟨hzU, hzP⟩, hsum⟩ ↦ ?_⟩⟩
  · have hopen := (mem_openPathPrefs_iff Q C o d lam z).1 (h.intDom_subset_open hz)
    have hsimp := (mem_pathSimplex_iff Q o d lam z).1
      ((mem_feasiblePathPrefs_iff Q C o d lam z).1 hopen.1).1
    rw [hint] at hz
    exact ⟨⟨hz.1, Set.mem_iInter.2 hopen.2⟩, hsimp.2⟩
  · rw [hint]
    exact ⟨hzU, (mem_pathSimplex_iff Q o d lam z).2
      ⟨fun γ ↦ (Set.mem_iInter.1 hzP γ).le, hsum⟩⟩

/-- Directional derivative of `h.toFun` at `z ∈ h.intDom` towards any `w` with `∑ γ, w γ = lam`. -/
theorem AdmissiblePerturbation.hasDerivAt_segment
    {z w : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ h.intDom)
    (hw : ∑ γ, w γ = lam) :
    HasDerivAt (fun t : ℝ ↦ h.toFun ((1 - t) • z + t • w)) ⟪h.projGrad z, w - z⟫ 0 := by
  obtain ⟨U', hU', hint'⟩ := h.exists_isOpen_inter_sum_eq
  have hz_sum : ∑ γ, z γ = lam :=
    ((mem_pathSimplex_iff Q o d lam z).1 (h.dom_subset_pathSimplex (h.intDom_subset_dom hz))).2
  let φ : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d) := fun t ↦ (1 - t) • z + t • w
  have hφ0 : φ 0 = z := by simp [φ]
  have hφ_deriv : HasDerivAt φ (w - z) 0 := by
    have hd : HasDerivAt (fun t : ℝ ↦ z + t • (w - z)) (w - z) 0 := by
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (w - z)).const_add z
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    ext i; simp only [φ, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hφ_mem : ∀ᶠ t in 𝓝 (0 : ℝ), φ t ∈ h.dom := by
    have hzU' : φ 0 ∈ U' := by rw [hφ0]; rw [hint'] at hz; exact hz.1
    filter_upwards [hφ_deriv.continuousAt.preimage_mem_nhds (hU'.mem_nhds hzU')] with t htU'
    apply h.intDom_subset_dom; rw [hint']; refine ⟨htU', ?_⟩
    simp only [Set.mem_ofPred_eq, φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hz_sum, hw]
    ring
  have hf : HasFDerivWithinAt h.toFun (innerSL ℝ (h.projGrad (φ 0))) h.dom (φ 0) :=
    hφ0.symm ▸ h.hasFDerivWithinAt_intDom z hz
  have hcomp := hf.comp_hasDerivAt 0 hφ_deriv hφ_mem
  rw [hφ0, innerSL_apply_apply] at hcomp
  exact hcomp

/-- Chain rule for `t ↦ h.toFun (z t)` along a differentiable curve locally in `h.dom` passing
through `z t₀ ∈ h.intDom`. -/
theorem AdmissiblePerturbation.hasDerivAt_comp
    {z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    {z' : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} {t₀ : ℝ}
    (hz : z t₀ ∈ h.intDom) (hdom : ∀ᶠ t in 𝓝 t₀, z t ∈ h.dom) (hz' : HasDerivAt z z' t₀) :
    HasDerivAt (fun t ↦ h.toFun (z t)) ⟪h.projGrad (z t₀), z'⟫ t₀ := by
  simpa [Function.comp_def, innerSL_apply_apply] using
    (h.hasFDerivWithinAt_intDom (z t₀) hz).comp_hasDerivAt t₀ hz' hdom

/-- Within-set chain rule for `t ↦ h.toFun (z t)` along a curve mapping `s` into `h.dom` with
`z t₀ ∈ h.intDom`. -/
theorem AdmissiblePerturbation.hasDerivWithinAt_comp
    {z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    {z' : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} {s : Set ℝ} {t₀ : ℝ}
    (hz : z t₀ ∈ h.intDom) (hdom : Set.MapsTo z s h.dom) (hz' : HasDerivWithinAt z z' s t₀) :
    HasDerivWithinAt (fun t ↦ h.toFun (z t)) ⟪h.projGrad (z t₀), z'⟫ s t₀ := by
  simpa [Function.comp_def, innerSL_apply_apply] using
    (h.hasFDerivWithinAt_intDom (z t₀) hz).comp_hasDerivWithinAt t₀ hz' hdom

/-- Boundary steepness (`\lim_{w \to z} ‖\tilde{\nabla} h(w)‖ = +∞`) at `z ∈ h.dom \ h.intDom`. -/
theorem AdmissiblePerturbation.tendsto_norm_projGrad_atTop
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ h.dom \ h.intDom) :
    Filter.Tendsto (fun w ↦ ‖h.projGrad w‖) (nhdsWithin z h.intDom) Filter.atTop := by
  obtain ⟨z₀, hz₀⟩ := h.intDom_nonempty
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall z₀).1 h.isBounded_dom
  let D : ℝ := max R 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  rw [Filter.tendsto_atTop]; intro M
  have htend := (Filter.tendsto_atTop.1 (h.tendsto_inner_projGrad_atTop z hz z₀ hz₀))
    (max M 0 * D)
  filter_upwards [htend, self_mem_nhdsWithin] with w hw hw_int
  have hw_dist : ‖w - z₀‖ ≤ D := by
    have hball := hR (h.intDom_subset_dom hw_int)
    rw [Metric.mem_closedBall, dist_eq_norm] at hball
    exact hball.trans (le_max_left R 1)
  have hcs : ⟪h.projGrad w, w - z₀⟫ ≤ ‖h.projGrad w‖ * D :=
    (real_inner_le_norm (h.projGrad w) (w - z₀)).trans
      (mul_le_mul_of_nonneg_left hw_dist (norm_nonneg _))
  exact (le_max_left M 0).trans (le_of_mul_le_mul_right (hw.trans hcs) hD_pos)

/-- Every norm sublevel `{z ∈ h.intDom | ‖h.projGrad z‖ ≤ R}` is contained in a compact convex
subset `K ⊆ h.intDom`. -/
theorem AdmissiblePerturbation.exists_compact_convex_sublevel_projGrad (R : ℝ) :
    ∃ K ⊆ h.intDom, IsCompact K ∧ Convex ℝ K ∧
      {z ∈ h.intDom | ‖h.projGrad z‖ ≤ R} ⊆ K := by
  let S := {z ∈ h.intDom | ‖h.projGrad z‖ ≤ R}
  have hS_sub_dom : closure S ⊆ h.dom :=
    closure_minimal (fun _ hz ↦ h.intDom_subset_dom hz.1) h.isClosed_dom
  have hS_sub_int : closure S ⊆ h.intDom := fun z hz_cl ↦ by
    by_contra hz_not
    have hne : (nhdsWithin z S).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz_cl
    have htend : Filter.Tendsto (fun w ↦ ‖h.projGrad w‖) (nhdsWithin z S) Filter.atTop :=
      (h.tendsto_norm_projGrad_atTop ⟨hS_sub_dom hz_cl, hz_not⟩).mono_left
        (nhdsWithin_mono z fun _ hw ↦ hw.1)
    have hev2 : ∀ᶠ w in nhdsWithin z S, ‖h.projGrad w‖ ≤ R := by
      filter_upwards [self_mem_nhdsWithin] with w hw; exact hw.2
    obtain ⟨w, hw1, hw2⟩ := (((Filter.tendsto_atTop.1 htend) (R + 1)).and hev2).exists
    linarith
  exact ⟨convexHull ℝ (closure S), convexHull_min hS_sub_int h.convex_intDom,
    (h.isCompact_dom.of_isClosed_subset isClosed_closure hS_sub_dom).convexHull,
    convex_convexHull ℝ (closure S), subset_closure.trans (subset_convexHull ℝ (closure S))⟩

/-- Symmetrized Bregman divergence `⟪h.projGrad z₁ - h.projGrad z₂, z₁ - z₂⟫` is nonnegative
on `h.intDom`. -/
theorem AdmissiblePerturbation.inner_projGrad_sub_nonneg
    {z₁ z₂ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz₁ : z₁ ∈ h.intDom) (hz₂ : z₂ ∈ h.intDom) :
    0 ≤ ⟪h.projGrad z₁ - h.projGrad z₂, z₁ - z₂⟫ :=
  le_trans (mul_nonneg h.strongConvex_pos.le (sq_nonneg _)) (h.strongMono_projGrad z₁ hz₁ z₂ hz₂)

/-- Symmetrized Bregman divergence vanishes on `h.intDom` if and only if `z₁ = z₂`. -/
theorem AdmissiblePerturbation.inner_projGrad_sub_eq_zero_iff
    {z₁ z₂ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz₁ : z₁ ∈ h.intDom) (hz₂ : z₂ ∈ h.intDom) :
    ⟪h.projGrad z₁ - h.projGrad z₂, z₁ - z₂⟫ = 0 ↔ z₁ = z₂ := by
  refine ⟨fun hzero ↦ ?_, by rintro rfl; simp⟩
  have hle := h.strongMono_projGrad z₁ hz₁ z₂ hz₂
  rw [hzero] at hle
  have hsq : ‖z₁ - z₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle h.strongConvex_pos
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))))

/-- For any convex function `Θ` continuous on `h.dom`, `Θ + h.toFun` attains a unique minimum on
`h.dom`. -/
theorem AdmissiblePerturbation.existsUnique_isMinOn_add
    {Θ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) → ℝ}
    (hΘ_conv : ConvexOn ℝ h.dom Θ) (hΘ_cont : ContinuousOn Θ h.dom) :
    ∃! z, z ∈ h.dom ∧ IsMinOn (fun α ↦ Θ α + h.toFun α) h.dom z := by
  have hstrict : StrictConvexOn ℝ h.dom (fun α ↦ Θ α + h.toFun α) :=
    hΘ_conv.add_strictConvexOn h.strictConvexOn_toFun
  obtain ⟨z, hz, hmin⟩ := h.isCompact_dom.exists_isMinOn h.dom_nonempty
    (hΘ_cont.add h.continuousOn_toFun)
  refine ⟨z, ⟨hz, hmin⟩, fun w ⟨hw, hwmin⟩ ↦ ?_⟩
  by_contra hne
  have hlt := hstrict.2 hw hz hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • z ∈ h.dom :=
    h.convex_dom hw hz (by norm_num) (by norm_num) (by norm_num)
  have hle_z : Θ z + h.toFun z ≤ Θ ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • z) +
      h.toFun ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • z) := hmin hmid
  have hle_w : Θ w + h.toFun w ≤ Θ ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • z) +
      h.toFun ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • z) := hwmin hmid
  simp only [smul_eq_mul] at hlt; linarith

/-- Any minimizer of `Θ + h.toFun` on `h.dom` for convex `Θ` lies in `h.intDom`. -/
theorem AdmissiblePerturbation.mem_intDom_of_isMinOn_add
    {Θ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) → ℝ}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hΘ_conv : ConvexOn ℝ h.dom Θ) (hz : z ∈ h.dom)
    (hmin : IsMinOn (fun α ↦ Θ α + h.toFun α) h.dom z) :
    z ∈ h.intDom := by
  by_contra hz_not
  obtain ⟨z₀, hz₀⟩ := h.intDom_nonempty
  have hz₀_dom : z₀ ∈ h.dom := h.intDom_subset_dom hz₀
  let w : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d) := fun t ↦ (1 - t) • z + t • z₀
  have hw_cont : Continuous w :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hw_tend : Filter.Tendsto w (nhdsWithin 0 (Set.Ioo (0 : ℝ) 1))
      (nhdsWithin z h.intDom) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 : w 0 = z := by simp [w]
      exact h0 ▸ hw_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact h.segment_mem_intDom z hz z₀ hz₀ t ht
  let M : ℝ := |Θ z₀ - Θ z| + 1
  have hM_pos : 0 < M := by positivity
  have hev := (Filter.tendsto_atTop.1
    ((h.tendsto_inner_projGrad_atTop z ⟨hz, hz_not⟩ z₀ hz₀).comp hw_tend)) M
  obtain ⟨V, hV_open, h0V, hV_sub⟩ := mem_nhdsWithin.1 hev
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hV_open 0 h0V
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ_lt_one : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let φ : ℝ → ℝ := fun s ↦ h.toFun (w s)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 δ) :=
    h.continuousOn_toFun.comp hw_cont.continuousOn fun s hs ↦
      h.convex_dom hz hz₀_dom (sub_nonneg.2 (hs.2.trans hδ_lt_one.le)) hs.1 (by ring)
  have hφ_deriv : ∀ s ∈ Set.Ioo 0 δ, HasDerivAt φ ⟪h.projGrad (w s), z₀ - z⟫ s := fun s hs ↦ by
    have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hδ_lt_one⟩
    have hw_dom : ∀ᶠ q in 𝓝 s, w q ∈ h.dom := by
      filter_upwards [Ioo_mem_nhds hs_Ioo.1 hs_Ioo.2] with q hq
      exact h.intDom_subset_dom (h.segment_mem_intDom z hz z₀ hz₀ q hq)
    have hw_deriv : HasDerivAt w (z₀ - z) s := by
      have hd : HasDerivAt (fun t : ℝ ↦ z + t • (z₀ - z)) (z₀ - z) s := by
        simpa [one_smul] using ((hasDerivAt_id s).smul_const (z₀ - z)).const_add z
      refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
      ext i; simp only [w, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    exact h.hasDerivAt_comp (h.segment_mem_intDom z hz z₀ hz₀ s hs_Ioo) hw_dom hw_deriv
  obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope φ hδ_pos hφ_cont
    (fun q hq ↦ (hφ_deriv q hq).differentiableAt.differentiableWithinAt)
  rw [(hφ_deriv s hs).deriv] at hslope
  have hs_ball : s ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
    linarith [hs.2, min_le_left (r / 2) (1 / 2), hr_pos]
  have hs_high : M ≤ ⟪h.projGrad (w s), w s - z₀⟫ :=
    hV_sub ⟨hr_sub hs_ball, hs.1, hs.2.trans hδ_lt_one⟩
  have hw_sub : w s - z₀ = (-(1 - s)) • (z₀ - z) := by
    ext γ; simp only [w, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hw_sub, real_inner_smul_right] at hs_high
  have h1s_pos : 0 < 1 - s := by linarith [hs.2, min_le_right (r / 2) (1 / 2)]
  have hgrad_le : ⟪h.projGrad (w s), z₀ - z⟫ ≤ -M := by
    have hmul : (1 - s) * M ≤ (1 - s) * (-⟪h.projGrad (w s), z₀ - z⟫) := by
      calc (1 - s) * M ≤ 1 * M := mul_le_mul_of_nonneg_right (by linarith [hs.1]) hM_pos.le
        _ ≤ (1 - s) * (-⟪h.projGrad (w s), z₀ - z⟫) := by linarith
    linarith [le_of_mul_le_mul_left hmul h1s_pos]
  have hφ_diff : h.toFun (w δ) - h.toFun z ≤ -δ * M := by
    have h0 : φ 0 = h.toFun z := by simp [φ, w]
    have h1 : h.toFun (w δ) - h.toFun z = δ * ⟪h.projGrad (w s), z₀ - z⟫ := by
      rw [← h0, hslope, sub_zero, mul_div_cancel₀ _ hδ_pos.ne']
    nlinarith
  have hΘ_diff : Θ (w δ) - Θ z ≤ δ * |Θ z₀ - Θ z| := by
    have hconv := hΘ_conv.2 hz hz₀_dom (sub_nonneg.2 hδ_lt_one.le) hδ_pos.le (by ring)
    simp only [smul_eq_mul] at hconv
    change Θ ((1 - δ) • z + δ • z₀) - Θ z ≤ _
    nlinarith [le_abs_self (Θ z₀ - Θ z)]
  have hmin_δ : Θ z + h.toFun z ≤ Θ (w δ) + h.toFun (w δ) :=
    hmin (h.convex_dom hz hz₀_dom (sub_nonneg.2 hδ_lt_one.le) hδ_pos.le (by ring))
  have hM_def : M = |Θ z₀ - Θ z| + 1 := rfl
  nlinarith

/-- First-order stationarity at an interior minimizer `z ∈ h.intDom` of `Θ + h.toFun` on `h.dom`. -/
theorem AdmissiblePerturbation.projGrad_eq_neg_of_isMinOn_add
    {Θ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) → ℝ}
    {g z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ h.intDom) (hmin : IsMinOn (fun α ↦ Θ α + h.toFun α) h.dom z)
    (hΘ : HasFDerivWithinAt Θ (innerSL ℝ g) h.dom z) :
    h.projGrad z = -simplexProj (TauCeti.SimplePath Q o d) g := by
  obtain ⟨U', hU', hint'⟩ := h.exists_isOpen_inter_sum_eq
  have hz_sum : ∑ γ, z γ = lam :=
    ((mem_pathSimplex_iff Q o d lam z).1 (h.dom_subset_pathSimplex (h.intDom_subset_dom hz))).2
  have northog : ∀ u, ⟪simplexProj (TauCeti.SimplePath Q o d) g + h.projGrad z, u⟫ = 0 := fun u ↦ by
    let v := simplexProj (TauCeti.SimplePath Q o d) u
    have hv_sum : ∑ γ, v γ = 0 := sum_simplexProj _ u
    let φ : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d) := fun t ↦ z + t • v
    have hφ0 : φ 0 = z := by simp [φ]
    have hφ_deriv : HasDerivAt φ v 0 := by
      simpa [φ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hφ_dom : ∀ᶠ t in 𝓝 (0 : ℝ), φ t ∈ h.dom := by
      have hzU' : φ 0 ∈ U' := by rw [hφ0]; rw [hint'] at hz; exact hz.1
      filter_upwards [hφ_deriv.continuousAt.preimage_mem_nhds (hU'.mem_nhds hzU')] with t htU'
      apply h.intDom_subset_dom; rw [hint']
      exact ⟨htU', by simp [φ, Finset.sum_add_distrib, ← Finset.mul_sum, hz_sum, hv_sum]⟩
    have hdΘ : HasDerivAt (fun t ↦ Θ (φ t)) ⟪g, v⟫ 0 := by
      have hΘ0 := hΘ; rw [← hφ0] at hΘ0
      simpa [Function.comp_def, innerSL_apply_apply] using hΘ0.comp_hasDerivAt 0 hφ_deriv hφ_dom
    have hdh : HasDerivAt (fun t ↦ h.toFun (φ t)) ⟪h.projGrad z, v⟫ 0 :=
      hφ0 ▸ h.hasDerivAt_comp (hφ0.symm ▸ hz) hφ_dom hφ_deriv
    have hloc : IsLocalMin (fun t ↦ Θ (φ t) + h.toFun (φ t)) 0 := by
      filter_upwards [hφ_dom] with t ht; simpa [hφ0] using hmin ht
    calc ⟪simplexProj (TauCeti.SimplePath Q o d) g + h.projGrad z, u⟫
        = ⟪simplexProj (TauCeti.SimplePath Q o d) g, u⟫ +
            ⟪simplexProj (TauCeti.SimplePath Q o d) (h.projGrad z), u⟫ := by
          rw [inner_add_left, h.projGrad_mem_zeroSum z]
      _ = ⟪g, v⟫ + ⟪h.projGrad z, v⟫ := by rw [inner_simplexProj_left, inner_simplexProj_left]
      _ = 0 := hloc.hasDerivAt_eq_zero (hdΘ.add hdh)
  exact eq_neg_of_add_eq_zero_right
    (inner_self_eq_zero.1 (northog (simplexProj (TauCeti.SimplePath Q o d) g + h.projGrad z)))

/-- Ambient-derivative specialization of `AdmissiblePerturbation.projGrad_eq_neg_of_isMinOn_add`. -/
theorem AdmissiblePerturbation.projGrad_eq_neg_of_isMinOn_add_of_hasFDerivAt
    {Θ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) → ℝ}
    {g z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ h.intDom) (hmin : IsMinOn (fun α ↦ Θ α + h.toFun α) h.dom z)
    (hΘ : HasFDerivAt Θ (innerSL ℝ g) z) :
    h.projGrad z = -simplexProj (TauCeti.SimplePath Q o d) g :=
  h.projGrad_eq_neg_of_isMinOn_add hz hmin hΘ.hasFDerivWithinAt

end AdmissiblePerturbationAPI

/-! ### 2. General Perturbed Best Response -/

section PerturbedBestResponse

variable {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
  {C : Link Q → ℝ≥0∞} {o d : V} {lam : ℝ}

private lemma perturbedBR_existsUnique (h : AdmissiblePerturbation Q C o d lam)
    (l w : EuclideanSpace ℝ (Link Q)) :
    ∃! z, z ∈ h.dom ∧
      IsMinOn (fun α ↦ ⟪pathCost Q o d (l + w), α⟫ + h.toFun α) h.dom z :=
  h.existsUnique_isMinOn_add
    ((innerSL ℝ (pathCost Q o d (l + w))).toLinearMap.convexOn h.convex_dom)
    (innerSL ℝ (pathCost Q o d (l + w))).continuous.continuousOn

/-- General perturbed best response `F^{(h)}(l, w) = \arg\min_{\alpha \in \mathcal{Z}_h}
\{\langle A'(l + w), \alpha \rangle + h(\alpha)\}` associated with `h`. -/
noncomputable def perturbedBR (h : AdmissiblePerturbation Q C o d lam)
    (l w : EuclideanSpace ℝ (Link Q)) : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) :=
  (perturbedBR_existsUnique h l w).choose

/-- `perturbedBR h l w` belongs to `h.dom`. -/
theorem perturbedBR_mem_dom (h : AdmissiblePerturbation Q C o d lam)
    (l w : EuclideanSpace ℝ (Link Q)) : perturbedBR h l w ∈ h.dom :=
  (perturbedBR_existsUnique h l w).choose_spec.1.1

/-- `perturbedBR h l w` minimizes `α ↦ ⟪pathCost Q o d (l + w), α⟫ + h.toFun α` on `h.dom`. -/
theorem isMinOn_perturbedBR (h : AdmissiblePerturbation Q C o d lam)
    (l w : EuclideanSpace ℝ (Link Q)) :
    IsMinOn (fun α ↦ ⟪pathCost Q o d (l + w), α⟫ + h.toFun α) h.dom (perturbedBR h l w) :=
  (perturbedBR_existsUnique h l w).choose_spec.1.2

/-- Uniqueness of the perturbed best-response minimizer on `h.dom`. -/
theorem perturbedBR_unique (h : AdmissiblePerturbation Q C o d lam)
    (l w : EuclideanSpace ℝ (Link Q)) {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ h.dom)
    (hmin : IsMinOn (fun α ↦ ⟪pathCost Q o d (l + w), α⟫ + h.toFun α) h.dom z) :
    z = perturbedBR h l w :=
  (perturbedBR_existsUnique h l w).choose_spec.2 z ⟨hz, hmin⟩

/-- Variational optimality inequality of `perturbedBR h l w` against every `α ∈ h.dom`. -/
theorem perturbedBR_le (h : AdmissiblePerturbation Q C o d lam) (l w : EuclideanSpace ℝ (Link Q))
    {α : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hα : α ∈ h.dom) :
    ⟪pathCost Q o d (l + w), perturbedBR h l w⟫ + h.toFun (perturbedBR h l w) ≤
      ⟪pathCost Q o d (l + w), α⟫ + h.toFun α :=
  isMinOn_perturbedBR h l w hα

/-- Every perturbed best response `perturbedBR h l w` lies in the relative interior `h.intDom`. -/
theorem perturbedBR_mem_intDom (h : AdmissiblePerturbation Q C o d lam)
    (l w : EuclideanSpace ℝ (Link Q)) : perturbedBR h l w ∈ h.intDom :=
  h.mem_intDom_of_isMinOn_add
    ((innerSL ℝ (pathCost Q o d (l + w))).toLinearMap.convexOn h.convex_dom)
    (perturbedBR_mem_dom h l w) (isMinOn_perturbedBR h l w)

/-- Every perturbed best response `perturbedBR h l w` belongs to `openPathPrefs Q C o d lam`. -/
theorem perturbedBR_mem_openPathPrefs (h : AdmissiblePerturbation Q C o d lam)
    (l w : EuclideanSpace ℝ (Link Q)) : perturbedBR h l w ∈ openPathPrefs Q C o d lam :=
  h.intDom_subset_open (perturbedBR_mem_intDom h l w)

/-- Every perturbed best response `perturbedBR h l w` belongs to `feasiblePathPrefs Q C o d lam`. -/
theorem perturbedBR_mem_feasiblePathPrefs (h : AdmissiblePerturbation Q C o d lam)
    (l w : EuclideanSpace ℝ (Link Q)) : perturbedBR h l w ∈ feasiblePathPrefs Q C o d lam :=
  h.dom_subset (perturbedBR_mem_dom h l w)

/-- Projected-gradient stationarity `\tilde{\nabla} h(F^{(h)}(l, w)) = -\Phi A'(l + w)`. -/
theorem projGrad_perturbedBR (h : AdmissiblePerturbation Q C o d lam)
    (l w : EuclideanSpace ℝ (Link Q)) :
    h.projGrad (perturbedBR h l w) =
      -simplexProj (TauCeti.SimplePath Q o d) (pathCost Q o d (l + w)) :=
  h.projGrad_eq_neg_of_isMinOn_add_of_hasFDerivAt
    (perturbedBR_mem_intDom h l w) (isMinOn_perturbedBR h l w)
    (innerSL ℝ (pathCost Q o d (l + w))).hasFDerivAt

/-- Characterization of `perturbedBR h l w` among points `z ∈ h.intDom` by stationarity. -/
theorem eq_perturbedBR_iff_projGrad_eq (h : AdmissiblePerturbation Q C o d lam)
    (l w : EuclideanSpace ℝ (Link Q)) {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ h.intDom) :
    z = perturbedBR h l w ↔
      h.projGrad z = -simplexProj (TauCeti.SimplePath Q o d) (pathCost Q o d (l + w)) := by
  refine ⟨by rintro rfl; exact projGrad_perturbedBR h l w, fun hgrad ↦ ?_⟩
  refine (h.inner_projGrad_sub_eq_zero_iff hz (perturbedBR_mem_intDom h l w)).1 ?_
  rw [hgrad, projGrad_perturbedBR h l w, sub_self, inner_zero_left]

/-- Exact Bregman-dissipation identity for `perturbedBR h l w - z`. -/
theorem inner_add_projGrad_perturbedBR_sub (h : AdmissiblePerturbation Q C o d lam)
    (l w : EuclideanSpace ℝ (Link Q)) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    ⟪simplexProj (TauCeti.SimplePath Q o d) (pathCost Q o d (l + w)) + h.projGrad z,
        perturbedBR h l w - z⟫ =
      -⟪h.projGrad (perturbedBR h l w) - h.projGrad z, perturbedBR h l w - z⟫ := by
  have hvec : simplexProj (TauCeti.SimplePath Q o d) (pathCost Q o d (l + w)) + h.projGrad z =
      -(h.projGrad (perturbedBR h l w) - h.projGrad z) := by
    rw [projGrad_perturbedBR h l w, neg_sub, sub_neg_eq_add, add_comm]
  rw [hvec, inner_neg_left]

/-- Strong Bregman-dissipation upper bound on `h.intDom`. -/
theorem inner_add_projGrad_perturbedBR_sub_le (h : AdmissiblePerturbation Q C o d lam)
    (l w : EuclideanSpace ℝ (Link Q)) {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ h.intDom) :
    ⟪simplexProj (TauCeti.SimplePath Q o d) (pathCost Q o d (l + w)) + h.projGrad z,
        perturbedBR h l w - z⟫ ≤
      -h.strongConvexModulus * ‖perturbedBR h l w - z‖ ^ 2 := by
  rw [inner_add_projGrad_perturbedBR_sub, neg_mul]
  exact neg_le_neg (h.strongMono_projGrad (perturbedBR h l w) (perturbedBR_mem_intDom h l w) z hz)

/-- Global Lipschitz bound on `perturbedBR h` with constant `‖pathCost Q o d‖ / μ`. -/
theorem norm_perturbedBR_sub_le (h : AdmissiblePerturbation Q C o d lam)
    (l₁ w₁ l₂ w₂ : EuclideanSpace ℝ (Link Q)) :
    ‖perturbedBR h l₁ w₁ - perturbedBR h l₂ w₂‖ ≤
      (‖pathCost Q o d‖ / h.strongConvexModulus) * (‖l₁ - l₂‖ + ‖w₁ - w₂‖) := by
  set z₁ := perturbedBR h l₁ w₁
  set z₂ := perturbedBR h l₂ w₂
  by_cases hzero : ‖z₁ - z₂‖ = 0
  · rw [hzero]; positivity [h.strongConvex_pos.le]
  · have hpos : 0 < ‖z₁ - z₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have hmono := h.strongMono_projGrad z₁ (perturbedBR_mem_intDom h l₁ w₁)
      z₂ (perturbedBR_mem_intDom h l₂ w₂)
    have hgrad : h.projGrad z₁ - h.projGrad z₂ =
        simplexProj (TauCeti.SimplePath Q o d) (pathCost Q o d ((l₂ - l₁) + (w₂ - w₁))) := by
      rw [projGrad_perturbedBR, projGrad_perturbedBR, neg_sub_neg, ← map_sub, ← map_sub,
        show (l₂ + w₂) - (l₁ + w₁) = (l₂ - l₁) + (w₂ - w₁) by abel]
    have hupper : ⟪h.projGrad z₁ - h.projGrad z₂, z₁ - z₂⟫ ≤
        (‖pathCost Q o d‖ * (‖l₁ - l₂‖ + ‖w₁ - w₂‖)) * ‖z₁ - z₂‖ := by
      rw [hgrad]
      refine ((real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_simplexProj_le _ _) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_right ((pathCost Q o d).le_opNorm _ |>.trans ?_) (norm_nonneg _))
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖(l₂ - l₁) + (w₂ - w₁)‖ ≤ ‖l₂ - l₁‖ + ‖w₂ - w₁‖ := norm_add_le _ _
        _ = ‖l₁ - l₂‖ + ‖w₁ - w₂‖ := by rw [norm_sub_rev l₂ l₁, norm_sub_rev w₂ w₁]
    have hmul : h.strongConvexModulus * ‖z₁ - z₂‖ ≤
        ‖pathCost Q o d‖ * (‖l₁ - l₂‖ + ‖w₁ - w₂‖) := by
      refine le_of_mul_le_mul_right ?_ hpos
      calc (h.strongConvexModulus * ‖z₁ - z₂‖) * ‖z₁ - z₂‖
          = h.strongConvexModulus * ‖z₁ - z₂‖ ^ 2 := by ring
        _ ≤ (‖pathCost Q o d‖ * (‖l₁ - l₂‖ + ‖w₁ - w₂‖)) * ‖z₁ - z₂‖ := hmono.trans hupper
    rwa [div_mul_eq_mul_div, le_div_iff₀ h.strongConvex_pos, mul_comm]

/-- Uncurried `perturbedBR h` is globally Lipschitz on product link-cost space. -/
theorem lipschitzWith_perturbedBR (h : AdmissiblePerturbation Q C o d lam) :
    LipschitzWith (Real.toNNReal (2 * (‖pathCost Q o d‖ / h.strongConvexModulus)))
      (fun p : EuclideanSpace ℝ (Link Q) × EuclideanSpace ℝ (Link Q) ↦
        perturbedBR h p.1 p.2) := by
  have hK_nn : 0 ≤ 2 * (‖pathCost Q o d‖ / h.strongConvexModulus) := by
    positivity [h.strongConvex_pos.le]
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [dist_eq_norm, Real.coe_toNNReal _ hK_nn]
  have h1 : ‖p.1 - q.1‖ ≤ dist p q := le_max_left (dist p.1 q.1) (dist p.2 q.2)
  have h2 : ‖p.2 - q.2‖ ≤ dist p q := le_max_right (dist p.1 q.1) (dist p.2 q.2)
  calc ‖perturbedBR h p.1 p.2 - perturbedBR h q.1 q.2‖
      ≤ (‖pathCost Q o d‖ / h.strongConvexModulus) * (‖p.1 - q.1‖ + ‖p.2 - q.2‖) :=
        norm_perturbedBR_sub_le h p.1 p.2 q.1 q.2
    _ ≤ (‖pathCost Q o d‖ / h.strongConvexModulus) * (2 * dist p q) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity [h.strongConvex_pos.le])
    _ = 2 * (‖pathCost Q o d‖ / h.strongConvexModulus) * dist p q := by ring

/-- Uncurried `perturbedBR h` is continuous on product link-cost space. -/
theorem continuous_perturbedBR (h : AdmissiblePerturbation Q C o d lam) :
    Continuous (fun p : EuclideanSpace ℝ (Link Q) × EuclideanSpace ℝ (Link Q) ↦
      perturbedBR h p.1 p.2) :=
  (lipschitzWith_perturbedBR h).continuous

end PerturbedBestResponse

/-! ### 3. Negative Entropy and Explicit Logit Best Response -/

section NegEntropyAndLogit

/-- Elementary bound `|x * log x| ≤ max 1 (M * |log M|)` for `0 ≤ x ≤ M`. -/
private lemma abs_mul_log_le_max {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    |x * Real.log x| ≤ max 1 (M * |Real.log M|) := by
  have hlow : -1 ≤ x * Real.log x := by
    have h := Real.negMulLog_le_one_sub_self hx0; rw [Real.negMulLog_eq_neg] at h; linarith
  rw [abs_le]
  refine ⟨by linarith [le_max_left 1 (M * |Real.log M|)], ?_⟩
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (Real.mul_log_nonpos hx0 hx1).trans (zero_le_one.trans (le_max_left _ _))
  · exact (mul_le_mul hxM ((Real.log_le_log (zero_lt_one.trans hx1) hxM).trans (le_abs_self _))
      (Real.log_nonneg hx1.le) (hx0.trans hxM)).trans (le_max_right _ _)

/-- Strong monotonicity of `Real.log` on `(0, M]`: `M⁻¹ * (x - y)² ≤ (log x - log y) * (x - y)`. -/
private lemma inv_mul_sq_le_log_sub_mul_sub {x y M : ℝ} (hx : 0 < x) (hy : 0 < y)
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
private lemma neg_one_sub_mul_log_le {u u₀ : ℝ} (hu : 0 < u) :
    -1 - u₀ - u₀ * Real.log u ≤ (Real.log u + 1) * (u - u₀) := by
  have h := Real.negMulLog_le_one_sub_self hu.le
  rw [Real.negMulLog_eq_neg] at h
  linarith [show (Real.log u + 1) * (u - u₀) = u * Real.log u + u - u₀ - u₀ * Real.log u by ring]

/-- Two simple paths with the same endpoints whose arrow lists satisfy `p.arrows ⊆ q.arrows` are
equal. -/
private lemma arrowWalk_eq_of_isPath_of_arrows_subset {Q : V → V → Type*} {s t : V}
    {p q : TauCeti.ArrowWalk Q s t} (hp : p.IsPath) (hq : q.IsPath)
    (hsub : p.arrows ⊆ q.arrows) : p = q := by
  classical
  have hs_mem : ∀ {w : V} (r : TauCeti.ArrowWalk Q s w),
      s ∈ TauCeti.ArrowWalk.vertices (Q := Q) r := fun r ↦ by
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows (Q := Q)]; exact List.mem_cons_self
  have htgt_mem : ∀ {w : V} (r : TauCeti.ArrowWalk Q s w) {a : Link Q},
      a ∈ TauCeti.ArrowWalk.arrows (Q := Q) r →
        a.2.1 ∈ TauCeti.ArrowWalk.vertices (Q := Q) r := by
    intro w r a ha; rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows (Q := Q)]
    exact List.mem_cons_of_mem s (List.mem_map_of_mem ha)
  induction q with
  | nil =>
    cases p with
    | nil => rfl
    | @cons u' _ p' e' =>
      have hmem : (⟨u', s, e'⟩ : Link Q) ∈
          TauCeti.ArrowWalk.arrows (Q := Q) (TauCeti.ArrowWalk.cons (Q := Q) p' e') := by
        rw [TauCeti.ArrowWalk.arrows_cons (Q := Q)]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      have hnil := hsub hmem; rw [TauCeti.ArrowWalk.arrows_nil (Q := Q)] at hnil; cases hnil
  | @cons u x q' e ih =>
    have hx_not_q' := TauCeti.ArrowWalk.IsPath.target_notMem_vertices_of_cons (Q := Q) hq
    cases p with
    | nil => exact (hx_not_q' (hs_mem q')).elim
    | @cons u' _ p' e' =>
      have hx_not_p' := TauCeti.ArrowWalk.IsPath.target_notMem_vertices_of_cons (Q := Q) hp
      have hlast : (⟨u', x, e'⟩ : Link Q) ∈
          TauCeti.ArrowWalk.arrows (Q := Q) (TauCeti.ArrowWalk.cons (Q := Q) q' e) :=
        hsub (by rw [TauCeti.ArrowWalk.arrows_cons (Q := Q)]
                 exact List.mem_append_right _ (List.mem_singleton_self _))
      rw [TauCeti.ArrowWalk.arrows_cons (Q := Q), List.mem_append, List.mem_singleton] at hlast
      rcases hlast with hmem_q' | heq
      · exact (hx_not_q' (htgt_mem q' hmem_q')).elim
      · have hu : u' = u := congrArg Sigma.fst heq
        subst hu; simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at heq; rcases heq with rfl
        have hsub' : TauCeti.ArrowWalk.arrows (Q := Q) p' ⊆
            TauCeti.ArrowWalk.arrows (Q := Q) q' := fun a ha ↦ by
          have ha' : a ∈ TauCeti.ArrowWalk.arrows (Q := Q)
              (TauCeti.ArrowWalk.cons (Q := Q) q' e') := hsub (by
            rw [TauCeti.ArrowWalk.arrows_cons (Q := Q)]; exact List.mem_append_left _ ha)
          rw [TauCeti.ArrowWalk.arrows_cons (Q := Q), List.mem_append, List.mem_singleton] at ha'
          exact ha'.elim id fun h ↦ (hx_not_p' (htgt_mem p' (h ▸ ha))).elim
        exact congrArg (fun r ↦ TauCeti.ArrowWalk.cons (Q := Q) r e')
          (ih (TauCeti.ArrowWalk.IsPath.of_cons (Q := Q) hp)
            (TauCeti.ArrowWalk.IsPath.of_cons (Q := Q) hq) hsub')

section NegEntropyAPI

variable {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)] {o d : V}

/-- Negative-entropy perturbation `h(z) = β⁻¹ ∑_{γ ∈ Γ} z_γ log z_γ` (using `0 * log 0 = 0`). -/
noncomputable def negEntropy (β : ℝ) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) : ℝ :=
  β⁻¹ * ∑ γ, z γ * Real.log (z γ)

/-- Definitional expansion of `negEntropy`. -/
theorem negEntropy_def (β : ℝ) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    negEntropy β z = β⁻¹ * ∑ γ, z γ * Real.log (z γ) := by rfl

/-- `negEntropy β` is globally continuous on `EuclideanSpace ℝ (TauCeti.SimplePath Q o d)`. -/
theorem continuous_negEntropy (β : ℝ) :
    Continuous (negEntropy (Q := Q) (o := o) (d := d) β) :=
  continuous_const.mul (continuous_finsetSum Finset.univ fun γ _ ↦
    Real.Continuous.mul_log (EuclideanSpace.proj γ).continuous)

/-- Uniform upper bound on `|negEntropy β z|` across `pathSimplex Q o d lam`. -/
theorem abs_negEntropy_le {lam : ℝ} (β : ℝ)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ pathSimplex Q o d lam) :
    |negEntropy β z| ≤
      ((Fintype.card (TauCeti.SimplePath Q o d) : ℝ) * max 1 (lam * |Real.log lam|)) / |β| := by
  have hzS := (mem_pathSimplex_iff Q o d lam z).1 hz
  rw [negEntropy_def, abs_mul, abs_inv, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg β)
  calc |∑ γ, z γ * Real.log (z γ)|
      ≤ ∑ γ, |z γ * Real.log (z γ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : TauCeti.SimplePath Q o d, max 1 (lam * |Real.log lam|) :=
        Finset.sum_le_sum fun γ _ ↦
          abs_mul_log_le_max (hzS.1 γ) (coord_le_of_mem_pathSimplex hz γ)
    _ = (Fintype.card (TauCeti.SimplePath Q o d) : ℝ) * max 1 (lam * |Real.log lam|) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Raw ambient gradient vector `β⁻¹ * (log z_γ + 1)` of `negEntropy β`. -/
private noncomputable def negEntropyRawGrad (β : ℝ)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    EuclideanSpace ℝ (TauCeti.SimplePath Q o d) :=
  WithLp.toLp 2 fun γ ↦ β⁻¹ * (Real.log (z γ) + 1)

private theorem hasFDerivAt_negEntropy (β : ℝ)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : ∀ γ, 0 < z γ) :
    HasFDerivAt (negEntropy β) (innerSL ℝ (negEntropyRawGrad β z)) z := by
  let proj : TauCeti.SimplePath Q o d →
      (EuclideanSpace ℝ (TauCeti.SimplePath Q o d) →L[ℝ] ℝ) := EuclideanSpace.proj
  have hsum : HasFDerivAt (fun w : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) ↦
      ∑ γ, w γ * Real.log (w γ)) (∑ γ, (Real.log (z γ) + 1) • proj γ) z :=
    HasFDerivAt.fun_sum fun γ _ ↦ by
      simpa [Function.comp_def, proj] using
        (Real.hasDerivAt_mul_log (hz γ).ne').comp_hasFDerivAt z (proj γ).hasFDerivAt
  refine (hsum.const_mul β⁻¹).congr_fderiv ?_
  ext v; simp [negEntropyRawGrad, proj, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Finset.mul_sum, mul_assoc, mul_comm]

end NegEntropyAPI

/-- Explicit logit perturbed best response `F^{(β)}(l, w)_γ =
λ exp(-β (A'(l + w))_γ) / ∑_{γ'} exp(-β (A'(l + w))_{γ'})`. -/
noncomputable def logitBR (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (o d : V) (lam β : ℝ)
    (l w : EuclideanSpace ℝ (Link Q)) : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) :=
  WithLp.toLp 2 fun γ ↦
    (lam * Real.exp (-β * pathCost Q o d (l + w) γ)) /
      ∑ γ', Real.exp (-β * pathCost Q o d (l + w) γ')

/-- Definitional expansion of `logitBR`. -/
theorem logitBR_def (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (o d : V) (lam β : ℝ) (l w : EuclideanSpace ℝ (Link Q)) :
    logitBR Q o d lam β l w = WithLp.toLp 2 fun γ ↦
      (lam * Real.exp (-β * pathCost Q o d (l + w) γ)) /
        ∑ γ', Real.exp (-β * pathCost Q o d (l + w) γ') := by rfl

@[simp, grind =]
theorem logitBR_apply (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (o d : V) (lam β : ℝ)
    (l w : EuclideanSpace ℝ (Link Q)) (γ : TauCeti.SimplePath Q o d) :
    logitBR Q o d lam β l w γ =
      (lam * Real.exp (-β * pathCost Q o d (l + w) γ)) /
        ∑ γ', Real.exp (-β * pathCost Q o d (l + w) γ') := by rfl

/-- Pointwise bridge expressing `logitBR` as `lam` times `Finset.univ.softmax`. -/
theorem logitBR_apply_eq_mul_softmax (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (o d : V) (lam β : ℝ)
    (l w : EuclideanSpace ℝ (Link Q)) (γ : TauCeti.SimplePath Q o d) :
    logitBR Q o d lam β l w γ =
      lam * Finset.univ.softmax (fun γ' ↦ -β * pathCost Q o d (l + w) γ') γ := by
  rw [logitBR_apply, Finset.softmax_apply, mul_div_assoc]

section LogitTrafficNetwork

variable {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]

/-- In any traffic network with `0 < lam`, every coordinate of `logitBR` is strictly positive. -/
theorem logitBR_pos (o d : V) [IsTrafficNetwork Q o d] {lam : ℝ} (hlam : 0 < lam) (β : ℝ)
    (l w : EuclideanSpace ℝ (Link Q)) (γ : TauCeti.SimplePath Q o d) :
    0 < logitBR Q o d lam β l w γ := by
  rw [logitBR_apply_eq_mul_softmax]
  exact mul_pos hlam (Finset.softmax_pos
    (Finset.univ_nonempty_iff.2 (IsTrafficNetwork.reachable (Q := Q))) _ γ)

/-- For `0 ≤ lam`, every coordinate of `logitBR` is nonnegative. -/
theorem logitBR_nonneg (o d : V) {lam : ℝ} (hlam : 0 ≤ lam) (β : ℝ)
    (l w : EuclideanSpace ℝ (Link Q)) (γ : TauCeti.SimplePath Q o d) :
    0 ≤ logitBR Q o d lam β l w γ := by
  rw [logitBR_apply_eq_mul_softmax]; exact mul_nonneg hlam (Finset.univ.softmax_nonneg _ γ)

/-- In any traffic network, the coordinates of `logitBR Q o d lam β l w` sum to `lam`. -/
theorem sum_logitBR (o d : V) [IsTrafficNetwork Q o d] (lam β : ℝ)
    (l w : EuclideanSpace ℝ (Link Q)) : ∑ γ, logitBR Q o d lam β l w γ = lam := by
  have hne : (Finset.univ : Finset (TauCeti.SimplePath Q o d)).Nonempty :=
    Finset.univ_nonempty_iff.2 (IsTrafficNetwork.reachable (Q := Q))
  simp_rw [logitBR_apply_eq_mul_softmax, ← Finset.mul_sum, Finset.sum_softmax hne, mul_one]

/-- In any traffic network with `0 ≤ lam`, `logitBR Q o d lam β l w ∈ pathSimplex Q o d lam`. -/
theorem logitBR_mem_pathSimplex (o d : V) [IsTrafficNetwork Q o d] {lam : ℝ} (hlam : 0 ≤ lam)
    (β : ℝ) (l w : EuclideanSpace ℝ (Link Q)) :
    logitBR Q o d lam β l w ∈ pathSimplex Q o d lam :=
  (mem_pathSimplex_iff Q o d lam _).2 ⟨logitBR_nonneg o d hlam β l w, sum_logitBR o d lam β l w⟩

private lemma tendsto_logitBR_single {o d : V} [IsTrafficNetwork Q o d]
    {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β) (γ₀ : TauCeti.SimplePath Q o d) :
    ∃ (z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) (c : ℝ → EuclideanSpace ℝ (Link Q)),
      z₀ γ₀ = lam ∧ (∀ γ ≠ γ₀, z₀ γ = 0) ∧ (∀ M ≥ 0, ∀ i, 0 ≤ c M i) ∧
        Filter.Tendsto (fun M : ℝ ↦ logitBR Q o d lam β (c M) 0) Filter.atTop (𝓝 z₀) := by
  classical
  let z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) :=
    WithLp.toLp 2 fun γ ↦ if γ = γ₀ then lam else 0
  let c : ℝ → EuclideanSpace ℝ (Link Q) :=
    fun M ↦ WithLp.toLp 2 fun i ↦ if i ∈ γ₀.1.arrows then 0 else M
  refine ⟨z₀, c, by simp [z₀], fun γ hne ↦ by simp [z₀, hne],
    fun M hM i ↦ by dsimp [c]; split_ifs <;> linarith, ?_⟩
  have hcost0 : ∀ M : ℝ, pathCost Q o d (c M + 0) γ₀ = 0 := fun M ↦ by
    rw [add_zero, pathCost_apply_eq_sum_filter]
    exact Finset.sum_eq_zero fun e he ↦ by simp [c, (Finset.mem_filter.1 he).2]
  have hcost_other : ∀ {M : ℝ}, 0 ≤ M → ∀ γ ≠ γ₀, M ≤ pathCost Q o d (c M + 0) γ := by
    intro M hM γ hne
    have hnot_sub : ¬(γ.1.arrows ⊆ γ₀.1.arrows) := fun hsub ↦
      hne (Subtype.ext (arrowWalk_eq_of_isPath_of_arrows_subset γ.2 γ₀.2 hsub))
    obtain ⟨e', he'_γ, he'_not⟩ : ∃ e' ∈ γ.1.arrows, e' ∉ γ₀.1.arrows := by
      by_contra hall; push Not at hall; exact hnot_sub hall
    rw [add_zero, pathCost_apply_eq_sum_filter]
    calc M = c M e' := by simp [c, he'_not]
      _ ≤ ∑ e ∈ Finset.univ.filter (fun e : Link Q ↦ e ∈ γ.1.arrows), c M e :=
        Finset.single_le_sum (fun e _ ↦ by dsimp [c]; split_ifs <;> linarith)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, he'_γ⟩)
  have hexp0 : Filter.Tendsto (fun M : ℝ ↦ Real.exp (-β * M)) Filter.atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hβ) Filter.tendsto_id)
  have hdenom_tend : Filter.Tendsto
      (fun M : ℝ ↦ ∑ γ', Real.exp (-β * pathCost Q o d (c M + 0) γ')) Filter.atTop (𝓝 1) := by
    have hmul0 : Filter.Tendsto
        (fun M : ℝ ↦ (Fintype.card (TauCeti.SimplePath Q o d) : ℝ) * Real.exp (-β * M))
        Filter.atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hexp0
    have hup : Filter.Tendsto
        (fun M : ℝ ↦ 1 + (Fintype.card (TauCeti.SimplePath Q o d) : ℝ) * Real.exp (-β * M))
        Filter.atTop (𝓝 1) := by simpa using tendsto_const_nhds.add hmul0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards with M
      let g : TauCeti.SimplePath Q o d → ℝ :=
        fun γ' ↦ Real.exp (-β * pathCost Q o d (c M + 0) γ')
      calc (1 : ℝ) = g γ₀ := by dsimp [g]; rw [hcost0 M, mul_zero, Real.exp_zero]
        _ ≤ ∑ γ', g γ' :=
          Finset.single_le_sum (f := g) (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ γ₀)
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with M hM
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ γ₀), hcost0 M, mul_zero,
        Real.exp_zero]
      have hcard_le : ((Finset.univ.erase γ₀).card : ℝ) ≤
          (Fintype.card (TauCeti.SimplePath Q o d) : ℝ) := by
        exact_mod_cast (Finset.card_erase_le (s := Finset.univ) (a := γ₀)).trans_eq Finset.card_univ
      have hrest : ∑ x ∈ Finset.univ.erase γ₀, Real.exp (-β * pathCost Q o d (c M + 0) x) ≤
          (Fintype.card (TauCeti.SimplePath Q o d) : ℝ) * Real.exp (-β * M) := by
        calc ∑ x ∈ Finset.univ.erase γ₀, Real.exp (-β * pathCost Q o d (c M + 0) x)
            ≤ ∑ _ ∈ Finset.univ.erase γ₀, Real.exp (-β * M) := Finset.sum_le_sum fun γ hγ ↦
              Real.exp_le_exp.2 (by nlinarith [hcost_other hM γ (Finset.ne_of_mem_erase hγ)])
          _ = ((Finset.univ.erase γ₀).card : ℝ) * Real.exp (-β * M) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Fintype.card (TauCeti.SimplePath Q o d) : ℝ) * Real.exp (-β * M) :=
              mul_le_mul_of_nonneg_right hcard_le (Real.exp_nonneg _)
      linarith
  have htend₀ : Filter.Tendsto (fun M : ℝ ↦ logitBR Q o d lam β (c M) 0 γ₀)
      Filter.atTop (𝓝 lam) := by
    have hdiv : Filter.Tendsto
        (fun M : ℝ ↦ lam / ∑ γ', Real.exp (-β * pathCost Q o d (c M + 0) γ'))
        Filter.atTop (𝓝 (lam / 1)) :=
      Filter.Tendsto.div tendsto_const_nhds hdenom_tend one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr fun M ↦ ?_
    rw [logitBR_apply, hcost0 M, mul_zero, Real.exp_zero, mul_one]
  let equiv := PiLp.continuousLinearEquiv 2 ℝ (fun _ : TauCeti.SimplePath Q o d ↦ ℝ)
  refine (equiv.symm.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun γ ↦ ?_)
  by_cases hγ : γ = γ₀
  · subst hγ; simpa [equiv, z₀] using htend₀
  · have h0 : Filter.Tendsto (fun M : ℝ ↦ lam - logitBR Q o d lam β (c M) 0 γ₀)
        Filter.atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := lam)).sub htend₀
    have hle_diff : ∀ M : ℝ, logitBR Q o d lam β (c M) 0 γ ≤
        lam - logitBR Q o d lam β (c M) 0 γ₀ := fun M ↦ by
      have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({γ, γ₀} : Finset (TauCeti.SimplePath Q o d)))
        (fun p _ _ ↦ logitBR_nonneg o d hlam β (c M) 0 p)
      rw [Finset.sum_pair hγ, sum_logitBR o d lam β (c M) 0] at hsum2; linarith
    simpa [equiv, z₀, hγ] using tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds h0 (fun M ↦ logitBR_nonneg o d hlam β (c M) 0 γ) hle_diff

private lemma eqFlow_eq_of_support_single {o d : V}
    {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} {γ₀ : TauCeti.SimplePath Q o d}
    {e : Link Q} {lam : ℝ} (hγ₀ : e ∈ γ₀.1.arrows) (h0 : z₀ γ₀ = lam)
    (hne : ∀ γ ≠ γ₀, z₀ γ = 0) : eqFlow Q o d z₀ e = lam := by
  classical
  rw [eqFlow_apply_eq_sum_filter, Finset.sum_eq_single γ₀]
  · exact h0
  · exact fun γ _ h ↦ hne γ h
  · intro hnot; exact (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ γ₀, hγ₀⟩)).elim

/-- For any `lam ≥ 0`, `β > 0`, and link `e` in a traffic network, the supremum of link flow
`eqFlow Q o d (logitBR Q o d lam β l 0) e` over nonnegative link cost vectors `l ≥ 0` equals
`lam`. -/
theorem iSup_eqFlow_logitBR_eq_lam (o d : V) [IsTrafficNetwork Q o d]
    {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β) (e : Link Q) :
    (⨆ l : {l : EuclideanSpace ℝ (Link Q) // ∀ i, 0 ≤ l i},
      eqFlow Q o d (logitBR Q o d lam β l.1 0) e) = lam := by
  let ι := {l : EuclideanSpace ℝ (Link Q) // ∀ i, 0 ≤ l i}
  have : Nonempty ι := ⟨⟨0, fun _ ↦ le_rfl⟩⟩
  have hbdd : BddAbove (Set.range fun l : ι ↦ eqFlow Q o d (logitBR Q o d lam β l.1 0) e) :=
    ⟨lam, by rintro _ ⟨l, rfl⟩; exact eqFlow_le_lam (logitBR_mem_pathSimplex o d hlam β l.1 0) e⟩
  refine le_antisymm (ciSup_le fun l ↦ eqFlow_le_lam
    (logitBR_mem_pathSimplex o d hlam β l.1 0) e) ?_
  obtain ⟨γ₀, hγ₀⟩ := IsTrafficNetwork.everyLinkOnPath (Q := Q) (o := o) (d := d) e
  obtain ⟨z₀, c, hz₀_eq, hz₀_ne, hc_nn, htend⟩ := tendsto_logitBR_single hlam hβ γ₀
  have hcont : Continuous fun z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) ↦
      eqFlow Q o d z e := (EuclideanSpace.proj e).continuous.comp (eqFlow Q o d).continuous
  have hflow_tend : Filter.Tendsto (fun M : ℝ ↦ eqFlow Q o d (logitBR Q o d lam β (c M) 0) e)
      Filter.atTop (𝓝 lam) := by
    have ht := (hcont.tendsto z₀).comp htend
    rwa [eqFlow_eq_of_support_single hγ₀ hz₀_eq hz₀_ne] at ht
  refine le_of_tendsto hflow_tend ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with M hM
  exact le_ciSup hbdd ⟨c M, hc_nn M hM⟩

/-- In a traffic network with `0 ≤ lam`, `feasiblePathPrefs Q C o d lam = pathSimplex Q o d lam`
if and only if `ENNReal.ofReal lam < C e` for every link `e`. -/
theorem feasiblePathPrefs_eq_pathSimplex_iff (C : Link Q → ℝ≥0∞) (o d : V)
    [IsTrafficNetwork Q o d] {lam : ℝ} (hlam : 0 ≤ lam) :
    feasiblePathPrefs Q C o d lam = pathSimplex Q o d lam ↔
      ∀ e, ENNReal.ofReal lam < C e := by
  classical
  constructor
  · intro heq e
    obtain ⟨γ₀, hγ₀⟩ := IsTrafficNetwork.everyLinkOnPath (Q := Q) (o := o) (d := d) e
    let z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) :=
      WithLp.toLp 2 fun γ ↦ if γ = γ₀ then lam else 0
    have hz₀ : z₀ ∈ pathSimplex Q o d lam := by
      rw [mem_pathSimplex_iff]; refine ⟨fun γ ↦ ?_, by simp [z₀]⟩
      dsimp [z₀]; split_ifs <;> [exact hlam; exact le_rfl]
    rw [← heq, mem_feasiblePathPrefs_iff, mem_feasibleFlows_iff] at hz₀
    have hflow := eqFlow_eq_of_support_single (z₀ := z₀) (lam := lam) hγ₀ (by simp [z₀])
      (fun γ hne ↦ by simp [z₀, hne])
    have hlt := (hz₀.2 e).2; rwa [hflow] at hlt
  · intro hC
    refine Set.Subset.antisymm (fun _ hz ↦ ((mem_feasiblePathPrefs_iff Q C o d lam _).1 hz).1)
      fun z hz ↦ ?_
    have hzS := (mem_pathSimplex_iff Q o d lam z).1 hz
    rw [mem_feasiblePathPrefs_iff, mem_feasibleFlows_iff]
    exact ⟨hz, fun e ↦ ⟨eqFlow_nonneg hzS.1 e,
      (ENNReal.ofReal_le_ofReal (eqFlow_le_lam hz e)).trans_lt (hC e)⟩⟩

private lemma mem_openPathPrefs_iff_of_lt {C : Link Q → ℝ≥0∞} {o d : V}
    [IsTrafficNetwork Q o d] {lam : ℝ} (hlam : 0 ≤ lam) (hC : ∀ e, ENNReal.ofReal lam < C e)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    z ∈ openPathPrefs Q C o d lam ↔ (∀ γ, 0 < z γ) ∧ ∑ γ, z γ = lam := by
  rw [mem_openPathPrefs_iff, (feasiblePathPrefs_eq_pathSimplex_iff C o d hlam).2 hC,
    mem_pathSimplex_iff]
  exact ⟨fun ⟨⟨_, hsum⟩, hpos⟩ ↦ ⟨hpos, hsum⟩,
    fun ⟨hpos, hsum⟩ ↦ ⟨⟨fun γ ↦ (hpos γ).le, hsum⟩, hpos⟩⟩

/-- Whenever some link capacity satisfies `C e < ENNReal.ofReal lam` (`0 < lam`, `0 < β`), there
exists a nonnegative link cost `l ≥ 0` whose logit best response violates link capacity. -/
theorem exists_logitBR_notMem_feasiblePathPrefs_of_lt_lam
    {C : Link Q → ℝ≥0∞} {o d : V} [IsTrafficNetwork Q o d] {lam β : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (hex : ∃ e, C e < ENNReal.ofReal lam) :
    ∃ l : EuclideanSpace ℝ (Link Q),
      (∀ i, 0 ≤ l i) ∧ logitBR Q o d lam β l 0 ∉ feasiblePathPrefs Q C o d lam := by
  obtain ⟨e, he⟩ := hex
  have htop : C e ≠ ⊤ := ne_top_of_lt he
  have hlt_real : (C e).toReal < lam := (ENNReal.lt_ofReal_iff_toReal_lt htop).1 he
  rw [← iSup_eqFlow_logitBR_eq_lam (Q := Q) o d hlam.le hβ e] at hlt_real
  have : Nonempty {l : EuclideanSpace ℝ (Link Q) // ∀ i, 0 ≤ l i} := ⟨⟨0, fun _ ↦ le_rfl⟩⟩
  obtain ⟨⟨l, hl⟩, hgt⟩ := exists_lt_of_lt_ciSup hlt_real
  refine ⟨l, hl, fun hmem ↦ ?_⟩
  have hfeas := ((mem_feasibleFlows_iff C _).1
    (((mem_feasiblePathPrefs_iff Q C o d lam _).1 hmem).2)) e
  linarith [(ENNReal.ofReal_lt_iff_lt_toReal hfeas.1 htop).1 hfeas.2]

/-- In a traffic network with `0 ≤ lam` and `0 < β`, the closure of the image of `{l | l ≥ 0}`
under `l ↦ logitBR Q o d lam β l 0` lies in `feasiblePathPrefs Q C o d lam` if and only if
`∀ e, ENNReal.ofReal lam < C e`. -/
theorem closure_range_logitBR_subset_feasiblePathPrefs_iff (C : Link Q → ℝ≥0∞) (o d : V)
    [IsTrafficNetwork Q o d] {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β) :
    closure ((fun l : EuclideanSpace ℝ (Link Q) ↦ logitBR Q o d lam β l 0) ''
        {l | ∀ i, 0 ≤ l i}) ⊆ feasiblePathPrefs Q C o d lam ↔
      ∀ e, ENNReal.ofReal lam < C e := by
  constructor
  · intro hsub e
    obtain ⟨γ₀, hγ₀⟩ := IsTrafficNetwork.everyLinkOnPath (Q := Q) (o := o) (d := d) e
    obtain ⟨z₀, c, hz₀_eq, hz₀_ne, hc_nn, htend⟩ := tendsto_logitBR_single hlam hβ γ₀
    have hz₀_cl : z₀ ∈ closure
        ((fun l : EuclideanSpace ℝ (Link Q) ↦ logitBR Q o d lam β l 0) '' {l | ∀ i, 0 ≤ l i}) := by
      refine mem_closure_of_tendsto htend ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with M hM
      exact ⟨c M, hc_nn M hM, rfl⟩
    have hz₀_feas := ((mem_feasibleFlows_iff C _).1
      (((mem_feasiblePathPrefs_iff Q C o d lam _).1 (hsub hz₀_cl)).2) e).2
    rwa [eqFlow_eq_of_support_single hγ₀ hz₀_eq hz₀_ne] at hz₀_feas
  · intro hC
    rw [(feasiblePathPrefs_eq_pathSimplex_iff C o d hlam).2 hC]
    refine closure_minimal ?_ (isClosed_pathSimplex Q o d lam)
    rintro _ ⟨l, -, rfl⟩; exact logitBR_mem_pathSimplex o d hlam β l 0

/-- When `0 < lam`, `0 < β`, and `∀ e, ENNReal.ofReal lam < C e`, `negEntropy β` on
`pathSimplex Q o d lam` forms an `AdmissiblePerturbation Q C o d lam` with modulus `(β * lam)⁻¹`. -/
noncomputable def negEntropyPerturbation {C : Link Q → ℝ≥0∞} (o d : V)
    [IsTrafficNetwork Q o d] {lam β : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (hC : ∀ e, ENNReal.ofReal lam < C e) :
    AdmissiblePerturbation Q C o d lam where
  dom := pathSimplex Q o d lam
  intDom := openPathPrefs Q C o d lam
  toFun := negEntropy β
  projGrad z := simplexProj (TauCeti.SimplePath Q o d) (negEntropyRawGrad β z)
  strongConvexModulus := (β * lam)⁻¹
  dom_subset := ((feasiblePathPrefs_eq_pathSimplex_iff C o d hlam.le).2 hC).symm.subset
  isClosed_dom := isClosed_pathSimplex Q o d lam
  convex_dom := convex_pathSimplex Q o d lam
  intDom_subset_dom := fun z hz ↦
    ((mem_feasiblePathPrefs_iff Q C o d lam z).1 (((mem_openPathPrefs_iff Q C o d lam z).1 hz).1)).1
  intDom_subset_open := Subset.rfl
  intDom_nonempty := by
    have hcard : (0 : ℝ) < (Fintype.card (TauCeti.SimplePath Q o d) : ℝ) :=
      Nat.cast_pos.2 (Fintype.card_pos_iff.2 (IsTrafficNetwork.reachable (Q := Q)))
    let z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) :=
      WithLp.toLp 2 fun _ ↦ lam / (Fintype.card (TauCeti.SimplePath Q o d) : ℝ)
    refine ⟨z₀, (mem_openPathPrefs_iff_of_lt hlam.le hC z₀).2 ⟨fun _ ↦ div_pos hlam hcard, ?_⟩⟩
    simp [z₀, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne']
  convex_intDom := convex_openPathPrefs Q C o d lam
  segment_mem_intDom := fun z hz z₀ hz₀ t ht ↦ by
    have h1t : 0 < 1 - t := sub_pos.2 ht.2
    have hzS := (mem_pathSimplex_iff Q o d lam z).1 hz
    have hz₀O := (mem_openPathPrefs_iff_of_lt hlam.le hC z₀).1 hz₀
    have hz₀_simp : z₀ ∈ pathSimplex Q o d lam :=
      (mem_pathSimplex_iff Q o d lam z₀).2 ⟨fun γ ↦ (hz₀O.1 γ).le, hz₀O.2⟩
    have hsimp := (mem_pathSimplex_iff Q o d lam _).1
      (convex_pathSimplex Q o d lam hz hz₀_simp h1t.le ht.1.le (by ring))
    exact (mem_openPathPrefs_iff_of_lt hlam.le hC _).2
      ⟨fun γ ↦ add_pos_of_nonneg_of_pos (mul_nonneg h1t.le (hzS.1 γ)) (mul_pos ht.1 (hz₀O.1 γ)),
        hsimp.2⟩
  isOpen_rel := by
    let proj : TauCeti.SimplePath Q o d →
        (EuclideanSpace ℝ (TauCeti.SimplePath Q o d) →L[ℝ] ℝ) := EuclideanSpace.proj
    let U : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) := ⋂ γ, {z | 0 < z γ}
    refine ⟨U, isOpen_iInter_of_finite fun γ ↦ isOpen_Ioi.preimage (proj γ).continuous, ?_, ?_⟩
    · ext z
      simp only [mem_openPathPrefs_iff_of_lt hlam.le hC, mem_pathSimplex_iff, Set.mem_inter_iff,
        U, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hpos, hsum⟩ ↦ ⟨hpos, fun γ ↦ (hpos γ).le, hsum⟩,
        fun ⟨hpos, _, hsum⟩ ↦ ⟨hpos, hsum⟩⟩
    · refine ContDiffOn.const_smul β⁻¹ (ContDiffOn.sum fun γ _ ↦ ?_)
      have hproj : ContDiffOn ℝ 2 (fun z ↦ z γ) U := (proj γ).contDiff.contDiffOn
      exact hproj.mul (Real.contDiffOn_log.comp hproj fun z hz ↦ (Set.mem_iInter.1 hz γ).ne')
  continuousOn_toFun := (continuous_negEntropy β).continuousOn
  projGrad_mem_zeroSum := fun _ ↦ simplexProj_idem _ _
  continuousOn_projGrad := by
    have hraw : ContinuousOn (negEntropyRawGrad (Q := Q) (o := o) (d := d) β)
        (openPathPrefs Q C o d lam) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : TauCeti.SimplePath Q o d ↦ ℝ)).symm.continuous
        |>.comp_continuousOn (continuousOn_pi.2 fun γ ↦ continuousOn_const.mul
          ((Real.continuousOn_log.comp (EuclideanSpace.proj γ).continuous.continuousOn
            fun z hz ↦ (((mem_openPathPrefs_iff_of_lt hlam.le hC z).1 hz).1 γ).ne').add
              continuousOn_const))
    exact (simplexProj (TauCeti.SimplePath Q o d)).continuous.comp_continuousOn hraw
  hasFDerivWithinAt_intDom := fun z hz ↦ by
    have hzO := (mem_openPathPrefs_iff_of_lt hlam.le hC z).1 hz
    exact hasFDerivWithinAt_simplexProj_of_hasFDerivAt (hasFDerivAt_negEntropy β hzO.1)
      fun w hw ↦ ((mem_pathSimplex_iff Q o d lam w).1 hw).2.trans hzO.2.symm
  strongConvex_pos := by positivity
  strictConvexOn_toFun := by
    refine ⟨convex_pathSimplex Q o d lam, fun z₁ hz₁ z₂ hz₂ hne a b ha hb hab ↦ ?_⟩
    have hz₁S := (mem_pathSimplex_iff Q o d lam z₁).1 hz₁
    have hz₂S := (mem_pathSimplex_iff Q o d lam z₂).1 hz₂
    obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀, z₁ γ₀ ≠ z₂ γ₀ := by
      by_contra hall; push Not at hall; exact hne (by ext γ; exact hall γ)
    rw [negEntropy_def, negEntropy_def, negEntropy_def, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← mul_assoc, mul_comm a β⁻¹, mul_comm b β⁻¹, mul_assoc, mul_assoc, ← mul_add]
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.2 hβ)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun γ _ ↦ ?_) ⟨γ₀, Finset.mem_univ γ₀, ?_⟩
    · simpa [smul_eq_mul] using Real.convexOn_mul_log.2 (hz₁S.1 γ) (hz₂S.1 γ) ha.le hb.le hab
    · simpa [smul_eq_mul] using
        Real.strictConvexOn_mul_log.2 (hz₁S.1 γ₀) (hz₂S.1 γ₀) hγ₀ ha hb hab
  strongMono_projGrad := fun z₁ hz₁ z₂ hz₂ ↦ by
    have hz₁O := (mem_openPathPrefs_iff_of_lt hlam.le hC z₁).1 hz₁
    have hz₂O := (mem_openPathPrefs_iff_of_lt hlam.le hC z₂).1 hz₂
    have hz₁S : z₁ ∈ pathSimplex Q o d lam :=
      (mem_pathSimplex_iff Q o d lam z₁).2 ⟨fun γ ↦ (hz₁O.1 γ).le, hz₁O.2⟩
    have hz₂S : z₂ ∈ pathSimplex Q o d lam :=
      (mem_pathSimplex_iff Q o d lam z₂).2 ⟨fun γ ↦ (hz₂O.1 γ).le, hz₂O.2⟩
    rw [← map_sub, inner_simplexProj_eq_inner_of_sum_eq _ _ _ _ (hz₁O.2.trans hz₂O.2.symm)]
    have hinner : ⟪negEntropyRawGrad β z₁ - negEntropyRawGrad β z₂, z₁ - z₂⟫ =
        β⁻¹ * ∑ γ, (Real.log (z₁ γ) - Real.log (z₂ γ)) * (z₁ γ - z₂ γ) := by
      simp only [negEntropyRawGrad, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply,
        conj_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hinner, show (β * lam)⁻¹ * ‖z₁ - z₂‖ ^ 2 = β⁻¹ * (lam⁻¹ * ‖z₁ - z₂‖ ^ 2) by
      rw [mul_inv_rev, mul_comm lam⁻¹ β⁻¹, mul_assoc]]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hβ.le)
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun γ _ ↦ ?_
    simpa [PiLp.sub_apply] using inv_mul_sq_le_log_sub_mul_sub (hz₁O.1 γ) (hz₂O.1 γ)
      (coord_le_of_mem_pathSimplex hz₁S γ) (coord_le_of_mem_pathSimplex hz₂S γ)
  tendsto_inner_projGrad_atTop := fun z hz z₀ hz₀ ↦ by
    classical
    have hzS := (mem_pathSimplex_iff Q o d lam z).1 hz.1
    have hz₀O := (mem_openPathPrefs_iff_of_lt hlam.le hC z₀).1 hz₀
    obtain ⟨γ₁, hγ₁_le⟩ : ∃ γ₁, z γ₁ ≤ 0 := by
      by_contra hall; push Not at hall
      exact hz.2 ((mem_openPathPrefs_iff_of_lt hlam.le hC z).2 ⟨hall, hzS.2⟩)
    have hγ₁_zero : z γ₁ = 0 := le_antisymm hγ₁_le (hzS.1 γ₁)
    have hproj_gt : Filter.Tendsto (fun w ↦ w γ₁)
        (nhdsWithin z (openPathPrefs Q C o d lam)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2
        ⟨hγ₁_zero ▸ ((EuclideanSpace.proj γ₁).continuous.continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds),
        by filter_upwards [self_mem_nhdsWithin] with w hw
           exact ((mem_openPathPrefs_iff_of_lt hlam.le hC w).1 hw).1 γ₁⟩
    have hterm_top : Filter.Tendsto (fun w ↦ -1 - z₀ γ₁ - z₀ γ₁ * Real.log (w γ₁))
        (nhdsWithin z (openPathPrefs Q C o d lam)) Filter.atTop := by
      have hmul := Filter.tendsto_neg_atBot_atTop.comp
        ((Real.tendsto_log_nhdsGT_zero.comp hproj_gt).const_mul_atBot (hz₀O.1 γ₁))
      simpa [sub_eq_add_neg, add_assoc] using tendsto_const_nhds (x := -1 - z₀ γ₁).add_atTop hmul
    let C_rest : ℝ := ∑ γ ∈ Finset.univ.erase γ₁, (-1 - z₀ γ - z₀ γ * Real.log lam)
    have hsum_top := (hterm_top.atTop_add (tendsto_const_nhds (x := C_rest))).const_mul_atTop
      (inv_pos.2 hβ)
    refine Filter.tendsto_atTop_mono' _ ?_ hsum_top
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hwO := (mem_openPathPrefs_iff_of_lt hlam.le hC w).1 hw
    have hwS_mem : w ∈ pathSimplex Q o d lam :=
      (mem_pathSimplex_iff Q o d lam w).2 ⟨fun γ ↦ (hwO.1 γ).le, hwO.2⟩
    rw [inner_simplexProj_eq_inner_of_sum_eq _ _ _ _ (hwO.2.trans hz₀O.2.symm)]
    have hinner : ⟪negEntropyRawGrad β w, w - z₀⟫ =
        β⁻¹ * ∑ γ, (Real.log (w γ) + 1) * (w γ - z₀ γ) := by
      simp only [negEntropyRawGrad, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply,
        conj_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hinner]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hβ.le)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ γ₁)]
    refine add_le_add (neg_one_sub_mul_log_le (hwO.1 γ₁)) (Finset.sum_le_sum fun γ _ ↦ ?_)
    have hlog_le := Real.log_le_log (hwO.1 γ) (coord_le_of_mem_pathSimplex hwS_mem γ)
    nlinarith [neg_one_sub_mul_log_le (u₀ := z₀ γ) (hwO.1 γ), hz₀O.1 γ]

@[simp]
theorem negEntropyPerturbation_dom {C : Link Q → ℝ≥0∞} (o d : V) [IsTrafficNetwork Q o d]
    {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (hC : ∀ e, ENNReal.ofReal lam < C e) :
    (negEntropyPerturbation o d hlam hβ hC).dom = pathSimplex Q o d lam := by rfl

@[simp]
theorem negEntropyPerturbation_intDom {C : Link Q → ℝ≥0∞} (o d : V) [IsTrafficNetwork Q o d]
    {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (hC : ∀ e, ENNReal.ofReal lam < C e) :
    (negEntropyPerturbation o d hlam hβ hC).intDom = openPathPrefs Q C o d lam := by rfl

@[simp]
theorem negEntropyPerturbation_toFun {C : Link Q → ℝ≥0∞} (o d : V) [IsTrafficNetwork Q o d]
    {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (hC : ∀ e, ENNReal.ofReal lam < C e) :
    (negEntropyPerturbation o d hlam hβ hC).toFun = negEntropy β := by rfl

@[simp]
theorem negEntropyPerturbation_strongConvex_modulus {C : Link Q → ℝ≥0∞} (o d : V)
    [IsTrafficNetwork Q o d] {lam β : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (hC : ∀ e, ENNReal.ofReal lam < C e) :
    (negEntropyPerturbation o d hlam hβ hC).strongConvexModulus = (β * lam)⁻¹ := by rfl

/-- The perturbed best response associated with `negEntropyPerturbation` coincides with the
explicit closed-form `logitBR`. -/
theorem perturbedBR_negEntropyPerturbation {C : Link Q → ℝ≥0∞} (o d : V)
    [IsTrafficNetwork Q o d] {lam β : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (hC : ∀ e, ENNReal.ofReal lam < C e)
    (l w : EuclideanSpace ℝ (Link Q)) :
    perturbedBR (negEntropyPerturbation o d hlam hβ hC) l w = logitBR Q o d lam β l w := by
  have : Nonempty (TauCeti.SimplePath Q o d) := IsTrafficNetwork.reachable (Q := Q)
  have hneUniv : (Finset.univ : Finset (TauCeti.SimplePath Q o d)).Nonempty :=
    Finset.univ_nonempty
  let z := logitBR Q o d lam β l w
  have hz_int : z ∈ (negEntropyPerturbation o d hlam hβ hC).intDom := by
    rw [negEntropyPerturbation_intDom, mem_openPathPrefs_iff_of_lt hlam.le hC]
    exact ⟨logitBR_pos o d hlam β l w, sum_logitBR o d lam β l w⟩
  symm
  refine (eq_perturbedBR_iff_projGrad_eq (negEntropyPerturbation o d hlam hβ hC) l w hz_int).2 ?_
  let f : TauCeti.SimplePath Q o d → ℝ := fun γ ↦ -β * pathCost Q o d (l + w) γ
  let c : ℝ := β⁻¹ * (Real.log lam - Finset.univ.logSumExp f + 1)
  have hraw : negEntropyRawGrad β z = -pathCost Q o d (l + w) + WithLp.toLp 2 (fun _ ↦ c) := by
    ext γ
    have hlog : Real.log (z γ) = Real.log lam + (f γ - Finset.univ.logSumExp f) := by
      rw [logitBR_apply_eq_mul_softmax,
        Real.log_mul hlam.ne' (Finset.softmax_pos hneUniv f γ).ne',
        Finset.log_softmax hneUniv f γ]
    simp only [negEntropyRawGrad, PiLp.add_apply, PiLp.neg_apply, hlog, c, f]
    field_simp [hβ.ne']; ring
  change simplexProj (TauCeti.SimplePath Q o d) (negEntropyRawGrad β z) = _
  rw [hraw, map_add, map_neg, simplexProj_const, add_zero]

end LogitTrafficNetwork

end NegEntropyAndLogit

end AdmissiblePerturbations

end Papers.arxiv_1902_00946
