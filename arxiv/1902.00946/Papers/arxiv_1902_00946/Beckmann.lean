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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_1902_00946.Wardrop

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Beckmann Potential, Path Potential, and Generalized Wardrop Equilibrium Existence and Uniqueness

This module formalizes the single-link Beckmann primitive, network Beckmann potential, path-space
Beckmann potential and its Fréchet derivative and Euclidean gradient on `openPathPrefs`, the
Beckmann variational characterization of generalized Wardrop equilibria, and existence and
uniqueness of generalized Wardrop equilibria under decentralized pricing policies for Giacomo Como
and Rosario Maggistro, *Distributed Dynamic Pricing of Multiscale Transportation Networks*
(`arXiv:1902.00946v3`), under standard Lean axioms.

## Main declarations

* **Beckmann primitive, network potential, and path potential**:
  `Papers.arxiv_1902_00946.beckmannTermOf`, `Papers.arxiv_1902_00946.beckmannTerm`,
  `Papers.arxiv_1902_00946.beckmannPotentialOf`, `Papers.arxiv_1902_00946.beckmannPotential`,
  `Papers.arxiv_1902_00946.pathPotentialOf`, `Papers.arxiv_1902_00946.pathPotential`,
  `Papers.arxiv_1902_00946.hasDerivWithinAt_beckmannTermOf`,
  `Papers.arxiv_1902_00946.hasDerivWithinAt_beckmannTerm`,
  `Papers.arxiv_1902_00946.hasDerivAt_beckmannTermOf`,
  `Papers.arxiv_1902_00946.hasDerivAt_beckmannTerm`,
  `Papers.arxiv_1902_00946.strictConvexOn_beckmannPotentialOf`,
  `Papers.arxiv_1902_00946.strictConvexOn_beckmannPotential`,
  `Papers.arxiv_1902_00946.convexOn_pathPotential`,
  `Papers.arxiv_1902_00946.continuousOn_pathPotential`,
  `Papers.arxiv_1902_00946.hasFDerivAt_pathPotential`,
  `Papers.arxiv_1902_00946.hasGradientAt_pathPotential`,
  `Papers.arxiv_1902_00946.simplexProj_gradient_pathPotential`,
  `Papers.arxiv_1902_00946.hasDerivAt_comp_pathPotential`.
* **Variational characterization, existence, and uniqueness of generalized Wardrop equilibria**:
  `Papers.arxiv_1902_00946.isGenWardropEqOf_iff_isMinOn_beckmannPotentialOf`,
  `Papers.arxiv_1902_00946.isGenWardropEq_iff_isMinOn_beckmannPotential`,
  `Papers.arxiv_1902_00946.existsUnique_genWardropEq_of_latency`,
  `Papers.arxiv_1902_00946.existsUnique_genWardropEq_of_latency_monotone`,
  `Papers.arxiv_1902_00946.existsUnique_genWardropEq_of_latency_policy`,
  `Papers.arxiv_1902_00946.existsUnique_genWardropEq_of_unbounded_latency_policy`,
  `Papers.arxiv_1902_00946.existsUnique_genWardropEq`,
  `Papers.arxiv_1902_00946.existsUnique_genWardropEq_of_monotone`,
  `Papers.arxiv_1902_00946.existsUnique_genWardropEq_of_policy`,
  `Papers.arxiv_1902_00946.existsUnique_genWardropEq_smul`,
  `Papers.arxiv_1902_00946.wardropEq`,
  `Papers.arxiv_1902_00946.wardropEq_spec`,
  `Papers.arxiv_1902_00946.wardropEq_eq_iff`.

## Source correspondence

`tolls_TAC_rev_2_submitted_Arxiv.tex` (`arXiv:1902.00946v3`):

* Section III, Proposition 1 (Eqs. (24)–(25), lines 977–987) and Appendix B (lines 1878–1879):
  `beckmannTermOf`, `beckmannTerm`, `beckmannPotentialOf`, `beckmannPotential`,
  `isGenWardropEqOf_iff_isMinOn_beckmannPotentialOf`,
  `isGenWardropEq_iff_isMinOn_beckmannPotential`, `existsUnique_genWardropEq_of_latency`,
  `existsUnique_genWardropEq_of_latency_monotone`, `existsUnique_genWardropEq_of_latency_policy`,
  `existsUnique_genWardropEq_of_unbounded_latency_policy`, `existsUnique_genWardropEq`,
  `existsUnique_genWardropEq_of_monotone`, `existsUnique_genWardropEq_of_policy`,
  `wardropEq`, `wardropEq_spec`, `wardropEq_eq_iff`.
* Section III, Remark 2 (lines 989–990): `existsUnique_genWardropEq_smul`.
* Section IV, `\Theta(z)` and Eq. (48) (lines 1530–1537, 1581):
  `pathPotential`, `convexOn_pathPotential`, `continuousOn_pathPotential`,
  `hasFDerivAt_pathPotential`, `hasGradientAt_pathPotential`, `simplexProj_gradient_pathPotential`.

## Formalization Notes

In Proposition 1 (Section III, line 980), continuity of the decentralized pricing policy
on `[0, C_i)` is used implicitly in Appendix B (line 1879) to ensure
continuity of the perceived link cost `τ_i + ω_i` and differentiability of its primitive `D_i`;
when capacities `C_i < ⊤` are finite, existence also requires the boundary blow-up
`Tendsto (τ i) (𝓝[<] (C i).toReal) atTop` (vacuous when `C_i = ⊤`, and automatic for
`latencyReal (φ i)`). Both hypotheses are stated explicitly in the general-latency theorems
(`existsUnique_genWardropEq_of_latency*`) and discharged automatically for `C_i = ⊤`
(`existsUnique_genWardropEq_of_unbounded_latency_policy`) and `latencyReal (φ i)`
(`existsUnique_genWardropEq*`); see `Counterexamples.lean` for counterexamples when either is
omitted.
-/

public section

namespace Papers.arxiv_1902_00946

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Beckmann Primitive, Network Potential, and Path Potential -/

section BeckmannPotential

variable {V : Type*}

/-- **Proposition 1 (label: `prop:Wardrop`, label: `Didef`, general latency form)**: single-link
Beckmann primitive `D_e(u) = ∫_0^u (τ_e(s) + ω_e(s)) ds` for latencies `τ` and tolls `ωLink`. -/
noncomputable def beckmannTermOf {Q : V → V → Type*} (τ ωLink : Link Q → ℝ → ℝ) (e : Link Q)
    (u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, (τ e s + ωLink e s)

/-- Definitional expansion of `beckmannTermOf`. -/
theorem beckmannTermOf_def {Q : V → V → Type*} (τ ωLink : Link Q → ℝ → ℝ) (e : Link Q) :
    beckmannTermOf τ ωLink e = fun u ↦ ∫ s in (0 : ℝ)..u, (τ e s + ωLink e s) := by rfl

/-- Evaluation formula for `beckmannTermOf`. -/
theorem beckmannTermOf_apply {Q : V → V → Type*} (τ ωLink : Link Q → ℝ → ℝ) (e : Link Q)
    (u : ℝ) :
    beckmannTermOf τ ωLink e u = ∫ s in (0 : ℝ)..u, (τ e s + ωLink e s) := by rfl

@[simp, grind =]
theorem beckmannTermOf_zero {Q : V → V → Type*} (τ ωLink : Link Q → ℝ → ℝ) (e : Link Q) :
    beckmannTermOf τ ωLink e 0 = 0 := by
  simp [beckmannTermOf_apply]

/-- **Proposition 1 (label: `prop:Wardrop`, label: `Didef`)**: `D_e(u) = ∫_0^u (τ_e + ω_e)`. -/
noncomputable def beckmannTerm {Q : V → V → Type*} (φ ωLink : Link Q → ℝ → ℝ) (e : Link Q)
    (u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, (latencyReal (φ e) s + ωLink e s)

/-- `beckmannTerm` coincides with `beckmannTermOf (fun e ↦ latencyReal (φ e))`. -/
theorem beckmannTerm_eq_beckmannTermOf {Q : V → V → Type*} (φ ωLink : Link Q → ℝ → ℝ)
    (e : Link Q) (u : ℝ) :
    beckmannTerm φ ωLink e u = beckmannTermOf (fun i ↦ latencyReal (φ i)) ωLink e u := by
  rfl

/-- Definitional expansion of `beckmannTerm`. -/
theorem beckmannTerm_def {Q : V → V → Type*} (φ ωLink : Link Q → ℝ → ℝ) (e : Link Q) :
    beckmannTerm φ ωLink e =
      fun u ↦ ∫ s in (0 : ℝ)..u, (latencyReal (φ e) s + ωLink e s) := by rfl

/-- Evaluation formula for `beckmannTerm`. -/
theorem beckmannTerm_apply {Q : V → V → Type*} (φ ωLink : Link Q → ℝ → ℝ) (e : Link Q)
    (u : ℝ) :
    beckmannTerm φ ωLink e u = ∫ s in (0 : ℝ)..u, (latencyReal (φ e) s + ωLink e s) := by rfl

@[simp, grind =]
theorem beckmannTerm_zero {Q : V → V → Type*} (φ ωLink : Link Q → ℝ → ℝ) (e : Link Q) :
    beckmannTerm φ ωLink e 0 = 0 := by
  simp [beckmannTerm_apply]

/-- Network Beckmann potential `y ↦ ∑_e D_e(y_e)` for arbitrary link latencies `τ`. -/
noncomputable def beckmannPotentialOf [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (τ ωLink : Link Q → ℝ → ℝ) (y : EuclideanSpace ℝ (Link Q)) : ℝ :=
  ∑ e : Link Q, beckmannTermOf τ ωLink e (y e)

/-- Definitional expansion of `beckmannPotentialOf`. -/
theorem beckmannPotentialOf_def [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (τ ωLink : Link Q → ℝ → ℝ) :
    beckmannPotentialOf τ ωLink = fun y ↦ ∑ e : Link Q, beckmannTermOf τ ωLink e (y e) := by rfl

/-- Evaluation formula for `beckmannPotentialOf`. -/
theorem beckmannPotentialOf_apply [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (τ ωLink : Link Q → ℝ → ℝ) (y : EuclideanSpace ℝ (Link Q)) :
    beckmannPotentialOf τ ωLink y = ∑ e : Link Q, beckmannTermOf τ ωLink e (y e) := by rfl

@[simp, grind =]
theorem beckmannPotentialOf_zero [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (τ ωLink : Link Q → ℝ → ℝ) : beckmannPotentialOf τ ωLink 0 = 0 := by
  simp [beckmannPotentialOf_apply]

/-- Network Beckmann potential `y ↦ ∑_e D_e(y_e)`. -/
noncomputable def beckmannPotential [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (φ ωLink : Link Q → ℝ → ℝ) (y : EuclideanSpace ℝ (Link Q)) : ℝ :=
  ∑ e : Link Q, beckmannTerm φ ωLink e (y e)

/-- Definitional expansion of `beckmannPotential`. -/
theorem beckmannPotential_def [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (φ ωLink : Link Q → ℝ → ℝ) :
    beckmannPotential φ ωLink = fun y ↦ ∑ e : Link Q, beckmannTerm φ ωLink e (y e) := by rfl

/-- Evaluation formula for `beckmannPotential`. -/
theorem beckmannPotential_apply [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (φ ωLink : Link Q → ℝ → ℝ) (y : EuclideanSpace ℝ (Link Q)) :
    beckmannPotential φ ωLink y = ∑ e : Link Q, beckmannTerm φ ωLink e (y e) := by rfl

@[simp, grind =]
theorem beckmannPotential_zero [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (φ ωLink : Link Q → ℝ → ℝ) : beckmannPotential φ ωLink 0 = 0 := by
  simp [beckmannPotential_apply]

/-- Path-space Beckmann potential `Θ(z) = ∑_e D_e((eqFlow Q o d z)_e)` for arbitrary latencies
`τ`. -/
noncomputable def pathPotentialOf (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (τ ωLink : Link Q → ℝ → ℝ) (o d : V)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) : ℝ :=
  beckmannPotentialOf τ ωLink (eqFlow Q o d z)

/-- Definitional expansion of `pathPotentialOf`. -/
theorem pathPotentialOf_def (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (τ ωLink : Link Q → ℝ → ℝ) (o d : V) :
    pathPotentialOf Q τ ωLink o d =
      fun z ↦ beckmannPotentialOf τ ωLink (eqFlow Q o d z) := by rfl

/-- Evaluation formula for `pathPotentialOf`. -/
theorem pathPotentialOf_apply (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (τ ωLink : Link Q → ℝ → ℝ) (o d : V)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    pathPotentialOf Q τ ωLink o d z = beckmannPotentialOf τ ωLink (eqFlow Q o d z) := by rfl

@[simp, grind =]
theorem pathPotentialOf_zero (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (τ ωLink : Link Q → ℝ → ℝ) (o d : V) :
    pathPotentialOf Q τ ωLink o d 0 = 0 := by
  simp [pathPotentialOf_apply]

/-- Path-space Beckmann potential `Θ(z) = ∑_e D_e((eqFlow Q o d z)_e)`. -/
noncomputable def pathPotential (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (φ ωLink : Link Q → ℝ → ℝ) (o d : V)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) : ℝ :=
  beckmannPotential φ ωLink (eqFlow Q o d z)

/-- Definitional expansion of `pathPotential`. -/
theorem pathPotential_def (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (φ ωLink : Link Q → ℝ → ℝ) (o d : V) :
    pathPotential Q φ ωLink o d =
      fun z ↦ beckmannPotential φ ωLink (eqFlow Q o d z) := by rfl

/-- Evaluation formula for `pathPotential`. -/
theorem pathPotential_apply (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (φ ωLink : Link Q → ℝ → ℝ) (o d : V)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    pathPotential Q φ ωLink o d z = beckmannPotential φ ωLink (eqFlow Q o d z) := by rfl

@[simp, grind =]
theorem pathPotential_zero (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (φ ωLink : Link Q → ℝ → ℝ) (o d : V) :
    pathPotential Q φ ωLink o d 0 = 0 := by
  simp [pathPotential_apply]

/-- Adding any monotone link toll to a strictly increasing latency function yields a strictly
increasing perceived link cost on `subCapacity C`. -/
theorem strictMonoOn_add_of_monotoneOn {C : ℝ≥0∞} {τ ω : ℝ → ℝ}
    (hτ : StrictMonoOn τ (subCapacity C)) (hω : MonotoneOn ω (subCapacity C)) :
    StrictMonoOn (fun s ↦ τ s + ω s) (subCapacity C) :=
  fun _ ha _ hb hab ↦ add_lt_add_of_lt_of_le (hτ ha hb hab) (hω ha hb hab.le)

/-- Adding any monotone link toll to `latencyReal ψ` yields a strictly increasing perceived link
cost on `subCapacity (linkCapacity ψ)`. -/
theorem strictMonoOn_latencyReal_add {ψ ω : ℝ → ℝ} [IsFlowDensity ψ]
    (hmono : MonotoneOn ω (subCapacity (linkCapacity ψ))) :
    StrictMonoOn (fun s ↦ latencyReal ψ s + ω s) (subCapacity (linkCapacity ψ)) :=
  strictMonoOn_add_of_monotoneOn strictMonoOn_latencyReal hmono

private lemma exists_Icc_nhdsWithin_subCapacity {C : ℝ≥0∞} {u : ℝ} (hu : u ∈ subCapacity C) :
    ∃ c ∈ subCapacity C, u < c ∧ Set.Icc 0 c ∈ 𝓝[subCapacity C] u := by
  obtain ⟨hu0, _⟩ := mem_subCapacity.mp hu
  rcases eq_or_ne C ⊤ with rfl | hfin
  · refine ⟨u + 1, ?_, lt_add_one u, ?_⟩
    · rw [subCapacity_top]; exact add_nonneg hu0 zero_le_one
    · exact mem_nhdsWithin.mpr ⟨Set.Iio (u + 1), isOpen_Iio, lt_add_one u, fun z hz ↦
        ⟨(mem_subCapacity.mp hz.2).1, hz.1.le⟩⟩
  · have hu_lt : u < C.toReal := by rw [subCapacity_eq_Ico hfin] at hu; exact hu.2
    let c := (u + C.toReal) / 2
    have huc : u < c := by dsimp [c]; linarith
    have hc_lt : c < C.toReal := by dsimp [c]; linarith
    refine ⟨c, ?_, huc, ?_⟩
    · rw [subCapacity_eq_Ico hfin]; exact ⟨hu0.trans huc.le, hc_lt⟩
    · exact mem_nhdsWithin.mpr ⟨Set.Iio c, isOpen_Iio, huc, fun z hz ↦
        ⟨(mem_subCapacity.mp hz.2).1, hz.1.le⟩⟩

/-- `beckmannTermOf τ ωLink e` has within-derivative `τ e u + ωLink e u` at every
`u ∈ subCapacity (C e)` whenever `τ e` and `ωLink e` are continuous on `subCapacity (C e)`. -/
theorem hasDerivWithinAt_beckmannTermOf {Q : V → V → Type*} {C : Link Q → ℝ≥0∞}
    {τ ωLink : Link Q → ℝ → ℝ} {e : Link Q}
    (hτ_cont : ContinuousOn (τ e) (subCapacity (C e)))
    (hcont : ContinuousOn (ωLink e) (subCapacity (C e)))
    {u : ℝ} (hu : u ∈ subCapacity (C e)) :
    HasDerivWithinAt (beckmannTermOf τ ωLink e) (τ e u + ωLink e u) (subCapacity (C e)) u := by
  obtain ⟨hu0, _⟩ := mem_subCapacity.mp hu
  obtain ⟨c, hc, huc, hmem⟩ := exists_Icc_nhdsWithin_subCapacity hu
  obtain ⟨hc0, hc_lt⟩ := mem_subCapacity.mp hc
  let g : ℝ → ℝ := fun s ↦ τ e s + ωLink e s
  have hg_cont : ContinuousOn g (subCapacity (C e)) := hτ_cont.add hcont
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min s c)
  have hclamp_mem : ∀ s, clamp s ∈ subCapacity (C e) := by
    intro s
    have h0 : 0 ≤ clamp s := le_max_left 0 _
    have hle : clamp s ≤ c := max_le hc0 (min_le_right s c)
    exact mem_subCapacity.mpr ⟨h0, (ENNReal.ofReal_le_ofReal hle).trans_lt hc_lt⟩
  have hG_cont : Continuous (fun s ↦ g (clamp s)) :=
    hg_cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hclamp_mem
  have hd := (hG_cont.integral_hasStrictDerivAt 0 u).hasDerivAt.hasDerivWithinAt
    (s := subCapacity (C e))
  have hclamp_eq : ∀ s ∈ Set.Icc 0 c, clamp s = s := fun s hs ↦ by
    simp [clamp, min_eq_left hs.2, max_eq_right hs.1]
  have heq : ∀ w ∈ Set.Icc 0 c,
      ∫ s in (0 : ℝ)..w, g (clamp s) = beckmannTermOf τ ωLink e w := by
    intro w hw
    rw [beckmannTermOf_apply]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hw.1] at hs
    rw [hclamp_eq s ⟨hs.1, hs.2.trans hw.2⟩]
  have hu_Icc : u ∈ Set.Icc 0 c := ⟨hu0, huc.le⟩
  rw [hclamp_eq u hu_Icc] at hd
  exact hd.congr_of_eventuallyEq (Filter.mem_of_superset hmem fun w hw ↦ (heq w hw).symm)
    (heq u hu_Icc).symm

/-- `beckmannTerm φ ωLink e` has within-derivative `latencyReal (φ e) u + ωLink e u` at every
`u ∈ subCapacity (linkCapacity (φ e))`. -/
theorem hasDerivWithinAt_beckmannTerm {Q : V → V → Type*} {φ ωLink : Link Q → ℝ → ℝ}
    {e : Link Q} [IsFlowDensity (φ e)]
    (hcont : ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    {u : ℝ} (hu : u ∈ subCapacity (linkCapacity (φ e))) :
    HasDerivWithinAt (beckmannTerm φ ωLink e) (latencyReal (φ e) u + ωLink e u)
      (subCapacity (linkCapacity (φ e))) u :=
  hasDerivWithinAt_beckmannTermOf (C := fun i ↦ linkCapacity (φ i))
    (τ := fun i ↦ latencyReal (φ i)) contDiffOn_one_latencyReal.continuousOn hcont hu

/-- At interior sub-capacity flows `0 < u < C_e`, `beckmannTermOf τ ωLink e` has scalar
derivative `τ e u + ωLink e u`. -/
theorem hasDerivAt_beckmannTermOf {Q : V → V → Type*} {C : Link Q → ℝ≥0∞}
    {τ ωLink : Link Q → ℝ → ℝ} {e : Link Q}
    (hτ_cont : ContinuousOn (τ e) (subCapacity (C e)))
    (hcont : ContinuousOn (ωLink e) (subCapacity (C e)))
    {u : ℝ} (hu : u ∈ subCapacity (C e)) (hu_pos : 0 < u) :
    HasDerivAt (beckmannTermOf τ ωLink e) (τ e u + ωLink e u) u := by
  obtain ⟨c, hc, huc, _⟩ := exists_Icc_nhdsWithin_subCapacity hu
  obtain ⟨_, hc_lt⟩ := mem_subCapacity.mp hc
  have hnhds : subCapacity (C e) ∈ 𝓝 u :=
    Filter.mem_of_superset (Ioo_mem_nhds hu_pos huc) fun z hz ↦
      mem_subCapacity.mpr ⟨hz.1.le, (ENNReal.ofReal_le_ofReal hz.2.le).trans_lt hc_lt⟩
  exact (hasDerivWithinAt_beckmannTermOf hτ_cont hcont hu).hasDerivAt hnhds

/-- At interior sub-capacity flows `0 < u < C_e`, `beckmannTerm φ ωLink e` has scalar derivative
`latencyReal (φ e) u + ωLink e u`. -/
theorem hasDerivAt_beckmannTerm {Q : V → V → Type*} {φ ωLink : Link Q → ℝ → ℝ}
    {e : Link Q} [IsFlowDensity (φ e)]
    (hcont : ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    {u : ℝ} (hu : u ∈ subCapacity (linkCapacity (φ e))) (hu_pos : 0 < u) :
    HasDerivAt (beckmannTerm φ ωLink e) (latencyReal (φ e) u + ωLink e u) u :=
  hasDerivAt_beckmannTermOf (C := fun i ↦ linkCapacity (φ i))
    (τ := fun i ↦ latencyReal (φ i)) contDiffOn_one_latencyReal.continuousOn hcont hu hu_pos

/-- `beckmannTermOf τ ωLink e` is continuous on `subCapacity (C e)`. -/
theorem continuousOn_beckmannTermOf {Q : V → V → Type*} {C : Link Q → ℝ≥0∞}
    {τ ωLink : Link Q → ℝ → ℝ} {e : Link Q}
    (hτ_cont : ContinuousOn (τ e) (subCapacity (C e)))
    (hcont : ContinuousOn (ωLink e) (subCapacity (C e))) :
    ContinuousOn (beckmannTermOf τ ωLink e) (subCapacity (C e)) :=
  fun _ hu ↦ (hasDerivWithinAt_beckmannTermOf hτ_cont hcont hu).continuousWithinAt

/-- `beckmannTerm φ ωLink e` is continuous on `subCapacity (linkCapacity (φ e))`. -/
theorem continuousOn_beckmannTerm {Q : V → V → Type*} {φ ωLink : Link Q → ℝ → ℝ}
    {e : Link Q} [IsFlowDensity (φ e)]
    (hcont : ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e)))) :
    ContinuousOn (beckmannTerm φ ωLink e) (subCapacity (linkCapacity (φ e))) :=
  continuousOn_beckmannTermOf (C := fun i ↦ linkCapacity (φ i))
    (τ := fun i ↦ latencyReal (φ i)) contDiffOn_one_latencyReal.continuousOn hcont

/-- When `τ e` is continuous, strictly increasing, and nonnegative at `0`, and `ωLink e` is
continuous and nonnegative on `subCapacity (C e)`, `beckmannTermOf τ ωLink e` is strictly
increasing on `subCapacity (C e)`. -/
theorem strictMonoOn_beckmannTermOf {Q : V → V → Type*} {C : Link Q → ℝ≥0∞}
    {τ ωLink : Link Q → ℝ → ℝ} {e : Link Q} (hC : 0 < C e)
    (hτ_cont : ContinuousOn (τ e) (subCapacity (C e)))
    (hτ_zero : 0 ≤ τ e 0) (hτ_strict : StrictMonoOn (τ e) (subCapacity (C e)))
    (hcont : ContinuousOn (ωLink e) (subCapacity (C e)))
    (hnonneg : ∀ s ∈ subCapacity (C e), 0 ≤ ωLink e s) :
    StrictMonoOn (beckmannTermOf τ ωLink e) (subCapacity (C e)) := by
  refine strictMonoOn_of_deriv_pos (subCapacity_convex _)
    (continuousOn_beckmannTermOf hτ_cont hcont) ?_
  intro u hu_int
  have hu : u ∈ subCapacity (C e) := interior_subset hu_int
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu_int)
  have hu_pos : 0 < u := by
    have hmem : u - ε / 2 ∈ subCapacity (C e) :=
      hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        ring_nf
        rw [abs_of_neg (by linarith)]
        linarith)
    linarith [(mem_subCapacity.mp hmem).1]
  rw [(hasDerivAt_beckmannTermOf hτ_cont hcont hu hu_pos).deriv]
  have hτ_pos : 0 < τ e u :=
    hτ_zero.trans_lt (hτ_strict (zero_mem_subCapacity hC) hu hu_pos)
  exact add_pos_of_pos_of_nonneg hτ_pos (hnonneg u hu)

/-- When `ωLink e` is continuous and nonnegative on `subCapacity (linkCapacity (φ e))`,
`beckmannTerm φ ωLink e` is strictly increasing on `subCapacity (linkCapacity (φ e))`. -/
theorem strictMonoOn_beckmannTerm {Q : V → V → Type*} {φ ωLink : Link Q → ℝ → ℝ}
    {e : Link Q} [IsFlowDensity (φ e)]
    (hcont : ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hnonneg : ∀ s ∈ subCapacity (linkCapacity (φ e)), 0 ≤ ωLink e s) :
    StrictMonoOn (beckmannTerm φ ωLink e) (subCapacity (linkCapacity (φ e))) :=
  strictMonoOn_beckmannTermOf (C := fun i ↦ linkCapacity (φ i)) (τ := fun i ↦ latencyReal (φ i))
    linkCapacity_pos contDiffOn_one_latencyReal.continuousOn latencyReal_zero_pos.le
    strictMonoOn_latencyReal hcont hnonneg

/-- `beckmannTermOf τ ωLink e` is strictly convex on `subCapacity (C e)` whenever `τ e` and
`ωLink e` are continuous and the perceived link cost `τ e + ωLink e` is strictly increasing. -/
theorem strictConvexOn_beckmannTermOf {Q : V → V → Type*} {C : Link Q → ℝ≥0∞}
    {τ ωLink : Link Q → ℝ → ℝ} {e : Link Q}
    (hτ_cont : ContinuousOn (τ e) (subCapacity (C e)))
    (hcont : ContinuousOn (ωLink e) (subCapacity (C e)))
    (hstrict : StrictMonoOn (fun s ↦ τ e s + ωLink e s) (subCapacity (C e))) :
    StrictConvexOn ℝ (subCapacity (C e)) (beckmannTermOf τ ωLink e) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (subCapacity_convex _)
    (continuousOn_beckmannTermOf hτ_cont hcont) ?_
  have hderiv_eq : ∀ u ∈ interior (subCapacity (C e)),
      deriv (beckmannTermOf τ ωLink e) u = τ e u + ωLink e u := by
    intro u hu_int
    have hu : u ∈ subCapacity (C e) := interior_subset hu_int
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu_int)
    have hu_pos : 0 < u := by
      have hmem : u - ε / 2 ∈ subCapacity (C e) := hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        ring_nf
        rw [abs_of_neg (by linarith)]
        linarith)
      linarith [(mem_subCapacity.mp hmem).1]
    exact (hasDerivAt_beckmannTermOf hτ_cont hcont hu hu_pos).deriv
  intro u₁ hu₁ u₂ hu₂ hu12
  rw [hderiv_eq u₁ hu₁, hderiv_eq u₂ hu₂]
  exact hstrict (interior_subset hu₁) (interior_subset hu₂) hu12

/-- `beckmannTerm φ ωLink e` is strictly convex on `subCapacity (linkCapacity (φ e))` whenever
the perceived link cost `latencyReal (φ e) + ωLink e` is continuous and strictly increasing. -/
theorem strictConvexOn_beckmannTerm {Q : V → V → Type*} {φ ωLink : Link Q → ℝ → ℝ}
    {e : Link Q} [IsFlowDensity (φ e)]
    (hcont : ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hstrict : StrictMonoOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e)))) :
    StrictConvexOn ℝ (subCapacity (linkCapacity (φ e))) (beckmannTerm φ ωLink e) :=
  strictConvexOn_beckmannTermOf (C := fun i ↦ linkCapacity (φ i)) (τ := fun i ↦ latencyReal (φ i))
    contDiffOn_one_latencyReal.continuousOn hcont hstrict

/-- `beckmannPotentialOf τ ωLink` is strictly convex on `feasibleFlows C` whenever each link's
latency and toll are continuous and each link's perceived cost is strictly increasing. -/
theorem strictConvexOn_beckmannPotentialOf [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] {C : Link Q → ℝ≥0∞} {τ ωLink : Link Q → ℝ → ℝ}
    (hτ_cont : ∀ e, ContinuousOn (τ e) (subCapacity (C e)))
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (C e)))
    (hstrict : ∀ e, StrictMonoOn (fun s ↦ τ e s + ωLink e s) (subCapacity (C e))) :
    StrictConvexOn ℝ (feasibleFlows C) (beckmannPotentialOf τ ωLink) :=
  strictConvexOn_sum_feasibleFlows fun e ↦
    strictConvexOn_beckmannTermOf (hτ_cont e) (hcont e) (hstrict e)

/-- `beckmannPotential φ ωLink` is strictly convex on `feasibleFlows (netCap φ)` whenever each
link's perceived cost is continuous and strictly increasing. -/
theorem strictConvexOn_beckmannPotential [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)]
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hstrict : ∀ e, StrictMonoOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e)))) :
    StrictConvexOn ℝ (feasibleFlows (netCap φ)) (beckmannPotential φ ωLink) :=
  strictConvexOn_beckmannPotentialOf (C := netCap φ) (τ := fun i ↦ latencyReal (φ i))
    (fun _ ↦ by simpa only [netCap_apply] using contDiffOn_one_latencyReal.continuousOn)
    (fun e ↦ by simpa only [netCap_apply] using hcont e)
    (fun e ↦ by simpa only [netCap_apply] using hstrict e)

/-- `pathPotential Q φ ωLink o d` is convex on `feasiblePathPrefs Q (netCap φ) o d lam`. -/
theorem convexOn_pathPotential [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)]
    (o d : V) (lam : ℝ)
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hstrict : ∀ e, StrictMonoOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e)))) :
    ConvexOn ℝ (feasiblePathPrefs Q (netCap φ) o d lam) (pathPotential Q φ ωLink o d) := by
  refine ⟨convex_feasiblePathPrefs Q (netCap φ) o d lam, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  simp only [pathPotential_apply, map_add, map_smul]
  exact (strictConvexOn_beckmannPotential hcont hstrict).convexOn.2
    ((mem_feasiblePathPrefs_iff Q (netCap φ) o d lam z₁).mp hz₁).2
    ((mem_feasiblePathPrefs_iff Q (netCap φ) o d lam z₂).mp hz₂).2 ha hb hab

/-- `pathPotential Q φ ωLink o d` is continuous on `feasiblePathPrefs Q (netCap φ) o d lam`. -/
theorem continuousOn_pathPotential [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)]
    (o d : V) (lam : ℝ)
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e)))) :
    ContinuousOn (pathPotential Q φ ωLink o d) (feasiblePathPrefs Q (netCap φ) o d lam) := by
  refine continuousOn_finsetSum Finset.univ fun e _ ↦ ?_
  exact (continuousOn_beckmannTerm (hcont e)).comp
    ((EuclideanSpace.proj e).continuous.comp (eqFlow Q o d).continuous).continuousOn
    fun z hz ↦ (mem_feasibleFlows_netCap_iff φ _).mp
      ((mem_feasiblePathPrefs_iff Q (netCap φ) o d lam z).mp hz).2 e

/-- Every link carries strictly positive equilibrium flow at any `z ∈ openPathPrefs` in a traffic
network. -/
theorem eqFlow_pos_of_mem_openPathPrefs [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] {C : Link Q → ℝ≥0∞} {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ openPathPrefs Q C o d lam) (e : Link Q) :
    0 < eqFlow Q o d z e := by
  classical
  have hz_pos := ((mem_openPathPrefs_iff Q C o d lam z).mp hz).2
  obtain ⟨γ₀, hγ₀⟩ := IsTrafficNetwork.everyLinkOnPath (Q := Q) (o := o) (d := d) e
  rw [eqFlow_apply_eq_sum_filter]
  exact (hz_pos γ₀).trans_le (Finset.single_le_sum (fun γ _ ↦ (hz_pos γ).le)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ γ₀, hγ₀⟩))

/-- Fréchet derivative of `pathPotential` at any `z ∈ openPathPrefs Q (netCap φ) o d lam`. -/
theorem hasFDerivAt_pathPotential [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)]
    {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ openPathPrefs Q (netCap φ) o d lam) :
    HasFDerivAt (pathPotential Q φ ωLink o d)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))
        (pathCost Q o d
          (latencyVec φ (eqFlow Q o d z) + decentralizedPolicy ωLink (eqFlow Q o d z)))) z := by
  have hz_F : eqFlow Q o d z ∈ feasibleFlows (netCap φ) :=
    ((mem_feasiblePathPrefs_iff Q (netCap φ) o d lam z).mp
      ((mem_openPathPrefs_iff Q (netCap φ) o d lam z).mp hz).1).2
  let L := fun e : Link Q ↦ (EuclideanSpace.proj e).comp (eqFlow Q o d)
  have hterm : ∀ e : Link Q, HasFDerivAt
      (fun z' ↦ beckmannTerm φ ωLink e (eqFlow Q o d z' e))
      ((latencyReal (φ e) (eqFlow Q o d z e) + ωLink e (eqFlow Q o d z e)) • L e) z := by
    intro e
    have hy_mem : eqFlow Q o d z e ∈ subCapacity (linkCapacity (φ e)) :=
      (mem_feasibleFlows_netCap_iff φ _).mp hz_F e
    have hy_pos : 0 < eqFlow Q o d z e := eqFlow_pos_of_mem_openPathPrefs hz e
    have hd := (hasDerivAt_beckmannTerm (hcont e) hy_mem hy_pos).hasFDerivAt.comp z
      (L e).hasFDerivAt
    refine hd.congr_fderiv ?_
    ext v
    simp [L, mul_comm]
  have hsum := HasFDerivAt.fun_sum fun e (_ : e ∈ Finset.univ) ↦ hterm e
  have heq_fn : (fun z' ↦ ∑ e : Link Q, beckmannTerm φ ωLink e (eqFlow Q o d z' e)) =
      pathPotential Q φ ωLink o d := by
    ext z'
    simp [pathPotential_apply, beckmannPotential_apply]
  rw [heq_fn] at hsum
  refine hsum.congr_fderiv ?_
  ext v
  simp only [sum_apply, smul_apply, L, ContinuousLinearMap.comp_apply,
    EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  rw [inner_pathCost_left]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
    latencyVec_apply, decentralizedPolicy_apply]
  exact Finset.sum_congr rfl fun e _ ↦ mul_comm _ _

/-- Euclidean gradient of `pathPotential` at any `z ∈ openPathPrefs Q (netCap φ) o d lam`. -/
theorem hasGradientAt_pathPotential [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)]
    {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ openPathPrefs Q (netCap φ) o d lam) :
    HasGradientAt (pathPotential Q φ ωLink o d)
      (pathCost Q o d
        (latencyVec φ (eqFlow Q o d z) + decentralizedPolicy ωLink (eqFlow Q o d z))) z :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_pathPotential hcont hz)

/-- Evaluation of `gradient (pathPotential Q φ ωLink o d) z` on `openPathPrefs`. -/
theorem gradient_pathPotential [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)]
    {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ openPathPrefs Q (netCap φ) o d lam) :
    gradient (pathPotential Q φ ωLink o d) z =
      pathCost Q o d
        (latencyVec φ (eqFlow Q o d z) + decentralizedPolicy ωLink (eqFlow Q o d z)) :=
  (hasGradientAt_pathPotential hcont hz).gradient

/-- Projected gradient identity `∇̃ Θ(z) = Φ A' (τ(y^z) + ω(y^z))` on `openPathPrefs`. -/
theorem simplexProj_gradient_pathPotential [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {φ ωLink : Link Q → ℝ → ℝ}
    [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ openPathPrefs Q (netCap φ) o d lam) :
    simplexProj (TauCeti.SimplePath Q o d) (gradient (pathPotential Q φ ωLink o d) z) =
      simplexProj (TauCeti.SimplePath Q o d)
        (pathCost Q o d
          (latencyVec φ (eqFlow Q o d z) + decentralizedPolicy ωLink (eqFlow Q o d z))) := by
  rw [gradient_pathPotential hcont hz]

/-- Chain rule for `pathPotential` along a differentiable trajectory in `openPathPrefs`. -/
theorem hasDerivAt_comp_pathPotential [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)]
    {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    {ζ : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    {ζ' : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} {t : ℝ}
    (hζ : ζ t ∈ openPathPrefs Q (netCap φ) o d lam) (hderiv : HasDerivAt ζ ζ' t) :
    HasDerivAt (fun s ↦ pathPotential Q φ ωLink o d (ζ s))
      ⟪pathCost Q o d (latencyVec φ (eqFlow Q o d (ζ t)) +
        decentralizedPolicy ωLink (eqFlow Q o d (ζ t))), ζ'⟫ t := by
  have hcomp := ((hasFDerivAt_pathPotential hcont hζ).comp t hderiv.hasFDerivAt).hasDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    InnerProductSpace.toDual_apply_apply] using hcomp

end BeckmannPotential

/-! ### 2. Variational Characterization, Existence, and Uniqueness of Wardrop Equilibria -/

section WardropExistence

variable {V : Type*}

/-- Subgradient bounds `(b - a) * g a ≤ D b - D a ≤ (b - a) * g b` for monotone continuous `g`. -/
private theorem beckmannTermOf_sub_bounds {Q : V → V → Type*} {C : Link Q → ℝ≥0∞}
    {τ ωLink : Link Q → ℝ → ℝ} {e : Link Q}
    (hτ_cont : ContinuousOn (τ e) (subCapacity (C e)))
    (hcont : ContinuousOn (ωLink e) (subCapacity (C e)))
    (hmono : MonotoneOn (fun s ↦ τ e s + ωLink e s) (subCapacity (C e)))
    {a b : ℝ} (ha : a ∈ subCapacity (C e)) (hb : b ∈ subCapacity (C e)) :
    (τ e a + ωLink e a) * (b - a) ≤
        beckmannTermOf τ ωLink e b - beckmannTermOf τ ωLink e a ∧
      beckmannTermOf τ ωLink e b - beckmannTermOf τ ωLink e a ≤
        (τ e b + ωLink e b) * (b - a) := by
  obtain ⟨ha0, ha_lt⟩ := mem_subCapacity.mp ha
  let g := fun s ↦ τ e s + ωLink e s
  have hg_cont : ContinuousOn g (subCapacity (C e)) := hτ_cont.add hcont
  have hsub_uIcc : Set.uIcc a b ⊆ subCapacity (C e) := by
    rw [← segment_eq_uIcc a b]
    exact (subCapacity_convex _).segment_subset ha hb
  have hint0a : IntervalIntegrable g volume 0 a :=
    (hg_cont.mono fun s hs ↦ by
      rw [Set.uIcc_of_le ha0] at hs
      exact mem_subCapacity.mpr ⟨hs.1, (ENNReal.ofReal_le_ofReal hs.2).trans_lt ha_lt⟩
    ).intervalIntegrable
  have hintab : IntervalIntegrable g volume a b :=
    (hg_cont.mono hsub_uIcc).intervalIntegrable
  have hdiff : beckmannTermOf τ ωLink e b - beckmannTermOf τ ωLink e a = ∫ s in a..b, g s := by
    rw [beckmannTermOf_apply, beckmannTermOf_apply,
      ← intervalIntegral.integral_add_adjacent_intervals hint0a hintab, add_sub_cancel_left]
  rw [hdiff]
  rcases le_total a b with hab | hba
  · constructor
    · calc g a * (b - a) = ∫ _ in a..b, g a := by simp [mul_comm]
        _ ≤ ∫ s in a..b, g s := intervalIntegral.integral_mono_on hab intervalIntegrable_const
            hintab fun s hs ↦ hmono ha (hsub_uIcc (Set.uIcc_of_le hab ▸ hs)) hs.1
    · calc ∫ s in a..b, g s ≤ ∫ _ in a..b, g b := intervalIntegral.integral_mono_on hab hintab
            intervalIntegrable_const fun s hs ↦
              hmono (hsub_uIcc (Set.uIcc_of_le hab ▸ hs)) hb hs.2
        _ = g b * (b - a) := by simp [mul_comm]
  · have hintba : IntervalIntegrable g volume b a := hintab.symm
    rw [intervalIntegral.integral_symm b a]
    have hlow : ∫ s in b..a, g b ≤ ∫ s in b..a, g s :=
      intervalIntegral.integral_mono_on hba intervalIntegrable_const hintba fun s hs ↦
        hmono hb (hsub_uIcc (Set.uIcc_of_ge hba ▸ hs)) hs.1
    have hupp : ∫ s in b..a, g s ≤ ∫ s in b..a, g a :=
      intervalIntegral.integral_mono_on hba hintba intervalIntegrable_const fun s hs ↦
        hmono (hsub_uIcc (Set.uIcc_of_ge hba ▸ hs)) ha hs.2
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hlow hupp
    constructor <;> linarith

/-- **Proposition 1 (label: `prop:Wardrop`, label: `wardopcomeminimo`, general latency form)**:
Beckmann variational characterization for arbitrary link capacities `C` and latencies `τ`. For
`0 ≤ lam`, a link flow `y` is a generalized Wardrop equilibrium under `decentralizedPolicy ωLink`
if and only if `y` is a capacity-feasible `o`–`d` equilibrium flow minimizing
`beckmannPotentialOf τ ωLink` over all capacity-feasible `o`–`d` equilibrium flows of throughput
`lam`. -/
theorem isGenWardropEqOf_iff_isMinOn_beckmannPotentialOf [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    {C : Link Q → ℝ≥0∞} {τ ωLink : Link Q → ℝ → ℝ} {o d : V} {lam : ℝ} (hlam : 0 ≤ lam)
    (hC : ∀ e, 0 < C e)
    (hτ_cont : ∀ e, ContinuousOn (τ e) (subCapacity (C e)))
    (hτ_zero : ∀ e, 0 ≤ τ e 0)
    (hτ_strict : ∀ e, StrictMonoOn (τ e) (subCapacity (C e)))
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (C e)))
    (hnonneg : ∀ e, ∀ s ∈ subCapacity (C e), 0 ≤ ωLink e s)
    (hmono : ∀ e, MonotoneOn (fun s ↦ τ e s + ωLink e s) (subCapacity (C e)))
    (y : EuclideanSpace ℝ (Link Q)) :
    IsGenWardropEqOf C τ (decentralizedPolicy ωLink) o d lam y ↔
      y ∈ feasibleFlows C ∧ IsEqFlow Q o d lam y ∧
        IsMinOn (beckmannPotentialOf τ ωLink)
          {y' ∈ feasibleFlows C | IsEqFlow Q o d lam y'} y := by
  constructor
  · intro hward
    obtain ⟨z, hz, rfl, hvi⟩ := (isGenWardropEqOf_iff_vi_feasible C τ _ o d lam y).mp hward
    obtain ⟨hzS, hzF⟩ := (mem_feasiblePathPrefs_iff Q C o d lam z).mp hz
    refine ⟨hzF, isEqFlow_eqFlow hzS, fun y' hy' ↦ ?_⟩
    change beckmannPotentialOf τ ωLink (eqFlow Q o d z) ≤ beckmannPotentialOf τ ωLink y'
    obtain ⟨z', _, _, _, hle, _, _, hz'_F⟩ :=
      exists_pathFlow_and_circulation_of_isEqFlow hlam hy'.2
    have hz'_feas : z' ∈ feasiblePathPrefs Q C o d lam := hz'_F C hy'.1
    have hzf'_F : eqFlow Q o d z' ∈ feasibleFlows C :=
      ((mem_feasiblePathPrefs_iff Q C o d lam z').mp hz'_feas).2
    have hvi_z' := hvi z' hz'_feas
    rw [inner_pathCost_left, inner_pathCost_left] at hvi_z'
    have hdiff_nn : 0 ≤ ∑ e : Link Q,
        (τ e (eqFlow Q o d z e) + ωLink e (eqFlow Q o d z e)) *
          (eqFlow Q o d z' e - eqFlow Q o d z e) := by
      have hsub := sub_nonneg.mpr hvi_z'
      rw [← inner_sub_right] at hsub
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
        PiLp.sub_apply, latencyVecOf_apply, decentralizedPolicy_apply, mul_comm] using hsub
    have hstep1 : beckmannPotentialOf τ ωLink (eqFlow Q o d z) ≤
        beckmannPotentialOf τ ωLink (eqFlow Q o d z') := by
      have hsum_sub : ∑ e, (τ e (eqFlow Q o d z e) + ωLink e (eqFlow Q o d z e)) *
          (eqFlow Q o d z' e - eqFlow Q o d z e) ≤
          beckmannPotentialOf τ ωLink (eqFlow Q o d z') -
            beckmannPotentialOf τ ωLink (eqFlow Q o d z) := by
        rw [beckmannPotentialOf_apply, beckmannPotentialOf_apply, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun e _ ↦
          (beckmannTermOf_sub_bounds (hτ_cont e) (hcont e) (hmono e)
            ((mem_feasibleFlows_iff_subCapacity C _).mp hzF e)
            ((mem_feasibleFlows_iff_subCapacity C _).mp hzf'_F e)).1
      linarith
    have hstep2 :
        beckmannPotentialOf τ ωLink (eqFlow Q o d z') ≤ beckmannPotentialOf τ ωLink y' :=
      Finset.sum_le_sum fun e _ ↦
        (strictMonoOn_beckmannTermOf (hC e) (hτ_cont e) (hτ_zero e) (hτ_strict e)
          (hcont e) (hnonneg e)).monotoneOn
          ((mem_feasibleFlows_iff_subCapacity C _).mp hzf'_F e)
          ((mem_feasibleFlows_iff_subCapacity C _).mp hy'.1 e) (hle e)
    exact hstep1.trans hstep2
  · rintro ⟨hyF, hyEq, hyMin⟩
    obtain ⟨z, _, hz_S, _, hle, _, _, hz_F⟩ :=
      exists_pathFlow_and_circulation_of_isEqFlow hlam hyEq
    have hz_feas : z ∈ feasiblePathPrefs Q C o d lam := hz_F C hyF
    have hzf_F : eqFlow Q o d z ∈ feasibleFlows C :=
      ((mem_feasiblePathPrefs_iff Q C o d lam z).mp hz_feas).2
    have hy_eq_z : y = eqFlow Q o d z := by
      ext e
      by_contra hne
      have hlt_e : eqFlow Q o d z e < y e := (hle e).lt_of_ne (Ne.symm hne)
      have hmin_le :
          beckmannPotentialOf τ ωLink y ≤ beckmannPotentialOf τ ωLink (eqFlow Q o d z) :=
        hyMin ⟨hzf_F, isEqFlow_eqFlow hz_S⟩
      have hsum_lt :
          beckmannPotentialOf τ ωLink (eqFlow Q o d z) < beckmannPotentialOf τ ωLink y :=
        Finset.sum_lt_sum (fun e' _ ↦
          (strictMonoOn_beckmannTermOf (hC e') (hτ_cont e') (hτ_zero e') (hτ_strict e')
            (hcont e') (hnonneg e')).monotoneOn
            ((mem_feasibleFlows_iff_subCapacity C _).mp hzf_F e')
            ((mem_feasibleFlows_iff_subCapacity C _).mp hyF e') (hle e'))
          ⟨e, Finset.mem_univ e,
            strictMonoOn_beckmannTermOf (hC e) (hτ_cont e) (hτ_zero e) (hτ_strict e)
              (hcont e) (hnonneg e)
              ((mem_feasibleFlows_iff_subCapacity C _).mp hzf_F e)
              ((mem_feasibleFlows_iff_subCapacity C _).mp hyF e) hlt_e⟩
      exact hsum_lt.not_ge hmin_le
    rw [isGenWardropEqOf_iff_vi_feasible]
    refine ⟨z, hz_feas, hy_eq_z, fun z' hz' ↦ ?_⟩
    subst hy_eq_z
    have hz'_F : eqFlow Q o d z' ∈ feasibleFlows C :=
      ((mem_feasiblePathPrefs_iff Q C o d lam z').mp hz').2
    let y₀ := eqFlow Q o d z
    let y₁ := eqFlow Q o d z'
    have hpos_t : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        0 ≤ ∑ e : Link Q,
          (τ e ((1 - t) * y₀ e + t * y₁ e) + ωLink e ((1 - t) * y₀ e + t * y₁ e)) *
            (y₁ e - y₀ e) := by
      intro t ht
      have hzt : (1 - t) • z + t • z' ∈ feasiblePathPrefs Q C o d lam :=
        convex_feasiblePathPrefs Q C o d lam hz_feas hz'
          (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
      obtain ⟨hzt_S, hzt_F⟩ :=
        (mem_feasiblePathPrefs_iff Q C o d lam ((1 - t) • z + t • z')).mp hzt
      have hmin_t : 0 ≤ beckmannPotentialOf τ ωLink (eqFlow Q o d ((1 - t) • z + t • z')) -
          beckmannPotentialOf τ ωLink y₀ :=
        sub_nonneg.mpr (hyMin ⟨hzt_F, isEqFlow_eqFlow hzt_S⟩)
      have hyt_apply : ∀ e, eqFlow Q o d ((1 - t) • z + t • z') e =
          (1 - t) * y₀ e + t * y₁ e := fun e ↦ by
        simp [y₀, y₁, map_add, map_smul]
      have hupp : beckmannPotentialOf τ ωLink (eqFlow Q o d ((1 - t) • z + t • z')) -
          beckmannPotentialOf τ ωLink y₀ ≤
          t * ∑ e : Link Q,
            (τ e ((1 - t) * y₀ e + t * y₁ e) + ωLink e ((1 - t) * y₀ e + t * y₁ e)) *
              (y₁ e - y₀ e) := by
        rw [beckmannPotentialOf_apply, beckmannPotentialOf_apply, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ ↦ ?_
        have hmem_t : (1 - t) * y₀ e + t * y₁ e ∈ subCapacity (C e) := by
          rw [← hyt_apply e]; exact (mem_feasibleFlows_iff_subCapacity C _).mp hzt_F e
        have hbnd := (beckmannTermOf_sub_bounds (hτ_cont e) (hcont e) (hmono e)
          ((mem_feasibleFlows_iff_subCapacity C _).mp hzf_F e) hmem_t).2
        rw [hyt_apply e]
        have hlin : (1 - t) * y₀ e + t * y₁ e - y₀ e = t * (y₁ e - y₀ e) := by ring
        rw [hlin] at hbnd
        linarith
      exact nonneg_of_mul_nonneg_right (hmin_t.trans hupp) ht.1
    have htend : Tendsto (fun t : ℝ ↦ ∑ e : Link Q,
        (τ e ((1 - t) * y₀ e + t * y₁ e) + ωLink e ((1 - t) * y₀ e + t * y₁ e)) *
          (y₁ e - y₀ e))
        (𝓝[>] 0)
        (𝓝 (∑ e : Link Q, (τ e (y₀ e) + ωLink e (y₀ e)) * (y₁ e - y₀ e))) := by
      refine tendsto_finsetSum Finset.univ fun e _ ↦ ?_
      have hg_cont : ContinuousOn (fun s ↦ τ e s + ωLink e s) (subCapacity (C e)) :=
        (hτ_cont e).add (hcont e)
      have hseg_cont : Continuous (fun t : ℝ ↦ (1 - t) * y₀ e + t * y₁ e) := by fun_prop
      have hseg_zero : (1 - (0 : ℝ)) * y₀ e + (0 : ℝ) * y₁ e = y₀ e := by ring
      have ht0 : Tendsto (fun t : ℝ ↦ (1 - t) * y₀ e + t * y₁ e) (𝓝[>] 0)
          (𝓝 ((1 - (0 : ℝ)) * y₀ e + (0 : ℝ) * y₁ e)) :=
        hseg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [hseg_zero] at ht0
      have hmaps : Tendsto (fun t : ℝ ↦ (1 - t) * y₀ e + t * y₁ e) (𝓝[>] 0)
          (𝓝[subCapacity (C e)] (y₀ e)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨ht0, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        exact subCapacity_convex _ ((mem_feasibleFlows_iff_subCapacity C _).mp hzf_F e)
          ((mem_feasibleFlows_iff_subCapacity C _).mp hz'_F e)
          (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
      exact ((hg_cont (y₀ e) ((mem_feasibleFlows_iff_subCapacity C _).mp hzf_F e)).tendsto.comp
        hmaps).mul_const _
    have hlim_nn : 0 ≤ ∑ e : Link Q,
        (τ e (y₀ e) + ωLink e (y₀ e)) * (y₁ e - y₀ e) :=
      ge_of_tendsto htend (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hpos_t)
    rw [inner_pathCost_left, inner_pathCost_left]
    have hgoal : 0 ≤ ⟪latencyVecOf τ y₀ + decentralizedPolicy ωLink y₀, y₁ - y₀⟫ := by
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
        PiLp.sub_apply, latencyVecOf_apply, decentralizedPolicy_apply, mul_comm] using hlim_nn
    rwa [inner_sub_right, sub_nonneg] at hgoal

/-- **Proposition 1 (label: `prop:Wardrop`, label: `wardopcomeminimo`)**: **Beckmann
variational characterization**: for `0 ≤ lam`, a link flow `y` is a generalized Wardrop equilibrium
under `decentralizedPolicy ωLink` if and only if `y` is a capacity-feasible `o`–`d` equilibrium
flow minimizing `beckmannPotential φ ωLink` over all capacity-feasible `o`–`d` equilibrium flows
of throughput `lam`. -/
theorem isGenWardropEq_iff_isMinOn_beckmannPotential [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)] {o d : V} {lam : ℝ} (hlam : 0 ≤ lam)
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hnonneg : ∀ e, ∀ s ∈ subCapacity (linkCapacity (φ e)), 0 ≤ ωLink e s)
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (y : EuclideanSpace ℝ (Link Q)) :
    IsGenWardropEq φ (decentralizedPolicy ωLink) o d lam y ↔
      y ∈ feasibleFlows (netCap φ) ∧ IsEqFlow Q o d lam y ∧
        IsMinOn (beckmannPotential φ ωLink)
          {y' ∈ feasibleFlows (netCap φ) | IsEqFlow Q o d lam y'} y := by
  rw [isGenWardropEq_iff_isGenWardropEqOf]
  exact isGenWardropEqOf_iff_isMinOn_beckmannPotentialOf
    (C := netCap φ) (τ := fun e ↦ latencyReal (φ e)) hlam (netCap_pos φ)
    (fun _ ↦ by simpa only [netCap_apply] using contDiffOn_one_latencyReal.continuousOn)
    (fun _ ↦ latencyReal_zero_pos.le)
    (fun _ ↦ by simpa only [netCap_apply] using strictMonoOn_latencyReal)
    (fun e ↦ by simpa only [netCap_apply] using hcont e)
    (fun e s hs ↦ hnonneg e s (by simpa only [netCap_apply] using hs))
    (fun e ↦ by simpa only [netCap_apply] using hmono e) y

/-- Lower semicontinuous extended Beckmann primitive on `ℝ` taking values in `ℝ≥0∞`. -/
private noncomputable def extBeckmannOf {Q : V → V → Type*} (C : Link Q → ℝ≥0∞)
    (τ ωLink : Link Q → ℝ → ℝ) (e : Link Q) (u : ℝ) : ℝ≥0∞ :=
  ⨆ v : subCapacity (C e),
    Set.indicator (Set.Ioi v.1) (fun _ ↦ ENNReal.ofReal (beckmannTermOf τ ωLink e v.1)) u

private theorem lowerSemicontinuous_extBeckmannOf {Q : V → V → Type*} (C : Link Q → ℝ≥0∞)
    (τ ωLink : Link Q → ℝ → ℝ) (e : Link Q) :
    LowerSemicontinuous (extBeckmannOf C τ ωLink e) :=
  lowerSemicontinuous_iSup fun _ ↦ isOpen_Ioi.lowerSemicontinuous_indicator bot_le

private theorem extBeckmannOf_eq_ofReal {Q : V → V → Type*} {C : Link Q → ℝ≥0∞}
    {τ ωLink : Link Q → ℝ → ℝ} {e : Link Q} (hC : 0 < C e)
    (hτ_cont : ContinuousOn (τ e) (subCapacity (C e)))
    (hτ_zero : 0 ≤ τ e 0) (hτ_strict : StrictMonoOn (τ e) (subCapacity (C e)))
    (hcont : ContinuousOn (ωLink e) (subCapacity (C e)))
    (hnonneg : ∀ s ∈ subCapacity (C e), 0 ≤ ωLink e s)
    {u : ℝ} (hu : u ∈ subCapacity (C e)) :
    extBeckmannOf C τ ωLink e u = ENNReal.ofReal (beckmannTermOf τ ωLink e u) := by
  obtain ⟨hu0, hu_lt⟩ := mem_subCapacity.mp hu
  have hmono_D : MonotoneOn (beckmannTermOf τ ωLink e) (subCapacity (C e)) :=
    (strictMonoOn_beckmannTermOf hC hτ_cont hτ_zero hτ_strict hcont hnonneg).monotoneOn
  apply le_antisymm
  · refine iSup_le fun v ↦ ?_
    by_cases hvu : u ∈ Set.Ioi v.1
    · rw [Set.indicator_of_mem hvu]
      exact ENNReal.ofReal_le_ofReal (hmono_D v.2 hu (Set.mem_Ioi.mp hvu).le)
    · rw [Set.indicator_of_notMem hvu]; exact bot_le
  · rcases hu0.eq_or_lt with rfl | hu_pos
    · simp
    · let seq : ℕ → ℝ := fun n ↦ (1 - ((n : ℝ) + 2)⁻¹) * u
      have hseq_lt : ∀ n : ℕ, seq n < u := fun n ↦ by
        dsimp [seq]
        have hpos : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
        nlinarith
      have hseq_nn : ∀ n : ℕ, 0 ≤ seq n := fun n ↦ by
        dsimp [seq]
        have hle : ((n : ℝ) + 2)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact mul_nonneg (sub_nonneg.mpr hle) hu_pos.le
      have hseq_mem : ∀ n : ℕ, seq n ∈ subCapacity (C e) := fun n ↦
        mem_subCapacity.mpr ⟨hseq_nn n, (ENNReal.ofReal_le_ofReal (hseq_lt n).le).trans_lt hu_lt⟩
      have hle_n : ∀ n : ℕ, ENNReal.ofReal (beckmannTermOf τ ωLink e (seq n)) ≤
          extBeckmannOf C τ ωLink e u := fun n ↦ by
        have hind : Set.indicator (Set.Ioi (seq n))
            (fun _ ↦ ENNReal.ofReal (beckmannTermOf τ ωLink e (seq n))) u =
            ENNReal.ofReal (beckmannTermOf τ ωLink e (seq n)) :=
          Set.indicator_of_mem (Set.mem_Ioi.mpr (hseq_lt n)) _
        rw [← hind]
        exact le_iSup (fun v : subCapacity (C e) ↦
          Set.indicator (Set.Ioi v.1)
            (fun _ ↦ ENNReal.ofReal (beckmannTermOf τ ωLink e v.1)) u)
          ⟨seq n, hseq_mem n⟩
      have hseq_tend : Tendsto seq atTop (𝓝[subCapacity (C e)] u) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall hseq_mem⟩
        have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        simpa [seq] using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const u)
      have hval_tend : Tendsto (fun n ↦ ENNReal.ofReal (beckmannTermOf τ ωLink e (seq n)))
          atTop (𝓝 (ENNReal.ofReal (beckmannTermOf τ ωLink e u))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((continuousOn_beckmannTermOf hτ_cont hcont u hu).tendsto.comp hseq_tend)
      exact le_of_tendsto' hval_tend hle_n

/-- **Proposition 1 (label: `prop:Wardrop`, general latency form)**: existence and uniqueness of
generalized Wardrop equilibria for arbitrary continuous, nonnegative, strictly increasing link
latencies `τ` (diverging at finite link capacities `C e < ⊤`) and continuous nonnegative link
tolls `ωLink` whose perceived costs `τ e + ωLink e` are strictly increasing on `[0, C_e)`. -/
theorem existsUnique_genWardropEq_of_latency [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {C : Link Q → ℝ≥0∞}
    {τ ωLink : Link Q → ℝ → ℝ} {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hlam : 0 ≤ lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q C o d)
    (hC : ∀ e, 0 < C e)
    (hτ_cont : ∀ e, ContinuousOn (τ e) (subCapacity (C e)))
    (hτ_zero : ∀ e, 0 ≤ τ e 0)
    (hτ_strict : ∀ e, StrictMonoOn (τ e) (subCapacity (C e)))
    (hτ_top : ∀ e, C e < ⊤ → Tendsto (τ e) (𝓝[<] (C e).toReal) atTop)
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (C e)))
    (hnonneg : ∀ e, ∀ s ∈ subCapacity (C e), 0 ≤ ωLink e s)
    (hstrict : ∀ e, StrictMonoOn (fun s ↦ τ e s + ωLink e s) (subCapacity (C e))) :
    ∃! yW, IsGenWardropEqOf C τ (decentralizedPolicy ωLink) o d lam yW := by
  classical
  have hne : (feasiblePathPrefs Q C o d lam).Nonempty :=
    (nonempty_feasiblePathPrefs_iff_lt_minCutCapacity hlam hC).mpr hlt
  obtain ⟨z₀, hz₀⟩ := id hne
  obtain ⟨hz₀_S, hz₀_F⟩ := (mem_feasiblePathPrefs_iff Q C o d lam z₀).mp hz₀
  let K := closure (feasiblePathPrefs Q C o d lam)
  have hK_compact : IsCompact K := by
    refine IsCompact.of_isClosed_subset (isCompact_pathSimplex Q o d lam) isClosed_closure ?_
    dsimp only [K]
    rw [closure_feasiblePathPrefs_eq hne]
    exact fun _ hz ↦ hz.1
  let Θext : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) → ℝ≥0∞ :=
    fun z ↦ ∑ e : Link Q, extBeckmannOf C τ ωLink e (eqFlow Q o d z e)
  have hΘ_lsc : LowerSemicontinuous Θext :=
    lowerSemicontinuous_sum fun e _ ↦ (lowerSemicontinuous_extBeckmannOf C τ ωLink e).comp
      ((EuclideanSpace.proj e).continuous.comp (eqFlow Q o d).continuous)
  obtain ⟨zHat, hzHat_K, hzHat_min⟩ := (hΘ_lsc.lowerSemicontinuousOn K).exists_isMinOn
    ⟨z₀, subset_closure hz₀⟩ hK_compact
  have hD_nn : ∀ e, ∀ u ∈ subCapacity (C e), 0 ≤ beckmannTermOf τ ωLink e u :=
    fun e u hu ↦ by
      simpa using (strictMonoOn_beckmannTermOf (hC e) (hτ_cont e) (hτ_zero e) (hτ_strict e)
        (hcont e) (hnonneg e)).monotoneOn
        (zero_mem_subCapacity (hC e)) hu (mem_subCapacity.mp hu).1
  have hτ_nn : ∀ e, ∀ u ∈ subCapacity (C e), 0 ≤ τ e u := fun e u hu ↦
    (hτ_zero e).trans
      ((hτ_strict e).monotoneOn (zero_mem_subCapacity (hC e)) hu (mem_subCapacity.mp hu).1)
  have hΘ_eq_on_feas : ∀ z ∈ feasiblePathPrefs Q C o d lam,
      Θext z = ENNReal.ofReal (pathPotentialOf Q τ ωLink o d z) := by
    intro z hz
    have hzF := ((mem_feasiblePathPrefs_iff Q C o d lam z).mp hz).2
    simp only [Θext, pathPotentialOf_apply, beckmannPotentialOf_apply]
    rw [ENNReal.ofReal_sum_of_nonneg fun e _ ↦
      hD_nn e _ ((mem_feasibleFlows_iff_subCapacity C _).mp hzF e)]
    exact Finset.sum_congr rfl fun e _ ↦
      extBeckmannOf_eq_ofReal (hC e) (hτ_cont e) (hτ_zero e) (hτ_strict e) (hcont e) (hnonneg e)
        ((mem_feasibleFlows_iff_subCapacity C _).mp hzF e)
  have hzHat_lt_top : Θext zHat < ⊤ :=
    (hzHat_min (subset_closure hz₀)).trans_lt
      (by rw [hΘ_eq_on_feas z₀ hz₀]; exact ENNReal.ofReal_lt_top)
  have hzHat_feas : zHat ∈ feasiblePathPrefs Q C o d lam := by
    by_contra hnot_feas
    have hzHat_cl : zHat ∈ pathSimplex Q o d lam ∧
        ∀ e, ENNReal.ofReal (eqFlow Q o d zHat e) ≤ C e := by
      rwa [closure_feasiblePathPrefs_eq hne] at hzHat_K
    let yHat := eqFlow Q o d zHat
    let y₀ := eqFlow Q o d z₀
    let Sat : Finset (Link Q) :=
      Finset.univ.filter fun e ↦ yHat e ∉ subCapacity (C e)
    have hSat_ne : Sat.Nonempty := by
      by_contra hSat_emp
      rw [Finset.not_nonempty_iff_eq_empty] at hSat_emp
      apply hnot_feas
      refine (mem_feasiblePathPrefs_iff Q C o d lam zHat).mpr
        ⟨hzHat_cl.1, (mem_feasibleFlows_iff_subCapacity C yHat).mpr fun e ↦ ?_⟩
      by_contra he
      have hmem : e ∈ Sat := Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩
      rw [hSat_emp] at hmem
      exact Finset.notMem_empty e hmem
    have hSat_props : ∀ e ∈ Sat, C e < ⊤ ∧ yHat e = (C e).toReal ∧ y₀ e < yHat e := by
      intro e he
      have hnot_sub : yHat e ∉ subCapacity (C e) := (Finset.mem_filter.mp he).2
      have hnn : 0 ≤ yHat e :=
        eqFlow_nonneg ((mem_pathSimplex_iff Q o d lam zHat).mp hzHat_cl.1).1 e
      have hge : C e ≤ ENNReal.ofReal (yHat e) := by
        by_contra hlt_e
        exact hnot_sub (mem_subCapacity.mpr ⟨hnn, not_le.mp hlt_e⟩)
      have hle_cap : ENNReal.ofReal (yHat e) ≤ C e := hzHat_cl.2 e
      have heq_cap : ENNReal.ofReal (yHat e) = C e := le_antisymm hle_cap hge
      have hfin : C e < ⊤ := heq_cap ▸ ENNReal.ofReal_lt_top
      have hyHat_eq : yHat e = (C e).toReal := by
        rw [← heq_cap, ENNReal.toReal_ofReal hnn]
      have hy₀_lt : y₀ e < yHat e := by
        obtain ⟨hz₀Fe0, hz₀Felt⟩ :=
          mem_subCapacity.mp ((mem_feasibleFlows_iff_subCapacity C y₀).mp hz₀_F e)
        rw [hyHat_eq]
        exact (ENNReal.ofReal_lt_iff_lt_toReal hz₀Fe0 hfin.ne).mp hz₀Felt
      exact ⟨hfin, hyHat_eq, hy₀_lt⟩
    have hdHat_fin : ∀ e, extBeckmannOf C τ ωLink e (yHat e) ≠ ⊤ := fun e ↦
      ((Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ e)).trans_lt hzHat_lt_top).ne
    have hUnsat_bound : ∀ e ∉ Sat, ∃ B ≥ 0, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        beckmannTermOf τ ωLink e ((1 - t) * yHat e + t * y₀ e) -
          (extBeckmannOf C τ ωLink e (yHat e)).toReal ≤ B * t := by
      intro e he
      have hyHat_sub : yHat e ∈ subCapacity (C e) := by
        by_contra hnot
        exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hnot⟩)
      have hy₀_sub : y₀ e ∈ subCapacity (C e) :=
        (mem_feasibleFlows_iff_subCapacity C y₀).mp hz₀_F e
      let m := max (yHat e) (y₀ e)
      have hm_sub : m ∈ subCapacity (C e) := by
        rcases le_total (yHat e) (y₀ e) with h | h
        · simpa [m, max_eq_right h] using hy₀_sub
        · simpa [m, max_eq_left h] using hyHat_sub
      have hg_cont : ContinuousOn (fun s ↦ τ e s + ωLink e s) (Set.Icc 0 m) :=
        ((hτ_cont e).add (hcont e)).mono fun s hs ↦
          mem_subCapacity.mpr ⟨hs.1,
            (ENNReal.ofReal_le_ofReal hs.2).trans_lt (mem_subCapacity.mp hm_sub).2⟩
      obtain ⟨M₀, hM₀_bnd⟩ := (isCompact_Icc.image_of_continuousOn hg_cont).bddAbove
      let B := max M₀ 0 * |y₀ e - yHat e|
      refine ⟨B, by positivity, fun t ht ↦ ?_⟩
      have hd_eq :
          (extBeckmannOf C τ ωLink e (yHat e)).toReal = beckmannTermOf τ ωLink e (yHat e) := by
        rw [extBeckmannOf_eq_ofReal (hC e) (hτ_cont e) (hτ_zero e) (hτ_strict e)
          (hcont e) (hnonneg e) hyHat_sub, ENNReal.toReal_ofReal (hD_nn e _ hyHat_sub)]
      rw [hd_eq]
      let yt := (1 - t) * yHat e + t * y₀ e
      have hyt_sub : yt ∈ subCapacity (C e) :=
        subCapacity_convex _ hyHat_sub hy₀_sub (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
      have hyt_le_m : yt ≤ m := by
        have h1 : yHat e ≤ m := le_max_left _ _
        have h2 : y₀ e ≤ m := le_max_right _ _
        dsimp [yt]
        nlinarith [ht.1, ht.2]
      have hbnd := (beckmannTermOf_sub_bounds (hτ_cont e) (hcont e) (hstrict e).monotoneOn
        hyHat_sub hyt_sub).2
      have hg_le : τ e yt + ωLink e yt ≤ max M₀ 0 :=
        (hM₀_bnd (Set.mem_image_of_mem _ ⟨(mem_subCapacity.mp hyt_sub).1, hyt_le_m⟩)).trans
          (le_max_left M₀ 0)
      have hdiff_yt : yt - yHat e = t * (y₀ e - yHat e) := by dsimp [yt]; ring
      rw [hdiff_yt] at hbnd
      calc beckmannTermOf τ ωLink e yt - beckmannTermOf τ ωLink e (yHat e)
          ≤ (τ e yt + ωLink e yt) * (t * (y₀ e - yHat e)) := hbnd
        _ ≤ (τ e yt + ωLink e yt) * (t * |y₀ e - yHat e|) := by
            gcongr
            · exact add_nonneg (hτ_nn e yt hyt_sub) (hnonneg e yt hyt_sub)
            · exact ht.1.le
            · exact le_abs_self _
        _ ≤ max M₀ 0 * (t * |y₀ e - yHat e|) :=
            mul_le_mul_of_nonneg_right hg_le (mul_nonneg ht.1.le (abs_nonneg _))
        _ = B * t := by dsimp [B]; ring
    let B_fn : Link Q → ℝ := fun e ↦
      if he : e ∉ Sat then (hUnsat_bound e he).choose else 0
    let Btot : ℝ := ∑ e ∈ Finset.univ.filter (fun e ↦ e ∉ Sat), B_fn e
    let δ : ℝ := ∑ e ∈ Sat, (yHat e - y₀ e)
    have hδ_pos : 0 < δ := Finset.sum_pos (fun e he ↦ sub_pos.mpr (hSat_props e he).2.2) hSat_ne
    have hBtot_nn : 0 ≤ Btot := Finset.sum_nonneg fun e he ↦ by
      have he' : e ∉ Sat := (Finset.mem_filter.mp he).2
      dsimp only [B_fn]
      rw [dite_eq_left_of_eq_true (eq_true he')]
      exact (hUnsat_bound e he').choose_spec.1
    let M : ℝ := 2 * (Btot + 1) / δ
    have hM_pos : 0 < M := by positivity
    have hSat_ev : ∀ e ∈ Sat, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        beckmannTermOf τ ωLink e ((1 - t) * yHat e + t * y₀ e) -
          (extBeckmannOf C τ ωLink e (yHat e)).toReal ≤ -(M / 2 * (yHat e - y₀ e)) * t := by
      intro e he
      obtain ⟨hfin, hyHat_eq, hy₀_lt⟩ := hSat_props e he
      have htend_lat : Tendsto (fun s ↦ τ e s + ωLink e s) (𝓝[<] (yHat e)) atTop := by
        rw [hyHat_eq]
        refine Filter.tendsto_atTop_mono' _ ?_ (hτ_top e hfin)
        filter_upwards [Ioo_mem_nhdsLT (ENNReal.toReal_pos (hC e).ne' hfin.ne)] with s hs
        have hs_sub : s ∈ subCapacity (C e) := by
          rw [subCapacity_eq_Ico hfin.ne]; exact ⟨hs.1.le, hs.2⟩
        linarith [hnonneg e s hs_sub]
      have hev_s : ∀ᶠ s in 𝓝[<] (yHat e), M ≤ τ e s + ωLink e s :=
        htend_lat.eventually (eventually_ge_atTop M)
      obtain ⟨l, hl_lt, hl_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev_s
      let t₀ : ℝ := min 1 ((yHat e - max l (y₀ e)) / (yHat e - y₀ e))
      have ht₀_pos : 0 < t₀ :=
        lt_min zero_lt_one (div_pos (sub_pos.mpr (max_lt hl_lt hy₀_lt)) (sub_pos.mpr hy₀_lt))
      filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with t ht
      have ht1 : t < 1 := ht.2.trans_le (min_le_left _ _)
      let yt := (1 - t) * yHat e + t * y₀ e
      have hyt_lt : yt < yHat e := by dsimp [yt]; nlinarith [ht.1]
      have hl_lt_yt : l < yt := by
        have ht_div : t < (yHat e - max l (y₀ e)) / (yHat e - y₀ e) :=
          ht.2.trans_le (min_le_right _ _)
        rw [lt_div_iff₀ (sub_pos.mpr hy₀_lt)] at ht_div
        have hmax : max l (y₀ e) < yt := by dsimp [yt]; linarith
        exact (le_max_left l (y₀ e)).trans_lt hmax
      have hyt_nn : 0 ≤ yt := by
        have hy₀_nn : 0 ≤ y₀ e := ((mem_feasibleFlows_iff C y₀).mp hz₀_F e).1
        dsimp [yt]; nlinarith [ht.1, ht1]
      have hyt_sub : yt ∈ subCapacity (C e) := by
        rw [subCapacity_eq_Ico hfin.ne, ← hyHat_eq]
        exact ⟨hyt_nn, hyt_lt⟩
      let v := (yt + yHat e) / 2
      have hyt_v : yt < v := by dsimp [v]; linarith
      have hv_lt : v < yHat e := by dsimp [v]; linarith
      have hv_sub : v ∈ subCapacity (C e) := by
        rw [subCapacity_eq_Ico hfin.ne, ← hyHat_eq]
        exact ⟨hyt_nn.trans hyt_v.le, hv_lt⟩
      have hv_le_dHat :
          beckmannTermOf τ ωLink e v ≤ (extBeckmannOf C τ ωLink e (yHat e)).toReal := by
        have hind : Set.indicator (Set.Ioi v)
            (fun _ ↦ ENNReal.ofReal (beckmannTermOf τ ωLink e v)) (yHat e) =
            ENNReal.ofReal (beckmannTermOf τ ωLink e v) :=
          Set.indicator_of_mem (Set.mem_Ioi.mpr hv_lt) _
        have hle_enn : ENNReal.ofReal (beckmannTermOf τ ωLink e v) ≤
            extBeckmannOf C τ ωLink e (yHat e) := by
          rw [← hind]
          exact le_iSup (fun w : subCapacity (C e) ↦
            Set.indicator (Set.Ioi w.1)
              (fun _ ↦ ENNReal.ofReal (beckmannTermOf τ ωLink e w.1)) (yHat e)) ⟨v, hv_sub⟩
        exact (ENNReal.ofReal_le_iff_le_toReal (hdHat_fin e)).mp hle_enn
      have hgap :
          M * (v - yt) ≤ beckmannTermOf τ ωLink e v - beckmannTermOf τ ωLink e yt := by
        have hM_le : M ≤ τ e yt + ωLink e yt := hl_sub ⟨hl_lt_yt, hyt_lt⟩
        have hbnd := (beckmannTermOf_sub_bounds (hτ_cont e) (hcont e)
          (hstrict e).monotoneOn hyt_sub hv_sub).1
        exact (mul_le_mul_of_nonneg_right hM_le (sub_nonneg.mpr hyt_v.le)).trans hbnd
      have hv_diff : v - yt = (yHat e - y₀ e) / 2 * t := by dsimp [v, yt]; ring
      have hgap' : (M / 2 * (yHat e - y₀ e)) * t ≤
          beckmannTermOf τ ωLink e v - beckmannTermOf τ ωLink e yt := by
        calc (M / 2 * (yHat e - y₀ e)) * t = M * (v - yt) := by rw [hv_diff]; ring
          _ ≤ beckmannTermOf τ ωLink e v - beckmannTermOf τ ωLink e yt := hgap
      change beckmannTermOf τ ωLink e yt - (extBeckmannOf C τ ωLink e (yHat e)).toReal ≤ _
      linarith
    have hall_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ e ∈ Sat, beckmannTermOf τ ωLink e ((1 - t) * yHat e + t * y₀ e) -
          (extBeckmannOf C τ ωLink e (yHat e)).toReal ≤ -(M / 2 * (yHat e - y₀ e)) * t :=
      Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one)
        ((Filter.eventually_all_finset Sat).mpr hSat_ev)
    obtain ⟨t, ht_Ioo, ht_Sat⟩ := hall_ev.exists
    let zt := (1 - t) • zHat + t • z₀
    have hzt_S : zt ∈ pathSimplex Q o d lam :=
      convex_pathSimplex Q o d lam hzHat_cl.1 hz₀_S
        (sub_nonneg.mpr ht_Ioo.2.le) ht_Ioo.1.le (by ring)
    have hzt_nn : ∀ γ, 0 ≤ zt γ := ((mem_pathSimplex_iff Q o d lam zt).mp hzt_S).1
    have hzt_feas : zt ∈ feasiblePathPrefs Q C o d lam := by
      refine (mem_feasiblePathPrefs_iff Q C o d lam zt).mpr
        ⟨hzt_S, (mem_feasibleFlows_iff C (eqFlow Q o d zt)).mpr fun e ↦
          ⟨eqFlow_nonneg hzt_nn e, ?_⟩⟩
      have heq_e : eqFlow Q o d zt e = (1 - t) * yHat e + t * y₀ e := by
        simp [zt, yHat, y₀, map_add, map_smul]
      rw [heq_e]
      by_cases htop : C e = ⊤
      · rw [htop]; exact ENNReal.ofReal_lt_top
      · have hz₀Fe := (mem_feasibleFlows_iff C y₀).mp hz₀_F e
        have hle1 : yHat e ≤ (C e).toReal :=
          (ENNReal.ofReal_le_iff_le_toReal htop).mp (hzHat_cl.2 e)
        have hlt2 : y₀ e < (C e).toReal :=
          (ENNReal.ofReal_lt_iff_lt_toReal hz₀Fe.1 htop).mp hz₀Fe.2
        have hlt_comb : (1 - t) * yHat e + t * y₀ e < (C e).toReal := by
          nlinarith [ht_Ioo.1, ht_Ioo.2]
        rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (heq_e ▸ eqFlow_nonneg hzt_nn e)).mpr
          hlt_comb
    have hzt_F : eqFlow Q o d zt ∈ feasibleFlows C :=
      ((mem_feasiblePathPrefs_iff Q C o d lam zt).mp hzt_feas).2
    have hsum_diff : pathPotentialOf Q τ ωLink o d zt -
        ∑ e : Link Q, (extBeckmannOf C τ ωLink e (yHat e)).toReal ≤ -t := by
      rw [pathPotentialOf_apply, beckmannPotentialOf_apply, ← Finset.sum_sub_distrib,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ e ∈ Sat)]
      have h1 : ∑ e ∈ Finset.univ.filter (fun e ↦ e ∈ Sat),
          (beckmannTermOf τ ωLink e (eqFlow Q o d zt e) -
            (extBeckmannOf C τ ωLink e (yHat e)).toReal) ≤ -(M / 2 * δ) * t := by
        calc ∑ e ∈ Finset.univ.filter (fun e ↦ e ∈ Sat), _
            = ∑ e ∈ Sat, (beckmannTermOf τ ωLink e ((1 - t) * yHat e + t * y₀ e) -
                (extBeckmannOf C τ ωLink e (yHat e)).toReal) := by
              rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
              refine Finset.sum_congr rfl fun e _ ↦ by
                simp [zt, yHat, y₀, map_add, map_smul]
          _ ≤ ∑ e ∈ Sat, (-(M / 2 * (yHat e - y₀ e)) * t) := Finset.sum_le_sum ht_Sat
          _ = -(M / 2 * δ) * t := by
              simp only [δ, Finset.mul_sum, ← Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
      have h2 : ∑ e ∈ Finset.univ.filter (fun e ↦ e ∉ Sat),
          (beckmannTermOf τ ωLink e (eqFlow Q o d zt e) -
            (extBeckmannOf C τ ωLink e (yHat e)).toReal) ≤ Btot * t := by
        calc ∑ e ∈ Finset.univ.filter (fun e ↦ e ∉ Sat), _
            ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ e ∉ Sat), B_fn e * t :=
              Finset.sum_le_sum fun e he ↦ by
                have he' : e ∉ Sat := (Finset.mem_filter.mp he).2
                dsimp only [B_fn]
                rw [dite_eq_left_of_eq_true (eq_true he')]
                simpa [zt, yHat, y₀, map_add, map_smul] using
                  (hUnsat_bound e he').choose_spec.2 t ht_Ioo
          _ = Btot * t := (Finset.sum_mul _ _ t).symm
      have hMδ : M / 2 * δ = Btot + 1 := by
        dsimp [M]
        field_simp [hδ_pos.ne']
      rw [hMδ] at h1
      linarith
    have hlt_real : pathPotentialOf Q τ ωLink o d zt <
        ∑ e : Link Q, (extBeckmannOf C τ ωLink e (yHat e)).toReal := by linarith [ht_Ioo.1]
    have hΘ_hat_eq : Θext zHat =
        ENNReal.ofReal (∑ e : Link Q, (extBeckmannOf C τ ωLink e (yHat e)).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl fun e _ ↦ (ENNReal.ofReal_toReal (hdHat_fin e)).symm
    have hΘ_lt : Θext zt < Θext zHat := by
      rw [hΘ_eq_on_feas zt hzt_feas, hΘ_hat_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (Finset.sum_nonneg fun e _ ↦ hD_nn e _ ((mem_feasibleFlows_iff_subCapacity C _).mp
          hzt_F e))).mpr hlt_real
    exact hΘ_lt.not_ge (hzHat_min (subset_closure hzt_feas))
  obtain ⟨hzHat_S, hzHat_F⟩ := (mem_feasiblePathPrefs_iff Q C o d lam zHat).mp hzHat_feas
  let yW := eqFlow Q o d zHat
  have hyW_min : IsMinOn (beckmannPotentialOf τ ωLink)
      {y' ∈ feasibleFlows C | IsEqFlow Q o d lam y'} yW := by
    intro y' hy'
    change beckmannPotentialOf τ ωLink yW ≤ beckmannPotentialOf τ ωLink y'
    obtain ⟨z', _, _, _, hle, _, _, hz'_F⟩ :=
      exists_pathFlow_and_circulation_of_isEqFlow hlam hy'.2
    have hz'_feas : z' ∈ feasiblePathPrefs Q C o d lam := hz'_F C hy'.1
    have hzf'_F : eqFlow Q o d z' ∈ feasibleFlows C :=
      ((mem_feasiblePathPrefs_iff Q C o d lam z').mp hz'_feas).2
    have hle_enn : ENNReal.ofReal (pathPotentialOf Q τ ωLink o d zHat) ≤
        ENNReal.ofReal (pathPotentialOf Q τ ωLink o d z') := by
      rw [← hΘ_eq_on_feas zHat hzHat_feas, ← hΘ_eq_on_feas z' hz'_feas]
      exact hzHat_min (subset_closure hz'_feas)
    have hle_z' :
        beckmannPotentialOf τ ωLink yW ≤ beckmannPotentialOf τ ωLink (eqFlow Q o d z') :=
      (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun e _ ↦
        hD_nn e _ ((mem_feasibleFlows_iff_subCapacity C _).mp hzf'_F e))).mp hle_enn
    exact hle_z'.trans (Finset.sum_le_sum fun e _ ↦
      (strictMonoOn_beckmannTermOf (hC e) (hτ_cont e) (hτ_zero e) (hτ_strict e)
        (hcont e) (hnonneg e)).monotoneOn
        ((mem_feasibleFlows_iff_subCapacity C _).mp hzf'_F e)
        ((mem_feasibleFlows_iff_subCapacity C _).mp hy'.1 e) (hle e))
  have hyW_ward : IsGenWardropEqOf C τ (decentralizedPolicy ωLink) o d lam yW :=
    (isGenWardropEqOf_iff_isMinOn_beckmannPotentialOf hlam hC hτ_cont hτ_zero hτ_strict
      hcont hnonneg (fun e ↦ (hstrict e).monotoneOn) yW).mpr
      ⟨hzHat_F, isEqFlow_eqFlow hzHat_S, hyW_min⟩
  refine ⟨yW, hyW_ward, fun y' hy' ↦ ?_⟩
  have hy'_min := (isGenWardropEqOf_iff_isMinOn_beckmannPotentialOf hlam hC hτ_cont hτ_zero
    hτ_strict hcont hnonneg (fun e ↦ (hstrict e).monotoneOn) y').mp hy'
  exact ((strictConvexOn_beckmannPotentialOf hτ_cont hcont hstrict).subset
    (Set.sep_subset (feasibleFlows C) (IsEqFlow Q o d lam))
    (convex_feasibleFlows_inter_isEqFlow C o d lam)).eq_of_isMinOn
    hy'_min.2.2 hyW_min ⟨hy'_min.1, hy'_min.2.1⟩ ⟨hzHat_F, isEqFlow_eqFlow hzHat_S⟩

/-- **Proposition 1 (label: `prop:Wardrop`, general latency monotone-toll form)**: existence and
uniqueness of generalized Wardrop equilibria when each `ωLink e` is continuous, nonnegative, and
monotone on `subCapacity (C e)`. -/
theorem existsUnique_genWardropEq_of_latency_monotone [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    {C : Link Q → ℝ≥0∞} {τ ωLink : Link Q → ℝ → ℝ} {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hlam : 0 ≤ lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q C o d)
    (hC : ∀ e, 0 < C e)
    (hτ_cont : ∀ e, ContinuousOn (τ e) (subCapacity (C e)))
    (hτ_zero : ∀ e, 0 ≤ τ e 0)
    (hτ_strict : ∀ e, StrictMonoOn (τ e) (subCapacity (C e)))
    (hτ_top : ∀ e, C e < ⊤ → Tendsto (τ e) (𝓝[<] (C e).toReal) atTop)
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (C e)))
    (hnonneg : ∀ e, ∀ s ∈ subCapacity (C e), 0 ≤ ωLink e s)
    (hmono : ∀ e, MonotoneOn (ωLink e) (subCapacity (C e))) :
    ∃! yW, IsGenWardropEqOf C τ (decentralizedPolicy ωLink) o d lam yW :=
  existsUnique_genWardropEq_of_latency hlam hlt hC hτ_cont hτ_zero hτ_strict hτ_top hcont hnonneg
    fun e ↦ strictMonoOn_add_of_monotoneOn (hτ_strict e) (hmono e)

/-- **Proposition 1 (label: `prop:Wardrop`, general latency feedback-policy form)**: direct
formulation on `ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)` satisfying
`IsPricingPolicy C ω`, `IsMonotonePricing C ω`, `IsDecentralizedPricing C ω`, and
`ContinuousOn ω (feasibleFlows C)` for arbitrary continuous strictly increasing link latencies
`τ` diverging at finite capacities `C e < ⊤`. -/
theorem existsUnique_genWardropEq_of_latency_policy [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    {C : Link Q → ℝ≥0∞} {τ : Link Q → ℝ → ℝ}
    {ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)}
    {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hlam : 0 ≤ lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q C o d)
    (hC : ∀ e, 0 < C e)
    (hτ_cont : ∀ e, ContinuousOn (τ e) (subCapacity (C e)))
    (hτ_zero : ∀ e, 0 ≤ τ e 0)
    (hτ_strict : ∀ e, StrictMonoOn (τ e) (subCapacity (C e)))
    (hτ_top : ∀ e, C e < ⊤ → Tendsto (τ e) (𝓝[<] (C e).toReal) atTop)
    (hpol : IsPricingPolicy C ω) (hmono : IsMonotonePricing C ω)
    (hdec : IsDecentralizedPricing C ω) (hcont : ContinuousOn ω (feasibleFlows C)) :
    ∃! yW, IsGenWardropEqOf C τ ω o d lam yW := by
  classical
  let singleMap : Link Q → ℝ →L[ℝ] EuclideanSpace ℝ (Link Q) := fun e ↦
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single e 1)
  have hsingle_apply : ∀ e s e', singleMap e s e' = if e' = e then s else 0 := by
    intro e s e'
    simp [singleMap, PiLp.smul_apply, PiLp.single_apply]
  have hsingle_mem : ∀ e, ∀ s ∈ subCapacity (C e),
      singleMap e s ∈ feasibleFlows C := by
    intro e s hs
    rw [mem_feasibleFlows_iff_subCapacity]
    intro e'
    rw [hsingle_apply]
    split_ifs with he'
    · subst he'; exact hs
    · exact zero_mem_subCapacity (hC e')
  let ωLink : Link Q → ℝ → ℝ := fun e s ↦ ω (singleMap e s) e
  obtain ⟨ω₀, hω₀⟩ := (isDecentralizedPricing_iff C ω).mp hdec
  have hagrees : ∀ y ∈ feasibleFlows C, ω y = decentralizedPolicy ωLink y := by
    intro y hy
    ext e
    have hy_sub : y e ∈ subCapacity (C e) := (mem_feasibleFlows_iff_subCapacity C y).mp hy e
    have h1 := hω₀ y hy e
    have h2 := hω₀ (singleMap e (y e)) (hsingle_mem e (y e) hy_sub) e
    simp only [hsingle_apply, ↓reduceIte] at h2
    simp [ωLink, h1, h2]
  have hcont_link : ∀ e, ContinuousOn (ωLink e) (subCapacity (C e)) := fun e ↦
    (EuclideanSpace.proj e).continuous.comp_continuousOn
      (hcont.comp (singleMap e).continuous.continuousOn (hsingle_mem e))
  have hnn_link : ∀ e, ∀ s ∈ subCapacity (C e), 0 ≤ ωLink e s := fun e s hs ↦
    ((isPricingPolicy_iff C ω).mp hpol) (singleMap e s) (hsingle_mem e s hs) e
  have hmono_link : ∀ e, MonotoneOn (ωLink e) (subCapacity (C e)) := by
    intro e s₁ hs₁ s₂ hs₂ hs12
    refine ((isMonotonePricing_iff C ω).mp hmono) (singleMap e s₂)
      (hsingle_mem e s₂ hs₂) (singleMap e s₁) (hsingle_mem e s₁ hs₁) (fun e' ↦ ?_) e
    simp only [hsingle_apply]
    split_ifs <;> [exact hs12; exact le_rfl]
  obtain ⟨yW, hyW, huniq⟩ := existsUnique_genWardropEq_of_latency_monotone hlam hlt hC
    hτ_cont hτ_zero hτ_strict hτ_top hcont_link hnn_link hmono_link
  refine ⟨yW, (isGenWardropEqOf_congr_policy hagrees).mpr hyW, fun y' hy' ↦ ?_⟩
  exact huniq y' ((isGenWardropEqOf_congr_policy hagrees).mp hy')

/-- **Proposition 1 (label: `prop:Wardrop`, uncapacitated general latency form)**: on an
uncapacitated traffic network (`C e = ⊤`), every continuous strictly increasing nonnegative
latency profile `τ` and continuous decentralized monotone feedback policy `ω` admits a unique
generalized Wardrop equilibrium for every `0 ≤ lam` (no blow-up or min-cut condition is
needed). -/
theorem existsUnique_genWardropEq_of_unbounded_latency_policy [Fintype V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    {τ : Link Q → ℝ → ℝ} {ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)}
    {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ} (hlam : 0 ≤ lam)
    (hτ_cont : ∀ e, ContinuousOn (τ e) (Set.Ici 0))
    (hτ_zero : ∀ e, 0 ≤ τ e 0) (hτ_strict : ∀ e, StrictMonoOn (τ e) (Set.Ici 0))
    (hpol : IsPricingPolicy (fun _ ↦ ⊤) ω) (hmono : IsMonotonePricing (fun _ ↦ ⊤) ω)
    (hdec : IsDecentralizedPricing (fun _ ↦ ⊤) ω)
    (hcont : ContinuousOn ω (feasibleFlows (fun _ ↦ ⊤))) :
    ∃! yW, IsGenWardropEqOf (fun _ ↦ ⊤) τ ω o d lam yW := by
  classical
  have hC : ∀ e : Link Q, (0 : ℝ≥0∞) < ⊤ := fun _ ↦ by simp
  obtain ⟨γ₀⟩ := IsTrafficNetwork.reachable (Q := Q) (o := o) (d := d)
  let z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) := EuclideanSpace.single γ₀ lam
  have hz₀_S : z₀ ∈ pathSimplex Q o d lam := by
    rw [mem_pathSimplex_iff]
    refine ⟨fun γ ↦ ?_, by simp [z₀]⟩
    simp only [z₀, PiLp.single_apply]; split_ifs <;> [exact hlam; exact le_rfl]
  have hz₀_feas : z₀ ∈ feasiblePathPrefs Q (fun _ ↦ ⊤) o d lam :=
    (mem_feasiblePathPrefs_iff Q (fun _ ↦ ⊤) o d lam z₀).mpr
      ⟨hz₀_S, (mem_feasibleFlows_iff _ _).mpr fun e ↦
        ⟨eqFlow_nonneg ((mem_pathSimplex_iff Q o d lam z₀).mp hz₀_S).1 e, ENNReal.ofReal_lt_top⟩⟩
  have hlt : ENNReal.ofReal lam < minCutCapacity Q (fun _ ↦ ⊤) o d :=
    (nonempty_feasiblePathPrefs_iff_lt_minCutCapacity hlam hC).mp ⟨z₀, hz₀_feas⟩
  exact existsUnique_genWardropEq_of_latency_policy hlam hlt hC
    (fun e ↦ by simpa only [subCapacity_top] using hτ_cont e) hτ_zero
    (fun e ↦ by simpa only [subCapacity_top] using hτ_strict e)
    (fun _ hfin ↦ absurd hfin (lt_irrefl ⊤)) hpol hmono hdec hcont

/-- **Proposition 1 (label: `prop:Wardrop`, flow-density perceived-cost form)**: when
`0 ≤ lam < minCutCapacity Q (netCap φ) o d` and each link's toll `ωLink e` is continuous and
nonnegative on `[0, C_e)` with strictly increasing perceived cost `τ_e + ω_e`, there exists a
unique generalized Wardrop equilibrium `yW`. -/
theorem existsUnique_genWardropEq [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {φ ωLink : Link Q → ℝ → ℝ}
    [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hlam : 0 ≤ lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d)
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hnonneg : ∀ e, ∀ s ∈ subCapacity (linkCapacity (φ e)), 0 ≤ ωLink e s)
    (hstrict : ∀ e, StrictMonoOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e)))) :
    ∃! yW, IsGenWardropEq φ (decentralizedPolicy ωLink) o d lam yW := by
  simpa only [isGenWardropEq_iff_isGenWardropEqOf] using existsUnique_genWardropEq_of_latency
    (C := netCap φ) (τ := fun e ↦ latencyReal (φ e)) hlam hlt (netCap_pos φ)
    (fun _ ↦ by simpa only [netCap_apply] using contDiffOn_one_latencyReal.continuousOn)
    (fun _ ↦ latencyReal_zero_pos.le)
    (fun _ ↦ by simpa only [netCap_apply] using strictMonoOn_latencyReal)
    (fun _ hfin ↦ by
      simpa only [netCap_apply] using
        tendsto_latencyReal_atTop (by simpa only [netCap_apply] using hfin))
    (fun e ↦ by simpa only [netCap_apply] using hcont e)
    (fun e s hs ↦ hnonneg e s (by simpa only [netCap_apply] using hs))
    (fun e ↦ by simpa only [netCap_apply] using hstrict e)

/-- **Proposition 1 (label: `prop:Wardrop`, flow-density monotone-toll form)**: specialization of
`existsUnique_genWardropEq` when each `ωLink e` is continuous, nonnegative, and monotone on
`subCapacity (linkCapacity (φ e))`. -/
theorem existsUnique_genWardropEq_of_monotone [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {φ ωLink : Link Q → ℝ → ℝ}
    [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hlam : 0 ≤ lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d)
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hnonneg : ∀ e, ∀ s ∈ subCapacity (linkCapacity (φ e)), 0 ≤ ωLink e s)
    (hmono : ∀ e, MonotoneOn (ωLink e) (subCapacity (linkCapacity (φ e)))) :
    ∃! yW, IsGenWardropEq φ (decentralizedPolicy ωLink) o d lam yW :=
  existsUnique_genWardropEq hlam hlt hcont hnonneg
    fun e ↦ strictMonoOn_latencyReal_add (hmono e)

/-- **Proposition 1 (label: `prop:Wardrop`, flow-density feedback-policy form)**: direct
formulation on `ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)` satisfying
`IsPricingPolicy`, `IsMonotonePricing`, `IsDecentralizedPricing`, and `ContinuousOn`. -/
theorem existsUnique_genWardropEq_of_policy [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {φ : Link Q → ℝ → ℝ}
    [∀ e, IsFlowDensity (φ e)] {ω : EuclideanSpace ℝ (Link Q) → EuclideanSpace ℝ (Link Q)}
    {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hlam : 0 ≤ lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d)
    (hpol : IsPricingPolicy (netCap φ) ω) (hmono : IsMonotonePricing (netCap φ) ω)
    (hdec : IsDecentralizedPricing (netCap φ) ω)
    (hcont : ContinuousOn ω (feasibleFlows (netCap φ))) :
    ∃! yW, IsGenWardropEq φ ω o d lam yW := by
  simpa only [isGenWardropEq_iff_isGenWardropEqOf] using existsUnique_genWardropEq_of_latency_policy
    (C := netCap φ) (τ := fun e ↦ latencyReal (φ e)) hlam hlt (netCap_pos φ)
    (fun _ ↦ by simpa only [netCap_apply] using contDiffOn_one_latencyReal.continuousOn)
    (fun _ ↦ latencyReal_zero_pos.le)
    (fun _ ↦ by simpa only [netCap_apply] using strictMonoOn_latencyReal)
    (fun _ hfin ↦ by
      simpa only [netCap_apply] using
        tendsto_latencyReal_atTop (by simpa only [netCap_apply] using hfin))
    hpol hmono hdec hcont

/-- Nonnegative weight scaling `c • ωLink` (`0 ≤ c`) preserves existence and uniqueness of the
generalized Wardrop equilibrium. -/
theorem existsUnique_genWardropEq_smul [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {φ ωLink : Link Q → ℝ → ℝ}
    [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d] {lam c : ℝ}
    (hlam : 0 ≤ lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d) (hc : 0 ≤ c)
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hnonneg : ∀ e, ∀ s ∈ subCapacity (linkCapacity (φ e)), 0 ≤ ωLink e s)
    (hmono : ∀ e, MonotoneOn (ωLink e) (subCapacity (linkCapacity (φ e)))) :
    ∃! yW, IsGenWardropEq φ (decentralizedPolicy fun e s ↦ c * ωLink e s) o d lam yW :=
  existsUnique_genWardropEq_of_monotone hlam hlt
    (fun e ↦ continuousOn_const.mul (hcont e))
    (fun e s hs ↦ mul_nonneg hc (hnonneg e s hs))
    (fun e _ hs₁ _ hs₂ h12 ↦ mul_le_mul_of_nonneg_left (hmono e hs₁ hs₂ h12) hc)

/-- The generalized Wardrop equilibrium `y^{(ω)}` associated with single-link toll functions
`ωLink`, returning the unique equilibrium flow when one exists and `0` otherwise. -/
noncomputable def wardropEq (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (φ ωLink : Link Q → ℝ → ℝ) (o d : V) (lam : ℝ) :
    EuclideanSpace ℝ (Link Q) := by
  classical
  exact if h : ∃ y, IsGenWardropEq φ (decentralizedPolicy ωLink) o d lam y then h.choose else 0

/-- Definitional expansion of `wardropEq`. -/
theorem wardropEq_def (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (φ ωLink : Link Q → ℝ → ℝ) (o d : V) (lam : ℝ) :
    wardropEq Q φ ωLink o d lam =
      (by
        classical
        exact if h : ∃ y, IsGenWardropEq φ (decentralizedPolicy ωLink) o d lam y
          then h.choose else 0) := by rfl

/-- Core specification of `wardropEq`: under the hypotheses of `existsUnique_genWardropEq`,
`wardropEq Q φ ωLink o d lam` is a generalized Wardrop equilibrium and minimizes
`beckmannPotential φ ωLink` on feasible equilibrium flows. -/
theorem wardropEq_spec [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {φ ωLink : Link Q → ℝ → ℝ}
    [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hlam : 0 ≤ lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d)
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hnonneg : ∀ e, ∀ s ∈ subCapacity (linkCapacity (φ e)), 0 ≤ ωLink e s)
    (hstrict : ∀ e, StrictMonoOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e)))) :
    IsGenWardropEq φ (decentralizedPolicy ωLink) o d lam (wardropEq Q φ ωLink o d lam) ∧
      IsMinOn (beckmannPotential φ ωLink)
        {y' ∈ feasibleFlows (netCap φ) | IsEqFlow Q o d lam y'} (wardropEq Q φ ωLink o d lam) := by
  classical
  obtain ⟨yW, hyW, _⟩ := existsUnique_genWardropEq hlam hlt hcont hnonneg hstrict
  have hex : ∃ y, IsGenWardropEq φ (decentralizedPolicy ωLink) o d lam y := ⟨yW, hyW⟩
  have hward : IsGenWardropEq φ (decentralizedPolicy ωLink) o d lam
      (wardropEq Q φ ωLink o d lam) := by
    rw [wardropEq_def, dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec
  exact ⟨hward, ((isGenWardropEq_iff_isMinOn_beckmannPotential hlam hcont hnonneg
    (fun e ↦ (hstrict e).monotoneOn) _).mp hward).2.2⟩

/-- Uniqueness characterization of `wardropEq Q φ ωLink o d lam`. -/
theorem wardropEq_eq_iff [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {φ ωLink : Link Q → ℝ → ℝ}
    [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hlam : 0 ≤ lam) (hlt : ENNReal.ofReal lam < minCutCapacity Q (netCap φ) o d)
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hnonneg : ∀ e, ∀ s ∈ subCapacity (linkCapacity (φ e)), 0 ≤ ωLink e s)
    (hstrict : ∀ e, StrictMonoOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (y : EuclideanSpace ℝ (Link Q)) :
    wardropEq Q φ ωLink o d lam = y ↔
      IsGenWardropEq φ (decentralizedPolicy ωLink) o d lam y := by
  obtain ⟨yW, _, huniq⟩ := existsUnique_genWardropEq hlam hlt hcont hnonneg hstrict
  have hW := (wardropEq_spec hlam hlt hcont hnonneg hstrict).1
  exact ⟨fun h ↦ h ▸ hW, fun hy ↦ (huniq _ hW).trans (huniq _ hy).symm⟩

end WardropExistence

end Papers.arxiv_1902_00946
