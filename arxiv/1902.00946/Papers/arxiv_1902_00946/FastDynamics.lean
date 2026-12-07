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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_1902_00946.Network
public import TauCeti.Combinatorics.Network.Walk

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Fast-Scale Traffic Flow Dynamics, Routing Matrices, and Outgoing Routing Bounds

This module formalizes the incident link sets, local junction routing choice, link-to-link
routing matrix, physical link-density drift, regularity and local Lipschitzness on positive path
preferences, sharp outgoing routing fraction bounds, and acyclic network reachability weights and
upstream vertex ranks from Giacomo Como and Rosario Maggistro,
*Distributed Dynamic Pricing of Multiscale Transportation Networks* (`arXiv:1902.00946`), under
standard Lean axioms. Companion equilibrium densities, $\ell_1$ Lyapunov functions, dissipation
estimates, and trajectory integral chain-rule bounds are formalized in
`Papers.arxiv_1902_00946.FastLyapunov`.

## Main declarations

* **Incident links, local routing choice, routing matrix, and physical flow drift**:
  `Papers.arxiv_1902_00946.outLinks`, `Papers.arxiv_1902_00946.inLinks`,
  `Papers.arxiv_1902_00946.outLinks_sink_eq_empty`,
  `Papers.arxiv_1902_00946.localChoice`, `Papers.arxiv_1902_00946.sum_outLinks_localChoice`,
  `Papers.arxiv_1902_00946.contDiffOn_localChoice`,
  `Papers.arxiv_1902_00946.locallyLipschitzOn_localChoice`,
  `Papers.arxiv_1902_00946.routingMatrix`, `Papers.arxiv_1902_00946.flowDrift`,
  `Papers.arxiv_1902_00946.flowDrift_apply_eq_routingMatrix`,
  `Papers.arxiv_1902_00946.flowDrift_eqFlow_eq_zero`,
  `Papers.arxiv_1902_00946.sum_flowDrift_eq`,
  `Papers.arxiv_1902_00946.flowDrift_nonneg_of_eq_zero`,
  `Papers.arxiv_1902_00946.contDiffOn_flowDrift`,
  `Papers.arxiv_1902_00946.locallyLipschitzOn_flowDrift`,
  `Papers.arxiv_1902_00946.exists_lipschitzOnWith_flowDrift_of_isCompact`.
* **Positive outgoing routing fraction bounds and acyclic network weights**:
  `Papers.arxiv_1902_00946.lemma_l1_of_pos`,
  `Papers.arxiv_1902_00946.lemma_l1_openPathPrefs`,
  `Papers.arxiv_1902_00946.lemma_l1_simple`,
  `Papers.arxiv_1902_00946.lemma_l1_multigraph`,
  `Papers.arxiv_1902_00946.lemma_l1_pathSimplex`,
  `Papers.arxiv_1902_00946.IsAcyclicNetwork`, `Papers.arxiv_1902_00946.IsAcyclicNetwork.isPath`,
  `Papers.arxiv_1902_00946.IsAcyclicNetwork.length_lt_card`,
  `Papers.arxiv_1902_00946.dagWeight`, `Papers.arxiv_1902_00946.one_le_dagWeight`,
  `Papers.arxiv_1902_00946.dagWeight_le_card_add_one`,
  `Papers.arxiv_1902_00946.one_le_dagWeight_sub_sum_outLinks`,
  `Papers.arxiv_1902_00946.upstreamRank`,
  `Papers.arxiv_1902_00946.upstreamRank_lt_of_mem_inLinks`.

## Source correspondence

`tolls_TAC_rev_2_submitted_Arxiv.tex` (`arXiv:1902.00946`):

* Section II.3 (Eqs. (12), (14)–(15), (20), lines 834–932):
  `outLinks`, `inLinks`, `localChoice`, `routingMatrix`, `flowDrift`.
* Section IV, Lemma 2 (Eq. (35), lines 1267–1311) and acyclic graph
  weights (Lemma 3, lines 1312–1370): `lemma_l1_of_pos`, `lemma_l1_openPathPrefs`,
  `lemma_l1_simple`, `lemma_l1_multigraph`, `lemma_l1_pathSimplex`, `IsAcyclicNetwork`,
  `dagWeight`, `upstreamRank`.

## Formalization Notes

In `tolls_TAC_rev_2_submitted_Arxiv.tex` (`arXiv:1902.00946v3`, Section IV, Lemma 2,
lines 1267–1311): dividing Eq. (37) by total inflow `\alpha` requires
`\alpha > 0` (which holds whenever `z_\gamma > 0` for all `\gamma`, hence on `\mathcal{Z}^\circ`,
`lemma_l1_of_pos`). When `\alpha = 0` on the boundary of `\mathcal{S}_\lambda`, the uniform
fallback `(outLinks Q v).card⁻¹` satisfies `\ge |\mathcal{V}|⁻¹` on simple graphs
(`lemma_l1_simple`) and `\ge (\max(|\mathcal{V}|, |\mathcal{E}|))⁻¹` on general multigraphs with
parallel links (`lemma_l1_multigraph`).
-/

public section

namespace Papers.arxiv_1902_00946

open Finset Set
open scoped ContDiff ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. Incident Links, Local Routing Choice, Routing Matrix, and Flow Drift -/

section RoutingAndDrift

variable {V : Type*}

/-- Finset of links leaving vertex `v` (`θ_e = v`). -/
def outLinks (Q : V → V → Type*) [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
    (v : V) : Finset (Link Q) :=
  Finset.univ.filter fun e : Link Q ↦ e.1 = v

/-- Definitional expansion of `outLinks`. -/
theorem outLinks_def (Q : V → V → Type*) [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
    (v : V) : outLinks Q v = Finset.univ.filter fun e : Link Q ↦ e.1 = v := by rfl

@[simp, grind =]
theorem mem_outLinks_iff {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] {v : V} {e : Link Q} :
    e ∈ outLinks Q v ↔ e.1 = v := by
  simp [outLinks_def]

/-- Finset of links entering vertex `v` (`κ_e = v`). -/
def inLinks (Q : V → V → Type*) [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
    (v : V) : Finset (Link Q) :=
  Finset.univ.filter fun e : Link Q ↦ e.2.1 = v

/-- Definitional expansion of `inLinks`. -/
theorem inLinks_def (Q : V → V → Type*) [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
    (v : V) : inLinks Q v = Finset.univ.filter fun e : Link Q ↦ e.2.1 = v := by rfl

@[simp, grind =]
theorem mem_inLinks_iff {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] {v : V} {e : Link Q} :
    e ∈ inLinks Q v ↔ e.2.1 = v := by
  simp [inLinks_def]

/-- In a traffic network, no link has tail equal to the destination `d`. -/
theorem IsTrafficNetwork.fst_ne_sink {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    {o d : V} [IsTrafficNetwork Q o d] (e : Link Q) : e.1 ≠ d := by
  obtain ⟨γ, hγ⟩ := IsTrafficNetwork.everyLinkOnPath (Q := Q) (o := o) (d := d) e
  exact simplePath_fst_ne_target γ hγ

/-- In a traffic network, no link has head equal to the origin `o`. -/
theorem IsTrafficNetwork.snd_ne_source {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    {o d : V} [IsTrafficNetwork Q o d] (e : Link Q) : e.2.1 ≠ o := by
  obtain ⟨γ, hγ⟩ := IsTrafficNetwork.everyLinkOnPath (Q := Q) (o := o) (d := d) e
  exact simplePath_snd_ne_source γ hγ

/-- The destination vertex `d` has no outgoing links in a traffic network. -/
theorem outLinks_sink_eq_empty {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] (o d : V) [IsTrafficNetwork Q o d] :
    outLinks Q d = ∅ := by
  ext e
  simp [IsTrafficNetwork.fst_ne_sink (o := o) (d := d) e]

/-- The origin vertex `o` has no incoming links in a traffic network. -/
theorem inLinks_source_eq_empty {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] (o d : V) [IsTrafficNetwork Q o d] :
    inLinks Q o = ∅ := by
  ext e
  simp [IsTrafficNetwork.snd_ne_source (o := o) (d := d) e]

/-- Any non-destination vertex that is `o` or incident to some link has nonempty `outLinks`. -/
theorem outLinks_nonempty_of_ne_sink {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] {o d : V} [IsTrafficNetwork Q o d] {v : V} (hv : v ≠ d)
    (hreach : v = o ∨ ∃ e : Link Q, e.1 = v ∨ e.2.1 = v) :
    (outLinks Q v).Nonempty := by
  obtain ⟨e, he⟩ := IsTrafficNetwork.exists_outgoing_of_ne_sink (Q := Q) (o := o) (d := d) hv hreach
  exact ⟨e, mem_outLinks_iff.2 he⟩

/-- The number of outgoing links from any vertex is at most `Fintype.card (Link Q)`. -/
theorem card_outLinks_le_card_link {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] (v : V) :
    (outLinks Q v).card ≤ Fintype.card (Link Q) := by
  classical
  exact Finset.card_le_univ _

/-- On a simple loop-free traffic network, every vertex has at most `Fintype.card V - 1`
outgoing links. -/
theorem card_outLinks_le_card_pred_of_subsingleton {Q : V → V → Type*} [Fintype V]
    [DecidableEq V] [∀ u v, Fintype (Q u v)] [∀ u v, Subsingleton (Q u v)] {o d : V}
    [IsTrafficNetwork Q o d] (v : V) :
    (outLinks Q v).card ≤ Fintype.card V - 1 := by
  classical
  have hmaps : Set.MapsTo (fun e : Link Q ↦ e.2.1) (outLinks Q v) (Finset.univ.erase v) := by
    intro e he
    have hev : e.1 = v := mem_outLinks_iff.1 (Finset.mem_coe.1 he)
    refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩)
    intro h2
    exact IsTrafficNetwork.link_ne (o := o) (d := d) e (hev.trans h2.symm)
  have hinj : Set.InjOn (fun e : Link Q ↦ e.2.1) (outLinks Q v) := by
    rintro ⟨u₁, w₁, a₁⟩ h₁ ⟨u₂, w₂, a₂⟩ h₂ hw
    dsimp only at hw
    have hu₁ : u₁ = v := mem_outLinks_iff.1 (Finset.mem_coe.1 h₁)
    have hu₂ : u₂ = v := mem_outLinks_iff.1 (Finset.mem_coe.1 h₂)
    subst hu₁ hu₂ hw
    simp [Subsingleton.elim a₁ a₂]
  calc (outLinks Q v).card ≤ (Finset.univ.erase v).card :=
        Finset.card_le_card_of_injOn (fun e ↦ e.2.1) hmaps hinj
    _ = Fintype.card V - 1 := Finset.card_erase_of_mem (Finset.mem_univ v)

/-- On a simple loop-free traffic network, `(outLinks Q v).card ≤ Fintype.card V`. -/
theorem card_outLinks_le_card_of_subsingleton {Q : V → V → Type*} [Fintype V]
    [DecidableEq V] [∀ u v, Fintype (Q u v)] [∀ u v, Subsingleton (Q u v)] {o d : V}
    [IsTrafficNetwork Q o d] (v : V) :
    (outLinks Q v).card ≤ Fintype.card V :=
  (card_outLinks_le_card_pred_of_subsingleton (o := o) (d := d) v).trans (Nat.sub_le _ _)

/-- Node-link multiplication expresses outgoing flow minus incoming flow at `v`. -/
theorem mulVec_nodeLinkMatrix_eq_sum_outLinks_sub_inLinks {Q : V → V → Type*} [Fintype V]
    [DecidableEq V] [∀ u v, Fintype (Q u v)]
    (y : Link Q → ℝ) (v : V) :
    (nodeLinkMatrix Q *ᵥ y) v = (∑ e ∈ outLinks Q v, y e) - ∑ e ∈ inLinks Q v, y e := by
  classical
  rw [Matrix.mulVec, dotProduct]
  simp only [nodeLinkMatrix_apply, sub_mul, Finset.sum_sub_distrib, outLinks_def, inLinks_def,
    Finset.sum_filter]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : v = e.1 <;> simp [h, eq_comm]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : v = e.2.1 <;> simp [h, eq_comm]

/-- Flow conservation at any non-destination vertex `v ≠ d` for an equilibrium flow `y`. -/
theorem sum_outLinks_eq_of_isEqFlow_of_ne_sink {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] {o d : V} {lam : ℝ}
    {y : EuclideanSpace ℝ (Link Q)} (hy : IsEqFlow Q o d lam y) {v : V} (hv : v ≠ d) :
    ∑ e ∈ outLinks Q v, y e = (if v = o then lam else 0) + ∑ e ∈ inLinks Q v, y e := by
  have h := hy.mulVec_eq v
  rw [mulVec_nodeLinkMatrix_eq_sum_outLinks_sub_inLinks,
    ite_eq_right_iff.mpr fun hd ↦ (hv hd).elim, sub_zero] at h
  have h1 : lam * (if v = o then (1 : ℝ) else 0) = if v = o then lam else 0 := by
    split_ifs <;> ring
  linarith

/-- Local junction routing choice `G(z)` splitting incoming flow among outgoing links according
to the equilibrium link flow `eqFlow Q o d z`, with uniform fallback when node outflow is zero. -/
noncomputable def localChoice (Q : V → V → Type*) [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) : EuclideanSpace ℝ (Link Q) :=
  WithLp.toLp 2 fun j ↦
    let s := ∑ i ∈ outLinks Q j.1, eqFlow Q o d z i
    if 0 < s then eqFlow Q o d z j / s else ((outLinks Q j.1).card : ℝ)⁻¹

/-- Definitional expansion of `localChoice`. -/
theorem localChoice_def (Q : V → V → Type*) [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    localChoice Q o d z = WithLp.toLp 2 fun j ↦
      let s := ∑ i ∈ outLinks Q j.1, eqFlow Q o d z i
      if 0 < s then eqFlow Q o d z j / s else ((outLinks Q j.1).card : ℝ)⁻¹ := by rfl

@[simp, grind =]
theorem localChoice_apply (Q : V → V → Type*) [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) (j : Link Q) :
    localChoice Q o d z j =
      if 0 < ∑ i ∈ outLinks Q j.1, eqFlow Q o d z i then
        eqFlow Q o d z j / ∑ i ∈ outLinks Q j.1, eqFlow Q o d z i
      else ((outLinks Q j.1).card : ℝ)⁻¹ := by rfl

/-- Evaluation of `localChoice` when total equilibrium outflow at `j.1` is positive. -/
theorem localChoice_of_pos {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} {j : Link Q}
    (hs : 0 < ∑ i ∈ outLinks Q j.1, eqFlow Q o d z i) :
    localChoice Q o d z j = eqFlow Q o d z j / ∑ i ∈ outLinks Q j.1, eqFlow Q o d z i := by
  rw [localChoice_apply, ite_eq_left_iff.mpr fun h ↦ (h hs).elim]

/-- Evaluation of `localChoice` when total equilibrium outflow at `j.1` is nonpositive. -/
theorem localChoice_of_not_pos {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} {j : Link Q}
    (hs : ¬ 0 < ∑ i ∈ outLinks Q j.1, eqFlow Q o d z i) :
    localChoice Q o d z j = ((outLinks Q j.1).card : ℝ)⁻¹ := by
  rw [localChoice_apply, ite_eq_right_iff.mpr fun h ↦ (hs h).elim]

/-- Multiplying `localChoice Q o d z j` by the total equilibrium outflow from `j.1` recovers
`eqFlow Q o d z j` whenever `z` has nonnegative coordinates. -/
theorem mul_sum_outLinks_localChoice_eq_eqFlow {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : ∀ γ, 0 ≤ z γ) (j : Link Q) :
    localChoice Q o d z j * (∑ i ∈ outLinks Q j.1, eqFlow Q o d z i) = eqFlow Q o d z j := by
  rw [localChoice_apply]
  split_ifs with hs
  · exact div_mul_cancel₀ _ hs.ne'
  · have hnn : ∀ i ∈ outLinks Q j.1, 0 ≤ eqFlow Q o d z i := fun i _ ↦ eqFlow_nonneg hz i
    have hsum0 : ∑ i ∈ outLinks Q j.1, eqFlow Q o d z i = 0 :=
      le_antisymm (not_lt.1 hs) (Finset.sum_nonneg hnn)
    have hj_mem : j ∈ outLinks Q j.1 := mem_outLinks_iff.2 rfl
    have hj0 : eqFlow Q o d z j = 0 :=
      le_antisymm ((Finset.single_le_sum hnn hj_mem).trans_eq hsum0) (eqFlow_nonneg hz j)
    rw [hsum0, hj0, mul_zero]

/-- For nonnegative path preferences `z`, every coordinate of `localChoice Q o d z` is
nonnegative. -/
theorem localChoice_nonneg {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : ∀ γ, 0 ≤ z γ) (j : Link Q) :
    0 ≤ localChoice Q o d z j := by
  rw [localChoice_apply]
  split_ifs with hs
  · exact div_nonneg (eqFlow_nonneg hz j) hs.le
  · positivity

/-- For nonnegative path preferences `z`, every coordinate of `localChoice Q o d z` is at most
`1`. -/
theorem localChoice_le_one {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : ∀ γ, 0 ≤ z γ) (j : Link Q) :
    localChoice Q o d z j ≤ 1 := by
  have hj_mem : j ∈ outLinks Q j.1 := mem_outLinks_iff.2 rfl
  rw [localChoice_apply]
  split_ifs with hs
  · rw [div_le_one hs]
    exact Finset.single_le_sum (fun i _ ↦ eqFlow_nonneg hz i) hj_mem
  · have hpos : 1 ≤ ((outLinks Q j.1).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 ⟨j, hj_mem⟩
    exact inv_le_one_of_one_le₀ hpos

/-- At any vertex `v` with at least one outgoing link, the outgoing routing fractions sum to `1`. -/
theorem sum_outLinks_localChoice {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V}
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) {v : V}
    (hv : (outLinks Q v).Nonempty) :
    ∑ j ∈ outLinks Q v, localChoice Q o d z j = 1 := by
  have hcongr : ∑ j ∈ outLinks Q v, localChoice Q o d z j =
      ∑ j ∈ outLinks Q v,
        if 0 < ∑ i ∈ outLinks Q v, eqFlow Q o d z i then
          eqFlow Q o d z j / ∑ i ∈ outLinks Q v, eqFlow Q o d z i
        else ((outLinks Q v).card : ℝ)⁻¹ := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [localChoice_apply, mem_outLinks_iff.1 hj]
  rw [hcongr]
  split_ifs with hs
  · rw [← Finset.sum_div, div_self hs.ne']
  · simp only [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((outLinks Q v).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hv.card_pos.ne'
    exact mul_inv_cancel₀ hcard

/-- In a traffic network, filtering any link finset `S` to links leaving the destination `d`
yields zero sum of `localChoice`. -/
theorem sum_filter_fst_eq_sink_localChoice {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V) [IsTrafficNetwork Q o d]
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) (S : Finset (Link Q)) :
    ∑ i ∈ S.filter (fun e : Link Q ↦ e.1 = d), localChoice Q o d z i = 0 := by
  refine Finset.sum_eq_zero fun e he ↦ ?_
  exact (IsTrafficNetwork.fst_ne_sink (o := o) (d := d) e (Finset.mem_filter.1 he).2).elim

/-- The set of strictly positive path-preference vectors `{z | ∀ γ, 0 < z γ}` is open in
`EuclideanSpace`. -/
theorem isOpen_posPathPrefs (Q : V → V → Type*) [Finite V] [∀ u v, Finite (Q u v)] (o d : V) :
    IsOpen {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) | ∀ γ, 0 < z γ} := by
  have hset : {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) | ∀ γ, 0 < z γ} =
      ⋂ γ : TauCeti.SimplePath Q o d,
        (EuclideanSpace.proj γ) ⁻¹' Set.Ioi (0 : ℝ) := by
    ext z
    simp
  rw [hset]
  exact isOpen_iInter_of_finite fun γ ↦ isOpen_Ioi.preimage (EuclideanSpace.proj γ).continuous

/-- The set of strictly positive path-preference vectors `{z | ∀ γ, 0 < z γ}` is convex. -/
theorem convex_posPathPrefs (Q : V → V → Type*) (o d : V) :
    Convex ℝ {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) | ∀ γ, 0 < z γ} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab γ
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    simpa using hz₂ γ
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hz₁ γ)) (mul_nonneg hb (hz₂ γ).le)

/-- When every simple `o`–`d` path has strictly positive weight `z γ > 0`, every link in a
traffic network has strictly positive node outflow `∑ i ∈ outLinks Q j.1, eqFlow Q o d z i > 0`. -/
theorem sum_outLinks_eqFlow_pos_of_forall_pos {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : ∀ γ, 0 < z γ) (j : Link Q) :
    0 < ∑ i ∈ outLinks Q j.1, eqFlow Q o d z i := by
  obtain ⟨γ₀, hγ₀⟩ := IsTrafficNetwork.everyLinkOnPath (Q := Q) (o := o) (d := d) j
  have hj_pos : 0 < eqFlow Q o d z j := by
    rw [eqFlow_apply_eq_sum_filter]
    exact (hz γ₀).trans_le (Finset.single_le_sum (fun γ _ ↦ (hz γ).le)
      (Finset.mem_filter.2 ⟨Finset.mem_univ γ₀, hγ₀⟩))
  exact hj_pos.trans_le
    (Finset.single_le_sum (fun i _ ↦ eqFlow_nonneg (fun γ ↦ (hz γ).le) i)
      (mem_outLinks_iff.2 rfl))

/-- On `{z | ∀ γ, 0 < z γ}`, `localChoice Q o d` is `C^∞` smooth in any traffic network. -/
theorem contDiffOn_localChoice {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V) [IsTrafficNetwork Q o d] :
    ContDiffOn ℝ (⊤ : ℕ∞) (localChoice Q o d)
      {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) | ∀ γ, 0 < z γ} := by
  set U : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) := {z | ∀ γ, 0 < z γ}
  have heqFlow_coord : ∀ i : Link Q,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ eqFlow Q o d z i) U := fun i ↦
    ((EuclideanSpace.proj i).comp (eqFlow Q o d)).contDiff.contDiffOn
  have hcoord : ∀ j : Link Q, ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ localChoice Q o d z j) U := by
    intro j
    have hden : ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ ∑ i ∈ outLinks Q j.1, eqFlow Q o d z i) U :=
      ContDiffOn.sum fun i _ ↦ heqFlow_coord i
    refine ((heqFlow_coord j).div hden fun z hz ↦
      (sum_outLinks_eqFlow_pos_of_forall_pos hz j).ne').congr fun z hz ↦ ?_
    exact localChoice_of_pos (sum_outLinks_eqFlow_pos_of_forall_pos hz j)
  have hpi : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z ↦ fun j : Link Q ↦ localChoice Q o d z j) U := contDiffOn_pi.2 hcoord
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Link Q ↦ ℝ)).symm.contDiff.comp_contDiffOn hpi

/-- `localChoice Q o d` is `C^1` on `{z | ∀ γ, 0 < z γ}`. -/
theorem contDiffOn_one_localChoice {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V) [IsTrafficNetwork Q o d] :
    ContDiffOn ℝ 1 (localChoice Q o d)
      {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) | ∀ γ, 0 < z γ} :=
  (contDiffOn_localChoice o d).of_le (WithTop.coe_le_coe.2 le_top)

/-- `localChoice Q o d` is locally Lipschitz on `{z | ∀ γ, 0 < z γ}`. -/
theorem locallyLipschitzOn_localChoice {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V) [IsTrafficNetwork Q o d] :
    LocallyLipschitzOn
      {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) | ∀ γ, 0 < z γ}
      (localChoice Q o d) :=
  (contDiffOn_one_localChoice o d).locallyLipschitzOn (convex_posPathPrefs Q o d)

/-- On any compact subset `K ⊆ {z | ∀ γ, 0 < z γ}`, `localChoice Q o d` is Lipschitz with a
finite Lipschitz constant. -/
theorem exists_lipschitzOnWith_localChoice_of_isCompact {Q : V → V → Type*} [Fintype V]
    [DecidableEq V] [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V)
    [IsTrafficNetwork Q o d] {K : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))}
    (hK : IsCompact K)
    (hsub : K ⊆ {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) | ∀ γ, 0 < z γ}) :
    ∃ L : ℝ≥0, LipschitzOnWith L (localChoice Q o d) K :=
  ((locallyLipschitzOn_localChoice o d).mono hsub).exists_lipschitzOnWith_of_compact hK

/-- `localChoice Q o d` is `C^∞` on `openPathPrefs Q C o d lam`. -/
theorem contDiffOn_localChoice_openPathPrefs {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V)
    [IsTrafficNetwork Q o d] (lam : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (localChoice Q o d) (openPathPrefs Q C o d lam) :=
  (contDiffOn_localChoice o d).mono fun _ hz ↦ (mem_openPathPrefs_iff Q C o d lam _).1 hz |>.2

/-- The link-to-link routing matrix `R(z) ∈ ℝ^{Link Q × Link Q}` with `R_{ij}(z) = G_j(z)` when
`θ_j = κ_i` and `0` otherwise. -/
noncomputable def routingMatrix (Q : V → V → Type*) [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) : Matrix (Link Q) (Link Q) ℝ :=
  Matrix.of fun i j ↦ if j.1 = i.2.1 then localChoice Q o d z j else 0

/-- Definitional expansion of `routingMatrix`. -/
theorem routingMatrix_def (Q : V → V → Type*) [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    routingMatrix Q o d z =
      Matrix.of fun i j ↦ if j.1 = i.2.1 then localChoice Q o d z j else 0 := by rfl

@[simp, grind =]
theorem routingMatrix_apply (Q : V → V → Type*) [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) (i j : Link Q) :
    routingMatrix Q o d z i j = if j.1 = i.2.1 then localChoice Q o d z j else 0 := by rfl

/-- Every link `i` not entering the destination (`i.2.1 ≠ d`) has routing row-sum `1`. -/
theorem sum_routingMatrix_row_of_snd_ne_sink {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) {i : Link Q}
    (hi : i.2.1 ≠ d) :
    ∑ j : Link Q, routingMatrix Q o d z i j = 1 := by
  have hrew : (∑ j : Link Q, routingMatrix Q o d z i j) =
      ∑ j ∈ outLinks Q i.2.1, localChoice Q o d z j := by
    rw [outLinks_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [routingMatrix_apply]
  rw [hrew]
  exact sum_outLinks_localChoice z
    (outLinks_nonempty_of_ne_sink (o := o) hi (Or.inr ⟨i, Or.inr rfl⟩))

/-- Every link `i` entering the destination (`i.2.1 = d`) has routing row-sum `0`. -/
theorem sum_routingMatrix_row_of_snd_eq_sink {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) {i : Link Q} (hi : i.2.1 = d) :
    ∑ j : Link Q, routingMatrix Q o d z i j = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [routingMatrix_apply, hi]
  exact ite_eq_right_iff.mpr fun h ↦ (IsTrafficNetwork.fst_ne_sink (o := o) (d := d) j h).elim

/-- Physical link-density drift `H(y, z)` under throughput `lam`, link outflows `y`, and path
preferences `z`. -/
noncomputable def flowDrift (Q : V → V → Type*) [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V) (lam : ℝ)
    (y : EuclideanSpace ℝ (Link Q)) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    EuclideanSpace ℝ (Link Q) :=
  WithLp.toLp 2 fun i ↦
    localChoice Q o d z i * ((if i.1 = o then lam else 0) + ∑ j ∈ inLinks Q i.1, y j) - y i

/-- Definitional expansion of `flowDrift`. -/
theorem flowDrift_def (Q : V → V → Type*) [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V) (lam : ℝ)
    (y : EuclideanSpace ℝ (Link Q)) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    flowDrift Q o d lam y z = WithLp.toLp 2 fun i ↦
      localChoice Q o d z i * ((if i.1 = o then lam else 0) + ∑ j ∈ inLinks Q i.1, y j) - y i := by
  rfl

@[simp, grind =]
theorem flowDrift_apply (Q : V → V → Type*) [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V) (lam : ℝ)
    (y : EuclideanSpace ℝ (Link Q)) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d))
    (i : Link Q) :
    flowDrift Q o d lam y z i =
      localChoice Q o d z i * ((if i.1 = o then lam else 0) + ∑ j ∈ inLinks Q i.1, y j) - y i := by
  rfl

/-- Equivalence of `flowDrift` with the mass-conservation routing-matrix formulation. -/
theorem flowDrift_apply_eq_routingMatrix {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V) (lam : ℝ)
    (y : EuclideanSpace ℝ (Link Q)) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d))
    (i : Link Q) :
    flowDrift Q o d lam y z i =
      (if i.1 = o then lam * localChoice Q o d z i else 0) +
        (∑ j : Link Q, routingMatrix Q o d z j i * y j) - y i := by
  rw [flowDrift_apply, mul_add, inLinks_def, Finset.mul_sum, Finset.sum_filter]
  congr 1
  congr 1
  · split_ifs <;> ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [routingMatrix_apply]
    by_cases hj : j.2.1 = i.1
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hj.symm).elim]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hj h.symm).elim, zero_mul]

/-- Equilibrium fixed-point identity at each link `i`: for `z ∈ pathSimplex Q o d lam`,
routing the total equilibrium inflow at `i.1` according to `localChoice Q o d z i` recovers
`eqFlow Q o d z i`. -/
theorem localChoice_mul_inflow_eq_eqFlow {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ pathSimplex Q o d lam) (i : Link Q) :
    localChoice Q o d z i *
        ((if i.1 = o then lam else 0) + ∑ j ∈ inLinks Q i.1, eqFlow Q o d z j) =
      eqFlow Q o d z i := by
  have hi_ne : i.1 ≠ d := IsTrafficNetwork.fst_ne_sink (o := o) (d := d) i
  have hcons := sum_outLinks_eq_of_isEqFlow_of_ne_sink (isEqFlow_eqFlow hz) hi_ne
  rw [← hcons]
  exact mul_sum_outLinks_localChoice_eq_eqFlow ((mem_pathSimplex_iff Q o d lam z).1 hz).1 i

/-- For every `z ∈ pathSimplex Q o d lam`, the equilibrium flow `eqFlow Q o d z` is a fixed
point of the fast-scale physical flow dynamics (`flowDrift Q o d lam (eqFlow Q o d z) z = 0`). -/
@[simp]
theorem flowDrift_eqFlow_eq_zero {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ pathSimplex Q o d lam) :
    flowDrift Q o d lam (eqFlow Q o d z) z = 0 := by
  ext i
  rw [flowDrift_apply, localChoice_mul_inflow_eq_eqFlow hz i, sub_self, PiLp.zero_apply]

/-- Total network mass balance: summing `flowDrift Q o d lam y z i` over all links equals
`lam` minus the total flow exiting at the destination `d`. -/
theorem sum_flowDrift_eq {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    (lam : ℝ) (y : EuclideanSpace ℝ (Link Q))
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    ∑ i : Link Q, flowDrift Q o d lam y z i = lam - ∑ j ∈ inLinks Q d, y j := by
  simp only [flowDrift_apply, Finset.sum_sub_distrib]
  have hpart : (∑ i : Link Q,
        localChoice Q o d z i * ((if i.1 = o then lam else 0) + ∑ j ∈ inLinks Q i.1, y j)) =
      ∑ v : V, ((∑ i ∈ outLinks Q v, localChoice Q o d z i) *
        ((if v = o then lam else 0) + ∑ j ∈ inLinks Q v, y j)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Link Q ↦ i.1)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_mul]
    have hset : Finset.univ.filter (fun i : Link Q ↦ i.1 = v) = outLinks Q v := rfl
    rw [hset]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mem_outLinks_iff.1 hi]
  rw [hpart]
  have hv_eval : ∀ v : V,
      (∑ i ∈ outLinks Q v, localChoice Q o d z i) *
          ((if v = o then lam else 0) + ∑ j ∈ inLinks Q v, y j) =
        if v = d then 0 else ((if v = o then lam else 0) + ∑ j ∈ inLinks Q v, y j) := by
    intro v
    by_cases hvd : v = d
    · subst hvd
      simp [outLinks_sink_eq_empty (o := o) (d := v)]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hvd h).elim]
      by_cases hne : (outLinks Q v).Nonempty
      · rw [sum_outLinks_localChoice z hne, one_mul]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hvo : v ≠ o := fun hvo ↦ by
          have ho := outLinks_nonempty_of_ne_sink (Q := Q) (o := o) (d := d) hvd (Or.inl hvo)
          rw [hne] at ho
          exact Finset.not_nonempty_empty ho
        have hin : inLinks Q v = ∅ := by
          ext j
          simp only [mem_inLinks_iff, Finset.notMem_empty, iff_false]
          intro hj
          have ho := outLinks_nonempty_of_ne_sink (Q := Q) (o := o) (d := d) hvd
            (Or.inr ⟨j, Or.inr hj⟩)
          rw [hne] at ho
          exact Finset.not_nonempty_empty ho
        simp [hne, hvo, hin]
  simp_rw [hv_eval]
  have hsum_v : (∑ v : V, if v = d then (0 : ℝ) else
        ((if v = o then lam else 0) + ∑ j ∈ inLinks Q v, y j)) =
      (∑ v ∈ Finset.univ.erase d, (if v = o then lam else 0)) +
        ∑ v ∈ Finset.univ.erase d, ∑ j ∈ inLinks Q v, y j := by
    rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase Finset.univ
      (fun v ↦ if v = d then (0 : ℝ) else
        ((if v = o then lam else 0) + ∑ j ∈ inLinks Q v, y j)) (Finset.mem_univ d)]
    simp only [ ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.1 hv).1 h).elim
  rw [hsum_v]
  have ho_mem : o ∈ Finset.univ.erase d :=
    Finset.mem_erase.2 ⟨IsTrafficNetwork.ne (Q := Q), Finset.mem_univ o⟩
  have hlam_sum : ∑ v ∈ Finset.univ.erase d, (if v = o then lam else 0) = lam := by
    rw [Finset.sum_eq_single o (fun v _ hvo ↦ ite_eq_right_iff.mpr fun h ↦ (hvo h).elim)
      (fun h ↦ (h ho_mem).elim)]
    simp
  have hin_all : (∑ v : V, ∑ j ∈ inLinks Q v, y j) = ∑ j : Link Q, y j := by
    simp only [inLinks_def]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have hin_erase : (∑ v ∈ Finset.univ.erase d, ∑ j ∈ inLinks Q v, y j) =
      (∑ j : Link Q, y j) - ∑ j ∈ inLinks Q d, y j := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ d), hin_all]
  linarith

/-- When link flows `y` are nonnegative, total network drift `∑ i, flowDrift Q o d lam y z i`
is at most `lam`. -/
theorem sum_flowDrift_le_lam {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    (lam : ℝ) {y : EuclideanSpace ℝ (Link Q)} (hy : ∀ e, 0 ≤ y e)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    ∑ i : Link Q, flowDrift Q o d lam y z i ≤ lam := by
  rw [sum_flowDrift_eq lam y z]
  linarith [Finset.sum_nonneg fun j (_ : j ∈ inLinks Q d) ↦ hy j]

/-- Quasi-positivity of `flowDrift`: when `0 ≤ lam`, `y ≥ 0`, `z ≥ 0`, and `y i = 0`, the `i`-th
component of `flowDrift` is nonnegative. -/
theorem flowDrift_nonneg_of_eq_zero {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} {lam : ℝ} (hlam : 0 ≤ lam)
    {y : EuclideanSpace ℝ (Link Q)} (hy : ∀ j, 0 ≤ y j)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : ∀ γ, 0 ≤ z γ) {i : Link Q}
    (hyi : y i = 0) :
    0 ≤ flowDrift Q o d lam y z i := by
  rw [flowDrift_apply, hyi, sub_zero]
  refine mul_nonneg (localChoice_nonneg hz i) (add_nonneg ?_ (Finset.sum_nonneg fun j _ ↦ hy j))
  split_ifs <;> [exact hlam; exact le_rfl]

/-- Joint `C^∞` smoothness of `(y, z) ↦ flowDrift Q o d lam y z` on
`Set.univ ×ˢ {z | ∀ γ, 0 < z γ}`. -/
theorem contDiffOn_flowDrift {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V) [IsTrafficNetwork Q o d]
    (lam : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Link Q) × EuclideanSpace ℝ (TauCeti.SimplePath Q o d) ↦
        flowDrift Q o d lam p.1 p.2)
      (Set.univ ×ˢ {z | ∀ γ, 0 < z γ}) := by
  set U := (Set.univ : Set (EuclideanSpace ℝ (Link Q))) ×ˢ
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) | ∀ γ, 0 < z γ}
  have hG : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Link Q) × EuclideanSpace ℝ (TauCeti.SimplePath Q o d) ↦
        localChoice Q o d p.2) U :=
    (contDiffOn_localChoice o d).comp contDiff_snd.contDiffOn fun _ hp ↦ hp.2
  have hcoord : ∀ i : Link Q, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Link Q) × EuclideanSpace ℝ (TauCeti.SimplePath Q o d) ↦
        flowDrift Q o d lam p.1 p.2 i) U := by
    intro i
    have hGi : ContDiffOn ℝ (⊤ : ℕ∞) (fun p ↦ localChoice Q o d p.2 i) U :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hG
    have hyj : ∀ j : Link Q, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Link Q) × EuclideanSpace ℝ (TauCeti.SimplePath Q o d) ↦
          p.1 j) U :=
      fun j ↦ ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_fst).contDiffOn
    exact (hGi.mul (contDiffOn_const.add (ContDiffOn.sum fun j _ ↦ hyj j))).sub (hyj i)
  have hpi : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Link Q) × EuclideanSpace ℝ (TauCeti.SimplePath Q o d) ↦
        fun i : Link Q ↦ flowDrift Q o d lam p.1 p.2 i) U :=
    contDiffOn_pi.2 hcoord
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Link Q ↦ ℝ)).symm.contDiff.comp_contDiffOn hpi

/-- Joint `C^1` smoothness of `(y, z) ↦ flowDrift Q o d lam y z` on
`Set.univ ×ˢ {z | ∀ γ, 0 < z γ}`. -/
theorem contDiffOn_one_flowDrift {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V) [IsTrafficNetwork Q o d]
    (lam : ℝ) :
    ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Link Q) × EuclideanSpace ℝ (TauCeti.SimplePath Q o d) ↦
        flowDrift Q o d lam p.1 p.2)
      (Set.univ ×ˢ {z | ∀ γ, 0 < z γ}) :=
  (contDiffOn_flowDrift o d lam).of_le (WithTop.coe_le_coe.2 le_top)

/-- `(y, z) ↦ flowDrift Q o d lam y z` is locally Lipschitz on
`Set.univ ×ˢ {z | ∀ γ, 0 < z γ}`. -/
theorem locallyLipschitzOn_flowDrift {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V) [IsTrafficNetwork Q o d]
    (lam : ℝ) :
    LocallyLipschitzOn
      ((Set.univ : Set (EuclideanSpace ℝ (Link Q))) ×ˢ
        {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) | ∀ γ, 0 < z γ})
      (fun p ↦ flowDrift Q o d lam p.1 p.2) :=
  (contDiffOn_one_flowDrift o d lam).locallyLipschitzOn
    (convex_univ.prod (convex_posPathPrefs Q o d))

/-- On any compact subset `K ⊆ Set.univ ×ˢ {z | ∀ γ, 0 < z γ}`,
`(y, z) ↦ flowDrift Q o d lam y z` is Lipschitz with a finite Lipschitz constant. -/
theorem exists_lipschitzOnWith_flowDrift_of_isCompact {Q : V → V → Type*} [Fintype V]
    [DecidableEq V] [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V)
    [IsTrafficNetwork Q o d] (lam : ℝ)
    {K : Set (EuclideanSpace ℝ (Link Q) × EuclideanSpace ℝ (TauCeti.SimplePath Q o d))}
    (hK : IsCompact K)
    (hsub : K ⊆ Set.univ ×ˢ {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) | ∀ γ, 0 < z γ}) :
    ∃ L : ℝ≥0,
      LipschitzOnWith L (fun p ↦ flowDrift Q o d lam p.1 p.2) K :=
  ((locallyLipschitzOn_flowDrift o d lam).mono hsub).exists_lipschitzOnWith_of_compact hK

end RoutingAndDrift

/-! ### 2. Positive Outgoing Routing Fractions (Lemma 2) -/

section PositiveOutgoingBound

variable {V : Type*}

/-- Every simple `o`–`d` path visiting a vertex `v ∈ Vbar` when `o ∉ Vbar` traverses at least
one link entering `Vbar` from `Vbarᶜ`. -/
private theorem exists_entering_arrow_of_mem_vertices {Q : V → V → Type*}
    {o d : V} (γ : TauCeti.SimplePath Q o d) {Vbar : Finset V} (ho : o ∉ Vbar) {v : V}
    (hv_vert : v ∈ γ.1.vertices) (hv_bar : v ∈ Vbar) :
    ∃ e : Link Q, e ∈ γ.1.arrows ∧ e.1 ∉ Vbar ∧ e.2.1 ∈ Vbar := by
  classical
  have hvo : v ≠ o := fun h ↦ ho (h ▸ hv_bar)
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows] at hv_vert
  rcases List.mem_cons.1 hv_vert with h | htail
  · exact (hvo h).elim
  · obtain ⟨a, ha_mem, rfl⟩ := List.mem_map.1 htail
    rcases a with ⟨u, w, e₀⟩
    obtain ⟨p₁, p₂, hp_eq⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha_mem
    let pref : TauCeti.ArrowWalk Q o w := p₁.cons e₀
    have harrows_sub : pref.arrows ⊆ γ.1.arrows := by
      intro b hb
      rw [hp_eq, TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_comp,
        TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil, List.nil_append]
      rw [TauCeti.ArrowWalk.arrows_cons] at hb
      rcases List.mem_append.1 hb with hb1 | hb2
      · exact List.mem_append_left _ hb1
      · exact List.mem_append_right _ (List.mem_append_left _ hb2)
    obtain ⟨x, y, e, he_pref, hx, hy⟩ :=
      TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem (C := ((Vbar : Set V)ᶜ)) pref
        (by simpa using ho) (by simpa using hv_bar)
    exact ⟨⟨x, y, e⟩, harrows_sub he_pref, by simpa using hx, by simpa using hy⟩

/-- Total equilibrium flow leaving any vertex `v ∈ Vbar` (where `o ∉ Vbar` and `d ∉ Vbar`) is at
most the total equilibrium flow entering `Vbar` from `Vbarᶜ`. -/
private theorem sum_outLinks_eqFlow_le_inflow_Vbar {Q : V → V → Type*} [Fintype V]
    [DecidableEq V] [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : ∀ γ, 0 ≤ z γ)
    {Vbar : Finset V} (ho : o ∉ Vbar) (hd : d ∉ Vbar) {v : V} (hv : v ∈ Vbar) :
    ∑ e ∈ outLinks Q v, eqFlow Q o d z e ≤
      ∑ e ∈ Finset.univ.filter (fun e : Link Q ↦ e.1 ∉ Vbar ∧ e.2.1 ∈ Vbar),
        eqFlow Q o d z e := by
  have hvd : v ≠ d := fun h ↦ hd (h ▸ hv)
  have hout_eq : ∑ e ∈ outLinks Q v, eqFlow Q o d z e =
      ∑ γ ∈ Finset.univ.filter (fun γ : TauCeti.SimplePath Q o d ↦ v ∈ γ.1.vertices), z γ := by
    have hbridge : ∑ e ∈ outLinks Q v, eqFlow Q o d z e =
        TauCeti.outflowAt (TauCeti.pathFlowToArc (fun _ : Unit ↦ ⇑z) ()) v := by
      rw [TauCeti.outflowAt_eq_sum, ← mulVec_linkPathMatrix_eq_pathFlowToArc, outLinks_def,
        Finset.sum_filter, Fintype.sum_sigma]
      rw [Fintype.sum_eq_single v (fun u hu ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hu]),
        Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun e _ ↦ by simp [eqFlow_apply]
    rw [hbridge, TauCeti.pathFlowToArc_def, simplePathFinset_eq_univ, TauCeti.outflowAt_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    exact TauCeti.outflowAt_walkAssignment_of_isPath γ.2 (z γ) hvd
  rw [hout_eq]
  let cut := Finset.univ.filter (fun e : Link Q ↦ e.1 ∉ Vbar ∧ e.2.1 ∈ Vbar)
  have hcut_eq : ∑ e ∈ cut, eqFlow Q o d z e =
      ∑ γ : TauCeti.SimplePath Q o d,
        ((cut.filter (fun e ↦ e ∈ γ.1.arrows)).card : ℝ) * z γ := by
    simp_rw [eqFlow_apply_eq_sum_filter]
    trans ∑ e ∈ cut, ∑ γ : TauCeti.SimplePath Q o d, (if e ∈ γ.1.arrows then z γ else 0)
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_filter]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hcut_eq, Finset.sum_filter]
  refine Finset.sum_le_sum fun γ _ ↦ ?_
  split_ifs with hv_vert
  · obtain ⟨e, he_arr, he1, he2⟩ := exists_entering_arrow_of_mem_vertices γ ho hv_vert hv
    have he_mem : e ∈ cut.filter (fun e ↦ e ∈ γ.1.arrows) :=
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ e, he1, he2⟩, he_arr⟩
    have hcard : (1 : ℝ) ≤ ((cut.filter (fun e ↦ e ∈ γ.1.arrows)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 ⟨e, he_mem⟩
    nlinarith [hz γ]
  · exact mul_nonneg (Nat.cast_nonneg _) (hz γ)

/-- Equilibrium flow conservation across any vertex subset `Vbar` avoiding `o` and `d`: total
inflow from `Vbarᶜ` into `Vbar` equals total outflow from `Vbar` to `Vbarᶜ`. -/
private theorem inflow_Vbar_eq_outflow_Vbar {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : ∀ γ, 0 ≤ z γ)
    {Vbar : Finset V} (ho : o ∉ Vbar) (hd : d ∉ Vbar) :
    ∑ e ∈ Finset.univ.filter (fun e : Link Q ↦ e.1 ∉ Vbar ∧ e.2.1 ∈ Vbar), eqFlow Q o d z e =
      ∑ e ∈ Finset.univ.filter (fun e : Link Q ↦ e.1 ∈ Vbar ∧ e.2.1 ∉ Vbar),
        eqFlow Q o d z e := by
  let lam := ∑ γ, z γ
  have hz_mem : z ∈ pathSimplex Q o d lam := (mem_pathSimplex_iff Q o d lam z).2 ⟨hz, rfl⟩
  have hcons := isEqFlow_eqFlow hz_mem
  have hv_bal : ∀ v ∈ Vbar,
      ∑ e ∈ outLinks Q v, eqFlow Q o d z e = ∑ e ∈ inLinks Q v, eqFlow Q o d z e := by
    intro v hv
    have hvo : v ≠ o := fun h ↦ ho (h ▸ hv)
    have hvd : v ≠ d := fun h ↦ hd (h ▸ hv)
    simpa [hvo] using sum_outLinks_eq_of_isEqFlow_of_ne_sink hcons hvd
  have hsum_bal := Finset.sum_congr rfl hv_bal
  have hout_tot : (∑ v ∈ Vbar, ∑ e ∈ outLinks Q v, eqFlow Q o d z e) =
      ∑ e ∈ Finset.univ.filter (fun e : Link Q ↦ e.1 ∈ Vbar), eqFlow Q o d z e := by
    simp only [outLinks_def, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : e.1 ∈ Vbar <;> simp [h]
  have hin_tot : (∑ v ∈ Vbar, ∑ e ∈ inLinks Q v, eqFlow Q o d z e) =
      ∑ e ∈ Finset.univ.filter (fun e : Link Q ↦ e.2.1 ∈ Vbar), eqFlow Q o d z e := by
    simp only [inLinks_def, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : e.2.1 ∈ Vbar <;> simp [h]
  rw [hout_tot, hin_tot] at hsum_bal
  have hsplit1 : (∑ e ∈ Finset.univ.filter (fun e : Link Q ↦ e.1 ∈ Vbar), eqFlow Q o d z e) =
      (∑ e ∈ Finset.univ.filter (fun e : Link Q ↦ e.1 ∈ Vbar ∧ e.2.1 ∈ Vbar), eqFlow Q o d z e) +
        ∑ e ∈ Finset.univ.filter (fun e : Link Q ↦ e.1 ∈ Vbar ∧ e.2.1 ∉ Vbar),
          eqFlow Q o d z e := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun e : Link Q ↦ e.1 ∈ Vbar)) (fun e : Link Q ↦ e.2.1 ∈ Vbar),
      Finset.filter_filter, Finset.filter_filter]
  have hsplit2 : (∑ e ∈ Finset.univ.filter (fun e : Link Q ↦ e.2.1 ∈ Vbar), eqFlow Q o d z e) =
      (∑ e ∈ Finset.univ.filter (fun e : Link Q ↦ e.2.1 ∈ Vbar ∧ e.1 ∈ Vbar), eqFlow Q o d z e) +
        ∑ e ∈ Finset.univ.filter (fun e : Link Q ↦ e.2.1 ∈ Vbar ∧ e.1 ∉ Vbar),
          eqFlow Q o d z e := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun e : Link Q ↦ e.2.1 ∈ Vbar)) (fun e : Link Q ↦ e.1 ∈ Vbar),
      Finset.filter_filter, Finset.filter_filter]
  have hand1 : Finset.univ.filter (fun e : Link Q ↦ e.2.1 ∈ Vbar ∧ e.1 ∈ Vbar) =
      Finset.univ.filter (fun e : Link Q ↦ e.1 ∈ Vbar ∧ e.2.1 ∈ Vbar) := by
    ext e; simp [and_comm]
  have hand2 : Finset.univ.filter (fun e : Link Q ↦ e.2.1 ∈ Vbar ∧ e.1 ∉ Vbar) =
      Finset.univ.filter (fun e : Link Q ↦ e.1 ∉ Vbar ∧ e.2.1 ∈ Vbar) := by
    ext e; simp [and_comm]
  rw [hand1, hand2] at hsplit2
  linarith

/-- Unified core lemma proving all sharp forms of the outgoing routing fraction lower bound. -/
private theorem lemma_l1_core {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : ∀ γ, 0 ≤ z γ)
    {Ebar : Finset (Link Q)} (hE : Ebar.Nonempty) {B : ℝ}
    (hBV : (Fintype.card V : ℝ) ≤ B)
    (hdeg : (∀ γ, 0 < z γ) ∨ ∀ v : V, ((outLinks Q v).card : ℝ) ≤ B) :
    B⁻¹ ≤ Ebar.sup' hE (fun j ↦ 1 - ∑ i ∈ Ebar.filter (fun e ↦ e.1 = j.2.1),
      localChoice Q o d z i) := by
  have hVpos : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨o⟩
  have hB1 : 1 ≤ B := hVpos.trans hBV
  have hBpos : 0 < B := zero_lt_one.trans_le hB1
  let Vbar : Finset V := Ebar.image fun j ↦ j.2.1
  let g : Link Q → ℝ := fun j ↦
    1 - ∑ i ∈ Ebar.filter (fun e ↦ e.1 = j.2.1), localChoice Q o d z i
  by_cases hd : d ∈ Vbar
  · obtain ⟨j, hj, hjd⟩ := Finset.mem_image.1 hd
    have hgj : g j = 1 := by
      dsimp only [g]
      rw [hjd, sum_filter_fst_eq_sink_localChoice o d z Ebar, sub_zero]
    calc B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB1
      _ = g j := hgj.symm
      _ ≤ Ebar.sup' hE g := Finset.le_sup' g hj
  · have ho : o ∉ Vbar := by
      intro ho_mem
      obtain ⟨j, _, hjo⟩ := Finset.mem_image.1 ho_mem
      exact IsTrafficNetwork.snd_ne_source (o := o) (d := d) j hjo
    have hv_compl : ∀ v ∈ Vbar,
        ∑ i ∈ (outLinks Q v).filter (fun e ↦ e ∉ Ebar), localChoice Q o d z i ≤
          Ebar.sup' hE g := by
      intro v hv
      obtain ⟨j, hj_mem, hjv⟩ := Finset.mem_image.1 hv
      have hvd : v ≠ d := fun h ↦ hd (h ▸ hv)
      have hne_out : (outLinks Q v).Nonempty :=
        outLinks_nonempty_of_ne_sink (o := o) hvd (Or.inr ⟨j, Or.inr hjv⟩)
      have hsum1 : ∑ i ∈ outLinks Q v, localChoice Q o d z i = 1 :=
        sum_outLinks_localChoice z hne_out
      have hsplit := Finset.sum_filter_add_sum_filter_not (outLinks Q v)
        (fun e : Link Q ↦ e ∈ Ebar) (fun i ↦ localChoice Q o d z i)
      have hfilt_eq : (outLinks Q v).filter (fun e ↦ e ∈ Ebar) =
          Ebar.filter (fun e ↦ e.1 = v) := by
        ext e; simp [and_comm]
      have hval : ∑ i ∈ (outLinks Q v).filter (fun e ↦ e ∉ Ebar), localChoice Q o d z i = g j := by
        dsimp only [g]
        rw [hjv, ← hfilt_eq]
        linarith
      exact hval.trans_le (Finset.le_sup' g hj_mem)
    let α := ∑ e ∈ Finset.univ.filter (fun e : Link Q ↦ e.1 ∉ Vbar ∧ e.2.1 ∈ Vbar),
      eqFlow Q o d z e
    have hα_nn : 0 ≤ α := Finset.sum_nonneg fun e _ ↦ eqFlow_nonneg hz e
    rcases eq_or_lt_of_le hα_nn with hα0 | hα_pos
    · rcases hdeg with hz_pos | hcard_le
      · obtain ⟨j₀, hj₀⟩ := id hE
        obtain ⟨γ₀, hγ₀⟩ := IsTrafficNetwork.everyLinkOnPath (Q := Q) (o := o) (d := d) j₀
        have hj₀_vert : j₀.2.1 ∈ γ₀.1.vertices := by
          rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
          exact List.mem_cons_of_mem _ (List.mem_map_of_mem hγ₀)
        obtain ⟨e₀, he₀_arr, he₀1, he₀2⟩ := exists_entering_arrow_of_mem_vertices γ₀ ho hj₀_vert
          (Finset.mem_image_of_mem _ hj₀)
        have he₀_pos : 0 < eqFlow Q o d z e₀ := by
          rw [eqFlow_apply_eq_sum_filter]
          exact (hz_pos γ₀).trans_le (Finset.single_le_sum (fun γ _ ↦ (hz_pos γ).le)
            (Finset.mem_filter.2 ⟨Finset.mem_univ γ₀, he₀_arr⟩))
        have he₀_le : eqFlow Q o d z e₀ ≤ α :=
          Finset.single_le_sum (fun e _ ↦ eqFlow_nonneg hz e)
            (Finset.mem_filter.2 ⟨Finset.mem_univ e₀, he₀1, he₀2⟩)
        linarith
      · obtain ⟨j₀, hj₀⟩ := id hE
        obtain ⟨γ₀, hγ₀⟩ := IsTrafficNetwork.everyLinkOnPath (Q := Q) (o := o) (d := d) j₀
        rcases j₀ with ⟨u₀, w₀, a₀⟩
        obtain ⟨_, p₂, -⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows hγ₀
        have hw₀_bar : w₀ ∈ Vbar := Finset.mem_image_of_mem (fun j : Link Q ↦ j.2.1) hj₀
        obtain ⟨x, y, e_star, _, hx_bar, hy_not⟩ :=
          TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem (C := (Vbar : Set V)) p₂
            (by simpa using hw₀_bar) (by simpa using hd)
        have hx_vbar : x ∈ Vbar := by simpa using hx_bar
        have hy_nvbar : y ∉ Vbar := by simpa using hy_not
        let estar : Link Q := ⟨x, y, e_star⟩
        have hestar_not : estar ∉ Ebar := fun hmem ↦
          hy_nvbar (Finset.mem_image_of_mem (fun j : Link Q ↦ j.2.1) hmem)
        have hfx_le : ∑ e ∈ outLinks Q x, eqFlow Q o d z e ≤ α :=
          sum_outLinks_eqFlow_le_inflow_Vbar hz ho hd hx_vbar
        have hfx0 : ∑ e ∈ outLinks Q x, eqFlow Q o d z e = 0 :=
          le_antisymm (hfx_le.trans_eq hα0.symm) (Finset.sum_nonneg fun e _ ↦ eqFlow_nonneg hz e)
        have hG_estar : localChoice Q o d z estar = ((outLinks Q x).card : ℝ)⁻¹ :=
          localChoice_of_not_pos (by
            change ¬ 0 < ∑ e ∈ outLinks Q x, eqFlow Q o d z e
            rw [hfx0]
            exact lt_irrefl 0)
        have hestar_mem : estar ∈ (outLinks Q x).filter (fun e ↦ e ∉ Ebar) :=
          Finset.mem_filter.2 ⟨mem_outLinks_iff.2 rfl, hestar_not⟩
        have hcard_pos : 0 < ((outLinks Q x).card : ℝ) := by
          exact_mod_cast Finset.card_pos.2 ⟨estar, mem_outLinks_iff.2 rfl⟩
        calc B⁻¹ ≤ ((outLinks Q x).card : ℝ)⁻¹ := inv_anti₀ hcard_pos (hcard_le x)
          _ = localChoice Q o d z estar := hG_estar.symm
          _ ≤ ∑ i ∈ (outLinks Q x).filter (fun e ↦ e ∉ Ebar), localChoice Q o d z i :=
              Finset.single_le_sum (fun i _ ↦ localChoice_nonneg hz i) hestar_mem
          _ ≤ Ebar.sup' hE g := hv_compl x hx_vbar
    · have hout_eq : α = ∑ e ∈ Finset.univ.filter (fun e : Link Q ↦ e.1 ∈ Vbar ∧ e.2.1 ∉ Vbar),
          eqFlow Q o d z e := inflow_Vbar_eq_outflow_Vbar hz ho hd
      have hout_le : ∑ e ∈ Finset.univ.filter (fun e : Link Q ↦ e.1 ∈ Vbar ∧ e.2.1 ∉ Vbar),
            eqFlow Q o d z e ≤
          ∑ v ∈ Vbar, ∑ i ∈ (outLinks Q v).filter (fun e ↦ e ∉ Ebar), eqFlow Q o d z i := by
        have hpart : (∑ v ∈ Vbar, ∑ i ∈ (outLinks Q v).filter (fun e ↦ e ∉ Ebar),
              eqFlow Q o d z i) =
            ∑ i ∈ Finset.univ.filter (fun e : Link Q ↦ e.1 ∈ Vbar ∧ e ∉ Ebar),
              eqFlow Q o d z i := by
          simp only [outLinks_def, Finset.filter_filter, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          by_cases h1 : e.1 ∈ Vbar <;> by_cases h2 : e ∉ Ebar <;> simp [h1, h2]
        rw [hpart]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) fun e _ _ ↦ eqFlow_nonneg hz e
        obtain ⟨_, he1, he2⟩ := Finset.mem_filter.1 he
        exact Finset.mem_filter.2 ⟨Finset.mem_univ e, he1, fun hmem ↦
          he2 (Finset.mem_image_of_mem (fun j : Link Q ↦ j.2.1) hmem)⟩
      have hfactor : ∀ v ∈ Vbar,
          ∑ i ∈ (outLinks Q v).filter (fun e ↦ e ∉ Ebar), eqFlow Q o d z i ≤
            α * ∑ i ∈ (outLinks Q v).filter (fun e ↦ e ∉ Ebar), localChoice Q o d z i := by
        intro v hv
        have heq : ∑ i ∈ (outLinks Q v).filter (fun e ↦ e ∉ Ebar), eqFlow Q o d z i =
            (∑ k ∈ outLinks Q v, eqFlow Q o d z k) *
              ∑ i ∈ (outLinks Q v).filter (fun e ↦ e ∉ Ebar), localChoice Q o d z i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiv : i.1 = v := mem_outLinks_iff.1 (Finset.mem_filter.1 hi).1
          rw [mul_comm, ← hiv]
          exact (mul_sum_outLinks_localChoice_eq_eqFlow hz i).symm
        rw [heq]
        exact mul_le_mul_of_nonneg_right (sum_outLinks_eqFlow_le_inflow_Vbar hz ho hd hv)
          (Finset.sum_nonneg fun i _ ↦ localChoice_nonneg hz i)
      have hα_le : α ≤ α * ∑ v ∈ Vbar,
          ∑ i ∈ (outLinks Q v).filter (fun e ↦ e ∉ Ebar), localChoice Q o d z i := by
        calc α ≤ ∑ v ∈ Vbar, ∑ i ∈ (outLinks Q v).filter (fun e ↦ e ∉ Ebar), eqFlow Q o d z i :=
              hout_eq.trans_le hout_le
          _ ≤ ∑ v ∈ Vbar, α * ∑ i ∈ (outLinks Q v).filter (fun e ↦ e ∉ Ebar),
                localChoice Q o d z i := Finset.sum_le_sum hfactor
          _ = α * ∑ v ∈ Vbar, ∑ i ∈ (outLinks Q v).filter (fun e ↦ e ∉ Ebar),
                localChoice Q o d z i := (Finset.mul_sum _ _ _).symm
      have hone_le : 1 ≤ ∑ v ∈ Vbar,
          ∑ i ∈ (outLinks Q v).filter (fun e ↦ e ∉ Ebar), localChoice Q o d z i :=
        le_of_mul_le_mul_left (by simpa using hα_le) hα_pos
      have hsup_nn : 0 ≤ Ebar.sup' hE g := by
        obtain ⟨j₀, hj₀⟩ := hE
        exact (Finset.sum_nonneg fun i _ ↦ localChoice_nonneg hz i).trans
          (hv_compl j₀.2.1 (Finset.mem_image_of_mem _ hj₀))
      have hmul_le : 1 ≤ B * Ebar.sup' hE g := by
        calc (1 : ℝ)
            ≤ ∑ v ∈ Vbar, ∑ i ∈ (outLinks Q v).filter (fun e ↦ e ∉ Ebar),
                localChoice Q o d z i := hone_le
          _ ≤ ∑ _v ∈ Vbar, Ebar.sup' hE g := Finset.sum_le_sum hv_compl
          _ = (Vbar.card : ℝ) * Ebar.sup' hE g := by simp [nsmul_eq_mul]
          _ ≤ (Fintype.card V : ℝ) * Ebar.sup' hE g :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ Vbar)) hsup_nn
          _ ≤ B * Ebar.sup' hE g := mul_le_mul_of_nonneg_right hBV hsup_nn
      exact (inv_le_iff_one_le_mul₀' hBpos).2 hmul_le

/-- **Lemma 2 (label: `lemma:l1`, label: `valorecostante`, label: `maxv`, Eq. (35))**: for
strictly positive path preferences `∀ γ, 0 < z γ`, every nonempty link subset `Ebar` contains a
link `j` whose downstream fraction outside `Ebar` is at least `|V|⁻¹`. -/
theorem lemma_l1_of_pos {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : ∀ γ, 0 < z γ)
    {Ebar : Finset (Link Q)} (hE : Ebar.Nonempty) :
    (Fintype.card V : ℝ)⁻¹ ≤ Ebar.sup' hE (fun j ↦
      1 - ∑ i ∈ Ebar.filter (fun e ↦ e.1 = j.2.1), localChoice Q o d z i) :=
  lemma_l1_core (fun γ ↦ (hz γ).le) hE le_rfl (Or.inl hz)

/-- **Lemma 2 (label: `lemma:l1`, open path preferences)**: specialization of `lemma_l1_of_pos`
to `z ∈ openPathPrefs Q C o d lam`. -/
theorem lemma_l1_openPathPrefs {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {C : Link Q → ℝ≥0∞} {o d : V}
    [IsTrafficNetwork Q o d] {lam : ℝ}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ openPathPrefs Q C o d lam)
    {Ebar : Finset (Link Q)} (hE : Ebar.Nonempty) :
    (Fintype.card V : ℝ)⁻¹ ≤ Ebar.sup' hE (fun j ↦
      1 - ∑ i ∈ Ebar.filter (fun e ↦ e.1 = j.2.1), localChoice Q o d z i) :=
  lemma_l1_of_pos ((mem_openPathPrefs_iff Q C o d lam z).1 hz).2 hE

/-- **Lemma 2 (label: `lemma:l1`, simple graph)**: on any simple traffic network
(`∀ u v, Subsingleton (Q u v)`), the exact `|V|⁻¹` bound holds for all nonnegative path preferences
`∀ γ, 0 ≤ z γ` (including `lam = 0` and boundary points). -/
theorem lemma_l1_simple {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] [∀ u v, Subsingleton (Q u v)]
    {o d : V} [IsTrafficNetwork Q o d]
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : ∀ γ, 0 ≤ z γ)
    {Ebar : Finset (Link Q)} (hE : Ebar.Nonempty) :
    (Fintype.card V : ℝ)⁻¹ ≤ Ebar.sup' hE (fun j ↦
      1 - ∑ i ∈ Ebar.filter (fun e ↦ e.1 = j.2.1), localChoice Q o d z i) :=
  lemma_l1_core hz hE le_rfl (Or.inr fun v ↦
    Nat.cast_le.2 (card_outLinks_le_card_of_subsingleton (o := o) (d := d) v))

/-- **Lemma 2 (label: `lemma:l1`, multigraph)**: unconditional bound on arbitrary multigraph
traffic networks for all nonnegative path preferences `∀ γ, 0 ≤ z γ`: the maximum downstream
fraction outside `Ebar` is at least `(max (Fintype.card V) (Fintype.card (Link Q)) : ℝ)⁻¹`. -/
theorem lemma_l1_multigraph {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : ∀ γ, 0 ≤ z γ)
    {Ebar : Finset (Link Q)} (hE : Ebar.Nonempty) :
    (max (Fintype.card V) (Fintype.card (Link Q)) : ℝ)⁻¹ ≤ Ebar.sup' hE (fun j ↦
      1 - ∑ i ∈ Ebar.filter (fun e ↦ e.1 = j.2.1), localChoice Q o d z i) :=
  lemma_l1_core hz hE (le_max_left _ _) (Or.inr fun v ↦
    (Nat.cast_le.2 (card_outLinks_le_card_link v)).trans (le_max_right _ _))

/-- **Lemma 2 (label: `lemma:l1`)**: specialization of `lemma_l1_multigraph` to
`z ∈ pathSimplex Q o d lam`. -/
theorem lemma_l1_pathSimplex {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ pathSimplex Q o d lam)
    {Ebar : Finset (Link Q)} (hE : Ebar.Nonempty) :
    (max (Fintype.card V) (Fintype.card (Link Q)) : ℝ)⁻¹ ≤ Ebar.sup' hE (fun j ↦
      1 - ∑ i ∈ Ebar.filter (fun e ↦ e.1 = j.2.1), localChoice Q o d z i) :=
  lemma_l1_multigraph ((mem_pathSimplex_iff Q o d lam z).1 hz).1 hE

end PositiveOutgoingBound

/-! ### 3. Acyclic Traffic Networks, Downstream Reachability Weights, and Upstream Rank -/

section AcyclicNetworks

variable {V : Type*}

/-- A directed multigraph `Q` is acyclic when the only closed walk at any vertex is trivial. -/
class IsAcyclicNetwork (Q : V → V → Type*) : Prop where
  /-- Every closed walk `p : ArrowWalk Q v v` equals `ArrowWalk.nil v`. -/
  acyclic : ∀ v : V, ∀ p : TauCeti.ArrowWalk Q v v, p = .nil v

private theorem exists_walk_of_mem_vertices {Q : V → V → Type*} {u v x : V}
    (p : TauCeti.ArrowWalk Q u v) (hx : x ∈ p.vertices) :
    Nonempty (TauCeti.ArrowWalk Q x v) := by
  induction p with
  | nil =>
    simp only [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hx
    subst hx; exact ⟨.nil _⟩
  | cons q a ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with hq | rfl
    · obtain ⟨r⟩ := ih hq; exact ⟨r.cons a⟩
    · exact ⟨.nil _⟩

/-- In an acyclic network, every directed walk `p : ArrowWalk Q u v` is a simple path. -/
theorem IsAcyclicNetwork.isPath {Q : V → V → Type*} [IsAcyclicNetwork Q] {u v : V}
    (p : TauCeti.ArrowWalk Q u v) : p.IsPath := by
  induction p with
  | nil => exact TauCeti.ArrowWalk.isPath_nil u
  | cons q a ih =>
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.nodup_append]
    refine ⟨(TauCeti.ArrowWalk.isPath_def q).1 ih, List.nodup_singleton _, fun x hx y hy ↦ ?_⟩
    rw [List.mem_singleton] at hy; subst hy
    intro hxw; subst hxw
    obtain ⟨r⟩ := exists_walk_of_mem_vertices q hx
    have harr := congrArg TauCeti.ArrowWalk.arrows (IsAcyclicNetwork.acyclic (Q := Q) x (r.cons a))
    simp at harr

/-- In a finite acyclic network, every directed walk has length `< Fintype.card V`. -/
theorem IsAcyclicNetwork.length_lt_card {Q : V → V → Type*} [Fintype V] [IsAcyclicNetwork Q]
    {u v : V} (p : TauCeti.ArrowWalk Q u v) : p.length < Fintype.card V := by
  have hnodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).1 (IsAcyclicNetwork.isPath p)
  have hcard : p.vertices.length ≤ Fintype.card V := by classical exact hnodup.length_le_card
  have hvlen : p.vertices.length = p.length + 1 := by
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
      TauCeti.ArrowWalk.length_arrows]
  omega

private lemma natCard_subtype_eq_card_filter {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] : Nat.card {x : α // P x} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Downstream reachability weight `1 + Nat.card {w : V // Nonempty (ArrowWalk Q e.2.1 w)}`. -/
noncomputable def dagWeight (Q : V → V → Type*) (e : Link Q) : ℝ :=
  (1 + Nat.card {w : V // Nonempty (TauCeti.ArrowWalk Q e.2.1 w)} : ℝ)

/-- Definitional expansion of `dagWeight`. -/
theorem dagWeight_def (Q : V → V → Type*) (e : Link Q) :
    dagWeight Q e = (1 + Nat.card {w : V // Nonempty (TauCeti.ArrowWalk Q e.2.1 w)} : ℝ) :=
  by rfl

/-- Every link in a finite network has `dagWeight Q e ≥ 2` (`e.2.1` reaches itself by `.nil`). -/
theorem two_le_dagWeight {Q : V → V → Type*} [Finite V] (e : Link Q) : 2 ≤ dagWeight Q e := by
  classical
  cases nonempty_fintype V
  rw [dagWeight_def, natCard_subtype_eq_card_filter]
  have hpos : 1 ≤ (Finset.univ.filter (fun w : V ↦ Nonempty (TauCeti.ArrowWalk Q e.2.1 w))).card :=
    Finset.card_pos.2 ⟨e.2.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨.nil e.2.1⟩⟩⟩
  exact_mod_cast Nat.add_le_add_left hpos 1

/-- Every link in a finite network has `1 ≤ dagWeight Q e`. -/
theorem one_le_dagWeight {Q : V → V → Type*} [Finite V] (e : Link Q) : 1 ≤ dagWeight Q e :=
  (by norm_num : (1 : ℝ) ≤ 2).trans (two_le_dagWeight e)

/-- Every link in a finite network has `dagWeight Q e ≤ Fintype.card V + 1`. -/
theorem dagWeight_le_card_add_one {Q : V → V → Type*} [Fintype V] (e : Link Q) :
    dagWeight Q e ≤ (Fintype.card V : ℝ) + 1 := by
  classical
  rw [dagWeight_def, natCard_subtype_eq_card_filter]
  have hcast : ((Finset.univ.filter
      (fun w : V ↦ Nonempty (TauCeti.ArrowWalk Q e.2.1 w))).card : ℝ) ≤ Fintype.card V :=
    Nat.cast_le.2 (Finset.card_le_univ _)
  linarith

/-- Along any outgoing link `i ∈ outLinks Q j.2.1` in a DAG, `dagWeight` decreases by `≥ 1`. -/
theorem dagWeight_add_one_le_of_mem_outLinks {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [IsAcyclicNetwork Q] {j i : Link Q} (hi : i ∈ outLinks Q j.2.1) :
    dagWeight Q i + 1 ≤ dagWeight Q j := by
  classical
  rcases i with ⟨v₀, u, a⟩
  have hv₀ : v₀ = j.2.1 := mem_outLinks_iff.1 hi
  subst hv₀
  let Ru := Finset.univ.filter (fun w : V ↦ Nonempty (TauCeti.ArrowWalk Q u w))
  let Rj := Finset.univ.filter (fun w : V ↦ Nonempty (TauCeti.ArrowWalk Q j.2.1 w))
  have hsub : Ru ⊆ Rj := fun w hw ↦ by
    obtain ⟨_, ⟨p⟩⟩ := Finset.mem_filter.1 hw
    exact Finset.mem_filter.2 ⟨Finset.mem_univ w, ⟨((TauCeti.ArrowWalk.nil j.2.1).cons a).comp p⟩⟩
  have hj_not : j.2.1 ∉ Ru := fun hmem ↦ by
    obtain ⟨_, ⟨p⟩⟩ := Finset.mem_filter.1 hmem
    have harr := congrArg TauCeti.ArrowWalk.arrows
      (IsAcyclicNetwork.acyclic (Q := Q) j.2.1 (((TauCeti.ArrowWalk.nil j.2.1).cons a).comp p))
    simp at harr
  have hcard : Ru.card + 1 ≤ Rj.card :=
    (Finset.card_insert_of_notMem hj_not).symm.trans_le (Finset.card_le_card
      (Finset.insert_subset (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨.nil j.2.1⟩⟩) hsub))
  rw [dagWeight_def, dagWeight_def, natCard_subtype_eq_card_filter, natCard_subtype_eq_card_filter]
  have hcast : (Ru.card : ℝ) + 1 ≤ (Rj.card : ℝ) := by exact_mod_cast hcard
  linarith

/-- Uniform M-matrix margin `1 ≤ dagWeight Q j - ∑ i ∈ outLinks Q j.2.1, G_i(z) dagWeight Q i`
across all `z ≥ 0` on an acyclic traffic network. -/
theorem one_le_dagWeight_sub_sum_outLinks {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    [IsAcyclicNetwork Q] {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : ∀ γ, 0 ≤ z γ)
    (j : Link Q) :
    1 ≤ dagWeight Q j - ∑ i ∈ outLinks Q j.2.1, localChoice Q o d z i * dagWeight Q i := by
  by_cases hjd : j.2.1 = d
  · rw [hjd, outLinks_sink_eq_empty (o := o) (d := d), Finset.sum_empty, sub_zero]
    exact one_le_dagWeight j
  · have hne := outLinks_nonempty_of_ne_sink (o := o) hjd (Or.inr ⟨j, Or.inr rfl⟩)
    have hle : ∑ i ∈ outLinks Q j.2.1, localChoice Q o d z i * dagWeight Q i ≤
        dagWeight Q j - 1 := by
      calc ∑ i ∈ outLinks Q j.2.1, localChoice Q o d z i * dagWeight Q i
          ≤ ∑ i ∈ outLinks Q j.2.1, localChoice Q o d z i * (dagWeight Q j - 1) :=
            Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
              (by linarith [dagWeight_add_one_le_of_mem_outLinks hi]) (localChoice_nonneg hz i)
        _ = (∑ i ∈ outLinks Q j.2.1, localChoice Q o d z i) * (dagWeight Q j - 1) :=
            (Finset.sum_mul _ _ _).symm
        _ = dagWeight Q j - 1 := by rw [sum_outLinks_localChoice z hne, one_mul]
    linarith

/-- Upstream vertex rank `Nat.card {u : V // Nonempty (ArrowWalk Q u v)}`. -/
noncomputable def upstreamRank (Q : V → V → Type*) (v : V) : ℕ :=
  Nat.card {u : V // Nonempty (TauCeti.ArrowWalk Q u v)}

/-- Definitional expansion of `upstreamRank`. -/
theorem upstreamRank_def (Q : V → V → Type*) (v : V) :
    upstreamRank Q v = Nat.card {u : V // Nonempty (TauCeti.ArrowWalk Q u v)} :=
  by rfl

/-- In an acyclic network, every `j ∈ inLinks Q v` has `upstreamRank Q j.1 < upstreamRank Q v`. -/
theorem upstreamRank_lt_of_mem_inLinks {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [IsAcyclicNetwork Q] {v : V} {j : Link Q} (hj : j ∈ inLinks Q v) :
    upstreamRank Q j.1 < upstreamRank Q v := by
  classical
  rcases j with ⟨w, v₀, a⟩
  have hv₀ : v = v₀ := (mem_inLinks_iff.1 hj).symm
  subst hv₀
  let Uw := Finset.univ.filter (fun u : V ↦ Nonempty (TauCeti.ArrowWalk Q u w))
  let Uv := Finset.univ.filter (fun u : V ↦ Nonempty (TauCeti.ArrowWalk Q u v))
  have hsub : Uw ⊆ Uv := fun u hu ↦ by
    obtain ⟨_, ⟨p⟩⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_filter.2 ⟨Finset.mem_univ u, ⟨p.cons a⟩⟩
  have hv_not : v ∉ Uw := fun hmem ↦ by
    obtain ⟨_, ⟨p⟩⟩ := Finset.mem_filter.1 hmem
    have harr := congrArg TauCeti.ArrowWalk.arrows (IsAcyclicNetwork.acyclic (Q := Q) v (p.cons a))
    simp at harr
  rw [upstreamRank_def, upstreamRank_def, natCard_subtype_eq_card_filter,
    natCard_subtype_eq_card_filter]
  exact Finset.card_lt_card
    ⟨hsub, fun hss ↦ hv_not (hss (Finset.mem_filter.2 ⟨Finset.mem_univ v, ⟨.nil v⟩⟩))⟩

end AcyclicNetworks

end Papers.arxiv_1902_00946
