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

public import Papers.arxiv_1902_00946.FastDynamics
public import Papers.arxiv_1902_00946.MarginalCost

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Concrete Benchmark Networks, Braess Social Optimum, and Constant-Toll Non-Robustness

This module formalizes the four-node cyclic example network (`Ex1Q`), the four-node Braess
simulation network (`BraessQ`) together with its acyclicity, min-cut capacity, and closed-form
social optimum flow, and the two-link parallel multigraph (`Parallel2Q`) demonstrating the
lack of robustness of precomputed constant marginal cost tolls under throughput shifts, from
Giacomo Como and Rosario Maggistro, *Distributed Dynamic Pricing of Multiscale Transportation
Networks* (`arXiv:1902.00946`), under standard Lean axioms.

## Main declarations

* **Cyclic four-node benchmark (`Ex1Q`)**:
  `Papers.arxiv_1902_00946.Ex1Q`, `Papers.arxiv_1902_00946.instIsTrafficNetworkEx1Q`,
  `Papers.arxiv_1902_00946.card_simplePath_ex1Q`, `Papers.arxiv_1902_00946.ex1Cycle`,
  `Papers.arxiv_1902_00946.isCycle_ex1Cycle`,
  `Papers.arxiv_1902_00946.not_isAcyclicNetwork_ex1Q`,
  `Papers.arxiv_1902_00946.ex1Cap`, `Papers.arxiv_1902_00946.minCutCapacity_ex1Q`.
* **Braess simulation benchmark (`BraessQ`) and exact social optimum**:
  `Papers.arxiv_1902_00946.BraessQ`, `Papers.arxiv_1902_00946.instIsTrafficNetworkBraessQ`,
  `Papers.arxiv_1902_00946.instIsAcyclicNetworkBraessQ`,
  `Papers.arxiv_1902_00946.card_simplePath_braessQ`,
  `Papers.arxiv_1902_00946.minCutCapacity_braessQ_expFlowDensity`,
  `Papers.arxiv_1902_00946.minCutCapacity_braessQ_expFlowDensity_two`,
  `Papers.arxiv_1902_00946.latencyReal_add_marginalCostTollLink_expFlowDensity`,
  `Papers.arxiv_1902_00946.braessOptPathPref`, `Papers.arxiv_1902_00946.braessOptFlow`,
  `Papers.arxiv_1902_00946.socialOptimum_braessQ_expFlowDensity_two`,
  `Papers.arxiv_1902_00946.wardropEq_marginalCost_braessQ_expFlowDensity_two`.
* **Parallel two-link multigraph (`Parallel2Q`) and constant-toll non-robustness**:
  `Papers.arxiv_1902_00946.Parallel2Q`,
  `Papers.arxiv_1902_00946.instIsTrafficNetworkParallel2Q`,
  `Papers.arxiv_1902_00946.instIsAcyclicNetworkParallel2Q`,
  `Papers.arxiv_1902_00946.asymParFlowDensity`,
  `Papers.arxiv_1902_00946.socialOptimum_parallel2Q_asymParFlowDensity_one`,
  `Papers.arxiv_1902_00946.socialOptimum_parallel2Q_asymParFlowDensity_two`,
  `Papers.arxiv_1902_00946.wardropEq_constMarginalTollLink_parallel2Q_ne_socialOptimum`,
  `Papers.arxiv_1902_00946.wardropEq_marginalCostTollLink_parallel2Q_eq_socialOptimum`.

## Source correspondence

Formalized from `tolls_TAC_rev_2_submitted_Arxiv.tex`
(`arXiv:1902.00946`):
* Section II, Example 1 (Figure 1, Eq. (11), lines 737–786):
  `Ex1Q`, `instIsTrafficNetworkEx1Q`, `card_simplePath_ex1Q`, `isCycle_ex1Cycle`,
  `not_isAcyclicNetwork_ex1Q`, `ex1Cap`, `minCutCapacity_ex1Q`.
* Section III, Remark 4 (Eq. (30), lines 1194–1204):
  `Parallel2Q`, `asymParFlowDensity`,
  `wardropEq_constMarginalTollLink_parallel2Q_ne_socialOptimum`,
  `wardropEq_marginalCostTollLink_parallel2Q_eq_socialOptimum`.
* Section VI, Figure 5 and simulation system optimum (lines 1708–1766): `BraessQ`,
  `instIsTrafficNetworkBraessQ`, `instIsAcyclicNetworkBraessQ`, `card_simplePath_braessQ`,
  `minCutCapacity_braessQ_expFlowDensity`, `braessOptFlow`,
  `socialOptimum_braessQ_expFlowDensity_two`,
  `wardropEq_marginalCost_braessQ_expFlowDensity_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1902_00946

open Finset
open scoped ENNReal

/-! ### 1. Cyclic Four-Node and Braess Four-Node Benchmark Topologies -/

section ConcreteNetworks

/-- Helper to bound the length of a simple path's vertex list in `Fin 4` and extract its
first/last vertices. -/
private theorem simplePath_fin4_props {Q : Fin 4 → Fin 4 → Type} (γ : TauCeti.SimplePath Q 0 3) :
    γ.1.vertices.Nodup ∧ γ.1.vertices.length ≤ 4 ∧
      γ.1.vertices.head? = some 0 ∧ γ.1.vertices.getLast? = some 3 := by
  have hnd : γ.1.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def γ.1).1 γ.2
  exact ⟨hnd, by simpa using hnd.length_le_card,
    @Quiver.Path.vertices_head? (Fin 4) ⟨Q⟩ 0 3 γ.1, γ.1.vertices_getLast?⟩

/-- **Example 1 (label: `exemplegraph`, Figure 1)**: arrow family for the four-node cyclic
example network (`0 → 1`, `0 → 2`, `1 → 2`, `2 → 1`, `1 → 3`, `2 → 3`), with vertices
`o = 0, a = 1, b = 2, d = 3`. -/
@[expose] def Ex1Q (u v : Fin 4) : Type :=
  PLift ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
    (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3))

/-- Each arrow fiber of `Ex1Q` is a subsingleton. -/
instance instSubsingletonEx1Q (u v : Fin 4) : Subsingleton (Ex1Q u v) := by
  unfold Ex1Q; infer_instance

/-- Decidable equality on arrow fibers of `Ex1Q`. -/
instance instDecidableEqEx1Q (u v : Fin 4) : DecidableEq (Ex1Q u v) :=
  fun a b ↦ isTrue (Subsingleton.elim a b)

/-- Each arrow fiber of `Ex1Q` is finite. -/
instance instFintypeEx1Q (u v : Fin 4) : Fintype (Ex1Q u v) := by
  unfold Ex1Q; infer_instance

/-- Link `0 → 1` in `Ex1Q`. -/
def ex1Link01 : Ex1Q 0 1 := ⟨by decide⟩
/-- Link `0 → 2` in `Ex1Q`. -/
def ex1Link02 : Ex1Q 0 2 := ⟨by decide⟩
/-- Link `1 → 2` in `Ex1Q`. -/
def ex1Link12 : Ex1Q 1 2 := ⟨by decide⟩
/-- Link `2 → 1` in `Ex1Q`. -/
def ex1Link21 : Ex1Q 2 1 := ⟨by decide⟩
/-- Link `1 → 3` in `Ex1Q`. -/
def ex1Link13 : Ex1Q 1 3 := ⟨by decide⟩
/-- Link `2 → 3` in `Ex1Q`. -/
def ex1Link23 : Ex1Q 2 3 := ⟨by decide⟩

/-- Simple path `0 → 1 → 3` in `Ex1Q`. -/
def ex1Path1 : TauCeti.SimplePath Ex1Q 0 3 :=
  ⟨((TauCeti.ArrowWalk.nil 0).cons ex1Link01).cons ex1Link13, by
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]; decide⟩

/-- Simple path `0 → 2 → 3` in `Ex1Q`. -/
def ex1Path2 : TauCeti.SimplePath Ex1Q 0 3 :=
  ⟨((TauCeti.ArrowWalk.nil 0).cons ex1Link02).cons ex1Link23, by
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]; decide⟩

/-- Simple path `0 → 1 → 2 → 3` in `Ex1Q`. -/
def ex1Path3 : TauCeti.SimplePath Ex1Q 0 3 :=
  ⟨(((TauCeti.ArrowWalk.nil 0).cons ex1Link01).cons ex1Link12).cons ex1Link23, by
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_nil]; decide⟩

/-- Simple path `0 → 2 → 1 → 3` in `Ex1Q`. -/
def ex1Path4 : TauCeti.SimplePath Ex1Q 0 3 :=
  ⟨(((TauCeti.ArrowWalk.nil 0).cons ex1Link02).cons ex1Link21).cons ex1Link13, by
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_nil]; decide⟩

/-- The cyclic four-node network `Ex1Q` is a valid traffic network with origin `0` and
destination `3`. -/
instance instIsTrafficNetworkEx1Q : IsTrafficNetwork Ex1Q 0 3 where
  loopFree v := ⟨fun a ↦ by have h := a.down; fin_cases v <;> simp at h⟩
  ne := by decide
  reachable := ⟨ex1Path1⟩
  everyLinkOnPath e := by
    rcases e with ⟨u, v, a⟩
    have h := a.down
    fin_cases u <;> fin_cases v <;> simp at h
    · exact ⟨ex1Path1, by rw [Subsingleton.elim a ex1Link01]; simp [ex1Path1]⟩
    · exact ⟨ex1Path2, by rw [Subsingleton.elim a ex1Link02]; simp [ex1Path2]⟩
    · exact ⟨ex1Path3, by rw [Subsingleton.elim a ex1Link12]; simp [ex1Path3]⟩
    · exact ⟨ex1Path1, by rw [Subsingleton.elim a ex1Link13]; simp [ex1Path1]⟩
    · exact ⟨ex1Path4, by rw [Subsingleton.elim a ex1Link21]; simp [ex1Path4]⟩
    · exact ⟨ex1Path2, by rw [Subsingleton.elim a ex1Link23]; simp [ex1Path2]⟩

/-- Exhaustive enumeration of the four simple `0`–`3` paths in `Ex1Q`. -/
theorem ex1_simplePath_cases (γ : TauCeti.SimplePath Ex1Q 0 3) :
    γ = ex1Path1 ∨ γ = ex1Path2 ∨ γ = ex1Path3 ∨ γ = ex1Path4 := by
  obtain ⟨hnd, hlen, hhd, hlst⟩ := simplePath_fin4_props γ
  have hch : γ.1.vertices.IsChain (fun a b ↦ Nonempty (Ex1Q a b)) := γ.1.isChain_vertices
  have inj : ∀ p : TauCeti.SimplePath Ex1Q 0 3, γ.1.vertices = p.1.vertices → γ = p :=
    fun p hp ↦ Subtype.ext (TauCeti.ArrowWalk.vertices_injective hp)
  have hv1 : ex1Path1.1.vertices = [0, 1, 3] := rfl
  have hv2 : ex1Path2.1.vertices = [0, 2, 3] := rfl
  have hv3 : ex1Path3.1.vertices = [0, 1, 2, 3] := rfl
  have hv4 : ex1Path4.1.vertices = [0, 2, 1, 3] := rfl
  rcases hlist : γ.1.vertices with _ | ⟨v0, t⟩
  · simp [hlist] at hhd
  · rw [hlist] at hhd hlst hnd hlen hch
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩⟩
    · simp at hlst
    · simp only [List.getLast?_cons, List.getLast?_nil, Option.some.injEq] at hlst
      subst hlst
      rw [List.isChain_cons_cons] at hch
      exact absurd hch.1.some.down (by decide)
    · simp only [List.getLast?_cons, Option.some.injEq] at hlst
      subst hlst
      fin_cases a
      · simp at hnd
      · exact Or.inl (inj ex1Path1 (by rw [hlist, hv1]; rfl))
      · exact Or.inr (Or.inl (inj ex1Path2 (by rw [hlist, hv2]; rfl)))
      · simp at hnd
    · simp only [List.getLast?_cons, Option.some.injEq] at hlst
      subst hlst
      fin_cases a <;> fin_cases b
      all_goals try (exfalso; revert hnd; decide)
      · exact Or.inr (Or.inr (Or.inl (inj ex1Path3 (by rw [hlist, hv3]; rfl))))
      · exact Or.inr (Or.inr (Or.inr (inj ex1Path4 (by rw [hlist, hv4]; rfl))))
    · exfalso
      simp only [List.length_cons] at hlen
      omega

/-- The four simple `0`–`3` paths in `Ex1Q` are pairwise distinct. -/
theorem ex1_paths_ne :
    ex1Path1 ≠ ex1Path2 ∧ ex1Path1 ≠ ex1Path3 ∧ ex1Path1 ≠ ex1Path4 ∧
      ex1Path2 ≠ ex1Path3 ∧ ex1Path2 ≠ ex1Path4 ∧ ex1Path3 ≠ ex1Path4 := by
  have ne_of : ∀ p q : TauCeti.SimplePath Ex1Q 0 3, p.1.vertices ≠ q.1.vertices → p ≠ q :=
    fun _ _ h hp ↦ h (congrArg (fun r : TauCeti.SimplePath Ex1Q 0 3 ↦ r.1.vertices) hp)
  exact ⟨ne_of _ _ (by decide), ne_of _ _ (by decide), ne_of _ _ (by decide),
    ne_of _ _ (by decide), ne_of _ _ (by decide), ne_of _ _ (by decide)⟩

/-- `Ex1Q` has exactly four simple paths from `0` to `3`. -/
theorem card_simplePath_ex1Q : Fintype.card (TauCeti.SimplePath Ex1Q 0 3) = 4 := by
  classical
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := ex1_paths_ne
  have huniv : (Finset.univ : Finset (TauCeti.SimplePath Ex1Q 0 3)) =
      {ex1Path1, ex1Path2, ex1Path3, ex1Path4} := by
    ext γ
    simpa using ex1_simplePath_cases γ
  rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h34]
  · simp [h23, h24]
  · simp [h12, h13, h14]

private theorem eqFlow_ex1Q_expand (z : EuclideanSpace ℝ (TauCeti.SimplePath Ex1Q 0 3))
    (e : Link Ex1Q) :
    eqFlow Ex1Q 0 3 z e =
      (if e ∈ ex1Path1.1.arrows then z ex1Path1 else 0) +
      (if e ∈ ex1Path2.1.arrows then z ex1Path2 else 0) +
      (if e ∈ ex1Path3.1.arrows then z ex1Path3 else 0) +
      (if e ∈ ex1Path4.1.arrows then z ex1Path4 else 0) := by
  classical
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := ex1_paths_ne
  have huniv : (Finset.univ : Finset (TauCeti.SimplePath Ex1Q 0 3)) =
      {ex1Path1, ex1Path2, ex1Path3, ex1Path4} := by
    ext γ; simpa using ex1_simplePath_cases γ
  rw [eqFlow_apply_eq_sum_filter, Finset.sum_filter, huniv,
    Finset.sum_insert (by simp [h12, h13, h14]), Finset.sum_insert (by simp [h23, h24]),
    Finset.sum_insert (by simp [h34]), Finset.sum_singleton]
  ring

/-- Equilibrium flow on `0 → 1` in `Ex1Q`. -/
theorem eqFlow_ex1Q_link01 (z : EuclideanSpace ℝ (TauCeti.SimplePath Ex1Q 0 3)) (a : Ex1Q 0 1) :
    eqFlow Ex1Q 0 3 z ⟨0, 1, a⟩ = z ex1Path1 + z ex1Path3 := by
  rw [Subsingleton.elim a ex1Link01, eqFlow_ex1Q_expand]
  simp [ex1Path1, ex1Path2, ex1Path3, ex1Path4]

/-- Equilibrium flow on `0 → 2` in `Ex1Q`. -/
theorem eqFlow_ex1Q_link02 (z : EuclideanSpace ℝ (TauCeti.SimplePath Ex1Q 0 3)) (a : Ex1Q 0 2) :
    eqFlow Ex1Q 0 3 z ⟨0, 2, a⟩ = z ex1Path2 + z ex1Path4 := by
  rw [Subsingleton.elim a ex1Link02, eqFlow_ex1Q_expand]
  simp [ex1Path1, ex1Path2, ex1Path3, ex1Path4]

/-- Equilibrium flow on `1 → 2` in `Ex1Q`. -/
theorem eqFlow_ex1Q_link12 (z : EuclideanSpace ℝ (TauCeti.SimplePath Ex1Q 0 3)) (a : Ex1Q 1 2) :
    eqFlow Ex1Q 0 3 z ⟨1, 2, a⟩ = z ex1Path3 := by
  rw [Subsingleton.elim a ex1Link12, eqFlow_ex1Q_expand]
  simp [ex1Path1, ex1Path2, ex1Path3, ex1Path4]

/-- Equilibrium flow on `2 → 1` in `Ex1Q`. -/
theorem eqFlow_ex1Q_link21 (z : EuclideanSpace ℝ (TauCeti.SimplePath Ex1Q 0 3)) (a : Ex1Q 2 1) :
    eqFlow Ex1Q 0 3 z ⟨2, 1, a⟩ = z ex1Path4 := by
  rw [Subsingleton.elim a ex1Link21, eqFlow_ex1Q_expand]
  simp [ex1Path1, ex1Path2, ex1Path3, ex1Path4]

/-- Equilibrium flow on `1 → 3` in `Ex1Q`. -/
theorem eqFlow_ex1Q_link13 (z : EuclideanSpace ℝ (TauCeti.SimplePath Ex1Q 0 3)) (a : Ex1Q 1 3) :
    eqFlow Ex1Q 0 3 z ⟨1, 3, a⟩ = z ex1Path1 + z ex1Path4 := by
  rw [Subsingleton.elim a ex1Link13, eqFlow_ex1Q_expand]
  simp [ex1Path1, ex1Path2, ex1Path3, ex1Path4]

/-- Equilibrium flow on `2 → 3` in `Ex1Q`. -/
theorem eqFlow_ex1Q_link23 (z : EuclideanSpace ℝ (TauCeti.SimplePath Ex1Q 0 3)) (a : Ex1Q 2 3) :
    eqFlow Ex1Q 0 3 z ⟨2, 3, a⟩ = z ex1Path2 + z ex1Path3 := by
  rw [Subsingleton.elim a ex1Link23, eqFlow_ex1Q_expand]
  simp [ex1Path1, ex1Path2, ex1Path3, ex1Path4]

/-- The directed cycle `1 → 2 → 1` in `Ex1Q`. -/
def ex1Cycle : TauCeti.ArrowWalk Ex1Q 1 1 :=
  ((TauCeti.ArrowWalk.nil 1).cons ex1Link12).cons ex1Link21

/-- `ex1Cycle` is a directed cycle in `Ex1Q`. -/
theorem isCycle_ex1Cycle : ex1Cycle.IsCycle := by
  rw [TauCeti.ArrowWalk.isCycle_def]
  refine ⟨by simp [ex1Cycle], ?_⟩
  rw [ex1Cycle, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
    TauCeti.ArrowWalk.vertices_nil]
  decide

/-- `Ex1Q` is not an acyclic network, witnessed by `ex1Cycle`. -/
theorem not_isAcyclicNetwork_ex1Q : ¬ IsAcyclicNetwork Ex1Q := by
  intro h
  have harr := congrArg TauCeti.ArrowWalk.arrows (h.acyclic 1 ex1Cycle)
  simp [ex1Cycle] at harr

/-- **Example 1 (label: `exemplegraph`, label: `ex:capacities`, Eq. (11))**: link capacities
`(3, 1, 1, 1, 1, 3)` on `Ex1Q`: `C(0→1) = 3`, `C(0→2) = 1`, `C(1→2) = 1`, `C(2→1) = 1`,
`C(1→3) = 1`, `C(2→3) = 3`. -/
noncomputable def ex1Cap : Link Ex1Q → ℝ≥0∞
  | ⟨0, 1, _⟩ => 3
  | ⟨0, 2, _⟩ => 1
  | ⟨1, 2, _⟩ => 1
  | ⟨2, 1, _⟩ => 1
  | ⟨1, 3, _⟩ => 1
  | ⟨2, 3, _⟩ => 3
  | ⟨_, _, _⟩ => 0

/-- Definitional expansion of `ex1Cap`. -/
theorem ex1Cap_def :
    ex1Cap = fun
      | ⟨0, 1, _⟩ => 3
      | ⟨0, 2, _⟩ => 1
      | ⟨1, 2, _⟩ => 1
      | ⟨2, 1, _⟩ => 1
      | ⟨1, 3, _⟩ => 1
      | ⟨2, 3, _⟩ => 3
      | ⟨_, _, _⟩ => 0 := by rfl

@[simp] theorem ex1Cap_link01 (a : Ex1Q 0 1) : ex1Cap ⟨0, 1, a⟩ = 3 := by rw [ex1Cap_def]; rfl
@[simp] theorem ex1Cap_link02 (a : Ex1Q 0 2) : ex1Cap ⟨0, 2, a⟩ = 1 := by rw [ex1Cap_def]; rfl
@[simp] theorem ex1Cap_link12 (a : Ex1Q 1 2) : ex1Cap ⟨1, 2, a⟩ = 1 := by rw [ex1Cap_def]; rfl
@[simp] theorem ex1Cap_link21 (a : Ex1Q 2 1) : ex1Cap ⟨2, 1, a⟩ = 1 := by rw [ex1Cap_def]; rfl
@[simp] theorem ex1Cap_link13 (a : Ex1Q 1 3) : ex1Cap ⟨1, 3, a⟩ = 1 := by rw [ex1Cap_def]; rfl
@[simp] theorem ex1Cap_link23 (a : Ex1Q 2 3) : ex1Cap ⟨2, 3, a⟩ = 3 := by rw [ex1Cap_def]; rfl

/-- Every link in `Ex1Q` has positive capacity under `ex1Cap`. -/
theorem ex1Cap_pos (e : Link Ex1Q) : 0 < ex1Cap e := by
  rcases e with ⟨u, v, a⟩
  have h := a.down
  fin_cases u <;> fin_cases v <;> simp at h <;> simp

/-- Explicit cut-capacity formula for `Ex1Q` with `ex1Cap`. -/
private theorem cutCapacity_ex1Q_eq (U : Finset (Fin 4)) :
    cutCapacity Ex1Q ex1Cap U =
      (if (0 : Fin 4) ∈ U ∧ (1 : Fin 4) ∉ U then 3 else 0) +
      (if (0 : Fin 4) ∈ U ∧ (2 : Fin 4) ∉ U then 1 else 0) +
      (if (1 : Fin 4) ∈ U ∧ (2 : Fin 4) ∉ U then 1 else 0) +
      (if (2 : Fin 4) ∈ U ∧ (1 : Fin 4) ∉ U then 1 else 0) +
      (if (1 : Fin 4) ∈ U ∧ (3 : Fin 4) ∉ U then 1 else 0) +
      (if (2 : Fin 4) ∈ U ∧ (3 : Fin 4) ∉ U then 3 else 0) := by
  rw [cutCapacity_def, Finset.sum_filter, Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma]
  have hsingle : ∀ {u v : Fin 4} (a₀ : Ex1Q u v),
      (∑ a : Ex1Q u v, if u ∈ U ∧ v ∉ U then ex1Cap ⟨u, v, a⟩ else 0) =
        if u ∈ U ∧ v ∉ U then ex1Cap ⟨u, v, a₀⟩ else 0 := fun a₀ ↦ by
    rw [Fintype.sum_eq_single a₀ (fun a ha ↦ absurd (Subsingleton.elim a a₀) ha)]
  have hempty : ∀ {u v : Fin 4}, IsEmpty (Ex1Q u v) →
      (∑ a : Ex1Q u v, if u ∈ U ∧ v ∉ U then ex1Cap ⟨u, v, a⟩ else 0) = 0 :=
    fun h ↦ Finset.sum_eq_zero fun a _ ↦ False.elim (h.false a)
  have hne : ∀ u v : Fin 4, ¬ ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
      (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)) → IsEmpty (Ex1Q u v) :=
    fun u v h ↦ ⟨fun a ↦ h a.down⟩
  simp only [Fin.sum_univ_four]
  rw [hempty (hne 0 0 (by decide)), hsingle ex1Link01, hsingle ex1Link02,
    hempty (hne 0 3 (by decide)), hempty (hne 1 0 (by decide)), hempty (hne 1 1 (by decide)),
    hsingle ex1Link12, hsingle ex1Link13, hempty (hne 2 0 (by decide)), hsingle ex1Link21,
    hempty (hne 2 2 (by decide)), hsingle ex1Link23, hempty (hne 3 0 (by decide)),
    hempty (hne 3 1 (by decide)), hempty (hne 3 2 (by decide)), hempty (hne 3 3 (by decide))]
  simp only [ex1Cap, zero_add, add_zero]
  ring

/-- **Example 1 (label: `exemplegraph`, Figure 1)**: the minimum `0`–`3` cut capacity of
`(Ex1Q, ex1Cap)` equals `3`. -/
theorem minCutCapacity_ex1Q : minCutCapacity Ex1Q ex1Cap 0 3 = 3 := by
  have hU01 : cutCapacity Ex1Q ex1Cap {0, 1} = 3 := by
    rw [cutCapacity_ex1Q_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, or_true, true_or,
      not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte]
    norm_num
  refine le_antisymm ((minCutCapacity_le ex1Cap (by simp) (by decide)).trans_eq hU01) ?_
  rw [minCutCapacity_def]
  refine le_iInf₂ fun U hU ↦ ?_
  obtain ⟨-, h0, h3⟩ := Finset.mem_filter.1 hU
  rw [cutCapacity_ex1Q_eq]
  by_cases h1 : (1 : Fin 4) ∈ U <;> by_cases h2 : (2 : Fin 4) ∈ U <;>
    simp [h0, h3, h1, h2]; norm_num

/-- Arrow family for the four-node Braess benchmark network (`0 → 1`, `0 → 2`, `1 → 2`,
`1 → 3`, `2 → 3`). -/
@[expose] def BraessQ (u v : Fin 4) : Type :=
  PLift ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
    (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3))

/-- Each arrow fiber of `BraessQ` is a subsingleton. -/
instance instSubsingletonBraessQ (u v : Fin 4) : Subsingleton (BraessQ u v) := by
  unfold BraessQ; infer_instance

/-- Decidable equality on arrow fibers of `BraessQ`. -/
instance instDecidableEqBraessQ (u v : Fin 4) : DecidableEq (BraessQ u v) :=
  fun a b ↦ isTrue (Subsingleton.elim a b)

/-- Each arrow fiber of `BraessQ` is finite. -/
instance instFintypeBraessQ (u v : Fin 4) : Fintype (BraessQ u v) := by
  unfold BraessQ; infer_instance

/-- Link `0 → 1` in `BraessQ`. -/
def braessLink01 : BraessQ 0 1 := ⟨by decide⟩
/-- Link `0 → 2` in `BraessQ`. -/
def braessLink02 : BraessQ 0 2 := ⟨by decide⟩
/-- Link `1 → 2` in `BraessQ`. -/
def braessLink12 : BraessQ 1 2 := ⟨by decide⟩
/-- Link `1 → 3` in `BraessQ`. -/
def braessLink13 : BraessQ 1 3 := ⟨by decide⟩
/-- Link `2 → 3` in `BraessQ`. -/
def braessLink23 : BraessQ 2 3 := ⟨by decide⟩

/-- Simple path `0 → 1 → 3` in `BraessQ`. -/
def braessPath1 : TauCeti.SimplePath BraessQ 0 3 :=
  ⟨((TauCeti.ArrowWalk.nil 0).cons braessLink01).cons braessLink13, by
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]; decide⟩

/-- Simple path `0 → 2 → 3` in `BraessQ`. -/
def braessPath2 : TauCeti.SimplePath BraessQ 0 3 :=
  ⟨((TauCeti.ArrowWalk.nil 0).cons braessLink02).cons braessLink23, by
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]; decide⟩

/-- Simple path `0 → 1 → 2 → 3` in `BraessQ`. -/
def braessPath3 : TauCeti.SimplePath BraessQ 0 3 :=
  ⟨(((TauCeti.ArrowWalk.nil 0).cons braessLink01).cons braessLink12).cons braessLink23, by
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_nil]; decide⟩

/-- The four-node Braess network `BraessQ` is a valid traffic network with origin `0` and
destination `3`. -/
instance instIsTrafficNetworkBraessQ : IsTrafficNetwork BraessQ 0 3 where
  loopFree v := ⟨fun a ↦ by have h := a.down; fin_cases v <;> simp at h⟩
  ne := by decide
  reachable := ⟨braessPath1⟩
  everyLinkOnPath e := by
    rcases e with ⟨u, v, a⟩
    have h := a.down
    fin_cases u <;> fin_cases v <;> simp at h
    · exact ⟨braessPath1, by rw [Subsingleton.elim a braessLink01]; simp [braessPath1]⟩
    · exact ⟨braessPath2, by rw [Subsingleton.elim a braessLink02]; simp [braessPath2]⟩
    · exact ⟨braessPath3, by rw [Subsingleton.elim a braessLink12]; simp [braessPath3]⟩
    · exact ⟨braessPath1, by rw [Subsingleton.elim a braessLink13]; simp [braessPath1]⟩
    · exact ⟨braessPath2, by rw [Subsingleton.elim a braessLink23]; simp [braessPath2]⟩

private lemma braess_arrow_lt {u v : Fin 4} (a : BraessQ u v) : u.val < v.val := by
  rcases a.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma braess_walk_le {u v : Fin 4} (p : TauCeti.ArrowWalk BraessQ u v) :
    u.val ≤ v.val := by
  induction p with
  | nil => exact le_rfl
  | cons _ a ih => exact (ih.trans_lt (braess_arrow_lt a)).le

/-- The four-node Braess network `BraessQ` is acyclic. -/
instance instIsAcyclicNetworkBraessQ : IsAcyclicNetwork BraessQ where
  acyclic v p := by
    cases p with
    | nil => rfl
    | cons q a => exact absurd ((braess_walk_le q).trans_lt (braess_arrow_lt a)) (lt_irrefl v.val)

/-- Exhaustive enumeration of the three simple `0`–`3` paths in `BraessQ`. -/
theorem braess_simplePath_cases (γ : TauCeti.SimplePath BraessQ 0 3) :
    γ = braessPath1 ∨ γ = braessPath2 ∨ γ = braessPath3 := by
  obtain ⟨hnd, hlen, hhd, hlst⟩ := simplePath_fin4_props γ
  have hch : γ.1.vertices.IsChain (fun a b ↦ Nonempty (BraessQ a b)) := γ.1.isChain_vertices
  have inj : ∀ p : TauCeti.SimplePath BraessQ 0 3, γ.1.vertices = p.1.vertices → γ = p :=
    fun p hp ↦ Subtype.ext (TauCeti.ArrowWalk.vertices_injective hp)
  have hv1 : braessPath1.1.vertices = [0, 1, 3] := rfl
  have hv2 : braessPath2.1.vertices = [0, 2, 3] := rfl
  have hv3 : braessPath3.1.vertices = [0, 1, 2, 3] := rfl
  rcases hlist : γ.1.vertices with _ | ⟨v0, t⟩
  · simp [hlist] at hhd
  · rw [hlist] at hhd hlst hnd hlen hch
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩⟩
    · simp at hlst
    · simp only [List.getLast?_cons, List.getLast?_nil, Option.some.injEq] at hlst
      subst hlst
      rw [List.isChain_cons_cons] at hch
      exact absurd hch.1.some.down (by decide)
    · simp only [List.getLast?_cons, Option.some.injEq] at hlst
      subst hlst
      fin_cases a
      · simp at hnd
      · exact Or.inl (inj braessPath1 (by rw [hlist, hv1]; rfl))
      · exact Or.inr (Or.inl (inj braessPath2 (by rw [hlist, hv2]; rfl)))
      · simp at hnd
    · simp only [List.getLast?_cons, Option.some.injEq] at hlst
      subst hlst
      fin_cases a <;> fin_cases b
      all_goals try (exfalso; revert hnd; decide)
      · exact Or.inr (Or.inr (inj braessPath3 (by rw [hlist, hv3]; rfl)))
      · rw [List.isChain_cons_cons, List.isChain_cons_cons] at hch
        exact absurd hch.2.1.some.down (by decide)
    · exfalso
      simp only [List.length_cons] at hlen
      omega

/-- `BraessQ` has exactly three simple paths from `0` to `3`. -/
theorem card_simplePath_braessQ : Fintype.card (TauCeti.SimplePath BraessQ 0 3) = 3 := by
  classical
  have ne_of : ∀ p q : TauCeti.SimplePath BraessQ 0 3, p.1.vertices ≠ q.1.vertices → p ≠ q :=
    fun _ _ h hp ↦ h (congrArg (fun r : TauCeti.SimplePath BraessQ 0 3 ↦ r.1.vertices) hp)
  have h12 : braessPath1 ≠ braessPath2 := ne_of _ _ (by decide)
  have h13 : braessPath1 ≠ braessPath3 := ne_of _ _ (by decide)
  have h23 : braessPath2 ≠ braessPath3 := ne_of _ _ (by decide)
  have huniv : (Finset.univ : Finset (TauCeti.SimplePath BraessQ 0 3)) =
      {braessPath1, braessPath2, braessPath3} := by
    ext γ
    simpa using braess_simplePath_cases γ
  rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [h23]
  · simp [h12, h13]

end ConcreteNetworks

/-! ### 2. Min-Cut Capacity and Closed-Form Social Optimum on `BraessQ` -/

section BraessSocialOptimum

private theorem cutCapacity_braessQ_const_eq (c : ℝ≥0∞) (U : Finset (Fin 4)) :
    cutCapacity BraessQ (fun _ ↦ c) U =
      (if (0 : Fin 4) ∈ U ∧ (1 : Fin 4) ∉ U then c else 0) +
      (if (0 : Fin 4) ∈ U ∧ (2 : Fin 4) ∉ U then c else 0) +
      (if (1 : Fin 4) ∈ U ∧ (2 : Fin 4) ∉ U then c else 0) +
      (if (1 : Fin 4) ∈ U ∧ (3 : Fin 4) ∉ U then c else 0) +
      (if (2 : Fin 4) ∈ U ∧ (3 : Fin 4) ∉ U then c else 0) := by
  rw [cutCapacity_def, Finset.sum_filter, Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma]
  have hsingle : ∀ {u v : Fin 4} (a₀ : BraessQ u v),
      (∑ _a : BraessQ u v, if u ∈ U ∧ v ∉ U then c else 0) =
        if u ∈ U ∧ v ∉ U then c else 0 := fun a₀ ↦ by
    rw [Fintype.sum_eq_single a₀ (fun a ha ↦ absurd (Subsingleton.elim a a₀) ha)]
  have hempty : ∀ {u v : Fin 4}, IsEmpty (BraessQ u v) →
      (∑ _a : BraessQ u v, if u ∈ U ∧ v ∉ U then c else 0) = 0 :=
    fun h ↦ Finset.sum_eq_zero fun a _ ↦ False.elim (h.false a)
  have hne : ∀ u v : Fin 4, ¬ ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
      (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)) → IsEmpty (BraessQ u v) :=
    fun u v h ↦ ⟨fun a ↦ h a.down⟩
  simp only [Fin.sum_univ_four]
  rw [hempty (hne 0 0 (by decide)), hsingle braessLink01, hsingle braessLink02,
    hempty (hne 0 3 (by decide)), hempty (hne 1 0 (by decide)), hempty (hne 1 1 (by decide)),
    hsingle braessLink12, hsingle braessLink13, hempty (hne 2 0 (by decide)),
    hempty (hne 2 1 (by decide)), hempty (hne 2 2 (by decide)), hsingle braessLink23,
    hempty (hne 3 0 (by decide)), hempty (hne 3 1 (by decide)), hempty (hne 3 2 (by decide)),
    hempty (hne 3 3 (by decide))]
  simp only [zero_add, add_zero]
  ring

/-- For any uniform link capacity `c`, the minimum `0`–`3` cut capacity of `BraessQ` is `2 * c`. -/
theorem minCutCapacity_braessQ_const (c : ℝ≥0∞) :
    minCutCapacity BraessQ (fun _ ↦ c) 0 3 = 2 * c := by
  have hU0 : cutCapacity BraessQ (fun _ ↦ c) {0} = 2 * c := by
    rw [cutCapacity_braessQ_const_eq]
    simp only [Finset.mem_singleton, Fin.reduceEq, not_false_eq_true, and_self,
      false_and, ↓reduceIte, add_zero]
    rw [two_mul]
  refine le_antisymm ((minCutCapacity_le (fun _ ↦ c) (by simp) (by decide)).trans_eq hU0) ?_
  rw [minCutCapacity_def]
  refine le_iInf₂ fun U hU ↦ ?_
  obtain ⟨-, h0, h3⟩ := Finset.mem_filter.1 hU
  rw [cutCapacity_braessQ_const_eq]
  by_cases h1 : (1 : Fin 4) ∈ U <;> by_cases h2 : (2 : Fin 4) ∈ U <;>
    simp only [h0, h3, h1, h2, not_true_eq_false, not_false_eq_true, and_self, and_false,
      false_and, ↓reduceIte, add_zero, zero_add]
  · rw [two_mul]
  · exact (by rw [two_mul] : 2 * c = c + c).trans_le (le_add_right le_rfl)
  · rw [two_mul]
  · rw [two_mul]

/-- When every link of `BraessQ` has flow-density function `expFlowDensity C` (`C > 0`), the
minimum `0`–`3` cut capacity equals `ENNReal.ofReal (2 * C)`. -/
theorem minCutCapacity_braessQ_expFlowDensity {C : ℝ} (hC : 0 < C) :
    minCutCapacity BraessQ (netCap fun _ : Link BraessQ ↦ expFlowDensity C) 0 3 =
      ENNReal.ofReal (2 * C) := by
  have hcap : netCap (fun _ : Link BraessQ ↦ expFlowDensity C) = fun _ ↦ ENNReal.ofReal C := by
    funext e; rw [netCap_apply, linkCapacity_expFlowDensity hC]
  rw [hcap, minCutCapacity_braessQ_const, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat]

/-- For uniform `expFlowDensity 2` on `BraessQ`, the minimum `0`–`3` cut capacity equals `4`. -/
theorem minCutCapacity_braessQ_expFlowDensity_two :
    minCutCapacity BraessQ (netCap fun _ : Link BraessQ ↦ expFlowDensity 2) 0 3 = 4 := by
  rw [minCutCapacity_braessQ_expFlowDensity (by norm_num)]
  norm_num

/-- Unit throughput lies strictly below every individual link capacity on `BraessQ` with
`expFlowDensity 2`. -/
theorem lt_netCap_braessQ_expFlowDensity_two (e : Link BraessQ) :
    ENNReal.ofReal 1 < netCap (fun _ : Link BraessQ ↦ expFlowDensity 2) e := by
  rw [netCap_apply, linkCapacity_expFlowDensity (by norm_num)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

/-- Unit throughput lies strictly below the minimum `0`–`3` cut capacity of `BraessQ` with
`expFlowDensity 2`. -/
theorem lt_minCutCapacity_braessQ_expFlowDensity_two :
    ENNReal.ofReal 1 <
      minCutCapacity BraessQ (netCap fun _ : Link BraessQ ↦ expFlowDensity 2) 0 3 := by
  rw [minCutCapacity_braessQ_expFlowDensity_two]
  norm_num

/-- Right-hand derivative of `expFlowDensity C` at `x ≥ 0` equals `C * exp (-x)`. -/
theorem derivWithin_expFlowDensity {C x : ℝ} (hx : 0 ≤ x) :
    derivWithin (expFlowDensity C) (Set.Ici 0) x = C * Real.exp (-x) := by
  have heq : expFlowDensity C = fun t ↦ C * (1 - Real.exp (-t)) := funext (expFlowDensity_def C)
  have hd : HasDerivAt (expFlowDensity C) (C * (0 - Real.exp (-x) * (-1))) x := by
    rw [heq]
    exact ((hasDerivAt_const x 1).sub ((Real.hasDerivAt_exp (-x)).comp x
      (hasDerivAt_neg x))).const_mul C
  rw [(hd.hasDerivWithinAt (s := Set.Ici 0)).derivWithin (uniqueDiffOn_Ici 0 x hx)]
  ring

/-- Under `expFlowDensity C` (`C > 0`), the perceived link cost under dynamic marginal cost
pricing simplifies on `[0, C)` to the rational expression `(C - y)⁻¹`. -/
theorem latencyReal_add_marginalCostTollLink_expFlowDensity {C y : ℝ} (hC : 0 < C)
    (hy0 : 0 ≤ y) (hyC : y < C) :
    latencyReal (expFlowDensity C) y + marginalCostTollLink (expFlowDensity C) y =
      (C - y)⁻¹ := by
  have hφ : IsFlowDensity (expFlowDensity C) := isFlowDensity_expFlowDensity hC
  have hy : y ∈ subCapacity (linkCapacity (expFlowDensity C)) := by
    rw [linkCapacity_expFlowDensity hC]
    exact mem_subCapacity.2 ⟨hy0, (ENNReal.ofReal_lt_ofReal_iff hC).2 hyC⟩
  rw [latencyReal_add_marginalCostTollLink hy,
    derivWithin_expFlowDensity (invFlowDensity_nonneg hy)]
  have hflow : expFlowDensity C (invFlowDensity (expFlowDensity C) y) = y :=
    flow_apply_invFlowDensity hy
  have hexp : C * Real.exp (-invFlowDensity (expFlowDensity C) y) = C - y := by
    rw [expFlowDensity_def] at hflow
    linarith
  rw [hexp]

/-- Closed-form dynamic marginal cost toll on `[0, C)` for `expFlowDensity C` (`C > 0`). -/
theorem marginalCostTollLink_expFlowDensity_eq_sub {C y : ℝ} (hC : 0 < C)
    (hy0 : 0 ≤ y) (hyC : y < C) :
    marginalCostTollLink (expFlowDensity C) y =
      (C - y)⁻¹ - latencyReal (expFlowDensity C) y := by
  linarith [latencyReal_add_marginalCostTollLink_expFlowDensity hC hy0 hyC]

/-- Optimal path-preference vector `(1/2, 1/2, 0)` on `BraessQ` for unit throughput, splitting
demand equally between `braessPath1` (`0 → 1 → 3`) and `braessPath2` (`0 → 2 → 3`) while assigning
zero flow to `braessPath3` (`0 → 1 → 2 → 3`). -/
noncomputable def braessOptPathPref : EuclideanSpace ℝ (TauCeti.SimplePath BraessQ 0 3) :=
  WithLp.toLp 2 fun γ ↦
    if γ.1.vertices = [0, 1, 3] ∨ γ.1.vertices = [0, 2, 3] then 1 / 2 else 0

/-- Definitional expansion of `braessOptPathPref`. -/
theorem braessOptPathPref_def :
    braessOptPathPref =
      WithLp.toLp 2 fun γ ↦
        if γ.1.vertices = [0, 1, 3] ∨ γ.1.vertices = [0, 2, 3] then 1 / 2 else 0 := by rfl

@[simp]
theorem braessOptPathPref_path1 : braessOptPathPref braessPath1 = 1 / 2 := by
  rw [braessOptPathPref_def]
  have hv : braessPath1.1.vertices = [0, 1, 3] := rfl
  simp [hv]

@[simp]
theorem braessOptPathPref_path2 : braessOptPathPref braessPath2 = 1 / 2 := by
  rw [braessOptPathPref_def]
  have hv : braessPath2.1.vertices = [0, 2, 3] := rfl
  simp [hv]

@[simp]
theorem braessOptPathPref_path3 : braessOptPathPref braessPath3 = 0 := by
  rw [braessOptPathPref_def]
  have hv : braessPath3.1.vertices = [0, 1, 2, 3] := rfl
  simp [hv]

/-- Link-flow vector `(1/2, 1/2, 0, 1/2, 1/2)` on `BraessQ`: flow `1 / 2` on the four outer links
`0 → 1`, `0 → 2`, `1 → 3`, and `2 → 3`, and flow `0` on the cross-link `1 → 2`. -/
noncomputable def braessOptFlow : EuclideanSpace ℝ (Link BraessQ) :=
  WithLp.toLp 2 fun
    | ⟨0, 1, _⟩ => 1 / 2
    | ⟨0, 2, _⟩ => 1 / 2
    | ⟨1, 2, _⟩ => 0
    | ⟨1, 3, _⟩ => 1 / 2
    | ⟨2, 3, _⟩ => 1 / 2
    | ⟨_, _, _⟩ => 0

/-- Definitional expansion of `braessOptFlow`. -/
theorem braessOptFlow_def :
    braessOptFlow = WithLp.toLp 2 fun
      | ⟨0, 1, _⟩ => 1 / 2
      | ⟨0, 2, _⟩ => 1 / 2
      | ⟨1, 2, _⟩ => 0
      | ⟨1, 3, _⟩ => 1 / 2
      | ⟨2, 3, _⟩ => 1 / 2
      | ⟨_, _, _⟩ => 0 := by rfl

@[simp]
theorem braessOptFlow_link01 (a : BraessQ 0 1) : braessOptFlow ⟨0, 1, a⟩ = 1 / 2 := by
  rw [braessOptFlow_def]; rfl
@[simp]
theorem braessOptFlow_link02 (a : BraessQ 0 2) : braessOptFlow ⟨0, 2, a⟩ = 1 / 2 := by
  rw [braessOptFlow_def]; rfl
@[simp]
theorem braessOptFlow_link12 (a : BraessQ 1 2) : braessOptFlow ⟨1, 2, a⟩ = 0 := by
  rw [braessOptFlow_def]; rfl
@[simp]
theorem braessOptFlow_link13 (a : BraessQ 1 3) : braessOptFlow ⟨1, 3, a⟩ = 1 / 2 := by
  rw [braessOptFlow_def]; rfl
@[simp]
theorem braessOptFlow_link23 (a : BraessQ 2 3) : braessOptFlow ⟨2, 3, a⟩ = 1 / 2 := by
  rw [braessOptFlow_def]; rfl

private lemma braess_paths_ne :
    braessPath1 ≠ braessPath2 ∧ braessPath1 ≠ braessPath3 ∧ braessPath2 ≠ braessPath3 := by
  have ne_of : ∀ p q : TauCeti.SimplePath BraessQ 0 3, p.1.vertices ≠ q.1.vertices → p ≠ q :=
    fun _ _ h hp ↦ h (congrArg (fun r : TauCeti.SimplePath BraessQ 0 3 ↦ r.1.vertices) hp)
  exact ⟨ne_of _ _ (by decide), ne_of _ _ (by decide), ne_of _ _ (by decide)⟩

/-- `braessOptPathPref` belongs to the unit-throughput path simplex `pathSimplex BraessQ 0 3 1`. -/
theorem braessOptPathPref_mem_pathSimplex :
    braessOptPathPref ∈ pathSimplex BraessQ 0 3 1 := by
  classical
  obtain ⟨h12, h13, h23⟩ := braess_paths_ne
  have huniv : (Finset.univ : Finset (TauCeti.SimplePath BraessQ 0 3)) =
      {braessPath1, braessPath2, braessPath3} := by
    ext γ; simpa using braess_simplePath_cases γ
  rw [mem_pathSimplex_iff]
  refine ⟨fun γ ↦ by rcases braess_simplePath_cases γ with rfl | rfl | rfl <;> simp, ?_⟩
  rw [huniv, Finset.sum_insert (by simp [h12, h13]),
    Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
  simp
  norm_num

/-- `braessOptFlow` is the link equilibrium flow induced by `braessOptPathPref`. -/
theorem braessOptFlow_eq_eqFlow :
    braessOptFlow = eqFlow BraessQ 0 3 braessOptPathPref := by
  classical
  obtain ⟨h12, h13, h23⟩ := braess_paths_ne
  have huniv : (Finset.univ : Finset (TauCeti.SimplePath BraessQ 0 3)) =
      {braessPath1, braessPath2, braessPath3} := by
    ext γ; simpa using braess_simplePath_cases γ
  refine PiLp.ext fun ⟨u, v, a⟩ ↦ ?_
  rw [eqFlow_apply_eq_sum_filter, Finset.sum_filter, huniv,
    Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton, braessOptPathPref_path1, braessOptPathPref_path2,
    braessOptPathPref_path3]
  rcases a.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Subsingleton.elim a braessLink01]; simp [braessPath1, braessPath2, braessPath3]
  · rw [Subsingleton.elim a braessLink02]; simp [braessPath1, braessPath2, braessPath3]
  · rw [Subsingleton.elim a braessLink12]; simp [braessPath1, braessPath2, braessPath3]
  · rw [Subsingleton.elim a braessLink13]; simp [braessPath1, braessPath2, braessPath3]
  · rw [Subsingleton.elim a braessLink23]; simp [braessPath1, braessPath2, braessPath3]

/-- `braessOptFlow` is capacity-feasible on `BraessQ` with uniform `expFlowDensity 2`. -/
theorem braessOptFlow_mem_feasibleFlows :
    braessOptFlow ∈ feasibleFlows (netCap fun _ : Link BraessQ ↦ expFlowDensity 2) := by
  rw [mem_feasibleFlows_netCap_iff]
  rintro ⟨u, v, a⟩
  rw [linkCapacity_expFlowDensity (by norm_num), mem_subCapacity]
  rcases a.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [braessOptFlow_link01, braessOptFlow_link02, braessOptFlow_link12,
      braessOptFlow_link13, braessOptFlow_link23] <;>
    exact ⟨by norm_num, (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)⟩

private lemma pathCost_braessPath (c : EuclideanSpace ℝ (Link BraessQ)) :
    pathCost BraessQ 0 3 c braessPath1 = c ⟨0, 1, braessLink01⟩ + c ⟨1, 3, braessLink13⟩ ∧
      pathCost BraessQ 0 3 c braessPath2 = c ⟨0, 2, braessLink02⟩ + c ⟨2, 3, braessLink23⟩ ∧
      pathCost BraessQ 0 3 c braessPath3 =
        c ⟨0, 1, braessLink01⟩ + c ⟨1, 2, braessLink12⟩ + c ⟨2, 3, braessLink23⟩ := by
  have hsum : ∀ γ : TauCeti.SimplePath BraessQ 0 3,
      pathCost BraessQ 0 3 c γ =
        (if (⟨0, 1, braessLink01⟩ : Link BraessQ) ∈ γ.1.arrows
          then c ⟨0, 1, braessLink01⟩ else 0) +
        (if (⟨0, 2, braessLink02⟩ : Link BraessQ) ∈ γ.1.arrows
          then c ⟨0, 2, braessLink02⟩ else 0) +
        (if (⟨1, 2, braessLink12⟩ : Link BraessQ) ∈ γ.1.arrows
          then c ⟨1, 2, braessLink12⟩ else 0) +
        (if (⟨1, 3, braessLink13⟩ : Link BraessQ) ∈ γ.1.arrows
          then c ⟨1, 3, braessLink13⟩ else 0) +
        (if (⟨2, 3, braessLink23⟩ : Link BraessQ) ∈ γ.1.arrows
          then c ⟨2, 3, braessLink23⟩ else 0) :=
    fun γ ↦ by
      rw [pathCost_apply_eq_sum_filter, Finset.sum_filter, Fintype.sum_sigma]
      simp_rw [Fintype.sum_sigma]
      have hsingle : ∀ {u v : Fin 4} (a₀ : BraessQ u v),
          (∑ a : BraessQ u v,
            if (⟨u, v, a⟩ : Link BraessQ) ∈ γ.1.arrows then c ⟨u, v, a⟩ else 0) =
            if (⟨u, v, a₀⟩ : Link BraessQ) ∈ γ.1.arrows then c ⟨u, v, a₀⟩ else 0 := fun a₀ ↦ by
        rw [Fintype.sum_eq_single a₀ (fun a ha ↦ absurd (Subsingleton.elim a a₀) ha)]
      have hempty : ∀ {u v : Fin 4}, IsEmpty (BraessQ u v) →
          (∑ a : BraessQ u v,
            if (⟨u, v, a⟩ : Link BraessQ) ∈ γ.1.arrows then c ⟨u, v, a⟩ else 0) = 0 :=
        fun h ↦ Finset.sum_eq_zero fun a _ ↦ False.elim (h.false a)
      have hne : ∀ u v : Fin 4, ¬ ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
          (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)) → IsEmpty (BraessQ u v) :=
        fun u v h ↦ ⟨fun a ↦ h a.down⟩
      simp only [Fin.sum_univ_four]
      rw [hempty (hne 0 0 (by decide)), hsingle braessLink01, hsingle braessLink02,
        hempty (hne 0 3 (by decide)), hempty (hne 1 0 (by decide)), hempty (hne 1 1 (by decide)),
        hsingle braessLink12, hsingle braessLink13, hempty (hne 2 0 (by decide)),
        hempty (hne 2 1 (by decide)), hempty (hne 2 2 (by decide)), hsingle braessLink23,
        hempty (hne 3 0 (by decide)), hempty (hne 3 1 (by decide)), hempty (hne 3 2 (by decide)),
        hempty (hne 3 3 (by decide))]
      simp only [zero_add, add_zero]
      ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum braessPath1]; simp [braessPath1]
  · rw [hsum braessPath2]; simp [braessPath2]
  · rw [hsum braessPath3]; simp [braessPath3]

/-- `braessOptFlow` is a generalized Wardrop equilibrium under dynamic marginal cost tolls on
`BraessQ` with uniform `expFlowDensity 2` and unit throughput. -/
theorem isGenWardropEq_marginalCost_braessOptFlow :
    IsGenWardropEq (fun _ : Link BraessQ ↦ expFlowDensity 2)
      (decentralizedPolicy fun _ ↦ marginalCostTollLink (expFlowDensity 2))
      0 3 1 braessOptFlow := by
  rw [isGenWardropEq_iff]
  refine ⟨braessOptFlow_mem_feasibleFlows, braessOptPathPref, braessOptPathPref_mem_pathSimplex,
    braessOptFlow_eq_eqFlow, fun γ hγ γ' ↦ ?_⟩
  set c := latencyVec (fun _ : Link BraessQ ↦ expFlowDensity 2) braessOptFlow +
    decentralizedPolicy (fun _ ↦ marginalCostTollLink (expFlowDensity 2)) braessOptFlow
  have hc_half : ∀ e : Link BraessQ, braessOptFlow e = 1 / 2 → c e = 2 / 3 := fun e he ↦ by
    simp only [c, PiLp.add_apply, latencyVec_apply, decentralizedPolicy_apply, he]
    rw [latencyReal_add_marginalCostTollLink_expFlowDensity (by norm_num) (by norm_num)
      (by norm_num)]
    norm_num
  have hc12 : c ⟨1, 2, braessLink12⟩ = 1 / 2 := by
    simp only [c, PiLp.add_apply, latencyVec_apply, decentralizedPolicy_apply,
      braessOptFlow_link12]
    rw [latencyReal_add_marginalCostTollLink_expFlowDensity (by norm_num) le_rfl (by norm_num)]
    norm_num
  obtain ⟨hp1, hp2, hp3⟩ := pathCost_braessPath c
  rw [hc_half _ (braessOptFlow_link01 _), hc_half _ (braessOptFlow_link13 _)] at hp1
  rw [hc_half _ (braessOptFlow_link02 _), hc_half _ (braessOptFlow_link23 _)] at hp2
  rw [hc_half _ (braessOptFlow_link01 _), hc12, hc_half _ (braessOptFlow_link23 _)] at hp3
  have hγ_cases : γ = braessPath1 ∨ γ = braessPath2 := by
    rcases braess_simplePath_cases γ with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp at hγ
  rcases hγ_cases with rfl | rfl <;> rcases braess_simplePath_cases γ' with rfl | rfl | rfl <;>
    linarith

/-- On `BraessQ` with uniform `expFlowDensity 2` and unit throughput, the social optimum link flow
equals `(1/2, 1/2, 0, 1/2, 1/2)` (`braessOptFlow`). -/
theorem socialOptimum_braessQ_expFlowDensity_two :
    socialOptimum BraessQ (fun _ ↦ expFlowDensity 2) 0 3 1 = braessOptFlow := by
  have hφ : IsFlowDensity (expFlowDensity 2) := isFlowDensity_expFlowDensity (by norm_num)
  have hφ_all : ∀ _ : Link BraessQ, IsFlowDensity (expFlowDensity 2) := fun _ ↦ hφ
  have hlt := lt_minCutCapacity_braessQ_expFlowDensity_two
  rw [← wardropEq_marginalCostTollLink_eq_socialOptimum (fun _ ↦ expFlowDensity 2)
    zero_le_one hlt]
  exact (wardropEq_eq_iff zero_le_one hlt (fun _ ↦ continuousOn_marginalCostTollLink)
    (fun _ _ hs ↦ marginalCostTollLink_nonneg hs)
    (fun _ ↦ strictMonoOn_latencyReal_add_marginalCostTollLink) braessOptFlow).2
    isGenWardropEq_marginalCost_braessOptFlow

/-- Dynamic marginal cost pricing aligns the generalized Wardrop equilibrium on `BraessQ` with
`braessOptFlow` at unit throughput. -/
theorem wardropEq_marginalCost_braessQ_expFlowDensity_two :
    wardropEq BraessQ (fun _ ↦ expFlowDensity 2)
      (fun _ ↦ marginalCostTollLink (expFlowDensity 2)) 0 3 1 = braessOptFlow := by
  have hφ : IsFlowDensity (expFlowDensity 2) := isFlowDensity_expFlowDensity (by norm_num)
  have hφ_all : ∀ _ : Link BraessQ, IsFlowDensity (expFlowDensity 2) := fun _ ↦ hφ
  rw [wardropEq_marginalCostTollLink_eq_socialOptimum (fun _ ↦ expFlowDensity 2) zero_le_one
    lt_minCutCapacity_braessQ_expFlowDensity_two, socialOptimum_braessQ_expFlowDensity_two]

end BraessSocialOptimum

/-! ### 3. Two-Link Parallel Multigraph and Non-Robustness of Precomputed Constant Tolls -/

section ParallelNetworkAndConstantTollNonRobustness

/-- Arrow family for the two-node, two-parallel-link multigraph `0 ⇉ 1` indexed by `Fin 2`. -/
@[expose] def Parallel2Q (u v : Fin 2) : Type :=
  PLift (u = 0 ∧ v = 1) × Fin 2

/-- Decidable equality on arrow fibers of `Parallel2Q`. -/
instance instDecidableEqParallel2Q (u v : Fin 2) : DecidableEq (Parallel2Q u v) := by
  unfold Parallel2Q; infer_instance

/-- Finite arrow fibers of `Parallel2Q`. -/
instance instFintypeParallel2Q (u v : Fin 2) : Fintype (Parallel2Q u v) := by
  unfold Parallel2Q; infer_instance

/-- First arrow `0 → 1` (`k = 0`) in `Parallel2Q`. -/
def parArrow0 : Parallel2Q 0 1 := ⟨⟨rfl, rfl⟩, 0⟩

/-- Second arrow `0 → 1` (`k = 1`) in `Parallel2Q`. -/
def parArrow1 : Parallel2Q 0 1 := ⟨⟨rfl, rfl⟩, 1⟩

/-- First parallel link `0 → 1` (`k = 0`) in `Parallel2Q`. -/
def parLink0 : Link Parallel2Q := ⟨0, 1, parArrow0⟩

/-- Second parallel link `0 → 1` (`k = 1`) in `Parallel2Q`. -/
def parLink1 : Link Parallel2Q := ⟨0, 1, parArrow1⟩

@[simp] theorem parLink0_idx : parLink0.2.2.2 = 0 := by rfl
@[simp] theorem parLink1_idx : parLink1.2.2.2 = 1 := by rfl

/-- Every link in `Parallel2Q` is either `parLink0` or `parLink1`. -/
theorem parallel2Q_link_cases (e : Link Parallel2Q) :
    e = parLink0 ∨ e = parLink1 := by
  rcases e with ⟨_, _, ⟨⟨rfl, rfl⟩, k⟩⟩
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `parLink0` and `parLink1` are distinct links. -/
theorem parLink0_ne_parLink1 : parLink0 ≠ parLink1 := by
  intro h
  have hk := congrArg (fun e : Link Parallel2Q ↦ e.2.2.2) h
  exact absurd hk (by decide)

/-- Simple path from `0` to `1` traversing `parLink0`. -/
def parPath0 : TauCeti.SimplePath Parallel2Q 0 1 :=
  ⟨(TauCeti.ArrowWalk.nil 0).cons parArrow0, by
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_nil]; decide⟩

/-- Simple path from `0` to `1` traversing `parLink1`. -/
def parPath1 : TauCeti.SimplePath Parallel2Q 0 1 :=
  ⟨(TauCeti.ArrowWalk.nil 0).cons parArrow1, by
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_nil]; decide⟩

private lemma parallel2Q_arrow_lt {u v : Fin 2} (a : Parallel2Q u v) : u.val < v.val := by
  rcases a.1.down with ⟨rfl, rfl⟩
  decide

private lemma parallel2Q_walk_le {u v : Fin 2} (p : TauCeti.ArrowWalk Parallel2Q u v) :
    u.val ≤ v.val := by
  induction p with
  | nil => exact le_rfl
  | cons _ a ih => exact (ih.trans_lt (parallel2Q_arrow_lt a)).le

private lemma parallel2Q_walk_00 (p : TauCeti.ArrowWalk Parallel2Q 0 0) : p = .nil 0 := by
  cases p with
  | nil => rfl
  | cons _ a => exact absurd a.1.down.2 (by decide)

/-- Every simple path from `0` to `1` in `Parallel2Q` is either `parPath0` or `parPath1`. -/
theorem parallel2Q_simplePath_cases (γ : TauCeti.SimplePath Parallel2Q 0 1) :
    γ = parPath0 ∨ γ = parPath1 := by
  rcases γ with ⟨p, _⟩
  cases p with
  | cons q a =>
    rcases a with ⟨⟨rfl, _⟩, k⟩
    have hq := parallel2Q_walk_00 q
    subst hq
    fin_cases k
    · exact Or.inl (Subtype.ext rfl)
    · exact Or.inr (Subtype.ext rfl)

private lemma parPath0_arrows : parPath0.1.arrows = [parLink0] := by
  rw [parPath0, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil]
  rfl

private lemma parPath1_arrows : parPath1.1.arrows = [parLink1] := by
  rw [parPath1, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil]
  rfl

/-- `parPath0` and `parPath1` are distinct simple paths. -/
theorem parPath0_ne_parPath1 : parPath0 ≠ parPath1 := by
  intro h
  have harr := congrArg (fun r : TauCeti.SimplePath Parallel2Q 0 1 ↦ r.1.arrows) h
  rw [parPath0_arrows, parPath1_arrows] at harr
  exact parLink0_ne_parLink1 (List.head_eq_of_cons_eq harr)

/-- `Parallel2Q` is a valid traffic network from `0` to `1`. -/
instance instIsTrafficNetworkParallel2Q : IsTrafficNetwork Parallel2Q 0 1 where
  loopFree v := ⟨fun a ↦ absurd (a.1.down.1.symm.trans a.1.down.2) (by decide)⟩
  ne := by decide
  reachable := ⟨parPath0⟩
  everyLinkOnPath e := by
    rcases parallel2Q_link_cases e with rfl | rfl
    · exact ⟨parPath0, by rw [parPath0_arrows]; simp⟩
    · exact ⟨parPath1, by rw [parPath1_arrows]; simp⟩

/-- `Parallel2Q` is an acyclic multigraph. -/
instance instIsAcyclicNetworkParallel2Q : IsAcyclicNetwork Parallel2Q where
  acyclic v p := by
    cases p with
    | nil => rfl
    | cons q a =>
      exact absurd ((parallel2Q_walk_le q).trans_lt (parallel2Q_arrow_lt a)) (lt_irrefl v.val)

private lemma parallel2Q_univ_links :
    (Finset.univ : Finset (Link Parallel2Q)) = {parLink0, parLink1} := by
  ext e
  simpa using parallel2Q_link_cases e

/-- Equilibrium flow on `parLink0` equals the path flow on `parPath0`. -/
theorem eqFlow_parallel2Q_parLink0 (z : EuclideanSpace ℝ (TauCeti.SimplePath Parallel2Q 0 1)) :
    eqFlow Parallel2Q 0 1 z parLink0 = z parPath0 := by
  classical
  have huniv : (Finset.univ : Finset (TauCeti.SimplePath Parallel2Q 0 1)) =
      {parPath0, parPath1} := by ext γ; simpa using parallel2Q_simplePath_cases γ
  rw [eqFlow_apply_eq_sum_filter, Finset.sum_filter, huniv,
    Finset.sum_pair parPath0_ne_parPath1, parPath0_arrows, parPath1_arrows]
  simp [parLink0_ne_parLink1]

/-- Equilibrium flow on `parLink1` equals the path flow on `parPath1`. -/
theorem eqFlow_parallel2Q_parLink1 (z : EuclideanSpace ℝ (TauCeti.SimplePath Parallel2Q 0 1)) :
    eqFlow Parallel2Q 0 1 z parLink1 = z parPath1 := by
  classical
  have huniv : (Finset.univ : Finset (TauCeti.SimplePath Parallel2Q 0 1)) =
      {parPath0, parPath1} := by ext γ; simpa using parallel2Q_simplePath_cases γ
  rw [eqFlow_apply_eq_sum_filter, Finset.sum_filter, huniv,
    Finset.sum_pair parPath0_ne_parPath1, parPath0_arrows, parPath1_arrows]
  simp [parLink0_ne_parLink1.symm]

/-- Path cost of `parPath0` equals the link cost on `parLink0`. -/
theorem pathCost_parallel2Q_parPath0 (c : EuclideanSpace ℝ (Link Parallel2Q)) :
    pathCost Parallel2Q 0 1 c parPath0 = c parLink0 := by
  rw [pathCost_apply_eq_sum_filter, Finset.sum_filter, parallel2Q_univ_links,
    Finset.sum_pair parLink0_ne_parLink1, parPath0_arrows]
  simp [parLink0_ne_parLink1.symm]

/-- Path cost of `parPath1` equals the link cost on `parLink1`. -/
theorem pathCost_parallel2Q_parPath1 (c : EuclideanSpace ℝ (Link Parallel2Q)) :
    pathCost Parallel2Q 0 1 c parPath1 = c parLink1 := by
  rw [pathCost_apply_eq_sum_filter, Finset.sum_filter, parallel2Q_univ_links,
    Finset.sum_pair parLink0_ne_parLink1, parPath1_arrows]
  simp [parLink0_ne_parLink1]

/-- The minimum `0`–`1` cut capacity of `Parallel2Q` is the sum of the two parallel link
capacities. -/
theorem minCutCapacity_parallel2Q (C : Link Parallel2Q → ℝ≥0∞) :
    minCutCapacity Parallel2Q C 0 1 = C parLink0 + C parLink1 := by
  have hcut : ∀ U : Finset (Fin 2), (0 : Fin 2) ∈ U → (1 : Fin 2) ∉ U →
      cutCapacity Parallel2Q C U = C parLink0 + C parLink1 := fun U h0 h1 ↦ by
    rw [cutCapacity_def, Finset.sum_filter, parallel2Q_univ_links,
      Finset.sum_pair parLink0_ne_parLink1]
    simp [parLink0, parLink1, h0, h1]
  refine le_antisymm ((minCutCapacity_le C (U := {0}) (by simp) (by decide)).trans_eq
    (hcut {0} (by simp) (by decide))) ?_
  rw [minCutCapacity_def]
  refine le_iInf₂ fun U hU ↦ ?_
  obtain ⟨-, h0, h1⟩ := Finset.mem_filter.1 hU
  exact (hcut U h0 h1).ge

/-- Asymmetric exponential flow-density profile on `Parallel2Q`: capacity `1` (`expFlowDensity 1`)
on `parLink0` and capacity `2` (`expFlowDensity 2`) on `parLink1`. -/
noncomputable def asymParFlowDensity (e : Link Parallel2Q) : ℝ → ℝ :=
  if e.2.2.2 = 0 then expFlowDensity 1 else expFlowDensity 2

/-- Definitional expansion of `asymParFlowDensity`. -/
theorem asymParFlowDensity_def (e : Link Parallel2Q) :
    asymParFlowDensity e = if e.2.2.2 = 0 then expFlowDensity 1 else expFlowDensity 2 := by rfl

@[simp]
theorem asymParFlowDensity_parLink0 : asymParFlowDensity parLink0 = expFlowDensity 1 := by
  rw [asymParFlowDensity_def]; rfl

@[simp]
theorem asymParFlowDensity_parLink1 : asymParFlowDensity parLink1 = expFlowDensity 2 := by
  rw [asymParFlowDensity_def]; rfl

/-- Both links of `asymParFlowDensity` satisfy `IsFlowDensity`. -/
theorem isFlowDensity_asymParFlowDensity (e : Link Parallel2Q) :
    IsFlowDensity (asymParFlowDensity e) := by
  rcases parallel2Q_link_cases e with rfl | rfl <;> exact isFlowDensity_expFlowDensity (by norm_num)

/-- The minimum `0`–`1` cut capacity of `(Parallel2Q, asymParFlowDensity)` equals `3`. -/
theorem minCutCapacity_parallel2Q_asymParFlowDensity :
    minCutCapacity Parallel2Q (netCap asymParFlowDensity) 0 1 = 3 := by
  rw [minCutCapacity_parallel2Q, netCap_apply, netCap_apply, asymParFlowDensity_parLink0,
    asymParFlowDensity_parLink1, linkCapacity_expFlowDensity (by norm_num),
    linkCapacity_expFlowDensity (by norm_num)]
  norm_num

/-- Helper constructor for two-coordinate link flows `(y₀, y₁)` on `Parallel2Q`. -/
noncomputable def parFlowVec (y₀ y₁ : ℝ) : EuclideanSpace ℝ (Link Parallel2Q) :=
  WithLp.toLp 2 fun e ↦ if e.2.2.2 = 0 then y₀ else y₁

/-- Definitional expansion of `parFlowVec`. -/
theorem parFlowVec_def (y₀ y₁ : ℝ) :
    parFlowVec y₀ y₁ = WithLp.toLp 2 fun e ↦ if e.2.2.2 = 0 then y₀ else y₁ := by rfl

@[simp]
theorem parFlowVec_parLink0 (y₀ y₁ : ℝ) : parFlowVec y₀ y₁ parLink0 = y₀ := by
  rw [parFlowVec_def]; rfl

@[simp]
theorem parFlowVec_parLink1 (y₀ y₁ : ℝ) : parFlowVec y₀ y₁ parLink1 = y₁ := by
  rw [parFlowVec_def]; rfl

private theorem isGenWardropEq_marginalCost_parFlowVec {y₀ y₁ lam : ℝ}
    (hy₀ : 0 ≤ y₀) (hy₀_lt : y₀ < 1) (hy₁ : 0 ≤ y₁) (hy₁_lt : y₁ < 2)
    (hsum : y₀ + y₁ = lam)
    (hward0 : 0 < y₀ → (1 - y₀)⁻¹ ≤ (2 - y₁)⁻¹)
    (hward1 : 0 < y₁ → (2 - y₁)⁻¹ ≤ (1 - y₀)⁻¹) :
    IsGenWardropEq asymParFlowDensity
      (decentralizedPolicy fun e ↦ marginalCostTollLink (asymParFlowDensity e))
      0 1 lam (parFlowVec y₀ y₁) := by
  classical
  have huniv : (Finset.univ : Finset (TauCeti.SimplePath Parallel2Q 0 1)) =
      {parPath0, parPath1} := by ext γ; simpa using parallel2Q_simplePath_cases γ
  rw [isGenWardropEq_iff]
  let z : EuclideanSpace ℝ (TauCeti.SimplePath Parallel2Q 0 1) :=
    WithLp.toLp 2 fun γ ↦ if γ = parPath0 then y₀ else y₁
  have hz_S : z ∈ pathSimplex Parallel2Q 0 1 lam := by
    rw [mem_pathSimplex_iff, huniv, Finset.sum_pair parPath0_ne_parPath1]
    refine ⟨fun γ ↦ by dsimp [z]; split_ifs <;> linarith, ?_⟩
    simp [z, parPath0_ne_parPath1.symm, hsum]
  have hy_feas : parFlowVec y₀ y₁ ∈ feasibleFlows (netCap asymParFlowDensity) := by
    rw [mem_feasibleFlows_netCap_iff]
    intro e
    rcases parallel2Q_link_cases e with rfl | rfl
    · rw [asymParFlowDensity_parLink0, linkCapacity_expFlowDensity (by norm_num),
        parFlowVec_parLink0, mem_subCapacity]
      exact ⟨hy₀, (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hy₀_lt⟩
    · rw [asymParFlowDensity_parLink1, linkCapacity_expFlowDensity (by norm_num),
        parFlowVec_parLink1, mem_subCapacity]
      exact ⟨hy₁, (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hy₁_lt⟩
  have heq : parFlowVec y₀ y₁ = eqFlow Parallel2Q 0 1 z := by
    refine PiLp.ext fun e ↦ ?_
    rcases parallel2Q_link_cases e with rfl | rfl
    · rw [parFlowVec_parLink0, eqFlow_parallel2Q_parLink0]; simp [z]
    · rw [parFlowVec_parLink1, eqFlow_parallel2Q_parLink1]; simp [z, parPath0_ne_parPath1.symm]
  refine ⟨hy_feas, z, hz_S, heq, fun γ hγ γ' ↦ ?_⟩
  set c := latencyVec asymParFlowDensity (parFlowVec y₀ y₁) +
    decentralizedPolicy (fun e ↦ marginalCostTollLink (asymParFlowDensity e)) (parFlowVec y₀ y₁)
  have hc0 : c parLink0 = (1 - y₀)⁻¹ := by
    simp only [c, PiLp.add_apply, latencyVec_apply, decentralizedPolicy_apply,
      asymParFlowDensity_parLink0, parFlowVec_parLink0]
    exact latencyReal_add_marginalCostTollLink_expFlowDensity (by norm_num) hy₀ hy₀_lt
  have hc1 : c parLink1 = (2 - y₁)⁻¹ := by
    simp only [c, PiLp.add_apply, latencyVec_apply, decentralizedPolicy_apply,
      asymParFlowDensity_parLink1, parFlowVec_parLink1]
    exact latencyReal_add_marginalCostTollLink_expFlowDensity (by norm_num) hy₁ hy₁_lt
  rcases parallel2Q_simplePath_cases γ with rfl | rfl <;>
    rcases parallel2Q_simplePath_cases γ' with rfl | rfl
  · exact le_rfl
  · simp only [pathCost_parallel2Q_parPath0, pathCost_parallel2Q_parPath1, hc0, hc1]
    exact hward0 (by simpa [z] using hγ)
  · simp only [pathCost_parallel2Q_parPath0, pathCost_parallel2Q_parPath1, hc0, hc1]
    exact hward1 (by simpa [z, parPath0_ne_parPath1.symm] using hγ)
  · exact le_rfl

/-- At throughput `1`, the social optimum on `(Parallel2Q, asymParFlowDensity)` assigns flow `0`
to `parLink0` and flow `1` to `parLink1`. -/
theorem socialOptimum_parallel2Q_asymParFlowDensity_one :
    socialOptimum Parallel2Q asymParFlowDensity 0 1 1 = parFlowVec 0 1 := by
  have : ∀ e, IsFlowDensity (asymParFlowDensity e) := isFlowDensity_asymParFlowDensity
  have hlt : ENNReal.ofReal 1 < minCutCapacity Parallel2Q (netCap asymParFlowDensity) 0 1 := by
    rw [minCutCapacity_parallel2Q_asymParFlowDensity]; norm_num
  rw [← wardropEq_marginalCostTollLink_eq_socialOptimum asymParFlowDensity zero_le_one hlt]
  exact (wardropEq_eq_iff zero_le_one hlt (fun _ ↦ continuousOn_marginalCostTollLink)
    (fun _ _ hs ↦ marginalCostTollLink_nonneg hs)
    (fun _ ↦ strictMonoOn_latencyReal_add_marginalCostTollLink) _).2
    (isGenWardropEq_marginalCost_parFlowVec le_rfl zero_lt_one zero_le_one (by norm_num)
      (by norm_num) (fun h ↦ (lt_irrefl 0 h).elim) (fun _ ↦ by norm_num))

/-- At throughput `2`, the social optimum on `(Parallel2Q, asymParFlowDensity)` assigns flow
`1 / 2` to `parLink0` and flow `3 / 2` to `parLink1`. -/
theorem socialOptimum_parallel2Q_asymParFlowDensity_two :
    socialOptimum Parallel2Q asymParFlowDensity 0 1 2 = parFlowVec (1 / 2) (3 / 2) := by
  have : ∀ e, IsFlowDensity (asymParFlowDensity e) := isFlowDensity_asymParFlowDensity
  have hlt : ENNReal.ofReal 2 < minCutCapacity Parallel2Q (netCap asymParFlowDensity) 0 1 := by
    rw [minCutCapacity_parallel2Q_asymParFlowDensity]; norm_num
  rw [← wardropEq_marginalCostTollLink_eq_socialOptimum asymParFlowDensity (by norm_num) hlt]
  exact (wardropEq_eq_iff (by norm_num) hlt (fun _ ↦ continuousOn_marginalCostTollLink)
    (fun _ _ hs ↦ marginalCostTollLink_nonneg hs)
    (fun _ ↦ strictMonoOn_latencyReal_add_marginalCostTollLink) _).2
    (isGenWardropEq_marginalCost_parFlowVec (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num))

/-- **Non-robustness of precomputed constant marginal cost tolls under throughput changes**:
constant marginal cost tolls precomputed at throughput `1` fail to induce the social optimum flow
when exogenous throughput shifts to `2`. -/
theorem wardropEq_constMarginalTollLink_parallel2Q_ne_socialOptimum :
    wardropEq Parallel2Q asymParFlowDensity
      (constMarginalTollLink Parallel2Q asymParFlowDensity 0 1 1) 0 1 2 ≠
      socialOptimum Parallel2Q asymParFlowDensity 0 1 2 := by
  have : ∀ e, IsFlowDensity (asymParFlowDensity e) := isFlowDensity_asymParFlowDensity
  intro heq
  have hlt1 : ENNReal.ofReal 1 < minCutCapacity Parallel2Q (netCap asymParFlowDensity) 0 1 := by
    rw [minCutCapacity_parallel2Q_asymParFlowDensity]; norm_num
  have hlt2 : ENNReal.ofReal 2 < minCutCapacity Parallel2Q (netCap asymParFlowDensity) 0 1 := by
    rw [minCutCapacity_parallel2Q_asymParFlowDensity]; norm_num
  have hy1_sub : ∀ e, socialOptimum Parallel2Q asymParFlowDensity 0 1 1 e ∈
      subCapacity (linkCapacity (asymParFlowDensity e)) :=
    (mem_feasibleFlows_netCap_iff asymParFlowDensity _).1
      (socialOptimum_mem_feasibleFlows asymParFlowDensity zero_le_one hlt1)
  have hward : IsGenWardropEq asymParFlowDensity
      (decentralizedPolicy (constMarginalTollLink Parallel2Q asymParFlowDensity 0 1 1))
      0 1 2 (parFlowVec (1 / 2) (3 / 2)) := by
    rw [← socialOptimum_parallel2Q_asymParFlowDensity_two]
    exact (wardropEq_eq_iff (ωLink := constMarginalTollLink Parallel2Q asymParFlowDensity 0 1 1)
      (by norm_num) hlt2
      (fun _ ↦ by rw [constMarginalTollLink_def]; exact continuousOn_const)
      (fun e _ _ ↦ by
        rw [constMarginalTollLink_apply]; exact marginalCostTollLink_nonneg (hy1_sub e))
      (fun _ ↦ by
        rw [constMarginalTollLink_def]; exact strictMonoOn_latencyReal_add monotoneOn_const)
      _).1 heq
  obtain ⟨-, z, -, hz_eq, hmin⟩ := (isGenWardropEq_iff _ _ _ _ _ _).1 hward
  have hz0 : z parPath0 = 1 / 2 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Link Parallel2Q) ↦ v parLink0) hz_eq
    rw [parFlowVec_parLink0, eqFlow_parallel2Q_parLink0] at h
    exact h.symm
  have hz1 : z parPath1 = 3 / 2 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Link Parallel2Q) ↦ v parLink1) hz_eq
    rw [parFlowVec_parLink1, eqFlow_parallel2Q_parLink1] at h
    exact h.symm
  have hle01 := hmin parPath0 (by linarith) parPath1
  simp only [pathCost_parallel2Q_parPath0, pathCost_parallel2Q_parPath1, PiLp.add_apply,
    latencyVec_apply, decentralizedPolicy_apply, constMarginalTollLink_apply,
    socialOptimum_parallel2Q_asymParFlowDensity_one, asymParFlowDensity_parLink0,
    asymParFlowDensity_parLink1, parFlowVec_parLink0, parFlowVec_parLink1,
    marginalCostTollLink_zero, add_zero] at hle01
  rw [latencyReal_expFlowDensity_pos (by norm_num) (by norm_num) (by norm_num),
    latencyReal_expFlowDensity_pos (by norm_num) (by norm_num) (by norm_num),
    marginalCostTollLink_expFlowDensity_eq_sub (by norm_num) (by norm_num) (by norm_num),
    latencyReal_expFlowDensity_pos (by norm_num) (by norm_num) (by norm_num)] at hle01
  have h4 : Real.log (2 / (2 - 3 / 2)) = 2 * Real.log 2 := by
    have h4eq : (2 : ℝ) / (2 - 3 / 2) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4eq, Real.log_pow]; norm_num
  have h2a : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  have h2b : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  rw [h4, h2a, h2b] at hle01
  linarith [Real.log_two_gt_d9]

/-- In contrast to constant marginal cost tolls, dynamic feedback marginal cost tolls align the
generalized Wardrop equilibrium on `(Parallel2Q, asymParFlowDensity)` with the social optimum
simultaneously for every admissible throughput `0 ≤ lam` with `ENNReal.ofReal lam < 3`. -/
theorem wardropEq_marginalCostTollLink_parallel2Q_eq_socialOptimum {lam : ℝ} (hlam : 0 ≤ lam)
    (hlt : ENNReal.ofReal lam < 3) :
    wardropEq Parallel2Q asymParFlowDensity
      (fun e ↦ marginalCostTollLink (asymParFlowDensity e)) 0 1 lam =
      socialOptimum Parallel2Q asymParFlowDensity 0 1 lam := by
  have : ∀ e, IsFlowDensity (asymParFlowDensity e) := isFlowDensity_asymParFlowDensity
  exact wardropEq_marginalCostTollLink_eq_socialOptimum asymParFlowDensity hlam
    (minCutCapacity_parallel2Q_asymParFlowDensity.symm ▸ hlt)

end ParallelNetworkAndConstantTollNonRobustness

end Papers.arxiv_1902_00946
