module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Han, Yoshiharu Kohayakawa, Shoham
   Letzter, Guilherme Oliveira Mota, Olaf Parczyk, "The size-Ramsey number of 3-uniform tight
   paths", arXiv:1907.08086v3 (submitted 2019; published in Advances in Combinatorics, 2021:5),
   https://arxiv.org/abs/1907.08086, DOI: https://doi.org/10.19086/aic.24581. Original paper
   copyright (c) 2019–2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `(2,3)`-Graphs, Depth-First Search, and Transversal-Free Subsets

This module formalizes Section 3 of `arXiv:1907.08086v3` (*Advances in Combinatorics* 2021:5)
under standard Lean axioms: `(2,3)`-graphs, `(2,3)`-paths, transversals across vertex subsets, the
Depth-First Search traversal algorithm over `k` vertex parts, its active-path, coverage,
cardinality, and termination properties, a concrete counterexample to the literal active-witness
inclusion clause, and the inductive existence of large pairwise disjoint subsets with no
transversal.

## Main declarations

* `Papers.arxiv_1907_08086.TwoThreeGraph`: `(2,3)`-graphs with symmetric loopless `2`-edges and
  symmetric-in-pair `3`-edges on distinct vertex triples.
* `Papers.arxiv_1907_08086.TwoThreeGraph.IsTwoThreePathWith`,
  `Papers.arxiv_1907_08086.TwoThreeGraph.IsTwoThreePath`,
  `Papers.arxiv_1907_08086.TwoThreeGraph.HasTwoThreePath`: `(2,3)`-paths with distinct external
  `3`-edge witnesses and prefix monotonicity (`HasTwoThreePath.mono`).
* `Papers.arxiv_1907_08086.TwoThreeGraph.HasTransversal`: transversal `2`-edges and `3`-edges
  with respect to a `k`-tuple of vertex subsets.
* `Papers.arxiv_1907_08086.DfsState`, `Papers.arxiv_1907_08086.dfsInit`,
  `Papers.arxiv_1907_08086.dfsStep`, `Papers.arxiv_1907_08086.dfsIter`: state and transition
  function of the `(2,3)`-graph Depth-First Search algorithm.
* `Papers.arxiv_1907_08086.DfsInvariantA1`, `Papers.arxiv_1907_08086.DfsInvariantA2`,
  `Papers.arxiv_1907_08086.dfsIter_invariants`,
  `Papers.arxiv_1907_08086.exists_dfsIter_terminates`: active-path invariant, refined coverage
  and disjointness invariant, and termination within `2 * #(Vₖ)` iterations.
* `Papers.arxiv_1907_08086.not_dfs_literal_prop_Vcovered`: counterexample on `Fin 3` refuting
  the literal active-witness inclusion `W_U ⊆ T₁ ∪ ⋯ ∪ T_{k-1}` during active execution.
* `Papers.arxiv_1907_08086.exists_disjoint_parts_no_transversal`: existence of `k` pairwise
  disjoint vertex subsets of size at least `c * n` with no transversal in any `(2,3)`-graph on at
  least `5 ^ (k - 1) * c * n` vertices avoiding `(2,3)`-paths of order `n`.

## Source correspondence

* `tight.tex`, Section 3: `TwoThreeGraph`, `TwoThreeGraph.IsTwoThreePathWith`,
  `TwoThreeGraph.IsTwoThreePath`, `TwoThreeGraph.HasTwoThreePath`, `TwoThreeGraph.HasTransversal`.
* Algorithm 1, Properties `(A1)` and `(A2)`, and Lemma 5: `DfsState`, `dfsInit`, `dfsStep`,
  `dfsIter`, `DfsInvariantA1`, `DfsInvariantA2`, `dfsIter_invariants`, `exists_dfsIter_terminates`.
* Lemma 6: `exists_disjoint_parts_no_transversal`.

## Formalization notes

* In Property `(A2)` (`tight.tex` line 385) and the proof of Lemma 5 (`tight.tex` line 457), the
  active `3`-edge witness set `W_U` is stated to satisfy `W_U ⊆ T₁ ∪ ⋯ ∪ T_{k-1}`. However,
  Algorithm 1 line 7 (`tight.tex` line 404) selects witnesses from `T₁ ∪ ⋯ ∪ Tₖ` and line 12
  (`tight.tex` line 412) deletes each chosen witness `w` from its part `Tᵢ` when inserting `w`
  into `W_U`, so `W_U` is disjoint from `T₁ ∪ ⋯ ∪ Tₖ` rather than contained in `T₁ ∪ ⋯ ∪ T_{k-1}`.
  Theorem `not_dfs_literal_prop_Vcovered` exhibits a `3`-vertex instance (`k = 2`, `V₁ = {0}`,
  `V₂ = {1, 2}`, single `3`-edge `{1, 2}(0)`) on which `W_U = {0}` and `T₁ = ∅` after two active
  loop steps. Replacing this clause by `W_U ⊆ (V₁ ∪ ⋯ ∪ Vₖ) \ (T₁ ∪ ⋯ ∪ Tₖ)` alongside pairwise
  disjointness of `S`, `U`, `W_S`, `W_U`, and `T₁ ∪ ⋯ ∪ Tₖ` (`DfsInvariantA2`) holds throughout
  and suffices without change for Lemma 6 (`exists_disjoint_parts_no_transversal`).
-/

public section

open scoped Finset

namespace Papers.arxiv_1907_08086

/-- A `(2,3)`-graph on vertex type `V`, consisting of loopless symmetric `2`-edges `Adj2 u v`
and `3`-edges `Adj3 u v w` symmetric in the first two coordinates on pairwise distinct triples. -/
@[ext]
structure TwoThreeGraph (V : Type*) where
  /-- The `2`-edge relation `uv`. -/
  Adj2 : V → V → Prop
  /-- The `3`-edge relation `uv(w)`. -/
  Adj3 : V → V → V → Prop
  /-- Symmetry of `2`-edges: `uv` is an edge implies `vu` is an edge. -/
  adj2_symm : ∀ ⦃u v⦄, Adj2 u v → Adj2 v u
  /-- Looplessness of `2`-edges: `uu` is never an edge. -/
  adj2_loopless : ∀ u, ¬ Adj2 u u
  /-- Symmetry of `3`-edges in the first two vertices: `uv(w)` implies `vu(w)`. -/
  adj3_symm : ∀ ⦃u v w⦄, Adj3 u v w → Adj3 v u w
  /-- Distinctness of the first two vertices of a `3`-edge. -/
  adj3_ne₁₂ : ∀ ⦃u v w⦄, Adj3 u v w → u ≠ v
  /-- Distinctness of the first and third vertices of a `3`-edge. -/
  adj3_ne₁₃ : ∀ ⦃u v w⦄, Adj3 u v w → u ≠ w
  /-- Distinctness of the second and third vertices of a `3`-edge. -/
  adj3_ne₂₃ : ∀ ⦃u v w⦄, Adj3 u v w → v ≠ w

namespace TwoThreeGraph

section Basic

variable {V : Type*} (F : TwoThreeGraph V)

/-- The empty `(2,3)`-graph on `V` with no `2`-edges and no `3`-edges. -/
def empty (V : Type*) : TwoThreeGraph V where
  Adj2 _ _ := False
  Adj3 _ _ _ := False
  adj2_symm _ _ h := h
  adj2_loopless _ h := h
  adj3_symm _ _ _ h := h
  adj3_ne₁₂ _ _ _ h := h.elim
  adj3_ne₁₃ _ _ _ h := h.elim
  adj3_ne₂₃ _ _ _ h := h.elim

@[simp, grind =] theorem empty_adj2 (u v : V) : (empty V).Adj2 u v ↔ False := Iff.rfl
@[simp, grind =] theorem empty_adj3 (u v w : V) : (empty V).Adj3 u v w ↔ False := Iff.rfl

/-- Symmetry equivalence for `2`-edges. -/
theorem adj2_comm {u v : V} : F.Adj2 u v ↔ F.Adj2 v u :=
  ⟨fun h ↦ F.adj2_symm h, fun h ↦ F.adj2_symm h⟩

/-- Symmetry equivalence in the first two vertices for `3`-edges. -/
theorem adj3_comm {u v w : V} : F.Adj3 u v w ↔ F.Adj3 v u w :=
  ⟨fun h ↦ F.adj3_symm h, fun h ↦ F.adj3_symm h⟩

@[simp] theorem not_adj2_self (u : V) : ¬ F.Adj2 u u := F.adj2_loopless u

/-- Distinctness of endpoints of any `2`-edge. -/
theorem adj2_ne {u v : V} (h : F.Adj2 u v) : u ≠ v := fun huv ↦ F.adj2_loopless u (huv ▸ h)

@[simp] theorem not_adj3_self₁₂ (u w : V) : ¬ F.Adj3 u u w := fun h ↦ F.adj3_ne₁₂ h rfl
@[simp] theorem not_adj3_self₁₃ (u v : V) : ¬ F.Adj3 u v u := fun h ↦ F.adj3_ne₁₃ h rfl
@[simp] theorem not_adj3_self₂₃ (u v : V) : ¬ F.Adj3 u v v := fun h ↦ F.adj3_ne₂₃ h rfl

end Basic

section PathsAndTransversals

variable {V : Type*} (F : TwoThreeGraph V)

/-- Predicate stating that `x : Fin m → V` is a `(2,3)`-path in `F` witnessed by the step
certificates `w : Fin (m - 1) → Option V`, where `w i = none` certifies a `2`-edge `x_i x_{i+1}`
and `w i = some z` certifies a `3`-edge `x_i x_{i+1}(z)` using pairwise distinct external vertices
`z ∉ Set.range x`. -/
def IsTwoThreePathWith {m : ℕ} (x : Fin m → V) (w : Fin (m - 1) → Option V) : Prop :=
  Function.Injective x ∧
  (∀ i : Fin (m - 1),
    match w i with
    | none => F.Adj2 (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩)
    | some z => z ∉ Set.range x ∧ F.Adj3 (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩) z) ∧
  (∀ i j : Fin (m - 1), ∀ z : V, w i = some z → w j = some z → i = j)

/-- Unfolding characterization of `IsTwoThreePathWith`. -/
theorem isTwoThreePathWith_def {m : ℕ} (x : Fin m → V) (w : Fin (m - 1) → Option V) :
    F.IsTwoThreePathWith x w ↔
      Function.Injective x ∧
      (∀ i : Fin (m - 1),
        match w i with
        | none => F.Adj2 (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩)
        | some z => z ∉ Set.range x ∧ F.Adj3 (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩) z) ∧
      (∀ i j : Fin (m - 1), ∀ z : V, w i = some z → w j = some z → i = j) := Iff.rfl

/-- Predicate stating that `x : Fin m → V` forms a `(2,3)`-path of `m` vertices in `F`. -/
def IsTwoThreePath {m : ℕ} (x : Fin m → V) : Prop :=
  ∃ w : Fin (m - 1) → Option V, F.IsTwoThreePathWith x w

/-- Unfolding characterization of `IsTwoThreePath`. -/
theorem isTwoThreePath_def {m : ℕ} (x : Fin m → V) :
    F.IsTwoThreePath x ↔ ∃ w : Fin (m - 1) → Option V, F.IsTwoThreePathWith x w := Iff.rfl

/-- Predicate stating that `F` contains a `(2,3)`-path on `m` vertices. -/
def HasTwoThreePath (m : ℕ) : Prop := ∃ x : Fin m → V, F.IsTwoThreePath x

/-- Unfolding characterization of `HasTwoThreePath`. -/
theorem hasTwoThreePath_def (m : ℕ) :
    F.HasTwoThreePath m ↔ ∃ x : Fin m → V, F.IsTwoThreePath x := Iff.rfl

@[simp] theorem isTwoThreePath_zero (x : Fin 0 → V) : F.IsTwoThreePath x :=
  ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

@[simp] theorem hasTwoThreePath_zero : F.HasTwoThreePath 0 := ⟨Fin.elim0, F.isTwoThreePath_zero _⟩

@[simp] theorem isTwoThreePath_one (x : Fin 1 → V) : F.IsTwoThreePath x :=
  ⟨fun i ↦ i.elim0, Function.injective_of_subsingleton x, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

@[simp] theorem hasTwoThreePath_one [Nonempty V] : F.HasTwoThreePath 1 :=
  let ⟨v₀⟩ := ‹Nonempty V›; ⟨fun _ ↦ v₀, F.isTwoThreePath_one _⟩

/-- Prefix restriction of a `(2,3)`-path with explicit step witnesses. -/
theorem IsTwoThreePathWith.take {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {x : Fin m₂ → V}
    {w : Fin (m₂ - 1) → Option V} (h : F.IsTwoThreePathWith x w) :
    F.IsTwoThreePathWith (fun i : Fin m₁ ↦ x (Fin.castLE hle i))
      (fun i : Fin (m₁ - 1) ↦ w (Fin.castLE (by omega) i)) := by
  rcases h with ⟨hinj, hstep, hdist⟩
  refine ⟨fun i j hij ↦ Fin.castLE_injective hle (hinj hij), fun i ↦ ?_,
    fun i j z hwi hwj ↦ Fin.castLE_injective (by omega) (hdist _ _ z hwi hwj)⟩
  dsimp only
  have hi := hstep (Fin.castLE (by omega) i)
  cases hw : w (Fin.castLE (by omega) i) with
  | none => rw [hw] at hi; exact hi
  | some z => rw [hw] at hi; exact ⟨fun ⟨j, hj⟩ ↦ hi.1 ⟨Fin.castLE hle j, hj⟩, hi.2⟩

/-- Monotonicity of `(2,3)`-path existence: if `F` has a `(2,3)`-path on `m₂` vertices and
`m₁ ≤ m₂`, then `F` has a `(2,3)`-path on `m₁` vertices. -/
theorem HasTwoThreePath.mono {F : TwoThreeGraph V} {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    (h : F.HasTwoThreePath m₂) : F.HasTwoThreePath m₁ :=
  let ⟨_, _, hw⟩ := h; ⟨_, _, hw.take F hle⟩

/-- Predicate stating that `F` has an edge that is a transversal with respect to `parts`:
either a `2`-edge between two distinct parts, or a `3`-edge with vertices in three pairwise
distinct parts. -/
def HasTransversal {k : ℕ} (parts : Fin k → Finset V) : Prop :=
  (∃ i j : Fin k, i ≠ j ∧ ∃ u ∈ parts i, ∃ v ∈ parts j, F.Adj2 u v) ∨
  (∃ i j r : Fin k, i ≠ j ∧ i ≠ r ∧ j ≠ r ∧
    ∃ u ∈ parts i, ∃ v ∈ parts j, ∃ w ∈ parts r, F.Adj3 u v w)

/-- Unfolding characterization of `HasTransversal`. -/
theorem hasTransversal_def {k : ℕ} (parts : Fin k → Finset V) :
    F.HasTransversal parts ↔
      (∃ i j : Fin k, i ≠ j ∧ ∃ u ∈ parts i, ∃ v ∈ parts j, F.Adj2 u v) ∨
      (∃ i j r : Fin k, i ≠ j ∧ i ≠ r ∧ j ≠ r ∧
        ∃ u ∈ parts i, ∃ v ∈ parts j, ∃ w ∈ parts r, F.Adj3 u v w) := Iff.rfl

@[simp] theorem not_hasTransversal_of_le_one {k : ℕ} (hk : k ≤ 1) (parts : Fin k → Finset V) :
    ¬ F.HasTransversal parts := by
  rintro (⟨i, j, hij, -⟩ | ⟨i, j, _, hij, -⟩) <;> exact hij (Fin.ext (by omega))

/-- Subset monotonicity of transversals: enlarging each part preserves any existing transversal. -/
theorem HasTransversal.mono {F : TwoThreeGraph V} {k : ℕ} {parts' parts : Fin k → Finset V}
    (hsub : ∀ i, parts' i ⊆ parts i) (h : F.HasTransversal parts') : F.HasTransversal parts := by
  rcases h with ⟨i, j, hij, u, hu, v, hv, hadj⟩ |
    ⟨i, j, r, hij, hir, hjr, u, hu, v, hv, w, hw, hadj⟩
  · exact Or.inl ⟨i, j, hij, u, hsub i hu, v, hsub j hv, hadj⟩
  · exact Or.inr ⟨i, j, r, hij, hir, hjr, u, hsub i hu, v, hsub j hv, w, hsub r hw, hadj⟩

end PathsAndTransversals

end TwoThreeGraph

section DfsAlgorithm

/-- State of the `(2,3)`-graph Depth-First Search algorithm over `k` vertex subsets:
active path `uPath`, step witnesses `wActive`, active witness set `W_U`, backtracked set `S`,
retired witness set `W_S`, and remaining unexplored subsets `T`. -/
structure DfsState (V : Type*) (k : ℕ) where
  /-- Active `(2,3)`-path `U = (u₁, …, uₘ)`. -/
  uPath : List V
  /-- Step certificates along `uPath` (`none` for `2`-edges, `some w` for `3`-edges). -/
  wActive : List (Option V)
  /-- Active `3`-edge witness set `W_U`. -/
  W_U : Finset V
  /-- Processed vertex set `S`. -/
  S : Finset V
  /-- Retired `3`-edge witness set `W_S`. -/
  W_S : Finset V
  /-- Remaining unexplored parts `T₁, …, Tₖ`. -/
  T : Fin k → Finset V

/-- Initial state of the `(2,3)`-graph DFS algorithm on input parts `V₁, …, Vₖ`. -/
def dfsInit {V : Type*} {k : ℕ} (parts : Fin k → Finset V) : DfsState V k :=
  { uPath := [], wActive := [], W_U := ∅, S := ∅, W_S := ∅, T := parts }

/-- Union `T₁ ∪ ⋯ ∪ Tₖ` of the remaining unexplored subsets in `st`. -/
def dfsRemainingUnion {V : Type*} [DecidableEq V] {k : ℕ} (st : DfsState V k) : Finset V :=
  Finset.univ.biUnion st.T

section Step

variable {V : Type*} [LinearOrder V]

/-- Candidate extension set `T_ext` for the current active endpoint `uₘ`: vertices `v ∈ Tₖ`
such that either `uₘ v` is a `2`-edge or `uₘ v(w)` is a `3`-edge for some `w ∈ T₁ ∪ ⋯ ∪ Tₖ`. -/
noncomputable def dfsText {k : ℕ} (hk : 0 < k) (F : TwoThreeGraph V)
    (st : DfsState V k) (um : V) : Finset V := by
  classical
  exact (st.T ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩).filter fun v ↦
    F.Adj2 um v ∨ ∃ w ∈ dfsRemainingUnion st, F.Adj3 um v w

@[simp]
theorem mem_dfsText {k : ℕ} (hk : 0 < k) (F : TwoThreeGraph V) (st : DfsState V k) (um v : V) :
    v ∈ dfsText hk F st um ↔
      v ∈ st.T ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ∧
        (F.Adj2 um v ∨ ∃ w ∈ dfsRemainingUnion st, F.Adj3 um v w) := by
  classical simp [dfsText]

/-- One iteration of the `while Tₖ ≠ ∅` loop of the `(2,3)`-graph DFS algorithm.
When `Tₖ = ∅`, the state is stationary. -/
noncomputable def dfsStep {k : ℕ} (hk : 0 < k) (F : TwoThreeGraph V)
    (st : DfsState V k) : DfsState V k := by
  classical
  let kIdx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  exact
    if hTk : (st.T kIdx).Nonempty then
      match st.uPath.getLast? with
      | none =>
        let v := (st.T kIdx).min' hTk
        { uPath := [v], wActive := [], W_U := st.W_U, S := st.S, W_S := st.W_S,
          T := fun i ↦ if i = kIdx then (st.T kIdx).erase v else st.T i }
      | some um =>
        let tExt := dfsText hk F st um
        if hExt : tExt.Nonempty then
          let v := tExt.min' hExt
          if F.Adj2 um v then
            { uPath := st.uPath ++ [v], wActive := st.wActive ++ [none],
              W_U := st.W_U, S := st.S, W_S := st.W_S,
              T := fun i ↦ if i = kIdx then (st.T kIdx).erase v else st.T i }
          else
            let wCand := (dfsRemainingUnion st).filter (fun w ↦ F.Adj3 um v w)
            if hwCand : wCand.Nonempty then
              let w := wCand.min' hwCand
              { uPath := st.uPath ++ [v], wActive := st.wActive ++ [some w],
                W_U := insert w st.W_U, S := st.S, W_S := st.W_S,
                T := fun i ↦ ((if i = kIdx then (st.T kIdx).erase v else st.T i).erase w) }
            else st
        else
          { uPath := st.uPath.dropLast, wActive := st.wActive.dropLast,
            W_U := match st.wActive.getLast? with
              | some (some w) => st.W_U.erase w | _ => st.W_U,
            S := insert um st.S,
            W_S := match st.wActive.getLast? with
              | some (some w) => insert w st.W_S | _ => st.W_S,
            T := st.T }
    else st

/-- State of the `(2,3)`-graph DFS algorithm after `t` iterations of the `while` loop. -/
noncomputable def dfsIter {k : ℕ} (hk : 0 < k) (F : TwoThreeGraph V)
    (parts : Fin k → Finset V) : ℕ → DfsState V k
  | 0 => dfsInit parts
  | t + 1 => dfsStep hk F (dfsIter hk F parts t)

end Step

section Invariants

/-- Active-path invariant of the `(2,3)`-graph DFS algorithm: `U = (u₁, …, uₘ)` and `wActive`
form a `(2,3)`-path in `F`, and `W_U` is the exact set of `3`-edge witnesses along `U`. -/
def DfsInvariantA1 {V : Type*} {k : ℕ} (F : TwoThreeGraph V) (st : DfsState V k) : Prop :=
  ∃ hlen : st.wActive.length = st.uPath.length - 1,
    F.IsTwoThreePathWith
      (fun i : Fin st.uPath.length ↦ st.uPath[i.1])
      (fun i : Fin (st.uPath.length - 1) ↦ st.wActive[i.1]'(by omega)) ∧
    ∀ z : V, z ∈ st.W_U ↔ some z ∈ st.wActive

/-- Coverage, cardinality, and disjointness invariant of the `(2,3)`-graph DFS algorithm
(repairing the literal `W_U ⊆ T₁ ∪ ⋯ ∪ T_{k-1}` clause to
`W_U ⊆ (V₁ ∪ ⋯ ∪ Vₖ) \ (T₁ ∪ ⋯ ∪ Tₖ)` alongside pairwise disjointness of `S`, `U`, `W_S`, `W_U`,
and `T₁ ∪ ⋯ ∪ Tₖ` and full part coverage). -/
def DfsInvariantA2 {V : Type*} [DecidableEq V] {k : ℕ} (hk : 0 < k)
    (parts : Fin k → Finset V) (st : DfsState V k) : Prop :=
  let kIdx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  let U : Finset V := st.uPath.toFinset
  let rem : Finset V := dfsRemainingUnion st
  let allParts : Finset V := Finset.univ.biUnion parts
  st.S ⊆ parts kIdx ∧ U ⊆ parts kIdx ∧ st.W_U ⊆ allParts \ rem ∧ st.W_S ⊆ allParts \ rem ∧
  (∀ i : Fin k, st.T i ⊆ parts i) ∧ st.W_S.card ≤ st.S.card ∧
  st.W_U.card ≤ st.uPath.length - 1 ∧ Disjoint st.S U ∧ Disjoint st.S st.W_S ∧
  Disjoint st.S st.W_U ∧ Disjoint st.S rem ∧ Disjoint U st.W_S ∧ Disjoint U st.W_U ∧
  Disjoint U rem ∧ Disjoint st.W_S st.W_U ∧ Disjoint st.W_S rem ∧ Disjoint st.W_U rem ∧
  ∀ (i : Fin k) (x : V), x ∈ parts i →
    x ∈ st.T i ∨ x ∈ st.S ∨ x ∈ U ∨ x ∈ st.W_S ∨ x ∈ st.W_U

private lemma list_getLast?_eq_some_iff {α : Type*} {l : List α} {a : α} :
    l.getLast? = some a ↔ ∃ hne : l ≠ [], l[l.length - 1]'(by
      have := List.length_pos_iff.mpr hne; omega) = a := by
  cases l with
  | nil => simp
  | cons hd tl =>
    rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil hd tl)]; simp [List.getLast_eq_getElem]

private lemma mem_toFinset_iff_exists_fin {α : Type*} [DecidableEq α] {l : List α} {x : α} :
    x ∈ l.toFinset ↔ ∃ i : Fin l.length, l[i.1] = x := by
  rw [List.mem_toFinset, List.mem_iff_getElem]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, h⟩, fun ⟨⟨i, hi⟩, h⟩ ↦ ⟨i, hi, h⟩⟩

/-- Initial state `dfsInit parts` satisfies invariants `DfsInvariantA1` and `DfsInvariantA2`. -/
theorem dfsInit_invariants {V : Type*} [DecidableEq V] {k : ℕ} (hk : 0 < k)
    (F : TwoThreeGraph V) (parts : Fin k → Finset V) :
    DfsInvariantA1 F (dfsInit parts) ∧ DfsInvariantA2 hk parts (dfsInit parts) :=
  ⟨⟨rfl, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩, fun z ↦ by simp [dfsInit]⟩,
   ⟨Finset.empty_subset _, by simp [dfsInit], Finset.empty_subset _, Finset.empty_subset _,
    fun _ ↦ Finset.Subset.rfl, le_rfl, Nat.zero_le _, by simp [dfsInit], by simp [dfsInit],
    by simp [dfsInit], by simp [dfsInit], by simp [dfsInit], by simp [dfsInit],
    by simp [dfsInit], by simp [dfsInit], by simp [dfsInit], by simp [dfsInit],
    fun _ _ hx ↦ Or.inl hx⟩⟩

private lemma isTwoThreePathWith_append {V : Type*} (F : TwoThreeGraph V)
    {uPath : List V} {wActive : List (Option V)} {W_U : Finset V} {um v : V} {ow : Option V}
    (hne : uPath ≠ []) (hum : uPath[uPath.length - 1]'(by
      have := List.length_pos_iff.mpr hne; omega) = um)
    (hlen : wActive.length = uPath.length - 1)
    (hpath : F.IsTwoThreePathWith
      (fun i : Fin uPath.length ↦ uPath[i.1])
      (fun i : Fin (uPath.length - 1) ↦ wActive[i.1]'(by omega)))
    (hWU : ∀ z : V, z ∈ W_U ↔ some z ∈ wActive) (hv_not_U : v ∉ uPath) (hv_not_WU : v ∉ W_U)
    (how : match ow with
      | none => F.Adj2 um v
      | some w => w ∉ uPath ∧ w ≠ v ∧ w ∉ W_U ∧ F.Adj3 um v w) :
    F.IsTwoThreePathWith
      (fun i : Fin (uPath ++ [v]).length ↦ (uPath ++ [v])[i.1])
      (fun i : Fin ((uPath ++ [v]).length - 1) ↦
        (wActive ++ [ow])[i.1]'(by have := i.2; simp [hlen] at this ⊢; omega)) := by
  have hm_pos : 0 < uPath.length := List.length_pos_iff.mpr hne
  rcases hpath with ⟨hinj, hstep, hdist⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij; dsimp only at hij
    have hi_lt : i.1 < uPath.length + 1 := by simpa using i.2
    have hj_lt : j.1 < uPath.length + 1 := by simpa using j.2
    by_cases hi : i.1 < uPath.length
    · rw [List.getElem_append_left hi] at hij
      by_cases hj : j.1 < uPath.length
      · rw [List.getElem_append_left hj] at hij
        exact Fin.ext (Fin.mk.inj_iff.mp (@hinj ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij))
      · have hj_val : (uPath ++ [v])[j.1] = v := by simp [show j.1 = uPath.length by omega]
        exact False.elim (hv_not_U ((hij.trans hj_val) ▸ List.getElem_mem hi))
    · have hi_val : (uPath ++ [v])[i.1] = v := by simp [show i.1 = uPath.length by omega]
      by_cases hj : j.1 < uPath.length
      · rw [hi_val, List.getElem_append_left hj] at hij
        exact False.elim (hv_not_U (hij ▸ List.getElem_mem hj))
      · exact Fin.ext (by omega)
  · intro i
    have hi_lt : i.1 < uPath.length := by have := i.2; simp at this; omega
    by_cases hi_last : i.1 < uPath.length - 1
    · have hw_eq : (wActive ++ [ow])[i.1]'(by simp [hlen]; omega) =
          wActive[i.1]'(by omega) := List.getElem_append_left (by omega)
      have hx1 : (uPath ++ [v])[i.1]'(by simp; omega) = uPath[i.1] := List.getElem_append_left hi_lt
      have hx2 : (uPath ++ [v])[i.1 + 1]'(by simp; omega) = uPath[i.1 + 1]'(by omega) :=
        List.getElem_append_left (by omega)
      dsimp only; rw [hw_eq, hx1, hx2]
      have hprev := hstep ⟨i.1, hi_last⟩; dsimp only at hprev
      cases hw_val : wActive[i.1]'(by omega) with
      | none => rw [hw_val] at hprev; exact hprev
      | some z =>
        rw [hw_val] at hprev
        refine ⟨?_, hprev.2⟩
        rintro ⟨j, hzj⟩; dsimp only at hzj
        have hj_lt : j.1 < uPath.length + 1 := by simpa using j.2
        by_cases hj : j.1 < uPath.length
        · rw [List.getElem_append_left hj] at hzj; exact hprev.1 ⟨⟨j.1, hj⟩, hzj⟩
        · have hzv : (uPath ++ [v])[j.1] = v := by simp [show j.1 = uPath.length by omega]
          have hz_mem : z ∈ W_U := (hWU z).mpr (hw_val ▸ List.getElem_mem (by omega))
          exact hv_not_WU ((hzj.symm.trans hzv) ▸ hz_mem)
    · have hi_eq : i.1 = uPath.length - 1 := by omega
      have hw_eq : (wActive ++ [ow])[i.1]'(by simp [hlen]; omega) = ow := by
        rw [List.getElem_append_right (by omega)]; simp [hi_eq, hlen]
      have hx1 : (uPath ++ [v])[i.1]'(by simp; omega) = um := by
        rw [List.getElem_append_left hi_lt]; simpa [hi_eq] using hum
      have hx2 : (uPath ++ [v])[i.1 + 1]'(by simp; omega) = v := by
        simp [show i.1 + 1 = uPath.length by omega]
      dsimp only; rw [hw_eq, hx1, hx2]
      cases ow with
      | none => exact how
      | some w =>
        rcases how with ⟨hw_not_U, hw_ne_v, _, hadj3⟩
        refine ⟨?_, hadj3⟩
        rintro ⟨j, hwj⟩; dsimp only at hwj
        have hj_lt : j.1 < uPath.length + 1 := by simpa using j.2
        by_cases hj : j.1 < uPath.length
        · rw [List.getElem_append_left hj] at hwj; exact hw_not_U (hwj ▸ List.getElem_mem hj)
        · have hwv : (uPath ++ [v])[j.1] = v := by simp [show j.1 = uPath.length by omega]
          exact hw_ne_v (hwj.symm.trans hwv)
  · intro i j z hwi hwj; dsimp only at hwi hwj
    have hi_bound : i.1 < wActive.length + 1 := by have := i.2; simp [hlen] at this ⊢; omega
    have hj_bound : j.1 < wActive.length + 1 := by have := j.2; simp [hlen] at this ⊢; omega
    by_cases hi_lt : i.1 < wActive.length
    · rw [List.getElem_append_left hi_lt] at hwi
      by_cases hj_lt : j.1 < wActive.length
      · rw [List.getElem_append_left hj_lt] at hwj
        exact Fin.ext (Fin.mk.inj_iff.mp (hdist ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ z hwi hwj))
      · rw [List.getElem_append_right (by omega)] at hwj
        simp only [show j.1 = wActive.length by omega, Nat.sub_self, List.getElem_cons_zero] at hwj
        subst hwj; exact False.elim (how.2.2.1 ((hWU z).mpr (hwi ▸ List.getElem_mem hi_lt)))
    · rw [List.getElem_append_right (by omega)] at hwi
      simp only [show i.1 = wActive.length by omega, Nat.sub_self, List.getElem_cons_zero] at hwi
      by_cases hj_lt : j.1 < wActive.length
      · rw [List.getElem_append_left hj_lt] at hwj
        subst hwi; exact False.elim (how.2.2.1 ((hWU z).mpr (hwj ▸ List.getElem_mem hj_lt)))
      · exact Fin.ext (by omega)

private lemma dfsInvariantA1_dropLast {V : Type*} [DecidableEq V] {k : ℕ}
    (F : TwoThreeGraph V) (st : DfsState V k) (hA1 : DfsInvariantA1 F st) :
    DfsInvariantA1 F
      { uPath := st.uPath.dropLast, wActive := st.wActive.dropLast,
        W_U := match st.wActive.getLast? with | some (some w) => st.W_U.erase w | _ => st.W_U,
        S := st.S, W_S := st.W_S, T := st.T } := by
  unfold DfsInvariantA1; dsimp only
  rcases hA1 with ⟨hlen, hpath, hWU⟩
  by_cases hm : st.uPath.length ≤ 1
  · have hw_nil : st.wActive = [] := List.length_eq_zero_iff.mp (by omega)
    have hdrop_u : st.uPath.dropLast = [] := by
      rw [← List.length_eq_zero_iff, List.length_dropLast]; omega
    refine ⟨by simp [hw_nil, hdrop_u],
      ⟨fun i ↦ False.elim (by have := i.2; simp [hdrop_u] at this),
       fun i ↦ False.elim (by have := i.2; simp [hdrop_u] at this),
       fun i ↦ False.elim (by have := i.2; simp [hdrop_u] at this)⟩,
      fun z ↦ by
        have hnot : z ∉ st.W_U := by simp [hWU z, hw_nil]
        simp [hw_nil, hnot]⟩
  · push Not at hm
    have hw_ne : st.wActive ≠ [] := List.length_pos_iff.mp (by omega)
    have hlen_drop_u : st.uPath.dropLast.length = st.uPath.length - 1 := List.length_dropLast
    have hlen_drop_w : st.wActive.dropLast.length = st.wActive.length - 1 := List.length_dropLast
    refine ⟨by omega, ?_, ?_⟩
    · rcases hpath.take F (m₁ := st.uPath.dropLast.length) (by omega) with ⟨hinj, hstep, hdist⟩
      refine ⟨fun i j hij ↦ by
        dsimp only at hij; rw [List.getElem_dropLast, List.getElem_dropLast] at hij; exact hinj hij,
        ?_, fun i j z hwi hwj ↦ by
          dsimp only at hwi hwj; rw [List.getElem_dropLast] at hwi hwj; exact hdist i j z hwi hwj⟩
      intro i
      have hi_lt : i.1 < st.wActive.dropLast.length := by have := i.2; omega
      dsimp only; rw [List.getElem_dropLast, List.getElem_dropLast, List.getElem_dropLast]
      have hi_prev := hstep i; simp only [Fin.val_castLE] at hi_prev
      cases hw_val : st.wActive[i.1]'(by omega) with
      | none => rw [hw_val] at hi_prev; exact hi_prev
      | some z =>
        rw [hw_val] at hi_prev
        exact ⟨fun ⟨j, hzj⟩ ↦ by
          dsimp only at hzj; rw [List.getElem_dropLast] at hzj; exact hi_prev.1 ⟨j, hzj⟩, hi_prev.2⟩
    · intro z
      have hsplit : st.wActive = st.wActive.dropLast ++ [st.wActive.getLast hw_ne] :=
        (List.dropLast_append_getLast hw_ne).symm
      rw [List.getLast?_eq_getLast_of_ne_nil hw_ne]
      cases hlast_val : st.wActive.getLast hw_ne with
      | none => rw [hWU z, hsplit, hlast_val]; simp
      | some w =>
        simp only [Finset.mem_erase, hWU z]
        refine ⟨fun ⟨hne_zw, hmem⟩ ↦ ?_, fun hmem ↦ ⟨?_, hsplit ▸ List.mem_append_left _ hmem⟩⟩
        · rw [hsplit, hlast_val] at hmem
          exact (List.mem_append.mp hmem).elim id fun h ↦
            False.elim (hne_zw (Option.some.inj (List.mem_singleton.mp h)))
        · rintro rfl
          rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, hwi⟩
          rw [List.getElem_dropLast] at hwi
          have hlast_idx : st.wActive[st.wActive.length - 1] = some z := by
            rw [← List.getLast_eq_getElem hw_ne, hlast_val]
          have := Fin.mk.inj_iff.mp
            (hpath.2.2 ⟨i, by omega⟩ ⟨st.wActive.length - 1, by omega⟩ z hwi hlast_idx)
          omega

private lemma biUnion_erase_at {V : Type*} [DecidableEq V] {k : ℕ} {parts T : Fin k → Finset V}
    (hdisj : Pairwise (fun i j : Fin k ↦ Disjoint (parts i : Set V) (parts j : Set V)))
    (hT_sub : ∀ i, T i ⊆ parts i) {j : Fin k} {v : V} (hv : v ∈ T j) :
    Finset.univ.biUnion (fun i ↦ if i = j then (T j).erase v else T i) =
      (Finset.univ.biUnion T).erase v := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨hne, i, hi⟩ ↦
    ⟨i, by by_cases hij : i = j <;> [subst hij; skip] <;> simp [Finset.mem_erase, *]⟩⟩
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, Finset.mem_erase] at hi; exact ⟨hi.1, i, hi.2⟩
  · simp only [hij, ↓reduceIte] at hi
    exact ⟨fun hxv ↦ Set.disjoint_left.mp (hdisj hij) (hT_sub i hi) (hT_sub j (hxv ▸ hv)), i, hi⟩

private lemma biUnion_erase_all {V : Type*} [DecidableEq V] {k : ℕ} (f : Fin k → Finset V) (w : V) :
    Finset.univ.biUnion (fun i ↦ (f i).erase w) = (Finset.univ.biUnion f).erase w := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase]
  exact ⟨fun ⟨i, hne, hi⟩ ↦ ⟨hne, i, hi⟩, fun ⟨hne, i, hi⟩ ↦ ⟨i, hne, hi⟩⟩

private lemma dfsInvariantA2_step_insertU {V : Type*} [DecidableEq V] {k : ℕ} (hk : 0 < k)
    {parts : Fin k → Finset V} {st : DfsState V k} (hA2 : DfsInvariantA2 hk parts st)
    {uPath' : List V} {wActive' : List (Option V)} {W_U' : Finset V} {T' : Fin k → Finset V}
    {v : V} (hv : v ∈ st.T ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
    (hU' : uPath'.toFinset = insert v st.uPath.toFinset)
    (hrem_sub : Finset.univ.biUnion T' ⊆ (Finset.univ.biUnion st.T).erase v)
    (hT'_sub : ∀ i, T' i ⊆ st.T i)
    (hWU'_sub : W_U' ⊆ Finset.univ.biUnion parts \ Finset.univ.biUnion T')
    (hcWU' : W_U'.card ≤ uPath'.length - 1) (hdisj_S_WU' : Disjoint st.S W_U')
    (hdisj_U_WU' : Disjoint uPath'.toFinset W_U') (hdisj_WS_WU' : Disjoint st.W_S W_U')
    (hdisj_WU_rem' : Disjoint W_U' (Finset.univ.biUnion T'))
    (hcov' : ∀ (i : Fin k) (x : V), x ∈ st.T i → x ∈ T' i ∨ x = v ∨ x ∈ W_U')
    (hWU_mono : st.W_U ⊆ W_U') :
    DfsInvariantA2 hk parts
      { uPath := uPath', wActive := wActive', W_U := W_U', S := st.S, W_S := st.W_S, T := T' } := by
  set kIdx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  unfold DfsInvariantA2 dfsRemainingUnion at *; dsimp only at *
  rcases hA2 with ⟨hS_sub, hU_sub, _, hWS_sub, hT_sub, hcWS, _,
    hdisj_S_U, hdisj_S_WS, _, hdisj_S_rem, hdisj_U_WS, _, hdisj_U_rem, _, hdisj_WS_rem, _, hcov⟩
  have hv_rem : v ∈ Finset.univ.biUnion st.T :=
    Finset.mem_biUnion.mpr ⟨kIdx, Finset.mem_univ _, hv⟩
  have hrem_orig : Finset.univ.biUnion T' ⊆ Finset.univ.biUnion st.T :=
    hrem_sub.trans (Finset.erase_subset _ _)
  refine ⟨hS_sub, hU' ▸ Finset.insert_subset_iff.mpr ⟨hT_sub kIdx hv, hU_sub⟩, hWU'_sub,
    fun x hx ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hWS_sub hx)).1,
      fun h ↦ (Finset.mem_sdiff.mp (hWS_sub hx)).2 (hrem_orig h)⟩,
    fun i ↦ (hT'_sub i).trans (hT_sub i), hcWS, hcWU',
    hU' ▸ Finset.disjoint_insert_right.mpr ⟨Finset.disjoint_right.mp hdisj_S_rem hv_rem, hdisj_S_U⟩,
    hdisj_S_WS, hdisj_S_WU', hdisj_S_rem.mono_right hrem_orig,
    hU' ▸ Finset.disjoint_insert_left.mpr
      ⟨Finset.disjoint_right.mp hdisj_WS_rem hv_rem, hdisj_U_WS⟩, hdisj_U_WU',
    hU' ▸ Finset.disjoint_insert_left.mpr
      ⟨fun h ↦ (Finset.notMem_erase v _) (hrem_sub h), hdisj_U_rem.mono_right hrem_orig⟩,
    hdisj_WS_WU', hdisj_WS_rem.mono_right hrem_orig, hdisj_WU_rem', fun i x hx ↦ ?_⟩
  rcases hcov i x hx with hxT | hxS | hxU | hxWS | hxWU
  · rcases hcov' i x hxT with hxT' | rfl | hxWU'
    · exact Or.inl hxT'
    · exact Or.inr (Or.inr (Or.inl (hU' ▸ Finset.mem_insert_self _ _)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hxWU')))
  · exact Or.inr (Or.inl hxS)
  · exact Or.inr (Or.inr (Or.inl (hU' ▸ Finset.mem_insert_of_mem hxU)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hxWS)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (hWU_mono hxWU))))

private lemma dfsInvariantA2_step_ext2 {V : Type*} [DecidableEq V] {k : ℕ} (hk : 0 < k)
    {parts : Fin k → Finset V}
    (hdisj : Pairwise (fun i j : Fin k ↦ Disjoint (parts i : Set V) (parts j : Set V)))
    {st : DfsState V k} (hA2 : DfsInvariantA2 hk parts st) {wActive' : List (Option V)}
    {v : V} (hv : v ∈ st.T ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) :
    DfsInvariantA2 hk parts
      { uPath := st.uPath ++ [v], wActive := wActive', W_U := st.W_U, S := st.S, W_S := st.W_S,
        T := fun i ↦ if i = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ then
          (st.T ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩).erase v else st.T i } := by
  set kIdx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have hrem_eq := biUnion_erase_at hdisj hA2.2.2.2.2.1 hv
  have hU' : (st.uPath ++ [v]).toFinset = insert v st.uPath.toFinset := by ext x; simp
  have hv_not_WU : v ∉ st.W_U := Finset.disjoint_right.mp
    hA2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Finset.mem_biUnion.mpr ⟨kIdx, Finset.mem_univ _, hv⟩)
  refine dfsInvariantA2_step_insertU hk hA2 hv hU' (hrem_eq ▸ Finset.Subset.rfl)
    (fun i ↦ by split_ifs with hi <;> [rw [hi]; skip] <;> simp [Finset.erase_subset]) ?_
    (by have := hA2.2.2.2.2.2.2.1; simp only [List.length_append, List.length_singleton]; omega)
    hA2.2.2.2.2.2.2.2.2.2.1
    (hU' ▸ Finset.disjoint_insert_left.mpr ⟨hv_not_WU, hA2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
    hA2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (hrem_eq ▸ hA2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mono_right (Finset.erase_subset _ _))
    (fun i x hxT ↦ ?_) Finset.Subset.rfl
  · rw [hrem_eq]; intro x hx
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hA2.2.2.1 hx)).1,
      fun h ↦ (Finset.mem_sdiff.mp (hA2.2.2.1 hx)).2 (Finset.erase_subset _ _ h)⟩
  · split_ifs with hi
    · subst hi
      exact if hxv : x = v then Or.inr (Or.inl hxv) else Or.inl (Finset.mem_erase.mpr ⟨hxv, hxT⟩)
    · exact Or.inl hxT

private lemma dfsInvariantA2_step_ext3 {V : Type*} [DecidableEq V] {k : ℕ} (hk : 0 < k)
    {parts : Fin k → Finset V}
    (hdisj : Pairwise (fun i j : Fin k ↦ Disjoint (parts i : Set V) (parts j : Set V)))
    {st : DfsState V k} (hne_U : st.uPath ≠ []) (hA2 : DfsInvariantA2 hk parts st)
    {v w : V} (hv : v ∈ st.T ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
    (hw_rem : w ∈ dfsRemainingUnion st) (hvw : v ≠ w) :
    DfsInvariantA2 hk parts
      { uPath := st.uPath ++ [v], wActive := st.wActive ++ [some w],
        W_U := insert w st.W_U, S := st.S, W_S := st.W_S,
        T := fun i ↦ ((if i = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ then
          (st.T ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩).erase v else st.T i).erase w) } := by
  set kIdx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have hT_sub := hA2.2.2.2.2.1
  have hm_pos : 0 < st.uPath.length := List.length_pos_iff.mpr hne_U
  have hrem_eq : Finset.univ.biUnion
      (fun i ↦ ((if i = kIdx then (st.T kIdx).erase v else st.T i).erase w)) =
      ((Finset.univ.biUnion st.T).erase v).erase w := by
    rw [biUnion_erase_all, biUnion_erase_at hdisj hT_sub hv]
  have hrem_sub : ((Finset.univ.biUnion st.T).erase v).erase w ⊆ Finset.univ.biUnion st.T :=
    (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hU' : (st.uPath ++ [v]).toFinset = insert v st.uPath.toFinset := by ext x; simp
  rcases Finset.mem_biUnion.mp hw_rem with ⟨wIdx, -, hw_T⟩
  have hw_all : w ∈ Finset.univ.biUnion parts :=
    Finset.mem_biUnion.mpr ⟨wIdx, Finset.mem_univ _, hT_sub wIdx hw_T⟩
  have hv_not_WU : v ∉ st.W_U := Finset.disjoint_right.mp
    hA2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Finset.mem_biUnion.mpr ⟨kIdx, Finset.mem_univ _, hv⟩)
  refine dfsInvariantA2_step_insertU hk hA2 hv hU' (hrem_eq ▸ Finset.erase_subset _ _)
    (fun i ↦ by split_ifs with hi <;>
      [exact hi ▸ (Finset.erase_subset w _).trans (Finset.erase_subset v _);
       exact Finset.erase_subset w _]) ?_
    (by have := hA2.2.2.2.2.2.2.1; have := Finset.card_insert_le w st.W_U
        simp only [List.length_append, List.length_singleton]; omega)
    (Finset.disjoint_insert_right.mpr
      ⟨Finset.disjoint_right.mp hA2.2.2.2.2.2.2.2.2.2.2.1 hw_rem, hA2.2.2.2.2.2.2.2.2.2.1⟩)
    (hU' ▸ Finset.disjoint_insert_left.mpr ⟨by simp [hvw, hv_not_WU],
      Finset.disjoint_insert_right.mpr
        ⟨Finset.disjoint_right.mp hA2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hw_rem,
         hA2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩)
    (Finset.disjoint_insert_right.mpr
      ⟨Finset.disjoint_right.mp hA2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hw_rem,
       hA2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
    (hrem_eq ▸ Finset.disjoint_insert_left.mpr
      ⟨Finset.notMem_erase w _, hA2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mono_right hrem_sub⟩)
    (fun i x hxT ↦ ?_) (Finset.subset_insert _ _)
  · rw [hrem_eq]
    refine Finset.insert_subset_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hw_all, Finset.notMem_erase w _⟩,
      fun x hx ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hA2.2.2.1 hx)).1,
        fun h ↦ (Finset.mem_sdiff.mp (hA2.2.2.1 hx)).2 (hrem_sub h)⟩⟩
  · by_cases hxw : x = w
    · exact Or.inr (Or.inr (hxw ▸ Finset.mem_insert_self _ _))
    · split_ifs with hi
      · subst hi
        exact if hxv : x = v then Or.inr (Or.inl hxv)
          else Or.inl (Finset.mem_erase.mpr ⟨hxw, Finset.mem_erase.mpr ⟨hxv, hxT⟩⟩)
      · exact Or.inl (Finset.mem_erase.mpr ⟨hxw, hxT⟩)

private lemma dfsInvariantA2_step_backtrack {V : Type*} [DecidableEq V] {k : ℕ} (hk : 0 < k)
    {F : TwoThreeGraph V} {parts : Fin k → Finset V}
    {st : DfsState V k} {um : V} (hlast_u : st.uPath.getLast? = some um)
    (hA1 : DfsInvariantA1 F st) (hA2 : DfsInvariantA2 hk parts st) :
    DfsInvariantA2 hk parts
      { uPath := st.uPath.dropLast, wActive := st.wActive.dropLast,
        W_U := match st.wActive.getLast? with | some (some w) => st.W_U.erase w | _ => st.W_U,
        S := insert um st.S,
        W_S := match st.wActive.getLast? with | some (some w) => insert w st.W_S | _ => st.W_S,
        T := st.T } := by
  set kIdx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  rcases list_getLast?_eq_some_iff.mp hlast_u with ⟨hne_U, hum_idx⟩
  have hm_pos : 0 < st.uPath.length := List.length_pos_iff.mpr hne_U
  rcases hA1 with ⟨hlen, hpath, hWU_mem⟩
  unfold DfsInvariantA2 dfsRemainingUnion at *; dsimp only at *
  rcases hA2 with ⟨hS_sub, hU_sub, hWU_sub, hWS_sub, hT_sub, hcWS, hcWU,
    hdisj_S_U, hdisj_S_WS, hdisj_S_WU, hdisj_S_rem,
    hdisj_U_WS, hdisj_U_WU, hdisj_U_rem, hdisj_WS_WU, hdisj_WS_rem, hdisj_WU_rem, hcov⟩
  have hum_mem_U : um ∈ st.uPath.toFinset := by
    rw [List.mem_toFinset, ← hum_idx]; exact List.getElem_mem (by omega)
  have hum_not_S : um ∉ st.S := Finset.disjoint_right.mp hdisj_S_U hum_mem_U
  have hum_not_WS : um ∉ st.W_S := Finset.disjoint_left.mp hdisj_U_WS hum_mem_U
  have hum_not_WU : um ∉ st.W_U := Finset.disjoint_left.mp hdisj_U_WU hum_mem_U
  have hum_not_rem : um ∉ Finset.univ.biUnion st.T :=
    Finset.disjoint_left.mp hdisj_U_rem hum_mem_U
  have hum_not_drop : um ∉ st.uPath.dropLast.toFinset := by
    rw [mem_toFinset_iff_exists_fin]; rintro ⟨⟨i, hi⟩, hiu⟩
    rw [List.length_dropLast] at hi; rw [List.getElem_dropLast] at hiu
    have hinj := hpath.1
    have := Fin.mk.inj_iff.mp
      (@hinj ⟨i, by omega⟩ ⟨st.uPath.length - 1, by omega⟩ (hiu.trans hum_idx.symm)); omega
  have hdrop_sub : st.uPath.dropLast.toFinset ⊆ st.uPath.toFinset := fun x hx ↦
    List.mem_toFinset.mpr (List.dropLast_subset _ (List.mem_toFinset.mp hx))
  have hU_split : ∀ x ∈ st.uPath.toFinset, x = um ∨ x ∈ st.uPath.dropLast.toFinset := by
    intro x hx; rw [List.mem_toFinset] at hx ⊢
    have hsplit : st.uPath = st.uPath.dropLast ++ [um] := by
      have := (List.dropLast_append_getLast hne_U).symm
      rwa [List.getLast_eq_getElem hne_U, hum_idx] at this
    rw [hsplit] at hx; exact (List.mem_append.mp hx).elim Or.inr (Or.inl ∘ List.mem_singleton.mp)
  have hcov_common : ∀ {W_S' W_U' : Finset V},
      (∀ x, x ∈ st.W_S → x ∈ W_S') → (∀ x, x ∈ st.W_U → x ∈ W_S' ∨ x ∈ W_U') →
      ∀ (i : Fin k) (x : V), x ∈ parts i →
        x ∈ st.T i ∨ x ∈ insert um st.S ∨ x ∈ st.uPath.dropLast.toFinset ∨ x ∈ W_S' ∨ x ∈ W_U' := by
    intro W_S' W_U' hWS' hWU' i x hx
    rcases hcov i x hx with hxT | hxS | hxU | hxWS | hxWU
    · exact Or.inl hxT
    · exact Or.inr (Or.inl (Finset.mem_insert_of_mem hxS))
    · exact (hU_split x hxU).elim (fun h ↦ Or.inr (Or.inl (h ▸ Finset.mem_insert_self _ _)))
        (fun h ↦ Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hWS' x hxWS))))
    · exact (hWU' x hxWU).elim (fun h ↦ Or.inr (Or.inr (Or.inr (Or.inl h))))
        (fun h ↦ Or.inr (Or.inr (Or.inr (Or.inr h))))
  cases hw_last : st.wActive.getLast? with
  | none =>
    have hw_nil : st.wActive = [] := List.getLast?_eq_none_iff.mp hw_last
    have hWU_empty : st.W_U = ∅ := by ext z; simp [hWU_mem z, hw_nil]
    dsimp only; rw [hWU_empty]
    exact ⟨Finset.insert_subset_iff.mpr ⟨hU_sub hum_mem_U, hS_sub⟩,
      hdrop_sub.trans hU_sub, Finset.empty_subset _, hWS_sub, hT_sub,
      hcWS.trans (Finset.card_le_card (Finset.subset_insert _ _)), Nat.zero_le _,
      Finset.disjoint_insert_left.mpr ⟨hum_not_drop, hdisj_S_U.mono_right hdrop_sub⟩,
      Finset.disjoint_insert_left.mpr ⟨hum_not_WS, hdisj_S_WS⟩, Finset.disjoint_empty_right _,
      Finset.disjoint_insert_left.mpr ⟨hum_not_rem, hdisj_S_rem⟩,
      hdisj_U_WS.mono_left hdrop_sub, Finset.disjoint_empty_right _,
      hdisj_U_rem.mono_left hdrop_sub, Finset.disjoint_empty_right _,
      hdisj_WS_rem, Finset.disjoint_empty_left _,
      hcov_common (fun _ h ↦ h) (fun x hx ↦ False.elim (by simp [hWU_empty] at hx))⟩
  | some ow =>
    rcases list_getLast?_eq_some_iff.mp hw_last with ⟨hne_w, how_idx⟩
    have hw_len_pos : 0 < st.wActive.length := List.length_pos_iff.mpr hne_w
    cases ow with
    | none =>
      dsimp only
      have hWU_card_le : st.W_U.card ≤ st.uPath.dropLast.length - 1 := by
        rw [List.length_dropLast]
        have himg : st.W_U.image Option.some ⊆ st.wActive.dropLast.toFinset := by
          intro o ho; rcases Finset.mem_image.mp ho with ⟨z, hz, rfl⟩
          have hmem : some z ∈ st.wActive := (hWU_mem z).mp hz
          have hsplit : st.wActive = st.wActive.dropLast ++ [none] := by
            have := (List.dropLast_append_getLast hne_w).symm
            rwa [List.getLast_eq_getElem hne_w, how_idx] at this
          rw [hsplit] at hmem
          exact (List.mem_append.mp hmem).elim List.mem_toFinset.mpr (by simp)
        have hc1 : st.W_U.card = (st.W_U.image Option.some).card :=
          (Finset.card_image_of_injective _ (Option.some_injective V)).symm
        have hc2 := Finset.card_le_card himg
        have hc3 := List.toFinset_card_le st.wActive.dropLast
        rw [List.length_dropLast] at hc3; omega
      exact ⟨Finset.insert_subset_iff.mpr ⟨hU_sub hum_mem_U, hS_sub⟩,
        hdrop_sub.trans hU_sub, hWU_sub, hWS_sub, hT_sub,
        hcWS.trans (Finset.card_le_card (Finset.subset_insert _ _)), hWU_card_le,
        Finset.disjoint_insert_left.mpr ⟨hum_not_drop, hdisj_S_U.mono_right hdrop_sub⟩,
        Finset.disjoint_insert_left.mpr ⟨hum_not_WS, hdisj_S_WS⟩,
        Finset.disjoint_insert_left.mpr ⟨hum_not_WU, hdisj_S_WU⟩,
        Finset.disjoint_insert_left.mpr ⟨hum_not_rem, hdisj_S_rem⟩,
        hdisj_U_WS.mono_left hdrop_sub, hdisj_U_WU.mono_left hdrop_sub,
        hdisj_U_rem.mono_left hdrop_sub, hdisj_WS_WU, hdisj_WS_rem, hdisj_WU_rem,
        hcov_common (fun _ h ↦ h) (fun _ h ↦ Or.inr h)⟩
    | some w =>
      dsimp only
      have hw_mem_WU : w ∈ st.W_U := (hWU_mem w).mpr (how_idx ▸ List.getElem_mem (by omega))
      have hw_not_S : w ∉ st.S := Finset.disjoint_right.mp hdisj_S_WU hw_mem_WU
      have hw_not_U : w ∉ st.uPath.toFinset := Finset.disjoint_right.mp hdisj_U_WU hw_mem_WU
      have hw_not_rem : w ∉ Finset.univ.biUnion st.T :=
        Finset.disjoint_left.mp hdisj_WU_rem hw_mem_WU
      have hcWS' : (insert w st.W_S).card ≤ (insert um st.S).card := by
        rw [Finset.card_insert_of_notMem hum_not_S]; have := Finset.card_insert_le w st.W_S; omega
      have hcWU' : (st.W_U.erase w).card ≤ st.uPath.dropLast.length - 1 := by
        rw [Finset.card_erase_of_mem hw_mem_WU, List.length_dropLast]; omega
      refine ⟨Finset.insert_subset_iff.mpr ⟨hU_sub hum_mem_U, hS_sub⟩,
        hdrop_sub.trans hU_sub, (Finset.erase_subset _ _).trans hWU_sub,
        Finset.insert_subset_iff.mpr ⟨hWU_sub hw_mem_WU, hWS_sub⟩, hT_sub, hcWS', hcWU',
        Finset.disjoint_insert_left.mpr ⟨hum_not_drop, hdisj_S_U.mono_right hdrop_sub⟩, ?_,
        Finset.disjoint_insert_left.mpr ⟨fun h ↦ hum_not_WU (Finset.erase_subset _ _ h),
          hdisj_S_WU.mono_right (Finset.erase_subset _ _)⟩,
        Finset.disjoint_insert_left.mpr ⟨hum_not_rem, hdisj_S_rem⟩,
        Finset.disjoint_insert_right.mpr
          ⟨fun h ↦ hw_not_U (hdrop_sub h), hdisj_U_WS.mono_left hdrop_sub⟩,
        (hdisj_U_WU.mono_left hdrop_sub).mono_right (Finset.erase_subset _ _),
        hdisj_U_rem.mono_left hdrop_sub,
        Finset.disjoint_insert_left.mpr
          ⟨Finset.notMem_erase w _, hdisj_WS_WU.mono_right (Finset.erase_subset _ _)⟩,
        Finset.disjoint_insert_left.mpr ⟨hw_not_rem, hdisj_WS_rem⟩,
        hdisj_WU_rem.mono_left (Finset.erase_subset _ _),
        hcov_common (fun _ h ↦ Finset.mem_insert_of_mem h) fun x hx ↦
          if hxw : x = w then Or.inl (hxw ▸ Finset.mem_insert_self _ _)
          else Or.inr (Finset.mem_erase.mpr ⟨hxw, hx⟩)⟩
      exact Finset.disjoint_insert_left.mpr
        ⟨by simp [show um ≠ w from fun h ↦ hum_not_WU (h ▸ hw_mem_WU), hum_not_WS],
         Finset.disjoint_insert_right.mpr ⟨hw_not_S, hdisj_S_WS⟩⟩

/-- One step `dfsStep` preserves both invariants `DfsInvariantA1` and `DfsInvariantA2`
whenever the input parts `parts` are pairwise disjoint. -/
theorem dfsStep_invariants {V : Type*} [LinearOrder V] {k : ℕ} (hk : 0 < k)
    (F : TwoThreeGraph V) {parts : Fin k → Finset V}
    (hdisj : Pairwise (fun i j : Fin k ↦ Disjoint (parts i : Set V) (parts j : Set V)))
    {st : DfsState V k} (hA1 : DfsInvariantA1 F st) (hA2 : DfsInvariantA2 hk parts st) :
    DfsInvariantA1 F (dfsStep hk F st) ∧ DfsInvariantA2 hk parts (dfsStep hk F st) := by
  classical
  let kIdx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have hdisj_U_rem : Disjoint st.uPath.toFinset (dfsRemainingUnion st) :=
    hA2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdisj_WU_rem : Disjoint st.W_U (dfsRemainingUnion st) :=
    hA2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold dfsStep; dsimp only
  split_ifs with hTk
  · cases hU : st.uPath.getLast? with
    | none =>
      dsimp only
      have hU_nil : st.uPath = [] := List.getLast?_eq_none_iff.mp hU
      rcases hA1 with ⟨hlen, _, hWU_mem⟩
      have hw_nil : st.wActive = [] :=
        List.length_eq_zero_iff.mp (by rw [hU_nil] at hlen; exact hlen)
      have hWU_empty : st.W_U = ∅ := by ext z; simp [hWU_mem z, hw_nil]
      refine ⟨⟨rfl, F.isTwoThreePath_one _ |> fun ⟨_, h⟩ ↦ ⟨h.1, fun i ↦ i.elim0, fun i ↦ i.elim0⟩,
        fun z ↦ by simp [hWU_empty]⟩,
        by simpa [hU_nil] using dfsInvariantA2_step_ext2 hk hdisj hA2 (Finset.min'_mem _ hTk)⟩
    | some um =>
      dsimp only
      rcases list_getLast?_eq_some_iff.mp hU with ⟨hne_U, hum_idx⟩
      split_ifs with hExt hadj2 hwCand
      · have hv_Tk : (dfsText hk F st um).min' hExt ∈ st.T kIdx :=
          (mem_dfsText hk F st um _).mp (Finset.min'_mem _ hExt) |>.1
        have hv_rem : (dfsText hk F st um).min' hExt ∈ dfsRemainingUnion st :=
          Finset.mem_biUnion.mpr ⟨kIdx, Finset.mem_univ _, hv_Tk⟩
        rcases hA1 with ⟨hlen, hpath, hWU_mem⟩
        exact ⟨⟨by simp [hlen]; have := List.length_pos_iff.mpr hne_U; omega,
          isTwoThreePathWith_append F hne_U hum_idx hlen hpath hWU_mem
            (fun h ↦ Finset.disjoint_right.mp hdisj_U_rem hv_rem (List.mem_toFinset.mpr h))
            (Finset.disjoint_right.mp hdisj_WU_rem hv_rem) (ow := none) hadj2,
          fun z ↦ by simp [hWU_mem z]⟩, dfsInvariantA2_step_ext2 hk hdisj hA2 hv_Tk⟩
      · let v := (dfsText hk F st um).min' hExt
        have hv_Tk : v ∈ st.T kIdx := (mem_dfsText hk F st um v).mp (Finset.min'_mem _ hExt) |>.1
        have hv_rem : v ∈ dfsRemainingUnion st :=
          Finset.mem_biUnion.mpr ⟨kIdx, Finset.mem_univ _, hv_Tk⟩
        let w := ((dfsRemainingUnion st).filter (fun w ↦ F.Adj3 um v w)).min' hwCand
        rcases Finset.mem_filter.mp (Finset.min'_mem _ hwCand) with ⟨hw_rem, hadj3⟩
        rcases hA1 with ⟨hlen, hpath, hWU_mem⟩
        refine ⟨⟨by simp [hlen]; have := List.length_pos_iff.mpr hne_U; omega,
          isTwoThreePathWith_append F hne_U hum_idx hlen hpath hWU_mem
            (fun h ↦ Finset.disjoint_right.mp hdisj_U_rem hv_rem (List.mem_toFinset.mpr h))
            (Finset.disjoint_right.mp hdisj_WU_rem hv_rem) (ow := some w)
            ⟨fun h ↦ Finset.disjoint_right.mp hdisj_U_rem hw_rem (List.mem_toFinset.mpr h),
             (F.adj3_ne₂₃ hadj3).symm, Finset.disjoint_right.mp hdisj_WU_rem hw_rem, hadj3⟩,
          fun z ↦ by dsimp only; rw [Finset.mem_insert, hWU_mem z, List.mem_append,
            List.mem_singleton, Option.some.injEq, or_comm]⟩,
          dfsInvariantA2_step_ext3 hk hdisj hne_U hA2 hv_Tk hw_rem (F.adj3_ne₂₃ hadj3)⟩
      · rcases (mem_dfsText hk F st um _).mp (Finset.min'_mem _ hExt) with
          ⟨_, h2 | ⟨w, hw_rem, hadj3⟩⟩
        · exact False.elim (hadj2 h2)
        · exact False.elim (hwCand ⟨w, Finset.mem_filter.mpr ⟨hw_rem, hadj3⟩⟩)
      · exact ⟨dfsInvariantA1_dropLast F st hA1, dfsInvariantA2_step_backtrack hk hU hA1 hA2⟩
  · exact ⟨hA1, hA2⟩

/-- At every iteration `t : ℕ`, `dfsIter hk F parts t` satisfies both invariants
`DfsInvariantA1` and `DfsInvariantA2` whenever `parts` are pairwise disjoint. -/
theorem dfsIter_invariants {V : Type*} [LinearOrder V] {k : ℕ} (hk : 0 < k)
    (F : TwoThreeGraph V) {parts : Fin k → Finset V}
    (hdisj : Pairwise (fun i j : Fin k ↦ Disjoint (parts i : Set V) (parts j : Set V))) (t : ℕ) :
    DfsInvariantA1 F (dfsIter hk F parts t) ∧ DfsInvariantA2 hk parts (dfsIter hk F parts t) := by
  classical
  induction t with
  | zero => exact dfsInit_invariants hk F parts
  | succ t ih => exact dfsStep_invariants hk F hdisj ih.1 ih.2

private lemma dfsStep_potential_succ {V : Type*} [LinearOrder V] {k : ℕ} (hk : 0 < k)
    (F : TwoThreeGraph V) {parts : Fin k → Finset V}
    {st : DfsState V k} (hA2 : DfsInvariantA2 hk parts st)
    (hTk : ((st.T ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)).Nonempty) :
    2 * (dfsStep hk F st).S.card + (dfsStep hk F st).uPath.length =
      2 * st.S.card + st.uPath.length + 1 := by
  classical
  unfold dfsStep; dsimp only
  split_ifs with hTk'
  · cases hU : st.uPath.getLast? with
    | none => simp [List.getLast?_eq_none_iff.mp hU]
    | some um =>
      dsimp only
      rcases list_getLast?_eq_some_iff.mp hU with ⟨hne_U, hum_idx⟩
      have hm_pos : 0 < st.uPath.length := List.length_pos_iff.mpr hne_U
      split_ifs with hExt hadj2 hwCand
      · simp [Nat.add_assoc]
      · simp [Nat.add_assoc]
      · rcases (mem_dfsText hk F st um _).mp (Finset.min'_mem _ hExt) with
          ⟨_, h2 | ⟨w, hw_rem, hadj3⟩⟩
        · exact False.elim (hadj2 h2)
        · exact False.elim (hwCand ⟨w, Finset.mem_filter.mpr ⟨hw_rem, hadj3⟩⟩)
      · have hum_mem_U : um ∈ st.uPath.toFinset := by
          rw [List.mem_toFinset, ← hum_idx]; exact List.getElem_mem (by omega)
        dsimp only
        rw [Finset.card_insert_of_notMem (Finset.disjoint_right.mp hA2.2.2.2.2.2.2.2.1 hum_mem_U),
          List.length_dropLast]
        omega
  · exact False.elim (hTk' hTk)

/-- Termination of the `(2,3)`-graph DFS algorithm: after at most `2 * #(Vₖ)` iterations of the
`while` loop, the unexplored set `Tₖ` is empty. -/
theorem exists_dfsIter_terminates {V : Type*} [LinearOrder V] {k : ℕ} (hk : 0 < k)
    (F : TwoThreeGraph V) {parts : Fin k → Finset V}
    (hdisj : Pairwise (fun i j : Fin k ↦ Disjoint (parts i : Set V) (parts j : Set V))) :
    ∃ t ≤ 2 * #(parts ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩),
      (dfsIter hk F parts t).T ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = ∅ := by
  classical
  set kIdx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  by_contra! hnot
  have hpot : ∀ t ≤ 2 * #(parts kIdx) + 1,
      2 * #(dfsIter hk F parts t).S + (dfsIter hk F parts t).uPath.length = t := by
    intro t ht; induction t with
    | zero => simp [dfsIter, dfsInit]
    | succ t ih =>
      rw [dfsIter, dfsStep_potential_succ hk F (dfsIter_invariants hk F hdisj t).2
        (hnot t (by omega)), ih (by omega)]
  let Tmax := 2 * #(parts kIdx) + 1
  have hpot_max := hpot Tmax le_rfl
  rcases dfsIter_invariants hk F hdisj Tmax with ⟨⟨_, hpath, _⟩, hA2⟩
  have hlen_eq : (dfsIter hk F parts Tmax).uPath.length =
      #(dfsIter hk F parts Tmax).uPath.toFinset :=
    (List.toFinset_card_of_nodup
      (List.nodup_iff_injective_get.mpr fun _ _ hij ↦ hpath.1 hij)).symm
  have hcard_union :
      #(dfsIter hk F parts Tmax).S + #(dfsIter hk F parts Tmax).uPath.toFinset ≤
        #(parts kIdx) := by
    rw [← Finset.card_union_of_disjoint hA2.2.2.2.2.2.2.2.1]
    exact Finset.card_le_card (Finset.union_subset hA2.1 hA2.2.1)
  omega

end Invariants

section ErratumCounterexample

/-- Concrete `(2,3)`-graph on `Fin 3` with zero `2`-edges and the single symmetric `3`-edge
`{1, 2}(0)` (`Adj3 1 2 0` and `Adj3 2 1 0`). -/
def erratumTwoThreeGraph : TwoThreeGraph (Fin 3) where
  Adj2 _ _ := False
  Adj3 u v w := (u = 1 ∧ v = 2 ∧ w = 0) ∨ (u = 2 ∧ v = 1 ∧ w = 0)
  adj2_symm _ _ h := h
  adj2_loopless _ h := h
  adj3_symm := by
    rintro u v w (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> [exact Or.inr ⟨rfl, rfl, rfl⟩;
      exact Or.inl ⟨rfl, rfl, rfl⟩]
  adj3_ne₁₂ := by rintro u v w (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide
  adj3_ne₁₃ := by rintro u v w (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide
  adj3_ne₂₃ := by rintro u v w (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide

/-- Disjoint `2`-part input on `Fin 3` with `V₁ = {0}` and `V₂ = {1, 2}`. -/
def erratumParts : Fin 2 → Finset (Fin 3)
  | ⟨0, _⟩ => {0}
  | ⟨1, _⟩ => {1, 2}

/-- Counterexample showing that the literal inclusion `W_U ⊆ T₁ ∪ ⋯ ∪ T_{k-1}` fails during active
execution of the `(2,3)`-graph DFS algorithm: on `V = Fin 3` with disjoint parts `V₁ = {0}` and
`V₂ = {1, 2}` and the single `3`-edge `{1, 2}(0)` (an instance with no transversals and no `3`-edge
having first vertex in `V₁` and remaining two vertices in `V₂`), both `while`-loop iterations
`t = 0` and `t = 1` are active (`T₂ ≠ ∅`), and after two iterations `W_U = {0}` while `T₁ = ∅`
because vertex `0` is deleted from `T₁` when selected as a `3`-edge witness. -/
theorem not_dfs_literal_prop_Vcovered :
    Pairwise (fun i j : Fin 2 ↦ Disjoint (erratumParts i : Set (Fin 3)) (erratumParts j)) ∧
    ¬ erratumTwoThreeGraph.HasTransversal erratumParts ∧
    (∀ u ∈ erratumParts 0, ∀ v ∈ erratumParts 1, ∀ w ∈ erratumParts 1,
      ¬ erratumTwoThreeGraph.Adj3 u v w) ∧
    (dfsInit erratumParts).T 1 ≠ ∅ ∧
    (dfsIter Nat.zero_lt_two erratumTwoThreeGraph erratumParts 1).T 1 ≠ ∅ ∧
    (dfsIter Nat.zero_lt_two erratumTwoThreeGraph erratumParts 2).W_U = {0} ∧
    (dfsIter Nat.zero_lt_two erratumTwoThreeGraph erratumParts 2).T 0 = ∅ ∧
    ¬ ((dfsIter Nat.zero_lt_two erratumTwoThreeGraph erratumParts 2).W_U ⊆
        (dfsIter Nat.zero_lt_two erratumTwoThreeGraph erratumParts 2).T 0) := by
  classical
  have hdisj : Pairwise
      (fun i j : Fin 2 ↦ Disjoint (erratumParts i : Set (Fin 3)) (erratumParts j)) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [erratumParts, Set.disjoint_left]
  have hnotrans : ¬ erratumTwoThreeGraph.HasTransversal erratumParts := by
    rintro (⟨_, _, _, _, _, _, _, hadj⟩ | ⟨i, j, r, hij, hir, hjr, -⟩) <;> [exact hadj; omega]
  have hno122 : ∀ u ∈ erratumParts 0, ∀ v ∈ erratumParts 1, ∀ w ∈ erratumParts 1,
      ¬ erratumTwoThreeGraph.Adj3 u v w := by
    intro u hu _ _ _ _ hadj
    simp only [erratumParts, Fin.isValue, Finset.mem_singleton] at hu
    rcases hadj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp at hu
  have hstep1 : dfsIter Nat.zero_lt_two erratumTwoThreeGraph erratumParts 1 =
      { uPath := [1], wActive := [], W_U := ∅, S := ∅, W_S := ∅,
        T := fun i ↦ if i = 1 then {2} else {0} } := by
    change dfsStep Nat.zero_lt_two erratumTwoThreeGraph (dfsInit erratumParts) = _
    unfold dfsStep dfsInit; dsimp only
    have hne12 : (erratumParts 1).Nonempty := ⟨1, by simp [erratumParts]⟩
    split_ifs with hTk
    · have hmin12 : (erratumParts ⟨2 - 1, Nat.sub_lt Nat.zero_lt_two Nat.zero_lt_one⟩).min' hTk =
          1 := by
        apply le_antisymm (Finset.min'_le _ 1 (by simp [erratumParts]))
        have hmem := Finset.min'_mem _ hTk
        change _ ∈ ({1, 2} : Finset (Fin 3)) at hmem
        rcases Finset.mem_insert.mp hmem with h | h
        · exact le_of_eq h.symm
        · rw [Finset.mem_singleton.mp h]; decide
      have herase12 : (erratumParts 1).erase 1 = {2} := by decide
      dsimp only [List.getLast?]
      congr 1; funext i; fin_cases i
      · simp [erratumParts]
      · change (erratumParts ⟨2 - 1, _⟩).erase ((erratumParts ⟨2 - 1, _⟩).min' hTk) = {2}
        rw [hmin12]; exact herase12
    · exact False.elim (hTk hne12)
  have hstep2 :
      (dfsIter Nat.zero_lt_two erratumTwoThreeGraph erratumParts 2).W_U = {0} ∧
      (dfsIter Nat.zero_lt_two erratumTwoThreeGraph erratumParts 2).T 0 = ∅ := by
    change (dfsStep Nat.zero_lt_two erratumTwoThreeGraph
        (dfsIter Nat.zero_lt_two erratumTwoThreeGraph erratumParts 1)).W_U = {0} ∧
      (dfsStep Nat.zero_lt_two erratumTwoThreeGraph
        (dfsIter Nat.zero_lt_two erratumTwoThreeGraph erratumParts 1)).T 0 = ∅
    rw [hstep1]
    let st1 : DfsState (Fin 3) 2 :=
      { uPath := [1], wActive := [], W_U := ∅, S := ∅, W_S := ∅,
        T := fun i ↦ if i = 1 then {2} else {0} }
    have hTk1 : (st1.T 1).Nonempty := ⟨2, by simp [st1]⟩
    have hExt1 : dfsText Nat.zero_lt_two erratumTwoThreeGraph st1 1 = {2} := by
      ext v
      simp only [mem_dfsText, show (⟨2 - 1, _⟩ : Fin 2) = 1 from rfl]
      refine ⟨fun hv ↦ by simpa [st1] using hv.1, fun hv ↦ ?_⟩
      rw [Finset.mem_singleton.mp hv]
      exact ⟨by simp [st1], Or.inr ⟨0,
        Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by simp [st1]⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩
    have hExt_ne : (dfsText Nat.zero_lt_two erratumTwoThreeGraph st1 1).Nonempty :=
      hExt1 ▸ ⟨2, by simp⟩
    have hstep2_eq : dfsStep Nat.zero_lt_two erratumTwoThreeGraph st1 =
        { uPath := [1, 2], wActive := [some 0], W_U := {0}, S := ∅, W_S := ∅,
          T := fun i ↦ ((if i = 1 then {2} else {0} : Finset (Fin 3)).erase 2).erase 0 } := by
      have htk : ({2} : Finset (Fin 3)).Nonempty := ⟨2, by simp⟩
      have hmin_ext : ∀ h : (dfsText Nat.zero_lt_two erratumTwoThreeGraph st1 1).Nonempty,
          (dfsText Nat.zero_lt_two erratumTwoThreeGraph st1 1).min' h = 2 := fun h ↦
        Finset.mem_singleton.mp (hExt1 ▸ Finset.min'_mem _ h)
      have hw_proof : ∀ (d : DecidablePred (fun x ↦ erratumTwoThreeGraph.Adj3 1 2 x)),
          @Finset.filter (Fin 3) (fun x ↦ erratumTwoThreeGraph.Adj3 1 2 x) d
            (dfsRemainingUnion st1) = {0} := fun d ↦ by
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨_, h⟩ ↦ by rcases h with ⟨_, _, rfl⟩ | ⟨h, _, _⟩ <;> [rfl; cases h], ?_⟩
        rintro rfl
        exact ⟨Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by simp [st1]⟩,
          Or.inl ⟨rfl, rfl, rfl⟩⟩
      have min'_eq_zero : ∀ (p : Finset (Fin 3)) (hp : p.Nonempty), p = {0} → p.min' hp = 0 := by
        rintro p hp rfl; exact Finset.min'_singleton 0
      unfold dfsStep
      simp only [st1, List.getLast?_singleton,
        show (⟨2 - 1, Nat.sub_lt Nat.zero_lt_two Nat.zero_lt_one⟩ : Fin 2) = 1 from rfl, ↓reduceIte,
        htk, ↓reduceDIte]
      have hExt_eq : (dfsText Nat.zero_lt_two erratumTwoThreeGraph
          { uPath := [1], wActive := [], W_U := ∅, S := ∅, W_S := ∅,
            T := fun i ↦ if i = 1 then {2} else {0} } 1).Nonempty := hExt_ne
      simp only [hExt_eq, ↓reduceDIte,
        show (dfsText Nat.zero_lt_two erratumTwoThreeGraph
            { uPath := [1], wActive := [], W_U := ∅, S := ∅, W_S := ∅,
              T := fun i ↦ if i = 1 then {2} else {0} } 1).min' hExt_eq = 2 from hmin_ext hExt_eq,
        show ¬ erratumTwoThreeGraph.Adj2 1 2 from by simp [erratumTwoThreeGraph], ↓reduceIte]
      have hwc_ne : {w ∈ dfsRemainingUnion
          ({ uPath := [1], wActive := [], W_U := ∅, S := ∅, W_S := ∅,
             T := fun i : Fin 2 ↦ if i = 1 then {2} else {0} } : DfsState (Fin 3) 2) |
          erratumTwoThreeGraph.Adj3 1 2 w}.Nonempty := by rw [hw_proof _]; exact ⟨0, by simp⟩
      simp only [hwc_ne, ↓reduceDIte]
      congr 1
      · simp only [List.nil_append]; congr 2; exact min'_eq_zero _ _ (hw_proof _)
      · exact congrArg (fun x ↦ insert x ∅) (min'_eq_zero _ _ (hw_proof _))
      · funext i; split_ifs with hi
        · simp
        · exact (congrArg (Finset.erase {0}) (min'_eq_zero _ _ (hw_proof _))).trans (by decide)
    rw [hstep2_eq]; exact ⟨rfl, by simp⟩
  refine ⟨hdisj, hnotrans, hno122, by decide, ?_, hstep2.1, hstep2.2, ?_⟩ <;>
    [rw [hstep1]; rw [hstep2.1, hstep2.2]] <;> simp

end ErratumCounterexample

end DfsAlgorithm

section TransversalLemma

private lemma dfsStep_preserves_separation {V : Type*} [LinearOrder V] {k : ℕ} (hk : 0 < k)
    (F : TwoThreeGraph V) {parts : Fin k → Finset V}
    (hno_trans_init : ¬ F.HasTransversal parts)
    (hno_3edge_init : ∀ i : Fin k, i.1 + 1 < k →
      ∀ u ∈ parts i, ∀ v ∈ parts ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩,
        ∀ w ∈ parts ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩, ¬ F.Adj3 u v w)
    {st : DfsState V k} (hA2 : DfsInvariantA2 hk parts st)
    (hsep2 : ∀ u ∈ st.S, ∀ v ∈ dfsRemainingUnion st, ¬ F.Adj2 u v)
    (hsep3_trans : ∀ u ∈ st.S, ∀ (jv jw : Fin k), jv ≠ jw →
      ∀ v ∈ st.T jv, ∀ w ∈ st.T jw, ¬ F.Adj3 u v w ∧ ¬ F.Adj3 v w u)
    (hsep3_end : ∀ u ∈ st.S, ∀ v ∈ st.T ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩,
      ∀ w ∈ st.T ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩, ¬ F.Adj3 u v w) :
    let st' := dfsStep hk F st
    (∀ u ∈ st'.S, ∀ v ∈ dfsRemainingUnion st', ¬ F.Adj2 u v) ∧
    (∀ u ∈ st'.S, ∀ (jv jw : Fin k), jv ≠ jw →
      ∀ v ∈ st'.T jv, ∀ w ∈ st'.T jw, ¬ F.Adj3 u v w ∧ ¬ F.Adj3 v w u) ∧
    (∀ u ∈ st'.S, ∀ v ∈ st'.T ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩,
      ∀ w ∈ st'.T ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩, ¬ F.Adj3 u v w) := by
  classical
  set kIdx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have hkIdx_val : kIdx.1 = k - 1 := rfl
  have hU_sub : st.uPath.toFinset ⊆ parts kIdx := hA2.2.1
  have hT_sub : ∀ i, st.T i ⊆ parts i := hA2.2.2.2.2.1
  have hmono : ∀ {T' : Fin k → Finset V}, (∀ i, T' i ⊆ st.T i) →
      (∀ u ∈ st.S, ∀ v ∈ Finset.univ.biUnion T', ¬ F.Adj2 u v) ∧
      (∀ u ∈ st.S, ∀ (jv jw : Fin k), jv ≠ jw →
        ∀ v ∈ T' jv, ∀ w ∈ T' jw, ¬ F.Adj3 u v w ∧ ¬ F.Adj3 v w u) ∧
      (∀ u ∈ st.S, ∀ v ∈ T' kIdx, ∀ w ∈ T' kIdx, ¬ F.Adj3 u v w) := fun hsub ↦
    ⟨fun u hu v hv ↦ by
      rcases Finset.mem_biUnion.mp hv with ⟨i, -, hvi⟩
      exact hsep2 u hu v (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hsub i hvi⟩),
     fun u hu jv jw hne v hv w hw ↦ hsep3_trans u hu jv jw hne v (hsub jv hv) w (hsub jw hw),
     fun u hu v hv w hw ↦ hsep3_end u hu v (hsub kIdx hv) w (hsub kIdx hw)⟩
  dsimp only
  unfold dfsStep; dsimp only
  split_ifs with hTk
  · cases hU : st.uPath.getLast? with
    | none =>
      exact hmono fun i ↦ by
        dsimp only; split_ifs with hi <;> [rw [hi]; skip] <;> simp [Finset.erase_subset]
    | some um =>
      dsimp only
      split_ifs with hExt hadj2 hwCand
      · exact hmono fun i ↦ by
          dsimp only; split_ifs with hi <;> [rw [hi]; skip] <;> simp [Finset.erase_subset]
      · exact hmono fun i ↦ by
          dsimp only; split_ifs with hi
          · rw [hi]; exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
          · exact Finset.erase_subset _ _
      · exact ⟨hsep2, hsep3_trans, hsep3_end⟩
      · rcases list_getLast?_eq_some_iff.mp hU with ⟨hne_U, hum_idx⟩
        have hm_pos : 0 < st.uPath.length := List.length_pos_iff.mpr hne_U
        have hum_part : um ∈ parts kIdx := hU_sub <| by
          rw [List.mem_toFinset, ← hum_idx]; exact List.getElem_mem (by omega)
        have hExt_empty : ∀ v ∈ st.T kIdx,
            ¬ F.Adj2 um v ∧ ∀ w ∈ dfsRemainingUnion st, ¬ F.Adj3 um v w := by
          intro v hv
          have hnot_mem : v ∉ dfsText hk F st um := fun hm ↦ hExt ⟨v, hm⟩
          rw [mem_dfsText] at hnot_mem; push Not at hnot_mem
          exact hnot_mem hv
        have hlt_of_ne : ∀ j : Fin k, j ≠ kIdx → j.1 + 1 < k := fun j hj ↦ by
          have : j.1 ≠ k - 1 := fun h ↦ hj (Fin.ext (h.trans hkIdx_val.symm))
          have := j.2; omega
        refine ⟨?_, ?_, ?_⟩
        · intro u hu v hv
          rcases Finset.mem_insert.mp hu with rfl | huS
          · rcases Finset.mem_biUnion.mp hv with ⟨j, -, hvT⟩
            by_cases hjk : j = kIdx
            · exact (hExt_empty v (hjk ▸ hvT)).1
            · exact fun hadj ↦ hno_trans_init (Or.inl ⟨kIdx, j, Ne.symm hjk, u, hum_part,
                v, hT_sub j hvT, hadj⟩)
          · exact hsep2 u huS v hv
        · intro u hu jv jw hjvw v hvT w hwT
          rcases Finset.mem_insert.mp hu with rfl | huS
          · have hw_rem : w ∈ dfsRemainingUnion st :=
              Finset.mem_biUnion.mpr ⟨jw, Finset.mem_univ _, hwT⟩
            constructor
            · by_cases hjv : jv = kIdx
              · exact (hExt_empty v (hjv ▸ hvT)).2 w hw_rem
              · by_cases hjw : jw = kIdx
                · exact fun hadj ↦ hno_3edge_init jv (hlt_of_ne jv hjv) v (hT_sub jv hvT)
                    u hum_part w (hT_sub kIdx (hjw ▸ hwT)) (F.adj3_symm hadj)
                · exact fun hadj ↦ hno_trans_init (Or.inr ⟨kIdx, jv, jw, Ne.symm hjv,
                    Ne.symm hjw, hjvw, u, hum_part, v, hT_sub jv hvT, w, hT_sub jw hwT, hadj⟩)
            · by_cases hjv : jv = kIdx
              · exact fun hadj ↦ hno_3edge_init jw (hlt_of_ne jw (hjv ▸ hjvw.symm))
                  w (hT_sub jw hwT) v (hT_sub kIdx (hjv ▸ hvT)) u hum_part (F.adj3_symm hadj)
              · by_cases hjw : jw = kIdx
                · exact fun hadj ↦ hno_3edge_init jv (hlt_of_ne jv hjv) v (hT_sub jv hvT)
                    w (hT_sub kIdx (hjw ▸ hwT)) u hum_part hadj
                · exact fun hadj ↦ hno_trans_init (Or.inr ⟨jv, jw, kIdx, hjvw, hjv, hjw,
                    v, hT_sub jv hvT, w, hT_sub jw hwT, u, hum_part, hadj⟩)
          · exact hsep3_trans u huS jv jw hjvw v hvT w hwT
        · intro u hu v hvT w hwT
          rcases Finset.mem_insert.mp hu with rfl | huS
          · exact (hExt_empty v hvT).2 w (Finset.mem_biUnion.mpr ⟨kIdx, Finset.mem_univ _, hwT⟩)
          · exact hsep3_end u huS v hvT w hwT
  · exact ⟨hsep2, hsep3_trans, hsep3_end⟩

private lemma dfsIter_separation {V : Type*} [LinearOrder V] {k : ℕ} (hk : 0 < k)
    (F : TwoThreeGraph V) {parts : Fin k → Finset V}
    (hdisj : Pairwise (fun i j : Fin k ↦ Disjoint (parts i : Set V) (parts j : Set V)))
    (hno_trans_init : ¬ F.HasTransversal parts)
    (hno_3edge_init : ∀ i : Fin k, i.1 + 1 < k →
      ∀ u ∈ parts i, ∀ v ∈ parts ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩,
        ∀ w ∈ parts ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩, ¬ F.Adj3 u v w) (t : ℕ) :
    let st := dfsIter hk F parts t
    (∀ u ∈ st.S, ∀ v ∈ dfsRemainingUnion st, ¬ F.Adj2 u v) ∧
    (∀ u ∈ st.S, ∀ (jv jw : Fin k), jv ≠ jw →
      ∀ v ∈ st.T jv, ∀ w ∈ st.T jw, ¬ F.Adj3 u v w ∧ ¬ F.Adj3 v w u) ∧
    (∀ u ∈ st.S, ∀ v ∈ st.T ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩,
      ∀ w ∈ st.T ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩, ¬ F.Adj3 u v w) := by
  classical
  induction t with
  | zero => simp [dfsIter, dfsInit]
  | succ t ih =>
    exact dfsStep_preserves_separation hk F hno_trans_init hno_3edge_init
      (dfsIter_invariants hk F hdisj t).2 ih.1 ih.2.1 ih.2.2

private lemma dfsStep_card_S_le_succ {V : Type*} [LinearOrder V] {k : ℕ} (hk : 0 < k)
    (F : TwoThreeGraph V) (st : DfsState V k) : #(dfsStep hk F st).S ≤ #st.S + 1 := by
  classical
  unfold dfsStep; dsimp only
  split_ifs with hTk
  · cases st.uPath.getLast? with
    | none => simp
    | some um => dsimp only; split_ifs <;> [simp; simp; simp; exact Finset.card_insert_le um st.S]
  · simp

private lemma dfsOutParts_properties {V : Type*} [DecidableEq V] {k c n : ℕ}
    (hk : 0 < k) (hc : 0 < c) (F : TwoThreeGraph V) {parts : Fin k → Finset V}
    (hdisj : Pairwise (fun i j : Fin k ↦ Disjoint (parts i : Set V) (parts j : Set V)))
    (hparts_card : ∀ i : Fin k, #(parts i) = 5 * c * n)
    (hnotrans : ¬ F.HasTransversal parts)
    (hno3 : ∀ i : Fin k, i.1 + 1 < k →
      ∀ u ∈ parts i, ∀ v ∈ parts ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩,
        ∀ w ∈ parts ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩, ¬ F.Adj3 u v w)
    {st : DfsState V k} (hA2 : DfsInvariantA2 hk parts st)
    (hS_card : #st.S = c * n) (hU_lt : st.uPath.length < n)
    (hsep2 : ∀ u ∈ st.S, ∀ v ∈ dfsRemainingUnion st, ¬ F.Adj2 u v)
    (hsep3_trans : ∀ u ∈ st.S, ∀ (jv jw : Fin k), jv ≠ jw →
      ∀ v ∈ st.T jv, ∀ w ∈ st.T jw, ¬ F.Adj3 u v w ∧ ¬ F.Adj3 v w u)
    (hsep3_end : ∀ u ∈ st.S, ∀ v ∈ st.T ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩,
      ∀ w ∈ st.T ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩, ¬ F.Adj3 u v w) :
    ∃ outParts : Fin (k + 1) → Finset V,
      Pairwise (fun i j ↦ Disjoint (outParts i : Set V) (outParts j : Set V)) ∧
      (∀ i : Fin (k + 1), c * n ≤ #(outParts i)) ∧
      ¬ F.HasTransversal outParts ∧
      ∀ (i : Fin (k + 1)), i.1 + 1 < k + 1 →
        ∀ u ∈ outParts i, ∀ v ∈ outParts ⟨k, Nat.lt_succ_self k⟩,
          ∀ w ∈ outParts ⟨k, Nat.lt_succ_self k⟩, ¬ F.Adj3 u v w := by
  set kIdx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have hkIdx_val : kIdx.1 = k - 1 := rfl
  let outParts : Fin (k + 1) → Finset V := fun i ↦
    if hi : i.1 < k - 1 then st.T ⟨i.1, by omega⟩
    else if i.1 = k - 1 then st.S
    else st.T kIdx
  let idxOf : {i : Fin (k + 1) // i.1 ≠ k - 1} → Fin k := fun ⟨i, _⟩ ↦
    if hlt : i.1 < k - 1 then ⟨i.1, by omega⟩ else kIdx
  have hidx_ne : ∀ {i j : Fin (k + 1)} (hi : i.1 ≠ k - 1) (hj : j.1 ≠ k - 1),
      i ≠ j → idxOf ⟨i, hi⟩ ≠ idxOf ⟨j, hj⟩ := by
    intro i j hi hj hij heq
    apply hij; apply Fin.ext
    have hval : (idxOf ⟨i, hi⟩).1 = (idxOf ⟨j, hj⟩).1 := congrArg Fin.val heq
    dsimp only [idxOf] at hval
    split_ifs at hval with h1 h2 h2'
    · exact hval
    · change i.1 = k - 1 at hval; contradiction
    · change k - 1 = j.1 at hval; exact absurd hval.symm hj
    · have := i.2; have := j.2; omega
  have hout_T : ∀ (i : Fin (k + 1)) (hi : i.1 ≠ k - 1),
      outParts i = st.T (idxOf ⟨i, hi⟩) := by
    intro i hi; dsimp only [outParts, idxOf]; split_ifs <;> rfl
  have hT_sub : ∀ r, st.T r ⊆ parts r := hA2.2.2.2.2.1
  refine ⟨outParts, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hdisj_S_rem : Disjoint st.S (dfsRemainingUnion st) := hA2.2.2.2.2.2.2.2.2.2.2.1
    by_cases hiS : i.1 = k - 1
    · have hjS : j.1 ≠ k - 1 := fun h ↦ hij (Fin.ext (by omega))
      have hout_i : outParts i = st.S := by simp [outParts, hiS]
      rw [hout_i, hout_T j hjS, Finset.disjoint_coe]
      exact hdisj_S_rem.mono_right fun x hx ↦ Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hx⟩
    · by_cases hjS : j.1 = k - 1
      · have hout_j : outParts j = st.S := by simp [outParts, hjS]
        rw [hout_T i hiS, hout_j, Finset.disjoint_coe]
        exact (hdisj_S_rem.mono_right fun x hx ↦
          Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hx⟩).symm
      · rw [hout_T i hiS, hout_T j hjS]
        have hd : Disjoint (parts (idxOf ⟨i, hiS⟩) : Set V) (parts (idxOf ⟨j, hjS⟩)) :=
          hdisj (hidx_ne hiS hjS hij)
        exact hd.mono (Finset.coe_subset.mpr (hT_sub _)) (Finset.coe_subset.mpr (hT_sub _))
  · intro i
    have hcWS : #st.W_S ≤ c * n := hS_card ▸ hA2.2.2.2.2.2.1
    have hcU : #st.uPath.toFinset < n := lt_of_le_of_lt (List.toFinset_card_le _) hU_lt
    have hcWU : #st.W_U < n := by have := hA2.2.2.2.2.2.2.1; omega
    have hcn_ge_n : n ≤ c * n := Nat.le_mul_of_pos_left n hc
    have hc_mul : (5 * c) * n = 5 * (c * n) := Nat.mul_assoc 5 c n
    dsimp only [outParts]
    split_ifs with hi1 hi2
    · let r : Fin k := ⟨i.1, by omega⟩
      have hr_ne : r ≠ kIdx := fun h ↦ by
        have hval : (r : Fin k).1 = kIdx.1 := congrArg Fin.val h
        change i.1 = k - 1 at hval; omega
      have hdisj_rk : Disjoint (parts r) (parts kIdx) := Finset.disjoint_coe.mp (hdisj hr_ne)
      have hsub_r : parts r ⊆ st.T r ∪ st.W_S ∪ st.W_U := by
        intro x hx
        rcases hA2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 r x hx with hxT | hxS | hxU | hxWS | hxWU
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxT)
        · exact False.elim (Finset.disjoint_left.mp hdisj_rk hx (hA2.1 hxS))
        · exact False.elim (Finset.disjoint_left.mp hdisj_rk hx (hA2.2.1 hxU))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxWS)
        · exact Finset.mem_union_right _ hxWU
      have hc_r : #(parts r) = 5 * (c * n) := (hparts_card r).trans hc_mul
      have hc_u1 := Finset.card_le_card hsub_r
      have hc_u2 := Finset.card_union_le (st.T r ∪ st.W_S) st.W_U
      have hc_u3 := Finset.card_union_le (st.T r) st.W_S
      have hle_Tr : c * n ≤ #(st.T r) := by omega
      exact hle_Tr
    · exact le_of_eq hS_card.symm
    · have hsub_k : parts kIdx ⊆ st.T kIdx ∪ st.S ∪ st.uPath.toFinset ∪ st.W_S ∪ st.W_U := by
        intro x hx
        rcases hA2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 kIdx x hx with hxT | hxS | hxU | hxWS | hxWU
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ hxT)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ hxS)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hxU))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxWS)
        · exact Finset.mem_union_right _ hxWU
      have hc_k : #(parts kIdx) = 5 * (c * n) := (hparts_card kIdx).trans hc_mul
      have hc_u0 := Finset.card_le_card hsub_k
      have hc_u1 := Finset.card_union_le
        (st.T kIdx ∪ st.S ∪ st.uPath.toFinset ∪ st.W_S) st.W_U
      have hc_u2 := Finset.card_union_le (st.T kIdx ∪ st.S ∪ st.uPath.toFinset) st.W_S
      have hc_u3 := Finset.card_union_le (st.T kIdx ∪ st.S) st.uPath.toFinset
      have hc_u4 := Finset.card_union_le (st.T kIdx) st.S
      omega
  · rintro (⟨i, j, hij, u, hu, v, hv, hadj2⟩ |
      ⟨i, j, r, hij, hir, hjr, u, hu, v, hv, w, hw, hadj3⟩)
    · by_cases hiS : i.1 = k - 1
      · have hjS : j.1 ≠ k - 1 := fun h ↦ hij (Fin.ext (by omega))
        have huS : u ∈ st.S := by simpa [outParts, hiS] using hu
        rw [hout_T j hjS] at hv
        exact hsep2 u huS v (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hv⟩) hadj2
      · by_cases hjS : j.1 = k - 1
        · have hvS : v ∈ st.S := by simpa [outParts, hjS] using hv
          rw [hout_T i hiS] at hu
          exact hsep2 v hvS u (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hu⟩)
            (F.adj2_symm hadj2)
        · rw [hout_T i hiS] at hu; rw [hout_T j hjS] at hv
          exact hnotrans (Or.inl ⟨_, _, hidx_ne hiS hjS hij, u, hT_sub _ hu, v, hT_sub _ hv, hadj2⟩)
    · by_cases hiS : i.1 = k - 1
      · have hjS : j.1 ≠ k - 1 := fun h ↦ hij (Fin.ext (by omega))
        have hrS : r.1 ≠ k - 1 := fun h ↦ hir (Fin.ext (by omega))
        have huS : u ∈ st.S := by simpa [outParts, hiS] using hu
        rw [hout_T j hjS] at hv; rw [hout_T r hrS] at hw
        exact (hsep3_trans u huS _ _ (hidx_ne hjS hrS hjr) v hv w hw).1 hadj3
      · by_cases hjS : j.1 = k - 1
        · have hrS : r.1 ≠ k - 1 := fun h ↦ hjr (Fin.ext (by omega))
          have hvS : v ∈ st.S := by simpa [outParts, hjS] using hv
          rw [hout_T i hiS] at hu; rw [hout_T r hrS] at hw
          exact (hsep3_trans v hvS _ _ (hidx_ne hiS hrS hir) u hu w hw).1 (F.adj3_symm hadj3)
        · by_cases hrS : r.1 = k - 1
          · have hwS : w ∈ st.S := by simpa [outParts, hrS] using hw
            rw [hout_T i hiS] at hu; rw [hout_T j hjS] at hv
            exact (hsep3_trans w hwS _ _ (hidx_ne hiS hjS hij) u hu v hv).2 hadj3
          · rw [hout_T i hiS] at hu; rw [hout_T j hjS] at hv; rw [hout_T r hrS] at hw
            exact hnotrans (Or.inr ⟨_, _, _, hidx_ne hiS hjS hij, hidx_ne hiS hrS hir,
              hidx_ne hjS hrS hjr, u, hT_sub _ hu, v, hT_sub _ hv, w, hT_sub _ hw, hadj3⟩)
  · intro i hi u hu v hv w hw
    have hvT : v ∈ st.T kIdx := by
      dsimp only [outParts] at hv; split_ifs at hv <;> [omega; omega; exact hv]
    have hwT : w ∈ st.T kIdx := by
      dsimp only [outParts] at hw; split_ifs at hw <;> [omega; omega; exact hw]
    dsimp only [outParts] at hu
    split_ifs at hu with hi1 hi2
    · exact hno3 ⟨i.1, by omega⟩ (by dsimp; omega) u (hT_sub _ hu)
        v (hT_sub kIdx hvT) w (hT_sub kIdx hwT)
    · exact hsep3_end u hu v hvT w hwT
    · omega

/-- If `F` is a `(2,3)`-graph on at least `5 ^ (k - 1) * c * n` vertices (`k, c, n > 0`) that
contains no `(2,3)`-path on `n` vertices, then there exist `k` pairwise disjoint vertex subsets
`V₁, …, Vₖ`, each of size at least `c * n`, such that `F` has no transversal with respect to
`V₁, …, Vₖ` and no `3`-edge `uv(w)` with `u ∈ V₁ ∪ ⋯ ∪ V_{k-1}` and `v, w ∈ Vₖ`. -/
theorem exists_disjoint_parts_no_transversal {V : Type*} [Fintype V]
    {k c n : ℕ} (hk : 0 < k) (hc : 0 < c) (hn : 0 < n)
    (F : TwoThreeGraph V) (hcard : 5 ^ (k - 1) * c * n ≤ Fintype.card V)
    (hno : ¬ F.HasTwoThreePath n) :
    ∃ parts : Fin k → Finset V,
      Pairwise (fun i j ↦ Disjoint (parts i : Set V) (parts j : Set V)) ∧
      (∀ i : Fin k, c * n ≤ #(parts i)) ∧ ¬ F.HasTransversal parts ∧
      ∀ (i : Fin k), i.1 + 1 < k →
        ∀ u ∈ parts i, ∀ v ∈ parts ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩,
          ∀ w ∈ parts ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩, ¬ F.Adj3 u v w := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  induction m generalizing c with
  | zero =>
    exact ⟨fun _ ↦ Finset.univ, fun i j hij ↦ False.elim (hij (Fin.ext (by omega))),
      fun _ ↦ by simpa using hcard, F.not_hasTransversal_of_le_one le_rfl _,
      fun _ hi ↦ by omega⟩
  | succ k' ih =>
    let k := k' + 1
    have hk_pos : 0 < k := Nat.succ_pos k'
    have hcard' : 5 ^ (k - 1) * (5 * c) * n ≤ Fintype.card V :=
      (show 5 ^ (k - 1) * (5 * c) * n = 5 ^ ((k + 1) - 1) * c * n by
        change 5 ^ k' * (5 * c) * n = 5 ^ (k' + 1) * c * n; ring).symm ▸ hcard
    rcases ih (c := 5 * c) (by positivity) hk_pos hcard' with
      ⟨parts0, hdisj0, hcard0, hnotrans0, hno3_0⟩
    choose parts hparts_sub hparts_card using
      fun i : Fin k ↦ Finset.exists_subset_card_eq (hcard0 i)
    have hdisj : Pairwise (fun i j : Fin k ↦ Disjoint (parts i : Set V) (parts j : Set V)) :=
      fun i j hij ↦ (hdisj0 hij).mono (Finset.coe_subset.mpr (hparts_sub i))
        (Finset.coe_subset.mpr (hparts_sub j))
    have hnotrans : ¬ F.HasTransversal parts := fun ht ↦ hnotrans0 (ht.mono hparts_sub)
    let kIdx : Fin k := ⟨k - 1, Nat.sub_lt hk_pos Nat.zero_lt_one⟩
    have hno3 : ∀ (i : Fin k), i.1 + 1 < k →
        ∀ u ∈ parts i, ∀ v ∈ parts kIdx, ∀ w ∈ parts kIdx, ¬ F.Adj3 u v w :=
      fun i hi u hu v hv w hw ↦
        hno3_0 i hi u (hparts_sub i hu) v (hparts_sub kIdx hv) w (hparts_sub kIdx hw)
    let eFin : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let linOrd : LinearOrder V := LinearOrder.lift' eFin eFin.injective
    rcases @exists_dfsIter_terminates V linOrd k hk_pos F parts hdisj with ⟨t_term, _, hT_empty⟩
    have hinv_term := @dfsIter_invariants V linOrd k hk_pos F parts hdisj t_term
    let st_term := @dfsIter V linOrd k hk_pos F parts t_term
    have hU_lt_term : st_term.uPath.length < n := by
      by_contra! hge
      exact hno (TwoThreeGraph.HasTwoThreePath.mono hge ⟨_, _, hinv_term.1.2.1⟩)
    have hS_ge_cn : c * n ≤ #st_term.S := by
      have hA2 := hinv_term.2
      have hsub_term : parts kIdx ⊆
          st_term.S ∪ st_term.uPath.toFinset ∪ st_term.W_S ∪ st_term.W_U := by
        intro x hx
        rcases hA2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 kIdx x hx with hxT | hxS | hxU | hxWS | hxWU
        · rw [hT_empty] at hxT; simp at hxT
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hxS))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hxU))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxWS)
        · exact Finset.mem_union_right _ hxWU
      have hc_part : #(parts kIdx) = 5 * (c * n) := (hparts_card kIdx).trans (Nat.mul_assoc 5 c n)
      have hc_union := Finset.card_le_card hsub_term
      have hc1 := Finset.card_union_le
        (st_term.S ∪ st_term.uPath.toFinset ∪ st_term.W_S) st_term.W_U
      have hc2 := Finset.card_union_le (st_term.S ∪ st_term.uPath.toFinset) st_term.W_S
      have hc3 := Finset.card_union_le st_term.S st_term.uPath.toFinset
      have hcU : #st_term.uPath.toFinset ≤ st_term.uPath.length := List.toFinset_card_le _
      have hcWS : #st_term.W_S ≤ #st_term.S := hA2.2.2.2.2.2.1
      have hcWU : #st_term.W_U ≤ st_term.uPath.length - 1 := hA2.2.2.2.2.2.2.1
      have hcn_pos : n ≤ c * n := Nat.le_mul_of_pos_left n hc; omega
    have hexists_t0 : ∃ t₀ : ℕ, #(@dfsIter V linOrd k hk_pos F parts t₀).S = c * n := by
      suffices ∀ T : ℕ, c * n ≤ #(@dfsIter V linOrd k hk_pos F parts T).S →
          ∃ t₀ : ℕ, #(@dfsIter V linOrd k hk_pos F parts t₀).S = c * n from this t_term hS_ge_cn
      intro T; induction T with
      | zero =>
        intro h0; simp only [dfsIter, dfsInit, Finset.card_empty, Nat.le_zero] at h0
        exact ⟨0, by simp [dfsIter, dfsInit, h0]⟩
      | succ T ihT =>
        intro hsucc
        by_cases hle : c * n ≤ #(@dfsIter V linOrd k hk_pos F parts T).S
        · exact ihT hle
        · push Not at hle
          have hstep := @dfsStep_card_S_le_succ V linOrd k hk_pos F
            (@dfsIter V linOrd k hk_pos F parts T)
          exact ⟨T + 1, by rw [dfsIter] at hsucc ⊢; omega⟩
    rcases hexists_t0 with ⟨t₀, hS_card⟩
    have hinv := @dfsIter_invariants V linOrd k hk_pos F parts hdisj t₀
    have hsep := @dfsIter_separation V linOrd k hk_pos F parts hdisj hnotrans hno3 t₀
    have hU_lt : (@dfsIter V linOrd k hk_pos F parts t₀).uPath.length < n := by
      by_contra! hge
      exact hno (TwoThreeGraph.HasTwoThreePath.mono hge ⟨_, _, hinv.1.2.1⟩)
    exact dfsOutParts_properties hk_pos hc F hdisj hparts_card hnotrans hno3
      hinv.2 hS_card hU_lt hsep.1 hsep.2.1 hsep.2.2

end TransversalLemma

end Papers.arxiv_1907_08086

end
