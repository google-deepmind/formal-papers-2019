module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chula J. Jayawardene, "Star-critical Ramsey
   numbers for cycles versus the complete graph on 5 vertices", arXiv:1901.04802,
   https://arxiv.org/abs/1901.04802v2. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import PaperLib.Combinatorics.Ramsey.StarCritical
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Definitions and Critical Graph Families for $r_*(C_n, K_5)$

This module defines the concrete critical and extremal graph families and canonical adapter
predicates used throughout the formalization of Jayawardene (`arXiv:1901.04802`):

- **Concrete graph constructors**: `mkEdgeListGraph` on `Fin n` and `mkFourBlockGraph` on
  `Fin 4 × Fin k` (joining four $k$-cliques by explicit cross-edges).
- **Small Ramsey critical graphs**: `R13` (unique $r(C_4, K_5)$-critical graph), `R13Star`
  ($R_{13}^*$ on $K_{14} - e$), `R11` (the 19 graphs of Lemma 2), `R12` (the 6 graphs of
  Lemma 3), and `R15` (the 5 graphs of Lemma 4).
- **General $(C_n, K_5)$ critical families**: `R4n4` (the 30 parametric families $R_{4n-4,k}$
  of Lemma 9 and Section 5), together with TikZ figure errata graphs (`R11Fig15`, `R11Fig16`,
  `R4n4Fig16_25`, `R4n4Fig16_29`).
- **Canonical Ramsey & cycle adapters**: equivalences between `IndepSetFree`, `CliqueFree` on
  complements, `IsEdgeRamsey₂` for `(cycleGraph n, ⊤ : SimpleGraph (Fin m))`, disjoint clique
  collections (`DisjointCliques`), and cycle containment helpers.
-/

namespace Papers.arxiv_1901_04802

open SimpleGraph

/-! ### 1. Concrete Graph Builders -/

section GraphBuilders

/-- Boolean adjacency predicate on `Fin n` induced by a symmetric edge list of `ℕ × ℕ` pairs. -/
@[expose] public def listAdjBool {n : ℕ} (es : List (ℕ × ℕ)) (i j : Fin n) : Bool :=
  decide (i ≠ j ∧ ((i.val, j.val) ∈ es ∨ (j.val, i.val) ∈ es))

/-- Simple graph on `Fin n` whose edges are the distinct pairs appearing in `es`. -/
@[expose] public def mkEdgeListGraph (n : ℕ) (es : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj i j := listAdjBool es i j = true
  symm := ⟨fun i j h ↦ by
    simp only [listAdjBool, decide_eq_true_eq] at h ⊢
    exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun i h ↦ by
    simp only [listAdjBool, decide_eq_true_eq] at h
    exact h.1 rfl⟩

/-- Decidable adjacency instance for `mkEdgeListGraph`. -/
public scoped instance instDecidableRelMkEdgeListGraphAdj (n : ℕ) (es : List (ℕ × ℕ)) :
    DecidableRel (mkEdgeListGraph n es).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (listAdjBool es i j = true))

/-- Definitional characterization of adjacency in `mkEdgeListGraph`. -/
public theorem mkEdgeListGraph_def (n : ℕ) (es : List (ℕ × ℕ)) :
    (mkEdgeListGraph n es).Adj =
      fun i j ↦ i ≠ j ∧ ((i.val, j.val) ∈ es ∨ (j.val, i.val) ∈ es) := by
  ext i j
  simp [mkEdgeListGraph, listAdjBool]

@[simp, grind =]
public theorem mkEdgeListGraph_adj {n : ℕ} {es : List (ℕ × ℕ)} {i j : Fin n} :
    (mkEdgeListGraph n es).Adj i j ↔
      i ≠ j ∧ ((i.val, j.val) ∈ es ∨ (j.val, i.val) ∈ es) := by
  simp [mkEdgeListGraph, listAdjBool]

public theorem mkEdgeListGraph_adj_iff_listAdjBool {n : ℕ} {es : List (ℕ × ℕ)} {i j : Fin n} :
    (mkEdgeListGraph n es).Adj i j ↔ listAdjBool es i j = true := Iff.rfl

/-- Boolean adjacency predicate on `Fin 4 × Fin k` representing `4K_k` plus cross-block edges
listed in `cross` as pairs `((b₁, s₁), (b₂, s₂))`. -/
@[expose] public def fourBlockAdjBool {k : ℕ} (cross : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (u v : Fin 4 × Fin k) : Bool :=
  decide ((u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.1 ≠ v.1 ∧
    (((u.1.val, u.2.val), (v.1.val, v.2.val)) ∈ cross ∨
      ((v.1.val, v.2.val), (u.1.val, u.2.val)) ∈ cross)))

/-- Simple graph on `Fin 4 × Fin k` consisting of four vertex-disjoint `k`-cliques joined by the
cross-block edges specified in `cross`. -/
@[expose] public def mkFourBlockGraph (k : ℕ) (cross : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    SimpleGraph (Fin 4 × Fin k) where
  Adj u v := fourBlockAdjBool cross u v = true
  symm := ⟨fun u v h ↦ by
    simp only [fourBlockAdjBool, decide_eq_true_eq] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    simp only [fourBlockAdjBool, decide_eq_true_eq] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 rfl
    · exact h1 rfl⟩

/-- Decidable adjacency instance for `mkFourBlockGraph`. -/
public scoped instance instDecidableRelMkFourBlockGraphAdj (k : ℕ)
    (cross : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    DecidableRel (mkFourBlockGraph k cross).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (fourBlockAdjBool cross u v = true))

/-- Definitional characterization of adjacency in `mkFourBlockGraph`. -/
public theorem mkFourBlockGraph_def (k : ℕ) (cross : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    (mkFourBlockGraph k cross).Adj = fun u v ↦
      (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.1 ≠ v.1 ∧
        (((u.1.val, u.2.val), (v.1.val, v.2.val)) ∈ cross ∨
          ((v.1.val, v.2.val), (u.1.val, u.2.val)) ∈ cross)) := by
  ext u v
  simp [mkFourBlockGraph, fourBlockAdjBool]

@[simp, grind =]
public theorem mkFourBlockGraph_adj {k : ℕ} {cross : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {u v : Fin 4 × Fin k} :
    (mkFourBlockGraph k cross).Adj u v ↔
      (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.1 ≠ v.1 ∧
        (((u.1.val, u.2.val), (v.1.val, v.2.val)) ∈ cross ∨
          ((v.1.val, v.2.val), (u.1.val, u.2.val)) ∈ cross)) := by
  simp [mkFourBlockGraph, fourBlockAdjBool]

end GraphBuilders

/-! ### 2. Concrete Critical Graphs ($R_{13}$, $R_{13}^*$, $R_{11}$, $R_{12}$, $R_{15}$) -/

section ConcreteSmallGraphs

/-- Edge list of the unique $(C_4, K_5)$ Ramsey critical graph $R_{13}$ of order 13 (Figure 13).
Vertices `0..5` form the outer 6-cycle, `6..8` are the inner 3 vertices ($y_1, y_2, y_3$), `9` is
the center ($x$), and `10..12` are the three middle-layer vertices. -/
@[expose] public def edgesR13 : List (ℕ × ℕ) :=
  [(0, 1), (0, 5), (0, 6), (0, 11), (1, 2), (1, 6), (1, 12), (2, 3),
   (2, 7), (2, 12), (3, 4), (3, 7), (3, 10), (4, 5), (4, 8), (4, 10),
   (5, 8), (5, 11), (6, 10), (7, 11), (8, 12), (9, 10), (9, 11), (9, 12)]

/-- The unique $r(C_4, K_5)$-critical graph $R_{13}$ on `Fin 13` (Figure 13). -/
@[expose] public def R13 : SimpleGraph (Fin 13) :=
  mkEdgeListGraph 13 edgesR13

/-- Decidable adjacency instance for `R13`. -/
public scoped instance instDecidableRelR13Adj : DecidableRel R13.Adj :=
  instDecidableRelMkEdgeListGraphAdj 13 edgesR13

public theorem R13_def : R13 = mkEdgeListGraph 13 edgesR13 := rfl

@[simp, grind =]
public theorem R13_adj {i j : Fin 13} :
    R13.Adj i j ↔ i ≠ j ∧ ((i.val, j.val) ∈ edgesR13 ∨ (j.val, i.val) ∈ edgesR13) :=
  mkEdgeListGraph_adj

public theorem edgesR13_def :
    edgesR13 =
      [(0, 1), (0, 5), (0, 6), (0, 11), (1, 2), (1, 6), (1, 12), (2, 3),
       (2, 7), (2, 12), (3, 4), (3, 7), (3, 10), (4, 5), (4, 8), (4, 10),
       (5, 8), (5, 11), (6, 10), (7, 11), (8, 12), (9, 10), (9, 11), (9, 12)] := rfl

public theorem R13_adj_iff_listAdjBool {i j : Fin 13} :
    R13.Adj i j ↔ listAdjBool edgesR13 i j = true := Iff.rfl

/-- The star-critical witness graph $R_{13}^*$ on `Option (Fin 13)` (Figure 14): core `Fin 13`
induces `R13`, and the apex `none` ($y$) is joined in red to `some 6`, `some 7`, `some 8`
($y_1, y_2, y_3$), leaving `(none, some 9)` ($e = \{x, y\}$) absent from `starCriticalHost 13 12`.
We encode `none` as adjacent in red to `{6, 7, 8}` via `R13Star` on `Option (Fin 13)`. -/
@[expose] public def R13Star : SimpleGraph (Option (Fin 13)) where
  Adj
    | none, none => False
    | none, some j => j.val ∈ ([6, 7, 8] : List ℕ)
    | some i, none => i.val ∈ ([6, 7, 8] : List ℕ)
    | some i, some j => R13.Adj i j
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · exact False.elim h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    cases u
    · exact h
    · exact R13.loopless.irrefl _ h⟩

/-- Decidable adjacency instance for `R13Star`. -/
public scoped instance instDecidableRelR13StarAdj : DecidableRel R13Star.Adj
  | none, none => isFalse id
  | none, some j => inferInstanceAs (Decidable (j.val ∈ ([6, 7, 8] : List ℕ)))
  | some i, none => inferInstanceAs (Decidable (i.val ∈ ([6, 7, 8] : List ℕ)))
  | some i, some j => instDecidableRelR13Adj i j

public theorem R13Star_adj_def :
    R13Star.Adj = fun u v ↦ match u, v with
      | none, none => False
      | none, some j => j.val ∈ ([6, 7, 8] : List ℕ)
      | some i, none => i.val ∈ ([6, 7, 8] : List ℕ)
      | some i, some j => R13.Adj i j := rfl

public theorem R13Star_adj_none_none : ¬ R13Star.Adj none none := id

@[simp, grind =]
public theorem R13Star_adj_none_some {j : Fin 13} :
    R13Star.Adj none (some j) ↔ j.val ∈ ([6, 7, 8] : List ℕ) := Iff.rfl

@[simp, grind =]
public theorem R13Star_adj_some_none {i : Fin 13} :
    R13Star.Adj (some i) none ↔ i.val ∈ ([6, 7, 8] : List ℕ) := Iff.rfl

@[simp, grind =]
public theorem R13Star_adj_some_some {i j : Fin 13} :
    R13Star.Adj (some i) (some j) ↔ R13.Adj i j := Iff.rfl

/-- Base intra-clique edges of $2K_4 \cup K_3$ on `Fin 11` (`{0..3}`, `{4..7}`, `{8..10}`). -/
@[expose] public def baseEdges2K4K3 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
   (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7),
   (8, 9), (8, 10), (9, 10)]

/-- Cross-edges for each of the 19 isomorphism classes `R11` (Lemma 2) on `Fin 11`: indices
`0..11` correspond to the 12 distinct graphs drawn in Figure 1, indices `12..17` are the 6
remaining isomorphism classes, and index `18` is $R_{11,19} \cong 2K_4 \cup K_3$. -/
@[expose] public def crossEdgesR11 (k : Fin 19) : List (ℕ × ℕ) :=
  match k.val with
  | 0 => [(4, 9), (4, 10), (1, 8)]
  | 1 => [(4, 10), (1, 9)]
  | 2 => [(4, 10), (1, 10)]
  | 3 => [(1, 5)]
  | 4 => [(1, 4), (4, 10), (1, 10)]
  | 5 => [(4, 9), (4, 10)]
  | 6 => [(4, 9), (4, 10), (1, 9), (1, 10)]
  | 7 => [(4, 9), (4, 10), (1, 10)]
  | 8 => [(1, 5), (4, 10)]
  | 9 => [(1, 5), (4, 9), (4, 10)]
  | 10 => [(1, 5), (4, 10), (0, 9)]
  | 11 => [(1, 5), (1, 9), (1, 10)]
  | 12 => [(4, 10)]
  | 13 => [(1, 5), (1, 10)]
  | 14 => [(4, 8), (4, 9), (4, 10)]
  | 15 => [(1, 5), (1, 8), (1, 9), (1, 10)]
  | 16 => [(1, 5), (4, 8), (4, 9), (4, 10)]
  | 17 => [(1, 5), (4, 9), (4, 10), (0, 8)]
  | _ => []

/-- The 19 $C_5$-free graphs on `Fin 11` with no independent set of size 4 (Lemma 2). -/
@[expose] public def R11 (k : Fin 19) : SimpleGraph (Fin 11) :=
  mkEdgeListGraph 11 (baseEdges2K4K3 ++ crossEdgesR11 k)

/-- Decidable adjacency instance for `R11`. -/
public scoped instance instDecidableRelR11Adj (k : Fin 19) : DecidableRel (R11 k).Adj :=
  instDecidableRelMkEdgeListGraphAdj 11 (baseEdges2K4K3 ++ crossEdgesR11 k)

public theorem R11_def (k : Fin 19) :
    R11 k = mkEdgeListGraph 11 (baseEdges2K4K3 ++ crossEdgesR11 k) := rfl

@[simp, grind =]
public theorem R11_adj {k : Fin 19} {i j : Fin 11} :
    (R11 k).Adj i j ↔ i ≠ j ∧
      ((i.val, j.val) ∈ baseEdges2K4K3 ++ crossEdgesR11 k ∨
        (j.val, i.val) ∈ baseEdges2K4K3 ++ crossEdgesR11 k) :=
  mkEdgeListGraph_adj

/-- Base intra-clique edges of $3K_4$ on `Fin 12` (`{0..3}`, `{4..7}`, `{8..11}`). -/
@[expose] public def baseEdges3K4 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
   (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7),
   (8, 9), (8, 10), (8, 11), (9, 10), (9, 11), (10, 11)]

/-- Cross-edges for each of the 6 graphs $R_{12,1..6}$ (Lemma 3, Figure 2) on `Fin 12`. -/
@[expose] public def crossEdgesR12 (k : Fin 6) : List (ℕ × ℕ) :=
  match k.val with
  | 0 => [(0, 4), (5, 8)]
  | 1 => [(0, 4), (5, 8), (1, 9)]
  | 2 => [(0, 4), (4, 8)]
  | 3 => [(0, 4)]
  | 4 => [(0, 4), (4, 8), (0, 8)]
  | _ => []

/-- The 6 $C_5$-free graphs on `Fin 12` with no independent set of size 4 (Lemma 3). -/
@[expose] public def R12 (k : Fin 6) : SimpleGraph (Fin 12) :=
  mkEdgeListGraph 12 (baseEdges3K4 ++ crossEdgesR12 k)

/-- Decidable adjacency instance for `R12`. -/
public scoped instance instDecidableRelR12Adj (k : Fin 6) : DecidableRel (R12 k).Adj :=
  instDecidableRelMkEdgeListGraphAdj 12 (baseEdges3K4 ++ crossEdgesR12 k)

public theorem R12_def (k : Fin 6) :
    R12 k = mkEdgeListGraph 12 (baseEdges3K4 ++ crossEdgesR12 k) := rfl

@[simp, grind =]
public theorem R12_adj {k : Fin 6} {i j : Fin 12} :
    (R12 k).Adj i j ↔ i ≠ j ∧
      ((i.val, j.val) ∈ baseEdges3K4 ++ crossEdgesR12 k ∨
        (j.val, i.val) ∈ baseEdges3K4 ++ crossEdgesR12 k) :=
  mkEdgeListGraph_adj

/-- Base intra-clique edges of $3K_5$ on `Fin 15` (`{0..4}`, `{5..9}`, `{10..14}`). -/
@[expose] public def baseEdges3K5 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4),
   (5, 6), (5, 7), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9), (7, 8), (7, 9), (8, 9),
   (10, 11), (10, 12), (10, 13), (10, 14), (11, 12), (11, 13), (11, 14), (12, 13),
   (12, 14), (13, 14)]

/-- Cross-edges for each of the 5 graphs $R_{15,1..5}$ (Lemma 4, Figure 3) on `Fin 15`. -/
@[expose] public def crossEdgesR15 (k : Fin 5) : List (ℕ × ℕ) :=
  match k.val with
  | 0 => [(0, 5), (5, 10)]
  | 1 => [(0, 5), (6, 10)]
  | 2 => [(0, 5), (5, 10), (0, 10)]
  | 3 => [(0, 5)]
  | _ => []

/-- The 5 $C_6$-free graphs on `Fin 15` with no independent set of size 4 (Lemma 4). -/
@[expose] public def R15 (k : Fin 5) : SimpleGraph (Fin 15) :=
  mkEdgeListGraph 15 (baseEdges3K5 ++ crossEdgesR15 k)

/-- Decidable adjacency instance for `R15`. -/
public scoped instance instDecidableRelR15Adj (k : Fin 5) : DecidableRel (R15 k).Adj :=
  instDecidableRelMkEdgeListGraphAdj 15 (baseEdges3K5 ++ crossEdgesR15 k)

public theorem R15_def (k : Fin 5) :
    R15 k = mkEdgeListGraph 15 (baseEdges3K5 ++ crossEdgesR15 k) := rfl

@[simp, grind =]
public theorem R15_adj {k : Fin 5} {i j : Fin 15} :
    (R15 k).Adj i j ↔ i ≠ j ∧
      ((i.val, j.val) ∈ baseEdges3K5 ++ crossEdgesR15 k ∨
        (j.val, i.val) ∈ baseEdges3K5 ++ crossEdgesR15 k) :=
  mkEdgeListGraph_adj

public theorem R15_adj_iff_listAdjBool {k : Fin 5} {i j : Fin 15} :
    (R15 k).Adj i j ↔ listAdjBool (baseEdges3K5 ++ crossEdgesR15 k) i j = true := Iff.rfl

end ConcreteSmallGraphs

/-! ### 3. General $R_{4n-4, k}$ Critical Families (Lemma 9) and Figure Errata Graphs -/

section R4n4Family

/-- Cross-block edges for the 30 parametric $4K_{n-1}$ patterns $R_{4n-4, k}$ (`k : Fin 30`).
Indices `0..16` are the 17 persistent patterns for all `n ≥ 5`, `17` is the $n \le 7$ pattern
($R_{4n-4,18}$), `18` is the $n \le 6$ pattern ($R_{4n-4,19}$), `19..27` match $R_{4n-4,20..28}$,
`28` is the 30th $n=5$ pattern omitted in Figure 16, and `29` is $R_{4n-4,30}$. -/
@[expose] public def crossEdgesR4n4 (k : Fin 30) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  match k.val with
  | 0 => []
  | 1 => [((0, 0), (1, 0))]
  | 2 => [((0, 0), (1, 0)), ((0, 0), (2, 0))]
  | 3 => [((0, 0), (1, 0)), ((0, 1), (2, 0))]
  | 4 => [((0, 0), (1, 0)), ((0, 0), (2, 0)), ((1, 0), (3, 0))]
  | 5 => [((0, 0), (1, 0)), ((0, 1), (2, 0)), ((1, 1), (3, 0))]
  | 6 => [((0, 0), (1, 0)), ((0, 1), (2, 0)), ((1, 0), (3, 0))]
  | 7 => [((0, 0), (1, 0)), ((2, 0), (3, 0))]
  | 8 => [((0, 0), (1, 0)), ((0, 0), (2, 0)), ((1, 0), (2, 0))]
  | 9 => [((0, 0), (1, 0)), ((0, 0), (2, 0)), ((1, 0), (3, 0)), ((2, 0), (3, 0))]
  | 10 => [((0, 0), (1, 0)), ((0, 0), (2, 0)), ((0, 0), (3, 0)), ((1, 0), (2, 0))]
  | 11 => [((0, 0), (1, 0)), ((0, 0), (2, 0)), ((0, 0), (3, 0))]
  | 12 => [((0, 0), (1, 0)), ((0, 1), (2, 0)), ((0, 1), (3, 0))]
  | 13 => [((0, 0), (1, 0)), ((0, 1), (2, 0)), ((0, 2), (3, 0))]
  | 14 => [((0, 0), (1, 0)), ((0, 1), (2, 0)), ((0, 1), (3, 0)), ((2, 0), (3, 0))]
  | 15 => [((0, 0), (1, 0)), ((0, 0), (2, 0)), ((0, 0), (3, 0)), ((1, 0), (2, 0)),
           ((1, 0), (3, 0))]
  | 16 => [((0, 0), (1, 0)), ((0, 0), (2, 0)), ((0, 0), (3, 0)), ((1, 0), (2, 0)),
           ((1, 0), (3, 0)), ((2, 0), (3, 0))]
  | 17 => [((0, 0), (1, 0)), ((0, 1), (2, 0)), ((1, 1), (3, 0)), ((2, 1), (3, 1))]
  | 18 => [((0, 0), (1, 0)), ((0, 1), (2, 0)), ((1, 1), (3, 0)), ((2, 1), (3, 0))]
  | 19 => [((0, 0), (1, 0)), ((0, 1), (2, 0)), ((0, 2), (3, 0)), ((1, 1), (2, 1)),
           ((1, 2), (3, 1)), ((2, 2), (3, 2))]
  | 20 => [((0, 0), (1, 0)), ((0, 1), (2, 0)), ((0, 1), (3, 0)), ((1, 1), (2, 1)),
           ((2, 0), (3, 0))]
  | 21 => [((0, 0), (1, 0)), ((0, 1), (2, 0)), ((0, 2), (3, 0)), ((1, 1), (2, 1)),
           ((1, 1), (3, 1)), ((2, 1), (3, 1))]
  | 22 => [((0, 0), (1, 0)), ((0, 1), (2, 0)), ((0, 1), (3, 0)), ((1, 1), (2, 1))]
  | 23 => [((0, 0), (1, 0)), ((0, 1), (2, 0)), ((0, 2), (3, 0)), ((1, 1), (2, 1)),
           ((1, 2), (3, 1))]
  | 24 => [((0, 0), (1, 0)), ((0, 1), (2, 0)), ((0, 2), (3, 0)), ((1, 1), (2, 1))]
  | 25 => [((0, 0), (1, 0)), ((0, 1), (2, 0)), ((0, 1), (3, 0)), ((1, 1), (2, 1)),
           ((1, 1), (3, 1))]
  | 26 => [((0, 0), (1, 0)), ((0, 1), (2, 0)), ((1, 0), (3, 0)), ((2, 0), (3, 1))]
  | 27 => [((0, 0), (1, 0)), ((0, 1), (2, 0)), ((1, 1), (2, 1))]
  | 28 => [((0, 0), (1, 0)), ((0, 1), (2, 0)), ((0, 2), (3, 0)), ((1, 1), (2, 1)),
           ((1, 1), (3, 1))]
  | _ => [((0, 0), (1, 0)), ((0, 1), (2, 0)), ((1, 1), (3, 0)), ((2, 0), (3, 0))]

/-- Parametric family $R_{4n-4, k}$ (`n ≥ 4`, `k : Fin 30`) on `Fin 4 × Fin (n - 1)`. -/
@[expose] public def R4n4 (n : ℕ) (k : Fin 30) : SimpleGraph (Fin 4 × Fin (n - 1)) :=
  mkFourBlockGraph (n - 1) (crossEdgesR4n4 k)

/-- Decidable adjacency instance for `R4n4`. -/
public scoped instance instDecidableRelR4n4Adj (n : ℕ) (k : Fin 30) :
    DecidableRel (R4n4 n k).Adj :=
  instDecidableRelMkFourBlockGraphAdj (n - 1) (crossEdgesR4n4 k)

public theorem R4n4_def (n : ℕ) (k : Fin 30) :
    R4n4 n k = mkFourBlockGraph (n - 1) (crossEdgesR4n4 k) := rfl

@[simp, grind =]
public theorem R4n4_adj {n : ℕ} {k : Fin 30} {u v : Fin 4 × Fin (n - 1)} :
    (R4n4 n k).Adj u v ↔
      (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.1 ≠ v.1 ∧
        (((u.1.val, u.2.val), (v.1.val, v.2.val)) ∈ crossEdgesR4n4 k ∨
          ((v.1.val, v.2.val), (u.1.val, u.2.val)) ∈ crossEdgesR4n4 k)) :=
  mkFourBlockGraph_adj

public theorem R4n4_adj_iff_fourBlockAdjBool {n : ℕ} {k : Fin 30}
    {u v : Fin 4 × Fin (n - 1)} :
    (R4n4 n k).Adj u v ↔ fourBlockAdjBool (crossEdgesR4n4 k) u v = true := Iff.rfl

/-- Faulty TikZ drawing of $P_{11,15}$ in Figure 1 (`graphl23.tex`), which omits one edge in the
first $K_4$ and therefore contains an independent set of size 4. -/
@[expose] public def R11Fig15 : SimpleGraph (Fin 11) :=
  mkEdgeListGraph 11
    [(0, 1), (0, 2), (0, 8), (1, 2), (1, 3), (1, 8), (2, 8), (3, 6), (3, 7),
     (3, 10), (4, 5), (4, 6), (4, 9), (5, 6), (5, 9), (6, 7), (6, 9), (6, 10)]

public theorem R11Fig15_def :
    R11Fig15 = mkEdgeListGraph 11
      [(0, 1), (0, 2), (0, 8), (1, 2), (1, 3), (1, 8), (2, 8), (3, 6), (3, 7),
       (3, 10), (4, 5), (4, 6), (4, 9), (5, 6), (5, 9), (6, 7), (6, 9), (6, 10)] := rfl

@[simp, grind =]
public theorem R11Fig15_adj {i j : Fin 11} :
    R11Fig15.Adj i j ↔ i ≠ j ∧
      ((i.val, j.val) ∈
        [(0, 1), (0, 2), (0, 8), (1, 2), (1, 3), (1, 8), (2, 8), (3, 6), (3, 7),
         (3, 10), (4, 5), (4, 6), (4, 9), (5, 6), (5, 9), (6, 7), (6, 9), (6, 10)] ∨
       (j.val, i.val) ∈
        [(0, 1), (0, 2), (0, 8), (1, 2), (1, 3), (1, 8), (2, 8), (3, 6), (3, 7),
         (3, 10), (4, 5), (4, 6), (4, 9), (5, 6), (5, 9), (6, 7), (6, 9), (6, 10)]) :=
  mkEdgeListGraph_adj

/-- Faulty TikZ drawing of $P_{11,16}$ in Figure 1 (`graphl23.tex`), which only has 10
vertices. -/
@[expose] public def R11Fig16 : SimpleGraph (Fin 10) :=
  mkEdgeListGraph 10
    [(0, 1), (0, 2), (1, 2), (1, 6), (3, 6), (3, 7), (3, 9), (4, 5),
     (4, 6), (4, 8), (5, 6), (5, 8), (6, 7), (6, 8), (6, 9), (7, 9)]

public theorem R11Fig16_def :
    R11Fig16 = mkEdgeListGraph 10
      [(0, 1), (0, 2), (1, 2), (1, 6), (3, 6), (3, 7), (3, 9), (4, 5),
       (4, 6), (4, 8), (5, 6), (5, 8), (6, 7), (6, 8), (6, 9), (7, 9)] := rfl

@[simp, grind =]
public theorem R11Fig16_adj {i j : Fin 10} :
    R11Fig16.Adj i j ↔ i ≠ j ∧
      ((i.val, j.val) ∈
        [(0, 1), (0, 2), (1, 2), (1, 6), (3, 6), (3, 7), (3, 9), (4, 5),
         (4, 6), (4, 8), (5, 6), (5, 8), (6, 7), (6, 8), (6, 9), (7, 9)] ∨
       (j.val, i.val) ∈
        [(0, 1), (0, 2), (1, 2), (1, 6), (3, 6), (3, 7), (3, 9), (4, 5),
         (4, 6), (4, 8), (5, 6), (5, 8), (6, 7), (6, 8), (6, 9), (7, 9)]) :=
  mkEdgeListGraph_adj

/-- Cross-edges of the panel labeled $R_{4n-4,25}$ in Figure 16 (`graph88.tex`). -/
@[expose] public def crossEdgesFig16_25 : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 1)), ((0, 1), (2, 0)), ((0, 2), (3, 0)), ((1, 2), (2, 1))]

public theorem crossEdgesFig16_25_def :
    crossEdgesFig16_25 =
      [((0, 0), (1, 1)), ((0, 1), (2, 0)), ((0, 2), (3, 0)), ((1, 2), (2, 1))] := rfl

/-- Cross-edges of the panel labeled $R_{4n-4,29}$ in Figure 16 (`graph89.tex`). -/
@[expose] public def crossEdgesFig16_29 : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 1)), ((0, 1), (2, 0)), ((0, 2), (3, 1)), ((1, 2), (2, 1))]

public theorem crossEdgesFig16_29_def :
    crossEdgesFig16_29 =
      [((0, 0), (1, 1)), ((0, 1), (2, 0)), ((0, 2), (3, 1)), ((1, 2), (2, 1))] := rfl

/-- Panel labeled $R_{4n-4,25}$ in Figure 16 (`graph88.tex`). -/
@[expose] public def R4n4Fig16_25 (n : ℕ) : SimpleGraph (Fin 4 × Fin (n - 1)) :=
  mkFourBlockGraph (n - 1) crossEdgesFig16_25

public theorem R4n4Fig16_25_def (n : ℕ) :
    R4n4Fig16_25 n = mkFourBlockGraph (n - 1) crossEdgesFig16_25 := rfl

@[simp, grind =]
public theorem R4n4Fig16_25_adj {n : ℕ} {u v : Fin 4 × Fin (n - 1)} :
    (R4n4Fig16_25 n).Adj u v ↔
      (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.1 ≠ v.1 ∧
        (((u.1.val, u.2.val), (v.1.val, v.2.val)) ∈ crossEdgesFig16_25 ∨
          ((v.1.val, v.2.val), (u.1.val, u.2.val)) ∈ crossEdgesFig16_25)) :=
  mkFourBlockGraph_adj

/-- Panel labeled $R_{4n-4,29}$ in Figure 16 (`graph89.tex`). -/
@[expose] public def R4n4Fig16_29 (n : ℕ) : SimpleGraph (Fin 4 × Fin (n - 1)) :=
  mkFourBlockGraph (n - 1) crossEdgesFig16_29

public theorem R4n4Fig16_29_def (n : ℕ) :
    R4n4Fig16_29 n = mkFourBlockGraph (n - 1) crossEdgesFig16_29 := rfl

@[simp, grind =]
public theorem R4n4Fig16_29_adj {n : ℕ} {u v : Fin 4 × Fin (n - 1)} :
    (R4n4Fig16_29 n).Adj u v ↔
      (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.1 ≠ v.1 ∧
        (((u.1.val, u.2.val), (v.1.val, v.2.val)) ∈ crossEdgesFig16_29 ∨
          ((v.1.val, v.2.val), (u.1.val, u.2.val)) ∈ crossEdgesFig16_29)) :=
  mkFourBlockGraph_adj

end R4n4Family

/-! ### 4. Canonical Ramsey & Cycle Adapters -/

section Adapters

/-- Two-color Ramsey avoidance characterization: a graph `H` avoids `(cycleGraph m, K_k)` under
some `Fin 2`-edge-labeling if and only if some spanning subgraph `G` of `H` avoids `cycleGraph m`
while `Gᶜ ⊓ H` avoids `K_k`. On `⊤` this specializes to `(cycleGraph m).Free G ∧ G.IndepSetFree k`.
-/
public theorem not_isEdgeRamsey₂_top_iff_exists {n m k : ℕ} :
    ¬ (⊤ : SimpleGraph (Fin n)).IsEdgeRamsey₂ (cycleGraph m) (⊤ : SimpleGraph (Fin k)) ↔
      ∃ G : SimpleGraph (Fin n), (cycleGraph m).Free G ∧ G.IndepSetFree k := by
  classical
  rw [isEdgeRamsey₂_iff]
  push Not
  constructor
  · rintro ⟨C, hC0, hC1⟩
    refine ⟨C.labelGraph 0, hC0, fun S hS ↦ ?_⟩
    rw [TopEdgeLabeling.labelGraph_one_eq_compl] at hC1
    have hclq : (C.labelGraph 0)ᶜ.IsNClique k S :=
      (C.labelGraph 0).isNClique_compl.mpr hS
    rcases (not_cliqueFree_iff_top_isContained k).mp hclq.not_cliqueFree with ⟨f⟩
    exact hC1.false f
  · rintro ⟨G, hcyc, hind⟩
    let c : TopEdgeLabeling (Fin n) (Fin 2) :=
      EdgeLabeling.mk (fun u v _ ↦ if G.Adj u v then 0 else 1)
        (fun u v _ ↦ by simp only [adj_comm])
    refine ⟨c, ?_, ?_⟩
    · have hc0 : c.labelGraph 0 = G := by
        ext u v
        rw [EdgeLabeling.labelGraph_adj]
        constructor
        · rintro ⟨_, h⟩
          change c.get u v _ = 0 at h
          rw [EdgeLabeling.get_mk] at h
          split_ifs at h with hadj
          · exact hadj
          · exact absurd h one_ne_zero
        · intro huv
          refine ⟨G.ne_of_adj huv, ?_⟩
          change c.get u v _ = 0
          rw [EdgeLabeling.get_mk]
          simp [huv]
      rwa [hc0]
    · have hc1 : c.labelGraph 1 = Gᶜ := by
        rw [TopEdgeLabeling.labelGraph_one_eq_compl]
        congr 1
        ext u v
        rw [EdgeLabeling.labelGraph_adj]
        constructor
        · rintro ⟨_, h⟩
          change c.get u v _ = 0 at h
          rw [EdgeLabeling.get_mk] at h
          split_ifs at h with hadj
          · exact hadj
          · exact absurd h one_ne_zero
        · intro huv
          refine ⟨G.ne_of_adj huv, ?_⟩
          change c.get u v _ = 0
          rw [EdgeLabeling.get_mk]
          simp [huv]
      rw [hc1]
      have hfree : (⊤ : SimpleGraph (Fin k)).Free Gᶜ := by
        simpa only [completeGraph_eq_top] using
          cliqueFree_iff_free_top_fin.mp ((cliqueFree_compl G).mpr hind)
      exact ⟨fun f ↦ hfree ⟨f⟩⟩

/-- Lower bound for `edgeRamseyNumber₂ (cycleGraph m) K_k` from a `C_m`-free, `I_k`-free graph on
finite vertex type `V`. -/
public theorem lt_edgeRamseyNumber₂_of_cycleGraph_free_indepSetFree {V : Type*} [Finite V]
    {G : SimpleGraph V} {m k : ℕ}
    (hcyc : (cycleGraph m).Free G) (hind : G.IndepSetFree k) :
    Nat.card V < edgeRamseyNumber₂ (cycleGraph m) (⊤ : SimpleGraph (Fin k)) := by
  have := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  have hiso : G ≃g G' := Iso.map e G
  have hcyc' : (cycleGraph m).Free G' := fun hc ↦ hcyc (hc.trans hiso.symm.isContained)
  have hind' : G'.IndepSetFree k := by
    intro S hS
    refine hind (S.map e.symm.toEmbedding) ⟨?_, by simp [hS.card_eq]⟩
    intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
    have hne : x' ≠ y' := fun h ↦ hxy (congrArg e.symm h)
    intro hadj
    exact hS.isIndepSet hx' hy' hne ((map_adj e.toEmbedding G x' y').mpr
      ⟨e.symm x', e.symm y', hadj, e.apply_symm_apply x', e.apply_symm_apply y'⟩)
  rw [Nat.card_eq_fintype_card, ← not_le, edgeRamseyNumber₂_le_iff]
  exact fun hR ↦ not_isEdgeRamsey₂_top_iff_exists.mpr ⟨G', hcyc', hind'⟩ hR

/-- Every `cycleGraph n` (`3 ≤ n`) has `support = Set.univ`. -/
public theorem support_cycleGraph_eq_univ {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).support = Set.univ := by
  have : NeZero n := ⟨by omega⟩
  ext v
  simp only [Set.mem_univ, iff_true]
  exact (mem_support (cycleGraph n)).mpr ⟨v + 1, TauCeti.cycleGraph_adj_add_one hn v⟩

/-- Predicate asserting that `G` contains `t` pairwise vertex-disjoint cliques of size `m`. -/
public def ContainsDisjointCliques {V : Type*} (G : SimpleGraph V) (t m : ℕ) : Prop :=
  ∃ f : Fin t → Finset V,
    (∀ i, G.IsNClique m (f i)) ∧ (∀ i j, i ≠ j → Disjoint (f i) (f j))

public theorem containsDisjointCliques_def {V : Type*} (G : SimpleGraph V) (t m : ℕ) :
    ContainsDisjointCliques G t m =
      (∃ f : Fin t → Finset V,
        (∀ i, G.IsNClique m (f i)) ∧ (∀ i j, i ≠ j → Disjoint (f i) (f j))) := by rfl

@[simp, grind =]
public theorem containsDisjointCliques_iff {V : Type*} {G : SimpleGraph V} {t m : ℕ} :
    ContainsDisjointCliques G t m ↔
      ∃ f : Fin t → Finset V,
        (∀ i, G.IsNClique m (f i)) ∧ (∀ i j, i ≠ j → Disjoint (f i) (f j)) := by rfl

/-- Graph-isomorphism invariance of `ContainsDisjointCliques`. -/
public theorem containsDisjointCliques_iff_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (t m : ℕ) :
    ContainsDisjointCliques G t m ↔ ContainsDisjointCliques H t m := by
  classical
  constructor
  · rintro ⟨f, hf, hdisj⟩
    refine ⟨fun i ↦ (f i).image e, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · refine ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
      · rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
        rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
        exact e.map_adj_iff.mpr ((hf i).isClique hx' hy' (fun h ↦ hxy (congrArg e h)))
      · rw [Finset.card_image_of_injective _ e.injective, (hf i).card_eq]
    · exact (Finset.disjoint_image e.injective).mpr (hdisj i j hij)
  · rintro ⟨f, hf, hdisj⟩
    refine ⟨fun i ↦ (f i).image e.symm, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · refine ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
      · rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
        rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
        exact e.symm.map_adj_iff.mpr ((hf i).isClique hx' hy' (fun h ↦ hxy (congrArg e.symm h)))
      · rw [Finset.card_image_of_injective _ e.symm.injective, (hf i).card_eq]
    · exact (Finset.disjoint_image e.symm.injective).mpr (hdisj i j hij)

/-- Four pairwise vertex-disjoint `m`-cliques witness `ContainsDisjointCliques G 4 m`. -/
public theorem containsDisjointCliques_four_of_finset_partition {V : Type*} {G : SimpleGraph V}
    {m : ℕ} (A B C D : Finset V) (hA : G.IsNClique m A) (hB : G.IsNClique m B)
    (hC : G.IsNClique m C) (hD : G.IsNClique m D)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    ContainsDisjointCliques G 4 m := by
  refine ⟨![A, B, C, D], fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> assumption
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | assumption | exact (Disjoint.symm ‹_›)

/-- Predicate stating that `G` is an `r(C_n, K_5)`-critical graph (in the red/complement
convention): it has `edgeRamseyNumber₂ (cycleGraph n) (⊤ : SimpleGraph (Fin 5)) - 1` vertices,
avoids `cycleGraph n`, and has no independent set of size 5. -/
public def IsCycleK5Critical {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  Nat.card V = edgeRamseyNumber₂ (cycleGraph n) (⊤ : SimpleGraph (Fin 5)) - 1 ∧
    (cycleGraph n).Free G ∧ G.IndepSetFree 5

public theorem isCycleK5Critical_def {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    IsCycleK5Critical G n =
      (Nat.card V = edgeRamseyNumber₂ (cycleGraph n) (⊤ : SimpleGraph (Fin 5)) - 1 ∧
        (cycleGraph n).Free G ∧ G.IndepSetFree 5) := by rfl

@[simp, grind =]
public theorem isCycleK5Critical_iff {V : Type*} {G : SimpleGraph V} {n : ℕ} :
    IsCycleK5Critical G n ↔
      Nat.card V = edgeRamseyNumber₂ (cycleGraph n) (⊤ : SimpleGraph (Fin 5)) - 1 ∧
        (cycleGraph n).Free G ∧ G.IndepSetFree 5 := by rfl

end Adapters

end Papers.arxiv_1901_04802
