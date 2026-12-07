module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: C. J. Jayawardene, J. N. Senadheera,
K. A. S. N. Fernando, and W. C. W. Navaratna, "On Star-critical (K_{1,n},K_{1,m}+e) Ramsey
numbers", arXiv:1905.11380 (v3), https://arxiv.org/abs/1905.11380.
Original paper copyright (c) 2019 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.ZMod.Basic

/-!
# Standard Circulant, Antipodal-Diagonal Circulant, and Two-Clique Colorings

This module develops the degree-partition identities for two-colorings of complete graphs and the
three families of explicit red/blue graph constructions on `Fin N` used to establish exact lower
bounds for $(K_{1,n}, K_{1,m} + e)$ Ramsey numbers and star-critical Ramsey numbers:

1. **Degree partition and graph-to-labeling bridge**: for any finite simple graph `G` (or two-color
   complete-graph edge labeling `C : TopEdgeLabeling V (Fin 2)`), vertex degrees in the two color
   classes sum to `Fintype.card V - 1` (`N - 1` on `Fin N`), and
   `Papers.arxiv_1905_11380.topEdgeLabelingOfGraph` packages any decidable graph `G` as a
   `Fin 2`-edge-labeling with color-`0` graph `G` and color-`1` graph `Gᶜ`.
2. **Standard regular circulant graphs** (`Papers.arxiv_1905_11380.standardCirculant`): the cyclic
   jump graph on `Fin N` with step sizes `{1, ..., r}`, its canonical graph isomorphism with
   Mathlib's `SimpleGraph.circulantGraph` over `ZMod N`, and exact regularity of degree `2 * r`
   (and complement degree `N - 1 - 2 * r`) whenever `2 * r < N`.
3. **Antipodal-diagonal circulant graphs** (`Papers.arxiv_1905_11380.diagCirculant`): obtained from
   `standardCirculant N r` on even `N` by adjoining `d` antipodal diagonals joining `v_i` to
   `v_{(i + N / 2) mod N}` for `0 ≤ i < d`, together with exact red and blue vertex degrees, the
   exact endpoint count `2 * d`, and non-membership of `⟨N / 2 - 1, _⟩` when `d + 1 ≤ N / 2`.
4. **Two-clique graphs and complete-bipartite complements**
   (`Papers.arxiv_1905_11380.twoCliqueGraph`): disjoint union of two `n`-cliques on `Fin (2 * n)`,
   canonical isomorphisms with `cliqueUnion (fun _ : Fin 2 ↦ n)` and
   `completeBipartiteGraph (Fin n) (Fin n)`, bipartiteness and triangle-freeness of the complement,
   and exact vertex degrees `n - 1` and `n`.

## Main declarations

- `Papers.arxiv_1905_11380.degree_add_degree_compl`,
  `Papers.arxiv_1905_11380.degree_add_degree_compl_fin`,
  `Papers.arxiv_1905_11380.degree_labelGraph_zero_add_one`,
  `Papers.arxiv_1905_11380.degree_labelGraph_zero_add_one_fin`:
  red/blue vertex-degree partition identities on finite types and `Fin N`.
- `Papers.arxiv_1905_11380.topEdgeLabelingOfGraph`,
  `Papers.arxiv_1905_11380.topEdgeLabelingOfGraph_def`,
  `Papers.arxiv_1905_11380.topEdgeLabelingOfGraph_get`,
  `Papers.arxiv_1905_11380.topEdgeLabelingOfGraph_labelGraph_zero`,
  `Papers.arxiv_1905_11380.topEdgeLabelingOfGraph_labelGraph_one`: two-color `TopEdgeLabeling`
  attached to `G` with color `0` equal to `G` and color `1` equal to `Gᶜ`.
- `Papers.arxiv_1905_11380.standardCirculant`, `Papers.arxiv_1905_11380.standardCirculant_def`,
  `Papers.arxiv_1905_11380.instDecidableRelStandardCirculantAdj`,
  `Papers.arxiv_1905_11380.standardCirculant_adj`,
  `Papers.arxiv_1905_11380.standardCirculantIsoCirculantGraph`,
  `Papers.arxiv_1905_11380.degree_standardCirculant`,
  `Papers.arxiv_1905_11380.degree_compl_standardCirculant`,
  `Papers.arxiv_1905_11380.isRegularOfDegree_standardCirculant`,
  `Papers.arxiv_1905_11380.isRegularOfDegree_compl_standardCirculant`: standard regular circulant
  graphs on `Fin N`, `ZMod N` isomorphism, and exact degrees.
- `Papers.arxiv_1905_11380.isDiagEndpoint`, `Papers.arxiv_1905_11380.isDiagEndpoint_def`,
  `Papers.arxiv_1905_11380.instDecidablePredIsDiagEndpoint`,
  `Papers.arxiv_1905_11380.isDiagEndpoint_iff`,
  `Papers.arxiv_1905_11380.isAntipodalDiag`, `Papers.arxiv_1905_11380.isAntipodalDiag_def`,
  `Papers.arxiv_1905_11380.instDecidableRelIsAntipodalDiag`,
  `Papers.arxiv_1905_11380.isAntipodalDiag_iff`,
  `Papers.arxiv_1905_11380.isAntipodalDiag_symm`,
  `Papers.arxiv_1905_11380.not_isAntipodalDiag_self`,
  `Papers.arxiv_1905_11380.diagCirculant`, `Papers.arxiv_1905_11380.diagCirculant_def`,
  `Papers.arxiv_1905_11380.instDecidableRelDiagCirculantAdj`,
  `Papers.arxiv_1905_11380.diagCirculant_adj`,
  `Papers.arxiv_1905_11380.standardCirculant_le_diagCirculant`,
  `Papers.arxiv_1905_11380.isAntipodalDiag_iff_isDiagEndpoint_and_eq`,
  `Papers.arxiv_1905_11380.exists_isAntipodalDiag_iff_isDiagEndpoint`,
  `Papers.arxiv_1905_11380.existsUnique_isAntipodalDiag`,
  `Papers.arxiv_1905_11380.not_standardCirculant_adj_antipodal`,
  `Papers.arxiv_1905_11380.not_standardCirculant_adj_of_isAntipodalDiag`,
  `Papers.arxiv_1905_11380.degree_diagCirculant`,
  `Papers.arxiv_1905_11380.degree_compl_diagCirculant`,
  `Papers.arxiv_1905_11380.card_filter_isDiagEndpoint`,
  `Papers.arxiv_1905_11380.not_isDiagEndpoint_half_sub_one`: antipodal-diagonal circulant graphs,
  unique diagonal partners, exact red/blue degrees, endpoint count, and excluded-vertex lemma.
- `Papers.arxiv_1905_11380.twoCliqueGraph`, `Papers.arxiv_1905_11380.twoCliqueGraph_def`,
  `Papers.arxiv_1905_11380.instDecidableRelTwoCliqueGraphAdj`,
  `Papers.arxiv_1905_11380.twoCliqueGraph_adj`, `Papers.arxiv_1905_11380.compl_twoCliqueGraph_adj`,
  `Papers.arxiv_1905_11380.twoCliqueGraphIsoCliqueUnion`,
  `Papers.arxiv_1905_11380.complTwoCliqueGraphIsoCompleteBipartite`,
  `Papers.arxiv_1905_11380.isBipartiteWith_compl_twoCliqueGraph`,
  `Papers.arxiv_1905_11380.isBipartite_compl_twoCliqueGraph`,
  `Papers.arxiv_1905_11380.cliqueFree_three_compl_twoCliqueGraph`,
  `Papers.arxiv_1905_11380.degree_twoCliqueGraph`,
  `Papers.arxiv_1905_11380.degree_compl_twoCliqueGraph`: two-clique graphs on `Fin (2 * n)`,
  canonical isomorphisms, bipartiteness and triangle-freeness of the complement, and exact degrees.

## Source correspondence

Source file:
`Star_critical_Ramsey_numbers_related_to_stars_vs__K__1,n_+e_.tex`
(`arXiv:1905.11380v3`):

- Section 2 (`line 58`, $n - 1 = d_R(v) + d_B(v)$ for $K_n = H_R \oplus H_B$):
  `Papers.arxiv_1905_11380.degree_add_degree_compl`,
  `Papers.arxiv_1905_11380.degree_add_degree_compl_fin`,
  `Papers.arxiv_1905_11380.degree_labelGraph_zero_add_one`,
  `Papers.arxiv_1905_11380.degree_labelGraph_zero_add_one_fin`,
  `Papers.arxiv_1905_11380.topEdgeLabelingOfGraph`,
  `Papers.arxiv_1905_11380.topEdgeLabelingOfGraph_def`,
  `Papers.arxiv_1905_11380.topEdgeLabelingOfGraph_get`,
  `Papers.arxiv_1905_11380.topEdgeLabelingOfGraph_labelGraph_zero`,
  `Papers.arxiv_1905_11380.topEdgeLabelingOfGraph_labelGraph_one`.
- Section 3, standard regular colorings of $K_N$ (`line 68`) and Lemma 1 Cases 2–3
  (`lines 114, 123`):
  `Papers.arxiv_1905_11380.standardCirculant`, `Papers.arxiv_1905_11380.standardCirculant_def`,
  `Papers.arxiv_1905_11380.instDecidableRelStandardCirculantAdj`,
  `Papers.arxiv_1905_11380.standardCirculant_adj`,
  `Papers.arxiv_1905_11380.standardCirculantIsoCirculantGraph`,
  `Papers.arxiv_1905_11380.degree_standardCirculant`,
  `Papers.arxiv_1905_11380.degree_compl_standardCirculant`,
  `Papers.arxiv_1905_11380.isRegularOfDegree_standardCirculant`,
  `Papers.arxiv_1905_11380.isRegularOfDegree_compl_standardCirculant`.
- Section 3, Lemma 1 Case 1 (`line 94`, Figure 1) and Lemma 2 Case 1 (`lines 183–194`, Figure 4):
  `Papers.arxiv_1905_11380.isDiagEndpoint`, `Papers.arxiv_1905_11380.isDiagEndpoint_def`,
  `Papers.arxiv_1905_11380.instDecidablePredIsDiagEndpoint`,
  `Papers.arxiv_1905_11380.isDiagEndpoint_iff`,
  `Papers.arxiv_1905_11380.isAntipodalDiag`, `Papers.arxiv_1905_11380.isAntipodalDiag_def`,
  `Papers.arxiv_1905_11380.instDecidableRelIsAntipodalDiag`,
  `Papers.arxiv_1905_11380.isAntipodalDiag_iff`,
  `Papers.arxiv_1905_11380.isAntipodalDiag_symm`,
  `Papers.arxiv_1905_11380.not_isAntipodalDiag_self`,
  `Papers.arxiv_1905_11380.diagCirculant`, `Papers.arxiv_1905_11380.diagCirculant_def`,
  `Papers.arxiv_1905_11380.instDecidableRelDiagCirculantAdj`,
  `Papers.arxiv_1905_11380.diagCirculant_adj`,
  `Papers.arxiv_1905_11380.standardCirculant_le_diagCirculant`,
  `Papers.arxiv_1905_11380.isAntipodalDiag_iff_isDiagEndpoint_and_eq`,
  `Papers.arxiv_1905_11380.exists_isAntipodalDiag_iff_isDiagEndpoint`,
  `Papers.arxiv_1905_11380.existsUnique_isAntipodalDiag`,
  `Papers.arxiv_1905_11380.not_standardCirculant_adj_antipodal`,
  `Papers.arxiv_1905_11380.not_standardCirculant_adj_of_isAntipodalDiag`,
  `Papers.arxiv_1905_11380.degree_diagCirculant`,
  `Papers.arxiv_1905_11380.degree_compl_diagCirculant`,
  `Papers.arxiv_1905_11380.card_filter_isDiagEndpoint`,
  `Papers.arxiv_1905_11380.not_isDiagEndpoint_half_sub_one`.
- Section 3, Lemma 1 Case 4 (`lines 132–141`, Figure 2) and Lemma 2 Case 3 (`line 210`, Figure 5):
  `Papers.arxiv_1905_11380.twoCliqueGraph`, `Papers.arxiv_1905_11380.twoCliqueGraph_def`,
  `Papers.arxiv_1905_11380.instDecidableRelTwoCliqueGraphAdj`,
  `Papers.arxiv_1905_11380.twoCliqueGraph_adj`, `Papers.arxiv_1905_11380.compl_twoCliqueGraph_adj`,
  `Papers.arxiv_1905_11380.twoCliqueGraphIsoCliqueUnion`,
  `Papers.arxiv_1905_11380.complTwoCliqueGraphIsoCompleteBipartite`,
  `Papers.arxiv_1905_11380.isBipartiteWith_compl_twoCliqueGraph`,
  `Papers.arxiv_1905_11380.isBipartite_compl_twoCliqueGraph`,
  `Papers.arxiv_1905_11380.cliqueFree_three_compl_twoCliqueGraph`,
  `Papers.arxiv_1905_11380.degree_twoCliqueGraph`,
  `Papers.arxiv_1905_11380.degree_compl_twoCliqueGraph`.
-/

public section

namespace Papers.arxiv_1905_11380

open SimpleGraph

/-! ### 1. Degree Partition in Two-Colorings of Complete Graphs -/

section DegreePartition

/-- On a finite vertex type `V`, the degree of any vertex `v` in `G` plus its degree in the
complement graph `Gᶜ` equals `Fintype.card V - 1`. -/
theorem degree_add_degree_compl {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (v : V) :
    G.degree v + Gᶜ.degree v = Fintype.card V - 1 := by
  have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
  rw [G.degree_compl v]
  omega

/-- On `Fin N`, the degree of any vertex `v` in `G` plus its degree in `Gᶜ` equals `N - 1`. -/
theorem degree_add_degree_compl_fin {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (v : Fin N) :
    G.degree v + Gᶜ.degree v = N - 1 := by
  simpa [Fintype.card_fin] using degree_add_degree_compl G v

/-- In any `Fin 2`-edge-labeling `C` of the complete graph on a finite vertex type `V`, the degrees
of any vertex `v` in the color-`0` and color-`1` monochromatic subgraphs sum to
`Fintype.card V - 1`. -/
theorem degree_labelGraph_zero_add_one {V : Type*} [Fintype V] (C : TopEdgeLabeling V (Fin 2))
    [DecidableRel (C.labelGraph 0).Adj] [DecidableRel (C.labelGraph 1).Adj] (v : V) :
    (C.labelGraph 0).degree v + (C.labelGraph 1).degree v = Fintype.card V - 1 := by
  classical
  rw [← (C.labelGraph 1).ncard_neighborSet v, TopEdgeLabeling.labelGraph_one_eq_compl,
    (C.labelGraph 0)ᶜ.ncard_neighborSet v]
  exact degree_add_degree_compl (C.labelGraph 0) v

/-- In any `Fin 2`-edge-labeling `C` of the complete graph on `Fin N`, the degrees of any vertex
`v` in `C.labelGraph 0` and `C.labelGraph 1` sum to `N - 1`. -/
theorem degree_labelGraph_zero_add_one_fin {N : ℕ} (C : TopEdgeLabeling (Fin N) (Fin 2))
    [DecidableRel (C.labelGraph 0).Adj] [DecidableRel (C.labelGraph 1).Adj] (v : Fin N) :
    (C.labelGraph 0).degree v + (C.labelGraph 1).degree v = N - 1 := by
  simpa [Fintype.card_fin] using degree_labelGraph_zero_add_one C v

/-- The two-color `TopEdgeLabeling` of the complete graph on `V` associated to a decidable simple
graph `G`, assigning label `0` (red) to edges of `G` and label `1` (blue) to edges of `Gᶜ`. -/
@[expose, nolint defsWithUnderscore]
def topEdgeLabelingOfGraph {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    TopEdgeLabeling V (Fin 2) :=
  EdgeLabeling.mk (fun x y _ ↦ if G.Adj x y then 0 else 1) (by simp [G.adj_comm])

/-- Definitional unfolding of `Papers.arxiv_1905_11380.topEdgeLabelingOfGraph`. -/
theorem topEdgeLabelingOfGraph_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    topEdgeLabelingOfGraph G =
      EdgeLabeling.mk (fun x y _ ↦ if G.Adj x y then 0 else 1) (by simp [G.adj_comm]) :=
  rfl

@[simp, grind =]
theorem topEdgeLabelingOfGraph_get {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} (h : x ≠ y) :
    (topEdgeLabelingOfGraph G).get x y h = if G.Adj x y then 0 else 1 :=
  rfl

/-- The color-`0` monochromatic subgraph of `Papers.arxiv_1905_11380.topEdgeLabelingOfGraph G` is
`G`. -/
@[simp, grind =]
theorem topEdgeLabelingOfGraph_labelGraph_zero {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (topEdgeLabelingOfGraph G).labelGraph 0 = G := by
  ext x y
  simpa [imp_false] using G.ne_of_adj

/-- The color-`1` monochromatic subgraph of `Papers.arxiv_1905_11380.topEdgeLabelingOfGraph G` is
`Gᶜ`. -/
@[simp, grind =]
theorem topEdgeLabelingOfGraph_labelGraph_one {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (topEdgeLabelingOfGraph G).labelGraph 1 = Gᶜ := by
  rw [TopEdgeLabeling.labelGraph_one_eq_compl, topEdgeLabelingOfGraph_labelGraph_zero]

end DegreePartition

/-! ### 2. Standard Regular Circulant Graphs on `Fin N` -/

section StandardCirculant

private lemma iso_degree_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) [Fintype (G.neighborSet u)] [Fintype (H.neighborSet (e u))] :
    G.degree u = H.degree (e u) :=
  (e.toEmbedding.degree_eq_of_neighborSet_subset_range (by simp [e.surjective.range_eq])).symm

/-- The standard regular circulant graph on `Fin N` with cyclic jump radius `r`: distinct vertices
`u, v : Fin N` are adjacent if and only if the modular step `(v.val + N - u.val) % N` or
`(u.val + N - v.val) % N` lies in `Set.Icc 1 r`. -/
@[expose, nolint defsWithUnderscore]
def standardCirculant (N r : ℕ) : SimpleGraph (Fin N) where
  Adj u v :=
    u ≠ v ∧ ((v.val + N - u.val) % N ∈ Set.Icc 1 r ∨ (u.val + N - v.val) % N ∈ Set.Icc 1 r)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional unfolding of adjacency in `Papers.arxiv_1905_11380.standardCirculant`. -/
theorem standardCirculant_def (N r : ℕ) :
    (standardCirculant N r).Adj = fun u v ↦
      u ≠ v ∧ ((v.val + N - u.val) % N ∈ Set.Icc 1 r ∨ (u.val + N - v.val) % N ∈ Set.Icc 1 r) :=
  rfl

/-- Decidability of adjacency in `Papers.arxiv_1905_11380.standardCirculant`. -/
@[nolint defsWithUnderscore]
scoped instance instDecidableRelStandardCirculantAdj (N r : ℕ) :
    DecidableRel (standardCirculant N r).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

@[simp, grind =]
theorem standardCirculant_adj {N r : ℕ} {u v : Fin N} :
    (standardCirculant N r).Adj u v ↔
      u ≠ v ∧ ((v.val + N - u.val) % N ∈ Set.Icc 1 r ∨ (u.val + N - v.val) % N ∈ Set.Icc 1 r) :=
  Iff.rfl

private lemma zmod_sub_val_eq_mod {N : ℕ} (u v : Fin N) :
    ((v.val : ZMod N) - (u.val : ZMod N)).val = (v.val + N - u.val) % N := by
  have hle : u.val ≤ v.val + N := by omega
  have hcast : ((v.val + N - u.val : ℕ) : ZMod N) = (v.val : ZMod N) - (u.val : ZMod N) := by
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [← hcast, ZMod.val_natCast]

private lemma mem_image_Icc_iff_val_mem_Icc {N r : ℕ} [NeZero N] {z : ZMod N} (hz : z ≠ 0) :
    z ∈ (fun k : ℕ ↦ (k : ZMod N)) '' Set.Icc 1 r ↔ z.val ∈ Set.Icc 1 r := by
  constructor
  · rintro ⟨k, ⟨_, hkr⟩, rfl⟩
    refine ⟨ZMod.val_pos.mpr hz, ?_⟩
    rw [ZMod.val_natCast]
    exact (Nat.mod_le k N).trans hkr
  · intro hzIcc
    exact ⟨z.val, hzIcc, ZMod.natCast_zmod_val z⟩

/-- Canonical graph isomorphism between `Papers.arxiv_1905_11380.standardCirculant N r` on `Fin N`
and Mathlib's `SimpleGraph.circulantGraph` on `ZMod N` with jump set
`(Nat.cast : ℕ → ZMod N) '' Set.Icc 1 r`. -/
@[nolint defsWithUnderscore]
def standardCirculantIsoCirculantGraph {N : ℕ} [NeZero N] (r : ℕ) :
    standardCirculant N r ≃g circulantGraph ((fun k : ℕ ↦ (k : ZMod N)) '' Set.Icc 1 r) where
  toEquiv :=
    { toFun := fun u ↦ (u.val : ZMod N)
      invFun := fun x ↦ ⟨x.val, ZMod.val_lt x⟩
      left_inv := fun u ↦ Fin.ext (ZMod.val_cast_of_lt u.isLt)
      right_inv := fun x ↦ ZMod.natCast_zmod_val x }
  map_rel_iff' {u v} := by
    have hinj : ∀ a b : Fin N, (a.val : ZMod N) = (b.val : ZMod N) ↔ a = b := fun a b ↦ by
      refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ h ▸ rfl⟩
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_cast_of_lt a.isLt, ZMod.val_cast_of_lt b.isLt] at hv
    simp only [Equiv.coe_fn_mk, circulantGraph_adj, standardCirculant_adj, ne_eq, hinj]
    refine and_congr_right fun hne ↦ ?_
    have hvu0 : (v.val : ZMod N) - (u.val : ZMod N) ≠ 0 :=
      sub_ne_zero.mpr ((hinj v u).not.mpr (Ne.symm hne))
    have huv0 : (u.val : ZMod N) - (v.val : ZMod N) ≠ 0 :=
      sub_ne_zero.mpr ((hinj u v).not.mpr hne)
    rw [mem_image_Icc_iff_val_mem_Icc huv0, mem_image_Icc_iff_val_mem_Icc hvu0,
      zmod_sub_val_eq_mod v u, zmod_sub_val_eq_mod u v, or_comm]

/-- Every vertex of `Papers.arxiv_1905_11380.standardCirculant N r` has degree `2 * r` whenever
`2 * r < N`. -/
theorem degree_standardCirculant {N r : ℕ} (hr : 2 * r < N) (u : Fin N) :
    (standardCirculant N r).degree u = 2 * r := by
  classical
  have : NeZero N := ⟨by omega⟩
  let S : Set (ZMod N) := (fun k : ℕ ↦ (k : ZMod N)) '' Set.Icc 1 r
  rw [iso_degree_eq (standardCirculantIsoCirculantGraph r) u]
  let x : ZMod N := standardCirculantIsoCirculantGraph r u
  have htrans : (circulantGraph S).degree x = (circulantGraph S).degree (0 : ZMod N) := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ ↦ y - x) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ sub_left_inj.mp h)
      (fun z hz ↦ ⟨z + x, ?_, add_sub_cancel_right z x⟩)
    · rw [mem_neighborFinset] at hy ⊢
      simpa using (circulantGraph_adj_translate (s := S) (u := 0) (v := y - x) (d := x)).mp
        (by simpa using hy)
    · rw [mem_neighborFinset] at hz ⊢
      simpa using (circulantGraph_adj_translate (s := S) (u := 0) (v := z) (d := x)).mpr hz
  rw [htrans, ← card_neighborFinset_eq_degree]
  let f : Fin r ⊕ Fin r → ZMod N
    | Sum.inl i => ((i.val + 1 : ℕ) : ZMod N)
    | Sum.inr i => -((i.val + 1 : ℕ) : ZMod N)
  have hf : Function.Injective f := by
    have hval_pos : ∀ i : Fin r, (((i.val + 1 : ℕ) : ZMod N)).val = i.val + 1 := fun i ↦
      ZMod.val_cast_of_lt (by omega)
    have hval_neg : ∀ i : Fin r, (-((i.val + 1 : ℕ) : ZMod N)).val = N - (i.val + 1) := fun i ↦ by
      have hnz : ((i.val + 1 : ℕ) : ZMod N) ≠ 0 := by
        rw [← ZMod.val_ne_zero, hval_pos i]; omega
      rw [ZMod.neg_val, ite_eq_right hnz, hval_pos i]
    rintro (i | i) (j | j) h <;> dsimp only [f] at h
    · have hv := congrArg ZMod.val h
      rw [hval_pos i, hval_pos j] at hv
      exact congrArg Sum.inl (Fin.ext (by omega))
    · have hv := congrArg ZMod.val h
      rw [hval_pos i, hval_neg j] at hv
      omega
    · have hv := congrArg ZMod.val h
      rw [hval_neg i, hval_pos j] at hv
      omega
    · have hv := congrArg ZMod.val (neg_inj.mp h)
      rw [hval_pos i, hval_pos j] at hv
      exact congrArg Sum.inr (Fin.ext (by omega))
  let emb : Fin r ⊕ Fin r ↪ ZMod N := ⟨f, hf⟩
  have hnb : (circulantGraph S).neighborFinset (0 : ZMod N) = Finset.univ.map emb := by
    ext z
    simp only [mem_neighborFinset, circulantGraph_adj, zero_sub, sub_zero, Finset.mem_map,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hzS | hzS⟩
      · have hmem : (-z).val ∈ Set.Icc 1 r :=
          (mem_image_Icc_iff_val_mem_Icc (neg_ne_zero.mpr (Ne.symm hne))).mp hzS
        rcases hmem with ⟨h1, hle⟩
        refine ⟨Sum.inr ⟨(-z).val - 1, by omega⟩, ?_⟩
        change -(((-z).val - 1 + 1 : ℕ) : ZMod N) = z
        rw [Nat.sub_add_cancel h1, ZMod.natCast_zmod_val, neg_neg]
      · have hmem : z.val ∈ Set.Icc 1 r :=
          (mem_image_Icc_iff_val_mem_Icc (Ne.symm hne)).mp hzS
        rcases hmem with ⟨h1, hle⟩
        refine ⟨Sum.inl ⟨z.val - 1, by omega⟩, ?_⟩
        change ((z.val - 1 + 1 : ℕ) : ZMod N) = z
        rw [Nat.sub_add_cancel h1, ZMod.natCast_zmod_val]
    · rintro ⟨i | i, rfl⟩
      · change 0 ≠ ((i.val + 1 : ℕ) : ZMod N) ∧ _
        have hval : (((i.val + 1 : ℕ) : ZMod N)).val = i.val + 1 :=
          ZMod.val_cast_of_lt (by omega)
        have hnz : ((i.val + 1 : ℕ) : ZMod N) ≠ 0 := by rw [← ZMod.val_ne_zero, hval]; omega
        exact ⟨hnz.symm, Or.inr ⟨i.val + 1, ⟨by omega, by omega⟩, rfl⟩⟩
      · change 0 ≠ -((i.val + 1 : ℕ) : ZMod N) ∧
          (- -((i.val + 1 : ℕ) : ZMod N) ∈ S ∨ -((i.val + 1 : ℕ) : ZMod N) ∈ S)
        have hval : (((i.val + 1 : ℕ) : ZMod N)).val = i.val + 1 :=
          ZMod.val_cast_of_lt (by omega)
        have hnz : -((i.val + 1 : ℕ) : ZMod N) ≠ 0 := by
          rw [neg_ne_zero, ← ZMod.val_ne_zero, hval]; omega
        exact ⟨hnz.symm, Or.inl (by rw [neg_neg]; exact ⟨i.val + 1, ⟨by omega, by omega⟩, rfl⟩)⟩
  rw [hnb, Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  omega

/-- Every vertex of `(Papers.arxiv_1905_11380.standardCirculant N r)ᶜ` has degree `N - 1 - 2 * r`
whenever `2 * r < N`. -/
theorem degree_compl_standardCirculant {N r : ℕ} (hr : 2 * r < N) (u : Fin N) :
    (standardCirculant N r)ᶜ.degree u = N - 1 - 2 * r := by
  have h := degree_add_degree_compl_fin (standardCirculant N r) u
  rw [degree_standardCirculant hr u] at h
  omega

/-- Whenever `2 * r < N`, `Papers.arxiv_1905_11380.standardCirculant N r` is regular of degree
`2 * r`. -/
theorem isRegularOfDegree_standardCirculant {N r : ℕ} (hr : 2 * r < N) :
    (standardCirculant N r).IsRegularOfDegree (2 * r) :=
  degree_standardCirculant hr

/-- Whenever `2 * r < N`, `(Papers.arxiv_1905_11380.standardCirculant N r)ᶜ` is regular of degree
`N - 1 - 2 * r`. -/
theorem isRegularOfDegree_compl_standardCirculant {N r : ℕ} (hr : 2 * r < N) :
    (standardCirculant N r)ᶜ.IsRegularOfDegree (N - 1 - 2 * r) :=
  degree_compl_standardCirculant hr

end StandardCirculant

/-! ### 3. Antipodal-Diagonal Circulant Graphs on `Fin N` -/

section DiagCirculant

/-- Membership predicate for endpoints of the first `d` antipodal diagonals on `Fin N`, consisting
of indices `u` with `u.val < d` or `N / 2 ≤ u.val < N / 2 + d`. -/
@[expose, nolint defsWithUnderscore]
def isDiagEndpoint (N d : ℕ) (u : Fin N) : Prop :=
  u.val < d ∨ (N / 2 ≤ u.val ∧ u.val < N / 2 + d)

/-- Definitional unfolding of `Papers.arxiv_1905_11380.isDiagEndpoint`. -/
theorem isDiagEndpoint_def (N d : ℕ) (u : Fin N) :
    isDiagEndpoint N d u = (u.val < d ∨ (N / 2 ≤ u.val ∧ u.val < N / 2 + d)) :=
  rfl

/-- Decidability of `Papers.arxiv_1905_11380.isDiagEndpoint`. -/
@[nolint defsWithUnderscore]
scoped instance instDecidablePredIsDiagEndpoint (N d : ℕ) : DecidablePred (isDiagEndpoint N d) :=
  fun u ↦ inferInstanceAs (Decidable (u.val < d ∨ (N / 2 ≤ u.val ∧ u.val < N / 2 + d)))

@[simp, grind =]
theorem isDiagEndpoint_iff {N d : ℕ} {u : Fin N} :
    isDiagEndpoint N d u ↔ u.val < d ∨ (N / 2 ≤ u.val ∧ u.val < N / 2 + d) :=
  Iff.rfl

/-- Antipodal-diagonal edge predicate on `Fin N`: distinct vertices `u, v : Fin N` are joined by one
of the first `d` antipodal diagonals when one endpoint has index `< d` and the other is shifted by
`N / 2` modulo `N`. -/
@[expose, nolint defsWithUnderscore]
def isAntipodalDiag (N d : ℕ) (u v : Fin N) : Prop :=
  u ≠ v ∧
    ((u.val < d ∧ v.val = (u.val + N / 2) % N) ∨ (v.val < d ∧ u.val = (v.val + N / 2) % N))

/-- Definitional unfolding of `Papers.arxiv_1905_11380.isAntipodalDiag`. -/
theorem isAntipodalDiag_def (N d : ℕ) (u v : Fin N) :
    isAntipodalDiag N d u v =
      (u ≠ v ∧
        ((u.val < d ∧ v.val = (u.val + N / 2) % N) ∨ (v.val < d ∧ u.val = (v.val + N / 2) % N))) :=
  rfl

/-- Decidability of `Papers.arxiv_1905_11380.isAntipodalDiag`. -/
@[nolint defsWithUnderscore]
scoped instance instDecidableRelIsAntipodalDiag (N d : ℕ) : DecidableRel (isAntipodalDiag N d) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

@[simp, grind =]
theorem isAntipodalDiag_iff {N d : ℕ} {u v : Fin N} :
    isAntipodalDiag N d u v ↔
      u ≠ v ∧
        ((u.val < d ∧ v.val = (u.val + N / 2) % N) ∨ (v.val < d ∧ u.val = (v.val + N / 2) % N)) :=
  Iff.rfl

/-- Symmetry of `Papers.arxiv_1905_11380.isAntipodalDiag`. -/
theorem isAntipodalDiag_symm {N d : ℕ} {u v : Fin N} (h : isAntipodalDiag N d u v) :
    isAntipodalDiag N d v u :=
  ⟨h.1.symm, h.2.symm⟩

/-- Irreflexivity of `Papers.arxiv_1905_11380.isAntipodalDiag`. -/
theorem not_isAntipodalDiag_self {N d : ℕ} (u : Fin N) : ¬ isAntipodalDiag N d u u :=
  fun h ↦ h.1 rfl

/-- The circulant graph `Papers.arxiv_1905_11380.standardCirculant N r` augmented with the first `d`
antipodal diagonals `Papers.arxiv_1905_11380.isAntipodalDiag N d`. -/
@[expose, nolint defsWithUnderscore]
def diagCirculant (N r d : ℕ) : SimpleGraph (Fin N) where
  Adj u v := (standardCirculant N r).Adj u v ∨ isAntipodalDiag N d u v
  symm.symm _ _ h := h.imp Adj.symm isAntipodalDiag_symm
  loopless.irrefl u h := h.elim ((standardCirculant N r).loopless.irrefl u)
    (not_isAntipodalDiag_self u)

/-- Definitional unfolding of adjacency in `Papers.arxiv_1905_11380.diagCirculant`. -/
theorem diagCirculant_def (N r d : ℕ) :
    (diagCirculant N r d).Adj =
      fun u v ↦ (standardCirculant N r).Adj u v ∨ isAntipodalDiag N d u v :=
  rfl

/-- Decidability of adjacency in `Papers.arxiv_1905_11380.diagCirculant`. -/
@[nolint defsWithUnderscore]
scoped instance instDecidableRelDiagCirculantAdj (N r d : ℕ) :
    DecidableRel (diagCirculant N r d).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

@[simp, grind =]
theorem diagCirculant_adj {N r d : ℕ} {u v : Fin N} :
    (diagCirculant N r d).Adj u v ↔
      (standardCirculant N r).Adj u v ∨ isAntipodalDiag N d u v :=
  Iff.rfl

/-- `Papers.arxiv_1905_11380.standardCirculant N r` is a spanning subgraph of
`Papers.arxiv_1905_11380.diagCirculant N r d`. -/
theorem standardCirculant_le_diagCirculant (N r d : ℕ) :
    standardCirculant N r ≤ diagCirculant N r d :=
  fun _ _ h ↦ Or.inl h

private lemma add_half_mod_eq_ite {N : ℕ} (hEven : Even N) (u : Fin N) :
    (u.val + N / 2) % N = if u.val < N / 2 then u.val + N / 2 else u.val - N / 2 := by
  obtain ⟨k, rfl⟩ := hEven
  have hk : (k + k) / 2 = k := by omega
  rw [hk]
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · have hEq : u.val + k = u.val - k + (k + k) := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- On `Fin N` with `Even N`, `isAntipodalDiag N d u v` holds if and only if `isDiagEndpoint N d u`
holds and `v` is the unique antipodal partner `⟨(u.val + N / 2) % N, _⟩`. -/
theorem isAntipodalDiag_iff_isDiagEndpoint_and_eq {N d : ℕ} (hEven : Even N) (u v : Fin N) :
    isAntipodalDiag N d u v ↔
      isDiagEndpoint N d u ∧ v = ⟨(u.val + N / 2) % N, Nat.mod_lt _ (Fin.pos u)⟩ := by
  have hu_mod := add_half_mod_eq_ite hEven u
  have hv_mod := add_half_mod_eq_ite hEven v
  obtain ⟨k, rfl⟩ := hEven
  have hk : (k + k) / 2 = k := by omega
  rw [isAntipodalDiag_iff, isDiagEndpoint_iff, Fin.ne_iff_vne, Fin.ext_iff]
  dsimp only
  rw [hu_mod, hv_mod, hk]
  split_ifs with hu hv hv <;> omega

/-- On `Fin N` with `Even N`, a vertex `u` is incident to an antipodal diagonal in
`Papers.arxiv_1905_11380.isAntipodalDiag N d` if and only if
`Papers.arxiv_1905_11380.isDiagEndpoint N d u` holds. -/
theorem exists_isAntipodalDiag_iff_isDiagEndpoint {N d : ℕ} (hEven : Even N) (u : Fin N) :
    (∃ v : Fin N, isAntipodalDiag N d u v) ↔ isDiagEndpoint N d u := by
  simp_rw [isAntipodalDiag_iff_isDiagEndpoint_and_eq hEven]
  simp

/-- On `Fin N` with `Even N`, every vertex `u` satisfying
`Papers.arxiv_1905_11380.isDiagEndpoint N d u` has a unique antipodal-diagonal neighbor in
`Papers.arxiv_1905_11380.isAntipodalDiag N d`. -/
theorem existsUnique_isAntipodalDiag {N d : ℕ} (hEven : Even N) {u : Fin N}
    (hu : isDiagEndpoint N d u) :
    ∃! v : Fin N, isAntipodalDiag N d u v := by
  simp_rw [isAntipodalDiag_iff_isDiagEndpoint_and_eq hEven]
  simp only [hu, true_and, existsUnique_eq]

/-- When `Even N` and `2 * r < N`, no vertex `u : Fin N` is adjacent to its antipodal vertex
`⟨(u.val + N / 2) % N, _⟩` in `Papers.arxiv_1905_11380.standardCirculant N r`. -/
theorem not_standardCirculant_adj_antipodal {N r : ℕ} (hEven : Even N) (hr : 2 * r < N)
    (u : Fin N) :
    ¬ (standardCirculant N r).Adj u ⟨(u.val + N / 2) % N, Nat.mod_lt _ (Fin.pos u)⟩ := by
  have hu_mod := add_half_mod_eq_ite hEven u
  obtain ⟨k, rfl⟩ := hEven
  have hk : (k + k) / 2 = k := by omega
  rw [standardCirculant_adj, Fin.ne_iff_vne, Set.mem_Icc, Set.mem_Icc]
  dsimp only
  rw [hu_mod, hk]
  split_ifs with h
  · have h1 : (u.val + k + (k + k) - u.val) % (k + k) = k := by
      have hEq : u.val + k + (k + k) - u.val = k + (k + k) := by omega
      rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (u.val + (k + k) - (u.val + k)) % (k + k) = k := by
      have hEq : u.val + (k + k) - (u.val + k) = k := by omega
      rw [hEq, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    omega
  · have h1 : (u.val - k + (k + k) - u.val) % (k + k) = k := by
      have hEq : u.val - k + (k + k) - u.val = k := by omega
      rw [hEq, Nat.mod_eq_of_lt (by omega)]
    have h2 : (u.val + (k + k) - (u.val - k)) % (k + k) = k := by
      have hEq : u.val + (k + k) - (u.val - k) = k + (k + k) := by omega
      rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    omega

/-- When `Even N` and `2 * r < N`, any antipodal diagonal `isAntipodalDiag N d u v` is disjoint
from the edges of `Papers.arxiv_1905_11380.standardCirculant N r`. -/
theorem not_standardCirculant_adj_of_isAntipodalDiag {N r d : ℕ} (hEven : Even N) (hr : 2 * r < N)
    {u v : Fin N} (h : isAntipodalDiag N d u v) :
    ¬ (standardCirculant N r).Adj u v := by
  obtain ⟨_, rfl⟩ := (isAntipodalDiag_iff_isDiagEndpoint_and_eq hEven u v).mp h
  exact not_standardCirculant_adj_antipodal hEven hr u

/-- Exact degree of any vertex `u` in `Papers.arxiv_1905_11380.diagCirculant N r d` when `Even N`
and `2 * r < N`: `2 * r + 1` if `isDiagEndpoint N d u` holds, and `2 * r` otherwise. -/
theorem degree_diagCirculant {N r d : ℕ} (hEven : Even N) (hr : 2 * r < N) (u : Fin N) :
    (diagCirculant N r d).degree u = if isDiagEndpoint N d u then 2 * r + 1 else 2 * r := by
  let w : Fin N := ⟨(u.val + N / 2) % N, Nat.mod_lt _ (Fin.pos u)⟩
  by_cases hu : isDiagEndpoint N d u
  · rw [ite_eq_left hu, ← card_neighborFinset_eq_degree]
    have hnb : (diagCirculant N r d).neighborFinset u =
        insert w ((standardCirculant N r).neighborFinset u) := by
      ext v
      simp_rw [mem_neighborFinset, diagCirculant_adj,
        isAntipodalDiag_iff_isDiagEndpoint_and_eq hEven u v]
      simp only [Finset.mem_insert, mem_neighborFinset, hu, true_and, or_comm, w]
    have hw : w ∉ (standardCirculant N r).neighborFinset u := by
      rw [mem_neighborFinset]
      exact not_standardCirculant_adj_antipodal hEven hr u
    rw [hnb, Finset.card_insert_of_notMem hw, card_neighborFinset_eq_degree,
      degree_standardCirculant hr u]
  · rw [ite_eq_right hu, ← card_neighborFinset_eq_degree]
    have hnb : (diagCirculant N r d).neighborFinset u =
        (standardCirculant N r).neighborFinset u := by
      ext v
      simp_rw [mem_neighborFinset, diagCirculant_adj,
        isAntipodalDiag_iff_isDiagEndpoint_and_eq hEven u v]
      simp only [hu, false_and, or_false]
    rw [hnb, card_neighborFinset_eq_degree, degree_standardCirculant hr u]

/-- Exact degree of any vertex `u` in `(Papers.arxiv_1905_11380.diagCirculant N r d)ᶜ` when
`Even N` and `2 * r < N`: `N - 2 - 2 * r` if `isDiagEndpoint N d u` holds, and `N - 1 - 2 * r`
otherwise. -/
theorem degree_compl_diagCirculant {N r d : ℕ} (hEven : Even N) (hr : 2 * r < N) (u : Fin N) :
    (diagCirculant N r d)ᶜ.degree u =
      if isDiagEndpoint N d u then N - 2 - 2 * r else N - 1 - 2 * r := by
  have hsum := degree_add_degree_compl_fin (diagCirculant N r d) u
  rw [degree_diagCirculant hEven hr u] at hsum
  obtain ⟨k, rfl⟩ := hEven
  split_ifs at hsum ⊢ <;> omega

/-- Whenever `d ≤ N / 2`, the number of vertices on `Fin N` satisfying
`Papers.arxiv_1905_11380.isDiagEndpoint N d` is `2 * d`. -/
theorem card_filter_isDiagEndpoint {N d : ℕ} (hd : d ≤ N / 2) :
    (Finset.univ.filter (isDiagEndpoint N d)).card = 2 * d := by
  let f : Fin d ⊕ Fin d → Fin N
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr i => ⟨N / 2 + i.val, by omega⟩
  have hf : Function.Injective f := by
    rintro (i | i) (j | j) h <;> dsimp only [f] at h <;> rw [Fin.ext_iff] at h <;> dsimp only at h
    · exact congrArg Sum.inl (Fin.ext h)
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  let emb : Fin d ⊕ Fin d ↪ Fin N := ⟨f, hf⟩
  have hfilter : Finset.univ.filter (isDiagEndpoint N d) = Finset.univ.map emb := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isDiagEndpoint_iff, Finset.mem_map]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact ⟨Sum.inl ⟨u.val, h⟩, Fin.ext rfl⟩
      · refine ⟨Sum.inr ⟨u.val - N / 2, by omega⟩, Fin.ext ?_⟩
        change N / 2 + (u.val - N / 2) = u.val
        omega
    · rintro ⟨i | i, rfl⟩
      · exact Or.inl i.isLt
      · exact Or.inr ⟨by change N / 2 ≤ N / 2 + i.val; omega,
          by change N / 2 + i.val < N / 2 + d; omega⟩
  rw [hfilter, Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  omega

/-- Whenever `d + 1 ≤ N / 2`, the vertex `⟨N / 2 - 1, _⟩` is not a diagonal endpoint under
`Papers.arxiv_1905_11380.isDiagEndpoint N d`. -/
theorem not_isDiagEndpoint_half_sub_one {N d : ℕ} (hd : d + 1 ≤ N / 2) :
    ¬ isDiagEndpoint N d ⟨N / 2 - 1, by omega⟩ := by
  rw [isDiagEndpoint_iff]
  dsimp only
  omega

end DiagCirculant

/-! ### 4. Two-Clique Graphs and Complete-Bipartite Complements on `Fin (2 * n)` -/

section TwoCliqueGraph

/-- The disjoint union of two cliques of order `n` on `Fin (2 * n)`, consisting of `{0, ..., n - 1}`
and `{n, ..., 2 * n - 1}`. -/
@[expose, nolint defsWithUnderscore]
def twoCliqueGraph (n : ℕ) : SimpleGraph (Fin (2 * n)) where
  Adj u v := u ≠ v ∧ ((u.val < n ∧ v.val < n) ∨ (n ≤ u.val ∧ n ≤ v.val))
  symm.symm _ _ h := ⟨h.1.symm, h.2.imp (fun h' ↦ ⟨h'.2, h'.1⟩) (fun h' ↦ ⟨h'.2, h'.1⟩)⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional unfolding of adjacency in `Papers.arxiv_1905_11380.twoCliqueGraph`. -/
theorem twoCliqueGraph_def (n : ℕ) :
    (twoCliqueGraph n).Adj =
      fun u v ↦ u ≠ v ∧ ((u.val < n ∧ v.val < n) ∨ (n ≤ u.val ∧ n ≤ v.val)) :=
  rfl

/-- Decidability of adjacency in `Papers.arxiv_1905_11380.twoCliqueGraph`. -/
@[nolint defsWithUnderscore]
scoped instance instDecidableRelTwoCliqueGraphAdj (n : ℕ) : DecidableRel (twoCliqueGraph n).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

@[simp, grind =]
theorem twoCliqueGraph_adj {n : ℕ} {u v : Fin (2 * n)} :
    (twoCliqueGraph n).Adj u v ↔ u ≠ v ∧ ((u.val < n ∧ v.val < n) ∨ (n ≤ u.val ∧ n ≤ v.val)) :=
  Iff.rfl

/-- Two vertices in `(Papers.arxiv_1905_11380.twoCliqueGraph n)ᶜ` are adjacent if and only if one
lies in `{0, ..., n - 1}` and the other lies in `{n, ..., 2 * n - 1}`. -/
@[grind =]
theorem compl_twoCliqueGraph_adj {n : ℕ} {u v : Fin (2 * n)} :
    (twoCliqueGraph n)ᶜ.Adj u v ↔ (u.val < n ∧ n ≤ v.val) ∨ (n ≤ u.val ∧ v.val < n) := by
  rw [compl_adj, twoCliqueGraph_adj, Fin.ne_iff_vne]
  omega

/-- Canonical graph isomorphism identifying `Papers.arxiv_1905_11380.twoCliqueGraph n` with
`SimpleGraph.cliqueUnion (fun _ : Fin 2 ↦ n)`. -/
@[nolint defsWithUnderscore]
def twoCliqueGraphIsoCliqueUnion (n : ℕ) :
    twoCliqueGraph n ≃g cliqueUnion (fun _ : Fin 2 ↦ n) where
  toEquiv :=
    { toFun := fun u ↦ if h : u.val < n then ⟨0, ⟨u.val, h⟩⟩ else ⟨1, ⟨u.val - n, by omega⟩⟩
      invFun := fun ⟨i, x⟩ ↦ if i = 0 then ⟨x.val, by omega⟩ else ⟨n + x.val, by omega⟩
      left_inv := fun u ↦ by
        by_cases h : u.val < n
        · simp [h]
        · simp only [h, ↓reduceDIte, one_ne_zero, ↓reduceIte]
          exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨i, x⟩ ↦ by
        fin_cases i
        · simp [x.isLt]
        · have hnot : ¬ (n + x.val < n) := by omega
          simp [hnot] }
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, cliqueUnion_adj, twoCliqueGraph_adj]
    split_ifs with hu hv hv
    · simp [Fin.ext_iff, hu, hv]
    · simp [show ¬(n ≤ u.val) by omega, hv]
    · simp [hu, show ¬(n ≤ v.val) by omega]
    · have hu' : n ≤ u.val := by omega
      have hv' : n ≤ v.val := by omega
      simp only [ne_eq, Sigma.mk.inj_iff, Fin.ext_iff, heq_eq_eq, true_and, hu, hv, hu', hv',
        and_self, or_true, and_true]
      omega

/-- Canonical graph isomorphism identifying `(Papers.arxiv_1905_11380.twoCliqueGraph n)ᶜ` with
`completeBipartiteGraph (Fin n) (Fin n)`. -/
@[nolint defsWithUnderscore]
def complTwoCliqueGraphIsoCompleteBipartite (n : ℕ) :
    (twoCliqueGraph n)ᶜ ≃g completeBipartiteGraph (Fin n) (Fin n) where
  toEquiv :=
    { toFun := fun u ↦ if h : u.val < n then Sum.inl ⟨u.val, h⟩ else Sum.inr ⟨u.val - n, by omega⟩
      invFun := Sum.elim (fun x ↦ ⟨x.val, by omega⟩) (fun x ↦ ⟨n + x.val, by omega⟩)
      left_inv := fun u ↦ by
        dsimp only
        split_ifs with h
        · simp
        · exact Fin.ext (by dsimp; omega)
      right_inv := fun x ↦ by
        rcases x with x | x
        · simp [x.isLt]
        · have hnot : ¬ (n + x.val < n) := by omega
          simp [hnot] }
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, completeBipartiteGraph_adj, compl_twoCliqueGraph_adj]
    split_ifs with hu hv hv <;> simp <;> omega

/-- Explicit bipartition of `(Papers.arxiv_1905_11380.twoCliqueGraph n)ᶜ` into the lower half
`{u | u.val < n}` and upper half `{u | n ≤ u.val}`. -/
theorem isBipartiteWith_compl_twoCliqueGraph (n : ℕ) :
    (twoCliqueGraph n)ᶜ.IsBipartiteWith
      {u : Fin (2 * n) | u.val < n} {u : Fin (2 * n) | n ≤ u.val} where
  disjoint := Set.disjoint_left.mpr fun u h1 h2 ↦ by
    simp only [Set.mem_ofPred_eq] at h1 h2
    omega
  mem_of_adj u v hadj := by
    simpa only [compl_twoCliqueGraph_adj, Set.mem_ofPred_eq] using hadj

/-- The complement `(Papers.arxiv_1905_11380.twoCliqueGraph n)ᶜ` is bipartite for every `n : ℕ`. -/
theorem isBipartite_compl_twoCliqueGraph (n : ℕ) : (twoCliqueGraph n)ᶜ.IsBipartite :=
  (isBipartiteWith_compl_twoCliqueGraph n).isBipartite

/-- The complement `(Papers.arxiv_1905_11380.twoCliqueGraph n)ᶜ` is triangle-free (`CliqueFree 3`)
for every `n : ℕ`. -/
theorem cliqueFree_three_compl_twoCliqueGraph (n : ℕ) : (twoCliqueGraph n)ᶜ.CliqueFree 3 :=
  (isBipartite_compl_twoCliqueGraph n).cliqueFree (by decide)

/-- Every vertex in `Papers.arxiv_1905_11380.twoCliqueGraph n` has degree `n - 1`. -/
theorem degree_twoCliqueGraph {n : ℕ} (u : Fin (2 * n)) :
    (twoCliqueGraph n).degree u = n - 1 := by
  rw [iso_degree_eq (twoCliqueGraphIsoCliqueUnion n) u, degree_cliqueUnion]

/-- Every vertex in `(Papers.arxiv_1905_11380.twoCliqueGraph n)ᶜ` has degree `n`. -/
theorem degree_compl_twoCliqueGraph {n : ℕ} (u : Fin (2 * n)) :
    (twoCliqueGraph n)ᶜ.degree u = n := by
  have hsum := degree_add_degree_compl_fin (twoCliqueGraph n) u
  rw [degree_twoCliqueGraph u] at hsum
  omega

end TwoCliqueGraph

end Papers.arxiv_1905_11380
