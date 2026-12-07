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

public import PaperLib.Combinatorics.Ramsey.StarCritical
public import Papers.arxiv_1905_11380.Circulant

/-!
# Host-Graph Arrowing and Non-Arrowing for $(K_{1,n}, K_{1,m} + e)$

This module establishes the star-critical host-graph arrowing and non-arrowing theorems
underlying the exact determination of $r_*(K_{1,n}, K_{1,m} + e)$ for $n, m \ge 3$ across the
three parameter regimes:

1. **Both $n, m$ even with $n \le m - 2$
   (`Papers.arxiv_1905_11380.diagStarCriticalEdgeLabeling`)**: the antipodal-diagonal circulant
   construction on `starCriticalHostDeleteOne N ⟨N / 2 - 1, _⟩` yields exact monochromatic degrees
   bounded by $n - 1$ in red (`0`) and $m - 1$ in blue (`1`), proving
   `not_isEdgeRamsey₂_starCriticalHost_even_of_le` on
   `starCriticalHost (n + m - 2) (n + m - 3)` and its concrete specialization on
   `starCriticalHost 20 19` for $(K_{1,8}, K_{1,14} + e)$.
2. **General $n \le m - 2$ arrowing at $k = 1$**: any avoiding two-coloring of
   `starCriticalHost (n + m - 1) 1` forces core degrees $(n - 1, m - 1)$ on $K_{n+m-1}$, after
   which the single apex edge produces either a red $K_{1,n}$ or a blue neighborhood of size $m$
   whose core neighbors form a red clique of size $m - 1 \ge n + 1$, proving
   `isEdgeRamsey₂_starCriticalHost_one_of_le`.
3. **Regime $n > m - 2$ (`Papers.arxiv_1905_11380.twoCliqueStarCriticalEdgeLabeling`)**: coloring
   the core as `twoCliqueGraph n` in red with $n$ blue apex edges from `none` to `{i | i.val < n}`
   keeps every red degree at most $n - 1$ while making the blue graph bipartite, proving
   `not_isEdgeRamsey₂_starCriticalHost_two_mul` and its concrete specialization on
   `starCriticalHost 12 6`; conversely, adding one more apex edge forces core red regularity of
   degree $n - 1$, $n + 1$ blue apex edges, and a red $(n + 1)$-clique in the apex blue
   neighborhood, proving `isEdgeRamsey₂_starCriticalHost_two_mul_succ_of_gt`.

## Main declarations

- `Papers.arxiv_1905_11380.diagStarCriticalEdgeLabeling`,
  `Papers.arxiv_1905_11380.diagStarCriticalEdgeLabeling_def`:
  explicit antipodal-diagonal star-critical coloring on `starCriticalHostDeleteOne`.
- `Papers.arxiv_1905_11380.degree_diagStarCriticalEdgeLabeling_zero_none`,
  `Papers.arxiv_1905_11380.degree_diagStarCriticalEdgeLabeling_zero_some`,
  `Papers.arxiv_1905_11380.degree_diagStarCriticalEdgeLabeling_one_none`,
  `Papers.arxiv_1905_11380.degree_diagStarCriticalEdgeLabeling_one_some`: exact monochromatic
  vertex degrees in `Papers.arxiv_1905_11380.diagStarCriticalEdgeLabeling`.
- `Papers.arxiv_1905_11380.not_isEdgeRamsey₂_starCriticalHost_even_of_le`,
  `Papers.arxiv_1905_11380.not_isEdgeRamsey₂_starCriticalHost_twenty_nineteen`: non-arrowing for
  even $n, m \ge 3$ with $n \le m - 2$ and its $(n = 8, m = 14)$ witness.
- `Papers.arxiv_1905_11380.isEdgeRamsey₂_starCriticalHost_one_of_le`: single-edge apex arrowing
  on `starCriticalHost (n + m - 1) 1` for $n, m \ge 3$ with $n \le m - 2$.
- `Papers.arxiv_1905_11380.twoCliqueStarCriticalEdgeLabeling`,
  `Papers.arxiv_1905_11380.twoCliqueStarCriticalEdgeLabeling_def`,
  `Papers.arxiv_1905_11380.degree_twoCliqueStarCriticalEdgeLabeling_zero_none`,
  `Papers.arxiv_1905_11380.degree_twoCliqueStarCriticalEdgeLabeling_zero_some`,
  `Papers.arxiv_1905_11380.isBipartiteWith_twoCliqueStarCriticalEdgeLabeling_one`,
  `Papers.arxiv_1905_11380.isBipartite_twoCliqueStarCriticalEdgeLabeling_one`: two-clique coloring
  on `starCriticalHost (2 * n) n`, exact red degrees, and blue bipartiteness.
- `Papers.arxiv_1905_11380.not_isEdgeRamsey₂_starCriticalHost_two_mul`,
  `Papers.arxiv_1905_11380.not_isEdgeRamsey₂_starCriticalHost_twelve_six`,
  `Papers.arxiv_1905_11380.isEdgeRamsey₂_starCriticalHost_two_mul_succ_of_gt`: sharp non-arrowing
  at $k = n$ (and $n = 6$) and arrowing at $k = n + 1$ for $n > m - 2$.

## Source correspondence

Source file:
`Star_critical_Ramsey_numbers_related_to_stars_vs__K__1,n_+e_.tex`
(`arXiv:1905.11380v3`):

- Section 3, Lemma 2, Case 1 (`lines 178–194`, Figure 4):
  `Papers.arxiv_1905_11380.diagStarCriticalEdgeLabeling`,
  `Papers.arxiv_1905_11380.diagStarCriticalEdgeLabeling_def`,
  `Papers.arxiv_1905_11380.degree_diagStarCriticalEdgeLabeling_zero_none`,
  `Papers.arxiv_1905_11380.degree_diagStarCriticalEdgeLabeling_zero_some`,
  `Papers.arxiv_1905_11380.degree_diagStarCriticalEdgeLabeling_one_none`,
  `Papers.arxiv_1905_11380.degree_diagStarCriticalEdgeLabeling_one_some`,
  `Papers.arxiv_1905_11380.not_isEdgeRamsey₂_starCriticalHost_even_of_le`,
  `Papers.arxiv_1905_11380.not_isEdgeRamsey₂_starCriticalHost_twenty_nineteen`.
- Section 3, Lemma 2, Case 2 (`lines 198–204`):
  `Papers.arxiv_1905_11380.isEdgeRamsey₂_starCriticalHost_one_of_le`.
- Section 3, Lemma 2, Case 3 (`lines 207–225`, Figure 5):
  `Papers.arxiv_1905_11380.twoCliqueStarCriticalEdgeLabeling`,
  `Papers.arxiv_1905_11380.twoCliqueStarCriticalEdgeLabeling_def`,
  `Papers.arxiv_1905_11380.degree_twoCliqueStarCriticalEdgeLabeling_zero_none`,
  `Papers.arxiv_1905_11380.degree_twoCliqueStarCriticalEdgeLabeling_zero_some`,
  `Papers.arxiv_1905_11380.isBipartiteWith_twoCliqueStarCriticalEdgeLabeling_one`,
  `Papers.arxiv_1905_11380.isBipartite_twoCliqueStarCriticalEdgeLabeling_one`,
  `Papers.arxiv_1905_11380.not_isEdgeRamsey₂_starCriticalHost_two_mul`,
  `Papers.arxiv_1905_11380.not_isEdgeRamsey₂_starCriticalHost_twelve_six`,
  `Papers.arxiv_1905_11380.isEdgeRamsey₂_starCriticalHost_two_mul_succ_of_gt`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the note on Section 3, Lemma 2 Case 2 (`line 203`),
where applying the avoidance-to-clique lemma to $\Gamma_B(y)$ for the unique blue core neighbor
$y$ of $v_0$ yields `isEdgeRamsey₂_starCriticalHost_one_of_le`.
-/

public section

namespace Papers.arxiv_1905_11380

open SimpleGraph Finset
open scoped Papers.arxiv_1905_11380

/-! ### 1. Shared Degree and Core-Pullback Helpers -/

section Helpers

private lemma degree_option_some_eq_add_ite {N : ℕ} {H : SimpleGraph (Option (Fin N))}
    {H₀ : SimpleGraph (Fin N)} (i : Fin N) (p : Prop) [Decidable p]
    [Fintype (H.neighborSet (some i))] [Fintype (H₀.neighborSet i)]
    (hp : H.Adj (some i) none ↔ p)
    (hcore : ∀ j : Fin N, H.Adj (some i) (some j) ↔ H₀.Adj i j) :
    H.degree (some i) = H₀.degree i + if p then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree]
  let core : Finset (Option (Fin N)) :=
    (H₀.neighborFinset i).map ⟨Option.some, Option.some_injective (Fin N)⟩
  have hcore_card : #core = H₀.degree i := by
    rw [Finset.card_map, card_neighborFinset_eq_degree]
  have hnone : none ∉ core := by simp [core]
  split_ifs with hapex
  · have hset : H.neighborFinset (some i) = insert none core := by
      ext u; cases u with
      | none => simp [core, mem_neighborFinset, hp, hapex]
      | some j =>
        simp only [core, mem_neighborFinset, Finset.mem_insert, reduceCtorEq, false_or,
          Finset.mem_map, Function.Embedding.coeFn_mk, Option.some.injEq, exists_eq_right, hcore]
    rw [hset, Finset.card_insert_of_notMem hnone, hcore_card]
  · have hset : H.neighborFinset (some i) = core := by
      ext u; cases u with
      | none => simp [core, mem_neighborFinset, hp, hapex]
      | some j =>
        simp only [core, mem_neighborFinset, Finset.mem_map, Function.Embedding.coeFn_mk,
          Option.some.injEq, exists_eq_right, hcore]
    rw [hset, hcore_card, add_zero]

private lemma core_labelGraph_zero_degree_eq_sub_one {N k n m : ℕ}
    (C : (starCriticalHost N k).EdgeLabeling (Fin 2))
    (hn : 1 ≤ n) (hm : 2 ≤ m) (hN₁ : 2 * n ≤ N) (hN₂ : n + m - 1 ≤ N)
    (hnostar : ¬ (starGraph (0 : Fin (n + 1)) ⊑ C.labelGraph 0))
    (hnoplus : ¬ (starPlusEdge m ⊑ C.labelGraph 1)) (i : Fin N) :
    ((C.pullback (starCriticalHostCoreEmbedding N k).toHom).labelGraph 0).degree i = n - 1 := by
  classical
  let emb : Copy (⊤ : SimpleGraph (Fin N)) (starCriticalHost N k) :=
    ⟨(starCriticalHostCoreEmbedding N k).toHom, (starCriticalHostCoreEmbedding N k).injective⟩
  let C₀ : TopEdgeLabeling (Fin N) (Fin 2) := C.pullback emb.toHom
  change (C₀.labelGraph 0).degree i = n - 1
  have hnostar₀ : ¬ (starGraph (0 : Fin (n + 1)) ⊑ C₀.labelGraph 0) :=
    fun h ↦ hnostar (h.trans (emb.isContained_labelGraph_pullback C 0))
  have hle : (C₀.labelGraph 0).degree i ≤ n - 1 := by
    by_contra! hgt
    exact hnostar₀ (starGraph_isContained_iff_exists_le_degree.mpr ⟨i, by omega⟩)
  have hge : n - 1 ≤ (C₀.labelGraph 0).degree i := by
    by_contra! hlt
    have hsum := degree_add_degree_compl_fin (C₀.labelGraph 0) i
    have hdeg_m : m ≤ (C₀.labelGraph 0)ᶜ.degree i := by omega
    have hdeg_n : n + 1 ≤ (C₀.labelGraph 0)ᶜ.degree i := by omega
    have hno_compl : ¬ (starPlusEdge m ⊑ (C₀.labelGraph 0)ᶜ) := by
      rw [← TopEdgeLabeling.labelGraph_one_eq_compl]
      exact fun h ↦ hnoplus (h.trans (emb.isContained_labelGraph_pullback C 1))
    have hclq : (C₀.labelGraph 0).IsClique
        (((C₀.labelGraph 0)ᶜ.neighborFinset i : Finset (Fin N)) : Set (Fin N)) := by
      rw [coe_neighborFinset]
      exact isClique_neighborSet_compl_of_not_starPlusEdge_compl hm hno_compl hdeg_m
    have hcard : n + 1 ≤ #((C₀.labelGraph 0)ᶜ.neighborFinset i) := by
      rw [card_neighborFinset_eq_degree]
      exact hdeg_n
    exact hnostar₀ (starGraph_isContained_of_isClique_card hclq hcard)
  convert le_antisymm hle hge

private lemma starGraph_isContained_labelGraph_zero_of_blue_subset {N k n m : ℕ}
    (C : (starCriticalHost N k).EdgeLabeling (Fin 2)) (hm : 2 ≤ m)
    (hnoplus : ¬ (starPlusEdge m ⊑ C.labelGraph 1))
    {v : Option (Fin N)} (hdeg : m ≤ (C.labelGraph 1).degree v)
    {T : Finset (Fin N)} (hT : ∀ i ∈ T, (C.labelGraph 1).Adj v (some i))
    (hcard : n + 1 ≤ #T) :
    starGraph (0 : Fin (n + 1)) ⊑ C.labelGraph 0 := by
  classical
  let S : Finset (Option (Fin N)) := T.map ⟨Option.some, Option.some_injective (Fin N)⟩
  have hS_sub : (S : Set (Option (Fin N))) ⊆ (C.labelGraph 1).neighborSet v := by
    intro x hx
    simp only [S, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
      Finset.mem_coe] at hx
    obtain ⟨i, hiT, rfl⟩ := hx
    exact hT i hiT
  have hcov : ∀ x ∈ (S : Set (Option (Fin N))), ∀ y ∈ (S : Set (Option (Fin N))),
      x ≠ y → (C.labelGraph 0).Adj x y ∨ (C.labelGraph 1).Adj x y := by
    intro x hx y hy hxy
    simp only [S, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
      Finset.mem_coe] at hx hy
    obtain ⟨ix, -, rfl⟩ := hx
    obtain ⟨iy, -, rfl⟩ := hy
    exact C.labelGraph_zero_or_one_adj_of_adj
      (starCriticalHost_adj_some_some.mpr fun hEq ↦ hxy (congrArg Option.some hEq))
  have hclq : (C.labelGraph 0).IsClique (S : Set (Option (Fin N))) :=
    isClique_of_subset_neighborSet_of_not_starPlusEdge hm hnoplus (by convert hdeg) hS_sub hcov
  refine starGraph_isContained_of_isClique_card hclq ?_
  simpa [S] using hcard

end Helpers

/-! ### 2. Case 1: Antipodal-Diagonal Star-Critical Coloring and Non-Arrowing -/

section Case1

/-- Explicit two-color edge labeling of `starCriticalHostDeleteOne N ⟨N / 2 - 1, _⟩` whose
core on `Fin N` has color-`0` graph `diagCirculant N r d` and whose apex edges from `none` are
colored `1` to `isDiagEndpoint N d` vertices and `0` to all remaining core vertices. -/
@[expose, nolint defsWithUnderscore]
noncomputable def diagStarCriticalEdgeLabeling (N r d : ℕ) (hN : 1 ≤ N) :
    (starCriticalHostDeleteOne N ⟨N / 2 - 1, by omega⟩).EdgeLabeling (Fin 2) :=
  starCriticalDeleteOneEdgeLabeling N ⟨N / 2 - 1, by omega⟩
    (diagCirculant N r d) (fun i ↦ ¬ isDiagEndpoint N d i)

/-- Definitional unfolding of `Papers.arxiv_1905_11380.diagStarCriticalEdgeLabeling`. -/
theorem diagStarCriticalEdgeLabeling_def (N r d : ℕ) (hN : 1 ≤ N) :
    diagStarCriticalEdgeLabeling N r d hN =
      starCriticalDeleteOneEdgeLabeling N ⟨N / 2 - 1, by omega⟩
        (diagCirculant N r d) (fun i ↦ ¬ isDiagEndpoint N d i) := rfl

/-- The apex `none` is not adjacent to itself in the color-`0` subgraph of
`Papers.arxiv_1905_11380.diagStarCriticalEdgeLabeling`. -/
theorem diagStarCriticalEdgeLabeling_labelGraph_zero_adj_none_none {N r d : ℕ} (hN : 1 ≤ N) :
    ¬ ((diagStarCriticalEdgeLabeling N r d hN).labelGraph 0).Adj none none :=
  starCriticalDeleteOneEdgeLabeling_labelGraph_zero_adj_none_none

@[simp, grind =]
theorem diagStarCriticalEdgeLabeling_labelGraph_zero_adj_none_some {N r d : ℕ} (hN : 1 ≤ N)
    {j : Fin N} :
    ((diagStarCriticalEdgeLabeling N r d hN).labelGraph 0).Adj none (some j) ↔
      j ≠ ⟨N / 2 - 1, by omega⟩ ∧ ¬ isDiagEndpoint N d j :=
  starCriticalDeleteOneEdgeLabeling_labelGraph_zero_adj_none_some

@[simp, grind =]
theorem diagStarCriticalEdgeLabeling_labelGraph_zero_adj_some_none {N r d : ℕ} (hN : 1 ≤ N)
    {i : Fin N} :
    ((diagStarCriticalEdgeLabeling N r d hN).labelGraph 0).Adj (some i) none ↔
      i ≠ ⟨N / 2 - 1, by omega⟩ ∧ ¬ isDiagEndpoint N d i :=
  starCriticalDeleteOneEdgeLabeling_labelGraph_zero_adj_some_none

@[simp, grind =]
theorem diagStarCriticalEdgeLabeling_labelGraph_zero_adj_some_some {N r d : ℕ} (hN : 1 ≤ N)
    {i j : Fin N} :
    ((diagStarCriticalEdgeLabeling N r d hN).labelGraph 0).Adj (some i) (some j) ↔
      (diagCirculant N r d).Adj i j :=
  starCriticalDeleteOneEdgeLabeling_labelGraph_zero_adj_some_some

/-- The apex `none` is not adjacent to itself in the color-`1` subgraph of
`Papers.arxiv_1905_11380.diagStarCriticalEdgeLabeling`. -/
theorem diagStarCriticalEdgeLabeling_labelGraph_one_adj_none_none {N r d : ℕ} (hN : 1 ≤ N) :
    ¬ ((diagStarCriticalEdgeLabeling N r d hN).labelGraph 1).Adj none none :=
  starCriticalDeleteOneEdgeLabeling_labelGraph_one_adj_none_none

@[simp, grind =]
theorem diagStarCriticalEdgeLabeling_labelGraph_one_adj_none_some {N r d : ℕ} (hN : 1 ≤ N)
    {j : Fin N} :
    ((diagStarCriticalEdgeLabeling N r d hN).labelGraph 1).Adj none (some j) ↔
      j ≠ ⟨N / 2 - 1, by omega⟩ ∧ isDiagEndpoint N d j := by
  rw [diagStarCriticalEdgeLabeling_def,
    starCriticalDeleteOneEdgeLabeling_labelGraph_one_adj_none_some, not_not]

@[simp, grind =]
theorem diagStarCriticalEdgeLabeling_labelGraph_one_adj_some_none {N r d : ℕ} (hN : 1 ≤ N)
    {i : Fin N} :
    ((diagStarCriticalEdgeLabeling N r d hN).labelGraph 1).Adj (some i) none ↔
      i ≠ ⟨N / 2 - 1, by omega⟩ ∧ isDiagEndpoint N d i := by
  rw [diagStarCriticalEdgeLabeling_def,
    starCriticalDeleteOneEdgeLabeling_labelGraph_one_adj_some_none, not_not]

@[simp, grind =]
theorem diagStarCriticalEdgeLabeling_labelGraph_one_adj_some_some {N r d : ℕ} (hN : 1 ≤ N)
    {i j : Fin N} :
    ((diagStarCriticalEdgeLabeling N r d hN).labelGraph 1).Adj (some i) (some j) ↔
      i ≠ j ∧ ¬ (diagCirculant N r d).Adj i j :=
  starCriticalDeleteOneEdgeLabeling_labelGraph_one_adj_some_some

/-- Exact color-`0` degree of the apex `none` in
`Papers.arxiv_1905_11380.diagStarCriticalEdgeLabeling` whenever `d + 1 ≤ N / 2`: it equals
`N - 2 * d - 1`. -/
theorem degree_diagStarCriticalEdgeLabeling_zero_none {N r d : ℕ} (hN : 1 ≤ N)
    (hd : d + 1 ≤ N / 2) :
    ((diagStarCriticalEdgeLabeling N r d hN).labelGraph 0).degree none = N - 2 * d - 1 := by
  classical
  let v₀ : Fin N := ⟨N / 2 - 1, by omega⟩
  have hv₀ : ¬ isDiagEndpoint N d v₀ := not_isDiagEndpoint_half_sub_one hd
  have hdiag_card : #(Finset.univ.filter (isDiagEndpoint N d)) = 2 * d :=
    card_filter_isDiagEndpoint (by omega)
  have hnot_diag_card : #(Finset.univ.filter (fun j : Fin N ↦ ¬ isDiagEndpoint N d j)) =
      N - 2 * d := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := isDiagEndpoint N d)
    rw [Finset.card_univ, Fintype.card_fin, hdiag_card] at hsum
    omega
  let S : Finset (Fin N) :=
    (Finset.univ.filter (fun j : Fin N ↦ ¬ isDiagEndpoint N d j)).erase v₀
  have hv₀_mem : v₀ ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ isDiagEndpoint N d j) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hv₀⟩
  have hnb : ((diagStarCriticalEdgeLabeling N r d hN).labelGraph 0).neighborFinset none =
      S.map ⟨Option.some, Option.some_injective (Fin N)⟩ := by
    ext u; cases u with
    | none => simp [mem_neighborFinset]
    | some j =>
      simp only [S, mem_neighborFinset, diagStarCriticalEdgeLabeling_labelGraph_zero_adj_none_some,
        Finset.mem_map, Function.Embedding.coeFn_mk, Option.some.injEq, exists_eq_right,
        Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, v₀]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_map,
    Finset.card_erase_of_mem hv₀_mem, hnot_diag_card]

/-- Exact color-`0` degree of a core vertex `some i` in
`Papers.arxiv_1905_11380.diagStarCriticalEdgeLabeling` when `Even N`, `2 * r < N`, and
`d + 1 ≤ N / 2`: it equals `2 * r` for `i = ⟨N / 2 - 1, _⟩` and `2 * r + 1` for all other `i`. -/
theorem degree_diagStarCriticalEdgeLabeling_zero_some {N r d : ℕ} (hN : 1 ≤ N)
    (hEven : Even N) (hr : 2 * r < N) (hd : d + 1 ≤ N / 2) (i : Fin N) :
    ((diagStarCriticalEdgeLabeling N r d hN).labelGraph 0).degree (some i) =
      if i = ⟨N / 2 - 1, by omega⟩ then 2 * r else 2 * r + 1 := by
  classical
  let v₀ : Fin N := ⟨N / 2 - 1, by omega⟩
  have hdeg := degree_option_some_eq_add_ite
    (H := (diagStarCriticalEdgeLabeling N r d hN).labelGraph 0)
    (H₀ := diagCirculant N r d) i (i ≠ v₀ ∧ ¬ isDiagEndpoint N d i)
    (diagStarCriticalEdgeLabeling_labelGraph_zero_adj_some_none hN)
    (fun j ↦ diagStarCriticalEdgeLabeling_labelGraph_zero_adj_some_some hN)
  have hcirc : (diagCirculant N r d).degree i =
      if isDiagEndpoint N d i then 2 * r + 1 else 2 * r :=
    degree_diagCirculant hEven hr i
  have hv₀ : ¬ isDiagEndpoint N d v₀ := not_isDiagEndpoint_half_sub_one hd
  rw [hdeg, hcirc]
  by_cases hi : i = v₀
  · subst hi
    rw [ite_eq_right hv₀, ite_eq_right (fun h ↦ h.1 rfl),
      ite_eq_left (rfl : v₀ = ⟨N / 2 - 1, by omega⟩), add_zero]
  · by_cases hdi : isDiagEndpoint N d i
    · rw [ite_eq_left hdi, ite_eq_right (fun h ↦ h.2 hdi), ite_eq_right hi, add_zero]
    · rw [ite_eq_right hdi, ite_eq_left ⟨hi, hdi⟩, ite_eq_right hi]

/-- Exact color-`1` degree of the apex `none` in
`Papers.arxiv_1905_11380.diagStarCriticalEdgeLabeling` whenever `d + 1 ≤ N / 2`: it equals
`2 * d`. -/
theorem degree_diagStarCriticalEdgeLabeling_one_none {N r d : ℕ} (hN : 1 ≤ N)
    (hd : d + 1 ≤ N / 2) :
    ((diagStarCriticalEdgeLabeling N r d hN).labelGraph 1).degree none = 2 * d := by
  classical
  let v₀ : Fin N := ⟨N / 2 - 1, by omega⟩
  have hv₀ : ¬ isDiagEndpoint N d v₀ := not_isDiagEndpoint_half_sub_one hd
  have hnb : ((diagStarCriticalEdgeLabeling N r d hN).labelGraph 1).neighborFinset none =
      (Finset.univ.filter (isDiagEndpoint N d)).map
        ⟨Option.some, Option.some_injective (Fin N)⟩ := by
    ext u; cases u with
    | none => simp [mem_neighborFinset]
    | some j =>
      simp only [mem_neighborFinset, diagStarCriticalEdgeLabeling_labelGraph_one_adj_none_some,
        Finset.mem_map, Function.Embedding.coeFn_mk, Option.some.injEq, exists_eq_right,
        Finset.mem_filter, Finset.mem_univ, true_and]
      change (j ≠ v₀ ∧ isDiagEndpoint N d j) ↔ isDiagEndpoint N d j
      exact ⟨fun h ↦ h.2, fun hj ↦ ⟨fun heq ↦ hv₀ (heq ▸ hj), hj⟩⟩
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_map]
  exact card_filter_isDiagEndpoint (by omega)

/-- Exact color-`1` degree of every core vertex `some i` in
`Papers.arxiv_1905_11380.diagStarCriticalEdgeLabeling` when `Even N`, `2 * r < N`, and
`d + 1 ≤ N / 2`: it equals `N - 1 - 2 * r`. -/
theorem degree_diagStarCriticalEdgeLabeling_one_some {N r d : ℕ} (hN : 1 ≤ N)
    (hEven : Even N) (hr : 2 * r < N) (hd : d + 1 ≤ N / 2) (i : Fin N) :
    ((diagStarCriticalEdgeLabeling N r d hN).labelGraph 1).degree (some i) = N - 1 - 2 * r := by
  classical
  let v₀ : Fin N := ⟨N / 2 - 1, by omega⟩
  have hdeg := degree_option_some_eq_add_ite
    (H := (diagStarCriticalEdgeLabeling N r d hN).labelGraph 1)
    (H₀ := (diagCirculant N r d)ᶜ) i (i ≠ v₀ ∧ isDiagEndpoint N d i)
    (diagStarCriticalEdgeLabeling_labelGraph_one_adj_some_none hN)
    (fun j ↦ by
      rw [diagStarCriticalEdgeLabeling_labelGraph_one_adj_some_some, compl_adj])
  have hcompl : (diagCirculant N r d)ᶜ.degree i =
      if isDiagEndpoint N d i then N - 2 - 2 * r else N - 1 - 2 * r :=
    degree_compl_diagCirculant hEven hr i
  have hv₀ : ¬ isDiagEndpoint N d v₀ := not_isDiagEndpoint_half_sub_one hd
  rw [hdeg, hcompl]
  obtain ⟨k, hk⟩ := hEven
  by_cases hdi : isDiagEndpoint N d i
  · have hne : i ≠ v₀ := fun heq ↦ hv₀ (heq ▸ hdi)
    simp only [hdi, hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    omega
  · simp only [hdi, ite_false, and_false, add_zero]

/-- Case 1 non-arrowing for `starCriticalHost`: whenever `3 ≤ n`, `3 ≤ m`, `Even n`, `Even m`,
and `n ≤ m - 2`, `starCriticalHost (n + m - 2) (n + m - 3)` fails to be two-color edge-Ramsey
for `(starGraph (0 : Fin (n + 1)), starPlusEdge m)`. -/
theorem not_isEdgeRamsey₂_starCriticalHost_even_of_le {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hne : Even n) (hme : Even m) (hle : n ≤ m - 2) :
    ¬ (starCriticalHost (n + m - 2) (n + m - 3)).IsEdgeRamsey₂
      (starGraph (0 : Fin (n + 1))) (starPlusEdge m) := by
  classical
  let N : ℕ := n + m - 2
  let r : ℕ := (n - 2) / 2
  let d : ℕ := (m - 2) / 2
  have h1n : 1 ≤ n := Nat.le_trans (by decide) hn
  have h1m : 1 ≤ m := Nat.le_trans (by decide) hm
  have h4n : 4 ≤ n := by obtain ⟨a, ha⟩ := hne; omega
  have h1N : 1 ≤ N := by omega
  have hEvenN : Even N := by
    obtain ⟨a, ha⟩ := hne
    obtain ⟨b, hb⟩ := hme
    exact ⟨a + b - 1, by omega⟩
  have h2r : 2 * r = n - 2 := by obtain ⟨a, ha⟩ := hne; dsimp [r]; omega
  have h2d : 2 * d = m - 2 := by obtain ⟨b, hb⟩ := hme; dsimp [d]; omega
  have hr_lt : 2 * r < N := by
    calc
      2 * r = n - 2 := h2r
      _ < n := Nat.sub_lt h1n (by decide : 0 < 2)
      _ ≤ m - 2 := hle
      _ < N := by omega
  have hd_le : d + 1 ≤ N / 2 := by dsimp [d, N]; omega
  let v₀ : Fin N := ⟨N / 2 - 1, by omega⟩
  rw [show n + m - 3 = N - 1 by omega,
    (starCriticalHostSubOneIsoDeleteOne h1N v₀).isEdgeRamsey₂_iff, isEdgeRamsey₂_iff]
  intro h
  let C := diagStarCriticalEdgeLabeling N r d h1N
  rcases h C with hstar | hplus
  · rw [starGraph_isContained_iff_exists_le_degree] at hstar
    obtain ⟨v, hv⟩ := hstar
    cases v with
    | none =>
      have hdeg : (C.labelGraph 0).degree none = N - 2 * d - 1 := by
        convert degree_diagStarCriticalEdgeLabeling_zero_none h1N hd_le
      rw [hdeg, h2d] at hv
      omega
    | some i =>
      have hdeg : (C.labelGraph 0).degree (some i) =
          if i = ⟨N / 2 - 1, by omega⟩ then 2 * r else 2 * r + 1 := by
        convert degree_diagStarCriticalEdgeLabeling_zero_some h1N hEvenN hr_lt hd_le i
      rw [hdeg] at hv
      split_ifs at hv <;> omega
  · have hstar : starGraph (0 : Fin (m + 1)) ⊑ C.labelGraph 1 :=
      (Copy.ofLE _ _ (starGraph_le_starPlusEdge m)).isContained.trans hplus
    rw [starGraph_isContained_iff_exists_le_degree] at hstar
    obtain ⟨v, hv⟩ := hstar
    cases v with
    | none =>
      have hdeg : (C.labelGraph 1).degree none = 2 * d := by
        convert degree_diagStarCriticalEdgeLabeling_one_none h1N hd_le
      rw [hdeg, h2d] at hv
      exact Nat.not_le_of_gt (Nat.sub_lt h1m (by decide : 0 < 2)) hv
    | some i =>
      have hdeg : (C.labelGraph 1).degree (some i) = N - 1 - 2 * r := by
        convert degree_diagStarCriticalEdgeLabeling_one_some h1N hEvenN hr_lt hd_le i
      rw [hdeg, h2r] at hv
      omega

/-- Concrete non-arrowing specialization for $n = 8$ and $m = 14$:
`starCriticalHost 20 19` is not two-color edge-Ramsey for
`(starGraph (0 : Fin 9), starPlusEdge 14)`. -/
theorem not_isEdgeRamsey₂_starCriticalHost_twenty_nineteen :
    ¬ (starCriticalHost 20 19).IsEdgeRamsey₂
      (starGraph (0 : Fin 9)) (starPlusEdge 14) :=
  not_isEdgeRamsey₂_starCriticalHost_even_of_le (n := 8) (m := 14)
    (by decide) (by decide) ⟨4, rfl⟩ ⟨7, rfl⟩ (by decide)

end Case1

/-! ### 3. Case 2: Single-Edge Apex Arrowing for `n ≤ m - 2` -/

section Case2

/-- Case 2 arrowing for `starCriticalHost`: whenever `3 ≤ n`, `3 ≤ m`, and `n ≤ m - 2`,
`starCriticalHost (n + m - 1) 1` is two-color edge-Ramsey for
`(starGraph (0 : Fin (n + 1)), starPlusEdge m)`. -/
theorem isEdgeRamsey₂_starCriticalHost_one_of_le {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hle : n ≤ m - 2) :
    (starCriticalHost (n + m - 1) 1).IsEdgeRamsey₂
      (starGraph (0 : Fin (n + 1))) (starPlusEdge m) := by
  have hn1 : 1 ≤ n := Nat.le_trans (by decide) hn
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hnm : n + 1 ≤ m - 1 := by omega
  have hN₁ : 2 * n ≤ n + m - 1 := by omega
  have hN₂ : n + m - 1 ≤ n + m - 1 := le_rfl
  rw [isEdgeRamsey₂_iff]
  intro C
  by_contra h
  rw [not_or] at h
  obtain ⟨hnostar, hnoplus⟩ := h
  let i₀ : Fin (n + m - 1) := ⟨0, by omega⟩
  let C₀ : TopEdgeLabeling (Fin (n + m - 1)) (Fin 2) :=
    C.pullback (starCriticalHostCoreEmbedding (n + m - 1) 1).toHom
  have hdeg0 : (C₀.labelGraph 0).degree i₀ = n - 1 :=
    core_labelGraph_zero_degree_eq_sub_one C hn1 hm2 hN₁ hN₂ hnostar hnoplus i₀
  have hdeg_sum : (C₀.labelGraph 0).degree i₀ + (C₀.labelGraph 1).degree i₀ =
      (n + m - 1) - 1 := by
    classical
    convert degree_labelGraph_zero_add_one_fin C₀ i₀
  have hdeg1 : (C₀.labelGraph 1).degree i₀ = m - 1 := by omega
  have hadj : (starCriticalHost (n + m - 1) 1).Adj none (some i₀) :=
    starCriticalHost_adj_none_some.mpr (by decide : (0 : ℕ) < 1)
  rcases C.labelGraph_zero_or_one_adj_of_adj hadj with h0 | h1
  · have hdeg := degree_labelGraph_starCriticalHost_some C 0 i₀
    rw [ite_eq_left_of_eq_true _ _ (eq_true h0)] at hdeg
    have hdeg_eq : (C.labelGraph 0).degree (some i₀) = n := by
      rw [hdeg]
      change (C₀.labelGraph 0).degree i₀ + 1 = n
      omega
    exact hnostar (starGraph_isContained_iff_exists_le_degree.mpr ⟨some i₀, by omega⟩)
  · have hdeg := degree_labelGraph_starCriticalHost_some C 1 i₀
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hdeg
    have hdeg_eq : (C.labelGraph 1).degree (some i₀) = m := by
      rw [hdeg]
      change (C₀.labelGraph 1).degree i₀ + 1 = m
      omega
    classical
    let T : Finset (Fin (n + m - 1)) := (C₀.labelGraph 1).neighborFinset i₀
    have hT : ∀ i ∈ T, (C.labelGraph 1).Adj (some i₀) (some i) := fun i hi ↦
      (labelGraph_pullback_starCriticalHostCoreEmbedding_adj C 1 i₀ i).mp
        (((C₀.labelGraph 1).mem_neighborFinset i₀ i).mp hi)
    have hT_card : n + 1 ≤ #T := by
      have hcard : #T = (C₀.labelGraph 1).degree i₀ := by
        convert card_neighborFinset_eq_degree (G := C₀.labelGraph 1) (v := i₀)
      omega
    exact hnostar (starGraph_isContained_labelGraph_zero_of_blue_subset C hm2 hnoplus
      (by omega : m ≤ (C.labelGraph 1).degree (some i₀)) hT hT_card)

end Case2

/-! ### 4. Case 3: Two-Clique Non-Arrowing at `n` and Arrowing at `n + 1` for `m - 2 < n` -/

section Case3

/-- Explicit two-color edge labeling of `starCriticalHost (2 * n) n` whose color-`0` core on
`Fin (2 * n)` is `twoCliqueGraph n` and whose `n` apex edges from `none` are all colored `1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def twoCliqueStarCriticalEdgeLabeling (n : ℕ) :
    (starCriticalHost (2 * n) n).EdgeLabeling (Fin 2) :=
  starCriticalEdgeLabeling (2 * n) n (twoCliqueGraph n) (fun _ ↦ False)

/-- Definitional unfolding of `Papers.arxiv_1905_11380.twoCliqueStarCriticalEdgeLabeling`. -/
theorem twoCliqueStarCriticalEdgeLabeling_def (n : ℕ) :
    twoCliqueStarCriticalEdgeLabeling n =
      starCriticalEdgeLabeling (2 * n) n (twoCliqueGraph n) (fun _ ↦ False) := rfl

/-- The apex `none` is not adjacent to itself in the color-`0` subgraph of
`Papers.arxiv_1905_11380.twoCliqueStarCriticalEdgeLabeling`. -/
theorem twoCliqueStarCriticalEdgeLabeling_labelGraph_zero_adj_none_none {n : ℕ} :
    ¬ ((twoCliqueStarCriticalEdgeLabeling n).labelGraph 0).Adj none none :=
  starCriticalEdgeLabeling_labelGraph_zero_adj_none_none

@[simp]
theorem twoCliqueStarCriticalEdgeLabeling_labelGraph_zero_adj_none_some {n : ℕ}
    {j : Fin (2 * n)} :
    ¬ ((twoCliqueStarCriticalEdgeLabeling n).labelGraph 0).Adj none (some j) := by
  rw [twoCliqueStarCriticalEdgeLabeling_def, starCriticalEdgeLabeling_labelGraph_zero_adj_none_some]
  simp

@[simp]
theorem twoCliqueStarCriticalEdgeLabeling_labelGraph_zero_adj_some_none {n : ℕ}
    {i : Fin (2 * n)} :
    ¬ ((twoCliqueStarCriticalEdgeLabeling n).labelGraph 0).Adj (some i) none := by
  rw [twoCliqueStarCriticalEdgeLabeling_def, starCriticalEdgeLabeling_labelGraph_zero_adj_some_none]
  simp

@[simp, grind =]
theorem twoCliqueStarCriticalEdgeLabeling_labelGraph_zero_adj_some_some {n : ℕ}
    {i j : Fin (2 * n)} :
    ((twoCliqueStarCriticalEdgeLabeling n).labelGraph 0).Adj (some i) (some j) ↔
      (twoCliqueGraph n).Adj i j :=
  starCriticalEdgeLabeling_labelGraph_zero_adj_some_some

/-- The apex `none` is not adjacent to itself in the color-`1` subgraph of
`Papers.arxiv_1905_11380.twoCliqueStarCriticalEdgeLabeling`. -/
theorem twoCliqueStarCriticalEdgeLabeling_labelGraph_one_adj_none_none {n : ℕ} :
    ¬ ((twoCliqueStarCriticalEdgeLabeling n).labelGraph 1).Adj none none :=
  starCriticalEdgeLabeling_labelGraph_one_adj_none_none

@[simp, grind =]
theorem twoCliqueStarCriticalEdgeLabeling_labelGraph_one_adj_none_some {n : ℕ}
    {j : Fin (2 * n)} :
    ((twoCliqueStarCriticalEdgeLabeling n).labelGraph 1).Adj none (some j) ↔ j.val < n := by
  rw [twoCliqueStarCriticalEdgeLabeling_def, starCriticalEdgeLabeling_labelGraph_one_adj_none_some]
  simp

@[simp, grind =]
theorem twoCliqueStarCriticalEdgeLabeling_labelGraph_one_adj_some_none {n : ℕ}
    {i : Fin (2 * n)} :
    ((twoCliqueStarCriticalEdgeLabeling n).labelGraph 1).Adj (some i) none ↔ i.val < n := by
  rw [twoCliqueStarCriticalEdgeLabeling_def, starCriticalEdgeLabeling_labelGraph_one_adj_some_none]
  simp

@[simp, grind =]
theorem twoCliqueStarCriticalEdgeLabeling_labelGraph_one_adj_some_some {n : ℕ}
    {i j : Fin (2 * n)} :
    ((twoCliqueStarCriticalEdgeLabeling n).labelGraph 1).Adj (some i) (some j) ↔
      i ≠ j ∧ ¬ (twoCliqueGraph n).Adj i j :=
  starCriticalEdgeLabeling_labelGraph_one_adj_some_some

/-- In `Papers.arxiv_1905_11380.twoCliqueStarCriticalEdgeLabeling n`, the apex `none` has color-`0`
degree `0`. -/
theorem degree_twoCliqueStarCriticalEdgeLabeling_zero_none (n : ℕ) :
    ((twoCliqueStarCriticalEdgeLabeling n).labelGraph 0).degree none = 0 := by
  rw [degree_eq_zero]
  intro u hu
  cases u with
  | none => exact twoCliqueStarCriticalEdgeLabeling_labelGraph_zero_adj_none_none hu
  | some j => exact twoCliqueStarCriticalEdgeLabeling_labelGraph_zero_adj_none_some hu

/-- In `Papers.arxiv_1905_11380.twoCliqueStarCriticalEdgeLabeling n`, every core vertex `some i` has
color-`0` degree `n - 1`. -/
theorem degree_twoCliqueStarCriticalEdgeLabeling_zero_some (n : ℕ) (i : Fin (2 * n)) :
    ((twoCliqueStarCriticalEdgeLabeling n).labelGraph 0).degree (some i) = n - 1 := by
  classical
  have hdeg := degree_option_some_eq_add_ite
    (H := (twoCliqueStarCriticalEdgeLabeling n).labelGraph 0) (H₀ := twoCliqueGraph n) i False
    (by simp) (fun j ↦ twoCliqueStarCriticalEdgeLabeling_labelGraph_zero_adj_some_some)
  rw [hdeg, degree_twoCliqueGraph i, ite_false, add_zero]

/-- Explicit bipartition of the color-`1` subgraph of
`Papers.arxiv_1905_11380.twoCliqueStarCriticalEdgeLabeling n` into `{some i | i.val < n}` and
`{none} ∪ {some i | n ≤ i.val}`. -/
theorem isBipartiteWith_twoCliqueStarCriticalEdgeLabeling_one (n : ℕ) :
    ((twoCliqueStarCriticalEdgeLabeling n).labelGraph 1).IsBipartiteWith
      {u : Option (Fin (2 * n)) | ∃ i : Fin (2 * n), u = some i ∧ i.val < n}
      {u : Option (Fin (2 * n)) | u = none ∨ ∃ i : Fin (2 * n), u = some i ∧ n ≤ i.val} where
  disjoint := Set.disjoint_left.mpr fun u h1 h2 ↦ by
    simp only [Set.mem_ofPred_eq] at h1 h2
    obtain ⟨i, rfl, hi⟩ := h1
    rcases h2 with hnone | ⟨j, hj, hjn⟩
    · cases hnone
    · cases Option.some.inj hj; omega
  mem_of_adj u v huv := by
    cases u with
    | none =>
      cases v with
      | none =>
        exact False.elim (twoCliqueStarCriticalEdgeLabeling_labelGraph_one_adj_none_none huv)
      | some j =>
        rw [twoCliqueStarCriticalEdgeLabeling_labelGraph_one_adj_none_some] at huv
        exact Or.inr ⟨Or.inl rfl, ⟨j, rfl, huv⟩⟩
    | some i =>
      cases v with
      | none =>
        rw [twoCliqueStarCriticalEdgeLabeling_labelGraph_one_adj_some_none] at huv
        exact Or.inl ⟨⟨i, rfl, huv⟩, Or.inl rfl⟩
      | some j =>
        rw [twoCliqueStarCriticalEdgeLabeling_labelGraph_one_adj_some_some, ← compl_adj,
          compl_twoCliqueGraph_adj] at huv
        rcases huv with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · exact Or.inl ⟨⟨i, rfl, hi⟩, Or.inr ⟨j, rfl, hj⟩⟩
        · exact Or.inr ⟨Or.inr ⟨i, rfl, hi⟩, ⟨j, rfl, hj⟩⟩

/-- The color-`1` subgraph of `Papers.arxiv_1905_11380.twoCliqueStarCriticalEdgeLabeling n` is
bipartite for every `n : ℕ`. -/
theorem isBipartite_twoCliqueStarCriticalEdgeLabeling_one (n : ℕ) :
    ((twoCliqueStarCriticalEdgeLabeling n).labelGraph 1).IsBipartite :=
  (isBipartiteWith_twoCliqueStarCriticalEdgeLabeling_one n).isBipartite

/-- Case 3 non-arrowing for `starCriticalHost`: for every `1 ≤ n` and `2 ≤ m`,
`starCriticalHost (2 * n) n` fails to be two-color edge-Ramsey for
`(starGraph (0 : Fin (n + 1)), starPlusEdge m)`. -/
theorem not_isEdgeRamsey₂_starCriticalHost_two_mul {n m : ℕ}
    (hn : 1 ≤ n) (hm : 2 ≤ m) :
    ¬ (starCriticalHost (2 * n) n).IsEdgeRamsey₂
      (starGraph (0 : Fin (n + 1))) (starPlusEdge m) := by
  classical
  rw [isEdgeRamsey₂_iff]
  intro h
  let C := twoCliqueStarCriticalEdgeLabeling n
  rcases h C with hstar | hplus
  · rw [starGraph_isContained_iff_exists_le_degree] at hstar
    obtain ⟨v, hv⟩ := hstar
    cases v with
    | none =>
      have h0 : (C.labelGraph 0).degree none = 0 := by
        convert degree_twoCliqueStarCriticalEdgeLabeling_zero_none n
      omega
    | some i =>
      have hi : (C.labelGraph 0).degree (some i) = n - 1 := by
        convert degree_twoCliqueStarCriticalEdgeLabeling_zero_some n i
      omega
  · exact not_starPlusEdge_isContained_of_isBipartite hm
      (isBipartite_twoCliqueStarCriticalEdgeLabeling_one n) hplus

/-- Concrete non-arrowing specialization for $n = 6$ and $m \ge 2$: `starCriticalHost 12 6` is
not two-color edge-Ramsey for `(starGraph (0 : Fin 7), starPlusEdge m)`. -/
theorem not_isEdgeRamsey₂_starCriticalHost_twelve_six {m : ℕ} (hm : 2 ≤ m) :
    ¬ (starCriticalHost 12 6).IsEdgeRamsey₂
      (starGraph (0 : Fin 7)) (starPlusEdge m) :=
  not_isEdgeRamsey₂_starCriticalHost_two_mul (n := 6) (by decide) hm

/-- Case 3 arrowing for `starCriticalHost`: whenever `3 ≤ n`, `3 ≤ m`, and `m - 2 < n`,
`starCriticalHost (2 * n) (n + 1)` is two-color edge-Ramsey for
`(starGraph (0 : Fin (n + 1)), starPlusEdge m)`. -/
theorem isEdgeRamsey₂_starCriticalHost_two_mul_succ_of_gt {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hgt : m - 2 < n) :
    (starCriticalHost (2 * n) (n + 1)).IsEdgeRamsey₂
      (starGraph (0 : Fin (n + 1))) (starPlusEdge m) := by
  have hn1 : 1 ≤ n := Nat.le_trans (by decide) hn
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hmn : m ≤ n + 1 := by omega
  have hN₁ : 2 * n ≤ 2 * n := le_rfl
  have hN₂ : n + m - 1 ≤ 2 * n := by omega
  rw [isEdgeRamsey₂_iff]
  intro C
  by_contra h
  rw [not_or] at h
  obtain ⟨hnostar, hnoplus⟩ := h
  let C₀ : TopEdgeLabeling (Fin (2 * n)) (Fin 2) :=
    C.pullback (starCriticalHostCoreEmbedding (2 * n) (n + 1)).toHom
  have hcore : ∀ i : Fin (2 * n), (C₀.labelGraph 0).degree i = n - 1 :=
    core_labelGraph_zero_degree_eq_sub_one C hn1 hm2 hN₁ hN₂ hnostar hnoplus
  have hblue : ∀ i : Fin (2 * n), i.val < n + 1 → (C.labelGraph 1).Adj none (some i) := by
    intro i hi
    rcases C.labelGraph_zero_or_one_adj_of_adj (starCriticalHost_adj_none_some.mpr hi) with h0 | h1
    · exfalso
      have hdeg := degree_labelGraph_starCriticalHost_some C 0 i
      rw [ite_eq_left_of_eq_true _ _ (eq_true h0)] at hdeg
      have hdeg_eq : (C.labelGraph 0).degree (some i) = n := by
        rw [hdeg]
        change (C₀.labelGraph 0).degree i + 1 = n
        have hi_deg := hcore i
        omega
      exact hnostar (starGraph_isContained_iff_exists_le_degree.mpr ⟨some i, by omega⟩)
    · exact h1
  classical
  let T : Finset (Fin (2 * n)) := Finset.univ.filter (fun i : Fin (2 * n) ↦ i.val < n + 1)
  have hT_eq : T = Finset.univ.map (Fin.castLEEmb (by omega : n + 1 ≤ 2 * n)) := by
    ext i
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.coe_castLEEmb]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  have hT_card : #T = n + 1 := by rw [hT_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let S : Finset (Option (Fin (2 * n))) := T.map ⟨Option.some, Option.some_injective (Fin (2 * n))⟩
  have hS_sub : S ⊆ (C.labelGraph 1).neighborFinset none := by
    intro u hu
    simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk] at hu
    obtain ⟨i, hiT, rfl⟩ := hu
    exact ((C.labelGraph 1).mem_neighborFinset none (some i)).mpr
      (hblue i (Finset.mem_filter.mp hiT).2)
  have hdeg_none : m ≤ (C.labelGraph 1).degree none := by
    rw [← card_neighborFinset_eq_degree]
    have hle_card := Finset.card_le_card hS_sub
    have hScard : #S = n + 1 := by rw [Finset.card_map, hT_card]
    omega
  exact hnostar (starGraph_isContained_labelGraph_zero_of_blue_subset (T := T) C hm2 hnoplus
    hdeg_none (fun i hi ↦ hblue i (Finset.mem_filter.mp hi).2) hT_card.ge)

end Case3

end Papers.arxiv_1905_11380
