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
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Exact $(K_{1,n}, K_{1,m} + e)$ Ramsey Numbers

This module formalizes the exact evaluation of the two-color Ramsey numbers
$r(K_{1,n}, K_{1,m} + e)$ for all $n, m \ge 3$, represented on `SimpleGraph` as
`edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m)`:

1. **Lower-bound avoidance witnesses** across all four regimes:
   - When `Even n` and `Even m` (`2 ≤ n`, `2 ≤ m`), `diagCirculant (n + m - 2) ((n - 2) / 2)
     ((m - 2) / 2)` avoids `starGraph (0 : Fin (n + 1))` and its complement has maximum degree at
     most `m - 1` and avoids `starPlusEdge m`, giving `n + m - 1 ≤ edgeRamseyNumber₂ ...`.
   - When `Odd n` (`2 ≤ m`), `standardCirculant (n + m - 1) ((n - 1) / 2)` avoids
     `starGraph (0 : Fin (n + 1))` and its complement avoids `starPlusEdge m`, giving
     `n + m ≤ edgeRamseyNumber₂ ...`.
   - When `Odd m` (`1 ≤ n`, `2 ≤ m`), `(standardCirculant (n + m - 1) ((m - 1) / 2))ᶜ` avoids
     `starGraph (0 : Fin (n + 1))` and its complement `standardCirculant (n + m - 1) ((m - 1) / 2)`
     avoids `starPlusEdge m`, giving `n + m ≤ edgeRamseyNumber₂ ...`.
   - For all `1 ≤ n` and `2 ≤ m`, `twoCliqueGraph n` avoids `starGraph (0 : Fin (n + 1))` and its
     bipartite (hence triangle-free) complement `(twoCliqueGraph n)ᶜ` avoids `starPlusEdge m`,
     giving `2 * n + 1 ≤ edgeRamseyNumber₂ ...`.
2. **Upper-bound arrowing proofs** matching the three piecewise values:
   - Handshaking parity argument on `Fin (n + m - 1)` when `Even n`, `Even m`, and `n ≤ m - 2`.
   - Direct complement-degree star forcing on `Fin (n + m)` whenever `n ≤ m - 2`.
   - Complement-neighborhood clique forcing on `Fin (2 * n + 1)` whenever `m - 2 < n`.
3. **Exact piecewise evaluation and concrete witnesses**:
   - All casewise equalities and the unified piecewise theorem
     `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge`.
   - Concrete critical coloring evaluations for $(K_{1,8}, K_{1,10} + e)$ on `Fin 16` (`r = 17`)
     and $(K_{1,6}, K_{1,7} + e)$ on `Fin 12` (`r = 13`).
   - General and concrete refutations of the summary formula `n + m + 1` in the even-even regime
     (`n ≤ m - 2`, exemplified by $r(K_{1,4}, K_{1,6} + e) = 9 \ne 11$).

## Main declarations

- `Papers.arxiv_1905_11380.degree_diagCirculant_le_of_even`,
  `Papers.arxiv_1905_11380.degree_compl_diagCirculant_le_of_even`,
  `Papers.arxiv_1905_11380.maxDegree_compl_diagCirculant_le_of_even`,
  `Papers.arxiv_1905_11380.not_starGraph_isContained_diagCirculant`,
  `Papers.arxiv_1905_11380.not_starPlusEdge_isContained_compl_diagCirculant`,
  `Papers.arxiv_1905_11380.not_isEdgeRamsey₂_top_sub_two_of_even`,
  `Papers.arxiv_1905_11380.sub_one_le_edgeRamseyNumber₂_starGraph_starPlusEdge_of_even`
- `Papers.arxiv_1905_11380.not_starGraph_isContained_standardCirculant`,
  `Papers.arxiv_1905_11380.not_starPlusEdge_isContained_compl_standardCirculant`,
  `Papers.arxiv_1905_11380.not_isEdgeRamsey₂_top_sub_one_of_odd_left`,
  `Papers.arxiv_1905_11380.add_le_edgeRamseyNumber₂_starGraph_starPlusEdge_of_odd_left`
- `Papers.arxiv_1905_11380.not_starGraph_isContained_compl_standardCirculant`,
  `Papers.arxiv_1905_11380.not_starPlusEdge_isContained_standardCirculant`,
  `Papers.arxiv_1905_11380.not_isEdgeRamsey₂_top_sub_one_of_odd_right`,
  `Papers.arxiv_1905_11380.add_le_edgeRamseyNumber₂_starGraph_starPlusEdge_of_odd_right`
- `Papers.arxiv_1905_11380.not_starGraph_isContained_twoCliqueGraph`,
  `Papers.arxiv_1905_11380.not_starPlusEdge_isContained_compl_twoCliqueGraph`,
  `Papers.arxiv_1905_11380.not_isEdgeRamsey₂_top_two_mul`,
  `Papers.arxiv_1905_11380.two_mul_add_one_le_edgeRamseyNumber₂_starGraph_starPlusEdge`
- `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_le_of_even_of_le`,
  `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_le_of_le`,
  `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_le_of_gt`
- `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_of_even_of_le`,
  `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_of_odd_left_of_le`,
  `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_of_even_odd_of_le`,
  `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_of_odd_or_odd_of_le`,
  `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_of_gt`,
  `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge`
- `Papers.arxiv_1905_11380.not_starGraph_isContained_diagCirculant_sixteen_three_four`,
  `Papers.arxiv_1905_11380.not_starPlusEdge_isContained_compl_diagCirculant_sixteen_three_four`,
  `Papers.arxiv_1905_11380.not_isEdgeRamsey₂_top_sixteen_starGraph_eight_starPlusEdge_ten`,
  `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_eight_starPlusEdge_ten`,
  `Papers.arxiv_1905_11380.not_starGraph_isContained_twoCliqueGraph_six`,
  `Papers.arxiv_1905_11380.not_starPlusEdge_isContained_compl_twoCliqueGraph_six`,
  `Papers.arxiv_1905_11380.not_isEdgeRamsey₂_top_twelve_starGraph_six_starPlusEdge_seven`,
  `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_six_starPlusEdge_seven`,
  `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_ne_add_add_one_of_even_of_le`,
  `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_four_starPlusEdge_six`

## Source correspondence

Source file:
`Star_critical_Ramsey_numbers_related_to_stars_vs__K__1,n_+e_.tex`
(`arXiv:1905.11380v3`):

- Section 3, Lemma 1 (`lines 72–157`):
  - Case 1 (`lines 91–107`): `Papers.arxiv_1905_11380.not_starGraph_isContained_diagCirculant`,
    `Papers.arxiv_1905_11380.not_starPlusEdge_isContained_compl_diagCirculant`,
    `Papers.arxiv_1905_11380.sub_one_le_edgeRamseyNumber₂_starGraph_starPlusEdge_of_even`,
    `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_le_of_even_of_le`,
    `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_of_even_of_le`.
  - Case 2 (`lines 110–117`): `Papers.arxiv_1905_11380.not_starGraph_isContained_standardCirculant`,
    `Papers.arxiv_1905_11380.not_starPlusEdge_isContained_compl_standardCirculant`,
    `Papers.arxiv_1905_11380.add_le_edgeRamseyNumber₂_starGraph_starPlusEdge_of_odd_left`,
    `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_le_of_le`,
    `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_of_odd_left_of_le`.
  - Case 3 (`lines 120–126`):
    `Papers.arxiv_1905_11380.not_starGraph_isContained_compl_standardCirculant`,
    `Papers.arxiv_1905_11380.not_starPlusEdge_isContained_standardCirculant`,
    `Papers.arxiv_1905_11380.add_le_edgeRamseyNumber₂_starGraph_starPlusEdge_of_odd_right`,
    `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_le_of_le`,
    `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_of_even_odd_of_le`,
    `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_of_odd_or_odd_of_le`.
  - Case 4 (`lines 129–155`): `Papers.arxiv_1905_11380.not_starGraph_isContained_twoCliqueGraph`,
    `Papers.arxiv_1905_11380.not_starPlusEdge_isContained_compl_twoCliqueGraph`,
    `Papers.arxiv_1905_11380.two_mul_add_one_le_edgeRamseyNumber₂_starGraph_starPlusEdge`,
    `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_le_of_gt`,
    `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_of_gt`.
  - Unified formula (`lines 74–84`):
    `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge`.
- Section 3, Figure 1 (`line 103`, $n = 8, m = 10$ on $K_{16}$):
  `Papers.arxiv_1905_11380.not_starGraph_isContained_diagCirculant_sixteen_three_four`,
  `Papers.arxiv_1905_11380.not_starPlusEdge_isContained_compl_diagCirculant_sixteen_three_four`,
  `Papers.arxiv_1905_11380.not_isEdgeRamsey₂_top_sixteen_starGraph_eight_starPlusEdge_ten`,
  `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_eight_starPlusEdge_ten`.
- Section 3, Figure 2 (`line 138`, $n = 6, m = 7$ on $K_{12}$):
  `Papers.arxiv_1905_11380.not_starGraph_isContained_twoCliqueGraph_six`,
  `Papers.arxiv_1905_11380.not_starPlusEdge_isContained_compl_twoCliqueGraph_six`,
  `Papers.arxiv_1905_11380.not_isEdgeRamsey₂_top_twelve_starGraph_six_starPlusEdge_seven`,
  `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_six_starPlusEdge_seven`.
- Section 4 (`line 230`, summary statement $n + m + 1$ vs. $n + m - 1$):
  `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_ne_add_add_one_of_even_of_le`,
  `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_four_starPlusEdge_six`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the note on Section 4 (`line 230`), where
`edgeRamseyNumber₂_starGraph_starPlusEdge_ne_add_add_one_of_even_of_le` and
`edgeRamseyNumber₂_starGraph_four_starPlusEdge_six` ($9 \ne 11$) witness $n + m - 1$ vs.
$n + m + 1$.
-/

public section

namespace Papers.arxiv_1905_11380

open SimpleGraph
open scoped Papers.arxiv_1905_11380

/-! ### 1. Lower-Bound Avoidance Witnesses -/

section LowerBounds

private lemma not_starGraph_isContained_of_forall_degree_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hdeg : ∀ v : V, G.degree v < n) :
    ¬ (starGraph (0 : Fin (n + 1)) ⊑ G) := by
  rw [starGraph_isContained_iff_exists_le_degree]
  rintro ⟨v, hv⟩
  exact Nat.not_lt_of_ge hv (hdeg v)

private lemma not_starPlusEdge_isContained_of_forall_degree_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hm : 2 ≤ m)
    (hdeg : ∀ v : V, G.degree v < m) :
    ¬ (starPlusEdge m ⊑ G) := by
  rw [starPlusEdge_isContained_iff hm]
  rintro ⟨v, hv, -⟩
  exact Nat.not_lt_of_ge hv (hdeg v)

private lemma not_isEdgeRamsey₂_top_of_avoid {V W₀ W₁ : Type*} {G : SimpleGraph V}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (h₀ : ¬ H₀ ⊑ G) (h₁ : ¬ H₁ ⊑ Gᶜ) :
    ¬ (⊤ : SimpleGraph V).IsEdgeRamsey₂ H₀ H₁ := by
  rw [isEdgeRamsey₂_top_iff_isContained_or_compl]
  exact not_forall.mpr ⟨G, not_or.mpr ⟨h₀, h₁⟩⟩

private lemma even_add_sub_two_of_even {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hne : Even n) (hme : Even m) : Even (n + m - 2) := by
  rcases hne with ⟨k, rfl⟩
  rcases hme with ⟨l, rfl⟩
  exact ⟨k + l - 1, by omega⟩

/-- Every vertex of the antipodal-diagonal circulant graph
`diagCirculant (n + m - 2) ((n - 2) / 2) ((m - 2) / 2)` has degree at most `n - 1` when `n` and
`m` are even with `2 ≤ n` and `2 ≤ m`. -/
theorem degree_diagCirculant_le_of_even {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hne : Even n) (hme : Even m) (u : Fin (n + m - 2)) :
    (diagCirculant (n + m - 2) ((n - 2) / 2) ((m - 2) / 2)).degree u ≤ n - 1 := by
  have hEven : Even (n + m - 2) := even_add_sub_two_of_even hn hm hne hme
  have hr : 2 * ((n - 2) / 2) < n + m - 2 := by
    rcases hne with ⟨k, rfl⟩
    omega
  rw [degree_diagCirculant hEven hr u]
  rcases hne with ⟨k, rfl⟩
  split_ifs <;> omega

/-- Every vertex of `(diagCirculant (n + m - 2) ((n - 2) / 2) ((m - 2) / 2))ᶜ` has degree at most
`m - 1` when `n` and `m` are even with `2 ≤ n` and `2 ≤ m`. -/
theorem degree_compl_diagCirculant_le_of_even {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hne : Even n) (hme : Even m) (u : Fin (n + m - 2)) :
    (diagCirculant (n + m - 2) ((n - 2) / 2) ((m - 2) / 2))ᶜ.degree u ≤ m - 1 := by
  have hEven : Even (n + m - 2) := even_add_sub_two_of_even hn hm hne hme
  have hr : 2 * ((n - 2) / 2) < n + m - 2 := by
    rcases hne with ⟨k, rfl⟩
    omega
  rw [degree_compl_diagCirculant hEven hr u]
  rcases hne with ⟨k, rfl⟩
  split_ifs <;> omega

/-- The complement graph `(diagCirculant (n + m - 2) ((n - 2) / 2) ((m - 2) / 2))ᶜ` has maximum
degree at most `m - 1` whenever `n` and `m` are even with `2 ≤ n` and `2 ≤ m`. -/
theorem maxDegree_compl_diagCirculant_le_of_even {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hne : Even n) (hme : Even m) :
    (diagCirculant (n + m - 2) ((n - 2) / 2) ((m - 2) / 2))ᶜ.maxDegree ≤ m - 1 :=
  maxDegree_le_of_forall_degree_le _ (m - 1) (degree_compl_diagCirculant_le_of_even hn hm hne hme)

/-- For even `n, m ≥ 2`, `diagCirculant (n + m - 2) ((n - 2) / 2) ((m - 2) / 2)` contains no copy
of `starGraph (0 : Fin (n + 1))`. -/
theorem not_starGraph_isContained_diagCirculant {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hne : Even n) (hme : Even m) :
    ¬ (starGraph (0 : Fin (n + 1)) ⊑ diagCirculant (n + m - 2) ((n - 2) / 2) ((m - 2) / 2)) :=
  not_starGraph_isContained_of_forall_degree_lt fun u ↦
    lt_of_le_of_lt (degree_diagCirculant_le_of_even hn hm hne hme u) (by omega)

/-- For even `n, m ≥ 2`, `(diagCirculant (n + m - 2) ((n - 2) / 2) ((m - 2) / 2))ᶜ` contains no
copy of `starPlusEdge m`. -/
theorem not_starPlusEdge_isContained_compl_diagCirculant {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hne : Even n) (hme : Even m) :
    ¬ (starPlusEdge m ⊑ (diagCirculant (n + m - 2) ((n - 2) / 2) ((m - 2) / 2))ᶜ) :=
  not_starPlusEdge_isContained_of_forall_degree_lt hm fun u ↦
    lt_of_le_of_lt (degree_compl_diagCirculant_le_of_even hn hm hne hme u) (by omega)

/-- For even `n, m ≥ 2`, the complete graph on `n + m - 2` vertices is not two-color edge-Ramsey
for `(starGraph (0 : Fin (n + 1)), starPlusEdge m)`. -/
theorem not_isEdgeRamsey₂_top_sub_two_of_even {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hne : Even n) (hme : Even m) :
    ¬ (⊤ : SimpleGraph (Fin (n + m - 2))).IsEdgeRamsey₂
      (starGraph (0 : Fin (n + 1))) (starPlusEdge m) :=
  not_isEdgeRamsey₂_top_of_avoid
    (not_starGraph_isContained_diagCirculant hn hm hne hme)
    (not_starPlusEdge_isContained_compl_diagCirculant hn hm hne hme)

/-- Even-even lower bound: for even `n, m ≥ 2`,
`n + m - 1 ≤ edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m)`. -/
theorem sub_one_le_edgeRamseyNumber₂_starGraph_starPlusEdge_of_even {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hne : Even n) (hme : Even m) :
    n + m - 1 ≤ edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) := by
  have hlt := lt_edgeRamseyNumber₂_of_avoid
    (not_starGraph_isContained_diagCirculant hn hm hne hme)
    (not_starPlusEdge_isContained_compl_diagCirculant hn hm hne hme)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hlt
  omega

/-- For odd `n` and `1 ≤ m`, `standardCirculant (n + m - 1) ((n - 1) / 2)` contains no copy of
`starGraph (0 : Fin (n + 1))`. -/
theorem not_starGraph_isContained_standardCirculant {n m : ℕ} (hm : 1 ≤ m) (hno : Odd n) :
    ¬ (starGraph (0 : Fin (n + 1)) ⊑ standardCirculant (n + m - 1) ((n - 1) / 2)) := by
  rcases hno with ⟨k, rfl⟩
  have hr : 2 * ((2 * k + 1 - 1) / 2) < 2 * k + 1 + m - 1 := by omega
  refine not_starGraph_isContained_of_forall_degree_lt fun u ↦ ?_
  rw [degree_standardCirculant hr u]
  omega

/-- For odd `n` and `2 ≤ m`, `(standardCirculant (n + m - 1) ((n - 1) / 2))ᶜ` contains no copy of
`starPlusEdge m`. -/
theorem not_starPlusEdge_isContained_compl_standardCirculant {n m : ℕ} (hm : 2 ≤ m)
    (hno : Odd n) :
    ¬ (starPlusEdge m ⊑ (standardCirculant (n + m - 1) ((n - 1) / 2))ᶜ) := by
  rcases hno with ⟨k, rfl⟩
  have hr : 2 * ((2 * k + 1 - 1) / 2) < 2 * k + 1 + m - 1 := by omega
  refine not_starPlusEdge_isContained_of_forall_degree_lt hm fun u ↦ ?_
  rw [degree_compl_standardCirculant hr u]
  omega

/-- For odd `n` and `2 ≤ m`, the complete graph on `n + m - 1` vertices is not two-color edge-Ramsey
for `(starGraph (0 : Fin (n + 1)), starPlusEdge m)`. -/
theorem not_isEdgeRamsey₂_top_sub_one_of_odd_left {n m : ℕ} (hm : 2 ≤ m) (hno : Odd n) :
    ¬ (⊤ : SimpleGraph (Fin (n + m - 1))).IsEdgeRamsey₂
      (starGraph (0 : Fin (n + 1))) (starPlusEdge m) :=
  not_isEdgeRamsey₂_top_of_avoid
    (not_starGraph_isContained_standardCirculant (by omega) hno)
    (not_starPlusEdge_isContained_compl_standardCirculant hm hno)

/-- Odd-left lower bound: for odd `n` and `2 ≤ m`,
`n + m ≤ edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m)`. -/
theorem add_le_edgeRamseyNumber₂_starGraph_starPlusEdge_of_odd_left {n m : ℕ}
    (hm : 2 ≤ m) (hno : Odd n) :
    n + m ≤ edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) := by
  have hlt := lt_edgeRamseyNumber₂_of_avoid
    (not_starGraph_isContained_standardCirculant (by omega) hno)
    (not_starPlusEdge_isContained_compl_standardCirculant hm hno)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hlt
  rcases hno with ⟨k, rfl⟩
  omega

/-- For `1 ≤ n` and odd `m`, `(standardCirculant (n + m - 1) ((m - 1) / 2))ᶜ` contains no copy of
`starGraph (0 : Fin (n + 1))`. -/
theorem not_starGraph_isContained_compl_standardCirculant {n m : ℕ} (hn : 1 ≤ n)
    (hmo : Odd m) :
    ¬ (starGraph (0 : Fin (n + 1)) ⊑ (standardCirculant (n + m - 1) ((m - 1) / 2))ᶜ) := by
  rcases hmo with ⟨k, rfl⟩
  have hr : 2 * ((2 * k + 1 - 1) / 2) < n + (2 * k + 1) - 1 := by omega
  refine not_starGraph_isContained_of_forall_degree_lt fun u ↦ ?_
  rw [degree_compl_standardCirculant hr u]
  omega

/-- For `1 ≤ n` and odd `m ≥ 2`, `standardCirculant (n + m - 1) ((m - 1) / 2)` contains no copy of
`starPlusEdge m`. -/
theorem not_starPlusEdge_isContained_standardCirculant {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    (hmo : Odd m) :
    ¬ (starPlusEdge m ⊑ standardCirculant (n + m - 1) ((m - 1) / 2)) := by
  rcases hmo with ⟨k, rfl⟩
  have hr : 2 * ((2 * k + 1 - 1) / 2) < n + (2 * k + 1) - 1 := by omega
  refine not_starPlusEdge_isContained_of_forall_degree_lt hm fun u ↦ ?_
  rw [degree_standardCirculant hr u]
  omega

/-- For `1 ≤ n` and odd `m ≥ 2`, the complete graph on `n + m - 1` vertices is not two-color
edge-Ramsey for `(starGraph (0 : Fin (n + 1)), starPlusEdge m)`. -/
theorem not_isEdgeRamsey₂_top_sub_one_of_odd_right {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    (hmo : Odd m) :
    ¬ (⊤ : SimpleGraph (Fin (n + m - 1))).IsEdgeRamsey₂
      (starGraph (0 : Fin (n + 1))) (starPlusEdge m) :=
  not_isEdgeRamsey₂_top_of_avoid
    (not_starGraph_isContained_compl_standardCirculant hn hmo)
    (by
      rw [compl_compl]
      exact not_starPlusEdge_isContained_standardCirculant hn hm hmo)

/-- Odd-right lower bound: for `1 ≤ n` and odd `m ≥ 2`,
`n + m ≤ edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m)`. -/
theorem add_le_edgeRamseyNumber₂_starGraph_starPlusEdge_of_odd_right {n m : ℕ}
    (hn : 1 ≤ n) (hm : 2 ≤ m) (hmo : Odd m) :
    n + m ≤ edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) := by
  have hlt := lt_edgeRamseyNumber₂_of_avoid
    (G := (standardCirculant (n + m - 1) ((m - 1) / 2))ᶜ)
    (not_starGraph_isContained_compl_standardCirculant hn hmo)
    (by
      rw [compl_compl]
      exact not_starPlusEdge_isContained_standardCirculant hn hm hmo)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hlt
  rcases hmo with ⟨k, rfl⟩
  omega

/-- For `1 ≤ n`, `twoCliqueGraph n` contains no copy of `starGraph (0 : Fin (n + 1))`. -/
theorem not_starGraph_isContained_twoCliqueGraph {n : ℕ} (hn : 1 ≤ n) :
    ¬ (starGraph (0 : Fin (n + 1)) ⊑ twoCliqueGraph n) :=
  not_starGraph_isContained_of_forall_degree_lt fun u ↦ by
    rw [degree_twoCliqueGraph u]
    omega

/-- For every `n : ℕ` and `2 ≤ m`, `(twoCliqueGraph n)ᶜ` contains no copy of `starPlusEdge m`. -/
theorem not_starPlusEdge_isContained_compl_twoCliqueGraph {n m : ℕ} (hm : 2 ≤ m) :
    ¬ (starPlusEdge m ⊑ (twoCliqueGraph n)ᶜ) :=
  not_starPlusEdge_isContained_of_cliqueFree_three hm (cliqueFree_three_compl_twoCliqueGraph n)

/-- For `1 ≤ n` and `2 ≤ m`, the complete graph on `2 * n` vertices is not two-color edge-Ramsey
for `(starGraph (0 : Fin (n + 1)), starPlusEdge m)`. -/
theorem not_isEdgeRamsey₂_top_two_mul {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    ¬ (⊤ : SimpleGraph (Fin (2 * n))).IsEdgeRamsey₂
      (starGraph (0 : Fin (n + 1))) (starPlusEdge m) :=
  not_isEdgeRamsey₂_top_of_avoid
    (not_starGraph_isContained_twoCliqueGraph hn)
    (not_starPlusEdge_isContained_compl_twoCliqueGraph hm)

/-- Universal two-clique lower bound: for all `1 ≤ n` and `2 ≤ m`,
`2 * n + 1 ≤ edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m)`. -/
theorem two_mul_add_one_le_edgeRamseyNumber₂_starGraph_starPlusEdge {n m : ℕ}
    (hn : 1 ≤ n) (hm : 2 ≤ m) :
    2 * n + 1 ≤ edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) := by
  have hlt := lt_edgeRamseyNumber₂_of_avoid
    (not_starGraph_isContained_twoCliqueGraph hn)
    (not_starPlusEdge_isContained_compl_twoCliqueGraph (n := n) hm)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hlt
  exact hlt

end LowerBounds

/-! ### 2. Upper-Bound Arrowing Theorems -/

section UpperBounds

/-- Even-even upper bound: when `3 ≤ n`, `3 ≤ m`, `Even n`, `Even m`, and `n ≤ m - 2`, the
complete graph on `n + m - 1` vertices forces `starGraph (0 : Fin (n + 1))` or `starPlusEdge m` via
the handshaking parity lemma. -/
theorem edgeRamseyNumber₂_starGraph_starPlusEdge_le_of_even_of_le {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hne : Even n) (hme : Even m) (hle : n ≤ m - 2) :
    edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) ≤ n + m - 1 := by
  classical
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  intro G
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨hG, hGc⟩ := hnot
  have hdeg_le : ∀ v : Fin (n + m - 1), G.degree v ≤ n - 1 := fun v ↦ by
    by_contra! hgt
    exact hG (starGraph_isContained_iff_exists_le_degree.mpr ⟨v, by omega⟩)
  have hex : ∃ v₀ : Fin (n + m - 1), G.degree v₀ ≤ n - 2 := by
    by_contra! hall
    have hodd_deg : ∀ v : Fin (n + m - 1), Odd (G.degree v) := fun v ↦ by
      have h1 := hdeg_le v
      have h2 := hall v
      rcases hne with ⟨k, rfl⟩
      exact ⟨k - 1, by omega⟩
    have hfilter : Finset.univ.filter (fun v : Fin (n + m - 1) ↦ Odd (G.degree v)) = Finset.univ :=
      Finset.filter_eq_self.mpr fun v _ ↦ hodd_deg v
    have heven_card : Even (n + m - 1) := by
      simpa [hfilter] using G.even_card_odd_degree_vertices
    rcases hne with ⟨k, rfl⟩
    rcases hme with ⟨l, rfl⟩
    rcases heven_card with ⟨t, ht⟩
    omega
  obtain ⟨v₀, hv₀⟩ := hex
  have hcompl_deg : m ≤ Gᶜ.degree v₀ := by
    have hsum := degree_add_degree_compl_fin G v₀
    omega
  exact hG (starGraph_isContained_of_not_starPlusEdge_compl
    (by omega) (by omega) hGc hcompl_deg)

/-- Upper bound for `n ≤ m - 2`: when `3 ≤ n`, `3 ≤ m`, and `n ≤ m - 2`,
`edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) ≤ n + m`. -/
theorem edgeRamseyNumber₂_starGraph_starPlusEdge_le_of_le {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hle : n ≤ m - 2) :
    edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) ≤ n + m := by
  classical
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  intro G
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨hG, hGc⟩ := hnot
  let v₀ : Fin (n + m) := ⟨0, by omega⟩
  have hdeg_v₀ : G.degree v₀ ≤ n - 1 := by
    by_contra! hgt
    exact hG (starGraph_isContained_iff_exists_le_degree.mpr ⟨v₀, by omega⟩)
  have hcompl_deg : m ≤ Gᶜ.degree v₀ := by
    have hsum := degree_add_degree_compl_fin G v₀
    omega
  exact hG (starGraph_isContained_of_not_starPlusEdge_compl
    (by omega) (by omega) hGc hcompl_deg)

/-- Upper bound for `m - 2 < n`: when `3 ≤ n`, `3 ≤ m`, and `m - 2 < n`,
`edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) ≤ 2 * n + 1`. -/
theorem edgeRamseyNumber₂_starGraph_starPlusEdge_le_of_gt {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hgt : m - 2 < n) :
    edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) ≤ 2 * n + 1 := by
  classical
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  intro G
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨hG, hGc⟩ := hnot
  let v₀ : Fin (2 * n + 1) := ⟨0, by omega⟩
  have hdeg_v₀ : G.degree v₀ ≤ n - 1 := by
    by_contra! hlt
    exact hG (starGraph_isContained_iff_exists_le_degree.mpr ⟨v₀, by omega⟩)
  have hcompl_deg : n + 1 ≤ Gᶜ.degree v₀ := by
    have hsum := degree_add_degree_compl_fin G v₀
    omega
  have hclq :
      G.IsClique ((Gᶜ.neighborFinset v₀ : Finset (Fin (2 * n + 1))) : Set (Fin (2 * n + 1))) := by
    rw [coe_neighborFinset]
    exact isClique_neighborSet_compl_of_not_starPlusEdge_compl (by omega) hGc (by omega)
  have hcard : n + 1 ≤ (Gᶜ.neighborFinset v₀).card := by
    rw [card_neighborFinset_eq_degree]
    exact hcompl_deg
  exact hG (starGraph_isContained_of_isClique_card hclq hcard)

end UpperBounds

/-! ### 3. Exact Ramsey Number Evaluations -/

section ExactEvaluation

/-- Even-even case of the `(K_{1,n}, K_{1,m} + e)` Ramsey number: for `3 ≤ n`, `3 ≤ m`, `Even n`,
`Even m`, and `n ≤ m - 2`,
`edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = n + m - 1`. -/
theorem edgeRamseyNumber₂_starGraph_starPlusEdge_of_even_of_le {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hne : Even n) (hme : Even m) (hle : n ≤ m - 2) :
    edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = n + m - 1 :=
  le_antisymm
    (edgeRamseyNumber₂_starGraph_starPlusEdge_le_of_even_of_le hn hm hne hme hle)
    (sub_one_le_edgeRamseyNumber₂_starGraph_starPlusEdge_of_even (by omega) (by omega) hne hme)

/-- Odd-left case of the `(K_{1,n}, K_{1,m} + e)` Ramsey number: for `3 ≤ n`, `3 ≤ m`, `Odd n`,
and `n ≤ m - 2`, `edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = n + m`. -/
theorem edgeRamseyNumber₂_starGraph_starPlusEdge_of_odd_left_of_le {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hno : Odd n) (hle : n ≤ m - 2) :
    edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = n + m :=
  le_antisymm
    (edgeRamseyNumber₂_starGraph_starPlusEdge_le_of_le hn hm hle)
    (add_le_edgeRamseyNumber₂_starGraph_starPlusEdge_of_odd_left (by omega) hno)

/-- Combined odd-parity case for `n ≤ m - 2`: for `3 ≤ n`, `3 ≤ m`, `Odd n ∨ Odd m`, and
`n ≤ m - 2`, `edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = n + m`. -/
theorem edgeRamseyNumber₂_starGraph_starPlusEdge_of_odd_or_odd_of_le {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hodd : Odd n ∨ Odd m) (hle : n ≤ m - 2) :
    edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = n + m := by
  refine le_antisymm (edgeRamseyNumber₂_starGraph_starPlusEdge_le_of_le hn hm hle) ?_
  rcases hodd with hno | hmo
  · exact add_le_edgeRamseyNumber₂_starGraph_starPlusEdge_of_odd_left (by omega) hno
  · exact add_le_edgeRamseyNumber₂_starGraph_starPlusEdge_of_odd_right (by omega) (by omega) hmo

/-- Even-odd case of the `(K_{1,n}, K_{1,m} + e)` Ramsey number: for `3 ≤ n`, `3 ≤ m`, `Even n`,
`Odd m`, and `n ≤ m - 2`,
`edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = n + m`. -/
theorem edgeRamseyNumber₂_starGraph_starPlusEdge_of_even_odd_of_le {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hne : Even n) (hmo : Odd m) (hle : n ≤ m - 2) :
    edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = n + m :=
  le_antisymm
    (edgeRamseyNumber₂_starGraph_starPlusEdge_le_of_le hn hm hle)
    (add_le_edgeRamseyNumber₂_starGraph_starPlusEdge_of_odd_right
      (by rcases hne with ⟨k, rfl⟩; omega) (by omega) hmo)

/-- Large-left-star case of the `(K_{1,n}, K_{1,m} + e)` Ramsey number: for `3 ≤ n`, `3 ≤ m`, and
`m - 2 < n`, `edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = 2 * n + 1`. -/
theorem edgeRamseyNumber₂_starGraph_starPlusEdge_of_gt {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hgt : m - 2 < n) :
    edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = 2 * n + 1 :=
  le_antisymm
    (edgeRamseyNumber₂_starGraph_starPlusEdge_le_of_gt hn hm hgt)
    (two_mul_add_one_le_edgeRamseyNumber₂_starGraph_starPlusEdge (by omega) (by omega))

/-- Complete piecewise characterization of the two-color Ramsey number
`edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m)` for all `3 ≤ n` and `3 ≤ m`. -/
theorem edgeRamseyNumber₂_starGraph_starPlusEdge {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) =
      if n ≤ m - 2 then
        if Even n ∧ Even m then n + m - 1 else n + m
      else 2 * n + 1 := by
  split_ifs with hle heven
  · exact edgeRamseyNumber₂_starGraph_starPlusEdge_of_even_of_le hn hm heven.1 heven.2 hle
  · have hodd : Odd n ∨ Odd m := by
      rcases not_and_or.mp heven with hne | hme
      · exact Or.inl (Nat.not_even_iff_odd.mp hne)
      · exact Or.inr (Nat.not_even_iff_odd.mp hme)
    exact edgeRamseyNumber₂_starGraph_starPlusEdge_of_odd_or_odd_of_le hn hm hodd hle
  · exact edgeRamseyNumber₂_starGraph_starPlusEdge_of_gt hn hm (Nat.lt_of_not_le hle)

end ExactEvaluation

/-! ### 4. Concrete Critical-Coloring and Discrepancy Witnesses -/

section ConcreteWitnesses

/-- The `16`-vertex antipodal-diagonal circulant `diagCirculant 16 3 4` avoids `K_{1,8}`
(`starGraph (0 : Fin 9)`). -/
theorem not_starGraph_isContained_diagCirculant_sixteen_three_four :
    ¬ (starGraph (0 : Fin 9) ⊑ diagCirculant 16 3 4) :=
  not_starGraph_isContained_diagCirculant (n := 8) (m := 10)
    (by omega) (by omega) ⟨4, rfl⟩ ⟨5, rfl⟩

/-- The complement `(diagCirculant 16 3 4)ᶜ` avoids `K_{1,10} + e` (`starPlusEdge 10`). -/
theorem not_starPlusEdge_isContained_compl_diagCirculant_sixteen_three_four :
    ¬ (starPlusEdge 10 ⊑ (diagCirculant 16 3 4)ᶜ) :=
  not_starPlusEdge_isContained_compl_diagCirculant (n := 8) (m := 10)
    (by omega) (by omega) ⟨4, rfl⟩ ⟨5, rfl⟩

/-- The complete graph $K_{16}$ is not edge-Ramsey for `(K_{1,8}, K_{1,10} + e)`. -/
theorem not_isEdgeRamsey₂_top_sixteen_starGraph_eight_starPlusEdge_ten :
    ¬ (⊤ : SimpleGraph (Fin 16)).IsEdgeRamsey₂ (starGraph (0 : Fin 9)) (starPlusEdge 10) :=
  not_isEdgeRamsey₂_top_sub_two_of_even (n := 8) (m := 10)
    (by omega) (by omega) ⟨4, rfl⟩ ⟨5, rfl⟩

/-- Exact evaluation $r(K_{1,8}, K_{1,10} + e) = 17$. -/
theorem edgeRamseyNumber₂_starGraph_eight_starPlusEdge_ten :
    edgeRamseyNumber₂ (starGraph (0 : Fin 9)) (starPlusEdge 10) = 17 :=
  edgeRamseyNumber₂_starGraph_starPlusEdge_of_even_of_le (n := 8) (m := 10)
    (by omega) (by omega) ⟨4, rfl⟩ ⟨5, rfl⟩ (by omega)

/-- The `12`-vertex two-clique graph `twoCliqueGraph 6` avoids `K_{1,6}`
(`starGraph (0 : Fin 7)`). -/
theorem not_starGraph_isContained_twoCliqueGraph_six :
    ¬ (starGraph (0 : Fin 7) ⊑ twoCliqueGraph 6) :=
  not_starGraph_isContained_twoCliqueGraph (n := 6) (by omega)

/-- The bipartite complement `(twoCliqueGraph 6)ᶜ` avoids `K_{1,7} + e` (`starPlusEdge 7`). -/
theorem not_starPlusEdge_isContained_compl_twoCliqueGraph_six :
    ¬ (starPlusEdge 7 ⊑ (twoCliqueGraph 6)ᶜ) :=
  not_starPlusEdge_isContained_compl_twoCliqueGraph (n := 6) (m := 7) (by omega)

/-- The complete graph $K_{12}$ is not edge-Ramsey for `(K_{1,6}, K_{1,7} + e)`. -/
theorem not_isEdgeRamsey₂_top_twelve_starGraph_six_starPlusEdge_seven :
    ¬ (⊤ : SimpleGraph (Fin 12)).IsEdgeRamsey₂ (starGraph (0 : Fin 7)) (starPlusEdge 7) :=
  not_isEdgeRamsey₂_top_two_mul (n := 6) (m := 7) (by omega) (by omega)

/-- Exact evaluation $r(K_{1,6}, K_{1,7} + e) = 13$. -/
theorem edgeRamseyNumber₂_starGraph_six_starPlusEdge_seven :
    edgeRamseyNumber₂ (starGraph (0 : Fin 7)) (starPlusEdge 7) = 13 :=
  edgeRamseyNumber₂_starGraph_starPlusEdge_of_gt (n := 6) (m := 7)
    (by omega) (by omega) (by omega)

/-- General refutation of the `n + m + 1` summary expression when `3 ≤ n`, `3 ≤ m`, `Even n`,
`Even m`, and `n ≤ m - 2`. -/
theorem edgeRamseyNumber₂_starGraph_starPlusEdge_ne_add_add_one_of_even_of_le {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hne : Even n) (hme : Even m) (hle : n ≤ m - 2) :
    edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) ≠ n + m + 1 := by
  rw [edgeRamseyNumber₂_starGraph_starPlusEdge_of_even_of_le hn hm hne hme hle]
  omega

/-- Concrete discrepancy witness at `n = 4, m = 6`:
`edgeRamseyNumber₂ (starGraph (0 : Fin 5)) (starPlusEdge 6) = 9` and not `4 + 6 + 1`. -/
theorem edgeRamseyNumber₂_starGraph_four_starPlusEdge_six :
    edgeRamseyNumber₂ (starGraph (0 : Fin 5)) (starPlusEdge 6) = 9 ∧
      edgeRamseyNumber₂ (starGraph (0 : Fin 5)) (starPlusEdge 6) ≠ 4 + 6 + 1 := by
  have heq : edgeRamseyNumber₂ (starGraph (0 : Fin 5)) (starPlusEdge 6) = 9 :=
    edgeRamseyNumber₂_starGraph_starPlusEdge_of_even_of_le (n := 4) (m := 6)
      (by omega) (by omega) ⟨2, rfl⟩ ⟨3, rfl⟩ (by omega)
  exact ⟨heq, by omega⟩

end ConcreteWitnesses

end Papers.arxiv_1905_11380
