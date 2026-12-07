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

public import Papers.arxiv_1905_11380.HostArrows
public import Papers.arxiv_1905_11380.RamseyNumbers

/-!
# Exact Star-Critical $(K_{1,n}, K_{1,m} + e)$ Ramsey Numbers

This module formalizes the exact evaluation of the two-color star-critical Ramsey numbers
$r_*(K_{1,n}, K_{1,m} + e)$ for all $n, m \ge 3$, represented on `SimpleGraph` as
`starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m)`:

1. **Hook–Isaak bounds (`1 ≤ r_* ≤ r - 1`)**: for all `1 ≤ n` and `1 ≤ m`, both `starGraph` and
   `starPlusEdge` have full vertex support (`support = Set.univ`), yielding
   `1 ≤ starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m)` and the upper
   bound `edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) - 1`.
2. **Exact piecewise evaluation for `3 ≤ n` and `3 ≤ m`**:
   - **Both `n, m` even and `n ≤ m - 2`**: combining `not_isEdgeRamsey₂_starCriticalHost_even_of_le`
     on `starCriticalHost (n + m - 2) (n + m - 3)` with the Hook–Isaak upper bound at
     `r(K_{1,n}, K_{1,m} + e) = n + m - 1` gives `r_*(K_{1,n}, K_{1,m} + e) = n + m - 2`.
   - **`Odd n ∨ Odd m` and `n ≤ m - 2`**: combining `isEdgeRamsey₂_starCriticalHost_one_of_le` on
     `starCriticalHost (n + m - 1) 1` at `r(K_{1,n}, K_{1,m} + e) = n + m` with the Hook–Isaak
     lower bound gives `r_*(K_{1,n}, K_{1,m} + e) = 1`.
   - **`m - 2 < n`**: combining `not_isEdgeRamsey₂_starCriticalHost_two_mul` on
     `starCriticalHost (2 * n) n` and `isEdgeRamsey₂_starCriticalHost_two_mul_succ_of_gt` on
     `starCriticalHost (2 * n) (n + 1)` at `r(K_{1,n}, K_{1,m} + e) = 2 * n + 1` gives
     `r_*(K_{1,n}, K_{1,m} + e) = n + 1`.
3. **Hook–Isaak boundary attainment and strict interior regimes**: exact `↔` characterizations of
   when `r_*(K_{1,n}, K_{1,m} + e)` attains the upper bound `r - 1` (`Even n ∧ Even m ∧ n ≤ m - 2`)
   or the lower bound `1` (`(Odd n ∨ Odd m) ∧ n ≤ m - 2`), together with the strict interior
   inequalities `1 < r_* < r - 1` whenever `m - 2 < n`.
4. **Concrete evaluations and discrepancy witnesses**: explicit evaluations for $(n = 8, m = 14)$,
   $(n = 6, 3 \le m \le 7)$, $(n = 3, m = 5)$, and $(n = 3, m = 3)$, alongside formal witnesses for
   the lower-bound attainment condition, the infimum vs. largest-$k$ phrasing and piecewise summary
   expression in the abstract, and the apex blue-neighborhood degree bound in the single-edge host.

## Main declarations (in `Papers.arxiv_1905_11380`)

- `one_le_starCriticalRamseyNumber₂_starGraph_starPlusEdge`,
  `starCriticalRamseyNumber₂_starGraph_starPlusEdge_bounds`: Hook–Isaak
  two-sided bounds for `(starGraph (0 : Fin (n + 1)), starPlusEdge m)` (`1 ≤ n`, `1 ≤ m`).
- `sub_two_le_starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_even_of_le`,
  `starCriticalRamseyNumber₂_starGraph_starPlusEdge_le_sub_two_of_even_of_le`,
  `starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_even_of_le`: exact
  evaluation `r_* = n + m - 2` when `Even n`, `Even m`, and `n ≤ m - 2`.
- `starCriticalRamseyNumber₂_starGraph_starPlusEdge_le_one_of_odd_or_odd_of_le`,
  `starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_odd_or_odd_of_le`,
  `starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_odd_left_of_le`,
  `starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_even_odd_of_le`,
  `starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_odd_right_of_le`:
  exact evaluation `r_* = 1` when `Odd n ∨ Odd m` and `n ≤ m - 2`.
- `add_one_le_starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_gt`,
  `starCriticalRamseyNumber₂_starGraph_starPlusEdge_le_add_one_of_gt`,
  `starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_gt`,
  `starCriticalRamseyNumber₂_starGraph_starPlusEdge`: exact evaluation
  `r_* = n + 1` when `m - 2 < n` and unified piecewise formula for all `3 ≤ n`, `3 ≤ m`.
- `starCriticalRamseyNumber₂_starGraph_starPlusEdge_eq_sub_one_iff`,
  `starCriticalRamseyNumber₂_starGraph_starPlusEdge_eq_one_iff`,
  `one_lt_and_lt_sub_one_starCriticalRamseyNumber₂_of_gt`: Hook–Isaak
  boundary attainment characterizations and strict interior regime.
- `edgeRamseyNumber₂_starGraph_eight_starPlusEdge_fourteen`,
  `starCriticalRamseyNumber₂_starGraph_eight_starPlusEdge_fourteen`,
  `starCriticalRamseyNumber₂_starGraph_six_starPlusEdge_of_le_seven`,
  `starCriticalRamseyNumber₂_starGraph_six_starPlusEdge_seven`,
  `edgeRamseyNumber₂_starGraph_three_starPlusEdge_five`,
  `starCriticalRamseyNumber₂_starGraph_three_starPlusEdge_five`,
  `starCriticalRamseyNumber₂_starGraph_starPlusEdge_ne_one_of_gt`,
  `starCriticalRamseyNumber₂_starGraph_three_starPlusEdge_three`,
  `isEdgeRamsey₂_starCriticalHost_six_six_starGraph_three_starPlusEdge_three`,
  `starCriticalRamseyNumber₂_starGraph_starPlusEdge_lt_add_sub_one`,
  `starCriticalRamseyNumber₂_starGraph_starPlusEdge_ne_add_sub_one`,
  `degree_labelGraph_starCriticalHost_one_none_le_one`,
  `not_exists_subset_neighborSet_none_isNClique_of_le`: concrete figure
  evaluations and discrepancy witnesses.

## Source correspondence (in `Papers.arxiv_1905_11380`)

Source file:
`Star_critical_Ramsey_numbers_related_to_stars_vs__K__1,n_+e_.tex`
(`arXiv:1905.11380v3`):

- Abstract (`line 44`):
  `isEdgeRamsey₂_starCriticalHost_six_six_starGraph_three_starPlusEdge_three`,
  `starCriticalRamseyNumber₂_starGraph_starPlusEdge_lt_add_sub_one`,
  `starCriticalRamseyNumber₂_starGraph_starPlusEdge_ne_add_sub_one`.
- Section 3, Lemma 2 (`lines 159–225`):
  - Case 1 (`lines 165, 178–194`, Figure 4 `line 189`):
    `sub_two_le_starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_even_of_le`,
    `starCriticalRamseyNumber₂_starGraph_starPlusEdge_le_sub_two_of_even_of_le`,
    `starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_even_of_le`,
    `edgeRamseyNumber₂_starGraph_eight_starPlusEdge_fourteen`,
    `starCriticalRamseyNumber₂_starGraph_eight_starPlusEdge_fourteen`.
  - Case 2 (`lines 167, 198–204`):
    `starCriticalRamseyNumber₂_starGraph_starPlusEdge_le_one_of_odd_or_odd_of_le`,
    `starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_odd_or_odd_of_le`,
    `starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_odd_left_of_le`,
    `starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_even_odd_of_le`,
    `starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_odd_right_of_le`,
    `edgeRamseyNumber₂_starGraph_three_starPlusEdge_five`,
    `starCriticalRamseyNumber₂_starGraph_three_starPlusEdge_five`,
    `degree_labelGraph_starCriticalHost_one_none_le_one`,
    `not_exists_subset_neighborSet_none_isNClique_of_le`.
  - Case 3 (`lines 169, 207–225`, Figure 5 `line 223`):
    `add_one_le_starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_gt`,
    `starCriticalRamseyNumber₂_starGraph_starPlusEdge_le_add_one_of_gt`,
    `starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_gt`,
    `starCriticalRamseyNumber₂_starGraph_six_starPlusEdge_of_le_seven`,
    `starCriticalRamseyNumber₂_starGraph_six_starPlusEdge_seven`.
  - Unified formula (`lines 159–172`):
    `starCriticalRamseyNumber₂_starGraph_starPlusEdge`.
- Section 4 (`lines 228–235`):
  `one_le_starCriticalRamseyNumber₂_starGraph_starPlusEdge`,
  `starCriticalRamseyNumber₂_starGraph_starPlusEdge_bounds`,
  `starCriticalRamseyNumber₂_starGraph_starPlusEdge_eq_sub_one_iff`,
  `starCriticalRamseyNumber₂_starGraph_starPlusEdge_eq_one_iff`,
  `one_lt_and_lt_sub_one_starCriticalRamseyNumber₂_of_gt`,
  `starCriticalRamseyNumber₂_starGraph_starPlusEdge_ne_one_of_gt`,
  `starCriticalRamseyNumber₂_starGraph_three_starPlusEdge_three`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the notes and formal discrepancy witnesses covering
Section 4 (`line 234`), the Abstract (`line 44`), and Section 3 Lemma 2 Case 2 (`line 203`).
-/

public section

namespace Papers.arxiv_1905_11380

open SimpleGraph
open scoped Papers.arxiv_1905_11380

/-! ### 1. Hook–Isaak Bounds for `(K_{1,n}, K_{1,m} + e)` -/

section HookIsaakBounds

/-- Hook–Isaak positive lower bound for `(K_{1,n}, K_{1,m} + e)`: whenever `1 ≤ n` and `1 ≤ m`,
`1 ≤ starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m)`. -/
theorem one_le_starCriticalRamseyNumber₂_starGraph_starPlusEdge {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    1 ≤ starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) :=
  one_le_starCriticalRamseyNumber₂_of_support_eq_univ
    (support_starGraph_eq_univ hn) (support_starPlusEdge_eq_univ hm)

/-- Hook–Isaak two-sided bounds for `(K_{1,n}, K_{1,m} + e)`: whenever `1 ≤ n` and `1 ≤ m`,
`starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m)` lies between `1` and
`edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) - 1`. -/
theorem starCriticalRamseyNumber₂_starGraph_starPlusEdge_bounds {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    1 ≤ starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) ∧
      starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) ≤
        edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) - 1 :=
  hook_isaak_starCriticalRamseyNumber₂_bounds
    (support_starGraph_eq_univ hn) (support_starPlusEdge_eq_univ hm)

end HookIsaakBounds

/-! ### 2. Exact Evaluation of `r_*(K_{1,n}, K_{1,m} + e)` for `n, m ≥ 3` -/

section ExactEvaluation

/-- Even-even lower bound (`3 ≤ n`, `3 ≤ m`, `Even n`, `Even m`, `n ≤ m - 2`):
`n + m - 2 ≤ starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m)`. -/
theorem sub_two_le_starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_even_of_le {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hne : Even n) (hme : Even m) (hle : n ≤ m - 2) :
    n + m - 2 ≤ starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) := by
  have hlt : n + m - 3 <
      starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) := by
    rw [lt_starCriticalRamseyNumber₂_iff,
      edgeRamseyNumber₂_starGraph_starPlusEdge_of_even_of_le hn hm hne hme hle,
      show n + m - 1 - 1 = n + m - 2 by omega]
    exact not_isEdgeRamsey₂_starCriticalHost_even_of_le hn hm hne hme hle
  omega

/-- Even-even upper bound (`3 ≤ n`, `3 ≤ m`, `Even n`, `Even m`, `n ≤ m - 2`):
`starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) ≤ n + m - 2`. -/
theorem starCriticalRamseyNumber₂_starGraph_starPlusEdge_le_sub_two_of_even_of_le {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hne : Even n) (hme : Even m) (hle : n ≤ m - 2) :
    starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) ≤ n + m - 2 := by
  have hub := starCriticalRamseyNumber₂_le_edgeRamseyNumber₂_sub_one
    (starGraph (0 : Fin (n + 1))) (starPlusEdge m)
  rw [edgeRamseyNumber₂_starGraph_starPlusEdge_of_even_of_le hn hm hne hme hle] at hub
  omega

/-- Even-even exact star-critical Ramsey number (`3 ≤ n`, `3 ≤ m`, `Even n`, `Even m`,
`n ≤ m - 2`):
`starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = n + m - 2`. -/
theorem starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_even_of_le {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hne : Even n) (hme : Even m) (hle : n ≤ m - 2) :
    starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = n + m - 2 :=
  le_antisymm
    (starCriticalRamseyNumber₂_starGraph_starPlusEdge_le_sub_two_of_even_of_le hn hm hne hme hle)
    (sub_two_le_starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_even_of_le hn hm hne hme hle)

/-- Odd-parity upper bound (`3 ≤ n`, `3 ≤ m`, `Odd n ∨ Odd m`, `n ≤ m - 2`):
`starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) ≤ 1`. -/
theorem starCriticalRamseyNumber₂_starGraph_starPlusEdge_le_one_of_odd_or_odd_of_le {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hodd : Odd n ∨ Odd m) (hle : n ≤ m - 2) :
    starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) ≤ 1 := by
  rw [starCriticalRamseyNumber₂_le_iff,
    edgeRamseyNumber₂_starGraph_starPlusEdge_of_odd_or_odd_of_le hn hm hodd hle]
  exact isEdgeRamsey₂_starCriticalHost_one_of_le hn hm hle

/-- Odd-parity exact star-critical Ramsey number (`3 ≤ n`, `3 ≤ m`, `Odd n ∨ Odd m`, `n ≤ m - 2`):
`starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = 1`. -/
theorem starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_odd_or_odd_of_le {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hodd : Odd n ∨ Odd m) (hle : n ≤ m - 2) :
    starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = 1 :=
  le_antisymm
    (starCriticalRamseyNumber₂_starGraph_starPlusEdge_le_one_of_odd_or_odd_of_le hn hm hodd hle)
    (one_le_starCriticalRamseyNumber₂_starGraph_starPlusEdge (by omega) (by omega))

/-- Odd-left exact star-critical Ramsey number (`3 ≤ n`, `3 ≤ m`, `Odd n`, `n ≤ m - 2`):
`starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = 1`. -/
theorem starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_odd_left_of_le {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hno : Odd n) (hle : n ≤ m - 2) :
    starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = 1 :=
  starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_odd_or_odd_of_le hn hm (Or.inl hno) hle

/-- Even-odd exact star-critical Ramsey number (`3 ≤ n`, `3 ≤ m`, `Even n`, `Odd m`, `n ≤ m - 2`):
`starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = 1`. -/
theorem starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_even_odd_of_le {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hne : Even n) (hmo : Odd m) (hle : n ≤ m - 2) :
    starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = 1 := by
  rw [starCriticalRamseyNumber₂_eq_iff le_rfl,
    edgeRamseyNumber₂_starGraph_starPlusEdge_of_even_odd_of_le hn hm hne hmo hle]
  refine ⟨isEdgeRamsey₂_starCriticalHost_one_of_le hn hm hle, ?_⟩
  rw [Nat.sub_self, isEdgeRamsey₂_starCriticalHost_zero_iff
    (support_starGraph_eq_univ (by omega)) (support_starPlusEdge_eq_univ (by omega))]
  exact not_isEdgeRamsey₂_top_sub_one_of_odd_right (by omega) (by omega) hmo

/-- Odd-right exact star-critical Ramsey number (`3 ≤ n`, `3 ≤ m`, `Odd m`, `n ≤ m - 2`):
`starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = 1`. -/
theorem starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_odd_right_of_le {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hmo : Odd m) (hle : n ≤ m - 2) :
    starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = 1 :=
  starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_odd_or_odd_of_le hn hm (Or.inr hmo) hle

/-- Large-left-star lower bound (`3 ≤ n`, `3 ≤ m`, `m - 2 < n`):
`n + 1 ≤ starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m)`. -/
theorem add_one_le_starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_gt {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hgt : m - 2 < n) :
    n + 1 ≤ starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) := by
  have hlt : n < starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) := by
    rw [lt_starCriticalRamseyNumber₂_iff,
      edgeRamseyNumber₂_starGraph_starPlusEdge_of_gt hn hm hgt, Nat.add_sub_cancel]
    exact not_isEdgeRamsey₂_starCriticalHost_two_mul (by omega) (by omega)
  exact hlt

/-- Large-left-star upper bound (`3 ≤ n`, `3 ≤ m`, `m - 2 < n`):
`starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) ≤ n + 1`. -/
theorem starCriticalRamseyNumber₂_starGraph_starPlusEdge_le_add_one_of_gt {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hgt : m - 2 < n) :
    starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) ≤ n + 1 := by
  rw [starCriticalRamseyNumber₂_le_iff,
    edgeRamseyNumber₂_starGraph_starPlusEdge_of_gt hn hm hgt, Nat.add_sub_cancel]
  exact isEdgeRamsey₂_starCriticalHost_two_mul_succ_of_gt hn hm hgt

/-- Large-left-star exact star-critical Ramsey number (`3 ≤ n`, `3 ≤ m`, `m - 2 < n`):
`starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = n + 1`. -/
theorem starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_gt {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hgt : m - 2 < n) :
    starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = n + 1 :=
  le_antisymm
    (starCriticalRamseyNumber₂_starGraph_starPlusEdge_le_add_one_of_gt hn hm hgt)
    (add_one_le_starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_gt hn hm hgt)

/-- Unified piecewise evaluation of `starCriticalRamseyNumber₂` for `(K_{1,n}, K_{1,m} + e)` across
all `3 ≤ n` and `3 ≤ m`. -/
theorem starCriticalRamseyNumber₂_starGraph_starPlusEdge {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) :
    starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) =
      if n ≤ m - 2 then (if Even n ∧ Even m then n + m - 2 else 1) else n + 1 := by
  split_ifs with hle heven
  · exact starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_even_of_le
      hn hm heven.1 heven.2 hle
  · have hodd : Odd n ∨ Odd m := by
      rcases not_and_or.mp heven with hne | hme
      · exact Or.inl (Nat.not_even_iff_odd.mp hne)
      · exact Or.inr (Nat.not_even_iff_odd.mp hme)
    exact starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_odd_or_odd_of_le hn hm hodd hle
  · exact starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_gt hn hm (Nat.lt_of_not_le hle)

end ExactEvaluation

/-! ### 3. Hook–Isaak Boundary Attainment Characterizations -/

section BoundaryAttainment

/-- Characterization of Hook–Isaak upper-bound attainment (`3 ≤ n`, `3 ≤ m`):
`r_*(K_{1,n}, K_{1,m} + e) = r(K_{1,n}, K_{1,m} + e) - 1` holds if and only if `n` and `m` are both
even and `n ≤ m - 2`. -/
theorem starCriticalRamseyNumber₂_starGraph_starPlusEdge_eq_sub_one_iff {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) :
    starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) =
      edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) - 1 ↔
      Even n ∧ Even m ∧ n ≤ m - 2 := by
  rw [starCriticalRamseyNumber₂_starGraph_starPlusEdge hn hm,
    edgeRamseyNumber₂_starGraph_starPlusEdge hn hm]
  constructor
  · intro h
    split_ifs at h with hle heven
    · exact ⟨heven.1, heven.2, hle⟩
    · omega
    · omega
  · rintro ⟨hne, hme, hle⟩
    have heven : Even n ∧ Even m := ⟨hne, hme⟩
    rw [ite_eq_left hle, ite_eq_left heven, ite_eq_left hle, ite_eq_left heven]
    omega

/-- Characterization of Hook–Isaak lower-bound attainment (`3 ≤ n`, `3 ≤ m`):
`r_*(K_{1,n}, K_{1,m} + e) = 1` holds if and only if `(Odd n ∨ Odd m) ∧ n ≤ m - 2`. -/
theorem starCriticalRamseyNumber₂_starGraph_starPlusEdge_eq_one_iff {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) :
    starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) = 1 ↔
      (Odd n ∨ Odd m) ∧ n ≤ m - 2 := by
  rw [starCriticalRamseyNumber₂_starGraph_starPlusEdge hn hm]
  have hodd_iff : Odd n ∨ Odd m ↔ ¬ (Even n ∧ Even m) := by
    rw [not_and_or, Nat.not_even_iff_odd, Nat.not_even_iff_odd]
  rw [hodd_iff]
  constructor
  · intro h
    split_ifs at h with hle heven
    · omega
    · exact ⟨heven, hle⟩
    · omega
  · rintro ⟨hnot_even, hle⟩
    rw [ite_eq_left hle, ite_eq_right hnot_even]

/-- Strict interior Hook–Isaak regime (`3 ≤ n`, `3 ≤ m`, `m - 2 < n`):
`r_*(K_{1,n}, K_{1,m} + e)` lies strictly between `1` and `r(K_{1,n}, K_{1,m} + e) - 1`. -/
theorem one_lt_and_lt_sub_one_starCriticalRamseyNumber₂_of_gt {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hgt : m - 2 < n) :
    1 < starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) ∧
      starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) <
        edgeRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) - 1 := by
  rw [starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_gt hn hm hgt,
    edgeRamseyNumber₂_starGraph_starPlusEdge_of_gt hn hm hgt]
  omega

end BoundaryAttainment

/-! ### 4. Concrete Figure Evaluations and Source-Discrepancy Witnesses -/

section ConcreteAndDiscrepancies

/-- Exact Ramsey evaluation for $(K_{1,8}, K_{1,14} + e)$: $r(K_{1,8}, K_{1,14} + e) = 21$. -/
theorem edgeRamseyNumber₂_starGraph_eight_starPlusEdge_fourteen :
    edgeRamseyNumber₂ (starGraph (0 : Fin 9)) (starPlusEdge 14) = 21 :=
  edgeRamseyNumber₂_starGraph_starPlusEdge_of_even_of_le (n := 8) (m := 14)
    (by omega) (by omega) ⟨4, rfl⟩ ⟨7, rfl⟩ (by omega)

/-- Exact star-critical Ramsey evaluation for $(K_{1,8}, K_{1,14} + e)$:
$r_*(K_{1,8}, K_{1,14} + e) = 20$. -/
theorem starCriticalRamseyNumber₂_starGraph_eight_starPlusEdge_fourteen :
    starCriticalRamseyNumber₂ (starGraph (0 : Fin 9)) (starPlusEdge 14) = 20 :=
  starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_even_of_le (n := 8) (m := 14)
    (by omega) (by omega) ⟨4, rfl⟩ ⟨7, rfl⟩ (by omega)

/-- Exact star-critical Ramsey evaluation for $n = 6$ and $3 \le m \le 7$:
$r_*(K_{1,6}, K_{1,m} + e) = 7$. -/
theorem starCriticalRamseyNumber₂_starGraph_six_starPlusEdge_of_le_seven {m : ℕ}
    (hm : 3 ≤ m) (hle : m ≤ 7) :
    starCriticalRamseyNumber₂ (starGraph (0 : Fin 7)) (starPlusEdge m) = 7 :=
  starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_gt (n := 6) (m := m)
    (by omega) hm (by omega)

/-- Concrete star-critical Ramsey evaluation for $(K_{1,6}, K_{1,7} + e)$:
$r_*(K_{1,6}, K_{1,7} + e) = 7$. -/
theorem starCriticalRamseyNumber₂_starGraph_six_starPlusEdge_seven :
    starCriticalRamseyNumber₂ (starGraph (0 : Fin 7)) (starPlusEdge 7) = 7 :=
  starCriticalRamseyNumber₂_starGraph_six_starPlusEdge_of_le_seven (by omega) (by omega)

/-- Concrete odd-parity Ramsey evaluation for $(K_{1,3}, K_{1,5} + e)$:
$r(K_{1,3}, K_{1,5} + e) = 8$. -/
theorem edgeRamseyNumber₂_starGraph_three_starPlusEdge_five :
    edgeRamseyNumber₂ (starGraph (0 : Fin 4)) (starPlusEdge 5) = 8 :=
  edgeRamseyNumber₂_starGraph_starPlusEdge_of_odd_left_of_le (n := 3) (m := 5)
    (by omega) (by omega) ⟨1, rfl⟩ (by omega)

/-- Concrete odd-parity star-critical Ramsey evaluation for $(K_{1,3}, K_{1,5} + e)$:
$r_*(K_{1,3}, K_{1,5} + e) = 1$. -/
theorem starCriticalRamseyNumber₂_starGraph_three_starPlusEdge_five :
    starCriticalRamseyNumber₂ (starGraph (0 : Fin 4)) (starPlusEdge 5) = 1 :=
  starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_odd_left_of_le (n := 3) (m := 5)
    (by omega) (by omega) ⟨1, rfl⟩ (by omega)

/-- General refutation of lower-bound attainment in the `m - 2 < n` regime (`3 ≤ n`, `3 ≤ m`):
`starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) ≠ 1`. -/
theorem starCriticalRamseyNumber₂_starGraph_starPlusEdge_ne_one_of_gt {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hgt : m - 2 < n) :
    starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) ≠ 1 := by
  rw [starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_gt hn hm hgt]
  omega

/-- Concrete witness at `n = 3, m = 3` (`m - 2 = 1 < 3 = n`):
`r_*(K_{1,3}, K_{1,3} + e) = 4` and hence `r_*(K_{1,3}, K_{1,3} + e) ≠ 1`. -/
theorem starCriticalRamseyNumber₂_starGraph_three_starPlusEdge_three :
    starCriticalRamseyNumber₂ (starGraph (0 : Fin 4)) (starPlusEdge 3) = 4 ∧
      starCriticalRamseyNumber₂ (starGraph (0 : Fin 4)) (starPlusEdge 3) ≠ 1 := by
  have heq : starCriticalRamseyNumber₂ (starGraph (0 : Fin 4)) (starPlusEdge 3) = 4 :=
    starCriticalRamseyNumber₂_starGraph_starPlusEdge_of_gt (n := 3) (m := 3)
      (by omega) (by omega) (by omega)
  exact ⟨heq, by omega⟩

/-- Concrete witness distinguishing the minimum-`k` definition of `r_*` from "largest `k`" at
`n = 3, m = 3`: `starCriticalHost (r - 1) 6` (`K_6 \sqcup K_{1,6}`) satisfies `IsEdgeRamsey₂`,
whereas `r_*(K_{1,3}, K_{1,3} + e) = 4 < 6`. -/
theorem isEdgeRamsey₂_starCriticalHost_six_six_starGraph_three_starPlusEdge_three :
    (starCriticalHost
      (edgeRamseyNumber₂ (starGraph (0 : Fin 4)) (starPlusEdge 3) - 1) 6).IsEdgeRamsey₂
      (starGraph (0 : Fin 4)) (starPlusEdge 3) ∧
      starCriticalRamseyNumber₂ (starGraph (0 : Fin 4)) (starPlusEdge 3) = 4 := by
  have heq : starCriticalRamseyNumber₂ (starGraph (0 : Fin 4)) (starPlusEdge 3) = 4 :=
    starCriticalRamseyNumber₂_starGraph_three_starPlusEdge_three.1
  refine ⟨starCriticalRamseyNumber₂_le_iff.mp (by omega), heq⟩

/-- Strict upper bound `r_*(K_{1,n}, K_{1,m} + e) < n + m - 1` for all `3 ≤ n` and `3 ≤ m`. -/
theorem starCriticalRamseyNumber₂_starGraph_starPlusEdge_lt_add_sub_one {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) :
    starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) < n + m - 1 := by
  rw [starCriticalRamseyNumber₂_starGraph_starPlusEdge hn hm]
  split_ifs <;> omega

/-- General refutation of `r_*(K_{1,n}, K_{1,m} + e) = n + m - 1` for all `3 ≤ n` and `3 ≤ m`. -/
theorem starCriticalRamseyNumber₂_starGraph_starPlusEdge_ne_add_sub_one {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) :
    starCriticalRamseyNumber₂ (starGraph (0 : Fin (n + 1))) (starPlusEdge m) ≠ n + m - 1 :=
  (starCriticalRamseyNumber₂_starGraph_starPlusEdge_lt_add_sub_one hn hm).ne

/-- Under any `Fin 2`-edge-labeling `C` of `starCriticalHost N 1`, the external apex vertex `none`
has monochromatic degree at most `1` in color `c`. -/
theorem degree_labelGraph_starCriticalHost_one_none_le_one {N : ℕ}
    (C : (starCriticalHost N 1).EdgeLabeling (Fin 2)) (c : Fin 2)
    [DecidableRel (C.labelGraph c).Adj] :
    (C.labelGraph c).degree none ≤ 1 := by
  calc
    (C.labelGraph c).degree none ≤ (starCriticalHost N 1).degree none :=
      degree_le_of_le (EdgeLabeling.labelGraph_le C)
    _ = min 1 N := degree_starCriticalHost_none N 1
    _ ≤ 1 := Nat.min_le_left 1 N

/-- Under any `Fin 2`-edge-labeling `C` of `starCriticalHost (n + m - 1) 1` with `1 ≤ n`, the
color-`1` neighborhood of the apex `none` contains no `(n + 1)`-clique in color `0`. -/
theorem not_exists_subset_neighborSet_none_isNClique_of_le {n m : ℕ} (hn : 1 ≤ n)
    (C : (starCriticalHost (n + m - 1) 1).EdgeLabeling (Fin 2)) :
    ¬ ∃ S : Finset (Option (Fin (n + m - 1))),
      (S : Set (Option (Fin (n + m - 1)))) ⊆ (C.labelGraph 1).neighborSet none ∧
        (C.labelGraph 0).IsNClique (n + 1) S := by
  classical
  rintro ⟨S, hS, hclq⟩
  have hsub : S ⊆ (C.labelGraph 1).neighborFinset none := fun u hu ↦
    ((C.labelGraph 1).mem_neighborFinset none u).mpr (hS hu)
  have hcard_le : S.card ≤ (C.labelGraph 1).degree none := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_le_card hsub
  have hdeg_le := degree_labelGraph_starCriticalHost_one_none_le_one C 1
  have hcard_eq : S.card = n + 1 := hclq.card_eq
  omega

end ConcreteAndDiscrepancies

end Papers.arxiv_1905_11380
