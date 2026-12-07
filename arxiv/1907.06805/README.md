# Involutions on Incidence Algebras of Finite Posets (`arXiv:1907.06805v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to the compiled LaTeX source `involutionsfiniteposet.tex` (`arXiv:1907.06805v1`). Each discrepancy is witnessed by a compiling counterexample over `𝔽_3` (`ZMod 3`) under standard Lean axioms.

### 1. Theorem 1.1 (Section 1): Parity Divisibility Index in the Two-Branch Star Poset Formula

- **Source location**: Section 1, Theorem 1.1 (`involutionsfiniteposet.tex`, lines 81–94).
- **Note**: In the displayed formula for $\mathcal{P}(n + 1 + m, \mathbb{K})$, the summation index condition is printed as $1 \le p \le m$ with $2 \mid (n - p)$ (and line 84 prints $i, j = 1, 2, \ldots, n$ instead of $m$ on the $y$-branch). However, $p$ measures the diagonal sign imbalance on the second branch of length $m$, so $m - p$ must be even ($2 \mid (m - p)$), matching the authors' proof of Theorem 1.1 (lines 479–488) and Theorem 1.2. Whenever $n$ and $m$ have opposite parity, $2 \mid (n - p)$ selects values of $p$ with opposite parity to $m$, making the printed binomial argument $\frac{m - p}{2}$ and exponents $\frac{m^2 - p^2}{4}$ and $\frac{m \pm p}{2}$ non-integers (for instance, at $n = 1, m = 2, p = 1$: $\frac{m - p}{2} = \frac{1}{2}$, $\frac{m + p}{2} = \frac{3}{2}$, and $\frac{m^2 - p^2}{4} = \frac{3}{4}$), so the literal printed expression is mathematically ill-formed.
- **Lean counterexample**: `Papers.arxiv_1907_06805.erratum_t1_counterexample_zmod3` in [StarPosets.lean](Papers/arxiv_1907_06805/StarPosets.lean), evaluated at $n = 1$, $m = 2$, and $\mathbb{K} = \mathbb{F}_3$ ($q = 3$):
  - Exact involution count in `IncidenceAlgebra (ZMod 3) (TwoBranchPoset 1 2)`: `224`.
  - Printed expression evaluated under Lean's truncating natural-number division `Nat.div` with integer divisibility `(2 : ℤ) ∣ 1 - p` (selecting $p = 1$, where the exact printed terms $\frac{m - p}{2} = \frac{1}{2}$, $\frac{m + p}{2} = \frac{3}{2}$, and $\frac{m^2 - p^2}{4} = \frac{3}{4}$ are non-integers): `176`.
  - Printed expression evaluated under Lean's truncating `Nat.div` with truncated natural-number subtraction `2 ∣ (1 - p : ℕ)` (selecting $p \in \{1, 2\}$): `256`.
- **Amended formalization**: `Papers.arxiv_1907_06805.twoBranchPoset_involutions_card` in [StarPosets.lean](Papers/arxiv_1907_06805/StarPosets.lean), using `2 ∣ m - p` (via `starBranchPoly m (Fintype.card K)`).

### 2. Theorem 1.3 (Section 1): Summation Upper Bound for the Left Chain of the Rhombus Poset

- **Source location**: Section 1, Theorem 1.3 (`involutionsfiniteposet.tex`, lines 112–137).
- **Note**: In the double summation for $\mathcal{P}(X, \mathbb{K})$, the outer summation index is printed as $1 \le a \le m$ under $2 \mid (n - a)$ (and the inner index as $1 \le p \le m$ under $2 \mid (m - b)$). Because $a$ is the diagonal sign imbalance of the left internal chain of length $n$, the upper bound is $1 \le a \le n$ (and $1 \le b \le m$ for the right internal chain of length $m$), as used in the proof of Theorem 1.3 and in Table 3.
- **Lean counterexample**: `Papers.arxiv_1907_06805.erratum_t4_counterexample_zmod3` in [RhombusPosets.lean](Papers/arxiv_1907_06805/RhombusPosets.lean), evaluated at $n = 2$, $m = 1$, and $\mathbb{K} = \mathbb{F}_3$ ($q = 3$):
  - Exact involution count in `IncidenceAlgebra (ZMod 3) (RhombusPoset 2 1)`: `5312`.
  - Formula obtained by restricting the first summation to $1 \le a \le m = 1$: `3024`.
- **Amended formalization**: `Papers.arxiv_1907_06805.rhombusPoset_involutions_card` and `Papers.arxiv_1907_06805.rhombusPoset_involutions_card_field` in [RhombusPosets.lean](Papers/arxiv_1907_06805/RhombusPosets.lean), summing over $1 \le a \le n$ and $1 \le b \le m$.

### 3. Theorem 1.4 (Section 1): Summation Upper Bound in the Sixth Term of $h(n, m, l)$

- **Source location**: Section 1, Theorem 1.4 (`involutionsfiniteposet.tex`, lines 140–199, specifically line 175).
- **Note**: In the sixth summation of the parity-correction polynomial $h(n, m, l)$ (multiplied by $\alpha_6$), the summation range is printed as $1 \le a \le l$ under $2 \mid (n - a)$. Since $a$ measures the diagonal imbalance of the stem of length $n$, the upper bound is $1 \le a \le n$, matching the proof of Theorem 1.4 and Table 4.
- **Lean counterexample**: `Papers.arxiv_1907_06805.erratum_t3_counterexample_zmod3` in [YPosets.lean](Papers/arxiv_1907_06805/YPosets.lean), evaluated at $(n, m, l) = (3, 2, 2)$ and $\mathbb{K} = \mathbb{F}_3$ ($q = 3$):
  - Exact involution count in `IncidenceAlgebra (ZMod 3) (YPoset 3 2 2)`: `5020544`.
  - Formula obtained by restricting $a$ to $1 \le a \le l = 2$: `4968056`.
- **Amended formalization**: `Papers.arxiv_1907_06805.yPoset_involutions_card` in [YPosets.lean](Papers/arxiv_1907_06805/YPosets.lean), summing over $1 \le a \le n$ in `yPosetH`.

### 4. Example 3.4 / Table 1 (Section 3): Involution Count for the Four-Element Bipartite Poset

- **Source location**: Section 3, Example 3.4 and Table 1 (`involutionsfiniteposet.tex`, lines 347–374).
- **Note**: Table 1 lists only 6 of the $2^4 = 16$ diagonal sign assignments $d_A \times d_D$ on $\{x_1, x_2, x_3, x_4\}$ (with $x_1, x_2 \le x_3, x_4$), duplicating $(1, -1) \times (1, 1)$ on the fifth row instead of $(1, -1) \times (-1, -1)$, and omits the two opposite-block assignments $(1, 1) \times (-1, -1)$ and $(-1, -1) \times (1, 1)$ (each having $4$ opposite-sign pairs and $q^4$ involutions) as well as 8 additional mixed assignments (each having $2$ opposite-sign pairs and $q^2$ involutions). Summing only the 6 listed rows yields $4q^2 + 2$, whereas the total across all 16 diagonal sign assignments is $2q^4 + 12q^2 + 2$.
- **Lean counterexample**: `Papers.arxiv_1907_06805.erratum_table1_counterexample_zmod3` in [StarPosets.lean](Papers/arxiv_1907_06805/StarPosets.lean) over $\mathbb{K} = \mathbb{F}_3$ ($q = 3$):
  - Exact involution count in `IncidenceAlgebra (ZMod 3) Bipartite22Poset`: `272`.
  - Printed expression $4 \cdot 3^2 + 2$: `38`.
- **Amended formalization**: `Papers.arxiv_1907_06805.example_bipartite22_fiber` and `Papers.arxiv_1907_06805.example_bipartite22_total` in [StarPosets.lean](Papers/arxiv_1907_06805/StarPosets.lean), proving the total count $2q^4 + 12q^2 + 2$.

### 5. Example 3.5 (Section 3, Odd-Length Block Matrices): Summation Parity Index

- **Source location**: Section 3, Example 3.5 (`involutionsfiniteposet.tex`, lines 376–433, specifically line 431).
- **Note**: In the combined formula for the number of involutions in $UT_{n+m}(\mathbb{K})$ for odd $n, m$, the second summation subscript is printed as $1 \le b \le m$ with $a$ odd instead of $b$ odd (whereas the preceding derivation and cases `(iii)`–`(iv)` specify $b$ odd). Whenever $m \ge 2$, filtering the inner sum by $a$ odd spuriously admits even values of $b$, producing non-integer binomial arguments and exponents (for instance, at $n = 1, m = 3, a = 1, b = 2$: $\frac{m - b}{2} = \frac{1}{2}$, $\frac{m^2 - b^2}{4} = \frac{5}{4}$, and $\frac{nm \pm ab}{2} = \frac{5}{2}, \frac{1}{2}$), so the literal printed expression is mathematically ill-formed.
- **Lean counterexample**: `Papers.arxiv_1907_06805.erratum_odd_chain_block_counterexample_zmod3` in [StarPosets.lean](Papers/arxiv_1907_06805/StarPosets.lean), evaluated at $n = 1$, $m = 3$, and $\mathbb{K} = \mathbb{F}_3$ ($q = 3$):
  - Exact involution count in `Matrix.upperTriangularSubring (Fin (1 + 3)) (ZMod 3)`: `704`.
  - Printed expression with `Odd a` in the second summation evaluated under Lean's truncating natural-number division `Nat.div` (where the spurious $b = 2$ summand has exact non-integer terms $\frac{m - b}{2} = \frac{1}{2}$, $\frac{m^2 - b^2}{4} = \frac{5}{4}$, and $\frac{nm \pm ab}{2} = \frac{5}{2}, \frac{1}{2}$): `764`.
- **Amended formalization**: `Papers.arxiv_1907_06805.example_odd_chain_block_involutions` and `Papers.arxiv_1907_06805.example_odd_chain_block_involutions_UT` in [StarPosets.lean](Papers/arxiv_1907_06805/StarPosets.lean), filtering the second summation by `Odd b`.

### 6. Section 5, Table 2 ($m = 12$): Coefficient of $q^{40}$ in $P(12)$

- **Source location**: Section 5, Table 2, row $m = 12$ (`involutionsfiniteposet.tex`, line 1035).
- **Note**: The coefficient of $q^{40}$ in $P(12)$ is printed as $1224$. Summing the contributions from $p = 4$ ($\binom{12}{4} q^{32}(q^8 + q^4) = 495 q^{40} + 495 q^{36}$) and $p = 2$ ($\binom{12}{5} q^{35}(q^7 + q^5) = 792 q^{42} + 792 q^{40}$) gives $495 + 792 = 1287$.
- **Lean counterexample**: `Papers.arxiv_1907_06805.erratum_table2_counterexample` in [Tables.lean](Papers/arxiv_1907_06805/Tables.lean) at $q = 3$:
  - Exact evaluation `starBranchPoly 12 3`: `203517277347030338768896`.
  - Printed polynomial evaluation at $q = 3$: `202751344423109752254433`.
- **Amended formalization**: `Papers.arxiv_1907_06805.table2_m12` in [Tables.lean](Papers/arxiv_1907_06805/Tables.lean).

### 7. Section 5, Table 3: Seven Rhombus Poset Polynomial Entries

- **Source location**: Section 5, Table 3 (`involutionsfiniteposet.tex`, lines 1046–1093).
- **Note**: Seven entries in Table 3 differ from the closed-form polynomial `rhombusTablePoly n m q` of Theorem 1.3:
  1. $(n, m) = (1, 1)$ (line 1052): prints constant term $1$ instead of $2$ (exact polynomial: $2q^4 + 8q^3 + 4q^2 + 2$).
  2. $(n, m) = (2, 3)$ (line 1059) and $(n, m) = (3, 2)$ (line 1064): omit the term $+ 4q^3$.
  3. $(n, m) = (3, 4)$ (lines 1066–1068) and $(n, m) = (4, 3)$ (lines 1074–1075): print $126q^{14}$, $26q^{10}$, $20q^8$, and $8q^4$ in place of $128q^{14}$, $24q^{10}$, $22q^8$, and $6q^4$.
  4. $(n, m) = (4, 4)$ (lines 1076–1077): prints $8q^5$ in place of $16q^5$.
  5. $(n, m) = (5, 5)$ (lines 1088–1089): prints $480q^{24} + 840q^{23} + 620q^{22} + 840q^{21} + 202q^{20} + 200q^{19} + 460q^{18} + 220q^{16} + 8q^{15} + 40q^{13} + 70q^{12} + 48q^{11} + 4q^{10} + 20q^6 + 2$, whereas the exact polynomial is $450q^{24} + 800q^{23} + 660q^{22} + 800q^{21} + 242q^{20} + 200q^{19} + 300q^{18} + 160q^{17} + 220q^{16} + 80q^{15} + 110q^{12} + 8q^{11} + 44q^{10} + 20q^6 + 2$.
- **Lean counterexample**: `Papers.arxiv_1907_06805.erratum_table3_counterexamples` in [Tables.lean](Papers/arxiv_1907_06805/Tables.lean), verifying the exact `rhombusTablePoly n m 3` values (`416` for `(1, 1)`, `1512704` for `(2, 3)` and `(3, 2)`, `1311315968` for `(3, 4)` and `(4, 3)`, `51077218304` for `(4, 4)`, and `232711439753216` for `(5, 5)`) and proving inequality against each printed polynomial at $q = 3$.
- **Amended formalization**: `Papers.arxiv_1907_06805.table3_1_1`, `table3_2_3`, `table3_3_2`, `table3_3_4`, `table3_4_3`, `table3_4_4`, and `table3_5_5` in [Tables.lean](Papers/arxiv_1907_06805/Tables.lean).

## Source & Attribution

- **Title**: *Involutions on Incidence Algebras of Finite Posets*
- **Author(s)**: Ivan Gargate, Michael Gargate
- **Copyright**: Copyright © 2019 Ivan Gargate, Michael Gargate (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.06805 (`arXiv:1907.06805v1`); arXiv math.RA (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes, unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), the definitions, characterizations, fiber decompositions, closed-form involution enumeration theorems, concrete examples, and polynomial tables of Ivan Gargate and Michael Gargate, *"Involutions on Incidence Algebras of Finite Posets"* (`arXiv:1907.06805v1`).

Over any finite field `K` of characteristic different from `2` (`(2 : K) ≠ 0`), an element `g` of the incidence algebra `IncidenceAlgebra K α` of a finite poset `α` is an involution (`g ^ 2 = 1`) if and only if its diagonal entries lie in `{1, -1}`, its off-diagonal entries at equal-sign pairs `x < y` (`g x x = g y y`) are recursively determined by the open interval `Finset.Ioo x y`, and its off-diagonal entries at opposite-sign pairs `x < y` (`g x x ≠ g y y`) are arbitrary. Partitioning involutions by their diagonal sign assignments yields closed-form formulas for chains (Slowik's theorem), two-branch and multi-branch star posets, rhombus posets, Y posets, and arbitrary finite posets.

Seven statement and table discrepancies in `arXiv:1907.06805v1` (involving index bounds and parity conditions in Theorems 1.1, 1.3, 1.4, Example 3.4 / Table 1, Example 3.5, and Tables 2–3) are amended in the formalized statements and witnessed by explicit counterexamples over `ZMod 3` in `## Formalization Notes`.

## Module & Section Correspondence

- **Reusable library foundation**:
  - `PaperLib.Combinatorics.Enumerative.IncidenceInvolution`: Chain ring and unit-group isomorphisms (`IncidenceAlgebra.chainRingEquiv`, `IncidenceAlgebra.chainUnitsMulEquiv`), order embeddings into `Matrix.upperTriangularSubring`, the general involution characterization (`IncidenceAlgebra.sq_eq_one_iff`), the explicit fiber bijection (`IncidenceAlgebra.involutionFiberEquiv`) and sign-partition count (`IncidenceAlgebra.card_involution_eq_sum_bool`), parity-binomial grouping (`Nat.sum_bool_weight_eq_parity_sum`), Slowik's theorem for `T_n(K)` and `B_n(K)` (`Matrix.card_upperTriangular_sq_eq_one`, `Matrix.card_upperTriangularGroup_sq_eq_one`), and `ZMod 3` witnesses.
- **Paper formalization** (namespace `Papers.arxiv_1907_06805`):
  - [Posets.lean](Papers/arxiv_1907_06805/Posets.lean): Poset carriers (`StarPoset`, `TwoBranchPoset`, `RhombusPoset`, `YPoset`, `Bipartite22Poset`, `OrdinalSumChain`), order isomorphisms, opposite-sign pair count formulas (`card_posetOppPairs_*`), and parity-binomial grouping identities.
  - [StarPosets.lean](Papers/arxiv_1907_06805/StarPosets.lean): Section 2 examples, Remark 1, and Slowik preliminaries (`example_chain_ringEquiv` and `example_chain_unitsMulEquiv` for Example 2.1; `example_bipartite22_matrix_form` for Example 2.2; `remark_finite_poset_embed_UT` and `remark_finite_poset_embed_UT_range` for Remark 1; `slowik_char_UT`, `slowik_char_UT_group`, `slowik_count_UT`, `slowik_count_UT_group` for Theorems 2.3–2.4), Section 3 fiber results (`prop_dependent_entry`, `prop_independent_fiber`, `prop_independent_fiber_card`, `prop_ut_dependent_entry`, `prop_ut_independent_fiber`, `prop_ut_independent_fiber_card` for Proposition 3.1) and examples (`example_ut2_*` for Example 3.2; `example_twoBranch21_*` for Example 3.3; `example_bipartite22_*` for Example 3.4 / Table 1; `example_odd_chain_block_involutions` for Example 3.5), and Section 1 & 4 star poset theorems (`twoBranchPoset_involutions_card` for Theorem 1.1; `starPoset_involutions_card_prod` and `starPoset_involutions_card` for Theorem 1.2).
  - [RhombusPosets.lean](Papers/arxiv_1907_06805/RhombusPosets.lean): Rhombus poset polynomials (`rhombusF`, `rhombusH`, `rhombusInvolutionCount`), four-case parity expansion (`rhombusH_cases`), field-cast form (`rhombusH_cast_field`), and main enumeration theorems (`rhombusPoset_involutions_card` and `rhombusPoset_involutions_card_field` for Theorem 1.3).
  - [YPosets.lean](Papers/arxiv_1907_06805/YPosets.lean): Y-poset polynomials (`yPosetF`, `yPosetH`, `yPosetInvolutionCount`), eight-case parity expansion (`yPosetH_cases`), main enumeration theorem (`yPoset_involutions_card` for Theorem 1.4), and Section 6 general finite-poset involution formulas (`general_poset_involutions_eq_sum_fiber`, `general_poset_involutions_card`).
  - [Tables.lean](Papers/arxiv_1907_06805/Tables.lean): Section 5 cardinality bridges (`table2_twoBranch_card`, `table3_rhombus_card`, `table4_yPoset_card`), closed-form polynomial evaluations for all 14 rows of Table 2 (`table2_m1`–`table2_m14`), all 25 rows of Table 3 (`table3_1_1`–`table3_5_5`), and all 14 rows of Table 4 (`table4_1_1_1`–`table4_3_3_3`), and `ZMod 3` discrepancy counterexamples (`erratum_table2_counterexample`, `erratum_table3_counterexamples`).
