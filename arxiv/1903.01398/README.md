# Arithmetical Structures on Paths With a Doubled Edge (`arXiv:1903.01398v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Darren Glass** and **Joshua Wagner**, *"Arithmetical Structures on Paths With a Doubled Edge"* (`arXiv:1903.01398v1`), inside `namespace Papers.arxiv_1903_01398`.

## Formalization Notes

This note records the mathematical statement discrepancies found in Darren Glass and Joshua Wagner, *"Arithmetical Structures on Paths With a Doubled Edge"* (`arXiv:1903.01398v1`, `wagner-glass-2-20-19.tex`), together with the amended formulations proved in `Papers.arxiv_1903_01398` and compiling counterexamples in `Papers/arxiv_1903_01398/ErrataCounterexamples.lean`.

### 1. Theorem 3.2 (`line 389`): Boundary Case $n = 1$

- **Compiled statement (`arXiv:1903.01398v1`, `line 389`)**: States unconditionally that $|\mathrm{Arith}(\mathcal{P}_{1,n})| = 4C_n - 2C_{n-1}$.
- **Mathematical analysis**: In the proof (`lines 396–398`), the term $3 C(n, 2)$ is rewritten as $3 C_{n-1}$, which holds for $n \ge 2$ but fails at $n = 1$ because $C(1, 2) = 0 \neq 1 = C_0$. At $n = 1$, $4 C_1 - 2 C_0 = 2$, whereas $|\mathrm{Arith}(\mathcal{P}_{1,1})| = 3$ (given by $(a_1, b_1) \in \{(1, 1), (2, 1), (1, 2)\}$).
- **Counterexample (`erratum_theorem32_n_one_disproof`)**: Exhibits the three pairwise distinct `ArithStruct (doubledPathGraph le_rfl le_rfl)` witnesses `p11WitnessOne`, `p11WitnessTwo`, `p11WitnessThree` and proves `arithCount 1 1 = 3 ≠ 4 * catalan 1 - 2 * catalan 0` in `Papers/arxiv_1903_01398/ErrataCounterexamples.lean`.
- **Amended Lean theorems**: `arithCount_one_one` and `arithCount_one` (for `2 ≤ n`) in `Papers/arxiv_1903_01398/OneArm.lean`.

### 2. Section 4, $k \equiv 3 \pmod 4$ at $n = 2$ (`line 444`)

- **Compiled statement (`arXiv:1903.01398v1`, `line 444`)**: States for $k \equiv 3 \pmod 4$ that there are "no structures when $n = 2$".
- **Mathematical analysis**: While the $a \ge 3$ branch has $F(4a, ka - 1) \ge 4$ for $k \equiv 3 \pmod 4$ except at $(a, k) = (3, 3)$ ($b = 8$), that pair gives $F(12, 8) = 3 = 2 + 1$, corresponding to the smooth structure $(a_1, a_2) = (3, 1), (b_1, b_2) = (4, 2)$ on $\mathcal{P}_{2,2}$. Theorem 4.2 (`line 465`) states the total $8$ smooth structures on $\mathcal{P}_{2,2}$, which splits across $k \bmod 4$ as $6$ ($k \equiv 1$), $1$ ($k \equiv 2$), $1$ ($k \equiv 3$), and $0$ ($k \equiv 0 \pmod 4$).
- **Counterexample (`erratum_sec4_k_mod3_n_two_disproof`)**: Constructs the genuine smooth structure `erratumSec4SmoothCP22` / `erratumSec4SmoothStruct22` on $\mathcal{P}_{2,2}$ and proves `(3, 3) ∈ p2ResSet 2 3` and `(p2ResSet 2 3).ncard ≠ 0`.
- **Amended Lean theorem**: `ncard_p2ResSet_three_two : (p2ResSet 2 3).ncard = 1` in `Papers/arxiv_1903_01398/TwoArm.lean`.

### 3. Section 4, $k \equiv 0 \pmod 4$ Sign (`line 460`)

- **Compiled statement (`arXiv:1903.01398v1`, `line 460`)**: States that "$b$ will therefore be negative if $4a \in [1, n + 2)$".
- **Mathematical analysis**: Since $b = -16a^2 + (4n + 8)a - 1$ opens downward and equals $4a(n + 2 - 4a) - 1$, $b$ is **positive** (not negative) when $1 \le 4a < n + 2$, as required for a valid arithmetical structure.
- **Counterexample (`erratum_sec4_k_mod0_sign_disproof`)**: At $n = 7, a = 2$, proves $4 \cdot 2 < 7 + 2$, $(2, 4) \in \mathrm{p2ResSet}\, 7\, 0$, and $b = 4 \cdot 2 - 1 = 7 > 0$.
- **Amended Lean theorem**: `ncard_p2ResSet_zero` in `Papers/arxiv_1903_01398/TwoArm.lean`.

### 4. Section 4, Extremal Remarks (`line 468`)

- **Compiled statements (`arXiv:1903.01398v1`, `line 468`)**:
  1. States that one gets four structures for each $a \in [2, \lfloor (n - 3)/4 \rfloor]$.
  2. States that one gets two structures for each $a \in [n + 1, 4n - 9] \cup [4n - 11, 4n - 7] \cup \{4n - 5\}$, followed by one structure for each $a \in \{4n - 10, 4n - 6, 4n - 3, 4n - 2, 4n - 1, 4n + 1\}$.
  3. States without parity restriction that "the biggest choice of $b_1$ on any smooth arithmetical structure on $\mathcal{P}_{2,n}$ occurs when $a_1 = 4n + 2$ and $b_1 = 4n^2 + 4n$."
- **Mathematical analysis**:
  1. By Lemma 4.1 across the four $k \bmod 4$ classes, the multiplicity-$4$ range for $a$ is $[2, \lfloor (n + 1)/4 \rfloor]$ (not $[2, \lfloor (n - 3)/4 \rfloor]$): e.g., for $n = 8$, $\lfloor (8 - 3)/4 \rfloor = 1 < 2$, yet $a = 2$ gives four structures with $k \in \{29, 26, 23, 8\}$.
  2. The stated multiplicity-$2$ set $[n + 1, 4n - 9] \cup [4n - 11, 4n - 7] \cup \{4n - 5\}$ overlaps on $[4n - 11, 4n - 9]$ and falsely includes $a = 4n - 10$, which actually has multiplicity $1$ (as listed in the immediately following clause $\{4n - 10, 4n - 6, 4n - 3, 4n - 2, 4n - 1, 4n + 1\}$). Evaluating the four $k \bmod 4$ branches shows that for $n \ge 4$ the true multiplicity-$2$ locus is $[n + 1, 4n - 11] \cup \{4n - 9, 4n - 8, 4n - 7, 4n - 5\}$.
  3. Achieving $b_1 = (2n + 1)^2 - 1 = 4n^2 + 4n$ at $a_1 = 4n + 2$ ($a = 2n + 1$) requires $k = 2n + 1$. When $n$ is even, $2n \equiv 0 \pmod 4$ ($\epsilon_{2n} = 4$) and $k = 2n + 1 \equiv 1 \pmod 4$, so the $k \equiv 1 \pmod 4$ relation $k = 4n + 6 - a - \epsilon_{a-1}$ realizes $k = 2n + 1$ and $b_1 = 4n^2 + 4n$; when $n$ is odd, $k = 2n + 1 \equiv 3 \pmod 4$, whereas $k \equiv 1 \pmod 4$ yields $k = 2n - 1$ ($b_1 = 4n^2 - 2$) and $k \equiv 3 \pmod 4$ yields $k = 2n - 3$ ($b_1 = 4n^2 - 4n - 4$). Across all branches, for odd $n \ge 3$ one has $b_1 \le 4n^2 + 4n - 4$, attained at $a = 2n - 1$ ($a_1 = 4n - 2$, $k = 2n + 3 \equiv 1 \pmod 4$).
- **Counterexamples (`erratum_sec4_multiplicity_four_disproof`, `erratum_sec4_multiplicity_two_disproof`, `erratum_sec4_max_b1_odd_disproof`)**: Witness $n = 8, a = 2$ with four distinct $k \in \mathrm{p2AKSet}\, 8$ values, witness $n = 5, a = 4 \cdot 5 - 10 = 10$ having fiber cardinality $1 \neq 2$ in `p2AKSet 5`, and witness $n = 5$ ($5 \ge 4$, odd) where $(11, 120) \notin \mathrm{p2SmoothParamSet}\, 5$, $(9, 116) \in \mathrm{p2SmoothParamSet}\, 5$, and every $p \in \mathrm{p2SmoothParamSet}\, 5$ has $p.2 \le 116 < 120$.
- **Amended Lean theorems**: `ncard_p2AKSet_fiber`, `rbar_two_b_le`, `rbar_two_max_b1_even`, `rbar_two_b_le_odd`, and `rbar_two_max_b1_odd` in `Papers/arxiv_1903_01398/TwoArm.lean`.

### 5. Theorem 4.3 Proof and Theorem 1.5 (Part 2) Asymptotic Ratio (`lines 198, 491–493, 500`)

- **Compiled statement (`arXiv:1903.01398v1`, `lines 198, 500`)**: Claims that for large $n$, $|\mathrm{Arith}(\mathcal{P}_{2,n})| \approx \frac{76523}{57600} C_n$ (while Theorem 4.3 `line 478` states $\lim_{n \to \infty} |\mathrm{Arith}(\mathcal{P}_{2,n})| / C_{n+1} = \frac{76523}{14400}$). In the intermediate derivation (`lines 491–493`), `line 492` misprints a factor $2$ in front of a misprinted $|\mathrm{SArith}(\mathcal{P}_{1,n})| + \mathrm{SArith}(\mathcal{P}_{1,n})|$ (whereas $C(2, 1) = C(2, 2) = 1$), and `line 493` drops that misprinted factor $2$ and evaluates the sum with coefficient $1$ on $(|\mathrm{SArith}(\mathcal{P}_{1,n'})| + |\mathrm{SArith}(\mathcal{P}_{2,n'})|)$ ($6 = 3 + 3$, $11 = 3 + 8$, $21 = 4 + 17$, and $9n' - 7 = 4 + (9n' - 11)$).
- **Mathematical analysis**: Since $C_{n+1} / C_n \to 4$, Theorem 4.3's $\lim |\mathrm{Arith}(\mathcal{P}_{2,n})| / C_{n+1} = \frac{76523}{14400}$ gives
  $$\lim_{n \to \infty} \frac{|\mathrm{Arith}(\mathcal{P}_{2,n})|}{C_n} = 4 \cdot \frac{76523}{14400} = \frac{76523}{3600},$$
  matching the parenthesized sum on `line 500`, whereas `lines 198, 500` divided $\frac{76523}{14400}$ by $4$ instead of multiplying by $4$.
- **Counterexample (`erratum_theorem15_part2_disproof`)**: Proves `¬ Filter.Tendsto (fun n ↦ (arithCount 2 n : ℝ) / (catalan n : ℝ)) Filter.atTop (nhds (76523 / 57600))`.
- **Amended Lean theorems**: `tendsto_arithCount_two_div_catalan_succ` ($76523 / 14400$) and `tendsto_arithCount_two_div_catalan` ($76523 / 3600$) in `Papers/arxiv_1903_01398/TwoArm.lean`.

### 6. Section 5, Table 2 (`lines 535, 545, 584, 590, 601, 605, 607, 609, 626`)

- **Compiled statements (`arXiv:1903.01398v1`, `lines 605, 607`)**: For $k \equiv 0 \pmod 4$, Table 2 lists the number of smooth structures on $\mathcal{P}_{3,n}$ in class $(0, \text{all}, 2)$ as $\mathfrak{p}_3'(n - 6)$ (`line 605`) and in class $(0, \text{all}, 3)$ as $\mathfrak{p}_3'(n - 8)$ (`line 607`). (In addition, typographical slips appear in `line 535` printing $k > 1$ in prose immediately before stating the triple condition $k \ge 1$, `lines 545, 626` printing $n+9$ instead of $n-7$, `line 584` printing $k=3$ for $t=2$, `line 590` omitting $\ell = 2$ in the subcase equation $\frac{k-3}{4} + \frac{t-4}{4} = n - 3$, `line 601` printing $t \equiv 1$ for $t \equiv 0$, `line 607` printing $t \equiv 1$ for $t \equiv 3$, and `line 609` printing $n-4, t \equiv 1$ for $n-6, t \equiv 0$.)
- **Mathematical analysis**: For $k \equiv 0 \pmod 4$ ($k \ge 4$), $\ell \ge 2$, and $t \ge 2$, setting $a = \ell t - 1$ and $b = ka - t$ reduces the arm-length equation to $n + 1 = F(4a, b) = \frac{k - 4}{4} + 4(\ell - 2) + 3 + F(t, 4t - 4)$. For $t \ge 4$, writing $4t - 4 = 3t + (t - 4)$ gives $F(t, 4t - 4) = 3 + F(4, t - 4)$, whereas the boundary values $t = 2$ and $t = 3$ (across all $\ell \ge 2$) evaluate directly via $F(2, 4) = 3$ and $F(3, 8) = 5$:
  - For class $(0, \text{all}, 2)$ ($t \equiv 2 \pmod 4$), the subcase $t \ge 6$ yields $\frac{k - 4}{4} + 4(\ell - 2) + \frac{t - 6}{4} = n - 7$ ($\mathfrak{p}_3'(n - 7)$ solutions), while the boundary $t = 2$ across all $\ell \ge 2$ (where $a = 2\ell - 1$ and $b = ka - 2$, e.g. $F(12, 3k - 2)$ at $\ell = 2$) gives $\frac{k - 4}{4} + 4(\ell - 2) = n - 5$, contributing $\mathfrak{p}_2'(n - 5)$ smooth solutions (including $(k, \ell, t) = (4, 2, 2)$ at $n = 5$). Hence the exact class count is $\mathfrak{p}_3'(n - 7) + \mathfrak{p}_2'(n - 5)$, which exceeds $\mathfrak{p}_3'(n - 6) = \mathfrak{p}_3'(n - 7) + \mathfrak{p}_2'(n - 6)$ by $1$ at every $n \equiv 1 \pmod 4$ with $n \ge 5$ (and agrees otherwise).
  - For class $(0, \text{all}, 3)$ ($t \equiv 3 \pmod 4$), the subcase $t \ge 7$ yields $\frac{k - 4}{4} + 4(\ell - 2) + \frac{t - 7}{4} = n - 9$ ($\mathfrak{p}_3'(n - 9)$ solutions), while the boundary $t = 3$ across all $\ell \ge 2$ (where $a = 3\ell - 1$ and $b = ka - 3$, e.g. $F(20, 5k - 3)$ at $\ell = 2$) gives $\frac{k - 4}{4} + 4(\ell - 2) = n - 7$, contributing $\mathfrak{p}_2'(n - 7)$ smooth solutions (including $(k, \ell, t) = (4, 2, 3)$ at $n = 7$). Hence the exact class count is $\mathfrak{p}_3'(n - 9) + \mathfrak{p}_2'(n - 7)$, which exceeds $\mathfrak{p}_3'(n - 8) = \mathfrak{p}_3'(n - 9) + \mathfrak{p}_2'(n - 8)$ by $1$ at every $n \equiv 3 \pmod 4$ with $n \ge 7$ (and agrees otherwise).
- **Counterexamples (`erratum_table2_class_0_all_2_disproof`, `erratum_table2_class_0_all_3_disproof`)**: Witness $(4, 2, 2) \in \mathrm{p3SmoothParamSet}\, 5$ (giving cardinality $1 \neq 0$) and $(4, 2, 3) \in \mathrm{p3SmoothParamSet}\, 7$ (giving cardinality $1 \neq 0$).
- **Amended Lean theorems**: `ncard_p3Res_0_2` and `ncard_p3Res_0_3` in `Papers/arxiv_1903_01398/ThreeArmCasesTwo.lean`.

### 7. Section 5, Theorem 5.3 (`lines 651, 653, 657, 676`)

- **Compiled statement (`arXiv:1903.01398v1`, `lines 648–658, 676`)**:
  1. For $n \ge 5$, gives constant terms $\frac{205}{4}$ when $n \equiv 1 \pmod 4$ (`line 651`) and $\frac{209}{4}$ when $n \equiv 3 \pmod 4$ (`line 653`).
  2. Line 657 writes `$|\Arith(\CP_{3,1})| = 4$, $|\Arith(\CP_{3,2})| = 17$, $|\Arith(\CP_{3,n})| = 48$, and $|\Arith(\CP_{3,4})|=95$`.
  3. Line 676 prints the typographical duplication `\p'(n - 4) + \p'(n - 4)` in the intermediate expression for $h(n + 4)$ (in place of `\p'(n - 4) + \p'(n - 5)`, which `line 677` expands properly via $\mathfrak{p}'(n - 8) + n - 3$ and $\mathfrak{p}'(n - 9) + n - 4$).
- **Mathematical analysis**:
  1. Propagating the two omitted boundary terms from Item 6 increases $|\mathrm{SArith}(\mathcal{P}_{3,n})|$ by $1$ for every odd $n \ge 5$, shifting the constant terms to $\frac{209}{4}$ for $n \equiv 1 \pmod 4$ and $\frac{213}{4}$ for $n \equiv 3 \pmod 4$.
  2. Line 657 prints $|\mathrm{Arith}|$ (and $\mathcal{P}_{3,n}$ in place of $\mathcal{P}_{3,3}$) where $|\mathrm{SArith}|$ is meant; the actual total counts $|\mathrm{Arith}(\mathcal{P}_{3,n})|$ for $n = 1, 2, 3, 4$ are $16, 55, 200, 698$.
- **Counterexamples (`erratum_theorem53_mod1_disproof`, `erratum_theorem53_mod3_disproof`, `erratum_theorem53_base_arith_disproof`)**: Prove `smoothArithCount 3 5 = 166 ≠ 165`, `smoothArithCount 3 7 = 377 ≠ 376`, and `arithCount 3 n ≠ 4, 17, 48, 95` for $n = 1, 2, 3, 4$.
- **Amended Lean theorems**: `smoothArithCount_three_one`–`four`, `four_mul_smoothArithCount_three`, `cast_smoothArithCount_three_eq`, and `real_smoothArithCount_three_eq` in `Papers/arxiv_1903_01398/ThreeArmSmooth.lean`.

### 8. Section 5, Table 3 (`lines 706–721`) and Theorem 1.5 (Part 3) (`lines 198, 780`)

- **Compiled statements (`arXiv:1903.01398v1`, `lines 198, 706–721, 736, 740, 752, 754, 765–768, 780`)**:
  1. Table 3 (`lines 706–721`) inherits the missing $+1$ in $|\mathrm{SArith}(\mathcal{P}_{3,k})|$ for odd $k \ge 5$, and consequently undercounts $|\mathrm{Arith}(\mathcal{P}_{3,n})|$ by $\sum_{\substack{5 \le k \le n \\ k \text{ odd}}} C(n, k)$ for all $5 \le n \le 20$ (e.g., at $n = 5$, printing `(165, 2433)` instead of `(166, 2434)`).
  2. Correspondingly, $\eta_3(1), \eta_3(3)$ (`lines 736, 740`) shift from $-23, -2$ to $-24, -3$; $\gamma(1), \gamma(3)$ (`lines 752, 754`) shift from $\frac{3}{4}, \frac{11}{4}$ to $\frac{7}{4}, \frac{15}{4}$; the tail `-21 C_{n-1} + 2 C_{n-2}` (`line 768`) becomes `-23 C_{n-1} + 3 C_{n-2}` (valid for $n \ge 3$); and the asymptotic ratio (`lines 198, 780`) shifts from $\frac{78157}{600}$ to
     $$\frac{47}{2}\cdot 16 - \frac{305}{4}\cdot 4 + \frac{253}{4} - 23\cdot\frac{1}{4} + 3\cdot\frac{1}{16} + \frac{7}{4}\cdot\frac{76}{225} + \frac{15}{4}\cdot\frac{49}{225} + 2\cdot\frac{32}{225} = \frac{469367}{3600}.$$
- **Counterexamples (`erratum_table3_n_five_disproof`, `erratum_theorem15_part3_disproof`)**: Prove `smoothArithCount 3 5 ≠ 165 ∧ arithCount 3 5 ≠ 2433` and `¬ Filter.Tendsto (fun n ↦ (arithCount 3 n : ℝ) / (catalan n : ℝ)) Filter.atTop (nhds (78157 / 600))`.
- **Amended Lean theorems**: `table_P3n_smooth_values` in `ThreeArmSmooth.lean`; `arithCount_three_formula_rat`, `arithCount_three_formula_ge_three_rat`, `table_P3n_total_values`, `table_P3n_values`, and `tendsto_arithCount_three_div_catalan` in `Papers/arxiv_1903_01398/ThreeArmTotal.lean`.

## Source & Attribution

- **Title**: *Arithmetical Structures on Paths With a Doubled Edge*
- **Author(s)**: Darren Glass, Joshua Wagner
- **Copyright**: Copyright © 2019 Darren Glass, Joshua Wagner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1903.01398 (`arXiv:1903.01398v1`); arXiv math.CO (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Conjecture 1.4 (`Papers.arxiv_1903_01398.SmoothArithGrowthConjecture`, `wagner-glass-2-20-19.tex`, lines 191–193) is formalized as a named `Prop` definition (not a kernel axiom) and verified unconditionally for `m = 1, 2, 3` (`tendsto_smoothArithCount_one_div_choose`, `tendsto_smoothArithCount_two_div_choose`, `tendsto_smoothArithCount_three_div_choose`, and `smoothArithGrowthConjecture_le_three`).

## Mathematical Scope & Carriers

Multigraph arithmetical structures, integer adjacency matrices, generalized Laplacians, and critical groups are built directly on the canonical `Mathlib` and `PaperLib` carriers (`Graph V E`, `Graph.adjMatrixInt`, `Matrix.genLaplacian`, `Matrix.IsArithmeticalStructure`, `Matrix.intCriticalGroup`, `Matrix.intCokernel`, `Matrix.finite_isArithmeticalStructure`, `Matrix.IsArithmeticalStructure.adjugate_eq_natCard_intCriticalGroup_smul`, `Nat.catalanTriangle` in `PaperLib.Combinatorics.BallotPath.SlopeBallot`, and `Nat.ballotTriangle` in `PaperLib.Combinatorics.Enumerative.BallotExt`, together with `TauCeti`'s Catalan recurrence).

Ten statement discrepancies in `arXiv:1903.01398v1` (grouped into eight sections in `## Formalization Notes`: boundary `n = 1` of Theorem 3.2, Section 4 `k ≡ 3 (mod 4)` at `n = 2`, Section 4 `k ≡ 0 (mod 4)` sign, Section 4 extremal multiplicity-4 range, Section 4 extremal multiplicity-2 range, Section 4 odd-`n` maximum `b₁`, Section 4 / Theorem 1.5(2) ratio `76523/57600` vs. `76523/3600`, Section 5 Table 2 omitted `(0, all, 2)` and `(0, all, 3)` boundary terms, Theorem 5.3 constant shifts and `|Arith|` vs. `|SArith|`, and Table 3 / Theorem 1.5(3) `78157/600` vs. `469367/3600`) are documented with amended theorems and compiling counterexamples in `## Formalization Notes` and `ErrataCounterexamples.lean`.

## Module Map

| Module | Contents & Source Correspondence (`arXiv:1903.01398v1`) |
|:--- |:--- |
| `PaperLib/Combinatorics/Enumerative/BallotExt.lean` | Reusable Catalan–ballot triangle `Nat.ballotTriangle` (bridged to `Nat.catalanTriangle`), binomial-difference formulas, boundary columns, moment identities, Catalan convolution, uniform domination, and ratio / residue-class asymptotics. |
| `Papers/arxiv_1903_01398/MinusContinuedFraction.lean` | Least nonnegative residue `negMod`, minus-continued-fraction sequence `mcfSeq` and length `mcfLen` (`F(x₁, x₂)`), shift/scaling laws (`Lemma 2.7`), `F(4, x)` formula (`Lemma 2.8`), and sign lemma for $x^2 - \gamma x + 1$ (`Lemma 4.1`). |
| `Papers/arxiv_1903_01398/CompositionCounts.lean` | Nonnegative composition sets and counts `compThree`, `compTwo`, `compThreeModFour`, `compTwoModFour` ($\mathfrak{p}_3, \mathfrak{p}_2, \mathfrak{p}_3', \mathfrak{p}_2'$) and recurrence `Lemma 5.2`. |
| `Papers/arxiv_1903_01398/Defs.lean` | Multigraph carrier `doubledPathGraph` ($\mathcal{P}_{m,n}$), `ArithStruct`, Lorenzini Laplacian equivalence, `ArithCP`, `IsSmoothCP`, arm-swap symmetry (`arithCount_symm`, `smoothArithCount_symm`), `arithCount_eq_natCard_doubledPath`, Figures 1 and 2 structural and smoothness checks (`fig1_P32_checks`, `fig1_P15_checks`, `fig2SmoothCP32`, `fig2NonSmoothCP15`), and Conjecture 1.4 (`SmoothArithGrowthConjecture`). |
| `Papers/arxiv_1903_01398/CriticalGroup.lean` | Path-order minor cofactor evaluation, critical group order identity `|K| * (a_m * b_n) = 2` (`natCard_intCriticalGroup_mul_endpoints`), endpoint dichotomy $a_m b_n \in \{1, 2\}$ (`endpoints_mul_eq_one_or_two`, `arithCP_endpoints_dichotomy`), cyclic critical group proof (`isAddCyclic_intCriticalGroup_doubledPath`, `intCriticalGroup_equiv_zmod_two_of_endpoints_one`), and Figure 2 critical group witnesses (`fig2SmoothCP32_intCriticalGroup_trivial`, `fig2NonSmoothCP15_intCriticalGroup_zmod_two`, `Sec. 1`). |
| `Papers/arxiv_1903_01398/Smoothing.lean` | Finiteness of `ArithStruct`, arm-smoothing step `ArmSmoothStep`, pair-smoothing step `SmoothStepCP`, ancestor relation `IsAncestorCP`, smoothness characterization (`not_hasSmoothableVertex_iff_isSmoothCP`, `Definition 2.1`), and Figure 3 multi-step smoothing verification (`fig3SmoothCP13`, `fig3_step_one`, `fig3_step_two`, `fig3_isAncestor`). |
| `Papers/arxiv_1903_01398/AncestorCount.lean` | Subdivision trees `SubdivTree` and forests `SubdivForest`, Catalan–ballot leaf enumeration, unique smooth ancestor (`Theorem 2.2`), and descendant formula (`Corollary 2.3`). |
| `Papers/arxiv_1903_01398/SmoothParam.lean` | Ballot identities and ratio limit (`Lemma 2.4`), coprime root determination (`Lemma 2.6`), endpoint dichotomy (`Theorem 2.9`), and explicit $\overline{\mathbf{r}}$-vector bijections for $m = 1, 2, 3$ (`sArithCP_equiv_rbar_one`, `sArithCP_equiv_rbar_two`, `sArithCP_equiv_rbar_three`). |
| `Papers/arxiv_1903_01398/OneArm.lean` | Section 3 smooth and total counts on $\mathcal{P}_{1,n}$ (`Theorem 3.1`, sharp `Theorem 3.2` for `2 ≤ n` plus `n = 1`), and Theorem 1.5 (part 1) asymptotic `7/2`. |
| `Papers/arxiv_1903_01398/TwoArm.lean` | Section 4 smooth and total counts on $\mathcal{P}_{2,n}$ (`Theorem 4.2`), fiber multiplicity classification (`ncard_p2AKSet_fiber`), extremal bounds (`rbar_two_a1_le`, `rbar_two_max_a1`, `rbar_two_b_le`, `rbar_two_max_b1_even`, `rbar_two_b_le_odd`, `rbar_two_max_b1_odd`, `sArithCP_two_a1_le`, `sArithCP_two_max_a1`, `sArithCP_two_b1_le`, `sArithCP_two_b1_le_odd`), `Theorem 4.3` (`arithCount_two_eq`, `arithCount_two_add`), `Table 1` rows `1..15` (`table_P2n_values`), and Theorem 1.5 (part 2) ratio `76523 / 3600` (`76523 / 14400` relative to `C_{n+1}`). |
| `Papers/arxiv_1903_01398/ThreeArmCases.lean` | Section 5 $\mathcal{P}_{3,n}$ parameter set `p3SmoothParamSet`, bounds, finiteness, and `k ≡ 1, 2 (mod 4)` bijections (`Table 2`). |
| `Papers/arxiv_1903_01398/ThreeArmCasesTwo.lean` | Section 5 `k ≡ 3, 0 (mod 4)` bijections (`Table 2`), combined composition formula, base counts, and repaired `four_mul_ncard_p3SmoothParamSet`. |
| `Papers/arxiv_1903_01398/ThreeArmSmooth.lean` | Repaired `Theorem 5.3`, 20-row `Table 3` smooth column, $\eta_1, \eta_2, \eta_3, \gamma$ identities, ballot formula, and residue-class limits. |
| `Papers/arxiv_1903_01398/ThreeArmTotal.lean` | Repaired exact formula for `arithCount 3 n` (`arithCount_three_formula_rat`, `arithCount_three_formula_ge_three_rat`), 20-row `Table 3` (`table_P3n_total_values`, `table_P3n_values`), Theorem 1.5 (part 3) ratio `469367 / 3600` (`tendsto_arithCount_three_div_catalan`), and Conjecture 1.4 verified for `m = 1, 2, 3` (`tendsto_smoothArithCount_one_div_choose`, `tendsto_smoothArithCount_two_div_choose`, `tendsto_smoothArithCount_three_div_choose`, `smoothArithGrowthConjecture_le_three`). |
| `Papers/arxiv_1903_01398/ErrataCounterexamples.lean` | Compiling counterexamples on genuine carriers for every statement discrepancy in `## Formalization Notes` (`erratum_theorem15_part2_disproof`, `erratum_theorem32_n_one_disproof`, `erratum_sec4_k_mod3_n_two_disproof`, `erratum_sec4_k_mod0_sign_disproof`, `erratum_sec4_multiplicity_four_disproof`, `erratum_sec4_multiplicity_two_disproof`, `erratum_sec4_max_b1_odd_disproof`, `erratum_table2_class_0_all_2_disproof`, `erratum_table2_class_0_all_3_disproof`, `erratum_theorem53_mod1_disproof`, `erratum_theorem53_mod3_disproof`, `erratum_theorem53_base_arith_disproof`, `erratum_table3_n_five_disproof`, `erratum_theorem15_part3_disproof`). |
