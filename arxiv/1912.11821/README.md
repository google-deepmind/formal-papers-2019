# Lean 4 Formalization of `arXiv:1912.11821v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Koneri Chandrasekran and Devasir John Prabhakaran,
*"Geometric properties of Clausen's Hypergeometric Function $_3F_2(a,b,c;d,e;z)$"*
(`arXiv:1912.11821v1`, J. Math. Inequal., DOI `10.7153/jmi-2021-15-66`).

## Scope

* **Compiled source span**: `main.tex` lines 1–643 (up to
  `\end{document}`; post-`\end{document}` lines 645–711 excluded; 0 figures; original language:
  English).
* **Mathematical scope**: All sound definitions, background coefficient criteria, and repaired
  results from `arXiv:1912.11821v1` are proved in full (each repaired statement is paired with a
  positive joint witness and a necessity counterexample refuting the unrepaired parameter range).
  Eight compiled claims in the source paper—parts (2) and (3) of Lemma `lem1eq1` together with the
  six downstream admissibility and mapping theorems (`thm3eq0`, `thm10eq1`, `thm12eq0`, `thm7eq1`,
  `thm9eq0`, `thm6eq0`)—are false as stated under the paper's standing and local hypotheses and
  are formalized via explicit standard-Lean-axiom disproof theorems paired with joint hypothesis
  non-vacuity witnesses (see [Formalization Notes](#formalization-notes)). Section 6 (`Conclusion and Future Scope`, lines 595–601) contains
  informal outlook prose and an open research problem (`Problem`, line 600, regarding Dixon's
  summation formula) outside the formal theorem scope.

---

## Source & Attribution

- **Title**: *Geometric properties of Clausen's Hypergeometric Function $_3F_2(a,b,c;d,e;z)$*
- **Author(s)**: Koneri Chandrasekran, Devasir John Prabhakaran
- **Copyright**: Copyright © 2019 Koneri Chandrasekran, Devasir John Prabhakaran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1912.11821 (`arXiv:1912.11821v1`); DOI: https://doi.org/10.7153/jmi-2021-15-66; jmi-2021-15-66
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Module Architecture

### Paper Modules (`Papers/arxiv_1912_11821/`)

* [`Papers/arxiv_1912_11821.lean`](Papers/arxiv_1912_11821/) — Root export module importing all six
  paper leaves.
* [`Defs.lean`](Papers/arxiv_1912_11821/Defs.lean) — Clausen hypergeometric function `clausenFun`, shifted normalized kernel
  `clausenShifted`, Hadamard convolution operator `clausenOp`, real-parameter term sequence
  `clausenTermReal`, Taylor coefficient formulas, Pochhammer norm bounds, and Gamma cancellation
  lemmas.
* [`SummationIdentities.lean`](Papers/arxiv_1912_11821/SummationIdentities.lean) — Repaired identities, exact witnesses, and
  necessity counterexamples for `lem1eq1` (1) and (4); asymptotic divergence and disproofs for
  `lem1eq1` (2) and (3).
* [`Starlikeness.lean`](Papers/arxiv_1912_11821/Starlikeness.lean) — Repaired disc-starlikeness criteria, witnesses, and
  necessity counterexamples for `thm1eq0`, `thm2eq001`, and `cor2eq1`; disproof of `thm3eq0`.
* [`ParabolicStarlike.lean`](Papers/arxiv_1912_11821/ParabolicStarlike.lean) — Repaired parabolic-starlikeness criteria,
  witnesses, and necessity counterexamples for `thm4eq0` and `thm5eq0`; disproof of `thm6eq0`.
* [`Convexity.lean`](Papers/arxiv_1912_11821/Convexity.lean) — Repaired disc-convexity criterion, witness, and necessity
  counterexample for `thm11eq0`; disproofs of `thm10eq1` and `thm12eq0`.
* [`UniformConvexity.lean`](Papers/arxiv_1912_11821/UniformConvexity.lean) — Repaired uniform-convexity criterion, witness,
  and necessity counterexample for `thm8eq0`; disproofs of `thm7eq1` and `thm9eq0`.

### Reusable Mathematical Foundations (`PaperLib/`)

* `PaperLib.Analysis.SpecialFunctions.Hypergeometric.ClausenUnitSum` — Unit-argument summation
  theory for ${}_3F_2(a, b, c; b + 1, c + 1; 1)$ and its $(n + 1)$-weighted and
  $(n + 1)^{-1}$-weighted variants over $\mathbb{C}$ and $\mathbb{R}$, with convergence-abscissa
  sharpness witnesses (`a = 2, 1, 3`).
* `PaperLib.Analysis.UnivalentFunctions.DiscStarlike` — Disc-starlike ($\mathcal{SD}(\lambda)$,
  `Complex.IsDiscStarlike`) and disc-convex ($\mathcal{KD}(\lambda)$, `Complex.IsDiscConvex`)
  classes, inclusions, second-coefficient bounds, and Silverman-type Taylor coefficient criteria.
* `PaperLib.Analysis.UnivalentFunctions.RotatedBoundedTurning` — Rotated bounded turning class
  ($\mathcal{R}^{\mathrm{rot}}(\beta)$, `Complex.IsRotatedBoundedTurning`), MacGregor's (1962)
  coefficient bound $|a_n| \le 2(1 - \beta)/n$, Noshiro–Warschawski univalence for $\beta \ge 0$,
  and logarithmic extremals.
* `PaperLib.Analysis.UnivalentFunctions.UniformlyConvex` — Goodman's uniformly convex class
  ($\mathcal{UCV}$, `Complex.IsUniformlyConvex`), Alexander duality with Rønning's parabolic
  starlike class ($\mathcal{S}_p$, `Complex.IsParabolicStarlike`), order-$1/2$ inclusions, and
  Rønning–Goodman Taylor coefficient criteria.

---

## Source-to-Lean Correspondence

| Compiled Source Claim (`main.tex`) | Lean Declaration(s) | Status / Notes |
| :--- | :--- | :--- |
| $\mathcal{A}$, $\mathcal{S}$, $\mathcal{S}^*_\lambda$, $\mathcal{C}_\lambda$, $\mathcal{UCV}$, $\mathcal{S}_p$, $\mathcal{R}(\beta)$ (§1) | `Complex.IsNormalizedAnalytic`, `IsSchlicht`, `IsDiscStarlike`, `IsDiscConvex`, `IsUniformlyConvex`, `IsParabolicStarlike`, `IsRotatedBoundedTurning` | Canonical definitions |
| Coeff. criteria (`inteq2`, `inteq`, `lem4eq1`, `lem2eq1`) & MacGregor (`thm2eq2`) | `isDiscStarlike_of_tsum_le`, `isDiscConvex_of_tsum_le`, `isUniformlyConvex_of_tsum_mul_pred_le`, `isParabolicStarlike_of_tsum_le`, `IsRotatedBoundedTurning.norm_taylorCoeffZero_le` | Proved in full generality |
| ${}_3F_2(a,b,c;b+1,c+1;1)$ (`inteq6`, L242) | `Hypergeometric.hasSum_generalized_clausen_one`, `hasSum_clausenTermReal` | Non-resonant `b, c`, `a.re < 2` |
| Kernel & operator $\mathcal{I}_{a,b,c}(f)$ (`inteq5`, `inteq7`) | `clausenFun`, `clausenShifted`, `clausenOp`, `clausenTermReal` | `Defs.lean` |
| `lem1eq1` (1) (L259–263) | `lem1eq1_part1`, `lem1eq1_part1_witness`, `lem1eq1_part1_counterexample` | Repaired (`a < 1`, `0 < b, c`, `b ≠ c`) |
| `lem1eq1` (2) (L264–268) | `lem1eq1_part2_not_summable`, `lem1eq1_part2_disproof` | Disproved (diverges for all `a, b, c > 0`) |
| `lem1eq1` (3) (L269–273) | `lem1eq1_part3_not_summable`, `lem1eq1_part3_disproof` | Disproved (diverges for all `a, b, c > 0`) |
| `lem1eq1` (4) (L274–278) | `lem1eq1_part4`, `lem1eq1_part4_witness`, `lem1eq1_part4_counterexample` | Repaired (`a < 3`, `a ≠ 1, 2`, `b, c ≠ 1`, `0 < b, c`, `b ≠ c`) |
| `thm1eq0` (L338–343) | `thm1eq0`, `thm1eq0_witness`, `thm1eq0_counterexample` | Repaired (`‖a‖ < 1`, `0 < b, c`, `b ≠ c`, `0 < lam`) |
| `thm2eq001` (L362–368) | `thm2eq001`, `thm2eq001_witness`, `thm2eq001_counterexample` | Repaired (`‖a‖ < 2`, `‖a‖ ≠ 1`, `b, c ≠ 1`, `0 < b, c`, `b ≠ c`, `0 < lam`, `β < 1`) |
| `cor2eq1` (L406–412) | `cor2eq1`, `cor2eq1_witness`, `cor2eq1_counterexample` | Repaired (`‖a‖ < 2`, `‖a‖ ≠ 1`, `0 < b, c`, `b ≠ c`, `β < 1`) |
| `thm3eq0` (L413–418) | `thm3eq0_disproof`, `thm3eq0_hypotheses_nonvacuous` | Disproved |
| `thm10eq1` (L443–448) | `thm10eq1_disproof`, `thm10eq1_hypotheses_nonvacuous` | Disproved |
| `thm11eq0` (L452–459) | `thm11eq0`, `thm11eq0_witness`, `thm11eq0_counterexample` | Repaired (`‖a‖ < 1`, `0 < b, c`, `b ≠ c`, `0 < lam`, `β < 1`) |
| `thm12eq0` (L460–465) | `thm12eq0_disproof`, `thm12eq0_hypotheses_nonvacuous` | Disproved |
| `thm7eq1` (L493–498) | `thm7eq1_disproof`, `thm7eq1_hypotheses_nonvacuous` | Disproved |
| `thm8eq0` (L502–507) | `thm8eq0`, `thm8eq0_witness`, `thm8eq0_counterexample` | Repaired (`‖a‖ < 1`, `0 < b, c`, `b ≠ c`, `β < 1`) |
| `thm9eq0` (L532–537) | `thm9eq0_disproof`, `thm9eq0_hypotheses_nonvacuous` | Disproved |
| `thm4eq0` (L542–547) | `thm4eq0`, `thm4eq0_witness`, `thm4eq0_counterexample` | Repaired (`‖a‖ < 1`, `0 < b, c`, `b ≠ c`) |
| `thm5eq0` (L551–556) | `thm5eq0`, `thm5eq0_witness`, `thm5eq0_counterexample` | Repaired (`‖a‖ < 2`, `‖a‖ ≠ 1`, `b, c ≠ 1`, `0 < b, c`, `b ≠ c`, `β < 1`) |
| `thm6eq0` (L586–591) | `thm6eq0_disproof`, `thm6eq0_hypotheses_nonvacuous` | Disproved |

## Formalization Notes

This document records the mathematical statement discrepancies encountered while formalizing
Koneri Chandrasekran and Devasir John Prabhakaran, *"Geometric properties of Clausen's
Hypergeometric Function $_3F_2(a,b,c;d,e;z)$"*, `arXiv:1912.11821v1` (compiled span
`main.tex`, lines 1–643).

All repaired theorems, necessity counterexamples, joint non-vacuity witnesses, divergence proofs,
and disproofs are formalized in Lean 4 (`namespace Papers.arxiv_1912_11821`) strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### Summary of Statement Discrepancies

1. **Missing convergence and separation conditions in repaired claims (9 results across 8 labels):**
   In `lem1eq1` (1), `lem1eq1` (4), `thm1eq0`, `thm2eq001`, `cor2eq1`, `thm11eq0`, `thm8eq0`,
   `thm4eq0`, and `thm5eq0`, the published hypotheses `b, c > |a| - 1` (or `b, c > a - 1`) omit
   the sharp abscissa bounds `a < 1` / `‖a‖ < 1` (for `(n + 1)`-weighted sums), `a < 3` with
   `a ≠ 2` (for `(n + 1)⁻¹`-weighted sums), and `‖a‖ < 2` (for unweighted sums), as well as
   `b ≠ c` (and explicit positivity/order hypotheses where omitted). Each claim is formalized
   under its sharp repaired hypotheses alongside a counterexample refuting the unrepaired literal
   statement.
2. **Divergent weighted identities and dependent mapping/admissibility criteria (8 claims across
   7 labels):**
   In `lem1eq1` (2) and (3), the series $\sum_{n=0}^\infty (n + 1)^k c_n(a, b, c)$ ($k \in
   \{2, 3\}$) diverge for **every** $a, b, c > 0$. Consequently, the six downstream theorems
   relying on these divergent sums (`thm3eq0`, `thm10eq1`, `thm12eq0`, `thm7eq1`, `thm9eq0`,
   `thm6eq0`) admit explicit parameter tuples satisfying all standing and local hypotheses while
   violating the second-Taylor-coefficient bound of the target geometric function class. Each of
   these eight claims is refuted under all standing and local paper hypotheses by a `0-sorry`
   formal disproof theorem paired with a joint non-vacuity witness. No downstream claims were left
   unformalized: every affected downstream claim in `arXiv:1912.11821v1` (`thm3eq0`, `thm10eq1`,
   `thm12eq0`, `thm7eq1`, `thm9eq0`, and `thm6eq0`) is itself directly disproved under standard
   Lean axioms, and all remaining claims are formalized under their sharp repaired hypotheses.

---

### Part I. Repaired Statements and Necessity Counterexamples

### 1. `lem1eq1` (1) (`main.tex:259–263`, `arXiv:1912.11821v1`)

* **Source statement**: Assumes `a, b, c > 0` and `b, c > a - 1`, omitting `a < 1` and `b ≠ c`.
* **Mathematical issue**: By the asymptotic equivalence $c_n(a, b, c) \sim C\, n^{a - 3}$ for
  $a, b, c \notin -\mathbb{N}_0$, the weighted summand $(n + 1) c_n(a, b, c)$ is asymptotic to
  $C\, n^{a - 2}$, which fails to be summable whenever $a \ge 1$.
* **Counterexample**: `Papers.arxiv_1912_11821.lem1eq1_part1_counterexample` refutes the
  literal statement at $(a, b, c) = (3/2, 2, 3)$ (all literal hypotheses hold, yet $(n + 1)
  c_n(3/2, 2, 3) \ge 3/(n + 3)$ diverges by comparison with the harmonic series).
* **Repair**: `Papers.arxiv_1912_11821.lem1eq1_part1` proves the exact identity under `a < 1`,
  `0 < b`, `0 < c`, `b ≠ c`, witnessed at $(1/2, 2, 3)$ with exact sum $24/5$
  (`lem1eq1_part1_witness`).

### 2. `lem1eq1` (4) (`main.tex:274–278`, `arXiv:1912.11821v1`)

* **Source statement**: Assumes `a, b, c > 0`, `a ≠ 1, b ≠ 1, c ≠ 1`, and `b, c > max(0, a - 1)`,
  omitting `a < 3`, `a ≠ 2`, and `b ≠ c`.
* **Mathematical issue**: The summand $c_n(a, b, c)/(n + 1) \sim C\, n^{a - 4}$ diverges whenever
  $a \ge 3$. Moreover, at $a = 2$, the series converges while $\Gamma(2 - a)$ on the right-hand
  side has a pole (the closed-form expression takes the removable-singularity limit).
* **Counterexample**: `Papers.arxiv_1912_11821.lem1eq1_part4_counterexample` refutes the
  literal statement at $(a, b, c) = (9/2, 4, 5)$, where every term satisfies $c_n(9/2, 4, 5)/(n + 1)
  \ge 1$.
* **Repair**: `Papers.arxiv_1912_11821.lem1eq1_part4` proves the identity under `a < 3`, `a ≠ 1`,
  `a ≠ 2`, `b ≠ 1`, `c ≠ 1`, `0 < b`, `0 < c`, `b ≠ c`, witnessed at $(1/2, 2, 3)$ with exact sum
  $6/5$ (`lem1eq1_part4_witness`).

### 3. `thm1eq0` (`main.tex:338–343`, `arXiv:1912.11821v1`)

* **Source statement**: Assumes `a ∈ ℂ \ {0}`, `b > |a| - 1`, `c > |a| - 1`, and `0 < λ ≤ 1`,
  omitting `|a| < 1`, `b, c > 0`, and `b ≠ c`.
* **Counterexample**: `Papers.arxiv_1912_11821.thm1eq0_counterexample` refutes the unrepaired
  statement (even with `0 < b, c` added) at $(a, b, c, \lambda) = (3/2, 5, 6, 1)$: the left-hand
  side evaluates to $-1024/3 \le 2$, whereas the second Taylor coefficient of the shifted Clausen
  kernel is $15/14 > 1$, violating `Complex.IsDiscStarlike.norm_taylorCoeffZero_two_le`.
* **Repair**: `Papers.arxiv_1912_11821.thm1eq0` proves disc-starlikeness under `‖a‖ < 1`,
  `0 < b`, `0 < c`, `b ≠ c`, `0 < lam`, witnessed at $(1/4, 1, 2, 1)$ (`thm1eq0_witness`).

### 4. `thm2eq001` (`main.tex:362–368`) and Corollary (`main.tex:406–412`)

* **Source statement**: `thm2eq001` omits `|a| < 2` and `b ≠ c`; `cor2eq1` additionally omits
  `|a| ≠ 1`, `0 < b`, `0 < c`, and `β < 1`.
* **Counterexamples**: `Papers.arxiv_1912_11821.thm2eq001_counterexample` and
  `Papers.arxiv_1912_11821.cor2eq1_counterexample` refute the unrepaired statements at
  $(a, b, c, \lambda, \beta, f) = (5/2, 3, 4, 1, 0, \mathrm{rotatedBoundedTurningExtremal}\,0)$:
  the left-hand side equals $-64 \le 3/2$, while the second Taylor coefficient of
  `clausenOp a b c f` has modulus $3/2 > 1 = \lambda$.
* **Repairs**: `Papers.arxiv_1912_11821.thm2eq001` and `Papers.arxiv_1912_11821.cor2eq1`
  prove the mapping theorems under `‖a‖ < 2`, `‖a‖ ≠ 1`, `0 < b`, `0 < c`, `b ≠ c`, `β < 1`
  (plus `b ≠ 1, c ≠ 1, 0 < lam` in `thm2eq001`), witnessed at $(1/2, 2, 3, 1, 19/20, \mathrm{id})$
  (`thm2eq001_witness`, `cor2eq1_witness`).

### 5. `thm11eq0` (`main.tex:452–459`, `arXiv:1912.11821v1`)

* **Source statement**: Omits `|a| < 1` and `b ≠ c`.
* **Counterexample**: `Papers.arxiv_1912_11821.thm11eq0_counterexample` refutes the unrepaired
  statement at $(a, b, c, \lambda, \beta, f) = (3/2, 3, 4, 1, 0,
  \mathrm{rotatedBoundedTurningExtremal}\,0)$, where the left-hand side is $-512/5 \le 3/2$
  while the second Taylor coefficient has modulus $9/10 > 1/2 = \lambda/2$ (violating
  `Complex.IsDiscConvex.norm_taylorCoeffZero_two_le`).
* **Repair**: `Papers.arxiv_1912_11821.thm11eq0` proves the inclusion under `‖a‖ < 1`, `0 < b`,
  `0 < c`, `b ≠ c`, `0 < lam`, `β < 1`, witnessed at $(1/2, 2, 3, 1, 19/20, \mathrm{id})$
  (`thm11eq0_witness`).

### 6. `thm8eq0` (`main.tex:502–507`, `arXiv:1912.11821v1`)

* **Source statement**: Omits `|a| < 1` and `b ≠ c`.
* **Counterexample**: `Papers.arxiv_1912_11821.thm8eq0_counterexample` refutes the unrepaired
  statement at $(a, b, c, \beta, f) = (3/2, 3, 4, 0, \mathrm{rotatedBoundedTurningExtremal}\,0)$,
  where the left-hand side is $-576/5 \le 1/6$ while the second Taylor coefficient has modulus
  $9/10 > 1/2$ (violating `Complex.IsUniformlyConvex.norm_taylorCoeffZero_two_le`).
* **Repair**: `Papers.arxiv_1912_11821.thm8eq0` proves the inclusion under `‖a‖ < 1`, `0 < b`,
  `0 < c`, `b ≠ c`, `β < 1`, witnessed at $(1/2, 2, 3, 19/20, \mathrm{id})$ (`thm8eq0_witness`).

### 7. `thm4eq0` (`main.tex:542–547`) and `thm5eq0` (`main.tex:551–556`)

* **Source statements**: `thm4eq0` omits `|a| < 1`, `b, c > 0`, and `b ≠ c`; `thm5eq0` omits
  `|a| < 2`, `b ≠ c`, and explicit `β < 1`.
* **Counterexamples**:
  * `Papers.arxiv_1912_11821.thm4eq0_counterexample` refutes unrepaired `thm4eq0` at
    $(a, b, c) = (3/2, 5, 6)$ (`lhs = -14848/21 ≤ 2`, while $|a_2| = 15/14 > 1$, violating
    `Complex.IsParabolicStarlike.norm_taylorCoeffZero_two_le`).
  * `Papers.arxiv_1912_11821.thm5eq0_counterexample` refutes unrepaired `thm5eq0` at
    $(a, b, c, \beta, f) = (5/2, 3, 4, 0, \mathrm{rotatedBoundedTurningExtremal}\,0)$
    (`lhs = -412/3 ≤ 3/2`, while $|a_2| = 3/2 > 1$).
* **Repairs**: `Papers.arxiv_1912_11821.thm4eq0` and `Papers.arxiv_1912_11821.thm5eq0`, with
  positive witnesses `thm4eq0_witness` and `thm5eq0_witness`.

---

### Part II. Irreparably False Statements and Formal Disproofs

Each claim below is false under all standing and local hypotheses of `arXiv:1912.11821v1`, even
after adding positivity `0 < b, 0 < c` (and in parts (2)–(3), `lem1eq1`, `thm3eq0`, `thm10eq1`,
`thm7eq1`, and `thm6eq0` already under `0 < ‖a‖ < 1`). Every disproof is proved strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and accompanied by a joint
non-vacuity theorem for all hypotheses.

### 1. `lem1eq1` (2) (`main.tex:264–268`, `arXiv:1912.11821v1`)

* **Discrepancy**: For all $a, b, c > 0$, $(n + 1)^2 c_n(a, b, c)$ is asymptotic to $C\, n^{a - 1}$
  with $a - 1 > -1$, so the series diverges everywhere on the positive octant. The proof in
  `main.tex` applies the `a < 2` formula (`inteq6`) to shifted series with effective numerator
  parameters $a + 1$ and $a + 2$, where $a + 2 > 2$ violates convergence.
* **Formalization**: `Papers.arxiv_1912_11821.lem1eq1_part2_not_summable` (non-summability for
  all `a, b, c > 0`), `Papers.arxiv_1912_11821.lem1eq1_part2_disproof` (disproof at `(1/2, 2, 3)`),
  and `Papers.arxiv_1912_11821.lem1eq1_standing_hypotheses_nonvacuous`.

### 2. `lem1eq1` (3) (`main.tex:269–273`, `arXiv:1912.11821v1`)

* **Discrepancy**: For all $a, b, c > 0$, $(n + 1)^3 c_n(a, b, c) \ge (n + 1)^2 c_n(a, b, c) \ge 0$,
  so the series diverges everywhere on $a, b, c > 0$ (and the proof applies `inteq6` up to $a + 3$).
* **Formalization**: `Papers.arxiv_1912_11821.lem1eq1_part3_not_summable`,
  `Papers.arxiv_1912_11821.lem1eq1_part3_disproof` (at `(1/2, 2, 3)`), and
  `Papers.arxiv_1912_11821.lem1eq1_standing_hypotheses_nonvacuous`.

### 3. `thm3eq0` (`main.tex:413–418`, `arXiv:1912.11821v1`)

* **Discrepancy**: Relies on the divergent identity `lem1eq1` (2) and fails even for `0 < ‖a‖ < 1`
  and `0 < b, c`.
* **Formalization**: `Papers.arxiv_1912_11821.thm3eq0_disproof` witnesses failure at
  $(a, b, c, \lambda, f) = (1/2, 3, 4, 1/2, \mathrm{koebeFun})$, where `lhs = -256/5 ≤ 1` while
  $|a_2(\mathcal{I}_{1/2, 3, 4}(k))| = 3/5 > 1/2 = \lambda$. Joint hypothesis satisfiability is
  proved in `Papers.arxiv_1912_11821.thm3eq0_hypotheses_nonvacuous`.

### 4. `thm10eq1` (`main.tex:443–448`, `arXiv:1912.11821v1`)

* **Discrepancy**: Applies the univalent bound $|a_n| \le n$ and divergent `lem1eq1` (2) to the
  kernel $z\,{}_3F_2(a,b,c;b+1,c+1;z)$ itself (where $a_n = 1$), and contains the typo
  $(1 - b)(\lambda - c)$ on line 446. Even for `0 < ‖a‖ < 1` and `0 < b, c`, the criterion fails.
* **Formalization**: `Papers.arxiv_1912_11821.thm10eq1_disproof` witnesses failure of the
  literal statement at $(a, b, c, \lambda) = (1/2, 3, 4, 1/2)$, where `lhs = -64/5 ≤ 1` while
  $|a_2| = 3/10 > 1/4 = \lambda/2$. Joint hypothesis satisfiability is proved in
  `Papers.arxiv_1912_11821.thm10eq1_hypotheses_nonvacuous`.

### 5. `thm12eq0` (`main.tex:460–465`, `arXiv:1912.11821v1`)

* **Discrepancy**: Relies on the divergent sums `lem1eq1` (2) and (3) (also proof line 484 has an
  extra factor $2$).
* **Formalization**: `Papers.arxiv_1912_11821.thm12eq0_disproof` witnesses failure at
  $(a, b, c, \lambda, f) = (3/2, 2, 3, 1/2, \mathrm{koebeFun})$, where `lhs = -476 ≤ 1` while
  $|a_2(\mathcal{I}_{3/2, 2, 3}(k))| = 3/2 > 1/4 = \lambda/2$. Joint hypothesis satisfiability is
  proved in `Papers.arxiv_1912_11821.thm12eq0_hypotheses_nonvacuous`.

### 6. `thm7eq1` (`main.tex:493–498`, `arXiv:1912.11821v1`)

* **Discrepancy**: Relies on divergent sums and fails even for `0 < ‖a‖ < 1` and `0 < b, c`.
* **Formalization**: `Papers.arxiv_1912_11821.thm7eq1_disproof` witnesses failure at
  $(a, b, c) = (3/4, 4, 6)$, where `lhs = -3629056/7735 ≤ 1/3` while $|a_2| = 18/35 > 1/2$.
  Joint hypothesis satisfiability is proved in `Papers.arxiv_1912_11821.thm7eq1_hypotheses_nonvacuous`.

### 7. `thm9eq0` (`main.tex:532–537`, `arXiv:1912.11821v1`)

* **Discrepancy**: Relies on the divergent sums `lem1eq1` (2) and (3).
* **Formalization**: `Papers.arxiv_1912_11821.thm9eq0_disproof` witnesses failure at
  $(a, b, c, f) = (3/2, 2, 3, \mathrm{koebeFun})$, where `lhs = -528 ≤ 1/3` while
  $|a_2(\mathcal{I}_{3/2, 2, 3}(k))| = 3/2 > 1/2$. Joint hypothesis satisfiability is proved in
  `Papers.arxiv_1912_11821.thm9eq0_hypotheses_nonvacuous`.

### 8. `thm6eq0` (`main.tex:586–591`, `arXiv:1912.11821v1`)

* **Discrepancy**: Relies on the divergent sum `lem1eq1` (2) and fails even for `0 < ‖a‖ < 1` and
  `0 < b, c`.
* **Formalization**: `Papers.arxiv_1912_11821.thm6eq0_disproof` witnesses failure at
  $(a, b, c, f) = (3/4, 4, 6, \mathrm{koebeFun})$, where `lhs = -20690944/23205 ≤ 2` while
  $|a_2(\mathcal{I}_{3/4, 4, 6}(k))| = 36/35 > 1$. Joint hypothesis satisfiability is proved in
  `Papers.arxiv_1912_11821.thm6eq0_hypotheses_nonvacuous`.

---

### Part III. Minor Expositional Notes in `main.tex`

* Line 195: refers to $\mathcal{S}^*$ rather than $\mathcal{S}^*_\lambda$ for equation (`inteq2`).
* Line 223 (`inteq4`): prints $zf'(a)/f(z)$ instead of $zf'(z)/f(z)$.
* Line 244 (`inteq6`): assumes $\mathrm{Re}(2 - a) > 0$, $b, c > a - 1$, implicitly excluding
  nonpositive integer $b, c$.
* Line 348 (`thm1eq0` proof): states $f \in \mathcal{S}$ and $|a_n| \le 1$ when discussing the
  function $z\,{}_3F_2(a, b, c; b + 1, c + 1; z)$ (whose convolution multiplier is $1$).
* Lines 395, 400, 573: print $a - 1$ or $\Gamma(2 - a)$ where the bound on Taylor coefficients
  uses $|a|$ (hence $|a| - 1$ and $\Gamma(2 - |a|)$).
* Line 484 (`thm12eq0` proof): includes an extraneous factor of $2$ in the first term.
* Line 571 (`thm5eq0` proof): cites result (3) of `lem1eq1` instead of result (4).
