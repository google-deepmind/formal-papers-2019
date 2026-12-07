# Dynamic Structures of Monomials on $p$-adic Integers for Small Primes $p$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, cycle-lift theory, minimal decompositions, conjecture, and
examples in Myunghyun Jung and Donggyun Kim, *Dynamic Structures of Monomials on $p$-adic Integers
for Small Primes $p$* (`arXiv:1909.05605`).

## Formalization Notes

The notes below record three statement discrepancies identified while formalizing the compiled LaTeX
source `main.tex` of Myunghyun Jung and Donggyun Kim, *Dynamic
Structures of Monomials on $p$-adic Integers for Small Primes $p$* (`arXiv:1909.05605`, submitted
2019-09-12). Each item below is accompanied by a machine-checked counterexample on $\mathbb{Z}_5$
satisfying all standing hypotheses of the paper, together with the amended statement proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 5.5(2) (, `main.tex:1116-1131`): inverse-center sign for $M_{l,a,i,3}$ and $M_{l,a,i,4}$

#### Source statement

For $m \ge 2$ with $m \equiv 9 \pmod{20}$ and $t = \nu_5(m + 1)$, Theorem 5.5(2) displays the
minimal components around $\mathfrak{i}$ and $-\mathfrak{i}$ as

$$
M_{l,a,i,3} = (\mathfrak{i} + 5^{l+1}i + 5^{l+2}a + 5^{t+l+1}\mathbb{Z}_5) \cup
  \bigl((\mathfrak{i} + 5^{l+1}i + 5^{l+2}a)^{-1} + 5^{t+l+1}\mathbb{Z}_5\bigr),
$$

$$
M_{l,a,i,4} = (-\mathfrak{i} + 5^{l+1}i + 5^{l+2}a + 5^{t+l+1}\mathbb{Z}_5) \cup
  \bigl((-\mathfrak{i} + 5^{l+1}i + 5^{l+2}a)^{-1} + 5^{t+l+1}\mathbb{Z}_5\bigr),
$$

with a positive sign on the inverse center in both formulas (whereas the proof at `main.tex:1154`
writes $-(\mathfrak{i} + 5^{l+1}i + 5^{l+2}a)^{-1}$ for $M_{l,a,i,3}$ and
$+(-\mathfrak{i} + 5^{l+1}i + 5^{l+2}a)^{-1}$ for $M_{l,a,i,4}$).

#### Discrepancy and counterexample

For $m \equiv 9 \pmod{20}$, we have $m + 1 \equiv 10 \pmod{20}$, so $(\pm\mathfrak{i})^{m+1} = -1$.
Hence for any $c \in \pm\mathfrak{i} + 5\mathbb{Z}_5$ at shell depth $l + 1$, the monomial map
$f(x) = x^m$ satisfies $c^m \equiv -c^{-1} \pmod{5^{t+l+1}}$ (which stays in
$\pm\mathfrak{i} + 5\mathbb{Z}_5$), whereas $+c^{-1}$ lies in the opposite residue ball
$\mp\mathfrak{i} + 5\mathbb{Z}_5$.

In `Papers/arxiv_1909_05605/PrimeFiveInverseDecomp.lean`,
`counterexample_thm_Z5_mod20_eq_9_printed` verifies for $m = 9$ ($2 \le 9$, $9 \equiv 9 \pmod{20}$,
$t = \nu_5(10) = 1$, $l = 0$, $a = 0$, $i = 1$) that the printed sets

- $M_3 = (\mathfrak{i} + 5 + 5^2\mathbb{Z}_5) \cup ((\mathfrak{i} + 5)^{-1} + 5^2\mathbb{Z}_5)$,
- $M_4 = (-\mathfrak{i} + 5 + 5^2\mathbb{Z}_5) \cup ((-\mathfrak{i} + 5)^{-1} + 5^2\mathbb{Z}_5)$

satisfy $M_3 = M_4$ (so they are not disjoint), $(\mathfrak{i} + 5)^9 \notin M_3$ (so $M_3$ is not
forward-invariant), and consequently $M_3$ is not a minimal subset under $x \mapsto x^9$.

#### Formalization

In `Papers/arxiv_1909_05605/PrimeFiveInverseDecomp.lean`, `minCompZ5Mod20Eq9` pairs $c$ with
$+c^{-1}$ around $\pm 1$ ($j \in \{0, 1\}$) and with $-c^{-1}$ around $\pm\mathfrak{i}$
($j \in \{2, 3\}$), and `thm_Z5_mod20_eq_9` proves the resulting Fan--Liao minimal decomposition
for all $m \ge 2$ with $m \equiv 9 \pmod{20}$.

---

### 2. Conjecture 5.6 (, `main.tex:1165-1172`): $\min$ versus $\max$ in the exponent $t$

#### Source statement

For $m \ge 2$ with $m \equiv \pm 2 \pmod 5$, Conjecture 5.6 defines
$t = \min\{\nu_5(m \mp \mathfrak{i})\}$ and conjectures that at every level $L \ge t + 1$,
$x^m$ has $5^{t-1}$ growing $4$-cycles when $m \equiv \pm 2 \pmod{10}$ and $4 \cdot 5^{t-1}$
growing $4$-cycles when $m \equiv \pm 7 \pmod{10}$.

#### Discrepancy and counterexample

Since $\mathfrak{i} \equiv 2 \pmod 5$ and $-\mathfrak{i} \equiv 3 \pmod 5$, whenever
$m \equiv \pm 2 \pmod 5$ exactly one of $m - \mathfrak{i}$ and $m + \mathfrak{i}$ is divisible by
$5$ while the other is a $5$-adic unit (of valuation $0$). Therefore

$$
\min\{\nu_5(m - \mathfrak{i}), \nu_5(m + \mathfrak{i})\} = 0
$$

for every $m \equiv \pm 2 \pmod 5$, whereas

$$
\max\{\nu_5(m - \mathfrak{i}), \nu_5(m + \mathfrak{i})\} = \nu_5(m^2 + 1) \ge 1
$$

is the valuation that determines the number of growing $4$-cycles (and matches $t = 1, 2$ in
Example 5.7).

In `Papers/arxiv_1909_05605/PrimeFiveConjecture.lean`, `counterexample_conj_Z5_min_formula` proves
both the universal collapse $\min\{\nu_5(m - \mathfrak{i}), \nu_5(m + \mathfrak{i})\} = 0$ for all
$m \equiv \pm 2 \pmod 5$ and the explicit witness $m = 7 \equiv 7 \pmod{10}$, where $\min = 0$,
$\max = \nu_5(7^2 + 1) = 2$, and the number of growing $4$-cycles at level $3$ is
$20 = 4 \cdot 5^{2-1} \neq 4$.

#### Formalization

With $t = \nu_5(m^2 + 1) = \max\{\nu_5(m - \mathfrak{i}), \nu_5(m + \mathfrak{i})\}$,
`conj_Z5_mod10_eq_pm2` and `conj_Z5_mod10_eq_pm7` in
`Papers/arxiv_1909_05605/PrimeFiveConjecture.lean` prove both parts of Conjecture 5.6
unconditionally for all $m \ge 2$ and all levels $L \ge t + 1$.

---

### 3. Example 5.7 (`main.tex:1174-1213`): modulus $m \equiv 7 \pmod{10}$ versus $m \equiv 17 \pmod{20}$

#### Source statement

Example 5.7 assumes $m \equiv 7 \pmod{10}$, asserts that $\pm 1$ and $\pm\mathfrak{i}$ are fixed
points of $f(x) = x^m$, and lists minimal decompositions for $t = 1$ and $t = 2$ with fixed-point
set $\{0, \pm 1, \pm\mathfrak{i}\}$ and minimal components centered inside each of the four residue
balls $1 + 5\mathbb{Z}_5$, $-1 + 5\mathbb{Z}_5$, $\mathfrak{i} + 5\mathbb{Z}_5$, and
$-\mathfrak{i} + 5\mathbb{Z}_5$.

#### Discrepancy and counterexample

Since $\mathfrak{i} \in \mathbb{Z}_5$ is a primitive fourth root of unity ($\mathfrak{i}^2 = -1$),
we have $\mathfrak{i}^m = \mathfrak{i}$ if and only if $m \equiv 1 \pmod 4$. Under
$m \equiv 7 \pmod{10}$, the two residue classes modulo $20$ behave differently:

- When $m \equiv 17 \pmod{20}$, $m \equiv 1 \pmod 4$, so $\pm 1$ and $\pm\mathfrak{i}$ are all
  fixed points and the listed decompositions for $t = 1$ and $t = 2$ hold.
- When $m \equiv 7 \pmod{20}$, $m \equiv 3 \pmod 4$, so $\mathfrak{i}^m = -\mathfrak{i} \neq
  \mathfrak{i}$: the pair $\{\mathfrak{i}, -\mathfrak{i}\}$ forms a $2$-cycle rather than fixed
  points, and $x \mapsto x^m$ maps $\mathfrak{i} + 5\mathbb{Z}_5$ into
  $-\mathfrak{i} + 5\mathbb{Z}_5$. Hence the listed subsets $M_{l,3}, M_{l,4}$ (for $t = 1$) and
  $M_{l,i,3}, M_{l,i,4}$ (for $t = 2$) are not forward-invariant and not minimal.

In `Papers/arxiv_1909_05605/PrimeFiveExample.lean`:

- `counterexample_example_Z5_mod10_eq_7_t1` verifies at $m = 27 \equiv 7 \pmod{20}$
  ($t = \nu_5(27^2 + 1) = 1$) that $\mathfrak{i}^{27} = -\mathfrak{i} \neq \mathfrak{i}$ and
  `minCompZ5ExT1 0 2` ($M_{0,3}$) is neither forward-invariant nor minimal.
- `counterexample_example_Z5_mod10_eq_7_t2` verifies at $m = 7 \equiv 7 \pmod{20}$
  ($t = \nu_5(7^2 + 1) = 2$) that $\mathfrak{i}^7 = -\mathfrak{i} \neq \mathfrak{i}$ and
  `minCompZ5ExT2 0 0 2` ($M_{0,0,3}$) is neither forward-invariant nor minimal.

#### Formalization

In `Papers/arxiv_1909_05605/PrimeFiveExample.lean`, `example_Z5_mod20_eq_17_t1` (with concrete
witness $m = 17$ in `witness_example_Z5_mod20_eq_17_t1`) and `example_Z5_mod20_eq_17_t2` (with
concrete witness $m = 157$ in `witness_example_Z5_mod20_eq_17_t2`) prove both minimal
decompositions unconditionally under the sharpened hypothesis $m \equiv 17 \pmod{20}$.

## Source & Attribution

- **Title**: *Dynamic Structures of Monomials on $p$-adic Integers for Small Primes $p$*
- **Author(s)**: Myunghyun Jung, Donggyun Kim
- **Copyright**: Copyright © 2019 Myunghyun Jung, Donggyun Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1909.05605 (`arXiv:1909.05605v1`); arXiv math.NT (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

Every formalizable definition, proposition, theorem, conjecture, and example in
`main.tex` is formalized in `namespace Papers.arxiv_1909_05605`
and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero custom axioms:

- **Background theorems proved unconditionally**: Theorem 1.1 (the general Fan--Liao minimal
  decomposition theorem for every polynomial $f \in \mathbb{Z}_p[X]$ with $\deg f \ge 2$),
  Proposition 2.3 (1)--(5) and Proposition 3.4 ($p = 2$ cycle lifts), and Proposition 2.5 (1)--(4)
  and Proposition 2.6 (1)--(3) ($p \ge 3$ cycle lifts and splitting regimes).
- **Main theorems ($p = 2, 3, 5$)**: complete minimal decompositions of $x \mapsto x^m$ for all
  $m \ge 2$ on $\mathbb{Z}_2$ (Section 3), $\mathbb{Z}_3$ (Section 4), and $\mathbb{Z}_5$ for
  $m \equiv 0, 1, -1 \pmod 5$ (Section 5).
- **Conjecture 5.6 and Example 5.7 ($p = 5$, $m \equiv \pm 2 \pmod 5$)**: unconditional proof of
  the repaired Conjecture 5.6 with $t = \nu_5(m^2 + 1) = \max\{\nu_5(m \mp \mathfrak{i})\}$, and
  unconditional proofs of the $t = 1$ and $t = 2$ minimal decompositions in Example 5.7 under
  $m \equiv 17 \pmod{20}$.
- **Statement discrepancies**: three statement discrepancies in Section 5 (the $+c^{-1}$ sign in
  Theorem 5.5(2) for $M_{l,a,i,3}, M_{l,a,i,4}$, $\min$ versus $\max$ in Conjecture 5.6, and
  $m \equiv 7 \pmod{10}$ versus $m \equiv 17 \pmod{20}$ in Example 5.7) are documented with
  machine-checked counterexamples and amended theorems in `## Formalization Notes`. (In addition,
  the display in Theorem 4.5(1) includes a stray index `\bigcup_{i=1}^2 M_{l,a,i}` before defining
  the single family $M_{l,a}$; `thm_Z3_mod6_eq_2` indexes the components by $(l, a)$ matching the
  component definition and proof.)

## Module Map & Source Correspondence

Entrypoint: [`Papers/arxiv_1909_05605.lean`](Papers/arxiv_1909_05605/).

| Module | Paper Section / Results | Key Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Sec. 1 (Thm 1.1 defs), Sec. 2.1 (Prop 2.1), Sec. 3 (Prop 3.1) | `padicBall`, `enatVal_mul_eq`, `enatVal_add_min_and_eq_of_ne`, `attractingBasin`, `IsMinimalDecomposition`, `monomialPoly`, `monomialMap`, `prop_pZp_attracting_basin` |
| `Cycles.lean` | Sec. 2.2 (Defs 2.2, 2.4; eqs. `a_l`, `b_l`, `A_l`, `B_l`) | `IsCycleAtLevel`, `cycleLiftSet`, `IsLiftOfCycle`, `IsLiftAtLevel`, `cycleCylinder`, `cycleMultiplier`, `cycleShift`, `cycleValA`, `cycleValB`, `StronglyGrowsAtLevel`, `StronglySplitsAtLevel`, `WeaklyGrowsAtLevel`, `WeaklySplitsAtLevel`, `GrowsTailsAtLevelTwo`, `GrowsAtLevel`, `SplitsAtLevel`, `GrowsTailsAtLevel`, `PartiallySplitsAtLevel`, `GrowsForeverFromLevel` |
| `LiftsTwo.lean` | Sec. 2.2 (Prop 2.3 (1)--(5)), Sec. 3 (Prop 3.4) | `isMinimalSubset_of_stronglyGrowsAtLevel`, `lifts_of_stronglySplitsAtLevel`, `stronglySplitsAtLevel_of_weaklyGrowsAtLevel`, `exists_lifts_of_weaklySplitsAtLevel`, `exists_periodicOrbit_of_growsTailsAtLevelTwo` |
| `LiftsOdd.lean` | Sec. 2.2 (Prop 2.5 (1)--(4), Prop 2.6 (1)--(3)) | `isLiftOfCycle_cycleLiftSet_of_growsAtLevel`, `growsForeverFromLevel_of_growsAtLevel`, `lifts_of_splitsAtLevel`, `lifts_of_growsTailsAtLevel`, `lifts_of_partiallySplitsAtLevel`, `splitsAtLevel_case_valB_lt_valA`, `splitsAtLevel_case_valA_le_valB`, `splitsAtLevel_case_level_le` |
| `FanLiaoDecomposition.lean` | Sec. 1 (Thm 1.1) | `finite_periodicPts_of_two_le_natDegree`, `countable_clopen_isMinimalSubset`, `thm_fanLiao_minimal_decomposition` |
| `PrimeTwo.lean` | Sec. 3 (Thm 3.2, Prop 3.3, Thm 3.6 (1)) | `thm_Z2_even`, `prop_Z2_mod4_eq_1`, `minCompZ2Mod4Eq1`, `thm_Z2_mod4_eq_1` |
| `PrimeTwoModThree.lean` | Sec. 3 (Prop 3.5, Thm 3.6 (2)) | `prop_Z2_mod4_eq_3`, `minCompZ2Mod4Eq3`, `thm_Z2_mod4_eq_3` |
| `PrimeThree.lean` | Sec. 4 (Thm 4.1 (1)--(2), Prop 4.2, Thm 4.3 (1)--(2)) | `thm_Z3_mod6_eq_0`, `thm_Z3_mod6_eq_3`, `prop_Z3_mod6_eq_1`, `prop_Z3_mod6_eq_4`, `minCompZ3Mod6Eq1`, `minCompZ3Mod6Eq4`, `thm_Z3_mod6_eq_1`, `thm_Z3_mod6_eq_4` |
| `PrimeThreeModTwo.lean` | Sec. 4 (Prop 4.4, Thm 4.5 (1)--(2)) | `prop_Z3_mod6_eq_2`, `prop_Z3_mod6_eq_5`, `minCompZ3Mod6Eq2`, `minCompZ3Mod6Eq5`, `thm_Z3_mod6_eq_2`, `thm_Z3_mod6_eq_5` |
| `PrimeFive.lean` | Sec. 5 ($\mathfrak{i} \in \mathbb{Z}_5$, $x^5 - x$, Thm 5.1 (1)--(3)) | `padicFiveI`, `X_pow_five_sub_X_eq`, `thm_Z5_mod10_eq_0`, `thm_Z5_mod20_eq_5`, `thm_Z5_mod20_eq_15` |
| `PrimeFiveModOne.lean` | Sec. 5 (Prop 5.2 (1)--(3), Thm 5.3 (1)--(3)) | `prop_Z5_mod20_eq_1`, `prop_Z5_mod10_eq_6`, `prop_Z5_mod20_eq_11`, `minCompZ5Mod20Eq1`, `thm_Z5_mod20_eq_1`, `minCompZ5Mod10Eq6`, `thm_Z5_mod10_eq_6`, `minCompZ5Mod20Eq11`, `thm_Z5_mod20_eq_11` |
| `PrimeFiveInverse.lean` | Sec. 5 (Prop 5.4 (1)--(2)) | `prop_Z5_mod10_eq_4`, `prop_Z5_mod10_eq_9` |
| `PrimeFiveInverseDecomp.lean` | Sec. 5 (Thm 5.5 (1)--(3) + Thm 5.5(2) counterexample) | `minCompZ5Mod10Eq4`, `thm_Z5_mod10_eq_4`, `minCompZ5Mod20Eq9`, `thm_Z5_mod20_eq_9`, `counterexample_thm_Z5_mod20_eq_9_printed`, `minCompZ5Mod20Eq19`, `minCompZ5Mod20Eq19I`, `thm_Z5_mod20_eq_19` |
| `PrimeFiveConjecture.lean` | Sec. 5 (Conjecture 5.6 (1)--(2) + $\min$ counterexample) | `enatVal_sub_add_enatVal_add_padicFiveI`, `min_enatVal_sub_add_padicFiveI_eq_zero`, `max_enatVal_sub_add_padicFiveI_eq`, `conj_Z5_mod10_eq_pm2`, `conj_Z5_mod10_eq_pm7`, `counterexample_conj_Z5_min_formula` |
| `PrimeFiveExample.lean` | Sec. 5 (Example 5.7 for $m \equiv 17 \pmod{20}$, $t = 1, 2$ + counterexamples) | `minCompZ5ExT1`, `example_Z5_mod20_eq_17_t1`, `witness_example_Z5_mod20_eq_17_t1`, `minCompZ5ExT2`, `example_Z5_mod20_eq_17_t2`, `witness_example_Z5_mod20_eq_17_t2`, `counterexample_example_Z5_mod10_eq_7_t1`, `counterexample_example_Z5_mod10_eq_7_t2` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_1909_05605'
lake exe axioms --module 'Papers.arxiv_1909_05605'
```
