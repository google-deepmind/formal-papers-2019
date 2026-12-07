# Formalization of `arXiv:1907.07367v6`: *Query complexity of generalized Simon's problem*

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Zekun Ye, Yunqi Huang, Lvzhou Li, and
Yuyi Wang's *"Query complexity of generalized Simon's problem"*
(`GSP_new.tex`, `arXiv:1907.07367v6`).

## Source & Attribution

- **Title**: *Query complexity of generalized Simon's problem*
- **Author(s)**: Zekun Ye, Yunqi Huang, Lvzhou Li, Yuyi Wang
- **Source**: [https://arxiv.org/abs/1907.07367](https://arxiv.org/abs/1907.07367)
  (`arXiv:1907.07367v6`; submitted `2019-07-17`, updated `2021-09-03`; published in
  *Information and Computation*, 104790, 2021; DOI
  [10.1016/j.ic.2021.104790](https://doi.org/10.1016/j.ic.2021.104790))
- **Copyright**: Copyright © 2019–2021 Zekun Ye, Yunqi Huang, Lvzhou Li, and Yuyi Wang (retained by
  the original authors / copyright holders under CC BY 4.0).
- **Source Paper License**:
  [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is provided under CC BY 4.0 without warranties and
  subject to its disclaimer of warranties and limitation of liability (Section 5 of
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1907_07367.lean` and
  `Papers/arxiv_1907_07367/**/*.lean`), `Papers/arxiv_1907_07367/formalization.yaml`, and this
  `README.md` are an AI-generated modified and adapted formalization of the source paper: informal
  definitions, claims, lemmas, algorithms, and theorems were translated into Lean 4 declarations
  inside `namespace Papers.arxiv_1907_07367` with machine-checked proofs (and statement notes are
  recorded under `## Formalization Notes` below). Nothing in this formalization implies endorsement
  by, or affiliation with, the original authors or copyright holders.

## Scope & Quantitative Summary

Every compiled definition, example, claim, fact, lemma, theorem, and classical/quantum algorithm in
`GSP_new.tex` (Sections 1–4 and Appendix A) is formalized inside
`namespace Papers.arxiv_1907_07367`:

- **Lower bounds (Section 3)**: `Papers.arxiv_1907_07367.th_lower_rand` establishes query bound
  $\max\{k, \sqrt{1 - 2\varepsilon}\sqrt{p^{n - k}}\}$ for randomized algorithms with error
  $\varepsilon < 1/2$; `Papers.arxiv_1907_07367.th_lower_det` gives $\max\{k, \sqrt{p^{n - k}}\}$
  for deterministic decision trees; and `Papers.arxiv_1907_07367.th_lower_non` /
  `th_lower_non_pow` give $\max\{k, \sqrt{k(p^n - 1)/(p^{k + 1} - 1)}\} \ge \max\{k,
  \sqrt{k \cdot p^{n - k} / p}\}$ for nonadaptive deterministic algorithms.
- **Upper bound (Section 4)**: `Papers.arxiv_1907_07367.findSTree` implements Algorithm
   (`n - k - d` in Step 2, `d` in Step 3), and
  `Papers.arxiv_1907_07367.th_upper` proves worst-case deterministic query complexity at most
  $3\sqrt{p}\max\{k, \sqrt{k \cdot p^{n - k}}\}$ (where the explicit $\sqrt{p}$ factor arises from
  rounding $(n - k - \log_p k)/2$ to an integer, giving $O(1)$ for fixed prime $p$).
- **Exact quantum algorithm (Appendix A)**:
  `Papers.arxiv_1907_07367.algDoublePrime_three_query_decomp` explicitly factors each stage
  $\mathcal{A}''_m$ into 3 oracle queries $O_f$ using second-register negation $O_f^{-1} = V O_f V$
  over arbitrary finite additive codomains $Y$ (specializing to $O_f^{-1} = O_f$ for bitwise XOR
  when $Y = \mathbb{Z}_2^m$), and `Papers.arxiv_1907_07367.exactQuantumGSP_correct` proves that
  all $n - k$ stages ($3(n - k)$ queries total) recover $S$ with probability $1$ along every
  positive-probability measurement trace (`Papers.arxiv_1907_07367.IsExactGSPTrace`).
- **Intended-domain non-vacuity checks**: verified concretely on the 4-bit binary example
  (`example1Subgroup`, `example1Func`, `exhaustiveNonadaptiveAlg`,
  `lower_bounds_example1_nonvacuous`, `findGroupTree_example1_witness`,
  `findSTree_example1_witness`), subspace counts over $\mathbb{F}_2^4$
  (`card_rankSubgroups_two_four_two`, `card_rankSubgroupsContaining_two_four_two`), and genuine
  $\mathsf{GSP}(2, 2, 1)$ and $\mathsf{GSP}(3, 2, 1)$ quantum instances
  (`exactQuantumGSP_mod2_witness`, `exactQuantumGSP_mod3_witness`).

## Module Structure

- `Papers/arxiv_1907_07367.lean` — root umbrella exporting all nine submodules.
- `Papers/arxiv_1907_07367/Preliminaries.lean` — Sections 1–2: $\mathbb{F}_p^n$ subgroup/subspace
  equivalence, cosets, minimal generating sets vs. linear independence, `IsComplementSubgroup`,
  `fact_exgroup`, `fact_linear`, `fact_join`, promise predicates `IsGSPFunction`/`HasGSPPromise`,
  solver predicates (`SolvesGSPDet`, `SolvesGSPNonadaptive`, `SolvesGSPRand`), partial-oracle
  extension (`exists_isGSPFunction_of_eq_on`), difference-set bounds, and the 4-bit binary example
  (`example1Subgroup`, `example1Func`, `exhaustiveNonadaptiveAlg`).
- `Papers/arxiv_1907_07367/SubgroupCounting.lean` — Section 3 combinatorics: `rankSubgroups`,
  `rankSubgroupsContaining`, Gaussian binomial formulas (`claim_numsubgroup1_*`,
  `claim_numsubgroup2_*`), ratio bounds, double-counting avoidance (`claim_numjoin1`), and
  prescribed-intersection counting (`card_rankSubgroups_inf_eq`, `card_rankSubgroups_inf_eq_ge`).
- `Papers/arxiv_1907_07367/CharReduction.lean` — Section 3 reduction from $\mathsf{GSP}$ decision
  trees to Boolean characteristic-function trees querying $f_S(x) = \mathbf{1}[x \in S]$
  (`charFunc`, `simulateQuery`, `compileTreeToChar`, `compileTreeToChar_exists_cost_le`,
  `compileTreeToChar_error_card_eq`).
- `Papers/arxiv_1907_07367/LowerBounds.lean` — Section 3 lower bounds (`lemma_lower1_ran`,
  `lemma_lower2_ran`, `lemma_lower2_ran_ge`, `th_lower_rand`, `th_lower_det`, `th_lower_non`,
  `th_lower_non_pow`), non-vacuity check `lower_bounds_example1_nonvacuous`, exact disagreement
  weights, and the counterexample witness `erratum_lemma_lower2_ran_witness`.
- `Papers/arxiv_1907_07367/FindGroup.lean` — Section 4: `lemma_coset`, `lemma_findS`, adaptive
  recursive decision tree `findGroupTree` (with `findGroupInnerLoop` and `findGroupOuterLoop`),
  full correctness/cost specification `findGroupTree_spec`, sharp 
  bounds (`lemma_querytime_bot`, `lemma_querytime_ne_bot`), and `findGroupTree_example1_witness`.
- `Papers/arxiv_1907_07367/UpperBound.lean` — Section 4: `queryCosetCollisions`, `findSTree`,
  `findSTree_spec`, `th_upper`, and `findSTree_example1_witness`.
- `Papers/arxiv_1907_07367/UpperBoundErrata.lean` — Section 4 counterexample witnesses
  (`erratum_lemma_querytime_witness`, `not_lemma_querytime_ne_bot_eq`) on a genuine
  $\mathsf{GSP}(3, 3, 1)$ instance for the exact-equality claim in Lemma 
  when $A \ne \{0^n\}$.
- `Papers/arxiv_1907_07367/QuantumSubroutines.lean` — Appendix A unitaries: tensor/register lifts,
  `oracleUnitary`, one-query inversion `negSecondReg_conj_oracleUnitary`, coset transversals
  `IsTransversal`, normalized phase states `phaseSubgroupState`, 1-query `simonSubroutine`, and
  general-prime `shrinkSubgroup`.
- `Papers/arxiv_1907_07367/QuantumAlgorithm.lean` — Appendix A exact quantum algorithm:
  `shrinkKernel`, `iteratedShrink`, `algPrime`, 3-query exact amplitude amplification
  `algDoublePrime` (`algDoublePrime_three_query_decomp`, `algDoublePrime_exact`), trace invariant
  `IsExactGSPTrace`, `exactQuantumGSP`, `exactQuantumGSP_correct`, non-vacuity witnesses
  (`exactQuantumGSP_mod2_witness`, `exactQuantumGSP_mod3_witness`), and the Step 1 `U_1`
  counterexample witness `erratum_appendixA_sub2_u1_witness`.

## Main Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_1907_07367`.

| Paper Reference (`GSP_new.tex`, `arXiv:1907.07367v6`) | Main Lean Declaration(s) |
| :--- | :--- |
| Table  (L140–162) | `example1Subgroup`, `example1Func`, `mem_example1Subgroup_iff`, `example1Func_table`, `isGSPFunction_example1` |
| Problem  (L164–180) | `IsGSPFunction`, `HasGSPPromise`, `SolvesGSPDet`, `SolvesGSPNonadaptive`, `SolvesGSPRand` |
| Theorem  (L212–215) | `th_lower_rand`, `th_lower_det` |
| Theorem  (L218–221, L625–640) | `th_lower_non`, `th_lower_non_pow` |
| Theorem  (L223–226, L649–651) | `th_upper`, `findSTree_example1_witness` |
| Definition  (L351–357) | `IsComplementSubgroup`, `isComplementSubgroup_top_iff`, `exists_complementSubgroup` |
| Facts , ,  (L362–380) | `fact_exgroup`, `fact_linear`, `fact_join` |
| Claims , ,  (L403–427, L609–620) | `card_rankSubgroups_eq_qBinom`, `claim_numsubgroup1_*`, `card_rankSubgroupsContaining_eq_qBinom`, `claim_numsubgroup2_*`, `claim_numjoin1` |
| Lemma  (L493–581) | `compileTreeToChar_exists_cost_le`, `compileTreeToChar_error_card_eq`, `lemma_lower1_ran` |
| Lemma  (L586–603) | `card_rankSubgroups_inf_eq`, `card_rankSubgroups_inf_eq_ge`, `lemma_lower2_ran`, `lemma_lower2_ran_ge`, `erratum_lemma_lower2_ran_witness` |
| Algorithm , Lemma  (L667–713) | `findGroupTree`, `findGroupTree_spec`, `lemma_querytime_bot`, `lemma_querytime_ne_bot`, `erratum_lemma_querytime_witness`, `not_lemma_querytime_ne_bot_eq` |
| Algorithm  (L727–746) | `findSTree`, `findSTree_spec`, `findSTree_example1_witness` |
| Lemmas ,  (L756–793) | `lemma_coset`, `lemma_findS` |
| Appendix A ,  (L870–927) | `simonSubroutine`, `simonSubroutine_apply_zero`, `simonSubroutine_prob_zmodOrtho_eq_one`, `shrinkSubgroup`, `shrinkSubgroup_apply_phaseSubgroupState`, `erratum_appendixA_sub2_u1_witness` |
| Appendix A , $\mathcal{A}_m, \mathcal{A}'_m, \mathcal{A}''_m$ (L929–954) | `iteratedShrink`, `algPrime`, `algDoublePrime`, `algDoublePrime_three_query_decomp`, `algDoublePrime_exact`, `exactQuantumGSP`, `exactQuantumGSP_correct` |

## Formalization Notes

All notes below refer strictly to the compiled source `GSP_new.tex`
(`arXiv:1907.07367v6`). Three local statement/proof-step discrepancies in `GSP_new.tex` are
repaired without affecting any main theorem (`th_lower_rand`, `th_lower_det`, `th_lower_non`,
`th_upper`, `exactQuantumGSP_correct`), and each is accompanied by a compiling counterexample on a
genuine $\mathsf{GSP}$ instance under standard Lean axioms:

1. **Prescribed-intersection subgroup count in Lemma **
   (`GSP_new.tex:594-595`, `arXiv:1907.07367v6`):
   - *Compiled text*: Counting rank-$k$ subgroups $S'$ extending $S_2 = \langle T_Q \cap S \rangle$
     (rank $x$) while avoiding $S_1 \setminus S_2$ (where $S_1 = \langle T_Q \rangle$, rank $y \le
     k/2$), lines 594–595 print the numerator's final exponent as $y + (k - x + 1)$ instead of
     $y + (k - x - 1)$ and omit the feasibility condition $y - x \le n - k$ needed for a nonzero
     count.
   - *Counterexample*: At $(p, n, k) = (3, 7, 6)$ with $Q = \{0, e_0, e_1\}$ ($|Q| = 3 = k/2$) and
     $S = \{v \in \mathbb{F}_3^7 \mid v_0 = v_1\}$ (rank $6$), we have $S_2 = \{0\}$ ($x = 0$) and
     $S_1 = \mathrm{span}\{e_0, e_1\}$ ($y = 2 \le k/2$), yet $y - x = 2 > 1 = n - k$, so zero
     rank-$6$ subgroups satisfy $S' \cap S_1 = S_2$ (witnessed in
     `Papers.arxiv_1907_07367.erratum_lemma_lower2_ran_witness`).
   - *Repair*: `card_rankSubgroups_inf_eq` and `card_rankSubgroups_inf_eq_ge` explicitly carry the
     feasibility condition $\dim S_1 - \dim U \le n - k$; in `lemma_lower2_ran`, partitioning over
     execution traces automatically ensures every nonempty fiber satisfies this inequality, proving
     the exact $\Omega(k)$ randomized lower bound unconditionally.

2. **Exact-equality vs. upper-bound phrasing in Lemma **
   (`GSP_new.tex:702`, `arXiv:1907.07367v6`):
   - *Compiled text*: Line 702 states: *"If $A \neq \{0^n\}$, the number of queries is
     $p^d - 1 + (k_2 - k_1)\cdot(p^d - p^{d-1})$. If $A = \{0^n\}$, the number of queries is at most
     $p^d - 1 + (k_2 - k_1)$."* The accompanying proof (`GSP_new.tex:709-711`) establishes the
     opposite qualifier assignment: at most $p^d - 1 + (k_2 - k_1)(p^d - p^{d-1})$ when
     $A \neq \{0^n\}$ (since an inner-loop Step 9 expansion adds only $1$ query rather than
     $p^d - p^{d-1}$), and exact equality $p^d - 1 + (k_2 - k_1)$ when $A = \{0^n\}$.
   - *Counterexample*: At $(p, n, k, d) = (3, 3, 1, 1)$ with $A = \mathrm{span}\{e_0\} \neq \{0^3\}$,
     $S_1 = \{0\}$ ($k_1 = 0$), and $S = \mathrm{span}\{u_1\}$ where the first candidate $u_1$
     triggers Step 9, `findGroupTree` returns $S_2 = S$ ($k_2 = 1$) using $3$ queries, strictly less
     than $3^1 - 1 + (1 - 0)(3^1 - 3^0) = 4$ (witnessed in
     `Papers.arxiv_1907_07367.erratum_lemma_querytime_witness` and
     `Papers.arxiv_1907_07367.not_lemma_querytime_ne_bot_eq`).
   - *Repair*: `lemma_querytime_bot` proves exact equality $p^d - 1 + (k_2 - k_1)$ for $A = \bot$,
     and `lemma_querytime_ne_bot` proves the upper bound $\le p^d - 1 + (k_2 - k_1)(p^d - p^{d-1})$
     for $1 \le d$, yielding the exact total bound of `findSTree_spec` and `th_upper`.

3. **Unscaled $j$-th coordinate addition in Appendix A Algorithm  Step 1 (`U_1`)**
   (`GSP_new.tex:906-910`, `arXiv:1907.07367v6`):
   - *Compiled text*: Step 1 applies $U_1|x\rangle|z\rangle = |x\rangle|x + z\rangle$ to the $j$-th
     qudit ($y_j \neq 0$) and asserts the resulting state equals
     $\frac{1}{\sqrt{p}} \sum_{i \in \mathbb{Z}_p} \mu(g, i y)
     \bigl(\frac{1}{\sqrt{|K|}} \sum_{k \in K} \mu(g, k)|i y + k\rangle\bigr)|i\rangle$. When
     $p > 2$ and $y_j \neq 1$, writing $h = i y + k$ with $k \in K$ gives $h_j = i y_j \neq i$, so
     the second register holds $i y_j$ rather than $i$.
   - *Counterexample*: At $(p, n, k) = (3, 2, 1)$ with $S = \mathrm{span}\{(0, 1)\}$, $H = S^\perp$,
     and $y = (2, 0)$ ($y_0 = 2 \neq 1$), unscaled $U_1$ disagrees with the Step 1 display at
     $((2, 0), 1)$ and causes Step 2 ($U_2 : |x\rangle|i\rangle \mapsto |x - i y\rangle|i\rangle$)
     to leave nonzero amplitude outside $K$ (witnessed in
     `Papers.arxiv_1907_07367.erratum_appendixA_sub2_u1_witness`).
   - *Repair*: `shrinkU1` multiplies the $j$-th coordinate by $y_j^{-1}$, mapping
     $|h\rangle|z\rangle \mapsto |h\rangle|z + y_j^{-1} h_j\rangle$, which agrees with $U_1$ when
     $y_j = 1$ (in particular always for $p = 2$) and makes `shrinkSubgroup` produce exact
     $|\phi_g K\rangle|g \cdot y\rangle$ for every prime $p$ (`shrinkSubgroup_apply_phaseSubgroupState`).

### Minor Formalization Remarks

- **Integer rounding in Section 4 (`GSP_new.tex:803`)**: $d = (n - k - \log_p k)/2$ is rounded to
  $d = \lfloor (n - k - \lfloor \log_p k \rfloor)/2 \rfloor \in \{0, \dots, n - k\}$ in `th_upper`,
  producing the explicit constant $3\sqrt{p}$ (which is $O(1)$ for any fixed prime $p$).
- **Proof route for Lemma  (`GSP_new.tex:493-581`)**: `lemma_lower1_ran`
  proves the exact $\Omega(\sqrt{p^{n - k}})$ randomized lower bound (with explicit factor
  $\sqrt{1 - 2\varepsilon}$ for all $\varepsilon < 1/2$) via the characteristic-function reduction
  (`CharReduction.lean`) and Aaronson's promise relational adversary method
  (`PaperLib.Computability.QueryComplexity.PromiseAdversary`).
- **General additive codomains in Appendix A (`GSP_new.tex:856, 935`)**: `oracleUnitary` and
  `negSecondReg_conj_oracleUnitary` formalize $O_f^{-1} = V O_f V$ over any finite additive group
  $Y$, recovering $O_f^{-1} = O_f$ as the special case $Y = \mathbb{Z}_2^m$.
