# A Composition Theorem for Randomized Query Complexity via Max-Conflict Complexity

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ICALP.2019.64`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Composition Theorem for Randomized Query Complexity via Max-Conflict Complexity* (LIPIcs ICALP 2019, Art. 64), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Composition Theorem for Randomized Query Complexity via Max-Conflict Complexity*
- **Author(s)**: Dmitry Gavinsky, Troy Lee, Miklos Santha, and Swagato Sanyal
- **Copyright**: Copyright © Dmitry Gavinsky, Troy Lee, Miklos Santha, and Swagato Sanyal (retained under CC BY 3.0).
- **Source**: `lipics-icalp-2019-64`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.64; LIPIcs ICALP 2019
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For any total relation $f \subseteq \{0,1\}^n \times S$ and any partial Boolean function $g : \{0,1\}^m \to \{0,1,*\}$, we formalize the conflict complexity $\chi(g)$ and max-conflict complexity $\bar{\chi}(g)$ and prove the randomized query composition theorem:

$$\mathrm{R}_{1/3}(f \circ g^n) \ge \frac{1}{9} \, \mathrm{R}_{4/9}(f) \cdot \bar{\chi}(g) \ge \frac{1}{9\sqrt{52}} \, \mathrm{R}_{4/9}(f) \cdot \sqrt{\mathrm{R}_{1/3}(g)}.$$

We also formalize the relationship $\bar{\chi}(g) \ge \mathrm{RS}(g)$ with randomized sabotage complexity, the tightness construction $(f_0, g_0)$ showing $\mathrm{R}_{4/9}(f_0) \in \Theta(\sqrt{n})$, $\mathrm{R}_{1/3}(g_0) \in \Theta(n)$, and $\mathrm{R}_{1/3}(f_0 \circ g_0^n) \in \Theta(n)$, and both the repaired bound and matching lower bound for the $\varepsilon$-dependent form of Claim 13(iii) (see [Formalization Notes](#formalization-notes)).

All results are built directly on upstream decision-tree, minimax, and concentration primitives from `Cslib` (`Cslib.Computability.QueryComplexity.Defs`, `Cslib.Computability.QueryComplexity.Measures`, `Cslib.Probability.PMF.Coin`) and `CslibFrontier` (`CslibFrontier.Foundations.Combinatorics.Hoeffding`, `CslibFrontier.Probability.Concentration`, `CslibFrontier.Probability.PMF.Coin`), with zero `sorry`, zero custom axioms, and zero megatheorem axioms.

## Main Results

All declarations live in `namespace Papers.lipics_icalp_2019_64` and are exported via `Papers/lipics_icalp_2019_64.lean`.

| Paper item | Lean declaration(s) | File |
| :--- | :--- | :--- |
| Definitions 1–3 ($D(h)$, $R_\varepsilon(h)$, $D_\varepsilon^\mu(h)$) | `detQueryComplexity`, `randQueryComplexity`, `distQueryComplexity` | `Defs.lean` |
| Fact 4 (Yao's minimax principle) | `minimax_principle`, `minimax_principle_iSup` | `Defs.lean` |
| Definition 5 (Subcubes & codimension) | `IsSubcube`, `subcubeOf`, `codim` | `Defs.lean` |
| Definition 6 (Composition $f \circ g^n$) | `composeRel`, `composeRel_total` | `Defs.lean` |
| Definitions 7–9 ($\chi(g)$, $\bar{\chi}(g)$) | `conflictCost`, `conflictFamily`, `conflictComplexity`, `maxConflictComplexity` | `ConflictComplexity.lean` |
| Theorems 5 & 7 ($\bar{\chi}(g) \ge \mathrm{RS}(g)$) | `theorem5_maxConflict_ge_sabotage`, `theorem7_maxConflict_ge_sabotage` | `ConflictComplexity.lean` |
| Theorem 6 ($\chi(g) \in \Omega(\sqrt{R_{1/3}(g)})$) | `theorem6_conflict_ge_sqrt_rand` | `ConflictVsRand.lean` |
| Theorem 3 ($\bar{\chi}(g) \in \Omega(\sqrt{R_{1/3}(g)})$) | `theorem3_maxConflict_ge_sqrt_rand` | `ConflictVsRand.lean` |
| Definition 10 / Algorithm 2 | `ProcessOutcome`, `queryProcessFixed`, `queryProcess` | `QueryProcess.lean` |
| Theorem 8 (Exact reach probability) | `theorem8_queryProcess_reach_prob`, `queryProcess_output_prob` | `QueryProcess.lean` |
| Claim 11 (Full-tree characterization) | `claim11_full_iff`, `claim11_conflictFamily_eq_expect` | `QueryProcess.lean` |
| Definition 12 (Multi-coordinate full trees) | `IsFullMulti` | `QueryProcess.lean` |
| Theorem 4 ($R_{1/3}(f \circ g^n) \in \Omega(R_{4/9}(f) \cdot \bar{\chi}(g))$) | `theorem4_composition_maxConflict` | `Composition.lean` |
| Theorem 1 ($R_{1/3}(f \circ g^n) \in \Omega(R_{4/9}(f) \cdot \sqrt{R_{1/3}(g)})$) | `theorem1_composition` | `Composition.lean` |
| Claim 13(i) ($R_{4/9}(f_0) \in \Omega(\sqrt{n})$) | `claim13_i` | `TightnessBase.lean` |
| Claim 13(ii) ($R_{1/3}(g_0) \in \Omega(n)$) | `claim13_ii` | `TightnessBase.lean` |
| Claim 13(iii) (repaired upper bound & constant-error bound) | `claim13_iii_repaired`, `claim13_iii_one_third` | `Tightness.lean` |
| Claim 13(iii) (sharp lower bound on $\varepsilon$-dependence) | `tightComp_dist_err_ge`, `claim13_iii_disproof` | `TightnessLowerBound.lean` |
| Theorem 2 (Tightness of Theorem 1) | `theorem2_tightness` | `Tightness.lean` |
| Joint non-vacuity witnesses | `nonvacuity_composition`, `nonvacuity_maxConflict_sabotage` | `Tightness.lean` |

## Formalization Notes

### Dependence on $\varepsilon$ in Claim 13(iii)

In Section 6 of the ICALP 2019 paper, Claim 13(iii) states that the composed relation $f_0 \circ g_0^n$ satisfies $\mathrm{R}_\varepsilon(f_0 \circ g_0^n) \in O(n \cdot \sqrt{\log(1/\varepsilon)})$. Its proof invokes a Chernoff/Hoeffding bound across the $n$ independent blocks of $g_0$, where each block's majority vote over $k$ uniform queries has bias $\Omega(\sqrt{k/n})$ toward $g_0(x_i)$. For the $n$-block sum to exceed $\sqrt{n}$ with failure probability at most $\varepsilon$, the Hoeffding exponent scales as $n \cdot (\sqrt{k/n})^2 = k$, requiring $k = \Theta(\log(1/\varepsilon))$ queries per block—and hence $n \cdot k = \Theta(n \cdot \log(1/\varepsilon))$ total queries—rather than $O(n \cdot \sqrt{\log(1/\varepsilon)})$.

- **Impact on Theorem 2**: None. Theorem 2 only applies Claim 13(iii) at the constant error $\varepsilon = 1/3$, where $\mathrm{R}_{1/3}(f_0 \circ g_0^n) \in O(n)$ holds directly (`Papers.lipics_icalp_2019_64.claim13_iii_one_third`), so Theorem 2 (`Papers.lipics_icalp_2019_64.theorem2_tightness`) and all main theorems (Theorems 1–8) hold unconditionally.
- **Repaired upper bound**: `Papers.lipics_icalp_2019_64.claim13_iii_repaired` proves that for all $n \ge 4$ and $0 < \varepsilon < 1/2$,
  $$\mathrm{R}_\varepsilon(f_0 \circ g_0^n) \le 652 \, n \cdot \max(1, \ln(1/\varepsilon)).$$
- **Matching lower bound / disproof of the $\sqrt{\log(1/\varepsilon)}$ scaling**: `Papers.lipics_icalp_2019_64.tightComp_dist_err_ge` constructs a fixed-weight input distribution $\mu$ supported strictly on the promise domain $(g_0^{-1}(0) \cup g_0^{-1}(1))^n$ on which every deterministic decision tree $T$ of depth $q \le n\sqrt{n}/32$ incurs error at least $\frac{1}{8}\exp(-2880\,q/n)$. Consequently, `Papers.lipics_icalp_2019_64.claim13_iii_disproof` proves unconditionally under standard Lean axioms that for every constant $C > 0$, there exist $\varepsilon \in (0, 1/3]$ and $N \in \mathbb{N}$ such that for all $n \ge N$,
  $$C \cdot n \cdot \sqrt{\ln(1/\varepsilon)} < \mathrm{R}_\varepsilon(f_0 \circ g_0^n).$$
