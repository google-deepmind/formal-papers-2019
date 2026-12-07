# On Star-critical $(K_{1,n}, K_{1,m}+e)$ Ramsey numbers

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **C. J. Jayawardene, J. N. Senadheera, K. A. S. N. Fernando, and W. C. W. Navaratna**, *On Star-critical $(K_{1,n},K_{1,m}+e)$ Ramsey numbers* (`arXiv:1905.11380v3`).

## Formalization Notes

**Paper**: C. J. Jayawardene, J. N. Senadheera, K. A. S. N. Fernando, and W. C. W. Navaratna, *On Star-critical $(K_{1,n},K_{1,m}+e)$ Ramsey numbers*, `arXiv:1905.11380v3` (`math.CO`, 25 May 2019), compiled from `Star_critical_Ramsey_numbers_related_to_stars_vs__K__1,n_+e_.tex`.

Both main theorems of `arXiv:1905.11380v3` — **Lemma 1** (`lines 72–85`) giving $r(K_{1,n}, K_{1,m}+e)$ for all $n, m \ge 3$ and **Lemma 2** (`lines 159–172`) giving $r_*(K_{1,n}, K_{1,m}+e)$ for all $n, m \ge 3$ — are mathematically sound as stated and formalized verbatim. Below we record four localized prose and summary discrepancies in the surrounding text of `arXiv:1905.11380v3`, together with compiling Lean 4 counterexamples on canonical `SimpleGraph` carriers (satisfying $n, m \ge 3$) and the corresponding amended statements.

---

### 1. Section 4 (`line 230` of `arXiv:1905.11380v3`): Summary Expression $n + m + 1$ vs. $n + m - 1$ for Even $n, m$ with $n \le m - 2$

- **Source location**: `Star_critical_Ramsey_numbers_related_to_stars_vs__K__1,n_+e_.tex`, Section 4 (*Results and discussion*), `line 230` (`arXiv:1905.11380v3`):
  > *"When $n \leq m-2$, $r(K_{1,n},K_{1,m}+e)$ is $n+m+1$ or $n+m$ depending on whether $n$ and $m$ are both even or at least one of them is odd, respectively."*
- **Explanation**: In Lemma 1 (`line 78`) and its Case 1 proof (`lines 91–107`), the Ramsey number when $n$ and $m$ are both even and $n \le m - 2$ is shown to be $n + m - 1$, not $n + m + 1$.
- **Lean counterexample (`n = 4, m = 6`, satisfying $n, m \ge 3$, both even, and $n \le m - 2$)**:
  - `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_four_starPlusEdge_six` (`Papers/arxiv_1905_11380/RamseyNumbers.lean`): proves $r(K_{1,4}, K_{1,6}+e) = 9 \ne 4 + 6 + 1$.
  - `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_ne_add_add_one_of_even_of_le` (`Papers/arxiv_1905_11380/RamseyNumbers.lean`): proves $r(K_{1,n}, K_{1,m}+e) \ne n + m + 1$ for all even $n, m \ge 3$ with $n \le m - 2$.
- **Formalized statement**:
  - `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_of_even_of_le` (`Papers/arxiv_1905_11380/RamseyNumbers.lean`): proves $r(K_{1,n}, K_{1,m}+e) = n + m - 1$ for all even $n, m \ge 3$ with $n \le m - 2$.

---

### 2. Section 4 (`line 234` of `arXiv:1905.11380v3`): Parameter Regime Attaining the Hook–Isaak Lower Bound $1$

- **Source location**: `Star_critical_Ramsey_numbers_related_to_stars_vs__K__1,n_+e_.tex`, Section 4 (*Results and discussion*), `lines 231–234` (`arXiv:1905.11380v3`):
  > *"Star-critical Ramsey number $r_*(G,H)$ for any two simple graphs $G$ and $H$, satisfies $1 \leq r_*(G,H) \leq r(G,H)-1$. It is interesting to note that when $G=K_{1,n}$ and $H=K_{1,m}+e$, the Star-critical Ramsey number $r_*(G,H)$ achieves the upper bound when $n$ and $m$ are even and $n \leq m-2$ and the lower bound when $n > m-2$."*
- **Explanation**: Relative to the Hook–Isaak bounds $1 \le r_*(G, H) \le r(G, H) - 1$ recalled in `line 231`, the upper bound $r(G, H) - 1$ is indeed achieved when $n$ and $m$ are both even and $n \le m - 2$. However, when $n > m - 2$ and $n, m \ge 3$, Lemma 2 (`line 169`) gives $r_*(K_{1,n}, K_{1,m}+e) = n + 1 \ge 4 > 1$ (strictly between $1$ and $r(K_{1,n}, K_{1,m}+e) - 1 = 2n$); the lower bound $1$ is instead achieved in the regime where $(n \text{ or } m \text{ is odd})$ and $n \le m - 2$ (`line 167`).
- **Lean counterexample (`n = 3, m = 3`, satisfying $n, m \ge 3$ and $n = 3 > 1 = m - 2$)**:
  - `Papers.arxiv_1905_11380.starCriticalRamseyNumber₂_starGraph_three_starPlusEdge_three` (`Papers/arxiv_1905_11380/StarCriticalNumbers.lean`): proves $r_*(K_{1,3}, K_{1,3}+e) = 4 \ne 1$.
  - `Papers.arxiv_1905_11380.starCriticalRamseyNumber₂_starGraph_starPlusEdge_ne_one_of_gt` (`Papers/arxiv_1905_11380/StarCriticalNumbers.lean`): proves $r_*(K_{1,n}, K_{1,m}+e) \ne 1$ for all $n, m \ge 3$ with $n > m - 2$.
- **Amended statements**:
  - `Papers.arxiv_1905_11380.starCriticalRamseyNumber₂_starGraph_starPlusEdge_eq_one_iff` (`Papers/arxiv_1905_11380/StarCriticalNumbers.lean`): for all $n, m \ge 3$, $r_*(K_{1,n}, K_{1,m}+e) = 1 \iff (\mathrm{Odd}\;n \lor \mathrm{Odd}\;m) \land n \le m - 2$.
  - `Papers.arxiv_1905_11380.starCriticalRamseyNumber₂_starGraph_starPlusEdge_eq_sub_one_iff` and `Papers.arxiv_1905_11380.one_lt_and_lt_sub_one_starCriticalRamseyNumber₂_of_gt` (`Papers/arxiv_1905_11380/StarCriticalNumbers.lean`): characterize upper-bound attainment and strict interior placement when $n > m - 2$.

---

### 3. Abstract (`line 44` of `arXiv:1905.11380v3`): Minimum vs. Largest Attachment Degree $k$ and Piecewise Summary Equation

- **Source location**: `Star_critical_Ramsey_numbers_related_to_stars_vs__K__1,n_+e_.tex`, Abstract, `line 44` (`arXiv:1905.11380v3`):
  > *"A closely related concept of Ramsey numbers is the Star-critical Ramsey number $r_*(G, H)$ defined as the largest value of $k$ such that $K_{r(G,H)-1} \sqcup K_{1,k} \rightarrow (G, H)$ ... Henceforth, we show that $r_*(K_{1,n}, K_{1,m}+e)=n+m-1$ is defined by a piecewise function related to the three disjoint cases..."*
- **Explanation**: Following Hook and Isaak (2011) and all three cases of Lemma 2 (`lines 193, 203, 210, 216`, where non-arrowing of $K_{r-1} \sqcup K_{1,k-1}$ gives $r_* \ge k$ and arrowing of $K_{r-1} \sqcup K_{1,k}$ gives $r_* \le k$), $r_*(G, H)$ is the **smallest** (minimum) $k$ such that $K_{r(G,H)-1} \sqcup K_{1,k} \to (G, H)$; because arrowing is upward-closed in $k$ and $K_{r-1} \sqcup K_{1,r-1} \cong K_r \to (G, H)$, $k = r(G, H) - 1$ (and every larger $k \in \mathbb{N}$) always arrows $(G, H)$. Likewise, in the concluding sentence of the abstract, `$= n + m - 1$` is an editing vestige: by Lemma 2, $r_*(K_{1,n}, K_{1,m}+e) < n + m - 1$ for every $n, m \ge 3$.
- **Lean counterexamples (`n, m ≥ 3`)**:
  - `Papers.arxiv_1905_11380.isEdgeRamsey₂_starCriticalHost_six_six_starGraph_three_starPlusEdge_three` (`Papers/arxiv_1905_11380/StarCriticalNumbers.lean`): at $n = 3, m = 3$ ($r(K_{1,3}, K_{1,3}+e) = 7$), $K_6 \sqcup K_{1,6}$ arrows $(K_{1,3}, K_{1,3}+e)$ at $k = 6$, whereas $r_*(K_{1,3}, K_{1,3}+e) = 4 < 6$.
  - `Papers.arxiv_1905_11380.starCriticalRamseyNumber₂_starGraph_starPlusEdge_lt_add_sub_one` and `Papers.arxiv_1905_11380.starCriticalRamseyNumber₂_starGraph_starPlusEdge_ne_add_sub_one` (`Papers/arxiv_1905_11380/StarCriticalNumbers.lean`): prove $r_*(K_{1,n}, K_{1,m}+e) < n + m - 1$ (and hence $\ne n + m - 1$) for all $n, m \ge 3$.
- **Amended statements**:
  - `SimpleGraph.starCriticalRamseyNumber₂` (`PaperLib/Combinatorics/Ramsey/StarCritical.lean`) and `Papers.arxiv_1905_11380.starCriticalRamseyNumber₂_starGraph_starPlusEdge` (`Papers/arxiv_1905_11380/StarCriticalNumbers.lean`).

---

### 4. Section 3, Proof of Lemma 2, Case 2 (`line 203` of `arXiv:1905.11380v3`): Blue Neighborhood $\Gamma_B(v_0)$ vs. $\Gamma_B(y)$

- **Source location**: `Star_critical_Ramsey_numbers_related_to_stars_vs__K__1,n_+e_.tex`, Section 3, Proof of Lemma 2, Case 2, `line 203` (`arXiv:1905.11380v3`):
  > *"Choose the point outside of $K_{n+m-1}$ ... Furthermore, if this vertex $v_0$ is adjacent to some vertex in blue, then since $n\leq m-2$, $\Gamma_B(v_0)$ will contain a red complete graph of order at least $n+1$, a contradiction."*
- **Explanation**: In the host graph $K_{n+m-1} \sqcup K_{1,1}$, the external vertex $v_0$ outside $K_{n+m-1}$ has total degree $1$, so $|\Gamma_B(v_0)| \le 1$ under every two-coloring and $\Gamma_B(v_0)$ cannot contain a clique of order $n + 1 \ge 4$. Rather, if $v_0$ is joined in blue to its unique neighbor $y \in V(K_{n+m-1})$ (which already has blue degree $m - 1$ inside $K_{n+m-1}$), then $y$ acquires blue degree $m$ in $K_{n+m-1} \sqcup K_{1,1}$, forcing the $m - 1 \ge n + 1$ core blue neighbors inside $\Gamma_B(y) \cap V(K_{n+m-1})$ to form a red clique (and hence a red $K_{1,n}$).
- **Lean counterexample (`n, m ≥ 3` with $n \le m - 2$, e.g. $n = 3, m = 5$ on $K_7 \sqcup K_{1,1}$)**:
  - `Papers.arxiv_1905_11380.degree_labelGraph_starCriticalHost_one_none_le_one` and `Papers.arxiv_1905_11380.not_exists_subset_neighborSet_none_isNClique_of_le` (`Papers/arxiv_1905_11380/StarCriticalNumbers.lean`): prove that for every `Fin 2`-edge-labeling of `starCriticalHost (n + m - 1) 1` with $n \ge 1$, the blue neighborhood of the external apex `none` has cardinality at most $1$ and contains no red $(n + 1)$-clique.
- **Amended proof and theorem**:
  - `Papers.arxiv_1905_11380.isEdgeRamsey₂_starCriticalHost_one_of_le` (`Papers/arxiv_1905_11380/HostArrows.lean`): proves $K_{n+m-1} \sqcup K_{1,1} \to (K_{1,n}, K_{1,m}+e)$ for all $n, m \ge 3$ with $n \le m - 2$ by applying the `starPlusEdge` avoidance-to-clique lemma to the core blue neighbors of `some i₀`.

## Source & Attribution

- **Title**: *On Star-critical $(K_{1,n},K_{1,m}+e)$ Ramsey numbers*
- **Authors**: C. J. Jayawardene (Department of Mathematics, University of Colombo, Sri Lanka), J. N. Senadheera, K. A. S. N. Fernando, and W. C. W. Navaratna (Department of Mathematics, The Open University of Sri Lanka, Sri Lanka)
- **Copyright**: Copyright © 2019 C. J. Jayawardene, J. N. Senadheera, K. A. S. N. Fernando, and W. C. W. Navaratna (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/1905.11380 — formalized version: `arXiv:1905.11380v3` (`math.CO`, 25 May 2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed "as-is" and without warranties or representations of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv_1905_11380/*.lean`) and companion documentation (`Papers/arxiv_1905_11380/README.md`) constitute an AI-generated formalization adapted from `arXiv:1905.11380v3`, translating and formalizing its mathematical definitions, explicit graph colorings, statements, and proofs in Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, explicit extremal graph constructions, lemmas, figures, and boundary-attainment results of `arXiv:1905.11380v3` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no imported custom axioms, no open-conjecture hypotheses, and no omitted sections.

On canonical `Mathlib` simple graphs (`SimpleGraph`), the two main exact evaluations established for all integers $n, m \ge 3$ are:

1. **Two-color $(K_{1,n}, K_{1,m}+e)$ Ramsey numbers** (`Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge`, corresponding to Lemma 1):
   $$r(K_{1,n}, K_{1,m}+e) = \begin{cases} n + m - 1 & \text{if } n \text{ and } m \text{ are both even and } n \le m - 2, \\ n + m & \text{if } (n \text{ or } m \text{ is odd}) \text{ and } n \le m - 2, \\ 2n + 1 & \text{if } n > m - 2. \end{cases}$$

2. **Two-color star-critical $(K_{1,n}, K_{1,m}+e)$ Ramsey numbers** (`Papers.arxiv_1905_11380.starCriticalRamseyNumber₂_starGraph_starPlusEdge`, corresponding to Lemma 2):
   $$r_*(K_{1,n}, K_{1,m}+e) = \begin{cases} n + m - 2 & \text{if } n \text{ and } m \text{ are both even and } n \le m - 2, \\ 1 & \text{if } (n \text{ or } m \text{ is odd}) \text{ and } n \le m - 2, \\ n + 1 & \text{if } n > m - 2. \end{cases}$$

## Mathematical Carriers

- **Stars and edge-augmented stars**: $K_{1,n}$ is Mathlib's `SimpleGraph.starGraph (0 : Fin (n + 1))`; $K_{1,m} + e$ is `SimpleGraph.starPlusEdge m` on `Fin (m + 1)` (proved unique up to graph isomorphism for any leaf edge via `SimpleGraph.starPlusEdgeIsoStarSupEdge`).
- **Two-color arrowing and Ramsey numbers**: $G \to (H_0, H_1)$ is `SimpleGraph.IsEdgeRamsey₂ G H₀ H₁` (quantifying over all symmetric two-colorings `G.EdgeLabeling (Fin 2)` and subgraph embeddings `⊑`), and $r(H_0, H_1)$ is `SimpleGraph.edgeRamseyNumber₂ H₀ H₁`.
- **Star-attached complete hosts and star-critical Ramsey numbers**: $K_N \sqcup K_{1,k}$ (joining an external apex vertex `none` to $k$ core vertices of $K_N$ on `Option (Fin N)`) is `SimpleGraph.starCriticalHost N k`, and $r_*(H_0, H_1) = \min \{k \in \mathbb{N} \mid K_{r(H_0, H_1) - 1} \sqcup K_{1,k} \to (H_0, H_1)\}$ is `SimpleGraph.starCriticalRamseyNumber₂ H₀ H₁`.
- **Extremal critical colorings**: standard cyclic jump circulants (`Papers.arxiv_1905_11380.standardCirculant`), circulants augmented with $d$ antipodal diagonals (`Papers.arxiv_1905_11380.diagCirculant` and `Papers.arxiv_1905_11380.diagStarCriticalEdgeLabeling`), and disjoint unions of two $n$-cliques with complete-bipartite complements (`Papers.arxiv_1905_11380.twoCliqueGraph` and `Papers.arxiv_1905_11380.twoCliqueStarCriticalEdgeLabeling`).

## Section-to-Module Mapping

| Source section (`arXiv:1905.11380v3`) | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| Abstract & Section 1 (`lines 44, 51`): $G \to (H_0, H_1)$, $r(H_0, H_1)$, $K_N \sqcup K_{1,k}$, $r_*(H_0, H_1)$, and $K_{1,m}+e$ | `PaperLib/Combinatorics/Ramsey/StarCritical.lean` | `SimpleGraph.starCriticalHost`, `SimpleGraph.starCriticalRamseyNumber₂`, `SimpleGraph.starCriticalRamseyNumber₂_eq_iff`, `SimpleGraph.starPlusEdge`, `SimpleGraph.starPlusEdge_isContained_iff` |
| Section 2 (`line 58`): monochromatic neighborhood degree identity $n - 1 = d_R(v) + d_B(v)$ | `Papers/arxiv_1905_11380/Circulant.lean` | `Papers.arxiv_1905_11380.degree_add_degree_compl_fin`, `Papers.arxiv_1905_11380.degree_labelGraph_zero_add_one_fin`, `Papers.arxiv_1905_11380.topEdgeLabelingOfGraph` |
| Section 3 (`line 68`): standard regular circulant, antipodal-diagonal circulant, and $2K_n$ constructions | `Papers/arxiv_1905_11380/Circulant.lean` | `Papers.arxiv_1905_11380.standardCirculant`, `Papers.arxiv_1905_11380.standardCirculantIsoCirculantGraph`, `Papers.arxiv_1905_11380.diagCirculant`, `Papers.arxiv_1905_11380.degree_diagCirculant`, `Papers.arxiv_1905_11380.twoCliqueGraph`, `Papers.arxiv_1905_11380.complTwoCliqueGraphIsoCompleteBipartite` |
| Section 3, Lemma 1 (`lines 72–157`) & Figures 1–3 (`lines 103, 138, 151`): exact values of $r(K_{1,n}, K_{1,m}+e)$ for $n, m \ge 3$ | `Papers/arxiv_1905_11380/RamseyNumbers.lean` | `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_of_even_of_le`, `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_of_odd_or_odd_of_le`, `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge_of_gt`, `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_starPlusEdge`, `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_eight_starPlusEdge_ten`, `Papers.arxiv_1905_11380.edgeRamseyNumber₂_starGraph_six_starPlusEdge_seven` |
| Section 3, Lemma 2 (`lines 159–225`) & Figures 4–5 (`lines 189, 223`): host-graph arrowing/non-arrowing and exact values of $r_*(K_{1,n}, K_{1,m}+e)$ for $n, m \ge 3$ | `Papers/arxiv_1905_11380/HostArrows.lean`, `Papers/arxiv_1905_11380/StarCriticalNumbers.lean` | `Papers.arxiv_1905_11380.not_isEdgeRamsey₂_starCriticalHost_even_of_le`, `Papers.arxiv_1905_11380.isEdgeRamsey₂_starCriticalHost_one_of_le`, `Papers.arxiv_1905_11380.not_isEdgeRamsey₂_starCriticalHost_two_mul`, `Papers.arxiv_1905_11380.isEdgeRamsey₂_starCriticalHost_two_mul_succ_of_gt`, `Papers.arxiv_1905_11380.starCriticalRamseyNumber₂_starGraph_starPlusEdge`, `Papers.arxiv_1905_11380.starCriticalRamseyNumber₂_starGraph_eight_starPlusEdge_fourteen`, `Papers.arxiv_1905_11380.starCriticalRamseyNumber₂_starGraph_six_starPlusEdge_of_le_seven` |
| Section 4 (`lines 228–235`): Hook–Isaak bounds $1 \le r_*(G, H) \le r(G, H) - 1$ and boundary-attainment regimes | `PaperLib/Combinatorics/Ramsey/StarCritical.lean`, `Papers/arxiv_1905_11380/StarCriticalNumbers.lean` | `SimpleGraph.hook_isaak_starCriticalRamseyNumber₂_bounds`, `Papers.arxiv_1905_11380.starCriticalRamseyNumber₂_starGraph_starPlusEdge_bounds`, `Papers.arxiv_1905_11380.starCriticalRamseyNumber₂_starGraph_starPlusEdge_eq_sub_one_iff`, `Papers.arxiv_1905_11380.starCriticalRamseyNumber₂_starGraph_starPlusEdge_eq_one_iff`, `Papers.arxiv_1905_11380.one_lt_and_lt_sub_one_starCriticalRamseyNumber₂_of_gt` |

## Statement & Proof Notes

Four minor statement and proof-prose discrepancies in the compiled text of `arXiv:1905.11380v3` (in the abstract, the Case 2 proof of Lemma 2, and the concluding summary of Section 4) are documented with concrete counterexamples and amended statements in `## Formalization Notes`. Both main results of the paper — Lemma 1 and Lemma 2 — hold exactly as stated for all $n, m \ge 3$.

## Verification

```bash
lake build --no-ansi -q Papers_arxiv_1905_11380
lake exe runLinter --no-build Papers.arxiv_1905_11380.Circulant
lake exe runLinter --no-build Papers.arxiv_1905_11380.HostArrows
lake exe runLinter --no-build Papers.arxiv_1905_11380.RamseyNumbers
lake exe runLinter --no-build Papers.arxiv_1905_11380.StarCriticalNumbers
lake exe axioms --module Papers.arxiv_1905_11380.StarCriticalNumbers
```
