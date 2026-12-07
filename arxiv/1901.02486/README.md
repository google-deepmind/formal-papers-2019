# Agglomeration in a Preferential Attachment Random Graph with Edge-Steps (`arXiv:1901.02486v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Caio Alves, Rodrigo Ribeiro, and Rémy Sanchis, *Agglomeration in a preferential attachment random graph with edge-steps* (`arXiv:1901.02486v1`, `clus_arxiv.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Agglomeration in a preferential attachment random graph with edge-steps*
- **Author(s)**: Caio Alves, Rodrigo Ribeiro, Rémy Sanchis
- **Copyright**: Copyright © 2019 Caio Alves, Rodrigo Ribeiro, Rémy Sanchis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1901.02486 (`arXiv:1901.02486v1`); arXiv math.PR (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Parameter regime**: Each theorem is proved on its sharp maximal domain inside the standing parameter range `0 ≤ p ≤ 1` (`clus_arxiv.tex:170`):
  - **Full `[0, 1]` range (`0 ≤ p ≤ 1`)**: `cor_lowerdeg`, `thm_upper_degree`, `constCp_pos`, `uppbounddeg_union_bound`, and `prop_expected_triangles`.
  - **Positive `p` (`0 < p ≤ 1`)**: `lemma_neigh`, `thm_cherries_concentration`, `ars17_clique_lower_bound`, and `thm_clique_number` (with `0 < ε` for `lemma_neigh` and `thm_cherries_concentration`, strictly generalizing `0 < ε < 1`; all four fail at `p = 0`, with the three paper theorems refuted by `not_lemma_neigh_at_zero`, `not_thm_cherries_at_zero`, and `not_thm_clique_at_zero`, whose violated lower-bound inequality at `p = 0` is the `ars17_clique_lower_bound` bound).
  - **Open interior (`0 < p < 1`)**: `thm_global_clustering` is proved for all `0 < p < 1` and `0 < ε` (strictly generalizing `0 < ε < 1` in Theorem 1), and fails at both endpoints `p = 0` and `p = 1` (`not_thm_clustering_at_zero`, `not_thm_clustering_at_one`). At `p = 0`, the graph remains a single-vertex bouquet with `𝒞(G_t) = 0` almost surely for all `t ≥ 1`, so `τ(G_t)` is undefined (`boundary_p_zero_degenerate`, and `not_thm_clustering_at_zero` refutes the positive-denominator event `0 < numCherries (paGraph 0 t ω)`). At `p = 1`, the graph is a tree on `t` vertices plus one self-loop (`𝒯(G_t) = 0` for `t ≥ 1`, `𝒞(G_t) = 0` with `τ(G_t)` undefined for `t ∈ {1, 2}`, and `1 ≤ 𝒞(G_t)` with `τ(G_t) = 0` for `t ≥ 3`; `boundary_p_one_no_triangles`, [Formalization Notes](#formalization-notes)).
- **External citations**: The cited polynomial degree lower bound (`[ARS17]` Theorem 2, used in Corollary 2.1) and high-probability clique lower bound (`[ARS17]` Theorem 1, used in Section 5) are both proved directly in Lean (`cor_lowerdeg` in `LowerDegree.lean` and `ars17_clique_lower_bound` in `CliqueLower.lean`) under standard Lean axioms.

## Statement Correspondence

| Source (`clus_arxiv.tex`) | Lean Declaration | Module |
| :--- | :--- | :--- |
| Section 1.1 (Eq. (1.1), lines 159–172) | `PAOmega`, `paMeasure`, `paFiltration`, `paGraph` | `Papers/arxiv-1901.02486/Defs.lean` |
| Section 1.2 & Section 5 (Theorem 1, lines 185–193) | `thm_global_clustering`, `globalClustering`, `gamma` | `Papers/arxiv-1901.02486/MainResults.lean` |
| Section 1.3 & Section 5 (Theorem 2, lines 197–201) | `thm_clique_number`, `omega` | `Papers/arxiv-1901.02486/MainResults.lean` |
| Section 2.1 (Corollary 2.1, lines 226–230) | `cor_lowerdeg` | `Papers/arxiv-1901.02486/LowerDegree.lean` |
| Section 2.1 (Lemma 1, lines 232–236) | `lemma_neigh`, `numNeighbors` | `Papers/arxiv-1901.02486/LowerDegree.lean` |
| Section 2.2 (Eqs. (2.4)–(2.5), lines 257–264) | `phi`, `cp`, `phi_bounds` | `Papers/arxiv-1901.02486/Defs.lean`, `Process.lean` |
| Section 2.2 (Theorem 3, Eq. (2.6), lines 281–286) | `thm_upper_degree` | `Papers/arxiv-1901.02486/UpperDegree.lean` |
| Section 3 (Theorem 4, lines 361–366) | `thm_cherries_concentration`, `numCherries` | `Papers/arxiv-1901.02486/Cherries.lean` |
| Section 3 (Definition 1, lines 373–376) | `constCp`, `uppbounddeg_union_bound` | `Papers/arxiv-1901.02486/UpperDegree.lean` |
| Section 4 (Proposition 4.2, Eq. (4.3), lines 400–410) | `prop_expected_triangles`, `numTriangles`, `alpha` | `Papers/arxiv-1901.02486/Triangles.lean` |
| Section 5 (lines 789–805) & boundary cases (`p ∈ {0, 1}`) | `thm_global_clustering`, `thm_clique_number`, `intended_domain_nonvacuous`, `boundary_p_zero_degenerate`, `boundary_p_one_no_triangles`, `not_thm_clustering_at_zero`, `not_thm_clustering_at_one`, `not_thm_clique_at_zero`, `not_lemma_neigh_at_zero`, `not_thm_cherries_at_zero` | `Papers/arxiv-1901.02486/MainResults.lean` |

## Module Structure

- `Papers/arxiv-1901.02486.lean`: Root export module re-exporting all submodules.
- `Papers/arxiv-1901.02486/Defs.lean`: Exponents `cp`, `alpha`, `gamma`, normalizing product `phi`, multigraph observables (`underlyingSimpleGraph`, `numNeighbors`, `numTriangles`, `numCherries`, `omega`, `globalClustering`), and the canonical product probability space `(PAOmega, paMeasure, paFiltration)` realizing `(paGraph p t)_{t ≥ 1}` and `(auxUnif s)_{s ≥ 0}`.
- `Papers/arxiv-1901.02486/Process.lean`: Deterministic vertex-set, edge-set, degree-sum, and monotonicity invariants of `(paGraph p t)_{t ≥ 1}`, plus polynomial bounds on `phi`.
- `Papers/arxiv-1901.02486/Transition.lean`: Exact preferential-attachment selection probabilities for `pickByDegree`, adaptedness of `paState`, independence of future step coordinates, and one-step conditional expectation identities.
- `Papers/arxiv-1901.02486/LowerDegree.lean`: Polynomial lower bounds on maximum degree (`cor_lowerdeg`) and distinct neighbor count (`lemma_neigh`).
- `Papers/arxiv-1901.02486/ArrivalTime.lean`: Exponential concentration and inverse `(p / 2)`-moment bounds for vertex arrival times `arrivalTime`.
- `Papers/arxiv-1901.02486/UpperDegree.lean`: Freedman-martingale exponential tail bound on normalized degrees (`thm_upper_degree`), threshold constant `constCp`, and all-vertex union bound (`uppbounddeg_union_bound`).
- `Papers/arxiv-1901.02486/Cherries.lean`: Concentration inequalities for the number of paths of length two (`thm_cherries_concentration`).
- `Papers/arxiv-1901.02486/TriangleSums.lean`, `TrianglePeeling.lean`, `TriangleDomination.lean`, `TriangleMoments.lean`, `TriangleArrivals.lean`, `TriangleBounds.lean`, `Triangles.lean`: Coupling with negatively correlated dominating variables, three-step conditional-expectation peeling, arrival-time moment bounds, and the expected triangle upper bound (`prop_expected_triangles`).
- `Papers/arxiv-1901.02486/CliqueLower.lean`: Block supermartingale and edge-step pairing proof of the high-probability clique lower bound (`ars17_clique_lower_bound`).
- `Papers/arxiv-1901.02486/MainResults.lean`: Proofs of `thm_global_clustering` and `thm_clique_number`, together with `intended_domain_nonvacuous`, the `p ∈ {0, 1}` boundary theorems, and endpoint refutations.

## Formalization Notes

Comparison between the compiled LaTeX source (`clus_arxiv.tex`, `arXiv:1901.02486v1`) and the Lean 4 formalization in `Papers/arxiv-1901.02486/`.

### 1. Boundary Behavior on `p ∈ {0, 1}` vs. Standing `p ∈ [0, 1]`

- **Source location**: `clus_arxiv.tex`, Section 1.1 (line 170: *"Given a parameter $p \in [0,1]$"*), Theorem 1 (lines 185–193), Theorem 2 (lines 197–201), Lemma 1 (lines 232–236), and Theorem 4 (lines 361–366).
- **Discrepancy**: The model is introduced for $p \in [0, 1]$ starting from the initial multigraph $G_1$ consisting of a single vertex and one self-loop (`clus_arxiv.tex:172`), and Theorems 1, 2, 4 and Lemma 1 are stated without excluding the degenerate endpoints where they fail:
  - At $p = 0$ (pure edge-steps), every step adds a loop on vertex $1$, so $V(G_t) = \{1\}$ almost surely for all $t \ge 1$. Consequently, $\omega(G_t) = 1$, $\Gamma_t(1) = 0$, $\mathcal{T}(G_t) = 0$, and $\mathcal{C}(G_t) = 0$ almost surely (`boundary_p_zero_degenerate`). Because $\mathcal{C}(G_t) = 0$, the global clustering ratio $\tau(G_t) = 3\mathcal{T}(G_t)/\mathcal{C}(G_t)$ (Eq. (1.2), `clus_arxiv.tex:175`) is undefined for all $t \ge 1$ (even restricted to the positive-denominator event $0 < \mathcal{C}(G_t)$, the probability is $0$). This refutes Theorem 1 (`not_thm_clustering_at_zero`), Theorem 2 (`not_thm_clique_at_zero`), Lemma 1 (`not_lemma_neigh_at_zero`), and Theorem 4 (`not_thm_cherries_at_zero`), while Corollary 2.1 (`cor_lowerdeg`), Theorem 3 (`thm_upper_degree`), and Proposition 4.2 (`prop_expected_triangles`) remain valid at $p = 0$ ($d_t(1) = 2t$ and $\mathcal{T}(G_t) = 0$ a.s.).
  - At $p = 1$ (pure vertex-steps), every step attaches a new leaf vertex to an existing vertex, so $G_t$ is a tree on $\{1,\dots,t\}$ plus the initial self-loop on vertex $1$ (`boundary_p_one_no_triangles`). Consequently, $\mathcal{T}(G_t) = 0$ for all $t \ge 1$. For $t \in \{1, 2\}$, $\mathcal{C}(G_t) = 0$ and $\tau(G_t)$ is undefined; for all $t \ge 3$, $\mathcal{C}(G_t) \ge 1$ and $\tau(G_t) = 0$ almost surely, refuting Theorem 1 (`not_thm_clustering_at_one`). By contrast, Corollary 2.1, Lemma 1, Theorem 3, Theorem 4, `[ARS17]` Theorem 1, Proposition 4.2, and Theorem 2 all remain true at $p = 1$ (for Theorem 2, $\alpha(1) = 0$ gives $t^0 = 1 \le \omega(G_t) = 2 \le (\log t)^3$ a.s. for $t \ge 4$).
- **Formalization**: Both boundary regimes and all five endpoint refutations are formally proved in `Papers/arxiv-1901.02486/MainResults.lean` (`boundary_p_zero_degenerate`, `boundary_p_one_no_triangles`, `not_thm_clustering_at_zero` under the explicit positive-denominator guard `0 < numCherries (paGraph 0 t ω)`, `not_thm_clustering_at_one` for `t ≥ 3` where `1 ≤ numCherries (paGraph 1 t ω)`, `not_thm_clique_at_zero`, `not_lemma_neigh_at_zero`, `not_thm_cherries_at_zero`), and each positive theorem is proved on its maximal valid parameter domain: `0 ≤ p ≤ 1` for `cor_lowerdeg`, `thm_upper_degree`, `constCp_pos`, `uppbounddeg_union_bound`, and `prop_expected_triangles`; `0 < p ≤ 1` for `lemma_neigh`, `thm_cherries_concentration`, `ars17_clique_lower_bound`, and `thm_clique_number`; and `0 < p < 1` for `thm_global_clustering`.

### 2. Proof and Display-Equation Notes

- **Cherry upper bound at `p = 1` (`clus_arxiv.tex:384` vs. `Cherries.lean`)**: At $p = 1$, $c_1 = 1/2$, so the paper's union bound $\sum_{i=1}^t i^{-(2-p)} = \sum_{i=1}^t i^{-1} = \Theta(\log t)$ yields $O(t (\log t)^3)$ rather than $O(t (\log t)^2)$ in Eq. (3.3). Nevertheless Theorem 4 holds at $p = 1$: `thm_cherries_concentration` proves the $O(t (\log t)^2)$ upper tail at $p = 1$ via Freedman's inequality applied to the stopped normalized second-moment martingale $Q_s / s - 2 \sum_{k=2}^s k^{-1}$ where $Q_s = \sum_v d_s(v)^2$.
- **Index typo in Eq. (4.13) and Eq. (4.18) (`clus_arxiv.tex:562, 672`)**: Both displays write $(s_2 s_2 s_3)^p$ in the denominator where the product $p^{i,j}_{s_1} p^{j,k}_{s_2} p^{i,k}_{s_3}$ on line 556 gives $(s_1 s_2 s_3)^p$. The formalization uses the exact product `(s₁ * s₂ * s₃) ^ p` (`Papers/arxiv-1901.02486/TriangleBounds.lean`).
- **Strict vs. weak inequality in Theorem 3 (`clus_arxiv.tex:284` vs. `351, 355`)**: The theorem statement (Theorem 3, Eq. (2.6), line 284) writes `>` inside the supremum event while the concluding lines of its proof (Eqs. (2.18)–(2.19), lines 351 and 355) write `≥`. `thm_upper_degree` (`Papers/arxiv-1901.02486/UpperDegree.lean`) proves the strict inequality `>` matching the theorem statement.
- **Generalization of `ε` (`clus_arxiv.tex:185, 227, 233, 362`)**: Theorem 1 states $0 < \varepsilon < 1$, whereas `thm_global_clustering` (`Papers/arxiv-1901.02486/MainResults.lean`) proves the concentration bounds for all $0 < \varepsilon$ by choosing auxiliary internal parameters $\eta_1, \eta_2 \in (0, 1/2]$. Likewise `cor_lowerdeg`, `lemma_neigh`, and `thm_cherries_concentration` hold for all $0 < \varepsilon$.
