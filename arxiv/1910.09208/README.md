# Lean 4 Formalization of *An efficient container lemma* (`arXiv:1910.09208v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package contains a complete Lean 4 formalization of József Balogh and Wojciech Samotij,
*"An efficient container lemma"*, `arXiv:1910.09208v2` (*Discrete Analysis* 2020:17), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_1910_09208`.

## Source & Attribution

- **Title**: *An efficient container lemma*
- **Author(s)**: József Balogh, Wojciech Samotij
- **Copyright**: Copyright © 2019 József Balogh, Wojciech Samotij (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1910.09208 (`arXiv:1910.09208v2`); Discrete Analysis 2020:17 (DOI: 10.19086/da.17354)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record boundary-case statement discrepancies identified while formalizing
József Balogh and Wojciech Samotij, *An efficient container lemma*, `arXiv:1910.09208v2`
(`balogh2020.tex`, *Discrete Analysis* 2020:17).
In both main Ramsey-theoretic applications (Section 1.3 and Section 8), the first upper bound in
terms of the $k$-colour Ramsey number $R(n; k)$ holds for all positive integers $k \ge 1$, whereas
the secondary closed-form bound obtained by substituting $R(n; k) \le k^{kn}$ requires $k \ge 2$
because $\log 1 = 0$.

---

### 1. Boundary Case $k = 1$ in Theorem 1.4 and Remark on $R(n; k)$

- **Compiled source location (`arXiv:1910.09208v2`)**:
  `balogh2020.tex`, Section 1.3, line 199 and lines 207–213 (Theorem 1.4),
  and Section 8.1, line 1928.
- **Source statement**:
  Line 199 recalls $R(n; k) \le (kn)! / (n!)^k \le k^{kn}$ for positive integers $n$ and $k$, and
  Theorem 1.4 (lines 207–213) states that there exists a constant $C$ such
  that for all positive integers $n$ and $k$,
  $$F(n; k) \le \big(C k n R(n; k)\big)^{21 n^2} \le \exp\left(C k n^3 \log k\right).$$
  (In the proof in Section 8.1, line 1928, the authors restrict attention to $k \ge 2$ and
  $n \ge 3$.)
- **Discrepancy at $k = 1$**:
  When $k = 1$ and $n \ge 2$, $R(n; 1) = n > 1 = (1 \cdot n)! / (n!)^1 = 1^{1 \cdot n}$.
  Likewise, at $k = 1$ we have $\log k = \log 1 = 0$, so $\exp(C k n^3 \log k) = \exp(0) = 1$ for
  every real constant $C$, whereas at $n = 2, k = 1$ any graph $G$ on fewer than $2$ vertices is
  edgeless and cannot contain a copy of $K_2$, giving $F(2; 1) = 2 > 1$.
- **Compiling counterexamples and sharp formalized statements**:
  - Counterexamples (`Papers/arxiv_1910_09208/FolkmanBounds.lean`,
    `namespace Papers.arxiv_1910_09208`):
    - `ramseyNumber_pow_counterexample_k_eq_one`: disproves
      `∀ ⦃n k : ℕ⦄, 1 ≤ n → 1 ≤ k → ramseyNumber n k ≤ k ^ (k * n)` at `n = 2, k = 1`.
    - `folkmanNumber_two_one`: proves `folkmanNumber 2 1 = 2`.
    - `thm_folkman_counterexample_k_eq_one`: disproves
      `∃ C : ℝ, ∀ ⦃n k : ℕ⦄, 1 ≤ n → 1 ≤ k → (folkmanNumber n k : ℝ) ≤ Real.exp (C * k * n ^ 3 * Real.log k)`.
  - Clarified statements (`Papers/arxiv_1910_09208/RamseySupersat.lean` and
    `Papers/arxiv_1910_09208/FolkmanBounds.lean`):
    - `ramseyNumber_le_pow` proves `ramseyNumber n k ≤ k ^ (k * n)` for `1 ≤ n` and `2 ≤ k`
      (with `ramseyNumber_one_right` recording `ramseyNumber n 1 = n`).
    - `thm_folkman_ramsey` and `thm_folkman` prove the first inequality
      $F(n; k) \le (C k n R(n; k))^{21 n^2}$ for all $n \ge 1$ and $k \ge 1$, together with the
      exponential bound $(C k n R(n; k))^{21 n^2} \le \exp(C k n^3 \log k)$ for all $n \ge 1$ and
      $k \ge 2$ using a single positive constant $C$.

---

### 2. Boundary Case $k = 1$ in Theorem 1.5

- **Compiled source location (`arXiv:1910.09208v2`)**:
  `balogh2020.tex`, Section 1.3, lines 221–227 (Theorem 1.5),
  and Section 8.2, line 2051.
- **Source statement**:
  Theorem 1.5 (lines 221–227) states that there exists a constant $C$
  such that for every positive integer $k$ and every $n$-vertex graph $H$,
  $$R_{\mathrm{ind}}(H; k) \le \big(C n^2 k R(n; k)\big)^{7n} \le \exp\left(C k n^2 \log k\right).$$
  (In the proof in Section 8.2, line 2051, the authors restrict attention to $k \ge 2$ and
  $n \ge 3$.)
- **Discrepancy at $k = 1$**:
  At $k = 1$, $\log 1 = 0$ yields $\exp(C k n^2 \log k) = \exp(0) = 1$ for every real constant $C$,
  whereas for any $2$-vertex graph $H$ (for example $H = K_2$, i.e. `⊤ : SimpleGraph (Fin 2)`), an
  induced embedding $H \hookrightarrow G$ requires $|V(G)| \ge 2$, so
  $R_{\mathrm{ind}}(K_2; 1) = 2 > 1$.
- **Compiling counterexample and sharp formalized statements**:
  - Counterexample (`Papers/arxiv_1910_09208/InducedRamseyBounds.lean`,
    `namespace Papers.arxiv_1910_09208`):
    - `inducedRamseyNumber_top_two_one`: proves
      `inducedRamseyNumber (⊤ : SimpleGraph (Fin 2)) 1 = 2`.
    - `thm_induced_ramsey_counterexample_k_eq_one`: disproves
      `∃ C : ℝ, ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (n : ℕ) (H : SimpleGraph (Fin n)), (inducedRamseyNumber H k : ℝ) ≤ Real.exp (C * k * n ^ 2 * Real.log k)`.
  - Clarified statements (`Papers/arxiv_1910_09208/InducedRamseyBounds.lean`):
    - `thm_induced_ramsey_ramsey` and `thm_induced_ramsey` prove the first inequality
      $R_{\mathrm{ind}}(H; k) \le (C n^2 k R(n; k))^{7n}$ for all $k \ge 1$ and every finite
      $n$-vertex simple graph $H$ (with explicit constant $C = 10$ in `thm_induced_ramsey_ramsey`),
      together with the exponential bound
      $(C n^2 k R(n; k))^{7n} \le \exp(C k n^2 \log k)$ for all $k \ge 2$ and all $n \in \mathbb{N}$
      using a single positive constant $C$.

## Mathematical Scope & Verification

Every definition, fact, observation, claim, lemma, proposition, and theorem in the compiled source
`balogh2020.tex` (`arXiv:1910.09208v2`, *Discrete Analysis* 2020:17) is
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
unproved axioms or omitted sections:

1. **Efficient Hypergraph Container Theorems (Sections 1, 2, 3, 4)**:
   - Degree measures on finite $r$-uniform multi-hypergraphs (`UniformMultiHypergraph`), norms,
     subhypergraph monotonicity, vertex-hitting lower bounds, and link convex-combination
     identities (`fact_codegree_measure_norm_bounds`, `fact_codegree_measure_subhypergraph`,
     `lemma_degree_measure`, `fact_codegree_measure_neighbourhood_measure`,
     `fact_codegree_measure_norm_square`, `fact_codegree_measure_neighbourhood_measure_alpha`).
   - High-degree and minimum-degree pruning (`lemma_delta_del`, `fact_min_avg_degree`), the
     high-dimensional convex-geometric step (`lemma_geometry`, `prop_geometry_hypergraph`), the
     single-round query algorithm (`obs_algorithm_basic_properties`,
     `obs_algorithm_consistency`, `lemma_S_greedy_property`, `lemma_few_edges_left`,
     `lemma_many_edges_left`, `lemma_main_estimate`, `lemma_analysis`), and the key single-round
     container lemma (`lemma_key`).
   - The main technical container theorem (`thm_main`, Theorem 2.1), simplified basic container
     theorem (`thm_main_simple`, Theorem 1.1), robust degree-one pruning
     (`lemma_Delta_1_supersaturation`, Lemma 2.2), and iterative packaged container theorem
     (`thm_main_packaged`, Theorem 1.6), together with specializations to canonical simple uniform
     hypergraphs (`TauCeti.UniformHypergraph`).
2. **Probabilistic Inequalities (Section 5)**:
   - Multiplicative Chernoff tail bounds for binomial distributions (`lemma_binomial_tails`,
     Lemma 5.1) and Janson's lower-tail inequality for upward-closed set families under independent
     Bernoulli product measures (`thm_janson`, Theorem 5.2).
3. **Typical Structure of $K_{r+1}$-Free Graphs (Sections 1.1 & 6)**:
   - Supersaturated Erdős–Simonovits stability for $K_{r+1}$ (`lemma_supersaturated_stability_cliques`,
     Lemma 6.3), efficient containers for $K_{r+1}$-free graphs (`prop_containers_clique_free`,
     Proposition 6.1, proved on the slightly broader range $2 \le r \le \log n / (120 \log \log n)$
     covering `121`), approximate $r$-partiteness (`thm_almost_all_almost_partite`, Theorem 6.2,
     for $(8 \log n)^{-15} n^2$-far graphs under $2 \le r \le \log n / (121 \log \log n)$),
     balanced and unbalanced $r$-partitions and enumeration of $r$-colorable graphs
     (`fact_unbalanced_partition`, `lemma_number_graphs_close_to_unbalanced`,
     `lemma_number_r_col`, `sum_inter_balanced_le`), monochromatic star and matching upper bounds
     (`lemma_Kr_free_large_degree`, `lemma_Kr_free_matching`), and the main asymptotic theorem
     showing almost all $K_{r+1}$-free subgraphs of $K_n$ are $r$-partite for
     $2 \le r(n) \le \log n / (121 \log \log n)$ (`claim_FtPart_upper`, `thm_clique_free_quantitative`,
     `thm_clique_free`, Theorem 1.2).
4. **Planar $\varepsilon$-Net Lower Bounds for Lines (Sections 1.2 & 7)**:
   - Range spaces of straight lines (`AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))` of direction
     dimension $1$, verified to have VC dimension at most $2$), prime-slope grid line families,
     supersaturation (`lemma_eps_nets_supersaturation`, Lemma 7.3), container bounds
     (`lemma_containers_for_eps_nets`, Lemma 7.2; `claim_eps_net_containers`, Claim 7.1), and
     existence of finite planar point sets whose smallest $\varepsilon$-net for straight lines has
     size at least $\frac{1}{80\varepsilon}\sqrt{\frac{\log(1/\varepsilon)}{\log\log(1/\varepsilon)}}$
     (`thm_eps_nets`, Theorem 1.3).
5. **Upper Bounds on Folkman and Induced Ramsey Numbers (Sections 1.3 & 8)**:
   - Supersaturated multicolor Ramsey theorem (`lemma_supersaturation_ramsey`, Lemma 8.1),
     container families for non-Ramsey and non-induced-Ramsey edge colourings
     (`lemma_containers_for_folkman`, Lemma 8.2; `lemma_containers_for_induced_ramsey`, Lemma 8.3,
     proved with the exact base constant $10$ for all $n \ge 3$ and $k \ge 2$), and upper bounds on
     $k$-colour Folkman numbers $F(n; k)$ (`thm_folkman`, `thm_folkman_ramsey`, Theorem 1.4) and
     $k$-colour induced Ramsey numbers $R_{\mathrm{ind}}(H; k)$ (`thm_induced_ramsey`,
     `thm_induced_ramsey_ramsey`, Theorem 1.5). See `## Formalization Notes` for the boundary case
     $k = 1$ in the secondary $\exp(\cdots \log k)$ inequalities of Theorems 1.4 and 1.5.

## Section-to-Module Mapping

| Source Section(s) | Lean Module (`Papers/arxiv_1910_09208/`) | Principal Formalized Results |
|:--- |:--- |:--- |
| Sec. 1, 2.2, 3, 4.4 | `DegreeMeasure.lean` | `UniformMultiHypergraph`, `degMeasure`, `fact_codegree_measure_norm_bounds`, `fact_codegree_measure_subhypergraph`, `lemma_degree_measure`, `fact_codegree_measure_neighbourhood_measure`, `fact_codegree_measure_norm_square`, `fact_codegree_measure_neighbourhood_measure_alpha` |
| Sec. 4.4, 4.7 | `GeometricLemma.lean` | `lemma_delta_del`, `fact_min_avg_degree`, `lemma_geometry`, `prop_geometry_hypergraph` |
| Sec. 4.2, 4.5, 4.6, 4.8 | `OneRoundAlgorithm.lean` | `alphaStar`, `obs_algorithm_basic_properties`, `obs_algorithm_consistency`, `lemma_S_greedy_property`, `lemma_few_edges_left`, `lemma_many_edges_left` |
| Sec. 4.2, 4.8, 4.9 | `KeyLemma.lean` | `lemma_main_estimate`, `lemma_analysis`, `lemma_key` |
| Sec. 1, 2.3, 2.4, 4.3 | `MainContainer.lean` | `fact_alpha_induction`, `claim_container_propties`, `claim_f_star_decomposes`, `thm_main`, `thm_main_simple`, `thm_main_uniformHypergraph`, `thm_main_simple_uniformHypergraph` |
| Sec. 1.4, 2.4 | `PackagedContainer.lean` | `lemma_Delta_1_supersaturation`, `thm_main_packaged`, `thm_main_packaged_uniformHypergraph` |
| Sec. 5 | `ProbIneq.lean` | `lemma_binomial_tails`, `thm_janson` |
| Sec. 6.3 | `SupersaturatedStability.lean` | `IsCloseToPartite`, `IsFarFromPartite`, `minMonoEdges`, `lemma_supersaturated_stability_cliques` |
| Sec. 6.4 | `Partitions.lean` | `IsRPartition`, `IsBalancedPartition`, `IsUnbalancedPartition`, `completePartiteGraph`, `fact_unbalanced_partition`, `lemma_number_graphs_close_to_unbalanced` |
| Sec. 6.4 | `ColorableCount.lean` | `sum_inter_balanced_le`, `lemma_number_r_col` |
| Sec. 6.5 | `MonochromaticStar.lean` | `starGraphOn`, `krFreeStarGraphs`, `lemma_Kr_free_large_degree` |
| Sec. 6.6, 6.7 | `MonochromaticMatching.lean` | `lemma_Kr_free_matching`, `exists_maxDegree_ge_or_matching_ge` |
| Sec. 6.1, 6.2, 6.3 | `CliqueFreeContainers.lean` | `cliqueHypergraph`, `prop_containers_clique_free`, `thm_almost_all_almost_partite` |
| Sec. 1.1, 6.7 | `CliqueFreeStructure.lean` | `cliqueFreeGraphs`, `claim_FtPart_upper`, `thm_clique_free_quantitative`, `thm_clique_free` |
| Sec. 1.2, 7.1, 7.2 | `EpsNetsGrid.lean` | `IsEpsNet`, `IsPlaneLine`, `lineRangeSpace`, `vcDim_lineRangeFinset_le_two`, `epsNetHypergraph`, `lemma_eps_nets_supersaturation` |
| Sec. 1.2, 7.2 | `EpsNets.lean` | `lemma_containers_for_eps_nets`, `claim_eps_net_containers`, `thm_eps_nets` |
| Sec. 1.3, 8 | `RamseySupersat.lean` | `ramseyNumber`, `IsFolkmanGraph`, `folkmanNumber`, `IsInducedRamsey`, `inducedRamseyNumber`, `lemma_supersaturation_ramsey` |
| Sec. 1.3, 8.1 | `FolkmanBounds.lean` | `folkmanHypergraph`, `lemma_containers_for_folkman`, `exists_isFolkmanGraph_folkmanNumber`, `thm_folkman_ramsey`, `thm_folkman`, `thm_folkman_counterexample_k_eq_one` |
| Sec. 1.3, 8.2 | `InducedRamseyBounds.lean` | `inducedRamseyHypergraph`, `lemma_containers_for_induced_ramsey`, `exists_isInducedRamsey_inducedRamseyNumber`, `thm_induced_ramsey_ramsey`, `thm_induced_ramsey`, `thm_induced_ramsey_counterexample_k_eq_one` |
