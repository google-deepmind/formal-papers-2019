# Edge Minimization in de Bruijn Graphs (`arXiv:1911.00044`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 (`v4.36.0`) formalization of Uwe Baier, Thomas Büchler,
Enno Ohlebusch, and Pascal Weber, *Edge minimization in de Bruijn graphs* (`arXiv:1911.00044`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`
and zero custom or megatheorem axioms.

All compiled definitions (Definitions 1–8), Problem 1, Lemmas 1–5, Theorems 1–3, Corollary 1,
Statements (1)–(2), Alternative Tunneling, Algorithms 1–3, and the Figures 1–3 running example
(`AGTGGTGG$`) are formalized and proved in `namespace Papers.arxiv_1911_00044`. Three minor
boundary refinements uncovered during formalization are documented in
[Formalization Notes](#formalization-notes), each accompanied by a compiling kernel-verified
counterexample and sharp repair.

## Source & Attribution

- **Title**: *Edge minimization in de Bruijn graphs*
- **Author(s)**: Uwe Baier, Thomas Büchler, Enno Ohlebusch, Pascal Weber
- **Copyright**: Copyright © 2019 Uwe Baier, Thomas Büchler, Enno Ohlebusch, Pascal Weber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1911.00044 (`arXiv:1911.00044v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization builds directly on:

- `Mathlib` (finite sets, multisets, lists, permutations, order theory, big operators);
- `Cslib.Algorithms.Lean.BurrowsWheeler` (`bwtMatrix`, `bwtLast`, `lfMap`, `length_bwtMatrix`,
  `length_bwtLast`, `getElem?_bwtLast`, `bwtMatrix_perm_rotations`, `bwtMatrix_pairwise_le`,
  `lfMap_bwtLast_lt`, `lfMap_bwtLast_injOn`);
- `CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic` (upstream BWT foundational lemmas).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_1911_00044.lean` | Root umbrella re-exporting all 14 paper modules |
| `Papers/arxiv_1911_00044/Defs.lean` | Standing null-terminated string predicate, Definitions 1–5, Problem 1, BWT intervals |
| `Papers/arxiv_1911_00044/RotationTrie.lean` | Rotation-trie BWT-interval geometry and Lemma 1 (`lem_edgeWL`) |
| `Papers/arxiv_1911_00044/Weights.lean` | Lemmas 2–5 (`lem_key`, `lem_sumOfWeights`, `lem_WLs`, `lem_oneChild`) and level lower bounds |
| `Papers/arxiv_1911_00044/Algorithm1Defs.lean` | Executable Algorithm 1 (`alg1Run`, `alg1Order`), loop invariant `Alg1Inv`, Phase 1/2 specs |
| `Papers/arxiv_1911_00044/Algorithm1.lean` | Theorem 1 (`thm_correctness`, `alg1Order_isOptimalOrder`) |
| `Papers/arxiv_1911_00044/Algorithm1Complexity.lean` | Theorem 2 (`thm_time_complexity_generated_card`, `thm_time_complexity_steps`) |
| `Papers/arxiv_1911_00044/FMIndex.lean` | FM-index primitives (`cArray`, `bwtRank`, `backwardSearch`, `getIntervals`, `lfPerm`), Statements (1)–(2) |
| `Papers/arxiv_1911_00044/Algorithm2Defs.lean` | Executable Algorithm 2 (`alg2Run`, `alg2RunFrom`, `alg2Order`, `alg2RetainBounds`) and step specs |
| `Papers/arxiv_1911_00044/Algorithm2.lean` | Algorithm 2 correctness, equivalence to Algorithm 1, boundary retention, `O(m*)` complexity |
| `Papers/arxiv_1911_00044/TunnelingDefs.lean` | Definitions 6–8 (`lfIter`, `PrefixInterval`, `tunnelBWT`), Alternative Tunneling, executable Algorithm 3 |
| `Papers/arxiv_1911_00044/TunnelingPaths.lean` | Fusible paths, endpoint vs. inclusion maximality (`endpointMaximal_iff_inclusionMaximal`), path disjointness |
| `Papers/arxiv_1911_00044/Tunneling.lean` | Theorem 3 (`thm_dbg_fps_bwt_pis`) and Corollary 1 (`cor_erdbgedgecnttbwtlength`) |
| `Papers/arxiv_1911_00044/Algorithm3.lean` | Algorithm 3 correctness (`alg3Phase1_spec`, `alg3BuildTunneledBWT_eq_tunnelBWT`), end-to-end Algorithm 2 + 3 |
| `Papers/arxiv_1911_00044/Examples.lean` | Running example `AGTGGTGG$` (Figures 1–3), joint non-vacuity witness, Formalization Notes counterexamples |

## Source-to-Lean Correspondence

All Lean declarations below live in `namespace Papers.arxiv_1911_00044`.

| Paper item (`main.tex` line) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Standing assumption: null-terminated `$`-string (`193-195`) | `IsNullTerminated` | Nonempty string whose last char `$` is strictly smaller than all earlier chars |
| Definition 1: de Bruijn graph `G_k(S)` (`211-230`, `def:debruijngraph`) | `DirectedMultigraph`, `deBruijnGraph`, `dbgEdges`, `cyclicKPlusOneMers` | Directed multigraph of cyclic `k`-mers and `(k+1)`-mer edges |
| Definition 2: rotation trie `RT(S)` (`232-254`, `def:sufftrie`) | `rtLevel`, `rtLevelsUpTo`, `rtNodes`, `rtParent`, `rtChildren`, `rtLb`, `rtRb`, `rtSize` | Defined via sorted rotations (`Cslib` `bwtMatrix`) |
| Definition 3: Weiner link (`256-275`, `def:wlinks`) | `weinerTarget`, `IsWeinerLink`, `weinerChars`, `HasUniqueWeinerLink` | Prepends `c ∈ Σ` (dropping last char at leaves) |
| Lemma 1 (`277-314`, `lem-edgeWL`) | `lem_edgeWL` | Exact edge-multiplicity ↔ Weiner-link correspondence |
| Definition 4: fusible edge & edge-reduced DBG (`316-331`, `def:edgereduceddbg`) | `DirectedMultigraph.IsFusibleEdge`, `DirectedMultigraph.edgeReducedEdges`, `edgeReducedDBG`, `reducedEdgeCount` | Multiplicity-1 collapse of fusible edges |
| Problem 1: edge minimization (`333-342`) | `IsOptimalOrder` | Global minimizer `k* ∈ {1, …, |S|}` of `reducedEdgeCount S k` |
| Lemma 2 (`480-503`, `lem-key`) | `lem_key`, `lem_key_exists` | Fusible incoming edge ↔ unique Weiner link with sibling-free target |
| Definition 5: node weights (`505-514`, `def:weights`) | `nodeWeight` | `1` on unique sibling-free Weiner link, else `rtSize S u` |
| Lemma 3 (`516-549`, `lem-sumOfWeights`) | `lem_sumOfWeights` | `reducedEdgeCount S k = ∑ u ∈ rtLevel S k, nodeWeight S u` |
| Lemma 4 (`551-565`, `lem-WLs`) | `lem_WLs` | Unique first node with unique Weiner link on every root-to-leaf path; descends monotonically |
| Lemma 5 (`567-592`, `lem-oneChild`) | `lem_oneChild` | Nodes with unique child carry unique Weiner links to their children |
| Algorithm 1 (`595-654`, `alg:edgemin-st`) | `alg1Init`, `alg1Iter`, `alg1Run`, `alg1Order` | Executable level-by-level rotation-trie traversal |
| Theorem 1 (`734-840`, `thm-correctness`) | `thm_correctness`, `alg1Order_isOptimalOrder` | Exact loop invariants (1)–(3) and global optimality of `alg1Order` |
| Theorem 2 (`842-928`, `thm-time complexity`) | `thm_time_complexity_generated_card`, `thm_time_complexity_steps` | `≤ 4 m*` generated nodes and `≤ 12 m*` trie steps (`O(m*)`) |
| FM-index primitives & Statements (1)–(2) (`960-1025`) | `cArray`, `bwtRank`, `backwardSearch`, `getIntervals`, `levelBoundBitvec`, `levelBoundBitvec_no_siblings_iff`, `levelBoundBitvec_rightmost_iff` | Sibling and rightmost-sibling tests via boundary bitvector `B` |
| Algorithm 2 (`1064-1171`, `alg:edgemin-fm`) | `alg2Run`, `alg2RunFrom`, `alg2Order`, `alg2RetainBounds`, `alg2Order_isOptimalOrder`, `alg2Order_eq_alg1Order`, `alg2RetainBounds_eq_of_lt`, `alg2RetainBounds_repaired_eq`, `alg2Run_complexity` | Exact equivalence to Algorithm 1, boundary retention (see Formalization Notes), and `O(m*)` FM-index calls |
| Definition 6: iterated LF mapping (`1187-1194`, `def:lfmapping`) | `lfPerm`, `lfIter` | `ℤ`-indexed powers of `Cslib` `lfMap` permutation |
| Definition 7: prefix intervals (`1196-1207`, `def:prefixintervals`) | `PrefixInterval`, `IsPrefixInterval`, `IsSelfDisjointPrefixInterval`, `AreDisjointPrefixIntervals` | Contiguous equal-BWT columns under `LF^x` (`-1 ≤ x < w`) |
| Definition 8: BWT tunneling (`1209-1239`, `def:tunneling`) | `TunneledBWT`, `tunnelBWT`, `length_tunnelBWT` | Auxiliary bitvectors `(d_out, d_in)` and exact tunneled length formula |
| Theorem 3 (`1241-1266`, `thm:dbg-fps-bwt-pis`) | `IsFusiblePath`, `IsEndpointMaximalFusiblePath`, `IsInclusionMaximalFusiblePath`, `endpointMaximal_iff_inclusionMaximal`, `maximalFusiblePaths`, `thm_dbg_fps_bwt_pis` | Bijection between maximal fusible paths and pairwise-disjoint self-disjoint prefix intervals (see Formalization Notes) |
| Corollary 1 (`1415-1435`, `cor:erdbgedgecnttbwtlength`) | `cor_erdbgedgecnttbwtlength` | Tunneled BWT length equals `reducedEdgeCount S k` unconditionally for all `1 ≤ k ≤ |S|` |
| Alternative Tunneling (`1445-1456`) | `altTunnelBWT`, `altTunnelBWT_eq_tunnelBWT` | Exact equivalence to Definition 8 for arbitrary positive-width prefix intervals |
| Algorithm 3 (`1476-1533`, `alg:tbwt_from_nodebounds`) | `alg3Phase1`, `alg3Compact`, `alg3BuildTunneledBWT`, `alg3BuildTunneledBWTWithTerm`, `alg3Phase1_spec`, `alg3BuildTunneledBWT_eq_tunnelBWT`, `alg3BuildTunneledBWT_length`, `alg3BuildTunneledBWTWithTerm_length`, `alg2_alg3_end_to_end` | Exact Phase 1 in-place soundness, equality to `tunnelBWT`, and end-to-end Algorithm 2 + 3 pipeline (see Formalization Notes) |
| Figures 1–3 running example (`AGTGGTGG$`) | `agtggtgg`, `agtggtgg_bwtLast`, `agtggtgg_reducedEdgeCount_one`, `agtggtgg_reducedEdgeCount_two`, `agtggtgg_reducedEdgeCount_three`, `agtggtgg_alg1Order`, `agtggtgg_alg2Order`, `agtggtgg_fusiblePath_mem`, `agtggtgg_fusiblePath_prefixInterval`, `agtggtgg_alg3_tunneledBWT`, `agtggtgg_main_theorems_witness` | Kernel-verified reproduction of `m_2 = 7`, `GT → TG → GG`, `⟨2, [3, 4]⟩`, and `(G$GTAGG, 1111101, 1111011)` |

## Formalization Notes

Three minor boundary discrepancies in `arXiv:1911.00044` were encountered and resolved with sharp
repairs and kernel-verified counterexamples under standard Lean axioms:

1. **Theorem 3 (`thm:dbg-fps-bwt-pis`, `main.tex:1241-1266`) in the full-cycle boundary case
   `|RT_k(S)| = |S|`.**
   When every `k`-mer occurs once (`|RT_k(S)| = |S|`, e.g. `S = ab$` at `k = 1`), `G_k(S)` is a
   single directed `|S|`-cycle in which every edge is fusible (of multiplicity `1`). Distinct
   inclusion-maximal (longest) simple fusible paths then overlap and their BWT prefix intervals are
   not disjoint, as witnessed by `Papers.arxiv_1911_00044.abDollar_thm3_cycle_counterexample`
   (`[[1], [2], [0]]` and `[[2], [0], [1]]` on `ab$`, both covering BWT row `0`). Defining maximal
   fusible paths via endpoint maximality (`IsEndpointMaximalFusiblePath`, i.e. no fusible incoming
   edge at the start and no fusible outgoing edge at the end) coincides identically with
   inclusion-maximal simple fusible paths whenever `|RT_k(S)| < |S|`
   (`Papers.arxiv_1911_00044.endpointMaximal_iff_inclusionMaximal`), leaves the full-cycle case
   empty (where all edges already have multiplicity `1` and tunneling removes `0` rows), and makes
   both Theorem 3 (`Papers.arxiv_1911_00044.thm_dbg_fps_bwt_pis`) and Corollary 1
   (`Papers.arxiv_1911_00044.cor_erdbgedgecnttbwtlength`) hold unconditionally for all
   `1 ≤ k ≤ |S|`. (In the surrounding proof text, `j_y - i_y` at `main.tex:1262` denotes the
   interval length `j_y - i_y + 1`, and `(w - 1)(j - i + 1)` at `main.tex:1429-1430` denotes the
   `(w - 1)(j - i)` removed rows; the theorem and corollary statements themselves are exact.)

2. **Algorithm 2 boundary retention (`alg:edgemin-fm`, `main.tex:1074, 1090, 1138-1141, 1166-1171`)
   when `m* = |S|`.**
   Line 1 of Algorithm 2 initializes `m* ← |S|`, and the section *"Retaining the node boundaries of
   solution"* clears the undo buffer `extBuf` only inside the strict branch `if m < m*`
   (`main.tex:1138`). When the global minimum reduced edge count equals `|S|` (for example on
   `S = aa$`), `m < m*` never triggers, so undoing `extBuf` restores the level-0 boundary bitvector
   `levelBoundBitvec S 0` (`Papers.arxiv_1911_00044.alg2RetainBounds_eq_zero_of_eq`) rather than
   `levelBoundBitvec S k*`, as disproved at position `1` by
   `Papers.arxiv_1911_00044.aaDollar_alg2_retainBounds_counterexample`. The unmodified algorithm
   retains exact `k*`-mer boundaries whenever `m* < |S|`
   (`Papers.arxiv_1911_00044.alg2RetainBounds_eq_of_lt`), and initializing `m* ← |S| + 1`
   (`alg2RunFrom S (S.length + 1)`) yields exact `k*`-mer boundaries for every null-terminated
   string of length `|S| ≥ 2` (`Papers.arxiv_1911_00044.alg2RetainBounds_repaired_eq`).

3. **Algorithm 3 1-based termination-bit index and trim (`alg:tbwt_from_nodebounds`,
   `main.tex:1510-1526`).**
   Phase 2 initializes 1-based counters `p ← 1, q ← 1` and post-increments `p` (resp. `q`) on each
   retained entry, so at loop exit `p = q = m_k + 1`. Consequently, `d_out[p + 1] ← 1`,
   `d_in[q + 1] ← 1`, and `trim L to size p` (`main.tex:1525-1526`) are off by `1` relative to the
   intended lengths `|L| = m_k` and `|d_out| = |d_in| = m_k + 1`. Using 0-based compaction
   (`alg3BuildTunneledBWT` and `alg3BuildTunneledBWTWithTerm`, setting the trailing termination bit
   at index `m_k`) achieves exact lengths `m_k` and `m_k + 1`
   (`Papers.arxiv_1911_00044.alg3BuildTunneledBWT_length`,
   `Papers.arxiv_1911_00044.alg3BuildTunneledBWTWithTerm_length`, and concrete witness
   `Papers.arxiv_1911_00044.agtggtgg_alg3_withTerm_lengths`). By contrast, Phase 1's in-place
   reuse of the boundary bitvector `B` as both `d_out` and `d_in` (`main.tex:1485-1508`) is verified
   sound without modification (`Papers.arxiv_1911_00044.alg3Phase1_spec`).
