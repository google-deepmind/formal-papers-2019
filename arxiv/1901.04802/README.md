# Star-Critical Ramsey Numbers for Cycles Versus the Complete Graph on 5 Vertices

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Chula J. Jayawardene's paper *"Star-critical Ramsey numbers for cycles versus the complete graph on 5 vertices"* (`arXiv:1901.04802v2`). Every declaration in `Papers.arxiv_1901_04802` is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Star-critical Ramsey numbers for cycles versus the complete graph on 5 vertices*
- **Author(s)**: Chula J. Jayawardene
- **Copyright**: Copyright © 2019 Chula J. Jayawardene (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1901.04802 (`arXiv:1901.04802v2`, version `arXiv:1901.04802v2`); arXiv math.CO (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For simple graphs $G$ and $H$, the two-color Ramsey number $r(G, H)$ (`SimpleGraph.edgeRamseyNumber₂`) is the least $N$ such that every 2-edge-coloring of $K_N$ contains a red copy of $G$ or a blue copy of $H$, and the Hook–Isaak star-critical Ramsey number $r_*(G, H)$ (`SimpleGraph.starCriticalRamseyNumber₂`) is the least $k$ such that $K_{r(G, H) - 1} \sqcup K_{1, k} \to (G, H)$.

The formalization establishes all results of `arXiv:1901.04802v2` under standard Lean axioms, including the cited cycle-complete Ramsey prerequisites ($r(C_4, K_3) = 7$, $r(C_4, K_4) = 10$, $r(C_4, K_5) = 14$, $r(C_n, K_3) = 2n - 1$ for $n \ge 5$, $r(C_n, K_4) = 3n - 2$ for $n \ge 4$, and $r(C_n, K_5) = 4n - 3$ for $n \ge 5$):

- **Theorem 1** (`Papers.arxiv_1901_04802.theorem1`): For every $n \ge 4$,
  $$r_*(C_n, K_5) = \begin{cases} 13 & \text{if } n = 4, \\ 3n - 1 & \text{if } n \ge 5. \end{cases}$$
- **Lemma 9** (`Papers.arxiv_1901_04802.lemma9`, `lemma9a`–`lemma9e`): Exact isomorphism classification of all $r(C_n, K_5)$-critical graphs (`IsCycleK5Critical G n`) for every $n \ge 4$:
  - $n = 4$: unique critical graph $R_{13}$ (`R13`);
  - $n = 5$: 30 pairwise non-isomorphic critical graphs $R_{16, 1}, \dots, R_{16, 30}$ (`R4n4 5 k`, `k : Fin 30`);
  - $n = 6$: 19 pairwise non-isomorphic critical graphs $R_{20, 1}, \dots, R_{20, 19}$ (`R4n4 6 k`, `k.val < 19`);
  - $n = 7$: 18 pairwise non-isomorphic critical graphs $R_{24, 1}, \dots, R_{24, 18}$ (`R4n4 7 k`, `k.val < 18`);
  - $n \ge 8$: 17 pairwise non-isomorphic critical graphs $R_{4n-4, 1}, \dots, R_{4n-4, 17}$ (`R4n4 n k`, `k.val < 17`).

## Correspondence Between Source Claims and Lean Declarations

| Source Item (`arXiv:1901.04802v2`) | Lean Declaration(s) in `Papers.arxiv_1901_04802` | Module |
| :--- | :--- | :--- |
| Lemma 1 | `lemma1`, `minDegree_ge_sub_edgeRamseyNumber₂` | `Lemma5.lean` |
| Lemma 2 | `lemma2`, `R11_cycleGraph_five_free`, `R11_indepSetFree_four` | `C5Classification.lean`, `C5Ramsey.lean` |
| Lemma 3 | `lemma3`, `R12_cycleGraph_five_free`, `R12_indepSetFree_four` | `C5Classification.lean`, `C5Ramsey.lean` |
| Lemma 4 | `lemma4`, `R15_cycleGraph_six_free`, `R15_indepSetFree_four` | `C6Classification.lean` |
| Lemma 5(a)–(c) | `lemma5a`, `lemma5b`, `lemma5c` | `Lemma5.lean` |
| Lemma 5(d) (, discrepancy & repairs) | `lemma5d_hypotheses_nonvacuous`, `lemma5d_disproof`, `lemma5d_repaired`, `lemma5d_repaired_tight` | `Lemma5.lean`, `CycleIndep4.lean` |
| Remark 1 (Section 3, TeX:165) | `remark1_single`, `remark1_adj_pair` | `Lemma5.lean` |
| Lemma 6 | `lemma6`, `edgeRamseyNumber₂_cycleGraph_five_top_five` | `C5Critical.lean` |
| Remark 2 (Section 3, TeX:212) | `remark2_single`, `remark2_adj_pair` | `Lemma5.lean` |
| Lemma 7 | `lemma7`, `edgeRamseyNumber₂_cycleGraph_six_top_five` | `Lemma7.lean` |
| Lemma 8 | `lemma8`, `edgeRamseyNumber₂_cycleGraph_top_five` | `Lemma8.lean` |
| Theorem 1 | `theorem1`, `starCriticalRamseyNumber₂_cycleGraph_four_top_five`, `starCriticalRamseyNumber₂_cycleGraph_top_five_of_five_le` | `Theorem1.lean` |
| Lemma 9(a)–(e) | `lemma9`, `lemma9a`, `lemma9b`, `lemma9c`, `lemma9d`, `lemma9e`, `R4n4_not_iso_of_ne` | `Lemma9a.lean`, `Lemma9.lean`, `R4n4Cycles.lean` |

## Module Structure

- `Papers/arxiv_1901_04802.lean`: Root umbrella module re-exporting all submodules.
- `Papers/arxiv_1901_04802/Defs.lean`: Concrete graph builders (`mkEdgeListGraph`, `mkFourBlockGraph`), critical graph families (`R13`, `R13Star`, `R11`, `R12`, `R15`, `R4n4`), TikZ figure graphs, `ContainsDisjointCliques`, and `IsCycleK5Critical`.
- `Papers/arxiv_1901_04802/Lemma5.lean`: Lemma 1, Remarks 1–2, Lemma 5(a)–(c), counterexample and repaired inequalities for Lemma 5(d), and $r(C_n, K_3) = 2n - 1$ ($n \ge 5$).
- `Papers/arxiv_1901_04802/C4Ramsey.lean`: $r(C_4, K_3) = 7$, $r(C_4, K_4) = 10$, $r(C_4, K_5) = 14$, structural $R_{13}$ characterization helper, and $r_*(C_4, K_5) \ge 13$.
- `Papers/arxiv_1901_04802/C5Ramsey.lean`: $(C_5, I_4)$-free decompositions, $r(C_5, K_4) = 13$, and Figure 1 TikZ discrepancy witnesses.
- `Papers/arxiv_1901_04802/C5Classification.lean`: Proofs of Lemma 2 ($R_{11, 1..19}$) and Lemma 3 ($R_{12, 1..6}$).
- `Papers/arxiv_1901_04802/C5Critical.lean`: Proof of Lemma 6 ($4K_4$ containment on 16 vertices) and $r(C_5, K_5) = 17$.
- `Papers/arxiv_1901_04802/C6Classification.lean`: $r(C_n, K_4) = 3n - 2$ ($n \ge 4$) and proof of Lemma 4 ($R_{15, 1..5}$).
- `Papers/arxiv_1901_04802/R4n4Cycles.lean`: Contracted-cycle characterization of $C_n$-freeness for `mkFourBlockGraph`, pairwise non-isomorphism of `R4n4 n k` ($n \ge 5$), and Figure 16 TikZ panel isomorphisms.
- `Papers/arxiv_1901_04802/CycleIndep4Certs.lean`: Standalone `Init`-only finite neighborhood certificate verification engine (`CertWitness`, `verify_k5`–`verify_k8`) imported privately by `CycleIndep4.lean`.
- `Papers/arxiv_1901_04802/CycleIndep4.lean`: Sharp $m = 5$, $n \ge 8$ repair of Lemma 5(d) and 4-independent-set cycle-neighborhood classification for $C_5$ and $C_6$.
- `Papers/arxiv_1901_04802/Lemma7.lean`: Proof of Lemma 7 ($4K_5$ containment on 20 vertices) and $r(C_6, K_5) = 21$.
- `Papers/arxiv_1901_04802/Lemma8.lean`: Proof of Lemma 8 ($4K_{n-1}$ containment on $4(n - 1)$ vertices for $n \ge 7$) and $r(C_n, K_5) = 4n - 3$ ($n \ge 5$).
- `Papers/arxiv_1901_04802/Theorem1.lean`: Proof of Theorem 1 ($r_*(C_4, K_5) = 13$ and $r_*(C_n, K_5) = 3n - 1$ for $n \ge 5$).
- `Papers/arxiv_1901_04802/Lemma9a.lean`: Proof of Lemma 9(a) establishing uniqueness of the $r(C_4, K_5)$-critical graph $R_{13}$.
- `Papers/arxiv_1901_04802/Lemma9.lean`: Proof of Lemma 9(b)–(e) and unified Lemma 9 classifying all $r(C_n, K_5)$-critical graphs for $n \ge 4$.

## Formalization Notes

Local discrepancies in Lemma 5(d) (`New_Star_critical_Ramsey_numbers_cycles_vs_K5_new.tex:151`, where $m \le \frac{n + 3}{2}$ admits a 10-vertex counterexample at $(n, m) = (7, 5)$) and in the TikZ drawings of Figures 1 and 16 are documented with counterexamples, non-vacuity witnesses, and repairs in [Formalization Notes](#formalization-notes). None of these affect the validity of Lemma 8, Theorem 1, or Lemma 9.

**Paper**: Chula J. Jayawardene, *"Star-critical Ramsey numbers for cycles versus the complete graph on 5 vertices"*, `arXiv:1901.04802v2` (`math.CO`, 2019).

All counterexamples, non-vacuity witnesses, repairs, and downstream theorems cited below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Lemma 5(d) Boundary Condition (`New_Star_critical_Ramsey_numbers_cycles_vs_K5_new.tex:151`, `arXiv:1901.04802v2`)

### Statement in Source

In Lemma 5 (, `New_Star_critical_Ramsey_numbers_cycles_vs_K5_new.tex:134–152`), for a graph $G$ containing an $(n - 1)$-cycle $C = (u_1, \dots, u_{n-1}, u_1)$ but no $n$-cycle and with $Y = V(G) \setminus V(C)$, part **(d)** states:

> If $G$ has independence number $m - 1$, where $m \le \frac{n + 3}{2}$, and $I \subseteq Y$ is an independent set of $m - 1$ vertices, then no member of $I$ is adjacent to $m - 2$ or more vertices on the cycle.

In the cited paper of Bollobás, Jayawardene, Yang, Huang, Rousseau, and Zhang (*Australas. J. Combin.* **22** (2000), 63–71), the corresponding statement uses the stricter inequality $m \le \frac{n + 2}{2}$ rather than $m \le \frac{n + 3}{2}$.

### Counterexample at $(n, m) = (7, 5)$

At $(n, m) = (7, 5)$, the stated hypothesis $5 \le \frac{7 + 3}{2} = 5$ holds. Consider the non-bipartite 10-vertex graph `Papers.arxiv_1901_04802.lemma5dCounterexample` on `Fin 10`:
- Vertices $\{0, 1, 2, 3, 4, 5\}$ carry the 6-cycle $(0, 1, 2, 3, 4, 5, 0)$ together with the chord triangle $\{(1, 3), (3, 5), (1, 5)\}$.
- Outside the 6-cycle, $I = \{6, 7, 8, 9\}$ forms a 4-element independent set (`Papers.arxiv_1901_04802.lemma5d_hypotheses_nonvacuous`): vertex `6` is adjacent to $\{1, 3, 5\}$ on the cycle (forming a $K_4$ on $\{1, 3, 5, 6\}$), while `7`, `8`, and `9` are pendant vertices attached by the single edges $(7, 0)$, $(8, 2)$, and $(9, 4)$, respectively.

No cycle can pass through the degree-1 pendant vertices $\{7, 8, 9\}$, and on the remaining 7 vertices $\{0, 1, 2, 3, 4, 5, 6\}$ the 4-element set $\{0, 2, 4, 6\}$ is independent, so any 7-cycle would require $2 \cdot 4 = 8$ edges incident to $\{0, 2, 4, 6\}$ among only 7 cycle edges; hence the graph is $C_7$-free (`Papers.arxiv_1901_04802.lemma5dCounterexample_cycleGraph_seven_free`). Moreover, the four cliques $\{1, 3, 5, 6\}$, $\{0, 7\}$, $\{2, 8\}$, and $\{4, 9\}$ partition `Fin 10`, capping every independent set at size $4$, so its independence number is $4 = m - 1$ (`Papers.arxiv_1901_04802.lemma5dCounterexample_indepNum`), yet vertex `6` in $I$ is adjacent to $3 = m - 2$ vertices ($\{1, 3, 5\}$) on the 6-cycle:
- Joint hypothesis non-vacuity: `Papers.arxiv_1901_04802.lemma5d_hypotheses_nonvacuous`
- Refutation of Lemma 5(d) as written: `Papers.arxiv_1901_04802.lemma5d_disproof`

### Repaired Statements and Downstream Results

1. **Universal upper bound (`< m - 1`)**: For all $n \ge 4$ and every $m$, in any $(C_n, I_m)$-free graph $G$ with an $(n - 1)$-cycle $C$, every vertex $x \notin V(C)$ has strictly fewer than $m - 1$ neighbors on $C$ (`Papers.arxiv_1901_04802.lemma5d_repaired` in `Papers/arxiv_1901_04802/Lemma5.lean`).
2. **Sharp $m = 5$ bound for $n \ge 8$ (`\le 2`)**: Restoring the Bollobás et al. (2000) hypothesis $m \le \frac{n + 2}{2}$ at $m = 5$ yields $n \ge 8$, under which every vertex of a 4-element independent set outside $C_{n-1}$ in a $(C_n, I_5)$-free graph has at most $2 = m - 3$ neighbors on $C_{n-1}$ (`Papers.arxiv_1901_04802.lemma5d_repaired_tight` in `Papers/arxiv_1901_04802/CycleIndep4.lean`).
3. **Downstream Lemma 8 at $n = 7$**: Although `lemma5dCounterexample` has 10 vertices, Lemma 8 (`New_Star_critical_Ramsey_numbers_cycles_vs_K5_new.tex:271`) concerns 24-vertex $(C_7, I_5)$-free graphs, which have minimum degree $\delta(G) \ge 24 - r(C_7, K_4) = 24 - 19 = 5$ by Lemma 1. Using $\delta(G) \ge 5$, a vertex in $I$ with 3 neighbors $\{u_0, u_2, u_4\}$ on $C_6$ must have a neighbor outside $C_6 \cup I$, forcing a 7-cycle or a 5-element independent set (`Papers.arxiv_1901_04802.lemma8` in `Papers/arxiv_1901_04802/Lemma8.lean`). All main results (Lemma 8, Theorem 1, and Lemma 9) therefore hold as stated.

---

### 2. TikZ Diagram Discrepancies in Figures 1 and 16 (`arXiv:1901.04802v2`)

- **Figure 1, panels $P_{11,15}$ and $P_{11,16}$** (`graphl23.tex:22–167`, with $P_{11,15}$ at lines `22–28, 31–33, 62–67, 82, 90–91, 131–138, 159–160, 167` and $P_{11,16}$ at lines `34–39, 48, 52, 68–70, 83–84, 92–95, 139–145, 155, 161, 165`; included at `New_Star_critical_Ramsey_numbers_cycles_vs_K5_new.tex:98`): In the TikZ illustration accompanying Lemma 2, panel $P_{11,15}$ (`Papers.arxiv_1901_04802.R11Fig15`) omits one edge of a $K_4$ block and consequently contains the 4-element independent set $\{0, 5, 7, 10\}$ (`Papers.arxiv_1901_04802.R11Fig15_not_indepSetFree_four`), while panel $P_{11,16}$ (`Papers.arxiv_1901_04802.R11Fig16`) draws only 10 vertices rather than 11 (`Papers.arxiv_1901_04802.R11Fig16_order_ne_eleven`, `Papers.arxiv_1901_04802.R11Fig16_not_iso_fin_eleven`). All 19 isomorphism classes of 11-vertex $(C_5, I_4)$-free graphs from Jayawardene and Rousseau (2000) are formalized in `Papers.arxiv_1901_04802.R11` and verified in `Papers.arxiv_1901_04802.lemma2`.
- **Figure 16, panels $R_{4n-4,25}$ and $R_{4n-4,29}$** (`graph88.tex:11–81`, specifically lines `11, 16–23, 58–81`, and `graph89.tex:11–102`, specifically lines `11, 19–25, 29, 79–102`; included at `New_Star_critical_Ramsey_numbers_cycles_vs_K5_new.tex:561–562`): The two TikZ panels labeled $R_{4n-4,25}$ (`Papers.arxiv_1901_04802.R4n4Fig16_25`) and $R_{4n-4,29}$ (`Papers.arxiv_1901_04802.R4n4Fig16_29`) are isomorphic for all $n \ge 4$ (`Papers.arxiv_1901_04802.R4n4Fig16_25_iso_R4n4_24`, `Papers.arxiv_1901_04802.R4n4Fig16_29_iso_R4n4_24`, `Papers.arxiv_1901_04802.R4n4Fig16_25_iso_R4n4Fig16_29`), leaving the 30th isomorphism class for $n = 5$ undrawn in Figure 16. The missing 30th class is supplied at `Papers.arxiv_1901_04802.R4n4 n 28`, and all 30 pairwise non-isomorphic critical graphs for $n = 5$ are proved to exhaust the $r(C_5, K_5)$-critical graphs in `Papers.arxiv_1901_04802.lemma9b` and `Papers.arxiv_1901_04802.R4n4_not_iso_of_ne`.
