# Total graph of a signed graph (`arXiv:1908.02001v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Total graph of a signed graph"* by Francesco Belardo, Zoran Stanić, and Thomas Zaslavsky (`arXiv:1908.02001v3`, updated 2021-06-18; initial submission `arXiv:1908.02001v1`, 2019-08-06). All declarations in `Papers/arxiv_1908_02001/` live in `namespace Papers.arxiv_1908_02001`, are re-exported by `Papers/arxiv_1908_02001.lean`, and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In Section 4.1, Corollary 4.2(i) (`main.tex:658–659, 666`), the printed spectral interval omits the factor of `2` multiplying $\lambda_n$ and $\lambda_1$ from Theorem 4.1(i). We formalize a counterexample on $-K_5$ (`r = 4`) in `Papers.arxiv_1908_02001.printed_cor42_combTotalSign_disproof` and `Papers.arxiv_1908_02001.not_printed_cor42_combTotalSign`, and prove the repaired interval (valid for all $r \ge 3$) in `Papers.arxiv_1908_02001.spectrum_combTotalSignOf_subset_Icc` and `Papers.arxiv_1908_02001.spectrum_combTotalSign_subset_Icc`; see `## Formalization Notes` for details.

## Formalization Notes

- **Title**: *Total graph of a signed graph*
- **Authors**: Francesco Belardo, Zoran Stanić, Thomas Zaslavsky
- **Source**: `arXiv:1908.02001v3` (updated 2021-06-18; `v1` submitted 2019-08-06; `https://arxiv.org/abs/1908.02001`, `main.tex`)

---

### 1. Corollary 4.2(i) — Missing Factor of `2` on `\lambda_n` and `\lambda_1` (`main.tex:658–659, 666`)

### Printed statement in `arXiv:1908.02001v3`

In Section 4.1 (`main.tex:655–660`), Corollary 4.2(i) states that for an $r$-regular signed graph $\Sigma$ on $n$ vertices with eigenvalues $\lambda_1 \ge \lambda_2 \ge \cdots \ge \lambda_n$, if $r \ge 4$, the spectrum of $\mathcal{T}_C(\Sigma)$ lies in the interval

$$\left[\frac{1}{2}\bigl(2 + \lambda_n - r - \sqrt{r^2 - 4\lambda_n + 4}\bigr),\; \frac{1}{2}\bigl(2 + \lambda_1 - r + \sqrt{r^2 - 4\lambda_1 + 4}\bigr)\right].$$

In the accompanying proof (`main.tex:666`), the branch functions are written as $f_1(\lambda) = \frac{1}{2}(2 + \lambda - r + \sqrt{r^2 - 4\lambda + 4})$ and $f_2(\lambda) = \frac{1}{2}(2 + \lambda - r - \sqrt{r^2 - 4\lambda + 4})$ (and the concluding expression $[\frac{1}{2}(r - 2 - f_2(\lambda_n)),\ \frac{1}{2}(r - 2 + f_1(\lambda_n))]$ mixes in the $r - 2$ prefix of part (ii)).

### Discrepancy and counterexample

By Theorem 4.1(i) (`main.tex:617–618`), the non-constant eigenvalue branches of $\mathcal{T}_C(\Sigma)$ are

$$\frac{1}{2}\bigl(2 + 2\lambda_i - r \pm \sqrt{r^2 - 4\lambda_i + 4}\bigr), \qquad 1 \le i \le n,$$

with $2\lambda_i$ rather than $\lambda_i$ outside the radical. Because the factor of $2$ was omitted in Corollary 4.2(i), the printed interval does not contain the spectrum of $\mathcal{T}_C(\Sigma)$ in general.

Take $\Sigma = -K_5$, the connected $4$-regular all-negative complete graph on $n = 5$ vertices ($r = 4 \ge 4$):

- The signed adjacency matrix $A_{-K_5} = I_5 - J_5$ has eigenvalues $\lambda_1 = \cdots = \lambda_4 = 1$ and $\lambda_5 = -4$.
- By Theorem 4.1(i), $\mathcal{T}_C(-K_5)$ has eigenvalues $2$ (with multiplicity $9$), $-2$ (with multiplicity $5$), and $-8$ (with multiplicity $1$).
- Evaluating the printed interval of Corollary 4.2(i) at $r = 4$, $\lambda_1 = 1$, and $\lambda_5 = -4$ gives $[-6,\, 3/2]$, which excludes both $-8 < -6$ and $2 > 3/2$.

### Lean verification and adjusted formulation

Both the counterexample and the repaired interval are formalized under standard Lean axioms in `Papers/arxiv_1908_02001/RegularSpectra.lean`:

- **Counterexample and disproof**: `Papers.arxiv_1908_02001.printed_cor42_combTotalSign_disproof` and `Papers.arxiv_1908_02001.not_printed_cor42_combTotalSign` verify on $-K_5$ ($n = 5$, connected, $4$-regular) that $-8$ and $2$ belong to $\mathrm{Spec}(\mathcal{T}_C(-K_5))$ and violate both endpoints of the printed interval $[-6, 3/2]$.
- **Amended Corollary 4.2(i)**: `Papers.arxiv_1908_02001.spectrum_combTotalSignOf_subset_Icc` proves that restoring the factor of $2$ from Theorem 4.1(i),

  $$\mathrm{Spec}(\mathcal{T}_C(\Sigma)) \subseteq \left[\frac{1}{2}\bigl(2 + 2\lambda_n - r - \sqrt{r^2 - 4\lambda_n + 4}\bigr),\; \frac{1}{2}\bigl(2 + 2\lambda_1 - r + \sqrt{r^2 - 4\lambda_1 + 4}\bigr)\right],$$

  holds for every nonempty $r$-regular signed graph with $r \ge 3$ (and in particular for all $r \ge 4$), since $\lambda \mapsto \frac{1}{2}(2 + 2\lambda - r + \sqrt{r^2 - 4\lambda + 4})$ has derivative $1 - (r^2 - 4\lambda + 4)^{-1/2} \ge 0$ on $[-r, r]$ whenever $r \ge 3$.

## Source & Attribution

- **Title**: *Total graph of a signed graph*
- **Author(s)**: Francesco Belardo, Zoran Stanić, Thomas Zaslavsky
- **Copyright**: Copyright © 2019 Francesco Belardo, Zoran Stanić, Thomas Zaslavsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1908.02001 (`arXiv:1908.02001v3`, updated 2021-06-18; `v1` submitted 2019-08-06); arXiv math.CO (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Paper sections | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_1908_02001.lean` | Sections 1–4 | Umbrella module re-exporting all 13 paper modules |
| `Papers/arxiv_1908_02001/SignedBasics.lean` | Section 1 | Signature negation, antibalance, Harary–Zaslavsky switching characterizations, frustration index and number, signed adjacency/Laplacian matrices, and switching similarity |
| `Papers/arxiv_1908_02001/SwitchingIsomorphism.lean` | Section 1 | Laplacian switching similarity, characteristic polynomial invariance, and switching isomorphisms (`SwitchingIso`) via signed permutation matrices |
| `Papers/arxiv_1908_02001/SignedLineTotal.lean` | Sections 2.1, 3.1 | Orientations (`(O1)–(O3)`), incidence matrices, combinatorial/spectral line and total signed graphs (Definition 3.1), switching stability (Lemmas 3.1–3.2), and $\mathcal{T}_C(-G) = -\mathcal{T}(G)$ (Remark 3.4) |
| `Papers/arxiv_1908_02001/FiguresOneTwo.lean` | Sections 2.1, 3.1 | Explicit 5-vertex, 5-edge signed graph, orientation, combinatorial line graph, and total graphs of Figures 1 and 2 |
| `Papers/arxiv_1908_02001/LineAndTriangles.lean` | Section 2.2 | Balance of $-\mathcal{L}_C(-G)$ and $\mathcal{L}_S(-G)$ (Theorem 2.3), balance and frustration properties of signed line graphs (Theorem 2.4(i)–(iv)), and triangle sign primitives |
| `Papers/arxiv_1908_02001/TotalTriangles.lean` | Section 3.2 | Unsigned and signed triangle counts of line and total signed graphs (Theorems 3.5 and 3.6) |
| `Papers/arxiv_1908_02001/TotalImbalance.lean` | Sections 3.1–3.2 | Remarks 3.4 and 3.7, maximum-degree-`2` component classification, and balance/antibalance of total signed graphs (Theorem 3.8(i)–(ii)) |
| `Papers/arxiv_1908_02001/TotalFrustration.lean` | Section 3.2 | Frustration index bounds and exact characterizations for total signed graphs (Theorem 3.8(iii)–(iv)) |
| `Papers/arxiv_1908_02001/TotalFrustrationNum.lean` | Section 3.2 | Frustration number bounds via vertex cover number (Theorem 3.8(v)–(vi)) and failure of the combinatorial upper bound on cycles (Remark 3.9) |
| `Papers/arxiv_1908_02001/TotalEigenvalueBound.lean` | Section 3.2 | Stanić's largest-eigenvalue bound `[StaR]` from first principles and Theorem 3.8(vii) for total signed graphs |
| `Papers/arxiv_1908_02001/RegularSpectra.lean` | Section 4.1 | Characteristic polynomials and spectra of regular total signed graphs (Theorem 4.1), disproof and repair of Corollary 4.2(i), and Corollary 4.2(ii) |
| `Papers/arxiv_1908_02001/CompositionSpectra.lean` | Section 4.2 | Signed Cartesian products, disjoint-union multiples, iterated spectral total powers, and polynomial composition spectra (Theorem 4.3) |
| `Papers/arxiv_1908_02001/EulerianMainEigenvalues.lean` | Section 4.3 | Signed main eigenvalues, Eulerian orientations, equitable bipartitions, and Theorem 4.4 on regular Eulerian digraphs |

## Source-to-Lean Correspondence

| Compiled item (`main.tex`) | Key Lean declarations (`Papers.arxiv_1908_02001.*`) |
|:--- |:--- |
| Section 1 (`main.tex:103–119`): signed graphs, balance/antibalance, switching, $\ell$, $\nu$, $A_\Sigma$, $L_\Sigma$, switching isomorphism | `negSignature`, `allNegativeSignature`, `IsAntibalanced`, `isBalanced_iff_isSwitchingEquiv_allPositive`, `isAntibalanced_iff_isSwitchingEquiv_allNegative`, `frustrationIndex`, `frustrationNum`, `frustrationNum_le_frustrationIndex`, `signedAdjMatrix`, `signedLapMatrix`, `isSwitchingEquiv_iff_exists_switchingMatrix`, `SwitchingIso`, `switchingIso_iff_exists_perm_switchingMatrix` |
| Section 2.1 (`main.tex:132–216`): orientations, $B_\eta B_\eta^\intercal = L_\Sigma$, Eqs. `(eq:BTBZ)`, `(eq:BTBS)`, `(eq:lgor)`, Figure 1 | `Orientation`, `Orientation.incMatrix_mul_transpose_eq_signedLapMatrix`, `combLineSignOf`, `specLineSignOf`, `signedAdjMatrix_combLineSignOf`, `signedAdjMatrix_specLineSignOf`, `combLineSignOf_allPosOrientationOfNeg`, `fig1Graph`, `fig1Orientation` |
| Theorem 2.3 (, `main.tex:234–236`) | `isBalanced_neg_combLineSign_allNegative`, `isBalanced_specLineSign_allNegative`, `isSwitchingEquiv_neg_combLineSign_allNegative`, `isSwitchingEquiv_specLineSign_allNegative` |
| Theorem 2.4(i)–(iv) (, `main.tex:249–261`) | `isBalanced_combLineSign_iff`, `isBalanced_combLineSign_iff_connectedComponent`, `isAntibalanced_specLineSign_iff`, `isBalanced_specLineSign_iff`, `isAntibalanced_combLineSign_iff`, `frustrationNum_specLineSign_eq`, `frustrationIndex_specLineSign_ge_frustrationIndex_neg`, `frustrationIndex_combLineSign_ge` |
| Definition 3.1 (, , `main.tex:293–300`) & Figure 2 | `combTotalSignOf`, `specTotalSignOf`, `combTotalSign`, `specTotalSign`, `signedAdjMatrix_combTotalSignOf`, `signedAdjMatrix_specTotalSignOf`, `fig1_and_fig2_negEdgeCounts` |
| Lemma 3.1 (, `main.tex:382–383`) & Lemma 3.2 (, `main.tex:414–416`) | `isSwitchingEquiv_combTotalSignOf`, `isSwitchingEquiv_specTotalSignOf`, `IsSwitchingEquiv.combTotalSignOf`, `IsSwitchingEquiv.specTotalSignOf`, `IsSwitchingEquiv.combTotalSign`, `IsSwitchingEquiv.specTotalSign` |
| Remark 3.4 (, `main.tex:449–452`) | `not_isBalanced_specTotalSign_allPositive_fin2`, `not_isSwitchingEquiv_specTotalSign_allPositive_fin2`, `combTotalSignOf_allNegOrientationOfNeg`, `isSwitchingEquiv_combTotalSign_allNegative` |
| Theorem 3.5 (, `main.tex:458–459`) & Theorem 3.6 (, `main.tex:483–485`) | `triangleCount_lineGraph`, `triangleCount_totalGraph`, `posTriangleCount_combTotalSignOf`, `posTriangleCount_combTotalSign`, `negTriangleCount_specTotalSignOf`, `negTriangleCount_specTotalSign` |
| Remark 3.7 (`main.tex:501–503`) | `not_isSwitchingEquiv_combTotalSign_specTotalSign_pathGraph3`, `not_isSwitchingEquiv_combTotalSign_neg_specTotalSign_pathGraph3` |
| Theorem 3.8(i)–(vii) (, `main.tex:508–528`) | `isBalanced_combTotalSign_iff`, `isBalanced_specTotalSign_iff`, `isAntibalanced_specTotalSign_iff`, `isAntibalanced_combTotalSign_iff`, `frustrationIndex_combTotalSignOf_ge`, `frustrationIndex_specTotalSignOf_eq`, `frustrationIndex_combTotalSignOf_eq_of_degree_le_two`, `frustrationIndex_specTotalSignOf_eq_card_iff`, `frustrationIndex_combTotalSignOf_eq_card_iff`, `vertexCoverNum_le_frustrationNum_combTotalSignOf`, `vertexCoverNum_le_frustrationNum_specTotalSignOf`, `frustrationNum_specTotalSignOf_eq_vertexCoverNum`, `frustrationNum_specTotalSignOf_le`, `signedMaxEigenvalue_combTotalSignOf_le`, `signedMaxEigenvalue_specTotalSignOf_le` |
| Remark 3.9 (`main.tex:565–571`) | `vertexCoverNum_add_frustrationNum_combLineSign_lt_cycleGraph`, `vertexCoverNum_add_frustrationNum_combLineSign_lt_cycleGraph10_allPositive`, `vertexCoverNum_add_frustrationNum_combLineSign_lt_cycleGraph10_negCycle` |
| Theorem 4.1 (, `main.tex:614–622`) | `charpoly_combTotalSignOf_eq`, `charpoly_combTotalSign_eq`, `charpoly_specTotalSignOf_eq`, `charpoly_specTotalSign_eq`, `roots_charpoly_combTotalSignOf`, `roots_charpoly_combTotalSign`, `roots_charpoly_specTotalSignOf`, `roots_charpoly_specTotalSign`, `mem_spectrum_combTotalSignOf_iff`, `mem_spectrum_combTotalSign_iff`, `mem_spectrum_specTotalSignOf_iff`, `mem_spectrum_specTotalSign_iff` |
| Corollary 4.2 (`main.tex:655–663`) | `printed_cor42_combTotalSign_disproof`, `not_printed_cor42_combTotalSign`, `spectrum_combTotalSignOf_subset_Icc`, `spectrum_combTotalSign_subset_Icc`, `spectrum_specTotalSignOf_subset_Icc`, `spectrum_specTotalSign_subset_Icc` |
| Theorem 4.3 (, `main.tex:690–701`) | `roots_charpoly_polyComposeSigned`, `theorem43_composition_spectrum`, `exists_polyCompose_k3_witness` |
| Theorem 4.4 (, `main.tex:718–720`) | `signedMainEigenvalues_specTotalSignOf_eulerian`, `isSignedMainEigenvalue_specTotalSignOf_eulerian_iff`, `ncard_signedMainEigenvalues_specTotalSignOf_eulerian`, `exists_eulerian_cycleThree_witness` |

## Technical Notes

- **Simple-graph setting**: Following the standing setup of the paper (`main.tex:103, 222–228`), signed graphs are modeled on canonical `SimpleGraph V` carriers with signatures `G.EdgeLabeling ℤˣ`, line graphs `G.lineGraph`, and total graphs `G.totalGraph` on `V ⊕ G.edgeSet` (Remark 2.2 discusses multigraph digons for comparison).
- **Isolated vertices and non-trivial blocks**: In Theorem 3.8(vii) (`main.tex:523–526`), `avgNeighborDeg` ($m_i$) is totalized to `0` at isolated vertices and the upper bound holds for every `G ≠ ⊥` (`signedMaxEigenvalue_combTotalSign_le` and `signedMaxEigenvalue_combTotalSign_le_univ`). In Theorem 4.3 (`main.tex:688–701`), active summands with $c_i > 0$ ($c_k \neq 0$) form the Cartesian product so zero-multiplicity terms do not introduce empty vertex sets. In Theorem 4.4 (`main.tex:718–720`), `[Nonempty V]` and `1 ≤ r` ensure both blocks of the equitable vertex/edge partition are nonempty.
