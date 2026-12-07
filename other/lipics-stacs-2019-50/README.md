# Lifting Theorems for Equality (`lipics-stacs-2019-50`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.STACS.2019.50`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Lifting Theorems for Equality* (LIPIcs STACS 2019, article 50), proving deterministic query-to-communication lifting theorems for the Equality, Disjointness, and NOR gadgets, together with the total-function Fourier-rank lifting argument, the refutation of Conjecture 4, the relations among $0$-query, AND-query, and leaf-count decision-tree complexities, and tight bounds for Bob's tea-break puzzle.

## Source & Attribution

- **Title**: *Lifting Theorems for Equality*
- **Author(s)**: Bruno Loff, Sagnik Mukhopadhyay
- **Copyright**: Copyright © Bruno Loff and Sagnik Mukhopadhyay (retained under CC BY 3.0).
- **Source**: `lipics-stacs-2019-50`; DOI: https://doi.org/10.4230/LIPIcs.STACS.2019.50; LIPIcs STACS 2019
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture

| Module | Contents |
|---|---|
| `Papers/lipics_stacs_2019_50/Defs.lean` | Core definitions: `BoolRel`, `TwoPartyRel`, `composeGadget`, `composeUnary`, gadgets (`eqGadget`, `disjGadget`, `norGadget`, `indGadget`, `xor2Gadget`), `0`-depth `zeroDepth` (Def 9), `eDdt`, `eLdt`, `eD0`, `eDcc`, `AndDecisionTree` (`eDand`, Def 10), `ParityDecisionTree` (`eDparity`), `counterexampleRel`, and `teaBreakRel`. |
| `Papers/lipics_stacs_2019_50/Thickness.lean` | Projections, extensions, `IsThick`, `IsAvgThick`, Lemma 23 (`lemma_23_exists_subset_isThick_of_isAvgThick`), Lemma 24 (`lemma_24_isThick_restrictCoordProj`, `lemma_24_restrictCoordProj_eq_empty_iff`), and `Square` (Defs 25–27). |
| `Papers/lipics_stacs_2019_50/Projection.lean` | Surviving sets `survSet`, Claim 29 (`claim_29_exists_partition`), Lemma 30 (`lemma_30_exists_pair_eq`), and Lemma 28 in continuation-tree (`lemma_28_projection_tree`) and direct (`lemma_28_projection`) forms. |
| `Papers/lipics_stacs_2019_50/QueryMeasures.lean` | Pruning and leaf-count bounds for `zeroDepth`, Lemma 11 (`lemma_11_eD0_le_eDand`, `lemma_11_eDand_le_clog_mul_eD0`), Lemma 12 (`lemma_12_eLdt_le_pow`, `lemma_12_log_eLdt_div_log_sub_one_le`, `lemma_12_linear_eD0_of_linear_log_eLdt`), refutation of Conjecture 4 (`not_conjecture_4`, `counterexample_eDdt_ge`, `counterexample_eDcc_eq_le`), Remark 14 (`remark_14_counterexample_eD0_eq_one`), and `teaBreak_eD0_ge`. |
| `Papers/lipics_stacs_2019_50/FourierRank.lean` | Proposition 5 (`proposition_5_rank_xor_eq_fourierSparsity`), Lemma 6 (`lemma_6_fourierSparsity_comp_ge`), Proposition 7 (`proposition_7_midrijanis`, from `CslibFrontier`), `fourierSparsity_nor`, and total-function lifting (`total_function_eq_lifting`). |
| `Papers/lipics_stacs_2019_50/Lifting.lean` | Protocol simulation, Theorem 13 (`theorem_13_lifting_eD0`, `theorem_13_lifting_eD0_forty`, `theorem_13_lifting_eD0_le_one`), Theorem 8 (`theorem_8_lifting_log_eLdt`), Corollary 15 (`corollary_15_lifting_eDand`, `corollary_15_lifting_eDand_real`), Corollary 16 (`corollary_16_lifting_disj`), Corollary 17 (`corollary_17_lifting_parity_nor`, `counterexample_eDparity_nor_le`), Corollary 18 (`corollary_18_teaBreak_lower`, `corollary_18_teaBreak_upper`), and non-vacuity/edge-case witnesses. |
| `Papers/lipics_stacs_2019_50.lean` | Thin umbrella re-exporting all six submodules. |

## Main Results

- **Proposition 5 (`proposition_5_rank_xor_eq_fourierSparsity`)**: The real rank of the XOR communication matrix $M_{x, y} = h(x + y)$ equals the Fourier sparsity $\|h\|_0$.
- **Lemma 6 (`lemma_6_fourierSparsity_comp_ge`)**: For $\deg(f) \ge 1$, $\|f \circ g\|_0 \ge (\|g\|_0 - 1)^{\deg(f)}$.
- **Proposition 7 (`proposition_7_midrijanis`)**: $D^{dt}(f) \le 2 \cdot \deg(f)^3$ (via `Cslib.DecisionTree.complexity_le_two_mul_degree_pow_three`).
- **Total-function lifting (`total_function_eq_lifting`)**: For every total Boolean function $f : \{0, 1\}^p \to \{0, 1\}$ and $n \ge 2$, $D^{dt}(f) \cdot (n - 1)^3 \le 2 \cdot D^{cc}(f \circ \mathrm{Eq}_n)^3$.
- **Refutation of Conjecture 4 (`not_conjecture_4`) & Remark 14 (`remark_14_counterexample_eD0_eq_one`)**: For `counterexampleRel p` ($p \ge 1$), $D^{dt}(f) \ge p$, $D_0^{dt}(f) = 1$, $D^{cc}(f \circ \mathrm{Eq}_n) \le n + 1$, and $D_\oplus^{dt}(f \circ \mathrm{NOR}_n) \le n$ (`counterexample_eDparity_nor_le`).
- **Lemma 11 (`lemma_11_eD0_le_eDand`, `lemma_11_eDand_le_clog_mul_eD0`)**: $D_0^{dt}(f) \le D_{\mathrm{AND}}^{dt}(f) \le \lceil \log_2(p + 1) \rceil \cdot D_0^{dt}(f)$ (for `[Nonempty C]`).
- **Lemma 12 (`lemma_12_log_eLdt_div_log_sub_one_le`, `lemma_12_linear_eD0_of_linear_log_eLdt`)**: For $p \ge 2$, $D_0^{dt}(f) \ge (\log_2 L^{dt}(f)) / \log_2 p - 1$, and if $\log_2 L^{dt}(f) \ge c \cdot p$ ($0 < c \le 1$) then $D_0^{dt}(f) \ge (c / 6)^2 \cdot p$.
- **Theorem 13 (`theorem_13_lifting_eD0`, `theorem_13_lifting_eD0_forty`, `theorem_13_lifting_eD0_le_one`)**: For $p \ge 2$ and $n \ge 100 \log_2 p$ (indeed $n \ge 40 \log_2 p$), $n \cdot D_0^{dt}(f) \le 20 \cdot D^{cc}(f \circ \mathrm{Eq}_n)$; for $p \le 1$, $n \cdot D_0^{dt}(f) \le D^{cc}(f \circ \mathrm{Eq}_n)$.
- **Theorem 8 (`theorem_8_lifting_log_eLdt`)**: For $p \ge 2$, $n \ge 100 \log_2 p$, finite $L = L^{dt}(f)$ and $D = D^{cc}(f \circ \mathrm{Eq}_n)$, $n \cdot (\log_2 L / \log_2 p) \le 40 \cdot D$.
- **Corollary 15 (`corollary_15_lifting_eDand`, `corollary_15_lifting_eDand_real`)**: $n \cdot D_{\mathrm{AND}}^{dt}(f) \le 20 \cdot \lceil \log_2(p + 1) \rceil \cdot D^{cc}(f \circ \mathrm{Eq}_n)$ and $n \cdot (D_{\mathrm{AND}}^{dt}(f) / \log_2 p) \le 40 \cdot D^{cc}(f \circ \mathrm{Eq}_n)$.
- **Corollary 16 (`corollary_16_lifting_disj`)**: For $p \ge 2$ and $n \ge 100 \log_2 p$, $n \cdot D_0^{dt}(f) \le 41 \cdot D^{cc}(f \circ \mathrm{Disj}_n)$.
- **Corollary 17 (`corollary_17_lifting_parity_nor`)**: For $p \ge 2$ and $n \ge 100 \log_2 p$, $n \cdot D_0^{dt}(f) \le 40 \cdot D_\oplus^{dt}(f \circ \mathrm{NOR}_n)$.
- **Corollary 18 (`corollary_18_teaBreak_lower`, `corollary_18_teaBreak_upper`)**: For Bob's tea-break puzzle `teaBreakRel p`, $n \cdot p \le 20 \cdot D^{cc}(F \circ \mathrm{Eq}_n)$ when $p \ge 2$ and $n \ge 100 \log_2 p$, matching the trivial upper bound $D^{cc}(F \circ \mathrm{Eq}_n) \le p \cdot n + 1$.
- **Joint Non-Vacuity Witness (`lifting_nonvacuous_witness`)**: For $p = 4$, $n = 200$, and `teaBreakRel 4`, all lifting hypotheses hold simultaneously and yield $40 \le D^{cc}(F \circ \mathrm{Eq}_{200}) \le 801$.

## Formalization Notes

During formalization, several minor side conditions and local proof details in the source paper were made explicit so that all statements hold unconditionally under standard Lean axioms:

1. **Empty live-coordinate set in Squares (Definition 25 & Lemma 28)**: Our `Square` structure allows $I = \emptyset$ (where `↥∅ → BitString n` is a singleton) so that the projected square with $I' = I \setminus E_0$ remains well-typed even when $E_0 = I$.
2. **Non-emptiness, ambient hypotheses, and thickness parameter in Lemma 30 & Claim 29**: A square with $S = \emptyset$ is vacuously $\tau$-thick for every $\tau$ yet has $A = B = \emptyset$ (witnessed by `empty_square_vacuously_thick_witness`), so `lemma_30_exists_pair_eq` includes the explicit hypothesis `Sq.S.Nonempty` (which is maintained inductively across `simulateProtocol` from the full square), and also makes explicit the ambient Section 4 hypotheses $0 \le \tau$ and $p \le \frac{1}{12} \cdot 2^{\tau \cdot 2^n}$ required by Claim 29. Likewise, applying Claim 29 to the entire set $E_0 = \{i \in F \mid z_i = 0\}$ at once avoids claiming that the intersection $X \cap Y$ of two surviving sets remains $\tau$-thick when iterating one coordinate at a time.
3. **Explicit parameter side conditions in Lemmas 11 and 12**: `lemma_11_eDand_le_clog_mul_eD0` requires `[Nonempty C]` (used to pad the binary-search branch when $p = 0$), and the logarithmic form of Lemma 12 (`lemma_12_log_eLdt_div_log_sub_one_le`) requires $p \ge 2$ so that $\log_2 p > 0$. In the binary-entropy estimate of Lemma 12 (Section 2), the direction is the standard upper bound $\sum_{j \le d} \binom{p}{j} \le 2^{H(d/p) p}$ (`sum_choose_le_two_pow_binaryEntropy`, correcting the reversed inequality sign in the paper text).
4. **Factor of $2$ in the parity-tree simulation (Corollary 17)**: Simulating a parity query $\bigoplus_{(i, j) \in Q} (x_{i, j} \oplus y_{i, j})$ by Alice and Bob requires 2 bits of communication (one parity bit from each player), giving `eDcc_eq_le_two_mul_eDparity_nor` ($D^{cc}(f \circ \mathrm{Eq}_n) \le 2 \cdot D_\oplus^{dt}(f \circ \mathrm{NOR}_n)$) and constant $40$ in `corollary_17_lifting_parity_nor`.
5. **Fourier sparsity of $\mathrm{NOR}_1$ (`fourierSparsity_nor` & `fourierSparsity_nor_one_witness`)**: In $\{\pm 1\}$ encoding, $\mathrm{NOR}_n$ has full Fourier sparsity $2^n$ for all $n \ge 2$, whereas for $n = 1$ we have $\mathrm{signVal}(\mathrm{NOR}_1(y)) = -\chi_{\{0\}}(y)$ with vanishing constant term and hence $\|\mathrm{NOR}_1\|_0 = 1$ (witnessed by `fourierSparsity_nor_one_witness`).
