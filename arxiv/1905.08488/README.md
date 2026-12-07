# Approximate Encoded Permutations and Piecewise Quantum Adders (`arXiv:1905.08488`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Approximate encoded permutations and piecewise quantum adders*
- **Author(s)**: Craig Gidney
- **Copyright**: Copyright © 2019 Craig Gidney (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1905.08488 (`arXiv:1905.08488v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. In `main.tex`, the vendored third-party `Qcircuit.tex` preamble macro definitions were removed and replaced with `\usepackage{qcircuit}` for repository license compliance while keeping the entire paper body (`\begin{document}` through `\end{document}`) verbatim. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all formal mathematical definitions, lemma, and theorems in Sections 2–5 of Craig Gidney's *Approximate encoded permutations and piecewise quantum adders* (`arXiv:1905.08488`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing `Mathlib` and the quantum density-matrix, fidelity, partial-trace, and trace-distance library of `CslibFrontier.Foundations.Quantum`.

The empirical spacetime-volume estimation scripts and plotted benchmarks in Section 5 (`plot_costs.py`, Figures 4–5) and the informal asymptotic $O(\lg \lg n)$ carry-lookahead circuit-depth discussion are resource-estimation discussions rather than formal theorems and are outside the formalized theorem scope; all formal mathematical error bounds of Section 5 (including the concrete 4000-bit, $10^6$-addition $0.34\%$ trace-distance bound) are proved in full.

## Module Structure

- `Papers/arxiv_1905_08488/Defs.lean`: Core definitions from Section 2 (`ApproxEncodedPerm`, `encodings`, `deviated`, `dev`, `mapEncoded`, `comp`, `compList`, `concat`, `liftFirstPiece`, `firstPieceConcat`).
- `Papers/arxiv_1905_08488/Subadditivity.lean`: Subadditivity of deviation under composition (`dev_comp_le`, `dev_compList_le`), concatenation (`dev_concat_le`), and first-piece concatenation (`dev_firstPieceConcat_le`), plus formalization-note witnesses for `definition:concatenation` and `definition:first-piece-concatenation`.
- `Papers/arxiv_1905_08488/QuantumDeviation.lean`: Subvector projection (`subvec`, `subvecCoords`), Lemma 2.6 (`subvector_dot_product`, `subvector_dot_product_coords`), pure-state fidelity/trace-distance bridges (`rootFidelity_pureState`, `traceDistance_pureState_le`), and Theorem 2.7 (`quantum_deviation_fidelity`, `quantum_deviation_pure`, `quantum_deviation`, `quantum_deviation_keepLeakage`, `quantum_deviation_partialTrace`).
- `Papers/arxiv_1905_08488/CosetRepresentation.lean`: Zalka's coset representation of modular integers (`CosetLeakage`, `cosetEncoder`, `cosetMod`, `cosetState`) and Theorem 3.2 (`modular_coset_deviation`).
- `Papers/arxiv_1905_08488/ObliviousRunway.lean`: Oblivious carry runways (`runwayEncoder`, `runway`), Theorem 4.2 (`oblivious_runway_deviation`), nested runway constructions (`addRunways`, `nestedRunwayCoset`), Theorem 4.3 (`nested_runway_deviation`), and the offset-compatibility formalization-note witness (`nested_runway_same_offset_incompatible`).
- `Papers/arxiv_1905_08488/PiecewiseAdders.lean`: Section 5 multi-runway non-modular and iterated modular/non-modular adder deviation and trace-distance bounds (`nestedRunway`, `dev_nestedRunway_le`, `iteratedRunwayAdd`, `dev_iteratedRunwayAdd_le`, `traceDistance_iteratedRunwayAdd_le`, `iteratedModularRunwayAdd`, `dev_iteratedModularRunwayAdd_le`, `traceDistance_iteratedModularRunwayAdd_le`), the concrete 4000-bit / $10^6$-addition $0.34\%$ bound (`example_4000bit_trace_distance_le`), and joint-hypothesis non-vacuity witnesses (`nontrivial_intended_domain_witness`).
- `Papers/arxiv_1905_08488.lean`: Root export module.

## Result Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_1905_08488.*`) |
| :--- | :--- |
| Definition 2.1 (`main.tex:148`) | `ApproxEncodedPerm` |
| Definition 2.2 (`main.tex:162`) | `ApproxEncodedPerm.encodings` |
| Definition 2.3 (`main.tex:169`) | `ApproxEncodedPerm.deviated` |
| Definition 2.4 (`main.tex:176`) | `ApproxEncodedPerm.dev`, `ApproxEncodedPerm.dev_eq_sup'` |
| Definition 2.5 (`main.tex:188`) | `subvec`, `subvecCoords`, `subvecCoords_eq_subvec` |
| Lemma 2.6 (`lemma:subvector-dot-product`, `main.tex:196`) | `subvector_dot_product`, `subvector_dot_product_coords` |
| Theorem 2.7 (`theorem:quantum-deviation`, `main.tex:243`) | `ApproxEncodedPerm.quantum_deviation`, `ApproxEncodedPerm.quantum_deviation_pure`, `ApproxEncodedPerm.quantum_deviation_keepLeakage`, `ApproxEncodedPerm.quantum_deviation_partialTrace` |
| Definition 2.8 (`definition:composition`, `main.tex:343`) | `ApproxEncodedPerm.comp`, `ApproxEncodedPerm.compList` |
| Definition 2.9 (`definition:concatenation`, `main.tex:351`) | `ApproxEncodedPerm.concat` |
| Definition 2.10 (`definition:first-piece-concatenation`, `main.tex:362`) | `ApproxEncodedPerm.liftFirstPiece`, `ApproxEncodedPerm.firstPieceConcat` |
| Theorem 2.11 (`theorem:subadditive-compose-deviation`, `main.tex:383`) | `ApproxEncodedPerm.dev_comp_le`, `ApproxEncodedPerm.dev_compList_le` |
| Theorem 2.12 (`theorem:subadditive-concat-deviation`, `main.tex:422`) | `ApproxEncodedPerm.dev_concat_le`, `ApproxEncodedPerm.dev_firstPieceConcat_le` |
| Equation (1) (`main.tex:486`) | `cosetState`, `norm_cosetState` |
| Definition 3.1 (`main.tex:520`) | `CosetLeakage`, `cosetEncoder`, `cosetMod` |
| Theorem 3.2 (`theorem:modular-coset-deviation`, `main.tex:538`) | `modular_coset_deviation` |
| Definition 4.1 (`main.tex:643`) | `runwayEncoder`, `runway` |
| Theorem 4.2 (`theorem:oblivious-runway-deviation`, `main.tex:661`) | `oblivious_runway_deviation` |
| Theorem 4.3 (`theorem:nested-runway-deviation`, `main.tex:745`) | `nestedRunwayCoset`, `nested_runway_deviation` |
| Section 5 error bounds (`main.tex:788–798`) | `dev_nestedRunway_le`, `dev_iteratedRunwayAdd_le`, `traceDistance_iteratedRunwayAdd_le`, `dev_iteratedModularRunwayAdd_le`, `traceDistance_iteratedModularRunwayAdd_le`, `example_4000bit_trace_distance_le` |

## Formalization Notes

Three minor specification discrepancies in the compiled source (`arXiv:1905.08488`, `main.tex`) were clarified with sharp repairs and verified witnesses under standard Lean axioms:

1. **Leakage set in concatenation (`definition:concatenation`, `main.tex:356`)**: The paper states $P_0 \ast P_1 = (G, u, E_0, v_0, C_0 \times C_1, L_1, f_2)$ with leakage set $L_1$. Counting cardinalities gives $|E_0| = |E_1| \cdot |C_0| + |L_0| = |G| \cdot |C_0| \cdot |C_1| + |L_1| \cdot |C_0| + |L_0|$, so when $|L_1| > 0$ and $|C_0| > 1$ (including `RUN * COM` whenever $N$ is not a power of $2$) or when $|L_0| > 0$, no bijection $((G \times (C_0 \times C_1)) \sqcup L_1) \simeq E_0$ exists; this is witnessed by `Papers.arxiv_1905_08488.ApproxEncodedPerm.concat_naive_leakage_no_equiv` (for $N = 3, m = 1$: $3 \cdot 4 + 2 = 14 \neq 16$). Using the exact leakage set $(L_1 \times C_0) \oplus L_0$ preserves $f_2(g, (c_0, c_1)) = f_0(f_1(g, c_1), c_0)$ on all non-leakage inputs, makes $f_2$ a genuine bijection, and establishes Theorem 2.12 (`ApproxEncodedPerm.dev_concat_le`).

2. **Remaining-piece action and leakage in first-piece concatenation (`definition:first-piece-concatenation`, `main.tex:366–378`)**: The paper defines the lifted permutation $P_2 = (I, i, E_2, v_2, C_0, L_0, f_2)$ with $v_2(h_0, h_1, \dots, h_{k-1}) = (v_0(h_0), h_1, \dots, h_{k-1})$ leaving the remaining factors fixed, leakage set $L_0$, and writes $f_2(g, c_0)$ in terms of $f_1(g)$. When the inner encoded permutation acts as a product $i = i_0 \times i_{\mathrm{rest}}$ on $I = I_0 \times I_{\mathrm{rest}}$ with $i_{\mathrm{rest}} \neq \mathrm{id}$ (as in nested oblivious carry runways, where the upper register is incremented by $\lfloor k / 2^p \rfloor$), leaving $I_{\mathrm{rest}}$ fixed in $v_2$ forces every coset value to deviate on any non-fixed point of $i_{\mathrm{rest}}$, giving $\mathrm{Dev}(P_2) = 1$ even when $\mathrm{Dev}(P_0) = 0$; this is witnessed by `Papers.arxiv_1905_08488.ApproxEncodedPerm.naiveLiftFirstPiece_dev_eq_one` and `Papers.arxiv_1905_08488.ApproxEncodedPerm.firstPieceConcat_naive_fixed_rest_counterexample`. Propagating $i_{\mathrm{rest}}$ in $v_2(e_0, h_{\mathrm{rest}}) = (v_0(e_0), i_{\mathrm{rest}}(h_{\mathrm{rest}}))$, defining $f_2$ on $(I \times C_0) \oplus (L_0 \times I_{\mathrm{rest}})$ by $f_2((h_0, h_{\mathrm{rest}}), c_0) = (f_0(h_0, c_0), h_{\mathrm{rest}})$, and setting $P_0 \ast' P_1 = P_2 \ast P_1$ gives $\mathrm{Dev}(P_2) = \mathrm{Dev}(P_0)$ (`dev_liftFirstPiece_eq`) and Theorem 2.12 (`dev_firstPieceConcat_le`).

3. **Outer runway offsets in nested modular addition (`theorem:nested-runway-deviation`, `main.tex:749`)**: The displayed formula writes $\mathrm{RUN}_{k, p_0, m, n_0} \ast' \dots \ast' \mathrm{RUN}_{k, p_{r-1}, m, n_{r-1}} \ast \mathrm{COM}_{k, N, m}$ with the same offset $k$ at every level. However, the inner runway $\mathrm{RUN}_{k_{j+1}, p_{j+1}, m, n_{j+1}}$ acts on its first piece $\mathbb{Z} / 2^{p_{j+1} + m}\mathbb{Z}$ by adding $k_{j+1} \bmod 2^{p_{j+1}}$, which differs from adding $k$ modulo $2^{p_{j+1} + m}$ whenever $k \ge 2^{p_{j+1}}$ (witnessed for $N = 100, k = 50, m = 2, p_1 = 4, p_0 = 2$ by `Papers.arxiv_1905_08488.nested_runway_same_offset_incompatible`). Using the compatible reduced offsets $k_{r-1} = k$ and $k_j = k \bmod 2^{p_{j+1}}$ for nondecreasing runway positions $p_0 \le \dots \le p_{r-1} \le \lceil \lg N \rceil$ with $n_j = p_{j+1} + m$ satisfies first-piece compatibility at every level and establishes the exact $(r + 1)/2^m$ deviation bound (`nested_runway_deviation`).
