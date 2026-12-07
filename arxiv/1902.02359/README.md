# Clifford Recompilation for Faster Classical Simulation of Quantum Circuits (`arXiv:1902.02359`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Hammam Qassim, Joel J. Wallman, and Joseph Emerson,
*Clifford recompilation for faster classical simulation of quantum circuits* (`arXiv:1902.02359v2`,
DOI `10.22331/q-2019-08-05-170`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

All declarations live in `namespace Papers.arxiv_1902_02359` across the modules under
`Papers/arxiv_1902_02359/`. The paper's open conjecture on tensor-product
multiplicativity of the Clifford extent (Section 2, `main.tex:443-444`) is stated strictly as a
`Prop` definition (`Papers.arxiv_1902_02359.TensorMultiplicativityConjecture`).

## Source & Attribution

- **Title**: *Clifford recompilation for faster classical simulation of quantum circuits*
- **Author(s)**: Hammam Qassim, Joel J. Wallman, Joseph Emerson
- **Copyright**: Copyright © 2019 Hammam Qassim, Joel J. Wallman, Joseph Emerson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1902.02359 (`arXiv:1902.02359v2`); DOI: https://doi.org/10.22331/q-2019-08-05-170
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture definitions (not kernel axioms):**
  - `Papers.arxiv_1902_02359.TensorMultiplicativityConjecture` (`Papers/arxiv_1902_02359/Extent.lean`, Section 2, `main.tex:443-444`) — open conjecture that $\Omega(U \otimes V) = \Omega(U)\Omega(V)$ for 1- and 2-qubit unitaries $U, V$.

## Upstream Reuse

The formalization builds directly on canonical `Mathlib`, `PaperLib`, and `CslibFrontier`
carriers without duplicating them:

- `PaperLib.InformationTheory.Coding.StabilizerCode.Defs`: `PauliOp`, `PauliOp.toMatrix`,
  `PauliOp.ofLocalFactors`, `PauliOp.symplecticInner`, and Pauli group/commutation API.
- `CslibFrontier.Foundations.Quantum.Measurement`: `Cslib.Quantum.unitaryEquiv` and
  `Cslib.Quantum.measureProb` (connecting Section 4 probability estimation directly to Born-rule
  measurement probabilities).
- `CslibFrontier.Probability.PMF.Event`, `CslibFrontier.Probability.PMF.Expect`, and
  `CslibFrontier.Probability.Product`: finite `PMF` events and independent product distributions
  `Cslib.Probability.PMF.pi` for Algorithms 1 and 2 and Hoeffding concentration.

## Module Overview

- `Papers/arxiv_1902_02359/Defs.lean` — $n$-qubit states, Hermitian Paulis, Pauli exponentials
  via `NormedSpace.exp`, Clifford group $\mathcal{C}_n$, Clifford extent $\Omega(A)$, and
  Kronecker products.
- `Papers/arxiv_1902_02359/Gates.lean` — elementary Clifford gates (`H`, `S`, `CZ`, `CNOT`),
  Pauli-exponential identities (Section 2, Eq. (8)), stabilizer states, C-type /
  H-type Cliffords, and CH-forms.
- `Papers/arxiv_1902_02359/Tableau.lean` — computational-basis Pauli action and stabilizer
  tableau update and conjugation rules under `S`, `CZ`, `CNOT`, and `H`.
- `Papers/arxiv_1902_02359/CHForm.lean` — constructive CH-form superposition update, Proposition 1
  ($O(n^2)$ updates under $\exp(i k \frac{\pi}{4} P)$), and $O(n^2)$ amplitude evaluation.
- `Papers/arxiv_1902_02359/Recompilation.lean` — circuit pulling (Section 2, Eqs. (5)–(6)),
  Pauli-exponential recompilation (Section 2, Eq. (10)),
  exact $\theta \in (\pi/4)\mathbb{Z}$ Clifford criterion, and canonical form.
- `Papers/arxiv_1902_02359/MonteCarlo.lean` — Algorithm 1 unbiasedness and Markov error bound,
  Algorithm 2 collinear merging (plus counterexample to the literal fixed-norm scaling and repaired
  trajectory-scaled protocol), and Section 4 complex Hoeffding amplitude and probability estimation.
- `Papers/arxiv_1902_02359/Extent.lean` — Clifford extent $\Omega(A)$ properties, dual certificate
  lower bound, product and tensor-product submultiplicativity, and
  `TensorMultiplicativityConjecture`.
- `Papers/arxiv_1902_02359/Projection.lean` — Clifford projection theorem and exact
  identity-tensor invariance $\Omega(A \otimes I^{\otimes k}) = \Omega(A)$.
- `Papers/arxiv_1902_02359/PauliTransitivity.lean` — constructive Clifford transitivity on single
  Paulis and commuting/anticommuting pairs, plus the exact 24-element $\mathcal{C}_1 / U(1)$
  classification.
- `Papers/arxiv_1902_02359/MatchgateProduct.lean` — exact matchgate extent
  $\Omega_{\mathrm{matchgate}}(\mathrm{SWAP}) = \sqrt{2}$, counterexample for the literal
  exponent typo in Section 4, Eq. (32) (`main.tex:593`), and exact product-gate extent
  $\Omega_{\mathrm{prod}}(\mathrm{CPHASE}^{\otimes k}) = (\sqrt{2})^k$ for all $k$.
- `Papers/arxiv_1902_02359/OneAndTwoGateBounds.lean` — exact 1-gate and 2-gate Clifford extent
  theorems, strict submultiplicativity witness, and counterexample + exact repair for the
  two-gate Clifford membership condition in Section 3 (`main.tex:511`).
- `Papers/arxiv_1902_02359/ThreeGateBounds.lean` — 3-gate strict contraction, many-body triple
  transfer, counterexample + optimal expansions for Section 3, footnote 2 / Eq. (26)
  (`main.tex:534-536`), and unconditional non-degenerate 2-qubit joint non-vacuity witnesses.

## Formalized Results (1:1 Mapping to Source)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1902_02359` |
| :--- | :--- |
| CH-form (Section 2, Eq. (3), `main.tex:228-237`) | `IsStabilizerState`, `IsCTypeClifford`, `hTypeUnitary`, `CTypeTableau`, `CHForm`, `CHForm.toState` |
| Proposition 1 (Section 2, `main.tex:239-251`) | `updateCHByPauliExp`, `exponentialPauliUpdate_correct`, `exponentialPauliUpdate_ops_le` |
| Circuit pulling (Section 2, Eqs. (5)–(6), `main.tex:256-269`) | `layeredCircuit_eq_pulled`, `layeredCircuit_apply_zeroState` |
| Clifford Pauli-exponential identities (Section 2, footnote 1, Eq. (8), `main.tex:281-285`) | `hadamardGate_eq_pauliExp`, `phaseGate_eq_pauliExp`, `czGate_eq_pauliExp`, `cnotGate_eq_hadamard_cz_hadamard` |
| Pauli-exponential recompilation (Section 2, Eq. (10), `main.tex:294-316`) | `clifford_conj_pauliExp_unsigned`, `recompiled_clifford_decomp`, `applyCliffordPauliExpSeqCH_correct`, `applyCliffordPauliExpSeqCH_ops_le` |
| Algorithm 1 (Section 2, Algorithm 1 & Eq. (13), `main.tex:317-366`) | `DecomposedCircuit`, `alg1_expectation_eq_target`, `alg1_markov_bound`, `alg1_quarter_prob` |
| Algorithm 2 (Section 2, Algorithm 2 & Eq. (15), `main.tex:367-421`) | `collinearMerge_eq_and_l1_le`, `alg2_literal_scaling_biased_counterexample`, `AdaptiveProtocol`, `alg2_repaired_delta_le`, `alg2_repaired_expectation_eq_target`, `alg2_repaired_markov_bound` |
| Clifford extent $\Omega(A)$ & submultiplicativity (Section 2, Eqs. (17)–(18), `main.tex:425-445`) | `cliffordExtent`, `cliffordExtent_clifford_eq_one`, `cliffordExtent_conj_clifford`, `cliffordExtent_mul_le`, `cliffordExtent_mul_strict_witness`, `cliffordExtent_kron_le`, `TensorMultiplicativityConjecture` |
| Identity-tensor invariance & Clifford transitivity (Section 3, `main.tex:493, 516`) | `clifford_proj_extent_le_one`, `cliffordExtent_kron_one_right`, `exists_clifford_conj_eq_pauliZ0`, `exists_clifford_conj_anticomm_pair`, `exists_clifford_conj_comm_pair` |
| Clifford criterion & canonical form (Section 3, Eqs. (19)–(20), `main.tex:469-483`) | `pauliExpUnitary_mem_cliffordGroup_iff`, `pauliExp_quarterPi_conj_comm`, `pauliExp_quarterPi_conj_anticomm`, `clifford_pauliExp_canonical_form` |
| Single-gate optimal decomposition & extent (Section 3, Eqs. (21)–(22), `main.tex:485-493`) | `pauliExp_optimal_decomp`, `pauliExp_neg_optimal_decomp`, `cliffordExtent_pauliExp_eq` |
| Two-gate Clifford criterion & exact multiplicativity (Section 3, Eq. (23), `main.tex:511-516`) | `two_pauliExp_clifford_literal_counterexample`, `two_pauliExp_mem_cliffordGroup_iff`, `cliffordExtent_two_pauliExp_mul` |
| Three-gate strict contraction & many-body transfer (Section 3, Eqs. (25), (27)–(28), `main.tex:528-546`) | `cliffordExtent_three_pauliExp_strict_lt`, `exists_contractiveDecomp_three_pauliExp`, `cliffordExtent_three_pauliExp_clifford_transfer` |
| Footnote 3-gate optimal expansions (Section 3, footnote 2, Eq. (26), `main.tex:534-536`) | `footnote_three_gate_xyz_counterexample`, `footnote_three_gate_xzy_eq`, `footnote_three_gate_xzy_optimal`, `footnote_three_gate_xyz_optimal` |
| Amplitude & probability estimation (Section 4, Eqs. (29)–(30), `main.tex:553-574`) | `chAmplitude_eq_inner`, `chAmplitudeOps_le`, `alg1_amplitude_expectation_eq`, `alg1_amplitude_hoeffding`, `alg1_amplitude_sample_complexity`, `amplitude_to_prob_error` |
| Matchgate SWAP & product-gate $\mathrm{CPHASE}^{\otimes k}$ (Section 4, Eqs. (31)–(33), `main.tex:581-603`) | `swap_matchgate_decomp`, `matchgateExtent_swap_eq_sqrt_two`, `cphase_literal_typo_counterexample`, `cphase_product_decomp`, `productExtent_cphase_eq_sqrt_two`, `productExtent_cphaseKron_eq` |

## Formalization Notes

During formalization of `arXiv:1902.02359v2` (`main.tex`), four
minor statement-level discrepancies were identified in compiled expressions. In each case, we
commit a public counterexample theorem under standard Lean axioms together with the sharp
repaired statement and its full proof:

1. **Algorithm 2 output scaling (Section 2, Algorithm 2, line 8, `main.tex:389`, `arXiv:1902.02359v2`)**:
   Line 8 of Algorithm 2 outputs $\ket{z} = \|b\|_1 \omega U_C U_H \ket{s}$ using the fixed
   non-adaptive norm $\|b\|_1$, whereas the subsequent analysis (`main.tex:409-412`) refers to the
   trajectory-dependent adaptive norm $\|a'(\tau)\|_1$. Whenever collinear merging strictly
   reduces the step $\ell^1$-norm, multiplying by $\|b\|_1$ biases the expectation: on $n=1, m=1$
   with $U'_1 = e^{i\frac{\pi}{8} Z_0}$ and initial state $\ket{0}$, both Clifford terms are
   collinear with $\ket{0}$, so $\|a'_1\|_1 = 1 < \|b_1\|_1$ and the literal output satisfies
   $\mathbb{E}[\ket{z}_{\mathrm{lit}}] \neq \ket{\psi}$
   (`Papers.arxiv_1902_02359.alg2_literal_scaling_biased_counterexample`). Scaling each sample
   by the trajectory norm $\|a'(\tau)\|_1$ restores exact unbiasedness and yields the worst-case
   bound $\Delta = \max_\tau \|a'(\tau)\|_1 \le \|a\|_1$
   (`Papers.arxiv_1902_02359.alg2_repaired_expectation_eq_target`,
   `Papers.arxiv_1902_02359.alg2_repaired_delta_le`,
   `Papers.arxiv_1902_02359.alg2_repaired_markov_bound`).

2. **Two-gate Clifford membership for $PQ = -I$ (Section 3, `main.tex:511`, `arXiv:1902.02359v2`)**:
   `main.tex:511` states that for $\theta, \phi \in (0, \pi/4)$, the product
   $e^{i\theta P} e^{i\phi Q}$ is Clifford iff $PQ = \pm I$ and $\theta + \phi \in (\pi/4)\mathbb{Z}$.
   When $PQ = -I$ (i.e., $P = -Q$), the product equals $e^{i(\theta - \phi) P}$, so both
   directions of the literal equivalence fail on $P = Z_0, Q = -Z_0$: at $\theta = \phi = \pi/12$
   the product is $I \in \mathcal{C}_1$ while $\theta + \phi = \pi/6 \notin (\pi/4)\mathbb{Z}$,
   and at $\theta = \pi/6, \phi = \pi/12$ one has $\theta + \phi = \pi/4$ while
   $e^{i\frac{\pi}{12} Z_0} \notin \mathcal{C}_1$
   (`Papers.arxiv_1902_02359.two_pauliExp_clifford_literal_counterexample`). Separating the two
   signs gives the exact characterization $(P = Q \land \theta + \phi = \pi/4) \lor
   (P = -Q \land \theta = \phi)$
   (`Papers.arxiv_1902_02359.two_pauliExp_mem_cliffordGroup_iff`).

3. **Generator ordering in the footnote three-gate expansion (Section 3, footnote 2, Eq. (26),
   `main.tex:534-536`, `arXiv:1902.02359v2`)**: Footnote 2 (`main.tex:534-536`) equates
   $e^{i\theta X} e^{i\theta Y} e^{i\theta Z}$ for $\theta \in [0, \pi/8]$ to a 4-term Clifford
   sum involving $I, SH, HX, SHS$. At $\theta = \pi/8$, the $(0, 0)$ entry of the left-hand side
   differs from the right-hand side by $2\sin^3(\pi/8) > 0$
   (`Papers.arxiv_1902_02359.footnote_three_gate_xyz_counterexample`). The footnote's 4-term
   right-hand side is in fact the exact optimal Clifford expansion of
   $e^{i\theta X} e^{i\theta Z} e^{i\theta Y}$ on $[0, \pi/8]$
   (`Papers.arxiv_1902_02359.footnote_three_gate_xzy_eq`,
   `Papers.arxiv_1902_02359.footnote_three_gate_xzy_optimal`), whereas
   $e^{i\theta X} e^{i\theta Y} e^{i\theta Z}$ admits a simpler 3-term optimal expansion on the
   full interval $[0, \pi/4]$ (`Papers.arxiv_1902_02359.footnote_three_gate_xyz_optimal`).

4. **Exponent typo in the CPHASE product-gate decomposition (Section 4, Eq. (32), `main.tex:593`,
   `arXiv:1902.02359v2`)**: The TeX source writes `\frac{e^{i\pi4}}{\sqrt{2}}(S_1^\dagger S_2^\dagger - i S_1 S_2)`
   without the division slash in $\pi/4$. Read literally with $e^{i 4\pi} = 1$, the matrix does
   not equal $\mathrm{CPHASE}$
   (`Papers.arxiv_1902_02359.cphase_literal_typo_counterexample`). With the intended factor
   $e^{i\pi/4}$, the decomposition is exact and optimal (`Papers.arxiv_1902_02359.cphase_product_decomp`,
   `Papers.arxiv_1902_02359.productExtent_cphase_eq_sqrt_two`), and in fact
   $\Omega_{\mathrm{prod}}(\mathrm{CPHASE}^{\otimes k}) = (\sqrt{2})^k$ for every $k \in \mathbb{N}$
   (`Papers.arxiv_1902_02359.productExtent_cphaseKron_eq`), settling the question raised at
   `main.tex:598-603` in the negative.
