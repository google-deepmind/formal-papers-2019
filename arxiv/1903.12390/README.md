# Simple way to prove compactness of closed intervals in simply ordered set with order topology

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sachin B. Bhalekar, *Simple way to prove compactness of closed intervals in simply ordered set with order topology* (`arXiv:1903.12390`).

## Formalization Notes

Every definition, lemma, and theorem statement in Sections 2–3 of Sachin B. Bhalekar, *Simple way to prove compactness of closed intervals in simply ordered set with order topology* (`Compactness.tex`, `arXiv:1903.12390`), holds as stated and is formalized under standard Lean axioms. Two steps in the *proof* of Theorem 3.1 in Section 3 (`Compactness.tex` lines 89–116), however, do not hold as written under the paper's standing assumptions. Both discrepancies are verified by compiling counterexamples in [`MainResult.lean`](Papers/arxiv_1903_12390/MainResult.lean).

### 1. Omission of Endpoint Basis Intervals in the Proof Setup (Section 3, line 90)

- **Source location**: `Compactness.tex`, Section 3, proof of Theorem 3.1, line 90 (`arXiv:1903.12390`).
- **Note**: Line 90 assumes that every basis element $I_\alpha$ in an open cover of $[a, b]$ has the form $(a_\alpha, b_\alpha)$. Under Definition 2.5 (lines 61–66), when $X$ has a smallest element $a_0$ or largest element $b_0$, the order-topology basis also contains half-open endpoint intervals $[a_0, b)$ and $(a, b_0]$. When $a = a_0$ (or $b = b_0$), no open interval $(a_\alpha, b_\alpha)$ contains $a$ (respectively $b$).
- **Counterexample (`proof_omits_endpoint_basis_elements_counterexample`)**: On $X = [0, 1] \subseteq \mathbb{R}$ equipped with its induced linear order and order topology (a nontrivial simply ordered set with the least upper bound property), the closed interval $[\bot, \top] = X$ cannot be covered by any family of open intervals $\{(a_i, b_i)\}_{i \in \iota}$.
- **Resolution**: A cover by basis elements from Definition 2.5 must allow all three basis shapes $(a, b)$, $[a_0, b)$, and $(a, b_0]$ (implemented in `orderBasis`), or work directly with open covers in `OrderTopology X`.

### 2. Uncovered Middle Interval in the Limit Subcover Claim (Section 3, lines 108–115)

- **Source location**: `Compactness.tex`, Section 3, proof of Theorem 3.1, lines 108–115 (`arXiv:1903.12390`).
- **Note**: Even when every $I_\alpha$ is an open interval $(a_\alpha, b_\alpha)$ in $X = \mathbb{R}$, iterating the disjoint-pair selection $b_{\alpha_{2k-1}} \in I_{\alpha_{2k+1}}$ and $a_{\alpha_{2k}} \in I_{\alpha_{2k+2}}$ produces an increasing sequence $b_{\alpha_{2j-1}} \uparrow b_*$ and a decreasing sequence $a_{\alpha_{2j}} \downarrow a_*$, where $b_*$ can lie strictly below $a_*$. Selecting $\alpha_* \in J$ with $b_* \in I_{\alpha_*}$ and $n_0$ such that $b_{\alpha_{2j-1}} \in I_{\alpha_*}$ for all $j > n_0$ covers $[a, b_{\alpha_*})$ together with $(a_{\alpha_{2n_0}}, b]$, but does not cover $[b_*, a_*] \setminus I_{\alpha_*}$, so the claimed inclusion $[a, b] \subseteq \left(\bigcup_{j=1}^{2n_0+1} I_{\alpha_j}\right) \cup I_{\alpha_*}$ (line 114) need not hold.
- **Counterexample (`proof_limit_subcover_counterexample`)**: On $X = \mathbb{R}$ and $[a, b] = [0, 1]$, take the open-interval cover consisting of:
  - $I_{L, 0} = (-1, \frac{1}{6})$ and $I_{L, k+1} = (0, \frac{1}{3} - \frac{1}{6 \cdot 2^{k+1}})$ for $k \ge 0$,
  - $I_{R, k} = (\frac{2}{3} + \frac{1}{6 \cdot 2^k}, 2)$ for $k \ge 0$,
  - $I_* = (\frac{1}{4}, \frac{5}{12})$ (containing $b_* = \frac{1}{3}$) and $I_{\mathrm{bridge}} = (\frac{3}{8}, \frac{3}{4})$.

  Setting $\alpha_{2k+1} = (L, k)$ and $\alpha_{2k+2} = (R, k)$ ($k \ge 0$) satisfies every step of the proof's construction: $0 \in I_{\alpha_1}$, $1 \in I_{\alpha_2}$, $I_{\alpha_{2k+1}} \cap I_{\alpha_{2k+2}} = \emptyset$, $b_{\alpha_{2k+1}} \in I_{\alpha_{2k+3}}$, $a_{\alpha_{2k+2}} \in I_{\alpha_{2k+4}}$, and $b_{\alpha_{2k+1}} \to b_* = \frac{1}{3} \in I_*$ with $b_{\alpha_{2k+1}} \in I_*$ for all $k > 2$ (and in fact all $k \ge 2$). However, $\frac{1}{2} \in [0, 1]$ does not belong to $\left(\bigcup_{j=1}^{2n_0+1} I_{\alpha_j}\right) \cup I_*$ for any $n_0 \in \mathbb{N}$.
- **Resolution**: Theorem 3.1 itself holds in full generality and is proved in `isCompact_Icc_of_hasLUBProperty` via the standard supremum argument on the set of points $x \in [a, b]$ for which $[a, x]$ admits a finite subcover (as well as via `OrderTopology.compactIccSpace_of_forall_bddAbove_exists_isLUB`).

## Source & Attribution

- **Title**: *Simple way to prove compactness of closed intervals in simply ordered set with order topology*
- **Author(s)**: Sachin B Bhalekar
- **Copyright**: Copyright © 2019 Sachin B Bhalekar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1903.12390 (`arXiv:1903.12390v1`); arXiv math.GN (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, preliminaries, and theorem statements in Sections 2–3 of `Compactness.tex` (`arXiv:1903.12390`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or conditional hypotheses.

- Section 2 (Definitions 2.1–2.6, Lemma 2.1, Theorem 2.1) is formalized directly on Mathlib's `TopologicalSpace`, `LinearOrder`, `OrderTopology`, `IsTopologicalBasis`, `Filter.Tendsto`, and `IsCompact`.
- Section 3 (Theorem 3.1) holds as stated and is proved directly via the supremum of finitely coverable initial segments (`isCompact_Icc_of_hasLUBProperty`), as well as connected to the general equivalence in `PaperLib.Topology.Order.LinearContinuum`. Two proof-step discrepancies in Section 3's original proof are documented in `## Formalization Notes` with compiling Lean counterexamples.

## Section-to-Module Mapping

| Source section | Lean module | Main contents |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_1903_12390.lean`](Papers/arxiv_1903_12390/) | Re-exports `Preliminaries` and `MainResult` |
| Section 2 (Preliminaries) | [`Preliminaries.lean`](Papers/arxiv_1903_12390/Preliminaries.lean) | Topologies (`IsTopologyCollection`), simple orders (`IsSimplyOrdered`), intervals, LUB property (`HasLUBProperty`), order-topology basis (`orderBasis`), sequence convergence (`SeqConvergesTo`), subspace and basis compactness |
| Section 3 (Main Result) | [`MainResult.lean`](Papers/arxiv_1903_12390/MainResult.lean) | Theorem 3.1 (`isCompact_Icc_of_hasLUBProperty`, `compactIccSpace_of_hasLUBProperty`), non-vacuity and sharpness witnesses (`ℝ`, `LexUnitSquare`, `ℚ`, `ℤ`), and Section 3 proof-step counterexamples |
| Proof discrepancies | `## Formalization Notes` | Formalization notes and counterexamples for Section 3 proof steps |
