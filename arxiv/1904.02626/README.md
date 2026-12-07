# Comparison between "Parametrized homology via zigzag persistence" and "Refined homology in the presence of a real-valued continuous function" (`arXiv:1904.02626v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dan Burghelea's paper comparing the zigzag-persistence barcodes, persistence diagrams, and box measures of Carlsson, de Silva, Kališnik, and Morozov (`[CSKM]`) with the Burghelea–Haller (`[BH]`, `[B]`) refined homology vector spaces, box quotients, and pointwise multiplicities of a real-valued continuous function $f : X \to \mathbb{R}$.

## Formalization Notes

**Paper**: Dan Burghelea, *Comparison between "Parametrized homology via zigzag persistence" and "Refined homology in the presence of a real-valued continuous function"*, `arXiv:1904.02626v2` (https://arxiv.org/abs/1904.02626).

During the Lean 4 formalization of `arXiv:1904.02626v2`, six formula-level discrepancies in the compiled manuscript (`main.tex`) were identified under the paper's standing homological tameness assumptions (continuous real-valued maps on compact metric spaces with finitely many critical values). Each item below records the exact location in `arXiv:1904.02626v2`, the compiled statement, the mathematical reason for the discrepancy, the machine-checked counterexample theorem(s) on compact topological spaces in `Counterexamples.lean`, and the proved amended theorem(s) in `Comparison.lean` and `LevelsetPyramid.lean`.

*(Notational remark: Section 1 writes $\rho^f_r$ and $\mathrm{Dmg}^{\cdots}$, whereas Footnote 1 and Subsection 2.2 write $\delta^f_r$ for the same first Burghelea–Haller multiplicity invariant `bhDelta`; pure spelling variants are not counted as formalization notes below.)*

---

### 1. Degree Shift in Proposition 1.1(b) (`main.tex`, line 146)

- **Compiled statement**: For $\mathbb{R}^2_+ = \{(a, b) \in \mathbb{R}^2 \mid a < b\}$ and $T(x, y) = (y, x)$, Proposition 1.1(b) states that $\mathrm{Dmg}^{\vee}(H_r(\mathbb{X}))$ equals $\rho^f_{r - 1} \cdot T$ restricted to $\mathbb{R}^2_+$.
- **Mathematical analysis**: By Equation (2) (`main.tex`, line 220), $\mathrm{Dmg}^{\vee}(H_r(\mathbb{X}))(a, b) = \mathrm{Dmg}^o_r(a, b)$ counts open $r$-barcodes $I \in \mathcal{B}^o_r$ with $l(I) = a$ and $r(I) = b$. By Equation (7) (`main.tex`, line 313), for $y > x$ one has $\delta^f_r(y, x) = \#\{I \in \mathcal{B}^o_{r - 1} \mid l(I) = x,\, r(I) = y\}$, so $(\delta^f_r \circ T)(a, b) = \delta^f_r(b, a) = \mathrm{Dmg}^o_{r - 1}(a, b)$. Shifting the homological degree from $r - 1$ to $r$ gives $\mathrm{Dmg}^{\vee}(H_r(\mathbb{X})) = \delta^f_{r + 1} \circ T$ on $\mathbb{R}^2_+$ rather than $\delta^f_{r - 1} \circ T$. On $S^2$ with standard height function `sphereHeight 2` at positive degree $r = 1$ (so $r - 1 = 0 \ge 0$) and $p = (-1, 1) \in \mathbb{R}^2_+$, $\mathcal{B}^o_1 = \{(-1, 1)\}$ whereas $\mathcal{B}^o_{-1} = \emptyset$, giving $\mathrm{Dmg}^{\vee}(H_1(\mathbb{X}))(-1, 1) = 1 \ne 0 = (\delta^f_0 \circ T)(-1, 1)$. Likewise, on $S^1$ (`sphereHeight 1`) at $r = 0$ and $p = (-1, 1) \in \mathbb{R}^2_+$, $\mathrm{Dmg}^{\vee}(H_0(\mathbb{X}))(-1, 1) = 1 \ne 0 = (\delta^f_{-1} \circ T)(-1, 1)$.
- **Formal counterexamples**: `Papers.arxiv_1904_02626.counterexample_prop1_1_b_sphereTwo` (positive degree $r = 1$ on $S^2$) and `Papers.arxiv_1904_02626.counterexample_prop1_1_b_sphereOne` (degree $r = 0$ on $S^1$) in `Papers/arxiv_1904_02626/Counterexamples.lean`.
- **Amended theorems**: `Papers.arxiv_1904_02626.eqOn_cskmDgmOpen_bhDelta_comp_diagSwap` ($\mathrm{Dgm}^{\vee}(H_r(\mathbb{X})) = \delta^f_{r + 1} \circ T$ on $\mathbb{R}^2_+$) and `Papers.arxiv_1904_02626.eqOn_cskmDgmOpen_sub_one_bhDelta_comp_diagSwap` ($\mathrm{Dgm}^{\vee}(H_{r - 1}(\mathbb{X})) = \delta^f_r \circ T$ on $\mathbb{R}^2_+$) in `Papers/arxiv_1904_02626/Comparison.lean`.

---

### 2. Multiplicity Symbol in Proposition 1.1(c) and (d) (`main.tex`, lines 147–148)

- **Compiled statement**: Proposition 1.1(c) states that $\mathrm{Dmg}^{\backslash\backslash}(H_r(\mathbb{X}))$ equals $\rho^f_r$ restricted to $\mathbb{R}^2_+$, and Proposition 1.1(d) states that $\mathrm{Dmg}^{//}(H_r(\mathbb{X}))$ equals $\rho^f_{r - 1} \cdot T$ restricted to $\mathbb{R}^2_+$.
- **Mathematical analysis**: As noted in the abstract (`main.tex`, line 110), the introduction (`main.tex`, lines 134–135), and Section 3 (`main.tex`, lines 358 and 360), the closed-open and open-closed persistence diagrams correspond to the second Burghelea–Haller multiplicity $\gamma^f_r$ (associated to the transition-kernel family $\mathbb{T}_r$), not $\rho^f_r = \delta^f_r$. On the compact Y-shaped pitchfork graph (`PitchforkSpace`) with height `pitchforkHeight` at $r = 0$ and $p = (0, 1) \in \mathbb{R}^2_+$, $\mathcal{B}^{c,o}_0 = \{(0, 1)\}$ while $\mathcal{B}^c_0 = \{(-1, 1)\}$, so $\mathrm{Dmg}^{\backslash\backslash}(H_0(\mathbb{X}))(0, 1) = 1 \ne 0 = \delta^f_0(0, 1)$. Dually, for `splitHeight` at $r = 0$ and $p = (-1, 0) \in \mathbb{R}^2_+$, $\mathcal{B}^{o,c}_0 = \{(-1, 0)\}$, so $\mathrm{Dmg}^{//}(H_0(\mathbb{X}))(-1, 0) = 1 \ne 0 = (\delta^f_{-1} \circ T)(-1, 0)$. In positive degree $r = 3$ on $S^2$ (`sphereHeight 2`) at $p = (-1, 1) \in \mathbb{R}^2_+$, $\mathcal{B}^{o,c}_3 = \emptyset$ whereas $\mathcal{B}^o_1 = \{(-1, 1)\}$, giving $\mathrm{Dmg}^{//}(H_3(\mathbb{X}))(-1, 1) = 0 \ne 1 = (\delta^f_2 \circ T)(-1, 1)$.
- **Formal counterexamples**: `Papers.arxiv_1904_02626.counterexample_prop1_1_c_pitchfork`, `Papers.arxiv_1904_02626.counterexample_prop1_1_d_split`, and `Papers.arxiv_1904_02626.counterexample_prop1_1_d_sphereTwo` (positive degree $r = 3$ on $S^2$) in `Papers/arxiv_1904_02626/Counterexamples.lean`.
- **Amended theorems**: `Papers.arxiv_1904_02626.eqOn_cskmDgmClosedOpen_bhGamma` ($\mathrm{Dgm}^{\backslash\backslash}(H_r(\mathbb{X})) = \gamma^f_r$ on $\mathbb{R}^2_+$) and `Papers.arxiv_1904_02626.eqOn_cskmDgmOpenClosed_bhGamma_comp_diagSwap` ($\mathrm{Dgm}^{//}(H_r(\mathbb{X})) = \gamma^f_r \circ T$ on $\mathbb{R}^2_+$) in `Papers/arxiv_1904_02626/Comparison.lean`.

---

### 3. Box-Quotient Identification and Degree Index in Proposition 1.2(C) and (D) (`main.tex`, lines 157–158)

- **Compiled statement**: For $a < b < c < d$, Proposition 1.2(C) states $\mu^{//}_{H_{r - 1}}([a, b] \times [c, d]) = \dim \mathbb{F}_r((c, d] \times [a, b))$, and Proposition 1.2(D) states $\mu^{\vee}_{H_r}([a, b] \times [c, d]) = \dim \mathbb{F}_r((c, d] \times [a, b))$.
- **Mathematical analysis**: By Equations (3), (5), (6), and (12) (`main.tex`, lines 249, 267, 306–310, 339–342), the below-diagonal intersection box quotient $\dim \mathbb{F}_r((c, d] \times [a, b))$ counts open $(r - 1)$-barcodes $I \in \mathcal{B}^o_{r - 1}$ with $[b, c] \subseteq I \subseteq (a, d)$ and therefore equals $\mu^{\vee}_{H_{r - 1}}([a, b] \times [c, d])$. Shifting degree by $+1$ yields $\mu^{\vee}_{H_r}([a, b] \times [c, d]) = \dim \mathbb{F}_{r + 1}((c, d] \times [a, b))$, while the open-closed box measure $\mu^{//}_{H_r}([a, b] \times [c, d])$ instead equals the below-diagonal kernel box quotient $\dim \mathbb{T}_r([c, d) \times [a, b))$. On $S^2$ (`sphereHeight 2`) with $a = -2 < b = 0 < c = 1/2 < d = 2$:
  - At positive degree $r = 2$ (where $r - 1 = 1 > 0$), $\mu^{//}_{H_1}([-2, 0] \times [1/2, 2]) = 0$ whereas $\dim \mathbb{F}_2((1/2, 2] \times [-2, 0)) = 1$; conversely, on `splitHeight` at $r = 1$ with $a = -2 < b = -1/2 < c = -1/4 < d = 1/2$, $\mu^{//}_{H_0}([-2, -1/2] \times [-1/4, 1/2]) = 1$ whereas $\dim \mathbb{F}_1((-1/4, 1/2] \times [-2, -1/2)) = 0$.
  - At positive degree $r = 1$, $\mu^{\vee}_{H_1}([-2, 0] \times [1/2, 2]) = 1$ whereas $\dim \mathbb{F}_1((1/2, 2] \times [-2, 0)) = 0$.
- **Formal counterexamples**: `Papers.arxiv_1904_02626.counterexample_prop1_2_C_sphereTwo` (positive degree $r = 2$), `Papers.arxiv_1904_02626.counterexample_prop1_2_C_split` (degree $r = 1$), and `Papers.arxiv_1904_02626.counterexample_prop1_2_D_sphereTwo` (positive degree $r = 1$) in `Papers/arxiv_1904_02626/Counterexamples.lean`.
- **Amended theorems**: `Papers.arxiv_1904_02626.cskmMuOpenClosed_eq_finrank_bhTLowerBoxQuot`, `Papers.arxiv_1904_02626.cskmMuOpen_eq_finrank_bhFBoxQuot`, and `Papers.arxiv_1904_02626.cskmMuOpen_sub_one_eq_finrank_bhFBoxQuot` in `Papers/arxiv_1904_02626/Comparison.lean`.

---

### 4. Boundary Inequalities for Box Measures in Equation (1) (`main.tex`, lines 208–210)

- **Compiled statement**: For $R = [a, b] \times [c, d]$ with $-\infty \le a < b < c < d \le \infty$, lines 208–210 of Equation (1) write:
  $$\mu^{c,o}_{H_r}(R) = \#\{I \in \mathcal{B}^{c,o}_r \mid a < l(I) \le b,\; c \le r(I) < d\},$$
  $$\mu^o_{H_r}(R) = \#\{I \in \mathcal{B}^o_r \mid a < l(I) < b,\; c < r(I) < d\},$$
  $$\mu^{o,c}_{H_r}(R) = \#\{I \in \mathcal{B}^{o,c}_r \mid a < l(I) \le b,\; c \le r(I) < d\}.$$
- **Mathematical analysis**: Under the Carlsson–de Silva–Kališnik–Morozov definition (`[CSKM]`), the box measure $\mu(R)$ counts decorated intervals $I$ satisfying $[b, c] \subseteq I \subseteq (a, d)$. Because every interval $I$ in $\mathcal{B}^{c,o}_r$, $\mathcal{B}^o_r$, and $\mathcal{B}^{o,c}_r$ satisfies $l(I) < r(I)$, the condition $[b, c] \subseteq I \subseteq (a, d)$ translates to $a < l(I) \le b$ and $c < r(I) \le d$ for $I = [l(I), r(I)) \in \mathcal{B}^{c,o}_r$; $a \le l(I) < b$ and $c < r(I) \le d$ for $I = (l(I), r(I)) \in \mathcal{B}^o_r$; and $a \le l(I) < b$ and $c \le r(I) < d$ for $I = (l(I), r(I)] \in \mathcal{B}^{o,c}_r$. Whenever a critical value lies on the outer or inner boundary of $R$ (with strict $a < b < c < d$), the printed inequalities in lines 208–210 differ from both $[b, c] \subseteq I \subseteq (a, d)$ and the Burghelea–Haller box-quotient dimensions:
  - On `pitchforkHeight` at $r = 0$ with $a = -1 < b = 0 < c = 1/2 < d = 1$, the bar $[0, 1) \in \mathcal{B}^{c,o}_0$ satisfies $[0, 1/2] \subseteq [0, 1) \subseteq (-1, 1)$ and $\dim \mathbb{T}_0((-1, 0] \times (1/2, 1]) = 1$, whereas $r(I) < d = 1$ fails so the printed count is $0$.
  - On `sphereHeight 2` at positive degree $r = 1$ with $a = -1 < b = -1/2 < c = 1/2 < d = 1$, the bar $(-1, 1) \in \mathcal{B}^o_1$ satisfies $[-1/2, 1/2] \subseteq (-1, 1) \subseteq (-1, 1)$ and $\dim \mathbb{F}_2((1/2, 1] \times [-1, -1/2)) = 1$, whereas $a < l(I)$ and $r(I) < d$ fail so the printed count is $0$.
  - On `splitHeight` at $r = 0$ with $a = -1 < b = -1/2 < c = 0 < d = 1$, the bar $(-1, 0] \in \mathcal{B}^{o,c}_0$ satisfies $[-1/2, 0] \subseteq (-1, 0] \subseteq (-1, 1)$ and $\dim \mathbb{T}_0([0, 1) \times [-1, -1/2)) = 1$, whereas $a < l(I)$ fails so the printed count is $0$.
- **Formal counterexamples**: `Papers.arxiv_1904_02626.counterexample_eq1_closedOpen_pitchfork`, `Papers.arxiv_1904_02626.counterexample_eq1_open_sphereTwo` (positive degree $r = 1$ on $S^2$), and `Papers.arxiv_1904_02626.counterexample_eq1_openClosed_split` in `Papers/arxiv_1904_02626/Counterexamples.lean`.
- **Amended theorems**: `Papers.arxiv_1904_02626.cskmMuClosedOpen_eq_card_Icc_subset_Ioo`, `Papers.arxiv_1904_02626.cskmMuOpen_eq_card_Icc_subset_Ioo`, and `Papers.arxiv_1904_02626.cskmMuOpenClosed_eq_card_Icc_subset_Ioo` (together with `EReal` extensions and regular-endpoint agreement theorems `cskmMuClosedOpenPrinted_eq_cskmMuClosedOpen`, `cskmMuOpenPrinted_eq_cskmMuOpen`, and `cskmMuOpenClosedPrinted_eq_cskmMuOpenClosed`) in `Papers/arxiv_1904_02626/Comparison.lean`.

---

### 5. Strict Endpoint Bounds in Equation (6) (`main.tex`, lines 306–310)

- **Compiled statement**: For $a > b$, Equation (6) expresses $\dim \mathbb{F}_r(a, b)$ as the two-row sum of $\#\{I \in \mathcal{B}^c_r \mid l(I) \le a,\, r(I) \ge b\}$ and $\#\{I \in \mathcal{B}^o_{r - 1} \mid b < l(I) < r(I) < a\}$.
- **Mathematical analysis**: Combining the sublevel and superlevel image decompositions (`main.tex`, lines 284–286 and 297–300), an open $(r - 1)$-barcode $I = (l(I), r(I))$ with $l(I) < r(I)$ contributes to $\mathbb{F}_r(a, b) = \mathbb{I}_a(r) \cap \mathbb{I}^b(r)$ if and only if $(l(I), r(I)) \subseteq (-\infty, a) \cap (b, \infty) = (b, a)$, which is equivalent to the non-strict inequalities $b \le l(I)$ and $r(I) \le a$ (and is needed to derive Equation (7) on line 313 via shrinking boxes around $(a, b)$). On $S^2$ (`sphereHeight 2`) at positive degree $r = 2$ with $a = 1 > b = -1$, both $f^{-1}(-\infty, 1]$ and $f^{-1}[-1, \infty)$ equal $S^2$, so $\dim \mathbb{F}_2(1, -1) = \dim H_2(S^2; k) = 1$, accounted for by $(-1, 1) \in \mathcal{B}^o_1$ under $-1 \le l(I)$ and $r(I) \le 1$; under the strict condition $-1 < l(I) < r(I) < 1$, both summands vanish ($0 + 0 = 0$).
- **Formal counterexample**: `Papers.arxiv_1904_02626.counterexample_eq6_sphereTwo` (positive degree $r = 2$ on $S^2$) in `Papers/arxiv_1904_02626/Counterexamples.lean`.
- **Amended theorems**: `Papers.arxiv_1904_02626.bhFDim_eq_gridBarcodes` in `Papers/arxiv_1904_02626/LevelsetPyramid.lean` and `Papers.arxiv_1904_02626.bhFDim_eq_cskmBarcodes` (with `cskmOpenBarcodes_filter_Ioo_subset_Ioo`) in `Papers/arxiv_1904_02626/Comparison.lean`.

---

### 6. Barcode Family in Equations (11) and (13) (`main.tex`, lines 334 and 345)

- **Compiled statement**: For $a < b$, Equation (11) writes $\gamma^f_r(a, b) = \#\{I = [a, b) \in \mathcal{B}^o_{r - 1} \mid l(I) = a,\, r(I) = b\}$; for $a > b$, Equation (13) writes $\gamma^f_r(a, b) = \#\{I = [a, b] \in \mathcal{B}^o_{r - 1} \mid l(I) = b,\, r(I) = a\}$.
- **Mathematical analysis**: Equation (11) is the shrinking-box multiplicity derived from Equation (10) (`main.tex`, line 330: $\dim \mathbb{T}_{a, b}(r) = \#\{I \in \mathcal{B}^{c,o}_r \mid l(I) \le a < r(I) \le b\}$ for $a < b$), and Equation (13) is the shrinking-box multiplicity derived from Equation (12) (`main.tex`, line 340: $\dim \mathbb{T}^{a, b}(r) = \#\{I \in \mathcal{B}^{o,c}_r \mid b \le l(I) < a \le r(I)\}$ for $a > b$). Accordingly, Equation (11) counts half-open bars in $\mathcal{B}^{c,o}_r$ (matching the notation $I = [a, b)$ printed on line 334), and Equation (13) counts half-open bars in $\mathcal{B}^{o,c}_r$, rather than open $(r - 1)$-bars in $\mathcal{B}^o_{r - 1}$:
  - For $a < b$ (Equation (11)): on `pitchforkHeight` at $r = 0$ and $(a, b) = (0, 1)$, $\gamma^f_0(0, 1) = 1$ whereas $\#\{I \in \mathcal{B}^o_{-1} \mid l(I) = 0,\, r(I) = 1\} = 0$; at positive degree $r = 2$ on `sphereHeight 2` with $(a, b) = (-1, 1)$, $\gamma^f_2(-1, 1) = 0$ whereas $\#\{I \in \mathcal{B}^o_1 \mid l(I) = -1,\, r(I) = 1\} = 1$.
  - For $a > b$ (Equation (13)): on `splitHeight` at $r = 0$ and $(a, b) = (0, -1)$, $\gamma^f_0(0, -1) = 1$ whereas $\#\{I \in \mathcal{B}^o_{-1} \mid l(I) = -1,\, r(I) = 0\} = 0$; at positive degree $r = 2$ on `sphereHeight 2` with $(a, b) = (1, -1)$, $\gamma^f_2(1, -1) = 0$ whereas $\#\{I \in \mathcal{B}^o_1 \mid l(I) = -1,\, r(I) = 1\} = 1$.
- **Formal counterexamples**: `Papers.arxiv_1904_02626.counterexample_eq11_pitchfork`, `Papers.arxiv_1904_02626.counterexample_eq11_sphereTwo` (positive degree $r = 2$), `Papers.arxiv_1904_02626.counterexample_eq13_split`, and `Papers.arxiv_1904_02626.counterexample_eq13_sphereTwo` (positive degree $r = 2$) in `Papers/arxiv_1904_02626/Counterexamples.lean`.
- **Amended theorems**: `Papers.arxiv_1904_02626.bhGamma_eq_count_gridClosedOpenBarcodes_of_lt` and `Papers.arxiv_1904_02626.bhGamma_eq_count_gridOpenClosedBarcodes_of_gt` in `Papers/arxiv_1904_02626/LevelsetPyramid.lean`, and `Papers.arxiv_1904_02626.bhGamma_eq_count_cskmClosedOpenBarcodes_of_lt` and `Papers.arxiv_1904_02626.bhGamma_eq_count_cskmOpenClosedBarcodes_of_gt` in `Papers/arxiv_1904_02626/Comparison.lean`.

## Source & Attribution

- **Title**: *Comparison between "Parametrized homology via zigzag persistence" and "Refined homology in the presence of a real-valued continuous function"*
- **Author(s)**: Dan Burghelea
- **Copyright**: Copyright © 2019 Dan Burghelea (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1904.02626 (`arXiv:1904.02626v2`); arXiv math.AT (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, equations `(1)`–`(13)`, and comparison propositions (`Proposition 1.1` and `Proposition 1.2`, together with the level-set Mayer–Vietoris pyramid and zigzag interval decomposition theory recalled in Section 2 from `[BD11]`, `[BH]`, `[B]`, and `[CSKM]`) in `arXiv:1904.02626v2` are formalized inside `namespace Papers.arxiv_1904_02626` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved hypotheses:

- **Canonical carriers**: Singular homology is built directly on `AlgebraicTopology.singularHomologyFunctor` (`Mathlib`) and the singular Mayer–Vietoris connecting homomorphism `TopCat.mayerVietorisδ` (`TauCeti`), extended to $\mathbb{Z}$-graded singular homology `zSingularHomology` (`0` in negative degrees) so degree-shifted `(r - 1)` and `(r + 1)` identities hold uniformly for all $r \in \mathbb{Z}$. Zigzag persistence representations and Krull–Schmidt interval decompositions are built directly on `TauCeti.OrientedPathQuiver` and `TauCeti.QuiverRep`.
- **Topological tameness setting**: Following Section 1 (`main.tex`, lines 118–131, compact / finite-critical-grid setting where supports are finite), `IsCriticalGrid k f s` and the typeclass `IsHomologicallyTame k f` capture continuous maps $f : X \to \mathbb{R}$ admitting a finite critical grid of open level bands with finite-dimensional singular homology and stable off-grid closed sublevel/superlevel inclusions, instantiated on concrete compact intervals, spheres $S^1$ and $S^2$, planar merge/split graphs, and disjoint unions.
- **Informal closing prose**: Lines 162–165 of `main.tex` briefly remark in prose that bottleneck stability and Alexander duality in `[CSKM]` follow from stability and Poincaré duality in `[BH]` and `[B]` without stating definitions or theorems in this note; all mathematical definitions, equations, and propositions stated in Sections 1–3 are formalized in full.
- **Source formula discrepancies**: Six compiled index, symbol, and boundary-inequality discrepancies in Propositions `1.1(b)–(d)`, `1.2(C)–(D)`, and Equations `(1)`, `(6)`, `(11)`, and `(13)` are documented in `## Formalization Notes`, accompanied by compiling singular-homology counterexamples in `Counterexamples.lean` and proved amended theorems in `Comparison.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1904_02626/BoxAlgebra.lean` | Planar diagonal swap $T(x, y) = (y, x)$ (`diagSwap`), `upperHalfPlane`, abstract intersection and kernel box quotients (`intersectionBoxQuot`, `kernelBoxQuot`), four-corner alternating dimension formulas, and positive-radius germ stabilization. |
| `Papers/arxiv_1904_02626/GradedHomology.lean` | $\mathbb{Z}$-graded singular homology (`zSingularHomology`), functorial maps, homotopy invariance, and uniform $\mathbb{Z}$-graded Mayer–Vietoris exactness (`zMayerVietorisSubspaceDelta`). |
| `Papers/arxiv_1904_02626/BurgheleaHaller.lean` | Closed sublevel/superlevel sets, BH image submodules $\mathbb{I}_a(r), \mathbb{I}^b(r)$, intersection submodules $\mathbb{F}_r(a, b)$ (`bhFSubmodule`, `bhFDim`), transition kernels $\mathbb{T}_r(a, b)$ (`bhSublevelKer`, `bhSuperlevelKer`, `bhTDim`), box quotients (`bhFBoxQuot`, `bhTUpperBoxQuot`, `bhTLowerBoxQuot`), Equations `(3)`–`(5)`, and germ multiplicities $\delta^f_r$ (`bhDelta`) and $\gamma^f_r$ (`bhGamma`). |
| `Papers/arxiv_1904_02626/SpaceModels.lean` | Concrete real-valued spaces (`iccHeight`, `sphereHeight 1`, `sphereHeight 2`, `pitchforkHeight`, `splitHeight`), contractibility of level sets, and singular Betti dimensions. |
| `Papers/arxiv_1904_02626/TameGrid.lean` | Open-interval Mayer–Vietoris pyramid (`pyramidBand`, `pyramidDiamondDelta`), `IsCriticalGrid`, `IsHomologicallyTame`, and top-row homology dimension bridges. |
| `Papers/arxiv_1904_02626/ZigzagDecomposition.lean` | `mkZigzagRep`, `ZigzagIntervalBasis`, `zigzagBarcode`, and unidirectional forward/backward rank and kernel readouts on `TauCeti.OrientedPathQuiver`. |
| `Papers/arxiv_1904_02626/DiamondExactness.lean` | Six-term Mayer–Vietoris diamond exactness predicate (`MVDiamondExact`), rank/kernel/intersection dimension identities, and open subspace covers (`subspaceMVDiamondExact`). |
| `Papers/arxiv_1904_02626/ZigzagDiamond.lean` | Orientation flip `zigzagFlipDir`, `ZigzagPeakDiamond`, and subspace/singleton multiplicity reflection lemmas. |
| `Papers/arxiv_1904_02626/DiamondBasis.lean` | Explicit peak interval basis lift across a Mayer–Vietoris diamond and exact barcode reflection formula (`ZigzagPeakDiamond.zigzagBarcode_peakRep_eq`). |
| `Papers/arxiv_1904_02626/StaircasePath.lean` | Monotone NE staircase paths (`StaircasePath`, `botStaircase`, `topStaircase`), step tags, area, and valley flips. |
| `Papers/arxiv_1904_02626/PyramidStaircase.lean` | `pyramidZigzagRep`, valley Mayer–Vietoris diamonds, grid CSKM barcode multisets (`grid*Barcodes`), and `topStaircase` homological readouts. |
| `Papers/arxiv_1904_02626/LevelsetSweep.lean` | Path-invariant barcode mapper (`staircaseBarCount`) and induction from `botStaircase` to `topStaircase`. |
| `Papers/arxiv_1904_02626/LevelsetPyramid.lean` | Grid-level barcode dimension formulas, shrinking-box multiplicity theorems, and critical-grid independence (`grid*Barcodes_eq_of_isCriticalGrid`). |
| `Papers/arxiv_1904_02626/Comparison.lean` | Grid-free CSKM barcodes (`cskm*Barcodes`), finite support, persistence diagrams (`cskmDgm*`), finite and `EReal`-extended box measures (`cskmMu*`, `cskmMu*EReal`), and Propositions `1.1` and `1.2`. |
| `Papers/arxiv_1904_02626/ConcreteBarcodes.lean` | `IsHomologicallyTame` instances and exact CSKM barcode multisets on all concrete height models. |
| `Papers/arxiv_1904_02626/Counterexamples.lean` | Compiling genuine-carrier counterexamples for all six items in `## Formalization Notes`, disjoint-union barcode additivity, and joint non-vacuity on `CombinedModelSpace`. |

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Key Lean declarations (`Papers.arxiv_1904_02626`) |
|:--- |:--- |
| Finite support of $\delta^f_r, \gamma^f_r$ (lines 129–130) | `finite_support_bhDelta`, `finite_support_bhGamma` |
| Proposition 1.1(a)–(d) (lines 143–152, 354–360) | `eqOn_cskmDgmClosed_bhDelta`, `eqOn_cskmDgmOpen_bhDelta_comp_diagSwap` (and `eqOn_cskmDgmOpen_sub_one_bhDelta_comp_diagSwap`), `eqOn_cskmDgmClosedOpen_bhGamma`, `eqOn_cskmDgmOpenClosed_bhGamma_comp_diagSwap` |
| Proposition 1.2(A)–(D) (lines 153–160, 352–360) | `cskmMuClosed_eq_finrank_bhFBoxQuot`, `cskmMuClosedOpen_eq_finrank_bhTUpperBoxQuot`, `cskmMuOpenClosed_eq_finrank_bhTLowerBoxQuot`, `cskmMuOpen_eq_finrank_bhFBoxQuot` (and `cskmMuOpen_sub_one_eq_finrank_bhFBoxQuot`) |
| CSKM barcodes $\mathcal{B}^c_r, \mathcal{B}^o_r, \mathcal{B}^{c,o}_r, \mathcal{B}^{o,c}_r$ (lines 184–192) | `cskmClosedBarcodes`, `cskmOpenBarcodes`, `cskmClosedOpenBarcodes`, `cskmOpenClosedBarcodes` |
| CSKM box measures & Equation `(1)` (`-\infty \le a < b < c < d \le +\infty`, lines 195–212) | `cskmMuClosed`, `cskmMuClosedOpen`, `cskmMuOpen`, `cskmMuOpenClosed`, `cskmMu*EReal`, `cskmMu*_eq_card_Icc_subset_Ioo`, `cskmMu*EReal_eq_card_Icc_subset_erealOpenInterval`, `cskmMu*Printed` |
| CSKM persistence diagrams, Equation `(2)` (lines 216–223) | `cskmDgmClosed`, `cskmDgmClosedOpen`, `cskmDgmOpen`, `cskmDgmOpenClosed`, `finite_support_cskmDgm*` |
| BH submodules, box quotients & Equations `(3)`–`(5)` (lines 229–268) | `bhSublevelImage`, `bhSuperlevelImage`, `bhFSubmodule`, `bhFDim`, `bhSublevelKer`, `bhSuperlevelKer`, `bhTDim`, `bhFBoxQuot`, `bhTUpperBoxQuot`, `bhTLowerBoxQuot`, `cast_finrank_bhFBoxQuot`, `cast_finrank_bhTUpperBoxQuot`, `cast_finrank_bhTLowerBoxQuot` |
| Sublevel/superlevel & $\mathbb{I}_a, \mathbb{I}^a$ barcode formulas (lines 274–302) | `finrank_sublevel_eq_cskmBarcodes`, `finrank_bhSublevelImage_eq_cskmBarcodes`, `finrank_superlevel_eq_cskmBarcodes`, `finrank_bhSuperlevelImage_eq_cskmBarcodes` |
| Equations `(6)`–`(13)` (lines 305–348) | `bhFDim_eq_cskmBarcodes`, `bhDelta_eq_count_cskmOpenBarcodes_of_gt`, `bhFDim_eq_cskmClosedBarcodes_of_le`, `bhDelta_eq_count_cskmClosedBarcodes_of_le`, `bhTDim_eq_cskmClosedOpenBarcodes_of_le`, `bhGamma_eq_count_cskmClosedOpenBarcodes_of_lt`, `bhTDim_eq_cskmOpenClosedBarcodes_of_ge`, `bhGamma_eq_count_cskmOpenClosedBarcodes_of_gt` |
