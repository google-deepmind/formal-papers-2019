# Proof of a Conjecture of Wiegold for nilpotent Lie algebras (`arXiv:1901.09540v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Alexander Skutin's paper *Proof of a Conjecture of Wiegold for nilpotent Lie algebras* (`arXiv:1901.09540v2`).

## Overview & Scope

Every definition, lemma, theorem, remark, and conjecture in `main.tex` (`arXiv:1901.09540v2`) is formalized inside `namespace Papers.arxiv_1901_09540` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Breadth & derived dimension** (`Papers/arxiv_1901_09540/Defs.lean`): relative breadth $b_{\mathfrak{h}}(x) = \dim \mathfrak{h} - \dim C_{\mathfrak{h}}(x)$, global breadth $b(x) = b_{\mathfrak{g}}(x)$, their $\mathbb{N}_\infty$-valued extensions to arbitrary-dimensional Lie algebras, and $\dim [\mathfrak{g}, \mathfrak{g}]$.
- **Structural properties of nilpotent Lie algebras** (`Papers/arxiv_1901_09540/Nilpotent.lean`): finite-dimensionality of finitely generated subalgebras, existence of codimension-$1$ ideals containing any proper subalgebra, $\dim (\mathfrak{g}/[\mathfrak{g},\mathfrak{g}]) \ge 2$ when $\mathfrak{g}$ is non-abelian, avoidance over infinite fields, and codimension-$1$ ideal pencils over finite fields.
- **Main lemmas** (`Papers/arxiv_1901_09540/MainLemmas.lean`): Lemma 2.1 (subalgebra coverings over finite fields of sizes $|\mathbb{F}|$ and $|\mathbb{F}| + 1$), Lemma 2.2 (central subalgebra of codimension $2$ implies $\dim \mathfrak{g}' \le 1$), Lemma 2.3 (parts 1 and 2, with the codimension-$1$ hypothesis on $\mathfrak{h}$ made explicit), and Lemma 2.4 ($\dim \mathfrak{g}' \le b(x) + \dim \mathfrak{h}'$ for $x \in \mathfrak{g} \setminus \mathfrak{h}$).
- **Finite-dimensional reduction** (`Papers/arxiv_1901_09540/FiniteReduction.lean`): reduction from arbitrary-dimensional nilpotent Lie algebras to finitely generated finite-dimensional subalgebras preserving lower bounds on $\dim [\mathfrak{g}, \mathfrak{g}]$, properness of finitely many subalgebras, and generating sets of bounded breadth.
- **Finite-field theorems** (`Papers/arxiv_1901_09540/FiniteFieldTheorems.lean`): Theorem 5.1 (inductive bound $\dim \mathfrak{g}' \le \frac{(n-1)(n-2)}{2} + k$ under $|\mathbb{F}|$-subalgebra covering of $\{x \mid b(x) \ge n\}$ and generation by $\{x \mid b(x) \le k\}$, with properness of the covering subalgebras made explicit), Theorem 1.3 (the $\mathbb{F}_2$ two-subalgebra covering theorem when one subalgebra has codimension $\ge 2$), and Remark 5.1 (deducing Theorem 1.2 from Theorem 5.1).
- **Main theorems & conjectures** (`Papers/arxiv_1901_09540/MainTheorems.lean`): Theorem 1.1 (infinite-field covering theorem), Theorem 1.2 (finite-field $\mathbb{F} \ne \mathbb{F}_2$ covering theorem), Conjecture 1.1 (`WiegoldPGroupConjecture`, stated in Section 1 as background context for finite $p$-groups), Conjecture 1.2 (`WiegoldNilpotentLieConjecture`), and `wiegoldNilpotentLieConjecture_holds` confirming Conjecture 1.2 over every field $\mathbb{F}$.
- **Counterexamples for formalization notes** (`Papers/arxiv_1901_09540/Counterexamples.lean`): concrete counterexamples on $\mathfrak{h}_3(\mathbb{F}) \times \mathfrak{h}_3(\mathbb{F})$ demonstrating the necessity of the omitted hypotheses in Lemma 2.3 and Theorem 5.1; see `## Formalization Notes`.

## Module Map

- `Papers/arxiv_1901_09540.lean` — barrel export importing all modules below.
- `Papers/arxiv_1901_09540/Defs.lean` — breadth `b_H(x)`, `b(x)`, centralizers, and derived dimension.
- `Papers/arxiv_1901_09540/Nilpotent.lean` — nilpotent Lie algebra structure, codimension-$1$ ideals, and pencil existence.
- `Papers/arxiv_1901_09540/MainLemmas.lean` — Section 2 (Lemmas 2.1, 2.2, 2.3, and 2.4).
- `Papers/arxiv_1901_09540/FiniteReduction.lean` — reduction from arbitrary-dimensional nilpotent Lie algebras to finite-dimensional subalgebras.
- `Papers/arxiv_1901_09540/FiniteFieldTheorems.lean` — Section 5 (Theorem 5.1, Theorem 1.3, and Remark 5.1).
- `Papers/arxiv_1901_09540/MainTheorems.lean` — Section 1, Section 3, and Section 4 (Theorems 1.1 and 1.2, Conjectures 1.1 and 1.2, and proof of Conjecture 1.2).
- `Papers/arxiv_1901_09540/Counterexamples.lean` — concrete Heisenberg-product counterexamples for `## Formalization Notes`.

## Formalization Notes

Mathematical discrepancies identified in `main.tex` (*Proof of a Conjecture of Wiegold for nilpotent Lie algebras*, Alexander Skutin, `arXiv:1901.09540v2`) during formalization:

### 1. Omitted codimension-`1` hypothesis in Lemma 2.3 (`main.tex`, Section 2, lines 101–116)

- **Compiled statement**: Lemma 2.3 states that for an arbitrary ideal $\mathfrak{h}$ of a finite-dimensional nilpotent Lie algebra $\mathfrak{g}$ and the ideal $\mathfrak{f}$ generated by $\{g \in \mathfrak{h} \mid b_{\mathfrak{h}}(g) = b(g)\}$, (1) $\mathfrak{f} = \mathfrak{h} \implies \mathfrak{g}' = \mathfrak{h}'$, and (2) $\operatorname{codim}_{\mathfrak{h}}(\mathfrak{f}) \le 1 \implies \operatorname{codim}_{\mathfrak{g}'}(\mathfrak{h}') \le 1$.
- **Mathematical issue**: The proof (`main.tex`, line 114) assumes $\dim(\mathfrak{g}/\mathfrak{h}) = 1$ ("then $\pi(\mathfrak{f}) = \pi(\mathfrak{h})$ is the central Lie subalgebra of $\pi(\mathfrak{g})$ of codimension $1$" and "of codimension at most $2$"). Without $\dim(\mathfrak{g}/\mathfrak{h}) = 1$, both conclusions fail.
- **Counterexample (`Papers/arxiv_1901_09540/Counterexamples.lean`, `counterexample_lemma_two_three`)**: Over any field $\mathbb{F}$, take $\mathfrak{g} = \mathfrak{h}_3(\mathbb{F}) \times \mathfrak{h}_3(\mathbb{F})$ (the direct product of two 3-dimensional Heisenberg Lie algebras, finite-dimensional and 2-step nilpotent) and $\mathfrak{h} = Z(\mathfrak{g})$ (its 2-dimensional central ideal, which has codimension $4 \ne 1$ in $\mathfrak{g}$). For every $u \in \mathfrak{h}$, $[u, \mathfrak{h}] = 0$ and $[u, \mathfrak{g}] = 0$, so $b_{\mathfrak{h}}(u) = 0 = b(u)$ and hence $\mathfrak{f} = \mathfrak{h}$ ($\operatorname{codim}_{\mathfrak{h}}(\mathfrak{f}) = 0 \le 1$). However, $\mathfrak{h}' = 0$ ($\dim \mathfrak{h}' = 0$) whereas $\mathfrak{g}' = Z(\mathfrak{g})$ has $\dim \mathfrak{g}' = 2$, giving a counterexample to both parts (1) and (2).
- **Amended formalization (`Papers/arxiv_1901_09540/MainLemmas.lean`)**: `derivedSeries_eq_of_breadth_ideal_eq_top` and `finrank_derivedSeries_le_succ_of_breadth_ideal_codim_le_one` include `hh_codim : Module.finrank F (g ⧸ h.toSubmodule) = 1`.

### 2. Omitted properness hypothesis in Theorem 5.1 (`main.tex`, Section 5, lines 149–163)

- **Compiled statement**: Condition (1) of Theorem 5.1 states that "The set of all elements of the breadth at least $n$ can be covered by $|\mathbb{F}|$ subalgebras of $\mathfrak{g}$", omitting the requirement that those subalgebras be proper.
- **Mathematical issue**: The proof (`main.tex`, line 167) immediately assumes the covering subalgebras $\mathfrak{h}_1, \mathfrak{h}_2, \ldots, \mathfrak{h}_{|\mathbb{F}|}$ are proper ("Let the proper subalgebras $\mathfrak{h}_1, \mathfrak{h}_2, \ldots, \mathfrak{h}_{|\mathbb{F}|}$ cover all the elements of breadth at least $n$"). Without properness, taking $\mathfrak{h}_1 = \mathfrak{g}$ trivially covers $\{x \in \mathfrak{g} \mid b(x) \ge n\}$ for every $n$ and every $\mathfrak{g}$.
- **Counterexample (`Papers/arxiv_1901_09540/Counterexamples.lean`, `counterexample_theorem_five_one`)**: Take $\mathbb{F} = \mathbb{F}_2$, $\mathfrak{g} = \mathfrak{h}_3(\mathbb{F}_2) \times \mathfrak{h}_3(\mathbb{F}_2)$, and $n = 1$, $k = 1$ ($n \le k + 1$). Covering $\{x \in \mathfrak{g} \mid b(x) \ge 1\}$ by the $|\mathbb{F}_2| = 2$ non-proper subalgebras $\mathfrak{h}_1 = \mathfrak{g}$ and $\mathfrak{h}_2 = \mathfrak{g}$ satisfies (1), and the four canonical generators $(x_1, 0), (y_1, 0), (0, x_2), (0, y_2)$ each have breadth $1 \le k = 1$ and generate $\mathfrak{g}$, satisfying (2). Yet $\dim \mathfrak{g}' = 2 > \frac{(1-1)(1-2)}{2} + 1 = 1$.
- **Amended formalization (`Papers/arxiv_1901_09540/FiniteFieldTheorems.lean`)**: `finrank_derivedSeries_le_of_card_covering_and_gen` and `derivedDim_le_of_card_covering_and_gen` include `hprop : ∀ i, H i ≠ ⊤`.

## Source & Attribution

- **Title**: Proof of a Conjecture of Wiegold for nilpotent Lie algebras
- **Author / Creator**: Alexander Skutin
- **Retained Copyright Notice**: Copyright © 2019 Alexander Skutin
- **Source Identifier & URL**: `arXiv:1901.09540v2` — https://arxiv.org/abs/1901.09540
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty Disclaimer**: The source work and this adaptation are provided as-is without warranties of any kind (see CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation / Modification Notice**: This directory contains an AI-generated Lean 4 formalization and documentation adapted from the original preprint (`main.tex`).
- **Non-Endorsement Notice**: No endorsement of this formalization by Alexander Skutin or any affiliated institution is implied.
