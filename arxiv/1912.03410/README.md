# Novel Approach to Infinite Products Using Multiplicative Modulus Function

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete formalization in Lean 4 of C. Ganesa Moorthy, *Novel Approach to Infinite Products Using Multiplicative Modulus Function* (`arXiv:1912.03410v1`, 2019), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Novel Approach to Infinite Products Using Multiplicative Modulus Function*
- **Author(s)**: C. Ganesa Moorthy
- **Copyright**: Copyright © 2019 C. Ganesa Moorthy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1912.03410 (`arXiv:1912.03410v1`); arXiv math.GM (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and structural remarks in Sections 1 through 7 of `arXiv:1912.03410v1` under standard Lean axioms:

1. **Sequential Infinite Products & Multiplicative Modulus (Sections 1–2)**: Positive sequential convergence (`HasSeqProd`, `SeqMultipliable`, `seqProd`) excluding `0` and `+∞`, the necessary condition $a_n \to 1$, the Cauchy criterion, bounded-gap block and interleaved subproducts, the multiplicative modulus $\lvert x \rvert_\times = \max\{x, x^{-1}\}$ on $(0, \infty)$, multiplicative positive and negative parts, $m$-absolute convergence (`MAbsMultipliable`), and weighted geometric means of convergent positive sequences.
2. **Rearrangements & Subproducts (Section 3)**: The multiplicative Riemann rearrangement theorem attaining any prescribed $\liminf \alpha$ and $\limsup \beta$ with $0 \leq \alpha \leq \beta \leq \infty$ for conditionally convergent positive infinite products, invariance of limit under arbitrary permutations for $m$-absolutely convergent products, subproducts, and uniform Cauchy convergence of $\prod_{n=0}^\infty a_n^{c_n}$ for $-1 \leq c_n \leq 1$.
3. **Unordered Products (Section 4)**: Unordered convergence over arbitrary index types (`HasUnorderedProd`, `UnorderedMultipliable` built on Mathlib's `HasProd`), Cauchy criterion over disjoint finite sets, factorization into $\{i : a_i > 1\}$ and $\{i : a_i < 1\}$, countability of non-unit factors, equivalence with directed cofinal subnet convergence, and equivalence with iterated double products over partitions of $\mathbb{N}$.
4. **Tests for Convergence (Section 5)**: Comparison tests via $\liminf$ and $\limsup$ of $a_n^{1/t_n}$ for $\sum t_n < \infty$, the Cauchy condensation test for antitone sequences $\geq 1$, alternating infinite products $a_1 a_2^{-1} a_3 a_4^{-1} \cdots$, multiplicative Cesàro and Riesz weighted geometric means of partial products, and an Abel summation-by-parts convergence test.
5. **Matrices, Multiplicability & Power Products (Sections 6–7)**: The multiplicative matrix action $(A * x)_i = \prod_j x_j^{A_{ij}}$ on positive orthants $(0, \infty)^n$, associativity and distributivity laws, a Silverman–Toeplitz regularity theorem for infinite products, convergence of formal power products $\prod_{k=0}^\infty b_k^{x^k}$ on $[-1, 1)$, and $n$-th root asymptotics for Cauchy products of infinite products.

## Section-to-Module Map

| Paper Section | Main Results | Lean Module |
|:--- |:--- |:--- |
| Section 1 (Introduction) | Definition 1.1, Remark 1.2, Theorem 1.3, Remark 1.4 | `Papers/arxiv_1912_03410/Defs.lean` |
| Section 2 (Modulus Function for Multiplication) | Definition 2.1, Lemma 2.2, Definition 2.3, Lemma 2.4, Lemma 2.5 | `Papers/arxiv_1912_03410/Defs.lean` |
| Section 3 (Rearrangements) | Theorem 3.1, Remark 3.2, Theorem 3.3, Definition 3.4, Theorem 3.5, Corollary 3.6 | `Papers/arxiv_1912_03410/Rearrangements.lean` |
| Section 4 (Unordered Products) | Lemma 4.1, Lemma 4.2, Remark 4.3, Theorem 4.4, Remark 4.5 | `Papers/arxiv_1912_03410/UnorderedProducts.lean` |
| Section 5 (Tests for Convergence) | Proposition 5.1, Corollary 5.2, Theorem 5.3, Definition 5.4, Theorem 5.5, Corollary 5.6, Theorem 5.7, Corollary 5.8, Theorem 5.9 | `Papers/arxiv_1912_03410/ConvergenceTests.lean` |
| Section 6 (Matrices and Multiplicability) | Matrix action identities, Proposition 6.1 | `Papers/arxiv_1912_03410/MatricesAndPowerProducts.lean` |
| Section 7 (Power Products) | Definition 7.1, Theorem 7.3, Corollary 7.4, Theorem 7.5 | `Papers/arxiv_1912_03410/MatricesAndPowerProducts.lean` |
| Umbrella Re-export | Public export of all modules | `Papers/arxiv_1912_03410.lean` |
