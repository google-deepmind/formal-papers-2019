# A Syntactic Approach to Continuity of T-Definable Functionals (`arXiv:1904.09794`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chuangjie Xu, *"A syntactic approach to continuity of T-definable
functionals"*, `arXiv:1904.09794` (*Logical Methods in Computer Science*, Vol. 16, Issue 1, 2020,
DOI: `10.23638/LMCS-16(1:22)2020`).

## Formalization Notes

Chuangjie Xu, *"A syntactic approach to continuity of T-definable functionals"*, `arXiv:1904.09794`
(*Logical Methods in Computer Science*, Vol. 16, Issue 1, 2020, DOI: `10.23638/LMCS-16(1:22)2020`).

None.

## Source & Attribution

- **Title**: *A syntactic approach to continuity of T-definable functionals*
- **Author(s)**: Chuangjie Xu
- **Copyright**: Copyright © 2019 Chuangjie Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1904.09794 (`arXiv:1904.09794v4`); DOI: https://doi.org/10.23638/LMCS-16(1:22)2020; Logical Methods in Computer Science, Volume 16, Issue 1 (February 20, 2020) lmcs:5394
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, theorems, and generalizations in `TCont.tex`
(Sections 2–5) are formalized inside `namespace Papers.arxiv_1904_09794` over the canonical
simple-type hierarchy and Gödel's System $\mathrm{T}$ carriers in
`PaperLib.Computability.TypeTheory.SimpleType`,
`PaperLib.Computability.TypeTheory.SystemT`, and
`PaperLib.Computability.TypeTheory.ProductElimination`. All results are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or
conditional conjecture hypotheses.

## Module Map

- `Papers/arxiv_1904_09794.lean`: top-level umbrella exporting all formalization modules.
- `Papers/arxiv_1904_09794/Translation.lean`: Section 2 and Section 5 — the generalized $X$-translation and Baire $\mathrm{b}$-translation of
  Gödel's System $\mathrm{T}$, parametrized logical relation
  $\mathrm{R}_\rho^\alpha$, fundamental lemma, generic sequence $\Omega$, pointwise
  equality $f^{\mathrm{b}}(\Omega)(\alpha) = f(\alpha)$, and the $X =
  \mathbb{N}$ specialization.
- `Papers/arxiv_1904_09794/Continuity.lean`: Section 3 — sequential modulus
  continuity on Baire space and its equivalence with Mathlib's topological `Continuous` on
  `(ℕ → ℕ) → ℕ`, the inductive continuity predicate $\mathrm{C}_\rho$,
  term preservation, continuity of $\Omega$, and
  continuity of every $\mathrm{T}$-definable functional $(\mathbb{N} \to \mathbb{N}) \to
  \mathbb{N}$.
- `Papers/arxiv_1904_09794/Modulus.lean`: Section 4.1 — the bold
  value-and-modulus $\mathbf{b}$-translation, generic sequence $\mathbf{\Omega}$, logical relation
  $\mathbf{R}_\rho^\alpha$, modulus predicate $\mathbf{C}_\rho$, and existence of
  $\mathrm{T}$-definable moduli of continuity in both product-extended and
  pure System $\mathrm{T}$.
- `Papers/arxiv_1904_09794/UniformContinuity.lean`: Section 4.2 — Cantor-space
  restriction, constructive maximum-image lemma, uniform-continuity predicate
  $\mathrm{UC}_\rho$, uniform continuity of Cantor restrictions of $\mathrm{T}$-definable
  functionals, and bounded-fan uniform continuity on
  $\{\alpha : \mathbb{N} \to \mathbb{N} \mid \forall i,\, \alpha_i \le \gamma_i\}$.
- `## Formalization Notes`: formalization notes record (`None.`).

## Related formalizations

- **cj-xu/TContinuity (Agda formalization by Chuangjie Xu)** ([https://github.com/cj-xu/TContinuity](https://github.com/cj-xu/TContinuity)) — Author's original Agda formalization accompanying arXiv:1904.09794 (LMCS 16(1:22), 2020; HTML listing also at https://cj-xu.github.io/agda/TCont/index.html); this Lean 4 package is an independent AI-generated formalization from the paper.
