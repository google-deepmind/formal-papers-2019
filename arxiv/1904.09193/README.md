# Formalization of `arXiv:1904.09193v3`: *Cantor-Bernstein implies Excluded Middle*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Cantor-Bernstein implies Excluded Middle*
- **Author(s)**: Cécilia Pradic, Chad E. Brown
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1904.09193 (`arXiv:1904.09193v3`, submitted 2019-04-19, updated 2022-08-15)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1904_09193/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This package formalizes the mathematical content of `arXiv:1904.09193v3` (`cbemf.tex`, updated 2022-08-15) in Lean 4 (`v4.36.0`, `module` system) under `namespace Papers.arxiv_1904_09193` on Mathlib's `ZFSet.{u}` under standard Lean axioms, **without using `Classical.choice`** (every theorem and lemma carries `@[constructive_zf]` and depends strictly on `{propext, Quot.sound}` only, with zero `sorry`s):

- **Preliminaries (`ConstructiveSet.lean`)**: Constructive `ZFSet.pairSep` and `ZFSet.prod` membership APIs (avoiding `Classical.choice`-dependent `grind` proofs in Mathlib's `ZFSet.mem_pairSep`/`ZFSet.mem_prod`), truth values $\Omega = \mathcal{P}(1)$ (`omegaProp`), booleans $2 = \{0, 1\}$ (`twoSet`), subsingleton encodings $\{0 \mid P\}$ (`propSubsingleton`), internal excluded middle (`excludedMiddleZF`, constructively equivalent to $\forall P : \mathrm{Prop},\; P \lor \neg P$ and to $\Omega \cong 2$), Kuratowski-pair disjoint unions (`sumSet`), injective/surjective/bijective set functions (`IsInjFunc`, `IsSurjFunc`, `IsBijFunc`), the principles `InjSurjPrinciple`, `CantorBernsteinBB` (Definition 2.1), and `CantorBernstein`, and finite von Neumann ordinals inside `ZFSet.omega`.
- **Section 1 — An elementary set-theoretic statement implying $\mathrm{EM}$ (`ElementaryAndCBBB.lean`)**: Formalizes Proposition 1.1 (`surjFunc_of_injFunc_of_nonempty`, `injSurjPrinciple_of_excludedMiddle`) and Proposition 1.2 (`excludedMiddleZF_of_injSurjPrinciple`), together with their constructive equivalence `injSurjPrinciple_iff_excludedMiddleZF`.
- **Section 2 — Reversing Cantor–Bernstein–Banaschewski–Brümmer (`ElementaryAndCBBB.lean`)**: Formalizes Definition 2.1 (`CantorBernsteinBB`) and Theorem 2.2 (`excludedMiddleZF_of_cbbb`).
- **Section 3 & Theorem 1 — Reversing Cantor–Bernstein (`MainTheorem.lean`)**: Formalizes omniscient sets (Definition 3.1: `IsOmniscientSet`, `isOmniscientSet_twoSet`), Lemma 3.2 (`nonempty_or_eq_empty_of_isSurjFunc_sumSet`), the one-point compactification $\mathbb{N}_\infty \subseteq 2^{\mathbb{N}}$ (Definition 3.3: `ninftySet`, `omegaNinftySet`, `natToNinftySet`, `succNinftyMap`, `succNinftySet`), Lemma 3.4 (`isInjFunc_succNinftySet`, `succNinftyMap_ne_zeroNinftySet`, `succNinftySet_ne_zeroNinftySet`), Lemma 3.5 (`ninfty_density`), Escardó's selection functional in Theorem 3.6 (`epsMap`, `epsFunctional`, `epsFunctional_isFunc`, `epsFunctional_spec`, `epsFunctional_spec_pair`), Corollary 3.7 (`isOmniscientSet_ninftySet`), and the main result Theorem 1 (`excludedMiddleZF_of_cantorBernstein`, `forall_prop_or_not_of_cantorBernstein`).

## Module Mapping

| Source Location (`cbemf.tex`, `arXiv:1904.09193v3`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| Foundational and notational preliminaries; Definition 2.1 | Constructive `pairSep`/`prod`/`IsFunc`, $\Omega = \mathcal{P}(1)$, $A + B$, `InjSurjPrinciple`, `CantorBernsteinBB`, `CantorBernstein`, finite von Neumann ordinals | [`Papers/arxiv_1904_09193/ConstructiveSet.lean`](Papers/arxiv_1904_09193/ConstructiveSet.lean) |
| Section 1 (Proposition 1.1, Proposition 1.2); Section 2 (Definition 2.1, Theorem 2.2) | Equivalence of `InjSurjPrinciple` with `excludedMiddleZF`, and reversal of `CantorBernsteinBB` to `excludedMiddleZF` | [`Papers/arxiv_1904_09193/ElementaryAndCBBB.lean`](Papers/arxiv_1904_09193/ElementaryAndCBBB.lean) |
| Section 3 (Definition 3.1, Lemma 3.2, Definition 3.3, Lemma 3.4, Lemma 3.5, Theorem 3.6, Corollary 3.7); Theorem 1 | Omniscience, $\mathbb{N}_\infty$, density, selection functional $\varepsilon$, omniscience of $\mathbb{N}_\infty$, and reversal `CantorBernstein → excludedMiddleZF` | [`Papers/arxiv_1904_09193/MainTheorem.lean`](Papers/arxiv_1904_09193/MainTheorem.lean) |

## Verification

```bash
lake build --no-ansi -q
```
