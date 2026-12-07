# Actions of Monoidal Categories and Representations of Cartan Type Lie Algebras (`arXiv:1908.02549v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Y. Pei, Y. Sheng, R. Tang, and K. Zhao, *Actions of monoidal categories
and representations of Cartan type Lie algebras* (*Journal of the Institute of Mathematics of
Jussieu*, 22 (5) (2023), 2367–2402, DOI `10.1017/S147474802200007X`), `arXiv:1908.02549v3`.

## Source & Attribution

- **Title**: *Actions of monoidal categories and representations of Cartan type Lie algebras*
- **Author(s)**: Yufeng Pei, Yunhe Sheng, Rong Tang, Kaiming Zhao
- **Copyright**: Copyright © 2023 Yufeng Pei, Yunhe Sheng, Rong Tang, Kaiming Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1908.02549 (`arXiv:1908.02549v3`); DOI: https://doi.org/10.1017/S147474802200007X; *Journal of the Institute of Mathematics of Jussieu*, 22 (5) (2023), 2367–2402
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record mathematical statement discrepancies between the compiled LaTeX source of
`main.tex` (`arXiv:1908.02549v3`) and the claims proved in Section 4.3.

### 1. Section 4.3, line 1261: partial derivations `\partial_i` vs. toral derivations `d_i = x_i \partial_i`

- **Source location**: `main.tex`, Section 4.3 (*Shen functors of
  Hamiltonian type*), lines 1258–1286 (`arXiv:1908.02549v3`).
- **Printed statement**: Line 1261 defines the Hamiltonian generators in $\mathcal{W}_{2n}$ by
  $$h_{\mathrm{raw}}(r) = \sum_{i=1}^n \bigl(r_{n+i} x^r \partial_i - r_i x^r \partial_{n+i}\bigr)$$
  using partial derivations $\partial_i, \partial_{n+i}$ rather than toral derivations
  $d_i = x_i \partial_i, d_{n+i} = x_{n+i} \partial_{n+i}$, and lines 1263–1285 claim that:
  1. $\mathrm{Span}_{\mathbb{C}}\{h_{\mathrm{raw}}(r) \mid r \in \mathbb{Z}^{2n}\}$ is a Lie
     subalgebra of $\mathcal{W}_{2n}$ (line 1265);
  2. $[h_{\mathrm{raw}}(r), h_{\mathrm{raw}}(s)]_{\mathcal{W}_{2n}} = \sum_{i=1}^n (r_{n+i} s_i - s_{n+i} r_i) h_{\mathrm{raw}}(r + s)$
     (line 1268);
  3. the crossed homomorphism $H$ of Lemma 4.1 maps $h_{\mathrm{raw}}(r)$ into $\mathfrak{sp}_{2n} \otimes A_{2n}$
     with the $2n \times 2n$ block matrix displayed in lines 1277–1284.
- **Discrepancy & counterexamples**: All three claims fail for literal $\partial_i, \partial_{n+i}$
  under the paper's standing hypotheses ($\mathbb{C}$, $n = 1$, i.e., `R = ℂ` and `ι = Fin 1`).
  Defining `rawToralHamiltonianGen` via $x^r \partial_p = x^{r - e_p} d_p$ (verified in
  `toralWittEquivDer_rawToralHamiltonianGen`), the module
  [ToralHamiltonian.lean](Papers/arxiv_1908_02549/ToralHamiltonian.lean) establishes compiling
  counterexamples:
  - `Papers.arxiv_1908_02549.rawToralHamiltonianGen_bracket_formula_counterexample`: for
    $r = (0, 1)$ and $s = (1, 0)$, the bracket `[h_raw(r), h_raw(s)] = d_1 - d_2` violates the
    line 1268 bracket identity.
  - `Papers.arxiv_1908_02549.rawToralHamiltonianGen_span_not_lie_closed_counterexample`: for
    $r = (0, 1)$ and $s = (1, 0)$, `[h_raw(r), h_raw(s)]` lies outside
    `Submodule.span ℂ (Set.range rawToralHamiltonianGen)` (detected by extracting the constant
    monomial coefficient of the `d_1`-component), giving a counterexample to the line 1265 Lie subalgebra claim.
  - `Papers.arxiv_1908_02549.rawToralHamiltonianGen_crossedHom_not_mem_sp_counterexample` (and
    `rawToralHamiltonianGen_partialCrossedHom_not_mem_sp_counterexample` in the `\{\partial_i\}`
    basis): the image of `rawToralHamiltonianGen` under the crossed homomorphism has nonzero trace,
    so it does not lie in $\mathfrak{sp}_2 \otimes A_2$.
- **Amended formalization**: Replacing $\partial_i, \partial_{n+i}$ with the toral derivations
  $d_i = x_i \partial_i, d_{n+i} = x_{n+i} \partial_{n+i}$ gives
  `Papers.arxiv_1908_02549.toralHamiltonianGen`, which agrees with Section 4.4 line 1392
  ($\Delta = \mathrm{Span}_{\mathbb{C}}\{x_1 \partial_1, \dots, x_{2n} \partial_{2n}\}$), spans
  `ToralHamiltonian R ι` (`span_toralHamiltonianGen`), satisfies the exact bracket relation
  (`lie_toralHamiltonianGen`), and maps into $\mathfrak{sp}_{2n} \otimes A_{2n}$ with the exact
  displayed $2n \times 2n$ block matrix (`toralHamiltonianCrossedHom_gen`) over every commutative
  ring `R`, yielding Corollary 4.12 (`toralHamiltonianNaturalFunctor`).
- **Minor notation slip in Section 4.3, line 1270**: Line 1270 writes $(A_n, \mathcal{H}_n, [\cdot,\cdot]_{\mathcal{W}_{2n}}, \mathrm{Id})$
  with base ring subscript $A_n$ rather than $A_{2n}$; the Leibniz pair anchor
  `toralHamiltonianAnchor` uses the canonical coordinate ring `LaurentPoly R (ι ⊕ ι)` (`A_{2n}`).

## Scope

All definitions, propositions, lemmas, theorems, corollaries, and counterexamples in
`Papers.arxiv_1908_02549` (together with the general crossed-homomorphism and Lie-module
category modules `PaperLib.Algebra.Lie.CrossedHom` and `PaperLib.Algebra.Category.LieModCat`)
are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s, zero external axioms, and zero unproved conjecture assumptions.

- **Generalization over commutative rings**: Where the source states results over `ℂ` (or a field
  `𝕂` of characteristic `0`), the Lean formalization establishes them over an arbitrary commutative
  ring `R` (or `[CommRing R] [Invertible (2 : R)]` when dividing by `2` in Maurer–Cartan and
  linear deformation equations, and `[Field K] [CharZero K]` where characteristic zero is required
  such as the `d_{ij}(r)` spanning theorem in Section 4.2 and semisimple Killing rigidity in
  Example 5.18).
- **Compiled TeX scope**: The formalization covers every active mathematical definition, lemma,
  proposition, theorem, corollary, and example in `main.tex` (`arXiv:1908.02549v3`,
  Sections 2–5). The `\emptycomment{...}`-wrapped appendix (`main.tex`, lines 1405–1556) is not
  compiled in the article PDF and is excluded; the active monoidal category and left module
  category definitions in Section 3.2 (lines 770–862) are formalized via Mathlib's
  `MonoidalCategory` and `MonoidalLeftAction`.
- **Section 4.3 formalization note**: See `## Formalization Notes` for the Section 4.3 line 1261
  `∂_i` vs. `d_i = x_i ∂_i` notation discrepancy, its compiling counterexamples over `ℂ`
  (`ι = Fin 1`), and the repaired formalization `toralHamiltonianGen`.

## Module Map

| Module | Paper Coverage |
|:--- |:--- |
| [WeakRepresentation.lean](Papers/arxiv_1908_02549/WeakRepresentation.lean) | Section 3.1 (Defs 3.1–3.13, Prop 3.8, Prop 3.14, Rmks 3.2–3.11): weak homs, weak reps, enveloping & smash algebras, `WRepCat`, `RepCat` |
| [LieRinehartSemiDirect.lean](Papers/arxiv_1908_02549/LieRinehartSemiDirect.lean) | Section 2 Ex 2.3 & Section 3.1 (Def 3.15, Prop 3.16, Eq (10)): Lie–Rinehart actions, semidirect products, flat connections ↔ crossed homs |
| [BoxplusTensor.lean](Papers/arxiv_1908_02549/BoxplusTensor.lean) | Section 3.2 (Prop 3.17, Cor 3.18, Lem 3.19, Cor 3.20): graph weak homs, `RightBaseTensor`, `ρ ⊞ θ`, `IsRep` criteria |
| [ShenLarssonBifunctor.lean](Papers/arxiv_1908_02549/ShenLarssonBifunctor.lean) | Section 3.2 (Thm 3.26, Cors 3.27–3.28): `MonoidalLeftAction`, generalized Shen–Larsson bifunctor, natural & twisting functors |
| [LeibnizPair.lean](Papers/arxiv_1908_02549/LeibnizPair.lean) | Section 3.3 (Defs 3.29–3.31, Lem 3.32, Prop 3.33, Rmk 3.34): Leibniz pairs, `ARepCat`, `TrivSqZeroExt` characterization, `WRepCat ≌ ARepCat ≌ RepCat (S ⊗ A)` |
| [LeibnizShenLarsson.lean](Papers/arxiv_1908_02549/LeibnizShenLarsson.lean) | Section 3.3 (Lem 3.35, Thm 3.36, Cors 3.37–3.38): semidirect Leibniz pairs, `LeibnizTensor`, `ARepCat` Shen–Larsson functors |
| [GeneralizedWitt.lean](Papers/arxiv_1908_02549/GeneralizedWitt.lean) | Section 4.4 (Lem 4.14, Cor 4.15): generalized Witt algebra `𝒲_n(A, Δ)`, matrix crossed hom, Shen–Larsson functors, divergence `div` |
| [GeneralizedCartan.lean](Papers/arxiv_1908_02549/GeneralizedCartan.lean) | Section 4.4 (Cors 4.17–4.18): generalized special `𝒮_n(A, Δ)` (`sl_n`) and Hamiltonian `ℋ_n(A, Δ)` (`sp_{2n}`) functors |
| [TorusWitt.lean](Papers/arxiv_1908_02549/TorusWitt.lean) | Section 4.1 (Lem 4.1, Cor 4.2, Rmk 4.16(1)–(2)): Laurent polynomials, toral Witt `𝒲_n`, crossed hom, `{d_i}` vs `{∂_i}` comparison |
| [TorusWeylTwisting.lean](Papers/arxiv_1908_02549/TorusWeylTwisting.lean) | Section 4.1 (Cors 4.4, 4.6): Laurent Weyl algebra `𝒜_n`, `F_H^P`, and `(p, q)`-crossed hom & twisting functor `F_{p,q}` |
| [ToralSpecial.lean](Papers/arxiv_1908_02549/ToralSpecial.lean) | Section 4.2 (Cor 4.8, Rmk 4.9, Cor 4.10, Rmk 4.11) & Sec 4.4: toral `𝒮_n`, `d_{ij}(r)` brackets & char-0 span, `ℱ_H^{A_n}` and `ℱ_H^P` |
| [ToralHamiltonian.lean](Papers/arxiv_1908_02549/ToralHamiltonian.lean) | Section 4.3 (Cor 4.12) & Sec 4.4: repaired `ℋ_n`, `sp_{2n}` block matrix formula, `ℱ_H^{A_{2n}}`, Sec 4.3 counterexamples |
| [CochainDGLA.lean](Papers/arxiv_1908_02549/CochainDGLA.lean) | Section 5.1 (Defs 5.1–5.2, Props 5.3–5.4, Thm 5.5): DGLA Maurer–Cartan elements, cochain DGLA `(C^*(g, h), ⟦·,·⟧, d)`, `d_H` twisting |
| [Cohomology.lean](Papers/arxiv_1908_02549/Cohomology.lean) | Section 5.2 (Def 5.6, Prop 5.7, Thm 5.8, Cor 5.9): crossed-homomorphism cohomology `H^*(g, h)`, `d_{ρ_H}` sign comparison, isomorphism invariance |
| [Deformation.lean](Papers/arxiv_1908_02549/Deformation.lean) | Section 5.3 (Defs 5.10–5.13, Thm 5.12, Thm 5.14, Lem 5.15): linear deformations, equivalence, triviality, Nijenhuis elements |
| [NijenhuisExamples.lean](Papers/arxiv_1908_02549/NijenhuisExamples.lean) | Section 5.3 (Exs 5.16–5.18): 2-step nilpotent & Heisenberg algebras, 2D non-abelian `AffineLine`, char-0 semisimple rigidity |

General paper-independent foundations live in `PaperLib.Algebra.Lie.CrossedHom` (covering
Section 2: Definitions 2.1 & 2.5, Lemma 2.6, Theorem 2.7, and Remark 2.8) and
`PaperLib.Algebra.Category.LieModCat`.
