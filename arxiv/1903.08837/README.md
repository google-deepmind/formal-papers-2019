# Coalgebraic Geometric Logic: Basic Theory (`arXiv:1903.08837v7`)

> This formalization is of v7 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nick Bezhanishvili, Jim de Groot, and Yde Venema, *"Coalgebraic Geometric Logic: Basic Theory"* (`arXiv:1903.08837v7`).

## Formalization Notes

All references below are to the compiled text of `cgl-lmcs-revision1.tex` (`arXiv:1903.08837v7`, DOI `10.46298/LMCS-18(4:10)2022`).

### 1. Generator condition in the compactness proof for `M` (Theorem 4.5, §4.1)

- **Compiled location**: `cgl-lmcs-revision1.tex`, Section 4.1, proof of Theorem 4.5, lines 1269–1275 and 1333–1341.
- **Claimed statement / step**: In constructing the right adjoint `φ : M' F → 2` to `! : 2 → M' F` via `PresentedSupFrame` / preframe coverage, the compiled proof defines the generator predicate on pairs `(γ, δ) ∈ Finset F × Finset F` by
  `∃ c ∈ γ, c ∨ ⋁ δ = ⊤_F`
  (`phiOrig` in `MonotoneFrame.lean`), and asserts (`L1333-1341`) that `φ(γ, δ) = 1` implies `δ ≠ ∅` and `!(φ x) ≤ x` for all `x ∈ M' F`, i.e., whenever `phiOrig (γ, δ)` holds, the corresponding join `(⋁_{c ∈ γ} □ c) ∨ (⋁_{d ∈ δ} ◇ d)` equals `⊤` in `M F`.
- **Counterexamples**: Under the standing assumptions (`F` a compact regular frame, or any frame), `phiOrig` fails both claims in two distinct ways:
  1. When `δ = ∅` and `γ = {⊤}` on `F = Opens PUnit` (or `F = Opens Bool` over discrete `Bool`), `⊤ ∨ ⋁ ∅ = ⊤`, so `phiOrig ({⊤}, ∅)` holds (contradicting `δ ≠ ∅` at `L1334-1335`), yet `MonFramePrime.of ({⊤}, ∅) < ⊤` in `M' F` (witnessed by the frame homomorphism sending `□ a ↦ False` and `◇ a ↦ True`, formalized as `erratum_phiOrig_empty_delta_counterexample` and `erratum_phiOrig_empty_delta_bool_counterexample` in `Papers/arxiv_1903_08837/MonotoneFrame.lean`).
  2. When `|δ| ≥ 2`, e.g., on `F = Opens (Fin 3)` (discrete topology) with `γ = {{0}}` and `δ = {{1}, {2}}` (so `δ ≠ ∅`), we have `{0} ∪ ({1} ∪ {2}) = univ`, so `phiOrig (γ, δ)` holds, yet `MonFramePrime.of (γ, δ) < ⊤` in `M' (Opens (Fin 3))` (witnessed by the monotone neighbourhood `W = {U | {0, 1} ⊆ U ∨ {0, 2} ⊆ U}`, formalized as `erratum_phiOrig_multi_delta_counterexample` in `Papers/arxiv_1903_08837/MonotoneFrame.lean`). Unlike the Vietoris functor, `◇` in `M F` does not satisfy `◇ ⊥ = ⊥` or `◇ (d₁ ∨ d₂) = ◇ d₁ ∨ ◇ d₂`.
- **Formalization**: Replacing the generator condition with `∃ c ∈ γ, ∃ d ∈ δ, c ⊔ d = ⊤` (`phi0` in `Papers/arxiv_1903_08837/MonotoneFrame.lean`) satisfies the congruence and preframe conditions `(M'₁)`–`(M'₆)`, ensures `!(φ x) ≤ x` via `(M'₅)`, and yields a complete proof of `MonFrame.instIsCompactFrame`.

### 2. Unbounded / non-empty-`Φ` initiality claim for the Lindenbaum–Tarski algebra (Lemma 5.7, §5.1)

- **Compiled location**: `cgl-lmcs-revision1.tex`, Section 5.1, Assumption 5.6 (`L1875-1882`), Lindenbaum–Tarski construction (`L1898-1913`), and Lemma 5.7 (`L1914-1916`).
- **Claimed statement**: Without assuming boundedness/Scott-continuity of `Ax` or emptiness of the set of proposition letters `Φ`, the compiled text forms the quotient `L = GML(Φ, Λ) / ⊣⊢` of proper-class-sized formulas allowing arbitrary set-indexed disjunctions, and states that `(L, ℓ)` is a frame and is initial in `Alg(L_{(Λ, Ax)})`.
- **Counterexamples**: Both unstated hypotheses are strictly necessary:
  1. Without boundedness or Scott-continuity, `Endofunctor.Algebra (axFunctor Λ Ax)` on `Frm.{u}` need not admit any initial object. Taking `Λ` to be the single unary identity lifting `λ_X(a) = a 0` on `TopCat.{u}` and `Ax = ∅`, `IsSoundAx Λ Ax` holds trivially, yet `axFunctor Λ Ax F = FreeGenFrame (Fin 1 → F)` has no initial algebra: if `(A, α)` were initial, Lambek's lemma makes `α` an isomorphism, composing with `Set A ↪ FreeGenFrame (Fin 1 → A)` yields an injection `Set A ↪ A`, contradicting Cantor's theorem (`erratum_lem_init_empty_ax_no_initial` in `Papers/arxiv_1903_08837/AxiomsCompleteness.lean`).
  2. When `Φ` is nonempty (even when `Ax` proves Scott-continuity and `Op = ∅`), the Lindenbaum–Tarski algebra is the free `L`-algebra over `Φ` rather than an initial object: for `Φ = PUnit`, there are two distinct algebra homomorphisms into the two-element Boolean frame `Prop` sending the generator `var ()` to `True` and `False` respectively (`erratum_lindenbaum_nonempty_not_initial` in `Papers/arxiv_1903_08837/AxiomsCompleteness.lean`).
- **Formalization**: Under `OneStepSystem.ProvesScottCont` (which holds for both the monotone system `monSystem` and the Vietoris system `vietSystem`), every `GML` formula is provably equivalent to a disjunction of coherent formulas (`coherentNormalForm`), making `LindenbaumFrame` genuinely small (`Frm.{max u_Ψ w}`), and assuming `[IsEmpty Ψ]` yields `lindenbaum_isInitial` in `Endofunctor.Algebra (axFunctor Λ Ax)` (`Papers/arxiv_1903_08837/AxiomsCompleteness.lean`), matching the explicit `Φ = ∅` assumption at `L1739-1743` and `L2027-2035` (used in `algInterp_eq_eval`, `prop_comp4`, and `thm_cor_com`). In Theorem 5.13 (`L2117-2135`), Lean also makes explicit the spatiality and duality hypotheses (`D`, `U_D`, `E`, `isoOpn`), the restriction `T_D` (`isoT`), and invertibility of `ρ` on `U_D.obj Y`.

## Source & Attribution

- **Title**: *Coalgebraic Geometric Logic: Basic Theory*
- **Author(s)**: Nick Bezhanishvili, Jim de Groot, Yde Venema
- **Copyright**: Copyright © 2019 Nick Bezhanishvili, Jim de Groot, Yde Venema (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1903.08837 (`arXiv:1903.08837`); DOI: https://doi.org/10.46298/LMCS-18(4:10)2022; Logical Methods in Computer Science, Volume 18, Issue 4 (December 8, 2022) lmcs:6205
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, lemmas, propositions, theorems, corollaries, and examples in the compiled text of `cgl-lmcs-revision1.tex` (`arXiv:1903.08837v7`, LMCS 18(4:10), 2022). Every declaration verifies under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry`s and zero custom axioms.

Two mathematical points in `cgl-lmcs-revision1.tex` require clarification or repair under the standing assumptions: in §4.1, an intermediate generator condition in the proof of Theorem 4.5 requires repair (while Theorem 4.5 itself holds as stated), and in §5.1, Lemma 5.7 omits the required Scott-continuity and `Φ = ∅` hypotheses in its statement; both counterexamples and the amended proofs and statements are formalized and documented in `## Formalization Notes`. Note also that the completeness results via Theorem 5.13 (Example 5.14 for monotone logic `M` and Example 5.15 for normal geometric modal logic `N`) are stated for formulas without proposition letters (`Φ = PEmpty`), matching the initial-algebra requirement of Lemma 5.7.

## Module Map

All paper declarations live inside `namespace Papers.arxiv_1903_08837` across the modules under `Papers/arxiv_1903_08837/`:

| Module | Sections / Contents |
| --- | --- |
| `Papers/arxiv_1903_08837/Defs.lean` | Core topological spaces (`Sierpinski`, `IndiscreteTwo`), set-level coalgebraic preliminaries, `GL`, `OpenPredLifting`, `GeometricModalSig`, `GML`, `CoherentGML`, `GeometricModel`, `ModalEquiv`, `SemConseq`, `BehavEquiv`. |
| `Papers/arxiv_1903_08837/OpenLiftings.lean` | §2.2–§2.3 Kripke and monotone neighbourhood frame/coalgebra categorical equivalences (Example 2.2, Example 2.3, Example 2.4); §3.1 Scott-continuity implies monotonicity, Sierpinski open-set and continuous-map classifications (Proposition 3.3, `opensEquivContinuousSierpinski`, `openPredLiftingEquivSierpinskiContinuous`); §3.2 truth preservation (Proposition 3.7), trivial functor (Example 3.9), Vietoris functor on `CompHaus` (Example 3.10), and non-vacuity witnesses. |
| `Papers/arxiv_1903_08837/StrongLiftings.lean` | §3.3 strong, extendable, and monotone extendable open predicate liftings (`IsExtendable`, `IsMonotoneExtendable`), `IndiscreteTwo^n` characterization (Proposition 3.13), injectivity and `preC` sufficiency criteria (Proposition 3.14), compact Hausdorff monotone extendability (Proposition 3.15), and non-vacuity witnesses. |
| `Papers/arxiv_1903_08837/MonotoneFrame.lean` | §4.1 monotone neighbourhood functor `M` on `Frm` (Definition 4.1), preservation of regularity (Proposition 4.2), join-semilattice presentation `M'` (Definition 4.3, Lemma 4.4), preservation of compactness (Theorem 4.5) with repaired generator map, Theorem 4.5 proof counterexamples, and `KRFrmCat` restriction. |
| `Papers/arxiv_1903_08837/MonotoneFunctor.lean` | §4.2–§4.3 monotone neighbourhood functor `D_kh` on `CompHaus`, objectwise duality `pt(M(opn X)) ≅ D_kh X` (Theorem 4.9), natural isomorphism `η` (Definition 4.15, Lemma 4.16), dual equivalence `Alg(M_kr) ≌ Coalg(D_kh)ᵒᵖ` (Theorem 4.17), and monotone modal logic (§4.3). |
| `Papers/arxiv_1903_08837/AxiomsCompleteness.lean` | §5.1–§5.2 one-step axiom systems and `axFunctor` (Definition 5.2), soundness (Definition 5.3), `ComplexAlgebra`, `GMLDerivation` (with congruence), coherent normal form and `LindenbaumFrame` initiality under Scott-continuity (Lemma 5.7, Lemma 5.8), Lemma 5.7 counterexamples, Proposition 5.10, Coreflective Lemma (Lemma 5.12), and Theorem 5.13. |
| `Papers/arxiv_1903_08837/MonotoneCompleteness.lean` | §5 soundness and completeness of monotone geometric modal logic `M` (Example 5.4, Example 5.14), redundancy of congruence rules, consistency, and nontrivial model witness. |
| `Papers/arxiv_1903_08837/VietorisFrame.lean` | §5 Vietoris one-step axiomatization `(V₁)`–`(V₁₀)` (Example 5.5, Example 5.15, `[Dun95]`, `[Joh85]`), soundness, Scott-continuity derivability, Vietoris frame `VietorisFrame`, preservation of regularity and compactness, `KRFrmCat` restriction, and non-vacuity witnesses. |
| `Papers/arxiv_1903_08837/VietorisCompleteness.lean` | §5 Vietoris locale duality `pt(VietorisFrame (opn X)) ≅ Compacts X`, soundness and completeness of normal geometric modal logic `N` (Example 5.15), consistency, and nontrivial model witness. |
| `Papers/arxiv_1903_08837/KKPLift.lean` | §6 topological Kupke–Kurz–Pattinson lift `T_hat = pt ∘ F_ddot` (Definition 6.1, Definition 6.3, Definition 6.5), lifted open predicate liftings (Definition 6.9, Proposition 6.11), lifting of monotone and Vietoris functors (Example 6.6, Example 6.7), non-liftability of `trivialTopFunctor`, and non-vacuity witness. |
| `Papers/arxiv_1903_08837/FinalModel.lean` | §7 coherent normal form (Lemma 7.3), semantic frame `E`, theory maps `th_X`, Lemma 7.8, construction of final geometric `T`-models in `TopCat` (Theorem 7.14) and `SobCat` (Remark 7.16), `ModalEquiv ↔ BehavEquiv` (Theorem 7.15), and non-vacuity witness. |
| `Papers/arxiv_1903_08837/Bisimulation.lean` | §8 Aczel–Mendler and `Λ`-bisimulations (Definition 8.2), `Frm` pullback characterization (`coherentPullback_isPullback`, `lambdaBisim_mod_iff_pullback_eq`), Proposition 8.4, `↔eq ⊆ ↔eq_Λ`, complete lattice of `Λ`-bisimulations, Proposition 8.7, compact Hausdorff specialization, direct construction for `KSobCat` (Theorem 8.9), Theorem 8.10 (with sobriety preservation on `TopCat`), and non-vacuity witness. |

## Upstream Carrier & Library Reuse

Built directly on canonical `Mathlib` and `PaperLib` carriers, including `TopologicalSpace.Compacts` (Vietoris topology), `sierpinskiSpace`, `Endofunctor.Algebra`/`Coalgebra`, `CategoryTheory.Coreflective`, `CompHaus`, `Frm`, and `PaperLib.Order.Frame.{GeneratorPresentation,PreframeCoverage,CompactRegular,CompletelyRegularIdeal,Subframe}` (frame presentations, Johnstone–Vickers preframe coverage, compact regular frame–compact Hausdorff duality, the completely regular ideal coreflection on `Frm`, and subframes).
