# Failure of Normalization in Impredicative Type Theory with Proof-Irrelevant Propositional Equality

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`) of Andreas Abel and Thierry Coquand, *"Failure of Normalization in Impredicative Type Theory with Proof-Irrelevant Propositional Equality"*, `arXiv:1911.08174` (June 2020 camera-ready revision, `updated_date: 2020-06-28`; Logical Methods in Computer Science, Volume 16, Issue 2, June 30, 2020, DOI `10.23638/LMCS-16(2:14)2020`).

## Formalization Notes

The notes below record a typographical discrepancy in the compiled source of Andreas Abel and Thierry Coquand, *Failure of Normalization in Impredicative Type Theory with Proof-Irrelevant Propositional Equality*, `arXiv:1911.08174` (`lmcs20.tex`, June 2020 LMCS camera-ready revision).

### 1. Motive in the Definition of `cast` via `Eq_rec` (`lmcs20.tex`, line 232)

- **Source location**: `lmcs20.tex`, Section "Counterexample to Normalization", line 232 (`arXiv:1911.08174`, LMCS Vol. 16, Issue 2, 2020).
- **Note**: In lines 226–228, the elimination rule for propositional equality is given the type
  $$\mathsf{Eq\_rec} : \Pi A : \mathsf{Type}.\; \Pi P : (A \to \mathsf{Type}).\; \Pi a\,b : A.\; P\;a \to (a =_A b) \to P\;b.$$
  Line 232 then defines $\mathsf{cast}$ for $A, B : \mathsf{Prop}$, $e : A =_{\mathsf{Prop}} B$, and $x : A$ by
  $$\mathsf{cast}\;A\;B\;e\;x = \mathsf{Eq\_rec}\;\mathsf{Prop}\;(\lambda a : A.\;\mathsf{Prop})\;A\;B\;x\;e.$$
  Here the motive $P = (\lambda a : A.\;\mathsf{Prop})$ has domain $A$ (instead of $\mathsf{Prop}$) and constant body $\mathsf{Prop}$ (instead of $a$). Consequently, whenever $A$ is a proposition not definitionally equal to $\mathsf{Prop}$ (such as $\bot = \Pi X : \mathsf{Prop}.\,X$), $P$ does not have domain $\mathsf{Prop}$ and $P\;a$ does not reduce to $a$, so the application of $\mathsf{Eq\_rec}\;\mathsf{Prop}$ is ill-typed.
- **Lean counterexample**: In [`Papers/arxiv_1911_08174/TypingAndWerner.lean`](Papers/arxiv_1911_08174/TypingAndWerner.lean), `paperCastTypo` encodes the literal source expression `.eqRec propSort (.lam A propSort) A B x e`, and `not_hasType_paperCastTypo` (specialized to $A = \bot$ in `not_hasType_paperCastTypo_bot`) proves that `HasType mode sig Γ (paperCastTypo A B e x) T` is uninhabited in every eliminator mode, signature, context, and expected type whenever `¬ Conv A propSort`.
- **Amended formalization**: Using the identity motive $P = (\lambda a : \mathsf{Prop}.\,a)$ (`castDerived` in [`Papers/arxiv_1911_08174/TypingAndWerner.lean`](Papers/arxiv_1911_08174/TypingAndWerner.lean)), $P : \mathsf{Prop} \to \mathsf{Prop}$ matches the index type $\mathsf{Prop}$ of $\mathsf{Eq\_rec}\;\mathsf{Prop}$, $P\;A \triangleright_\beta A$, and $P\;B \triangleright_\beta B$. Theorem `HasType.castDerived` proves that `castDerived A B e x : B` whenever $A, B : \mathsf{Prop}$, $e : A =_{\mathsf{Prop}} B$, and $x : A$, and `whStep_castDerived_refl` / `convStep_castDerived_conv` establish the contraction rules used in [`Papers/arxiv_1911_08174/OpenCounterexample.lean`](Papers/arxiv_1911_08174/OpenCounterexample.lean) and [`Papers/arxiv_1911_08174/PropExtCounterexample.lean`](Papers/arxiv_1911_08174/PropExtCounterexample.lean).

## Source & Attribution

- **Title**: *Failure of Normalization in Impredicative Type Theory with Proof-Irrelevant Propositional Equality*
- **Author(s)**: Andreas Abel, Thierry Coquand
- **Copyright**: Copyright © 2019 Andreas Abel, Thierry Coquand (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1911.08174 (`arXiv:1911.08174v4`, `updated_date: 2020-06-28`); DOI: https://doi.org/10.23638/LMCS-16(2:14)2020; Logical Methods in Computer Science, Volume 16, Issue 2 (June 30, 2020) lmcs:6068
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, typing derivations, reduction sequences, non-normalizing counterexamples, and the refutation of Werner's normalization conjecture in `arXiv:1911.08174` (LMCS Vol. 16, Issue 2, 2020) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero unproven conjectures or external axiom pillars:

1. **Syntax, Substitution Algebra, and Confluence** ([`SyntaxAndReduction.lean`](Papers/arxiv_1911_08174/SyntaxAndReduction.lean)):
   - Untyped de Bruijn syntax `Term` with impredicative universe `propSort` ($\mathsf{Prop}$), predicative universes `typeSort u` ($\mathsf{Type}_u$), axiom constants, dependent products, $\lambda$-abstractions, applications, propositional equality, reflexivity, proof-irrelevant coercion `castTm`, and Werner's proof-irrelevant equality recursor `eqRec`.
   - Renaming and parallel substitution algebra (`Term.rename`, `Term.subst`, `Term.subst0`), closedness (`Term.IsClosed`), syntactic weak-head reduction (`WhStep`), contextual syntactic reduction (`SynStep`), conversion-based weak-head reduction (`ConvWhStep`), and mutually inductive conversion (`ConvStep`, `Conv`), proved globally confluent and Church–Rosser via Tait–Martin-Löf parallel reduction (`ParRed.diamond`, `isConfluent_convStep`, `isChurchRosser_convStep`).
2. **Dependent Typing, Werner's Conjecture, and Equality Recursor Implementation** ([`TypingAndWerner.lean`](Papers/arxiv_1911_08174/TypingAndWerner.lean)):
   - Dependent typing judgement `HasType` parameterized by eliminator mode (`ElimMode.castOnly`, `ElimMode.wernerEqRec`, `ElimMode.full`) and global axiom signature `Sig`, structural weakening (`HasType.wk`), typing inversion (`hasType_sort_inv`, `hasType_pi_inv`, `hasType_lam_inv`, `hasType_eqRec_inv`), and Werner's normalization conjecture (`WernerNormalizationConjecture`, Conjecture 3.14 of Werner, LMCS 2008).
   - Derived coercion `castDerived` via `eqRec` (`HasType.castDerived`, `whStep_castDerived_refl`, `convStep_castDerived_conv`) and formal counterexample `not_hasType_paperCastTypo` for the motive in `lmcs20.tex` line 232 (see `## Formalization Notes`).
3. **Open and Closed Counterexamples and Refutation of Werner's Conjecture** ([`OpenCounterexample.lean`](Papers/arxiv_1911_08174/OpenCounterexample.lean)):
   - Impredicative connectives $\bot, \neg A, \top$ (`openBot`, `openNeg`, `openTop`), self-application combinator $\delta$ (`openDelta`), $\omega$ (`openOmegaFn`), and $\Omega = \lambda h.\,\delta\,(\omega\,h)$ (`openOmegaTerm`, `openOmegaApp`), well-typed in both `ElimMode.castOnly` and `ElimMode.wernerEqRec`.
   - Cyclic reduction of $\Omega\,h$ (`whStep_cycle_openOmegaApp`), under-$\lambda$ cyclic reduction of closed $\Omega$ (`synStep_cycle_openOmegaTerm`, `convStep_cycle_openOmegaTerm`), complete proofs that neither $\Omega\,h$ nor closed $\Omega$ admits a weak head or full normal form (`no_convStep_normalForm_openOmegaApp`, `no_convStep_normalForm_openOmegaTerm`), and refutations of `WernerNormalizationConjecture` (`not_wernerNormalizationConjecture`, `not_wernerNormalizationConjecture_of_closed`).
4. **Closed Counterexample Using Propositional Extensionality** ([`PropExtCounterexample.lean`](Papers/arxiv_1911_08174/PropExtCounterexample.lean)):
   - Impredicative truth $\top = \Pi A : \mathsf{Prop}.\,A \to A$ (`propExtTop`), identity $\mathsf{id}$ (`propExtId`), self-application $\delta$ (`propExtDelta`), propositional and tautological extensionality signatures (`propextTy`, `tautextTy`), and the derivation `tautextFromPropext` of $\mathsf{tautext}$ from $\mathsf{propext}$.
   - Closed counterexamples $\omega : \top$ (`propExtOmegaFn`) and $\Omega = \delta\,\omega : \top$ (`propExtOmegaTerm`) in the empty context, four-step weak-head cycle (`whStep_cycle_propExtOmegaTerm`), and reachability invariant `PropExtOmegaOrbit` proving that $\Omega$ has neither a weak head normal form nor a full normal form (`no_whStep_whnf_propExtOmegaTerm`, `no_convWhStep_whnf_propExtOmegaTerm`, `no_synStep_normalForm_propExtOmegaTerm`, `no_convStep_normalForm_propExtOmegaTerm`).

## Source Correspondence

| Source Section (`lmcs20.tex`) | Lean Module(s) |
|:--- |:--- |
| Introduction (lines 104–138) | [`SyntaxAndReduction.lean`](Papers/arxiv_1911_08174/SyntaxAndReduction.lean), [`TypingAndWerner.lean`](Papers/arxiv_1911_08174/TypingAndWerner.lean) |
| Counterexample to Normalization (lines 139–257) | [`SyntaxAndReduction.lean`](Papers/arxiv_1911_08174/SyntaxAndReduction.lean), [`TypingAndWerner.lean`](Papers/arxiv_1911_08174/TypingAndWerner.lean), [`OpenCounterexample.lean`](Papers/arxiv_1911_08174/OpenCounterexample.lean) |
| A Counterexample Using Propositional Extensionality (lines 258–323) | [`SyntaxAndReduction.lean`](Papers/arxiv_1911_08174/SyntaxAndReduction.lean), [`TypingAndWerner.lean`](Papers/arxiv_1911_08174/TypingAndWerner.lean), [`PropExtCounterexample.lean`](Papers/arxiv_1911_08174/PropExtCounterexample.lean) |
