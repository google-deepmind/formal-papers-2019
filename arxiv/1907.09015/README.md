# Formalization of `arXiv:1907.09015v1` — *A category for bijective combinatorics*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) of Peter G. Doyle's paper *"A category for
bijective combinatorics"* (`arXiv:1907.09015v1`), covering Sections 1–6 together with Appendix A
(*Sidestepping division*) and Appendix B (*Koenig's proof*). All paper declarations live in
`namespace Papers.arxiv_1907_09015`.

## Formalization Notes

The notes below record minor notational and statement discrepancies encountered while formalizing
Peter G. Doyle, *"A category for bijective combinatorics"*, `arXiv:1907.09015v1` (submitted
21 July 2019; manuscript dated *Version 16 dated 20 June 2019*), from the compiled LaTeX source
`zzz.tex`. Each item includes a compiling counterexample on non-empty finite sets satisfying the
standing assumptions of the paper, together with the repaired statement formalized in Lean.

---

### 1. Transposed Summands in the Disjoint Union of Matchings (Section 2, lines 218–230)

- **Compiled source (`arXiv:1907.09015v1`, `zzz.tex` lines 218–230)**:
  For matchings $f : A \Rrightarrow B$ and $g : C \Rrightarrow D$ between finite sets, line 228
  writes
  $$f + g : A + B \Rrightarrow C + D$$
  rather than $f + g : A + C \Rrightarrow B + D$ (the convention used everywhere in Sections 4–6,
  e.g. lines 433–435 and lines 609–629).
- **Counterexample (`exists_equiv_not_sum_transposed` in `Subtraction.lean`)**:
  Taking non-empty finite sets $A = B = \mathrm{Fin}\,1$ and $C = D = \mathrm{Fin}\,2$ with
  identity matchings $f = \mathrm{id}_A$ and $g = \mathrm{id}_C$, one has $|A + B| = 2 \neq 4 =
  |C + D|$, so no bijection $A + B \simeq C + D$ exists (`IsEmpty (Fin 1 ⊕ Fin 1 ≃ Fin 2 ⊕ Fin 2)`).
- **Formalized statement**:
  Disjoint union of matchings is modeled by `Equiv.sumCongr : (α ≃ β) → (γ ≃ δ) → (α ⊕ γ ≃ β ⊕ δ)`
  (and on cobordisms by `SignedSet.Cobordism.add : (A ⟶ B) → (C ⟶ D) → (A + C ⟶ B + D)`).

---

### 2. Plain Function Arrow and Escape Hypothesis in Section 3 (lines 273–276 and Corollary 2, lines 288–304)

- **Compiled source (`arXiv:1907.09015v1`, `zzz.tex` lines 273–276 and lines 288–304)**:
  1. In the proof of Theorem 1 (lines 273–276), the text remarks that for finite $C$, the escape
     iteration applies to *any* function $f : A + C \to B + C$ to yield a function
     $\mathrm{cancel}(C, f) : A \to B$, preserving injectivity and surjectivity.
  2. In Corollary 2 (*Repeated subtraction*, lines 288–304), line 291 assumes a plain function
     $f : A + (C \cup D) \to B + (C \cup D)$ (written with `\to` rather than `\eq` $= \Rrightarrow$),
     whereas line 301 concludes that
     $\mathrm{cancel}(D, \mathrm{cancel}(C, f)) = \mathrm{cancel}(C \cup D, f) =
     \mathrm{cancel}(C, \mathrm{cancel}(D, f)): A \Rrightarrow B$ is a matching (bijection).
- **Counterexamples (`Subtraction.lean`)**:
  1. **Non-termination on non-injective maps (`exists_surjective_not_eventuallyHits_stepSum`)**:
     On non-empty finite sets $A = \mathrm{Fin}\,2$, $B = \mathrm{Fin}\,1$, and $C = \mathrm{Fin}\,1$,
     the surjective map $f : A \oplus C \to B \oplus C$ sending $\mathrm{inl}\,0 \mapsto
     \mathrm{inl}\,0$, $\mathrm{inl}\,1 \mapsto \mathrm{inr}\,0$, and $\mathrm{inr}\,0 \mapsto
     \mathrm{inr}\,0$ traps $1 \in A$ in the fixed point inside $C$ forever, so its forward orbit
     never escapes $C$.
  2. **Non-bijectivity for plain maps (`exists_map_union_escape_not_bijective`)**:
     On non-empty finite sets $A = B = \mathrm{Fin}\,2$ and $C = D = \{0\} \subseteq \mathrm{Fin}\,1$,
     the constant map $f : A \oplus (C \cup D) \to B \oplus (C \cup D)$ sending every input to
     $\mathrm{inl}\,0$ escapes $C \cup D$ in zero steps for every $a \in A$, yet the induced map
     $A \to B$ is constant and therefore not a matching $A \simeq B$.
- **Formalized statements**:
  - When $f : \alpha \oplus \gamma \to \beta \oplus \gamma$ is injective and $\gamma$ is finite,
    every orbit starting in $\alpha$ escapes $\gamma$ (`eventuallyHits_stepSum_of_injective`)
    and the induced map $\alpha \to \beta$ is injective (`cancelOfInjective_injective`).
  - When $\gamma$ is finite, $f$ is surjective, and every orbit from $\alpha$ escapes $\gamma$, the
    induced map $\alpha \to \beta$ is surjective (`cancelOfEscape_surjective`).
  - In Corollary 2, assuming $f$ is a matching (`f : α ⊕ ↥(C ∪ D) ≃ β ⊕ ↥(C ∪ D)` for finite sets
    `C, D : Set γ`, not necessarily disjoint, or `f : α ⊕ (γ ⊕ δ) ≃ β ⊕ (γ ⊕ δ)` for disjoint sums)
    yields the full repeated-subtraction identities as matchings `α ≃ β` (`cancelSet_union`,
    `cancel_cancelSet_union`, `cancel_cancel`, and `cancel_sum_repeated`).

---

### 3. Inclusion Target `$B \subset Y \geq 0$` vs. `$B \subset X$` in Corollary 7 (Section 6, lines 703–720)

- **Compiled source (`arXiv:1907.09015v1`, `zzz.tex` lines 703–720, *The Garsia-Milne involution principle*)**:
  Line 704 writes:
  > If $A \subset X \geq 0$, $B \subset Y \geq 0$, $\phi : Y \Rrightarrow X \setminus A$,
  > $\psi : X \setminus B \Rrightarrow Y$ then $h = (\mathrm{id}(A) + \mathrm{create}(\phi))
  > \triangleleft (\mathrm{id}(B) - \mathrm{create}(\psi)): A \Rrightarrow B$ ...

  Here `$B \subset Y \geq 0$` is a slip for `$B \subset X$` with `$X, Y \geq 0$` (compare Corollary 6
  on line 658, which assumes $A, B \subset X$; line 701, *"If we restrict to unsigned sets
  $X, Y \geq 0$ we recover the Garsia-Milne involution principle"*; line 351, which defines signed
  set difference $X \setminus B$ only when $B \subset X$; and line 762, which decomposes
  $X + Y = B + (X \setminus B) + Y$).
- **Counterexamples (`exists_garsiaMilne_b_subset_y_counterexample` and `SignedFinset.exists_garsiaMilne_b_subset_y_counterexample` in `InvolutionPrinciple.lean`)**:
  Take non-empty finite subsets of $\mathbb{N}$ with strict inclusions:
  $$X = \{0, 1, 2, 3\}, \quad Y = \{1, 2, 4\}, \quad A = \{0\} \subsetneq X, \quad
    B = \{1, 4\} \subsetneq Y.$$
  Then $X \setminus A = \{1, 2, 3\}$ and $X \setminus B = \{0, 2, 3\}$ both have cardinality
  $3 = |Y|$, so matchings $\phi : Y \simeq X \setminus A$ and $\psi : X \setminus B \simeq Y$ exist,
  whereas $|A| = 1 \neq 2 = |B|$, so no matching $A \simeq B$ exists.
- **Formalized statements**:
  With $A, B \subseteq X$ and unsigned finite sets $X, Y$, `garsiaMilneEquiv` and
  `SignedFinset.garsiaMilneEquiv` extract the matching $A \simeq B$ from the cobordism composite
  $(\mathrm{id}(A) + \mathrm{create}(\phi)) \triangleleft (\mathrm{id}(B) - \mathrm{create}(\psi))$
  and establish its `nestUntil` orbit characterization (`coe_garsiaMilneEquiv_apply`,
  `SignedFinset.coe_garsiaMilneEquiv_apply`).

## Source & Attribution

- **Title**: *A category for bijective combinatorics*
- **Author**: Peter G. Doyle
- **Public-Domain Dedication / Copyright Notice** (retained from `zzz.tex`, lines 6–12):
  *"No Copyright — The authors hereby waive all copyright and related or neighboring rights to this work, and dedicate it to the public domain. This applies worldwide."*
- **Source**: https://arxiv.org/abs/1907.09015v1 (`arXiv:1907.09015v1`, submitted 21 July 2019; manuscript dated *Version 16 dated 20 June 2019*; staged TeX: `zzz.tex`)
- **Source Paper License**: CC0 1.0 Universal (`CC0 1.0`) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/; legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided "as-is", without warranties of any kind, as set forth in Section 4(b) of the CC0 1.0 Universal legal code (https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation & Non-Endorsement Notice**: The Lean 4 modules (`Papers/arxiv_1907_09015/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint. No endorsement by or affiliation with the original author is implied.

## Scope

- **Lean module root & namespace**: `Papers/arxiv_1907_09015/*.lean` (`namespace Papers.arxiv_1907_09015`)
- **Verification & axioms**: All definitions, theorems, corollaries, and appendices of the compiled preprint (`zzz.tex` through `\end{document}`) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, zero megatheorems, and zero assumed open conjectures.
- **Statement discrepancies**: Three minor typographical/notational slips in the compiled `.tex` source (Section 2 line 228, Section 3 lines 273–276 and 288–304, and Section 6 line 704) are documented in `## Formalization Notes` alongside compiling counterexamples on non-empty finite sets and sharp amended statements.

## Mathematical Overview

All declarations below reside in `namespace Papers.arxiv_1907_09015` (except standard Mathlib primitives explicitly prefixed with `Equiv.` or `CategoryTheory.`).

1. **Simple and Repeated Subtraction (`Subtraction.lean`)**:
   - Formalizes guarded general orbit recursion (`EventuallyHits`, `hittingTime`, `nestUntil`) satisfying Doyle's fixed-point equation `nestUntil_eq_dite` without unguarded non-termination defaults.
   - Proves Theorem 1 (*Simple subtraction*) via `cancel : (α ⊕ γ ≃ β ⊕ γ) → (α ≃ β)` for arbitrary (possibly infinite) `α, β` and `[Finite γ]`, matching both Theorem 1 and the Dedekind-finite/infinite-$A, B$ aside (`zzz.tex:282–286`), together with injective and surjective escape lemmas (`cancelOfInjective_injective`, `cancelOfEscape_surjective`).
   - Proves Corollary 2 (*Repeated subtraction*) both for non-disjoint finite sets `C, D : Set γ` (`cancelSet`, `cancelSet_union`, `cancel_cancelSet_union`) and for disjoint sum types (`cancel_cancel`, `cancel_sum_repeated`).
2. **Matchings and Signed Sets (`SignedSet.lean`)**:
   - Models the category $\mathbf{NSet}$ of finite sets and bijections via `NSet := CategoryTheory.Core FintypeCat` (whose categorical composition `f ≫ g` agrees with Doyle's diagrammatic composition `(f ◁ g)(x) = g(f(x))`).
   - Develops signed finite sets at both the type level (`SignedSet`, supporting `0`, `+`, `-`, binary `-`, `ofUnsigned`, `IsUnsigned`, `abs`, and `eulerChar`) and the subset/ambient-set levels (`SignedFinset α` and `SignedSubset X`, supporting set inclusion $A \subseteq B \iff |A| \subseteq |B|$, relative difference $B \setminus A \subseteq B$, the antisymmetric partial order $A \le B \iff A^+ \subseteq B^+ \land B^- \subseteq A^-$, the unsigned characterization $0 \le A \iff A\text{ unsigned} \iff A = A^+$, and complement splittings).
3. **Cobordisms and the Category $\mathbf{ZSet}$ (`Cobordism.lean`)**:
   - Defines cobordisms `SignedSet.Cobordism A B` (`A.pos ⊕ B.neg ≃ A.neg ⊕ B.pos`), composition `SignedSet.Cobordism.comp` via `cancel` over $|B| = B^+ + B^-$, Corollary 3 (`comp_assoc`, `comp_assoc_left`, `comp_assoc_right`), and Corollary 4 (*Chain associativity*, `compChain_toEquiv` and `unsignedEquiv_compChain_eq_cancel`, showing that composing a chain of $n$ cobordisms reduces to a single cancellation of $|A_1| + \dots + |A_{n-1}|$).
   - Instantiates `CategoryTheory.Category SignedSet` ($\mathbf{ZSet}$), constructs the fully faithful embedding `nsetToZSet : NSet ⥤ SignedSet` (`unsignedEquiv_comp`), establishes the structural rewiring calculus (`ofEquiv_comp`, `comp_ofEquiv`, `isoOfEquiv`), and proves that $\mathbf{ZSet}$ is not a groupoid (`SignedSet.exists_cobordism_not_isIso`).
4. **Cobordism Arithmetic and Signed Subtraction (`Arithmetic.lean`)**:
   - Formalizes cobordism sum (`add`), contravariant negation (`neg`, with `neg_comp`), difference (`sub`), identity decomposition $\mathrm{id}(A) = \mathrm{id}(A^+) - \mathrm{id}(A^-)$ (`posSubNegIso_sub_id`), and creation/destruction cobordisms (`createObj`, `destroyObj`, `createHom`, `destroyHom`) with all underlying-matching and sign/modulus invariance identities (`zzz.tex:558–600`).
   - Proves Section 5's Corollary 5 (*Signed subtraction*, `signedSub`) and verifies that setting $C = D$ and $g = \mathrm{id}(C)$ on unsigned sets recovers `cancel` (`ofUnsignedEquiv_signedSub_of_equiv`).
5. **The Involution Principle and Manufactured Involutions (`InvolutionPrinciple.lean`)**:
   - Proves Corollary 6 (*The involution principle* for signed sets, `SignedSubset.involutionPrinciple` and `SignedFinset.involutionPrinciple`) and Corollary 7 (*The Garsia–Milne involution principle* for unsigned finite sets, `garsiaMilneEquiv` and `SignedFinset.garsiaMilneEquiv`), establishing the explicit `nestUntil` evaluation formula (`coe_garsiaMilneEquiv_apply`, `SignedFinset.coe_garsiaMilneEquiv_apply`).
   - Constructs the manufactured involutions $\Phi = \mathrm{id}(A) + \phi + \phi^{-1}$ (`manufacturedPhi`) and $\Psi = \mathrm{id}(B) + \psi + \psi^{-1}$ (`manufacturedPsi`) on $X \oplus Y$, proves $\Phi \triangleleft \Phi = \mathrm{id}$ and $\Psi \triangleleft \Psi = \mathrm{id}$, derives both the forward and inverse `nestUntil` formulas (`inl_garsiaMilneEquiv_apply`, `inl_garsiaMilneEquiv_symm_apply`), and verifies multi-step orbit behavior on `Fin 5` (`GarsiaMilneBenchmark.hittingTime_zero`).
6. **Appendices A and B (`SeriesCancellation.lean`, `Koenig.lean`)**:
   - **Appendix A (*Sidestepping division*)**: Formalizes products of signed sets and cobordisms (`SignedSet.instMul`, `eulerChar_mul`, `Cobordism.mulHom`), $\mathbb{N}$-graded signed sets (`SignedSet.Graded`) with Cauchy multiplication, and Garsia–Milne's reciprocal power-series cancellation chain $F \Rrightarrow F \cdot H \cdot K \Rrightarrow G \cdot H \cdot K \Rrightarrow G$ (`reciprocalCancelCobordism`, `reciprocalCancelEquiv`), instantiated on $H = (1 - x)^{-1}$ and $K = 1 - x$ (`finAntidiagCancelEquiv`).
   - **Appendix B (*Koenig's proof*)**: Formalizes Jules König's 1906 proof of the Cantor–Schröder–Bernstein theorem on arbitrary (possibly infinite) types $X, Y$ with $X_1 \subseteq X$, $Y_1 \subseteq Y$, $f : X \simeq Y_1$, and $g : Y \simeq X_1$, proving the backward-chain trichotomy (`Koenig.trichotomy`), periodic-orbit infinite-left extension (`Koenig.extendsLeftForever_of_iterate_eq`), König's explicit piecewise equivalence (`koenigEquiv`), and an infinite benchmark on $\mathbb{N}$ inhabiting all three ancestry classes simultaneously (`Koenig.natBenchmark_all_three_cases`).

## Section-to-Module Mapping

| Source Section (`zzz.tex`) | Lean Module | Key Declarations (in `Papers.arxiv_1907_09015`) |
|:--- |:--- |:--- |
| §2 *Notation* (lines 168–230) | `Subtraction.lean` | `Equiv.trans_apply`, `Equiv.sumCongr`, `exists_equiv_not_sum_transposed` |
| §3 *Simple subtraction*, Thm. 1 (lines 232–286) | `Subtraction.lean` | `EventuallyHits`, `nestUntil`, `nestUntil_eq_dite`, `cancel`, `cancelOfInjective_injective`, `cancelOfEscape_surjective` |
| §3 *Repeated subtraction*, Cor. 2 (lines 288–316) | `Subtraction.lean` | `cancelSet`, `cancelSet_union`, `cancel_cancelSet_union`, `cancel_cancel`, `cancel_sum_repeated` |
| §4 & §4.1 *Signed sets* (lines 318–399) | `SignedSet.lean` | `NSet`, `SignedSet`, `SignedFinset`, `SignedFinset.subset_iff_absSet_subset`, `SignedFinset.nonneg_iff_isUnsigned`, `SignedSubset` |
| §4.2 *Cobordisms*, Cors. 3–4 & $\mathbf{ZSet}$ (lines 400–532) | `Cobordism.lean` | `SignedSet.Cobordism`, `SignedSet.Cobordism.comp_assoc`, `SignedSet.Cobordism.compChain_toEquiv`, `SignedSet.instCategorySignedSet`, `ZSet`, `nsetToZSet` |
| §4.3 *Arithmetic with cobordisms* (lines 533–600) | `Arithmetic.lean` | `SignedSet.Cobordism.add`, `SignedSet.Cobordism.neg`, `SignedSet.Cobordism.sub`, `SignedSet.Cobordism.posSubNegIso_sub_id`, `SignedSet.Cobordism.createObj`, `SignedSet.Cobordism.destroyObj`, `SignedSet.Cobordism.createHom`, `SignedSet.Cobordism.destroyHom` |
| §5 *Signed subtraction*, Cor. 5 (lines 602–655) | `Arithmetic.lean` | `SignedSet.Cobordism.signedSub`, `SignedSet.Cobordism.signedSub_eq_sub_createObj`, `SignedSet.Cobordism.ofUnsignedEquiv_signedSub_of_equiv` |
| §6 *The involution principle*, Cors. 6–7 & manufactured involutions (lines 656–794) | `InvolutionPrinciple.lean` | `SignedSubset.involutionPrinciple`, `SignedFinset.involutionPrinciple`, `garsiaMilneEquiv`, `coe_garsiaMilneEquiv_apply`, `manufacturedPhi`, `manufacturedPsi`, `inl_garsiaMilneEquiv_apply`, `inl_garsiaMilneEquiv_symm_apply` |
| Appendix A *Sidestepping division* (lines 796–870) | `SeriesCancellation.lean` | `SignedSet.instMul`, `SignedSet.eulerChar_mul`, `SignedSet.Cobordism.mulHom`, `SignedSet.Graded.reciprocalCancelCobordism`, `SignedSet.Graded.reciprocalCancelEquiv`, `SignedSet.Graded.finAntidiagCancelEquiv` |
| Appendix B *Koenig's proof* (lines 882–1055) | `Koenig.lean` | `Koenig.StartsInX`, `Koenig.StartsInY`, `Koenig.ExtendsLeftForever`, `Koenig.trichotomy`, `Koenig.extendsLeftForever_of_iterate_eq`, `koenigEquiv` |
