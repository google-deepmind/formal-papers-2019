# Formalization of `arXiv:1901.09204v1` — *On the class of weakly almost contra-$T^*$-continuous functions*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified during the Lean 4 formalization of
Layth M. Alabdulsada, *On the class of weakly almost contra-$T^*$-continuous functions*,
`arXiv:1901.09204v1` (`main.tex`). Each discrepancy below is
accompanied by a compiling counterexample on topological spaces satisfying all standing assumptions
of the paper and by the amended theorem proved in Lean.

---

### 1. Remark 1, Bullet 3: Semi-Closure vs. Semi-Interior (`main.tex`, line 144; `arXiv:1901.09204v1`)

- **Source statement**: For an operator topological space $(X, \tau, T)$ with
  $T(S) = \mathrm{Cl}(\mathrm{Int}(S))$, Remark 1, bullet 3 states that a $T^*$-open set is
  precisely a semi-open set and $T^*\mathrm{Cl}(S) \equiv \mathrm{sInt}(S)$.
- **Note**: When $T(S) = \mathrm{Cl}(\mathrm{Int}(S))$, $T^*$-open sets coincide with
  semi-open sets (`Papers.arxiv_1901_09204.isTStarOpen_closureInterior_iff_isSemiopen`) and
  $T^*$-closed sets coincide with semi-closed sets
  (`Papers.arxiv_1901_09204.isTStarClosed_closureInterior_iff_isSemiclosed`). Consequently, the
  intersection $T^*\mathrm{Cl}(S)$ of all $T^*$-closed supersets of $S$ equals the *semi-closure*
  $\mathrm{sCl}(S)$, rather than the *semi-interior* $\mathrm{sInt}(S)$.
- **Counterexample (`Papers/arxiv_1901_09204/Examples.lean`)**: On $\mathbb{R}$ with the standard
  Euclidean topology and $S = \{0\}$, $T^*\mathrm{Cl}(\{0\}) = \{0\}$
  (`Papers.arxiv_1901_09204.tStarClosure_closureInterior_singleton_zero_real`), whereas
  $\mathrm{sInt}(\{0\}) = \emptyset$ (`Papers.arxiv_1901_09204.semiinterior_singleton_zero_real`),
  giving $T^*\mathrm{Cl}(\{0\}) \neq \mathrm{sInt}(\{0\})$
  (`Papers.arxiv_1901_09204.tStarClosure_closureInterior_ne_semiinterior_real`).
- **Amended statement (`Papers/arxiv_1901_09204/Defs.lean`)**:
  `Papers.arxiv_1901_09204.tStarClosure_closureInterior_eq_semiclosure` proves
  `tStarClosure TopologyOperator.closureInterior S = semiclosure S` for every subset $S$ of any
  topological space.

---

### 2. Monotonicity of $T$ in Propositions 3, 6, 8, 9 and Corollaries 4, 7 (`main.tex`, lines 203–214, 224–232, 276–283, 299–311; `arXiv:1901.09204v1`)

- **Source statements**:
  - Proposition 3 (lines 203–208) and Corollary 4 (lines 212–214): if
    $f : (X, \tau, T) \to (Y, \delta)$ is weakly almost contra-$T^*$-continuous and $(Y, \delta)$
    is extremally disconnected, then $f$ is almost-$T^*$-continuous (and hence the two notions are
    equivalent).
  - Proposition 6 (lines 224–228) and Corollary 7 (lines 230–232): every weakly almost
    contra-$T^*$-continuous (hence every weakly contra-$T^*$-continuous) function
    $f : (X, \tau, T) \to (Y, \delta)$ is slightly contra-$T^*$-continuous.
  - Proposition 8 (lines 276–283): if $f : (X, \tau, T) \to (Y, \delta)$ is a weakly almost
    contra-$T^*$-continuous surjection, $Y$ is a $\Sigma$-space, and $X$ is contra-$T^*$-compact,
    then $Y$ is $R$-compact.
  - Proposition 9 (lines 299–311): if $f : (X, \tau, T) \to (Y, \delta)$ is weakly almost
    contra-$T^*$-continuous and $Y$ is Urysohn, then $G(f)$ is both $T^*$-regular and contra
    $T^*$-regular.
- **Note**: Definition 6 (`main.tex`, lines 119–121) defines an operator associated with a
  topology $\tau$ on $X$ solely by the condition $U \subseteq T(U)$ for all $U \in \tau$, without
  requiring $T$ to be monotone (`Monotone T`, i.e., $A \subseteq B \implies T(A) \subseteq T(B)$).
  All concrete operators considered in the paper ($T = \mathrm{id}$,
  $T = \mathrm{Int} \circ \mathrm{Cl}$, and $T = \mathrm{Cl} \circ \mathrm{Int}$) are monotone, and
  monotonicity implies that arbitrary unions of $T^*$-open sets are $T^*$-open and hence that
  $T^*\mathrm{Cl}(A)$ is always $T^*$-closed
  (`Papers.arxiv_1901_09204.isTStarClosed_tStarClosure_of_monotone`).
  Without monotonicity of $T$, an intersection of $T^*$-closed sets need not be $T^*$-closed, so
  $T^*\mathrm{Cl}(A)$ can fail to be $T^*$-closed and $T^*\mathrm{Cl}(A) \subseteq A$ does not
  imply that $A$ is $T^*$-closed — the exact step used in the proofs of Propositions 3, 6, 8, and 9.
- **Counterexamples (`Papers/arxiv_1901_09204/Examples.lean` and `Characterizations.lean`)**:
  Equip `ZeroSingletonReal` ($\mathbb{R}$ with the topology $\tau = \{\mathbb{R}, \emptyset, \{0\}\}$
  from Example 2, bullet 1) with `Papers.arxiv_1901_09204.nonmonoSingletonOperator`, defined by
  $T(S) = S$ when $S = \mathbb{R}$ or $S$ is a singleton $\{x\}$ and $T(S) = \emptyset$ otherwise.
  Then $(X, \tau, T)$ satisfies Definition 6, its $T^*$-closed sets are $\emptyset$, $\mathbb{R}$,
  and all co-singletons $\mathbb{R} \setminus \{x\}$, $T^*\mathrm{Cl}(A) = A$ for every
  $A \subseteq \mathbb{R}$ (`Papers.arxiv_1901_09204.tStarClosure_nonmonoSingletonOperator`), and
  $(X, \tau, T)$ is contra-$T^*$-compact
  (`Papers.arxiv_1901_09204.isContraTStarCompact_nonmonoSingletonOperator`), since any cover by
  $T^*$-closed sets admits a subcover of cardinality at most $2$:
  1. For `nonmonoStepToBool` ($x \mapsto \mathrm{decide}(0 \le x)$) into discrete `Bool` (which is
     both extremally disconnected and Urysohn), $f$ is both weakly contra-$T^*$-continuous and
     weakly almost contra-$T^*$-continuous
     (`Papers.arxiv_1901_09204.isWeaklyContraTStarContinuous_nonmonoStepToBool`,
     `Papers.arxiv_1901_09204.isWeaklyAlmostContraTStarContinuous_nonmonoStepToBool`), yet fails to
     be almost $T^*$-continuous
     (`Papers.arxiv_1901_09204.not_isAlmostTStarContinuous_nonmonoStepToBool`),
     fails to be slightly contra-$T^*$-continuous under both the pointwise existential and
     clopen-preimage formulations
     (`Papers.arxiv_1901_09204.not_isSlightlyContraTStarContinuous_nonmonoStepToBool`,
     `Papers.arxiv_1901_09204.not_forall_isClopen_isTStarClosed_preimage_nonmonoStepToBool`), and
     has a graph that is neither $T^*$-regular nor contra $T^*$-regular
     (`Papers.arxiv_1901_09204.not_hasTStarRegularGraph_nonmonoStepToBool`,
     `Papers.arxiv_1901_09204.not_hasContraTStarRegularGraph_nonmonoStepToBool`). An independent
     finite counterexample is also proved in
     `Papers.arxiv_1901_09204.exists_not_monotone_not_isAlmost_and_not_isSlightlyContraTStarContinuous`.
  2. For the identity surjection `nonmonoToDiscreteReal` onto `DiscreteReal` ($\mathbb{R}$ with the
     discrete topology, which is a $\Sigma$-space via
     `Papers.arxiv_1901_09204.isSigmaSpace_discreteReal`), $f$ is weakly almost
     contra-$T^*$-continuous
     (`Papers.arxiv_1901_09204.isWeaklyAlmostContraTStarContinuous_nonmonoToDiscreteReal`), yet
     `DiscreteReal` is not $R$-compact
     (`Papers.arxiv_1901_09204.not_isRCompactSpace_discreteReal`).
- **Amended statements (`Papers/arxiv_1901_09204/Characterizations.lean` and `Properties.lean`)**:
  Adding `(hT : Monotone T)` yields all six results:
  - `Papers.arxiv_1901_09204.IsWeaklyAlmostContraTStarContinuous.isAlmostTStarContinuous`
    (Proposition 3)
  - `Papers.arxiv_1901_09204.isWeaklyAlmostContraTStarContinuous_iff_isAlmostTStarContinuous`
    (Corollary 4)
  - `Papers.arxiv_1901_09204.IsWeaklyAlmostContraTStarContinuous.isSlightlyContraTStarContinuous`
    and
    `Papers.arxiv_1901_09204.IsWeaklyAlmostContraTStarContinuous.isTStarClosed_preimage_of_isClopen`
    (Proposition 6)
  - `Papers.arxiv_1901_09204.IsWeaklyContraTStarContinuous.isSlightlyContraTStarContinuous` and
    `Papers.arxiv_1901_09204.IsWeaklyContraTStarContinuous.isTStarClosed_preimage_of_isClopen`
    (Corollary 7)
  - `Papers.arxiv_1901_09204.IsWeaklyAlmostContraTStarContinuous.isRCompactSpace` (Proposition 8)
  - `Papers.arxiv_1901_09204.IsWeaklyAlmostContraTStarContinuous.hasTStarRegularGraph`,
    `Papers.arxiv_1901_09204.IsWeaklyAlmostContraTStarContinuous.hasContraTStarRegularGraph`, and
    `Papers.arxiv_1901_09204.IsWeaklyAlmostContraTStarContinuous.hasTStarRegularGraph_and_hasContraTStarRegularGraph`
    (Proposition 9)

---

### Minor Typographical Notes (Non-Discrepancies)

- **Definition 9, bullet 1 (`main.tex`, lines 159–160)**: Prints the existentially quantified
  $T^*$-closed subset variable in the definition of slightly contra-$T^*$-continuous as
  $f^{-1}(V)$ ("there exists a $T^*$-closed subset $f^{-1}(V)$ of $X$ with $x \in f^{-1}(V)$ and
  $f(f^{-1}(V)) \subseteqq V$"). Both the standard pointwise existential formulation
  (`Papers.arxiv_1901_09204.IsSlightlyContraTStarContinuous`) and the stronger global
  clopen-preimage property (`∀ V, IsClopen V → IsTStarClosed T (f ⁻¹' V)`) established in the proof
  of Proposition 6 are formalized and verified across Proposition 6, Corollary 7, and Example 2.
- **Proof notation slips**: In the proof of Lemma 1 (line 183), $\mathrm{Int}(\mathrm{Cl}(\cdot))$
  is printed for $\mathrm{Cl}(\mathrm{Int}(\cdot))$; in Proposition 8 (line 281), $y \in S_y \in V_y$
  is printed for $y \in S_y \subseteq V_y$ and $V_{y_i}$ for $S_{y_i}$ inside the $T^*$-closure
  subcover; in Proposition 9 (line 309), the second paragraph writes a complement instead of using
  the $T^*$-closed set $U = T^*\mathrm{Cl}(f^{-1}(\mathrm{Cl}(W)))$ paired with the regular closed
  set $\mathrm{Cl}(V)$; and in Proposition 11 (line 324), $f^{-1}(f(A))$ is printed for $f^{-1}(S)$.
  None of these typographical slips alter the corresponding theorem statements.

## Source & Attribution

- **Title**: *On the class of weakly almost contra-$T^*$-continuous functions*
- **Author(s)**: Layth M. Alabdulsada
- **Copyright**: Copyright © 2019 Layth M. Alabdulsada (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/1901.09204 (`arXiv:1901.09204v1`, `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided on an "as-is" basis without warranties or conditions of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1901_09204/` and the accompanying documentation (`README.md`) are an AI-generated formalization adapted from the `arXiv:1901.09204v1` preprint. No endorsement by or affiliation with the original author is implied.

## Scope

- **Module root & namespace**: `Papers/arxiv_1901_09204/` (`namespace Papers.arxiv_1901_09204`)
- **Verification & axioms**: All definitions, remarks, examples, lemmas, propositions, and corollaries in `arXiv:1901.09204v1` are formalized with `0` `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No megatheorems or open-conjecture hypotheses are used.
- **Reused upstream foundations**:
  - `PaperLib.Topology.Separation.Semiregular` (`TopologicalSpace.IsRegularOpen` and its interior-closure calculus)
  - `PaperLib.Topology.Sets.RegularClosed` (`TopologicalSpace.IsRegularClosed` and regular-closed closure lemmas)
  - `Mathlib.Topology.ExtremallyDisconnected` (`ExtremallyDisconnected`)
  - `Mathlib.Topology.Separation.Regular` (`T25Space` for Urysohn spaces)
- **Statement adjustments (`## Formalization Notes`)**: Propositions 3, 6, 8, and 9 and Corollaries 4 and 7 require monotonicity of the topology operator (`Monotone T`, satisfied by every concrete operator in the paper) so that $T^*\mathrm{Cl}(A)$ is $T^*$-closed under Definition 6, and Remark 1, bullet 3 equates $T^*\mathrm{Cl}(S)$ for $T = \mathrm{Cl} \circ \mathrm{Int}$ with the semi-closure $\mathrm{sCl}(S)$ rather than $\mathrm{sInt}(S)$. Both points are documented with compiling counterexamples in `## Formalization Notes`.

## Mathematical Overview

1. **Generalized Open Sets & Operator Topological Spaces (`Defs.lean`)**:
   - Formalizes pre-open, semi-open, $\alpha$-open, and $\beta$-open sets and their closed duals, closures, and interiors, proving Andrijević's identity $\mathrm{pCl}(S) = S \cup \mathrm{Cl}(\mathrm{Int}(S))$ (`preclosure_eq_union_closure_interior`) alongside $\mathrm{sCl}(S) = S \cup \mathrm{Int}(\mathrm{Cl}(S))$ (`semiclosure_eq_union_interior_closure`).
   - Formalizes topology operators (`IsTopologyOperator`, `TopologyOperator`), $T^*$-open and $T^*$-closed sets (`IsTStarOpen`, `IsTStarClosed`), the $T^*$-closure operator (`tStarClosure`), the canonical operators `TopologyOperator.id`, `TopologyOperator.interiorClosure`, and `TopologyOperator.closureInterior`, $T^*$-continuity and contra-$T^*$-continuity classes, $\Sigma$-spaces (`IsSigmaSpace`), $R$-compactness (`IsRCompactSpace`), contra-$T^*$-compactness (`IsContraTStarCompact`), $T^*$-regular and contra $T^*$-regular graphs (`HasTStarRegularGraph`, `HasContraTStarRegularGraph` over `Set.univ.graphOn f`), and generalized $T^*$-regular closedness / irresoluteness (`IsGTStarRClosed`, `IsATStarRIrresolute`, `IsAlmostGTStarRContinuous`).
2. **Characterizations & Implication Hierarchy (`Characterizations.lean`)**:
   - Proves the $T = \mathrm{Int} \circ \mathrm{Cl}$ characterization Lemma 1 (`isWeaklyAlmostContraTStarContinuous_interiorClosure_iff`), the Remark 2 and diagram implications (`IsWeaklyContraContinuous.isWeaklyContraTStarContinuous`, `IsContraTStarContinuous.isWeaklyContraTStarContinuous`, `IsWeaklyContraTStarContinuous.isWeaklyAlmostContraTStarContinuous`), Propositions 2, 3, 5, and 6, and Corollaries 4 and 7 (establishing both the extremally disconnected equivalence with almost-$T^*$-continuity and slight contra-$T^*$-continuity).
3. **Compactness Transfer, Urysohn Graphs & Generalized $T^*$-Regular Maps (`Properties.lean`)**:
   - Proves Proposition 8 (`IsWeaklyAlmostContraTStarContinuous.isRCompactSpace`), Proposition 9 (`hasTStarRegularGraph`, `hasContraTStarRegularGraph`, `hasTStarRegularGraph_and_hasContraTStarRegularGraph`), Proposition 10 (`IsWeaklyAlmostContraTStarContinuous.isATStarRIrresolute`), and Proposition 11 (`IsAlmostGTStarRContinuous.isWeaklyAlmostContraTStarContinuous`), together with joint non-vacuity witnesses (`threeRegionProj_joint_witness`, `addRight_one_real_interiorClosure_witness`).
4. **Non-Reversibility & Sharpness Counterexamples (`Examples.lean`)**:
   - Formalizes all four non-reversibility counterexamples of Example 2 on $(\mathbb{R}, \{\mathbb{R}, \emptyset, \{0\}\})$ and explicit three-point spaces (`Fin 3`), showing that none of the implications in the Section 3 diagram reverse, plus the compiling counterexamples referenced in `## Formalization Notes`.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`, `arXiv:1901.09204v1`) | Lean Module | Key Declarations (`Papers.arxiv_1901_09204`) |
|:--- |:--- |:--- |
| Sec. 2, Def. 1 & preclosure formula (lines 88–102) | `Defs.lean` | `IsRegularOpen` (reused), `IsRegularClosed` (reused), `IsPreopen`, `IsPreclosed`, `IsSemiopen`, `IsSemiclosed`, `IsAlphaOpen`, `IsAlphaClosed`, `IsBetaOpen`, `IsBetaClosed`, `preclosure`, `semiclosure`, `semiinterior`, `betaClosure`, `preclosure_eq_union_closure_interior` |
| Sec. 2, Defs. 2–5 (lines 103–117) | `Defs.lean`, `Characterizations.lean` | `IsPrecontinuous`, `IsSemicontinuous`, `IsAlphaContinuous`, `IsBetaContinuous`, `IsContraContinuous`, `IsContraPrecontinuous`, `IsAlmostContraContinuous`, `IsAlmostContraPrecontinuous`, `IsWeaklyContraContinuous`, `IsWeaklyContraPrecontinuous`, `IsWeaklyContraBetaContinuous` |
| Sec. 2, Def. 6 & Ex. 1 (lines 119–132) | `Defs.lean`, `Examples.lean` | `IsTopologyOperator`, `TopologyOperator`, `TopologyOperator.id`, `TopologyOperator.interiorClosure`, `isTStarOpen_id` |
| Sec. 2, Def. 7 & Rem. 1 (lines 134–146) | `Defs.lean`, `Examples.lean` | `IsTStarOpen`, `IsTStarClosed`, `tStarClosure`, `tStarClosure_interiorClosure_eq_preclosure`, `tStarClosure_closureInterior_eq_semiclosure`, `tStarClosure_closureInterior_ne_semiinterior_real` |
| Sec. 2, Defs. 8–9 & Def. 10 (extr. disc., lines 148–170) | `Defs.lean` | `IsTStarContinuous`, `IsAlmostTStarContinuous`, `IsContraTStarContinuous`, `IsAlmostContraTStarContinuous`, `IsSlightlyContraTStarContinuous`, `IsWeaklyContraTStarContinuous`, `IsWeaklyAlmostContraTStarContinuous`, `ExtremallyDisconnected` (reused) |
| Sec. 1 (1) & Sec. 3, Lemma 1 (lines 71, 176–184) | `Characterizations.lean` | `isWeaklyAlmostContraTStarContinuous_interiorClosure_iff` |
| Sec. 3, Rem. 2 & Diagram (lines 186–194, 238–246) | `Characterizations.lean` | `IsContraTStarContinuous.isWeaklyContraTStarContinuous`, `IsWeaklyContraTStarContinuous.isWeaklyAlmostContraTStarContinuous`, `IsWeaklyContraContinuous.isWeaklyContraTStarContinuous` |
| Sec. 1 (2) & Sec. 3, Prop. 2 (lines 72, 196–201) | `Characterizations.lean` | `IsAlmostTStarContinuous.isWeaklyAlmostContraTStarContinuous` |
| Sec. 1 (3) & Sec. 3, Prop. 3 (lines 73, 203–208) | `Characterizations.lean`, `Examples.lean` | `IsWeaklyAlmostContraTStarContinuous.isAlmostTStarContinuous`, `not_isAlmostTStarContinuous_nonmonoStepToBool` |
| Sec. 1 (4) & Sec. 3, Cor. 4 (lines 74, 212–214) | `Characterizations.lean` | `isWeaklyAlmostContraTStarContinuous_iff_isAlmostTStarContinuous` |
| Sec. 1 (5) & Sec. 3, Prop. 5 (lines 75, 217–222) | `Characterizations.lean` | `IsAlmostContraTStarContinuous.isWeaklyAlmostContraTStarContinuous` |
| Sec. 1 (6) & Sec. 3, Prop. 6 & Cor. 7 (lines 76, 224–232) | `Characterizations.lean`, `Examples.lean` | `IsWeaklyAlmostContraTStarContinuous.isSlightlyContraTStarContinuous`, `IsWeaklyAlmostContraTStarContinuous.isTStarClosed_preimage_of_isClopen`, `IsWeaklyContraTStarContinuous.isSlightlyContraTStarContinuous`, `not_isSlightlyContraTStarContinuous_nonmonoStepToBool` |
| Sec. 3, Ex. 2, bullets 1–4 (lines 250–262) | `Examples.lean` | `isSlightlyContraTStarContinuous_zeroSingletonToReal`, `not_isWeaklyAlmostContraTStarContinuous_zeroSingletonToReal`, `isWeaklyAlmostContraTStarContinuous_exampleTwoId2`, `not_isWeaklyContraTStarContinuous_exampleTwoId2`, `isAlmostTStarContinuous_exampleTwoId3`, `not_isAlmostContraTStarContinuous_exampleTwoId3`, `isAlmostContraTStarContinuous_exampleTwoId4`, `not_isAlmostTStarContinuous_exampleTwoId4` |
| Sec. 1 (7) & Sec. 3, Defs. 11–12 & Prop. 8 (lines 77, 264–283) | `Defs.lean`, `Properties.lean`, `Examples.lean` | `IsSigmaSpace`, `IsRCompactSpace`, `IsContraTStarCompact`, `IsWeaklyAlmostContraTStarContinuous.isRCompactSpace`, `not_isRCompactSpace_discreteReal` |
| Sec. 1 (8) & Sec. 3, Defs. 13–14 & Prop. 9 (lines 78, 284–311) | `Defs.lean`, `Properties.lean`, `Examples.lean` | `T25Space` (reused), `HasTStarRegularGraph`, `HasContraTStarRegularGraph`, `IsWeaklyAlmostContraTStarContinuous.hasTStarRegularGraph`, `IsWeaklyAlmostContraTStarContinuous.hasContraTStarRegularGraph`, `IsWeaklyAlmostContraTStarContinuous.hasTStarRegularGraph_and_hasContraTStarRegularGraph`, `not_hasTStarRegularGraph_nonmonoStepToBool`, `not_hasContraTStarRegularGraph_nonmonoStepToBool` |
| Sec. 1 (9)–(10) & Sec. 3, Def. 14 & Props. 10–11 (lines 79–80, 292–295, 313–325) | `Defs.lean`, `Properties.lean` | `IsGTStarRClosed`, `IsATStarRIrresolute`, `IsAlmostGTStarRContinuous`, `IsWeaklyAlmostContraTStarContinuous.isATStarRIrresolute`, `IsAlmostGTStarRContinuous.isWeaklyAlmostContraTStarContinuous` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_1901_09204/Defs.lean` | 955 |
| `Papers/arxiv_1901_09204/Characterizations.lean` | 403 |
| `Papers/arxiv_1901_09204/Properties.lean` | 411 |
| `Papers/arxiv_1901_09204/Examples.lean` | 946 |
| **Total (`Papers/arxiv_1901_09204/`)** | **2,715** |
