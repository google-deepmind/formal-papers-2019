# $Ps$-normal and $Ps$-Tychonoff spaces (`arXiv:1907.08762v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of every definition, theorem, corollary, and example in *"${Ps}$-normal and ${Ps}$-Tychonoff spaces"* by Sagarmoy Bag, Ram Chandra Manna, and Sourav Kanti Patra (`arXiv:1907.08762v1`). All proofs are verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Reference source: `main.tex` (`arXiv:1907.08762v1`, Sagarmoy Bag, Ram Chandra Manna, Sourav Kanti Patra, *"$Ps$-normal and $Ps$-Tychonoff spaces"*).

### Mathematical Statement Issue

#### 1. Theorem 3.3 (`main.tex`, Section 3, lines 199–203)

- **Printed statement**:
  > **Theorem 3.3.** *If $X$ is Pseudocompact but not Tychonoff, then $X$ is not $Ps$-normal.*
  > Therefore $\mathbb{R}$ with co-finite topology is not $Ps$-normal.
- **Why the literal conclusion is false**: Any finite indiscrete topological space with at least two points—for example, $X = \mathrm{Fin}\,2$ equipped with the indiscrete topology $\top$—is compact (hence pseudocompact) and normal (hence $Ps$-normal, witnessed by the identity homeomorphism), but fails to be $T_0$ and therefore is not Tychonoff (`T35Space`).
- **Context and intended statement**: Line 191 explicitly states that the results of Section 3 follow *"On using the arguments of Theorems 2.1, 2.5, 2.9, 2.2, 2.4, 2.8 closely, we get the following properties respectively"*, making Theorem 3.3 the $Ps$-Tychonoff counterpart of Theorem 2.5 (*"If $X$ is pseudocompact but not normal, then $X$ is not $Ps$-normal"*). The intended conclusion of Theorem 3.3 is *"then $X$ is not $Ps$-Tychonoff"*.
- **Formalized counterexample and repair** (in [`Papers/arxiv_1907_08762/PsTychonoff.lean`](Papers/arxiv_1907_08762/PsTychonoff.lean)):
  - Counterexample to the literal statement: `Papers.arxiv_1907_08762.counterexample_theorem_3_3` (`(Fin 2, ⊤)` is pseudocompact and $Ps$-normal, yet not `T35Space`).
  - Sharp amended theorem: `Papers.arxiv_1907_08762.not_isPsTychonoff_of_isPseudocompact_of_not_t35Space`.
  - Application to $(\mathbb{R}, \tau_{\mathrm{cofinite}})$: `Papers.arxiv_1907_08762.not_isPsTychonoff_cofiniteReal` (from the amended Theorem 3.3) and `Papers.arxiv_1907_08762.not_isPsNormal_cofiniteReal` (verifying that $(\mathbb{R}, \tau_{\mathrm{cofinite}})$ is also not $Ps$-normal).

### Minor Typographical Slips Amended in Formalization

- **Theorem 2.2(b) (`main.tex`, Section 2, lines 107 and 116)**: Writes *"$Ps$-compact"* instead of *"$Ps$-normal"* in the conclusion of Theorem 2.2(b) and at the end of the proof of Theorem 2.2(a); formalized with conclusion `IsPsNormal X` in `isPsNormal_of_isCCNormal_of_subset_isCountablyCompact` ([`PsNormal.lean`](Papers/arxiv_1907_08762/PsNormal.lean)).
- **Example 2.6 (`main.tex`, Section 2, line 145)**: Writes *"$(\mathbb{R}, \tau_c)$ is $CC$-compact"* instead of *"$CC$-normal"* (matching the surrounding text on lines 78 and 142); formalized as `isCCNormal_cocountableReal` ([`PsNormal.lean`](Papers/arxiv_1907_08762/PsNormal.lean)).
- **Proof of Theorem 2.8 (`main.tex`, Section 2, line 166)**: Writes *"each $X_\alpha$ is pseudocompact"* instead of *"each $X_\alpha$ is $Ps$-normal"* (as stated in Theorem 2.8 on line 162 and used immediately thereafter); formalized with hypothesis `∀ α : Λ, IsPsNormal (X α)` in `isPsNormal_sigma` ([`PsNormal.lean`](Papers/arxiv_1907_08762/PsNormal.lean)).
- **Example 3.11 (`main.tex`, Section 3, line 252)**: Writes `\{(x,\infty): a \in \mathbb{R}\}` with bound variable `x` in place of `a`; formalized using the upper topology `Topology.WithUpper ℝ` in `normalSpace_withUpperReal` and `not_isPsTychonoff_withUpperReal` ([`PsTychonoffExamples.lean`](Papers/arxiv_1907_08762/PsTychonoffExamples.lean)).
- **Proof of Theorem 4.1 (`main.tex`, Section 4, line 288)**: Writes *"$C$-compact"* instead of *"$C$-Tychonoff"* and *"$f(x) \in f(A)$"* instead of *"$f(x) \notin f(A)$"*; formalized with `IsCTychonoff X` and `f x ∉ f '' A` in `exists_continuous_unitInterval_of_isCTychonoff_of_frechetUrysohnSpace` ([`SpecialResults.lean`](Papers/arxiv_1907_08762/SpecialResults.lean)).
- **Proof of Corollary 4.2 (`main.tex`, Section 4, line 298)**: Introduces $h : X \mapsto [0, 1]$ and then refers to $f(a), f(b), f(x)$; formalized consistently with $h$ in `t25Space_of_isCTychonoff_of_frechetUrysohnSpace` ([`SpecialResults.lean`](Papers/arxiv_1907_08762/SpecialResults.lean)).
- **Proof of Theorem 4.3 (`main.tex`, Section 4, line 307)**: Writes *"$A$ is $C$-normal and Frechet"* instead of *"$X$ is $C$-normal and Frechet"*; formalized with `[FrechetUrysohnSpace X]` and `IsCNormalWitness f` in `exists_continuous_unitInterval_of_isCNormal_of_frechetUrysohnSpace` ([`SpecialResults.lean`](Papers/arxiv_1907_08762/SpecialResults.lean)).

## Source & Attribution

- **Title**: *$Ps$-normal and $Ps$-Tychonoff spaces*
- **Author(s)**: Sagarmoy Bag, Ram Chandra Manna, Sourav Kanti Patra
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1907.08762 (`arXiv:1907.08762v1`); arXiv math.GN (2019)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_1907_08762/Defs.lean`](Papers/arxiv_1907_08762/Defs.lean): set-level pseudocompactness (`IsPseudocompactSet`), subspace homeomorphism restriction (`IsHomeomorphOn`), and witness/space definitions for $C$-, $CC$-, $L$-, and $Ps$-normality and Tychonoffness (Definitions 1.1, 1.2, and 3.1).
- [`Papers/arxiv_1907_08762/PsNormal.lean`](Papers/arxiv_1907_08762/PsNormal.lean): Section 2 theory of $Ps$-normal spaces (Theorems 2.1–2.9 and Examples 2.3, 2.6).
- [`Papers/arxiv_1907_08762/PsTychonoff.lean`](Papers/arxiv_1907_08762/PsTychonoff.lean): Section 3 theory of $Ps$-Tychonoff spaces (Theorems 3.2–3.8, 3.10, 3.13 and Alexandroff duplicate descent for Questions 3.14–3.15).
- [`Papers/arxiv_1907_08762/PsTychonoffExamples.lean`](Papers/arxiv_1907_08762/PsTychonoffExamples.lean): Section 3 separation and independence counterexamples (Examples 3.9, 3.11, and 3.12).
- [`Papers/arxiv_1907_08762/SpecialResults.lean`](Papers/arxiv_1907_08762/SpecialResults.lean): Section 4 Urysohn-type separation theorems and $T_{2\frac{1}{2}}$ corollary on Fréchet–Urysohn spaces (Theorems 4.1, 4.3 and Corollary 4.2).

Supporting reusable topological prerequisites in `PaperLib/`:
- `PaperLib/Topology/Compactification/AlexandroffDuplicate.lean`: construction, embeddings, separation, and compactness of the Alexandroff duplicate $A(X)$ (`TopologicalSpace.AlexandroffDuplicate`).
- `PaperLib/Topology/Order/SorgenfreyPlane.lean`: hereditary Lindelöfness and hereditary normality ($T_5$) of the Sorgenfrey line $\mathbb{R}_{\ell}$, and non-normality of the Sorgenfrey plane $\mathbb{R}_{\ell} \times \mathbb{R}_{\ell}$.

## Formalized Results (`namespace Papers.arxiv_1907_08762`)

| Paper Item | Lean Declaration(s) | Module |
|---|---|---|
| Pseudocompact subspace (Sec. 1) | `IsPseudocompactSet`, `isPseudocompactSet_univ_iff` | `Defs.lean` |
| Definition 1.1 ($C$-, $CC$-, $L$-normal) | `IsCNormalWitness`, `IsCNormal`, `IsCCNormalWitness`, `IsCCNormal`, `IsLNormalWitness`, `IsLNormal` | `Defs.lean` |
| Definition 1.2 ($C$-, $L$-Tychonoff) | `IsCTychonoffWitness`, `IsCTychonoff`, `IsLTychonoffWitness`, `IsLTychonoff` | `Defs.lean` |
| Abstract & Def. 3.1 ($Ps$-normal, $Ps$-Tychonoff) | `IsPsNormalWitness`, `IsPsNormal`, `IsPsTychonoffWitness`, `IsPsTychonoff` | `Defs.lean` |
| Theorem 2.1 & Section 2 hierarchy | `isPsNormal_of_normalSpace`, `IsPsNormal.isCCNormal`, `IsCCNormal.isCNormal` | `PsNormal.lean` |
| Theorem 2.2(a)–(b) | `isPsNormal_of_isCNormal_of_subset_isCompact`, `isPsNormal_of_isCCNormal_of_subset_isCountablyCompact` | `PsNormal.lean` |
| Example 2.3 ($\mathbb{R}_{\ell} \times \mathbb{R}_{\ell}$) | `isCNormal_sorgenfreyPlane`, `not_normalSpace_sorgenfreyPlane`, `isPsNormal_sorgenfreyPlane` | `PsNormal.lean` |
| Theorem 2.4 (topological property) | `isPsNormal_of_homeomorph`, `isPsNormal_iff_of_homeomorph` | `PsNormal.lean` |
| Theorem 2.5 (pseudocompact non-normal) | `not_isPsNormal_of_isPseudocompact_of_not_normalSpace` | `PsNormal.lean` |
| Example 2.6 ($(\mathbb{R}, \tau_c)$ & irreducible spaces) | `not_isPsNormal_of_irreducibleSpace_of_not_normalSpace`, `isCCNormal_cocountableReal`, `not_isPsNormal_cocountableReal` | `PsNormal.lean` |
| Theorem 2.7 (pseudocompact sets in $\bigoplus X_\alpha$) | `isPseudocompactSet_sigma_iff` | `PsNormal.lean` |
| Theorem 2.8 (additivity of $Ps$-normality) | `isPsNormal_sigma` | `PsNormal.lean` |
| Theorem 2.9 (Fréchet witness continuity) | `IsPsNormalWitness.continuous_of_frechetUrysohnSpace` | `PsNormal.lean` |
| Tychonoff $\Rightarrow$ $Ps$-Tychonoff | `isPsTychonoff_of_t35Space` | `PsTychonoff.lean` |
| Theorem 3.2 ($Ps$-Tychonoff $\Rightarrow$ $C$-Tychonoff) | `IsPsTychonoff.isCTychonoff`, `IsLTychonoff.isCTychonoff` | `PsTychonoff.lean` |
| Theorem 3.3 (repaired; see `## Formalization Notes`) | `not_isPsTychonoff_of_isPseudocompact_of_not_t35Space`, `not_isPsTychonoff_cofiniteReal`, `not_isPsNormal_cofiniteReal`, `counterexample_theorem_3_3` | `PsTychonoff.lean` |
| Theorem 3.4 (Fréchet witness continuity) | `IsPsTychonoffWitness.continuous_of_frechetUrysohnSpace` | `PsTychonoff.lean` |
| Theorem 3.5 ($L$-Tychonoff upgrade) | `isPsTychonoff_of_isLTychonoff_of_subset_isLindelof` | `PsTychonoff.lean` |
| Theorem 3.6 (topological property) | `isPsTychonoff_of_homeomorph`, `isPsTychonoff_iff_of_homeomorph` | `PsTychonoff.lean` |
| Theorem 3.7 (additivity of $Ps$-Tychonoffness) | `isPsTychonoff_sigma` | `PsTychonoff.lean` |
| Theorem 3.8 ($T_1$ finite-pseudocompact criterion) | `isPsTychonoff_of_t1Space_of_forall_isPseudocompactSet_finite` | `PsTychonoff.lean` |
| Example 3.9 ($\mathbb{R} \cup \{i, j\}$) | `Example3_9Space`, `example3_9Topology`, `t1Space_example3_9`, `not_t2Space_example3_9`, `not_t35Space_example3_9`, `finite_of_isPseudocompactSet_example3_9`, `isPsTychonoff_example3_9` | `PsTychonoffExamples.lean` |
| Theorem 3.10 ($Ps$-Tychonoff Fréchet Lindelöf $\Rightarrow$ $Ps$-normal) | `IsPsTychonoff.isPsNormal_of_frechetUrysohnSpace_of_lindelofSpace` | `PsTychonoff.lean` |
| Example 3.11 ($(\mathbb{R}, \tau_{\mathrm{upper}})$) | `normalSpace_withUpperReal`, `isPsNormal_withUpperReal`, `not_isCTychonoff_withUpperReal`, `not_isPsTychonoff_withUpperReal` | `PsTychonoffExamples.lean` |
| Example 3.12 ($M = G \times H$) | `Example3_12G`, `Example3_12H`, `Example3_12M`, `t35Space_example3_12`, `isPsTychonoff_example3_12`, `countablyCompactSpace_example3_12`, `not_normalSpace_example3_12`, `not_isPsNormal_example3_12` | `PsTychonoffExamples.lean` |
| Theorem 3.13 (hereditary property) | `IsPsTychonoff.subtype` | `PsTychonoff.lean` |
| Questions 3.14–3.15 (Alexandroff duplicate) | `isPsTychonoff_of_isPsTychonoff_alexandroffDuplicate` (hereditary descent; forward directions are open problems in the paper) | `PsTychonoff.lean` |
| Theorem 4.1 (point–compact separation) | `exists_continuous_unitInterval_of_isCTychonoff_of_frechetUrysohnSpace` | `SpecialResults.lean` |
| Corollary 4.2 ($C$-Tychonoff Fréchet $\Rightarrow$ Urysohn) | `t25Space_of_isCTychonoff_of_frechetUrysohnSpace` | `SpecialResults.lean` |
| Theorem 4.3 (compact–compact separation) | `exists_continuous_unitInterval_of_isCNormal_of_frechetUrysohnSpace` | `SpecialResults.lean` |
