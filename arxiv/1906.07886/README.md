# Learning with Partially Ordered Representations (`arXiv:1906.07886`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *"Learning with Partially Ordered Representations"* by
Jane Chandlee, Remi Eyraud, Jeffrey Heinz, Adam Jardine, and Jonathan Rawski
(`arXiv:1906.07886`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Learning with Partially Ordered Representations*
- **Author(s)**: Jane Chandlee, Remi Eyraud, Jeffrey Heinz, Adam Jardine, Jonathan Rawski
- **Copyright**: Copyright © 2019 Jane Chandlee, Remi Eyraud, Jeffrey Heinz, Adam Jardine, Jonathan Rawski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1906.07886 (`arXiv:1906.07886v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live in `namespace Papers.arxiv_1906_07886` and are exported via
[Papers/arxiv_1906_07886.lean](Papers/arxiv_1906_07886/). Upstream carriers reused directly
from `Mathlib` and `CslibFrontier` include `FirstOrder.Language`, `FirstOrder.Language.Structure`,
`FirstOrder.Language.Substructure`, `FirstOrder.Language.Hom`, `FirstOrder.Language.Equiv`,
`Cslib.Logic.FO.Locality.gaifmanGraph`, `SimpleGraph.Preconnected`, `Order.Ideal`,
`Order.IsIdeal`, `Order.Ideal.principal`, `Order.PFilter`, `Order.IsPFilter`,
`Order.PFilter.principal`, `Language`, `List.IsInfix`, `List.Sublist`, `CovBy`, and `IsAntichain`.

| Module | Source sections | Main definitions & proved results |
| :--- | :--- | :--- |
| [Structures.lean](Papers/arxiv_1906_07886/Structures.lean) | §§2.2, 3 (`main.tex:347-582`) | `FinRelStructure`, `ObjectModel`, `WordModel`, `IsConnected` (`isConnected_iff_reflTransGen`), `restriction`, `IsSubfactor` (`isSubfactor_iff_exists_injective_hom`), `ConnectedStructureClass` (`PartialOrder`, `OrderBot`, `finite_size_le`), `subfact`, `subfactK`, `subfactUniv`, `subfactKUniv`, `supfact`, Remark 1 (`subfactInPoset_eq_principal_ideal`, `supfactInPoset_eq_principal_pfilter`, `emptySubfact_le`) |
| [WordModels.lean](Papers/arxiv_1906_07886/WordModels.lean) | §§2.1, 2.2, 3 (`main.tex:206-226, 358-386, 506-524, 594-619`) | `wordOrderLang`, `successorModel` ($M^\triangleright$), `precedenceModel` ($M^<$), `sublist_iff_exists_interleaving`, Proposition 1 (`isInfix_iff_isSubfactor_successorStruct`, `isInfix_iff_successorClass_le`), Proposition 2 (`sublist_iff_isSubfactor_precedenceStruct`, `sublist_iff_precedenceClass_le`), `disconnectedExampleABBA` ($S_{ab,ba}$) |
| [Grammars.lean](Papers/arxiv_1906_07886/Grammars.lean) | §§4, 5, 6 (`main.tex:622-710, 844-876`) | `grammarLanguage`, `languageClass`, Proposition 3 (`disjoint_subfact_supfact_of_mem_grammarLanguage`, `inter_subfact_supfact_eq_empty_of_mem_grammarLanguage`), `IsGrammatical` / `IsUngrammatical` entailments (`isLowerSet_isGrammatical`, `isUpperSet_isUngrammatical`), `SolvesLearningProblem`, `minimalUnobserved` existence & antichain uniqueness (`minimalUnobserved_solvesLearningProblem`, `eq_minimalUnobserved_of_antichain`) |
| [BottomUpLearner.lean](Papers/arxiv_1906_07886/BottomUpLearner.lean) | §7 (`main.tex:878-981`) | `QueueOrder`, `nextSupFact` (`mem_nextSupFact_iff`, `mem_nextSupFact_iff_strict`), Algorithm 1 (`bottomUpLearnerLoop`, `bottomUpLearnerWith`, `bottomUpLearner`), Theorem 1 (`bottomUpLearnerWith_solvesLearningProblem`, `bottomUpLearner_solvesLearningProblem`, `bottomUpLearner_language_subset`), minimal-constraint pruning (`bottomUpLearnerMinimal_eq_minimalUnobserved`) |
| [ExamplesAndNotes.lean](Papers/arxiv_1906_07886/ExamplesAndNotes.lean) | §§2.3, 4, 5.1, 5.2, 6, 7 | Text capitalization model (`capModel`, Figure 2 chains, `grammarLanguage_capOnly_iff_all_lowercase`), phonological precedence model & Samala sibilant harmony (`phonoModel`, `samala_allows_ss`, `samala_forbids_four_sibilant_pairs`), joint non-vacuity witness (`nonvacuity_successor_sl2`), and formalization-note counterexample theorems |

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition 1: Models (`main.tex:351-357`) | `FinRelStructure`, `ObjectModel`, `WordModel` |
| Definition 2: Connected structure (`main.tex:495-505`) | `FinRelStructure.IsConnected`, `FinRelStructure.isConnected_iff_reflTransGen` |
| Definition 3 (`def:restriction`, `main.tex:527-531`) | `FinRelStructure.restriction`, `FirstOrder.Language.Substructure` |
| Definition 4: Subfactor / Superfactor (`main.tex:534-536`) | `IsSubfactor`, `isSubfactor_iff_exists_injective_hom` |
| Definitions 5–7: Ideals, Filters, Principal (`main.tex:547-568`) | `Order.IsIdeal`, `Order.Ideal.principal`, `Order.IsPFilter`, `Order.PFilter.principal` |
| Remark 1 (`main.tex:578-582`) | `subfactInPoset_eq_principal_ideal`, `subfactKInPoset_eq_principal_ideal`, `supfactInPoset_eq_principal_pfilter`, `emptySubfact_le` |
| Proposition 1 (`lemma:sub-fact`, `main.tex:596-612`) | `isInfix_iff_isSubfactor_successorStruct`, `isInfix_iff_successorClass_le` |
| Proposition 2 (`main.tex:614-619`) | `sublist_iff_isSubfactor_precedenceStruct`, `sublist_iff_precedenceClass_le` |
| Definition 8 (`def:language`, `main.tex:638-643`) | `grammarLanguage`, `languageClass` |
| Proposition 3 (`zeroInt`, `main.tex:650-655`) | `disjoint_subfact_supfact_of_mem_grammarLanguage`, `inter_subfact_supfact_eq_empty_of_mem_grammarLanguage` |
| Section 5 entailments (`main.tex:706-710`) | `isLowerSet_isGrammatical`, `isUpperSet_isUngrammatical`, `mem_grammarLanguage_iff_isGrammatical` |
| Definition 9 (`def:lp`, `main.tex:857-866`) | `SolvesLearningProblem` |
| Algorithm 1 (`alg2`, `main.tex:890-909`) & `NextSupFact` (`main.tex:927`) | `nextSupFact`, `bottomUpLearnerLoop`, `bottomUpLearnerWith`, `bottomUpLearner` |
| Theorem 1 (`main.tex:956-981`) | `bottomUpLearnerWith_solvesLearningProblem`, `bottomUpLearner_solvesLearningProblem`, `bottomUpLearner_language_subset` |

## Formalization Notes

1. **Injectivity in Definition 4 (`main.tex:534-536, 545`, `arXiv:1906.07886`)**:
   Definition 4 states that $A \sqsubseteq B$ when $A$ is connected and there exist a restriction
   $B'$ of $B$ and a forward homomorphism $h : A \to B'$, without explicitly stating that $h$ is
   bijective onto $B'$ (equivalently, an injective homomorphism $h : A \to B$). Without
   injectivity, the relation fails antisymmetry up to isomorphism even on $\mathrm{Subfact}(M^\triangleright, aa)$:
   `Papers.arxiv_1906_07886.not_antisymm_nonInjSubfactor` constructs a connected 3-element
   V-structure (`vStructAA`) that maps homomorphically into $M^\triangleright(aa)$ (size 2) and
   receives a homomorphism from $M^\triangleright(aa)$, while the two structures are non-isomorphic.
   Requiring $h : A \to B'$ to be bijective (matching the intended restriction-bijection reading
   and the paper's poset observation at `main.tex:545`) makes $\sqsubseteq$ a genuine partial
   order on isomorphism classes of finite connected relational structures (`ConnectedStructureClass.instPartialOrder`)
   while preserving Propositions 1–3, Figures 2–3, and Theorem 1.

2. **Size bound subscript $k$ in Remark 1 (`main.tex:578-580`, `arXiv:1906.07886`)**:
   Remark 1 writes that for $k > 0$, $\mathrm{Subfact}_k(M, w)$ is a principal ideal in
   $\mathrm{Subfact}(M, \Sigma^*)$ with principal element $M(w)$ and $\mathrm{Supfact}_k(M, w)$
   is a principal filter with principal element $M(w)$. When $|M(w)| > k$, however, $M(w)$ does
   not belong to $\mathrm{Subfact}_k(M, w)$, and $\mathrm{Subfact}_k(M, w)$ need not be upward
   directed: `Papers.arxiv_1906_07886.not_isIdeal_subfactKInPoset_counterexample` proves that
   $\mathrm{Subfact}_1(M^\triangleright, ab)$ over $\Sigma = \{a, b\}$ is not an order ideal
   (since $[a]$ and $[b]$ have no common upper bound of size $\le 1$ in $\mathrm{Subfact}(M^\triangleright, ab)$),
   and `Papers.arxiv_1906_07886.not_isPFilter_supfactK_counterexample` proves that the
   size-1-bounded superfactor set of $M^\triangleright(ab)$ is empty and hence not a filter.
   For the unbounded sets $\mathrm{Subfact}(M, w)$ and $\mathrm{Supfact}(M, w)$ (when $M(w)$ is
   connected), and for $\mathrm{Subfact}_k(M, w)$ whenever $|M(w)| \le k$, Remark 1 holds in full
   (`subfactInPoset_eq_principal_ideal`, `subfactKInPoset_eq_principal_ideal`,
   `supfactInPoset_eq_principal_pfilter`, `emptySubfact_le`).

3. **Strict covering order in $\mathrm{NextSupFact}$ (`main.tex:927`, `arXiv:1906.07886`)**:
   The display at `main.tex:927` writes $\mathrm{NextSupFact}(s) = \{S \in \mathrm{Subfact}_k(\Sigma^*) \mid s \sqsubseteq S, \neg\exists S'[s \sqsubseteq S' \sqsubseteq S]\}$ using the non-strict symbol $\sqsubseteq$, which would always be empty (taking $S' = s$). Following the accompanying prose ("least superfactors for $s$", `main.tex:924`), we formalize `nextSupFact` as the strict covering relation `CovBy` (`s ⋖ S`) in `SubfactK M k` (`mem_nextSupFact_iff_strict`).

4. **Antichain proof step in Theorem 1 (`main.tex:956-981`, `arXiv:1906.07886`)**:
   Theorem 1 as stated holds unconditionally for Algorithm 1 as written under every valid FIFO
   queue ordering (`bottomUpLearnerWith_solvesLearningProblem`, `bottomUpLearner_solvesLearningProblem`).
   In the paper's proof of Criterion (3) (`main.tex:974-980`), it is additionally argued that
   Algorithm 1 never inserts a redundant constraint $s \in G$ lying above an unobserved
   subfactor $s' \sqsubset s$, because $s'$ would be dequeued before $s$ is generated by
   $\mathrm{NextSupFact}$. When an observed parent $p$ of $s$ and an unobserved subfactor
   $s' \sqsubset s$ lie at the same BFS depth and $p$ is dequeued before $s'$, however, $s$ passes
   the enqueue filter before $s'$ enters $G$ and is later added to $G$ upon dequeueing.
   `Papers.arxiv_1906_07886.bottomUpLearnerWith_not_antichain_counterexample` exhibits this
   explicitly on the paper's own capitalization model (`capModel (Fin 1)`, $k = 1$, $D = \{\mathtt{a}\}$),
   where Algorithm 1 outputs both $[\mathtt{capital}]$ and $[\mathtt{capital}, \mathtt{a}]$.
   Because Criterion (3) of Definition `def:lp` only requires every constraint $S' \in G'$ of any
   competing grammar to lie above some $S \in G$, Theorem 1 remains completely true; our proof
   establishes via a DAG-invariant induction that Algorithm 1 always includes every minimal
   unobserved constraint (`minimalUnobserved_subset_bottomUpLearnerWith`), and pruning non-minimal
   elements (`bottomUpLearnerMinimal_eq_minimalUnobserved`) recovers the unique antichain solution.
