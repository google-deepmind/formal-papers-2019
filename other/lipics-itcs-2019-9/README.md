# Small-Set Expansion in Shortcode Graph and the 2-to-2 Conjecture

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2019.9`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Small-Set Expansion in Shortcode Graph and the 2-to-2 Conjecture* (LIPIcs ITCS 2019), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Small-Set Expansion in Shortcode Graph and the 2-to-2 Conjecture*
- **Author(s)**: Boaz Barak, Pravesh K. Kothari, and David Steurer
- **Copyright**: Copyright © Boaz Barak, Pravesh K. Kothari, and David Steurer (retained under CC BY 3.0).
- **Source**: `lipics-itcs-2019-9`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2019.9; LIPIcs ITCS 2019
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** The paper's five soundness and expansion conjectures (`DKKMSSoundnessConjecture`, `ShortcodeSoundnessConjecture`, `ShortcodeUniqueSoundnessConjecture`, `GrassmannExpansionConjecture`, `ShortcodeExpansionConjecture`) are defined as explicit `Prop` predicates; Theorems 9, 10, 11 and Lemmas 14, 15, 23, 24 prove unconditional implications and equivalences between them under standard Lean axioms.

## Architecture & Module Map

Root umbrella module: `Papers/lipics_itcs_2019_9.lean` (`namespace Papers.lipics_itcs_2019_9`).

| Module | Contents |
| --- | --- |
| `Papers/lipics_itcs_2019_9/Defs.lean` | Grassmann graph `𝒢(ℓ, n)`, Degree-2 Shortcode graph `𝒮_{ℓ, m}`, consistency tests (Tests 1–4), nice sets (Definitions 5, 7), hypotheses (Hypotheses 2, 4, 6, 8, 13), subspace projections (Definition 16), and homomorphism `φ_B` (Definition 17). |
| `Papers/lipics_itcs_2019_9/Completeness.lean` | Completeness of Tests 1, 2, and 4 (Fact 1, Fact 3, Lemma 12). |
| `Papers/lipics_itcs_2019_9/ExpansionToSoundness.lean` | Equivalence of Test 2 and Test 3 soundness (Lemma 14) and reduction from Shortcode expansion to Test 3 and Test 2 soundness (Lemma 15, Theorem 9). |
| `Papers/lipics_itcs_2019_9/Homomorphism.lean` | Rank-1 matrix characterization over `𝔽₂`, exact degree of `𝒮_{ℓ, m}`, bijectivity and adjacency preservation of `φ_B` (Lemma 18), and nice-set correspondence (Lemma 22). |
| `Papers/lipics_itcs_2019_9/ProjectionDensity.lean` | Euler-product bound `∏ (1 - 2⁻ⁱ) ≥ 288 / 1000`, `GL_n(𝔽₂)` transitivity on Grassmann vertices and edges, unified subspace-projection density theorem, and Lemma 19 (Part 1). |
| `Papers/lipics_itcs_2019_9/ExpansionTransfer.lean` | Exact degree of `𝒢(ℓ, n)`, Lemma 19 (Part 2), preimage staying-probability transfer (Lemma 20), and `GL_n(𝔽₂)` averaging for sets and directed edges (Lemma 21). |
| `Papers/lipics_itcs_2019_9/SoundnessTransfer.lean` | Flag-averaging dimension upgrade, induced Shortcode labeling equivalences, Theorem 10, and Lemma 23. |
| `Papers/lipics_itcs_2019_9/MainTheorems.lean` | Comparison of `shortcodeStayProb` and `graphStayProb`, equivalence of the Grassmann and Shortcode Expansion Hypotheses (Lemma 24 / Theorem 11), and concrete intended-domain witnesses. |

## Formalized Results

| Paper Result | Lean Declaration | Module |
| --- | --- | --- |
| Fact 1 (Grassmann Test 1 completeness) | `Papers.lipics_itcs_2019_9.grassmann_completeness` | `Completeness.lean` |
| Fact 3 (Shortcode Test 2 completeness) | `Papers.lipics_itcs_2019_9.shortcode_completeness` | `Completeness.lean` |
| Lemma 12 (Degree-3 Test 4 completeness) | `Papers.lipics_itcs_2019_9.degree3_shortcode_completeness_exact`, `Papers.lipics_itcs_2019_9.degree3_shortcode_completeness` | `Completeness.lean` |
| Lemma 14 (Unique vs. 2-to-2 Shortcode soundness) | `Papers.lipics_itcs_2019_9.exists_shift_shortcodeUniqueTestProb_ge_half`, `Papers.lipics_itcs_2019_9.uniqueSoundness_implies_shortcodeSoundness`, `Papers.lipics_itcs_2019_9.shortcodeSoundness_implies_uniqueSoundness` | `ExpansionToSoundness.lean` |
| Lemma 15 (Shortcode expansion → Unique soundness) | `Papers.lipics_itcs_2019_9.exists_levelSet_shortcodeStayProb_ge`, `Papers.lipics_itcs_2019_9.shortcodeExpansion_implies_uniqueSoundness` | `ExpansionToSoundness.lean` |
| Theorem 9 (Shortcode expansion → 2-to-2 soundness) | `Papers.lipics_itcs_2019_9.shortcodeExpansion_implies_shortcodeSoundness` | `ExpansionToSoundness.lean` |
| Lemma 18 (`φ_B` graph isomorphism) | `Papers.lipics_itcs_2019_9.shortcodeToGrassmann_adj_iff`, `Papers.lipics_itcs_2019_9.grassmannToShortcode_adj_iff` | `Homomorphism.lean` |
| Lemma 19 (Part 1: full-projection vertex density) | `Papers.lipics_itcs_2019_9.prob_fullProj_ge`, `Papers.lipics_itcs_2019_9.card_fullProj_ge`, `Papers.lipics_itcs_2019_9.card_fullProj_inter_niceSet_ge` | `ProjectionDensity.lean` |
| Lemma 19 (Part 2: full-projection neighbor fraction) | `Papers.lipics_itcs_2019_9.card_neighbors_in_fullProj_exact`, `Papers.lipics_itcs_2019_9.card_neighbors_grassmannGraph` | `ExpansionTransfer.lean` |
| Lemma 20 (Preimage staying probability `= η / 2`) | `Papers.lipics_itcs_2019_9.preimage_graphStayProb_eq_half`, `Papers.lipics_itcs_2019_9.preimage_graphStayProb_ge_half` | `ExpansionTransfer.lean` |
| Lemma 21 (Existence of basis preserving staying prob.) | `Papers.lipics_itcs_2019_9.exists_basis_shortcode_graphStayProb_ge` | `ExpansionTransfer.lean` |
| Lemma 22 (Nice-set correspondence under `φ_B`) | `Papers.lipics_itcs_2019_9.image_grassmannNiceSet_isShortcodeNiceSet`, `Papers.lipics_itcs_2019_9.preimage_shortcodeNiceSet_eq_inter` | `Homomorphism.lean` |
| Theorem 10 (Shortcode soundness → DKKMS soundness) | `Papers.lipics_itcs_2019_9.shortcodeSoundness_implies_dkkmsSoundness` | `SoundnessTransfer.lean` |
| Lemma 23 (Unique Shortcode soundness → DKKMS soundness) | `Papers.lipics_itcs_2019_9.uniqueSoundness_implies_dkkmsSoundness` | `SoundnessTransfer.lean` |
| Lemma 24 / Theorem 11 (Grassmann ↔ Shortcode expansion) | `Papers.lipics_itcs_2019_9.shortcodeExpansion_implies_grassmannExpansion`, `Papers.lipics_itcs_2019_9.grassmannExpansion_implies_shortcodeExpansion`, `Papers.lipics_itcs_2019_9.grassmannExpansion_iff_shortcodeExpansion` | `MainTheorems.lean` |

## Formalization Notes

1. **Nonemptiness condition in Lemma 22 (forward direction):** For an `r`-nice set `S = {V ∈ 𝒱_ℓ | Q ⊆ V ⊆ W}` in `𝒢(ℓ, n)` and a basis `B`, the image `φ_B(S ∩ 𝒱_ℓ(B))` is an `r`-nice set in `𝒮_{ℓ, n - ℓ}` whenever `S ∩ 𝒱_ℓ(B)` is nonempty (`Papers.lipics_itcs_2019_9.image_grassmannNiceSet_isShortcodeNiceSet`). When `S ∩ 𝒱_ℓ(B) = ∅`—for example, if `W` misses one of the first `ℓ` coordinate directions in basis `B`—the image is empty, which is not a `1`-nice set in `𝒮_{ℓ, n - ℓ}` since any single nonzero linear constraint over `𝔽₂` is satisfiable. The compiling witness `Papers.lipics_itcs_2019_9.lemma22_nonempty_necessary` establishes this on `𝒢(2, 4)` with `Q = ⊥` and `W = {v | v 0 = 0}`: `S` is a nonempty `1`-nice set in `𝒢(2, 4)`, yet `S ∩ 𝒱_2(id) = ∅` and `∅` is not `1`-nice in `𝒮_{2, 2}`. In every downstream application (Theorem 10, Lemma 24 / Theorem 11), positive density `≥ δ > 0` inside `S` automatically supplies the required nonemptiness of `S ∩ 𝒱_ℓ(B)`.
2. **Exact dimension of the target Shortcode graph in Section 3:** In Section 3, the homomorphism `φ_B` maps `𝒱_ℓ(B) ⊆ 𝒢(ℓ, n)` bijectively onto `Mat_{ℓ, n - ℓ}(𝔽₂)`, i.e. the vertex set of `𝒮_{ℓ, n - ℓ}` (the paper occasionally writes `𝒮_{ℓ, n}` as shorthand when `n ≫ ℓ`). The formalization tracks the exact dimensions `ℓ × (n - ℓ)` throughout `Homomorphism.lean`, `ExpansionTransfer.lean`, `SoundnessTransfer.lean`, and `MainTheorems.lean`, matching the exact degrees `|N_{𝒢(ℓ, n)}(V)| = 2 · (2^ℓ - 1) · (2^{n - ℓ} - 1)` and `|N_{𝒮_{ℓ, n - ℓ}}(M)| = (2^ℓ - 1) · (2^{n - ℓ} - 1)` (yielding the exact factor `1 / 2` in Lemma 19 and Lemma 20).
3. **Parameter domains for expansion and soundness hypotheses:**
   - In Hypothesis 6 (`Papers.lipics_itcs_2019_9.GrassmannExpansionConjecture`), we require `0 < η < 1` and `S.Nonempty` (for `η ≥ 1`, every set has expansion `≤ 1`, and for `S = ∅`, expansion is undefined).
   - In Hypotheses 2, 4, and 13 (`DKKMSSoundnessConjecture`, `ShortcodeSoundnessConjecture`, `ShortcodeUniqueSoundnessConjecture`), the informal asymptotic quantifier "for sufficiently large `n ≫ ℓ`" is formalized as `∃ ℓ₀, ∀ ℓ ≥ ℓ₀, ∃ n₀, ∀ n ≥ n₀`.
   - In Theorem 10, the paper's `DKKMSSoundnessConjecture` asks for subspaces `Q ⊆ W` of exact dimensions `dim Q = r` and `dim W = n - r`, whereas `preimage_constraintSet_eq_inter` yields `dim Q₀ ≤ r` and `codim W₀ ≤ r`. We bridge this cleanly via the flag-averaging upgrade `Papers.lipics_itcs_2019_9.exists_exactDim_niceSet_density_ge`.
4. **Degree-3 Shortcode Test 4 completeness (Lemma 12):** For `y ≠ 0`, `z ≠ 0`, and `1 ≤ ℓ`, when `a` is sampled uniformly from `𝔽₂^ℓ \ {0}` (and `b ~ 𝔽₂^m, c ~ 𝔽₂^n`), the acceptance probability is identically `3 / 4` (`Papers.lipics_itcs_2019_9.degree3_shortcode_completeness_exact`). When `a` is sampled uniformly from all of `𝔽₂^ℓ` (including `a = 0`), the acceptance probability is `3 / 4 + 2^{-(ℓ + 2)} ≥ 3 / 4` (`Papers.lipics_itcs_2019_9.degree3_shortcode_completeness`), and holds for all `y, z`.
5. **Factorization of Lemma 23:** Because Grassmann edge agreement on `φ_B⁻¹(M), φ_B⁻¹(M + a bᵀ)` corresponds identically to Test 2 acceptance of `inducedShortcodeLabeling` (`Papers.lipics_itcs_2019_9.grassmannAgree_shortcodeToGrassmann_iff`), Lemma 23 (`uniqueSoundness_implies_dkkmsSoundness`) factors cleanly by composing Lemma 14 (`uniqueSoundness_implies_shortcodeSoundness`) with Theorem 10 (`shortcodeSoundness_implies_dkkmsSoundness`).
6. **Concrete intended-domain non-vacuity witnesses:** `MainTheorems.lean` includes compiling witnesses on `𝒢(2, 4)`, `𝒮_{2, 2}`, and `Ten_{2, 2, 2}`: `grassmann_degree_2_4` (`18`), `shortcode_degree_2_2` (`9`), `grassmann_completeness_witness_2_4` (`= 1`), `shortcode_completeness_witness_2_2` (`= 1`), and `degree3_shortcode_witness_2_2_2` (`= 3 / 4`).
