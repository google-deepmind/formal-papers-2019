# Lempel-Ziv-like Parsing in Small Space (`arXiv:1903.01909`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all definitions, lemmas, theorems, remarks, and tightness examples from Kosolobov, Valenzuela, Navarro, and Puglisi, *"Lempel-Ziv-like Parsing in Small Space"* (`arXiv:1903.01909`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Lempel-Ziv-like Parsing in Small Space*
- **Author(s)**: Dmitry Kosolobov, Daniel Valenzuela, Gonzalo Navarro, Simon J. Puglisi
- **Copyright**: Copyright © 2019 Dmitry Kosolobov, Daniel Valenzuela, Gonzalo Navarro, Simon J. Puglisi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1903.01909 (`arXiv:1903.01909v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All declarations live in `namespace Papers.arxiv_1903_01909` and are exported from [`Papers/arxiv_1903_01909.lean`](Papers/arxiv_1903_01909/).

| Paper Reference (`main.tex`) | Mathematical Statement | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| §2 (`main.tex:125–155`) | LZ-like parsings, greedy `LZ`, and optimality `\|LZ(T)\| ≤ \|ws\|` | `HasPrevOcc`, `IsLzLike`, `lzParse`, `length_lzParse_le_of_isLzLike` | `Defs.lean` |
| §2 (`main.tex:157–176`) | Rightmost encoding, abstract bit-cost model, and lossless Elias-delta/gamma bit coder | `rightmostDist`, `rightmostCostBound`, `encodeRightmost`, `decodeTokens_encodeRightmost`, `encodeBitsRightmost`, `length_encodeBitsRightmost_le` | `Encoding.lean` |
| §2 (`main.tex:178–200`) | Empirical entropies `H_0(T)`, `H_k(T)`, and `k`-th order Markov processes | `empiricalEntropy0`, `empiricalEntropy`, `MarkovProcess`, `MarkovProcess.emitProb` | `MarkovEntropy.lean` |
| §3 (`main.tex:203–289`) | `RLZ`, `RLZ_pref`, and `ReLZ` parsing definitions and validity | `rlzParse`, `rlzPrefParse`, `relzParse`, `flatten_relzParse`, `isLzLike_relzParse` | `Defs.lean` |
| Lemma 1 (`lem:entropy-markov`, `main.tex:355–359`) | `n H_k(T) = min_{P ∈ M_k} -log₂ P(T)` | `empiricalEntropy_le_neg_logb_emitProb`, `exists_markovProcess_achieve_empiricalEntropy`, `empiricalEntropy_isLeast_markov` | `EntropyLemmas.lean` |
| Lemma 2 (`lem:parsing-entropy`, `main.tex:361–367`) | Parsing entropy bound (with sharp `+ c / ln 2` term) and disproof of the unadjusted bound | `parsing_entropy_bound`, `parsing_entropy_unadjusted_counterexample` | `EntropyLemmas.lean` |
| Lemma 3 (`lem:entropy`, `main.tex:369–385`) | Rightmost encoding of any `O(n / log_σ n)`-phrase LZ-like parse uses `≤ n H_k(T) + o(n log₂ σ)` bits | `generalCostBound_entropy_bound`, `rightmost_encoding_entropy_bound` | `UpperBound.lean` |
| Remark (`main.tex:388`) | Closest-preceding-equal-phrase encoding achieves the same `n H_k(T) + o(n log₂ σ)` bound | `closestEqualDist`, `closestEqual_encoding_entropy_bound` | `UpperBound.lean` |
| Lemma 4 (`lem:relz-phrases`, `main.tex:390–398`) | `\|ReLZ(T, ℓ)\| ≤ 9 n / log_σ n` for all `ℓ` | `relzParse_length_le` | `RelzPhraseBound.lean` |
| Theorem 1 (`thm:relz-entropy`, `main.tex:402–404`) | Rightmost encoding of `ReLZ(T, ℓ)` uses `≤ n H_k(T) + o(n log₂ σ)` bits (abstract & lossless Elias-delta/gamma) | `relz_rightmost_entropy_bound`, `relz_encodeBitsRightmost_entropy_bound` | `UpperBound.lean` |
| Example 1 (`main.tex:408–414`) | Tillson's (1980) decomposition of `K*_{2^b}` (`b ≥ 3`), exact `ReLZ` parse, `n H_0(T) = n + o(n)`, and failure of non-rightmost and fixed-width `log₂ n` encodings | `hamCycleDecomp_two_pow`, `exampleString`, `relzParse_exampleString_eq`, `exampleString_empiricalEntropy0_le`, `exists_sourceInRef_dist`, `example_nonRightmost_fails_entropy`, `example_fixedWidth_fails_entropy` | `TillsonDecomp.lean`, `TillsonLift.lean`, `ExampleTightness.lean` |
| §5 (`main.tex:421–424`) | Extreme prefix cases `ℓ = 0` and `ℓ = n` give `ẑ = z` | `length_relzParse_zero`, `length_relzParse_length` | `Defs.lean` |
| Theorem 2 (`main.tex:426–517`) | Infinite ternary family with `ℓ = o(n)` and `ẑ = Ω(z log₂ n)` (`ẑ_m ≥ (1/30) z_m log₂ n_m`) | `lowerBoundString`, `tendsto_lowerBoundPrefixLen_div`, `length_lzParse_lowerBoundString_le`, `length_relzParse_lowerBoundString_ge`, `relz_lower_bound`, `relz_lower_bound_infinite_family` | `BinaryBlocks.lean`, `LowerBound.lean` |

## Upstream Libraries Reused

- **`CslibFrontier` / `Cslib`**:
  - `Cslib.Algorithms.Lean.LempelZiv.LZ77` (`bestDist`, `bestDist_spec`, `copyStep`, `iterate_copyStep`) via `CslibFrontier.Algorithms.Lean.LempelZiv.LZ77` for rightmost backward distances and LZ77 copying semantics in `Defs.lean` and `Encoding.lean`.
  - `Cslib.BitString` (`eliasGamma`, `length_eliasGamma`) via `CslibFrontier.Foundations.Data.BitString.List.PrefixFree` for the concrete lossless Elias-delta/gamma bit coder in `Encoding.lean`.
- **`Mathlib`**: real logarithms (`Real.logb`), Gibbs/information inequalities, asymptotic filters (`Filter.Tendsto`), finite bijections (`Equiv`, `Fintype`), and finite sums.

## Formalization Notes

- **Lemma 2 (`lem:parsing-entropy`, `main.tex:361–367`, `arXiv:1903.01909`)**:
  In `main.tex:362`, the printed inequality omits an additive `+ c / ln 2` term arising from bounding the phrase-length entropy `(n - c) log₂(n / (n - c)) ≤ c / ln 2`. Without that term, the inequality fails even for `k = 0` and any constant `C : ℝ` multiplying `c log₂(n / c)`: for `c = 2^m`, the binary string `T = 0^{c + 1}` parsed into `[0], [0, 0]` followed by `c - 2` singletons `[0]`, paired with the strictly positive `0`-th order Markov process assigning probability `1 - 1 / (2(c + 1))` to `0`, satisfies `-log₂ P(T) ≤ 1` and `c log₂(n / c) ≤ 2`, while the single `[0, 0]` phrase alone contributes `log₂ c = m → ∞` to `∑_{i=1}^c log₂(c / c_i)`. We formalize this counterexample publicly as `Papers.arxiv_1903_01909.parsing_entropy_unadjusted_counterexample` under standard Lean axioms, and prove the repaired bound `Papers.arxiv_1903_01909.parsing_entropy_bound` with the explicit `+ c / Real.log 2` term. Because `c = O(n / log_σ n)` in Lemma 3 and Theorem 1, `c / ln 2 = o(n log₂ σ)`, so Lemma 3, Theorem 1, and all downstream results hold as stated.
