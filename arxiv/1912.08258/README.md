# Formalization of `arXiv:1912.08258v3`: *Xor Filters: Faster and Smaller Than Bloom and Cuckoo Filters*

Standalone Lean 4 formalization of the mathematical content of Thomas Mueller Graf and Daniel
Lemire's *Xor Filters: Faster and Smaller Than Bloom and Cuckoo Filters* (`arXiv:1912.08258v3`).
It covers the xor filter data structure of Section 3:

- **Membership test (Algorithm 1)** and **assigning step (Algorithm 4).** The fingerprint array
  `B` stores `k`-bit values (`BitVec k`). A key `x` passes the test iff
  `fingerprint(x) = B[h₀(x)] ⊕ B[h₁(x)] ⊕ B[h₂(x)]`.
- **Mapping step (Algorithm 3).** Every execution of the peeling process is modelled, in any
  order of taking singleton locations from the queue. We prove the paper's key observation: the
  index pushed with a key differs from the positions of all keys pushed later.
- **Correctness of the construction (Algorithm 2).** After a successful mapping step and the
  assigning step, every key passes the membership test (no false negatives), whatever the initial
  content of `B`. Each entry of `B` is written at most once.
- **False-positive probability.** For a key not in the set, exactly a `2^{-k}` fraction of all
  fingerprint functions makes the key pass the test.
- **Space formulas.** The array size `⌊1.23 |S|⌋ + 32` and the bits-per-key formula
  `1.0824 k + 0.5125` for xor+ filters.

## Source & Attribution

- **Title**: *Xor Filters: Faster and Smaller Than Bloom and Cuckoo Filters*
- **Author(s)**: Thomas Mueller Graf, Daniel Lemire
- **Copyright**: Copyright © 2019 Thomas Mueller Graf, Daniel Lemire (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/1912.08258> (`arXiv:1912.08258v3`), DOI:
  <https://doi.org/10.1145/3376122>
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

The following are **out of scope**:

- all experimental and benchmark content (Sections 4–5 and the appendices), including:
  - the empirical success probability of the mapping step (Figure 1);
  - the measured 36% of empty entries in the last third of `B` for xor+ filters, which enters
    the xor+ space formula as a constant;
- the cited asymptotic analysis of random 3-partite hypergraphs (Molloy; Botelho et al.), which
  explains why the mapping step succeeds with high probability for `c ≈ 1.23 |S|`;
- running-time claims (linear-time construction, memory accesses) and the Rank9 data structure;
- the space comparison with Bloom and cuckoo filters (Figure 2), whose formulas are cited.

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| Algorithm 1 (membership test) | `Papers.arxiv_1912_08258.lookup`, `Papers.arxiv_1912_08258.contains` |
| Table 1: ranges of `h₀, h₁, h₂` | `Papers.arxiv_1912_08258.HasDisjointRanges`, `Papers.arxiv_1912_08258.HasDisjointRanges.distinct` |
| Algorithm 3 (mapping step) | `Papers.arxiv_1912_08258.PeelRun` |
| Mapping step: the index differs from the positions of later keys | `Papers.arxiv_1912_08258.PeelRun.isPeelingStack` |
| Mapping step success test `\|stack\| = \|S\|` | `Papers.arxiv_1912_08258.PeelRun.eq_empty_iff`, `Papers.arxiv_1912_08258.PeelRun.mem_keys_iff` |
| Algorithm 4 (assigning step) | `Papers.arxiv_1912_08258.assignStep`, `Papers.arxiv_1912_08258.assign` |
| Correctness of the assigning step | `Papers.arxiv_1912_08258.lookup_assign` |
| Each entry of `B` is modified at most once | `Papers.arxiv_1912_08258.IsPeelingStack.index_injective` |
| Algorithm 2: no false negatives | `Papers.arxiv_1912_08258.no_false_negatives` |
| Success needs `\|S\| ≤ c` | `Papers.arxiv_1912_08258.card_le_of_peelRun` |
| False-positive probability `ε = 2^{-k}` | `Papers.arxiv_1912_08258.card_contains_mul`, `Papers.arxiv_1912_08258.card_fingerprints` |
| `c = ⌊1.23 \|S\|⌋ + 32` | `Papers.arxiv_1912_08258.capacity`, `Papers.arxiv_1912_08258.le_capacity` |
| Xor+ space: `1.0824 k + 0.5125` bits per key | `Papers.arxiv_1912_08258.xorPlus_bits_per_key` |
| `8 · 1.23 = 9.84`, `8 + 1.23 = 9.23` | `Papers.arxiv_1912_08258.xorPlus_compressed_k8` |

Non-vacuity witnesses are in `Papers/arxiv_1912_08258/NonVacuity.lean`.

## Formalization Notes

No mathematical errors were found. The following choices and minor remarks make the statements
precise:

1. **Mapping step as a relation.** Algorithm 3 takes candidate locations from a queue, but its
   correctness does not depend on the order in which singleton locations are processed. Every
   order is modelled by the inductive relation `PeelRun`. A step pushes `(x, i)` when `i` is a
   position of exactly one remaining key `x`; this is the test "`H[i]` contains a single key" of
   Algorithm 3. Success is `R = ∅`, which is equivalent to the paper's test `|stack| = |S|`.
2. **Distinct positions.** The assigning step sets `B[i] ← 0` and then
   `B[i] ← fingerprint(x) ⊕ B[h₀(x)] ⊕ B[h₁(x)] ⊕ B[h₂(x)]`. This is correct because `i` is exactly
   one of the three positions of `x`. That holds since `h₀, h₁, h₂` map into disjoint ranges
   (`HasDisjointRanges.distinct`).
3. **False-positive probability.** The paper assumes an idealized, fully independent fingerprint
   function. We count fingerprint functions `U → BitVec k` (uniform distribution) for fixed hash
   functions, stack and initial array. The mapping step uses only `h₀, h₁, h₂`, so the stack does
   not depend on the fingerprints. The filter only reads the fingerprints of keys on the stack.
4. **Minor typographical points.**
   - In Algorithm 3 the loop `for i = 0 to |H|` should run to `|H| − 1`, since `H` has `|H|`
     entries indexed from `0`.
   - In Section 3.3, "9.84 bits per entry" and "9.23 bits per entry" are bits per key.

All declarations are `sorry`-free and depend only on the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
