module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Mueller Graf, Daniel Lemire, "Xor
   Filters: Faster and Smaller Than Bloom and Cuckoo Filters", arXiv:1912.08258 (v3),
   https://arxiv.org/abs/1912.08258, DOI: https://doi.org/10.1145/3376122. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1912_08258.Mapping

/-!
# Non-vacuity witnesses

On the universe `Fin 2` with `c = 6`, the hash functions `h_j(x) = 2 j + x` map into the ranges
`[0, 2)`, `[2, 4)`, `[4, 6)`, and the mapping step succeeds on `S = {0, 1}` with the stack
`[(1, 1), (0, 0)]`. These are the hypotheses of `no_false_negatives` and `card_le_of_peelRun`.
-/

public section

namespace Papers.arxiv_1912_08258

/-- The hash functions `h_j(x) = 2 j + x` from `Fin 2` to `Fin 6`. -/
def exHash (j : Fin 3) (x : Fin 2) : Fin 6 := ⟨2 * j + x, by omega⟩

/-- **Non-vacuity of `no_false_negatives`.** -/
theorem no_false_negatives_hyps :
    HasDisjointRanges exHash ∧ PeelRun exHash Finset.univ [(1, 1), (0, 0)] ∅ := by
  refine ⟨hasDisjointRanges_iff.mpr (by decide), ?_⟩
  have h1 : PeelRun exHash Finset.univ [(0, 0)] (Finset.univ.erase 0) :=
    PeelRun.push PeelRun.nil (Finset.mem_univ _) ⟨0, by decide⟩ (by decide)
  have h2 := PeelRun.push h1 (x := 1) (i := 1) (by decide) ⟨0, by decide⟩ (by decide)
  have he : (Finset.univ.erase (0 : Fin 2)).erase 1 = ∅ := by decide
  rw [he] at h2
  exact h2

end Papers.arxiv_1912_08258
