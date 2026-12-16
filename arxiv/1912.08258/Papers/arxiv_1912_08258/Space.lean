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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Xor filters: capacity and space usage

Sections 3.3–3.4 of Graf–Lemire, *Xor Filters: Faster and Smaller Than Bloom and Cuckoo Filters*
(`xorfilter.tex:268–604`).

## Main declarations

- `capacity`: the array size `c = ⌊1.23 · |S|⌋ + 32` (Table 1), with `le_capacity`: `|S| ≤ c`,
  as required by `card_le_of_peelRun`.
- `xorPlus_bits_per_key`: the space of an xor+ filter,
  `k · 1.23 · 2/3 + k · 1.23 · 1/3 · (1 − 0.36) + 1.23 · 1/3 · 1.25 = 1.0824 k + 0.5125`
  bits per key (Section 3.3).
- `xorPlus_compressed_k8`: for `k = 8`, `8 · 1.23 = 9.84` and `8 + 1.23 = 9.23` bits per key.
-/

public section

namespace Papers.arxiv_1912_08258

/-- The array size `c = ⌊1.23 · |S|⌋ + 32` for `|S| = n` keys (Table 1). -/
noncomputable def capacity (n : ℕ) : ℕ := ⌊(1.23 : ℝ) * n⌋₊ + 32

theorem capacity_def (n : ℕ) : capacity n = ⌊(1.23 : ℝ) * n⌋₊ + 32 := by
  rw [capacity]

/-- The array has at least as many entries as there are keys. -/
theorem le_capacity (n : ℕ) : n ≤ capacity n := by
  rw [capacity_def]
  have : n ≤ ⌊(1.23 : ℝ) * n⌋₊ := Nat.le_floor (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith)
  omega

/-- **Space usage of xor+ filters** (Section 3.3). With `k`-bit fingerprints, the first two
thirds of `B` use `k · 1.23 · 2/3` bits per key, the last third (36% empty) uses
`k · 1.23 · 1/3 · (1 − 0.36)`, and Rank9 uses `1.23 · 1/3 · 1.25`; in total `1.0824 k + 0.5125`
bits per key. -/
theorem xorPlus_bits_per_key (k : ℝ) :
    k * 1.23 * (2 / 3) + k * 1.23 * (1 / 3) * (1 - 0.36) + 1.23 * (1 / 3) * 1.25 =
      1.0824 * k + 0.5125 := by
  ring

/-- For `k = 8`: a regular xor filter uses `8 · 1.23 = 9.84` bits per key, the compressed
variant `8 + 1.23 = 9.23` bits per key (Section 3.3). -/
theorem xorPlus_compressed_k8 : (8 : ℝ) * 1.23 = 9.84 ∧ (8 : ℝ) + 1.23 = 9.23 := by
  norm_num

end Papers.arxiv_1912_08258
