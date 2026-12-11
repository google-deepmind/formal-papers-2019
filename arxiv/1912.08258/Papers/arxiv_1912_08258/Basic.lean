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

public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card

/-!
# Xor filters: membership test and assigning step

Section 3 of Graf–Lemire, *Xor Filters: Faster and Smaller Than Bloom and Cuckoo Filters*
(`xorfilter.tex:251–542`).

An xor filter for a set `S` of keys from a universe `U` is an array `B` of `c` fingerprints of
`k` bits (`B : Fin c → BitVec k`) together with three hash functions `h₀, h₁, h₂ : U → Fin c`
(`h : Fin 3 → U → Fin c`) and a fingerprint function `fingerprint : U → BitVec k`. The membership
test (Algorithm 1) accepts `x` iff `fingerprint(x) = B[h₀(x)] ⊕ B[h₁(x)] ⊕ B[h₂(x)]`.

The assigning step (Algorithm 4) processes a stack of pairs `(x, i)` from the top, setting
`B[i] ← 0` and then `B[i] ← fingerprint(x) ⊕ B[h₀(x)] ⊕ B[h₁(x)] ⊕ B[h₂(x)]`. Stacks are lists
whose head is the top of the stack.

## Main declarations

- `lookup`, `contains`: the membership test (Algorithm 1).
- `HasDisjointRanges`: `h_j` maps into `[⌊j c / 3⌋, ⌊(j + 1) c / 3⌋)`, which makes the three
  positions of a key pairwise distinct (`HasDisjointRanges.distinct`).
- `assignStep`, `assign`: the assigning step (Algorithm 4).
- `IsPeelingStack`: the property of the stack produced by the mapping step: the index `i` of each
  pair `(x, i)` is a position of `x`, and no position of `x` is the index of a pair below it.
- `lookup_assign`: **correctness of the assigning step**: after `assign`, every key `x` of a
  peeling stack satisfies `B[h₀(x)] ⊕ B[h₁(x)] ⊕ B[h₂(x)] = fingerprint(x)`.
- `IsPeelingStack.index_injective`: each entry of `B` is modified at most once.
-/

public section

namespace Papers.arxiv_1912_08258

variable {U : Type*} {c k : ℕ}

/-- The membership-test value `B[h₀(x)] ⊕ B[h₁(x)] ⊕ B[h₂(x)]`. -/
def lookup (B : Fin c → BitVec k) (h : Fin 3 → U → Fin c) (x : U) : BitVec k :=
  B (h 0 x) ^^^ B (h 1 x) ^^^ B (h 2 x)

/-- **Algorithm 1** (membership test): `x` is reported as likely in `S` iff
`fingerprint(x) = B[h₀(x)] ⊕ B[h₁(x)] ⊕ B[h₂(x)]`. -/
def contains (B : Fin c → BitVec k) (h : Fin 3 → U → Fin c) (fingerprint : U → BitVec k)
    (x : U) : Bool :=
  decide (fingerprint x = lookup B h x)

/-- The three hash functions map into the consecutive ranges `[0, ⌊c/3⌋)`, `[⌊c/3⌋, ⌊2c/3⌋)`
and `[⌊2c/3⌋, c)` (Table 1). -/
def HasDisjointRanges (h : Fin 3 → U → Fin c) : Prop :=
  ∀ (j : Fin 3) (x : U), (j : ℕ) * c / 3 ≤ (h j x : ℕ) ∧ (h j x : ℕ) < ((j : ℕ) + 1) * c / 3

/-- The three positions `h₀(x), h₁(x), h₂(x)` of `x` are pairwise distinct. -/
def Distinct (h : Fin 3 → U → Fin c) (x : U) : Prop := Function.Injective fun j ↦ h j x

/-- One step of Algorithm 4 for the pair `(x, i)`: `B[i] ← 0`, then
`B[i] ← fingerprint(x) ⊕ B[h₀(x)] ⊕ B[h₁(x)] ⊕ B[h₂(x)]`. -/
def assignStep (fingerprint : U → BitVec k) (h : Fin 3 → U → Fin c) (B : Fin c → BitVec k)
    (p : U × Fin c) : Fin c → BitVec k :=
  Function.update (Function.update B p.snd 0) p.snd
    (fingerprint p.fst ^^^ lookup (Function.update B p.snd 0) h p.fst)

/-- **Algorithm 4** (assigning step): process the stack `σ` from the top (the head of the list),
starting from an arbitrary (uninitialized) array `B`. -/
def assign (fingerprint : U → BitVec k) (h : Fin 3 → U → Fin c) (σ : List (U × Fin c))
    (B : Fin c → BitVec k) : Fin c → BitVec k :=
  σ.foldl (assignStep fingerprint h) B

/-- The stack produced by a successful mapping step (head = top): for each pair `(x, i)`, the
index `i` is one of the positions of `x`, and no position of `x` is the index of a pair below
`(x, i)` (pushed earlier). -/
def IsPeelingStack (h : Fin 3 → U → Fin c) : List (U × Fin c) → Prop
  | [] => True
  | p :: σ => (∃ j, h j p.fst = p.snd) ∧ (∀ q ∈ σ, ∀ j, h j p.fst ≠ q.snd) ∧ IsPeelingStack h σ

theorem lookup_def (B : Fin c → BitVec k) (h : Fin 3 → U → Fin c) (x : U) :
    lookup B h x = B (h 0 x) ^^^ B (h 1 x) ^^^ B (h 2 x) := by
  rw [lookup]

theorem contains_eq_true_iff {B : Fin c → BitVec k} {h : Fin 3 → U → Fin c}
    {fingerprint : U → BitVec k} {x : U} :
    contains B h fingerprint x = true ↔ fingerprint x = lookup B h x := by
  rw [contains, decide_eq_true_iff]

theorem hasDisjointRanges_iff {h : Fin 3 → U → Fin c} :
    HasDisjointRanges h ↔ ∀ (j : Fin 3) (x : U),
      (j : ℕ) * c / 3 ≤ (h j x : ℕ) ∧ (h j x : ℕ) < ((j : ℕ) + 1) * c / 3 := Iff.rfl

theorem distinct_iff {h : Fin 3 → U → Fin c} {x : U} :
    Distinct h x ↔ Function.Injective fun j ↦ h j x := Iff.rfl

theorem assignStep_def (fingerprint : U → BitVec k) (h : Fin 3 → U → Fin c)
    (B : Fin c → BitVec k) (p : U × Fin c) :
    assignStep fingerprint h B p = Function.update (Function.update B p.snd 0) p.snd
      (fingerprint p.fst ^^^ lookup (Function.update B p.snd 0) h p.fst) := by
  rw [assignStep]

theorem assign_nil (fingerprint : U → BitVec k) (h : Fin 3 → U → Fin c)
    (B : Fin c → BitVec k) : assign fingerprint h [] B = B := by
  rw [assign, List.foldl_nil]

theorem assign_cons (fingerprint : U → BitVec k) (h : Fin 3 → U → Fin c) (p : U × Fin c)
    (σ : List (U × Fin c)) (B : Fin c → BitVec k) :
    assign fingerprint h (p :: σ) B = assign fingerprint h σ (assignStep fingerprint h B p) := by
  rw [assign, assign, List.foldl_cons]

theorem isPeelingStack_nil (h : Fin 3 → U → Fin c) : IsPeelingStack h [] := by
  rw [IsPeelingStack]; trivial

theorem isPeelingStack_cons {h : Fin 3 → U → Fin c} {p : U × Fin c} {σ : List (U × Fin c)} :
    IsPeelingStack h (p :: σ) ↔
      (∃ j, h j p.fst = p.snd) ∧ (∀ q ∈ σ, ∀ j, h j p.fst ≠ q.snd) ∧ IsPeelingStack h σ := by
  rw [IsPeelingStack]

/-- Disjoint ranges make the three positions of every key pairwise distinct. -/
theorem HasDisjointRanges.distinct {h : Fin 3 → U → Fin c} (hh : HasDisjointRanges h)
    (x : U) : Distinct h x := by
  intro j j' hjj'
  simp only at hjj'
  have h1 := hh j x
  have h2 := hh j' x
  rw [hjj'] at h1
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have : ((j : ℕ) + 1) * c / 3 ≤ (j' : ℕ) * c / 3 :=
      Nat.div_le_div_right (Nat.mul_le_mul_right c hlt)
    omega
  · have : ((j' : ℕ) + 1) * c / 3 ≤ (j : ℕ) * c / 3 :=
      Nat.div_le_div_right (Nat.mul_le_mul_right c hlt)
    omega

/-- Updating one position of `x` changes the membership-test value by the xor of the old and the
new entry. -/
theorem lookup_update {B : Fin c → BitVec k} {h : Fin 3 → U → Fin c} {x : U}
    (hd : Distinct h x) (j : Fin 3) (v : BitVec k) :
    lookup (Function.update B (h j x) v) h x = lookup B h x ^^^ B (h j x) ^^^ v := by
  have h01 : h 0 x ≠ h 1 x := fun e ↦ absurd (hd e) (by decide)
  have h02 : h 0 x ≠ h 2 x := fun e ↦ absurd (hd e) (by decide)
  have h12 : h 1 x ≠ h 2 x := fun e ↦ absurd (hd e) (by decide)
  fin_cases j <;>
    simp only [lookup_def, Fin.isValue] <;>
    grind

/-- A single assigning step for `(x, i)` with `i` a position of `x` makes `x` satisfy the
membership equation. -/
theorem lookup_assignStep {fingerprint : U → BitVec k} {h : Fin 3 → U → Fin c}
    {B : Fin c → BitVec k} {x : U} {i : Fin c} (hd : Distinct h x) (hi : ∃ j, h j x = i) :
    lookup (assignStep fingerprint h B (x, i)) h x = fingerprint x := by
  obtain ⟨j, rfl⟩ := hi
  rw [assignStep, lookup_update hd, Function.update_self]
  grind

theorem assignStep_of_ne {fingerprint : U → BitVec k} {h : Fin 3 → U → Fin c}
    {B : Fin c → BitVec k} {p : U × Fin c} {i : Fin c} (hi : p.snd ≠ i) :
    assignStep fingerprint h B p i = B i := by
  rw [assignStep, Function.update_of_ne hi.symm, Function.update_of_ne hi.symm]

/-- The assigning step only modifies the entries whose index occurs in the stack. -/
theorem assign_of_forall_ne {fingerprint : U → BitVec k} {h : Fin 3 → U → Fin c}
    {σ : List (U × Fin c)} {i : Fin c} (hσ : ∀ q ∈ σ, q.snd ≠ i) (B : Fin c → BitVec k) :
    assign fingerprint h σ B i = B i := by
  induction σ generalizing B with
  | nil => rw [assign_nil]
  | cons p σ ih =>
    rw [assign_cons, ih (fun q hq ↦ hσ q (List.mem_cons_of_mem _ hq)),
      assignStep_of_ne (hσ p List.mem_cons_self)]

/-- **Correctness of the assigning step** (`xorfilter.tex:525–531`). If `σ` is a peeling stack
whose keys have pairwise distinct positions, then after `assign` every key `x` of `σ` satisfies
`B[h₀(x)] ⊕ B[h₁(x)] ⊕ B[h₂(x)] = fingerprint(x)`, whatever the initial content of `B`. -/
theorem lookup_assign {fingerprint : U → BitVec k} {h : Fin 3 → U → Fin c}
    {σ : List (U × Fin c)} (hσ : IsPeelingStack h σ) (hd : ∀ q ∈ σ, Distinct h q.fst)
    (B : Fin c → BitVec k) :
    ∀ q ∈ σ, lookup (assign fingerprint h σ B) h q.fst = fingerprint q.fst := by
  induction σ generalizing B with
  | nil => simp
  | cons p σ ih =>
    obtain ⟨hp, hbelow, hσ'⟩ := isPeelingStack_cons.mp hσ
    intro q hq
    rw [assign_cons]
    rcases List.mem_cons.mp hq with rfl | hq
    · have hfix : ∀ j, assign fingerprint h σ (assignStep fingerprint h B q) (h j q.fst) =
          assignStep fingerprint h B q (h j q.fst) := fun j ↦
        assign_of_forall_ne (fun r hr heq ↦ hbelow r hr j heq.symm) _
      rw [lookup_def, hfix, hfix, hfix, ← lookup_def]
      exact lookup_assignStep (hd q List.mem_cons_self) hp
    · exact ih hσ' (fun r hr ↦ hd r (List.mem_cons_of_mem _ hr)) _ q hq

/-- **Each entry of `B` is modified at most once**: the indices of a peeling stack are pairwise
distinct. -/
theorem IsPeelingStack.index_injective {h : Fin 3 → U → Fin c} {σ : List (U × Fin c)}
    (hσ : IsPeelingStack h σ) : (σ.map Prod.snd).Nodup := by
  induction σ with
  | nil => simp
  | cons p σ ih =>
    obtain ⟨⟨j, hj⟩, hbelow, hσ'⟩ := isPeelingStack_cons.mp hσ
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, ih hσ'⟩
    obtain ⟨q, hq, hqi⟩ := List.mem_map.mp hmem
    exact hbelow q hq j (hj.trans hqi.symm)

end Papers.arxiv_1912_08258
