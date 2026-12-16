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

public import Papers.arxiv_1912_08258.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Xor filters: mapping step, construction and false positives

Section 3 of Graf–Lemire, *Xor Filters: Faster and Smaller Than Bloom and Cuckoo Filters*
(`xorfilter.tex:343–542`).

The mapping step (Algorithm 3) repeatedly picks a location `i` that is a position of exactly one
remaining key `x`, pushes `(x, i)` on the stack and removes `x`. The order in which singleton
locations are picked (a queue in Algorithm 3) does not matter for correctness, so we model every
possible execution by the inductive relation `PeelRun h S σ R`: starting from the key set `S`, the
run has produced the stack `σ` (head = top) and the keys `R` remain. The run succeeds when
`R = ∅`, equivalently when `|σ| = |S|`.

## Main declarations

- `PeelRun`: executions of the mapping step (Algorithm 3).
- `PeelRun.isPeelingStack`: the stack is a peeling stack (`xorfilter.tex:497–502`).
- `PeelRun.length_add_card`: `|σ| + |R| = |S|`, so success means `|σ| = |S|`.
- `no_false_negatives`: **correctness of the construction** (Algorithm 2): after a successful
  mapping step and the assigning step, every key of `S` passes the membership test.
- `card_le_of_peelRun`: a successful mapping step needs `|S| ≤ c`.
- `card_contains_mul`: **false-positive probability**: for a key `x` not on the stack, exactly a
  `2^{-k}` fraction of all fingerprint functions make `x` pass the membership test.
-/

public section

namespace Papers.arxiv_1912_08258

variable {U : Type*} [DecidableEq U] {c k : ℕ}

/-- Executions of the mapping step (Algorithm 3). `PeelRun h S σ R`: starting from the key set
`S`, the run has pushed the stack `σ` (head = top) and the keys in `R` remain. A step picks a
location `i` that is a position of exactly one remaining key `x`, pushes `(x, i)` and removes `x`.
-/
inductive PeelRun (h : Fin 3 → U → Fin c) (S : Finset U) : List (U × Fin c) → Finset U → Prop
  | nil : PeelRun h S [] S
  | push {σ : List (U × Fin c)} {R : Finset U} {x : U} {i : Fin c} :
      PeelRun h S σ R → x ∈ R → (∃ j, h j x = i) → (∀ y ∈ R, (∃ j, h j y = i) → y = x) →
      PeelRun h S ((x, i) :: σ) (R.erase x)

/-- The invariant maintained by `PeelRun h S σ R`. -/
structure PeelInvariant (h : Fin 3 → U → Fin c) (S : Finset U) (σ : List (U × Fin c))
    (R : Finset U) : Prop where
  isPeelingStack : IsPeelingStack h σ
  disjoint_rem : ∀ q ∈ σ, ∀ y ∈ R, ∀ j, h j y ≠ q.snd
  keys : ∀ q ∈ σ, q.fst ∈ S ∧ q.fst ∉ R
  rem_subset : R ⊆ S
  covered : ∀ x ∈ S, x ∈ R ∨ ∃ q ∈ σ, q.fst = x
  length_add_card : σ.length + R.card = S.card

/-- The invariant of the mapping step. -/
theorem PeelRun.invariant {h : Fin 3 → U → Fin c} {S : Finset U} {σ : List (U × Fin c)}
    {R : Finset U} (hr : PeelRun h S σ R) : PeelInvariant h S σ R := by
  induction hr with
  | nil =>
    exact ⟨isPeelingStack_nil h, by simp, by simp, subset_rfl, fun x hx ↦ Or.inl hx, by simp⟩
  | @push σ R x i _ hx hi hsing ih =>
    obtain ⟨hst, hhit, hkeys, hRS, hcov, hlen⟩ := ih
    refine ⟨isPeelingStack_cons.mpr ⟨hi, fun q hq j heq ↦ hhit q hq x hx j heq, hst⟩, ?_, ?_,
      (Finset.erase_subset _ _).trans hRS, ?_, ?_⟩
    · intro q hq y hy j heq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (Finset.ne_of_mem_erase hy) (hsing y (Finset.mem_of_mem_erase hy) ⟨j, heq⟩)
      · exact hhit q hq y (Finset.mem_of_mem_erase hy) j heq
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨hRS hx, Finset.notMem_erase _ _⟩
      · obtain ⟨hqS, hqR⟩ := hkeys q hq
        exact ⟨hqS, fun h' ↦ hqR (Finset.mem_of_mem_erase h')⟩
    · intro y hy
      rcases hcov y hy with hyR | ⟨q, hq, rfl⟩
      · by_cases hyx : y = x
        · exact Or.inr ⟨(x, i), List.mem_cons_self, hyx.symm⟩
        · exact Or.inl (Finset.mem_erase.mpr ⟨hyx, hyR⟩)
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
    · rw [List.length_cons, Finset.card_erase_of_mem hx, ← hlen]
      have : 0 < R.card := Finset.card_pos.mpr ⟨x, hx⟩
      omega

/-- The stack of every execution of the mapping step is a peeling stack: the index of each pushed
pair `(x, i)` is a position of `x` and differs from the positions of all keys pushed later. -/
theorem PeelRun.isPeelingStack {h : Fin 3 → U → Fin c} {S : Finset U} {σ : List (U × Fin c)}
    {R : Finset U} (hr : PeelRun h S σ R) : IsPeelingStack h σ :=
  hr.invariant.isPeelingStack

/-- `|σ| + |R| = |S|`: the mapping step succeeds (`R = ∅`) iff `|σ| = |S|`. -/
theorem PeelRun.length_add_card {h : Fin 3 → U → Fin c} {S : Finset U} {σ : List (U × Fin c)}
    {R : Finset U} (hr : PeelRun h S σ R) : σ.length + R.card = S.card :=
  hr.invariant.length_add_card

/-- The run succeeds (`R = ∅`) iff the stack has `|S|` elements, the success test of
Algorithm 3. -/
theorem PeelRun.eq_empty_iff {h : Fin 3 → U → Fin c} {S : Finset U} {σ : List (U × Fin c)}
    {R : Finset U} (hr : PeelRun h S σ R) : R = ∅ ↔ σ.length = S.card := by
  have := hr.length_add_card
  rw [← Finset.card_eq_zero]
  omega

/-- After a successful mapping step, the stack contains exactly the keys of `S`. -/
theorem PeelRun.mem_keys_iff {h : Fin 3 → U → Fin c} {S : Finset U} {σ : List (U × Fin c)}
    (hr : PeelRun h S σ ∅) (x : U) : x ∈ S ↔ ∃ q ∈ σ, q.fst = x := by
  obtain ⟨-, -, hkeys, -, hcov, -⟩ := hr.invariant
  refine ⟨fun hx ↦ (hcov x hx).resolve_left (Finset.notMem_empty x), ?_⟩
  rintro ⟨q, hq, rfl⟩
  exact (hkeys q hq).left

/-- **Correctness of the construction** (Algorithm 2, `xorfilter.tex:525–531`). If the hash
functions map into disjoint ranges and the mapping step succeeds with stack `σ`, then after the
assigning step every key of `S` passes the membership test: xor filters have no false negatives.
The initial content of `B` is arbitrary. -/
theorem no_false_negatives {h : Fin 3 → U → Fin c} (hh : HasDisjointRanges h) {S : Finset U}
    {σ : List (U × Fin c)} (hr : PeelRun h S σ ∅) (fingerprint : U → BitVec k)
    (B : Fin c → BitVec k) :
    ∀ x ∈ S, contains (assign fingerprint h σ B) h fingerprint x = true := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := (hr.mem_keys_iff x).mp hx
  rw [contains_eq_true_iff]
  exact (lookup_assign hr.isPeelingStack (fun r _ ↦ hh.distinct r.fst) B q hq).symm

/-- A successful mapping step requires at least as many array entries as keys: `|S| ≤ c`. -/
theorem card_le_of_peelRun {h : Fin 3 → U → Fin c} {S : Finset U} {σ : List (U × Fin c)}
    (hr : PeelRun h S σ ∅) : S.card ≤ c := by
  have hlen := hr.length_add_card
  rw [Finset.card_empty, add_zero] at hlen
  have hnd := hr.isPeelingStack.index_injective
  have := hnd.length_le_card
  rw [List.length_map, Fintype.card_fin] at this
  omega

omit [DecidableEq U] in
theorem assignStep_congr {f f' : U → BitVec k} {h : Fin 3 → U → Fin c} {p : U × Fin c}
    (hp : f p.fst = f' p.fst) (B : Fin c → BitVec k) :
    assignStep f h B p = assignStep f' h B p := by
  rw [assignStep_def, assignStep_def, hp]

omit [DecidableEq U] in
/-- The assigning step only reads the fingerprints of the keys on the stack. -/
theorem assign_congr {f f' : U → BitVec k} {h : Fin 3 → U → Fin c} {σ : List (U × Fin c)}
    (hff : ∀ q ∈ σ, f q.fst = f' q.fst) (B : Fin c → BitVec k) :
    assign f h σ B = assign f' h σ B := by
  induction σ generalizing B with
  | nil => rw [assign_nil, assign_nil]
  | cons p σ ih =>
    rw [assign_cons, assign_cons, assignStep_congr (hff p List.mem_cons_self),
      ih (fun q hq ↦ hff q (List.mem_cons_of_mem _ hq))]

omit [DecidableEq U] in
/-- There are `2^k` fingerprints of `k` bits. -/
theorem card_bitVec (k : ℕ) : Nat.card (BitVec k) = 2 ^ k := by
  rw [Nat.card_congr (BitVec.equivFin (m := k)).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fin]

omit [DecidableEq U] in
/-- There are `(2^k)^{|U|}` fingerprint functions. -/
theorem card_fingerprints [Fintype U] : Nat.card (U → BitVec k) = (2 ^ k) ^ Fintype.card U := by
  rw [Nat.card_fun, card_bitVec, Nat.card_eq_fintype_card]

omit [DecidableEq U] in
/-- **False-positive probability `ε = 2^{-k}`** (`xorfilter.tex:255–268`). Fix the hash functions,
the stack `σ` (which the mapping step computes from `h` alone) and the initial array. For a key
`x` that is not on the stack, the fingerprint functions `U → BitVec k` for which `x` passes the
membership test make up exactly a `2^{-k}` fraction of all fingerprint functions:
`#{fingerprint | x passes} · 2^k = #{fingerprint}` (and `#{fingerprint} = (2^k)^{|U|}` by
`card_fingerprints`). -/
theorem card_contains_mul [Fintype U] (h : Fin 3 → U → Fin c) (σ : List (U × Fin c))
    (B : Fin c → BitVec k) {x : U} (hx : ∀ q ∈ σ, q.fst ≠ x) :
    Nat.card {f : U → BitVec k // contains (assign f h σ B) h f x = true} * 2 ^ k =
      (2 ^ k) ^ Fintype.card U := by
  classical
  set g : (U → BitVec k) → BitVec k := fun f ↦ lookup (assign f h σ B) h x with hg
  have hgu : ∀ f v, g (Function.update f x v) = g f := by
    intro f v
    simp only [hg]
    rw [assign_congr (f := Function.update f x v) (f' := f)
      (fun q hq ↦ Function.update_of_ne (hx q hq) _ _)]
  have hP : ∀ f, contains (assign f h σ B) h f x = true ↔ f x = g f := fun f ↦
    contains_eq_true_iff
  let e : (U → BitVec k) ≃ {f : U → BitVec k // contains (assign f h σ B) h f x = true} ×
      BitVec k :=
    { toFun := fun f ↦ (⟨Function.update f x (g f), by
          rw [hP, hgu, Function.update_self]⟩, f x)
      invFun := fun ⟨⟨f, _⟩, v⟩ ↦ Function.update f x v
      left_inv := fun f ↦ by
        simp only [Function.update_idem, Function.update_eq_self]
      right_inv := fun p ↦ by
        obtain ⟨⟨a, ha⟩, v⟩ := p
        simp only [Function.update_idem, Function.update_self, hgu, Prod.mk.injEq, and_true]
        ext1
        simp only
        rw [← (hP a).mp ha, Function.update_eq_self] }
  rw [← card_fingerprints, Nat.card_congr e, Nat.card_prod, card_bitVec]

end Papers.arxiv_1912_08258
