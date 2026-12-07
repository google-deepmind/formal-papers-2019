module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murray Tannock, Michael Albert, "Prolific
   Compositions", arXiv:1904.05533 (v4), https://arxiv.org/abs/1904.05533v4, DOI:
   https://doi.org/10.23638/DMTCS-21-2-10. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.CompositionOrder.Basic
public import PaperLib.Combinatorics.PermutationPattern.Defs

/-!
# Section 2: Basic Definitions

Formalization under standard Lean axioms of Section 2
(`basicdefinitions.tex`) of Michael Albert and Murray Tannock,
*Prolific Compositions* (`arXiv:1904.05533v4`, `DMTCS 21(2):10, 2019`).

## Main declarations

- **Compositions**: `Comp`, `CompOfSize`, `compOfSizeEquiv`, `card_compOfSize`, `mkComp`.
- **Containment order & interval partitions**: `compLe`, `compLt`,
  `compLe_iff_exists_orderEmbedding`, `compLe_iff_partition_embedding`.
- **Layered permutations**: `layeredPerm`, `layeredPerm_injective`,
  `compLe_iff_layeredPerm_pattern`, and `exCom2Layered` (corresponding to ).
- **One-element insertions**: `OneInsertion`, `applyInsertion`, `card_oneInsertion_eq`,
  `compLt_iff_exists_oneInsertion_le`.
- **Greedy matching**: `greedyMatch`, `greedyMatch_isSome_iff_le`, `greedyMatch_strictMono`,
  `greedyMatch_part_le`, `greedyMatch_minimal`, `greedyOrderEmbedding`.
- **Subcompositions, supports, occurrence counts, covering, reversal, and slices**: `subcomp`,
  `supp`, `exFigCompOcc`, `exSupp122321`, `occ`, `occ_eq_sum_powersetCard`, `occ_eq_sum_supp`,
  `occ_eq_sum_supp_prod`, `IsCovered`, `rev`, `occ_rev`, `revOrderIso`, `isCovered_rev_iff`,
  `prefixBefore`, `suffixAfter`.

## Source correspondence

- : `exCom2Layered`.
- : `exFigCompOcc`.
- : `compLe`, `compLe_iff_exists_orderEmbedding`,
  `compLe_iff_partition_embedding`.
- : `occ`, `occ_eq_sum_powersetCard`, `occ_eq_sum_supp`, `occ_eq_sum_supp_prod`.
-/

public section

namespace Papers.arxiv_1904_05533

open Combinatorics
open scoped Finset

/-! ### 1. Positive Compositions and Interval Partitions -/

section Compositions

/-- A positive integer composition: a nonempty finite sequence of positive integers. -/
abbrev Comp : Type := PosComposition

/-- The type of positive compositions of a fixed positive integer `n`. -/
abbrev CompOfSize (n : ℕ) (_hn : 0 < n) : Type := { u : Comp // u.size = n }

/-- Canonical bijection between positive compositions of `n > 0` and interval partitions of
`[n]` (`Composition n`). -/
@[expose] def compOfSizeEquiv (n : ℕ) (hn : 0 < n) : CompOfSize n hn ≃ Composition n :=
  PosComposition.ofSizeEquiv n hn

@[simp, grind =] theorem compOfSizeEquiv_apply (n : ℕ) (hn : 0 < n) (u : CompOfSize n hn) :
    compOfSizeEquiv n hn u = u.1.toComposition.cast u.2 := rfl

@[simp, grind =] theorem compOfSizeEquiv_symm_apply (n : ℕ) (hn : 0 < n) (c : Composition n) :
    (compOfSizeEquiv n hn).symm c =
      ⟨PosComposition.ofComposition hn c, PosComposition.size_ofComposition hn c⟩ := rfl

/-- There are `2 ^ (n - 1)` positive compositions of size `n > 0`. -/
theorem card_compOfSize (n : ℕ) (hn : 0 < n) :
    Fintype.card (CompOfSize n hn) = 2 ^ (n - 1) :=
  PosComposition.card_subtype_size_eq n hn

/-- Construct a `Comp` from a nonempty list of positive integers. -/
@[expose] def mkComp (l : List ℕ+) (hne : l ≠ [] := by decide) : Comp := ⟨l, hne⟩

lemma mkComp_def (l : List ℕ+) (hne : l ≠ []) : mkComp l hne = ⟨l, hne⟩ := rfl

@[simp, grind =] theorem blocks_mkComp (l : List ℕ+) (hne : l ≠ []) :
    (mkComp l hne).blocks = l := rfl

@[simp, grind =] theorem length_mkComp (l : List ℕ+) (hne : l ≠ []) :
    (mkComp l hne).length = l.length := rfl

@[simp, grind =] theorem size_mkComp (l : List ℕ+) (hne : l ≠ []) :
    (mkComp l hne).size = (l.map PNat.val).sum := rfl

end Compositions

/-! ### 2. Containment Order and Interval-Partition Embeddings -/

section ContainmentOrder

/-- Composition containment order: `u` is contained in `v` when `u` is a dominated subword of
`v` on part sizes. -/
abbrev compLe (u v : Comp) : Prop := u ≤ v

/-- Strict composition containment order. -/
abbrev compLt (u v : Comp) : Prop := u < v

lemma compLe_def (u v : Comp) : compLe u v ↔ u ≤ v := Iff.rfl
lemma compLt_def (u v : Comp) : compLt u v ↔ u < v := Iff.rfl

/-- Containment `compLe u v` holds iff there is an order-preserving injection of part indices
`e : Fin u.length ↪o Fin v.length` with `u.part i ≤ v.part (e i)` for every `i`. -/
theorem compLe_iff_exists_orderEmbedding {u v : Comp} :
    compLe u v ↔
      ∃ e : Fin u.length ↪o Fin v.length, ∀ i : Fin u.length, u.part i ≤ v.part (e i) :=
  PosComposition.le_iff_exists_orderEmbedding

/-- Containment `compLe u v` holds iff there is a strictly order-preserving injection on the
underlying sets `Fin u.size ↪o Fin v.size` preserving same-part equivalence. -/
theorem compLe_iff_partition_embedding {u v : Comp} :
    compLe u v ↔
      ∃ φ : Fin u.size ↪o Fin v.size,
        ∀ x y : Fin u.size,
          u.toComposition.index x = u.toComposition.index y ↔
            v.toComposition.index (φ x) = v.toComposition.index (φ y) :=
  PosComposition.le_iff_exists_partition_embedding

end ContainmentOrder

/-! ### 3. Layered Permutation Correspondence -/

section LayeredPermutations

/-- The layered permutation in `Equiv.Perm (Fin u.size)` obtained by reversing elements within
each interval block of `u` while keeping blocks in order. -/
@[expose] def layeredPerm (u : Comp) : Equiv.Perm (Fin u.size) := u.toLayeredPerm

lemma layeredPerm_def (u : Comp) : layeredPerm u = u.toLayeredPerm := rfl

@[simp, grind =] theorem layeredPerm_apply (u : Comp) (x : Fin u.size) :
    layeredPerm u x =
      u.toComposition.embedding (u.toComposition.index x)
        (u.toComposition.invEmbedding x).rev :=
  u.toLayeredPerm_apply x

@[simp, grind =] theorem layeredPerm_symm (u : Comp) :
    (layeredPerm u).symm = layeredPerm u :=
  u.toLayeredPerm_symm

/-- For `x < y`, `layeredPerm u` reverses their relative order iff `x` and `y` lie in the same
block of `u`. -/
theorem layeredPerm_lt_iff {u : Comp} {x y : Fin u.size} (hxy : x < y) :
    layeredPerm u y < layeredPerm u x ↔
      u.toComposition.index x = u.toComposition.index y :=
  u.toLayeredPerm_lt_iff hxy

/-- The layered permutation correspondence is injective on compositions of equal size. -/
theorem layeredPerm_injective {u v : Comp} (hsz : u.size = v.size)
    (h : Equiv.permCongr (finCongr hsz) (layeredPerm u) = layeredPerm v) : u = v :=
  PosComposition.toLayeredPerm_injective hsz h

/-- The layered permutation map on `CompOfSize n hn` is injective. -/
theorem layeredPerm_fiber_injective (n : ℕ) :
    Function.Injective fun u : { u : Comp // u.size = n } ↦
      Equiv.permCongr (finCongr u.2) (layeredPerm u.1) :=
  PosComposition.toLayeredPerm_fiber_injective n

/-- The `PatternPerm` associated to the layered permutation of `u`. -/
abbrev layeredPatternPerm (u : Comp) : PatternPerm :=
  PatternPerm.ofPerm u.size_pos (layeredPerm u)

/-- Mapping a composition to its layered `PatternPerm` is injective. -/
theorem layeredPatternPerm_injective : Function.Injective layeredPatternPerm := by
  intro u v h
  have hsz : u.size = v.size := congrArg PatternPerm.size h
  refine layeredPerm_injective hsz ?_
  ext x
  rcases PatternPerm.ext_iff.mp h with ⟨hsz', hperm⟩
  have hcast : (finCongr hsz).symm x = x.cast hsz.symm := Fin.ext rfl
  have hperm_x := hperm (x.cast hsz.symm)
  rw [PatternPerm.perm_ofPerm, PatternPerm.perm_ofPerm] at hperm_x
  change (layeredPerm u (x.cast hsz.symm)).val = (layeredPerm v x).val at hperm_x
  rw [Equiv.permCongr_apply, hcast]
  exact hperm_x

/-- Composition containment `compLe u v` is equivalent to permutation pattern containment of the
corresponding layered permutations. -/
theorem compLe_iff_layeredPerm_pattern {u v : Comp} :
    compLe u v ↔
      PatternPerm.ofPerm u.size_pos (layeredPerm u) ≤
        PatternPerm.ofPerm v.size_pos (layeredPerm v) := by
  rw [compLe, PosComposition.permPattern_toLayeredPerm_iff, PatternPerm.le_iff_nonempty_embedding]
  exact ⟨fun ⟨φ, hφ⟩ ↦ ⟨⟨φ, hφ⟩⟩, fun ⟨⟨φ, hφ⟩⟩ ↦ ⟨φ, hφ⟩⟩

/-- Composition containment `compLe u v` is equivalent to an order-preserving embedding of
`Fin u.size` into `Fin v.size` preserving relative order of `layeredPerm`. -/
theorem compLe_iff_layeredPerm_orderEmbedding {u v : Comp} :
    compLe u v ↔
      ∃ φ : Fin u.size ↪o Fin v.size,
        ∀ x y : Fin u.size,
          layeredPerm v (φ x) < layeredPerm v (φ y) ↔
            layeredPerm u x < layeredPerm u y :=
  PosComposition.permPattern_toLayeredPerm_iff

private lemma layeredPerm_embedding (u : Comp) (i : Fin u.toComposition.length)
    (r : Fin (u.toComposition.blocksFun i)) :
    layeredPerm u (u.toComposition.embedding i r) = u.toComposition.embedding i r.rev := by
  apply Fin.ext
  simp only [layeredPerm_apply, Composition.coe_embedding, u.toComposition.index_embedding,
    Fin.val_rev, u.toComposition.invEmbedding_comp]

private lemma exCom2Layered_val (x : Fin (mkComp [2, 1, 2, 4] (by decide)).size) :
    (layeredPerm (mkComp [2, 1, 2, 4] (by decide)) x).val =
      [1, 0, 2, 4, 3, 8, 7, 6, 5][x.1]'x.isLt := by
  let u := mkComp [2, 1, 2, 4] (by decide)
  have hstep : ∀ (i : Fin u.toComposition.length) (r : Fin (u.toComposition.blocksFun i))
      (a b : ℕ) (ha : (u.toComposition.embedding i r : ℕ) = a)
      (hb : (u.toComposition.embedding i r.rev : ℕ) = b),
      ∀ hx : x.1 = a, (layeredPerm u x).val = b := by
    intro i r a b ha hb hx
    have hxin : x = u.toComposition.embedding i r := Fin.ext (hx.trans ha.symm)
    rw [hxin, layeredPerm_embedding, hb]
  fin_cases x
  · exact hstep ⟨0, by decide⟩ ⟨0, by decide⟩ 0 1 (by decide) (by decide) rfl
  · exact hstep ⟨0, by decide⟩ ⟨1, by decide⟩ 1 0 (by decide) (by decide) rfl
  · exact hstep ⟨1, by decide⟩ ⟨0, by decide⟩ 2 2 (by decide) (by decide) rfl
  · exact hstep ⟨2, by decide⟩ ⟨0, by decide⟩ 3 4 (by decide) (by decide) rfl
  · exact hstep ⟨2, by decide⟩ ⟨1, by decide⟩ 4 3 (by decide) (by decide) rfl
  · exact hstep ⟨3, by decide⟩ ⟨0, by decide⟩ 5 8 (by decide) (by decide) rfl
  · exact hstep ⟨3, by decide⟩ ⟨1, by decide⟩ 6 7 (by decide) (by decide) rfl
  · exact hstep ⟨3, by decide⟩ ⟨2, by decide⟩ 7 6 (by decide) (by decide) rfl
  · exact hstep ⟨3, by decide⟩ ⟨3, by decide⟩ 8 5 (by decide) (by decide) rfl

/-- The composition `2124` (interval partition `({1,2}, {3}, {4,5}, {6,7,8,9})`) maps to the
layered permutation `[1, 0, 2, 4, 3, 8, 7, 6, 5]` (1-based `213549876`). -/
theorem exCom2Layered :
    let u := mkComp [2, 1, 2, 4] (by decide)
    List.ofFn (fun i : Fin u.size ↦ (layeredPerm u i).val) =
      [1, 0, 2, 4, 3, 8, 7, 6, 5] ∧
    PatternPerm.ofPerm u.size_pos (layeredPerm u) =
      PatternPerm.ofList [2, 1, 3, 5, 4, 9, 8, 7, 6]
        (by decide) (by decide) (by decide) := by
  intro u
  have hsz : u.size = 9 := by decide
  refine ⟨?_, ?_⟩
  · refine List.ext_getElem (by simp [hsz]) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_ofFn]
    exact exCom2Layered_val ⟨i, hi2⟩
  · refine PatternPerm.eq_of_size_eq (by simpa using hsz) fun i ↦ ?_
    have hi9 : i.1 < 9 := by simpa [hsz] using i.isLt
    have h1 : ((PatternPerm.ofPerm u.size_pos (layeredPerm u)).perm i).val =
        (layeredPerm u (i.cast rfl)).val := rfl
    have h2 : ((PatternPerm.ofList [2, 1, 3, 5, 4, 9, 8, 7, 6]
        (by decide) (by decide) (by decide)).perm (i.cast (by simpa using hsz))).val =
        [2, 1, 3, 5, 4, 9, 8, 7, 6][i.1] - 1 :=
      PatternPerm.val_perm_ofList [2, 1, 3, 5, 4, 9, 8, 7, 6] _ _ _ ⟨i.1, hi9⟩
    rw [h1, h2, exCom2Layered_val]
    fin_cases i <;> rfl

end LayeredPermutations

/-! ### 4. One-Element Insertions and Extensions -/

section OneInsertions

/-- An elementary one-element insertion into a composition `v`: either increment an existing part
by `1` (`incPart`) or insert a new part of size `1` at a gap (`insertOne`). -/
abbrev OneInsertion := PosComposition.OneInsertion

/-- Apply a one-element insertion to produce a composition of size `v.size + 1`. -/
abbrev applyInsertion := PosComposition.applyInsertion

/-- Canonical equivalence between `OneInsertion v` and `Fin v.length ⊕ Fin (v.length + 1)`. -/
def oneInsertionEquivSum (v : Comp) :
    OneInsertion v ≃ Fin v.length ⊕ Fin (v.length + 1) where
  toFun
    | .incPart i => Sum.inl i
    | .insertOne gap => Sum.inr gap
  invFun
    | Sum.inl i => .incPart i
    | Sum.inr gap => .insertOne gap
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Computable `Fintype` instance on `OneInsertion v`. -/
scoped instance instFintypeOneInsertion (v : Comp) : Fintype (OneInsertion v) :=
  Fintype.ofEquiv (Fin v.length ⊕ Fin (v.length + 1)) (oneInsertionEquivSum v).symm

/-- There are `v.length + (v.length + 1)` ways to insert a single element into `v`. -/
theorem card_oneInsertion_eq (v : Comp) :
    Fintype.card (OneInsertion v) = v.length + (v.length + 1) := by
  rw [Fintype.card_congr (oneInsertionEquivSum v), Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]

@[grind =] theorem size_applyInsertion (v : Comp) (ins : OneInsertion v) :
    (applyInsertion v ins).size = v.size + 1 :=
  PosComposition.size_applyInsertion v ins

/-- Applying a one-element insertion produces a strict extension of `v`. -/
theorem compLt_applyInsertion (v : Comp) (ins : OneInsertion v) :
    compLt v (applyInsertion v ins) :=
  PosComposition.lt_applyInsertion v ins

/-- A composition `v` is a proper extension of `u` (`compLt u v`) iff `v` contains some
one-element insertion into `u`. -/
theorem compLt_iff_exists_oneInsertion_le {u v : Comp} :
    compLt u v ↔ ∃ ins : OneInsertion u, compLe (applyInsertion u ins) v :=
  PosComposition.lt_iff_exists_oneInsertion_le

/-- Proper extension characterization via an intermediate composition of size `u.size + 1`. -/
theorem compLt_iff_exists_size_eq_add_one_and_lt {u v : Comp} :
    compLt u v ↔ ∃ w : Comp, w.size = u.size + 1 ∧ compLt u w ∧ compLe w v :=
  PosComposition.lt_iff_exists_size_eq_add_one_and_lt

/-- Covering relations in `Comp` are precisely the one-element insertions. -/
theorem covBy_iff_exists_applyInsertion {u v : Comp} :
    u ⋖ v ↔ ∃ ins : OneInsertion u, v = applyInsertion u ins :=
  PosComposition.covBy_iff_exists_applyInsertion

end OneInsertions

/-! ### 5. Greedy Matching -/

section GreedyMatching

private def findFirstAux (v : Comp) (a : ℕ+) : ℕ → Option (Fin v.length)
  | k =>
    if hk : k < v.length then
      if a ≤ v.part ⟨k, hk⟩ then some ⟨k, hk⟩
      else findFirstAux v a (k + 1)
    else none
termination_by k => v.length - k

private lemma findFirstAux_eq_some_iff (v : Comp) (a : ℕ+) :
    ∀ (k : ℕ) (i : Fin v.length),
      findFirstAux v a k = some i ↔
        (k ≤ i.1 ∧ a ≤ v.part i) ∧
          ∀ i' : Fin v.length, k ≤ i'.1 → a ≤ v.part i' → i ≤ i'
  | k, i => by
    rw [findFirstAux]
    split_ifs with hk ha
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨⟨le_rfl, ha⟩, fun i' hi' _ ↦ hi'⟩
      · rintro ⟨⟨hk_le, _⟩, hmin⟩
        exact Fin.ext (le_antisymm hk_le (hmin ⟨k, hk⟩ le_rfl ha))
    · rw [findFirstAux_eq_some_iff v a (k + 1) i]
      constructor
      · rintro ⟨⟨hk1, hai⟩, hmin⟩
        refine ⟨⟨Nat.le_of_succ_le hk1, hai⟩, fun i' hi' hai' ↦ ?_⟩
        rcases eq_or_lt_of_le hi' with heq | hlt
        · have hik : (⟨k, hk⟩ : Fin v.length) = i' := Fin.ext heq
          exact absurd (hik ▸ hai') ha
        · exact hmin i' hlt hai'
      · rintro ⟨⟨hk_le, hai⟩, hmin⟩
        have hne : k ≠ i.1 := fun heq ↦ ha ((Fin.ext heq : (⟨k, hk⟩ : Fin v.length) = i) ▸ hai)
        refine ⟨⟨lt_of_le_of_ne hk_le hne, hai⟩, fun i' hi' hai' ↦ ?_⟩
        exact hmin i' (Nat.le_of_succ_le hi') hai'
    · refine ⟨(fun h ↦ by cases h), (fun ⟨⟨hk_le, _⟩, _⟩ ↦ ?_)⟩
      exact absurd (lt_of_le_of_lt hk_le i.isLt) hk
termination_by k => v.length - k

private lemma findFirstAux_eq_none_iff (v : Comp) (a : ℕ+) :
    ∀ k : ℕ, findFirstAux v a k = none ↔ ∀ i : Fin v.length, ¬ (k ≤ i.1 ∧ a ≤ v.part i)
  | k => by
    rw [findFirstAux]
    split_ifs with hk ha
    · refine ⟨(fun h ↦ by cases h), (fun h ↦ absurd ⟨le_rfl, ha⟩ (h ⟨k, hk⟩))⟩
    · rw [findFirstAux_eq_none_iff v a (k + 1)]
      constructor
      · rintro h i ⟨hi_le, hai⟩
        rcases eq_or_lt_of_le hi_le with heq | hlt
        · exact ha ((Fin.ext heq : (⟨k, hk⟩ : Fin v.length) = i) ▸ hai)
        · exact h i ⟨hlt, hai⟩
      · rintro h i ⟨hi_lt, hai⟩
        exact h i ⟨Nat.le_of_succ_le hi_lt, hai⟩
    · refine ⟨(fun _ i ⟨hi_le, _⟩ ↦ absurd (lt_of_le_of_lt hi_le i.isLt) hk), (fun _ ↦ rfl)⟩
termination_by k => v.length - k

private def nextStart {j n : ℕ} (prev : Fin j → Fin n) : ℕ :=
  match j with
  | 0 => 0
  | k + 1 => (prev (Fin.last k)).1 + 1

private lemma nextStart_le_of_strictMono {j n : ℕ} {prev : Fin j → Fin n}
    {e : Fin (j + 1) → Fin n} (he : StrictMono e) (hle : ∀ t : Fin j, prev t ≤ e t.castSucc) :
    nextStart prev ≤ (e (Fin.last j)).1 := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ k =>
    change (prev (Fin.last k)).1 + 1 ≤ (e (Fin.last (k + 1))).1
    have h1 : (prev (Fin.last k)).1 ≤ (e (Fin.last k).castSucc).1 := hle (Fin.last k)
    have h2 : e (Fin.last k).castSucc < e (Fin.last (k + 1)) :=
      he (Fin.castSucc_lt_last (Fin.last k))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)

private lemma lt_of_nextStart_le {j n : ℕ} {prev : Fin j → Fin n} {next : Fin n}
    (hprev : Monotone prev) (hstart : nextStart prev ≤ next.1) :
    ∀ t : Fin j, prev t < next := by
  cases j with
  | zero => intro t; exact t.elim0
  | succ k =>
    intro t
    change (prev (Fin.last k)).1 + 1 ≤ next.1 at hstart
    exact lt_of_le_of_lt (hprev (Fin.le_last t)) hstart

private lemma strictMono_snoc {n : ℕ} {α : Type*} [LinearOrder α]
    {f : Fin n → α} {x : α} (hf : StrictMono f) (hx : ∀ i : Fin n, f i < x) :
    StrictMono (Fin.snoc f x) := by
  intro a b hab
  cases b using Fin.lastCases with
  | cast b =>
    cases a using Fin.lastCases with
    | cast a => simpa using hf (Fin.castSucc_lt_castSucc_iff.mp hab)
    | last => exact absurd hab (not_lt_of_gt (Fin.castSucc_lt_last b))
  | last =>
    cases a using Fin.lastCases with
    | cast a => simpa using hx a
    | last => exact absurd hab (lt_irrefl _)

private def greedyLoop (u v : Comp) :
    ∀ (j : ℕ), j ≤ u.length → Option (Fin j → Fin v.length)
  | 0, _ => some Fin.elim0
  | j + 1, hj =>
    match greedyLoop u v j (Nat.le_of_lt hj) with
    | none => none
    | some prev =>
      match findFirstAux v (u.part ⟨j, hj⟩) (nextStart prev) with
      | none => none
      | some next => some (Fin.snoc prev next)

private lemma greedyLoop_spec (u v : Comp) :
    ∀ (j : ℕ) (hj : j ≤ u.length),
      (∀ g : Fin j → Fin v.length, greedyLoop u v j hj = some g →
        StrictMono g ∧
        (∀ t : Fin j, u.part ⟨t.1, lt_of_lt_of_le t.isLt hj⟩ ≤ v.part (g t)) ∧
        (∀ e : Fin j → Fin v.length, StrictMono e →
          (∀ t : Fin j, u.part ⟨t.1, lt_of_lt_of_le t.isLt hj⟩ ≤ v.part (e t)) →
          ∀ t : Fin j, g t ≤ e t)) ∧
      ((∃ e : Fin j → Fin v.length, StrictMono e ∧
          ∀ t : Fin j, u.part ⟨t.1, lt_of_lt_of_le t.isLt hj⟩ ≤ v.part (e t)) →
        (greedyLoop u v j hj).isSome)
  | 0, _ => by
    refine ⟨fun g hg ↦ ?_, fun _ ↦ rfl⟩
    have hg0 : g = Fin.elim0 := (Option.some_inj.mp hg).symm
    subst hg0
    exact ⟨fun a _ _ ↦ a.elim0, fun t ↦ t.elim0, fun _ _ _ t ↦ t.elim0⟩
  | j + 1, hj => by
    have hj' : j ≤ u.length := Nat.le_of_lt hj
    obtain ⟨ih_some, ih_exists⟩ := greedyLoop_spec u v j hj'
    constructor
    · intro g hg
      cases hprev : greedyLoop u v j hj' with
      | none => simp [greedyLoop, hprev] at hg
      | some prev =>
        obtain ⟨hprev_mono, hprev_part, hprev_min⟩ := ih_some prev hprev
        cases hnext : findFirstAux v (u.part ⟨j, hj⟩) (nextStart prev) with
        | none => simp [greedyLoop, hprev, hnext] at hg
        | some next =>
          have hg_eq : Fin.snoc prev next = g := by
            simpa [greedyLoop, hprev, hnext] using hg
          subst hg_eq
          obtain ⟨⟨hstart, hpart_next⟩, hmin_next⟩ :=
            (findFirstAux_eq_some_iff v (u.part ⟨j, hj⟩) (nextStart prev) next).mp hnext
          have hsnoc_mono : StrictMono (Fin.snoc prev next) :=
            strictMono_snoc hprev_mono (lt_of_nextStart_le hprev_mono.monotone hstart)
          refine ⟨hsnoc_mono, fun t ↦ ?_, fun e he_mono he_part t ↦ ?_⟩
          · cases t using Fin.lastCases with
            | cast s => simpa using hprev_part s
            | last => simpa using hpart_next
          · let e' : Fin j → Fin v.length := fun s ↦ e s.castSucc
            have he'_mono : StrictMono e' := fun a b hab ↦
              he_mono (Fin.castSucc_lt_castSucc_iff.mpr hab)
            have he'_part : ∀ s : Fin j,
                u.part ⟨s.1, lt_of_lt_of_le s.isLt hj'⟩ ≤ v.part (e' s) := fun s ↦
              he_part s.castSucc
            have hmin_prev := hprev_min e' he'_mono he'_part
            have hstart_e : nextStart prev ≤ (e (Fin.last j)).1 :=
              nextStart_le_of_strictMono he_mono hmin_prev
            have hpart_e : u.part ⟨j, hj⟩ ≤ v.part (e (Fin.last j)) := he_part (Fin.last j)
            have hle_last : next ≤ e (Fin.last j) :=
              hmin_next (e (Fin.last j)) hstart_e hpart_e
            cases t using Fin.lastCases with
            | cast s => simpa using hmin_prev s
            | last => simpa using hle_last
    · rintro ⟨e, he_mono, he_part⟩
      let e' : Fin j → Fin v.length := fun s ↦ e s.castSucc
      have he'_mono : StrictMono e' := fun a b hab ↦
        he_mono (Fin.castSucc_lt_castSucc_iff.mpr hab)
      have he'_part : ∀ s : Fin j,
          u.part ⟨s.1, lt_of_lt_of_le s.isLt hj'⟩ ≤ v.part (e' s) := fun s ↦
        he_part s.castSucc
      obtain ⟨prev, hprev⟩ := Option.isSome_iff_exists.mp (ih_exists ⟨e', he'_mono, he'_part⟩)
      obtain ⟨_, _, hprev_min⟩ := ih_some prev hprev
      have hstart_e : nextStart prev ≤ (e (Fin.last j)).1 :=
        nextStart_le_of_strictMono he_mono (hprev_min e' he'_mono he'_part)
      have hpart_e : u.part ⟨j, hj⟩ ≤ v.part (e (Fin.last j)) := he_part (Fin.last j)
      cases hnext : findFirstAux v (u.part ⟨j, hj⟩) (nextStart prev) with
      | none =>
        exact absurd ⟨hstart_e, hpart_e⟩
          ((findFirstAux_eq_none_iff v (u.part ⟨j, hj⟩) (nextStart prev)).mp hnext
            (e (Fin.last j)))
      | some next => simp [greedyLoop, hprev, hnext]

/-- Greedy matching of the parts of `u` into the leftmost sufficiently large parts of `v`. -/
def greedyMatch (u v : Comp) : Option (Fin u.length → Fin v.length) :=
  greedyLoop u v u.length le_rfl

private lemma greedyMatch_def (u v : Comp) :
    greedyMatch u v = greedyLoop u v u.length le_rfl := rfl

/-- Every successful greedy match is strictly increasing on part indices. -/
theorem greedyMatch_strictMono {u v : Comp} {g : Fin u.length → Fin v.length}
    (hg : greedyMatch u v = some g) : StrictMono g := by
  rw [greedyMatch_def] at hg
  exact ((greedyLoop_spec u v u.length le_rfl).1 g hg).1

/-- Every successful greedy match dominates the corresponding parts of `u`. -/
theorem greedyMatch_part_le {u v : Comp} {g : Fin u.length → Fin v.length}
    (hg : greedyMatch u v = some g) (j : Fin u.length) :
    u.part j ≤ v.part (g j) := by
  rw [greedyMatch_def] at hg
  exact ((greedyLoop_spec u v u.length le_rfl).1 g hg).2.1 j

/-- Leftmost optimality of greedy matching: for any order-preserving injection
`e : Fin u.length ↪o Fin v.length` dominating the parts of `u`, the greedy match satisfies
`g j ≤ e j` for all `j`. -/
theorem greedyMatch_minimal {u v : Comp} {g : Fin u.length → Fin v.length}
    (hg : greedyMatch u v = some g) (e : Fin u.length ↪o Fin v.length)
    (he : ∀ j : Fin u.length, u.part j ≤ v.part (e j)) (j : Fin u.length) :
    g j ≤ e j := by
  rw [greedyMatch_def] at hg
  exact ((greedyLoop_spec u v u.length le_rfl).1 g hg).2.2 e e.strictMono he j

/-- Greedy matching succeeds if and only if `u` is contained in `v`. -/
theorem greedyMatch_isSome_iff_le {u v : Comp} :
    (greedyMatch u v).isSome ↔ compLe u v := by
  rw [greedyMatch_def, compLe_iff_exists_orderEmbedding]
  constructor
  · intro hs
    rcases Option.isSome_iff_exists.mp hs with ⟨g, hg⟩
    have hg' : greedyMatch u v = some g := hg
    exact ⟨OrderEmbedding.ofStrictMono g (greedyMatch_strictMono hg'), greedyMatch_part_le hg'⟩
  · rintro ⟨e, he⟩
    exact (greedyLoop_spec u v u.length le_rfl).2 ⟨e, e.strictMono, he⟩

/-- Bundle a successful greedy match as an order embedding `Fin u.length ↪o Fin v.length`. -/
@[expose] def greedyOrderEmbedding {u v : Comp} {g : Fin u.length → Fin v.length}
    (hg : greedyMatch u v = some g) : Fin u.length ↪o Fin v.length :=
  OrderEmbedding.ofStrictMono g (greedyMatch_strictMono hg)

@[simp, grind =] theorem greedyOrderEmbedding_apply {u v : Comp} {g : Fin u.length → Fin v.length}
    (hg : greedyMatch u v = some g) (j : Fin u.length) :
    greedyOrderEmbedding hg j = g j := rfl

end GreedyMatching

/-! ### 6. Subcompositions, Supports, Occurrences, Covering, Reversal, and Slices -/

section SupportsAndOccurrences

/-- The subcomposition `v_X` formed by the parts of `v` at indices in `X`. -/
abbrev subcomp := PosComposition.subcomp

/-- Every subcomposition of `v` is contained in `v`. -/
theorem subcomp_le (v : Comp) (X : Finset (Fin v.length)) (hX : X.Nonempty) :
    compLe (subcomp v X hX) v :=
  PosComposition.subcomp_le v X hX

/-- Taking all indices recovers `v`. -/
theorem subcomp_univ (v : Comp) :
    subcomp v Finset.univ ⟨⟨0, v.length_pos⟩, Finset.mem_univ _⟩ = v :=
  PosComposition.subcomp_univ v

/-- The set `supp u v` of supports of occurrences of `u` in `v`. -/
abbrev supp := PosComposition.supp

/-- Membership in `supp u v` in terms of `subcomp`. -/
theorem mem_supp_iff {u v : Comp} {X : Finset (Fin v.length)} :
    X ∈ supp u v ↔ ∃ hX : X.Nonempty, X.card = u.length ∧ compLe u (subcomp v X hX) :=
  PosComposition.mem_supp_iff

/-- Membership in `supp u v` in terms of an order embedding of part indices. -/
theorem mem_supp_iff_orderEmbedding {u v : Comp} {X : Finset (Fin v.length)} :
    X ∈ supp u v ↔
      ∃ e : Fin u.length ↪o Fin v.length,
        Finset.univ.map e.toEmbedding = X ∧ ∀ i : Fin u.length, u.part i ≤ v.part (e i) :=
  PosComposition.mem_supp_iff_orderEmbedding

/-- Every support in `supp u v` has cardinality `u.length`. -/
theorem card_eq_of_mem_supp {u v : Comp} {X : Finset (Fin v.length)} (hX : X ∈ supp u v) :
    X.card = u.length :=
  PosComposition.card_eq_of_mem_supp hX

private def suppWitness (a : Fin 4) (b : Fin 2) : Finset (Fin 8) :=
  (({0, 1, 2, 3} : Finset (Fin 8)).erase ⟨a.1, by omega⟩) ∪
    {4, 5, if b.1 = 0 then (6 : Fin 8) else 7}

private def suppEmbFun (a : Fin 4) (b : Fin 2) : Fin 6 → Fin 8
  | ⟨0, _⟩ => if (0 : ℕ) < a.1 then 0 else 1
  | ⟨1, _⟩ => if (1 : ℕ) < a.1 then 1 else 2
  | ⟨2, _⟩ => if (2 : ℕ) < a.1 then 2 else 3
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => if b.1 = 0 then 6 else 7

private lemma six_mem_suppWitness (a : Fin 4) (b : Fin 2) :
    (6 : Fin 8) ∈ suppWitness a b ↔ b = 0 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma cast_mem_suppWitness (x a : Fin 4) (b : Fin 2) :
    (⟨x.1, by omega⟩ : Fin 8) ∈ suppWitness a b ↔ x ≠ a := by
  fin_cases x <;> fin_cases a <;> fin_cases b <;> decide

private lemma mem_suppWitness_iff (a : Fin 4) (b : Fin 2) (x : Fin 8) :
    x ∈ suppWitness a b ↔
      (x.1 < 4 ∧ x.1 ≠ a.1) ∨ x.1 = 4 ∨ x.1 = 5 ∨
        x.1 = if b.1 = 0 then 6 else 7 := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> decide

private lemma exists_suppEmbFun_iff (a : Fin 4) (b : Fin 2) (x : Fin 8) :
    (∃ i : Fin 6, suppEmbFun a b i = x) ↔
      (x.1 < 4 ∧ x.1 ≠ a.1) ∨ x.1 = 4 ∨ x.1 = 5 ∨
        x.1 = if b.1 = 0 then 6 else 7 := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> decide

private lemma suppEmbFun_part_le (a : Fin 4) (b : Fin 2) (k : Fin 6) :
    (mkComp [1, 2, 2, 3, 2, 1] (by decide)).part k ≤
      (mkComp [1, 3, 2, 2, 4, 2, 1, 1] (by decide)).part (suppEmbFun a b k) := by
  fin_cases a <;> fin_cases b <;> fin_cases k <;> decide

private lemma suppWitness_injective :
    Function.Injective (fun p : Fin 4 × Fin 2 ↦ suppWitness p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  dsimp only at h
  have ha : a₁ = a₂ := by
    by_contra hne
    have h1 : (⟨a₁.1, by omega⟩ : Fin 8) ∈ suppWitness a₁ b₁ := by
      rw [h]
      exact (cast_mem_suppWitness a₁ a₂ b₂).mpr hne
    exact (cast_mem_suppWitness a₁ a₁ b₁).mp h1 rfl
  subst ha
  have hb : b₁ = b₂ := by
    have h6 : (6 : Fin 8) ∈ suppWitness a₁ b₁ ↔ (6 : Fin 8) ∈ suppWitness a₁ b₂ := by rw [h]
    rw [six_mem_suppWitness, six_mem_suppWitness] at h6
    fin_cases b₁ <;> fin_cases b₂ <;> simp_all
  exact Prod.ext rfl hb

private lemma supp_ex122321_eq :
    let u := mkComp [1, 2, 2, 3, 2, 1] (by decide)
    let v := mkComp [1, 3, 2, 2, 4, 2, 1, 1] (by decide)
    let isoV : Fin 8 ≃o Fin v.length := Fin.castOrderIso rfl
    supp u v = (Finset.univ : Finset (Fin 4 × Fin 2)).image
      (fun p ↦ (suppWitness p.1 p.2).map isoV.toEmbedding) := by
  intro u v isoV
  let isoU : Fin 6 ≃o Fin u.length := Fin.castOrderIso rfl
  ext X
  rw [mem_supp_iff_orderEmbedding, Finset.mem_image]
  constructor
  · rintro ⟨e, rfl, he⟩
    let e' : Fin 6 ↪o Fin 8 :=
      isoU.toOrderEmbedding.trans (e.trans isoV.symm.toOrderEmbedding)
    have he'_apply : ∀ i : Fin 6, e' i = isoV.symm (e (isoU i)) := fun _ ↦ rfl
    have he3_ge : 3 ≤ (e' 3).1 := by
      have h01 : e' 0 < e' 1 := e'.strictMono (by decide)
      have h12 : e' 1 < e' 2 := e'.strictMono (by decide)
      have h23 : e' 2 < e' 3 := e'.strictMono (by decide)
      omega
    have he3_le : (e' 3).1 ≤ 5 := by
      have h34 : e' 3 < e' 4 := e'.strictMono (by decide)
      have h45 : e' 4 < e' 5 := e'.strictMono (by decide)
      have h5 : (e' 5).1 < 8 := (e' 5).isLt
      omega
    have hp3 : (3 : ℕ+) ≤ v.part (isoV (e' 3)) := he (isoU 3)
    have he3_eq : e' 3 = 4 := by
      have hval : (e' 3).1 = 3 ∨ (e' 3).1 = 4 ∨ (e' 3).1 = 5 := by omega
      rcases hval with h | h | h
      · have hidx : e' 3 = 3 := Fin.ext h
        rw [hidx] at hp3
        exact absurd hp3 (by decide)
      · exact Fin.ext h
      · have hidx : e' 3 = 5 := Fin.ext h
        rw [hidx] at hp3
        exact absurd hp3 (by decide)
    have he4_eq : e' 4 = 5 := by
      have h34 : 4 < (e' 4).1 := by
        have hlt := e'.strictMono (by decide : (3 : Fin 6) < 4)
        rw [he3_eq] at hlt
        exact hlt
      have h45 : (e' 4).1 < (e' 5).1 := e'.strictMono (by decide)
      have h5 : (e' 5).1 < 8 := (e' 5).isLt
      have hp4 : (2 : ℕ+) ≤ v.part (isoV (e' 4)) := he (isoU 4)
      have hval : (e' 4).1 = 5 ∨ (e' 4).1 = 6 := by omega
      rcases hval with h | h
      · exact Fin.ext h
      · have hidx : e' 4 = 6 := Fin.ext h
        rw [hidx] at hp4
        exact absurd hp4 (by decide)
    have he5_or : e' 5 = 6 ∨ e' 5 = 7 := by
      have h45 : 5 < (e' 5).1 := by
        have hlt := e'.strictMono (by decide : (4 : Fin 6) < 5)
        rw [he4_eq] at hlt
        exact hlt
      have h5 : (e' 5).1 < 8 := (e' 5).isLt
      omega
    let S3 : Finset (Fin 8) := {e' 0, e' 1, e' 2}
    let S4 : Finset (Fin 8) := {0, 1, 2, 3}
    have hS3_sub : S3 ⊆ S4 := by
      intro x hx
      have hx_lt : x.1 < 4 := by
        have h03 : e' 0 < e' 3 := e'.strictMono (by decide)
        have h13 : e' 1 < e' 3 := e'.strictMono (by decide)
        have h23 : e' 2 < e' 3 := e'.strictMono (by decide)
        rw [he3_eq] at h03 h13 h23
        simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> omega
      simp only [S4, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    have hS3_card : S3.card = 3 := by
      have h01 : e' 0 ≠ e' 1 := (e'.strictMono (by decide)).ne
      have h02 : e' 0 ≠ e' 2 := (e'.strictMono (by decide)).ne
      have h12 : e' 1 ≠ e' 2 := (e'.strictMono (by decide)).ne
      have h1 : e' 1 ∉ ({e' 2} : Finset (Fin 8)) := Finset.notMem_singleton.mpr h12
      have h0 : e' 0 ∉ insert (e' 1) ({e' 2} : Finset (Fin 8)) := by simp [h01, h02]
      simp [S3, Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1]
    have hex_not : ∃ x ∈ S4, x ∉ S3 := by
      by_contra! hsub
      have hle := Finset.card_le_card hsub
      have hS4_card : S4.card = 4 := by decide
      omega
    rcases hex_not with ⟨x, hxS4, hxS3⟩
    have hx_lt : x.1 < 4 := by
      simp only [S4, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hxS4
      omega
    let a : Fin 4 := ⟨x.1, hx_lt⟩
    have hx_eq : x = ⟨a.1, by omega⟩ := Fin.ext rfl
    have hS3_eq : S3 = S4.erase ⟨a.1, by omega⟩ := by
      refine Finset.eq_of_subset_of_card_le
        (Finset.subset_erase.mpr ⟨hS3_sub, hx_eq ▸ hxS3⟩) ?_
      rw [Finset.card_erase_of_mem (hx_eq ▸ hxS4), hS3_card]
      decide
    let b : Fin 2 := if e' 5 = 6 then 0 else 1
    refine ⟨(a, b), Finset.mem_univ _, ?_⟩
    have hpre : Finset.univ.map e'.toEmbedding = suppWitness a b := by
      have huniv6 : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
      rw [huniv6]
      simp only [Finset.map_insert, Finset.map_singleton, RelEmbedding.coe_toEmbedding]
      have htail : ({e' 3, e' 4, e' 5} : Finset (Fin 8)) =
          {4, 5, if b.1 = 0 then (6 : Fin 8) else 7} := by
        rcases he5_or with h5 | h5 <;> simp [b, he3_eq, he4_eq, h5]
      calc
        insert (e' 0) (insert (e' 1) (insert (e' 2) (insert (e' 3) (insert (e' 4) {e' 5}))))
          = S3 ∪ {e' 3, e' 4, e' 5} := by ext z; simp [S3]; tauto
        _ = suppWitness a b := by rw [hS3_eq, htail]; rfl
    rw [← hpre, Finset.map_map]
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨isoU i, by simp [he'_apply]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨isoU.symm j, by simp [he'_apply]⟩
  · rintro ⟨⟨a, b⟩, _, rfl⟩
    have hmono : StrictMono (suppEmbFun a b) := by
      fin_cases a <;> fin_cases b <;> decide
    let e' : Fin 6 ↪o Fin 8 := OrderEmbedding.ofStrictMono (suppEmbFun a b) hmono
    let e : Fin u.length ↪o Fin v.length :=
      isoU.symm.toOrderEmbedding.trans (e'.trans isoV.toOrderEmbedding)
    have hpart : ∀ i : Fin u.length, u.part i ≤ v.part (e i) := by
      intro i
      have hi : i = isoU (isoU.symm i) := (isoU.apply_symm_apply i).symm
      rw [hi]
      have hle := suppEmbFun_part_le a b (isoU.symm i)
      change u.part (isoU (isoU.symm i)) ≤ v.part (isoV (suppEmbFun a b (isoU.symm i))) at hle
      exact hle
    have himg_eq :
        Finset.univ.map e.toEmbedding = (suppWitness a b).map isoV.toEmbedding := by
      have himg' : Finset.univ.map e'.toEmbedding = suppWitness a b := by
        ext x
        simp only [Finset.mem_map, Finset.mem_univ, OrderEmbedding.coe_ofStrictMono,
          RelEmbedding.coe_toEmbedding, true_and, e']
        exact (exists_suppEmbFun_iff a b x).trans (mem_suppWitness_iff a b x).symm
      rw [← himg', Finset.map_map]
      ext y
      simp only [Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding, true_and, e]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨isoU.symm i, by simp⟩
      · rintro ⟨k, rfl⟩
        exact ⟨isoU k, by simp⟩
    exact ⟨e, himg_eq, hpart⟩

/-- The 0-based support `{0, 1, 3, 4, 5, 7}` (1-based `{1, 2, 4, 5, 6, 8}`) belongs to
`supp (122321) (13224211)`. -/
theorem exFigCompOcc :
    let u := mkComp [1, 2, 2, 3, 2, 1] (by decide)
    let v := mkComp [1, 3, 2, 2, 4, 2, 1, 1] (by decide)
    let isoV : Fin 8 ≃o Fin v.length := Fin.castOrderIso rfl
    (({0, 1, 3, 4, 5, 7} : Finset (Fin 8)).map isoV.toEmbedding) ∈ supp u v := by
  intro u v isoV
  rw [supp_ex122321_eq, Finset.mem_image]
  refine ⟨((2 : Fin 4), (1 : Fin 2)), Finset.mem_univ _, ?_⟩
  have hw : suppWitness 2 1 = ({0, 1, 3, 4, 5, 7} : Finset (Fin 8)) := by decide
  rw [hw]

/-- The supports of `u = 122321` in `v = 13224211` form a set of cardinality `8`. -/
theorem exSupp122321 :
    let u := mkComp [1, 2, 2, 3, 2, 1] (by decide)
    let v := mkComp [1, 3, 2, 2, 4, 2, 1, 1] (by decide)
    (supp u v).card = 8 := by
  intro u v
  let isoV : Fin 8 ≃o Fin v.length := Fin.castOrderIso rfl
  have hinj : Function.Injective (fun p : Fin 4 × Fin 2 ↦
      (suppWitness p.1 p.2).map isoV.toEmbedding) := by
    intro p₁ p₂ h
    exact suppWitness_injective (Finset.map_injective isoV.toEmbedding h)
  rw [supp_ex122321_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- The number of occurrences `occ u v` of `u` in `v`. -/
abbrev occ := PosComposition.occ

/-- Expression for `occ u v` as a sum over all `u.length`-element subsets `X` of
`Fin v.length` of products of binomial coefficients. -/
theorem occ_eq_sum_powersetCard (u v : Comp) :
    occ u v =
      ∑ X ∈ ((Finset.univ : Finset (Fin v.length)).powersetCard u.length).attach,
        ∏ j : Fin u.length,
          Nat.choose
            (v.part (X.1.orderEmbOfFin (Finset.mem_powersetCard.mp X.2).2 j) : ℕ)
            (u.part j : ℕ) := by
  change PosComposition.occ u v = _
  rw [PosComposition.occ_eq_sum_supp_prod]
  let P := (Finset.univ : Finset (Fin v.length)).powersetCard u.length
  let f : Finset (Fin v.length) → ℕ := fun X ↦
    if hX : X.card = u.length then
      ∏ j : Fin u.length, Nat.choose (v.part (X.orderEmbOfFin hX j) : ℕ) (u.part j : ℕ)
    else 0
  have h1 :
      (∑ X ∈ (supp u v).attach,
        ∏ i : Fin u.length,
          Nat.choose (v.part (X.1.orderEmbOfFin (card_eq_of_mem_supp X.2) i) : ℕ)
            (u.part i : ℕ)) = ∑ X ∈ supp u v, f X := by
    rw [← Finset.sum_attach (supp u v) f]
    refine Finset.sum_congr rfl fun ⟨X, hX⟩ _ ↦ ?_
    simp [f, card_eq_of_mem_supp hX]
  have h2 :
      (∑ X ∈ P.attach,
        ∏ j : Fin u.length,
          Nat.choose
            (v.part (X.1.orderEmbOfFin (Finset.mem_powersetCard.mp X.2).2 j) : ℕ)
            (u.part j : ℕ)) = ∑ X ∈ P, f X := by
    rw [← Finset.sum_attach P f]
    refine Finset.sum_congr rfl fun ⟨X, hX⟩ _ ↦ ?_
    simp [f, (Finset.mem_powersetCard.mp hX).2]
  rw [h1, h2]
  refine Finset.sum_subset (fun X hX ↦ Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, card_eq_of_mem_supp hX⟩) fun X hXP hXnot ↦ ?_
  have hc : X.card = u.length := (Finset.mem_powersetCard.mp hXP).2
  simp only [f, hc, ↓reduceDIte]
  have hnot_le : ¬ ∀ j : Fin u.length, u.part j ≤ v.part (X.orderEmbOfFin hc j) := by
    intro hle
    exact hXnot (mem_supp_iff_orderEmbedding.mpr
      ⟨X.orderEmbOfFin hc, Finset.map_orderEmbOfFin_univ X hc, hle⟩)
  push Not at hnot_le
  rcases hnot_le with ⟨j, hj⟩
  exact Finset.prod_eq_zero (Finset.mem_univ j) (Nat.choose_eq_zero_of_lt hj)

/-- Expression for `occ u v` restricted to supports `X ∈ supp u v`. -/
theorem occ_eq_sum_supp (u v : Comp) :
    occ u v =
      ∑ X ∈ supp u v,
        ((Finset.sort X (· ≤ ·)).zipWith
          (fun j (a : ℕ+) ↦ Nat.choose (v.part j : ℕ) (a : ℕ)) u.blocks).prod :=
  PosComposition.occ_eq_sum_supp u v

/-- Product-of-binomials expression for `occ u v` summed over supports `X ∈ supp u v`. -/
theorem occ_eq_sum_supp_prod (u v : Comp) :
    occ u v =
      ∑ X ∈ (supp u v).attach,
        ∏ i : Fin u.length,
          Nat.choose (v.part (X.1.orderEmbOfFin (card_eq_of_mem_supp X.2) i) : ℕ)
            (u.part i : ℕ) :=
  PosComposition.occ_eq_sum_supp_prod u v

/-- A composition `u` occurs in `v` (`0 < occ u v`) iff `compLe u v`. -/
theorem occ_pos_iff_le {u v : Comp} : 0 < occ u v ↔ compLe u v :=
  PosComposition.occ_pos_iff_le

/-- If `¬ compLe u v`, then `occ u v = 0`. -/
theorem occ_eq_zero_of_not_le {u v : Comp} (h : ¬ compLe u v) : occ u v = 0 :=
  PosComposition.occ_eq_zero_of_not_le h

/-- Occurrence counts are monotone in the containing composition. -/
theorem occ_mono {u v₁ v₂ : Comp} (h : compLe v₁ v₂) : occ u v₁ ≤ occ u v₂ :=
  PosComposition.occ_mono h

/-- A composition `v` is covered by `u` when every part index of `v` belongs to some support of
`u` in `v`. -/
abbrev IsCovered := PosComposition.IsCovered

/-- `IsCovered u v` holds iff the union of all supports of `u` in `v` is `Finset.univ`. -/
theorem isCovered_iff_biUnion {u v : Comp} :
    IsCovered u v ↔ (supp u v).biUnion id = Finset.univ :=
  PosComposition.isCovered_iff_biUnion

/-- If `v` is covered by `u`, then `compLe u v`. -/
theorem le_of_isCovered {u v : Comp} (h : IsCovered u v) : compLe u v :=
  PosComposition.le_of_isCovered h

/-- Reversal of a composition: reverses the order of parts while preserving all part sizes. -/
abbrev rev (u : Comp) : Comp := u.reverse

@[grind =] theorem rev_rev (u : Comp) : rev (rev u) = u := u.reverse_reverse

/-- Reversing both compositions preserves the occurrence count. -/
theorem occ_rev (u v : Comp) : occ (rev u) (rev v) = occ u v :=
  PosComposition.occ_reverse u v

/-- Reversal as an order automorphism of `(Comp, ≤)`. -/
@[expose] def revOrderIso : Comp ≃o Comp := PosComposition.reverseOrderIso

@[simp, grind =] theorem revOrderIso_apply (u : Comp) : revOrderIso u = rev u := rfl

/-- Covering is preserved under reversal. -/
theorem isCovered_rev_iff {u v : Comp} :
    IsCovered (rev u) (rev v) ↔ IsCovered u v :=
  PosComposition.isCovered_reverse_iff

/-- The prefix of `u` up to index `i` (subcomposition on indices `{j | j < i}`, or `none` when
`i = 0`). -/
@[expose] def prefixBefore (u : Comp) (i : Fin u.length) : Option Comp :=
  if hi : (Finset.univ.filter (· < i)).Nonempty then
    some (u.subcomp (Finset.univ.filter (· < i)) hi)
  else
    none

/-- The suffix of `u` after index `i` (subcomposition on indices `{j | i < j}`, or `none` when
`i` is the last index). -/
@[expose] def suffixAfter (u : Comp) (i : Fin u.length) : Option Comp :=
  if hi : (Finset.univ.filter (i < ·)).Nonempty then
    some (u.subcomp (Finset.univ.filter (i < ·)) hi)
  else
    none

theorem prefixBefore_eq_subcomp {u : Comp} {i : Fin u.length}
    (hi : (Finset.univ.filter (· < i)).Nonempty) :
    prefixBefore u i = some (u.subcomp (Finset.univ.filter (· < i)) hi) :=
  dite_eq_left hi

theorem suffixAfter_eq_subcomp {u : Comp} {i : Fin u.length}
    (hi : (Finset.univ.filter (i < ·)).Nonempty) :
    suffixAfter u i = some (u.subcomp (Finset.univ.filter (i < ·)) hi) :=
  dite_eq_left hi

theorem prefixBefore_isSome_iff {u : Comp} {i : Fin u.length} :
    (prefixBefore u i).isSome ↔ 0 < i.1 := by
  rw [prefixBefore]
  split_ifs with hi
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    rcases hi with ⟨j, hj⟩
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_filter.mp hj).2
  · refine ⟨fun h ↦ by simp at h, fun hpos ↦ ?_⟩
    exact absurd ⟨⟨0, lt_trans hpos i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩ hi

theorem suffixAfter_isSome_iff {u : Comp} {i : Fin u.length} :
    (suffixAfter u i).isSome ↔ i.1 + 1 < u.length := by
  rw [suffixAfter]
  split_ifs with hi
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    rcases hi with ⟨j, hj⟩
    exact Nat.lt_of_le_of_lt (Finset.mem_filter.mp hj).2 j.isLt
  · refine ⟨fun h ↦ by simp at h, fun hlt ↦ ?_⟩
    exact absurd ⟨⟨i.1 + 1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self _⟩⟩ hi

@[simp, grind =] theorem prefixBefore_zero (u : Comp) :
    prefixBefore u ⟨0, u.length_pos⟩ = none := by
  rw [← Option.not_isSome_iff_eq_none, prefixBefore_isSome_iff]
  exact lt_irrefl 0

@[simp, grind =] theorem suffixAfter_last (u : Comp) :
    suffixAfter u ⟨u.length - 1, Nat.sub_lt u.length_pos Nat.zero_lt_one⟩ = none := by
  rw [← Option.not_isSome_iff_eq_none, suffixAfter_isSome_iff]
  have hpos := u.length_pos
  intro hlt
  change u.length - 1 + 1 < u.length at hlt
  omega

theorem prefixBefore_le {u : Comp} {i : Fin u.length} {p : Comp}
    (hp : prefixBefore u i = some p) : compLe p u := by
  rw [prefixBefore] at hp
  split_ifs at hp with hi
  · obtain rfl := Option.some_inj.mp hp
    exact subcomp_le u _ hi

theorem suffixAfter_le {u : Comp} {i : Fin u.length} {s : Comp}
    (hs : suffixAfter u i = some s) : compLe s u := by
  rw [suffixAfter] at hs
  split_ifs at hs with hi
  · obtain rfl := Option.some_inj.mp hs
    exact subcomp_le u _ hi

private lemma sort_filter_lt_eq_take (n : ℕ) (i : Fin n) :
    (Finset.univ.filter (· < i)).sort (· ≤ ·) = (List.finRange n).take i.1 := by
  have hnodup : ((List.finRange n).take i.1).Nodup := (List.nodup_finRange n).take
  have hpw : ((List.finRange n).take i.1).Pairwise (· ≤ ·) :=
    ((List.pairwise_lt_finRange n).imp fun h ↦ h.le).take
  have htoFinset : ((List.finRange n).take i.1).toFinset = Finset.univ.filter (· < i) := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_take_iff_getElem]
    constructor
    · rintro ⟨m, hm, rfl⟩
      rw [List.length_finRange] at hm
      rw [List.getElem_finRange, Fin.lt_def]
      exact lt_of_lt_of_le hm (Nat.min_le_left _ _)
    · intro hx
      refine ⟨x.1, ?_, Fin.ext (by simp [List.getElem_finRange])⟩
      rw [List.length_finRange]
      exact lt_min hx (lt_trans hx i.isLt)
  rw [← htoFinset]
  exact (List.toFinset_sort (· ≤ ·) hnodup).mpr hpw

private lemma sort_filter_gt_eq_drop (n : ℕ) (i : Fin n) :
    (Finset.univ.filter (i < ·)).sort (· ≤ ·) = (List.finRange n).drop (i.1 + 1) := by
  have hnodup : ((List.finRange n).drop (i.1 + 1)).Nodup := (List.nodup_finRange n).drop
  have hpw : ((List.finRange n).drop (i.1 + 1)).Pairwise (· ≤ ·) :=
    ((List.pairwise_lt_finRange n).imp fun h ↦ h.le).drop
  have htoFinset : ((List.finRange n).drop (i.1 + 1)).toFinset = Finset.univ.filter (i < ·) := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_drop_iff_getElem]
    constructor
    · rintro ⟨m, hm, rfl⟩
      rw [List.getElem_finRange, Fin.lt_def]
      simp only [Fin.val_cast]
      omega
    · intro hx
      have hx' : i.1 < x.1 := hx
      have hxn : x.1 < n := x.isLt
      refine ⟨x.1 - (i.1 + 1), ?_, Fin.ext (by simp [List.getElem_finRange]; omega)⟩
      rw [List.length_finRange]
      omega
  rw [← htoFinset]
  exact (List.toFinset_sort (· ≤ ·) hnodup).mpr hpw

theorem blocks_prefixBefore {u : Comp} {i : Fin u.length} {p : Comp}
    (hp : prefixBefore u i = some p) : p.blocks = u.blocks.take i.1 := by
  rw [prefixBefore] at hp
  split_ifs at hp with hi
  · obtain rfl := Option.some_inj.mp hp
    rw [PosComposition.blocks_subcomp, sort_filter_lt_eq_take u.length i,
      List.map_take, ← List.ofFn_eq_map, PosComposition.ofFn_part]

theorem blocks_suffixAfter {u : Comp} {i : Fin u.length} {s : Comp}
    (hs : suffixAfter u i = some s) : s.blocks = u.blocks.drop (i.1 + 1) := by
  rw [suffixAfter] at hs
  split_ifs at hs with hi
  · obtain rfl := Option.some_inj.mp hs
    rw [PosComposition.blocks_subcomp, sort_filter_gt_eq_drop u.length i,
      List.map_drop, ← List.ofFn_eq_map, PosComposition.ofFn_part]

theorem length_prefixBefore {u : Comp} {i : Fin u.length} {p : Comp}
    (hp : prefixBefore u i = some p) : p.length = i.1 := by
  rw [PosComposition.length_def, blocks_prefixBefore hp,
    List.length_take_of_le (Nat.le_of_lt i.isLt)]

theorem length_suffixAfter {u : Comp} {i : Fin u.length} {s : Comp}
    (hs : suffixAfter u i = some s) : s.length = u.length - 1 - i.1 := by
  rw [PosComposition.length_def, blocks_suffixAfter hs, List.length_drop,
    ← PosComposition.length_def]
  omega

theorem part_prefixBefore {u : Comp} {i : Fin u.length} {p : Comp}
    (hp : prefixBefore u i = some p) (j : Fin p.length) :
    p.part j =
      u.part ⟨j.1, lt_of_lt_of_le j.isLt (by rw [length_prefixBefore hp]; exact i.isLt.le)⟩ := by
  have hj : j.1 < u.blocks.length :=
    lt_of_lt_of_le j.isLt (by rw [length_prefixBefore hp]; exact Nat.le_of_lt i.isLt)
  change p.blocks[j.1] = u.blocks[j.1]'hj
  simp only [blocks_prefixBefore hp, List.getElem_take]

theorem part_suffixAfter {u : Comp} {i : Fin u.length} {s : Comp}
    (hs : suffixAfter u i = some s) (j : Fin s.length) :
    s.part j =
      u.part ⟨i.1 + 1 + j.1, by have := length_suffixAfter hs; omega⟩ := by
  have hij : i.1 + 1 + j.1 < u.blocks.length := by
    have hlen : s.length = u.length - 1 - i.1 := length_suffixAfter hs
    have hj : j.1 < u.length - 1 - i.1 := hlen ▸ j.isLt
    have hu : u.length = u.blocks.length := rfl
    omega
  change s.blocks[j.1] = u.blocks[i.1 + 1 + j.1]'hij
  simp only [blocks_suffixAfter hs, List.getElem_drop]

theorem prefixBefore_eq_none_iff {u : Comp} {i : Fin u.length} :
    prefixBefore u i = none ↔ i.1 = 0 := by
  rw [← Option.not_isSome_iff_eq_none, prefixBefore_isSome_iff]
  omega

theorem suffixAfter_eq_none_iff {u : Comp} {i : Fin u.length} :
    suffixAfter u i = none ↔ i.1 + 1 = u.length := by
  rw [← Option.not_isSome_iff_eq_none, suffixAfter_isSome_iff]
  have := i.isLt
  omega

theorem blocks_decomp_at (u : Comp) (i : Fin u.length) :
    ((prefixBefore u i).map PosComposition.blocks).getD [] ++ [u.part i] ++
      ((suffixAfter u i).map PosComposition.blocks).getD [] = u.blocks := by
  have hp : ((prefixBefore u i).map PosComposition.blocks).getD [] = u.blocks.take i.1 := by
    cases h : prefixBefore u i with
    | none =>
      have hi0 : i.1 = 0 := prefixBefore_eq_none_iff.mp h
      simp [hi0]
    | some p =>
      simp [blocks_prefixBefore h]
  have hs : ((suffixAfter u i).map PosComposition.blocks).getD [] =
      u.blocks.drop (i.1 + 1) := by
    cases h : suffixAfter u i with
    | none =>
      have hilast : i.1 + 1 = u.length := suffixAfter_eq_none_iff.mp h
      have hlen : u.blocks.length ≤ i.1 + 1 := by
        rw [← PosComposition.length_def]; exact hilast.symm.le
      simp [List.drop_of_length_le hlen]
    | some s =>
      simp [blocks_suffixAfter h]
  rw [hp, hs]
  have hpart : u.part i = u.blocks[i.1] := rfl
  rw [hpart, List.append_assoc, List.singleton_append]
  conv_rhs => rw [← List.take_append_drop i.1 u.blocks]
  rw [List.drop_eq_getElem_cons i.isLt]
  rfl

end SupportsAndOccurrences

end Papers.arxiv_1904_05533
