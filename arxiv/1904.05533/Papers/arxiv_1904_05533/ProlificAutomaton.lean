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

public import Papers.arxiv_1904_05533.Prolific
public import Mathlib.Data.PNat.Interval

/-!
# Section 3 (Part 2): Suffix Requirements, the Prolific Automaton, and Standardisation

Formalization under standard Lean axioms of Section 3 (Parts 2–3,
`prolific.tex:131-401`) of Michael Albert and Murray Tannock,
*Prolific Compositions* (`arXiv:1904.05533v4`, `DMTCS 21(2):10, 2019`).

## Main declarations

- **Prefix tracking & suffix requirements**: `prefixStep`, `prefixStep_def`, `maxPrefixLen`,
  `maxPrefixBlocks`, `le_maxPrefixLen_iff_dominatedSubword`, `lastOneIdx`, `localSuffixLen`,
  `localSuffixLen_def`, `automatonInit`, `automatonInit_def`, `automatonStep`,
  `automatonStep_def`, `automatonRun`, `automatonRun_def`, `suffixReqLen`, `suffixReqLen_def`,
  `suffixReqBlocks`, `suffixReqOpt`, `exTablePrefixSuffix`
  (Example 3.4 / Table 1, ), `isProlific_iff_suffixReqBlocks_nil`,
  `isProlific_iff_suffixReqOpt_empty` (Theorem 3.5, ).
- **Prolificity automaton**: `automatonAccepts`, `automatonAccepts_def`,
  `automatonAccepts_iff_isProlific`, `exAutomaton1441` (Example 3.6).
- **Critical intervals & standardisation**: `CriticalInterval`,
  `IsCriticalInterval` (Definition 3.7), `criticalEndpoints`, `criticalEndpoints_def`,
  `criticalIns`, `mem_criticalIns_iff`, `criticalIntervals`, `mem_criticalIntervals_iff`,
  `exCriticalIntervals373499` (Example 3.8), `stdPart`, `std` (Definition 3.9),
  `exStd373499` (Example 3.10), `isProlific_std_iff`, `mem_pro_iff_std`
  (Theorem 3.11, ), `exAutomatonStd1441` (Example 3.12).
-/
public section
namespace Papers.arxiv_1904_05533
open Combinatorics
open scoped Finset List

/-! ### 1. Maximal Prefixes and Suffix Requirements (`prolific.tex:131-186`) -/
section PrefixAndSuffixRequirements
/-- Greedy one-symbol transition tracking the length of the maximal prefix of `u` seen so far. -/
@[expose] def prefixStep (u : Comp) (p : ℕ) (x : ℕ+) : ℕ :=
  if h : p < u.length then if u.part ⟨p, h⟩ ≤ x then p + 1 else p else p
theorem prefixStep_def (u : Comp) (p : ℕ) (x : ℕ+) :
    prefixStep u p x =
      if h : p < u.length then if u.part ⟨p, h⟩ ≤ x then p + 1 else p else p := rfl
/-- Processing one symbol either preserves `p` or advances it by `1` (`prolific.tex:234`). -/
theorem prefixStep_eq_self_or_add_one (u : Comp) (p : ℕ) (x : ℕ+) :
    prefixStep u p x = p ∨ prefixStep u p x = p + 1 := by
  dsimp only [prefixStep]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl; exact Or.inl rfl]
theorem le_prefixStep (u : Comp) (p : ℕ) (x : ℕ+) : p ≤ prefixStep u p x := by
  rcases prefixStep_eq_self_or_add_one u p x with h | h <;> omega
theorem prefixStep_le_length {u : Comp} {p : ℕ} (hp : p ≤ u.length) (x : ℕ+) :
    prefixStep u p x ≤ u.length := by dsimp only [prefixStep]; split_ifs <;> omega
theorem prefixStep_mono (u : Comp) {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) (x : ℕ+) :
    prefixStep u p₁ x ≤ prefixStep u p₂ x := by
  rcases eq_or_lt_of_le hp with rfl | _
  · exact le_rfl
  · have := prefixStep_eq_self_or_add_one u p₁ x; have := le_prefixStep u p₂ x; omega
/-- Length of the maximal prefix of `u` occurring in the word `w` (`prolific.tex:139`). -/
@[expose] def maxPrefixLen (u : Comp) (w : List ℕ+) : ℕ := w.foldl (prefixStep u) 0
/-- Block list of the maximal prefix of `u` occurring in `w` (`prolific.tex:139`). -/
@[expose] def maxPrefixBlocks (u : Comp) (w : List ℕ+) : List ℕ+ := u.blocks.take (maxPrefixLen u w)
@[simp, grind =] theorem maxPrefixLen_nil (u : Comp) : maxPrefixLen u [] = 0 := rfl
theorem maxPrefixLen_append (u : Comp) (w₁ w₂ : List ℕ+) :
    maxPrefixLen u (w₁ ++ w₂) = w₂.foldl (prefixStep u) (maxPrefixLen u w₁) := List.foldl_append
theorem maxPrefixLen_snoc (u : Comp) (w : List ℕ+) (x : ℕ+) :
    maxPrefixLen u (w ++ [x]) = prefixStep u (maxPrefixLen u w) x := List.foldl_append
/-- The matched prefix length never exceeds `u.length`. -/
theorem maxPrefixLen_le (u : Comp) (w : List ℕ+) : maxPrefixLen u w ≤ u.length := by
  suffices ∀ p ≤ u.length, w.foldl (prefixStep u) p ≤ u.length from this 0 (Nat.zero_le _)
  induction w with
  | nil => exact fun _ hp ↦ hp
  | cons x _ ih => exact fun _ hp ↦ ih _ (prefixStep_le_length hp x)
private lemma dominatedSubword_snoc_iff (l w : List ℕ+) (a x : ℕ+) :
    Order.DominatedSubword (· ≤ ·) (l ++ [a]) (w ++ [x]) ↔
      (a ≤ x ∧ Order.DominatedSubword (· ≤ ·) l w) ∨
        Order.DominatedSubword (· ≤ ·) (l ++ [a]) w := by
  have h1 : (l ++ [a]).reverse = a :: l.reverse := by simp
  have h2 : (w ++ [x]).reverse = x :: w.reverse := by simp
  rw [← Order.dominatedSubword_reverse_iff, h1, h2, Order.dominatedSubword_cons_cons_iff,
    Order.dominatedSubword_reverse_iff, ← h1, Order.dominatedSubword_reverse_iff]
/-- Exact subword characterization of `maxPrefixLen` (`t ≤ u.length`). -/
theorem le_maxPrefixLen_iff_dominatedSubword {u : Comp} {t : ℕ} (ht : t ≤ u.length) (w : List ℕ+) :
    t ≤ maxPrefixLen u w ↔ Order.DominatedSubword (· ≤ ·) (u.blocks.take t) w := by
  induction w using List.reverseRecOn generalizing t with
  | nil => rw [maxPrefixLen_nil, Order.dominatedSubword_nil_right_iff]
           have hlen : (u.blocks.take t).length = t :=
             List.length_take_of_le (by rw [← PosComposition.length_def]; exact ht)
           exact ⟨fun h ↦ by rw [Nat.le_zero.mp h]; rfl, fun h ↦ by rw [← hlen, h]; exact le_rfl⟩
  | append_singleton w x ih => cases t with
    | zero => simp only [Nat.zero_le, List.take_zero, Order.dominatedSubword_nil_left]
    | succ k =>
      have htake : u.blocks.take (k + 1) = u.blocks.take k ++ [u.part ⟨k, ht⟩] :=
        List.take_succ_eq_append_getElem (by rw [← PosComposition.length_def]; exact ht)
      rw [maxPrefixLen_snoc, htake, dominatedSubword_snoc_iff, ← ih (Nat.le_of_lt ht), ← htake,
        ← ih ht]; set p := maxPrefixLen u w; rcases lt_trichotomy p k with hlt | rfl | hgt
      · have := prefixStep_eq_self_or_add_one u p x
        exact ⟨fun h ↦ by omega, fun h ↦ by rcases h with ⟨_, h1⟩ | h2 <;> omega⟩
      · rw [show prefixStep u p x = if u.part ⟨p, ht⟩ ≤ x then p + 1 else p from dite_eq_left ht]
        by_cases hux : u.part ⟨p, ht⟩ ≤ x
        · rw [ite_eq_left hux]; exact ⟨fun _ ↦ Or.inl ⟨hux, le_rfl⟩, fun _ ↦ le_rfl⟩
        · rw [ite_eq_right hux]
          exact ⟨fun h ↦ by omega, fun h ↦ h.elim (fun h1 ↦ absurd h1.1 hux) (fun _ ↦ by omega)⟩
      · exact ⟨fun _ ↦ Or.inr hgt, fun _ ↦ le_trans hgt (le_prefixStep u p x)⟩
/-- `maxPrefixBlocks u w` is a dominated subword of `w`. -/
theorem maxPrefixBlocks_dominatedSubword (u : Comp) (w : List ℕ+) :
    Order.DominatedSubword (· ≤ ·) (maxPrefixBlocks u w) w :=
  (le_maxPrefixLen_iff_dominatedSubword (maxPrefixLen_le u w) w).mp le_rfl
/-- Under `hu₁ : u.first = 1`, the largest index `j : Fin u.length` with `j ≤ p ∧ u.part j = 1`. -/
@[expose] def lastOneIdx (u : Comp) (hu₁ : u.first = 1) (p : ℕ) : Fin u.length :=
  (Finset.univ.filter fun j : Fin u.length ↦ j.1 ≤ p ∧ u.part j = 1).max' ⟨⟨0, u.length_pos⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le p, u.first_eq_part_zero.symm.trans hu₁⟩⟩
private lemma lastOneIdx_spec (u : Comp) (hu₁ : u.first = 1) (p : ℕ) :
    (lastOneIdx u hu₁ p).1 ≤ p ∧ u.part (lastOneIdx u hu₁ p) = 1 :=
  (Finset.mem_filter.mp (Finset.max'_mem
    (Finset.univ.filter fun j : Fin u.length ↦ j.1 ≤ p ∧ u.part j = 1)
    ⟨⟨0, u.length_pos⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Nat.zero_le p, u.first_eq_part_zero.symm.trans hu₁⟩⟩)).2
theorem lastOneIdx_val_le (u : Comp) (hu₁ : u.first = 1) (p : ℕ) :
    (lastOneIdx u hu₁ p).1 ≤ p := (lastOneIdx_spec u hu₁ p).1
theorem part_lastOneIdx (u : Comp) (hu₁ : u.first = 1) (p : ℕ) :
    u.part (lastOneIdx u hu₁ p) = 1 := (lastOneIdx_spec u hu₁ p).2
theorem le_lastOneIdx {u : Comp} (hu₁ : u.first = 1) {p : ℕ} {j : Fin u.length}
    (hjp : j.1 ≤ p) (hj1 : u.part j = 1) : j ≤ lastOneIdx u hu₁ p :=
  Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjp, hj1⟩)
theorem lastOneIdx_mono (u : Comp) (hu₁ : u.first = 1) : Monotone (lastOneIdx u hu₁) :=
  fun _ _ hp ↦ le_lastOneIdx hu₁ (le_trans (lastOneIdx_val_le u hu₁ _) hp) (part_lastOneIdx u hu₁ _)
/-- Length `|γ|` of the local suffix requirement `u = β 1 γ` at prefix length `p`. -/
@[expose] def localSuffixLen (u : Comp) (hu₁ : u.first = 1) (p : ℕ) : ℕ :=
  u.length - 1 - (lastOneIdx u hu₁ p).1
theorem localSuffixLen_def (u : Comp) (hu₁ : u.first = 1) (p : ℕ) :
    localSuffixLen u hu₁ p = u.length - 1 - (lastOneIdx u hu₁ p).1 := rfl
theorem localSuffixLen_antitone (u : Comp) (hu₁ : u.first = 1) :
    Antitone (localSuffixLen u hu₁) := fun p₁ p₂ hp ↦ by
  have hle : (lastOneIdx u hu₁ p₁).1 ≤ (lastOneIdx u hu₁ p₂).1 := lastOneIdx_mono u hu₁ hp
  dsimp only [localSuffixLen]; omega
theorem localSuffixLen_lt_length (u : Comp) (hu₁ : u.first = 1) (p : ℕ) :
    localSuffixLen u hu₁ p < u.length := by have := u.length_pos; dsimp only [localSuffixLen]; omega
theorem localSuffixLen_le_length (u : Comp) (hu₁ : u.first = 1) (p : ℕ) :
    localSuffixLen u hu₁ p ≤ u.length := (localSuffixLen_lt_length u hu₁ p).le
theorem sub_localSuffixLen_eq (u : Comp) (hu₁ : u.first = 1) (p : ℕ) :
    u.length - localSuffixLen u hu₁ p = (lastOneIdx u hu₁ p).1 + 1 := by
  have := (lastOneIdx u hu₁ p).isLt; dsimp only [localSuffixLen]; omega
/-- Initial state `(0, u.length)` before processing any parts (`prolific.tex:151`). -/
@[expose] def automatonInit (u : Comp) : ℕ × ℕ := (0, u.length)
theorem automatonInit_def (u : Comp) : automatonInit u = (0, u.length) := rfl
/-- Single-part transition of the `u`-prolificity automaton (`prolific.tex:146-149, 227-235`). -/
@[expose] def automatonStep (u : Comp) (hu₁ : u.first = 1) (st : ℕ × ℕ) (x : ℕ+) : ℕ × ℕ :=
  let p' := prefixStep u st.1 x
  let s_prev := if h : 0 < st.2 ∧ st.2 ≤ u.length then
      if u.part ⟨u.length - st.2, by omega⟩ ≤ x then st.2 - 1 else st.2 else st.2
  (p', max s_prev (localSuffixLen u hu₁ p'))
theorem automatonStep_def (u : Comp) (hu₁ : u.first = 1) (st : ℕ × ℕ) (x : ℕ+) :
    automatonStep u hu₁ st x =
      (prefixStep u st.1 x,
        max (if h : 0 < st.2 ∧ st.2 ≤ u.length then
            if u.part ⟨u.length - st.2, by omega⟩ ≤ x then st.2 - 1 else st.2 else st.2)
          (localSuffixLen u hu₁ (prefixStep u st.1 x))) := rfl
/-- State `(p, s)` reached after processing `w` from `automatonInit u`. -/
@[expose] def automatonRun (u : Comp) (hu₁ : u.first = 1) (w : List ℕ+) : ℕ × ℕ :=
  w.foldl (automatonStep u hu₁) (automatonInit u)
theorem automatonRun_def (u : Comp) (hu₁ : u.first = 1) (w : List ℕ+) :
    automatonRun u hu₁ w = w.foldl (automatonStep u hu₁) (automatonInit u) := rfl
/-- Length of the suffix requirement of `u` remaining after processing `w`. -/
@[expose] def suffixReqLen (u : Comp) (hu₁ : u.first = 1) (w : List ℕ+) : ℕ :=
  (automatonRun u hu₁ w).2
theorem suffixReqLen_def (u : Comp) (hu₁ : u.first = 1) (w : List ℕ+) :
    suffixReqLen u hu₁ w = (automatonRun u hu₁ w).2 := rfl
/-- Block list of the suffix requirement of `u` remaining after processing `w`. -/
@[expose] def suffixReqBlocks (u : Comp) (hu₁ : u.first = 1) (w : List ℕ+) : List ℕ+ :=
  u.blocks.drop (u.length - suffixReqLen u hu₁ w)
/-- Total suffix requirement for arbitrary `u` (`some` when `u.first = 1`, `none` otherwise). -/
@[expose] def suffixReqOpt (u : Comp) (w : List ℕ+) : Option (List ℕ+) :=
  if hu₁ : u.first = 1 then some (suffixReqBlocks u hu₁ w) else none
/-- **Example 3.4 / Table 1** (, `prolific.tex:165-186`). -/
theorem exTablePrefixSuffix :
    let u := mkComp [1, 2, 1, 3, 2, 2, 1]; let v := mkComp [1, 5, 5, 1, 2, 4, 4, 3, 2, 2, 1]
    (List.range 11).map (fun k ↦
      (maxPrefixBlocks u (v.blocks.take (k + 1)), suffixReqBlocks u rfl (v.blocks.take (k + 1)))) =
      [([1], [2, 1, 3, 2, 2, 1]), ([1, 2], [1, 3, 2, 2, 1]), ([1, 2, 1], [3, 2, 2, 1]),
       ([1, 2, 1], [3, 2, 2, 1]), ([1, 2, 1], [3, 2, 2, 1]), ([1, 2, 1, 3], [3, 2, 2, 1]),
       ([1, 2, 1, 3, 2], [3, 2, 2, 1]), ([1, 2, 1, 3, 2, 2], [2, 2, 1]),
       ([1, 2, 1, 3, 2, 2, 1], [2, 1]), ([1, 2, 1, 3, 2, 2, 1], [1]),
       ([1, 2, 1, 3, 2, 2, 1], [])] := by decide
end PrefixAndSuffixRequirements

/-! ### 2. Theorem 3.5 and the Prolific Automaton (`prolific.tex:190-278`) -/
section PrefixSuffixTheoremAndAutomaton
/-- The first coordinate of `automatonRun u hu₁ w` equals `maxPrefixLen u w`. -/
theorem automatonRun_fst (u : Comp) (hu₁ : u.first = 1) (w : List ℕ+) :
    (automatonRun u hu₁ w).1 = maxPrefixLen u w := by
  suffices ∀ st : ℕ × ℕ, (w.foldl (automatonStep u hu₁) st).1 = w.foldl (prefixStep u) st.1 from
    this (automatonInit u)
  induction w with
  | nil => exact fun _ ↦ rfl
  | cons x _ ih => exact fun st ↦ ih (automatonStep u hu₁ st x)
private lemma automatonStep_snd_le_length {u : Comp} (hu₁ : u.first = 1) {st : ℕ × ℕ}
    (hs : st.2 ≤ u.length) (x : ℕ+) : (automatonStep u hu₁ st x).2 ≤ u.length := by
  refine max_le ?_ (localSuffixLen_le_length u hu₁ _); split_ifs <;> omega
/-- The suffix-requirement length never exceeds `u.length`. -/
theorem suffixReqLen_le_length (u : Comp) (hu₁ : u.first = 1) (w : List ℕ+) :
    suffixReqLen u hu₁ w ≤ u.length := by
  suffices ∀ st : ℕ × ℕ, st.2 ≤ u.length → (w.foldl (automatonStep u hu₁) st).2 ≤ u.length from
    this (automatonInit u) le_rfl
  induction w with
  | nil => exact fun _ hs ↦ hs
  | cons x _ ih => exact fun _ hs ↦ ih _ (automatonStep_snd_le_length hu₁ hs x)
theorem suffixReqBlocks_eq_nil_iff {u : Comp} (hu₁ : u.first = 1) (w : List ℕ+) :
    suffixReqBlocks u hu₁ w = [] ↔ suffixReqLen u hu₁ w = 0 := by
  rw [suffixReqBlocks, List.drop_eq_nil_iff, ← PosComposition.length_def]
  have := suffixReqLen_le_length u hu₁ w; omega
/-- Each transition changes `p` to `p` or `p + 1` (`prolific.tex:234`). -/
theorem automatonStep_fst_eq_or_add_one (u : Comp) (hu₁ : u.first = 1) (st : ℕ × ℕ) (x : ℕ+) :
    (automatonStep u hu₁ st x).1 = st.1 ∨ (automatonStep u hu₁ st x).1 = st.1 + 1 :=
  prefixStep_eq_self_or_add_one u st.1 x
/-- The initial state `(0, u.length)` satisfies `localSuffixLen u hu₁ st.1 ≤ st.2`. -/
theorem localSuffixLen_le_automatonInit (u : Comp) (hu₁ : u.first = 1) :
    localSuffixLen u hu₁ (automatonInit u).1 ≤ (automatonInit u).2 :=
  localSuffixLen_le_length u hu₁ 0
/-- Every automaton transition establishes `localSuffixLen u hu₁ st'.1 ≤ st'.2`. -/
theorem localSuffixLen_le_automatonStep (u : Comp) (hu₁ : u.first = 1) (st : ℕ × ℕ) (x : ℕ+) :
    localSuffixLen u hu₁ (automatonStep u hu₁ st x).1 ≤ (automatonStep u hu₁ st x).2 :=
  le_max_right _ _
/-- Every reachable state `automatonRun u hu₁ w` satisfies `localSuffixLen u hu₁ st.1 ≤ st.2`. -/
theorem localSuffixLen_le_automatonRun (u : Comp) (hu₁ : u.first = 1) (w : List ℕ+) :
    localSuffixLen u hu₁ (automatonRun u hu₁ w).1 ≤ (automatonRun u hu₁ w).2 := by
  suffices ∀ st : ℕ × ℕ, localSuffixLen u hu₁ st.1 ≤ st.2 →
      localSuffixLen u hu₁ (w.foldl (automatonStep u hu₁) st).1 ≤
        (w.foldl (automatonStep u hu₁) st).2 from
    this (automatonInit u) (localSuffixLen_le_automatonInit u hu₁)
  induction w with
  | nil => exact fun _ h ↦ h
  | cons x _ ih => exact fun st _ ↦ ih _ (localSuffixLen_le_automatonStep u hu₁ st x)
/-- On every state with `localSuffixLen u hu₁ st.1 ≤ st.2`, `s' = s ∨ s' = s - 1`. -/
theorem automatonStep_snd_eq_or_sub_one {u : Comp} (hu₁ : u.first = 1) {st : ℕ × ℕ}
    (hinv : localSuffixLen u hu₁ st.1 ≤ st.2) (x : ℕ+) :
    (automatonStep u hu₁ st x).2 = st.2 ∨ (automatonStep u hu₁ st x).2 = st.2 - 1 := by
  have := le_trans (localSuffixLen_antitone u hu₁ (le_prefixStep u st.1 x)) hinv
  dsimp only [automatonStep]; split_ifs <;> omega
private lemma drop_sublist_of_le {α : Type*} (l : List α) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    l.drop m₂ <+ l.drop m₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [← List.drop_drop]; exact List.drop_sublist _ _
private lemma dominatedSubword_drop_of_le {u : Comp} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (z : List ℕ+)
    (hdom : Order.DominatedSubword (· ≤ ·) (u.blocks.drop (u.length - s₂)) z) :
    Order.DominatedSubword (· ≤ ·) (u.blocks.drop (u.length - s₁)) z :=
  (drop_sublist_of_le u.blocks (by omega : u.length - s₂ ≤ u.length - s₁)).dominatedSubword.trans
    hdom
private lemma dominatedSubword_drop_max_iff (u : Comp) (a b : ℕ) (z : List ℕ+) :
    Order.DominatedSubword (· ≤ ·) (u.blocks.drop (u.length - max a b)) z ↔
      Order.DominatedSubword (· ≤ ·) (u.blocks.drop (u.length - a)) z ∧
        Order.DominatedSubword (· ≤ ·) (u.blocks.drop (u.length - b)) z := by
  refine ⟨fun h ↦ ⟨dominatedSubword_drop_of_le (le_max_left a b) z h,
    dominatedSubword_drop_of_le (le_max_right a b) z h⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  rcases le_total a b with hab | hba <;> [rwa [max_eq_right hab]; rwa [max_eq_left hba]]
private lemma dominatedSubword_drop_cons_iff {u : Comp} {s : ℕ} (hs : s ≤ u.length)
    (x : ℕ+) (z : List ℕ+) :
    Order.DominatedSubword (· ≤ ·) (u.blocks.drop (u.length - s)) (x :: z) ↔
      Order.DominatedSubword (· ≤ ·)
        (u.blocks.drop (u.length - if h : 0 < s ∧ s ≤ u.length then
            if u.part ⟨u.length - s, by omega⟩ ≤ x then s - 1 else s else s)) z := by
  rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
  · simp [List.drop_of_length_le (by rw [PosComposition.length_def] : u.blocks.length ≤ u.length)]
  · rw [dite_eq_left ⟨hs_pos, hs⟩]
    have hidx : u.length - s < u.blocks.length := by rw [← PosComposition.length_def]; omega
    have hcons : u.blocks.drop (u.length - s) =
        u.part ⟨u.length - s, by omega⟩ :: u.blocks.drop (u.length - (s - 1)) := by
      have hd := List.drop_eq_getElem_cons hidx
      rwa [show u.length - s + 1 = u.length - (s - 1) by omega] at hd
    rw [hcons, Order.dominatedSubword_cons_cons_iff, ← hcons]
    by_cases hux : u.part ⟨u.length - s, by omega⟩ ≤ x
    · rw [ite_eq_left hux]; exact ⟨fun h ↦ h.elim And.right
        (dominatedSubword_drop_of_le (Nat.sub_le s 1) z), fun h ↦ Or.inl ⟨hux, h⟩⟩
    · rw [ite_eq_right hux]; exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1.1 hux) id, Or.inr⟩
private lemma foldl_automatonStep_snd_eq_zero_iff {u : Comp} (hu₁ : u.first = 1) {st : ℕ × ℕ}
    (hs : st.2 ≤ u.length) (z : List ℕ+) : (z.foldl (automatonStep u hu₁) st).2 = 0 ↔
      Order.DominatedSubword (· ≤ ·) (u.blocks.drop (u.length - st.2)) z ∧
        ∀ z₁ z₂ : List ℕ+, z₁ ≠ [] → z = z₁ ++ z₂ → Order.DominatedSubword (· ≤ ·)
          (u.blocks.drop (u.length - localSuffixLen u hu₁ (z₁.foldl (prefixStep u) st.1))) z₂ := by
  induction z generalizing st with
  | nil =>
    simp only [List.foldl_nil, Order.dominatedSubword_nil_right_iff, List.drop_eq_nil_iff,
      ← PosComposition.length_def]
    refine ⟨fun h0 ↦ ⟨by omega, fun z₁ _ hne hnil ↦ ?_⟩, fun ⟨hle, _⟩ ↦ by omega⟩
    cases z₁ <;> [exact absurd rfl hne; cases hnil]
  | cons x z' ih =>
    simp only [List.foldl_cons]; rw [ih (automatonStep_snd_le_length hu₁ hs x)]
    dsimp only [automatonStep]
    rw [dominatedSubword_drop_max_iff, ← dominatedSubword_drop_cons_iff hs x z', and_assoc]
    apply and_congr_right; intro _; constructor
    · rintro ⟨hhead, htail⟩ z₁ z₂ hne hsplit; cases z₁ with
      | nil => exact absurd rfl hne
      | cons y z₁' => rcases List.cons.inj hsplit with ⟨rfl, hsplit'⟩; cases z₁' with
        | nil => change z' = z₂ at hsplit'; subst hsplit'; exact hhead
        | cons a tl => exact htail (a :: tl) z₂ (List.cons_ne_nil a tl) hsplit'
    · exact fun hall ↦ ⟨hall [x] z' (List.cons_ne_nil x []) rfl, fun z₁' z₂ _ hsplit' ↦
        hall (x :: z₁') z₂ (List.cons_ne_nil x z₁') (congrArg (x :: ·) hsplit')⟩
/-- Exact characterization of when a suffix `z` clears the suffix requirement after `w`. -/
theorem automatonRun_append_snd_eq_zero_iff (u : Comp) (hu₁ : u.first = 1) (w z : List ℕ+) :
    (automatonRun u hu₁ (w ++ z)).2 = 0 ↔
      Order.DominatedSubword (· ≤ ·) (u.blocks.drop (u.length - suffixReqLen u hu₁ w)) z ∧
        ∀ z₁ z₂ : List ℕ+, z = z₁ ++ z₂ → Order.DominatedSubword (· ≤ ·)
          (u.blocks.drop (u.length - localSuffixLen u hu₁ (maxPrefixLen u (w ++ z₁)))) z₂ := by
  have hrun : automatonRun u hu₁ (w ++ z) = z.foldl (automatonStep u hu₁) (automatonRun u hu₁ w) :=
    List.foldl_append
  rw [hrun, foldl_automatonStep_snd_eq_zero_iff hu₁ (suffixReqLen_le_length u hu₁ w) z]
  have hfst := automatonRun_fst u hu₁ w
  have hinv : localSuffixLen u hu₁ (maxPrefixLen u w) ≤ suffixReqLen u hu₁ w :=
    hfst ▸ localSuffixLen_le_automatonRun u hu₁ w
  apply and_congr_right; intro hdom; constructor
  · intro hall z₁ z₂ hsplit; cases z₁ with
    | nil => rw [List.nil_append] at hsplit; subst hsplit; rw [List.append_nil]
             exact dominatedSubword_drop_of_le hinv z hdom
    | cons a tl => rw [maxPrefixLen_append, ← hfst]; exact hall _ z₂ (List.cons_ne_nil a tl) hsplit
  · intro hall z₁ z₂ _ hsplit; rw [hfst, ← maxPrefixLen_append]; exact hall z₁ z₂ hsplit
private lemma length_take_blocks {u : Comp} {n : ℕ} (hn : n ≤ u.length) :
    (u.blocks.take n).length = n :=
  List.length_take_of_le (by rw [← PosComposition.length_def]; exact hn)
private lemma length_drop_blocks (u : Comp) (n : ℕ) :
    (u.blocks.drop n).length = u.length - n := by rw [List.length_drop, PosComposition.length_def]
private lemma dominatedSubword_iff_fin {l₁ l₂ : List ℕ+} {m n : ℕ}
    (hm : l₁.length = m) (hn : l₂.length = n) :
    Order.DominatedSubword (· ≤ ·) l₁ l₂ ↔ ∃ f : Fin m → Fin n, StrictMono f ∧
      ∀ i : Fin m, l₁[i.1]'(hm ▸ i.isLt) ≤ l₂[(f i).1]'(hn ▸ (f i).isLt) := by
  subst hm; subst hn; simp only [Order.dominatedSubword_iff_exists_strictMono, List.get_eq_getElem]
private def spliceFun {m n : ℕ} (i₀ : Fin m) (g₀ : Fin n)
    (fL : Fin i₀.1 → Fin g₀.1) (fR : ∀ i : Fin m, i₀.1 < i.1 → Fin n) (i : Fin m) : Fin n :=
  if h1 : i.1 < i₀.1 then ⟨(fL ⟨i.1, h1⟩).1, lt_trans (fL ⟨i.1, h1⟩).isLt g₀.isLt⟩
  else if _ : i.1 = i₀.1 then g₀ else fR i (by omega)
private lemma strictMono_spliceFun {m n : ℕ} {i₀ : Fin m} {g₀ : Fin n}
    {fL : Fin i₀.1 → Fin g₀.1} {fR : ∀ i : Fin m, i₀.1 < i.1 → Fin n} (hfL : StrictMono fL)
    (hgR : ∀ i (hi : i₀.1 < i.1), g₀ < fR i hi)
    (hfR : ∀ a b ha hb, a < b → fR a ha < fR b hb) : StrictMono (spliceFun i₀ g₀ fL fR) :=
  fun a b hab ↦ by
    have hab' : a.1 < b.1 := hab; dsimp only [spliceFun]; by_cases ha1 : a.1 < i₀.1
    · rw [dite_eq_left ha1]; have ha_lt : (fL ⟨a.1, ha1⟩).1 < g₀.1 := (fL ⟨a.1, ha1⟩).isLt
      by_cases hb1 : b.1 < i₀.1
      · rw [dite_eq_left hb1]; exact Fin.mk_lt_mk.mpr (hfL (Fin.mk_lt_mk.mpr hab'))
      · rw [dite_eq_right hb1]; by_cases hb2 : b.1 = i₀.1
        · rw [dite_eq_left hb2]; exact ha_lt
        · rw [dite_eq_right hb2]; exact lt_trans ha_lt (hgR b (by omega))
    · rw [dite_eq_right ha1, dite_eq_right (by omega : ¬ b.1 < i₀.1)]; by_cases ha2 : a.1 = i₀.1
      · rw [dite_eq_left ha2, dite_eq_right (by omega)]; exact hgR b (by omega)
      · rw [dite_eq_right ha2, dite_eq_right (by omega)]; exact hfR a b (by omega) (by omega) hab
private lemma part_insertOne_eval (v : Comp) (gap k : Fin (v.length + 1)) :
    (v.applyInsertion (.insertOne gap)).part
      (k.cast (PosComposition.length_applyInsertion_insertOne v gap).symm) =
      if hk1 : k.1 < gap.1 then v.part ⟨k.1, lt_of_lt_of_le hk1 (Nat.lt_succ_iff.mp gap.isLt)⟩
      else if _ : k.1 = gap.1 then 1 else v.part ⟨k.1 - 1, by have := k.isLt; omega⟩ := by
  have hk_ins : k.1 < (v.blocks.insertIdx gap.1 1).length := by
    rw [List.length_insertIdx_of_le_length (Nat.lt_succ_iff.mp gap.isLt)]; exact k.isLt
  change (v.blocks.insertIdx gap.1 1)[k.1]'hk_ins = _
  rcases lt_trichotomy k.1 gap.1 with hlt | heq | hgt
  · rw [dite_eq_left hlt, List.getElem_insertIdx_of_lt hlt]; rfl
  · rw [dite_eq_right (by omega), dite_eq_left heq]
    have hk_eq : k = gap := Fin.ext heq; subst hk_eq; exact List.getElem_insertIdx_self _
  · rw [dite_eq_right (by omega), dite_eq_right (by omega), List.getElem_insertIdx_of_gt hgt]; rfl
private lemma occ_lt_insertOne_iff_split (u v : Comp) (gap : Fin (v.length + 1)) :
    occ u v < occ u (v.applyInsertion (.insertOne gap)) ↔ ∃ i₀ : Fin u.length, u.part i₀ = 1 ∧
      Order.DominatedSubword (· ≤ ·) (u.blocks.take i₀.1) (v.blocks.take gap.1) ∧
      Order.DominatedSubword (· ≤ ·) (u.blocks.drop (i₀.1 + 1)) (v.blocks.drop gap.1) := by
  rw [PosComposition.occ_lt_applyInsertion_insertOne_iff]
  have hgap_le : gap.1 ≤ v.length := Nat.lt_succ_iff.mp gap.isLt; constructor
  · rintro ⟨e, i₀, hi₀, hpart⟩; have hui₀ : u.part i₀ = 1 := by
      have h := hpart i₀; rw [hi₀, part_insertOne_eval, dite_eq_right (lt_irrefl _),
        dite_eq_left rfl] at h; exact le_antisymm h (u.part i₀).pos
    refine ⟨i₀, hui₀, ?_, ?_⟩
    · rw [dominatedSubword_iff_fin (length_take_blocks i₀.isLt.le) (length_take_blocks hgap_le)]
      refine ⟨fun k ↦ ⟨(e ⟨k.1, lt_trans k.isLt i₀.isLt⟩).1, hi₀ ▸ e.strictMono k.isLt⟩,
        fun a b hab ↦ e.strictMono (Fin.mk_lt_mk.mpr hab), fun k ↦ ?_⟩
      let ik : Fin u.length := ⟨k.1, lt_trans k.isLt i₀.isLt⟩; have hp := hpart ik
      rw [part_insertOne_eval v gap (e ik), dite_eq_left (hi₀ ▸ e.strictMono k.isLt)] at hp
      simpa [List.getElem_take, PosComposition.part_def, ik] using hp
    · rw [dominatedSubword_iff_fin (length_drop_blocks u (i₀.1 + 1)) (length_drop_blocks v gap.1)]
      let j (k : Fin (u.length - (i₀.1 + 1))) : Fin u.length :=
        ⟨i₀.1 + 1 + k.1, by have := k.isLt; omega⟩
      have hj_gt (k) : gap.1 < (e (j k)).1 :=
        hi₀ ▸ e.strictMono (Fin.mk_lt_mk.mpr (show i₀.1 < i₀.1 + 1 + k.1 by omega))
      let fR (k) : Fin (v.length - gap.1) :=
        ⟨(e (j k)).1 - (gap.1 + 1), by have := hj_gt k; have := (e (j k)).isLt; omega⟩
      refine ⟨fR, fun a b hab ↦ ?_, fun k ↦ ?_⟩
      · have : (e (j a)).1 < (e (j b)).1 := e.strictMono
          (show j a < j b from Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hab _))
        have := hj_gt a; simp only [fR, Fin.lt_def]; omega
      · have := hj_gt k; have hp := hpart (j k)
        rw [part_insertOne_eval v gap (e (j k)), dite_eq_right (by omega),
          dite_eq_right (by omega)] at hp
        have hidx : gap.1 + ((e (j k)).1 - (gap.1 + 1)) = (e (j k)).1 - 1 := by omega
        simpa [List.getElem_drop, PosComposition.part_def, fR, hidx, j] using hp
  · rintro ⟨i₀, hui₀, hdomL, hdomR⟩
    obtain ⟨fL, hfL_mono, hfL_rel⟩ := (dominatedSubword_iff_fin
      (length_take_blocks i₀.isLt.le) (length_take_blocks hgap_le)).mp hdomL
    obtain ⟨fR, hfR_mono, hfR_rel⟩ := (dominatedSubword_iff_fin
      (length_drop_blocks u (i₀.1 + 1)) (length_drop_blocks v gap.1)).mp hdomR
    let fR' : ∀ i : Fin u.length, i₀.1 < i.1 → Fin (v.length + 1) := fun i _ ↦
      have hi_lt := i.isLt; let idx : Fin (u.length - (i₀.1 + 1)) := ⟨i.1 - (i₀.1 + 1), by omega⟩
      ⟨gap.1 + 1 + (fR idx).1, by have := (fR idx).isLt; omega⟩
    let emb := OrderEmbedding.ofStrictMono (spliceFun i₀ gap fL fR')
      (strictMono_spliceFun hfL_mono
        (fun _ _ ↦ Fin.mk_lt_mk.mpr
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)))
        (fun a b _ _ hab ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_left
          (hfR_mono (Fin.mk_lt_mk.mpr (by have : a.1 < b.1 := hab; omega))) _)))
    refine ⟨emb, i₀, ?_, fun i ↦ ?_⟩
    · dsimp only [emb, OrderEmbedding.coe_ofStrictMono, spliceFun]
      rw [dite_eq_right (lt_irrefl _), dite_eq_left rfl]
    · by_cases hi1 : i.1 < i₀.1
      · have hemb : emb i = ⟨(fL ⟨i.1, hi1⟩).1, lt_trans (fL ⟨i.1, hi1⟩).isLt gap.isLt⟩ :=
          dite_eq_left hi1
        rw [hemb, part_insertOne_eval, dite_eq_left (fL ⟨i.1, hi1⟩).isLt]
        simpa [List.getElem_take, PosComposition.part_def] using hfL_rel ⟨i.1, hi1⟩
      · by_cases hi2 : i.1 = i₀.1
        · have hemb : emb i = gap := (dite_eq_right hi1).trans (dite_eq_left hi2)
          rw [hemb, part_insertOne_eval, dite_eq_right (lt_irrefl _), dite_eq_left rfl,
            Fin.ext hi2, hui₀]
        · have hemb : emb i = fR' i (by omega) := (dite_eq_right hi1).trans (dite_eq_right hi2)
          rw [hemb, part_insertOne_eval, dite_eq_right (by dsimp [fR']; omega),
            dite_eq_right (by dsimp [fR']; omega)]
          have hi_lt := i.isLt
          let idx : Fin (u.length - (i₀.1 + 1)) := ⟨i.1 - (i₀.1 + 1), by omega⟩
          have hr := hfR_rel idx; simp only [List.getElem_drop] at hr
          have h1 : i₀.1 + 1 + idx.1 = i.1 := by dsimp [idx]; omega
          have h2 : gap.1 + 1 + (fR idx).1 - 1 = gap.1 + (fR idx).1 := by omega
          simpa [PosComposition.part_def, fR', idx, h1, h2] using hr
private lemma occ_lt_insertOne_iff_localSuffix {u : Comp} (hu₁ : u.first = 1) (v : Comp)
    (gap : Fin (v.length + 1)) :
    occ u v < occ u (v.applyInsertion (.insertOne gap)) ↔ Order.DominatedSubword (· ≤ ·)
      (u.blocks.drop (u.length - localSuffixLen u hu₁ (maxPrefixLen u (v.blocks.take gap.1))))
      (v.blocks.drop gap.1) := by
  rw [occ_lt_insertOne_iff_split, sub_localSuffixLen_eq]; set p := maxPrefixLen u (v.blocks.take _)
  refine ⟨fun ⟨i₀, hui₀, hdomL, hdomR⟩ ↦ ?_, fun hdomR ↦ ?_⟩
  · have hi₀_le := (le_maxPrefixLen_iff_dominatedSubword i₀.isLt.le _).mpr hdomL
    exact (drop_sublist_of_le u.blocks
      (Nat.succ_le_succ (le_lastOneIdx hu₁ hi₀_le hui₀))).dominatedSubword.trans hdomR
  · let j := lastOneIdx u hu₁ p; exact ⟨j, part_lastOneIdx u hu₁ p,
      (le_maxPrefixLen_iff_dominatedSubword j.isLt.le _).mp (lastOneIdx_val_le u hu₁ p), hdomR⟩
/-- Under `hu₁ : u.first = 1`, `suffixReqLen = 0` iff `compLe u v` and all `1`-insertions hit. -/
theorem suffixReqLen_eq_zero_iff {u : Comp} (hu₁ : u.first = 1) (v : Comp) :
    suffixReqLen u hu₁ v.blocks = 0 ↔ compLe u v ∧
      ∀ gap : Fin (v.length + 1), occ u v < occ u (v.applyInsertion (.insertOne gap)) := by
  have hrun := automatonRun_append_snd_eq_zero_iff u hu₁ [] v.blocks
  simp only [List.nil_append] at hrun; have hinit : suffixReqLen u hu₁ [] = u.length := rfl
  rw [suffixReqLen, hrun, hinit, Nat.sub_self, List.drop_zero,
    ← PosComposition.le_iff, ← compLe_def]
  apply and_congr_right; intro _; constructor
  · exact fun hall gap ↦ (occ_lt_insertOne_iff_localSuffix hu₁ v gap).mpr
      (hall (v.blocks.take gap.1) (v.blocks.drop gap.1) (List.take_append_drop _ _).symm)
  · intro hall z₁ z₂ hsplit
    have hlen_le : z₁.length ≤ v.length := by
      rw [PosComposition.length_def, hsplit, List.length_append]; omega
    let gap : Fin (v.length + 1) := ⟨z₁.length, Nat.lt_succ_of_le hlen_le⟩
    simpa [gap, hsplit] using (occ_lt_insertOne_iff_localSuffix hu₁ v gap).mp (hall gap)
private lemma isCovered_of_compLe_and_insertOne {u v : Comp} (hu₁ : u.first = 1) (hle : compLe u v)
    (hins : ∀ gap : Fin (v.length + 1), occ u v < occ u (v.applyInsertion (.insertOne gap))) :
    IsCovered u v := fun x_idx ↦ by
  let α := v.blocks.take x_idx.1; let gap : Fin (v.length + 1) := ⟨x_idx.1 + 1, by omega⟩
  let p₀ := maxPrefixLen u α; let p₁ := maxPrefixLen u (v.blocks.take gap.1)
  have hp₁_step : p₁ = prefixStep u p₀ (v.part x_idx) := by
    dsimp only [p₁, p₀, gap, α]
    rw [List.take_succ_eq_append_getElem x_idx.isLt, maxPrefixLen_snoc]; rfl
  rcases prefixStep_eq_self_or_add_one u p₀ (v.part x_idx) with hsame | hlonger
  · let i₀ := lastOneIdx u hu₁ p₁
    have hdomL : Order.DominatedSubword (· ≤ ·) (u.blocks.take i₀.1) α :=
      (le_maxPrefixLen_iff_dominatedSubword i₀.isLt.le α).mp
        ((lastOneIdx_val_le u hu₁ p₁).trans_eq (hp₁_step.trans hsame))
    have hdomR : Order.DominatedSubword (· ≤ ·) (u.blocks.drop (i₀.1 + 1))
        (v.blocks.drop (x_idx.1 + 1)) := by
      have h := (occ_lt_insertOne_iff_localSuffix hu₁ v gap).mp (hins gap)
      rwa [sub_localSuffixLen_eq] at h
    obtain ⟨fL, hfL_mono, hfL_rel⟩ := (dominatedSubword_iff_fin
      (length_take_blocks i₀.isLt.le) (length_take_blocks x_idx.isLt.le)).mp hdomL
    obtain ⟨fR, hfR_mono, hfR_rel⟩ := (dominatedSubword_iff_fin
      (length_drop_blocks u (i₀.1 + 1)) (length_drop_blocks v (x_idx.1 + 1))).mp hdomR
    let fR' : ∀ i : Fin u.length, i₀.1 < i.1 → Fin v.length := fun i _ ↦
      have hi_lt := i.isLt; let idx : Fin (u.length - (i₀.1 + 1)) := ⟨i.1 - (i₀.1 + 1), by omega⟩
      ⟨x_idx.1 + 1 + (fR idx).1, by have := (fR idx).isLt; omega⟩
    let emb := OrderEmbedding.ofStrictMono (spliceFun i₀ x_idx fL fR')
      (strictMono_spliceFun hfL_mono
        (fun _ _ ↦ Fin.mk_lt_mk.mpr
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)))
        (fun a b _ _ hab ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_left
          (hfR_mono (Fin.mk_lt_mk.mpr (by have : a.1 < b.1 := hab; omega))) _)))
    refine ⟨Finset.univ.map emb.toEmbedding, mem_supp_iff_orderEmbedding.mpr ⟨emb, rfl, ?_⟩,
      Finset.mem_map.mpr ⟨i₀, Finset.mem_univ i₀, ?_⟩⟩
    · intro i; dsimp only [emb, OrderEmbedding.coe_ofStrictMono, spliceFun]
      by_cases hi1 : i.1 < i₀.1
      · rw [dite_eq_left hi1]
        simpa [α, List.getElem_take, PosComposition.part_def] using hfL_rel ⟨i.1, hi1⟩
      · rw [dite_eq_right hi1]; by_cases hi2 : i.1 = i₀.1
        · rw [dite_eq_left hi2, Fin.ext hi2, part_lastOneIdx u hu₁ p₁]; exact (v.part x_idx).pos
        · rw [dite_eq_right hi2]; have hi_lt := i.isLt
          let idx : Fin (u.length - (i₀.1 + 1)) := ⟨i.1 - (i₀.1 + 1), by omega⟩
          have hr := hfR_rel idx; simp only [List.getElem_drop] at hr
          have h1 : i₀.1 + 1 + idx.1 = i.1 := by dsimp [idx]; omega
          simpa [PosComposition.part_def, fR', idx, h1] using hr
    · dsimp only [RelEmbedding.coe_toEmbedding, emb, OrderEmbedding.coe_ofStrictMono, spliceFun]
      rw [dite_eq_right (lt_irrefl _), dite_eq_left rfl]
  · have hp₀_lt : p₀ < u.length := by
      by_contra hge; have : prefixStep u p₀ (v.part x_idx) = p₀ := dite_eq_right hge; omega
    let k : Fin u.length := ⟨p₀, hp₀_lt⟩; have hpart_k : u.part k ≤ v.part x_idx := by
      by_contra hnle; have : prefixStep u p₀ (v.part x_idx) = p₀ := by
        dsimp only [prefixStep]; rw [dite_eq_left hp₀_lt, ite_eq_right hnle]
      omega
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (greedyMatch_isSome_iff_le.mpr hle)
    have hg_mono := greedyMatch_strictMono hg; have hg_part := greedyMatch_part_le hg
    have hx_le_gk : x_idx.1 ≤ (g k).1 := by
      by_contra! hlt
      have hdom_succ : Order.DominatedSubword (· ≤ ·) (u.blocks.take (p₀ + 1)) α := by
        rw [dominatedSubword_iff_fin (length_take_blocks hp₀_lt) (length_take_blocks x_idx.isLt.le)]
        exact ⟨fun j ↦ ⟨(g ⟨j.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp j.isLt) hp₀_lt⟩).1,
          lt_of_le_of_lt (hg_mono.monotone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp j.isLt))) hlt⟩,
          fun _ _ hab ↦ hg_mono (Fin.mk_lt_mk.mpr hab), fun j ↦ by
            simpa [α, List.getElem_take, PosComposition.part_def] using
              hg_part ⟨j.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp j.isLt) hp₀_lt⟩⟩
      have := (le_maxPrefixLen_iff_dominatedSubword hp₀_lt α).mpr hdom_succ; omega
    obtain ⟨fL, hfL_mono, hfL_rel⟩ := (dominatedSubword_iff_fin
      (length_take_blocks hp₀_lt.le) (length_take_blocks x_idx.isLt.le)).mp
        (maxPrefixBlocks_dominatedSubword u α)
    let emb := OrderEmbedding.ofStrictMono (spliceFun k x_idx fL fun i _ ↦ g i)
      (strictMono_spliceFun hfL_mono
        (fun i hi ↦ lt_of_le_of_lt hx_le_gk (hg_mono (Fin.mk_lt_mk.mpr hi)))
        (fun _ _ _ _ hab ↦ hg_mono hab))
    have hemb_part : ∀ i : Fin u.length, u.part i ≤ v.part (emb i) := fun i ↦ by
      dsimp only [emb, OrderEmbedding.coe_ofStrictMono, spliceFun]; by_cases hi1 : i.1 < k.1
      · rw [dite_eq_left hi1]
        simpa [α, List.getElem_take, PosComposition.part_def] using hfL_rel ⟨i.1, hi1⟩
      · rw [dite_eq_right hi1]; by_cases hi2 : i.1 = k.1 <;>
          [(rw [dite_eq_left hi2, Fin.ext hi2]; exact hpart_k);
           (rw [dite_eq_right hi2]; exact hg_part i)]
    have hgk_eq : g k = x_idx := by
      have hmin := greedyMatch_minimal hg emb hemb_part k; have hemb_k : emb k = x_idx := by
        dsimp only [emb, OrderEmbedding.coe_ofStrictMono, spliceFun]
        rw [dite_eq_right (lt_irrefl _), dite_eq_left rfl]
      exact le_antisymm (hemb_k ▸ hmin) hx_le_gk
    let gEmb := greedyOrderEmbedding hg
    exact ⟨Finset.univ.map gEmb.toEmbedding, mem_supp_iff_orderEmbedding.mpr ⟨gEmb, rfl, hg_part⟩,
      Finset.mem_map.mpr ⟨k, Finset.mem_univ k, hgk_eq⟩⟩
/-- **Theorem 3.5** (, `prolific.tex:190-225`, `u.first = 1`). -/
theorem isProlific_iff_suffixReqBlocks_nil {u : Comp} (hu₁ : u.first = 1) (v : Comp) :
    IsProlific u v ↔ suffixReqBlocks u hu₁ v.blocks = [] := by
  rw [suffixReqBlocks_eq_nil_iff, suffixReqLen_eq_zero_iff]
  refine ⟨fun hv ↦ ⟨compLe_of_isProlific hv,
    fun gap ↦ isProlific_iff_forall_oneInsertion.mp hv (.insertOne gap)⟩, fun ⟨hle, hins⟩ ↦ ?_⟩
  have hcov := isCovered_of_compLe_and_insertOne hu₁ hle hins
  rw [isProlific_iff_forall_oneInsertion]; intro ins; cases ins with
  | incPart r =>
    obtain ⟨X, hX, hrX⟩ := hcov r; obtain ⟨e, rfl, he⟩ := mem_supp_iff_orderEmbedding.mp hX
    rcases Finset.mem_map.mp hrX with ⟨i₀, _, hi₀⟩; have hi₀' : e i₀ = r := hi₀
    rw [PosComposition.occ_lt_applyInsertion_incPart_iff]; refine ⟨e, i₀, hi₀', ?_, fun i _ ↦ he i⟩
    have h1 : (u.part i₀ : ℕ) ≤ v.part (e i₀) := he i₀; rw [hi₀'] at h1
    exact le_trans h1 (Nat.le_succ _)
  | insertOne gap => exact hins gap
/-- **Theorem 3.5** (, unconditional 1-to-1 binder form). -/
theorem isProlific_iff_suffixReqOpt_empty (u v : Comp) :
    IsProlific u v ↔ suffixReqOpt u v.blocks = some [] := by
  dsimp only [suffixReqOpt]; by_cases hu₁ : u.first = 1
  · rw [dite_eq_left hu₁, Option.some.injEq]; exact isProlific_iff_suffixReqBlocks_nil hu₁ v
  · rw [dite_eq_right hu₁]
    exact ⟨fun hv ↦ absurd (first_eq_one_of_isProlific hv) hu₁, fun h ↦ by cases h⟩
/-- Boolean acceptance predicate of the `u`-prolificity automaton (`prolific.tex:227-235`). -/
@[expose] def automatonAccepts (u : Comp) (hu₁ : u.first = 1) (v : Comp) : Bool :=
  decide ((automatonRun u hu₁ v.blocks).2 = 0)
theorem automatonAccepts_def (u : Comp) (hu₁ : u.first = 1) (v : Comp) :
    automatonAccepts u hu₁ v = decide ((automatonRun u hu₁ v.blocks).2 = 0) := rfl
/-- The `u`-prolificity automaton accepts `v` if and only if `v` is `u`-prolific. -/
theorem automatonAccepts_iff_isProlific {u : Comp} (hu₁ : u.first = 1) (v : Comp) :
    automatonAccepts u hu₁ v = true ↔ IsProlific u v := by
  rw [automatonAccepts, decide_eq_true_eq, ← suffixReqLen, ← suffixReqBlocks_eq_nil_iff,
    ← isProlific_iff_suffixReqBlocks_nil]
private lemma automatonStep_congr_of_le_iff {u : Comp} (hu₁ : u.first = 1) (st : ℕ × ℕ)
    {x y : ℕ+} (hiff : ∀ a ∈ u.blocks, a ≤ x ↔ a ≤ y) :
    automatonStep u hu₁ st x = automatonStep u hu₁ st y := by
  have hp : prefixStep u st.1 x = prefixStep u st.1 y := by
    dsimp only [prefixStep]; by_cases hlt : st.1 < u.length
    · rw [dite_eq_left hlt, dite_eq_left hlt]; have h := hiff _ (u.part_mem_blocks ⟨st.1, hlt⟩)
      by_cases hc : u.part ⟨st.1, hlt⟩ ≤ x <;>
        [rw [ite_eq_left hc, ite_eq_left (h.mp hc)];
         rw [ite_eq_right hc, ite_eq_right (mt h.mpr hc)]]
    · rw [dite_eq_right hlt, dite_eq_right hlt]
  dsimp only [automatonStep]; rw [hp]; by_cases hs : 0 < st.2 ∧ st.2 ≤ u.length
  · rw [dite_eq_left hs, dite_eq_left hs]; let idx : Fin u.length := ⟨u.length - st.2, by omega⟩
    have h := hiff _ (u.part_mem_blocks idx); by_cases hc : u.part idx ≤ x <;>
      [rw [ite_eq_left hc, ite_eq_left (h.mp hc)]; rw [ite_eq_right hc, ite_eq_right (mt h.mpr hc)]]
  · rw [dite_eq_right hs, dite_eq_right hs]
private lemma automatonStep_1441_eq (st : ℕ × ℕ) (x : ℕ+) :
    automatonStep (mkComp [1, 4, 4, 1]) rfl st x =
      automatonStep (mkComp [1, 4, 4, 1]) rfl st (if x ≤ 3 then 1 else 4) := by
  refine automatonStep_congr_of_le_iff rfl st fun a ha ↦ ?_
  simp only [blocks_mkComp, List.mem_cons, List.not_mem_nil, or_false] at ha
  have ha' : a = 1 ∨ a = 4 := by rcases ha with rfl | rfl | rfl | rfl <;> tauto
  rcases ha' with rfl | rfl
  · exact ⟨fun _ ↦ PNat.pos _, fun _ ↦ x.pos⟩
  · by_cases hx : x ≤ 3
    · rw [ite_eq_left hx]
      exact ⟨fun h ↦ absurd (le_trans h hx) (by decide), fun h ↦ absurd h (by decide)⟩
    · rw [ite_eq_right hx]
      exact ⟨fun _ ↦ le_rfl, fun _ ↦ show 4 ≤ (x : ℕ) by change ¬ (x : ℕ) ≤ 3 at hx; omega⟩
/-- **Example 3.6** (`prolific.tex:237-278`): exact interval transitions for `u = 1441`. -/
theorem exAutomaton1441 :
    let u := mkComp [1, 4, 4, 1]; let step := automatonStep u rfl
    (∀ x : ℕ+, step (automatonInit u) x = (1, 3) ∧ step (0, 3) x = (1, 3)) ∧
    (∀ x : ℕ+, x ≤ 3 → step (1, 3) x = (1, 3)) ∧ (∀ x : ℕ+, 4 ≤ x → step (1, 3) x = (2, 3)) ∧
    (∀ x : ℕ+, x ≤ 3 → step (2, 3) x = (2, 3)) ∧ (∀ x : ℕ+, 4 ≤ x → step (2, 3) x = (3, 2)) ∧
    (∀ x : ℕ+, x ≤ 3 → step (3, 2) x = (4, 2)) ∧ (∀ x : ℕ+, 4 ≤ x → step (3, 2) x = (4, 1)) ∧
    (∀ x : ℕ+, x ≤ 3 → step (4, 2) x = (4, 2)) ∧ (∀ x : ℕ+, 4 ≤ x → step (4, 2) x = (4, 1)) ∧
    (∀ x : ℕ+, step (4, 1) x = (4, 0)) ∧ (∀ x : ℕ+, step (4, 0) x = (4, 0)) := by
  dsimp only
  have hle (st) (x : ℕ+) (hx : x ≤ 3) : automatonStep (mkComp [1, 4, 4, 1]) rfl st x =
      automatonStep (mkComp [1, 4, 4, 1]) rfl st 1 := by
    rw [automatonStep_1441_eq st x, ite_eq_left hx]
  have hge (st) (x : ℕ+) (hx : 4 ≤ x) : automatonStep (mkComp [1, 4, 4, 1]) rfl st x =
      automatonStep (mkComp [1, 4, 4, 1]) rfl st 4 := by
    rw [automatonStep_1441_eq st x, ite_eq_right fun h ↦ absurd (le_trans hx h) (by decide)]
  refine ⟨?_, fun x hx ↦ by rw [hle _ x hx]; decide, fun x hx ↦ by rw [hge _ x hx]; decide,
    fun x hx ↦ by rw [hle _ x hx]; decide, fun x hx ↦ by rw [hge _ x hx]; decide,
    fun x hx ↦ by rw [hle _ x hx]; decide, fun x hx ↦ by rw [hge _ x hx]; decide,
    fun x hx ↦ by rw [hle _ x hx]; decide, fun x hx ↦ by rw [hge _ x hx]; decide, ?_, ?_⟩ <;>
    intro x <;> [rw [automatonStep_1441_eq _ x, automatonStep_1441_eq (0, 3) x];
      rw [automatonStep_1441_eq _ x]; rw [automatonStep_1441_eq _ x]] <;>
    (by_cases hx : x ≤ 3 <;> [rw [ite_eq_left hx]; rw [ite_eq_right hx]] <;> decide)
end PrefixSuffixTheoremAndAutomaton

/-! ### 3. Critical Intervals and `u`-Standardisation (`prolific.tex:281-401`) -/
section CriticalIntervalsAndStandardisation
/-- Closed `[lo, hi]` or unbounded `[lo, ∞)` interval in `ℕ+` (`prolific.tex:281-301`). -/
inductive CriticalInterval : Type
  /-- Finite closed interval `[lo, hi]` of `x : ℕ+` with `lo ≤ x ≤ hi`. -/
  | closed (lo hi : ℕ+) : CriticalInterval
  /-- Unbounded interval `[lo, ∞)` of `x : ℕ+` with `lo ≤ x`. -/
  | unbounded (lo : ℕ+) : CriticalInterval
  deriving DecidableEq
/-- Construct `[a, b - 1]` in `ℕ+` from `a < b` (Definition 3.7, `prolific.tex:282`). -/
@[expose] def CriticalInterval.halfOpen (a b : ℕ+) (hab : a < b) : CriticalInterval :=
  .closed a (Nat.toPNat ((b : ℕ) - 1) (Nat.sub_pos_of_lt (lt_of_le_of_lt a.pos hab)))
private lemma halfOpen_congr {a₁ b₁ a₂ b₂ : ℕ+} {h₁ : a₁ < b₁} {h₂ : a₂ < b₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    CriticalInterval.halfOpen a₁ b₁ h₁ = CriticalInterval.halfOpen a₂ b₂ h₂ := by subst ha hb; rfl
/-- Membership predicate on `CriticalInterval`. -/
@[expose] def CriticalInterval.Mem (I : CriticalInterval) (x : ℕ+) : Prop :=
  match I with | .closed lo hi => lo ≤ x ∧ x ≤ hi | .unbounded lo => lo ≤ x
/-- Membership `x ∈ I` for `x : ℕ+` and `I : CriticalInterval`. -/
instance instMembershipCriticalInterval : Membership ℕ+ CriticalInterval := ⟨CriticalInterval.Mem⟩
@[simp, grind =] theorem mem_closed_iff {lo hi x : ℕ+} :
    x ∈ CriticalInterval.closed lo hi ↔ lo ≤ x ∧ x ≤ hi := Iff.rfl
@[simp, grind =] theorem mem_unbounded_iff {lo x : ℕ+} :
    x ∈ CriticalInterval.unbounded lo ↔ lo ≤ x := Iff.rfl
theorem mem_halfOpen_iff {a b : ℕ+} (hab : a < b) {x : ℕ+} :
    x ∈ CriticalInterval.halfOpen a b hab ↔ a ≤ x ∧ x < b := by
  change (a : ℕ) ≤ x ∧ (x : ℕ) ≤ (b : ℕ) - 1 ↔ (a : ℕ) ≤ x ∧ (x : ℕ) < b
  have : (a : ℕ) < b := hab; omega
/-- **Definition 3.7** (`prolific.tex:281-292`): critical intervals of `u`. -/
def IsCriticalInterval (u : Comp) (I : CriticalInterval) : Prop :=
  (∃ (b : ℕ+) (hab : (1 : ℕ+) < b),
    I = CriticalInterval.halfOpen 1 b hab ∧ b ∈ u.blocks ∧ ∀ c ∈ u.blocks, (1 : ℕ+) < c → b ≤ c) ∨
  (∃ (a b : ℕ+) (hab : a < b),
    I = CriticalInterval.halfOpen a b hab ∧ a ∈ u.blocks ∧ b ∈ u.blocks ∧
      ∀ c ∈ u.blocks, a < c → b ≤ c) ∨
  (∃ a : ℕ+, I = CriticalInterval.unbounded a ∧ a ∈ u.blocks ∧ ∀ c ∈ u.blocks, c ≤ a)
/-- The finite set of left endpoints `{1} ∪ u.blocks.toFinset` of critical intervals of `u`. -/
@[expose] def criticalEndpoints (u : Comp) : Finset ℕ+ := insert 1 u.blocks.toFinset
theorem criticalEndpoints_def (u : Comp) :
    criticalEndpoints u = insert 1 u.blocks.toFinset := rfl
theorem one_mem_criticalEndpoints (u : Comp) : (1 : ℕ+) ∈ criticalEndpoints u :=
  Finset.mem_insert_self 1 _
theorem part_mem_criticalEndpoints (u : Comp) (i : Fin u.length) :
    u.part i ∈ criticalEndpoints u :=
  Finset.mem_insert_of_mem (List.mem_toFinset.mpr (u.part_mem_blocks i))
private lemma card_criticalEndpoints_pos (u : Comp) : 0 < (criticalEndpoints u).card :=
  Finset.card_pos.mpr ⟨1, one_mem_criticalEndpoints u⟩
private lemma mem_blocks_of_mem_criticalEndpoints_of_gt {u : Comp} {c : ℕ+}
    (hc : c ∈ criticalEndpoints u) (hgt : (1 : ℕ+) < c) : c ∈ u.blocks :=
  (Finset.mem_insert.mp hc).elim (fun hc1 ↦ absurd (hc1 ▸ hgt) (lt_irrefl _)) List.mem_toFinset.mp
/-- Sorted deduplicated list insertion helper for critical interval endpoints. -/
@[expose] def criticalIns (x : ℕ+) : List ℕ+ → List ℕ+
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: criticalIns x ys
/-- Builds the ordered list of critical intervals from sorted deduplicated endpoints. -/
@[expose] def criticalIvals : List ℕ+ → List CriticalInterval
  | [] => []
  | [a] => [.unbounded a]
  | a :: b :: rest =>
    (if h : a < b then [CriticalInterval.halfOpen a b h] else []) ++ criticalIvals (b :: rest)
/-- Ordered list of critical intervals of `u` from smallest to largest. -/
@[expose] def criticalIntervals (u : Comp) : List CriticalInterval :=
  criticalIvals ((1 :: u.blocks).foldr criticalIns [])
private lemma mem_ins (x z : ℕ+) (l : List ℕ+) :
    z ∈ criticalIns x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [criticalIns]
  | cons y ys ih =>
    dsimp only [criticalIns]; by_cases hlt : x < y
    · rw [ite_eq_left hlt]; simp
    · rw [ite_eq_right hlt]; by_cases heq : x = y <;>
        [(rw [ite_eq_left heq, heq]; simp); (rw [ite_eq_right heq]; simp [ih]; tauto)]
theorem mem_criticalIns_iff (x z : ℕ+) (l : List ℕ+) :
    z ∈ criticalIns x l ↔ z = x ∨ z ∈ l := mem_ins x z l
private lemma pairwise_lt_ins (x : ℕ+) {l : List ℕ+} (hpw : l.Pairwise (· < ·)) :
    (criticalIns x l).Pairwise (· < ·) := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons y ys ih =>
    obtain ⟨hy_all, hys_pw⟩ := List.pairwise_cons.mp hpw; dsimp only [criticalIns]
    by_cases hlt : x < y
    · rw [ite_eq_left hlt]; exact List.pairwise_cons.mpr ⟨fun z hz ↦ (List.mem_cons.mp hz).elim
        (fun h ↦ h ▸ hlt) (fun hm ↦ lt_trans hlt (hy_all z hm)), hpw⟩
    · rw [ite_eq_right hlt]; by_cases heq : x = y
      · rw [ite_eq_left heq]; exact hpw
      · rw [ite_eq_right heq]; have hyx : y < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        exact List.pairwise_cons.mpr ⟨fun z hz ↦ ((mem_ins x z ys).mp hz).elim
          (fun h ↦ h ▸ hyx) (hy_all z), ih hys_pw⟩
private def sortedCriticalEndpoints (u : Comp) : List ℕ+ :=
  (1 :: u.blocks).foldr criticalIns []
private lemma mem_sortedCriticalEndpoints (u : Comp) (x : ℕ+) :
    x ∈ sortedCriticalEndpoints u ↔ x ∈ criticalEndpoints u := by
  have hgen : ∀ l : List ℕ+, x ∈ l.foldr criticalIns [] ↔ x ∈ l := fun l ↦ by
    induction l <;> [simp; simp [mem_ins, ‹_›]]
  rw [sortedCriticalEndpoints, hgen, List.mem_cons, criticalEndpoints, Finset.mem_insert,
    List.mem_toFinset]
private lemma pairwise_lt_sortedCriticalEndpoints (u : Comp) :
    (sortedCriticalEndpoints u).Pairwise (· < ·) := by
  suffices ∀ l : List ℕ+, (l.foldr criticalIns []).Pairwise (· < ·) from
    this (1 :: u.blocks)
  intro l; induction l <;> [exact List.Pairwise.nil; exact pairwise_lt_ins _ ‹_›]
private lemma length_sortedCriticalEndpoints (u : Comp) :
    (sortedCriticalEndpoints u).length = (criticalEndpoints u).card := by
  have hto : (sortedCriticalEndpoints u).toFinset = criticalEndpoints u := by
    ext x; rw [List.mem_toFinset, mem_sortedCriticalEndpoints]
  rw [← hto, List.toFinset_card_of_nodup (pairwise_lt_sortedCriticalEndpoints u).nodup]
private lemma length_ivals :
    ∀ {pts : List ℕ+}, pts.Pairwise (· < ·) → (criticalIvals pts).length = pts.length
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, hpw => by
    have hab : a < b := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
    simp only [criticalIvals, dite_eq_left hab, List.singleton_append, List.length_cons]
    exact congrArg Nat.succ (length_ivals (List.pairwise_cons.mp hpw).2)
private lemma getElem_ivals :
    ∀ {pts : List ℕ+} (hpw : pts.Pairwise (· < ·)) (i : ℕ)
      (hi : i < (criticalIvals pts).length),
      (criticalIvals pts)[i]'hi = if hnext : i + 1 < pts.length then
          CriticalInterval.halfOpen (pts[i]'(length_ivals hpw ▸ hi)) (pts[i + 1]'hnext)
            (List.pairwise_iff_getElem.mp hpw i (i + 1)
              (length_ivals hpw ▸ hi) hnext (Nat.lt_succ_self i))
        else .unbounded (pts[i]'(length_ivals hpw ▸ hi))
  | [], _, _, hi => by cases hi
  | [_], _, 0, _ => rfl
  | [_], _, _ + 1, hi => by simp [criticalIvals] at hi
  | a :: b :: rest, hpw, 0, _ => by
    have hab : a < b := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
    simp [criticalIvals, dite_eq_left hab]
  | a :: b :: rest, hpw, i + 1, hi => by
    have hab : a < b := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
    have hrest : (b :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hi' : i < (criticalIvals (b :: rest)).length := by
      simp only [criticalIvals, dite_eq_left hab, List.singleton_append,
        List.length_cons] at hi; omega
    have hcons : (criticalIvals (a :: b :: rest))[i + 1]'hi =
        (criticalIvals (b :: rest))[i]'hi' := by
      simp [criticalIvals, dite_eq_left hab]
    rw [hcons, getElem_ivals hrest i hi']; by_cases hn : i + 1 < (b :: rest).length
    · have hn' : i + 1 + 1 < (a :: b :: rest).length := Nat.succ_lt_succ hn
      rw [dite_eq_left hn, dite_eq_left hn']; exact halfOpen_congr rfl rfl
    · have hn' : ¬ (i + 1 + 1 < (a :: b :: rest).length) := fun h ↦ hn (Nat.lt_of_succ_lt_succ h)
      rw [dite_eq_right hn, dite_eq_right hn']; rfl
theorem length_criticalIntervals (u : Comp) :
    (criticalIntervals u).length = (criticalEndpoints u).card :=
  (length_ivals (pairwise_lt_sortedCriticalEndpoints u)).trans (length_sortedCriticalEndpoints u)
/-- Equivalence between `criticalIntervals u` and Definition 3.7 (`IsCriticalInterval`). -/
theorem mem_criticalIntervals_iff (u : Comp) (I : CriticalInterval) :
    I ∈ criticalIntervals u ↔ IsCriticalInterval u I := by
  let pts := sortedCriticalEndpoints u
  have hpw : pts.Pairwise (· < ·) := pairwise_lt_sortedCriticalEndpoints u
  have hmem_pts : ∀ x : ℕ+, x ∈ pts ↔ x ∈ criticalEndpoints u := mem_sortedCriticalEndpoints u
  have hlen_eq : (criticalIntervals u).length = pts.length := length_ivals hpw
  have hlt_iff : ∀ (i j : ℕ) (hi : i < pts.length) (hj : j < pts.length),
      pts[i]'hi < pts[j]'hj ↔ i < j := fun i j hi hj ↦ ⟨fun h ↦ by
    by_contra! hji; rcases eq_or_lt_of_le hji with rfl | hlt <;>
      [exact lt_irrefl _ h; exact not_lt_of_gt (List.pairwise_iff_getElem.mp hpw j i hj hi hlt) h],
    List.pairwise_iff_getElem.mp hpw i j hi hj⟩
  constructor
  · intro hI; rcases List.mem_iff_getElem.mp hI with ⟨i, hi, rfl⟩
    rw [show (criticalIntervals u)[i]'hi = (criticalIvals pts)[i]'hi from rfl,
      getElem_ivals hpw i hi]
    have hi_pts : i < pts.length := hlen_eq ▸ hi; by_cases hnext : i + 1 < pts.length
    · rw [dite_eq_left hnext]; let a := pts[i]'hi_pts; let b := pts[i + 1]'hnext
      have hab : a < b := (hlt_iff i (i + 1) hi_pts hnext).mpr (Nat.lt_succ_self i)
      have hb_mem : b ∈ u.blocks := mem_blocks_of_mem_criticalEndpoints_of_gt
        ((hmem_pts b).mp (List.getElem_mem hnext)) (lt_of_le_of_lt a.pos hab)
      have hmin : ∀ c ∈ u.blocks, a < c → b ≤ c := fun c hc hac ↦ by
        rcases List.mem_iff_getElem.mp
          ((hmem_pts c).mpr (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hc))) with ⟨j, hj, rfl⟩
        have hij : i + 1 ≤ j := (hlt_iff i j hi_pts hj).mp hac
        rcases eq_or_lt_of_le hij with rfl | hlt <;>
          [exact le_rfl; exact ((hlt_iff (i + 1) j hnext hj).mpr hlt).le]
      rcases Finset.mem_insert.mp ((hmem_pts a).mp (List.getElem_mem hi_pts)) with ha1 | ha_in
      · exact Or.inl ⟨b, ha1 ▸ hab, halfOpen_congr ha1 rfl, hb_mem, ha1 ▸ hmin⟩
      · exact Or.inr (Or.inl ⟨a, b, hab, rfl, List.mem_toFinset.mp ha_in, hb_mem, hmin⟩)
    · rw [dite_eq_right hnext]; let a := pts[i]'hi_pts
      have hmax : ∀ c ∈ u.blocks, c ≤ a := fun c hc ↦ by
        rcases List.mem_iff_getElem.mp
          ((hmem_pts c).mpr (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hc))) with ⟨j, hj, rfl⟩
        rcases eq_or_lt_of_le (show j ≤ i by omega) with rfl | hlt <;>
          [exact le_rfl; exact ((hlt_iff j i hj hi_pts).mpr hlt).le]
      have ha_in : a ∈ u.blocks := by
        rcases Finset.mem_insert.mp ((hmem_pts a).mp (List.getElem_mem hi_pts)) with ha1 | ha_b
        · rcases List.exists_cons_of_ne_nil u.nonempty with ⟨c₀, _, hc₀⟩
          have hc₀_in : c₀ ∈ u.blocks := hc₀ ▸ List.mem_cons_self
          exact (le_antisymm (hmax c₀ hc₀_in) (ha1 ▸ c₀.pos)) ▸ hc₀_in
        · exact List.mem_toFinset.mp ha_b
      exact Or.inr (Or.inr ⟨a, rfl, ha_in, hmax⟩)
  · have hpair_mem : ∀ (a b : ℕ+) (hab : a < b),
        a ∈ criticalEndpoints u → b ∈ u.blocks → (∀ c ∈ u.blocks, a < c → b ≤ c) →
        CriticalInterval.halfOpen a b hab ∈ criticalIntervals u := fun a b hab ha_ce hb_in hmin ↦ by
      rcases List.mem_iff_getElem.mp ((hmem_pts a).mpr ha_ce) with ⟨i, hi_pts, ha_eq⟩
      rcases List.mem_iff_getElem.mp
        ((hmem_pts b).mpr (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hb_in))) with
        ⟨j, hj_pts, hb_eq⟩
      have hij : i < j := (hlt_iff i j hi_pts hj_pts).mp (ha_eq.symm ▸ hb_eq.symm ▸ hab)
      have hnext : i + 1 < pts.length := lt_of_le_of_lt hij hj_pts
      have hj_eq : j = i + 1 := by
        by_contra hne; let c := pts[i + 1]'hnext
        have hac : a < c := ha_eq ▸ (hlt_iff i (i + 1) hi_pts hnext).mpr (Nat.lt_succ_self i)
        have hcb : c < b := hb_eq ▸
          (hlt_iff (i + 1) j hnext hj_pts).mpr (lt_of_le_of_ne hij (Ne.symm hne))
        have hc_in := mem_blocks_of_mem_criticalEndpoints_of_gt
          ((hmem_pts c).mp (List.getElem_mem hnext)) (lt_of_le_of_lt a.pos hac)
        exact not_le_of_gt hcb (hmin c hc_in hac)
      have hi_ci : i < (criticalIntervals u).length := hlen_eq.symm ▸ hi_pts
      refine List.mem_iff_getElem.mpr ⟨i, hi_ci, ?_⟩
      rw [show (criticalIntervals u)[i]'hi_ci = (criticalIvals pts)[i]'hi_ci from rfl,
        getElem_ivals hpw i hi_ci, dite_eq_left hnext]
      exact halfOpen_congr ha_eq (by subst hj_eq; exact hb_eq)
    rintro (⟨b, hab, rfl, hb_in, hmin⟩ | ⟨a, b, hab, rfl, ha_in, hb_in, hmin⟩ |
      ⟨a, rfl, ha_in, hmax⟩)
    · exact hpair_mem 1 b hab (one_mem_criticalEndpoints u) hb_in hmin
    · exact hpair_mem a b hab (Finset.mem_insert_of_mem (List.mem_toFinset.mpr ha_in)) hb_in hmin
    · rcases List.mem_iff_getElem.mp
        ((hmem_pts a).mpr (Finset.mem_insert_of_mem (List.mem_toFinset.mpr ha_in))) with
        ⟨i, hi_pts, ha_eq⟩
      have hnnext : ¬ i + 1 < pts.length := fun hnext ↦ by
        let c := pts[i + 1]'hnext
        have hac : a < c := ha_eq ▸ (hlt_iff i (i + 1) hi_pts hnext).mpr (Nat.lt_succ_self i)
        have hc_in := mem_blocks_of_mem_criticalEndpoints_of_gt
          ((hmem_pts c).mp (List.getElem_mem hnext)) (lt_of_le_of_lt a.pos hac)
        exact not_le_of_gt hac (hmax c hc_in)
      have hi_ci : i < (criticalIntervals u).length := hlen_eq.symm ▸ hi_pts
      refine List.mem_iff_getElem.mpr ⟨i, hi_ci, ?_⟩
      rw [show (criticalIntervals u)[i]'hi_ci = (criticalIvals pts)[i]'hi_ci from rfl,
        getElem_ivals hpw i hi_ci, dite_eq_right hnnext, ha_eq]
/-- **Example 3.8** (`prolific.tex:294-301`): critical intervals of `373499`. -/
theorem exCriticalIntervals373499 :
    criticalIntervals (mkComp [3, 7, 3, 4, 9, 9]) =
      [.closed 1 2, .closed 3 3, .closed 4 6, .closed 7 8, .unbounded 9] := by decide
/-- Maps `x : ℕ+` to the 1-based ordinal of the critical interval of `u` containing `x`. -/
@[expose] def stdPart (u : Comp) (x : ℕ+) : ℕ+ :=
  Nat.toPNat ((criticalEndpoints u).filter (· ≤ x)).card
    (Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨one_mem_criticalEndpoints u, x.pos⟩⟩)
theorem stdPart_mono (u : Comp) : Monotone (stdPart u) := fun x y hxy ↦ by
  change ((criticalEndpoints u).filter (· ≤ x)).card ≤ ((criticalEndpoints u).filter (· ≤ y)).card
  exact Finset.card_le_card fun _ hz ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hz).1, le_trans (Finset.mem_filter.mp hz).2 hxy⟩
@[simp, grind =] theorem stdPart_one (u : Comp) : stdPart u 1 = 1 := by
  apply PNat.eq; change ((criticalEndpoints u).filter (· ≤ 1)).card = 1
  have heq : (criticalEndpoints u).filter (· ≤ 1) = {1} := by
    ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨_, hz⟩ ↦ le_antisymm hz z.pos, fun h ↦ ⟨h ▸ one_mem_criticalEndpoints u, h.le⟩⟩
  rw [heq, Finset.card_singleton]
/-- Threshold preservation: for `y ∈ criticalEndpoints u`, `y ≤ x ↔ stdPart u y ≤ stdPart u x`. -/
theorem le_iff_stdPart_le {u : Comp} {y x : ℕ+} (hy : y ∈ criticalEndpoints u) :
    y ≤ x ↔ stdPart u y ≤ stdPart u x := by
  refine ⟨fun h ↦ stdPart_mono u h, fun hle ↦ ?_⟩; by_contra! hgt
  have hssub : (criticalEndpoints u).filter (· ≤ x) ⊂ (criticalEndpoints u).filter (· ≤ y) := by
    rw [Finset.ssubset_iff_subset_ne]; refine ⟨fun z hz ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hz).1, le_trans (Finset.mem_filter.mp hz).2 hgt.le⟩, fun heq ↦ ?_⟩
    have hy_mem : y ∈ (criticalEndpoints u).filter (· ≤ y) := Finset.mem_filter.mpr ⟨hy, le_rfl⟩
    rw [← heq] at hy_mem; exact not_le_of_gt hgt (Finset.mem_filter.mp hy_mem).2
  exact not_lt_of_ge hle (Finset.card_lt_card hssub)
private lemma stdPart_sortedCriticalEndpoints (u : Comp) (j : ℕ)
    (hj : j < (sortedCriticalEndpoints u).length) :
    stdPart u ((sortedCriticalEndpoints u)[j]'hj) = Nat.succPNat j := by
  set pts := sortedCriticalEndpoints u
  have hpw : pts.Pairwise (· < ·) := pairwise_lt_sortedCriticalEndpoints u
  apply PNat.eq; change ((criticalEndpoints u).filter (· ≤ pts[j]'hj)).card = j + 1
  have hbij : (criticalEndpoints u).filter (· ≤ pts[j]'hj) = (pts.take (j + 1)).toFinset := by
    ext y; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_iff_getElem]; constructor
    · rintro ⟨hy_ce, hy_le⟩
      rcases List.mem_iff_getElem.mp ((mem_sortedCriticalEndpoints u y).mpr hy_ce) with ⟨k, hk, rfl⟩
      have hkj : k ≤ j := by
        by_contra! hjk; exact not_lt_of_ge hy_le (List.pairwise_iff_getElem.mp hpw j k hj hk hjk)
      exact ⟨k, by rw [List.length_take_of_le (by omega)]; omega, List.getElem_take⟩
    · rintro ⟨k, hkt, rfl⟩
      have hlen : (pts.take (j + 1)).length = j + 1 := List.length_take_of_le (by omega)
      have hkj : k ≤ j := by omega
      have hk : k < pts.length := lt_of_le_of_lt hkj hj; rw [List.getElem_take]
      refine ⟨(mem_sortedCriticalEndpoints u _).mp (List.getElem_mem hk), ?_⟩
      rcases eq_or_lt_of_le hkj with rfl | hlt <;>
        [exact le_rfl; exact (List.pairwise_iff_getElem.mp hpw k j hk hj hlt).le]
  rw [hbij, List.toFinset_card_of_nodup (hpw.nodup.sublist (List.take_sublist _ _)),
    List.length_take_of_le (by omega)]
/-- `stdPart u x` is the unique 1-based ordinal of the critical interval containing `x`. -/
theorem mem_criticalIntervals_getElem_iff (u : Comp) (x : ℕ+)
    (i : Fin (criticalIntervals u).length) :
    x ∈ (criticalIntervals u)[i] ↔ i.1 + 1 = (stdPart u x : ℕ) := by
  let pts := sortedCriticalEndpoints u
  have hpw : pts.Pairwise (· < ·) := pairwise_lt_sortedCriticalEndpoints u
  have hi_pts : i.1 < pts.length := (length_ivals hpw) ▸ i.isLt
  have hle_iff_card : ∀ j : ℕ, (hj : j < pts.length) →
      (pts[j]'hj ≤ x ↔ j + 1 ≤ (stdPart u x : ℕ)) := fun j hj ↦ by
    have hce := (mem_sortedCriticalEndpoints u (pts[j]'hj)).mp (List.getElem_mem hj)
    rw [le_iff_stdPart_le hce, stdPart_sortedCriticalEndpoints u j hj,
      ← PNat.coe_le_coe (Nat.succPNat j) (stdPart u x), Nat.succPNat_coe]
  have hmax_card : (stdPart u x : ℕ) ≤ pts.length := by
    rw [length_sortedCriticalEndpoints]; exact Finset.card_filter_le (criticalEndpoints u) _
  change x ∈ (criticalIvals pts)[i.1]'i.isLt ↔ _; rw [getElem_ivals hpw i.1 i.isLt]
  by_cases hnext : i.1 + 1 < pts.length
  · rw [dite_eq_left hnext, mem_halfOpen_iff, hle_iff_card i.1 hi_pts,
      ← not_le, hle_iff_card (i.1 + 1) hnext]; omega
  · rw [dite_eq_right hnext, mem_unbounded_iff, hle_iff_card i.1 hi_pts]; omega
/-- **Definition 3.9** (`prolific.tex:306-311`): the `u`-standardisation `std_u(w)` of `w`. -/
@[expose] def std (u w : Comp) : Comp :=
  ⟨w.blocks.map (stdPart u), fun h ↦ w.nonempty (List.map_eq_nil_iff.mp h)⟩
@[simp, grind =] theorem blocks_std (u w : Comp) :
    (std u w).blocks = w.blocks.map (stdPart u) := rfl
@[simp, grind =] theorem length_std (u w : Comp) : (std u w).length = w.length := List.length_map _
theorem part_std (u w : Comp) (i : Fin (std u w).length) :
    (std u w).part i = stdPart u (w.part (i.cast (length_std u w))) := List.getElem_map _
@[simp, grind =] theorem first_std (u w : Comp) : (std u w).first = stdPart u w.first := by
  rw [PosComposition.first_eq_part_zero, PosComposition.first_eq_part_zero, part_std]; rfl
@[simp, grind =] theorem last_std (u w : Comp) : (std u w).last = stdPart u w.last := by
  rw [PosComposition.last_eq_part, PosComposition.last_eq_part, part_std]
  exact congrArg _ (congrArg _ (Fin.ext (by simp)))
/-- **Example 3.10** (`prolific.tex:312-317`): `std_{373499}(8(12)4663281) = 453332141`. -/
theorem exStd373499 :
    std (mkComp [3, 7, 3, 4, 9, 9]) (mkComp [8, 12, 4, 6, 6, 3, 2, 8, 1]) =
      mkComp [4, 5, 3, 3, 3, 2, 1, 4, 1] := by decide
theorem stdPart_injOn_criticalEndpoints (u : Comp) :
    Set.InjOn (stdPart u) (criticalEndpoints u) :=
  fun _ hx _ hy h ↦ le_antisymm ((le_iff_stdPart_le hx).mpr h.le) ((le_iff_stdPart_le hy).mpr h.ge)
theorem stdPart_eq_one_iff_of_mem {u : Comp} {y : ℕ+} (hy : y ∈ criticalEndpoints u) :
    stdPart u y = 1 ↔ y = 1 :=
  ⟨fun h ↦ le_antisymm ((le_iff_stdPart_le hy).mpr (by rw [h, stdPart_one])) y.pos,
    fun h ↦ h ▸ stdPart_one u⟩
/-- Order preservation on `std_u(u)` (`prolific.tex:321-323`). -/
theorem std_self_part_le_iff (u : Comp) (i j : Fin u.length) :
    (std u u).part (i.cast (length_std u u).symm) ≤
      (std u u).part (j.cast (length_std u u).symm) ↔ u.part i ≤ u.part j := by
  rw [part_std, part_std, Fin.cast_cast, Fin.cast_eq_self, Fin.cast_cast, Fin.cast_eq_self]
  exact (le_iff_stdPart_le (part_mem_criticalEndpoints u i)).symm
private lemma image_stdPart_criticalEndpoints (u : Comp) :
    (criticalEndpoints u).image (stdPart u) = Finset.Icc (1 : ℕ+)
      (Nat.toPNat (criticalEndpoints u).card (card_criticalEndpoints_pos u)) := by
  ext t; rw [Finset.mem_image, Finset.mem_Icc]; constructor
  · rintro ⟨y, _, rfl⟩; exact ⟨(stdPart u y).pos, Finset.card_filter_le (criticalEndpoints u) _⟩
  · rintro ⟨_, ht_le⟩
    have hj : (t : ℕ) - 1 < (sortedCriticalEndpoints u).length := by
      rw [length_sortedCriticalEndpoints]
      have := t.pos; change (t : ℕ) ≤ (criticalEndpoints u).card at ht_le; omega
    refine ⟨(sortedCriticalEndpoints u)[(t : ℕ) - 1]'hj,
      (mem_sortedCriticalEndpoints u _).mp (List.getElem_mem hj), ?_⟩
    rw [stdPart_sortedCriticalEndpoints u ((t : ℕ) - 1) hj]
    exact PNat.eq (by have := t.pos; rw [Nat.succPNat_coe]; omega)
theorem card_toFinset_blocks_pos (u : Comp) : 0 < u.blocks.toFinset.card :=
  Finset.card_pos.mpr ⟨u.part ⟨0, u.length_pos⟩, List.mem_toFinset.mpr (u.part_mem_blocks _)⟩
/-- Value set of `std_u(u)` (`prolific.tex:319-321`): `[1..m]` vs `[1..m+1] \ {1}`. -/
theorem toFinset_blocks_std_self (u : Comp) :
    (std u u).blocks.toFinset = if (1 : ℕ+) ∈ u.blocks then
        Finset.Icc (1 : ℕ+) (Nat.toPNat u.blocks.toFinset.card (card_toFinset_blocks_pos u))
      else (Finset.Icc (1 : ℕ+) (Nat.succPNat u.blocks.toFinset.card)).erase 1 := by
  have hmap : (std u u).blocks.toFinset = u.blocks.toFinset.image (stdPart u) := by
    rw [blocks_std]; ext x; simp
  rw [hmap]; by_cases h1 : (1 : ℕ+) ∈ u.blocks
  · rw [ite_eq_left h1]
    have hce : criticalEndpoints u = u.blocks.toFinset :=
      Finset.insert_eq_of_mem (List.mem_toFinset.mpr h1)
    simpa only [hce] using image_stdPart_criticalEndpoints u
  · rw [ite_eq_right h1]; have h1_not : (1 : ℕ+) ∉ u.blocks.toFinset := mt List.mem_toFinset.mp h1
    have hcard : (criticalEndpoints u).card = u.blocks.toFinset.card + 1 :=
      Finset.card_insert_of_notMem h1_not
    have himg_erase : u.blocks.toFinset.image (stdPart u) =
        ((criticalEndpoints u).image (stdPart u)).erase 1 := by
      ext t; rw [Finset.mem_image, Finset.mem_erase, Finset.mem_image]; constructor
      · rintro ⟨y, hy, rfl⟩; have hy_ce : y ∈ criticalEndpoints u := Finset.mem_insert_of_mem hy
        exact ⟨fun h0 ↦ h1_not ((stdPart_eq_one_iff_of_mem hy_ce).mp h0 ▸ hy), y, hy_ce, rfl⟩
      · rintro ⟨hne1, y, hy_ce, rfl⟩; rcases Finset.mem_insert.mp hy_ce with rfl | hy_in <;>
          [exact absurd (stdPart_one u) hne1; exact ⟨y, hy_in, rfl⟩]
    rw [himg_erase, image_stdPart_criticalEndpoints]; congr 2; exact PNat.eq hcard
private lemma le_of_range_subset_and_le_iff {n : ℕ} {f g : Fin n → ℕ+}
    (hsub : ∀ i : Fin n, ∃ j : Fin n, f j = g i)
    (hord : ∀ i j : Fin n, f i ≤ f j ↔ g i ≤ g j) : ∀ i : Fin n, f i ≤ g i := by
  suffices ∀ (m : ℕ) (i : Fin n), (g i : ℕ) = m → f i ≤ g i from fun i ↦ this (g i : ℕ) i rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i hm; by_contra! hgt; obtain ⟨j, hj⟩ := hsub i
    have hgj_lt : g j < g i := lt_of_not_ge (mt (hord i j).mpr (not_le_of_gt (hj.trans_lt hgt)))
    exact not_le_of_gt hgj_lt (hj ▸ ih (g j : ℕ) (hm ▸ hgj_lt) j rfl)
/-- Uniqueness of `std_u(u)` (`prolific.tex:321-322`). -/
theorem eq_std_self_of_toFinset_eq_and_part_le_iff {u v : Comp} (hlen : v.length = u.length)
    (hsupp : v.blocks.toFinset = (std u u).blocks.toFinset)
    (hord : ∀ i j : Fin u.length,
      v.part (i.cast hlen.symm) ≤ v.part (j.cast hlen.symm) ↔ u.part i ≤ u.part j) :
    v = std u u := by
  let f : Fin u.length → ℕ+ := fun i ↦ v.part (i.cast hlen.symm)
  let g : Fin u.length → ℕ+ := fun i ↦ (std u u).part (i.cast (length_std u u).symm)
  have hord' : ∀ i j : Fin u.length, f i ≤ f j ↔ g i ≤ g j :=
    fun i j ↦ (hord i j).trans (std_self_part_le_iff u i j).symm
  have hfg : ∀ i : Fin u.length, ∃ j : Fin u.length, f j = g i := fun i ↦ by
    have hmem : g i ∈ v.blocks := List.mem_toFinset.mp
      (hsupp ▸ List.mem_toFinset.mpr ((std u u).part_mem_blocks _))
    rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, heq⟩; exact ⟨⟨k, hlen ▸ hk⟩, heq⟩
  have hgf : ∀ i : Fin u.length, ∃ j : Fin u.length, g j = f i := fun i ↦ by
    have hmem : f i ∈ (std u u).blocks := List.mem_toFinset.mp
      (hsupp.symm ▸ List.mem_toFinset.mpr (v.part_mem_blocks _))
    rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, heq⟩; exact ⟨⟨k, (length_std u u) ▸ hk⟩, heq⟩
  refine PosComposition.ext_part (hlen.trans (length_std u u).symm) fun iv ↦ ?_
  change f (iv.cast hlen) = g (iv.cast hlen)
  exact le_antisymm (le_of_range_subset_and_le_iff hfg hord' _)
    (le_of_range_subset_and_le_iff hgf (fun a b ↦ (hord' a b).symm) _)
theorem prefixStep_std (u : Comp) (p : ℕ) (x : ℕ+) :
    prefixStep (std u u) p (stdPart u x) = prefixStep u p x := by
  dsimp only [prefixStep]; by_cases hp : p < u.length
  · have hp' : p < (std u u).length := (length_std u u).symm ▸ hp
    have hcast : (⟨p, hp'⟩ : Fin (std u u).length).cast (length_std u u) = ⟨p, hp⟩ := rfl
    rw [dite_eq_left hp', dite_eq_left hp, part_std, hcast]
    have hiff := (le_iff_stdPart_le (part_mem_criticalEndpoints u ⟨p, hp⟩) (x := x)).symm
    by_cases hc : u.part ⟨p, hp⟩ ≤ x <;>
      [rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc];
       rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]]
  · have hp' : ¬ p < (std u u).length := by rwa [length_std]
    rw [dite_eq_right hp', dite_eq_right hp]
theorem localSuffixLen_std {u : Comp} (hu₁ : u.first = 1) (p : ℕ) :
    localSuffixLen (std u u) (by rw [first_std, hu₁, stdPart_one]) p =
      localSuffixLen u hu₁ p := by
  have hstd₁ : (std u u).first = 1 := by rw [first_std, hu₁, stdPart_one]
  have hpart_one : ∀ j : Fin u.length,
      (std u u).part (j.cast (length_std u u).symm) = 1 ↔ u.part j = 1 := fun j ↦ by
    rw [part_std, Fin.cast_cast, Fin.cast_eq_self]
    exact stdPart_eq_one_iff_of_mem (part_mem_criticalEndpoints u j)
  have hj_eq : (lastOneIdx (std u u) hstd₁ p).1 = (lastOneIdx u hu₁ p).1 := le_antisymm
    (le_lastOneIdx hu₁ (lastOneIdx_val_le (std u u) hstd₁ p)
      ((hpart_one ((lastOneIdx (std u u) hstd₁ p).cast (length_std u u))).mp
        (part_lastOneIdx (std u u) hstd₁ p)))
    (le_lastOneIdx hstd₁ (lastOneIdx_val_le u hu₁ p)
      ((hpart_one (lastOneIdx u hu₁ p)).mpr (part_lastOneIdx u hu₁ p)))
  have hlen : (std u u).length = u.length := length_std u u; dsimp only [localSuffixLen]; omega
/-- Automaton isomorphism under `u`-standardisation (`prolific.tex:332-336`). -/
theorem automatonStep_std {u : Comp} (hu₁ : u.first = 1) (st : ℕ × ℕ) (x : ℕ+) :
    automatonStep (std u u) (by rw [first_std, hu₁, stdPart_one]) st (stdPart u x) =
      automatonStep u hu₁ st x := by
  dsimp only [automatonStep]; rw [prefixStep_std, localSuffixLen_std hu₁]
  by_cases hs : 0 < st.2 ∧ st.2 ≤ u.length
  · have hs' : 0 < st.2 ∧ st.2 ≤ (std u u).length := by rwa [length_std]
    rw [dite_eq_left hs', dite_eq_left hs, part_std]
    let idx : Fin u.length := ⟨u.length - st.2, by omega⟩
    have hcast : (⟨(std u u).length - st.2, by omega⟩ : Fin (std u u).length).cast
        (length_std u u) = idx := Fin.ext (by simp [idx])
    rw [hcast]; have hiff := (le_iff_stdPart_le (part_mem_criticalEndpoints u idx) (x := x)).symm
    by_cases hc : u.part idx ≤ x <;>
      [rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc];
       rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]]
  · have hs' : ¬ (0 < st.2 ∧ st.2 ≤ (std u u).length) := by rwa [length_std]
    rw [dite_eq_right hs', dite_eq_right hs]
/-- Running the `std_u(u)`-automaton on `w.map (stdPart u)` matches the `u`-automaton on `w`. -/
theorem automatonRun_std {u : Comp} (hu₁ : u.first = 1) (w : List ℕ+) :
    automatonRun (std u u) (by rw [first_std, hu₁, stdPart_one]) (w.map (stdPart u)) =
      automatonRun u hu₁ w := by
  have hinit : automatonInit (std u u) = automatonInit u := by simp [automatonInit]
  suffices ∀ st : ℕ × ℕ,
      (w.map (stdPart u)).foldl
        (automatonStep (std u u) (by rw [first_std, hu₁, stdPart_one])) st =
        w.foldl (automatonStep u hu₁) st by rw [automatonRun, hinit]; exact this _
  induction w with
  | nil => exact fun _ ↦ rfl
  | cons x _ ih => intro st; rw [List.map_cons, List.foldl_cons, List.foldl_cons,
      automatonStep_std hu₁]; exact ih _
/-- Prolificity equivalence under `u`-standardisation (unconditional `IsProlific` form). -/
theorem isProlific_std_iff (u w : Comp) :
    IsProlific (std u u) (std u w) ↔ IsProlific u w := by
  have hfirst_iff : (std u u).first = 1 ↔ u.first = 1 := by
    rw [first_std, PosComposition.first_eq_part_zero]
    exact stdPart_eq_one_iff_of_mem (part_mem_criticalEndpoints u ⟨0, u.length_pos⟩)
  by_cases hu₁ : u.first = 1
  · have hstd₁ : (std u u).first = 1 := hfirst_iff.mpr hu₁
    rw [isProlific_iff_suffixReqBlocks_nil hstd₁, isProlific_iff_suffixReqBlocks_nil hu₁,
      suffixReqBlocks_eq_nil_iff, suffixReqBlocks_eq_nil_iff, suffixReqLen, suffixReqLen,
      blocks_std, automatonRun_std hu₁]
  · have hstd₁ : (std u u).first ≠ 1 := mt hfirst_iff.mp hu₁
    exact ⟨fun h ↦ absurd (first_eq_one_of_isProlific h) hstd₁,
      fun h ↦ absurd (first_eq_one_of_isProlific h) hu₁⟩
/-- **Theorem 3.11** (, `prolific.tex:325-344`). -/
theorem mem_pro_iff_std (u w : Comp) : w ∈ pro u ↔ std u w ∈ pro (std u u) :=
  (isProlific_std_iff u w).symm
/-- **Example 3.12** (`prolific.tex:346-400`): `std_{1441}(1441) = 1221` and transitions. -/
theorem exAutomatonStd1441 :
    let u := mkComp [1, 4, 4, 1]; let uStd := mkComp [1, 2, 2, 1]
    let stepStd := automatonStep uStd rfl
    std u u = uStd ∧ criticalIntervals u = [.closed 1 3, .unbounded 4] ∧
    criticalIntervals uStd = [.closed 1 1, .unbounded 2] ∧
    (∀ x : ℕ+, stdPart u x = if x ≤ 3 then 1 else 2) ∧
    (∀ st : ℕ × ℕ, ∀ x : ℕ+, stepStd st (stdPart u x) = automatonStep u rfl st x) ∧
    (∀ y : ℕ+, stepStd (automatonInit uStd) y = (1, 3) ∧ stepStd (0, 3) y = (1, 3)) ∧
    (stepStd (1, 3) 1 = (1, 3) ∧ ∀ y : ℕ+, 2 ≤ y → stepStd (1, 3) y = (2, 3)) ∧
    (stepStd (2, 3) 1 = (2, 3) ∧ ∀ y : ℕ+, 2 ≤ y → stepStd (2, 3) y = (3, 2)) ∧
    (stepStd (3, 2) 1 = (4, 2) ∧ ∀ y : ℕ+, 2 ≤ y → stepStd (3, 2) y = (4, 1)) ∧
    (stepStd (4, 2) 1 = (4, 2) ∧ ∀ y : ℕ+, 2 ≤ y → stepStd (4, 2) y = (4, 1)) ∧
    (∀ y : ℕ+, stepStd (4, 1) y = (4, 0) ∧ stepStd (4, 0) y = (4, 0)) := by
  dsimp only; let u := mkComp [1, 4, 4, 1]; have hustd : std u u = mkComp [1, 2, 2, 1] := by decide
  have hpart_u : ∀ x : ℕ+, stdPart u x = if x ≤ 3 then 1 else 2 := fun x ↦ by
    by_cases hx : x ≤ 3
    · rw [ite_eq_left hx]; have h3 : stdPart u 3 = 1 := by decide
      exact le_antisymm (h3 ▸ stdPart_mono u hx) (stdPart u x).pos
    · rw [ite_eq_right hx]; have h4 : stdPart u 4 = 2 := by decide
      have h4x : (4 : ℕ+) ≤ x := show 4 ≤ (x : ℕ) by change ¬ (x : ℕ) ≤ 3 at hx; omega
      have hhi : (stdPart u x : ℕ) ≤ 2 := by
        have hc : (criticalEndpoints u).card = 2 := by decide
        exact hc ▸ Finset.card_filter_le (criticalEndpoints u) _
      exact le_antisymm hhi (h4 ▸ stdPart_mono u h4x)
  have hstep_eq (st : ℕ × ℕ) (x : ℕ+) :
      automatonStep (mkComp [1, 2, 2, 1]) rfl st (stdPart u x) = automatonStep u rfl st x := by
    simpa only [hustd] using automatonStep_std (u := u) rfl st x
  have hge2 (st : ℕ × ℕ) (y : ℕ+) (hy : 2 ≤ y) :
      automatonStep (mkComp [1, 2, 2, 1]) rfl st y =
        automatonStep (mkComp [1, 2, 2, 1]) rfl st 2 := by
    refine automatonStep_congr_of_le_iff rfl st fun a ha ↦ ?_
    simp only [blocks_mkComp, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;>
      [exact ⟨fun _ ↦ by decide, fun _ ↦ y.pos⟩; exact ⟨fun _ ↦ le_rfl, fun _ ↦ hy⟩;
       exact ⟨fun _ ↦ le_rfl, fun _ ↦ hy⟩; exact ⟨fun _ ↦ by decide, fun _ ↦ y.pos⟩]
  have hor (y : ℕ+) : y = 1 ∨ 2 ≤ y := (eq_or_ne y 1).imp id fun hne ↦ by
    have := y.pos; have : (y : ℕ) ≠ 1 := fun h ↦ hne (PNat.eq h); change 2 ≤ (y : ℕ); omega
  refine ⟨hustd, by decide, by decide, hpart_u, hstep_eq, fun y ↦ ?_,
    ⟨by decide, fun y hy ↦ by rw [hge2 _ y hy]; decide⟩,
    ⟨by decide, fun y hy ↦ by rw [hge2 _ y hy]; decide⟩,
    ⟨by decide, fun y hy ↦ by rw [hge2 _ y hy]; decide⟩,
    ⟨by decide, fun y hy ↦ by rw [hge2 _ y hy]; decide⟩, fun y ↦ ?_⟩
  · rcases hor y with rfl | hy2 <;> [decide; (rw [hge2 _ y hy2, hge2 (0, 3) y hy2]; decide)]
  · rcases hor y with rfl | hy2 <;> [decide; (rw [hge2 (4, 1) y hy2, hge2 (4, 0) y hy2]; decide)]
end CriticalIntervalsAndStandardisation
end Papers.arxiv_1904_05533
