module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Burcroff, Eric Winsor, "Generalized
   Lyndon Factorizations of Infinite Words", arXiv:1905.04746 (v2),
   https://arxiv.org/abs/1905.04746v2. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_04746.FiniteBasis

/-!
# Nonexistence of Generalized Lyndon Suffixes for Infinite Factorizations and Finite Uniqueness

This module establishes the two main structural theorems of Section 3 of Burcroff–Winsor for
right-infinite words over an arbitrary alphabet `α` (under standard Lean axioms): an infinite
word admitting an infinite nonincreasing generalized Lyndon factorization cannot have any infinite
generalized Lyndon suffix, and conversely every infinite word having an infinite generalized
Lyndon suffix admits a unique nonincreasing generalized Lyndon factorization, which is necessarily
finite with final term equal to the first infinite generalized Lyndon suffix by index.

## Main declarations (in `namespace Papers.arxiv_1905_04746`)

- `not_hasInfGenLyndonSuffix_of_infinite`,
  `not_hasInfGenLyndonSuffix_of_isNonincreasingGenLyndonFact_infinite`:
  infinite nonincreasing generalized Lyndon factorizations preclude infinite generalized Lyndon
  suffixes (Theorem 1 ).
- `isNonincreasingGenLyndonFact_finite_eq_first_suffix`,
  `exists_first_suffix_isNonincreasingGenLyndonFact`,
  `existsUnique_isNonincreasingGenLyndonFact_of_hasInfGenLyndonSuffix`,
  `existsUnique_finite_isNonincreasingGenLyndonFact_of_hasInfGenLyndonSuffix`,
  `hasInfGenLyndonSuffix_iff_exists_finite_isNonincreasingGenLyndonFact`,
  `not_exists_infinite_isNonincreasingGenLyndonFact_of_hasInfGenLyndonSuffix`:
  existence, uniqueness, and first-suffix characterization for words satisfying
  `InfiniteWord.HasInfGenLyndonSuffix` (Theorem 3 ).
- `isNonincreasingGenLyndonFact_of_isInfGenLyndon`,
  `eq_finite_nil_of_isNonincreasingGenLyndonFact_of_isInfGenLyndon`,
  `existsUnique_isNonincreasingGenLyndonFact_of_isInfGenLyndon`:
  unique nonincreasing factorization `.finite [] w` for infinite generalized Lyndon words.
- `unique_finite_fact_stdLexOrder_one_zero_ones`:
  concrete witness `101^ω` under `List.stdLexOrder` on `Bool`.

## Source correspondence

Corresponds to `main.tex` Section 3 (, `main.tex:122–147`
Theorem 1  and `main.tex:175–186` Theorem 3 ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1905_04746

/-! ### 1. Infinite Concatenation Stream and Truncated Prefix Helpers -/

section ConcatAndTruncHelpers
variable {α : Type*}

private lemma flatMap_range_succ (u : ℕ → List α) (m : ℕ) :
    (List.range (m + 1)).flatMap u = (List.range m).flatMap u ++ u m := by
  rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

private lemma flatMap_range_add (u : ℕ → List α) (m n : ℕ) :
    (List.range (m + n)).flatMap u =
      (List.range m).flatMap u ++ (List.range n).flatMap (fun r ↦ u (m + r)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, flatMap_range_succ, ih, flatMap_range_succ, List.append_assoc]

private lemma length_flatMap_range_add (u : ℕ → List α) (m n : ℕ) :
    ((List.range (m + n)).flatMap u).length =
      ((List.range m).flatMap u).length +
        ((List.range n).flatMap (fun r ↦ u (m + r))).length := by
  rw [flatMap_range_add, List.length_append]

private lemma concatStreamsTo_infDrop {u : ℕ → List α} {w : ℕ → α}
    (h : InfiniteWord.ConcatStreamsTo u w) (m : ℕ) :
    InfiniteWord.ConcatStreamsTo (fun r ↦ u (m + r))
      (infDrop w ((List.range m).flatMap u).length) := by
  rw [InfiniteWord.concatStreamsTo_iff] at h ⊢
  refine ⟨fun n ↦ ?_, fun N ↦ ?_⟩
  · have hmn := h.1 (m + n)
    rw [length_flatMap_range_add, List.infPrefix_add, h.1 m, flatMap_range_add] at hmn
    rw [infPrefix_infDrop]; exact List.append_cancel_left hmn
  · obtain ⟨p, hp⟩ := h.2 (((List.range m).flatMap u).length + N)
    by_cases hpm : p ≤ m
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hpm
      rw [length_flatMap_range_add] at hp
      exact ⟨0, by simp only [List.range_zero, List.flatMap_nil, List.length_nil]; omega⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hpm)
      rw [length_flatMap_range_add] at hp; exact ⟨n, by omega⟩

private lemma isNonincreasingGenLyndonFact_infinite_infDrop {ord : ℕ → LinearOrder α}
    {w : ℕ → α} {factors : ℕ → List α}
    (hf : InfiniteWord.IsNonincreasingGenLyndonFact ord w (.infinite factors)) (m : ℕ) :
    InfiniteWord.IsNonincreasingGenLyndonFact ord
      (infDrop w ((List.range m).flatMap factors).length)
      (.infinite (fun r ↦ factors (m + r))) := by
  rw [InfiniteWord.isNonincreasingGenLyndonFact_infinite_iff] at hf ⊢
  refine ⟨concatStreamsTo_infDrop hf.1 m, fun r ↦ hf.2.1 (m + r), fun r h0 h1 ↦ ?_⟩
  have hle := hf.2.2 (m + r) h0 (by simpa only [Nat.add_assoc] using h1)
  rwa [periodicWord_congr (congrArg factors (Nat.add_assoc m r 1))
    (by simpa only [Nat.add_assoc] using h1) h1] at hle

private lemma exists_concatStreamsTo_index_between {u : ℕ → List α} {w : ℕ → α}
    (h : InfiniteWord.ConcatStreamsTo u w) (K : ℕ) :
    ∃ m : ℕ, ((List.range m).flatMap u).length ≤ K ∧
      K < ((List.range (m + 1)).flatMap u).length := by
  classical
  have hex : ∃ p : ℕ, K < ((List.range p).flatMap u).length :=
    let ⟨p, hp⟩ := (InfiniteWord.concatStreamsTo_iff.mp h).2 (K + 1); ⟨p, by omega⟩
  set m' := Nat.find hex
  have hm'_lt : K < ((List.range m').flatMap u).length := Nat.find_spec hex
  have hm'_pos : 0 < m' := Nat.pos_of_ne_zero fun hz ↦ by
    rw [hz, List.range_zero, List.flatMap_nil, List.length_nil] at hm'_lt; omega
  exact ⟨m' - 1, Nat.not_lt.mp (Nat.find_min hex (by omega)),
    by simpa only [Nat.sub_add_cancel hm'_pos] using hm'_lt⟩

private lemma infDrop_concatStreamsTo_eq_infPrepend {u : ℕ → List α} {w : ℕ → α}
    (h : InfiniteWord.ConcatStreamsTo u w) (k : ℕ) :
    infDrop w ((List.range k).flatMap u).length =
      infPrepend (u k) (infDrop w ((List.range (k + 1)).flatMap u).length) := by
  have hk := InfiniteWord.concatStreamsTo_iff.mp (concatStreamsTo_infDrop h k)
  have hpref :
      List.infPrefix (infDrop w ((List.range k).flatMap u).length) (u k).length = u k := by
    simpa only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Nat.add_zero] using hk.1 1
  have hdrop : infDrop (infDrop w ((List.range k).flatMap u).length) (u k).length =
      infDrop w ((List.range (k + 1)).flatMap u).length := by
    rw [infDrop_add, flatMap_range_succ, List.length_append]
  rw [← hpref, ← hdrop]; exact eq_infPrepend_infPrefix_infDrop _ _

private lemma concatStreamsTo_const_eq_periodicWord {p : List α} (hp : p ≠ [])
    {y : ℕ → α} (h : InfiniteWord.ConcatStreamsTo (fun _ ↦ p) y) :
    y = List.periodicWord p hp := by
  have hflat : ∀ M : ℕ, (List.range M).flatMap (fun _ : ℕ ↦ p) = p.wordPow M := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih => rw [flatMap_range_succ, ih, List.wordPow_succ']
  refine h.eq ((InfiniteWord.concatStreamsTo_iff_of_ne_nil fun _ ↦ hp).mpr fun M ↦ ?_)
  rw [hflat, List.length_wordPow, infPrefix_periodicWord_mul hp M]

private lemma infPrefixCompat_infPrepend_of_isPrefix {u v : List α} (t : ℕ → α)
    (hpref : u <+: v) : InfPrefixCompat u (infPrepend v t) := by
  rcases hpref with ⟨c, rfl⟩
  rw [infPrepend_append]; exact infPrefixCompat_infPrepend_self u _

private lemma prefixLe_of_periodicWord_le {ord : ℕ → LinearOrder α} {a b : List α}
    (ha : a ≠ []) (hb : b ≠ [])
    (hle : InfiniteWord.InfGenLexLe ord (List.periodicWord a ha) (List.periodicWord b hb)) :
    PrefixLe ord a b := by
  rw [prefixLe_iff]
  simpa only [infPrefix_periodicWord_of_le a ha (Nat.min_le_left _ _),
    infPrefix_periodicWord_of_le b hb (Nat.min_le_right _ _)] using
    infGenLexLe_genLexLe_infPrefix hle (min a.length b.length)

private lemma infPrefixLe_periodicWord_of_periodicWord_le {ord : ℕ → LinearOrder α} {a b : List α}
    (ha : a ≠ []) (hb : b ≠ [])
    (hle : InfiniteWord.InfGenLexLe ord (List.periodicWord a ha) (List.periodicWord b hb)) :
    InfPrefixLe ord (List.periodicWord a ha) b := by
  rw [infPrefixLe_iff]
  simpa only [infPrefix_periodicWord_length hb] using infGenLexLe_genLexLe_infPrefix hle b.length

private lemma finPrefixLeInf_periodicWord_of_periodicWord_le {ord : ℕ → LinearOrder α}
    {a b : List α} (ha : a ≠ []) (hb : b ≠ [])
    (hle : InfiniteWord.InfGenLexLe ord (List.periodicWord a ha) (List.periodicWord b hb)) :
    FinPrefixLeInf ord a (List.periodicWord b hb) := by
  rw [finPrefixLeInf_iff]
  simpa only [infPrefix_periodicWord_length ha] using infGenLexLe_genLexLe_infPrefix hle a.length

private lemma exists_val_unbounded_of_lt {P : ℕ → Prop} {f : ℕ → ℕ} :
    ∀ K : ℕ, (∀ N : ℕ, ∃ r ≥ N, P r) → (∀ r : ℕ, P r → f r < K) →
      ∃ m < K, ∀ N : ℕ, ∃ r ≥ N, P r ∧ f r = m
  | 0, hP, hf => let ⟨r, _, hr⟩ := hP 0; absurd (hf r hr) (Nat.not_lt_zero _)
  | K + 1, hP, hf => by
    by_cases hK : ∀ N : ℕ, ∃ r ≥ N, P r ∧ f r = K
    · exact ⟨K, Nat.lt_succ_self K, hK⟩
    · push Not at hK; obtain ⟨N₀, hN₀⟩ := hK
      have hP' : ∀ N : ℕ, ∃ r ≥ N, P r ∧ f r < K := fun N ↦ by
        obtain ⟨r, hr_ge, hrP⟩ := hP (max N N₀); have hlt := hf r hrP
        have hne : f r ≠ K := fun heq ↦ hN₀ r (le_trans (le_max_right N N₀) hr_ge) hrP heq
        exact ⟨r, le_trans (le_max_left N N₀) hr_ge, ⟨hrP, by omega⟩⟩
      obtain ⟨m, hmK, hm⟩ := exists_val_unbounded_of_lt K hP' fun _ h ↦ h.2
      exact ⟨m, Nat.lt_succ_of_lt hmK, fun N ↦
        let ⟨r, hr, hrP, heq⟩ := hm N; ⟨r, hr, hrP.1, heq⟩⟩

end ConcatAndTruncHelpers

/-! ### 2. Infinite Factorizations Admit No Generalized Lyndon Suffix -/

section TheoremOne
variable {α : Type*}

private lemma infPrefix_tail_eq_append {l : ℕ → List α} {tail : ℕ → (ℕ → α)}
    (htail : ∀ r, tail r = infPrepend (l r) (tail (r + 1))) {u : List α}
    {i : ℕ} (hcompat : InfPrefixCompat u (tail (i + 1))) :
    List.infPrefix (tail i) ((l i).length + u.length) = l i ++ u := by
  rw [htail i, infPrefix_infPrepend_add, infPrefixCompat_iff.mp hcompat]

private lemma infPrefix_periodicWord_add_of_infPrefixCompat {u v : List α} (hv : v ≠ [])
    (h : InfPrefixCompat u (List.periodicWord v hv)) :
    List.infPrefix (List.periodicWord v hv) (v.length + u.length) = v ++ u := by
  rw [← infPrepend_self_periodicWord v hv, infPrefix_infPrepend_add, infPrefixCompat_iff.mp h]

private lemma infPrefixCompat_step_back {ord : ℕ → LinearOrder α} {l : ℕ → List α}
    {hl_ne : ∀ r, l r ≠ []} {u : List α} {hu_ne : u ≠ []} {ℓ : ℕ → α}
    {tail : ℕ → (ℕ → α)} (hℓ_pref : List.infPrefix ℓ u.length = u)
    (htail : ∀ r, tail r = infPrepend (l r) (tail (r + 1)))
    (hℓ_lt : ∀ r, 1 ≤ r → InfiniteWord.InfGenLexLt ord ℓ (tail r))
    (hr_le_u : ∀ r, InfiniteWord.InfGenLexLe ord
      (List.periodicWord (l r) (hl_ne r)) (List.periodicWord u hu_ne))
    {i : ℕ} (hi1 : 1 ≤ i) (hi_compat : InfPrefixCompat u (tail (i + 1))) :
    InfPrefixCompat u (List.periodicWord (l i) (hl_ne i)) ∧ InfPrefixCompat u (tail i) := by
  have hpref_tail_u : List.infPrefix (tail i) u.length = (l i ++ u).take u.length := by
    have ht := congrArg (List.take u.length) (infPrefix_tail_eq_append htail hi_compat)
    rwa [List.infPrefix_take, Nat.min_eq_left (Nat.le_add_left _ _)] at ht
  have hlt_le : List.GenLexLe ord u ((l i ++ u).take u.length) := by
    have ht := infGenLexLe_genLexLe_infPrefix (infGenLexLt_infGenLexLe (hℓ_lt i hi1)) u.length
    rwa [hℓ_pref, hpref_tail_u] at ht
  have hpref_le : PrefixLe ord u ((l i).wordPow 1 ++ u) := by
    rwa [prefixLe_iff, List.wordPow_one, List.length_append,
      Nat.min_eq_left (Nat.le_add_left _ _), List.take_length]
  have hcompat_om := infPrefixCompat_periodicWord_of_infPrefixLe_of_prefixLe (hl_ne i) le_rfl
    (infPrefixLe_periodicWord_of_periodicWord_le (hl_ne i) hu_ne (hr_le_u i)) hpref_le
  refine ⟨hcompat_om, infPrefixCompat_iff.mpr ?_⟩
  have h2 := congrArg (List.take u.length)
    (infPrefix_periodicWord_add_of_infPrefixCompat (hl_ne i) hcompat_om)
  rw [List.infPrefix_take, Nat.min_eq_left (Nat.le_add_left _ _),
    infPrefixCompat_iff.mp hcompat_om] at h2
  exact hpref_tail_u.trans h2.symm

private lemma infPrepend_wordPow_tail {l : ℕ → List α} {u : List α}
    {ℓ : ℕ → α} {tail : ℕ → (ℕ → α)} (hℓ_eq : ℓ = infPrepend u (tail 1))
    (htail : ∀ r, tail r = infPrepend (l r) (tail (r + 1)))
    {s : ℕ} (hs1 : 1 ≤ s) (hagree : ∀ j, 1 ≤ j → j < s → l j = u) :
    ℓ = infPrepend (u.wordPow s) (tail s) := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · simpa only [Nat.zero_add, List.wordPow_one] using hℓ_eq
    · rw [ih hs_pos fun j hj1 hjs ↦ hagree j hj1 (Nat.lt_succ_of_lt hjs), htail s,
        hagree s hs_pos (Nat.lt_succ_self s), ← infPrepend_append, List.wordPow_succ']

private lemma not_hasInfGenLyndonSuffix_short_case {ord : ℕ → LinearOrder α}
    {l : ℕ → List α} (hl_lyn : ∀ r, List.IsGenLyndon ord (l r))
    {u : List α} (hu_ne : u ≠ []) (hu_suf : u <:+ l 0)
    {ℓ : ℕ → α} {tail : ℕ → (ℕ → α)} (hℓ_eq : ℓ = infPrepend u (tail 1))
    (htail : ∀ r, tail r = infPrepend (l r) (tail (r + 1)))
    (hℓ_lt : ∀ r, 1 ≤ r → InfiniteWord.InfGenLexLt ord ℓ (tail r))
    (hr_le_0 : ∀ r, InfiniteWord.InfGenLexLe ord
      (List.periodicWord (l r) (hl_lyn r).ne_nil)
      (List.periodicWord (l 0) (hl_lyn 0).ne_nil))
    (hr_le_u : ∀ r, InfiniteWord.InfGenLexLe ord
      (List.periodicWord (l r) (hl_lyn r).ne_nil) (List.periodicWord u hu_ne))
    (hk_ex : ∃ k : ℕ, 1 ≤ k ∧ (l k).length < u.length ∧ InfPrefixCompat u (tail (k + 1))) :
    False := by
  classical
  set hl_ne := fun r ↦ (hl_lyn r).ne_nil
  set k := Nat.find hk_ex; obtain ⟨hk1, hk_len, hk_compat⟩ := Nat.find_spec hk_ex
  have hℓ_pref : List.infPrefix ℓ u.length = u := by rw [hℓ_eq, infPrefix_infPrepend_self]
  have hback : ∀ d ≤ k - 1, InfPrefixCompat u (tail (k - d + 1)) := fun d ↦ by
    induction d with
    | zero => exact fun _ ↦ hk_compat
    | succ d ih =>
      intro hd; rw [show k - (d + 1) + 1 = k - d by omega]
      exact (infPrefixCompat_step_back hℓ_pref htail hℓ_lt hr_le_u (by omega) (ih (by omega))).2
  have hind : ∀ i, 1 ≤ i → i ≤ k →
      InfPrefixCompat u (List.periodicWord (l i) (hl_ne i)) ∧
        InfPrefixCompat u (tail (i + 1)) := fun i hi1 hik ↦ by
    have h := hback (k - i) (by omega); rw [show k - (k - i) = i by omega] at h
    exact ⟨(infPrefixCompat_step_back hℓ_pref htail hℓ_lt hr_le_u hi1 h).1, h⟩
  have hcomm : u ++ l 1 = l 1 ++ u := by
    have h1 := infGenLexLe_genLexLe_infPrefix
      (infGenLexLt_infGenLexLe (hℓ_lt 1 le_rfl)) (u.length + (l 1).length)
    rw [hℓ_eq, infPrefix_infPrepend_add, Nat.add_comm u.length (l 1).length,
      infPrefix_tail_eq_append htail (hind 1 le_rfl hk1).2] at h1
    conv_lhs at h1 => rw [htail 1, infPrefix_infPrepend_self]
    exact List.genLexLe_antisymm h1
      ((periodicWord_le_iff_genLexLe_append ord (hl_ne 1) hu_ne).mp (hr_le_u 1))
  obtain ⟨m, hm⟩ := isPowerOf_iff.mp (isPowerOf_of_isGenLyndon_of_commute (hl_lyn 1) hcomm.symm)
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hz ↦ hu_ne (hm.trans (by rw [hz, List.wordPow_zero]))
  have hom_eq : List.periodicWord u hu_ne = List.periodicWord (l 1) (hl_ne 1) :=
    (periodicWord_congr hm hu_ne (wordPow_ne_nil (hl_ne 1) hm1)).trans
      (periodicWord_wordPow (hl_ne 1) hm1)
  by_cases hu0 : u = l 0
  · have hex_diff : ∃ s : ℕ, 1 ≤ s ∧ l s ≠ u :=
      ⟨k, hk1, fun heq ↦ by rw [heq] at hk_len; omega⟩
    set s := Nat.find hex_diff; obtain ⟨hs1, hs_ne⟩ := Nat.find_spec hex_diff
    have hs_le_k : s ≤ k := Nat.find_min' hex_diff ⟨hk1, fun heq ↦ by rw [heq] at hk_len; omega⟩
    have hℓ_s := infPrepend_wordPow_tail hℓ_eq htail hs1 fun j hj1 hjs ↦ by
      by_contra hne; exact Nat.find_min hex_diff hjs ⟨hj1, hne⟩
    have hlt_om_tail : InfiniteWord.InfGenLexLt ord (List.periodicWord u hu_ne) (tail s) := by
      rw [← periodicWord_wordPow hu_ne hs1]
      exact (periodicWord_lt_iff_infPrepend_lt ord (wordPow_ne_nil hu_ne hs1) (tail s)).mpr
        (hℓ_s ▸ hℓ_lt s hs1)
    obtain ⟨hs_om, hs1_tail⟩ := hind s hs1 hs_le_k
    have hpref_u_eq :
        List.infPrefix (List.periodicWord u hu_ne) ((l s).length + u.length) = l s ++ u := by
      have h1 := infGenLexLe_genLexLe_infPrefix (hr_le_u s) ((l s).length + u.length)
      have h2 := infGenLexLe_genLexLe_infPrefix
        (infGenLexLt_infGenLexLe hlt_om_tail) ((l s).length + u.length)
      rw [infPrefix_periodicWord_add_of_infPrefixCompat (hl_ne s) hs_om] at h1
      rw [infPrefix_tail_eq_append htail hs1_tail] at h2
      exact List.genLexLe_antisymm h2 h1
    have hpref_ls : List.infPrefix (List.periodicWord u hu_ne) (l s).length = l s := by
      have ht := congrArg (List.take (l s).length) hpref_u_eq
      rwa [List.infPrefix_take, Nat.min_eq_left (Nat.le_add_right _ _), List.take_left] at ht
    have hcomm_us : u ++ l s = l s ++ u := by
      rw [← hpref_u_eq, Nat.add_comm (l s).length u.length,
        ← infPrepend_self_periodicWord u hu_ne, infPrefix_infPrepend_add, hpref_ls]
    obtain ⟨q, hq⟩ := isPowerOf_iff.mp
      (isPowerOf_of_isGenLyndon_of_commute (hu0 ▸ hl_lyn 0) hcomm_us)
    exact hs_ne (eq_one_and_eq_of_isPrimitive_eq_wordPow (hl_lyn s).isPrimitive hq).2.symm
  · have hlt_0u := periodicWord_lt_of_isSuffix_of_ne_of_isGenLyndon (hl_lyn 0) hu_ne hu_suf hu0
    rw [hom_eq] at hlt_0u; exact InfiniteWord.not_infGenLexLt_iff.mpr (hr_le_0 1) hlt_0u

private lemma not_hasInfGenLyndonSuffix_long_case {ord : ℕ → LinearOrder α}
    {l : ℕ → List α} (hl_lyn : ∀ r, List.IsGenLyndon ord (l r))
    {u : List α} (hu_ne : u ≠ [])
    {ℓ : ℕ → α} {tail : ℕ → (ℕ → α)} (hℓ_eq : ℓ = infPrepend u (tail 1))
    (htail : ∀ r, tail r = infPrepend (l r) (tail (r + 1)))
    (hconcat1 : InfiniteWord.ConcatStreamsTo (fun r ↦ l (1 + r)) (tail 1))
    (hℓ_lt : ∀ r, 1 ≤ r → InfiniteWord.InfGenLexLt ord ℓ (tail r))
    (hr_le_u : ∀ r, InfiniteWord.InfGenLexLe ord
      (List.periodicWord (l r) (hl_lyn r).ne_nil) (List.periodicWord u hu_ne))
    (hu_pref : ∀ r, 1 ≤ r → u <+: l r) :
    False := by
  classical
  set hl_ne := fun r ↦ (hl_lyn r).ne_nil
  have hex_diff : ∃ r : ℕ, 1 ≤ r ∧ l r ≠ u := by
    by_contra hno; push Not at hno
    rw [show (fun r ↦ l (1 + r)) = (fun _ : ℕ ↦ u) from funext fun r ↦ hno (1 + r) (by omega)]
      at hconcat1
    have hlt1 := hℓ_lt 1 le_rfl
    rw [hℓ_eq, concatStreamsTo_const_eq_periodicWord hu_ne hconcat1,
      infPrepend_self_periodicWord] at hlt1
    exact InfiniteWord.infGenLexLt_irrefl ord _ hlt1
  set s := Nat.find hex_diff; obtain ⟨hs1, hs_ne⟩ := Nat.find_spec hex_diff
  have hℓ_s : ℓ = infPrepend (u.wordPow s ++ l s) (tail (s + 1)) := by
    rw [infPrepend_append, ← htail s]
    exact infPrepend_wordPow_tail hℓ_eq htail hs1 fun j hj1 hjs ↦ by
      by_contra hne; exact Nat.find_min hex_diff hjs ⟨hj1, hne⟩
  have hpref_le : PrefixLe ord (u.wordPow s ++ l s) (l s) := by
    have ht := infGenLexLe_genLexLe_infPrefix (infGenLexLt_infGenLexLe (hℓ_lt s hs1)) (l s).length
    have hlen_le : (l s).length ≤ (u.wordPow s ++ l s).length := by
      rw [List.length_append]; exact Nat.le_add_left _ _
    rw [hℓ_s, infPrefix_infPrepend_of_le _ _ hlen_le, htail s, infPrefix_infPrepend_self] at ht
    rwa [prefixLe_iff, Nat.min_eq_right hlen_le, List.take_length]
  have hcompat_ls : InfPrefixCompat (l s) (List.periodicWord u hu_ne) :=
    infPrefixCompat_periodicWord_of_finPrefixLeInf_of_prefixLe hu_ne hs1
      (finPrefixLeInf_periodicWord_of_periodicWord_le (hl_ne s) hu_ne (hr_le_u s)) hpref_le
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu_ne
  set n := (l s).length / u.length; set r := (l s).length % u.length
  have hn1 : 1 ≤ n := Nat.div_pos (hu_pref s hs1).length_le hu_pos
  have hdiv : (l s).length = n * u.length + r :=
    (Nat.mul_comm u.length n ▸ Nat.div_add_mod (l s).length u.length).symm
  have hr_lt : r < u.length := Nat.mod_lt _ hu_pos
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hrz ↦ by
    have hc := infPrefixCompat_iff.mp hcompat_ls
    rw [show (l s).length = n * u.length by omega, infPrefix_periodicWord_mul hu_ne n] at hc
    exact hs_ne (eq_one_and_eq_of_isPrimitive_eq_wordPow (hl_lyn s).isPrimitive hc.symm).2.symm
  set b := (l s).drop (n * u.length)
  have htake_ls : (l s).take (n * u.length) = u.wordPow n := by
    have h1 := congrArg (List.take (n * u.length)) (infPrefixCompat_iff.mp hcompat_ls)
    rwa [List.infPrefix_take, Nat.min_eq_left (by omega),
      infPrefix_periodicWord_mul hu_ne n, eq_comm] at h1
  have hls_eq : l s = u.wordPow n ++ b :=
    (List.take_append_drop (n * u.length) (l s)).symm.trans (by rw [htake_ls])
  have hb_ne : b ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_drop, hdiv]; omega)
  have hb_pref : b <+: u := by
    have hc := infPrefixCompat_iff.mp hcompat_ls
    rw [hdiv, List.infPrefix_add, infPrefix_periodicWord_mul hu_ne n, ← infPrefix_infDrop,
      infDrop_periodicWord_mul u hu_ne n, infPrefix_periodicWord_of_le u hu_ne hr_lt.le] at hc
    exact List.append_cancel_left (hls_eq.symm.trans hc.symm) ▸ List.take_prefix r u
  set M := n * u.length + u.length + b.length
  have hpref_ℓ_M : List.infPrefix ℓ M = u.wordPow n ++ u ++ b := by
    have hpref_word : u.wordPow n ++ u ++ b <+: u.wordPow s ++ l s := by
      rw [hls_eq, ← List.append_assoc, ← List.wordPow_add,
        show s + n = (n + 1) + (s - 1) by omega, List.wordPow_add, List.append_assoc]
      cases hsm : s - 1 with
      | zero => rw [List.wordPow_succ']; simp [List.append_assoc]
      | succ s' =>
        rcases hb_pref with ⟨c, huc⟩; refine ⟨c ++ u.wordPow s' ++ b, ?_⟩
        rw [List.wordPow_succ' u n, List.wordPow_succ u s']; simp only [List.append_assoc]
        rw [← List.append_assoc b c, huc]
    exact (by simp [M, Nat.add_assoc] : (u.wordPow n ++ u ++ b).length = M) ▸ hℓ_s ▸
      infPrefixCompat_iff.mp (infPrefixCompat_infPrepend_of_isPrefix _ hpref_word)
  have hpref_tail_M : List.infPrefix (tail s) M = u.wordPow n ++ b ++ u := by
    have htail_s : tail s = infPrepend (u.wordPow n ++ b ++ l (s + 1)) (tail (s + 2)) := by
      rw [htail s, htail (s + 1), ← infPrepend_append, ← hls_eq]
    have hpref_u : u.wordPow n ++ b ++ u <+: u.wordPow n ++ b ++ l (s + 1) :=
      let ⟨c, hlc⟩ := hu_pref (s + 1) (by omega); ⟨c, by rw [← hlc, List.append_assoc]⟩
    exact (by simp [M]; omega : (u.wordPow n ++ b ++ u).length = M) ▸ htail_s ▸
      infPrefixCompat_iff.mp (infPrefixCompat_infPrepend_of_isPrefix _ hpref_u)
  have hcomm_ub : u ++ b = b ++ u := by
    have h1 := infGenLexLe_genLexLe_infPrefix (infGenLexLt_infGenLexLe (hℓ_lt s hs1)) M
    rw [hpref_ℓ_M, hpref_tail_M] at h1
    have hpref_om_ls :
        List.infPrefix (List.periodicWord (l s) (hl_ne s)) M = u.wordPow n ++ b ++ u := by
      have hM : M = (l s).length + u.length := by
        rw [hls_eq, List.length_append, List.length_wordPow]; omega
      rw [hM]; exact hls_eq ▸ infPrefix_periodicWord_add_of_infPrefixCompat (hl_ne s)
        (infPrepend_self_periodicWord (l s) (hl_ne s) ▸
          infPrefixCompat_infPrepend_of_isPrefix _ (hu_pref s hs1))
    have hpref_om_u : List.infPrefix (List.periodicWord u hu_ne) M = u.wordPow n ++ u ++ b := by
      rw [show M = (n + 1) * u.length + b.length by rw [Nat.succ_mul], List.infPrefix_add,
        infPrefix_periodicWord_mul hu_ne (n + 1), ← infPrefix_infDrop,
        infDrop_periodicWord_mul u hu_ne (n + 1), ← infPrepend_self_periodicWord u hu_ne,
        infPrefixCompat_iff.mp (infPrefixCompat_infPrepend_of_isPrefix _ hb_pref),
        List.wordPow_succ']
    have h2 := infGenLexLe_genLexLe_infPrefix (hr_le_u s) M
    rw [hpref_om_ls, hpref_om_u] at h2
    have heq := List.genLexLe_antisymm h1 h2
    rw [List.append_assoc, List.append_assoc] at heq; exact List.append_cancel_left heq
  obtain ⟨z, huz, hbz⟩ := commute_iff_exists_common_power.mp hcomm_ub
  obtain ⟨p, hp⟩ := isPowerOf_iff.mp huz; obtain ⟨q, hq⟩ := isPowerOf_iff.mp hbz
  refine not_isProperPower_of_isPrimitive (hl_lyn s).isPrimitive
    (isProperPower_iff.mpr ⟨z, p * n + q, ?_, by
      rw [hls_eq, hp, hq, ← List.wordPow_mul, ← List.wordPow_add]⟩)
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero fun h0 ↦ hu_ne (hp.trans (by rw [h0, List.wordPow_zero]))
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ hb_ne (hq.trans (by rw [h0, List.wordPow_zero]))
  have := Nat.mul_pos hp1 hn1; omega

/-- If a right-infinite word `w` admits an infinite nonincreasing generalized Lyndon factorization
`.infinite factors` with respect to `ord`, then `w` has no infinite generalized Lyndon suffix. -/
theorem not_hasInfGenLyndonSuffix_of_infinite {α : Type*} {ord : ℕ → LinearOrder α}
    {w : ℕ → α} {factors : ℕ → List α}
    (hf : InfiniteWord.IsNonincreasingGenLyndonFact ord w (.infinite factors)) :
    ¬ InfiniteWord.HasInfGenLyndonSuffix ord w := by
  intro hw; rw [InfiniteWord.hasInfGenLyndonSuffix_iff] at hw; rcases hw with ⟨K, hK⟩
  have hf_spec := InfiniteWord.isNonincreasingGenLyndonFact_infinite_iff.mp hf
  obtain ⟨m, hm_le, hm_lt⟩ := exists_concatStreamsTo_index_between hf_spec.1 K
  set l : ℕ → List α := fun r ↦ factors (m + r)
  set w' : ℕ → α := infDrop w ((List.range m).flatMap factors).length
  set hf' := isNonincreasingGenLyndonFact_infinite_infDrop hf m
  have hf'_spec := InfiniteWord.isNonincreasingGenLyndonFact_infinite_iff.mp hf'
  set k₀ := K - ((List.range m).flatMap factors).length
  set ℓ : ℕ → α := infDrop w K
  have hℓ_drop : ℓ = infDrop w' k₀ := by
    have hK_eq : K = ((List.range m).flatMap factors).length + k₀ := by omega
    simp only [ℓ, w', hK_eq, infDrop_add]
  have hk₀_lt : k₀ < (l 0).length := by
    have hl0 := congrArg List.length (flatMap_range_succ factors m)
    rw [List.length_append] at hl0; change k₀ < (factors (m + 0)).length; rw [Nat.add_zero]; omega
  set u : List α := (l 0).drop k₀
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by simp only [u, List.length_drop]; omega)
  have hu_suf : u <:+ l 0 := List.drop_suffix k₀ (l 0)
  set tail : ℕ → (ℕ → α) := fun r ↦ infDrop w' ((List.range r).flatMap l).length
  have htail : ∀ r, tail r = infPrepend (l r) (tail (r + 1)) :=
    fun r ↦ infDrop_concatStreamsTo_eq_infPrepend hf'_spec.1 r
  have hℓ_eq : ℓ = infPrepend u (tail 1) := by
    have hw'0 : w' = infPrepend (l 0) (tail 1) := by
      simpa only [tail, List.range_zero, List.flatMap_nil, List.length_nil, infDrop_zero,
        Nat.zero_add] using infDrop_concatStreamsTo_eq_infPrepend hf'_spec.1 0
    rw [hℓ_drop, hw'0, infDrop_infPrepend_of_le (l 0) (tail 1) hk₀_lt.le]
  have hℓ_lt : ∀ r, 1 ≤ r → InfiniteWord.InfGenLexLt ord ℓ (tail r) := fun r hr1 ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr1
    have hlen_l0 : (l 0).length ≤ ((List.range (1 + d)).flatMap l).length := by
      rw [length_flatMap_range_add]; simp
    have hdrop : infDrop ℓ (((List.range (1 + d)).flatMap l).length - k₀) = tail (1 + d) := by
      rw [hℓ_drop, infDrop_add, show k₀ + (((List.range (1 + d)).flatMap l).length - k₀) =
        ((List.range (1 + d)).flatMap l).length by omega]
    rw [← hdrop]; exact InfiniteWord.isInfGenLyndon_iff.mp hK _ (by omega)
  have hl_lyn : ∀ r, List.IsGenLyndon ord (l r) := hf'_spec.2.1
  set hl_ne := fun r ↦ (hl_lyn r).ne_nil
  have hr_le_0 : ∀ r, InfiniteWord.InfGenLexLe ord
      (List.periodicWord (l r) (hl_ne r)) (List.periodicWord (l 0) (hl_ne 0)) :=
    fun r ↦ periodicWord_ge_of_isNonincreasingGenLyndonFact_le hf'
      (Nat.zero_le r) (hl_ne 0) (hl_ne r)
  have hr_le_u : ∀ r, InfiniteWord.InfGenLexLe ord
      (List.periodicWord (l r) (hl_ne r)) (List.periodicWord u hu_ne) :=
    fun r ↦ InfiniteWord.infGenLexLe_trans (hr_le_0 r)
      (periodicWord_le_of_isSuffix_of_isGenLyndon (hl_lyn 0) hu_ne hu_suf)
  have hcompat : ∀ r, 1 ≤ r → PrefixCompat u (l r) := fun r hr1 ↦ by
    refine prefixCompat_iff_prefixLe_and_prefixLe.mpr
      ⟨?_, prefixLe_of_periodicWord_le (hl_ne r) hu_ne (hr_le_u r)⟩
    rw [prefixLe_iff]
    have ht := infGenLexLe_genLexLe_infPrefix
      (infGenLexLt_infGenLexLe (hℓ_lt r hr1)) (min u.length (l r).length)
    rwa [hℓ_eq, infPrefix_infPrepend_of_le u (tail 1) (Nat.min_le_left _ _), htail r,
      infPrefix_infPrepend_of_le (l r) (tail (r + 1)) (Nat.min_le_right _ _)] at ht
  by_cases hshort : ∃ r : ℕ, 1 ≤ r ∧ (l r).length < u.length
  · by_cases hunb : ∀ N : ℕ, ∃ r ≥ N, 1 ≤ r ∧ (l r).length < u.length
    · obtain ⟨_, _, hm'⟩ := exists_val_unbounded_of_lt u.length hunb (fun _ h ↦ h.2)
      obtain ⟨a, _, ⟨ha1, ha_lt⟩, ha_len⟩ := hm' 1
      set p := l a; have hp_ne : p ≠ [] := hl_ne a
      have hp_pref : p <+: u := (hcompat a ha1).symm.isPrefix_of_length_le ha_lt.le
      have halways : ∀ N : ℕ, ∃ b ≥ N, l b = p := fun N ↦ by
        obtain ⟨b, hb_ge, ⟨hb1, hb_lt⟩, hb_len⟩ := hm' N
        exact ⟨b, hb_ge, (List.prefix_iff_eq_take.mp
          ((hcompat b hb1).symm.isPrefix_of_length_le hb_lt.le)).trans
          (by rw [hb_len, ← ha_len]; exact (List.prefix_iff_eq_take.mp hp_pref).symm)⟩
      have hconst : ∀ c, a ≤ c → l c = p := fun c hac ↦ by
        obtain ⟨b, hbc, hbp⟩ := halways c
        have hle1 := periodicWord_ge_of_isNonincreasingGenLyndonFact_le hf' hbc (hl_ne c) (hl_ne b)
        rw [periodicWord_congr hbp (hl_ne b) hp_ne] at hle1
        exact eq_of_isGenLyndon_of_periodicWord_eq (hl_lyn c) (hl_lyn a)
          (InfiniteWord.infGenLexLe_antisymm
            (periodicWord_ge_of_isNonincreasingGenLyndonFact_le hf' hac (hl_ne a) (hl_ne c)) hle1)
      have htail_a : tail a = List.periodicWord p hp_ne := by
        have hc := concatStreamsTo_infDrop hf'_spec.1 a
        rw [show (fun r ↦ l (a + r)) = (fun _ : ℕ ↦ p) from
          funext fun r ↦ hconst (a + r) (Nat.le_add_right a r)] at hc
        exact concatStreamsTo_const_eq_periodicWord hp_ne hc
      have htail_a1 : tail (a + 1) = List.periodicWord p hp_ne :=
        (infPrepend_right_inj p).mp <| by rw [← htail a, htail_a, infPrepend_self_periodicWord]
      have hfin_le : FinPrefixLeInf ord u (List.periodicWord p hp_ne) := by
        rw [finPrefixLeInf_iff, ← htail_a]
        have ht := infGenLexLe_genLexLe_infPrefix (infGenLexLt_infGenLexLe (hℓ_lt a ha1)) u.length
        rwa [hℓ_eq, infPrefix_infPrepend_self] at ht
      exact not_hasInfGenLyndonSuffix_short_case hl_lyn hu_ne hu_suf hℓ_eq htail hℓ_lt hr_le_0
        hr_le_u ⟨a, ha1, ha_lt, htail_a1 ▸ infPrefixCompat_iff_infPrefixLe_and_finPrefixLeInf.mpr
          ⟨infPrefixLe_periodicWord_of_periodicWord_le hp_ne hu_ne (hr_le_u a), hfin_le⟩⟩
    · push Not at hunb; obtain ⟨B, hB⟩ := hunb; obtain ⟨r₀, _, _⟩ := hshort
      set B₀ := max B (r₀ + 1)
      have hex_d : ∃ d : ℕ, d < B₀ ∧ 1 ≤ B₀ - d ∧ (l (B₀ - d)).length < u.length :=
        ⟨B₀ - r₀, by omega, by omega, by rwa [show B₀ - (B₀ - r₀) = r₀ by omega]⟩
      set d := Nat.find hex_d; obtain ⟨_, hd_ge1, hk_lt⟩ := Nat.find_spec hex_d; set k := B₀ - d
      have hk_max : ∀ r : ℕ, k < r → 1 ≤ r → u.length ≤ (l r).length := fun r hkr hr1 ↦ by
        by_cases hrB : B₀ ≤ r
        · exact hB r (le_trans (le_max_left B (r₀ + 1)) hrB) hr1
        · have hnot := Nat.find_min hex_d (show B₀ - r < d by omega); push Not at hnot
          rw [show B₀ - (B₀ - r) = r by omega] at hnot; exact hnot (by omega) hr1
      exact not_hasInfGenLyndonSuffix_short_case hl_lyn hu_ne hu_suf hℓ_eq htail hℓ_lt hr_le_0
        hr_le_u ⟨k, hd_ge1, hk_lt, by
          rw [htail (k + 1)]; exact infPrefixCompat_infPrepend_of_isPrefix _ ((hcompat (k + 1)
            (by omega)).isPrefix_of_length_le (hk_max (k + 1) (Nat.lt_succ_self k) (by omega)))⟩
  · push Not at hshort
    exact not_hasInfGenLyndonSuffix_long_case hl_lyn hu_ne hℓ_eq htail
      (concatStreamsTo_infDrop hf'_spec.1 1) hℓ_lt hr_le_u
      fun r hr1 ↦ (hcompat r hr1).isPrefix_of_length_le (hshort r hr1)

/-- Flat alias for `not_hasInfGenLyndonSuffix_of_infinite`. -/
theorem not_hasInfGenLyndonSuffix_of_isNonincreasingGenLyndonFact_infinite {α : Type*}
    {ord : ℕ → LinearOrder α} {w : ℕ → α} {factors : ℕ → List α}
    (hf : InfiniteWord.IsNonincreasingGenLyndonFact ord w (.infinite factors)) :
    ¬ InfiniteWord.HasInfGenLyndonSuffix ord w :=
  not_hasInfGenLyndonSuffix_of_infinite hf

end TheoremOne

/-! ### 3. Existence, Uniqueness, and First-Suffix Characterization -/

section TheoremThree
variable {α : Type*}

private def infPrependCandRel (ord : ℕ → LinearOrder α) (ℓ : ℕ → α)
    (s₁ s₂ : {s : List α // s ≠ []}) : Prop :=
  InfiniteWord.InfGenLexLt ord (infPrepend s₁.1 ℓ) (infPrepend s₂.1 ℓ) ∨
    (infPrepend s₁.1 ℓ = infPrepend s₂.1 ℓ ∧ s₁.1.length ≤ s₂.1.length)

private lemma infPrependCandRel_trans {ord : ℕ → LinearOrder α} {ℓ : ℕ → α}
    {s₁ s₂ s₃ : {s : List α // s ≠ []}}
    (h12 : infPrependCandRel ord ℓ s₁ s₂) (h23 : infPrependCandRel ord ℓ s₂ s₃) :
    infPrependCandRel ord ℓ s₁ s₃ := by
  rcases h12 with h12 | ⟨heq12, hl12⟩ <;> rcases h23 with h23 | ⟨heq23, hl23⟩
  · exact Or.inl (InfiniteWord.infGenLexLt_trans h12 h23)
  · exact Or.inl (heq23 ▸ h12)
  · exact Or.inl (heq12.symm ▸ h23)
  · exact Or.inr ⟨heq12.trans heq23, hl12.trans hl23⟩

private lemma exists_min_infPrependCandRel (ord : ℕ → LinearOrder α) (ℓ : ℕ → α) :
    ∀ {xs : List {s : List α // s ≠ []}}, xs ≠ [] →
      ∃ m ∈ xs, ∀ x ∈ xs, infPrependCandRel ord ℓ m x
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_singleton_self x, fun y hy ↦ by
      rw [List.mem_singleton.mp hy]; exact Or.inr ⟨rfl, le_rfl⟩⟩
  | a :: b :: xs, _ => by
    obtain ⟨m, hm_mem, hm_le⟩ := exists_min_infPrependCandRel ord ℓ (List.cons_ne_nil b xs)
    rcases InfiniteWord.infGenLexLt_trichotomy ord (infPrepend a.1 ℓ) (infPrepend m.1 ℓ) with
      hlt | heq | hgt
    · exact ⟨a, List.mem_cons_self, fun x hx ↦ (List.mem_cons.mp hx).elim
        (· ▸ Or.inr ⟨rfl, le_rfl⟩) (infPrependCandRel_trans (Or.inl hlt) ∘ hm_le x)⟩
    · rcases le_total a.1.length m.1.length with hle | hge
      · exact ⟨a, List.mem_cons_self, fun x hx ↦ (List.mem_cons.mp hx).elim
          (· ▸ Or.inr ⟨rfl, le_rfl⟩) (infPrependCandRel_trans (Or.inr ⟨heq, hle⟩) ∘ hm_le x)⟩
      · exact ⟨m, List.mem_cons_of_mem a hm_mem, fun x hx ↦
          (List.mem_cons.mp hx).elim (· ▸ Or.inr ⟨heq.symm, hge⟩) (hm_le x)⟩
    · exact ⟨m, List.mem_cons_of_mem a hm_mem, fun x hx ↦
        (List.mem_cons.mp hx).elim (· ▸ Or.inl hgt) (hm_le x)⟩

private lemma exists_isInfGenLyndon_suffix_prepend {ord : ℕ → LinearOrder α} {l : List α}
    (hl : l ≠ []) {ℓ : ℕ → α} (hℓ : InfiniteWord.IsInfGenLyndon ord ℓ)
    (hlt : InfiniteWord.InfGenLexLt ord (infPrepend l ℓ) ℓ) :
    ∃ s : List α, s ≠ [] ∧ s <:+ l ∧ InfiniteWord.IsInfGenLyndon ord (infPrepend s ℓ) := by
  let cands : List {s : List α // s ≠ []} :=
    (List.range l.length).attach.map fun ⟨k, hk⟩ ↦ ⟨l.drop k, List.ne_nil_of_length_pos
      (by rw [List.length_drop]; have := List.mem_range.mp hk; omega)⟩
  obtain ⟨⟨s, hs_ne⟩, hs_mem, hs_min⟩ :=
    exists_min_infPrependCandRel ord ℓ (by simp [cands, hl] : cands ≠ [])
  rcases List.mem_map.mp hs_mem with ⟨⟨k₀, _⟩, _, hsk⟩
  have hs_eq : l.drop k₀ = s := congrArg Subtype.val hsk
  have hs_suf : s <:+ l := hs_eq ▸ List.drop_suffix k₀ l
  have mem_cands : ∀ {t : List α} (ht : t ≠ []), t <:+ l → ⟨t, ht⟩ ∈ cands := by
    intro t ht ⟨p, hp⟩
    have hp_lt : p.length < l.length := by
      have hlen := congrArg List.length hp
      have := List.length_pos_of_ne_nil ht; simp only [List.length_append] at hlen; omega
    exact List.mem_map.mpr ⟨⟨p.length, List.mem_range.mpr hp_lt⟩, List.mem_attach _ _,
      Subtype.ext (show l.drop p.length = t by conv_lhs => rw [← hp]; exact List.drop_left)⟩
  have hs_le_l : InfiniteWord.InfGenLexLe ord (infPrepend s ℓ) (infPrepend l ℓ) :=
    (hs_min ⟨l, hl⟩ (mem_cands hl List.suffix_rfl)).elim
      infGenLexLt_infGenLexLe (fun h ↦ InfiniteWord.infGenLexLe_iff.mpr (Or.inl h.1))
  have hs_lt_ℓ := infGenLexLt_of_infGenLexLe_of_infGenLexLt hs_le_l hlt
  refine ⟨s, hs_ne, hs_suf, InfiniteWord.isInfGenLyndon_iff.mpr fun j hj ↦ ?_⟩
  rw [← infDrop_def]
  rcases lt_trichotomy j s.length with hjs | rfl | hsj
  · set s' := s.drop j
    have hs'_ne : s' ≠ [] :=
      List.ne_nil_of_length_pos (by simp only [s', List.length_drop]; omega)
    rw [infDrop_infPrepend_of_le s ℓ hjs.le]
    rcases hs_min ⟨s', hs'_ne⟩ (mem_cands hs'_ne ((List.drop_suffix j s).trans hs_suf)) with
      hlt' | ⟨_, hlen'⟩
    · exact hlt'
    · dsimp only at hlen'; simp only [s', List.length_drop] at hlen'; omega
  · rwa [infDrop_infPrepend_self]
  · have hdrop_eq : infDrop (infPrepend s ℓ) j = infDrop ℓ (j - s.length) := by
      conv_lhs => rw [← show s.length + (j - s.length) = j by omega, infDrop_infPrepend_add]
    rw [hdrop_eq, infDrop_def]
    exact InfiniteWord.infGenLexLt_trans hs_lt_ℓ
      (InfiniteWord.isInfGenLyndon_iff.mp hℓ (j - s.length) (by omega))

/-- **First-suffix characterization**: in any finite nonincreasing generalized Lyndon
factorization `.finite init last` of a right-infinite word `w`, `last` equals
`infDrop w init.flatten.length`, `init.flatten.length` is the least index `k` such that
`InfiniteWord.IsInfGenLyndon ord (infDrop w k)`, and `init` is
`finGenLyndonFact ord (List.infPrefix w init.flatten.length)`. -/
theorem isNonincreasingGenLyndonFact_finite_eq_first_suffix {α : Type*}
    {ord : ℕ → LinearOrder α} {w : ℕ → α} {init : List (List α)} {last : ℕ → α}
    (hf : InfiniteWord.IsNonincreasingGenLyndonFact ord w (.finite init last)) :
    InfiniteWord.IsInfGenLyndon ord (infDrop w init.flatten.length) ∧
      (∀ j < init.flatten.length, ¬ InfiniteWord.IsInfGenLyndon ord (infDrop w j)) ∧
      last = infDrop w init.flatten.length ∧
      init = finGenLyndonFact ord (List.infPrefix w init.flatten.length) := by
  rw [InfiniteWord.isNonincreasingGenLyndonFact_finite_iff, ← infDrop_def] at hf
  rcases hf with ⟨hpref_eq, hlast_eq, hinit_fact, hlast_lyn, hbridge⟩
  have hw : w = infPrepend init.flatten last :=
    (eq_infPrepend_infPrefix_infDrop w init.flatten.length).trans (by rw [hpref_eq, hlast_eq])
  refine ⟨hlast_eq ▸ hlast_lyn, fun j hj hdrop_lyn ↦ ?_, hlast_eq.symm, ?_⟩
  · have hinit_ne : init ≠ [] := fun h0 ↦ by
      rw [h0, List.flatten_nil, List.length_nil] at hj; omega
    have hlast_ne := (((List.isFinGenLyndonFact_def _ _ _).mp hinit_fact).2.1 _
      (List.getLast_mem hinit_ne)).ne_nil
    set s := init.flatten.drop j
    have hs_ne : s ≠ [] := List.ne_nil_of_length_pos (by simp only [s, List.length_drop]; omega)
    have hle_last : InfiniteWord.InfGenLexLe ord last (List.periodicWord s hs_ne) :=
      InfiniteWord.infGenLexLe_trans (hbridge hinit_ne hlast_ne)
        (periodicWord_getLast_le_of_isSuffix_of_isFinGenLyndonFact hinit_fact hinit_ne hs_ne
          (List.drop_suffix j _) hlast_ne)
    have hlt_prep : InfiniteWord.InfGenLexLt ord (infPrepend s last) last := by
      have h := InfiniteWord.isInfGenLyndon_iff.mp hdrop_lyn s.length
        (List.length_pos_of_ne_nil hs_ne)
      rw [← infDrop_def] at h
      rwa [hw, infDrop_infPrepend_of_le init.flatten last hj.le, infDrop_infPrepend_self] at h
    exact InfiniteWord.not_infGenLexLt_iff.mpr
      ((periodicWord_ge_iff_infPrepend_ge ord hs_ne last).mp hle_last) hlt_prep
  · rw [hpref_eq]; exact eq_finGenLyndonFact_of_isFinGenLyndonFact hinit_fact

/-- Explicit first-suffix existence and uniqueness: for any `w` satisfying
`InfiniteWord.HasInfGenLyndonSuffix ord w`, the unique nonincreasing generalized Lyndon
factorization of `w` is `.finite (finGenLyndonFact ord (List.infPrefix w k)) (infDrop w k)` where
`k` is the least index with `InfiniteWord.IsInfGenLyndon ord (infDrop w k)`. -/
theorem exists_first_suffix_isNonincreasingGenLyndonFact {α : Type*}
    (ord : ℕ → LinearOrder α) {w : ℕ → α} (hw : InfiniteWord.HasInfGenLyndonSuffix ord w) :
    ∃ k : ℕ,
      InfiniteWord.IsInfGenLyndon ord (infDrop w k) ∧
      (∀ j < k, ¬ InfiniteWord.IsInfGenLyndon ord (infDrop w j)) ∧
      InfiniteWord.IsNonincreasingGenLyndonFact ord w
        (.finite (finGenLyndonFact ord (List.infPrefix w k)) (infDrop w k)) ∧
      ∀ f : InfiniteWord.InfWordFactorization α,
        InfiniteWord.IsNonincreasingGenLyndonFact ord w f →
        f = .finite (finGenLyndonFact ord (List.infPrefix w k)) (infDrop w k) := by
  classical
  have hw' := InfiniteWord.hasInfGenLyndonSuffix_iff.mp hw
  set k := Nat.find hw'
  have hk_lyn : InfiniteWord.IsInfGenLyndon ord (infDrop w k) := Nat.find_spec hw'
  have hk_min : ∀ j < k, ¬ InfiniteWord.IsInfGenLyndon ord (infDrop w j) :=
    fun j hj ↦ Nat.find_min hw' hj
  set v := List.infPrefix w k; set last := infDrop w k; set init := finGenLyndonFact ord v
  have hflat : init.flatten = v := flatten_finGenLyndonFact ord v
  have hfact : InfiniteWord.IsNonincreasingGenLyndonFact ord w (.finite init last) := by
    rw [InfiniteWord.isNonincreasingGenLyndonFact_finite_iff, ← infDrop_def]
    refine ⟨by rw [hflat, List.length_infPrefix], by rw [hflat, List.length_infPrefix],
      hflat.symm ▸ finGenLyndonFact_spec ord v, hk_lyn, fun hinit_ne hl_ne ↦ ?_⟩
    by_contra hnot_le
    obtain ⟨s, hs_ne, ⟨p, hp⟩, hs_lyn⟩ := exists_isInfGenLyndon_suffix_prepend hl_ne hk_lyn
      ((periodicWord_lt_iff_infPrepend_lt ord hl_ne last).mp
        (InfiniteWord.not_infGenLexLe_iff.mp hnot_le))
    have hflat_split : init.dropLast.flatten ++ init.getLast hinit_ne = init.flatten := by
      conv_rhs => rw [← List.dropLast_append_getLast hinit_ne]
      simp only [List.flatten_append, List.flatten_singleton]
    have hv_eq : init.dropLast.flatten ++ p ++ s = v := by
      rw [List.append_assoc, hp, hflat_split, hflat]
    set k' := (init.dropLast.flatten ++ p).length
    have hk'_lt : k' < k := by
      have := List.length_pos_of_ne_nil hs_ne; have hlen := congrArg List.length hv_eq
      rw [List.length_append, List.length_infPrefix] at hlen; omega
    have hdrop_k' : infDrop w k' = infPrepend s last := by
      have hv_eq' : List.infPrefix w k = init.dropLast.flatten ++ p ++ s := hv_eq.symm
      conv_lhs => rw [eq_infPrepend_infPrefix_infDrop w k, hv_eq', infPrepend_append]
      exact infDrop_infPrepend_self _ _
    exact hk_min k' hk'_lt (hdrop_k' ▸ hs_lyn)
  refine ⟨k, hk_lyn, hk_min, hfact, fun f hf ↦ ?_⟩
  cases f with
  | infinite factors => exact absurd hw (not_hasInfGenLyndonSuffix_of_infinite hf)
  | finite init' last' =>
    obtain ⟨hdrop_lyn, hdrop_min, hlast_eq, hinit_eq⟩ :=
      isNonincreasingGenLyndonFact_finite_eq_first_suffix hf
    have hlen_eq : init'.flatten.length = k := le_antisymm
      (by by_contra hgt; exact hdrop_min k (Nat.lt_of_not_ge hgt) hk_lyn)
      (Nat.find_min' hw' hdrop_lyn)
    rw [hinit_eq, hlast_eq, hlen_eq]

/-- **Existence and uniqueness of nonincreasing generalized Lyndon factorizations**: every
right-infinite word `w` having an infinite generalized Lyndon suffix admits a unique
nonincreasing generalized Lyndon factorization in `InfiniteWord.InfWordFactorization α`. -/
theorem existsUnique_isNonincreasingGenLyndonFact_of_hasInfGenLyndonSuffix {α : Type*}
    (ord : ℕ → LinearOrder α) {w : ℕ → α} (hw : InfiniteWord.HasInfGenLyndonSuffix ord w) :
    ∃! f : InfiniteWord.InfWordFactorization α, InfiniteWord.IsNonincreasingGenLyndonFact ord w f :=
  let ⟨_, _, _, hfact, huniq⟩ := exists_first_suffix_isNonincreasingGenLyndonFact ord hw
  ⟨_, hfact, huniq⟩

/-- **Explicit finite existence and uniqueness**: every right-infinite word `w` having an
infinite generalized Lyndon suffix admits a unique finite nonincreasing generalized Lyndon
factorization `(init, last)`. -/
theorem existsUnique_finite_isNonincreasingGenLyndonFact_of_hasInfGenLyndonSuffix {α : Type*}
    (ord : ℕ → LinearOrder α) {w : ℕ → α} (hw : InfiniteWord.HasInfGenLyndonSuffix ord w) :
    ∃! p : List (List α) × (ℕ → α),
      InfiniteWord.IsNonincreasingGenLyndonFact ord w (.finite p.1 p.2) :=
  let ⟨k, _, _, hfact, huniq⟩ := exists_first_suffix_isNonincreasingGenLyndonFact ord hw
  ⟨(finGenLyndonFact ord (List.infPrefix w k), infDrop w k), hfact, fun p hp ↦
    let heq := InfiniteWord.InfWordFactorization.finite.inj (huniq (.finite p.1 p.2) hp)
    Prod.ext heq.1 heq.2⟩

/-- Characterization of `InfiniteWord.HasInfGenLyndonSuffix`: a right-infinite word `w` has an
infinite generalized Lyndon suffix if and only if it admits a finite nonincreasing generalized
Lyndon factorization. -/
theorem hasInfGenLyndonSuffix_iff_exists_finite_isNonincreasingGenLyndonFact {α : Type*}
    (ord : ℕ → LinearOrder α) {w : ℕ → α} :
    InfiniteWord.HasInfGenLyndonSuffix ord w ↔
      ∃ (init : List (List α)) (last : ℕ → α),
        InfiniteWord.IsNonincreasingGenLyndonFact ord w (.finite init last) :=
  ⟨fun hw ↦ let ⟨p, hp, _⟩ :=
      existsUnique_finite_isNonincreasingGenLyndonFact_of_hasInfGenLyndonSuffix ord hw
    ⟨p.1, p.2, hp⟩, fun ⟨_, _, hf⟩ ↦ hf.hasInfGenLyndonSuffix_of_finite⟩

/-- No right-infinite word with an infinite generalized Lyndon suffix can admit an infinite
nonincreasing generalized Lyndon factorization. -/
theorem not_exists_infinite_isNonincreasingGenLyndonFact_of_hasInfGenLyndonSuffix {α : Type*}
    (ord : ℕ → LinearOrder α) {w : ℕ → α} (hw : InfiniteWord.HasInfGenLyndonSuffix ord w)
    (factors : ℕ → List α) :
    ¬ InfiniteWord.IsNonincreasingGenLyndonFact ord w (.infinite factors) :=
  fun hf ↦ not_hasInfGenLyndonSuffix_of_infinite hf hw

/-- An infinite generalized Lyndon word `w` satisfies
`InfiniteWord.IsNonincreasingGenLyndonFact ord w (.finite [] w)`. -/
theorem isNonincreasingGenLyndonFact_of_isInfGenLyndon {α : Type*} {ord : ℕ → LinearOrder α}
    {w : ℕ → α} (hw : InfiniteWord.IsInfGenLyndon ord w) :
    InfiniteWord.IsNonincreasingGenLyndonFact ord w (.finite [] w) := by
  rw [InfiniteWord.isNonincreasingGenLyndonFact_finite_iff]
  exact ⟨by simp, by simp, List.isFinGenLyndonFact_nil ord, hw, fun h ↦ absurd rfl h⟩

/-- Any nonincreasing generalized Lyndon factorization of an infinite generalized Lyndon word
`w` equals `.finite [] w`. -/
theorem eq_finite_nil_of_isNonincreasingGenLyndonFact_of_isInfGenLyndon {α : Type*}
    {ord : ℕ → LinearOrder α} {w : ℕ → α} (hw : InfiniteWord.IsInfGenLyndon ord w)
    {f : InfiniteWord.InfWordFactorization α}
    (hf : InfiniteWord.IsNonincreasingGenLyndonFact ord w f) :
    f = .finite [] w := by
  obtain ⟨_, _, _, _, huniq⟩ :=
    exists_first_suffix_isNonincreasingGenLyndonFact ord hw.hasInfGenLyndonSuffix
  exact (huniq f hf).trans
    (huniq (.finite [] w) (isNonincreasingGenLyndonFact_of_isInfGenLyndon hw)).symm

/-- Every infinite generalized Lyndon word admits a unique nonincreasing generalized Lyndon
factorization, namely `.finite [] w`. -/
theorem existsUnique_isNonincreasingGenLyndonFact_of_isInfGenLyndon {α : Type*}
    {ord : ℕ → LinearOrder α} {w : ℕ → α} (hw : InfiniteWord.IsInfGenLyndon ord w) :
    ∃! f : InfiniteWord.InfWordFactorization α, InfiniteWord.IsNonincreasingGenLyndonFact ord w f :=
  ⟨.finite [] w, isNonincreasingGenLyndonFact_of_isInfGenLyndon hw,
    fun _ hf ↦ eq_finite_nil_of_isNonincreasingGenLyndonFact_of_isInfGenLyndon hw hf⟩

end TheoremThree

/-! ### 4. Concrete Finite-Factorization Witness -/

section Witness

/-- Under `List.stdLexOrder` on `Bool`, `infCons true (infCons false (fun _ ↦ true))` has unique
nonincreasing generalized Lyndon factorization `.finite [[true]] (infCons false (fun _ ↦ true))`,
with first generalized Lyndon suffix at index `1`. -/
theorem unique_finite_fact_stdLexOrder_one_zero_ones :
    let ell : ℕ → Bool := infCons false (fun _ ↦ true)
    let w : ℕ → Bool := infCons true ell
    InfiniteWord.IsNonincreasingGenLyndonFact List.stdLexOrder w (.finite [[true]] ell) ∧
      (∀ j < 1, ¬ InfiniteWord.IsInfGenLyndon List.stdLexOrder (infDrop w j)) ∧
      ∀ f : InfiniteWord.InfWordFactorization Bool,
        InfiniteWord.IsNonincreasingGenLyndonFact List.stdLexOrder w f →
          f = .finite [[true]] ell := by
  intro ell w
  have hℓ : InfiniteWord.IsInfGenLyndon List.stdLexOrder ell :=
    (funext fun n ↦ by cases n <;> rfl : (fun n : ℕ ↦ decide (0 < n)) = ell) ▸
      InfiniteWord.isInfGenLyndon_stdLexOrder_zero_ones
  have hdrop1 : (fun i ↦ w ([[true]].flatten.length + i)) = ell :=
    funext fun i ↦ by rw [List.flatten_singleton, List.length_singleton, Nat.add_comm]; rfl
  have hfact :
      InfiniteWord.IsNonincreasingGenLyndonFact List.stdLexOrder w (.finite [[true]] ell) := by
    rw [InfiniteWord.isNonincreasingGenLyndonFact_finite_iff]
    refine ⟨by decide, hdrop1,
      List.isFinGenLyndonFact_singleton.mpr (List.isGenLyndon_singleton List.stdLexOrder true),
      hℓ, fun _ hl ↦ ?_⟩
    rw [InfiniteWord.infGenLexLe_iff, InfiniteWord.infGenLexLt_iff]
    refine Or.inr ⟨0, rfl, ?_⟩
    change List.posLt List.stdLexOrder 0 (infCons false (fun _ ↦ true) 0)
      (List.periodicWord ([[true]].getLast _) _ 0)
    rw [List.posLt_stdLexOrder_iff, infCons_zero,
      periodicWord_congr (List.getLast_singleton _) _ (List.cons_ne_nil true []),
      List.periodicWord_of_lt _ _ Nat.zero_lt_one]
    decide
  obtain ⟨_, hmin, _, _⟩ := isNonincreasingGenLyndonFact_finite_eq_first_suffix hfact
  refine ⟨hfact, by simpa only [List.flatten_singleton, List.length_singleton] using hmin,
    fun f hf ↦ ?_⟩
  obtain ⟨_, _, _, _, huniq⟩ := exists_first_suffix_isNonincreasingGenLyndonFact List.stdLexOrder
    hfact.hasInfGenLyndonSuffix_of_finite
  exact (huniq f hf).trans (huniq (.finite [[true]] ell) hfact).symm

end Witness

end Papers.arxiv_1905_04746
