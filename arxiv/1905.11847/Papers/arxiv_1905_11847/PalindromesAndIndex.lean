module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pamela Fleischmann, Mitja Kulczynski, Dirk
   Nowotka, "On Collapsing Prefix Normal Words", arXiv:1905.11847 (v2),
   https://arxiv.org/abs/1905.11847. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1905_11847.CollapseBand

/-!
# Prefix-Normal Palindromes, Quotient Index Bounds, and Concatenations (`arXiv:1905.11847v2`)

This module formalizes the palindrome example from Section 3 (`least.tex:130-137`) and the final
part of Section 4 (`recursiveconstr.tex:331-397`) of Fleischmann, Kulczynski, Nowotka, and Poulsen
(`arXiv:1905.11847v2`):
- Section 3 example: `11011 ∈ NPal(5)` satisfies `f_w = \overline{f}_w^R`, while
  `101101 ∈ Pal(6) \ NPal(6)` does not,
- Lemma `\ref{notpal}`: if `w ∈ NPal(n) \ {1^n}`, then `1w` is not LR and `w1` is LR,
- Remark `\ref{palupperbound}`: counterexamples (`n = 1..4`) to `2ℓ - npal(n)` and repaired upper
  bounds `2ℓ - npal(n) + 1` and `2ℓ - 1`,
- Theorem `\ref{palcol}`: `1w1 ∈ NPal(n + 1)` for `w ∈ NPal(n - 1)`, the lower bound
  `ℓ + npal(n - 1) ≤ |Σ^{n+1}/≡_{n+1}|`, the `n = 6` counterexample to the paper's upper bound
  `ℓ + npal(n + 1) + (ℓ - npal(n + 1))/2`, and the repaired two-sided theorem,
- Lemma `\ref{ww}`: for `w ∈ NPal(n) \ {1^n, 0^n}`, neither `ww` nor `w1w` is prefix normal,
- Lemma `\ref{w0w}`: counterexamples (`101`, `11011`, `10101`) to the two-zero template and the
  repaired structural characterization when `w 0 w ∈ NPal(2n + 1)`,
- Lemma `\ref{1ww1}`: if `w ∈ NPal(n) \ {1^n, 0^n}` and `1 w w 1 ∈ NPal(2n + 2)`, then `10 <+: w`.

## Source correspondence

- `least.tex`:
  - Example (`least.tex:130-137`) (`least_example_pal_nonpal`).
- `recursiveconstr.tex`:
  - Lemma `\ref{notpal}` (`not_isLeastRep_cons_one_and_isLeastRep_append_one`),
  - Remark `\ref{palupperbound}` (`pnQuotientCard_eq_card_sn`,
    `not_palupperbound_counterexamples`, `pnQuotientCard_succ_le_repaired`),
  - Theorem `\ref{palcol}` (`one_cons_append_one_mem_pnPalWords`,
    `pnQuotientCard_add_npal_le_succ`, `not_palcol_upper_counterexample`, `palcol_repaired`),
  - Trivial palindrome concatenations (`recursiveconstr.tex:364-368`,
    `trivial_pnPal_concat_examples`),
  - Lemma `\ref{ww}` (`not_mem_pnPalWords_append_self`),
  - Lemma `\ref{w0w}` (`not_w0w_counterexamples`, `w0w_repaired`),
  - Lemma `\ref{1ww1}` (`one_cons_append_self_append_one_prefix`).

## Formalization notes

- Remark `\ref{palupperbound}` (`recursiveconstr.tex:338-343`) states the upper bound
  `2 |Σ^n/≡_n| - npal(n)`, omitting that `1^n ∈ NPal(n)` yields LR `1^{n+1}` rather than
  collapsing with a smaller LR; this fails for `n = 1, 2, 3, 4` (`2 < 3`, `4 < 5`, `7 < 8`,
  `13 < 14`). The sharp upper bound is `2 |Σ^n/≡_n| - npal(n) + 1`.
- Theorem `\ref{palcol}` (`recursiveconstr.tex:353-359`) states the upper bound
  `ℓ + npal(n + 1) + (ℓ - npal(n + 1)) / 2`, which fails at `n = 6` (`41 > 23 + 8 + 15/2 = 38.5`).
- Lemma `\ref{w0w}` (`recursiveconstr.tex:378-383`) omits the one-zero case `w = 1^k 0 1^k`
  (`w = 101`, `11011`) and single-`1`-separated case `1^k 0 1 0 1^k` (`w = 10101`).
-/

public section

namespace Papers.arxiv_1905_11847

open List

section Helpers

private lemma fin2_cases'' (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | m, hm⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private def binWords : ℕ → List (List (Fin 2))
  | 0 => [[]]
  | n + 1 => (binWords n).map (0 :: ·) ++ (binWords n).map (1 :: ·)

private lemma mem_binWords {n : ℕ} {w : List (Fin 2)} : w ∈ binWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [binWords]
  | succ n ih =>
    cases w with
    | nil => simp [binWords]
    | cons a v =>
      simp only [binWords, List.mem_append, List.mem_map, List.cons.injEq, List.length_cons,
        Nat.succ_inj]
      constructor
      · rintro (⟨u, hu, rfl, rfl⟩ | ⟨u, hu, rfl, rfl⟩)
        · exact ih.mp hu
        · exact ih.mp hu
      · intro hv
        rcases fin2_cases'' a with rfl | rfl
        · exact Or.inl ⟨v, ih.mpr hv, rfl, rfl⟩
        · exact Or.inr ⟨v, ih.mpr hv, rfl, rfl⟩

private lemma binWords_nodup (n : ℕ) : (binWords n).Nodup := by
  induction n with
  | zero => simp [binWords]
  | succ n ih =>
    rw [binWords, List.nodup_append]
    refine ⟨ih.map (fun _ _ h ↦ (List.cons.inj h).2),
      ih.map (fun _ _ h ↦ (List.cons.inj h).2), ?_⟩
    intro u hu0 v hu1
    rintro rfl
    simp only [List.mem_map] at hu0 hu1
    obtain ⟨v₀, _, h0⟩ := hu0
    obtain ⟨v₁, _, h1⟩ := hu1
    rw [← h0] at h1
    simp at h1

private def listMax (l : List ℕ) : ℕ :=
  l.foldr max 0

private lemma listMax_le_iff {l : List ℕ} {m : ℕ} : listMax l ≤ m ↔ ∀ x ∈ l, x ≤ m := by
  induction l with
  | nil => simp [listMax]
  | cons a t ih =>
    simp only [listMax, List.foldr_cons, Nat.max_le, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨ha, ht⟩ ↦ ⟨ha, ih.mp ht⟩, fun ⟨ha, ht⟩ ↦ ⟨ha, ih.mpr ht⟩⟩

private lemma le_listMax_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ listMax l :=
  (listMax_le_iff.mp le_rfl) x hx

private def maxOnesList (w : List (Fin 2)) (k : ℕ) : ℕ :=
  listMax ((List.range (w.length + 1 - k)).map fun i ↦ ((w.drop i).take k).count 1)

private lemma maxOnesList_eq (w : List (Fin 2)) (k : ℕ) : maxOnesList w k = w.maxOnes k := by
  by_cases hk : k ≤ w.length
  · apply le_antisymm
    · rw [maxOnesList, listMax_le_iff]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hi' : i ∈ Finset.range (w.length + 1 - k) :=
        Finset.mem_range.mpr (List.mem_range.mp hi)
      obtain ⟨hinf, hlen⟩ := (List.infix_and_length_iff_exists_drop_take hk).mpr ⟨i, hi', rfl⟩
      simpa [hlen, List.maxOnes_def] using List.infix_count_le_maxFactorCount 1 hinf
    · obtain ⟨u, hu, hul, huc⟩ := List.exists_infix_count_eq_maxFactorCount 1 hk
      obtain ⟨i, hi, hit⟩ := (List.infix_and_length_iff_exists_drop_take hk).mp ⟨hu, hul⟩
      rw [← List.maxOnes_def] at huc
      rw [← huc, ← hit]
      exact le_listMax_of_mem (List.mem_map.mpr ⟨i, List.mem_range.mpr (Finset.mem_range.mp hi),
        rfl⟩)
  · have hlt : w.length < k := Nat.lt_of_not_le hk
    have h0 : w.length + 1 - k = 0 := by omega
    rw [maxOnesList, h0, List.range_zero, List.map_nil, listMax, List.foldr_nil,
      List.maxOnes_def, List.maxFactorCount_eq_zero_of_lt 1 hlt]

private def isSuffixNormalBool (w : List (Fin 2)) : Bool :=
  (List.range (w.length + 1)).all fun k ↦ maxOnesList w k == (w.drop (w.length - k)).count 1

private lemma isSuffixNormalBool_eq_true (w : List (Fin 2)) :
    isSuffixNormalBool w = true ↔ w.IsSuffixNormal := by
  simp only [isSuffixNormalBool, List.all_eq_true, List.mem_range, beq_iff_eq, maxOnesList_eq,
    List.isSuffixNormal_def, List.suffOnes_def, List.suffCount_def, Nat.lt_succ_iff]

private def isPrefixNormalBool (w : List (Fin 2)) : Bool :=
  (List.range (w.length + 1)).all fun k ↦ maxOnesList w k == (w.take k).count 1

private lemma isPrefixNormalBool_eq_true (w : List (Fin 2)) :
    isPrefixNormalBool w = true ↔ w.IsPrefixNormal := by
  simp only [isPrefixNormalBool, List.all_eq_true, List.mem_range, beq_iff_eq, maxOnesList_eq,
    List.isPrefixNormal_def, List.prefOnes_def, List.prefCount_def, Nat.lt_succ_iff]

private lemma card_filter_wordsOfLength_eq_binWords (n : ℕ) {p : List (Fin 2) → Prop}
    [DecidablePred p] (b : List (Fin 2) → Bool) (hb : ∀ w, b w = true ↔ p w) :
    ((List.wordsOfLength (Fin 2) n).filter p).card = ((binWords n).filter b).length := by
  have hnodup : ((binWords n).filter b).Nodup := (binWords_nodup n).filter b
  have hfin : (List.wordsOfLength (Fin 2) n).filter p = ((binWords n).filter b).toFinset := by
    ext w
    simp only [Finset.mem_filter, List.mem_wordsOfLength, List.mem_toFinset, List.mem_filter,
      mem_binWords, hb]
  rw [hfin, List.toFinset_card_of_nodup hnodup]

private lemma replicate_zero_mem_pnPalWords (n : ℕ) :
    List.replicate n (0 : Fin 2) ∈ pnPalWords n := by
  refine mem_pnPalWords.mpr ⟨List.length_replicate,
    List.Palindrome.of_reverse_eq (List.reverse_replicate), fun k hk ↦ ?_⟩
  have hcnt0 : (List.replicate n (0 : Fin 2)).count 1 = 0 :=
    List.count_eq_zero.mpr fun hm ↦ absurd (List.mem_replicate.mp hm).2 (by decide)
  have hm : (List.replicate n (0 : Fin 2)).maxOnes k = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [List.maxOnes_def, List.maxFactorCount_le_iff hk]
    intro u hu _
    have := hu.sublist.count_le (1 : Fin 2)
    omega
  have hp := List.prefOnes_le_maxOnes hk
  omega

private lemma replicate_one_mem_pnPalWords (n : ℕ) :
    List.replicate n (1 : Fin 2) ∈ pnPalWords n := by
  have hpal : (List.replicate n (1 : Fin 2)).Palindrome :=
    List.Palindrome.of_reverse_eq List.reverse_replicate
  have hsn : (List.replicate n (1 : Fin 2)).IsSuffixNormal :=
    isLeastRep_iff_isSuffixNormal.mp (isLeastRep_replicate_one n)
  exact mem_pnPalWords.mpr
    ⟨List.length_replicate, hpal, (hpal.isPrefixNormal_iff_isSuffixNormal).mpr hsn⟩

private lemma eq_replicate_of_cons_eq_append_singleton {α : Type*} {a : α} {w : List α}
    (h : a :: w = w ++ [a]) : w = List.replicate w.length a := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    rw [List.length_cons, List.replicate_succ, congrArg (List.cons a) (ih htail)]

private lemma head_eq_one_of_pnPal_ne_zero {n : ℕ} {w : List (Fin 2)}
    (hw : w ∈ pnPalWords n) (hw0 : w ≠ List.replicate n 0) :
    1 ≤ n ∧ w.head? = some 1 := by
  obtain ⟨hwlen, _, _⟩ := mem_pnPalWords.mp hw
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hz : n = 0 := by omega
    subst hz
    exact hw0 (by simp [List.length_eq_zero_iff.mp hwlen])
  have hne_nil : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨a, u, rfl⟩ := List.ne_nil_iff_exists_cons.mp hne_nil
  rcases fin2_cases'' a with rfl | rfl
  · exfalso
    exact hw0 ((mem_pnPalWords_and_head_zero_iff hn1).mp ⟨hw, rfl⟩)
  · exact ⟨hn1, rfl⟩

private lemma first_zero_decomp_of_pnPal {n : ℕ} {w : List (Fin 2)}
    (hw : w ∈ pnPalWords n) (hw0 : w ≠ List.replicate n 0) (hw1 : w ≠ List.replicate n 1) :
    ∃ k, 1 ≤ k ∧ k < n ∧ w.take k = List.replicate k 1 ∧
      w.take (k + 1) = List.replicate k 1 ++ [0] ∧
      w.drop (n - k) = List.replicate k 1 := by
  obtain ⟨hwlen, hpal, _⟩ := mem_pnPalWords.mp hw
  obtain ⟨hn1, hhead⟩ := head_eq_one_of_pnPal_ne_zero hw hw0
  have hex_zero : ∃ i : ℕ, ∃ hi : i < w.length, w[i]'hi = 0 := by
    by_contra hnone
    push Not at hnone
    apply hw1
    refine List.ext_getElem (by simp [hwlen]) fun i hi _ ↦ ?_
    rw [List.getElem_replicate]
    rcases fin2_cases'' (w[i]'hi) with hz | ho
    · exact absurd hz (hnone i hi)
    · exact ho
  classical
  let k := Nat.find hex_zero
  have hk_spec : ∃ hk : k < w.length, w[k]'hk = 0 := Nat.find_spec hex_zero
  obtain ⟨hk_lt, hwk0⟩ := hk_spec
  have hmin : ∀ j < k, ∀ hj : j < w.length, w[j]'hj = 1 := by
    intro j hj hjw
    have hnot : w[j]'hjw ≠ 0 := by
      intro h0
      exact Nat.find_min hex_zero hj ⟨hjw, h0⟩
    rcases fin2_cases'' (w[j]'hjw) with hz | ho
    · exact absurd hz hnot
    · exact ho
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hz : k = 0 := by omega
    have hwk0' : w[0]'(by omega) = 0 := by
      have h0l : 0 < w.length := by omega
      have : w[k]? = some 0 := by rw [List.getElem?_eq_getElem hk_lt, hwk0]
      rw [hz, List.getElem?_eq_getElem h0l] at this
      exact Option.some.inj this
    cases w with
    | nil => simp at hk_lt
    | cons a w' =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp at hwk0'
  have htake_k : w.take k = List.replicate k 1 := by
    refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
    rw [List.getElem_take, List.getElem_replicate]
    exact hmin j (by simp only [List.length_take] at hj; omega) (by simp at hj; omega)
  have htake_succ : w.take (k + 1) = List.replicate k 1 ++ [0] := by
    rw [List.take_succ_eq_append_getElem hk_lt, htake_k, hwk0]
  have hdrop_k : w.drop (n - k) = List.replicate k 1 := by
    have hrev : w.reverse = w := hpal.reverse_eq
    have htr : (w.reverse.take k).reverse = w.drop (w.length - k) := by
      rw [List.take_reverse, List.reverse_reverse]
    rw [hrev, htake_k, List.reverse_replicate, hwlen] at htr
    exact htr.symm
  exact ⟨k, hk1, hwlen ▸ hk_lt, htake_k, htake_succ, hdrop_k⟩

end Helpers

section SectionThreeExample

/-- Concrete palindrome vs non-prefix-normal palindrome examples: `w = 11011 ∈ NPal(5)` has
`f_w = 12234`, `\overline{f}_w = 43221`, and `f_w = \overline{f}_w^R`, while
`v = 101101 ∈ Pal(6) \ NPal(6)` has `p_v = 112334`, `f_v = 122334`, `\overline{f}_v = 432211`,
and `\overline{f}_v^R ≠ f_v`. -/
theorem least_example_pal_nonpal :
    let w : List (Fin 2) := [1, 1, 0, 1, 1]
    let v : List (Fin 2) := [1, 0, 1, 1, 0, 1]
    w ∈ pnPalWords 5 ∧
      [1, 2, 3, 4, 5].map w.maxOnes = [1, 2, 2, 3, 4] ∧
      [1, 2, 3, 4, 5].map (overlineSeq 5 w.maxOnes) = [4, 3, 2, 2, 1] ∧
      (∀ i ∈ Finset.Icc 1 5, w.maxOnes i = revFun 5 (overlineSeq 5 w.maxOnes) i) ∧
      v ∈ palWords 6 ∧ v ∉ pnPalWords 6 ∧
      [1, 2, 3, 4, 5, 6].map v.prefOnes = [1, 1, 2, 3, 3, 4] ∧
      [1, 2, 3, 4, 5, 6].map v.maxOnes = [1, 2, 2, 3, 3, 4] ∧
      [1, 2, 3, 4, 5, 6].map (overlineSeq 6 v.maxOnes) = [4, 3, 2, 2, 1, 1] ∧
      ∃ i ∈ Finset.Icc 1 6, v.maxOnes i ≠ revFun 6 (overlineSeq 6 v.maxOnes) i := by
  dsimp only
  let w : List (Fin 2) := [1, 1, 0, 1, 1]
  let v : List (Fin 2) := [1, 0, 1, 1, 0, 1]
  have hw_mem : w ∈ pnPalWords 5 :=
    mem_pnPalWords.mpr ⟨rfl, List.Palindrome.of_reverse_eq rfl, by decide⟩
  have hv_pal : v ∈ palWords 6 :=
    mem_palWords.mpr ⟨rfl, List.Palindrome.of_reverse_eq rfl⟩
  have hv_npn : v ∉ pnPalWords 6 :=
    fun h ↦ absurd (mem_pnPalWords.mp h).2.2 (by decide)
  have hw_char : ∀ i ∈ Finset.Icc 1 5,
      w.maxOnes i = revFun 5 (overlineSeq 5 w.maxOnes) i :=
    fun i hi ↦ (mem_pnPalWords_iff_maxOnes_eq_revFun_overline rfl).mp hw_mem i
      (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  have hw_mono : ∀ j < 5, w.maxOnes j ≤ w.maxOnes (j + 1) := fun j hj ↦
    List.maxFactorCount_mono 1 (Nat.le_succ j) (by simp [w]; omega)
  have hv_mono : ∀ j < 6, v.maxOnes j ≤ v.maxOnes (j + 1) := fun j hj ↦
    List.maxFactorCount_mono 1 (Nat.le_succ j) (by simp [v]; omega)
  have hw_over : [1, 2, 3, 4, 5].map (overlineSeq 5 w.maxOnes) = [4, 3, 2, 2, 1] := by
    have hmap : [1, 2, 3, 4, 5].map (overlineSeq 5 w.maxOnes) =
        [1, 2, 3, 4, 5].map (fun k ↦ w.maxOnes 5 - w.maxOnes (k - 1)) := by
      refine List.map_congr_left fun k hk ↦ ?_
      have hk_mem : k ∈ ([1, 2, 3, 4, 5] : List ℕ) := hk
      have hk1 : 1 ≤ k := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_mem
        omega
      have hk6 : k ≤ 6 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_mem
        omega
      exact overlineSeq_eq_sub (List.maxOnes_zero w) hw_mono hk1 hk6
    rw [hmap]
    decide
  have hv_over : [1, 2, 3, 4, 5, 6].map (overlineSeq 6 v.maxOnes) = [4, 3, 2, 2, 1, 1] := by
    have hmap : [1, 2, 3, 4, 5, 6].map (overlineSeq 6 v.maxOnes) =
        [1, 2, 3, 4, 5, 6].map (fun k ↦ v.maxOnes 6 - v.maxOnes (k - 1)) := by
      refine List.map_congr_left fun k hk ↦ ?_
      have hk_mem : k ∈ ([1, 2, 3, 4, 5, 6] : List ℕ) := hk
      have hk1 : 1 ≤ k := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_mem
        omega
      have hk7 : k ≤ 7 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_mem
        omega
      exact overlineSeq_eq_sub (List.maxOnes_zero v) hv_mono hk1 hk7
    rw [hmap]
    decide
  have hv_neq : ∃ i ∈ Finset.Icc 1 6, v.maxOnes i ≠ revFun 6 (overlineSeq 6 v.maxOnes) i := by
    refine ⟨2, by decide, ?_⟩
    rw [revFun_overlineSeq_eq_sub (List.maxOnes_zero v) hv_mono (by decide) (by decide)]
    decide
  exact ⟨hw_mem, by decide, hw_over, hw_char, hv_pal, hv_npn, by decide, by decide, hv_over,
    hv_neq⟩

end SectionThreeExample

section PalindromesAndIndex

/-- If `w ∈ NPal(n) \ {1^n}`, then `1 :: w` is not a least representative, whereas `w ++ [1]` is a
least representative. -/
theorem not_isLeastRep_cons_one_and_isLeastRep_append_one {n : ℕ} {w : List (Fin 2)}
    (hw : w ∈ pnPalWords n) (hne : w ≠ List.replicate n 1) :
    ¬ isLeastRep (1 :: w) ∧ isLeastRep (w ++ [1]) := by
  have hwlen : w.length = n := (mem_pnPalWords.mp hw).1
  have hpal : w.Palindrome := (mem_pnPalWords.mp hw).2.1
  have hw1 : isLeastRep (w ++ [1]) := (minrepextpal_repaired hw).2.1
  refine ⟨fun h1w ↦ hne ?_, hw1⟩
  have hrev : (w ++ [1]).reverse = 1 :: w := by
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, hpal.reverse_eq]
  have heqv : List.PrefixNormalEquiv (1 :: w) (w ++ [1]) := by
    rw [← hrev]
    exact List.prefixNormalEquiv_reverse (w ++ [1])
  have heq : 1 :: w = w ++ [1] := eq_of_isLeastRep_of_pnEquiv h1w hw1 heqv
  exact hwlen ▸ eq_replicate_of_cons_eq_append_singleton heq

/-- Quotient index `|Σ^n / ≡_n|` equals the number of suffix-normal words of length `n`. -/
theorem pnQuotientCard_eq_card_sn (n : ℕ) :
    pnQuotientCard n = ((List.wordsOfLength (Fin 2) n).filter List.IsSuffixNormal).card := by
  rw [pnQuotientCard_eq_card_lr]
  apply congrArg Finset.card
  ext w
  simp only [Finset.mem_filter, isLeastRep_iff_isSuffixNormal]

/-- Counterexamples showing `|Σ^{n+1} / ≡_{n+1}| ≤ 2 |Σ^n / ≡_n| - npal(n)` fails for
`n = 1, 2, 3, 4` (`2 < 3`, `4 < 5`, `7 < 8`, `13 < 14`). -/
theorem not_palupperbound_counterexamples :
    (2 * pnQuotientCard 1 - npal 1 < pnQuotientCard 2) ∧
      (2 * pnQuotientCard 2 - npal 2 < pnQuotientCard 3) ∧
      (2 * pnQuotientCard 3 - npal 3 < pnQuotientCard 4) ∧
      (2 * pnQuotientCard 4 - npal 4 < pnQuotientCard 5) := by
  simp only [pnQuotientCard_eq_card_sn, npal_def, pnPalWords_def, palWords_def]
  decide

/-- Sharp upper bound on the prefix-normal index: since `1^n ∈ NPal(n)` contributes `1^{n+1}` as
an LR while every `w ∈ NPal(n) \ {1^n}` yields non-LR `1 :: w`, we always have `0 < npal n` and
`|Σ^{n+1} / ≡_{n+1}| ≤ 2 |Σ^n / ≡_n| - npal n + 1`, and for `1 ≤ n` also `2 ≤ npal n` and
`|Σ^{n+1} / ≡_{n+1}| ≤ 2 |Σ^n / ≡_n| - 1`. -/
theorem pnQuotientCard_succ_le_repaired (n : ℕ) :
    0 < npal n ∧
      pnQuotientCard (n + 1) ≤ 2 * pnQuotientCard n - npal n + 1 ∧
      (1 ≤ n → 2 ≤ npal n ∧ pnQuotientCard (n + 1) ≤ 2 * pnQuotientCard n - 1) := by
  have h1_mem : List.replicate n (1 : Fin 2) ∈ pnPalWords n := replicate_one_mem_pnPalWords n
  have hnpal_pos : 0 < npal n := by
    rw [npal_def]
    exact Finset.card_pos.mpr ⟨List.replicate n 1, h1_mem⟩
  let lr := (List.wordsOfLength (Fin 2) n).filter isLeastRep
  let bad := ((pnPalWords n).erase (List.replicate n 1)).image (fun w ↦ 1 :: w)
  let cand := (lr.image fun w ↦ 0 :: w) ∪ (lr.image fun w ↦ 1 :: w)
  have hbad_sub : bad ⊆ lr.image fun w ↦ 1 :: w := by
    intro u hu
    rw [Finset.mem_image] at hu ⊢
    obtain ⟨w, hw, rfl⟩ := hu
    have hwm := Finset.mem_of_mem_erase hw
    obtain ⟨hwlen, hpal, hpn⟩ := mem_pnPalWords.mp hwm
    have hwlr : isLeastRep w :=
      isLeastRep_iff_isSuffixNormal.mpr (hpal.isPrefixNormal_iff_isSuffixNormal.mp hpn)
    exact ⟨w, Finset.mem_filter.mpr ⟨List.mem_wordsOfLength.mpr hwlen, hwlr⟩, rfl⟩
  have hbad_disj : Disjoint (lr.image fun w ↦ 0 :: w) bad := by
    rw [Finset.disjoint_left]
    intro u hu0 hub
    rw [Finset.mem_image] at hu0 hub
    obtain ⟨w₀, _, rfl⟩ := hu0
    obtain ⟨w₁, _, heq⟩ := hub
    simp at heq
  have hbad_sub_cand : bad ⊆ cand :=
    hbad_sub.trans Finset.subset_union_right
  have hsub_sdiff : ((List.wordsOfLength (Fin 2) (n + 1)).filter isLeastRep) ⊆ cand \ bad := by
    intro u hu
    rw [Finset.mem_filter, List.mem_wordsOfLength] at hu
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · cases u with
      | nil => simp at hu
      | cons x w =>
        have hwlen : w.length = n := by simpa using hu.1
        have hwlr : isLeastRep w := isLeastRep_of_cons hu.2
        have hmem : w ∈ lr := Finset.mem_filter.mpr ⟨List.mem_wordsOfLength.mpr hwlen, hwlr⟩
        rcases fin2_cases'' x with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, hmem, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hmem, rfl⟩)
    · intro hub
      rw [Finset.mem_image] at hub
      obtain ⟨w, hw, rfl⟩ := hub
      have hne1 : w ≠ List.replicate n 1 := (Finset.mem_erase.mp hw).1
      have hwm := Finset.mem_of_mem_erase hw
      exact (not_isLeastRep_cons_one_and_isLeastRep_append_one hwm hne1).1 hu.2
  have hbad_card : bad.card = npal n - 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ (List.cons.inj h).2),
      Finset.card_erase_of_mem h1_mem, npal_def]
  have hcand_card : cand.card ≤ 2 * lr.card := by
    calc cand.card
        ≤ (lr.image fun w ↦ 0 :: w).card + (lr.image fun w ↦ 1 :: w).card :=
          Finset.card_union_le _ _
      _ ≤ lr.card + lr.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * lr.card := by omega
  have hsdiff_card : (cand \ bad).card = cand.card - bad.card :=
    Finset.card_sdiff_of_subset hbad_sub_cand
  have hmain : pnQuotientCard (n + 1) ≤ 2 * pnQuotientCard n - npal n + 1 := by
    rw [pnQuotientCard_eq_card_lr, pnQuotientCard_eq_card_lr]
    have hle := Finset.card_le_card hsub_sdiff
    rw [hsdiff_card, hbad_card] at hle
    change ((List.wordsOfLength (Fin 2) (n + 1)).filter isLeastRep).card ≤ 2 * lr.card - npal n + 1
    omega
  refine ⟨hnpal_pos, hmain, fun hn1 ↦ ?_⟩
  have h0_mem : List.replicate n (0 : Fin 2) ∈ pnPalWords n := replicate_zero_mem_pnPalWords n
  have h01_ne : List.replicate n (0 : Fin 2) ≠ List.replicate n 1 := by
    intro h
    have hget := congrArg (fun l : List (Fin 2) ↦ l[0]?) h
    rcases n with _ | n'
    · omega
    · simp at hget
  have h2le : 2 ≤ npal n := by
    rw [npal_def]
    have hsub2 : ({List.replicate n (0 : Fin 2), List.replicate n 1} : Finset (List (Fin 2))) ⊆
        pnPalWords n := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard2 : ({List.replicate n (0 : Fin 2),
        List.replicate n 1} : Finset (List (Fin 2))).card = 2 := Finset.card_pair h01_ne
    exact Nat.le_trans (le_of_eq hcard2.symm) (Finset.card_le_card hsub2)
  have hq_pos : 1 ≤ pnQuotientCard n := by
    rw [pnQuotientCard_eq_card_lr]
    exact Finset.card_pos.mpr ⟨List.replicate n 1, Finset.mem_filter.mpr
      ⟨List.mem_wordsOfLength.mpr List.length_replicate, isLeastRep_replicate_one n⟩⟩
  exact ⟨h2le, by omega⟩

/-- Wrapping a prefix-normal palindrome `v ∈ NPal(m)` as `1 :: v ++ [1]` produces a prefix-normal
palindrome of length `m + 2`. -/
theorem one_cons_append_one_mem_pnPalWords {m : ℕ} {v : List (Fin 2)} (hv : v ∈ pnPalWords m) :
    1 :: v ++ [1] ∈ pnPalWords (m + 2) := by
  obtain ⟨hvlen, hpal, hpn⟩ := mem_pnPalWords.mp hv
  have hlen : (1 :: v ++ [1]).length = m + 2 := by simp [hvlen]
  have hpal' : (1 :: v ++ [1]).Palindrome := by
    refine List.Palindrome.of_reverse_eq ?_
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.reverse_cons,
      hpal.reverse_eq, List.cons_append]
  refine mem_pnPalWords.mpr ⟨hlen, hpal', fun k hk ↦ ?_⟩
  rw [hlen] at hk
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rcases eq_or_lt_of_le hk with rfl | hklt
    · have hklen : m + 2 = (1 :: v ++ [1]).length := hlen.symm
      rw [hklen, List.maxOnes_length, List.prefOnes_of_le le_rfl]
    · apply le_antisymm
      · rw [List.maxOnes_def, List.maxFactorCount_le_iff (by rw [hlen]; omega)]
        intro u hu hul
        obtain ⟨s, t, hst⟩ := hu
        rcases s with _ | ⟨a, s'⟩
        · have htake : u = (1 :: v ++ [1]).take k := by
            rw [List.nil_append] at hst
            rw [← hst, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          rw [htake, ← List.prefCount_def, ← List.prefOnes_def]
        · rcases List.eq_nil_or_concat t with rfl | ⟨t', b, rfl⟩
          · have hdrop : u = (1 :: v ++ [1]).drop ((1 :: v ++ [1]).length - k) := by
              rw [List.append_nil] at hst
              have hsl : (a :: s').length = (1 :: v ++ [1]).length - k := by
                have := congrArg List.length hst
                rw [List.length_append, hul] at this
                omega
              have hdrop_u : u = ((a :: s') ++ u).drop (a :: s').length := List.drop_left.symm
              rw [hdrop_u, hsl, hst]
            rw [hdrop, ← List.suffCount_def, ← List.suffOnes_def,
              List.suffOnes_eq_prefOnes_reverse, hpal'.reverse_eq]
          · have hu_in_v : u <:+: v := by
              rw [List.concat_eq_append, ← List.append_assoc] at hst
              have hdrop_b : a :: s' ++ u ++ t' = 1 :: v :=
                List.append_inj_left' hst (by simp)
              rw [List.cons_append, List.cons_append, List.cons.injEq] at hdrop_b
              exact ⟨s', t', by simpa [List.append_assoc] using hdrop_b.2⟩
            have hku_le : k ≤ m := by
              have := hu_in_v.length_le
              omega
            have hle_v : u.count 1 ≤ v.prefOnes k := by
              have := List.infix_count_le_maxFactorCount 1 hu_in_v
              rw [hul, ← List.maxOnes_def, hpn k (hvlen ▸ hku_le)] at this
              exact this
            have hpref_k : (1 :: v ++ [1]).prefOnes k = v.prefOnes (k - 1) + 1 := by
              have htake_k : (1 :: v ++ [1]).take k = 1 :: v.take (k - 1) := by
                rcases k with _ | k'
                · omega
                · rw [List.cons_append, List.take_succ_cons,
                    List.take_append_of_le_length (by omega), Nat.add_sub_cancel]
              rw [List.prefOnes_def, List.prefOnes_def, List.prefCount_def, List.prefCount_def,
                htake_k, List.count_cons]
              simp
            have hstep : v.prefOnes k ≤ v.prefOnes (k - 1) + 1 := by
              have h1 := List.prefCount_succ_le 1 v (k - 1)
              have hsub : k - 1 + 1 = k := by omega
              rwa [hsub] at h1
            omega
      · exact List.prefOnes_le_maxOnes (by rw [hlen]; omega)

/-- Lower bound on the prefix-normal quotient index: for all `n ≥ 1`,
`|Σ^n / ≡_n| + npal(n - 1) ≤ |Σ^{n+1} / ≡_{n+1}|`. -/
theorem pnQuotientCard_add_npal_le_succ {n : ℕ} (hn : 1 ≤ n) :
    pnQuotientCard n + npal (n - 1) ≤ pnQuotientCard (n + 1) := by
  rw [pnQuotientCard_eq_card_lr, pnQuotientCard_eq_card_lr, npal_def]
  let A := ((List.wordsOfLength (Fin 2) n).filter isLeastRep).image (fun w ↦ 0 :: w)
  let B := (pnPalWords (n - 1)).image (fun v ↦ 1 :: v ++ [1])
  have hA_sub : A ⊆ (List.wordsOfLength (Fin 2) (n + 1)).filter isLeastRep := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [Finset.mem_filter, List.mem_wordsOfLength] at hw ⊢
    exact ⟨by simp [hw.1], isLeastRep_cons_zero hw.2⟩
  have hB_sub : B ⊆ (List.wordsOfLength (Fin 2) (n + 1)).filter isLeastRep := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    have h1v1 := one_cons_append_one_mem_pnPalWords hv
    have hlen : n - 1 + 2 = n + 1 := by omega
    rw [hlen] at h1v1
    obtain ⟨hlen', hpal', hpn'⟩ := mem_pnPalWords.mp h1v1
    exact Finset.mem_filter.mpr ⟨List.mem_wordsOfLength.mpr hlen',
      isLeastRep_iff_isSuffixNormal.mpr ((hpal'.isPrefixNormal_iff_isSuffixNormal).mp hpn')⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro u huA huB
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp huA
    obtain ⟨v, _, heq⟩ := Finset.mem_image.mp huB
    simp at heq
  have hA_card : A.card = ((List.wordsOfLength (Fin 2) n).filter isLeastRep).card :=
    Finset.card_image_of_injective _ (fun a b h ↦ (List.cons.inj h).2)
  have hB_card : B.card = (pnPalWords (n - 1)).card := by
    refine Finset.card_image_of_injective _ fun a b h ↦ ?_
    exact List.append_cancel_right (List.cons.inj h).2
  have hAB_card := (Finset.card_union_of_disjoint hdisj).symm
  have hsub := Finset.union_subset hA_sub hB_sub
  have hle := Finset.card_le_card hsub
  omega

/-- Counterexample at `n = 6` showing `pnQuotientCard (n + 1)` can exceed
`ℓ + npal(n + 1) + (ℓ - npal(n + 1)) / 2`: `|Σ^6 / ≡_6| = 23`, `npal(7) = 8`, and
`|Σ^7 / ≡_7| = 41 > 23 + 8 + (23 - 8) / 2 = 38.5`. -/
theorem not_palcol_upper_counterexample :
    pnQuotientCard 6 = 23 ∧ npal 7 = 8 ∧ pnQuotientCard 7 = 41 ∧
      (pnQuotientCard 6 : ℝ) + (npal 7 : ℝ) +
        ((pnQuotientCard 6 : ℝ) - (npal 7 : ℝ)) / 2 < (pnQuotientCard 7 : ℝ) := by
  have h_pn : ∀ n, pnQuotientCard n = ((binWords n).filter isSuffixNormalBool).length := fun n ↦ by
    rw [pnQuotientCard_eq_card_sn]
    exact card_filter_wordsOfLength_eq_binWords n isSuffixNormalBool isSuffixNormalBool_eq_true
  have h_npal : ∀ n, npal n =
      ((binWords n).filter fun w ↦ (w.reverse == w) && isPrefixNormalBool w).length := fun n ↦ by
    rw [npal_def, pnPalWords_def, palWords_def, Finset.filter_filter]
    refine card_filter_wordsOfLength_eq_binWords n _ fun w ↦ ?_
    simp only [Bool.and_eq_true, beq_iff_eq, isPrefixNormalBool_eq_true,
      List.Palindrome.iff_reverse_eq]
  have h6 : pnQuotientCard 6 = 23 := by
    rw [h_pn 6]
    decide
  have hnp7 : npal 7 = 8 := by
    rw [h_npal 7]
    decide
  have h7 : pnQuotientCard 7 = 41 := by
    rw [h_pn 7]
    decide
  refine ⟨h6, hnp7, h7, ?_⟩
  rw [h6, hnp7, h7]
  norm_num

/-- Explicit universal negation of the upper bound in Theorem `\ref{palcol}`
(`recursiveconstr.tex:353-359`), witnessed at `n = 6`. -/
theorem not_palcol_upper_bound :
    ¬ ∀ n : ℕ, 2 ≤ n →
      (pnQuotientCard (n + 1) : ℝ) ≤
        (pnQuotientCard n : ℝ) + (npal (n + 1) : ℝ) +
          ((pnQuotientCard n : ℝ) - (npal (n + 1) : ℝ)) / 2 := by
  intro h
  exact absurd not_palcol_upper_counterexample.2.2.2 (not_lt_of_ge (h 6 (by omega)))

/-- Repaired two-sided quotient index bounds for all `n ≥ 2` and `ℓ = |Σ^n / ≡_n|`:
`ℓ + npal(n - 1) ≤ |Σ^{n+1} / ≡_{n+1}| ≤ 2ℓ - npal(n) + 1 ≤ 2ℓ - 1`. -/
theorem palcol_repaired {n : ℕ} (hn : 2 ≤ n) :
    let l := pnQuotientCard n
    l + npal (n - 1) ≤ pnQuotientCard (n + 1) ∧
      pnQuotientCard (n + 1) ≤ 2 * l - npal n + 1 ∧
      pnQuotientCard (n + 1) ≤ 2 * l - 1 := by
  have hlo := pnQuotientCard_add_npal_le_succ (by omega : 1 ≤ n)
  obtain ⟨_, hup1, hup2⟩ := pnQuotientCard_succ_le_repaired n
  exact ⟨hlo, hup1, (hup2 (by omega)).2⟩

/-- Explicit trivial palindrome concatenation checks: `0^n 0^n`, `1^n 1^n`, `1^n 1 1^n`,
`0^n 0 0^n`, `1 1^n 1^n 1`, and `1 0^n 0^n 1` are all prefix-normal palindromes, whereas
`0^n 1 0^n` is not prefix normal for `n ≥ 1`. -/
theorem trivial_pnPal_concat_examples (n : ℕ) :
    List.replicate n (0 : Fin 2) ++ List.replicate n 0 ∈ pnPalWords (2 * n) ∧
      List.replicate n (1 : Fin 2) ++ List.replicate n 1 ∈ pnPalWords (2 * n) ∧
      List.replicate n (1 : Fin 2) ++ [1] ++ List.replicate n 1 ∈ pnPalWords (2 * n + 1) ∧
      List.replicate n (0 : Fin 2) ++ [0] ++ List.replicate n 0 ∈ pnPalWords (2 * n + 1) ∧
      1 :: (List.replicate n (1 : Fin 2) ++ List.replicate n 1) ++ [1] ∈
        pnPalWords (2 * n + 2) ∧
      1 :: (List.replicate n (0 : Fin 2) ++ List.replicate n 0) ++ [1] ∈
        pnPalWords (2 * n + 2) ∧
      (1 ≤ n → List.replicate n (0 : Fin 2) ++ [1] ++ List.replicate n 0 ∉
        pnPalWords (2 * n + 1)) := by
  have h00 : List.replicate n (0 : Fin 2) ++ List.replicate n 0 = List.replicate (2 * n) 0 := by
    rw [← List.replicate_add, Nat.two_mul]
  have h11 : List.replicate n (1 : Fin 2) ++ List.replicate n 1 = List.replicate (2 * n) 1 := by
    rw [← List.replicate_add, Nat.two_mul]
  have h111 : List.replicate n (1 : Fin 2) ++ [1] ++ List.replicate n 1 =
      List.replicate (2 * n + 1) 1 := by
    rw [List.append_assoc, List.singleton_append, ← List.replicate_succ, ← List.replicate_add]
    congr 1
    omega
  have h000 : List.replicate n (0 : Fin 2) ++ [0] ++ List.replicate n 0 =
      List.replicate (2 * n + 1) 0 := by
    rw [List.append_assoc, List.singleton_append, ← List.replicate_succ, ← List.replicate_add]
    congr 1
    omega
  refine ⟨h00 ▸ replicate_zero_mem_pnPalWords (2 * n),
    h11 ▸ replicate_one_mem_pnPalWords (2 * n),
    h111 ▸ replicate_one_mem_pnPalWords (2 * n + 1),
    h000 ▸ replicate_zero_mem_pnPalWords (2 * n + 1),
    one_cons_append_one_mem_pnPalWords (h11 ▸ replicate_one_mem_pnPalWords (2 * n)),
    one_cons_append_one_mem_pnPalWords (h00 ▸ replicate_zero_mem_pnPalWords (2 * n)),
    fun hn1 hmem ↦ ?_⟩
  rcases n with _ | n'
  · omega
  · have hhead : (List.replicate (n' + 1) (0 : Fin 2) ++ [1] ++ List.replicate (n' + 1) 0).head? =
        some 0 := by
      rw [List.replicate_succ, List.cons_append, List.cons_append, List.head?_cons]
    have hrep := (mem_pnPalWords_and_head_zero_iff (by omega : 1 ≤ 2 * (n' + 1) + 1)).mp
      ⟨hmem, hhead⟩
    have hget := congrArg (fun l : List (Fin 2) ↦ l[n' + 1]?) hrep
    have hidx : (List.replicate (n' + 1) (0 : Fin 2) ++ [1] ++ List.replicate (n' + 1) 0)[n' + 1]? =
        some 1 := by
      rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_replicate,
        Nat.sub_self, List.cons_append, List.getElem?_cons_zero]
    have hidx0 : (List.replicate (2 * (n' + 1) + 1) (0 : Fin 2))[n' + 1]? = some 0 := by
      rw [List.getElem?_replicate]
      simp [show n' + 1 < 2 * (n' + 1) + 1 by omega]
    rw [hidx, hidx0] at hget
    simp at hget

end PalindromesAndIndex

section ConcatenatedPalindromes

/-- If `w ∈ NPal(n) \ {1^n, 0^n}`, then neither `w ++ w` nor `w ++ [1] ++ w` is prefix normal
(hence neither belongs to `NPal`). -/
theorem not_mem_pnPalWords_append_self {n : ℕ} {w : List (Fin 2)} (hw : w ∈ pnPalWords n)
    (hw1 : w ≠ List.replicate n 1) (hw0 : w ≠ List.replicate n 0) :
    ¬ (w ++ w).IsPrefixNormal ∧ w ++ w ∉ pnPalWords (2 * n) ∧
      ¬ (w ++ [1] ++ w).IsPrefixNormal ∧ w ++ [1] ++ w ∉ pnPalWords (2 * n + 1) := by
  obtain ⟨hwlen, _, _⟩ := mem_pnPalWords.mp hw
  obtain ⟨k, hk1, hkn, htake_k, htake_succ, hdrop_k⟩ := first_zero_decomp_of_pnPal hw hw0 hw1
  have h1k : w.take 1 = [1] := by
    have htake1 : (w.take k).take 1 = [1] := by
      rw [htake_k, List.take_replicate, min_eq_left hk1, List.replicate_one]
    rwa [List.take_take, min_eq_left hk1] at htake1
  have hnot_ww : ¬ (w ++ w).IsPrefixNormal := by
    intro hpn
    have hpref : (w ++ w).prefOnes (k + 1) = k := by
      rw [List.prefOnes_def, List.prefCount_def, List.take_append_of_le_length (by omega),
        htake_succ, List.count_append, List.count_replicate, List.count_singleton]
      simp
    have hinf : List.replicate (k + 1) (1 : Fin 2) <:+: w ++ w := by
      refine ⟨w.take (n - k), w.drop 1, ?_⟩
      have h1 : w = w.take (n - k) ++ List.replicate k 1 := by
        rw [← hdrop_k, List.take_append_drop]
      have h2 : w = [1] ++ w.drop 1 := by
        rw [← h1k, List.take_append_drop]
      calc (w.take (n - k) ++ List.replicate (k + 1) 1) ++ w.drop 1
          = w.take (n - k) ++ (List.replicate k 1 ++ [1]) ++ w.drop 1 := by
              rw [List.replicate_succ', List.append_assoc]
        _ = (w.take (n - k) ++ List.replicate k 1) ++ ([1] ++ w.drop 1) := by
              simp only [List.append_assoc]
        _ = w ++ w := by rw [← h1, ← h2]
    have hmax := List.infix_count_le_maxFactorCount 1 hinf
    rw [List.length_replicate, List.count_replicate, ← List.maxOnes_def,
      hpn (k + 1) (by simp [hwlen]; omega), hpref] at hmax
    simp at hmax
  have hnot_w1w : ¬ (w ++ [1] ++ w).IsPrefixNormal := by
    intro hpn
    have hpref : (w ++ [1] ++ w).prefOnes (k + 1) = k := by
      rw [List.prefOnes_def, List.prefCount_def, List.append_assoc,
        List.take_append_of_le_length (by omega), htake_succ, List.count_append,
        List.count_replicate, List.count_singleton]
      simp
    have hinf : List.replicate (k + 1) (1 : Fin 2) <:+: w ++ [1] ++ w := by
      refine ⟨w.take (n - k), w, ?_⟩
      have h1 : w = w.take (n - k) ++ List.replicate k 1 := by
        rw [← hdrop_k, List.take_append_drop]
      calc (w.take (n - k) ++ List.replicate (k + 1) 1) ++ w
          = (w.take (n - k) ++ (List.replicate k 1 ++ [1])) ++ w := by
              rw [List.replicate_succ']
        _ = (w.take (n - k) ++ List.replicate k 1) ++ [1] ++ w := by
              simp only [List.append_assoc]
        _ = w ++ [1] ++ w := by rw [← h1]
    have hmax := List.infix_count_le_maxFactorCount 1 hinf
    rw [List.length_replicate, List.count_replicate, ← List.maxOnes_def,
      hpn (k + 1) (by simp [hwlen]; omega), hpref] at hmax
    simp at hmax
  exact ⟨hnot_ww, fun h ↦ hnot_ww (mem_pnPalWords.mp h).2.2,
    hnot_w1w, fun h ↦ hnot_w1w (mem_pnPalWords.mp h).2.2⟩

/-- Counterexamples showing the two-disjunct template `1^k ∨ 1^k 0 1 u 1 0 1^k` omits the
single-`0` words `1^k 0 1^k` (`w = 101`, `11011`) and the single-`1`-separated word
`1^k 0 1 0 1^k` (`w = 10101`). -/
theorem not_w0w_counterexamples :
    let w₁ : List (Fin 2) := [1, 0, 1]
    let w₂ : List (Fin 2) := [1, 1, 0, 1, 1]
    let w₃ : List (Fin 2) := [1, 0, 1, 0, 1]
    (w₁ ∈ pnPalWords 3 ∧ w₁ ≠ List.replicate 3 0 ∧ w₁ ++ [0] ++ w₁ ∈ pnPalWords 7 ∧
      ¬ (∃ k, w₁ = List.replicate k 1) ∧
      ¬ (∃ k, ∃ u : List (Fin 2), w₁ = List.replicate k 1 ++ [0, 1] ++ u ++ [1, 0] ++
        List.replicate k 1)) ∧
    (w₂ ∈ pnPalWords 5 ∧ w₂ ≠ List.replicate 5 0 ∧ w₂ ++ [0] ++ w₂ ∈ pnPalWords 11 ∧
      ¬ (∃ k, w₂ = List.replicate k 1) ∧
      ¬ (∃ k, ∃ u : List (Fin 2), w₂ = List.replicate k 1 ++ [0, 1] ++ u ++ [1, 0] ++
        List.replicate k 1)) ∧
    (w₃ ∈ pnPalWords 5 ∧ w₃ ≠ List.replicate 5 0 ∧ w₃ ++ [0] ++ w₃ ∈ pnPalWords 11 ∧
      ¬ (∃ k, w₃ = List.replicate k 1) ∧
      ¬ (∃ k, ∃ u : List (Fin 2), w₃ = List.replicate k 1 ++ [0, 1] ++ u ++ [1, 0] ++
        List.replicate k 1)) := by
  dsimp only
  have hnrep1 : ¬ ∃ k, ([1, 0, 1] : List (Fin 2)) = List.replicate k 1 := by
    rintro ⟨k, hk⟩
    have hmem : (0 : Fin 2) ∈ ([1, 0, 1] : List (Fin 2)) := by simp
    rw [hk] at hmem
    exact absurd (List.mem_replicate.mp hmem).2 (by decide)
  have hnform1 : ¬ ∃ k, ∃ u : List (Fin 2), ([1, 0, 1] : List (Fin 2)) =
      List.replicate k 1 ++ [0, 1] ++ u ++ [1, 0] ++ List.replicate k 1 := by
    rintro ⟨k, u, h⟩
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_replicate, List.length_cons,
      List.length_nil] at hlen
    omega
  have hnrep2 : ¬ ∃ k, ([1, 1, 0, 1, 1] : List (Fin 2)) = List.replicate k 1 := by
    rintro ⟨k, hk⟩
    have hmem : (0 : Fin 2) ∈ ([1, 1, 0, 1, 1] : List (Fin 2)) := by simp
    rw [hk] at hmem
    exact absurd (List.mem_replicate.mp hmem).2 (by decide)
  have hnform2 : ¬ ∃ k, ∃ u : List (Fin 2), ([1, 1, 0, 1, 1] : List (Fin 2)) =
      List.replicate k 1 ++ [0, 1] ++ u ++ [1, 0] ++ List.replicate k 1 := by
    rintro ⟨k, u, h⟩
    have hcnt := congrArg (List.count (0 : Fin 2)) h
    simp at hcnt
    omega
  have hnrep3 : ¬ ∃ k, ([1, 0, 1, 0, 1] : List (Fin 2)) = List.replicate k 1 := by
    rintro ⟨k, hk⟩
    have hmem : (0 : Fin 2) ∈ ([1, 0, 1, 0, 1] : List (Fin 2)) := by simp
    rw [hk] at hmem
    exact absurd (List.mem_replicate.mp hmem).2 (by decide)
  have hnform3 : ¬ ∃ k, ∃ u : List (Fin 2), ([1, 0, 1, 0, 1] : List (Fin 2)) =
      List.replicate k 1 ++ [0, 1] ++ u ++ [1, 0] ++ List.replicate k 1 := by
    rintro ⟨k, u, h⟩
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_replicate, List.length_cons,
      List.length_nil] at hlen
    rcases k with _ | _ | k'
    · have hget := congrArg (fun l : List (Fin 2) ↦ l[0]?) h
      simp at hget
    · omega
    · omega
  refine ⟨⟨mem_pnPalWords.mpr ⟨rfl, List.Palindrome.of_reverse_eq rfl, by decide⟩,
      by decide, mem_pnPalWords.mpr ⟨rfl, List.Palindrome.of_reverse_eq rfl, by decide⟩,
      hnrep1, hnform1⟩,
    ⟨mem_pnPalWords.mpr ⟨rfl, List.Palindrome.of_reverse_eq rfl, by decide⟩,
      by decide, mem_pnPalWords.mpr ⟨rfl, List.Palindrome.of_reverse_eq rfl, by decide⟩,
      hnrep2, hnform2⟩,
    ⟨mem_pnPalWords.mpr ⟨rfl, List.Palindrome.of_reverse_eq rfl, by decide⟩,
      by decide, mem_pnPalWords.mpr ⟨rfl, List.Palindrome.of_reverse_eq rfl, by decide⟩,
      hnrep3, hnform3⟩⟩

/-- Repaired `w 0 w` palindrome characterization: if `w ∈ NPal(n) \ {0^n}` and
`w ++ [0] ++ w ∈ NPal(2n + 1)`, then either `w = 1^n` or `1^k ++ [0, 1] <+: w` for some
`k ≥ 1`, giving an exhaustive four-case structural decomposition. -/
theorem w0w_repaired {n : ℕ} {w : List (Fin 2)} (hw : w ∈ pnPalWords n)
    (hw0 : w ≠ List.replicate n 0) (hw0w : w ++ [0] ++ w ∈ pnPalWords (2 * n + 1)) :
    (w = List.replicate n 1 ∨ ∃ k, 1 ≤ k ∧ List.replicate k 1 ++ [0, 1] <+: w) ∧
      (w = List.replicate n 1 ∨
        (∃ k, 1 ≤ k ∧ w = List.replicate k 1 ++ [0] ++ List.replicate k 1) ∨
        (∃ k, 1 ≤ k ∧ w = List.replicate k 1 ++ [0, 1, 0] ++ List.replicate k 1) ∨
        (∃ k, 1 ≤ k ∧ ∃ u : List (Fin 2), u.Palindrome ∧
          w = List.replicate k 1 ++ [0, 1] ++ u ++ [1, 0] ++ List.replicate k 1)) := by
  obtain ⟨hwlen, hpal, _⟩ := mem_pnPalWords.mp hw
  obtain ⟨_, _, hpn⟩ := mem_pnPalWords.mp hw0w
  by_cases hw1 : w = List.replicate n 1
  · exact ⟨Or.inl hw1, Or.inl hw1⟩
  · obtain ⟨k, hk1, hkn, htake_k, htake_succ, hdrop_k⟩ := first_zero_decomp_of_pnPal hw hw0 hw1
    have h1k : w.take 1 = [1] := by
      have htake1 : (w.take k).take 1 = [1] := by
        rw [htake_k, List.take_replicate, min_eq_left hk1, List.replicate_one]
      rwa [List.take_take, min_eq_left hk1] at htake1
    have hk2_le : k + 2 ≤ n := by
      have hlast1 : w[n - 1]'(by omega) = 1 := by
        have hget : w[n - 1]'(by omega) = w[0]'(by omega) := by
          have hr := hpal.reverse_eq
          have := congrArg (fun l : List (Fin 2) ↦ l[0]?) hr
          rw [List.getElem?_eq_getElem (by simp [hwlen]; omega),
            List.getElem?_eq_getElem (by omega), List.getElem_reverse] at this
          simpa [hwlen] using Option.some.inj this
        have hget0 : w[0]'(by omega) = 1 := by
          have := congrArg (fun l : List (Fin 2) ↦ l[0]?) h1k
          rw [List.getElem?_take_of_lt (by omega),
            List.getElem?_eq_getElem (by omega)] at this
          simpa using Option.some.inj this
        exact hget.trans hget0
      have hne_last : k ≠ n - 1 := by
        intro h
        have hget0 : w[k]'(by omega) = 0 := by
          have := congrArg (fun l : List (Fin 2) ↦ l[k]?) htake_succ
          rw [List.getElem?_take_of_lt (by omega),
            List.getElem?_eq_getElem (by omega)] at this
          have hr : (List.replicate k (1 : Fin 2) ++ [0])[k]? = some 0 := by
            rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
              List.getElem?_cons_zero]
          rw [hr] at this
          exact Option.some.inj this
        subst h
        rw [hlast1] at hget0
        simp at hget0
      omega
    have hwk1 : w[k + 1]'(by omega) = 1 := by
      by_contra hne1
      have h0 : w[k + 1]'(by omega) = 0 := by
        rcases fin2_cases'' (w[k + 1]'(by omega)) with hz | ho
        · exact hz
        · exact absurd ho hne1
      have hpref : (w ++ [0] ++ w).prefOnes (k + 2) = k := by
        have htk : w.take (k + 2) = List.replicate k 1 ++ [0, 0] := by
          rw [List.take_succ_eq_append_getElem (by omega), htake_succ, h0, List.append_assoc]
          rfl
        rw [List.prefOnes_def, List.prefCount_def, List.append_assoc,
          List.take_append_of_le_length (by omega), htk, List.count_append, List.count_replicate]
        simp
      have hinf : List.replicate k (1 : Fin 2) ++ [0, 1] <:+: w ++ [0] ++ w := by
        refine ⟨w.take (n - k), w.drop 1, ?_⟩
        have h1 : w = w.take (n - k) ++ List.replicate k 1 := by
          rw [← hdrop_k, List.take_append_drop]
        have h2 : w = [1] ++ w.drop 1 := by
          rw [← h1k, List.take_append_drop]
        calc (w.take (n - k) ++ (List.replicate k 1 ++ [0, 1])) ++ w.drop 1
            = (w.take (n - k) ++ List.replicate k 1) ++ [0] ++ ([1] ++ w.drop 1) := by
                simp only [List.append_assoc, List.cons_append, List.nil_append]
          _ = w ++ [0] ++ w := by rw [← h1, ← h2]
      have hmax := List.infix_count_le_maxFactorCount 1 hinf
      have hlen_inf : (List.replicate k (1 : Fin 2) ++ [0, 1]).length = k + 2 := by simp
      have hcnt_inf : (List.replicate k (1 : Fin 2) ++ [0, 1]).count 1 = k + 1 := by
        rw [List.count_append, List.count_replicate]
        simp
      rw [hlen_inf, hcnt_inf, ← List.maxOnes_def,
        hpn (k + 2) (by simp [hwlen]; omega), hpref] at hmax
      omega
    have hpre10 : List.replicate k 1 ++ [0, 1] <+: w := by
      have htk : w.take (k + 2) = List.replicate k 1 ++ [0, 1] := by
        rw [List.take_succ_eq_append_getElem (by omega), htake_succ, hwk1, List.append_assoc]
        rfl
      rw [← htk]
      exact List.take_prefix (k + 2) w
    refine ⟨Or.inr ⟨k, hk1, hpre10⟩, Or.inr ?_⟩
    obtain ⟨t, ht⟩ := hpre10
    have ht_len : k + 2 + t.length = n := by
      have := congrArg List.length ht
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
        hwlen] at this
      exact this
    have ht_drop : w.drop (k + 2) = t := by
      have hlen_pre : (List.replicate k (1 : Fin 2) ++ [0, 1]).length = k + 2 := by simp
      rw [← ht, ← hlen_pre, List.drop_left]
    have ht_ge : k - 1 ≤ t.length := by
      by_contra hlt
      have hidx_0 : k < w.length := by omega
      have hget0 : w[k]'hidx_0 = 0 := by
        have := congrArg (fun l : List (Fin 2) ↦ l[k]?) ht.symm
        rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_replicate,
          Nat.sub_self, List.cons_append, List.getElem?_cons_zero] at this
        have hg : w[k]? = some 0 := this
        rw [List.getElem?_eq_getElem hidx_0] at hg
        exact Option.some.inj hg
      have hk_in_suf : n - k ≤ k := by omega
      have hget1 : w[k]'hidx_0 = 1 := by
        have hsub : k - (n - k) < k := by omega
        have h1 : (w.drop (n - k))[k - (n - k)]'(by
            rw [hdrop_k, List.length_replicate]; exact hsub) =
            w[n - k + (k - (n - k))]'(by omega) := List.getElem_drop
        have hidx_sum : n - k + (k - (n - k)) = k := by omega
        have hdrop_get : (w.drop (n - k))[k - (n - k)]'(by
            rw [hdrop_k, List.length_replicate]; exact hsub) = 1 := by
          simp [hdrop_k]
        have hweq : w[n - k + (k - (n - k))]'(by omega) = 1 := h1.symm.trans hdrop_get
        calc w[k]'hidx_0 = w[n - k + (k - (n - k))]'(by omega) := by congr 1; exact hidx_sum.symm
          _ = 1 := hweq
      rw [hget0] at hget1
      simp at hget1
    rcases eq_or_lt_of_le ht_ge with ht1 | ht1
    · left
      refine ⟨k, hk1, ?_⟩
      have hdrop_k1 : w.drop (k + 1) = 1 :: t := by
        have hpre_eq : List.replicate k (1 : Fin 2) ++ [0, 1] ++ t =
            (List.replicate k 1 ++ [0]) ++ (1 :: t) := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hlen_p : (List.replicate k (1 : Fin 2) ++ [0]).length = k + 1 := by simp
        rw [← ht, hpre_eq, ← hlen_p, List.drop_left]
      have hnk : n - k = k + 1 := by omega
      have hrep_k : List.replicate k (1 : Fin 2) = 1 :: List.replicate (k - 1) 1 := by
        rcases k with _ | k'
        · omega
        · simp [List.replicate_succ]
      have hcons_eq : (1 : Fin 2) :: t = 1 :: List.replicate (k - 1) 1 := by
        rw [← hdrop_k1, ← hnk, hdrop_k, hrep_k]
      have hteq : t = List.replicate (k - 1) 1 := (List.cons.inj hcons_eq).2
      have hrep_succ : (1 : Fin 2) :: List.replicate (k - 1) 1 = List.replicate k 1 := hrep_k.symm
      rw [← ht, hteq]
      simp only [List.append_assoc, List.cons_append, List.nil_append, hrep_succ]
    · have hne_k : t.length ≠ k := by
        intro htk
        have hn_even : n = 2 * k + 2 := by omega
        have hwk0 : w[k]'(by omega) = 0 := by
          have := congrArg (fun l : List (Fin 2) ↦ l[k]?) ht.symm
          rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_replicate,
            Nat.sub_self, List.cons_append, List.getElem?_cons_zero] at this
          have hg : w[k]? = some 0 := this
          rw [List.getElem?_eq_getElem (by omega)] at hg
          exact Option.some.inj hg
        have hwk1' : w[k + 1]'(by omega) = 1 := hwk1
        have hpal_eq : w[k]? = w[k + 1]? := by
          have hr := hpal.reverse_eq
          have hrev_get := congrArg (fun l : List (Fin 2) ↦ l[k]?) hr
          rw [List.getElem?_eq_getElem (by simp [hwlen]; omega), List.getElem_reverse] at hrev_get
          have hidx : w.length - 1 - k = k + 1 := by omega
          have h1 : w[w.length - 1 - k]'(by omega) = w[k + 1]'(by omega) := by congr 1
          rw [h1, ← List.getElem?_eq_getElem (by omega)] at hrev_get
          exact hrev_get.symm
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
          hwk0, hwk1'] at hpal_eq
        simp at hpal_eq
      have ht_ge2 : k + 1 ≤ t.length := by omega
      rcases eq_or_lt_of_le ht_ge2 with ht_k1 | ht_ge3
      · right; left
        refine ⟨k, hk1, ?_⟩
        have hnk : k + 2 = n - (k + 1) := by omega
        have ht_is_suf : t = [0] ++ List.replicate k 1 := by
          have hrev := hpal.reverse_eq
          have htr : (w.reverse.take (k + 1)).reverse = w.drop (w.length - (k + 1)) := by
            rw [List.take_reverse, List.reverse_reverse]
          rw [hrev, htake_succ, List.reverse_append, List.reverse_singleton, List.reverse_replicate,
            hwlen, ← hnk, ht_drop] at htr
          exact htr.symm
        rw [← ht, ht_is_suf]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      · right; right
        let m : ℕ := t.length - (k + 2)
        let u : List (Fin 2) := t.take m
        have hm_add : m + (k + 2) = t.length := by omega
        have hnk2 : n - (k + 2) = m + (k + 2) := by omega
        have hdrop_nk2 : w.drop (n - (k + 2)) = [1, 0] ++ List.replicate k 1 := by
          have hrev := hpal.reverse_eq
          have htr : (w.reverse.take (k + 2)).reverse = w.drop (w.length - (k + 2)) := by
            rw [List.take_reverse, List.reverse_reverse]
          have htk : w.take (k + 2) = List.replicate k 1 ++ [0, 1] := by
            rw [List.take_succ_eq_append_getElem (by omega), htake_succ, hwk1, List.append_assoc]
            rfl
          rw [hrev, htk] at htr
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.reverse_replicate, hwlen, List.append_assoc] at htr
          simpa [List.append_assoc] using htr.symm
        have ht_drop_m : t.drop m = [1, 0] ++ List.replicate k 1 := by
          rw [← ht_drop, List.drop_drop, Nat.add_comm (k + 2) m, ← hnk2, hdrop_nk2]
        have ht_eq_u : t = u ++ [1, 0] ++ List.replicate k 1 := by
          calc t = t.take m ++ t.drop m := (List.take_append_drop m t).symm
            _ = u ++ ([1, 0] ++ List.replicate k 1) := by rw [ht_drop_m]
            _ = u ++ [1, 0] ++ List.replicate k 1 := by simp only [List.append_assoc]
        have hw_u : w = List.replicate k 1 ++ [0, 1] ++ u ++ [1, 0] ++ List.replicate k 1 := by
          rw [← ht, ht_eq_u]
          simp only [List.append_assoc]
        have hu_pal : u.Palindrome := by
          refine List.Palindrome.of_reverse_eq ?_
          have hr := hpal.reverse_eq
          conv at hr => lhs; rw [hw_u]
          conv at hr => rhs; rw [hw_u]
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.reverse_replicate, List.append_assoc] at hr
          have hleft_cancel :
              List.replicate k (1 : Fin 2) ++ ([0, 1] ++ (u.reverse ++ ([1, 0] ++
                List.replicate k 1))) =
              List.replicate k (1 : Fin 2) ++ ([0, 1] ++ (u ++ ([1, 0] ++
                List.replicate k 1))) := by
            simpa [List.append_assoc] using hr
          have hc1 := List.append_cancel_left hleft_cancel
          have hc2 := List.append_cancel_left hc1
          exact List.append_cancel_right hc2
        exact ⟨k, hk1, u, hu_pal, hw_u⟩

/-- If `w ∈ NPal(n) \ {1^n, 0^n}` and `1 :: w ++ w ++ [1] ∈ NPal(2n + 2)`, then `[1, 0] <+: w`. -/
theorem one_cons_append_self_append_one_prefix {n : ℕ} {w : List (Fin 2)}
    (hw : w ∈ pnPalWords n) (hw1 : w ≠ List.replicate n 1) (hw0 : w ≠ List.replicate n 0)
    (h1ww1 : 1 :: w ++ w ++ [1] ∈ pnPalWords (2 * n + 2)) :
    [1, 0] <+: w := by
  obtain ⟨hwlen, _, _⟩ := mem_pnPalWords.mp hw
  obtain ⟨_, _, hpn⟩ := mem_pnPalWords.mp h1ww1
  obtain ⟨k, hk1, hkn, htake_k, htake_succ, hdrop_k⟩ := first_zero_decomp_of_pnPal hw hw0 hw1
  have hk_eq_1 : k = 1 := by
    by_contra hne1
    have hk2 : 2 ≤ k := by omega
    have hk2_le : k + 2 ≤ 2 * k := by omega
    have hpref : (1 :: w ++ w ++ [1]).prefOnes (k + 2) = k + 1 := by
      have htk : (1 :: w ++ w ++ [1]).take (k + 2) = 1 :: (List.replicate k 1 ++ [0]) := by
        rw [List.append_assoc, List.cons_append, List.take_succ_cons,
          List.take_append_of_le_length (by omega), htake_succ]
      rw [List.prefOnes_def, List.prefCount_def, htk, List.count_cons, List.count_append,
        List.count_replicate]
      simp
    have hinf : List.replicate (k + 2) (1 : Fin 2) <:+: 1 :: w ++ w ++ [1] := by
      have hmid : List.replicate (2 * k) (1 : Fin 2) <:+: 1 :: w ++ w ++ [1] := by
        refine ⟨1 :: w.take (n - k), w.drop k ++ [1], ?_⟩
        have h1 : w = w.take (n - k) ++ List.replicate k 1 := by
          rw [← hdrop_k, List.take_append_drop]
        have h2 : w = List.replicate k 1 ++ w.drop k := by
          rw [← htake_k, List.take_append_drop]
        calc (1 :: w.take (n - k)) ++ List.replicate (2 * k) 1 ++ (w.drop k ++ [1])
            = 1 :: ((w.take (n - k) ++ List.replicate k 1) ++
                (List.replicate k 1 ++ w.drop k) ++ [1]) := by
                have h2k : List.replicate (2 * k) (1 : Fin 2) =
                    List.replicate k 1 ++ List.replicate k 1 := by
                  rw [← List.replicate_add, Nat.two_mul]
                rw [h2k]
                simp only [List.cons_append, List.append_assoc]
          _ = 1 :: w ++ w ++ [1] := by
                rw [← h1, ← h2]
                simp only [List.cons_append, List.append_assoc]
      have hpre : List.replicate (k + 2) (1 : Fin 2) <+: List.replicate (2 * k) 1 := by
        refine ⟨List.replicate (2 * k - (k + 2)) 1, ?_⟩
        rw [← List.replicate_add]
        congr 1
        omega
      exact hpre.isInfix.trans hmid
    have hmax := List.infix_count_le_maxFactorCount 1 hinf
    rw [List.length_replicate, List.count_replicate, ← List.maxOnes_def,
      hpn (k + 2) (by simp [hwlen]; omega), hpref] at hmax
    simp at hmax
  subst hk_eq_1
  rw [List.replicate_one, List.singleton_append] at htake_succ
  exact htake_succ ▸ List.take_prefix 2 w

end ConcatenatedPalindromes

end Papers.arxiv_1905_11847
