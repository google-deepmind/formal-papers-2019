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

public import Papers.arxiv_1905_11847.LeastRep

import Mathlib.Data.List.Lex

/-!
# Recursive Extensions and Collapsing Characterization (`arXiv:1905.11847v2`, Sec. 4.1)

This module formalizes the first part of Section 4 (`recursiveconstr.tex`) of Fleischmann,
Kulczynski, Nowotka, and Poulsen (`arXiv:1905.11847v2`):
- prefix/suffix-normal extension under prepending or appending `0` and quotient bounds,
- non-extendability of non-least representatives and the `2 * pnQuotientCard n` upper bound,
- cross-branch equivalence `0w ≡ 1v` only for `v = 0^n`, `w = 0^{n-1}1`,
- characterization of least-representative `1`-extensions `1w`,
- repaired `1`-extension of prefix-normal palindromes (`1w` prefix normal, `w1` LR,
  `f_{w1}(i) = s_{w1}(i) = f_w(i - 1) + 1`), with counterexamples to the unamended claim,
- sum and lexicographic minimality of non-collapsing least representatives (`1w` LR),
- symmetry of `f_{1w}(i) ≠ f_w(i)` around `n - i + 1`,
- forward direction, counterexample to literal converse (`0011` vs `0101`), and repaired
  characterization of collapsing words.

## Source correspondence

- `recursiveconstr.tex`:
  - Opening collapsing example (`recursiveconstr.tex:6-12`) (`example_collapsing_length_four`),
  - Remark `\ref{prepend0}` (`isPrefixNormal_append_zero`, `isLeastRep_cons_zero`,
    `pnQuotientCard_le_succ`, `pnQuotientCard_succ_le_two_pow_add_one`),
  - Proposition `\ref{non-least}` (`not_isLeastRep_cons`, `isLeastRep_of_cons`,
    `pnQuotientCard_succ_le_two_mul`),
  - Lemma `\ref{falsecollapse}` (`prefixNormalEquiv_cons_zero_cons_one_iff`),
  - Proposition `\ref{minrepext}` (`isLeastRep_cons_one_iff`),
  - Corollary `\ref{minrepextpal}` (`isPrefixNormal_cons_one_of_isPrefixNormal`,
    `minrepextpal_repaired`, `not_minrepextpal_counterexample_zero`,
    `not_minrepextpal_counterexample_three`),
  - Lemma `\ref{smallsum}` (`maxOnes_le_and_maxOnesSum_lt_of_collapses`),
  - Corollary `\ref{lexsmall}` (`wordLexLe_of_collapses`, `lex_lt_of_collapses_general`),
  - Remark `\ref{extendible}` (`isLeastRep_cons_one_of_not_collapses_lt`,
    `not_extendible_zero_counterexample`),
  - Lemma `\ref{symminf}` (`maxOnes_cons_one_ne_iff_symm`),
  - Theorem `\ref{collapstheo}` (`collapses_imp_conditions`,
    `not_collapstheo_converse_counterexample`, `collapses_iff_repaired`).

## Formalization notes

- In Corollary `\ref{minrepextpal}` (`recursiveconstr.tex:91-95`), the identity
  `f_{w1}(i) = s_{w1}(i) = f_w(i - 1) + 1` replaces `f_w(i)` and `s_w(i)` (witnessed by
  `w = 0` at `i = 1` and `w = 101` at `i = 2`).
- In Remark `\ref{extendible}` (`recursiveconstr.tex:128-134`), the non-zero side condition
  `w ≠ 0^n` is required (for `w = 0^n`, `n ≥ 1`, `10^n` is not LR even though no smaller word
  collapses with `0^n`).
- In Theorem `\ref{collapstheo}` (`recursiveconstr.tex:152-165`), the minimality quantifier is
  strict (`v < w`), and the converse direction requires unconditional `f_{1w'}(i) = f_w(i)` for
  all `i ∈ [n]` (as witnessed by `n = 4`, `w = 0011`, `w' = 0101`, where both `w` and `w'` are LRs).
-/

public section

namespace Papers.arxiv_1905_11847

open List

section ElementaryQuotientBounds

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | m, hm⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma infix_cons_iff' {α : Type*} {a : α} {u w : List α} :
    u <:+: a :: w ↔ u <+: a :: w ∨ u <:+: w := by
  constructor
  · rintro ⟨s, t, hst⟩
    cases s with
    | nil => exact Or.inl ⟨t, hst⟩
    | cons b s' =>
      simp only [List.cons_append, List.cons.injEq] at hst
      exact Or.inr ⟨s', t, hst.2⟩
  · rintro (h | h)
    · exact h.isInfix
    · exact h.trans (List.suffix_cons a w).isInfix

private lemma infix_append_singleton_iff {α : Type*} {a : α} {u w : List α} :
    u <:+: w ++ [a] ↔ u <:+ w ++ [a] ∨ u <:+: w := by
  constructor
  · rintro ⟨s, t, hst⟩
    rcases List.eq_nil_or_concat t with rfl | ⟨t', b, rfl⟩
    · exact Or.inl ⟨s, by simpa using hst⟩
    · rw [List.concat_eq_append, ← List.append_assoc] at hst
      exact Or.inr ⟨s, t', List.append_inj_left' hst (by simp)⟩
  · rintro (h | h)
    · exact h.isInfix
    · exact h.trans (List.prefix_append w [a]).isInfix

/-- Appending `0` preserves prefix normality of a binary word. -/
theorem isPrefixNormal_append_zero {w : List (Fin 2)} (hw : w.IsPrefixNormal) :
    (w ++ [0]).IsPrefixNormal := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  rcases eq_or_lt_of_le hk with hEq | hlt
  · have hk' : k = (w ++ [0]).length := by simp [hEq]
    rw [hk', List.maxOnes_length, List.prefOnes_of_le le_rfl]
  · have hkw : k ≤ w.length := by omega
    have hpref : (w ++ [0]).prefOnes k = w.prefOnes k := by
      rw [List.prefOnes_def, List.prefOnes_def, List.prefCount_def, List.prefCount_def,
        List.take_append_of_le_length hkw]
    apply le_antisymm
    · rw [List.maxOnes_def, List.maxFactorCount_le_iff (by simp; omega)]
      intro u hu hul
      rcases infix_append_singleton_iff.mp hu with hsuf | hin
      · rcases k with _ | k
        · have : u = [] := List.length_eq_zero_iff.mp hul
          simp [this]
        · obtain ⟨s, hs⟩ := hsuf
          rcases List.eq_nil_or_concat u with rfl | ⟨u', b, rfl⟩
          · simp at hul
          · rw [List.concat_eq_append] at hs hul ⊢
            rw [← List.append_assoc] at hs
            have hu'w : u' <:+: w := ⟨s, [], by simpa using List.append_inj_left' hs (by simp)⟩
            have hb_sing : [b] = [(0 : Fin 2)] := List.append_inj_right' hs (by simp)
            have hb0 : b = 0 := (List.cons.inj hb_sing).1
            have hu'len : u'.length = k := by
              simp only [List.length_append, List.length_singleton] at hul
              omega
            have hle := List.infix_count_le_maxFactorCount 1 hu'w
            rw [hu'len, ← List.maxOnes_def] at hle
            have hmono := List.maxFactorCount_mono 1 (Nat.le_succ k) hkw
            have hcnt : (u' ++ [b]).count 1 = u'.count 1 := by
              rw [hb0, List.count_append, List.count_singleton]
              simp
            rw [hpref, ← hw (k + 1) hkw]
            exact hcnt.symm ▸ hle.trans hmono
      · have hle := List.infix_count_le_maxFactorCount 1 hin
        rw [hul, ← List.maxOnes_def, hw k hkw] at hle
        exact hle.trans_eq hpref.symm
    · exact List.prefOnes_le_maxOnes (by simp; omega)

/-- Prepending `0` preserves least representatives. -/
theorem isLeastRep_cons_zero {w : List (Fin 2)} (hw : isLeastRep w) :
    isLeastRep (0 :: w) := by
  rw [isLeastRep_iff_reverse_isPrefixNormal] at hw ⊢
  rw [List.reverse_cons]
  exact isPrefixNormal_append_zero hw

/-- The number of pn-equivalence classes is nondecreasing with word length. -/
theorem pnQuotientCard_le_succ (n : ℕ) :
    pnQuotientCard n ≤ pnQuotientCard (n + 1) := by
  rw [pnQuotientCard_eq_card_lr, pnQuotientCard_eq_card_lr]
  refine Finset.card_le_card_of_injOn (fun w ↦ 0 :: w) (fun w hw ↦ ?_) (fun u _ v _ huv ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter, List.mem_wordsOfLength] at hw ⊢
    exact ⟨by simp [hw.1], isLeastRep_cons_zero hw.2⟩
  · exact (List.cons.inj huv).2

private lemma head_eq_one_of_isPrefixNormal_of_ne_replicate_zero {w : List (Fin 2)}
    (hpn : w.IsPrefixNormal) (hne : w ≠ List.replicate w.length 0) :
    w.head? = some 1 := by
  rcases h0 : w.length with _ | m
  · exfalso
    exact hne (by simp [List.length_eq_zero_iff.mp h0])
  · have hpos : 0 < w.count 1 := by
      by_contra hzero
      apply hne
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      rw [List.getElem_replicate]
      by_contra hne0
      have h1 : w[i] = 1 := by
        rcases fin2_eq_zero_or_one w[i] with h0' | h1'
        · exact absurd h0' hne0
        · exact h1'
      have hmem : (1 : Fin 2) ∈ w := h1 ▸ List.getElem_mem hi
      have hpos1 : 0 < w.count 1 := List.count_pos_iff.mpr hmem
      omega
    have hm1 : w.maxOnes 1 = 1 := by
      apply le_antisymm (List.maxFactorCount_one_le 1 w)
      have hmem : (1 : Fin 2) ∈ w := List.count_pos_iff.mp hpos
      obtain ⟨s, t, hst⟩ := List.append_of_mem hmem
      have hinf : [1] <:+: w := ⟨s, t, by simpa [List.append_assoc] using hst.symm⟩
      simpa [List.maxOnes_def] using List.infix_count_le_maxFactorCount 1 hinf
    have hp1 : w.prefOnes 1 = 1 := (hpn 1 (by omega)).symm.trans hm1
    cases w with
    | nil => simp at h0
    | cons a w' =>
      rw [List.prefOnes_def, List.prefCount_def] at hp1
      simp only [List.take_succ_cons, List.take_zero, List.count_cons, List.count_nil,
        beq_iff_eq] at hp1
      rcases fin2_eq_zero_or_one a with rfl | rfl
      · simp at hp1
      · rfl

/-- Naive upper bound on the number of prefix-normal equivalence classes: `|Σ^{n+1}/≡| ≤ 2^n + 1`.
-/
theorem pnQuotientCard_succ_le_two_pow_add_one (n : ℕ) :
    pnQuotientCard (n + 1) ≤ 2 ^ n + 1 := by
  rw [pnQuotientCard_eq_card_lr]
  have hsub : ((List.wordsOfLength (Fin 2) (n + 1)).filter isLeastRep) ⊆
      insert (List.replicate (n + 1) 0)
        ((List.wordsOfLength (Fin 2) n).image fun w ↦ w ++ [1]) := by
    intro w hw
    rw [Finset.mem_filter, List.mem_wordsOfLength] at hw
    by_cases hzero : w = List.replicate (n + 1) 0
    · rw [hzero]
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_image]
      have hpn : w.reverse.IsPrefixNormal := isLeastRep_iff_reverse_isPrefixNormal.mp hw.2
      have hne : w.reverse ≠ List.replicate w.reverse.length 0 := by
        intro hrev
        apply hzero
        have hrev2 := congrArg List.reverse hrev
        rw [List.reverse_reverse, List.reverse_replicate, List.length_reverse, hw.1] at hrev2
        exact hrev2
      have hhead := head_eq_one_of_isPrefixNormal_of_ne_replicate_zero hpn hne
      have hlast : w.getLast? = some 1 := by
        simpa [List.head?_reverse] using hhead
      have hne_nil : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      refine ⟨w.dropLast, List.mem_wordsOfLength.mpr (by simp [hw.1]), ?_⟩
      have hdrop : w.dropLast ++ [w.getLast hne_nil] = w := List.dropLast_append_getLast hne_nil
      have hlast' : w.getLast hne_nil = 1 := by
        have := List.getLast?_eq_some_getLast hne_nil
        rw [hlast] at this
        exact Option.some.inj this.symm
      simpa [hlast'] using hdrop
  calc ((List.wordsOfLength (Fin 2) (n + 1)).filter isLeastRep).card
      ≤ (insert (List.replicate (n + 1) 0)
          ((List.wordsOfLength (Fin 2) n).image fun w ↦ w ++ [1])).card :=
        Finset.card_le_card hsub
    _ ≤ ((List.wordsOfLength (Fin 2) n).image fun w ↦ w ++ [1]).card + 1 :=
        Finset.card_insert_le (List.replicate (n + 1) (0 : Fin 2))
          ((List.wordsOfLength (Fin 2) n).image fun w ↦ w ++ [1])
    _ ≤ (List.wordsOfLength (Fin 2) n).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
    _ = 2 ^ n + 1 := by
        rw [List.card_wordsOfLength, Fintype.card_fin]

end ElementaryQuotientBounds

section NonLeastAndFalseCollapse

/-- Every suffix of a least representative obtained by dropping its first letter is a least
representative. -/
theorem isLeastRep_of_cons {x : Fin 2} {w : List (Fin 2)} (hxw : isLeastRep (x :: w)) :
    isLeastRep w := by
  rw [isLeastRep_iff_isSuffixNormal] at hxw ⊢
  intro k hk
  have h1 : w.maxOnes k ≤ (x :: w).maxOnes k := by
    rw [List.maxOnes_def, List.maxOnes_def, List.maxFactorCount_le_iff hk]
    intro u hu hul
    have hu' : u <:+: x :: w := hu.trans (List.suffix_cons x w).isInfix
    simpa [hul] using List.infix_count_le_maxFactorCount 1 hu'
  have h2 : (x :: w).maxOnes k = (x :: w).suffOnes k := hxw k (by simp; omega)
  have h3 : (x :: w).suffOnes k = w.suffOnes k := suffOnes_cons_of_le x w hk
  have h4 : w.suffOnes k ≤ w.maxOnes k := List.suffOnes_le_maxOnes hk
  omega

/-- If `w` is not a least representative, then neither `0 :: w` nor `1 :: w` is a least
representative. -/
theorem not_isLeastRep_cons {w : List (Fin 2)} (hw : ¬ isLeastRep w) :
    ¬ isLeastRep (0 :: w) ∧ ¬ isLeastRep (1 :: w) :=
  ⟨fun h ↦ hw (isLeastRep_of_cons h), fun h ↦ hw (isLeastRep_of_cons h)⟩

/-- Improved recursive upper bound: `|Σ^{n+1}/≡| ≤ 2 |Σ^n/≡|`. -/
theorem pnQuotientCard_succ_le_two_mul (n : ℕ) :
    pnQuotientCard (n + 1) ≤ 2 * pnQuotientCard n := by
  rw [pnQuotientCard_eq_card_lr, pnQuotientCard_eq_card_lr]
  let lr := (List.wordsOfLength (Fin 2) n).filter isLeastRep
  have hsub : ((List.wordsOfLength (Fin 2) (n + 1)).filter isLeastRep) ⊆
      (lr.image fun w ↦ 0 :: w) ∪ (lr.image fun w ↦ 1 :: w) := by
    intro u hu
    rw [Finset.mem_filter, List.mem_wordsOfLength] at hu
    cases u with
    | nil => simp at hu
    | cons x w =>
      have hwlen : w.length = n := by simpa using hu.1
      have hwlr : isLeastRep w := isLeastRep_of_cons hu.2
      have hmem : w ∈ lr := Finset.mem_filter.mpr ⟨List.mem_wordsOfLength.mpr hwlen, hwlr⟩
      rcases fin2_eq_zero_or_one x with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, hmem, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hmem, rfl⟩)
  calc ((List.wordsOfLength (Fin 2) (n + 1)).filter isLeastRep).card
      ≤ ((lr.image fun w ↦ 0 :: w) ∪ (lr.image fun w ↦ 1 :: w)).card :=
        Finset.card_le_card hsub
    _ ≤ (lr.image fun w ↦ 0 :: w).card + (lr.image fun w ↦ 1 :: w).card :=
        Finset.card_union_le _ _
    _ ≤ lr.card + lr.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * lr.card := by omega

private lemma eq_replicate_zero_append_one_of_count_one_eq_one {w : List (Fin 2)}
    (hc : w.count 1 = 1) (hlast : w.getLast? = some 1) :
    1 ≤ w.length ∧ w = List.replicate (w.length - 1) 0 ++ [1] := by
  have hne : w ≠ [] := by
    intro h
    rw [h] at hc
    simp at hc
  have hpos : 1 ≤ w.length := List.length_pos_of_ne_nil hne
  have hlast_eq : w.getLast hne = 1 := by
    have := List.getLast?_eq_some_getLast hne
    rw [hlast] at this
    exact Option.some.inj this.symm
  have hdecomp : w.dropLast ++ [1] = w := by
    simpa [hlast_eq] using List.dropLast_append_getLast hne
  have hdrop_cnt : w.dropLast.count 1 = 0 := by
    have h1 := congrArg (List.count (1 : Fin 2)) hdecomp
    rw [List.count_append, List.count_singleton] at h1
    simp only [beq_self_eq_true, ↓reduceIte] at h1
    omega
  have hdrop_rep : w.dropLast = List.replicate (w.length - 1) 0 := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    rw [List.getElem_replicate]
    by_contra hne0
    have h1 : w.dropLast[i] = 1 := by
      rcases fin2_eq_zero_or_one w.dropLast[i] with h0' | h1'
      · exact absurd h0' hne0
      · exact h1'
    have hmem : (1 : Fin 2) ∈ w.dropLast := h1 ▸ List.getElem_mem hi
    have hpos1 : 0 < w.dropLast.count 1 := List.count_pos_iff.mpr hmem
    omega
  exact ⟨hpos, hdrop_rep ▸ hdecomp.symm⟩

/-- For distinct least representatives `w` and `v` of length `n`, `0 :: w ≡ 1 :: v` if and only
if `1 ≤ n`, `v = 0^n`, and `w = 0^{n-1} 1`. -/
theorem prefixNormalEquiv_cons_zero_cons_one_iff {n : ℕ} {w v : List (Fin 2)}
    (hwlen : w.length = n) (hvlen : v.length = n) (hne : w ≠ v)
    (hw : isLeastRep w) (hv : isLeastRep v) :
    List.PrefixNormalEquiv (0 :: w) (1 :: v) ↔
      1 ≤ n ∧ v = List.replicate n 0 ∧ w = List.replicate (n - 1) 0 ++ [1] := by
  constructor
  · intro heq
    have hn1 : 1 ≤ n := by
      by_contra h0
      have hz : n = 0 := by omega
      subst hz
      exact hne ((List.length_eq_zero_iff.mp hwlen).trans (List.length_eq_zero_iff.mp hvlen).symm)
    have hcnt_full : (0 :: w).count 1 = (1 :: v).count 1 := by
      rw [← List.maxOnes_length (0 :: w), ← List.maxOnes_length (1 :: v)]
      have hlen_eq : (0 :: w).length = (1 :: v).length := heq.1
      rw [← hlen_eq]
      exact heq.2 (0 :: w).length le_rfl
    have hcnt_wv : w.count 1 = v.count 1 + 1 := by
      simp only [List.count_cons, beq_iff_eq] at hcnt_full
      norm_num at hcnt_full
      omega
    have hw_max_eq : ∀ k ≤ n, w.maxOnes k = (1 :: v).maxOnes k := fun k hk ↦ by
      rw [← maxOnes_cons_zero_of_le w (hwlen ▸ hk)]
      exact heq.2 k (by simp [hwlen]; omega)
    have hwm1 : w.maxOnes 1 = 1 := by
      apply le_antisymm (List.maxFactorCount_one_le 1 w)
      have hmem : (1 : Fin 2) ∈ w := List.count_pos_iff.mp (by omega)
      obtain ⟨s, t, hst⟩ := List.append_of_mem hmem
      have hinf : [1] <:+: w := ⟨s, t, by simpa [List.append_assoc] using hst.symm⟩
      simpa [List.maxOnes_def] using List.infix_count_le_maxFactorCount 1 hinf
    have hwsn : w.IsSuffixNormal := isLeastRep_iff_isSuffixNormal.mp hw
    have hws1 : w.suffOnes 1 = 1 := (hwsn 1 (by omega)).symm.trans hwm1
    have hw_last : w.getLast? = some 1 := by
      have hne_w : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hdrop : w.drop (w.length - 1) = [w.getLast hne_w] := by
        rw [← List.getElem_cons_drop (h := by omega), List.drop_of_length_le (by omega)]
        congr 1
        rw [List.getLast_eq_getElem]
      rw [List.suffOnes_def, List.suffCount_def, hdrop, List.count_singleton] at hws1
      simp only [beq_iff_eq] at hws1
      split_ifs at hws1 with hl
      · rw [List.getLast?_eq_some_getLast hne_w, hl]
    have h1v_n : (1 :: v).maxOnes n = w.count 1 := by
      rw [← hw_max_eq n le_rfl, ← hwlen, List.maxOnes_length]
    have hex : ∃ u : List (Fin 2), u <:+: 1 :: v ∧ u.length = n ∧ u.count 1 = w.count 1 := by
      rw [← h1v_n]
      exact List.exists_infix_count_eq_maxFactorCount 1 (by simp [hvlen])
    obtain ⟨u, hu, hul, huc⟩ := hex
    have hpref_u : u = (1 :: v).take n := by
      rcases infix_cons_iff'.mp hu with hpref | hin
      · obtain ⟨t, ht⟩ := hpref
        have htlen : t.length = 1 := by
          have := congrArg List.length ht
          simp only [List.length_append, List.length_cons, hul, hvlen] at this
          omega
        rw [← ht, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      · exfalso
        have hueq : u = v := List.IsInfix.eq_of_length hin (by omega)
        rw [hueq] at huc
        omega
    have hv_pref_cnt : (v.take (n - 1)).count 1 = v.count 1 := by
      have htake : (1 :: v).take n = 1 :: v.take (n - 1) := by
        rcases n with _ | n'
        · omega
        · simp
      rw [hpref_u, htake, List.count_cons] at huc
      simp only [beq_self_eq_true, ↓reduceIte] at huc
      omega
    have hv_last_zero : v[n - 1]'(by omega) = 0 := by
      have hsplit : v = v.take (n - 1) ++ [v[n - 1]'(by omega)] := by
        have h1 := List.take_append_drop (n - 1) v
        have hdrop : v.drop (n - 1) = [v[n - 1]'(by omega)] := by
          rw [← List.getElem_cons_drop (h := by omega), List.drop_of_length_le (by omega)]
        simpa [hdrop] using h1.symm
      have hc1 : v.count 1 =
          (v.take (n - 1)).count 1 + ([v[n - 1]'(by omega)] : List (Fin 2)).count 1 := by
        conv_lhs => rw [hsplit, List.count_append]
      rw [hv_pref_cnt, List.count_singleton] at hc1
      simp only [beq_iff_eq] at hc1
      split_ifs at hc1 with h1
      · omega
      · rcases fin2_eq_zero_or_one (v[n - 1]'(by omega)) with h0 | h1'
        · exact h0
        · exact absurd h1' h1
    have hv_even : isEvenWord v := (isEvenWord_iff_getElem (by omega)).mpr (by
      simpa [hvlen] using hv_last_zero)
    have hv_rep : v = List.replicate n 0 :=
      (isLeastRep_and_isEvenWord_iff hn1 hvlen).mp ⟨hv, hv_even⟩
    have hv_cnt0 : v.count 1 = 0 := by
      rw [hv_rep]
      exact List.count_eq_zero.mpr fun h ↦ absurd (List.mem_replicate.mp h).2 (by decide)
    have hw_cnt1 : w.count 1 = 1 := by omega
    obtain ⟨_, hw_rep⟩ := eq_replicate_zero_append_one_of_count_one_eq_one hw_cnt1 hw_last
    exact ⟨hn1, hv_rep, by simpa [hwlen] using hw_rep⟩
  · rintro ⟨hn1, rfl, rfl⟩
    have h0w : 0 :: (List.replicate (n - 1) (0 : Fin 2) ++ [1]) =
        List.replicate n 0 ++ [1] := by
      rw [← List.cons_append, ← List.replicate_succ]
      congr 2
      omega
    have h1v : (1 :: List.replicate n (0 : Fin 2)) =
        (List.replicate n (0 : Fin 2) ++ [1]).reverse := by
      rw [List.reverse_append, List.reverse_singleton, List.reverse_replicate,
        List.singleton_append]
    rw [h0w, h1v]
    exact List.prefixNormalEquiv_symm (List.prefixNormalEquiv_reverse _)

end NonLeastAndFalseCollapse

section ExtensionAndMinimality

/-- Characterization of when `1 :: w` is a least representative for a least representative `w`. -/
theorem isLeastRep_cons_one_iff {n : ℕ} {w : List (Fin 2)} (hwlen : w.length = n)
    (hw : isLeastRep w) :
    isLeastRep (1 :: w) ↔
      (∀ i, 1 ≤ i → i ≤ n → (1 :: w).maxOnes i = w.maxOnes i) ∧
        (1 :: w).maxOnes (n + 1) = w.maxOnes n + 1 := by
  have hsn : w.IsSuffixNormal := isLeastRep_iff_isSuffixNormal.mp hw
  rw [isLeastRep_iff_isSuffixNormal]
  constructor
  · intro h1w
    refine ⟨fun i hi1 hin ↦ ?_, ?_⟩
    · rw [h1w i (by simp [hwlen]; omega), suffOnes_cons_of_le 1 w (hwlen ▸ hin),
        ← hsn i (hwlen ▸ hin)]
    · rw [show n + 1 = (1 :: w).length by simp [hwlen], List.maxOnes_length,
        ← hwlen, List.maxOnes_length, List.count_cons]
      simp
  · rintro ⟨hmid, htop⟩ k hk
    rw [List.length_cons, hwlen] at hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rcases eq_or_lt_of_le hk with rfl | hlt
      · rw [htop, ← hwlen, suffOnes_cons_one_full w, hsn w.length le_rfl]
      · rw [hmid k (by omega) (by omega), hsn k (by omega), suffOnes_cons_of_le 1 w (by omega)]

/-- Prepending `1` to any prefix-normal word yields a prefix-normal word. -/
theorem isPrefixNormal_cons_one_of_isPrefixNormal {w : List (Fin 2)} (hw : w.IsPrefixNormal) :
    (1 :: w).IsPrefixNormal := by
  intro k hk
  rcases k with _ | k
  · simp
  · rw [List.length_cons] at hk
    have hkw : k ≤ w.length := by omega
    have hpref : (1 :: w).prefOnes (k + 1) = w.prefOnes k + 1 := by
      rw [List.prefOnes_def, List.prefOnes_def, List.prefCount_def, List.prefCount_def,
        List.take_succ_cons, List.count_cons]
      simp [Nat.add_comm]
    apply le_antisymm
    · rw [List.maxOnes_def, List.maxFactorCount_le_iff (by simp; omega)]
      intro u hu hul
      rcases infix_cons_iff'.mp hu with hprefu | hin
      · obtain ⟨t, ht⟩ := hprefu
        have htlen : t.length = (1 :: w).length - (k + 1) := by
          have := congrArg List.length ht
          simp only [List.length_append, hul] at this
          omega
        have htake : u = (1 :: w).take (k + 1) := by
          rw [← ht, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        rw [htake, ← List.prefCount_def, ← List.prefOnes_def]
      · have hle : u.count 1 ≤ w.maxOnes (k + 1) := by
          have h1 := List.infix_count_le_maxFactorCount 1 hin
          simpa [hul, List.maxOnes_def] using h1
        have hstep : w.maxOnes (k + 1) ≤ w.maxOnes k + 1 := List.maxFactorCount_le_add_one 1 w k
        have hpw : w.maxOnes k = w.prefOnes k := hw k hkw
        omega
    · exact List.prefOnes_le_maxOnes (by simp; omega)

/-- Repaired `1`-extension of prefix-normal palindromes: if `w ∈ NPal(n)`, then `1w` is prefix
normal, `w1` is a least representative, and `f_{w1}(i) = s_{w1}(i) = f_w(i - 1) + 1` for
all `1 ≤ i ≤ n + 1`. -/
theorem minrepextpal_repaired {n : ℕ} {w : List (Fin 2)} (hw : w ∈ pnPalWords n) :
    (1 :: w).IsPrefixNormal ∧ isLeastRep (w ++ [1]) ∧
      ∀ i, 1 ≤ i → i ≤ n + 1 →
        (w ++ [1]).maxOnes i = w.maxOnes (i - 1) + 1 ∧
          (w ++ [1]).suffOnes i = w.maxOnes (i - 1) + 1 := by
  obtain ⟨hwlen, hpal, hpn⟩ := mem_pnPalWords.mp hw
  have h1w_pn : (1 :: w).IsPrefixNormal := isPrefixNormal_cons_one_of_isPrefixNormal hpn
  have hw1_lr : isLeastRep (w ++ [1]) := by
    rw [isLeastRep_iff_reverse_isPrefixNormal, List.reverse_append, List.reverse_singleton,
      List.singleton_append, hpal.reverse_eq]
    exact h1w_pn
  have hw1_sn : (w ++ [1]).IsSuffixNormal := isLeastRep_iff_isSuffixNormal.mp hw1_lr
  refine ⟨h1w_pn, hw1_lr, fun i hi1 hin ↦ ?_⟩
  have hsi : (w ++ [1]).suffOnes i = (1 :: w).prefOnes i := by
    rw [List.suffOnes_eq_prefOnes_reverse, List.reverse_append, List.reverse_singleton,
      List.singleton_append, hpal.reverse_eq]
  have hpi : (1 :: w).prefOnes i = w.prefOnes (i - 1) + 1 := by
    rcases i with _ | i'
    · omega
    · rw [List.prefOnes_def, List.prefOnes_def, List.prefCount_def, List.prefCount_def,
        List.take_succ_cons, List.count_cons]
      simp
  have hmax_pref : w.prefOnes (i - 1) = w.maxOnes (i - 1) := (hpn (i - 1) (by omega)).symm
  have hmax_suff : (w ++ [1]).maxOnes i = (w ++ [1]).suffOnes i :=
    hw1_sn i (by simp [hwlen]; omega)
  exact ⟨by rw [hmax_suff, hsi, hpi, hmax_pref], by rw [hsi, hpi, hmax_pref]⟩

/-- Counterexample showing `f_{w1}(i) = f_w(i)` and `s_{w1}(i) = s_w(i)` fail at `w = 0`, `i = 1`:
`f_{01}(1) = 1 ≠ 0 = f_0(1)` and `s_{01}(1) = 1 ≠ 0 = s_0(1)`. -/
theorem not_minrepextpal_counterexample_zero :
    ([0] : List (Fin 2)) ∈ pnPalWords 1 ∧
      ([0, 1] : List (Fin 2)).maxOnes 1 ≠ ([0] : List (Fin 2)).maxOnes 1 ∧
      ([0, 1] : List (Fin 2)).suffOnes 1 ≠ ([0] : List (Fin 2)).suffOnes 1 := by
  refine ⟨mem_pnPalWords.mpr ⟨rfl, List.Palindrome.of_reverse_eq rfl, by decide⟩,
    by decide, by decide⟩

/-- Non-`0^n` counterexample showing `f_{w1}(i) = f_w(i)` and `s_{w1}(i) = s_w(i)` fail at
`w = 101`, `i = 2`: `f_{1011}(2) = 2 ≠ 1 = f_{101}(2)` and
`s_{1011}(2) = 2 ≠ 1 = s_{101}(2)`. -/
theorem not_minrepextpal_counterexample_three :
    ([1, 0, 1] : List (Fin 2)) ∈ pnPalWords 3 ∧
      ([1, 0, 1, 1] : List (Fin 2)).maxOnes 2 ≠ ([1, 0, 1] : List (Fin 2)).maxOnes 2 ∧
      ([1, 0, 1, 1] : List (Fin 2)).suffOnes 2 ≠ ([1, 0, 1] : List (Fin 2)).suffOnes 2 := by
  refine ⟨mem_pnPalWords.mpr ⟨rfl, List.Palindrome.of_reverse_eq rfl, by decide⟩,
    by decide, by decide⟩

/-- If `w` and `1 :: w` are least representatives and `v ≠ w` is a least representative collapsing
with `w`, then `f_v(i) ≤ f_w(i)` for all `i ≤ n` and `σ(v) < σ(w)`. -/
theorem maxOnes_le_and_maxOnesSum_lt_of_collapses {n : ℕ} {w v : List (Fin 2)}
    (hwlen : w.length = n) (hvlen : v.length = n) (hw : isLeastRep w) (h1w : isLeastRep (1 :: w))
    (hv : isLeastRep v) (hne : v ≠ w) (hcol : collapses w v) :
    (∀ i ≤ n, v.maxOnes i ≤ w.maxOnes i) ∧ maxOnesSum v < maxOnesSum w := by
  have heqv : List.PrefixNormalEquiv (1 :: w) (1 :: v) := (collapses_iff w v).mp hcol
  have hwsn : w.IsSuffixNormal := isLeastRep_iff_isSuffixNormal.mp hw
  have hvsn : v.IsSuffixNormal := isLeastRep_iff_isSuffixNormal.mp hv
  have h1wsn : (1 :: w).IsSuffixNormal := isLeastRep_iff_isSuffixNormal.mp h1w
  have hle : ∀ i ≤ n, v.maxOnes i ≤ w.maxOnes i := by
    intro i hi
    calc v.maxOnes i
        = v.suffOnes i := hvsn i (hvlen ▸ hi)
      _ = (1 :: v).suffOnes i := (suffOnes_cons_of_le 1 v (hvlen ▸ hi)).symm
      _ ≤ (1 :: v).maxOnes i := List.suffOnes_le_maxOnes (by simp [hvlen]; omega)
      _ = (1 :: w).maxOnes i := (heqv.2 i (by simp [hwlen]; omega)).symm
      _ = (1 :: w).suffOnes i := h1wsn i (by simp [hwlen]; omega)
      _ = w.suffOnes i := suffOnes_cons_of_le 1 w (hwlen ▸ hi)
      _ = w.maxOnes i := (hwsn i (hwlen ▸ hi)).symm
  have hlt_exists : ∃ j ∈ Finset.Icc 1 n, v.maxOnes j < w.maxOnes j := by
    by_contra hnone
    push Not at hnone
    have heq_on : List.PrefixNormalEquiv v w := by
      refine ⟨hvlen.trans hwlen.symm, fun k hk ↦ ?_⟩
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hkn : k ≤ n := by omega
        exact le_antisymm (hle k hkn) (hnone k (Finset.mem_Icc.mpr ⟨by omega, hkn⟩))
    exact hne (eq_of_isLeastRep_of_pnEquiv hv hw heq_on)
  obtain ⟨j, hjmem, hjlt⟩ := hlt_exists
  refine ⟨hle, ?_⟩
  rw [maxOnesSum_def, maxOnesSum_def, hwlen, hvlen]
  exact Finset.sum_lt_sum (fun i hi ↦ hle i (Finset.mem_Icc.mp hi).2) ⟨j, hjmem, hjlt⟩

private lemma exists_first_diff_of_ne {α : Type*} {u v : List α}
    (hlen : u.length = v.length) (hne : u ≠ v) :
    ∃ i : ℕ, ∃ hi : i < u.length,
      (∀ j (hj : j < i), u[j]'(Nat.lt_trans hj hi) = v[j]'(hlen ▸ Nat.lt_trans hj hi)) ∧
        u[i]'hi ≠ v[i]'(hlen ▸ hi) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have hlen' : u.length = v.length := by simpa using hlen
      by_cases hab : a = b
      · subst hab
        have hne' : u ≠ v := fun h ↦ hne (congrArg (List.cons a) h)
        obtain ⟨i, hi, hpre, hdiff⟩ := ih hlen' hne'
        refine ⟨i + 1, by simp; omega, ?_, by simpa using hdiff⟩
        intro j hj
        rcases j with _ | j
        · rfl
        · exact hpre j (by omega)
      · exact ⟨0, by simp, fun j hj ↦ by omega, by simpa using hab⟩

private lemma lex_lt_of_first_diff {α : Type*} [LinearOrder α] {u v : List α}
    (hlen : u.length = v.length) {i : ℕ} (hi : i < u.length)
    (hpre : ∀ j (hj : j < i), u[j]'(Nat.lt_trans hj hi) = v[j]'(hlen ▸ Nat.lt_trans hj hi))
    (hlt : u[i]'hi < v[i]'(hlen ▸ hi)) :
    List.Lex (· < ·) u v := by
  induction u generalizing v i with
  | nil => simp at hi
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have hlen' : u.length = v.length := by simpa using hlen
      rcases i with _ | i
      · exact List.Lex.rel (by simpa using hlt)
      · have hab : a = b := hpre 0 (Nat.zero_lt_succ _)
        subst hab
        refine List.Lex.cons (ih hlen' (by simp at hi; omega) ?_ (by simpa using hlt))
        intro j hj
        exact hpre (j + 1) (Nat.succ_lt_succ hj)

/-- If `w` and `1 :: w` are least representatives and `v ≠ w` of the same length collapses with
`w`, then `w <_{lex} v` (without requiring `v` to be a least representative). -/
theorem lex_lt_of_collapses_general {n : ℕ} {w v : List (Fin 2)}
    (hwlen : w.length = n) (hvlen : v.length = n) (hw : isLeastRep w) (h1w : isLeastRep (1 :: w))
    (hcol : collapses w v) (hne : v ≠ w) :
    List.WordLexLe w v ∧ List.Lex (· < ·) w v := by
  have heqv : List.PrefixNormalEquiv (1 :: w) (1 :: v) := (collapses_iff w v).mp hcol
  have hwsn : w.IsSuffixNormal := isLeastRep_iff_isSuffixNormal.mp hw
  have h1wsn : (1 :: w).IsSuffixNormal := isLeastRep_iff_isSuffixNormal.mp h1w
  obtain ⟨i, hi, hpre, hdiff⟩ := exists_first_diff_of_ne (hwlen.trans hvlen.symm) hne.symm
  have hiv : i < v.length := (hwlen.trans hvlen.symm) ▸ hi
  have hlt : w[i]'hi < v[i]'hiv := by
    by_contra hnot
    have hw_one : w[i]'hi = 1 := by
      rcases fin2_eq_zero_or_one w[i] with hw0 | hw1
      · exfalso
        have hv0 : v[i]'hiv = 0 := by
          rcases fin2_eq_zero_or_one v[i] with h0 | h1
          · exact h0
          · exfalso
            apply hnot
            rw [hw0, h1]
            decide
        exact hdiff (hw0.trans hv0.symm)
      · exact hw1
    have hv_zero : v[i]'hiv = 0 := by
      rcases fin2_eq_zero_or_one v[i] with h0 | h1
      · exact h0
      · exact absurd (hw_one.trans h1.symm) hdiff
    have htake : w.take i = v.take i := List.ext_getElem
      (by rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)])
      fun j hj _ ↦ by
        have hj' : j < i := by simp only [List.length_take] at hj; omega
        rw [List.getElem_take, List.getElem_take]
        exact hpre j hj'
    have hp_eq : w.prefOnes i = v.prefOnes i := by
      rw [List.prefOnes_def, List.prefOnes_def, List.prefCount_def, List.prefCount_def, htake]
    have hp_w : w.prefOnes (i + 1) = w.prefOnes i + 1 := by
      rw [List.prefOnes_def, List.prefCount_succ_of_lt 1 hi, hw_one]
      simp [List.prefOnes_def]
    have hp_v : v.prefOnes (i + 1) = v.prefOnes i := by
      rw [List.prefOnes_def, List.prefCount_succ_of_lt 1 hiv, hv_zero]
      simp [List.prefOnes_def]
    have hcnt_wv : w.count 1 = v.count 1 := by
      have h1 : (1 :: w).count 1 = (1 :: v).count 1 := by
        rw [← List.maxOnes_length (1 :: w), ← List.maxOnes_length (1 :: v), ← heqv.1]
        exact heqv.2 (1 :: w).length le_rfl
      simp only [List.count_cons] at h1
      omega
    have hw_part := prefOnes_add_suffOnes (w := w) (i := i + 1) (by omega)
    have hv_part := prefOnes_add_suffOnes (w := v) (i := i + 1) (by omega)
    have htail_len : w.length - (i + 1) = v.length - (i + 1) := by omega
    have hs_v_gt : v.suffOnes (w.length - (i + 1)) = w.suffOnes (w.length - (i + 1)) + 1 := by
      rw [← htail_len] at hv_part
      omega
    have h1w_eq : (1 :: w).maxOnes (w.length - (i + 1)) = w.suffOnes (w.length - (i + 1)) := by
      rw [h1wsn (w.length - (i + 1)) (by simp; omega),
        suffOnes_cons_of_le 1 w (Nat.sub_le _ _)]
    have h1v_ge : v.suffOnes (w.length - (i + 1)) ≤ (1 :: v).maxOnes (w.length - (i + 1)) := by
      rw [← suffOnes_cons_of_le 1 v (by omega)]
      exact List.suffOnes_le_maxOnes (by simp [hwlen, hvlen]; omega)
    have hcol_k : (1 :: w).maxOnes (w.length - (i + 1)) =
        (1 :: v).maxOnes (w.length - (i + 1)) :=
      heqv.2 (w.length - (i + 1)) (by simp; omega)
    omega
  have hlex := lex_lt_of_first_diff (hwlen.trans hvlen.symm) hi hpre hlt
  exact ⟨List.wordLexLe_iff.mpr (Or.inr hlex), hlex⟩

/-- If `w` and `1 :: w` are least representatives and `v ≠ w` of the same length collapses with
`w`, then `w ≤_{lex} v`. -/
theorem wordLexLe_of_collapses {n : ℕ} {w v : List (Fin 2)}
    (hwlen : w.length = n) (hvlen : v.length = n) (hw : isLeastRep w) (h1w : isLeastRep (1 :: w))
    (hcol : collapses w v) (hne : v ≠ w) :
    List.WordLexLe w v :=
  (lex_lt_of_collapses_general hwlen hvlen hw h1w hcol hne).1

/-- If `w ≠ 0^n` is a least representative of length `n` not collapsing with any
lexicographically smaller word of length `n`, then `1 :: w` is a least representative. -/
theorem isLeastRep_cons_one_of_not_collapses_lt {n : ℕ} {w : List (Fin 2)} (hwlen : w.length = n)
    (hw : isLeastRep w) (hw_ne0 : w ≠ List.replicate n 0)
    (hmin : ∀ v : List (Fin 2), v.length = n → List.Lex (· < ·) v w → ¬ collapses v w) :
    isLeastRep (1 :: w) := by
  let u := (1 :: w).suffixNormalForm
  have hulen : u.length = n + 1 := by simp [u, hwlen]
  have hulr : isLeastRep u :=
    isLeastRep_iff_isSuffixNormal.mpr (List.isSuffixNormal_suffixNormalForm (1 :: w))
  have hueq : List.PrefixNormalEquiv u (1 :: w) := List.prefixNormalEquiv_suffixNormalForm (1 :: w)
  cases hu_eq : u with
  | nil =>
    rw [hu_eq] at hulen
    simp at hulen
  | cons a v =>
    have hvlen : v.length = n := by
      rw [hu_eq, List.length_cons] at hulen
      omega
    have hulr' : isLeastRep (a :: v) := hu_eq ▸ hulr
    have hueq' : List.PrefixNormalEquiv (a :: v) (1 :: w) := hu_eq ▸ hueq
    have hvlr : isLeastRep v := isLeastRep_of_cons hulr'
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · exfalso
      have hne_vw : v ≠ w := by
        intro heq
        subst heq
        have hc : (0 :: v).count 1 = (1 :: v).count 1 := by
          rw [← List.maxOnes_length (0 :: v), ← List.maxOnes_length (1 :: v), ← hueq'.1]
          exact hueq'.2 (0 :: v).length le_rfl
        simp only [List.count_cons, beq_iff_eq] at hc
        norm_num at hc
      have hfc := (prefixNormalEquiv_cons_zero_cons_one_iff hvlen hwlen hne_vw hvlr hw).mp hueq'
      exact hw_ne0 hfc.2.1
    · have hcol : collapses v w := (collapses_iff v w).mpr hueq'
      by_cases heq : w = v
      · rw [heq]
        exact hulr'
      · exfalso
        have hlt := (lex_lt_of_collapses_general hvlen hwlen hvlr hulr' hcol heq).2
        exact hmin v hvlen hlt hcol

/-- Counterexample showing `w ≠ 0^n` is necessary for `1`-extension minimality: `[0]` is a least
representative collapsing with no lexicographically smaller word, yet `[1, 0]` is not LR. -/
theorem not_extendible_zero_counterexample :
    isLeastRep ([0] : List (Fin 2)) ∧
      (∀ v : List (Fin 2), v.length = 1 → List.Lex (· < ·) v [0] → ¬ collapses v [0]) ∧
      ¬ isLeastRep ([1, 0] : List (Fin 2)) := by
  refine ⟨by decide, fun v hvlen hlex _ ↦ ?_, by decide⟩
  cases v with
  | nil => simp at hvlen
  | cons b v' =>
    cases v' with
    | cons _ _ => simp at hvlen
    | nil =>
      cases hlex with
      | rel hb =>
        have hlt : b.val < (0 : Fin 2).val := hb
        omega
      | cons htail => cases htail

end ExtensionAndMinimality

section SymmetryAndCollapseTheorem

/-- Symmetry of extension discrepancies for a least representative `w`: for `1 ≤ i ≤ n`,
`f_{1w}(i) ≠ f_w(i)` if and only if `f_{1w}(n - i + 1) ≠ f_w(n - i + 1)`. -/
theorem maxOnes_cons_one_ne_iff_symm {n : ℕ} {w : List (Fin 2)} (hwlen : w.length = n)
    (hw : isLeastRep w) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (1 :: w).maxOnes i ≠ w.maxOnes i ↔
      (1 :: w).maxOnes (n - i + 1) ≠ w.maxOnes (n - i + 1) := by
  have hsn : w.IsSuffixNormal := isLeastRep_iff_isSuffixNormal.mp hw
  have hdir : ∀ k, 1 ≤ k → k ≤ n → (1 :: w).maxOnes k ≠ w.maxOnes k →
      (1 :: w).maxOnes (n - k + 1) ≠ w.maxOnes (n - k + 1) := by
    intro k hk1 hkn hne
    have hmem := maxOnes_cons_one_mem w (hwlen ▸ hkn)
    have h1wk : (1 :: w).maxOnes k = w.maxOnes k + 1 := by omega
    have hwk_eq : w.maxOnes k = w.suffOnes k := hsn k (hwlen ▸ hkn)
    obtain ⟨u, hu, hul, huc⟩ := List.exists_infix_count_eq_maxFactorCount 1
      (w := 1 :: w) (k := k) (by simp [hwlen]; omega)
    rw [← List.maxOnes_def, h1wk, hwk_eq] at huc
    have hpref_u : u = (1 :: w).take k := by
      rcases infix_cons_iff'.mp hu with hpref | hin_w
      · obtain ⟨t, ht⟩ := hpref
        have htlen : t.length = (1 :: w).length - k := by
          have := congrArg List.length ht
          simp only [List.length_append, hul] at this
          omega
        rw [← ht, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      · exfalso
        have hle := List.infix_count_le_maxFactorCount 1 hin_w
        rw [hul, ← List.maxOnes_def, hwk_eq] at hle
        omega
    have hp_eq : w.prefOnes (k - 1) = w.suffOnes k := by
      have htake : (1 :: w).take k = 1 :: w.take (k - 1) := by
        rcases k with _ | k'
        · omega
        · simp
      rw [hpref_u, htake, List.count_cons] at huc
      simp only [beq_self_eq_true, ↓reduceIte, List.prefOnes_def, List.prefCount_def] at huc ⊢
      omega
    have hpart1 := prefOnes_add_suffOnes (w := w) (i := k - 1) (by omega)
    have hsub1 : w.length - (k - 1) = n - k + 1 := by omega
    rw [hsub1] at hpart1
    have hwnk : w.maxOnes (n - k + 1) = w.count 1 - w.suffOnes k := by
      rw [hsn (n - k + 1) (by omega)]
      omega
    have hp1w : (1 :: w).prefOnes (n - k + 1) = w.count 1 - w.suffOnes k + 1 := by
      have hpart2 := prefOnes_add_suffOnes (w := w) (i := n - k) (by omega)
      have hsub2 : w.length - (n - k) = k := by omega
      rw [hsub2] at hpart2
      have htake : (1 :: w).take (n - k + 1) = 1 :: w.take (n - k) := List.take_succ_cons
      rw [List.prefOnes_def, List.prefCount_def, htake, List.count_cons]
      simp only [beq_self_eq_true, ↓reduceIte, List.prefOnes_def, List.prefCount_def] at hpart2 ⊢
      omega
    have hle_p : (1 :: w).prefOnes (n - k + 1) ≤ (1 :: w).maxOnes (n - k + 1) :=
      List.prefOnes_le_maxOnes (by simp [hwlen])
    omega
  constructor
  · exact hdir i hi1 hin
  · intro h
    have h2 := hdir (n - i + 1) (by omega) (by omega) h
    have hsub : n - (n - i + 1) + 1 = i := by omega
    rwa [hsub] at h2

/-- Lower-bound inequality for `maxOnes` of any binary word `w'` of length `n` and `1 ≤ i ≤ n`,
obtained by passing to `w'.suffixNormalForm`. -/
theorem maxOnes_pchar_general {n : ℕ} {w' : List (Fin 2)} (hw'len : w'.length = n)
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    w'.maxOnes i ≥
      if w'.maxOnes (n - i + 1) = w'.maxOnes (n - i) then
        w'.maxOnes n - w'.maxOnes (n - i + 1)
      else w'.maxOnes n - w'.maxOnes (n - i + 1) + 1 := by
  let v := w'.suffixNormalForm
  have hvlen : v.length = n := by simp [v, hw'len]
  have hvlr : isLeastRep v :=
    isLeastRep_iff_isSuffixNormal.mpr (List.isSuffixNormal_suffixNormalForm w')
  have hvsn : v.IsSuffixNormal := isLeastRep_iff_isSuffixNormal.mp hvlr
  have hveq : List.PrefixNormalEquiv v w' := List.prefixNormalEquiv_suffixNormalForm w'
  have hvs : ∀ k ≤ n, v.suffOnes k = w'.maxOnes k := fun k hk ↦ by
    rw [← hvsn k (hvlen ▸ hk)]
    exact hveq.2 k (hvlen ▸ hk)
  have hp := suffOnes_ge_of_isLeastRep hvlen hvlr hi1 hin
  rw [hvs i hin, hvs (n - i + 1) (by omega), hvs (n - i) (by omega), hvs n le_rfl] at hp
  exact hp

/-- Forward collapsing characterization (allowing `w' = w`): if `w ↔ w'` where `w` is a minimal
LR with `1 ≤ |w|_1` not collapsing with any strictly smaller word, then the three comparison,
conditional agreement, and lower-bound conditions hold on `[1, n]`. -/
theorem collapses_imp_conditions {n : ℕ} {w w' : List (Fin 2)}
    (hwlen : w.length = n) (hw'len : w'.length = n) (hw : isLeastRep w) (hs : 1 ≤ w.count 1)
    (hmin : ∀ v : List (Fin 2), v.length = n → List.Lex (· < ·) v w → ¬ collapses v w)
    (hcol : collapses w w') :
    (∀ i, 1 ≤ i → i ≤ n → w'.maxOnes i = w.maxOnes i ∨ w'.maxOnes i = w.maxOnes i - 1) ∧
      (∀ i, 1 ≤ i → i ≤ n → w'.maxOnes i = w.maxOnes i → (1 :: w').maxOnes i = w.maxOnes i) ∧
      (∀ i, 1 ≤ i → i ≤ n →
        w'.maxOnes i ≥
          if w'.maxOnes (n - i + 1) = w'.maxOnes (n - i) then
            w'.maxOnes n - w'.maxOnes (n - i + 1)
          else w'.maxOnes n - w'.maxOnes (n - i + 1) + 1) := by
  have heqv : List.PrefixNormalEquiv (1 :: w) (1 :: w') := (collapses_iff w w').mp hcol
  have hw_ne0 : w ≠ List.replicate n 0 := by
    intro h
    rw [h] at hs
    have hc : (List.replicate n (0 : Fin 2)).count 1 = 0 :=
      List.count_eq_zero.mpr fun hm ↦ absurd (List.mem_replicate.mp hm).2 (by decide)
    omega
  have h1w : isLeastRep (1 :: w) :=
    isLeastRep_cons_one_of_not_collapses_lt hwlen hw hw_ne0 hmin
  have h1w_eq : ∀ i, 1 ≤ i → i ≤ n → (1 :: w).maxOnes i = w.maxOnes i :=
    ((isLeastRep_cons_one_iff hwlen hw).mp h1w).1
  have h1w'_eq : ∀ i, 1 ≤ i → i ≤ n → (1 :: w').maxOnes i = w.maxOnes i := by
    intro i hi1 hin
    have h1 := heqv.2 i (by simp [hwlen]; omega)
    rw [h1w_eq i hi1 hin] at h1
    exact h1.symm
  refine ⟨fun i hi1 hin ↦ ?_, fun i hi1 hin _ ↦ h1w'_eq i hi1 hin,
    fun i hi1 hin ↦ maxOnes_pchar_general hw'len hi1 hin⟩
  have hmem := maxOnes_cons_one_mem w' (hw'len ▸ hin)
  rw [h1w'_eq i hi1 hin] at hmem
  omega

/-- Counterexample at `n = 4`, `w = 0011`, `w' = 0101` (both least representatives) showing the
three conditions with implicational agreement `f_{w'}(i) = f_w(i) → f_{1w'}(i) = f_w(i)` do not
force `w ↔ w'`, even when `w` collapses with no strictly smaller word. -/
theorem not_collapstheo_converse_counterexample :
    let w : List (Fin 2) := [0, 0, 1, 1]
    let w' : List (Fin 2) := [0, 1, 0, 1]
    w.length = 4 ∧ w'.length = 4 ∧ isLeastRep w ∧ isLeastRep w' ∧ w' ≠ w ∧
      w.count 1 = w'.count 1 ∧ 1 ≤ w.count 1 ∧
      (∀ v : List (Fin 2), List.Lex (· < ·) v w → ¬ collapses v w) ∧
      (∀ i, 1 ≤ i → i ≤ 4 → w'.maxOnes i = w.maxOnes i ∨ w'.maxOnes i = w.maxOnes i - 1) ∧
      (∀ i, 1 ≤ i → i ≤ 4 → w'.maxOnes i = w.maxOnes i → (1 :: w').maxOnes i = w.maxOnes i) ∧
      (∀ i, 1 ≤ i → i ≤ 4 →
        w'.maxOnes i ≥
          if w'.maxOnes (4 - i + 1) = w'.maxOnes (4 - i) then
            w'.maxOnes 4 - w'.maxOnes (4 - i + 1)
          else w'.maxOnes 4 - w'.maxOnes (4 - i + 1) + 1) ∧
      ¬ collapses w w' := by
  dsimp only
  refine ⟨rfl, rfl, by decide, by decide, by decide, by decide, by decide, ?_,
    by decide, by decide, by decide, by decide⟩
  have hball : ∀ v ∈ List.wordsOfLength (Fin 2) 4,
      List.Lex (· < ·) v [0, 0, 1, 1] → ¬ collapses v [0, 0, 1, 1] := by
    let _instLex : DecidableRel (List.Lex (· < ·) : List (Fin 2) → List (Fin 2) → Prop) :=
      fun a b ↦ List.decidableLex (· < ·) a b
    decide
  intro v hlex hcol
  exact hball v (List.mem_wordsOfLength.mpr ((collapses_def v [0, 0, 1, 1]).mp hcol).1) hlex hcol

/-- Repaired characterization of collapsing words (allowing `w' = w`): under `|w|_1 = |w'|_1 ≥ 1`
and strict minimality of `w`, `w ↔ w'` holds iff the comparison, unconditional `f_{1w'}(i) =
f_w(i)` agreement on `[1, n]`, and lower-bound conditions hold. -/
theorem collapses_iff_repaired {n : ℕ} {w w' : List (Fin 2)}
    (hwlen : w.length = n) (hw'len : w'.length = n) (hw : isLeastRep w)
    (hcnt : w.count 1 = w'.count 1) (hs : 1 ≤ w.count 1)
    (hmin : ∀ v : List (Fin 2), v.length = n → List.Lex (· < ·) v w → ¬ collapses v w) :
    collapses w w' ↔
      (∀ i, 1 ≤ i → i ≤ n → w'.maxOnes i = w.maxOnes i ∨ w'.maxOnes i = w.maxOnes i - 1) ∧
        (∀ i, 1 ≤ i → i ≤ n → (1 :: w').maxOnes i = w.maxOnes i) ∧
        (∀ i, 1 ≤ i → i ≤ n →
          w'.maxOnes i ≥
            if w'.maxOnes (n - i + 1) = w'.maxOnes (n - i) then
              w'.maxOnes n - w'.maxOnes (n - i + 1)
            else w'.maxOnes n - w'.maxOnes (n - i + 1) + 1) := by
  have hw_ne0 : w ≠ List.replicate n 0 := by
    intro h
    rw [h] at hs
    have hc : (List.replicate n (0 : Fin 2)).count 1 = 0 :=
      List.count_eq_zero.mpr fun hm ↦ absurd (List.mem_replicate.mp hm).2 (by decide)
    omega
  have h1w : isLeastRep (1 :: w) :=
    isLeastRep_cons_one_of_not_collapses_lt hwlen hw hw_ne0 hmin
  have h1w_eq : ∀ i, 1 ≤ i → i ≤ n → (1 :: w).maxOnes i = w.maxOnes i :=
    ((isLeastRep_cons_one_iff hwlen hw).mp h1w).1
  constructor
  · intro hcol
    have heqv : List.PrefixNormalEquiv (1 :: w) (1 :: w') := (collapses_iff w w').mp hcol
    obtain ⟨hc1, _, hc3⟩ := collapses_imp_conditions hwlen hw'len hw hs hmin hcol
    refine ⟨hc1, fun i hi1 hin ↦ ?_, hc3⟩
    rw [← heqv.2 i (by simp [hwlen]; omega), h1w_eq i hi1 hin]
  · rintro ⟨_, hc2, _⟩
    refine (collapses_iff w w').mpr ⟨by simp [hwlen, hw'len], fun k hk ↦ ?_⟩
    rw [List.length_cons, hwlen] at hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rcases eq_or_lt_of_le hk with rfl | hlt
      · have hw1 : (1 :: w).length = n + 1 := by simp [hwlen]
        have hw1' : (1 :: w').length = n + 1 := by simp [hw'len]
        rw [← hw1, List.maxOnes_length, hw1, ← hw1', List.maxOnes_length,
          List.count_cons, List.count_cons, hcnt]
      · rw [h1w_eq k (by omega) (by omega), hc2 k (by omega) (by omega)]

/-- Opening collapsing example (`recursiveconstr.tex:6-12`) and standing-hypothesis witness:
`w = 0011` and `v = 1001` are distinct least representatives of length `4` that collapse,
`w` collapses with no strictly smaller length-`4` word, and `1 :: w` is a least representative. -/
theorem example_collapsing_length_four :
    let w : List (Fin 2) := [0, 0, 1, 1]
    let v : List (Fin 2) := [1, 0, 0, 1]
    w.length = 4 ∧ v.length = 4 ∧ w ≠ v ∧
      isLeastRep w ∧ isLeastRep v ∧ isLeastRep (1 :: w) ∧
      1 ≤ w.count 1 ∧ w.count 1 = v.count 1 ∧
      (∀ u : List (Fin 2), u.length = 4 → List.Lex (· < ·) u w → ¬ collapses u w) ∧
      collapses w v := by
  dsimp only
  refine ⟨rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide, ?_,
    by decide⟩
  have hball : ∀ u ∈ List.wordsOfLength (Fin 2) 4,
      List.Lex (· < ·) u [0, 0, 1, 1] → ¬ collapses u [0, 0, 1, 1] := by
    let _instLex : DecidableRel (List.Lex (· < ·) : List (Fin 2) → List (Fin 2) → Prop) :=
      fun a b ↦ List.decidableLex (· < ·) a b
    decide
  intro u hulen hlex
  exact hball u (List.mem_wordsOfLength.mpr hulen) hlex

end SymmetryAndCollapseTheorem

end Papers.arxiv_1905_11847
