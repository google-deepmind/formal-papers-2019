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

public import Papers.arxiv_1905_11847.Defs

import Mathlib.Data.List.Lex

/-!
# Properties of Least Representatives and Prefix Normal Palindromes (`arXiv:1905.11847v2`, Sec. 3)

This module formalizes Section 3 (`least.tex`) of Fleischmann, Kulczynski, Nowotka, and Poulsen
(`arXiv:1905.11847v2`):
- prefix/suffix counting identities (`prefOnes_add_suffOnes`, `suffOnes_eq_rev_prefOnes_step`),
- Lemma `\ref{leastsuffix}`: characterization of prefix-normal forms as lexicographically greatest
  and least representatives (`isLeastRep`) as suffix-normal words, plus equivalence of
  `pnQuotientCard n` with the count of least representatives of length `n`,
- Proposition `\ref{corLol}`: singleton pn-equivalence classes characterize `NPal(n)`,
- Remark `\ref{rem01}`: `0^n` is the unique even LR and unique pnPal starting with `0`, and `1^n`
  is the lexicographically largest LR,
- Lemma `\ref{pchar}`: suffix-ones lower-bound characterization for least representatives,
- Lemma `\ref{lempalrec}`: repaired palindrome recursion and counterexample `[1, 0, 1, 0, 1]`,
- Lemma `\ref{swopw}`: `s_w = \overline{p}_w^R` for palindromes (and arbitrary binary words),
- Theorem `\ref{palchar}`: characterization `w ∈ NPal(n) ↔ f_w = \overline{f}_w^R`.

## Formalization notes

- In Lemma `\ref{lempalrec}` (`least.tex:96-107`), `v` has length `n - 2` (rather than `n`) and
  the recursion `f_w(k) = f_v(k - 1) + 1` requires `p_v(k - 1) + 1` in general (or `v ∈ NPal`),
  as witnessed at `w = [1, 0, 1, 0, 1]`, `v = [0, 1, 0]`, `k = 2`.
- In the display equation (`least.tex:46`), the trailing term carries `+ p_{w^R}(i - 1)` rather
  than `- p_{w^R}(i - 1)`, as witnessed on `w = [1, 1]`, `i = 2` in both `ℕ` and `ℤ`.
-/

public section

namespace Papers.arxiv_1905_11847

open List

section CountingIdentities

/-- Prefix-suffix partition identity `p_w(i) + s_w(|w| - i) = |w|_1` for `i ≤ |w|`. -/
theorem prefOnes_add_suffOnes {w : List (Fin 2)} {i : ℕ} (hi : i ≤ w.length) :
    w.prefOnes i + w.suffOnes (w.length - i) = w.count 1 :=
  List.prefCount_add_suffCount_sub 1 w hi

/-- Symmetric partition identity `s_w(i) + p_w(|w| - i) = |w|_1` for `i ≤ |w|`. -/
theorem suffOnes_add_prefOnes {w : List (Fin 2)} {i : ℕ} (hi : i ≤ w.length) :
    w.suffOnes i + w.prefOnes (w.length - i) = w.count 1 := by
  have h := prefOnes_add_suffOnes (w := w) (i := w.length - i) (Nat.sub_le _ _)
  have hsub : w.length - (w.length - i) = i := by omega
  rw [hsub] at h
  omega

/-- For a suffix-normal word `w`, `p_w(i) = f_w(|w|) - f_w(|w| - i)` for `i ≤ |w|`. -/
theorem prefOnes_eq_maxOnes_sub_of_isSuffixNormal {w : List (Fin 2)} (hw : w.IsSuffixNormal)
    {i : ℕ} (hi : i ≤ w.length) :
    w.prefOnes i = w.maxOnes w.length - w.maxOnes (w.length - i) := by
  have hadd := prefOnes_add_suffOnes hi
  rw [hw (w.length - i) (Nat.sub_le _ _), List.maxOnes_length]
  omega

/-- For a prefix-normal word `w`, `s_w(i) = f_w(|w|) - f_w(|w| - i)` for `i ≤ |w|`. -/
theorem suffOnes_eq_maxOnes_sub_of_isPrefixNormal {w : List (Fin 2)} (hw : w.IsPrefixNormal)
    {i : ℕ} (hi : i ≤ w.length) :
    w.suffOnes i = w.maxOnes w.length - w.maxOnes (w.length - i) := by
  have hadd := suffOnes_add_prefOnes hi
  rw [hw (w.length - i) (Nat.sub_le _ _), List.maxOnes_length]
  omega

/-- Stepwise recurrence `s_w(i) = p_w^R(i) - p_w^R(i + 1) + s_w(i - 1)` for `1 ≤ i ≤ |w|`. -/
theorem suffOnes_eq_rev_prefOnes_step {w : List (Fin 2)} {i : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ w.length) :
    w.suffOnes i =
      revFun w.length (prefOnes w) i - revFun w.length (prefOnes w) (i + 1) +
        w.suffOnes (i - 1) := by
  have hs1 := suffOnes_add_prefOnes (w := w) hin
  have hs2 := suffOnes_add_prefOnes (w := w) (i := i - 1) (by omega)
  have hle : w.prefOnes (w.length - i) ≤ w.prefOnes (w.length - (i - 1)) :=
    List.prefCount_mono 1 w (by omega)
  rw [revFun_apply hi1 hin]
  by_cases heq : i = w.length
  · subst heq
    have hout : revFun w.length (prefOnes w) (w.length + 1) = 0 := by
      apply revFun_apply_out
      omega
    have hsub : w.length + 1 - w.length = 1 := by omega
    rw [hout, hsub]
    have h0 : w.length - w.length = 0 := by omega
    have h1 : w.length - (w.length - 1) = 1 := by omega
    rw [h0, List.prefOnes_zero, Nat.add_zero] at hs1
    rw [h1] at hs2
    omega
  · have hi_lt : i + 1 ≤ w.length := by omega
    rw [revFun_apply (by omega) hi_lt]
    have h1 : w.length + 1 - i = w.length - (i - 1) := by omega
    have h2 : w.length + 1 - (i + 1) = w.length - i := by omega
    rw [h1, h2]
    omega

/-- Repaired reversal stepwise identity
`p_{w^R}(i) = p_w^R(i) - p_w^R(i + 1) + p_{w^R}(i - 1)` for `1 ≤ i ≤ |w|`. -/
theorem prefOnes_reverse_step {w : List (Fin 2)} {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ w.length) :
    w.reverse.prefOnes i =
      revFun w.length (prefOnes w) i - revFun w.length (prefOnes w) (i + 1) +
        w.reverse.prefOnes (i - 1) := by
  rw [← List.suffOnes_eq_prefOnes_reverse, ← List.suffOnes_eq_prefOnes_reverse]
  exact suffOnes_eq_rev_prefOnes_step hi1 hin

/-- Counterexample showing `- p_{w^R}(i - 1)` fails for `w = [1, 1]` and `i = 2` in both `ℕ`
and `ℤ`: `p_{w^R}(2) = 2 ≠ 0 = p_w^R(2) - p_w^R(3) - p_{w^R}(1)`. -/
theorem not_least_eq46_counterexample :
    ([1, 1] : List (Fin 2)).reverse.prefOnes 2 ≠
      revFun 2 (prefOnes [1, 1]) 2 - revFun 2 (prefOnes [1, 1]) 3 -
        ([1, 1] : List (Fin 2)).reverse.prefOnes 1 ∧
    ((([1, 1] : List (Fin 2)).reverse.prefOnes 2 : ℤ) ≠
      (revFun 2 (prefOnes [1, 1]) 2 : ℤ) - (revFun 2 (prefOnes [1, 1]) 3 : ℤ) -
        (([1, 1] : List (Fin 2)).reverse.prefOnes 1 : ℤ)) := by
  rw [revFun_apply (by omega) (by omega), revFun_apply_out (by omega)]
  exact ⟨by decide, by decide⟩

end CountingIdentities

section LeastRepresentativeCharacterization

private lemma fin_two_eq_zero_of_ne_one {x : Fin 2} (hx : x ≠ 1) : x = 0 :=
  Fin.ext (by have h := x.2; simp [Fin.ext_iff] at hx; omega)

private lemma exists_first_diff_of_lex {α : Type*} [LinearOrder α] {u v : List α}
    (hlen : u.length = v.length) (hlex : List.Lex (· < ·) u v) :
    ∃ i : ℕ, ∃ hi : i < u.length,
      (∀ j (hj : j < i), u[j]'(Nat.lt_trans hj hi) = v[j]'(hlen ▸ Nat.lt_trans hj hi)) ∧
        u[i]'hi < v[i]'(hlen ▸ hi) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => cases hlex
    | cons _ _ => simp at hlen
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have hlen' : u.length = v.length := by simpa using hlen
      cases hlex with
      | rel hab =>
        exact ⟨0, by simp, fun j hj ↦ by omega, by simpa using hab⟩
      | cons htail =>
        obtain ⟨i, hi, hpre, hlt⟩ := ih hlen' htail
        refine ⟨i + 1, by simp; omega, ?_, by simpa using hlt⟩
        intro j hj
        rcases j with _ | j
        · rfl
        · exact hpre j (by omega)

/-- The prefix-normal representative in `[w]_≡` is lexicographically largest. -/
theorem isPrefixNormal_lexGreatest {u w : List (Fin 2)} (hu : u.IsPrefixNormal)
    (heq : List.PrefixNormalEquiv u w) : List.WordLexLe w u := by
  rcases List.wordLexLe_total w u with hle | hle
  · exact hle
  · rcases hle with huw | hlex
    · rw [huw]
      exact List.wordLexLe_refl _
    · obtain ⟨i, hi, hpre, hlt⟩ := exists_first_diff_of_lex heq.1 hlex
      have hlen : u.length = w.length := heq.1
      have hiw : i < w.length := hlen ▸ hi
      have hlt_val : (u[i]'hi).val < (w[i]'hiw).val := hlt
      have hui : u[i]'hi = 0 := Fin.ext (by
        have h1 := (u[i]'hi).2; have h2 := (w[i]'hiw).2; omega)
      have hwi : w[i]'hiw = 1 := Fin.ext (by
        have h1 := (u[i]'hi).2; have h2 := (w[i]'hiw).2; omega)
      have hp_eq : u.prefOnes i = w.prefOnes i := by
        have htake : u.take i = w.take i := List.ext_getElem
          (by rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)])
          fun j hj₁ hj₂ ↦ by
            have hj : j < i := by simp only [List.length_take] at hj₁; omega
            rw [List.getElem_take, List.getElem_take]
            exact hpre j hj
        rw [List.prefOnes_def, List.prefOnes_def, List.prefCount_def, List.prefCount_def, htake]
      have hup : u.prefOnes (i + 1) = u.prefOnes i := by
        rw [List.prefOnes_def, List.prefCount_succ_of_lt 1 hi, hui]
        simp [List.prefOnes_def]
      have hwp : w.prefOnes (i + 1) = w.prefOnes i + 1 := by
        rw [List.prefOnes_def, List.prefCount_succ_of_lt 1 hiw, hwi]
        simp [List.prefOnes_def]
      have hum : u.maxOnes (i + 1) = u.prefOnes (i + 1) := hu (i + 1) (by omega)
      have hwm : w.prefOnes (i + 1) ≤ w.maxOnes (i + 1) := List.prefOnes_le_maxOnes (by omega)
      have hfm : u.maxOnes (i + 1) = w.maxOnes (i + 1) := heq.2 (i + 1) (by omega)
      omega

/-- Every suffix-normal word is lexicographically smallest in its pn-equivalence class. -/
theorem isSuffixNormal_lexLeast {u w : List (Fin 2)} (hu : u.IsSuffixNormal)
    (heq : List.PrefixNormalEquiv u w) : List.WordLexLe u w := by
  rcases List.wordLexLe_total u w with hle | hle
  · exact hle
  · rcases hle with huw | hlex
    · rw [huw]
      exact List.wordLexLe_refl _
    · obtain ⟨i, hi, hpre, hlt⟩ := exists_first_diff_of_lex heq.1.symm hlex
      have hlen : u.length = w.length := heq.1
      have hiu : i < u.length := hlen.symm ▸ hi
      have hlt_val : (w[i]'hi).val < (u[i]'hiu).val := hlt
      have hwi : w[i]'hi = 0 := Fin.ext (by
        have h1 := (w[i]'hi).2; have h2 := (u[i]'hiu).2; omega)
      have hui : u[i]'hiu = 1 := Fin.ext (by
        have h1 := (w[i]'hi).2; have h2 := (u[i]'hiu).2; omega)
      have hp_eq : u.prefOnes i = w.prefOnes i := by
        have htake : u.take i = w.take i := List.ext_getElem
          (by rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)])
          fun j hj₁ hj₂ ↦ by
            have hj : j < i := by simp only [List.length_take] at hj₁; omega
            rw [List.getElem_take, List.getElem_take]
            exact (hpre j hj).symm
        rw [List.prefOnes_def, List.prefOnes_def, List.prefCount_def, List.prefCount_def, htake]
      have hup : u.prefOnes (i + 1) = u.prefOnes i + 1 := by
        rw [List.prefOnes_def, List.prefCount_succ_of_lt 1 hiu, hui]
        simp [List.prefOnes_def]
      have hwp : w.prefOnes (i + 1) = w.prefOnes i := by
        rw [List.prefOnes_def, List.prefCount_succ_of_lt 1 hi, hwi]
        simp [List.prefOnes_def]
      have hcnt : u.count 1 = w.count 1 := by
        rw [← List.maxOnes_length u, ← List.maxOnes_length w, ← hlen]
        exact heq.2 u.length le_rfl
      have hus := prefOnes_add_suffOnes (w := u) (i := i + 1) (by omega)
      have hws := prefOnes_add_suffOnes (w := w) (i := i + 1) (by omega)
      have hum : u.maxOnes (u.length - (i + 1)) = u.suffOnes (u.length - (i + 1)) :=
        hu (u.length - (i + 1)) (Nat.sub_le _ _)
      have hwm : w.suffOnes (w.length - (i + 1)) ≤ w.maxOnes (w.length - (i + 1)) :=
        List.suffOnes_le_maxOnes (Nat.sub_le _ _)
      have hfm : u.maxOnes (u.length - (i + 1)) = w.maxOnes (w.length - (i + 1)) := by
        rw [← hlen]
        exact heq.2 (u.length - (i + 1)) (Nat.sub_le _ _)
      omega

/-- A word is a least representative if and only if it is suffix normal. -/
theorem isLeastRep_iff_isSuffixNormal {w : List (Fin 2)} :
    isLeastRep w ↔ w.IsSuffixNormal := by
  constructor
  · intro hlr
    rw [isLeastRep_def] at hlr
    let s := w.suffixNormalForm
    have hs_eq : List.PrefixNormalEquiv s w := List.prefixNormalEquiv_suffixNormalForm w
    have hs_sn : s.IsSuffixNormal := List.isSuffixNormal_suffixNormalForm w
    have h1 : List.WordLexLe w s := hlr s hs_eq
    have h2 : List.WordLexLe s w := isSuffixNormal_lexLeast hs_sn hs_eq
    have hweq : w = s := List.wordLexLe_antisymm h1 h2
    rwa [hweq]
  · rw [isLeastRep_def]
    intro hsn v hv
    exact isSuffixNormal_lexLeast hsn (List.prefixNormalEquiv_symm hv)

/-- A word is lexicographically largest in its pn-equivalence class iff it is prefix normal. -/
theorem isLexGreatest_iff_isPrefixNormal {w : List (Fin 2)} :
    (∀ v : List (Fin 2), List.PrefixNormalEquiv v w → List.WordLexLe v w) ↔ w.IsPrefixNormal := by
  constructor
  · intro hgr
    let p := w.prefixNormalForm
    have hp_eq : List.PrefixNormalEquiv p w := List.prefixNormalEquiv_prefixNormalForm w
    have hp_pn : p.IsPrefixNormal := List.isPrefixNormal_prefixNormalForm w
    have h1 : List.WordLexLe p w := hgr p hp_eq
    have h2 : List.WordLexLe w p := isPrefixNormal_lexGreatest hp_pn hp_eq
    have hweq : w = p := List.wordLexLe_antisymm h2 h1
    rwa [hweq]
  · intro hpn v hv
    exact isPrefixNormal_lexGreatest hpn (List.prefixNormalEquiv_symm hv)

/-- A word is a least representative if and only if its reversal is prefix normal. -/
theorem isLeastRep_iff_reverse_isPrefixNormal {w : List (Fin 2)} :
    isLeastRep w ↔ w.reverse.IsPrefixNormal := by
  rw [isLeastRep_iff_isSuffixNormal, List.isPrefixNormal_reverse_iff]

/-- Every least representative equals its own `suffixNormalForm`, and two equivalent LRs agree. -/
theorem eq_of_isLeastRep_of_pnEquiv {u v : List (Fin 2)} (hu : isLeastRep u) (hv : isLeastRep v)
    (heq : List.PrefixNormalEquiv u v) : u = v := by
  rw [isLeastRep_def] at hu hv
  exact List.wordLexLe_antisymm (hu v (List.prefixNormalEquiv_symm heq)) (hv u heq)

/-- The quotient cardinality `|Σ^n / ≡_n|` equals the number of least representatives of length
`n`. -/
theorem pnQuotientCard_eq_card_lr (n : ℕ) :
    pnQuotientCard n = ((List.wordsOfLength (Fin 2) n).filter isLeastRep).card := by
  rw [pnQuotientCard_def, pnQuotient_def]
  refine (Finset.card_bij (fun w _ ↦ pnClass w) (fun w hw ↦ ?_)
    (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun C hC ↦ ?_)).symm
  · exact Finset.mem_image.mpr ⟨w, (Finset.mem_filter.mp hw).1, rfl⟩
  · rw [Finset.mem_filter] at hw₁ hw₂
    exact eq_of_isLeastRep_of_pnEquiv hw₁.2 hw₂.2 (pnClass_eq_iff.mp heq)
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hC
    refine ⟨u.suffixNormalForm, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [List.mem_wordsOfLength, List.suffixNormalForm_length]
      exact List.mem_wordsOfLength.mp hu
    · exact isLeastRep_iff_isSuffixNormal.mpr (List.isSuffixNormal_suffixNormalForm u)
    · exact pnClass_eq_iff.mpr (List.prefixNormalEquiv_suffixNormalForm u)

end LeastRepresentativeCharacterization

section SingletonAndExtremal

/-- For `w ∈ Σ^n`, `|[w]_≡| = 1` if and only if `w ∈ NPal(n)`. -/
theorem card_pnClass_eq_one_iff {n : ℕ} {w : List (Fin 2)} (hw : w.length = n) :
    (pnClass w).card = 1 ↔ w ∈ pnPalWords n := by
  rw [mem_pnPalWords]
  constructor
  · intro hcard
    have hw_mem : w ∈ pnClass w := mem_pnClass.mpr (List.prefixNormalEquiv_refl w)
    have hpn_mem : w.prefixNormalForm ∈ pnClass w :=
      mem_pnClass.mpr (List.prefixNormalEquiv_prefixNormalForm w)
    have hsn_mem : w.suffixNormalForm ∈ pnClass w :=
      mem_pnClass.mpr (List.prefixNormalEquiv_suffixNormalForm w)
    have h1 : w.prefixNormalForm = w :=
      Finset.card_le_one.mp (le_of_eq hcard) _ hpn_mem _ hw_mem
    have h2 : w.suffixNormalForm = w :=
      Finset.card_le_one.mp (le_of_eq hcard) _ hsn_mem _ hw_mem
    have hpn : w.IsPrefixNormal := h1 ▸ List.isPrefixNormal_prefixNormalForm w
    have hrev : w.reverse = w := by
      calc w.reverse
          = w.prefixNormalForm.reverse := by rw [h1]
        _ = w.suffixNormalForm := rfl
        _ = w := h2
    exact ⟨hw, List.Palindrome.of_reverse_eq hrev, hpn⟩
  · rintro ⟨_, hpal, hpn⟩
    rw [Finset.card_eq_one]
    refine ⟨w, ?_⟩
    ext v
    simp only [Finset.mem_singleton, mem_pnClass]
    constructor
    · intro hvw
      have hsn : w.IsSuffixNormal := (hpal.isPrefixNormal_iff_isSuffixNormal).mp hpn
      have hvw' : List.PrefixNormalEquiv w v := List.prefixNormalEquiv_symm hvw
      have hle1 : List.WordLexLe w v := isSuffixNormal_lexLeast hsn hvw'
      have hle2 : List.WordLexLe v w := isPrefixNormal_lexGreatest hpn hvw'
      exact List.wordLexLe_antisymm hle2 hle1
    · rintro rfl
      exact List.prefixNormalEquiv_refl _

/-- For `n ≥ 1`, `0^n` is the only even least representative of length `n`. -/
theorem isLeastRep_and_isEvenWord_iff {n : ℕ} (hn : 1 ≤ n) {w : List (Fin 2)}
    (hw : w.length = n) :
    isLeastRep w ∧ isEvenWord w ↔ w = List.replicate n 0 := by
  constructor
  · rintro ⟨hlr, hev⟩
    have hsn : w.IsSuffixNormal := isLeastRep_iff_isSuffixNormal.mp hlr
    have hlast : w[w.length - 1] = 0 := (isEvenWord_iff_getElem (by omega)).mp hev
    have hs1 : w.suffOnes 1 = 0 := by
      rw [List.suffOnes_def, List.suffCount_def]
      have hdrop : w.drop (w.length - 1) = [w[w.length - 1]] := by
        rw [← List.getElem_cons_drop (h := by omega)]
        have : w.drop (w.length - 1 + 1) = [] := List.drop_of_length_le (by omega)
        simp [this]
      rw [hdrop, hlast]
      simp
    have hm1 : w.maxOnes 1 = 0 := (hsn 1 (by omega)).trans hs1
    refine List.ext_getElem (by simp [hw]) fun i hi₁ hi₂ ↦ ?_
    rw [List.getElem_replicate]
    have hinf : [w[i]] <:+: w := by
      refine ⟨w.take i, w.drop (i + 1), ?_⟩
      simp [List.take_append_drop]
    have hcnt := List.infix_count_le_maxFactorCount 1 hinf
    rw [List.length_singleton, ← List.maxOnes_def, hm1] at hcnt
    by_cases h1 : w[i] = 1
    · simp [h1] at hcnt
    · exact fin_two_eq_zero_of_ne_one h1
  · rintro rfl
    refine ⟨isLeastRep_iff_isSuffixNormal.mpr fun k hk ↦ ?_, ?_⟩
    · have h0 : (List.replicate n (0 : Fin 2)).count 1 = 0 :=
        List.count_eq_zero.mpr fun h ↦ absurd (List.mem_replicate.mp h).2 (by decide)
      have hm : (List.replicate n (0 : Fin 2)).maxOnes k ≤ 0 := by
        rw [List.maxOnes_def, List.maxFactorCount_le_iff hk]
        intro u hu _
        have hsub : u.count 1 ≤ (List.replicate n (0 : Fin 2)).count 1 := hu.sublist.count_le 1
        omega
      have hs : (List.replicate n (0 : Fin 2)).suffOnes k ≤ 0 := by
        have := List.suffOnes_le_maxOnes hk
        omega
      omega
    · rw [isEvenWord_iff_getElem (by simp; omega)]
      simp

/-- For `n ≥ 1`, `0^n` is the only prefix-normal palindrome of length `n` starting with `0`. -/
theorem mem_pnPalWords_and_head_zero_iff {n : ℕ} (hn : 1 ≤ n) {w : List (Fin 2)} :
    w ∈ pnPalWords n ∧ w.head? = some 0 ↔ w = List.replicate n 0 := by
  constructor
  · rintro ⟨hw, hhead⟩
    rw [mem_pnPalWords] at hw
    rcases hw with ⟨hlen, hpal, hpn⟩
    have hlr : isLeastRep w :=
      isLeastRep_iff_isSuffixNormal.mpr (hpal.isPrefixNormal_iff_isSuffixNormal.mp hpn)
    have hlast : w.getLast? = some 0 := by
      rw [← hpal.reverse_eq, List.getLast?_reverse, hhead]
    have hev : isEvenWord w := by
      rw [isEvenWord_def]
      exact ⟨List.ne_nil_of_length_pos (by omega), hlast⟩
    exact (isLeastRep_and_isEvenWord_iff hn hlen).mp ⟨hlr, hev⟩
  · rintro rfl
    refine ⟨mem_pnPalWords.mpr ⟨by simp, List.Palindrome.of_reverse_eq (by simp), ?_⟩, ?_⟩
    · have hlr := ((isLeastRep_and_isEvenWord_iff hn (by simp)).mpr rfl).1
      have hsn := isLeastRep_iff_isSuffixNormal.mp hlr
      exact ((List.Palindrome.of_reverse_eq (by simp)).isPrefixNormal_iff_isSuffixNormal).mpr hsn
    · rcases n with _ | n
      · omega
      · rw [List.replicate_succ, List.head?_cons]

/-- `1^n` is a least representative for every `n`. -/
theorem isLeastRep_replicate_one (n : ℕ) : isLeastRep (List.replicate n 1) := by
  rw [isLeastRep_iff_isSuffixNormal]
  intro k hk
  have hlen : (List.replicate n (1 : Fin 2)).length = n := by simp
  have hle : (List.replicate n (1 : Fin 2)).maxOnes k ≤ k := by
    rw [List.maxOnes_def, List.maxFactorCount_le_iff hk]
    intro u _ hul
    exact List.count_le_length.trans_eq hul
  have hdrop : (List.replicate n (1 : Fin 2)).drop (n - k) = List.replicate k (1 : Fin 2) := by
    rw [List.drop_replicate]
    congr 1
    rw [hlen] at hk
    omega
  have hs : (List.replicate n (1 : Fin 2)).suffOnes k = k := by
    rw [List.suffOnes_def, List.suffCount_def, hlen, hdrop,
      List.count_eq_length.mpr (fun x hx ↦ (List.mem_replicate.mp hx).2.symm),
      List.length_replicate]
  have hge := List.suffOnes_le_maxOnes hk
  omega

/-- Every binary word `w` of length `n` is lexicographically at most `1^n`. -/
theorem wordLexLe_replicate_one {n : ℕ} {w : List (Fin 2)} (hw : w.length = n) :
    List.WordLexLe w (List.replicate n 1) := by
  rcases List.wordLexLe_total w (List.replicate n 1) with h | h
  · exact h
  · rcases h with hweq | hlex
    · rw [hweq]
      exact List.wordLexLe_refl _
    · obtain ⟨i, hi, _, hlt⟩ := exists_first_diff_of_lex (by simp [hw]) hlex
      have hiw : i < w.length := by
        rw [hw]
        simpa using hi
      have h1 : (List.replicate n (1 : Fin 2))[i]'hi = 1 := by simp
      have h2 : (w[i]'hiw).val < 2 := (w[i]'hiw).2
      have hlt' : (1 : ℕ) < (w[i]'hiw).val := by
        rw [h1] at hlt
        exact hlt
      omega

end SingletonAndExtremal

section PCharAndPalChar

/-- Suffix-ones lower bound for a least representative `w` of length `n` and `i ∈ [1, n]`:
`s_w(i) ≥ s_w(n) - s_w(n - i + 1)` if `s_w(n - i + 1) = s_w(n - i)`, and
`s_w(i) ≥ s_w(n) - s_w(n - i + 1) + 1` otherwise. -/
theorem suffOnes_ge_of_isLeastRep {n : ℕ} {w : List (Fin 2)} (hw : w.length = n)
    (hlr : isLeastRep w) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    w.suffOnes i ≥
      if w.suffOnes (n - i + 1) = w.suffOnes (n - i) then
        w.suffOnes n - w.suffOnes (n - i + 1)
      else w.suffOnes n - w.suffOnes (n - i + 1) + 1 := by
  have hsn : w.IsSuffixNormal := isLeastRep_iff_isSuffixNormal.mp hlr
  have hsi : w.suffOnes i = w.maxOnes i := (hsn i (hw ▸ hin)).symm
  have hpi : w.prefOnes i ≤ w.suffOnes i := hsi ▸ List.prefOnes_le_maxOnes (hw ▸ hin)
  have hadd := prefOnes_add_suffOnes (w := w) (i := i) (hw ▸ hin)
  have hsn_eq : w.suffOnes n = w.count 1 := List.suffOnes_of_le (hw ▸ le_rfl)
  have hmono : w.suffOnes (n - i) ≤ w.suffOnes (n - i + 1) :=
    List.suffCount_mono 1 w (Nat.le_succ _)
  have hstep : w.suffOnes (n - i + 1) ≤ w.suffOnes (n - i) + 1 :=
    List.suffCount_succ_le 1 w (n - i)
  have hle_sn : w.suffOnes (n - i + 1) ≤ w.suffOnes n :=
    List.suffCount_mono 1 w (by omega)
  rw [hw] at hadd
  split_ifs with heq <;> omega

/-- A palindrome of the form `1 :: v ++ [1]` has palindromic interior `v`. -/
theorem palindrome_of_one_cons_append_one {w v : List (Fin 2)}
    (hw : w.Palindrome) (heq : w = 1 :: v ++ [1]) : v.Palindrome := by
  rw [List.Palindrome.iff_reverse_eq] at hw ⊢
  rw [heq, List.cons_append, List.reverse_cons, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.cons_append, List.cons.injEq] at hw
  exact List.append_cancel_right hw.2

/-- Repaired recursion for a prefix-normal palindrome `w = 1 v 1 ∈ NPal(n)` (which forces
`v ∈ Pal(n - 2)`): `f_w(1) = 1`, `f_w(k) = p_v(k - 1) + 1` for `1 < k ≤ |w| - 1`, and
`f_w(|w|) = f_w(|v| + 1) + 1`. -/
theorem maxOnes_one_cons_append_one_repaired {n : ℕ} {w v : List (Fin 2)}
    (hw : w ∈ pnPalWords n) (heq : w = 1 :: v ++ [1]) :
    w.maxOnes 1 = 1 ∧
      (∀ k, 1 < k → k ≤ w.length - 1 → w.maxOnes k = v.prefOnes (k - 1) + 1) ∧
      w.maxOnes w.length = w.maxOnes (v.length + 1) + 1 := by
  obtain ⟨_, _, hpn⟩ := mem_pnPalWords.mp hw
  have hlen : w.length = v.length + 2 := by rw [heq]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hpn 1 (by omega), List.prefOnes_def, List.prefCount_def, heq]
    simp
  · intro k hk1 hk2
    rw [hpn k (by omega), List.prefOnes_def, List.prefCount_def, heq, List.cons_append]
    have hk_sub : k - 1 ≤ v.length := by omega
    have htake : (1 :: (v ++ [1])).take k = 1 :: (v ++ [1]).take (k - 1) := by
      rcases k with _ | k
      · omega
      · simp
    rw [htake, List.take_append_of_le_length hk_sub, List.count_cons, List.prefOnes_def,
      List.prefCount_def]
    simp
  · rw [hpn w.length le_rfl, hpn (v.length + 1) (by omega),
      List.prefOnes_of_le le_rfl, List.prefOnes_def, List.prefCount_def, heq]
    have htake2 : (1 :: v ++ [1]).take (v.length + 1) = 1 :: v := by
      rw [List.cons_append, List.take_succ_cons, List.take_left]
    rw [htake2, List.cons_append, List.count_cons, List.count_cons, List.count_append]
    simp

/-- Palindrome `maxOnes` recursion `f_w(k) = f_v(k - 1) + 1` for `1 < k ≤ |w| - 1` when
`w = 1 v 1 ∈ NPal(n)` and the interior `v` is also in `NPal(n - 2)`. -/
theorem maxOnes_one_cons_append_one_of_pn {n : ℕ} {w v : List (Fin 2)}
    (hw : w ∈ pnPalWords n) (hv : v ∈ pnPalWords (n - 2)) (heq : w = 1 :: v ++ [1]) :
    ∀ k, 1 < k → k ≤ w.length - 1 → w.maxOnes k = v.maxOnes (k - 1) + 1 := by
  obtain ⟨hvl, _, hvpn⟩ := mem_pnPalWords.mp hv
  have hrep := (maxOnes_one_cons_append_one_repaired hw heq).2.1
  intro k hk1 hk2
  have hlen : w.length = v.length + 2 := by rw [heq]; simp
  rw [hrep k hk1 hk2, hvpn (k - 1) (by omega)]

/-- Counterexample showing the `f_v(k - 1) + 1` recursion fails when `v` is not prefix normal:
`w = 10101 ∈ NPal(5) \ {0^5}` and `v = 010 ∈ Pal(3)` satisfy `w = 1 v 1`, yet
`f_w(2) = 1 ≠ 2 = f_v(1) + 1`. -/
theorem not_lempalrec_counterexample :
    ([1, 0, 1, 0, 1] : List (Fin 2)) ∈ pnPalWords 5 ∧
      ([1, 0, 1, 0, 1] : List (Fin 2)) ≠ List.replicate 5 0 ∧
      ([0, 1, 0] : List (Fin 2)) ∈ palWords 3 ∧
      ([1, 0, 1, 0, 1] : List (Fin 2)) = 1 :: [0, 1, 0] ++ [1] ∧
      ([1, 0, 1, 0, 1] : List (Fin 2)).maxOnes 2 ≠
        ([0, 1, 0] : List (Fin 2)).maxOnes (2 - 1) + 1 := by
  refine ⟨mem_pnPalWords.mpr ⟨rfl, List.Palindrome.of_reverse_eq rfl, by decide⟩,
    by decide, mem_palWords.mpr ⟨rfl, List.Palindrome.of_reverse_eq rfl⟩, rfl, by decide⟩

/-- General reversal-difference identity `s_w(i) = \overline{p}_w^R(i)` for any binary word
`w` of length `n` and `1 ≤ i ≤ n`. -/
theorem suffOnes_eq_revFun_overline_prefOnes_general {n : ℕ} {w : List (Fin 2)}
    (hw : w.length = n) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    w.suffOnes i = revFun n (overlineSeq n (prefOnes w)) i := by
  rw [revFun_overlineSeq_eq_sub (List.prefOnes_zero w)
    (fun j _ ↦ List.prefCount_mono 1 w (Nat.le_succ j)) hi1 hin]
  have hadd := suffOnes_add_prefOnes (w := w) (i := i) (hw ▸ hin)
  have hpn : w.prefOnes n = w.count 1 := List.prefOnes_of_le (hw ▸ le_rfl)
  rw [hw] at hadd
  omega

/-- For any palindrome `w ∈ Pal(n)` and `1 ≤ i ≤ n`, `s_w(i) = \overline{p}_w^R(i)`. -/
theorem suffOnes_eq_revFun_overline_prefOnes {n : ℕ} {w : List (Fin 2)}
    (hw : w ∈ palWords n) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    w.suffOnes i = revFun n (overlineSeq n (prefOnes w)) i :=
  suffOnes_eq_revFun_overline_prefOnes_general (mem_palWords.mp hw).1 hi1 hin

/-- Characterization of prefix-normal palindromes valid for all `w ∈ Σ^n` (including `0^n`):
`w ∈ NPal(n)` if and only if `f_w(i) = \overline{f}_w^R(i)` for all `1 ≤ i ≤ n`. -/
theorem mem_pnPalWords_iff_maxOnes_eq_revFun_overline {n : ℕ} {w : List (Fin 2)}
    (hw : w.length = n) :
    w ∈ pnPalWords n ↔
      ∀ i, 1 ≤ i → i ≤ n → w.maxOnes i = revFun n (overlineSeq n (maxOnes w)) i := by
  have hmono : ∀ j < n, w.maxOnes j ≤ w.maxOnes (j + 1) := fun j hj ↦
    List.maxFactorCount_mono 1 (Nat.le_succ j) (hw ▸ hj)
  constructor
  · intro hmem i hi1 hin
    obtain ⟨_, hpal, hpn⟩ := mem_pnPalWords.mp hmem
    have hsn : w.IsSuffixNormal := (hpal.isPrefixNormal_iff_isSuffixNormal).mp hpn
    rw [hsn i (hw ▸ hin),
      suffOnes_eq_revFun_overline_prefOnes_general hw hi1 hin,
      revFun_overlineSeq_eq_sub (List.prefOnes_zero w)
        (fun j _ ↦ List.prefCount_mono 1 w (Nat.le_succ j)) hi1 hin,
      revFun_overlineSeq_eq_sub (List.maxOnes_zero w) hmono hi1 hin,
      ← hpn n (hw ▸ le_rfl), ← hpn (n - i) (by omega)]
  · intro hchar
    let v := w.suffixNormalForm
    have hvlen : v.length = n := by simp [v, hw]
    have hvsn : v.IsSuffixNormal := List.isSuffixNormal_suffixNormalForm w
    have hveq : List.PrefixNormalEquiv v w := List.prefixNormalEquiv_suffixNormalForm w
    have hvmax : ∀ k ≤ n, v.maxOnes k = w.maxOnes k := fun k hk ↦
      hveq.2 k (hvlen ▸ hk)
    have hvps : ∀ k ≤ n, v.prefOnes k = v.suffOnes k := by
      intro k hk
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · rcases eq_or_ne k n with rfl | hkn
        · rw [List.prefOnes_of_le (hvlen ▸ le_rfl), List.suffOnes_of_le (hvlen ▸ le_rfl)]
        · let i := n - k
          have hi1 : 1 ≤ i := by omega
          have hin : i ≤ n := by omega
          have hik : n - i = k := by omega
          have h1 := hchar i hi1 hin
          have hvsn_n : v.suffOnes n = v.count 1 := List.suffOnes_of_le (hvlen ▸ le_rfl)
          rw [revFun_overlineSeq_eq_sub (List.maxOnes_zero w) hmono hi1 hin, hik,
            ← hvmax i hin, ← hvmax n le_rfl, ← hvmax k hk, hvsn i (hvlen ▸ hin),
            hvsn n (by omega), hvsn k (hvlen ▸ hk), hvsn_n] at h1
          have hadd := suffOnes_add_prefOnes (w := v) (i := i) (hvlen ▸ hin)
          have hadd_k := suffOnes_add_prefOnes (w := v) (i := k) (hvlen ▸ hk)
          rw [hvlen, hik] at hadd
          omega
    have hvpal : v.Palindrome := by
      refine List.Palindrome.of_reverse_eq ?_
      refine List.eq_of_prefOnes_eq (by simp) fun k hk ↦ ?_
      have hk' : k ≤ n := by simpa [hvlen] using hk
      rw [← List.suffOnes_eq_prefOnes_reverse, hvps k hk']
    have hvpn : v.IsPrefixNormal := (hvpal.isPrefixNormal_iff_isSuffixNormal).mpr hvsn
    have hvmem : v ∈ pnPalWords n := mem_pnPalWords.mpr ⟨hvlen, hvpal, hvpn⟩
    have hcard : (pnClass v).card = 1 := (card_pnClass_eq_one_iff hvlen).mpr hvmem
    have hwmem : w ∈ pnClass v := mem_pnClass.mpr (List.prefixNormalEquiv_symm hveq)
    have hvself : v ∈ pnClass v := mem_pnClass.mpr (List.prefixNormalEquiv_refl v)
    have hw_eq_v : w = v :=
      Finset.card_le_one.mp (le_of_eq hcard) w hwmem v hvself
    rwa [hw_eq_v]

end PCharAndPalChar

end Papers.arxiv_1905_11847
