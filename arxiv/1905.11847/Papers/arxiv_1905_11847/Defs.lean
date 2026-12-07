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

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.PrefixNormal
public import PaperLib.Combinatorics.Words.PrefixOrder
public import Mathlib.InformationTheory.Hamming

import Mathlib.Data.List.Lex

/-!
# Definitions and Basic API for Collapsing Prefix Normal Words (`arXiv:1905.11847v2`)

This module introduces the paper-specific definitions and elementary lemmas from Sections 2–4 of
Fleischmann, Kulczynski, Nowotka, and Poulsen (`arXiv:1905.11847v2`): parity of binary words,
prefix-normal equivalence classes, least representatives (`isLeastRep`), the maximal-one sum
`maxOnesSum`, palindromic and prefix-normal palindromic word sets, quotient cardinality
`pnQuotientCard`, serialized function reversal `revFun`, backward progress difference sequence
`overlineSeq`, the collapsing relation `collapses`, palindromic distance `palDist`,
palindromic-prefix length `palPrefLen`, and elementary extension identities under prepending `0` or
`1`.

## Source correspondence

- `prel.tex`:
  - binary word parity (`isEvenWord`, `isOddWord`),
  - pn-equivalence class `[v]_≡` (`pnClass`), least representative (`isLeastRep`), maximal-one sum
    `σ(w)` (`maxOnesSum`),
  - Remark `\ref{sufpref}` (`remark_sufpref`),
  - palindrome and prefix-normal palindrome sets `Pal(n)` (`palWords`), `NPal(n)` (`pnPalWords`),
    `npal(n)` (`npal`).
- `least.tex`:
  - Definition `\ref{fquer}` (`revFun`, `overlineSeq`, `overlineSeq_eq_sub`).
- `recursiveconstr.tex`:
  - Collapsing relation `w ↔ v` (`collapses`, `collapseClass`),
  - Remark `\ref{trivialextensionresults}` (`maxOnes_cons_zero_of_le`, `maxOnes_cons_one_mem`,
    `suffOnes_cons_of_le`),
  - Palindromic distance `p_d` (`palDist`) and palindromic prefix length `p_ℓ` (`palPrefLen`).

## Formalization notes

In Definition `\ref{fquer}` of `least.tex`, `\overline{f}_w` can take the value `0` (for example
on `0^n`), so its codomain is formalized as `ℕ` rather than `[n]`.
-/

public section

namespace Papers.arxiv_1905_11847

open List

section ParityAndClasses

/-- A nonempty binary word `w` is *even* if its last letter is `0`. -/
def isEvenWord (w : List (Fin 2)) : Prop :=
  w ≠ [] ∧ w.getLast? = some 0

lemma isEvenWord_def (w : List (Fin 2)) :
    isEvenWord w = (w ≠ [] ∧ w.getLast? = some 0) := by rfl

lemma isEvenWord_iff_getElem {w : List (Fin 2)} (hw : 0 < w.length) :
    isEvenWord w ↔ w[w.length - 1] = 0 := by
  have hne : w ≠ [] := List.ne_nil_of_length_pos hw
  rw [isEvenWord_def, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  simp [hne]

/-- A nonempty binary word `w` is *odd* if its last letter is `1`. -/
def isOddWord (w : List (Fin 2)) : Prop :=
  w ≠ [] ∧ w.getLast? = some 1

lemma isOddWord_def (w : List (Fin 2)) :
    isOddWord w = (w ≠ [] ∧ w.getLast? = some 1) := by rfl

lemma isOddWord_iff_getElem {w : List (Fin 2)} (hw : 0 < w.length) :
    isOddWord w ↔ w[w.length - 1] = 1 := by
  have hne : w ≠ [] := List.ne_nil_of_length_pos hw
  rw [isOddWord_def, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  simp [hne]

lemma isOddWord_iff_not_isEvenWord {w : List (Fin 2)} (hw : 0 < w.length) :
    isOddWord w ↔ ¬ isEvenWord w := by
  rw [isOddWord_iff_getElem hw, isEvenWord_iff_getElem hw]
  have hlt : w[w.length - 1].val < 2 := w[w.length - 1].2
  constructor
  · intro h1 h0
    rw [h1] at h0
    simp at h0
  · intro hne
    exact Fin.ext (by
      have h0 : w[w.length - 1].val ≠ 0 := fun hv ↦ hne (Fin.ext hv)
      omega)

/-- The prefix-normal equivalence class `[w]_≡` of `w` inside `{0, 1}^n` (`n = w.length`). -/
def pnClass (w : List (Fin 2)) : Finset (List (Fin 2)) :=
  (List.wordsOfLength (Fin 2) w.length).filter fun u ↦ List.PrefixNormalEquiv u w

lemma pnClass_def (w : List (Fin 2)) :
    pnClass w = (List.wordsOfLength (Fin 2) w.length).filter fun u ↦ List.PrefixNormalEquiv u w :=
  by rfl

@[simp, grind =] lemma mem_pnClass {u w : List (Fin 2)} :
    u ∈ pnClass w ↔ List.PrefixNormalEquiv u w := by
  rw [pnClass_def, Finset.mem_filter, List.mem_wordsOfLength]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

lemma pnClass_eq_iff {u v : List (Fin 2)} :
    pnClass u = pnClass v ↔ List.PrefixNormalEquiv u v := by
  constructor
  · intro h
    have hu : u ∈ pnClass v := by
      rw [← h, mem_pnClass]
      exact List.prefixNormalEquiv_refl u
    exact mem_pnClass.mp hu
  · intro huv
    ext x
    simp only [mem_pnClass]
    exact ⟨fun hxu ↦ List.prefixNormalEquiv_trans hxu huv,
      fun hxv ↦ List.prefixNormalEquiv_trans hxv (List.prefixNormalEquiv_symm huv)⟩

/-- A word `w` is a *least representative* (`LR`) of its class if `w ≤_lex v` for every
`v ∈ [w]_≡`. -/
def isLeastRep (w : List (Fin 2)) : Prop :=
  ∀ v : List (Fin 2), List.PrefixNormalEquiv v w → List.WordLexLe w v

lemma isLeastRep_def (w : List (Fin 2)) :
    isLeastRep w = ∀ v : List (Fin 2), List.PrefixNormalEquiv v w → List.WordLexLe w v := by rfl

lemma isLeastRep_iff_ball (w : List (Fin 2)) :
    isLeastRep w ↔ ∀ v ∈ List.wordsOfLength (Fin 2) w.length,
      List.PrefixNormalEquiv v w → List.WordLexLe w v := by
  rw [isLeastRep_def]
  constructor
  · intro h v _ hv
    exact h v hv
  · intro h v hv
    exact h v (List.mem_wordsOfLength.mpr hv.1) hv

/-- Decidability of `isLeastRep w` by testing lexicographic minimality over `wordsOfLength`. -/
instance instDecidableIsLeastRep (w : List (Fin 2)) : Decidable (isLeastRep w) := by
  let _instLex : DecidableRel (List.WordLexLe (α := Fin 2)) :=
    fun a b ↦ decidable_of_iff' (a = b ∨ List.Lex (· < ·) a b) List.wordLexLe_iff
  exact decidable_of_iff' _ (isLeastRep_iff_ball w)

/-- The maximal-one sum `σ(w) = ∑ i ∈ [1, |w|], f_w(i)`. -/
def maxOnesSum (w : List (Fin 2)) : ℕ :=
  ∑ i ∈ Finset.Icc 1 w.length, w.maxOnes i

lemma maxOnesSum_def (w : List (Fin 2)) :
    maxOnesSum w = ∑ i ∈ Finset.Icc 1 w.length, w.maxOnes i := by rfl

/-- The set `Pal(n)` of palindromes of length `n` over `{0, 1}`. -/
def palWords (n : ℕ) : Finset (List (Fin 2)) :=
  (List.wordsOfLength (Fin 2) n).filter List.Palindrome

lemma palWords_def (n : ℕ) :
    palWords n = (List.wordsOfLength (Fin 2) n).filter List.Palindrome := by rfl

@[simp, grind =] lemma mem_palWords {n : ℕ} {w : List (Fin 2)} :
    w ∈ palWords n ↔ w.length = n ∧ w.Palindrome := by
  rw [palWords_def, Finset.mem_filter, List.mem_wordsOfLength]

/-- The set `NPal(n)` of prefix-normal palindromes of length `n` over `{0, 1}`. -/
def pnPalWords (n : ℕ) : Finset (List (Fin 2)) :=
  (palWords n).filter List.IsPrefixNormal

lemma pnPalWords_def (n : ℕ) :
    pnPalWords n = (palWords n).filter List.IsPrefixNormal := by rfl

@[simp, grind =] lemma mem_pnPalWords {n : ℕ} {w : List (Fin 2)} :
    w ∈ pnPalWords n ↔ w.length = n ∧ w.Palindrome ∧ w.IsPrefixNormal := by
  rw [pnPalWords_def, Finset.mem_filter, mem_palWords, and_assoc]

/-- The count `npal(n) = |NPal(n)|` of prefix-normal palindromes of length `n`. -/
def npal (n : ℕ) : ℕ :=
  (pnPalWords n).card

lemma npal_def (n : ℕ) : npal n = (pnPalWords n).card := by rfl

/-- The quotient set `Σ^n / ≡_n` of prefix-normal equivalence classes of length `n`. -/
def pnQuotient (n : ℕ) : Finset (Finset (List (Fin 2))) :=
  (List.wordsOfLength (Fin 2) n).image pnClass

lemma pnQuotient_def (n : ℕ) :
    pnQuotient n = (List.wordsOfLength (Fin 2) n).image pnClass := by rfl

/-- The index `|Σ^n / ≡_n|` of prefix-normal equivalence at length `n`. -/
def pnQuotientCard (n : ℕ) : ℕ :=
  (pnQuotient n).card

lemma pnQuotientCard_def (n : ℕ) : pnQuotientCard n = (pnQuotient n).card := by rfl

/-- Basic reversal and bound properties relating `prefOnes`, `suffOnes`, `maxOnes`, and
prefix/suffix normality: `s_w = p_{w^R}`, `f_w = f_{w^R}`, `p_w(i), s_w(i) ≤ f_w(i)` for all
`i ≤ |w|`, and `w` is prefix normal iff `w^R` is suffix normal. -/
theorem remark_sufpref (w : List (Fin 2)) :
    (∀ i, w.suffOnes i = w.reverse.prefOnes i) ∧
      (∀ i, w.maxOnes i = w.reverse.maxOnes i) ∧
      (∀ i ≤ w.length, w.prefOnes i ≤ w.maxOnes i ∧ w.suffOnes i ≤ w.maxOnes i) ∧
      (w.IsPrefixNormal ↔ w.reverse.IsSuffixNormal) :=
  ⟨fun i ↦ List.suffOnes_eq_prefOnes_reverse w i,
    fun i ↦ (List.maxOnes_reverse w i).symm,
    fun _ hi ↦ ⟨List.prefOnes_le_maxOnes hi, List.suffOnes_le_maxOnes hi⟩,
    (List.isSuffixNormal_reverse_iff w).symm⟩

end ParityAndClasses

section SerializedFunctions

/-- Reversal `f^R` of a length-`n` 1-indexed sequence `f : ℕ → ℕ`, satisfying
`f^R(k) = f(n - k + 1)` for `1 ≤ k ≤ n` (and `0` outside `[1, n]`). -/
def revFun (n : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  if 1 ≤ k ∧ k ≤ n then f (n + 1 - k) else 0

lemma revFun_def (n : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    revFun n f k = if 1 ≤ k ∧ k ≤ n then f (n + 1 - k) else 0 := by rfl

@[simp] lemma revFun_apply {n : ℕ} {f : ℕ → ℕ} {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    revFun n f k = f (n + 1 - k) := by
  simp [revFun_def, hk1, hkn]

lemma revFun_apply_out {n : ℕ} {f : ℕ → ℕ} {k : ℕ} (h : ¬ (1 ≤ k ∧ k ≤ n)) :
    revFun n f k = 0 := by
  simp [revFun_def, h]

/-- Backward progress difference sequence `\overline{f}` of length `n`:
`\overline{f}(0) = f(n)`, `\overline{f}(1) = f(n) - f(0)`, and
`\overline{f}(k) = \overline{f}(k - 1) - (f(k - 1) - f(k - 2))` for `k ≥ 2`. -/
def overlineSeq (n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f n
  | 1 => f n - f 0
  | k + 2 => overlineSeq n f (k + 1) - (f (k + 1) - f k)

lemma overlineSeq_zero (n : ℕ) (f : ℕ → ℕ) : overlineSeq n f 0 = f n := by rfl

lemma overlineSeq_one (n : ℕ) (f : ℕ → ℕ) : overlineSeq n f 1 = f n - f 0 := by rfl

lemma overlineSeq_succ_succ (n : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    overlineSeq n f (k + 2) = overlineSeq n f (k + 1) - (f (k + 1) - f k) := by rfl

/-- Closed form `\overline{f}(k) = f(n) - f(k - 1)` for `1 ≤ k ≤ n + 1` whenever `f(0) = 0` and
`f` is nondecreasing up to `n`. -/
theorem overlineSeq_eq_sub {n : ℕ} {f : ℕ → ℕ} (hf0 : f 0 = 0)
    (hmono : ∀ j < n, f j ≤ f (j + 1)) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    overlineSeq n f k = f n - f (k - 1) := by
  rcases k with _ | k
  · omega
  · induction k with
    | zero => simp [overlineSeq_one, hf0]
    | succ k ih =>
      have hk_le : k + 1 ≤ n := by omega
      have hfk : f k ≤ f (k + 1) := hmono k (by omega)
      have hfn : f k ≤ f n := by
        clear ih
        have hind : ∀ m ≤ n, k ≤ m → f k ≤ f m := by
          intro m hm hkm
          induction m with
          | zero =>
            have : k = 0 := by omega
            subst this; exact le_rfl
          | succ m ihm =>
            rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
            · exact le_rfl
            · exact le_trans (ihm (by omega) (by omega)) (hmono m (by omega))
        exact hind n le_rfl (by omega)
      rw [overlineSeq_succ_succ, ih (by omega) (by omega)]
      simp only [Nat.add_sub_cancel]
      omega

/-- Closed form for the reversal of `\overline{f}`:
`\overline{f}^R(k) = f(n) - f(n - k)` for `1 ≤ k ≤ n`. -/
theorem revFun_overlineSeq_eq_sub {n : ℕ} {f : ℕ → ℕ} (hf0 : f 0 = 0)
    (hmono : ∀ j < n, f j ≤ f (j + 1)) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    revFun n (overlineSeq n f) k = f n - f (n - k) := by
  rw [revFun_apply hk1 hkn, overlineSeq_eq_sub hf0 hmono (by omega) (by omega)]
  have hsub : n + 1 - k - 1 = n - k := by omega
  rw [hsub]

end SerializedFunctions

section CollapsingAndPalindromicDistance

/-- Two binary words `w` and `v` *collapse* (`w ↔ v`) if `|w| = |v|` and `1 w ≡_{n+1} 1 v`. -/
def collapses (w v : List (Fin 2)) : Prop :=
  w.length = v.length ∧ List.PrefixNormalEquiv (1 :: w) (1 :: v)

lemma collapses_def (w v : List (Fin 2)) :
    collapses w v = (w.length = v.length ∧ List.PrefixNormalEquiv (1 :: w) (1 :: v)) := by rfl

lemma collapses_iff (w v : List (Fin 2)) :
    collapses w v ↔ List.PrefixNormalEquiv (1 :: w) (1 :: v) := by
  rw [collapses_def]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hlen := h.1
  rw [List.length_cons, List.length_cons, Nat.add_right_cancel_iff] at hlen
  exact hlen

/-- Decidability of `collapses w v` via prefix-normal equivalence of `1 :: w` and `1 :: v`. -/
instance instDecidableCollapses (w v : List (Fin 2)) : Decidable (collapses w v) :=
  decidable_of_iff' _ (collapses_iff w v)

/-- Reflexivity of the collapsing relation `collapses`. -/
theorem collapses_refl (w : List (Fin 2)) : collapses w w :=
  ⟨rfl, List.prefixNormalEquiv_refl _⟩

/-- Symmetry of the collapsing relation `collapses`. -/
theorem collapses_symm {w v : List (Fin 2)} (h : collapses w v) : collapses v w :=
  ⟨h.1.symm, List.prefixNormalEquiv_symm h.2⟩

/-- Transitivity of the collapsing relation `collapses`. -/
theorem collapses_trans {u v w : List (Fin 2)}
    (huv : collapses u v) (hvw : collapses v w) : collapses u w :=
  ⟨huv.1.trans hvw.1, List.prefixNormalEquiv_trans huv.2 hvw.2⟩

/-- The collapsing equivalence class `[w]_↔` in `{0, 1}^n` (`n = w.length`). -/
def collapseClass (w : List (Fin 2)) : Finset (List (Fin 2)) :=
  (List.wordsOfLength (Fin 2) w.length).filter fun v ↦ collapses w v

lemma collapseClass_def (w : List (Fin 2)) :
    collapseClass w = (List.wordsOfLength (Fin 2) w.length).filter fun v ↦ collapses w v := by
  rfl

@[simp, grind =] lemma mem_collapseClass {w v : List (Fin 2)} :
    v ∈ collapseClass w ↔ collapses w v := by
  rw [collapseClass_def, Finset.mem_filter, List.mem_wordsOfLength]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.symm, h⟩⟩

/-- Palindromic distance `p_d(w)` defined as the Hamming distance between the first half
`w[0 .. ⌊n/2⌋)` and the reversal of the second half `w[⌈n/2⌉ .. n)`. -/
def palDist (w : List (Fin 2)) : ℕ :=
  hammingDist (fun i : Fin (w.length / 2) ↦ w[i.1])
    (fun i : Fin (w.length / 2) ↦ w[w.length - 1 - i.1])

lemma palDist_def (w : List (Fin 2)) :
    palDist w = hammingDist (fun i : Fin (w.length / 2) ↦ w[i.1])
      (fun i : Fin (w.length / 2) ↦ w[w.length - 1 - i.1]) := by rfl

/-- `palDist w = 0` characterizes palindromes. -/
theorem palDist_eq_zero_iff (w : List (Fin 2)) : palDist w = 0 ↔ w.Palindrome := by
  rw [palDist_def, hammingDist_eq_zero, List.Palindrome.iff_reverse_eq]
  constructor
  · intro h
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    rw [List.getElem_reverse]
    have hlt : i < w.length / 2 ∨ w.length - 1 - i < w.length / 2 ∨
        i = w.length - 1 - i := by omega
    rcases hlt with hi | hir | heq
    · exact (congrFun h ⟨i, hi⟩).symm
    · have hcongr := congrFun h ⟨w.length - 1 - i, hir⟩
      dsimp only at hcongr
      have hidx : w.length - 1 - (w.length - 1 - i) = i := by omega
      have hget : w[w.length - 1 - (w.length - 1 - i)] = w[i] := by congr 1
      exact hcongr.trans hget
    · congr 1
      exact heq.symm
  · intro hr
    funext i
    have hi : i.1 < w.length := by omega
    have hget := congrArg (fun l : List (Fin 2) ↦ l[i.1]?) hr
    rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem?_eq_getElem hi,
      List.getElem_reverse] at hget
    exact (Option.some.inj hget).symm

/-- Palindromic prefix length `p_ℓ(w) = max { k ∈ [1, |w|] | p_d(w[0..k)) = 0 }`
(and `0` if `w = []`). -/
def palPrefLen (w : List (Fin 2)) : ℕ :=
  ((Finset.Icc 1 w.length).filter fun k ↦ palDist (w.take k) = 0).sup id

lemma palPrefLen_def (w : List (Fin 2)) :
    palPrefLen w = ((Finset.Icc 1 w.length).filter fun k ↦ palDist (w.take k) = 0).sup id := by
  rfl

lemma palPrefLen_nil : palPrefLen [] = 0 := by
  simp [palPrefLen_def]

end CollapsingAndPalindromicDistance

section ElementaryExtensions

private lemma infix_cons_iff {α : Type*} {a : α} {u w : List α} :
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

/-- Prepending `0` preserves `maxOnes` at all lengths `k ≤ w.length`. -/
theorem maxOnes_cons_zero_of_le (w : List (Fin 2)) {k : ℕ} (hk : k ≤ w.length) :
    maxOnes (0 :: w) k = maxOnes w k := by
  rcases k with _ | k
  · simp
  · apply le_antisymm
    · rw [maxOnes_def, maxFactorCount_le_iff (by simp; omega)]
      intro u hu hul
      rcases infix_cons_iff.mp hu with hpref | hinw
      · obtain ⟨t, ht⟩ := hpref
        cases u with
        | nil => simp at hul
        | cons a u' =>
          simp only [List.cons_append, List.cons.injEq] at ht
          rcases ht with ⟨rfl, hu'⟩
          have hu'w : u' <+: w := ⟨t, hu'⟩
          have hu'l : u'.length = k := by simpa using hul
          have hc : (0 :: u').count 1 = u'.count 1 := by simp
          rw [hc]
          have hle := List.infix_count_le_maxFactorCount 1 hu'w.isInfix
          have hmono := List.maxFactorCount_mono 1 (Nat.le_succ k) hk
          rw [hu'l, ← maxOnes_def] at hle
          rw [← maxOnes_def, ← maxOnes_def] at hmono
          change w.maxOnes k ≤ w.maxOnes (k + 1) at hmono
          exact hle.trans hmono
      · simpa [hul, maxOnes_def] using List.infix_count_le_maxFactorCount 1 hinw
    · rw [maxOnes_def, maxFactorCount_le_iff hk]
      intro u hu hul
      have hu' : u <:+: 0 :: w := hu.trans (List.suffix_cons 0 w).isInfix
      simpa [hul, maxOnes_def] using List.infix_count_le_maxFactorCount 1 hu'

/-- Prepending `0` preserves `maxOnes` at the full length `|w| + 1` as
`f_{0w}(|w|+1) = f_w(|w|)`. -/
theorem maxOnes_cons_zero_full (w : List (Fin 2)) :
    maxOnes (0 :: w) (w.length + 1) = maxOnes w w.length := by
  have hlen : (0 :: w).length = w.length + 1 := rfl
  rw [← hlen, maxOnes_length, maxOnes_length, List.count_cons]
  simp

/-- Prepending `1` to `w` changes `maxOnes` at length `k ≤ w.length` by `0` or `+1`. -/
theorem maxOnes_cons_one_mem (w : List (Fin 2)) {k : ℕ} (hk : k ≤ w.length) :
    maxOnes (1 :: w) k = maxOnes w k ∨ maxOnes (1 :: w) k = maxOnes w k + 1 := by
  rcases k with _ | k
  · simp
  · have hlo : maxOnes w (k + 1) ≤ maxOnes (1 :: w) (k + 1) := by
      rw [maxOnes_def, maxFactorCount_le_iff hk]
      intro u hu hul
      have hu' : u <:+: 1 :: w := hu.trans (List.suffix_cons 1 w).isInfix
      simpa [hul, maxOnes_def] using List.infix_count_le_maxFactorCount 1 hu'
    have hhi : maxOnes (1 :: w) (k + 1) ≤ maxOnes w (k + 1) + 1 := by
      rw [maxOnes_def, maxFactorCount_le_iff (by simp; omega)]
      intro u hu hul
      rcases infix_cons_iff.mp hu with hpref | hinw
      · cases u with
        | nil => simp at hul
        | cons a u' =>
          obtain ⟨t, ht⟩ := hpref
          simp only [List.cons_append, List.cons.injEq] at ht
          have hu'w : u' <+: w := ⟨t, ht.2⟩
          have hu'l : u'.length = k := by simpa using hul
          have hle := List.infix_count_le_maxFactorCount 1 hu'w.isInfix
          have hmono := List.maxFactorCount_mono 1 (Nat.le_succ k) hk
          have hc : (a :: u').count 1 ≤ u'.count 1 + 1 := by
            rw [List.count_cons]; split_ifs <;> omega
          rw [hu'l, ← maxOnes_def] at hle
          rw [← maxOnes_def, ← maxOnes_def] at hmono
          change w.maxOnes k ≤ w.maxOnes (k + 1) at hmono
          omega
      · have := List.infix_count_le_maxFactorCount 1 hinw
        rw [hul, ← maxOnes_def] at this
        omega
    omega

/-- Prepending a letter `x` preserves `suffOnes` at all suffix lengths `i ≤ w.length`. -/
theorem suffOnes_cons_of_le (x : Fin 2) (w : List (Fin 2)) {i : ℕ} (hi : i ≤ w.length) :
    suffOnes (x :: w) i = suffOnes w i := by
  rw [suffOnes_def, suffOnes_def, List.suffCount_def, List.suffCount_def, List.length_cons]
  have hsub : w.length + 1 - i = (w.length - i) + 1 := by omega
  rw [hsub, List.drop_succ_cons]

/-- At full length `w.length + 1`, prepending `0` preserves `suffOnes`:
`s_{0 w}(|w| + 1) = s_w(|w|)`. -/
theorem suffOnes_cons_zero_full (w : List (Fin 2)) :
    suffOnes (0 :: w) (w.length + 1) = suffOnes w w.length := by
  rw [suffOnes_of_le (by simp), suffOnes_of_le le_rfl, List.count_cons]
  simp

/-- At full length `w.length + 1`, prepending `1` increments `suffOnes`:
`s_{1 w}(|w| + 1) = s_w(|w|) + 1`. -/
theorem suffOnes_cons_one_full (w : List (Fin 2)) :
    suffOnes (1 :: w) (w.length + 1) = suffOnes w w.length + 1 := by
  rw [suffOnes_of_le (by simp), suffOnes_of_le le_rfl, List.count_cons]
  simp

end ElementaryExtensions

end Papers.arxiv_1905_11847
