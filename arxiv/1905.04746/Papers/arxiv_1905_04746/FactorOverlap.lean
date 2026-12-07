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
# Overlapping-Factor Compatibility and Interior Rigidity for Generalized Lyndon Words

This module establishes the overlapping-factor structural lemmas for finite generalized Lyndon
words straddling a chain of nonincreasing generalized Lyndon factors over an arbitrary alphabet `α`
(under standard Lean axioms): prefix compatibility across overlapping suffix/prefix
factorizations, the fractional-power dichotomy when the terminal prefix is at least as long as the
initial suffix, interior factor rigidity (repaired with `v.length ≤ u.length`, together with a
genuine counterexample on `Fin 2` under `List.altLexOrder` when `u.length < v.length` and the
explicit disproof `lemma9_literal_false`), and the strict length decrease when the initial suffix is
proper.

## Main declarations

- `Papers.arxiv_1905_04746.isFinGenLyndonFact_cons_concat_iff`:
  characterization of a finite nonincreasing generalized Lyndon factorization of the form
  `l₀ :: ls ++ [l_last]`.
- `Papers.arxiv_1905_04746.factorOverlap_prefixCompat`,
  `Papers.arxiv_1905_04746.factorOverlap_prefixCompat_flatten_append`,
  `Papers.arxiv_1905_04746.factorOverlap_chainPrefixCompat`: prefix compatibility `u ~ v` and
  `u ~ v ~ (ls.drop i).flatten ++ u` for every `i < ls.length` whenever `v ++ ls.flatten ++ u`
  is finite generalized Lyndon and `v ≠ []`, `u ≠ []`.
- `Papers.arxiv_1905_04746.factorOverlap_eq_or_strictPrefix_of_length_le`:
  fractional-power dichotomy showing that under `v.length ≤ u.length`, an initial block of
  `ls` equals `v` and the remaining factors are nonempty strict prefixes of `v`.
- `Papers.arxiv_1905_04746.factorOverlap_all_eq_of_length_le`,
  `Papers.arxiv_1905_04746.factorOverlap_flatten_eq_wordPow_of_length_le`,
  `Papers.arxiv_1905_04746.factorOverlap_all_eq_counterexample`,
  `Papers.arxiv_1905_04746.lemma9_literal_false`:
  repaired interior factor rigidity (`∀ l ∈ ls, l = v` when `v.length ≤ u.length`), explicit
  counterexample under `List.altLexOrder` when `u.length < v.length`, and disproof of the literal
  unrepaired statement.
- `Papers.arxiv_1905_04746.factorOverlap_length_lt_of_isProperSuffix`:
  if `v ≠ l₀` is a proper suffix of `l₀` and `ls ≠ []`, then `u.length < v.length`.

## Source correspondence

Corresponds to `main.tex` Section 5:
- `main.tex:235–248`: `factorOverlap_prefixCompat`,
  `factorOverlap_prefixCompat_flatten_append`, `factorOverlap_chainPrefixCompat` (with tacit
  nonemptiness `v ≠ []` and `u ≠ []` explicit).
- `main.tex:250–270`: `factorOverlap_eq_or_strictPrefix_of_length_le`.
- `main.tex:272–278`: `factorOverlap_all_eq_of_length_le`
  (with `v.length ≤ u.length`), `factorOverlap_all_eq_counterexample`, and `lemma9_literal_false`.
- `main.tex:280–285`: `factorOverlap_length_lt_of_isProperSuffix`.

## Formalization notes

Lemma 9 (, `main.tex:272–274`, `arXiv:1905.04746v2`) omits the hypothesis `|u| ≥ |v|`
(which is invoked in its own proof on `main.tex:276`). Under `List.altLexOrder` on `Fin 2`,
`l₀ = [0, 1, 0, 1, 0, 0]`, `v = [0, 1, 0, 0]`, `ls = [[0, 1]]`, `l_last = [0, 1]`, and `u = [0]`
satisfy all stated hypotheses yet `[0, 1] ≠ [0, 1, 0, 0]` (`factorOverlap_all_eq_counterexample`,
yielding `lemma9_literal_false`). The repaired formalization includes `v.length ≤ u.length`
(`factorOverlap_all_eq_of_length_le`).
-/

public section

namespace Papers.arxiv_1905_04746

/-! ### 1. Chain Factorization Accessors and Prefix-Order Helpers -/

section ChainAndPrefixHelpers
variable {α : Type*}

private lemma isPrefix_append_left {a x y : List α} (h : x <+: y) : a ++ x <+: a ++ y := by
  rcases h with ⟨t, rfl⟩; exact ⟨t, List.append_assoc a x t⟩

private lemma flatten_replicate_eq_wordPow (v : List α) (n : ℕ) :
    (List.replicate n v).flatten = v.wordPow n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, ih, List.wordPow_succ]

/-- Characterization of a finite nonincreasing generalized Lyndon factorization of the form
`l₀ :: ls ++ [l_last]`. -/
theorem isFinGenLyndonFact_cons_concat_iff {ord : ℕ → LinearOrder α}
    {l₀ l_last : List α} {ls : List (List α)} :
    List.IsFinGenLyndonFact ord (l₀ :: ls ++ [l_last]).flatten (l₀ :: ls ++ [l_last]) ↔
      List.IsGenLyndon ord l₀ ∧
        List.IsFinGenLyndonFact ord ls.flatten ls ∧
        List.IsGenLyndon ord l_last ∧
        (∀ (hls : ls ≠ []) (hl₀ : l₀ ≠ [])
          (h0 : ls[0]'(List.length_pos_of_ne_nil hls) ≠ []),
          InfiniteWord.InfGenLexLe ord
            (List.periodicWord (ls[0]'(List.length_pos_of_ne_nil hls)) h0)
            (List.periodicWord l₀ hl₀)) ∧
        (∀ (hls : ls ≠ []) (hlast : ls.getLast hls ≠ []) (hl_last : l_last ≠ []),
          InfiniteWord.InfGenLexLe ord (List.periodicWord l_last hl_last)
            (List.periodicWord (ls.getLast hls) hlast)) ∧
        (ls = [] → ∀ (hl₀ : l₀ ≠ []) (hl_last : l_last ≠ []),
          InfiniteWord.InfGenLexLe ord (List.periodicWord l_last hl_last)
            (List.periodicWord l₀ hl₀)) := by
  rw [List.cons_append, isFinGenLyndonFact_cons_iff, isFinGenLyndonFact_concat_iff]
  constructor
  · rintro ⟨_, hl₀, ⟨_, hls, hl_last, hlast⟩, hhead⟩
    refine ⟨hl₀, hls, hl_last, ?_, hlast, fun hnil hl₀_ne hl_last_ne ↦ ?_⟩
    · intro hls_ne hl₀_ne h0
      have hne : ls ++ [l_last] ≠ [] := by simp
      have hidx : (ls ++ [l_last])[0]'(List.length_pos_of_ne_nil hne) =
          ls[0]'(List.length_pos_of_ne_nil hls_ne) :=
        List.getElem_append_left (List.length_pos_of_ne_nil hls_ne)
      have hle := hhead hne hl₀_ne (hidx ▸ h0)
      rwa [periodicWord_congr hidx _ h0] at hle
    · subst hnil; exact hhead (by simp) hl₀_ne hl_last_ne
  · rintro ⟨hl₀, hls, hl_last, h0_ge, hlast_le, h0_last⟩
    refine ⟨rfl, hl₀, ⟨by simp, hls, hl_last, hlast_le⟩, fun hne hl₀_ne h0 ↦ ?_⟩
    by_cases hls_nil : ls = []
    · subst hls_nil; exact h0_last rfl hl₀_ne h0
    · have hidx : (ls ++ [l_last])[0]'(List.length_pos_of_ne_nil hne) =
          ls[0]'(List.length_pos_of_ne_nil hls_nil) :=
        List.getElem_append_left (List.length_pos_of_ne_nil hls_nil)
      have hle := h0_ge hls_nil hl₀_ne (hidx ▸ h0)
      rwa [periodicWord_congr hidx.symm _ h0] at hle

/-- Truncated prefix comparison `PrefixLe ord A B` restricts to any prefixes `x <+: A` and
`y <+: B`. -/
theorem PrefixLe.of_isPrefix {ord : ℕ → LinearOrder α} {A B x y : List α}
    (h : PrefixLe ord A B) (hx : x <+: A) (hy : y <+: B) : PrefixLe ord x y := by
  rcases hx with ⟨sx, rfl⟩; rcases hy with ⟨sy, rfl⟩
  rw [prefixLe_iff]
  have hL : min x.length y.length ≤ (x ++ sx).length := by rw [List.length_append]; omega
  have hR : min x.length y.length ≤ (y ++ sy).length := by rw [List.length_append]; omega
  have ht := h.genLexLe_take hL hR
  rwa [List.take_append_of_le_length (Nat.min_le_left _ _),
    List.take_append_of_le_length (Nat.min_le_right _ _)] at ht

/-- Equal-length `PrefixLe ord x y` coincides with `List.GenLexLe ord x y`. -/
theorem PrefixLe.genLexLe_of_length_eq {ord : ℕ → LinearOrder α} {x y : List α}
    (hlen : x.length = y.length) (h : PrefixLe ord x y) : List.GenLexLe ord x y := by
  rw [prefixLe_iff, hlen, Nat.min_self, List.take_length] at h
  rwa [← hlen, List.take_length] at h

/-- If `x` and `y` are finite prefixes of `w₁` and `w₂` with `w₁ ≤ w₂`, then `x ≲ y`. -/
theorem prefixLe_of_infPrefixCompat_of_infGenLexLe {ord : ℕ → LinearOrder α}
    {x y : List α} {w₁ w₂ : ℕ → α}
    (hx : InfPrefixCompat x w₁) (hy : InfPrefixCompat y w₂)
    (hle : InfiniteWord.InfGenLexLe ord w₁ w₂) : PrefixLe ord x y := by
  rw [prefixLe_iff]
  have htx : x.take (min x.length y.length) = List.infPrefix w₁ (min x.length y.length) := by
    conv_lhs => arg 2; rw [← infPrefixCompat_iff.mp hx]
    rw [List.infPrefix_take, Nat.min_eq_left (Nat.min_le_left _ _)]
  have hty : y.take (min x.length y.length) = List.infPrefix w₂ (min x.length y.length) := by
    conv_lhs => arg 2; rw [← infPrefixCompat_iff.mp hy]
    rw [List.infPrefix_take, Nat.min_eq_left (Nat.min_le_right _ _)]
  rw [htx, hty]
  exact infGenLexLe_genLexLe_infPrefix hle (min x.length y.length)

/-- If `x` is a finite prefix of `w₁` and `w₂ ≤ w₁`, then `w₂ ≲ x`. -/
theorem infPrefixLe_of_infPrefixCompat_of_infGenLexLe {ord : ℕ → LinearOrder α}
    {x : List α} {w₁ w₂ : ℕ → α} (hx : InfPrefixCompat x w₁)
    (hle : InfiniteWord.InfGenLexLe ord w₂ w₁) : InfPrefixLe ord w₂ x := by
  rw [infPrefixLe_iff]
  conv_rhs => rw [← infPrefixCompat_iff.mp hx]
  exact infGenLexLe_genLexLe_infPrefix hle x.length

/-- If `x` is a finite prefix of `w₁` and `w₁ ≤ w₂`, then `x ≲ w₂`. -/
theorem finPrefixLeInf_of_infPrefixCompat_of_infGenLexLe {ord : ℕ → LinearOrder α}
    {x : List α} {w₁ w₂ : ℕ → α} (hx : InfPrefixCompat x w₁)
    (hle : InfiniteWord.InfGenLexLe ord w₁ w₂) : FinPrefixLeInf ord x w₂ := by
  rw [finPrefixLeInf_iff]
  conv_lhs => rw [← infPrefixCompat_iff.mp hx]
  exact infGenLexLe_genLexLe_infPrefix hle x.length

/-- Any prefix `u <+: v` of a finite prefix `v` of `w` is also a prefix of `w`. -/
theorem InfPrefixCompat.of_isPrefix {u v : List α} {w : ℕ → α}
    (hv : InfPrefixCompat v w) (hpref : u <+: v) : InfPrefixCompat u w := by
  rw [infPrefixCompat_iff]
  conv_rhs => rw [List.prefix_iff_eq_take.mp hpref, ← infPrefixCompat_iff.mp hv]
  rw [List.infPrefix_take, Nat.min_eq_left hpref.length_le]

/-- Any two finite prefixes of the same right-infinite word `w` are prefix-compatible. -/
theorem PrefixCompat.of_infPrefixCompat {u v : List α} {w : ℕ → α}
    (hu : InfPrefixCompat u w) (hv : InfPrefixCompat v w) : PrefixCompat u v := by
  rw [prefixCompat_iff_take_min]
  conv_lhs => arg 2; rw [← infPrefixCompat_iff.mp hu]
  conv_rhs => arg 2; rw [← infPrefixCompat_iff.mp hv]
  rw [List.infPrefix_take, List.infPrefix_take, Nat.min_eq_left (Nat.min_le_left _ _),
    Nat.min_eq_left (Nat.min_le_right _ _)]

/-- Prepending `u` preserves `InfPrefixCompat · (List.periodicWord u hu)`. -/
theorem InfPrefixCompat.append_periodicWord {u t : List α} (hu : u ≠ [])
    (ht : InfPrefixCompat t (List.periodicWord u hu)) :
    InfPrefixCompat (u ++ t) (List.periodicWord u hu) := by
  rw [infPrefixCompat_iff, List.length_append]
  calc
    List.infPrefix (List.periodicWord u hu) (u.length + t.length)
      = List.infPrefix (infPrepend u (List.periodicWord u hu)) (u.length + t.length) := by
          rw [infPrepend_self_periodicWord]
    _ = u ++ List.infPrefix (List.periodicWord u hu) t.length :=
          infPrefix_infPrepend_add u _ t.length
    _ = u ++ t := by rw [infPrefixCompat_iff.mp ht]

/-- Prepending `u.wordPow m` preserves `InfPrefixCompat · (List.periodicWord u hu)`. -/
theorem InfPrefixCompat.append_wordPow_periodicWord {u t : List α} (hu : u ≠ []) (m : ℕ)
    (ht : InfPrefixCompat t (List.periodicWord u hu)) :
    InfPrefixCompat (u.wordPow m ++ t) (List.periodicWord u hu) := by
  induction m with
  | zero => simpa using ht
  | succ m ih => rw [List.wordPow_succ, List.append_assoc]; exact ih.append_periodicWord hu

/-- Three words `u, v, w` with `PrefixCompat u v` and `PrefixCompat v w` form a chain
`ChainPrefixCompat [u, v, w]`. -/
theorem chainPrefixCompat_triple_of_prefixCompat {u v w : List α}
    (huv : PrefixCompat u v) (hvw : PrefixCompat v w) : ChainPrefixCompat [u, v, w] := by
  rw [chainPrefixCompat_triple_iff]
  set m := min u.length (min v.length w.length)
  have hm_uv : m ≤ min u.length v.length :=
    le_min (Nat.min_le_left _ _) ((Nat.min_le_right _ _).trans (Nat.min_le_left _ _))
  have h1 : u.take m = v.take m := by
    have ht := congrArg (List.take m) (prefixCompat_iff_take_min.mp huv)
    rwa [List.take_take, List.take_take, Nat.min_eq_left hm_uv] at ht
  have h2 : v.take m = w.take m := by
    have ht := congrArg (List.take m) (prefixCompat_iff_take_min.mp hvw)
    rwa [List.take_take, List.take_take, Nat.min_eq_left (Nat.min_le_right _ _)] at ht
  exact ⟨h1, h2⟩

private lemma chain_last_le_head {ord : ℕ → LinearOrder α} {l₀ l_last : List α}
    {ls : List (List α)}
    (hfact : List.IsFinGenLyndonFact ord (l₀ :: ls ++ [l_last]).flatten (l₀ :: ls ++ [l_last])) :
    let hl₀ := (isFinGenLyndonFact_cons_concat_iff.mp hfact).1
    let hl_last := (isFinGenLyndonFact_cons_concat_iff.mp hfact).2.2.1
    InfiniteWord.InfGenLexLe ord
      (List.periodicWord l_last hl_last.ne_nil) (List.periodicWord l₀ hl₀.ne_nil) := by
  obtain ⟨hl₀, hls, hl_last, h0_ge, hlast_le, h0_last⟩ :=
    isFinGenLyndonFact_cons_concat_iff.mp hfact
  by_cases hls_nil : ls = []
  · exact h0_last hls_nil hl₀.ne_nil hl_last.ne_nil
  · have hpos : 0 < ls.length := List.length_pos_of_ne_nil hls_nil
    have hls_all := ((List.isFinGenLyndonFact_def _ _ _).mp hls).2.1
    have h0_ne : ls[0] ≠ [] := (hls_all _ (List.getElem_mem hpos)).ne_nil
    have hlast_ne : ls.getLast hls_nil ≠ [] := (hls_all _ (List.getLast_mem hls_nil)).ne_nil
    have hmid : InfiniteWord.InfGenLexLe ord
        (List.periodicWord (ls.getLast hls_nil) hlast_ne) (List.periodicWord ls[0] h0_ne) := by
      have hidx := List.getLast_eq_getElem hls_nil
      have hge := periodicWord_ge_of_isFinGenLyndonFact_le hls (Nat.zero_le (ls.length - 1))
        (Nat.sub_lt hpos Nat.one_pos) h0_ne (hidx ▸ hlast_ne)
      rwa [periodicWord_congr hidx.symm _ hlast_ne] at hge
    exact InfiniteWord.infGenLexLe_trans (hlast_le hls_nil hlast_ne hl_last.ne_nil)
      (InfiniteWord.infGenLexLe_trans hmid (h0_ge hls_nil hl₀.ne_nil h0_ne))

private lemma chain_getElem_le_head {ord : ℕ → LinearOrder α} {l₀ l_last : List α}
    {ls : List (List α)}
    (hfact : List.IsFinGenLyndonFact ord (l₀ :: ls ++ [l_last]).flatten (l₀ :: ls ++ [l_last]))
    {i : ℕ} (hi : i < ls.length) :
    let hl₀ := (isFinGenLyndonFact_cons_concat_iff.mp hfact).1
    let hls := (isFinGenLyndonFact_cons_concat_iff.mp hfact).2.1
    let hli := (((List.isFinGenLyndonFact_def _ _ _).mp hls).2.1 ls[i]
      (List.getElem_mem hi)).ne_nil
    InfiniteWord.InfGenLexLe ord (List.periodicWord ls[i] hli)
      (List.periodicWord l₀ hl₀.ne_nil) := by
  obtain ⟨hl₀, hls, _, h0_ge, _, _⟩ := isFinGenLyndonFact_cons_concat_iff.mp hfact
  have hls_ne : ls ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hls_all := ((List.isFinGenLyndonFact_def _ _ _).mp hls).2.1
  have h0_ne : ls[0]'(List.length_pos_of_ne_nil hls_ne) ≠ [] :=
    (hls_all _ (List.getElem_mem (List.length_pos_of_ne_nil hls_ne))).ne_nil
  have hli : ls[i] ≠ [] := (hls_all _ (List.getElem_mem hi)).ne_nil
  exact InfiniteWord.infGenLexLe_trans
    (periodicWord_ge_of_isFinGenLyndonFact_le hls (Nat.zero_le i) hi h0_ne hli)
    (h0_ge hls_ne hl₀.ne_nil h0_ne)

private lemma infPrefixCompat_of_wordPow_append_genLexLt {ord : ℕ → LinearOrder α}
    {v x S : List α} (hv : v ≠ []) {K : ℕ} (hK : 1 ≤ K)
    (hlt : List.GenLexLt ord (v.wordPow K ++ x ++ S) (x ++ S ++ v.wordPow K))
    (hfin : FinPrefixLeInf ord x (List.periodicWord v hv)) :
    InfPrefixCompat x (List.periodicWord v hv) := by
  classical
  by_contra hnot
  rw [infPrefixCompat_iff] at hnot
  have hex : ∃ k : ℕ, ∃ _ : k < x.length, x[k] ≠ List.periodicWord v hv k := by
    by_contra hall; push Not at hall; apply hnot
    refine List.ext_getElem (by simp) fun k _ hk₂ ↦ ?_
    rw [List.getElem_infPrefix]; exact (hall k hk₂).symm
  set k := Nat.find hex
  have hk_lt : k < x.length := (Nat.find_spec hex).1
  have hk_ne : x[k] ≠ List.periodicWord v hv k := (Nat.find_spec hex).2
  have hmin : ∀ j (hj : j < k), x[j]'(lt_trans hj hk_lt) = List.periodicWord v hv j :=
    fun j hj ↦ by have hno := Nat.find_min hex hj; push Not at hno; exact hno (lt_trans hj hk_lt)
  have hK_pos : 0 < (v.wordPow K).length := by
    rw [List.length_wordPow]; exact Nat.mul_pos hK (List.length_pos_of_ne_nil hv)
  set L := v.wordPow K ++ x ++ S
  set R := x ++ S ++ v.wordPow K
  have hL_elem : ∀ j ≤ k, ∃ hjL : j < L.length, L[j]'hjL = List.periodicWord v hv j := by
    intro j hj
    have hj_kx : j < (v.wordPow K ++ x).length := by rw [List.length_append]; omega
    have hj_L : j < L.length := by
      dsimp only [L]; rw [List.length_append]; exact lt_of_lt_of_le hj_kx (Nat.le_add_right _ _)
    refine ⟨hj_L, ?_⟩
    dsimp only [L]; rw [List.getElem_append_left hj_kx]
    by_cases hj1 : j < (v.wordPow K).length
    · rw [List.getElem_append_left hj1]
      have hmul : List.infPrefix (List.periodicWord v hv) (K * v.length) = v.wordPow K :=
        infPrefix_periodicWord_mul hv K
      have hj_inf : j < (List.infPrefix (List.periodicWord v hv) (K * v.length)).length := by
        simpa only [hmul] using hj1
      have hg := congrArg (fun l : List α ↦ l[j]?) hmul
      rw [List.getElem?_eq_getElem hj_inf, List.getElem?_eq_getElem hj1,
        Option.some.injEq, List.getElem_infPrefix] at hg
      exact hg.symm
    · have hge : (v.wordPow K).length ≤ j := Nat.not_lt.mp hj1
      rw [List.getElem_append_right hge, hmin (j - (v.wordPow K).length) (by omega)]
      have hdrop := congrFun (infDrop_periodicWord_mul v hv K) (j - (v.wordPow K).length)
      rw [infDrop_apply, ← List.length_wordPow v K, Nat.add_sub_of_le hge] at hdrop
      exact hdrop.symm
  have hR_elem : ∀ j (hj : j ≤ k),
      ∃ hjR : j < R.length, R[j]'hjR = x[j]'(lt_of_le_of_lt hj hk_lt) := fun j hj ↦ by
    have hj_x : j < x.length := lt_of_le_of_lt hj hk_lt
    have hj_xS : j < (x ++ S).length := by rw [List.length_append]; omega
    have hj_R : j < R.length := by
      dsimp only [R]; rw [List.length_append]; exact lt_of_lt_of_le hj_xS (Nat.le_add_right _ _)
    refine ⟨hj_R, ?_⟩
    dsimp only [R]; rw [List.getElem_append_left hj_xS, List.getElem_append_left hj_x]
  have hpos_lt : List.posLt ord k (x[k]'hk_lt) (List.periodicWord v hv k) := by
    rw [finPrefixLeInf_iff] at hfin
    obtain ⟨k', _, _, htk', hab'⟩ := (List.genLexLt_iff_exists_index_of_length_eq (by simp)).mp
      (genLexLt_of_genLexLe_of_ne hfin (Ne.symm hnot))
    rcases lt_trichotomy k' k with hklt | rfl | hkgt
    · rw [List.getElem_infPrefix] at hab'; exact absurd (hmin k' hklt) (List.posLt_ne hab')
    · simpa only [List.getElem_infPrefix] using hab'
    · have hg := congrArg (fun l : List α ↦ l[k]?) htk'
      rw [List.getElem?_eq_getElem (by simp [hkgt, hk_lt]),
        List.getElem?_eq_getElem (by simp [hkgt, hk_lt]),
        Option.some.injEq, List.getElem_take, List.getElem_take, List.getElem_infPrefix] at hg
      exact absurd hg hk_ne
  obtain ⟨hk_R, hRk⟩ := hR_elem k le_rfl
  obtain ⟨hk_L, hLk⟩ := hL_elem k le_rfl
  have htake_eq : R.take k = L.take k := by
    refine List.ext_getElem (by simp [hk_R.le, hk_L.le]) fun j hj₁ _ ↦ ?_
    have hj_k : j < k := by simpa only [List.length_take, Nat.min_eq_left hk_R.le] using hj₁
    obtain ⟨_, hRj⟩ := hR_elem j hj_k.le; obtain ⟨_, hLj⟩ := hL_elem j hj_k.le
    rw [List.getElem_take, List.getElem_take, hRj, hLj, hmin j hj_k]
  exact List.genLexLt_asymm hlt (List.genLexLt_iff_strictPrefix_or_exists_index.mpr
    (Or.inr ⟨k, hk_R, hk_L, htake_eq, by rwa [hRk, hLk]⟩))

private lemma factorOverlap_eq_of_prev_eq_of_isPrefix_drop {ord : ℕ → LinearOrder α}
    {l₀ l_last v u : List α} {ls : List (List α)}
    (hw : List.IsGenLyndon ord (v ++ ls.flatten ++ u))
    (hfact : List.IsFinGenLyndonFact ord (l₀ :: ls ++ [l_last]).flatten (l₀ :: ls ++ [l_last]))
    (hv : v ≠ []) (hv_suf : v <:+ l₀)
    {i : ℕ} (hi : i < ls.length) (hprev : ∀ j (hj : j < i), ls[j]'(lt_trans hj hi) = v)
    (hv_S : v <+: (ls.drop (i + 1)).flatten ++ u) : ls[i] = v := by
  obtain ⟨hl₀, hls, _, _, _, _⟩ := isFinGenLyndonFact_cons_concat_iff.mp hfact
  have htake_eq : (ls.take i).flatten = v.wordPow i := by
    have hrep : ls.take i = List.replicate i v := by
      refine List.ext_getElem (by simp [hi.le]) fun j hj₁ _ ↦ ?_
      rw [List.getElem_take, List.getElem_replicate]
      exact hprev j (by simpa only [List.length_take, Nat.min_eq_left hi.le] using hj₁)
    rw [hrep, flatten_replicate_eq_wordPow]
  set l := ls[i]
  have hl_lyn : List.IsGenLyndon ord l :=
    ((List.isFinGenLyndonFact_def _ _ _).mp hls).2.1 l (List.getElem_mem hi)
  have hl_ne : l ≠ [] := hl_lyn.ne_nil
  set S := (ls.drop (i + 1)).flatten ++ u
  have hw_split : v ++ ls.flatten ++ u = v.wordPow (i + 1) ++ (l ++ S) := by
    conv_lhs => rw [← List.take_append_drop i ls, List.drop_eq_getElem_cons hi,
      List.flatten_append, List.flatten_cons, htake_eq]
    simp only [List.append_assoc, l, S, List.wordPow_succ]
  have hlt_rot : List.GenLexLt ord (v.wordPow (i + 1) ++ l ++ S)
      (l ++ S ++ v.wordPow (i + 1)) := by
    rw [List.append_assoc]
    exact (List.isGenLyndon_iff.mp hw).2 (v.wordPow (i + 1)) (l ++ S)
      (wordPow_ne_nil hv (by omega)) (List.append_ne_nil_of_left_ne_nil hl_ne S) hw_split
  have hl_le_v : InfiniteWord.InfGenLexLe ord (List.periodicWord l hl_ne)
      (List.periodicWord v hv) :=
    InfiniteWord.infGenLexLe_trans (chain_getElem_le_head hfact hi)
      (periodicWord_le_of_isSuffix_of_isGenLyndon hl₀ hv hv_suf)
  have hl_inf_v : InfPrefixCompat l (List.periodicWord v hv) :=
    infPrefixCompat_of_wordPow_append_genLexLt hv (by omega) hlt_rot
      (finPrefixLeInf_of_infPrefixCompat_of_infGenLexLe
        (infPrefixCompat_self_periodicWord l hl_ne) hl_le_v)
  have hw_pref_vl : (v.wordPow (i + 1) ++ l ++ S).take (v.length + l.length) = v ++ l := by
    have hlen_w : v.length + l.length ≤ (v.wordPow (i + 1) ++ l).length := by
      rw [List.length_append, List.length_wordPow]
      have : v.length ≤ (i + 1) * v.length := Nat.le_mul_of_pos_left v.length (by omega)
      omega
    rw [List.take_append_of_le_length hlen_w,
      ← infPrefixCompat_iff.mp (hl_inf_v.append_wordPow_periodicWord hv (i + 1)),
      List.infPrefix_take, Nat.min_eq_left hlen_w, ← List.length_append,
      infPrefixCompat_iff.mp (hl_inf_v.append_periodicWord hv)]
  have hrot_pref_lv : (l ++ S ++ v.wordPow (i + 1)).take (v.length + l.length) = l ++ v := by
    have hlv_pref : l ++ v <+: l ++ S ++ v.wordPow (i + 1) :=
      (isPrefix_append_left hv_S).trans (List.prefix_append _ _)
    have htake := List.prefix_iff_eq_take.mp hlv_pref
    rw [List.length_append, Nat.add_comm l.length v.length] at htake
    exact htake.symm
  have hvl_le_lv : List.GenLexLe ord (v ++ l) (l ++ v) :=
    (PrefixLe.of_isPrefix (prefixLe_of_genLexLe (genLexLt_genLexLe hlt_rot))
      (hw_pref_vl ▸ List.take_prefix (v.length + l.length) _)
      (hrot_pref_lv ▸ List.take_prefix (v.length + l.length) _)).genLexLe_of_length_eq
        (by simp [Nat.add_comm])
  have hcomm : l ++ v = v ++ l := List.genLexLe_antisymm
    ((periodicWord_le_iff_genLexLe_append ord hl_ne hv).mp hl_le_v) hvl_le_lv
  have homega_eq : List.periodicWord v hv = List.periodicWord l hl_ne :=
    (periodicWord_eq_iff_commute hv hl_ne).mpr hcomm.symm
  have hl0_eq_v : List.periodicWord l₀ hl₀.ne_nil = List.periodicWord v hv :=
    InfiniteWord.infGenLexLe_antisymm (periodicWord_le_of_isSuffix_of_isGenLyndon hl₀ hv hv_suf)
      (homega_eq ▸ chain_getElem_le_head hfact hi)
  have hv_eq_l₀ : v = l₀ :=
    eq_of_isSuffix_of_periodicWord_eq_of_isGenLyndon hl₀ hv hv_suf hl0_eq_v.symm
  exact eq_of_isGenLyndon_of_periodicWord_eq hl_lyn (hv_eq_l₀ ▸ hl₀) homega_eq.symm

end ChainAndPrefixHelpers

/-! ### 2. Overlapping-Factor Prefix Compatibility (Lemma 7 ) -/

section LemmaU
variable {α : Type*}

private lemma factorOverlap_prefixCompat_uv {ord : ℕ → LinearOrder α}
    {l₀ l_last v u : List α} {ls : List (List α)}
    (hw : List.IsGenLyndon ord (v ++ ls.flatten ++ u))
    (hfact : List.IsFinGenLyndonFact ord (l₀ :: ls ++ [l_last]).flatten (l₀ :: ls ++ [l_last]))
    (hv : v ≠ []) (hu : u ≠ []) (hv_suf : v <:+ l₀) (hu_pref : u <+: l_last) :
    PrefixCompat u v := by
  obtain ⟨hl₀, _, hl_last, _, _, _⟩ := isFinGenLyndonFact_cons_concat_iff.mp hfact
  have hlt_rot : List.GenLexLt ord ((v ++ ls.flatten) ++ u) (u ++ (v ++ ls.flatten)) :=
    (List.isGenLyndon_iff.mp hw).2 (v ++ ls.flatten) u
      (List.append_ne_nil_of_left_ne_nil hv _) hu rfl
  have hvu : PrefixLe ord v u :=
    PrefixLe.of_isPrefix (prefixLe_of_genLexLe (genLexLt_genLexLe hlt_rot))
      ((List.prefix_append v ls.flatten).trans (List.prefix_append _ u))
      (List.prefix_append u (v ++ ls.flatten))
  have hlast_le_v : InfiniteWord.InfGenLexLe ord
      (List.periodicWord l_last hl_last.ne_nil) (List.periodicWord v hv) :=
    InfiniteWord.infGenLexLe_trans (chain_last_le_head hfact)
      (periodicWord_le_of_isSuffix_of_isGenLyndon hl₀ hv hv_suf)
  have huv : PrefixLe ord u v :=
    prefixLe_of_infPrefixCompat_of_infGenLexLe
      (infPrefixCompat_periodicWord_of_isPrefix hl_last.ne_nil hu_pref)
      (infPrefixCompat_self_periodicWord v hv) hlast_le_v
  exact prefixCompat_iff_prefixLe_and_prefixLe.mpr ⟨huv, hvu⟩

private lemma factorOverlap_prefixLe_v_drop {ord : ℕ → LinearOrder α}
    {l₀ l_last v u : List α} {ls : List (List α)}
    (hw : List.IsGenLyndon ord (v ++ ls.flatten ++ u))
    (hfact : List.IsFinGenLyndonFact ord (l₀ :: ls ++ [l_last]).flatten (l₀ :: ls ++ [l_last]))
    (hv : v ≠ []) {i : ℕ} (hi_lt : i < ls.length) :
    PrefixLe ord v ((ls.drop i).flatten ++ u) := by
  obtain ⟨_, hls, _, _, _, _⟩ := isFinGenLyndonFact_cons_concat_iff.mp hfact
  have hl_ne : ls[i] ≠ [] :=
    (((List.isFinGenLyndonFact_def _ _ _).mp hls).2.1 _ (List.getElem_mem hi_lt)).ne_nil
  set S0 := (ls.drop i).flatten ++ u
  have hS0_ne : S0 ≠ [] := by
    dsimp only [S0]; rw [List.drop_eq_getElem_cons hi_lt, List.flatten_cons, List.append_assoc]
    exact List.append_ne_nil_of_left_ne_nil hl_ne _
  have hw_split : v ++ ls.flatten ++ u = (v ++ (ls.take i).flatten) ++ S0 := by
    conv_lhs => rw [← List.take_append_drop i ls, List.flatten_append, List.append_assoc]
    simp only [List.append_assoc, S0]
  have hlt_rot := (List.isGenLyndon_iff.mp hw).2 (v ++ (ls.take i).flatten) S0
    (List.append_ne_nil_of_left_ne_nil hv _) hS0_ne hw_split
  exact PrefixLe.of_isPrefix (prefixLe_of_genLexLe (genLexLt_genLexLe hlt_rot))
    ((List.prefix_append v (ls.take i).flatten).trans (List.prefix_append _ S0))
    (List.prefix_append S0 (v ++ (ls.take i).flatten))

private lemma factorOverlap_isPrefix_drop_step {ord : ℕ → LinearOrder α}
    {l₀ l_last v u : List α} {ls : List (List α)}
    (hw : List.IsGenLyndon ord (v ++ ls.flatten ++ u))
    (hfact : List.IsFinGenLyndonFact ord (l₀ :: ls ++ [l_last]).flatten (l₀ :: ls ++ [l_last]))
    (hv : v ≠ []) (hv_suf : v <:+ l₀) {i : ℕ} (hi_lt : i < ls.length)
    (hv_S1 : v <+: (ls.drop (i + 1)).flatten ++ u) :
    v <+: (ls.drop i).flatten ++ u := by
  obtain ⟨hl₀, hls, _, _, _, _⟩ := isFinGenLyndonFact_cons_concat_iff.mp hfact
  set l := ls[i]
  have hl_ne : l ≠ [] :=
    (((List.isFinGenLyndonFact_def _ _ _).mp hls).2.1 l (List.getElem_mem hi_lt)).ne_nil
  set S0 := (ls.drop i).flatten ++ u
  have hS0_eq : S0 = l ++ ((ls.drop (i + 1)).flatten ++ u) := by
    dsimp only [S0]; rw [List.drop_eq_getElem_cons hi_lt, List.flatten_cons, List.append_assoc]
  have hlv_pref_S0 : l ++ v <+: S0 := by rw [hS0_eq]; exact isPrefix_append_left hv_S1
  have hv_le_lv : PrefixLe ord v (l ++ v) :=
    PrefixLe.of_isPrefix (factorOverlap_prefixLe_v_drop hw hfact hv hi_lt)
      List.prefix_rfl hlv_pref_S0
  have hl_le_v : InfiniteWord.InfGenLexLe ord (List.periodicWord l hl_ne)
      (List.periodicWord v hv) :=
    InfiniteWord.infGenLexLe_trans (chain_getElem_le_head hfact hi_lt)
      (periodicWord_le_of_isSuffix_of_isGenLyndon hl₀ hv hv_suf)
  have hv_inf_l : InfPrefixCompat v (List.periodicWord l hl_ne) :=
    infPrefixCompat_periodicWord_of_infPrefixLe_of_prefixLe hl_ne le_rfl
      (infPrefixLe_of_infPrefixCompat_of_infGenLexLe
        (infPrefixCompat_self_periodicWord v hv) hl_le_v)
      (by simpa only [List.wordPow_one] using hv_le_lv)
  exact ((PrefixCompat.of_infPrefixCompat hv_inf_l
    (hv_inf_l.append_periodicWord hl_ne)).isPrefix_of_length_le (by simp)).trans hlv_pref_S0

private lemma factorOverlap_prefixCompat_drop_of_le {ord : ℕ → LinearOrder α}
    {l₀ l_last v u : List α} {ls : List (List α)}
    (hw : List.IsGenLyndon ord (v ++ ls.flatten ++ u))
    (hfact : List.IsFinGenLyndonFact ord (l₀ :: ls ++ [l_last]).flatten (l₀ :: ls ++ [l_last]))
    (hv : v ≠ []) (hv_suf : v <:+ l₀)
    (huv : PrefixCompat u v) (hu_le_v : u.length ≤ v.length) :
    ∀ i : ℕ, i ≤ ls.length →
      PrefixCompat u ((ls.drop i).flatten ++ u) ∧
      PrefixCompat v ((ls.drop i).flatten ++ u) := by
  obtain ⟨hl₀, hls, _, _, _, _⟩ := isFinGenLyndonFact_cons_concat_iff.mp hfact
  have hu_pref_v : u <+: v := huv.isPrefix_of_length_le hu_le_v
  have hall : ∀ d i : ℕ, i ≤ ls.length → ls.length - i = d →
      PrefixCompat u ((ls.drop i).flatten ++ u) ∧
      PrefixCompat v ((ls.drop i).flatten ++ u) := fun d ↦ by
    induction d with
    | zero =>
      intro i hi hd; have hieq : i = ls.length := by omega
      subst hieq; simp only [List.drop_length, List.flatten_nil, List.nil_append]
      exact ⟨PrefixCompat.refl u, huv.symm⟩
    | succ d ih =>
      intro i hi hd
      have hi_lt : i < ls.length := by omega
      obtain ⟨_, ih_v⟩ := ih (i + 1) hi_lt (by omega)
      set l := ls[i]
      have hl_ne : l ≠ [] :=
        (((List.isFinGenLyndonFact_def _ _ _).mp hls).2.1 l (List.getElem_mem hi_lt)).ne_nil
      set S1 := (ls.drop (i + 1)).flatten ++ u
      set S0 := (ls.drop i).flatten ++ u
      have hv_compat_S0 : PrefixCompat v S0 := by
        by_cases hS1_le : S1.length ≤ v.length
        · have hS0_eq : S0 = l ++ S1 := by
            dsimp only [S0, S1]
            rw [List.drop_eq_getElem_cons hi_lt, List.flatten_cons, List.append_assoc]
          have hS1_pref_v : S1 <+: v := ih_v.symm.isPrefix_of_length_le hS1_le
          have hv_le_S0 := factorOverlap_prefixLe_v_drop hw hfact hv hi_lt
          have hS1_le_S0 : PrefixLe ord S1 (l ++ S1) :=
            PrefixLe.of_isPrefix hv_le_S0 hS1_pref_v (hS0_eq ▸ List.prefix_rfl)
          have hl_le_v : InfiniteWord.InfGenLexLe ord (List.periodicWord l hl_ne)
              (List.periodicWord v hv) :=
            InfiniteWord.infGenLexLe_trans (chain_getElem_le_head hfact hi_lt)
              (periodicWord_le_of_isSuffix_of_isGenLyndon hl₀ hv hv_suf)
          have hS1_inf_l : InfPrefixCompat S1 (List.periodicWord l hl_ne) :=
            infPrefixCompat_periodicWord_of_infPrefixLe_of_prefixLe hl_ne le_rfl
              (infPrefixLe_of_infPrefixCompat_of_infGenLexLe
                ((infPrefixCompat_self_periodicWord v hv).of_isPrefix hS1_pref_v) hl_le_v)
              (by simpa only [List.wordPow_one] using hS1_le_S0)
          have hS0_le_v : PrefixLe ord S0 v :=
            prefixLe_of_infPrefixCompat_of_infGenLexLe
              (hS0_eq ▸ hS1_inf_l.append_periodicWord hl_ne)
              (infPrefixCompat_self_periodicWord v hv) hl_le_v
          exact prefixCompat_iff_prefixLe_and_prefixLe.mpr ⟨hv_le_S0, hS0_le_v⟩
        · exact prefixCompat_iff.mpr (Or.inl (factorOverlap_isPrefix_drop_step hw hfact hv hv_suf
            hi_lt (ih_v.isPrefix_of_length_le (Nat.lt_of_not_ge hS1_le).le)))
      have hu_pref_S0 : u <+: S0 := by
        have hu_le_S0 : u.length ≤ S0.length := by
          dsimp only [S0]; rw [List.length_append]; exact Nat.le_add_left _ _
        rcases prefixCompat_iff.mp hv_compat_S0 with hv_S0 | hS0_v
        · exact hu_pref_v.trans hv_S0
        · have hu_take : List.take u.length v = u := (List.prefix_iff_eq_take.mp hu_pref_v).symm
          have hS0_take : List.take S0.length v = S0 := (List.prefix_iff_eq_take.mp hS0_v).symm
          rw [List.prefix_iff_eq_take, ← hS0_take, List.take_take, Nat.min_eq_left hu_le_S0,
            hu_take]
      exact ⟨prefixCompat_iff.mpr (Or.inl hu_pref_S0), hv_compat_S0⟩
  exact fun i hi ↦ hall (ls.length - i) i hi rfl

private lemma factorOverlap_all_eq_of_length_lt {ord : ℕ → LinearOrder α}
    {l₀ l_last v u : List α} {ls : List (List α)}
    (hw : List.IsGenLyndon ord (v ++ ls.flatten ++ u))
    (hfact : List.IsFinGenLyndonFact ord (l₀ :: ls ++ [l_last]).flatten (l₀ :: ls ++ [l_last]))
    (hv : v ≠ []) (hu : u ≠ [])
    (hv_suf : v <:+ l₀) (hu_pref : u <+: l_last)
    (huv : PrefixCompat u v) (hv_lt_u : v.length < u.length) :
    (∀ (i : ℕ) (hi : i < ls.length), ls[i] = v) ∧
      InfPrefixCompat u (List.periodicWord v hv) := by
  obtain ⟨hl₀, _, hl_last, _, _, _⟩ := isFinGenLyndonFact_cons_concat_iff.mp hfact
  have hv_pref_u : v <+: u := huv.symm.isPrefix_of_length_le hv_lt_u.le
  have hv_drop : ∀ d i : ℕ, i ≤ ls.length → ls.length - i = d →
      v <+: (ls.drop i).flatten ++ u := fun d ↦ by
    induction d with
    | zero =>
      intro i hi hd; have hieq : i = ls.length := by omega
      subst hieq; simpa only [List.drop_length, List.flatten_nil, List.nil_append] using hv_pref_u
    | succ d ih =>
      intro i hi hd; have hi_lt : i < ls.length := by omega
      exact factorOverlap_isPrefix_drop_step hw hfact hv hv_suf hi_lt
        (ih (i + 1) hi_lt (by omega))
  have hls_eq : ∀ (i : ℕ) (hi : i < ls.length), ls[i] = v := fun i ↦ by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi_lt
      exact factorOverlap_eq_of_prev_eq_of_isPrefix_drop hw hfact hv hv_suf hi_lt
        (fun j hj ↦ ih j hj (lt_trans hj hi_lt))
        (hv_drop (ls.length - (i + 1)) (i + 1) hi_lt rfl)
  refine ⟨hls_eq, ?_⟩
  have hflat_eq : ls.flatten = v.wordPow ls.length := by
    have hrep : ls = List.replicate ls.length v :=
      List.ext_getElem (by simp) fun j hj₁ _ ↦ by
        rw [List.getElem_replicate]; exact hls_eq j hj₁
    conv_lhs => rw [hrep]
    rw [flatten_replicate_eq_wordPow]
  have hw_pow : v ++ ls.flatten ++ u = v.wordPow (ls.length + 1) ++ u := by
    rw [hflat_eq, ← List.wordPow_succ]
  have hlt_u : List.GenLexLt ord (v.wordPow (ls.length + 1) ++ u ++ [])
      (u ++ [] ++ v.wordPow (ls.length + 1)) := by
    simp only [List.append_nil]
    exact (List.isGenLyndon_iff.mp hw).2 (v.wordPow (ls.length + 1)) u
      (wordPow_ne_nil hv (by omega)) hu hw_pow
  have hlast_le_v : InfiniteWord.InfGenLexLe ord
      (List.periodicWord l_last hl_last.ne_nil) (List.periodicWord v hv) :=
    InfiniteWord.infGenLexLe_trans (chain_last_le_head hfact)
      (periodicWord_le_of_isSuffix_of_isGenLyndon hl₀ hv hv_suf)
  exact infPrefixCompat_of_wordPow_append_genLexLt hv (by omega) hlt_u
    (finPrefixLeInf_of_infPrefixCompat_of_infGenLexLe
      (infPrefixCompat_periodicWord_of_isPrefix hl_last.ne_nil hu_pref) hlast_le_v)

/-- **Overlapping-factor prefix compatibility** (Lemma ): if
`w = v ++ ls.flatten ++ u` is a finite generalized Lyndon word where `v ≠ []` is a suffix of
`l₀`, `u ≠ []` is a prefix of `l_last`, and `l₀ :: ls ++ [l_last]` is a finite nonincreasing
generalized Lyndon chain, then `PrefixCompat u v` and both `u` and `v` are prefix-compatible with
`(ls.drop i).flatten ++ u` for every `i < ls.length`. -/
theorem factorOverlap_prefixCompat {ord : ℕ → LinearOrder α}
    {l₀ l_last v u : List α} {ls : List (List α)}
    (hw : List.IsGenLyndon ord (v ++ ls.flatten ++ u))
    (hfact : List.IsFinGenLyndonFact ord (l₀ :: ls ++ [l_last]).flatten (l₀ :: ls ++ [l_last]))
    (hv : v ≠ []) (hu : u ≠ []) (hv_suf : v <:+ l₀) (hu_pref : u <+: l_last) :
    PrefixCompat u v ∧
      ∀ i : ℕ, i < ls.length →
        PrefixCompat u ((ls.drop i).flatten ++ u) ∧
        PrefixCompat v ((ls.drop i).flatten ++ u) := by
  have huv := factorOverlap_prefixCompat_uv hw hfact hv hu hv_suf hu_pref
  refine ⟨huv, ?_⟩
  by_cases hu_le : u.length ≤ v.length
  · exact fun i hi ↦ factorOverlap_prefixCompat_drop_of_le hw hfact hv hv_suf huv hu_le i hi.le
  · obtain ⟨hls_eq, hu_inf⟩ := factorOverlap_all_eq_of_length_lt hw hfact hv hu hv_suf hu_pref
      huv (Nat.lt_of_not_ge hu_le)
    intro i hi
    have hdrop_eq : (ls.drop i).flatten = v.wordPow (ls.length - i) := by
      have hrep : ls.drop i = List.replicate (ls.length - i) v := by
        refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
        rw [List.getElem_drop, List.getElem_replicate]
        exact hls_eq (i + j) (by simp only [List.length_drop] at hj₁; omega)
      rw [hrep, flatten_replicate_eq_wordPow]
    have hS_inf : InfPrefixCompat ((ls.drop i).flatten ++ u) (List.periodicWord v hv) := by
      rw [hdrop_eq]; exact hu_inf.append_wordPow_periodicWord hv (ls.length - i)
    exact ⟨PrefixCompat.of_infPrefixCompat hu_inf hS_inf,
      PrefixCompat.of_infPrefixCompat (infPrefixCompat_self_periodicWord v hv) hS_inf⟩

/-- Both `u` and `v` are prefix-compatible with `ls.flatten ++ u`. -/
theorem factorOverlap_prefixCompat_flatten_append {ord : ℕ → LinearOrder α}
    {l₀ l_last v u : List α} {ls : List (List α)}
    (hw : List.IsGenLyndon ord (v ++ ls.flatten ++ u))
    (hfact : List.IsFinGenLyndonFact ord (l₀ :: ls ++ [l_last]).flatten (l₀ :: ls ++ [l_last]))
    (hv : v ≠ []) (hu : u ≠ []) (hv_suf : v <:+ l₀) (hu_pref : u <+: l_last) :
    PrefixCompat u (ls.flatten ++ u) ∧ PrefixCompat v (ls.flatten ++ u) := by
  obtain ⟨huv, hdrop⟩ := factorOverlap_prefixCompat hw hfact hv hu hv_suf hu_pref
  cases ls with
  | nil => exact ⟨PrefixCompat.refl u, huv.symm⟩
  | cons _ ls' => simpa using hdrop 0 (Nat.zero_lt_succ ls'.length)

/-- Three-word prefix-compatibility chain `ChainPrefixCompat [u, v, (ls.drop i).flatten ++ u]` for
every `i < ls.length`. -/
theorem factorOverlap_chainPrefixCompat {ord : ℕ → LinearOrder α}
    {l₀ l_last v u : List α} {ls : List (List α)}
    (hw : List.IsGenLyndon ord (v ++ ls.flatten ++ u))
    (hfact : List.IsFinGenLyndonFact ord (l₀ :: ls ++ [l_last]).flatten (l₀ :: ls ++ [l_last]))
    (hv : v ≠ []) (hu : u ≠ []) (hv_suf : v <:+ l₀) (hu_pref : u <+: l_last) :
    ∀ i : ℕ, i < ls.length → ChainPrefixCompat [u, v, (ls.drop i).flatten ++ u] := by
  obtain ⟨huv, hdrop⟩ := factorOverlap_prefixCompat hw hfact hv hu hv_suf hu_pref
  exact fun i hi ↦ chainPrefixCompat_triple_of_prefixCompat huv (hdrop i hi).2

end LemmaU

/-! ### 3. Fractional-Power Dichotomy, Repaired Interior Rigidity, and Length Decrease -/

section LemmaQST
variable {α : Type*}

private lemma factorOverlap_all_eq_aux {ord : ℕ → LinearOrder α}
    {l₀ l_last v u : List α} {ls : List (List α)}
    (hw : List.IsGenLyndon ord (v ++ ls.flatten ++ u))
    (hfact : List.IsFinGenLyndonFact ord (l₀ :: ls ++ [l_last]).flatten (l₀ :: ls ++ [l_last]))
    (hv : v ≠ []) (hu : u ≠ [])
    (hv_suf : v <:+ l₀) (hu_pref : u <+: l_last) (hv_le_u : v.length ≤ u.length) :
    ∀ (j : ℕ) (hj : j < ls.length), ls[j] = v := by
  obtain ⟨huv, hdrop⟩ := factorOverlap_prefixCompat hw hfact hv hu hv_suf hu_pref
  have hv_drop : ∀ k : ℕ, k ≤ ls.length → v <+: (ls.drop k).flatten ++ u := fun k _ ↦ by
    by_cases hlt : k < ls.length
    · have hlen : v.length ≤ ((ls.drop k).flatten ++ u).length := by
        rw [List.length_append]; exact hv_le_u.trans (Nat.le_add_left _ _)
      exact (hdrop k hlt).2.isPrefix_of_length_le hlen
    · have hkeq : k = ls.length := by omega
      subst hkeq; simpa only [List.drop_length, List.flatten_nil, List.nil_append] using
        huv.symm.isPrefix_of_length_le hv_le_u
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    exact factorOverlap_eq_of_prev_eq_of_isPrefix_drop hw hfact hv hv_suf hj
      (fun i hi ↦ ih i hi (lt_trans hi hj)) (hv_drop (j + 1) hj)

/-- **Fractional-power dichotomy** (Lemma ): under the hypotheses of
`factorOverlap_prefixCompat` together with `v.length ≤ u.length`, there exists `m ≤ ls.length`
such that `ls[j] = v` for `j < m` and each remaining `ls[j]` (`m ≤ j < ls.length`) is a
nonempty strict prefix of `v`. -/
theorem factorOverlap_eq_or_strictPrefix_of_length_le {ord : ℕ → LinearOrder α}
    {l₀ l_last v u : List α} {ls : List (List α)}
    (hw : List.IsGenLyndon ord (v ++ ls.flatten ++ u))
    (hfact : List.IsFinGenLyndonFact ord (l₀ :: ls ++ [l_last]).flatten (l₀ :: ls ++ [l_last]))
    (hv : v ≠ []) (hu : u ≠ [])
    (hv_suf : v <:+ l₀) (hu_pref : u <+: l_last) (hv_le_u : v.length ≤ u.length) :
    ∃ m : ℕ, m ≤ ls.length ∧
      (∀ (j : ℕ) (hj : j < ls.length), j < m → ls[j] = v) ∧
      (∀ (j : ℕ) (hj : j < ls.length), m ≤ j → ls[j] ≠ [] ∧ List.StrictPrefix ls[j] v) := by
  have hall := factorOverlap_all_eq_aux hw hfact hv hu hv_suf hu_pref hv_le_u
  exact ⟨ls.length, le_rfl, fun j hj _ ↦ hall j hj, fun j hj hge ↦ absurd hj (Nat.not_lt.mpr hge)⟩

/-- **Interior factor rigidity** (Lemma , repaired with `v.length ≤ u.length`): under
the hypotheses of `factorOverlap_prefixCompat` together with `v.length ≤ u.length`, every factor
in `ls` equals `v`. -/
theorem factorOverlap_all_eq_of_length_le {ord : ℕ → LinearOrder α}
    {l₀ l_last v u : List α} {ls : List (List α)}
    (hw : List.IsGenLyndon ord (v ++ ls.flatten ++ u))
    (hfact : List.IsFinGenLyndonFact ord (l₀ :: ls ++ [l_last]).flatten (l₀ :: ls ++ [l_last]))
    (hv : v ≠ []) (hu : u ≠ [])
    (hv_suf : v <:+ l₀) (hu_pref : u <+: l_last) (hv_le_u : v.length ≤ u.length) :
    ∀ l ∈ ls, l = v := by
  have hall := factorOverlap_all_eq_aux hw hfact hv hu hv_suf hu_pref hv_le_u
  intro l hl; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl; exact hall j hj

/-- Under the hypotheses of `factorOverlap_all_eq_of_length_le`,
`ls.flatten = v.wordPow ls.length`. -/
theorem factorOverlap_flatten_eq_wordPow_of_length_le {ord : ℕ → LinearOrder α}
    {l₀ l_last v u : List α} {ls : List (List α)}
    (hw : List.IsGenLyndon ord (v ++ ls.flatten ++ u))
    (hfact : List.IsFinGenLyndonFact ord (l₀ :: ls ++ [l_last]).flatten (l₀ :: ls ++ [l_last]))
    (hv : v ≠ []) (hu : u ≠ [])
    (hv_suf : v <:+ l₀) (hu_pref : u <+: l_last) (hv_le_u : v.length ≤ u.length) :
    ls.flatten = v.wordPow ls.length := by
  have hall := factorOverlap_all_eq_of_length_le hw hfact hv hu hv_suf hu_pref hv_le_u
  have hrep : ls = List.replicate ls.length v :=
    List.ext_getElem (by simp) fun j hj₁ _ ↦ by
      rw [List.getElem_replicate]; exact hall ls[j] (List.getElem_mem hj₁)
  conv_lhs => rw [hrep]
  rw [flatten_replicate_eq_wordPow]

/-- Counterexample showing that Lemma 9 fails without `v.length ≤ u.length`:
under `List.altLexOrder` on `Fin 2`, `l₀ = [0, 1, 0, 1, 0, 0]`, `v = [0, 1, 0, 0]`,
`ls = [[0, 1]]`, `l_last = [0, 1]`, and `u = [0]` satisfy every hypothesis of
`factorOverlap_prefixCompat`, yet `[0, 1] ∈ ls` with `[0, 1] ≠ [0, 1, 0, 0]`. -/
theorem factorOverlap_all_eq_counterexample :
    let l₀ : List (Fin 2) := [0, 1, 0, 1, 0, 0]
    let v : List (Fin 2) := [0, 1, 0, 0]
    let ls : List (List (Fin 2)) := [[0, 1]]
    let l_last : List (Fin 2) := [0, 1]
    let u : List (Fin 2) := [0]
    List.IsGenLyndon List.altLexOrder (v ++ ls.flatten ++ u) ∧
      List.IsFinGenLyndonFact List.altLexOrder
        (l₀ :: ls ++ [l_last]).flatten (l₀ :: ls ++ [l_last]) ∧
      v ≠ [] ∧ u ≠ [] ∧ v <:+ l₀ ∧ u <+: l_last ∧ ¬ (∀ l ∈ ls, l = v) := by
  intro l₀ v ls l_last u
  refine ⟨by decide, ?_, by simp [v], by simp [u], ⟨[0, 1], rfl⟩, ⟨[1], rfl⟩, fun h ↦ ?_⟩
  · refine isFinGenLyndonFact_cons_concat_iff.mpr ⟨by decide, ?_, by decide, ?_, ?_, ?_⟩
    · have h01 : List.IsGenLyndon List.altLexOrder ([0, 1] : List (Fin 2)) := by decide
      simpa only [ls, List.flatten_singleton, List.isFinGenLyndonFact_singleton] using h01
    · intro hne hl0 h0
      have hls0 : ls[0]'(List.length_pos_of_ne_nil hne) = ([0, 1] : List (Fin 2)) := rfl
      rw [periodicWord_congr hls0 h0 (by decide)]
      exact (periodicWord_le_iff_genLexLe_append List.altLexOrder (by decide) hl0).mpr (by decide)
    · intro _ _ _
      exact InfiniteWord.infGenLexLe_refl List.altLexOrder _
    · intro hnil; simp [ls] at hnil
  · have hmem := h [0, 1] (by simp [ls]); revert hmem; decide

/-- Explicit disproof of the literal statement of Lemma 9 (, `main.tex:272–274`,
`arXiv:1905.04746v2`): omitting the length hypothesis `v.length ≤ u.length` from Lemma 8 renders
the statement false, as witnessed by `factorOverlap_all_eq_counterexample`.
-/
theorem lemma9_literal_false :
    ¬ ∀ (α : Type) (ord : ℕ → LinearOrder α) (l₀ l_last v u : List α) (ls : List (List α)),
      List.IsGenLyndon ord (v ++ ls.flatten ++ u) →
      List.IsFinGenLyndonFact ord (l₀ :: ls ++ [l_last]).flatten (l₀ :: ls ++ [l_last]) →
      v ≠ [] → u ≠ [] → v <:+ l₀ → u <+: l_last →
      ∀ l ∈ ls, l = v := by
  intro h
  obtain ⟨hw, hfact, hv, hu, hvsuf, hupref, hne⟩ := factorOverlap_all_eq_counterexample
  exact hne (h (Fin 2) List.altLexOrder [0, 1, 0, 1, 0, 0] [0, 1] [0, 1, 0, 0] [0] [[0, 1]]
    hw hfact hv hu hvsuf hupref)

/-- **Strict overlap length decrease** (Corollary ): under the hypotheses of
`factorOverlap_prefixCompat`, if `v ≠ l₀` is a proper suffix of `l₀` and `ls ≠ []`, then
`u.length < v.length`. -/
theorem factorOverlap_length_lt_of_isProperSuffix {ord : ℕ → LinearOrder α}
    {l₀ l_last v u : List α} {ls : List (List α)}
    (hw : List.IsGenLyndon ord (v ++ ls.flatten ++ u))
    (hfact : List.IsFinGenLyndonFact ord (l₀ :: ls ++ [l_last]).flatten (l₀ :: ls ++ [l_last]))
    (hv : v ≠ []) (hu : u ≠ []) (hv_suf : v <:+ l₀) (hu_pref : u <+: l_last)
    (hv_prop : v ≠ l₀) (hls_ne : ls ≠ []) : u.length < v.length := by
  by_contra hnot
  have hall := factorOverlap_all_eq_of_length_le hw hfact hv hu hv_suf hu_pref
    (Nat.not_lt.mp hnot)
  obtain ⟨hl₀, _, _, h0_ge, _, _⟩ := isFinGenLyndonFact_cons_concat_iff.mp hfact
  have hpos : 0 < ls.length := List.length_pos_of_ne_nil hls_ne
  have h0_eq : ls[0] = v := hall ls[0] (List.getElem_mem hpos)
  have hle_v_l0 : InfiniteWord.InfGenLexLe ord
      (List.periodicWord v hv) (List.periodicWord l₀ hl₀.ne_nil) := by
    have hle := h0_ge hls_ne hl₀.ne_nil (h0_eq ▸ hv)
    rwa [periodicWord_congr h0_eq _ hv] at hle
  exact InfiniteWord.not_infGenLexLt_iff.mpr hle_v_l0
    (periodicWord_lt_of_isSuffix_of_ne_of_isGenLyndon hl₀ hv hv_suf hv_prop)

end LemmaQST

end Papers.arxiv_1905_04746
