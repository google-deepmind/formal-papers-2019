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

public import Papers.arxiv_1905_04746.PeriodicOrder

/-!
# Existence and Uniqueness of Finite Generalized Lyndon Factorizations

This module establishes the structural properties and Reutenauer's theorem (proved combinatorially
following Dolce–Restivo–Reutenauer) for finite nonincreasing generalized Lyndon factorizations over
an arbitrary alphabet `α` (under standard Lean axioms).

## Main declarations (in `namespace Papers.arxiv_1905_04746`)

- `isFinGenLyndonFact_nil_iff`, `eq_nil_iff_of_isFinGenLyndonFact`,
  `isFinGenLyndonFact_append_iff`, `isFinGenLyndonFact_concat_iff`,
  `isFinGenLyndonFact_take`, `isFinGenLyndonFact_drop`:
  structural decomposition lemmas for `List.IsFinGenLyndonFact`.
- `periodicWord_getLast_le_periodicWord_prepend_flatten`,
  `periodicWord_getLast_le_periodicWord_of_isFinGenLyndonFact`,
  `periodicWord_getLast_le_of_isSuffix_of_isFinGenLyndonFact`:
  periodic-word inequalities for the final factor of a finite generalized Lyndon factorization.
- `getLast_isFinGenLyndonFact_isLongestSuffix`:
  characterizes the final factor in any finite nonincreasing generalized Lyndon factorization as the
  longest generalized Lyndon suffix.
- `existsUnique_isFinGenLyndonFact`, `finGenLyndonFact`:
  existence and uniqueness of finite nonincreasing generalized Lyndon factorizations, and the
  canonical factorization map with its simplification API.

## Source correspondence

Corresponds to `main.tex` Section 3 (, Theorem 2
, `main.tex:171–173`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1905_04746

/-! ### Finite Generalized Lyndon Factorizations -/

section FiniteLyndonFactorization
variable {α : Type*}

/-- The empty list of factors is a generalized Lyndon factorization of `w` iff `w = []`. -/
theorem isFinGenLyndonFact_nil_iff {ord : ℕ → LinearOrder α} {w : List α} :
    List.IsFinGenLyndonFact ord w [] ↔ w = [] := by
  refine ⟨fun h ↦ ((List.isFinGenLyndonFact_def _ _ _).mp h).1.symm, ?_⟩
  rintro rfl
  exact List.isFinGenLyndonFact_nil ord

/-- In any finite generalized Lyndon factorization `ls` of `w`, `ls = []` holds iff `w = []`. -/
theorem eq_nil_iff_of_isFinGenLyndonFact {ord : ℕ → LinearOrder α} {w : List α}
    {ls : List (List α)} (hf : List.IsFinGenLyndonFact ord w ls) : ls = [] ↔ w = [] := by
  rw [List.isFinGenLyndonFact_def] at hf
  refine ⟨fun h ↦ by subst h; exact hf.1.symm, fun hw ↦ ?_⟩
  cases ls with
  | nil => rfl
  | cons l ls' =>
    have hflat := hf.1
    rw [hw, List.flatten_cons, List.append_eq_nil_iff] at hflat
    exact absurd hflat.1 (hf.2.1 l List.mem_cons_self).ne_nil

/-- Append characterization of `List.IsFinGenLyndonFact ord w (ls₁ ++ ls₂)`. -/
theorem isFinGenLyndonFact_append_iff {ord : ℕ → LinearOrder α} {w : List α}
    {ls₁ ls₂ : List (List α)} :
    List.IsFinGenLyndonFact ord w (ls₁ ++ ls₂) ↔
      ls₁.flatten ++ ls₂.flatten = w ∧
        List.IsFinGenLyndonFact ord ls₁.flatten ls₁ ∧
        List.IsFinGenLyndonFact ord ls₂.flatten ls₂ ∧
        ∀ (h₁ : ls₁ ≠ []) (h₂ : ls₂ ≠ [])
          (hl₁ : ls₁.getLast h₁ ≠ [])
          (hl₂ : ls₂[0]'(List.length_pos_of_ne_nil h₂) ≠ []),
          InfiniteWord.InfGenLexLe ord
            (List.periodicWord (ls₂[0]'(List.length_pos_of_ne_nil h₂)) hl₂)
            (List.periodicWord (ls₁.getLast h₁) hl₁) := by
  rw [List.isFinGenLyndonFact_def, List.isFinGenLyndonFact_def, List.isFinGenLyndonFact_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨hflat, hall, hmono⟩
    rw [List.flatten_append] at hflat
    refine ⟨hflat,
      ⟨rfl, fun x hx ↦ hall x (List.mem_append_left ls₂ hx), fun i hi h0 h1 ↦ ?_⟩,
      ⟨rfl, fun x hx ↦ hall x (List.mem_append_right ls₁ hx), fun i hi h0 h1 ↦ ?_⟩,
      fun h₁ h₂ hl₁ hl₂ ↦ ?_⟩
    · have hi' : i + 1 < (ls₁ ++ ls₂).length := by rw [List.length_append]; omega
      have h0' : (ls₁ ++ ls₂)[i]'(by omega) ≠ [] := by
        rwa [List.getElem_append_left (Nat.lt_of_succ_lt hi)]
      have h1' : (ls₁ ++ ls₂)[i + 1] ≠ [] := by rwa [List.getElem_append_left hi]
      have hle := hmono i hi' h0' h1'
      rwa [periodicWord_congr (List.getElem_append_left hi) h1' h1,
        periodicWord_congr (List.getElem_append_left (Nat.lt_of_succ_lt hi)) h0' h0] at hle
    · have hi' : (ls₁.length + i) + 1 < (ls₁ ++ ls₂).length := by rw [List.length_append]; omega
      have hge0 : ls₁.length ≤ ls₁.length + i := Nat.le_add_right _ _
      have hge1 : ls₁.length ≤ (ls₁.length + i) + 1 := by omega
      have hidx0 :
          (ls₁ ++ ls₂)[ls₁.length + i]'(by omega) = ls₂[i]'(Nat.lt_of_succ_lt hi) := by
        rw [List.getElem_append_right hge0]; simp
      have hidx1 : (ls₁ ++ ls₂)[(ls₁.length + i) + 1] = ls₂[i + 1] := by
        rw [List.getElem_append_right hge1]; simp [Nat.add_assoc]
      have hle := hmono (ls₁.length + i) hi' (hidx0 ▸ h0) (hidx1 ▸ h1)
      rwa [periodicWord_congr hidx1 _ h1, periodicWord_congr hidx0 _ h0] at hle
    · have hlen₁ : 0 < ls₁.length := List.length_pos_of_ne_nil h₁
      have hlen₂ : 0 < ls₂.length := List.length_pos_of_ne_nil h₂
      set i := ls₁.length - 1
      have hi1 : i + 1 = ls₁.length := Nat.sub_add_cancel hlen₁
      have hi' : i + 1 < (ls₁ ++ ls₂).length := by rw [List.length_append, hi1]; omega
      have hidx0 : (ls₁ ++ ls₂)[i]'(by omega) = ls₁.getLast h₁ := by
        rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
      have hidx1 : (ls₁ ++ ls₂)[i + 1] = ls₂[0] := by
        have hge : ls₁.length ≤ i + 1 := hi1.symm.le
        rw [List.getElem_append_right hge]; simp [hi1]
      have hle := hmono i hi' (hidx0 ▸ hl₁) (hidx1 ▸ hl₂)
      rwa [periodicWord_congr hidx1 _ hl₂, periodicWord_congr hidx0 _ hl₁] at hle
  · rintro ⟨hflat, ⟨_, hall₁, hmono₁⟩, ⟨_, hall₂, hmono₂⟩, hbridge⟩
    refine ⟨by rwa [List.flatten_append], fun x hx ↦ ?_, fun i hi h0 h1 ↦ ?_⟩
    · rcases List.mem_append.mp hx with hx₁ | hx₂
      · exact hall₁ x hx₁
      · exact hall₂ x hx₂
    · rw [List.length_append] at hi
      rcases lt_trichotomy (i + 1) ls₁.length with hlt | heq | hgt
      · have hidx0 : (ls₁ ++ ls₂)[i] = ls₁[i]'(by omega) := List.getElem_append_left (by omega)
        have hidx1 : (ls₁ ++ ls₂)[i + 1] = ls₁[i + 1] := List.getElem_append_left hlt
        have hle := hmono₁ i hlt (hidx0 ▸ h0) (hidx1 ▸ h1)
        rwa [periodicWord_congr hidx1.symm _ h1, periodicWord_congr hidx0.symm _ h0] at hle
      · have h₁ : ls₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
        have h₂ : ls₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hidx0 : (ls₁ ++ ls₂)[i] = ls₁.getLast h₁ := by
          rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
          congr 1; omega
        have hidx1 : (ls₁ ++ ls₂)[i + 1] = ls₂[0]'(List.length_pos_of_ne_nil h₂) := by
          rw [List.getElem_append_right heq.symm.le]; simp [heq]
        have hle := hbridge h₁ h₂ (hidx0 ▸ h0) (hidx1 ▸ h1)
        rwa [periodicWord_congr hidx1.symm _ h1, periodicWord_congr hidx0.symm _ h0] at hle
      · have hge0 : ls₁.length ≤ i := by omega
        have hge1 : ls₁.length ≤ i + 1 := by omega
        have hj_lt : (i - ls₁.length) + 1 < ls₂.length := by omega
        have hidx0 : (ls₁ ++ ls₂)[i] = ls₂[i - ls₁.length]'(by omega) :=
          List.getElem_append_right hge0
        have hidx1 : (ls₁ ++ ls₂)[i + 1] = ls₂[(i - ls₁.length) + 1] := by
          rw [List.getElem_append_right hge1]
          congr 1; omega
        have hle := hmono₂ (i - ls₁.length) hj_lt (hidx0 ▸ h0) (hidx1 ▸ h1)
        rwa [periodicWord_congr hidx1.symm _ h1, periodicWord_congr hidx0.symm _ h0] at hle

/-- Snoc characterization of `List.IsFinGenLyndonFact ord w (ls ++ [l])`. -/
theorem isFinGenLyndonFact_concat_iff {ord : ℕ → LinearOrder α} {w l : List α}
    {ls : List (List α)} :
    List.IsFinGenLyndonFact ord w (ls ++ [l]) ↔
      ls.flatten ++ l = w ∧
        List.IsFinGenLyndonFact ord ls.flatten ls ∧
        List.IsGenLyndon ord l ∧
        ∀ (hls : ls ≠ []) (hlast : ls.getLast hls ≠ []) (hl : l ≠ []),
          InfiniteWord.InfGenLexLe ord (List.periodicWord l hl)
            (List.periodicWord (ls.getLast hls) hlast) := by
  rw [isFinGenLyndonFact_append_iff]
  simp only [List.flatten_singleton, List.isFinGenLyndonFact_singleton]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h hls hlast hl
    exact h hls (List.cons_ne_nil l []) hlast hl
  · intro h hls _ hlast hl
    exact h hls hlast hl

/-- Any prefix `ls.take k` of a finite nonincreasing generalized Lyndon factorization `ls` is a
nonincreasing generalized Lyndon factorization of `(ls.take k).flatten`. -/
theorem isFinGenLyndonFact_take {ord : ℕ → LinearOrder α} {w : List α} {ls : List (List α)}
    (hf : List.IsFinGenLyndonFact ord w ls) (k : ℕ) :
    List.IsFinGenLyndonFact ord (ls.take k).flatten (ls.take k) := by
  rw [← List.take_append_drop k ls] at hf
  exact (isFinGenLyndonFact_append_iff.mp hf).2.1

/-- Any suffix `ls.drop k` of a finite nonincreasing generalized Lyndon factorization `ls` is a
nonincreasing generalized Lyndon factorization of `(ls.drop k).flatten`. -/
theorem isFinGenLyndonFact_drop {ord : ℕ → LinearOrder α} {w : List α} {ls : List (List α)}
    (hf : List.IsFinGenLyndonFact ord w ls) (k : ℕ) :
    List.IsFinGenLyndonFact ord (ls.drop k).flatten (ls.drop k) := by
  rw [← List.take_append_drop k ls] at hf
  exact (isFinGenLyndonFact_append_iff.mp hf).2.2.1

/-- Inductive periodic lower bound across a finite nonincreasing generalized Lyndon factorization:
if `u` is nonempty with $u^\omega \ge \ell_1^\omega$, then
$(u \ell_1 \cdots \ell_m)^\omega \ge \ell_m^\omega$. -/
theorem periodicWord_getLast_le_periodicWord_prepend_flatten {ord : ℕ → LinearOrder α}
    {u : List α} (hu : u ≠ []) {ls : List (List α)}
    (hf : List.IsFinGenLyndonFact ord ls.flatten ls) (hls : ls ≠ [])
    (hhead : ∀ h0 : ls[0]'(List.length_pos_of_ne_nil hls) ≠ [],
      InfiniteWord.InfGenLexLe ord
        (List.periodicWord (ls[0]'(List.length_pos_of_ne_nil hls)) h0)
        (List.periodicWord u hu))
    (hlast : ls.getLast hls ≠ []) :
    InfiniteWord.InfGenLexLe ord (List.periodicWord (ls.getLast hls) hlast)
      (List.periodicWord (u ++ ls.flatten)
        (List.append_ne_nil_of_left_ne_nil hu ls.flatten)) := by
  induction ls generalizing u with
  | nil => exact absurd rfl hls
  | cons a as ih =>
    obtain ⟨_, ha_lyn, has_fact, hnext⟩ := isFinGenLyndonFact_cons_iff.mp hf
    have ha_ne : a ≠ [] := ha_lyn.ne_nil
    have ha_le_u : InfiniteWord.InfGenLexLe ord
        (List.periodicWord a ha_ne) (List.periodicWord u hu) := hhead ha_ne
    have ha_le_ua : InfiniteWord.InfGenLexLe ord (List.periodicWord a ha_ne)
        (List.periodicWord (u ++ a) (List.append_ne_nil_of_left_ne_nil hu a)) :=
      (periodicWord_le_iff_le_append_periodicWord ord ha_ne hu).mp ha_le_u
    by_cases has : as = []
    · subst has
      have heq_w : u ++ [a].flatten = u ++ a := by simp
      rwa [periodicWord_congr (List.getLast_singleton hls) hlast ha_ne,
        periodicWord_congr heq_w (List.append_ne_nil_of_left_ne_nil hu [a].flatten)
          (List.append_ne_nil_of_left_ne_nil hu a)]
    · have hlast_eq : (a :: as).getLast hls = as.getLast has := List.getLast_cons has
      have hlast_as : as.getLast has ≠ [] := hlast_eq ▸ hlast
      have hhead_as : ∀ h0 : as[0]'(List.length_pos_of_ne_nil has) ≠ [],
          InfiniteWord.InfGenLexLe ord
            (List.periodicWord (as[0]'(List.length_pos_of_ne_nil has)) h0)
            (List.periodicWord (u ++ a) (List.append_ne_nil_of_left_ne_nil hu a)) :=
        fun h0 ↦ InfiniteWord.infGenLexLe_trans (hnext has ha_ne h0) ha_le_ua
      have hrec := ih (List.append_ne_nil_of_left_ne_nil hu a) has_fact has hhead_as hlast_as
      have hassoc : (u ++ a) ++ as.flatten = u ++ (a :: as).flatten := by
        simp [List.append_assoc]
      rwa [periodicWord_congr hlast_eq.symm hlast_as hlast,
        periodicWord_congr hassoc _
          (List.append_ne_nil_of_left_ne_nil hu (a :: as).flatten)] at hrec

/-- For any nonempty finite nonincreasing generalized Lyndon factorization `ls` of `w`,
$(\ell_1 \cdots \ell_m)^\omega \ge \ell_m^\omega$. -/
theorem periodicWord_getLast_le_periodicWord_of_isFinGenLyndonFact {ord : ℕ → LinearOrder α}
    {w : List α} {ls : List (List α)} (hf : List.IsFinGenLyndonFact ord w ls)
    (hls : ls ≠ []) (hw : w ≠ []) (hlast : ls.getLast hls ≠ []) :
    InfiniteWord.InfGenLexLe ord (List.periodicWord (ls.getLast hls) hlast)
      (List.periodicWord w hw) := by
  cases ls with
  | nil => exact absurd rfl hls
  | cons a as =>
    obtain ⟨hflat, ha_lyn, has_fact, hnext⟩ := isFinGenLyndonFact_cons_iff.mp hf
    by_cases has : as = []
    · subst has; simp only [List.flatten_nil, List.append_nil] at hflat
      exact InfiniteWord.infGenLexLe_iff.mpr (Or.inl (periodicWord_congr hflat hlast hw))
    · have hlast_eq : (a :: as).getLast hls = as.getLast has := List.getLast_cons has
      have hrec := periodicWord_getLast_le_periodicWord_prepend_flatten ha_lyn.ne_nil has_fact has
        (fun h0 ↦ hnext has ha_lyn.ne_nil h0) (hlast_eq ▸ hlast)
      rwa [periodicWord_congr hlast_eq.symm _ hlast, periodicWord_congr hflat _ hw] at hrec

private lemma isSuffix_append_cases {x a b : List α} (hsuf : x <:+ a ++ b) :
    (x.length ≤ b.length ∧ x <:+ b) ∨
      (b.length < x.length ∧ ∃ u : List α, u ≠ [] ∧ u <:+ a ∧ x = u ++ b) := by
  rcases hsuf with ⟨p, hp⟩
  have hlen : p.length + x.length = a.length + b.length := by
    simpa only [List.length_append] using congrArg List.length hp
  by_cases hle : x.length ≤ b.length
  · refine Or.inl ⟨hle, p.drop a.length, ?_⟩
    have hap : a.length ≤ p.length := by omega
    have hd := congrArg (List.drop a.length) hp
    rwa [List.drop_append_of_le_length hap, List.drop_left] at hd
  · have hgt : b.length < x.length := Nat.lt_of_not_ge hle
    have hpa : p.length < a.length := by omega
    refine Or.inr ⟨hgt, a.drop p.length, ?_, List.drop_suffix p.length a, ?_⟩
    · intro h0
      have := congrArg List.length h0
      simp only [List.length_drop, List.length_nil] at this
      omega
    · have hd := congrArg (List.drop p.length) hp
      rwa [List.drop_left, List.drop_append_of_le_length hpa.le] at hd

/-- Every nonempty suffix `x <:+ w` of a word `w` with finite nonincreasing generalized Lyndon
factorization `ls ≠ []` satisfies $x^\omega \ge (\mathrm{last}(ls))^\omega$. -/
theorem periodicWord_getLast_le_of_isSuffix_of_isFinGenLyndonFact {ord : ℕ → LinearOrder α}
    {w x : List α} {ls : List (List α)} (hf : List.IsFinGenLyndonFact ord w ls)
    (hls : ls ≠ []) (hx : x ≠ []) (hsuf : x <:+ w) (hlast : ls.getLast hls ≠ []) :
    InfiniteWord.InfGenLexLe ord (List.periodicWord (ls.getLast hls) hlast)
      (List.periodicWord x hx) := by
  induction ls generalizing w x with
  | nil => exact absurd rfl hls
  | cons a as ih =>
    obtain ⟨hflat, ha_lyn, has_fact, hnext⟩ := isFinGenLyndonFact_cons_iff.mp hf
    rw [← hflat] at hsuf
    by_cases has : as = []
    · subst has; simp only [List.flatten_nil, List.append_nil] at hsuf
      have hle := periodicWord_le_of_isSuffix_of_isGenLyndon ha_lyn hx hsuf
      rwa [periodicWord_congr (List.getLast_singleton hls).symm ha_lyn.ne_nil hlast] at hle
    · have hlast_eq : (a :: as).getLast hls = as.getLast has := List.getLast_cons has
      have hlast_as : as.getLast has ≠ [] := hlast_eq ▸ hlast
      rcases isSuffix_append_cases hsuf with ⟨_, hx_as⟩ | ⟨_, u, hu_ne, hu_suf, rfl⟩
      · have hrec := ih has_fact has hx hx_as hlast_as
        rwa [periodicWord_congr hlast_eq.symm hlast_as hlast] at hrec
      · have ha_le_u : InfiniteWord.InfGenLexLe ord
            (List.periodicWord a ha_lyn.ne_nil) (List.periodicWord u hu_ne) :=
          periodicWord_le_of_isSuffix_of_isGenLyndon ha_lyn hu_ne hu_suf
        have hhead : ∀ h0 : as[0]'(List.length_pos_of_ne_nil has) ≠ [],
            InfiniteWord.InfGenLexLe ord
              (List.periodicWord (as[0]'(List.length_pos_of_ne_nil has)) h0)
              (List.periodicWord u hu_ne) :=
          fun h0 ↦ InfiniteWord.infGenLexLe_trans (hnext has ha_lyn.ne_nil h0) ha_le_u
        have hrec :=
          periodicWord_getLast_le_periodicWord_prepend_flatten hu_ne has_fact has hhead hlast_as
        rwa [periodicWord_congr hlast_eq.symm hlast_as hlast] at hrec

/-- In any finite nonincreasing generalized Lyndon factorization `ls ≠ []` of `w`, the last factor
`ls.getLast hls` is the longest generalized Lyndon suffix of `w`. -/
theorem getLast_isFinGenLyndonFact_isLongestSuffix {ord : ℕ → LinearOrder α} {w : List α}
    {ls : List (List α)} (hf : List.IsFinGenLyndonFact ord w ls) (hls : ls ≠ []) :
    List.IsGenLyndon ord (ls.getLast hls) ∧ ls.getLast hls <:+ w ∧
      ∀ s : List α, List.IsGenLyndon ord s → s <:+ w →
        s.length ≤ (ls.getLast hls).length := by
  set init := ls.dropLast
  set l := ls.getLast hls
  have hls_eq : init ++ [l] = ls := List.dropLast_append_getLast hls
  rw [← hls_eq] at hf
  obtain ⟨hflat, hinit_fact, hl_lyn, hbridge⟩ := isFinGenLyndonFact_concat_iff.mp hf
  refine ⟨hl_lyn, ⟨init.flatten, hflat⟩, fun s hs_lyn hs_suf ↦ ?_⟩
  by_contra hlt_not
  have hgt : l.length < s.length := Nat.lt_of_not_ge hlt_not
  rw [← hflat] at hs_suf
  rcases isSuffix_append_cases hs_suf with ⟨hle, _⟩ | ⟨_, x, hx_ne, hx_suf, rfl⟩
  · omega
  · have hinit_ne : init ≠ [] := by
      intro hinit0
      rcases hx_suf with ⟨p, hp⟩
      rw [hinit0] at hp
      simp only [List.flatten_nil, List.append_eq_nil_iff] at hp
      exact hx_ne hp.2
    have hlast_init : init.getLast hinit_ne ≠ [] :=
      (((List.isFinGenLyndonFact_def _ _ _).mp hinit_fact).2.1 _
        (List.getLast_mem hinit_ne)).ne_nil
    have hle_x : InfiniteWord.InfGenLexLe ord
        (List.periodicWord (init.getLast hinit_ne) hlast_init) (List.periodicWord x hx_ne) :=
      periodicWord_getLast_le_of_isSuffix_of_isFinGenLyndonFact
        hinit_fact hinit_ne hx_ne hx_suf hlast_init
    have hle_l : InfiniteWord.InfGenLexLe ord
        (List.periodicWord l hl_lyn.ne_nil) (List.periodicWord x hx_ne) :=
      InfiniteWord.infGenLexLe_trans (hbridge hinit_ne hlast_init hl_lyn.ne_nil) hle_x
    have hlt_xl : InfiniteWord.InfGenLexLt ord
        (List.periodicWord x hx_ne) (List.periodicWord l hl_lyn.ne_nil) :=
      prefix_periodicWord_lt_suffix_of_isGenLyndon hs_lyn hx_ne hl_lyn.ne_nil rfl
    exact InfiniteWord.not_infGenLexLt_iff.mpr hle_l hlt_xl

private def suffixCandRel (ord : ℕ → LinearOrder α) (l : List α)
    (s₁ s₂ : {s : List α // s ≠ []}) : Prop :=
  InfiniteWord.InfGenLexLt ord
      (List.periodicWord (s₁.1 ++ l) (List.append_ne_nil_of_left_ne_nil s₁.2 l))
      (List.periodicWord (s₂.1 ++ l) (List.append_ne_nil_of_left_ne_nil s₂.2 l)) ∨
    (List.periodicWord (s₁.1 ++ l) (List.append_ne_nil_of_left_ne_nil s₁.2 l) =
      List.periodicWord (s₂.1 ++ l) (List.append_ne_nil_of_left_ne_nil s₂.2 l) ∧
      s₁.1.length ≤ s₂.1.length)

private lemma suffixCandRel_refl (ord : ℕ → LinearOrder α) (l : List α)
    (s : {s : List α // s ≠ []}) : suffixCandRel ord l s s :=
  Or.inr ⟨rfl, le_rfl⟩

private lemma suffixCandRel_trans {ord : ℕ → LinearOrder α} {l : List α}
    {s₁ s₂ s₃ : {s : List α // s ≠ []}}
    (h12 : suffixCandRel ord l s₁ s₂) (h23 : suffixCandRel ord l s₂ s₃) :
    suffixCandRel ord l s₁ s₃ := by
  rcases h12 with hlt12 | ⟨heq12, hlen12⟩ <;> rcases h23 with hlt23 | ⟨heq23, hlen23⟩
  · exact Or.inl (InfiniteWord.infGenLexLt_trans hlt12 hlt23)
  · exact Or.inl (heq23 ▸ hlt12)
  · exact Or.inl (heq12.symm ▸ hlt23)
  · exact Or.inr ⟨heq12.trans heq23, hlen12.trans hlen23⟩

private lemma suffixCandRel_total (ord : ℕ → LinearOrder α) (l : List α)
    (s₁ s₂ : {s : List α // s ≠ []}) :
    suffixCandRel ord l s₁ s₂ ∨ suffixCandRel ord l s₂ s₁ := by
  rcases InfiniteWord.infGenLexLt_trichotomy ord
      (List.periodicWord (s₁.1 ++ l) (List.append_ne_nil_of_left_ne_nil s₁.2 l))
      (List.periodicWord (s₂.1 ++ l) (List.append_ne_nil_of_left_ne_nil s₂.2 l)) with
      hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total s₁.1.length s₂.1.length with hle | hge
    · exact Or.inl (Or.inr ⟨heq, hle⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
  · exact Or.inr (Or.inl hgt)

private lemma exists_min_suffixCandRel (ord : ℕ → LinearOrder α) (l : List α) :
    ∀ {xs : List {s : List α // s ≠ []}}, xs ≠ [] →
      ∃ m ∈ xs, ∀ x ∈ xs, suffixCandRel ord l m x
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_singleton_self x, fun y hy ↦ by
      have hy_eq := List.mem_singleton.mp hy
      subst hy_eq
      exact suffixCandRel_refl ord l y⟩
  | a :: b :: xs, _ => by
    obtain ⟨m, hm_mem, hm_le⟩ := exists_min_suffixCandRel ord l (List.cons_ne_nil b xs)
    rcases suffixCandRel_total ord l a m with ham | hma
    · refine ⟨a, List.mem_cons_self, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with hx_eq | hx'
      · subst hx_eq; exact suffixCandRel_refl ord l x
      · exact suffixCandRel_trans ham (hm_le x hx')
    · refine ⟨m, List.mem_cons_of_mem a hm_mem, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with hx_eq | hx'
      · subst hx_eq; exact hma
      · exact hm_le x hx'

private lemma exists_isGenLyndon_suffix_append {ord : ℕ → LinearOrder α} {u l : List α}
    (hu : u ≠ []) (hl : List.IsGenLyndon ord l)
    (hlt : InfiniteWord.InfGenLexLt ord (List.periodicWord u hu) (List.periodicWord l hl.ne_nil)) :
    ∃ s : List α, s ≠ [] ∧ s <:+ u ∧ List.IsGenLyndon ord (s ++ l) := by
  let cands : List {s : List α // s ≠ []} :=
    (List.range u.length).attach.map fun ⟨k, hk⟩ ↦
      ⟨u.drop k, by
        intro h0
        have := congrArg List.length h0
        simp only [List.length_drop, List.length_nil] at this
        have := List.mem_range.mp hk
        omega⟩
  have hcands_ne : cands ≠ [] := by simp [cands, hu]
  obtain ⟨⟨s, hs_ne⟩, hs_mem, hs_min⟩ := exists_min_suffixCandRel ord l hcands_ne
  rcases List.mem_map.mp hs_mem with ⟨⟨k₀, hk₀⟩, _, hsk⟩
  have hs_eq : u.drop k₀ = s := Subtype.ext_iff.mp hsk
  have hs_suf : s <:+ u := hs_eq ▸ List.drop_suffix k₀ u
  have mem_cands : ∀ {t : List α} (ht : t ≠ []), t <:+ u → ⟨t, ht⟩ ∈ cands := by
    intro t ht ⟨p, hp⟩
    have hp_lt : p.length < u.length := by
      have hlen_hp := congrArg List.length hp
      have ht_pos := List.length_pos_of_ne_nil ht
      simp only [List.length_append] at hlen_hp; omega
    have hdrop : u.drop p.length = t := by
      rw [← hp, List.drop_left]
    refine List.mem_map.mpr ⟨⟨p.length, List.mem_range.mpr hp_lt⟩, List.mem_attach _ _, ?_⟩
    exact Subtype.ext hdrop
  have hsl_ne : s ++ l ≠ [] := List.append_ne_nil_of_left_ne_nil hs_ne l
  have hul_lt : InfiniteWord.InfGenLexLt ord
      (List.periodicWord (u ++ l) (List.append_ne_nil_of_left_ne_nil hu l))
      (List.periodicWord l hl.ne_nil) :=
    (periodicWord_lt_iff_append_periodicWord_lt ord hu hl.ne_nil).mp hlt
  have hsl_le_ul : InfiniteWord.InfGenLexLe ord (List.periodicWord (s ++ l) hsl_ne)
      (List.periodicWord (u ++ l) (List.append_ne_nil_of_left_ne_nil hu l)) := by
    rcases hs_min ⟨u, hu⟩ (mem_cands hu List.suffix_rfl) with hlt_su | ⟨heq_su, _⟩
    · exact infGenLexLt_infGenLexLe hlt_su
    · exact InfiniteWord.infGenLexLe_iff.mpr (Or.inl heq_su)
  have hsl_lt_l : InfiniteWord.InfGenLexLt ord
      (List.periodicWord (s ++ l) hsl_ne) (List.periodicWord l hl.ne_nil) :=
    infGenLexLt_of_infGenLexLe_of_infGenLexLt hsl_le_ul hul_lt
  refine ⟨s, hs_ne, hs_suf, (isGenLyndon_iff_forall_suffix_periodicWord_gt hsl_ne).mpr ?_⟩
  intro x y hx hy hsplit
  have hy_suf : y <:+ s ++ l := ⟨x, hsplit.symm⟩
  rcases isSuffix_append_cases hy_suf with ⟨_, hy_l⟩ | ⟨_, s', hs'_ne, hs'_suf, rfl⟩
  · exact infGenLexLt_of_infGenLexLt_of_infGenLexLe hsl_lt_l
      (periodicWord_le_of_isSuffix_of_isGenLyndon hl hy hy_l)
  · have hs'_len : s'.length < s.length := by
      have hlen := congrArg List.length hsplit
      have := List.length_pos_of_ne_nil hx
      simp only [List.length_append] at hlen; omega
    rcases hs_min ⟨s', hs'_ne⟩ (mem_cands hs'_ne (hs'_suf.trans hs_suf)) with
      hlt_ss' | ⟨_, hle_len⟩
    · exact hlt_ss'
    · dsimp only at hle_len; omega

private lemma exists_longest_isGenLyndon_suffix (ord : ℕ → LinearOrder α) {w : List α}
    (hw : w ≠ []) :
    ∃ v l : List α, w = v ++ l ∧ List.IsGenLyndon ord l ∧
      ∀ s : List α, List.IsGenLyndon ord s → s <:+ w → s.length ≤ l.length := by
  classical
  have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw
  have hex : ∃ k : ℕ, k < w.length ∧ List.IsGenLyndon ord (w.drop k) := by
    refine ⟨w.length - 1, Nat.sub_lt hw_pos Nat.one_pos, ?_⟩
    have hlen1 : (w.drop (w.length - 1)).length = 1 := by simp; omega
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen1
    rw [ha]; exact List.isGenLyndon_singleton ord a
  set k := Nat.find hex
  obtain ⟨hk_lt, hl_lyn⟩ := Nat.find_spec hex
  refine ⟨w.take k, w.drop k, (List.take_append_drop k w).symm, hl_lyn, fun s hs_lyn ⟨p, hp⟩ ↦ ?_⟩
  have hp_lt : p.length < w.length := by
    have hlen_hp := congrArg List.length hp
    have hs_pos := List.length_pos_of_ne_nil hs_lyn.ne_nil
    simp only [List.length_append] at hlen_hp; omega
  have hdrop : w.drop p.length = s := by rw [← hp, List.drop_left]
  have hk_le : k ≤ p.length := Nat.find_min' hex ⟨hp_lt, hdrop.symm ▸ hs_lyn⟩
  have hlen_s : s.length = w.length - p.length := by
    rw [← hdrop, List.length_drop]
  rw [hlen_s, List.length_drop]
  omega

/-- **Reutenauer's theorem** (combinatorial proof of Dolce–Restivo–Reutenauer): every finite word
`w` over an arbitrary alphabet `α` admits a unique nonincreasing factorization into finite
generalized Lyndon words with respect to `ord`. -/
theorem existsUnique_isFinGenLyndonFact (ord : ℕ → LinearOrder α) (w : List α) :
    ∃! ls : List (List α), List.IsFinGenLyndonFact ord w ls := by
  suffices hmain : ∀ n : ℕ, ∀ u : List α, u.length = n →
      ∃! ls : List (List α), List.IsFinGenLyndonFact ord u ls from
    hmain w.length w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hlen
    by_cases hu : u = []
    · subst hu
      exact ⟨[], List.isFinGenLyndonFact_nil ord,
        fun ls hls ↦ (eq_nil_iff_of_isFinGenLyndonFact hls).mpr rfl⟩
    · obtain ⟨v, l, huv, hl_lyn, hl_max⟩ := exists_longest_isGenLyndon_suffix ord hu
      have hv_lt : v.length < n := by
        have := List.length_pos_of_ne_nil hl_lyn.ne_nil
        rw [← hlen, huv, List.length_append]; omega
      obtain ⟨init, hinit_fact, hinit_uniq⟩ := ih v.length hv_lt v rfl
      have hinit_flat : init.flatten = v :=
        ((List.isFinGenLyndonFact_def _ _ _).mp hinit_fact).1
      have hexists : List.IsFinGenLyndonFact ord u (init ++ [l]) := by
        refine isFinGenLyndonFact_concat_iff.mpr ⟨by rw [hinit_flat, ← huv],
          hinit_flat.symm ▸ hinit_fact, hl_lyn, fun hinit_ne hlast_ne hl_ne ↦ ?_⟩
        by_contra hnot_le
        have hlt_last : InfiniteWord.InfGenLexLt ord
            (List.periodicWord (init.getLast hinit_ne) hlast_ne)
            (List.periodicWord l hl_ne) :=
          InfiniteWord.not_infGenLexLe_iff.mp hnot_le
        obtain ⟨s, hs_ne, hs_suf, hsl_lyn⟩ :=
          exists_isGenLyndon_suffix_append hlast_ne hl_lyn hlt_last
        have hs_suf_v : s <:+ v := by
          rw [← hinit_flat, ← List.dropLast_append_getLast hinit_ne, List.flatten_append,
            List.flatten_singleton]
          exact hs_suf.trans (List.suffix_append _ _)
        have hsl_suf_u : s ++ l <:+ u := by
          rcases hs_suf_v with ⟨p, rfl⟩
          exact ⟨p, by rw [huv, List.append_assoc]⟩
        have hle_len := hl_max (s ++ l) hsl_lyn hsl_suf_u
        have hs_pos := List.length_pos_of_ne_nil hs_ne
        rw [List.length_append] at hle_len; omega
      refine ⟨init ++ [l], hexists, fun ls hls_fact ↦ ?_⟩
      have hls_ne : ls ≠ [] := fun h0 ↦ hu ((eq_nil_iff_of_isFinGenLyndonFact hls_fact).mp h0)
      obtain ⟨hl'_lyn, hl'_suf, hl'_max⟩ := getLast_isFinGenLyndonFact_isLongestSuffix hls_fact
        hls_ne
      have hl_suf : l <:+ u := ⟨v, huv.symm⟩
      have _hlen_eq : (ls.getLast hls_ne).length = l.length :=
        le_antisymm (hl_max _ hl'_lyn hl'_suf) (hl'_max l hl_lyn hl_suf)
      have hls_split : ls.dropLast ++ [ls.getLast hls_ne] = ls :=
        List.dropLast_append_getLast hls_ne
      have hls_concat := isFinGenLyndonFact_concat_iff.mp (hls_split.symm ▸ hls_fact)
      have hflat_eq : (ls.dropLast).flatten ++ ls.getLast hls_ne = v ++ l :=
        hls_concat.1.trans huv
      have hl_eq : ls.getLast hls_ne = l := by
        have hd := congrArg (List.drop (ls.dropLast).flatten.length) hflat_eq
        have hv_len_eq : (ls.dropLast).flatten.length = v.length := by
          have := congrArg List.length hflat_eq
          simp only [List.length_append] at this; omega
        rwa [List.drop_left, hv_len_eq, List.drop_left] at hd
      have hv_eq : (ls.dropLast).flatten = v :=
        List.append_cancel_right (hl_eq ▸ hflat_eq)
      have hdrop_eq : ls.dropLast = init :=
        hinit_uniq ls.dropLast (hv_eq ▸ hls_concat.2.1)
      rw [← hls_split, hdrop_eq, hl_eq]

/-- The canonical nonincreasing finite generalized Lyndon factorization of `w : List α` under
`ord`. -/
noncomputable def finGenLyndonFact (ord : ℕ → LinearOrder α) (w : List α) :
    List (List α) :=
  (existsUnique_isFinGenLyndonFact ord w).choose

theorem finGenLyndonFact_def (ord : ℕ → LinearOrder α) (w : List α) :
    finGenLyndonFact ord w = (existsUnique_isFinGenLyndonFact ord w).choose := by rfl

/-- `finGenLyndonFact ord w` satisfies `List.IsFinGenLyndonFact ord w`. -/
theorem finGenLyndonFact_spec (ord : ℕ → LinearOrder α) (w : List α) :
    List.IsFinGenLyndonFact ord w (finGenLyndonFact ord w) :=
  (existsUnique_isFinGenLyndonFact ord w).choose_spec.1

/-- Any finite nonincreasing generalized Lyndon factorization of `w` equals
`finGenLyndonFact ord w`. -/
theorem eq_finGenLyndonFact_of_isFinGenLyndonFact {ord : ℕ → LinearOrder α} {w : List α}
    {ls : List (List α)} (h : List.IsFinGenLyndonFact ord w ls) :
    ls = finGenLyndonFact ord w :=
  (existsUnique_isFinGenLyndonFact ord w).choose_spec.2 ls h

/-- `List.IsFinGenLyndonFact ord w ls` holds if and only if `ls = finGenLyndonFact ord w`. -/
theorem isFinGenLyndonFact_iff_eq_finGenLyndonFact {ord : ℕ → LinearOrder α} {w : List α}
    {ls : List (List α)} :
    List.IsFinGenLyndonFact ord w ls ↔ ls = finGenLyndonFact ord w :=
  ⟨eq_finGenLyndonFact_of_isFinGenLyndonFact, fun h ↦ h ▸ finGenLyndonFact_spec ord w⟩

/-- Flattening `finGenLyndonFact ord w` recovers `w`. -/
@[simp, grind =] theorem flatten_finGenLyndonFact (ord : ℕ → LinearOrder α) (w : List α) :
    (finGenLyndonFact ord w).flatten = w :=
  ((List.isFinGenLyndonFact_def _ _ _).mp (finGenLyndonFact_spec ord w)).1

/-- Every factor in `finGenLyndonFact ord w` is a finite generalized Lyndon word. -/
theorem isGenLyndon_mem_finGenLyndonFact {ord : ℕ → LinearOrder α} {w l : List α}
    (hl : l ∈ finGenLyndonFact ord w) : List.IsGenLyndon ord l :=
  ((List.isFinGenLyndonFact_def _ _ _).mp (finGenLyndonFact_spec ord w)).2.1 l hl

/-- The canonical factorization of the empty word is empty. -/
@[simp, grind =] theorem finGenLyndonFact_nil (ord : ℕ → LinearOrder α) :
    finGenLyndonFact ord ([] : List α) = [] :=
  (eq_finGenLyndonFact_of_isFinGenLyndonFact (List.isFinGenLyndonFact_nil ord)).symm

/-- `finGenLyndonFact ord w = []` holds if and only if `w = []`. -/
theorem finGenLyndonFact_eq_nil_iff {ord : ℕ → LinearOrder α} {w : List α} :
    finGenLyndonFact ord w = [] ↔ w = [] :=
  eq_nil_iff_of_isFinGenLyndonFact (finGenLyndonFact_spec ord w)

/-- `finGenLyndonFact ord w = [w]` holds if and only if `List.IsGenLyndon ord w`. -/
theorem finGenLyndonFact_eq_singleton_iff {ord : ℕ → LinearOrder α} {w : List α} :
    finGenLyndonFact ord w = [w] ↔ List.IsGenLyndon ord w := by
  rw [eq_comm, ← isFinGenLyndonFact_iff_eq_finGenLyndonFact, List.isFinGenLyndonFact_singleton]

/-- The canonical factorization of a finite generalized Lyndon word `w` is `[w]`. -/
theorem finGenLyndonFact_of_isGenLyndon {ord : ℕ → LinearOrder α} {w : List α}
    (hw : List.IsGenLyndon ord w) : finGenLyndonFact ord w = [w] :=
  finGenLyndonFact_eq_singleton_iff.mpr hw

end FiniteLyndonFactorization

end Papers.arxiv_1905_04746
