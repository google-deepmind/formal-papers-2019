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

public import Papers.arxiv_1905_04746.FiniteSuffix
public import Papers.arxiv_1905_04746.Existence

/-!
# Characterization of Infinite Generalized Lyndon Words and Extendability

This module establishes the prefix characterization of infinite generalized Lyndon words over an
arbitrary alphabet `α` (Section 6 of Burcroff–Winsor, under standard Lean axioms) together with
the extendability observations, open conjecture, and concrete Galois witnesses of Section 7:

- A primitive right-infinite word is infinite generalized Lyndon if and only if it has infinitely
  many finite generalized Lyndon prefixes, and primitivity cannot be dropped (witnessed by
  $(01)^\omega$ under the alternating order `List.altLexOrder`).
- No single-letter word consisting of a greatest letter under `ord 0` is a prefix of any infinite
  generalized Lyndon word.
- Recall of the Burcroff–Winsor extension conjecture (`BurcroffWinsorConjecture`).
- Every finite standard Lyndon word (other than a singleton of a greatest letter) extends to an
  infinite standard Lyndon word by appending an $\omega$-power of a maximal letter; in particular,
  every finite standard Lyndon word of length at least `2` extends to an infinite standard Lyndon
  word over any linear order.
- Under `List.altLexOrder` on `Fin 2`, `galoisEight = [0, 1, 0, 0, 0, 0, 1, 0]` is a finite Galois
  word that cannot be extended to an infinite Galois word by appending $0^\omega$ or $1^\omega$,
  yet extends to an infinite Galois word by appending $01^\omega$.

## Main declarations (in `namespace Papers.arxiv_1905_04746`)

- `infinite_genLyndon_prefixes_of_isInfGenLyndon`,
  `isInfGenLyndon_iff_infinite_genLyndon_prefixes`,
  `isInfGenLyndon_iff_infinite_genLyndon_prefixes_set`,
  `isInfGenLyndon_iff_isPrimitiveInf_and_infinite_genLyndon_prefixes`: prefix characterization
  of infinite generalized Lyndon words among primitive right-infinite words.
- `isGenLyndon_altLexOrder_zero_one`,
  `periodicWord_zero_one_isGenLyndon_odd_prefix`,
  `periodicWord_zero_one_not_isInfGenLyndon_and_infinite_prefixes`,
  `periodicWord_zero_one_not_isInfGenLyndon_and_infinite_prefixes_set`:
  sharpness witness $(01)^\omega$ under `List.altLexOrder` showing primitivity is necessary.
- `not_isInfGenLyndon_of_isGreatest_posZero`,
  `not_isPrefix_isInfGenLyndon_of_isGreatest_posZero`,
  `exists_singleton_not_isPrefix_isInfGenLyndon`:
  non-extendability of the maximum single-letter word under `ord 0`.
- `BurcroffWinsorConjecture`, `burcroffWinsorConjecture_def`, `burcroffWinsorConjecture_iff`:
  transparent recall of `InfiniteWord.BurcroffWinsorConjecture` stating that every finite
  generalized Lyndon word of length at least `2` is a prefix of an infinite generalized Lyndon word.
- `isInfGenLyndon_infPrepend_const_max_of_isGenLyndon_stdLexOrder_of_mem_le`,
  `isInfGenLyndon_infPrepend_const_max_of_isGenLyndon_stdLexOrder_of_ne_singleton`,
  `isInfGenLyndon_infPrepend_const_max_of_isGenLyndon_stdLexOrder`,
  `exists_isInfGenLyndon_extension_stdLexOrder`:
  extension of finite standard Lyndon words by appending an $\omega$-power of a maximal letter.
- `galoisEight`, `galoisEight_def`, `isGenLyndon_altLexOrder_galoisEight`,
  `not_isInfGenLyndon_galoisEight_append_zeros`,
  `not_isInfGenLyndon_galoisEight_append_ones`,
  `not_isInfGenLyndon_galoisEight_append_const`,
  `isInfGenLyndon_galoisEight_append_zero_ones`,
  `infPrefixCompat_galoisEight_append_zero_ones`,
  `exists_isInfGenLyndon_extension_altLexOrder_galoisEight`:
  concrete binary Galois word `01000010` demonstrating failure of constant-letter extensions and
  existence of the extension $01000010 \cdot 01^\omega$.

## Source correspondence

Corresponds to `main.tex` Sections 6–7:
- `main.tex:333–344`: `infinite_genLyndon_prefixes_of_isInfGenLyndon`,
  `isInfGenLyndon_iff_infinite_genLyndon_prefixes`,
  `isInfGenLyndon_iff_infinite_genLyndon_prefixes_set`,
  `isInfGenLyndon_iff_isPrimitiveInf_and_infinite_genLyndon_prefixes`.
- `main.tex:347`: `periodicWord_zero_one_isGenLyndon_odd_prefix`,
  `periodicWord_zero_one_not_isInfGenLyndon_and_infinite_prefixes`,
  `periodicWord_zero_one_not_isInfGenLyndon_and_infinite_prefixes_set`.
- `main.tex:351`: `not_isInfGenLyndon_of_isGreatest_posZero`,
  `not_isPrefix_isInfGenLyndon_of_isGreatest_posZero`,
  `exists_singleton_not_isPrefix_isInfGenLyndon`.
- `main.tex:353–355`: `BurcroffWinsorConjecture`, `burcroffWinsorConjecture_def`,
  `burcroffWinsorConjecture_iff`.
- `main.tex:357`: `isInfGenLyndon_infPrepend_const_max_of_isGenLyndon_stdLexOrder`,
  `exists_isInfGenLyndon_extension_stdLexOrder`, `galoisEight`,
  `isGenLyndon_altLexOrder_galoisEight`, `not_isInfGenLyndon_galoisEight_append_zeros`,
  `not_isInfGenLyndon_galoisEight_append_ones`, `not_isInfGenLyndon_galoisEight_append_const`,
  `isInfGenLyndon_galoisEight_append_zero_ones`, and
  `exists_isInfGenLyndon_extension_altLexOrder_galoisEight`.

## Formalization notes

- **Section 6 remark (`main.tex:347`, `arXiv:1905.04746v2`)**: The remark notes that $(01)^\omega$
  under the alternating order has infinitely many Galois prefixes $(01)^k 0$ while mentioning that
  $01$ is not Galois. In fact, the finite word `[0, 1]` is Galois under `List.altLexOrder`
  (`isGenLyndon_altLexOrder_zero_one`), whereas the periodic infinite word $(01)^\omega$ is not
  infinite generalized Lyndon (`periodicWord_zero_one_not_isInfGenLyndon_and_infinite_prefixes`).
-/

public section

namespace Papers.arxiv_1905_04746

/-! ### 1. Prefix Characterization of Infinite Generalized Lyndon Words -/

section Characterization

variable {α : Type*}

/-- Every infinite generalized Lyndon word `w` has infinitely many finite generalized Lyndon
prefixes. -/
theorem infinite_genLyndon_prefixes_of_isInfGenLyndon
    {ord : ℕ → LinearOrder α} {w : ℕ → α} (hw : InfiniteWord.IsInfGenLyndon ord w) :
    {n : ℕ | List.IsGenLyndon ord (List.infPrefix w n)}.Infinite := by
  by_contra hfin
  rcases exists_infinite_fact_or_prefix_tail_dichotomy ord w with
    ⟨factors, hfact⟩ | ⟨ls, hls_fact, hls_pref, hinf_m, htail_le⟩
  · exact not_hasInfGenLyndonSuffix_of_infinite hfact hw.hasInfGenLyndonSuffix
  · have hls : ls ≠ [] := by
      rintro rfl
      simp only [List.flatten_nil, List.length_nil, infDrop_zero] at hinf_m
      exact hfin hinf_m
    have hlast_ne : ls.getLast hls ≠ [] :=
      (((List.isFinGenLyndonFact_def _ _ _).mp hls_fact).2.1
        (ls.getLast hls) (List.getLast_mem hls)).ne_nil
    have hflat_ne : ls.flatten ≠ [] :=
      (eq_nil_iff_of_isFinGenLyndonFact hls_fact).not.mp hls
    have hle_last :
        InfiniteWord.InfGenLexLe ord (infDrop w ls.flatten.length)
          (List.periodicWord (ls.getLast hls) hlast_ne) :=
      htail_le hls hlast_ne
    have hle_flat :
        InfiniteWord.InfGenLexLe ord (List.periodicWord (ls.getLast hls) hlast_ne)
          (List.periodicWord ls.flatten hflat_ne) :=
      periodicWord_getLast_le_periodicWord_of_isFinGenLyndonFact
        hls_fact hls hflat_ne hlast_ne
    have hle_om :
        InfiniteWord.InfGenLexLe ord (infDrop w ls.flatten.length)
          (List.periodicWord ls.flatten hflat_ne) :=
      InfiniteWord.infGenLexLe_trans hle_last hle_flat
    have hle_prep :
        InfiniteWord.InfGenLexLe ord (infDrop w ls.flatten.length)
          (infPrepend ls.flatten (infDrop w ls.flatten.length)) :=
      (periodicWord_ge_iff_infPrepend_ge ord hflat_ne (infDrop w ls.flatten.length)).mp hle_om
    have hw_eq : infPrepend ls.flatten (infDrop w ls.flatten.length) = w := by
      calc
        infPrepend ls.flatten (infDrop w ls.flatten.length)
            = infPrepend (List.infPrefix w ls.flatten.length) (infDrop w ls.flatten.length) := by
              rw [hls_pref]
        _ = w := (eq_infPrepend_infPrefix_infDrop w ls.flatten.length).symm
    rw [hw_eq] at hle_prep
    exact InfiniteWord.not_infGenLexLt_iff.mpr hle_prep
      (InfiniteWord.isInfGenLyndon_iff.mp hw ls.flatten.length
        (List.length_pos_of_ne_nil hflat_ne))

/-- **Prefix characterization of infinite generalized Lyndon words**: a primitive right-infinite
word `w` is infinite generalized Lyndon with respect to `ord` if and only if it has infinitely many
finite generalized Lyndon prefixes. -/
theorem isInfGenLyndon_iff_infinite_genLyndon_prefixes
    {ord : ℕ → LinearOrder α} {w : ℕ → α} (hprim : IsPrimitiveInf w) :
    InfiniteWord.IsInfGenLyndon ord w ↔
      {n : ℕ | List.IsGenLyndon ord (List.infPrefix w n)}.Infinite :=
  ⟨infinite_genLyndon_prefixes_of_isInfGenLyndon,
    isInfGenLyndon_of_isPrimitiveInf_of_infinite_prefixes hprim⟩

/-- List-set form of the prefix characterization: a primitive right-infinite word `w` is infinite
generalized Lyndon if and only if its set of finite generalized Lyndon prefixes is infinite. -/
theorem isInfGenLyndon_iff_infinite_genLyndon_prefixes_set
    {ord : ℕ → LinearOrder α} {w : ℕ → α} (hprim : IsPrimitiveInf w) :
    InfiniteWord.IsInfGenLyndon ord w ↔
      {u : List α | (∃ n : ℕ, u = List.infPrefix w n) ∧ List.IsGenLyndon ord u}.Infinite :=
  (isInfGenLyndon_iff_infinite_genLyndon_prefixes hprim).trans
    (infinite_genLyndon_prefixes_set_iff ord w).symm

/-- Unconditional form of the prefix characterization: a right-infinite word `w` is infinite
generalized Lyndon if and only if it is primitive and has infinitely many finite generalized Lyndon
prefixes. -/
theorem isInfGenLyndon_iff_isPrimitiveInf_and_infinite_genLyndon_prefixes
    {ord : ℕ → LinearOrder α} {w : ℕ → α} :
    InfiniteWord.IsInfGenLyndon ord w ↔
      IsPrimitiveInf w ∧ {n : ℕ | List.IsGenLyndon ord (List.infPrefix w n)}.Infinite :=
  ⟨fun hw ↦ ⟨isPrimitiveInf_of_isInfGenLyndon hw,
      infinite_genLyndon_prefixes_of_isInfGenLyndon hw⟩,
    fun ⟨hprim, hinf⟩ ↦ isInfGenLyndon_of_isPrimitiveInf_of_infinite_prefixes hprim hinf⟩

/-- Under `List.altLexOrder` on `Fin 2`, the finite word `[0, 1]` is generalized Lyndon (Galois).
-/
theorem isGenLyndon_altLexOrder_zero_one :
    List.IsGenLyndon List.altLexOrder ([0, 1] : List (Fin 2)) := by
  decide

private lemma periodicWord_zero_one_eq_zero_one_zero_one :
    List.periodicWord ([0, 1] : List (Fin 2)) (by decide) =
      List.periodicWord ([0, 1, 0, 1] : List (Fin 2)) (by decide) := by
  have hpow : ([0, 1, 0, 1] : List (Fin 2)) = ([0, 1] : List (Fin 2)).wordPow 2 := by decide
  calc
    List.periodicWord ([0, 1] : List (Fin 2)) (by decide)
        = List.periodicWord (([0, 1] : List (Fin 2)).wordPow 2)
            (wordPow_ne_nil (by decide) (by omega)) :=
          (periodicWord_wordPow (by decide) (by omega)).symm
    _ = List.periodicWord ([0, 1, 0, 1] : List (Fin 2)) (by decide) :=
          periodicWord_congr hpow.symm _ _

/-- Under `List.altLexOrder` on `Fin 2`, every odd-length prefix `(01)^k 0` of `(01)^ω` is a
finite generalized Lyndon (Galois) word. -/
theorem periodicWord_zero_one_isGenLyndon_odd_prefix (k : ℕ) :
    List.IsGenLyndon List.altLexOrder
      (List.infPrefix (List.periodicWord ([0, 1] : List (Fin 2)) (by decide)) (2 * k + 1)) := by
  rw [periodicWord_zero_one_eq_zero_one_zero_one]
  exact lemma6_counterexample_isGenLyndon_prefix k

/-- **Sharpness witness**: primitivity cannot be dropped in the prefix characterization. Under
`List.altLexOrder` on `Fin 2`, the periodic word `(01)^ω` is not infinite generalized Lyndon yet has
infinitely many finite generalized Lyndon prefixes. -/
theorem periodicWord_zero_one_not_isInfGenLyndon_and_infinite_prefixes :
    let w : ℕ → Fin 2 := List.periodicWord ([0, 1] : List (Fin 2)) (by decide)
    ¬ InfiniteWord.IsInfGenLyndon List.altLexOrder w ∧
      {n : ℕ | List.IsGenLyndon List.altLexOrder (List.infPrefix w n)}.Infinite := by
  intro w
  refine ⟨fun hw ↦
    isPrimitiveInf_iff.mp (isPrimitiveInf_of_isInfGenLyndon hw)
      (isPeriodicOneSided_periodicWord _ _), ?_⟩
  simpa only [w, periodicWord_zero_one_eq_zero_one_zero_one] using
    lemma6_counterexample_infinite_prefixes

/-- List-set form of the sharpness witness `(01)^ω` under `List.altLexOrder`. -/
theorem periodicWord_zero_one_not_isInfGenLyndon_and_infinite_prefixes_set :
    let w : ℕ → Fin 2 := List.periodicWord ([0, 1] : List (Fin 2)) (by decide)
    ¬ InfiniteWord.IsInfGenLyndon List.altLexOrder w ∧
      {u : List (Fin 2) |
        (∃ n : ℕ, u = List.infPrefix w n) ∧ List.IsGenLyndon List.altLexOrder u}.Infinite :=
  ⟨periodicWord_zero_one_not_isInfGenLyndon_and_infinite_prefixes.1,
    (infinite_genLyndon_prefixes_set_iff List.altLexOrder _).mpr
      periodicWord_zero_one_not_isInfGenLyndon_and_infinite_prefixes.2⟩

end Characterization

/-! ### 2. Maximal-Letter Non-Extendability and the Burcroff–Winsor Conjecture -/

section MaximalLetterAndConjecture

variable {α : Type*}

/-- If `a` is greatest under `ord 0`, then no infinite generalized Lyndon word `w` satisfies
`w 0 = a`. -/
theorem not_isInfGenLyndon_of_isGreatest_posZero
    {ord : ℕ → LinearOrder α} {a : α} (hmax : ∀ b : α, List.posLe ord 0 b a)
    {w : ℕ → α} (hw0 : w 0 = a) : ¬ InfiniteWord.IsInfGenLyndon ord w := by
  intro hw
  have hne_const : ∃ k : ℕ, w k ≠ a := by
    by_contra hall
    push Not at hall
    have hdrop1 : infDrop w 1 = w := funext fun i ↦ by rw [infDrop_apply, hall (1 + i), hall i]
    exact isPrimitiveInf_iff_forall_infDrop_ne.mp
      (isPrimitiveInf_of_isInfGenLyndon hw) 1 Nat.zero_lt_one hdrop1
  obtain ⟨k, hk_ne⟩ := hne_const
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ hk_ne (h0 ▸ hw0)
  have hlt0 : List.posLt ord 0 (w k) a :=
    (List.posLe_iff_eq_or_posLt.mp (hmax (w k))).resolve_left hk_ne
  have hlt_drop : InfiniteWord.InfGenLexLt ord (infDrop w k) w :=
    InfiniteWord.infGenLexLt_iff.mpr
      ⟨0, rfl, by simpa only [infDrop_apply, Nat.add_zero, hw0] using hlt0⟩
  exact InfiniteWord.infGenLexLt_asymm (InfiniteWord.isInfGenLyndon_iff.mp hw k hk_pos) hlt_drop

/-- **Maximal-letter non-extendability**: if `a` is greatest under `ord 0`, then the single-letter
generalized Lyndon word `[a]` is not a prefix of any infinite generalized Lyndon word. -/
theorem not_isPrefix_isInfGenLyndon_of_isGreatest_posZero
    {ord : ℕ → LinearOrder α} {a : α} (hmax : ∀ b : α, List.posLe ord 0 b a)
    {w : ℕ → α} (hw : InfiniteWord.IsInfGenLyndon ord w) : ¬ InfPrefixCompat [a] w := by
  intro hpref
  have h1 : List.infPrefix w 1 = [a] := by
    simpa only [infPrefixCompat_iff, List.length_singleton] using hpref
  have hw0 : w 0 = a := by
    have hg := congrArg (fun l : List α ↦ l[0]?) h1
    simpa only [List.getElem?_infPrefix, Nat.zero_lt_one, ↓reduceIte,
      List.getElem?_cons_zero, Option.some.injEq] using hg
  exact not_isInfGenLyndon_of_isGreatest_posZero hmax hw0 hw

/-- Over any finite nonempty alphabet `α` and generalized lexicographic order `ord`, there exists
a single-letter generalized Lyndon word `[a]` that is not a prefix of any infinite generalized
Lyndon word. -/
theorem exists_singleton_not_isPrefix_isInfGenLyndon
    [Finite α] [Nonempty α] (ord : ℕ → LinearOrder α) :
    ∃ a : α, List.IsGenLyndon ord [a] ∧
      ∀ w : ℕ → α, InfiniteWord.IsInfGenLyndon ord w → ¬ InfPrefixCompat [a] w := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : LinearOrder α := ord 0
  let a : α := Finset.univ.max' Finset.univ_nonempty
  refine ⟨a, List.isGenLyndon_singleton ord a, fun w hw ↦
    not_isPrefix_isInfGenLyndon_of_isGreatest_posZero (fun b ↦ ?_) hw⟩
  exact Finset.le_max' Finset.univ b (Finset.mem_univ b)

/-- **Burcroff–Winsor Extension Conjecture**: every finite generalized Lyndon word of length at
least `2` over an alphabet `α : Type u` is a prefix of some infinite generalized Lyndon word.
Transparently recalls `InfiniteWord.BurcroffWinsorConjecture`. -/
public abbrev BurcroffWinsorConjecture.{u} : Prop :=
  InfiniteWord.BurcroffWinsorConjecture.{u}

theorem burcroffWinsorConjecture_def.{u} :
    BurcroffWinsorConjecture.{u} =
      (∀ {α : Type u} (ord : ℕ → LinearOrder α) (v : List α),
        List.IsGenLyndon ord v → 2 ≤ v.length →
          ∃ w : ℕ → α, InfiniteWord.IsInfGenLyndon ord w ∧ InfPrefixCompat v w) := by
  simp only [infPrefixCompat_def]
  exact InfiniteWord.burcroffWinsorConjecture_def.{u}

theorem burcroffWinsorConjecture_iff.{u} :
    BurcroffWinsorConjecture.{u} ↔
      ∀ {α : Type u} (ord : ℕ → LinearOrder α) (v : List α),
        List.IsGenLyndon ord v → 2 ≤ v.length →
          ∃ w : ℕ → α, InfiniteWord.IsInfGenLyndon ord w ∧ InfPrefixCompat v w := by
  simp only [infPrefixCompat_iff]
  exact InfiniteWord.burcroffWinsorConjecture_iff.{u}

end MaximalLetterAndConjecture

/-! ### 3. Extension of Finite Standard Lyndon Words -/

section StandardLyndonExtension

variable {α : Type*}

private lemma genLexLt_stdLexOrder_cancel_left [LinearOrder α] {s p q : List α}
    (hlen : q.length = p.length)
    (h : List.GenLexLt List.stdLexOrder (s ++ q) (s ++ p)) :
    List.GenLexLt List.stdLexOrder q p := by
  have hlen_app : (s ++ q).length = (s ++ p).length := by simp [hlen]
  obtain ⟨i, hiq, hip, htake, hlt⟩ := (List.genLexLt_iff_exists_index_of_length_eq hlen_app).mp h
  have hsi : s.length ≤ i := by
    by_contra hlt_s
    have hlt_s' : i < s.length := Nat.lt_of_not_ge hlt_s
    rw [List.getElem_append_left hlt_s', List.getElem_append_left hlt_s'] at hlt
    exact List.posLt_irrefl List.stdLexOrder i s[i] hlt
  have hjq : i - s.length < q.length := by rw [List.length_append] at hiq; omega
  have hjp : i - s.length < p.length := hlen ▸ hjq
  refine (List.genLexLt_iff_exists_index_of_length_eq hlen).mpr ⟨i - s.length, hjq, hjp, ?_, ?_⟩
  · have hdrop := congrArg (List.drop s.length) htake
    rw [List.drop_take, List.drop_take, List.drop_left, List.drop_left] at hdrop
    exact hdrop
  · rw [List.getElem_append_right hsi, List.getElem_append_right hsi] at hlt
    simpa only [List.posLt_stdLexOrder_iff] using hlt

private lemma not_isPrefix_of_isGenLyndon_stdLexOrder_suffix [LinearOrder α] {v p s : List α}
    (hv : List.IsGenLyndon List.stdLexOrder v) (hp : p ≠ []) (hs : s ≠ [])
    (hsplit : v = p ++ s) : ¬ (s <+: v) := by
  rintro ⟨q, hsq⟩
  have hlen_qp : q.length = p.length := by
    have h1 := congrArg List.length hsq
    have h2 := congrArg List.length hsplit
    simp only [List.length_append] at h1 h2
    omega
  have hq : q ≠ [] := List.ne_nil_of_length_pos (hlen_qp ▸ List.length_pos_of_ne_nil hp)
  have h1 : List.GenLexLt List.stdLexOrder (s ++ q) (s ++ p) := by
    rw [hsq, hsplit]
    exact (List.isGenLyndon_iff.mp hv).2 p s hp hs hsplit
  have hqp : List.GenLexLt List.stdLexOrder q p := genLexLt_stdLexOrder_cancel_left hlen_qp h1
  have hqs_lt_ps : List.GenLexLt List.stdLexOrder (q ++ s) (p ++ s) :=
    genLexLt_append_right_of_length_eq hlen_qp hqp s s
  have hps_lt_qs : List.GenLexLt List.stdLexOrder (p ++ s) (q ++ s) := by
    rw [← hsplit, ← hsq]
    exact (List.isGenLyndon_iff.mp hv).2 s q hs hq hsq.symm
  exact List.genLexLt_asymm hps_lt_qs hqs_lt_ps

private lemma getElem_zero_lt_of_isGenLyndon_stdLexOrder [LinearOrder α] {a_max : α}
    {v : List α} (hv : List.IsGenLyndon List.stdLexOrder v) (hmax : ∀ b ∈ v, b ≤ a_max)
    (hne : v ≠ [a_max]) : v[0]'(List.length_pos_of_ne_nil hv.ne_nil) < a_max := by
  have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv.ne_nil
  have hle0 : v[0]'hv_pos ≤ a_max := hmax _ (List.getElem_mem hv_pos)
  refine lt_of_le_of_ne hle0 fun h0_eq ↦ ?_
  have hlen2 : 2 ≤ v.length := by
    cases v with
    | nil => exact absurd rfl hv.ne_nil
    | cons x xs =>
      cases xs with
      | nil =>
        simp only [List.getElem_cons_zero] at h0_eq
        exact absurd (congrArg (fun a ↦ [a]) h0_eq) hne
      | cons y ys => simp
  have hex_lt : ∃ j : ℕ, ∃ hj : j < v.length, v[j] ≠ a_max := by
    by_contra hall
    push Not at hall
    have hrot1 : v.rotate 1 = v := by
      refine List.ext_getElem (List.length_rotate v 1) fun i hi₁ hi₂ ↦ ?_
      rw [List.getElem_rotate, hall ((i + 1) % v.length) (Nat.mod_lt _ hv_pos), hall i hi₂]
    exact hv.isPrimitive.2 1 Nat.zero_lt_one (by omega) hrot1
  obtain ⟨j, hj, hj_ne⟩ := hex_lt
  have hj_pos : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ hj_ne (by simpa only [h0] using h0_eq)
  have hj_lt : v[j] < v[0]'hv_pos :=
    h0_eq ▸ lt_of_le_of_ne (hmax _ (List.getElem_mem hj)) hj_ne
  have hrot_lt : List.GenLexLt List.stdLexOrder (v.rotate j) v := by
    refine (List.genLexLt_iff_exists_index_of_length_eq (List.length_rotate v j)).mpr
      ⟨0, by rw [List.length_rotate]; exact hv_pos, hv_pos, rfl, ?_⟩
    rw [List.posLt_stdLexOrder_iff, List.getElem_rotate]
    simpa only [Nat.zero_add, Nat.mod_eq_of_lt hj] using hj_lt
  exact List.genLexLt_asymm (hv.lt_rotate hj_pos hj) hrot_lt

/-- **Standard Lyndon extension (letterwise maximal form)**: if `v` is a finite standard Lyndon
word other than `[a_max]` and every letter of `v` is at most `a_max`, then
`infPrepend v (fun _ ↦ a_max)` is an infinite standard Lyndon word. -/
theorem isInfGenLyndon_infPrepend_const_max_of_isGenLyndon_stdLexOrder_of_mem_le
    [LinearOrder α] {a_max : α} {v : List α} (hv : List.IsGenLyndon List.stdLexOrder v)
    (hmax : ∀ b ∈ v, b ≤ a_max) (hne : v ≠ [a_max]) :
    InfiniteWord.IsInfGenLyndon List.stdLexOrder (infPrepend v (fun _ ↦ a_max)) := by
  set w : ℕ → α := infPrepend v (fun _ ↦ a_max)
  have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv.ne_nil
  have hv0_lt : v[0]'hv_pos < a_max := getElem_zero_lt_of_isGenLyndon_stdLexOrder hv hmax hne
  refine InfiniteWord.isInfGenLyndon_iff.mpr fun k hk_pos ↦ ?_
  by_cases hkv : v.length ≤ k
  · refine InfiniteWord.infGenLexLt_iff.mpr ⟨0, rfl, ?_⟩
    rw [List.posLt_stdLexOrder_iff, Nat.add_zero]
    dsimp only [w]
    rw [infPrepend_apply_lt v _ hv_pos, infPrepend_apply_ge v _ hkv]
    exact hv0_lt
  · have hk_lt : k < v.length := Nat.lt_of_not_ge hkv
    set p : List α := v.take k
    set s : List α := v.drop k
    have hp : p ≠ [] := List.ne_nil_of_length_pos (by simp only [p, List.length_take]; omega)
    have hs : s ≠ [] := List.ne_nil_of_length_pos (by simp only [s, List.length_drop]; omega)
    have hsplit : v = p ++ s := (List.take_append_drop k v).symm
    have hlen_sp : v.length = (s ++ p).length := by
      rw [hsplit, List.length_append, List.length_append, Nat.add_comm]
    have hlt_rot : List.GenLexLt List.stdLexOrder v (s ++ p) := by
      have h := (List.isGenLyndon_iff.mp hv).2 p s hp hs hsplit
      rwa [← hsplit] at h
    obtain ⟨j, hjv, hjsp, htake, hpos⟩ :=
      (List.genLexLt_iff_exists_index_of_length_eq hlen_sp).mp hlt_rot
    have hjs : j < s.length := by
      by_contra hge
      have hle_s : s.length ≤ j := Nat.not_lt.mp hge
      have ht := congrArg (List.take s.length) htake
      rw [List.take_take, List.take_take, Nat.min_eq_left hle_s, List.take_left] at ht
      exact not_isPrefix_of_isGenLyndon_stdLexOrder_suffix hv hp hs hsplit
        (List.prefix_iff_eq_take.mpr ht.symm)
    have hdrop_eq : infDrop w k = infPrepend s (fun _ ↦ a_max) :=
      infDrop_infPrepend_of_le v (fun _ ↦ a_max) hk_lt.le
    refine InfiniteWord.infGenLexLt_iff.mpr ⟨j, ?_, ?_⟩
    · rw [← infDrop_def, hdrop_eq]
      dsimp only [w]
      rw [infPrefix_infPrepend_of_le v _ hjv.le, infPrefix_infPrepend_of_le s _ hjs.le]
      rwa [List.take_append_of_le_length hjs.le] at htake
    · rw [← infDrop_apply w k j, hdrop_eq]
      dsimp only [w]
      rw [infPrepend_apply_lt v _ hjv, infPrepend_apply_lt s _ hjs]
      rwa [List.getElem_append_left hjs] at hpos

/-- If `a_max` is a greatest element of `α`, then every finite standard Lyndon word `v ≠ [a_max]`
extends to the infinite standard Lyndon word `infPrepend v (fun _ ↦ a_max)`. -/
theorem isInfGenLyndon_infPrepend_const_max_of_isGenLyndon_stdLexOrder_of_ne_singleton
    [LinearOrder α] {a_max : α} (hmax : ∀ b : α, b ≤ a_max)
    {v : List α} (hv : List.IsGenLyndon List.stdLexOrder v) (hne : v ≠ [a_max]) :
    InfiniteWord.IsInfGenLyndon List.stdLexOrder (infPrepend v (fun _ ↦ a_max)) :=
  isInfGenLyndon_infPrepend_const_max_of_isGenLyndon_stdLexOrder_of_mem_le hv
    (fun b _ ↦ hmax b) hne

/-- **Standard Lyndon extension**: if `a_max` is a greatest element of `α`, then every finite
standard Lyndon word `v` of length at least `2` extends to the infinite standard Lyndon word
`infPrepend v (fun _ ↦ a_max)`. -/
theorem isInfGenLyndon_infPrepend_const_max_of_isGenLyndon_stdLexOrder
    [LinearOrder α] {a_max : α} (hmax : ∀ b : α, b ≤ a_max)
    {v : List α} (hv : List.IsGenLyndon List.stdLexOrder v) (hlen : 2 ≤ v.length) :
    InfiniteWord.IsInfGenLyndon List.stdLexOrder (infPrepend v (fun _ ↦ a_max)) :=
  isInfGenLyndon_infPrepend_const_max_of_isGenLyndon_stdLexOrder_of_ne_singleton hmax hv
    fun heq ↦ by rw [heq, List.length_singleton] at hlen; omega

private lemma exists_max_mem_list [LinearOrder α] :
    ∀ {l : List α}, l ≠ [] → ∃ m ∈ l, ∀ b ∈ l, b ≤ m
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_singleton_self a, fun b hb ↦ by rw [List.mem_singleton.mp hb]⟩
  | a :: b :: l, _ => by
    obtain ⟨m, hm_mem, hm_max⟩ := exists_max_mem_list (List.cons_ne_nil b l)
    rcases le_total a m with ham | hma
    · refine ⟨m, List.mem_cons_of_mem a hm_mem, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ham
      · exact hm_max x hx'
    · refine ⟨a, List.mem_cons_self, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_rfl
      · exact (hm_max x hx').trans hma

/-- Over any linearly ordered alphabet `α`, every finite standard Lyndon word `v` of length at
least `2` extends to an infinite standard Lyndon word `w` (`InfPrefixCompat v w`). -/
theorem exists_isInfGenLyndon_extension_stdLexOrder
    [LinearOrder α] {v : List α} (hv : List.IsGenLyndon List.stdLexOrder v)
    (hlen : 2 ≤ v.length) :
    ∃ w : ℕ → α, InfiniteWord.IsInfGenLyndon List.stdLexOrder w ∧ InfPrefixCompat v w := by
  obtain ⟨a_max, _, hmax⟩ := exists_max_mem_list hv.ne_nil
  have hne : v ≠ [a_max] := fun heq ↦ by rw [heq, List.length_singleton] at hlen; omega
  exact ⟨infPrepend v (fun _ ↦ a_max),
    isInfGenLyndon_infPrepend_const_max_of_isGenLyndon_stdLexOrder_of_mem_le hv hmax hne,
    infPrefixCompat_infPrepend_self v _⟩

end StandardLyndonExtension

/-! ### 4. Concrete Galois Word `01000010`: Constant Non-Extensions and `01^ω` Extension -/

section GaloisEightWitness

/-- The length-`8` binary Galois word $01000010$. -/
def galoisEight : List (Fin 2) := [0, 1, 0, 0, 0, 0, 1, 0]

theorem galoisEight_def : galoisEight = ([0, 1, 0, 0, 0, 0, 1, 0] : List (Fin 2)) := by rfl

/-- `galoisEight` ($01000010$) is a finite Galois (alternating generalized Lyndon) word. -/
theorem isGenLyndon_altLexOrder_galoisEight :
    List.IsGenLyndon List.altLexOrder galoisEight := by
  rw [galoisEight_def]
  decide

/-- Appending $0^\omega$ to `galoisEight` ($01000010$) does not yield an infinite Galois word
(witnessed by the suffix shift at `k = 5`, differing at even index `6`). -/
theorem not_isInfGenLyndon_galoisEight_append_zeros :
    ¬ InfiniteWord.IsInfGenLyndon List.altLexOrder
      (infPrepend galoisEight (fun _ ↦ (0 : Fin 2))) := by
  intro hw
  set w : ℕ → Fin 2 := infPrepend galoisEight (fun _ ↦ (0 : Fin 2))
  have hlt_5 : InfiniteWord.InfGenLexLt List.altLexOrder (infDrop w 5) w := by
    refine infGenLexLt_of_genLexLt_infPrefix (n := 7) ?_
    have hp1 : List.infPrefix (infDrop w 5) 7 = [0, 1, 0, 0, 0, 0, 0] := by decide
    have hp2 : List.infPrefix w 7 = [0, 1, 0, 0, 0, 0, 1] := by decide
    rw [hp1, hp2]; decide
  exact InfiniteWord.infGenLexLt_asymm (InfiniteWord.isInfGenLyndon_iff.mp hw 5 (by omega)) hlt_5

/-- Appending $1^\omega$ to `galoisEight` ($01000010$) does not yield an infinite Galois word
(witnessed by the suffix shift at `k = 5`, differing at odd index `3`). -/
theorem not_isInfGenLyndon_galoisEight_append_ones :
    ¬ InfiniteWord.IsInfGenLyndon List.altLexOrder
      (infPrepend galoisEight (fun _ ↦ (1 : Fin 2))) := by
  intro hw
  set w : ℕ → Fin 2 := infPrepend galoisEight (fun _ ↦ (1 : Fin 2))
  have hlt_5 : InfiniteWord.InfGenLexLt List.altLexOrder (infDrop w 5) w := by
    refine infGenLexLt_of_genLexLt_infPrefix (n := 4) ?_
    have hp1 : List.infPrefix (infDrop w 5) 4 = [0, 1, 0, 1] := by decide
    have hp2 : List.infPrefix w 4 = [0, 1, 0, 0] := by decide
    rw [hp1, hp2]; decide
  exact InfiniteWord.infGenLexLt_asymm (InfiniteWord.isInfGenLyndon_iff.mp hw 5 (by omega)) hlt_5

/-- No constant-letter infinite tail $c^\omega$ (`c : Fin 2`) extends `galoisEight` to an infinite
Galois word. -/
theorem not_isInfGenLyndon_galoisEight_append_const (c : Fin 2) :
    ¬ InfiniteWord.IsInfGenLyndon List.altLexOrder (infPrepend galoisEight (fun _ ↦ c)) := by
  fin_cases c
  · exact not_isInfGenLyndon_galoisEight_append_zeros
  · exact not_isInfGenLyndon_galoisEight_append_ones

/-- Appending $01^\omega$ to `galoisEight` ($01000010$) yields an infinite Galois word. -/
theorem isInfGenLyndon_galoisEight_append_zero_ones :
    InfiniteWord.IsInfGenLyndon List.altLexOrder
      (infPrepend galoisEight (infCons (0 : Fin 2) (fun _ ↦ (1 : Fin 2)))) := by
  set w : ℕ → Fin 2 := infPrepend galoisEight (infCons (0 : Fin 2) (fun _ ↦ (1 : Fin 2)))
  refine InfiniteWord.isInfGenLyndon_iff.mpr fun k hk_pos ↦ ?_
  rw [← infDrop_def]
  by_cases hk9 : 9 ≤ k
  · refine InfiniteWord.infGenLexLt_iff.mpr ⟨0, rfl, ?_⟩
    have hw0 : w 0 = 0 := rfl
    have hwk : w k = 1 := by
      have hk8 : galoisEight.length ≤ k := by rw [galoisEight_def]; simp; omega
      rw [show w k = infPrepend galoisEight (infCons (0 : Fin 2) (fun _ ↦ 1)) k from rfl,
        infPrepend_apply_ge galoisEight _ hk8]
      have hsub : k - galoisEight.length = (k - 9) + 1 := by rw [galoisEight_def]; simp; omega
      rw [hsub, infCons_succ]
    rw [infDrop_apply, Nat.add_zero, hw0, hwk, List.posLt_altLexOrder_even rfl]
    decide
  · have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine infGenLexLt_of_genLexLt_infPrefix (n := 1) ?_; decide
    · refine infGenLexLt_of_genLexLt_infPrefix (n := 2) ?_; decide
    · refine infGenLexLt_of_genLexLt_infPrefix (n := 2) ?_; decide
    · refine infGenLexLt_of_genLexLt_infPrefix (n := 2) ?_; decide
    · refine infGenLexLt_of_genLexLt_infPrefix (n := 5) ?_; decide
    · refine infGenLexLt_of_genLexLt_infPrefix (n := 1) ?_; decide
    · refine infGenLexLt_of_genLexLt_infPrefix (n := 2) ?_; decide
    · refine infGenLexLt_of_genLexLt_infPrefix (n := 3) ?_; decide

/-- `galoisEight` is a prefix of its $01^\omega$-extension. -/
theorem infPrefixCompat_galoisEight_append_zero_ones :
    InfPrefixCompat galoisEight
      (infPrepend galoisEight (infCons (0 : Fin 2) (fun _ ↦ (1 : Fin 2)))) :=
  infPrefixCompat_infPrepend_self galoisEight _

/-- `galoisEight` ($01000010$) extends to an infinite Galois word, even though no constant-letter
suffix $c^\omega$ works. -/
theorem exists_isInfGenLyndon_extension_altLexOrder_galoisEight :
    ∃ w : ℕ → Fin 2, InfiniteWord.IsInfGenLyndon List.altLexOrder w ∧
      InfPrefixCompat galoisEight w :=
  ⟨infPrepend galoisEight (infCons (0 : Fin 2) (fun _ ↦ (1 : Fin 2))),
    isInfGenLyndon_galoisEight_append_zero_ones,
    infPrefixCompat_galoisEight_append_zero_ones⟩

end GaloisEightWitness

end Papers.arxiv_1905_04746
