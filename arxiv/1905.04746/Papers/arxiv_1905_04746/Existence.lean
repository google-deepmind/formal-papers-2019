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
public import Mathlib.Data.Set.Finite.Basic

/-!
# Existence of Infinite Generalized Lyndon Factorizations

This module proves the existence theory for nonincreasing generalized Lyndon factorizations of
right-infinite words having no infinite generalized Lyndon suffix over an arbitrary alphabet `α`
(under standard Lean axioms): the characterization of infinite generalized Lyndon words among
primitive words via infinitely many generalized Lyndon prefixes (Lemma 5), the repaired periodic
prefix-finiteness lemma for primitive non-generalized Lyndon words and non-powers of generalized
Lyndon words together with the counterexample `[0, 1, 0, 1]` under the alternating order and
explicit disproof `lemma6_literal_false`, the limit comparison lemma for $\omega$-powers of
unbounded prefixes, the inductive prefix-tree factorization dichotomy, and the existence of an
infinite nonincreasing factorization whenever `¬ InfiniteWord.HasInfGenLyndonSuffix ord w`.

## Main declarations

- `Papers.arxiv_1905_04746.finite_genLyndon_prefixes_of_isPrimitiveInf_of_not_isInfGenLyndon`,
  `Papers.arxiv_1905_04746.isInfGenLyndon_of_isPrimitiveInf_of_infinite_prefixes`,
  `Papers.arxiv_1905_04746.infinite_genLyndon_prefixes_set_iff`:
  a primitive infinite word with infinitely many generalized Lyndon prefixes is infinite
  generalized Lyndon.
- `Papers.arxiv_1905_04746.finite_genLyndon_prefixes_periodicWord_of_isPrimitive`,
  `Papers.arxiv_1905_04746.finite_genLyndon_prefixes_periodicWord_of_not_power_of_isGenLyndon`,
  `Papers.arxiv_1905_04746.exists_isGenLyndon_isPowerOf_of_infinite_prefixes_periodicWord`:
  repaired periodic prefix-finiteness for primitive words that are not generalized Lyndon and
  for finite words that are not powers of a generalized Lyndon word.
- `Papers.arxiv_1905_04746.lemma6_counterexample_not_isGenLyndon`,
  `Papers.arxiv_1905_04746.lemma6_counterexample_isGenLyndon_prefix`,
  `Papers.arxiv_1905_04746.lemma6_counterexample_infinite_prefixes`,
  `Papers.arxiv_1905_04746.lemma6_literal_false`:
  genuine counterexample and explicit disproof showing that `[0, 1, 0, 1]` under
  `List.altLexOrder` is not generalized Lyndon while `([0, 1, 0, 1])^ω` has infinitely many
  generalized Lyndon prefixes `(01)^k 0`.
- `Papers.arxiv_1905_04746.infGenLexLe_of_unbounded_periodicWord_infPrefix_le`:
  limit comparison lemma lifting unbounded prefix $\omega$-power upper bounds `p^ω ≤ y` to
  `w ≤ y`.
- `Papers.arxiv_1905_04746.InfOccursPrefix`,
  `Papers.arxiv_1905_04746.exists_infinite_fact_or_prefix_tail_dichotomy`, and
  `exists_infinite_isNonincreasingGenLyndonFact_of_not_hasInfGenLyndonSuffix`
  (in `Papers.arxiv_1905_04746`):
  prefix-tree factorization dichotomy and existence of an infinite nonincreasing generalized Lyndon
  factorization for every word without an infinite generalized Lyndon suffix.

## Source correspondence

Corresponds to `main.tex` Section 4:
- `main.tex:192–197`: `isInfGenLyndon_of_isPrimitiveInf_of_infinite_prefixes` and
  `finite_genLyndon_prefixes_of_isPrimitiveInf_of_not_isInfGenLyndon`.
- `main.tex:199–204`: `finite_genLyndon_prefixes_periodicWord_of_isPrimitive`,
  `finite_genLyndon_prefixes_periodicWord_of_not_power_of_isGenLyndon`, the counterexample
  `lemma6_counterexample_*`, and `lemma6_literal_false`.
- `main.tex:207–218`: `infGenLexLe_of_unbounded_periodicWord_infPrefix_le`,
  `exists_infinite_fact_or_prefix_tail_dichotomy`, and
  `exists_infinite_isNonincreasingGenLyndonFact_of_not_hasInfGenLyndonSuffix` (supporting the
  `¬ InfiniteWord.HasInfGenLyndonSuffix` case of Theorem  and Section ).

## Formalization notes

- **Lemma 6 (, `main.tex:199–200`, `arXiv:1905.04746v2`)**: The literal statement
  asserts that $\ell^\omega$ has finitely many generalized Lyndon prefixes whenever $\ell$ is not
  generalized Lyndon. Under `List.altLexOrder` on `Fin 2`, `ℓ = [0, 1, 0, 1]` is not generalized
  Lyndon (as a square) while its $\omega$-power `(01)^ω` has infinitely many generalized Lyndon
  prefixes `(01)^k 0` (`lemma6_counterexample_not_isGenLyndon`,
  `lemma6_counterexample_infinite_prefixes`, `lemma6_literal_false`). In the proof (`main.tex:203`),
  writing `ℓ = u ++ v` with `v ++ u < u ++ v` requires `u ++ v ≠ v ++ u`, which holds when `ℓ` is
  primitive (`finite_genLyndon_prefixes_periodicWord_of_isPrimitive`) and yields the sharp general
  boundary that `ℓ` is not a power of any generalized Lyndon word
  (`finite_genLyndon_prefixes_periodicWord_of_not_power_of_isGenLyndon`).
-/

public section

namespace Papers.arxiv_1905_04746

/-! ### 1. Generalized Lyndon Prefixes of Primitive Infinite Words (Lemma 5) -/

section PrimitivePrefixes

variable {α : Type*}

private lemma infPrefix_eq_at_of_lt {w₁ w₂ : ℕ → α} {i j : ℕ}
    (hpref : List.infPrefix w₁ i = List.infPrefix w₂ i) (hj : j < i) :
    w₁ j = w₂ j := by
  have hg := congrArg (fun l : List α ↦ l[j]?) hpref
  simpa only [List.getElem?_infPrefix, hj, ↓reduceIte, Option.some.injEq] using hg

/-- If a primitive right-infinite word `w` is not infinite generalized Lyndon, then it has only
finitely many finite generalized Lyndon prefixes. -/
theorem finite_genLyndon_prefixes_of_isPrimitiveInf_of_not_isInfGenLyndon
    {ord : ℕ → LinearOrder α} {w : ℕ → α} (hprim : IsPrimitiveInf w)
    (hnot : ¬ InfiniteWord.IsInfGenLyndon ord w) :
    {n : ℕ | List.IsGenLyndon ord (List.infPrefix w n)}.Finite := by
  rw [InfiniteWord.isInfGenLyndon_iff] at hnot
  push Not at hnot
  obtain ⟨m, hm_pos, hm_not⟩ := hnot
  have hle : InfiniteWord.InfGenLexLe ord (infDrop w m) w :=
    InfiniteWord.not_infGenLexLt_iff.mp hm_not
  have hne : infDrop w m ≠ w := isPrimitiveInf_iff_forall_infDrop_ne.mp hprim m hm_pos
  have hlt : InfiniteWord.InfGenLexLt ord (infDrop w m) w :=
    infGenLexLt_of_infGenLexLe_of_ne hle hne
  obtain ⟨i, hpref, hpos⟩ := InfiniteWord.infGenLexLt_iff.mp hlt
  refine (Set.finite_lt_nat (m + i + 1)).subset fun n hn ↦ ?_
  by_contra hge
  have hn_ge : m + i + 1 ≤ n := Nat.not_lt.mp hge
  set p := List.infPrefix w n
  have hp_len : p.length = n := List.length_infPrefix w n
  have hp_lyn : List.IsGenLyndon ord p := hn
  have hm_lt : m < p.length := by omega
  have hp_rot : List.GenLexLt ord p (p.rotate m) := hp_lyn.lt_rotate hm_pos hm_lt
  have hrot_lt : List.GenLexLt ord (p.rotate m) p := by
    refine (List.genLexLt_iff_exists_index_of_length_eq (by rw [List.length_rotate])).mpr ?_
    have hi_p : i < p.length := by omega
    have hi_rot : i < (p.rotate m).length := by rw [List.length_rotate]; exact hi_p
    refine ⟨i, hi_rot, hi_p, ?_, ?_⟩
    · refine List.ext_getElem (by simp [hi_p.le]) fun j hj₁ hj₂ ↦ ?_
      have hj_i : j < i := by
        simpa only [List.length_take, Nat.min_eq_left hi_rot.le] using hj₁
      have hjm_lt : j + m < p.length := by omega
      rw [List.getElem_take, List.getElem_take, List.getElem_rotate]
      simp only [Nat.mod_eq_of_lt hjm_lt]
      rw [List.getElem_infPrefix, List.getElem_infPrefix, Nat.add_comm j m]
      exact infPrefix_eq_at_of_lt hpref hj_i
    · have him_lt : i + m < p.length := by omega
      rw [List.getElem_rotate]
      simp only [Nat.mod_eq_of_lt him_lt]
      rw [List.getElem_infPrefix, List.getElem_infPrefix, Nat.add_comm i m]
      simpa only [infDrop_apply] using hpos
  exact List.genLexLt_asymm hp_rot hrot_lt

/-- **Lemma 5**: if a primitive right-infinite word `w` has infinitely many finite
generalized Lyndon prefixes, then `w` is infinite generalized Lyndon. -/
theorem isInfGenLyndon_of_isPrimitiveInf_of_infinite_prefixes
    {ord : ℕ → LinearOrder α} {w : ℕ → α} (hprim : IsPrimitiveInf w)
    (hinf : {n : ℕ | List.IsGenLyndon ord (List.infPrefix w n)}.Infinite) :
    InfiniteWord.IsInfGenLyndon ord w := by
  by_contra hnot
  exact hinf (finite_genLyndon_prefixes_of_isPrimitiveInf_of_not_isInfGenLyndon hprim hnot)

/-- The set of generalized Lyndon prefixes `u` of `w` is infinite if and only if the set of
indices `n` for which `List.infPrefix w n` is generalized Lyndon is infinite. -/
theorem infinite_genLyndon_prefixes_set_iff (ord : ℕ → LinearOrder α) (w : ℕ → α) :
    {u : List α | (∃ n : ℕ, u = List.infPrefix w n) ∧ List.IsGenLyndon ord u}.Infinite ↔
      {n : ℕ | List.IsGenLyndon ord (List.infPrefix w n)}.Infinite := by
  have hinj : Function.Injective (List.infPrefix w) := fun a b hab ↦ by
    have := congrArg List.length hab
    simpa only [List.length_infPrefix] using this
  have hset :
      {u : List α | (∃ n : ℕ, u = List.infPrefix w n) ∧ List.IsGenLyndon ord u} =
        List.infPrefix w '' {n : ℕ | List.IsGenLyndon ord (List.infPrefix w n)} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨⟨n, hne⟩, hu⟩ ↦ ⟨n, hne ▸ hu, hne.symm⟩,
      fun ⟨n, hn, hne⟩ ↦ ⟨⟨n, hne.symm⟩, hne ▸ hn⟩⟩
  rw [hset]
  exact Set.infinite_image_iff hinj.injOn

end PrimitivePrefixes

/-! ### 2. Generalized Lyndon Prefixes of Periodic Words (Repaired Lemma 6 and Counterexample) -/

section PeriodicPrefixes

variable {α : Type*}

/-- **Lemma 6 (, primitive case)**: if `l` is a primitive finite word that is not
generalized Lyndon under `ord`, then `List.periodicWord l hprim.ne_nil` has finitely many
generalized Lyndon prefixes. -/
theorem finite_genLyndon_prefixes_periodicWord_of_isPrimitive
    {ord : ℕ → LinearOrder α} {l : List α} (hprim : List.IsPrimitive l)
    (hnot : ¬ List.IsGenLyndon ord l) :
    {n : ℕ |
      List.IsGenLyndon ord (List.infPrefix (List.periodicWord l hprim.ne_nil) n)}.Finite := by
  rw [List.isGenLyndon_iff] at hnot
  push Not at hnot
  obtain ⟨u, v, hu, hv, hsplit, hnot_lt⟩ := hnot hprim.ne_nil
  have hle : List.GenLexLe ord (v ++ u) (u ++ v) := List.not_genLexLt_iff.mp hnot_lt
  have hne_comm : v ++ u ≠ u ++ v := by
    intro hcomm
    obtain ⟨z, hu_pow, hv_pow⟩ := commute_iff_exists_common_power.mp hcomm.symm
    obtain ⟨a, ha⟩ := isPowerOf_iff.mp hu_pow
    obtain ⟨b, hb⟩ := isPowerOf_iff.mp hv_pow
    have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun h0 ↦ hu (by simp [ha, h0])
    have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero fun h0 ↦ hv (by simp [hb, h0])
    have hl_pow : l = z.wordPow (a + b) := by rw [hsplit, ha, hb, List.wordPow_add]
    exact not_isProperPower_of_isPrimitive hprim (isProperPower_iff.mpr ⟨z, a +
      b, by omega, hl_pow⟩)
  have hlt_vu : List.GenLexLt ord (v ++ u) (u ++ v) := genLexLt_of_genLexLe_of_ne hle hne_comm
  refine (Set.finite_lt_nat (l.length + u.length)).subset fun n hn ↦ ?_
  by_contra hge
  have hn_ge : l.length + u.length ≤ n := Nat.not_lt.mp hge
  set p := List.infPrefix (List.periodicWord l hprim.ne_nil) n
  have hp_lyn : List.IsGenLyndon ord p := hn
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
  have hl_len : l.length = u.length + v.length := by rw [hsplit, List.length_append]
  have hu_lt_p : u.length < p.length := by
    rw [List.length_infPrefix]
    have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv
    omega
  have hp_rot : List.GenLexLt ord p (p.rotate u.length) := hp_lyn.lt_rotate hu_pos hu_lt_p
  have hl_le_n : l.length ≤ n := by omega
  have hpref_l : l <+: p := by
    rw [← infPrefix_periodicWord_length hprim.ne_nil]
    exact List.infPrefix_prefix_of_le hl_le_n
  rcases hpref_l with ⟨s, hs⟩
  have hpref_lu : l ++ u <+: p := by
    have hlu_eq :
        List.infPrefix (List.periodicWord l hprim.ne_nil) (l.length + u.length) = l ++ u := by
      rw [infPrefix_periodicWord_length_add hprim.ne_nil u.length,
        infPrefix_periodicWord_of_le l hprim.ne_nil (by omega), hsplit, List.take_left]
    rw [← hlu_eq]
    exact List.infPrefix_prefix_of_le hn_ge
  rcases hpref_lu with ⟨t, ht⟩
  have hp_eq1 : p = (u ++ v) ++ s := by rw [← hsplit]; exact hs.symm
  have hp_eq2 : p = u ++ ((v ++ u) ++ t) := by
    rw [← ht, hsplit]; simp only [List.append_assoc]
  have hrot_eq : p.rotate u.length = (v ++ u) ++ (t ++ u) := by
    calc
      p.rotate u.length = (u ++ ((v ++ u) ++ t)).rotate u.length := by rw [hp_eq2]
      _ = ((v ++ u) ++ t) ++ u := List.rotate_append_length_eq u ((v ++ u) ++ t)
      _ = (v ++ u) ++ (t ++ u) := List.append_assoc _ _ _
  have hlen_uv : (v ++ u).length = (u ++ v).length := by simp [Nat.add_comm]
  have hrot_lt : List.GenLexLt ord (p.rotate u.length) p := by
    rw [hrot_eq, hp_eq1]
    exact genLexLt_append_right_of_length_eq hlen_uv hlt_vu (t ++ u) s
  exact List.genLexLt_asymm hp_rot hrot_lt

/-- **Lemma 6 (, general repaired boundary)**: if a nonempty finite word `l` is not a
power of any finite generalized Lyndon word under `ord`, then `List.periodicWord l hl` has finitely
many generalized Lyndon prefixes. -/
theorem finite_genLyndon_prefixes_periodicWord_of_not_power_of_isGenLyndon
    {ord : ℕ → LinearOrder α} {l : List α} (hl : l ≠ [])
    (hnot : ¬ ∃ r : List α, List.IsGenLyndon ord r ∧ IsPowerOf l r) :
    {n : ℕ | List.IsGenLyndon ord (List.infPrefix (List.periodicWord l hl) n)}.Finite := by
  obtain ⟨r, hr_prim, k, hk1, hl_eq⟩ := exists_primitive_root hl
  have hr_not : ¬ List.IsGenLyndon ord r :=
    fun hr_lyn ↦ hnot ⟨r, hr_lyn, isPowerOf_iff.mpr ⟨k, hl_eq⟩⟩
  have hper : List.periodicWord l hl = List.periodicWord r hr_prim.ne_nil := by
    have hpow := periodicWord_wordPow hr_prim.ne_nil hk1
    rwa [periodicWord_congr hl_eq hl (wordPow_ne_nil hr_prim.ne_nil hk1)]
  simpa only [hper] using finite_genLyndon_prefixes_periodicWord_of_isPrimitive hr_prim hr_not

/-- Contrapositive form of the repaired Lemma 6: if `List.periodicWord l hl` has
infinitely many generalized Lyndon prefixes under `ord`, then `l` is a power of a finite
generalized Lyndon word `r`. -/
theorem exists_isGenLyndon_isPowerOf_of_infinite_prefixes_periodicWord
    {ord : ℕ → LinearOrder α} {l : List α} (hl : l ≠ [])
    (hinf : {n : ℕ | List.IsGenLyndon ord (List.infPrefix (List.periodicWord l hl) n)}.Infinite) :
    ∃ r : List α, List.IsGenLyndon ord r ∧ IsPowerOf l r := by
  by_contra hnot
  exact hinf (finite_genLyndon_prefixes_periodicWord_of_not_power_of_isGenLyndon hl hnot)

private lemma periodicWord_zero_one_zero_one (n : ℕ) :
    List.periodicWord ([0, 1, 0, 1] : List (Fin 2)) (by decide) n =
      if n % 2 = 0 then (0 : Fin 2) else 1 := by
  rw [List.periodicWord_def]
  have hlen : ([0, 1, 0, 1] : List (Fin 2)).length = 4 := rfl
  have hmod2 : n % 2 = (n % 4) % 2 := (Nat.mod_mod_of_dvd n (by decide : 2 ∣ 4)).symm
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;> simp [hlen, h, hmod2]

/-- Under the alternating order `List.altLexOrder` on `Fin 2`, `[0, 1, 0, 1]` is not generalized
Lyndon (witnessing the first clause of the counterexample to the un-repaired Lemma 6 ).
-/
theorem lemma6_counterexample_not_isGenLyndon :
    ¬ List.IsGenLyndon List.altLexOrder ([0, 1, 0, 1] : List (Fin 2)) := by
  decide

/-- Under `List.altLexOrder` on `Fin 2`, every odd-length prefix `(01)^k 0` (length `2 * k + 1`)
of `([0, 1, 0, 1])^ω` is generalized Lyndon. -/
theorem lemma6_counterexample_isGenLyndon_prefix (k : ℕ) :
    List.IsGenLyndon List.altLexOrder
      (List.infPrefix (List.periodicWord ([0, 1, 0, 1] : List (Fin 2)) (by decide))
        (2 * k + 1)) := by
  set w := List.periodicWord ([0, 1, 0, 1] : List (Fin 2)) (by decide)
  set p := List.infPrefix w (2 * k + 1)
  have hp_len : p.length = 2 * k + 1 := List.length_infPrefix w (2 * k + 1)
  have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine List.isGenLyndon_iff_lt_rotate.mpr ⟨hp_ne, fun d hd0 hd ↦ ?_⟩
  rw [hp_len] at hd
  refine (List.genLexLt_iff_exists_index_of_length_eq (by rw [List.length_rotate])).mpr ?_
  by_cases hodd : d % 2 = 1
  · have h0_p : 0 < p.length := by omega
    have h0_rot : 0 < (p.rotate d).length := by rw [List.length_rotate]; exact h0_p
    refine ⟨0, h0_p, h0_rot, rfl, ?_⟩
    have hmod0 : (0 + d) % p.length = d := by rw [hp_len, Nat.zero_add]; exact Nat.mod_eq_of_lt hd
    rw [List.getElem_rotate]
    simp only [hmod0]
    rw [List.getElem_infPrefix, List.getElem_infPrefix]
    dsimp only [w]
    rw [periodicWord_zero_one_zero_one 0, periodicWord_zero_one_zero_one d]
    simp only [Nat.zero_mod, ↓reduceIte, hodd, one_ne_zero, List.posLt_altLexOrder_even]
    decide
  · have heven : d % 2 = 0 := by omega
    set m := 2 * k + 1 - d
    have hm_odd : m % 2 = 1 := by omega
    have hm_lt : m < p.length := by omega
    have hm_rot : m < (p.rotate d).length := by rw [List.length_rotate]; exact hm_lt
    refine ⟨m, hm_lt, hm_rot, ?_, ?_⟩
    · refine List.ext_getElem (by simp [hm_lt.le]) fun j hj₁ hj₂ ↦ ?_
      have hj_m : j < m := by simpa only [List.length_take, Nat.min_eq_left hm_lt.le] using hj₁
      have hjd_lt : j + d < 2 * k + 1 := by omega
      have hmodj : (j + d) % p.length = j + d := by rw [hp_len]; exact Nat.mod_eq_of_lt hjd_lt
      rw [List.getElem_take, List.getElem_take, List.getElem_rotate]
      simp only [hmodj]
      rw [List.getElem_infPrefix, List.getElem_infPrefix]
      dsimp only [w]
      rw [periodicWord_zero_one_zero_one j, periodicWord_zero_one_zero_one (j + d)]
      have hmod_eq : (j + d) % 2 = j % 2 := by omega
      rw [hmod_eq]
    · have hmd_eq : m + d = 2 * k + 1 := by omega
      have hmodm : (m + d) % p.length = 0 := by rw [hp_len, hmd_eq, Nat.mod_self]
      rw [List.getElem_rotate]
      simp only [hmodm]
      rw [List.getElem_infPrefix, List.getElem_infPrefix]
      dsimp only [w]
      rw [periodicWord_zero_one_zero_one m, periodicWord_zero_one_zero_one 0]
      simp only [hm_odd, one_ne_zero, ↓reduceIte, Nat.zero_mod, List.posLt_altLexOrder_odd hm_odd]
      decide

/-- Counterexample to the un-repaired Lemma 6: `([0, 1, 0, 1])^ω` under
`List.altLexOrder` has infinitely many generalized Lyndon prefixes even though `[0, 1, 0, 1]` is not
generalized Lyndon. -/
theorem lemma6_counterexample_infinite_prefixes :
    {n : ℕ | List.IsGenLyndon List.altLexOrder
      (List.infPrefix (List.periodicWord ([0, 1, 0, 1] : List (Fin 2)) (by decide)) n)}.Infinite :=
  Set.infinite_of_injective_forall_mem (fun _ _ h ↦ by omega)
    lemma6_counterexample_isGenLyndon_prefix

/-- Explicit disproof of the literal statement of Lemma 6 (, `main.tex:199–200`,
`arXiv:1905.04746v2`): dropping the hypothesis that `l` is not a power of a generalized Lyndon
word renders the statement false, as witnessed by `l = [0, 1, 0, 1]` under `List.altLexOrder` on
`Fin 2`. -/
theorem lemma6_literal_false :
    ¬ ∀ (α : Type) (ord : ℕ → LinearOrder α) (l : List α) (hl : l ≠ []),
      ¬ List.IsGenLyndon ord l →
        {n : ℕ | List.IsGenLyndon ord (List.infPrefix (List.periodicWord l hl) n)}.Finite := by
  intro h
  exact lemma6_counterexample_infinite_prefixes
    (h (Fin 2) List.altLexOrder [0, 1, 0, 1] (by decide) lemma6_counterexample_not_isGenLyndon)

end PeriodicPrefixes

/-! ### 3. Limit Comparison Lemma for Unbounded Prefix Powers -/

section LimitComparison

variable {α : Type*}

/-- If `w` has arbitrarily long nonempty prefixes `u = List.infPrefix w L` satisfying
`(List.periodicWord u hL) ≤ y`, then `w ≤ y` (`InfiniteWord.InfGenLexLe ord w y`). -/
theorem infGenLexLe_of_unbounded_periodicWord_infPrefix_le
    {ord : ℕ → LinearOrder α} {w y : ℕ → α}
    (h : ∀ N : ℕ, ∃ L ≥ N, ∃ hL : List.infPrefix w L ≠ [],
      InfiniteWord.InfGenLexLe ord (List.periodicWord (List.infPrefix w L) hL) y) :
    InfiniteWord.InfGenLexLe ord w y := by
  by_contra hnot
  have hlt : InfiniteWord.InfGenLexLt ord y w := InfiniteWord.not_infGenLexLe_iff.mp hnot
  obtain ⟨k, hpref, hpos⟩ := InfiniteWord.infGenLexLt_iff.mp hlt
  obtain ⟨L, hL_ge, hL_ne, hle⟩ := h (k + 1)
  have hpref_pow :
      List.infPrefix (List.periodicWord (List.infPrefix w L) hL_ne) k = List.infPrefix w k := by
    rw [infPrefix_periodicWord_of_le (List.infPrefix w L) hL_ne
      (by rw [List.length_infPrefix]; omega), List.infPrefix_take, Nat.min_eq_left (by omega)]
  have hk_pow : List.periodicWord (List.infPrefix w L) hL_ne k = w k := by
    rw [List.periodicWord_of_lt (List.infPrefix w L) hL_ne (by rw [List.length_infPrefix]; omega),
      List.getElem_infPrefix]
  have hlt_pow : InfiniteWord.InfGenLexLt ord y (List.periodicWord (List.infPrefix w L) hL_ne) :=
    InfiniteWord.infGenLexLt_iff.mpr ⟨k, hpref.trans hpref_pow.symm, by rwa [hk_pow]⟩
  exact InfiniteWord.not_infGenLexLt_iff.mpr hle hlt_pow

end LimitComparison

/-! ### 4. Inductive Prefix-Tree Dichotomy and Existence of Infinite Factorizations -/

section PrefixTreeExistence

variable {α : Type*}

/-- A finite list of factors `ls : List (List α)` occurs as a prefix of the finite canonical
factorization `finGenLyndonFact ord (List.infPrefix w n)` for infinitely many prefix lengths
`n : ℕ`. -/
def InfOccursPrefix (ord : ℕ → LinearOrder α) (w : ℕ → α) (ls : List (List α)) : Prop :=
  {n : ℕ | ls <+: finGenLyndonFact ord (List.infPrefix w n)}.Infinite

theorem infOccursPrefix_def (ord : ℕ → LinearOrder α) (w : ℕ → α) (ls : List (List α)) :
    InfOccursPrefix ord w ls =
      {n : ℕ | ls <+: finGenLyndonFact ord (List.infPrefix w n)}.Infinite := by rfl

@[simp, grind =]
theorem infOccursPrefix_iff {ord : ℕ → LinearOrder α} {w : ℕ → α} {ls : List (List α)} :
    InfOccursPrefix ord w ls ↔
      {n : ℕ | ls <+: finGenLyndonFact ord (List.infPrefix w n)}.Infinite := by rfl

/-- The empty factor prefix occurs infinitely often for every infinite word `w`. -/
theorem infOccursPrefix_nil (ord : ℕ → LinearOrder α) (w : ℕ → α) :
    InfOccursPrefix ord w [] := by
  simp only [infOccursPrefix_iff, List.nil_prefix, Set.ofPred_true]
  exact Set.infinite_univ

/-- Any factor list `ls` occurring infinitely often as a prefix of prefix factorizations of `w`
is a finite nonincreasing generalized Lyndon factorization of `ls.flatten`. -/
theorem InfOccursPrefix.isFinGenLyndonFact {ord : ℕ → LinearOrder α} {w : ℕ → α}
    {ls : List (List α)} (h : InfOccursPrefix ord w ls) :
    List.IsFinGenLyndonFact ord ls.flatten ls := by
  obtain ⟨n, hn⟩ := h.nonempty
  rcases hn with ⟨tail, htail⟩
  have hspec := finGenLyndonFact_spec ord (List.infPrefix w n)
  rw [← htail] at hspec
  exact (isFinGenLyndonFact_append_iff.mp hspec).2.1

/-- If `InfOccursPrefix ord w ls` holds, then `ls.flatten` agrees with the corresponding prefix of
`w`. -/
theorem InfOccursPrefix.infPrefix_flatten {ord : ℕ → LinearOrder α} {w : ℕ → α}
    {ls : List (List α)} (h : InfOccursPrefix ord w ls) :
    List.infPrefix w ls.flatten.length = ls.flatten := by
  obtain ⟨n, hn⟩ := h.nonempty
  rcases hn with ⟨tail, htail⟩
  have hflat : (ls ++ tail).flatten = List.infPrefix w n := by
    rw [htail, flatten_finGenLyndonFact]
  rw [List.flatten_append] at hflat
  have hlen : ls.flatten.length ≤ n := by
    have := congrArg List.length hflat
    simp only [List.length_append, List.length_infPrefix] at this
    omega
  have htake := congrArg (List.take ls.flatten.length) hflat
  rwa [List.take_left, List.infPrefix_take, Nat.min_eq_left hlen, eq_comm] at htake

/-- One-step prefix-tree dichotomy: given `InfOccursPrefix ord w ls`, either `ls` extends by some
nonempty factor `l` (`InfOccursPrefix ord w (ls ++ [l])`), or `infDrop w ls.flatten.length` has
infinitely many generalized Lyndon prefixes of unbounded length bounded by `ls.getLast` in
$\omega$-power order. -/
theorem InfOccursPrefix.step_or_unbounded_prefixes {ord : ℕ → LinearOrder α} {w : ℕ → α}
    {ls : List (List α)} (h : InfOccursPrefix ord w ls) :
    (∃ l : List α, l ≠ [] ∧ InfOccursPrefix ord w (ls ++ [l])) ∨
      ({m : ℕ | List.IsGenLyndon ord (List.infPrefix (infDrop w ls.flatten.length) m)}.Infinite ∧
        ∀ N : ℕ, ∃ L ≥ N, ∃ hL : List.infPrefix (infDrop w ls.flatten.length) L ≠ [],
          List.IsGenLyndon ord (List.infPrefix (infDrop w ls.flatten.length) L) ∧
          ∀ (hls : ls ≠ []) (hlast : ls.getLast hls ≠ []),
            InfiniteWord.InfGenLexLe ord
              (List.periodicWord (List.infPrefix (infDrop w ls.flatten.length) L) hL)
              (List.periodicWord (ls.getLast hls) hlast)) := by
  by_cases hext : ∃ l : List α, InfOccursPrefix ord w (ls ++ [l])
  · obtain ⟨l, hl⟩ := hext
    have hl_lyn : List.IsGenLyndon ord l :=
      ((List.isFinGenLyndonFact_def _ _ _).mp hl.isFinGenLyndonFact).2.1
        l (List.mem_append_right ls List.mem_cons_self)
    exact Or.inl ⟨l, hl_lyn.ne_nil, hl⟩
  · push Not at hext
    set w' := infDrop w ls.flatten.length
    have hunbounded :
        ∀ N : ℕ, ∃ L ≥ N, ∃ hL : List.infPrefix w' L ≠ [],
          List.IsGenLyndon ord (List.infPrefix w' L) ∧
          ∀ (hls : ls ≠ []) (hlast : ls.getLast hls ≠ []),
            InfiniteWord.InfGenLexLe ord (List.periodicWord (List.infPrefix w' L) hL)
              (List.periodicWord (ls.getLast hls) hlast) := by
      intro N
      set M := max N 1
      have hfin_bad :
          (⋃ j ∈ {j : ℕ | j < M},
            {n : ℕ | ls ++ [List.infPrefix w' j] <+:
              finGenLyndonFact ord (List.infPrefix w n)}).Finite :=
        (Set.finite_lt_nat M).biUnion fun j _ ↦
          Set.not_infinite.mp (by simpa only [infOccursPrefix_iff] using hext (List.infPrefix w' j))
      have hfin_le : {n : ℕ | n ≤ ls.flatten.length}.Finite :=
        (Set.finite_lt_nat (ls.flatten.length + 1)).subset fun _ hn ↦ Nat.lt_succ_of_le hn
      have hS_inf : {n : ℕ | ls <+: finGenLyndonFact ord (List.infPrefix w n)}.Infinite := h
      have hdiff_ne :
          ({n : ℕ | ls <+: finGenLyndonFact ord (List.infPrefix w n)} \
            ((⋃ j ∈ {j : ℕ | j < M},
              {n : ℕ | ls ++ [List.infPrefix w' j] <+:
                finGenLyndonFact ord (List.infPrefix w n)}) ∪
              {n : ℕ | n ≤ ls.flatten.length})).Nonempty :=
        (hS_inf.sdiff (hfin_bad.union hfin_le)).nonempty
      obtain ⟨n, hn_S, hn_not⟩ := hdiff_ne
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
        not_le] at hn_not
      rcases hn_not with ⟨hn_no_short, hn_gt⟩
      rcases hn_S with ⟨tail, htail⟩
      have hspec := finGenLyndonFact_spec ord (List.infPrefix w n)
      rw [← htail] at hspec
      obtain ⟨hflat, _, htail_fact, hbridge⟩ := isFinGenLyndonFact_append_iff.mp hspec
      have hsplit_n :
          List.infPrefix w n = ls.flatten ++ List.infPrefix w' (n - ls.flatten.length) := by
        have hn_eq : n = ls.flatten.length + (n - ls.flatten.length) := by omega
        rw [hn_eq, List.infPrefix_add, ← hn_eq, h.infPrefix_flatten, infPrefix_infDrop]
      have htail_flat : tail.flatten = List.infPrefix w' (n - ls.flatten.length) :=
        List.append_cancel_left (hflat.trans hsplit_n)
      have htail_ne : tail ≠ [] := by
        intro h0
        rw [h0, List.flatten_nil] at htail_flat
        have := congrArg List.length htail_flat
        rw [List.length_nil, List.length_infPrefix] at this
        omega
      cases tail with
      | nil => exact absurd rfl htail_ne
      | cons l tail' =>
        obtain ⟨hl_flat, hl_lyn, _, _⟩ := isFinGenLyndonFact_cons_iff.mp htail_fact
        have hl_pref_w' : l <+: List.infPrefix w' (n - ls.flatten.length) :=
          ⟨tail'.flatten, hl_flat.trans htail_flat⟩
        have hl_eq_pref : l = List.infPrefix w' l.length := by
          have ht := List.prefix_iff_eq_take.mp hl_pref_w'
          have hlen_le : l.length ≤ n - ls.flatten.length := by
            simpa only [List.length_infPrefix] using hl_pref_w'.length_le
          rwa [List.infPrefix_take, Nat.min_eq_left hlen_le] at ht
        have hM_le : M ≤ l.length := by
          by_contra hlt_M
          have hlt_M' : l.length < M := Nat.lt_of_not_ge hlt_M
          have hpref_short : ls ++ [List.infPrefix w' l.length] <+:
              finGenLyndonFact ord (List.infPrefix w n) := by
            rw [← hl_eq_pref, ← htail]
            exact ⟨tail', by simp [List.append_assoc]⟩
          exact hn_no_short l.length hlt_M' hpref_short
        have hL_ge : N ≤ l.length := (le_max_left N 1).trans hM_le
        have hL_ne : List.infPrefix w' l.length ≠ [] := hl_eq_pref ▸ hl_lyn.ne_nil
        refine ⟨l.length, hL_ge, hL_ne, hl_eq_pref ▸ hl_lyn, fun hls hlast ↦ ?_⟩
        have hbr := hbridge hls (List.cons_ne_nil l tail') hlast hl_lyn.ne_nil
        simpa only [List.getElem_cons_zero,
          periodicWord_congr hl_eq_pref hl_lyn.ne_nil hL_ne] using hbr
    refine Or.inr ⟨Set.infinite_of_forall_exists_gt fun N ↦ ?_, hunbounded⟩
    obtain ⟨L, hL_ge, _, hL_lyn, _⟩ := hunbounded (N + 1)
    exact ⟨L, hL_lyn, by omega⟩

private noncomputable def prefixFactChain (ord : ℕ → LinearOrder α) (w : ℕ → α) :
    ℕ → List (List α)
  | 0 => []
  | k + 1 => by
    classical
    let ls := prefixFactChain ord w k
    exact if h : ∃ l : List α, InfOccursPrefix ord w (ls ++ [l]) then
      ls ++ [Classical.choose h]
    else ls

private lemma prefixFactChain_infOccursPrefix (ord : ℕ → LinearOrder α) (w : ℕ → α) :
    ∀ k : ℕ, InfOccursPrefix ord w (prefixFactChain ord w k)
  | 0 => infOccursPrefix_nil ord w
  | k + 1 => by
    classical
    change InfOccursPrefix ord w (dite _ _ _)
    split_ifs with h
    · exact Classical.choose_spec h
    · exact prefixFactChain_infOccursPrefix ord w k

/-- **Prefix-tree factorization dichotomy**: for every `ord` and right-infinite word `w`, either
`w` admits an infinite nonincreasing generalized Lyndon factorization `.infinite factors`, or there
exists a finite nonincreasing prefix `ls` (`List.infPrefix w ls.flatten.length = ls.flatten`) whose
remaining suffix `w' = infDrop w ls.flatten.length` has infinitely many generalized Lyndon prefixes
and satisfies `InfiniteWord.InfGenLexLe ord w' (List.periodicWord (ls.getLast hls) hlast)` whenever
`ls ≠ []`. -/
theorem exists_infinite_fact_or_prefix_tail_dichotomy
    (ord : ℕ → LinearOrder α) (w : ℕ → α) :
    (∃ factors : ℕ → List α, InfiniteWord.IsNonincreasingGenLyndonFact ord w (.infinite factors)) ∨
      ∃ ls : List (List α),
        List.IsFinGenLyndonFact ord ls.flatten ls ∧
        List.infPrefix w ls.flatten.length = ls.flatten ∧
        {m : ℕ | List.IsGenLyndon ord (List.infPrefix (infDrop w ls.flatten.length) m)}.Infinite ∧
        ∀ (hls : ls ≠ []) (hlast : ls.getLast hls ≠ []),
          InfiniteWord.InfGenLexLe ord (infDrop w ls.flatten.length)
            (List.periodicWord (ls.getLast hls) hlast) := by
  by_cases hall : ∀ k : ℕ, ∃ l : List α, InfOccursPrefix ord w (prefixFactChain ord w k ++ [l])
  · left
    let factors : ℕ → List α := fun k ↦ Classical.choose (hall k)
    have hstep : ∀ k : ℕ,
        prefixFactChain ord w (k + 1) = prefixFactChain ord w k ++ [factors k] := fun k ↦ by
      classical
      change dite _ _ _ = _
      split_ifs with h
      · rfl
      · exact absurd (hall k) h
    have hflat_range : ∀ M : ℕ,
        (prefixFactChain ord w M).flatten = (List.range M).flatMap factors := fun M ↦ by
      induction M with
      | zero => rfl
      | succ M ih =>
        rw [hstep M, List.flatten_append, List.flatten_singleton, ih, List.range_succ,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlyn : ∀ i : ℕ, List.IsGenLyndon ord (factors i) := fun i ↦ by
      have hf := (prefixFactChain_infOccursPrefix ord w (i + 1)).isFinGenLyndonFact
      rw [hstep i] at hf
      exact ((List.isFinGenLyndonFact_def _ _ _).mp hf).2.1
        (factors i) (List.mem_append_right _ List.mem_cons_self)
    have hne : ∀ i : ℕ, factors i ≠ [] := fun i ↦ (hlyn i).ne_nil
    refine ⟨factors, InfiniteWord.isNonincreasingGenLyndonFact_infinite_iff.mpr
      ⟨?_, hlyn, fun i h0 h1 ↦ ?_⟩⟩
    · refine (InfiniteWord.concatStreamsTo_iff_of_ne_nil hne).mpr fun M ↦ ?_
      rw [← hflat_range M]
      exact (prefixFactChain_infOccursPrefix ord w M).infPrefix_flatten
    · have hf2 := (prefixFactChain_infOccursPrefix ord w (i + 2)).isFinGenLyndonFact
      rw [hstep (i + 1), hstep i] at hf2
      have hconcat := (isFinGenLyndonFact_concat_iff.mp hf2).2.2.2
      have hls_ne : prefixFactChain ord w i ++ [factors i] ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hlast_eq : (prefixFactChain ord w i ++ [factors i]).getLast hls_ne = factors i :=
        List.getLast_concat
      have hlast_ne : (prefixFactChain ord w i ++ [factors i]).getLast hls_ne ≠ [] := by
        rw [hlast_eq]; exact h0
      have hbr := hconcat hls_ne hlast_ne h1
      rwa [periodicWord_congr hlast_eq hlast_ne h0] at hbr
  · right
    push Not at hall
    obtain ⟨k, hk⟩ := hall
    set ls := prefixFactChain ord w k
    have hocc : InfOccursPrefix ord w ls := prefixFactChain_infOccursPrefix ord w k
    rcases hocc.step_or_unbounded_prefixes with ⟨l, _, hl⟩ | ⟨hinf_m, hunbounded⟩
    · exact absurd hl (hk l)
    · refine ⟨ls, hocc.isFinGenLyndonFact, hocc.infPrefix_flatten, hinf_m, fun hls hlast ↦ ?_⟩
      exact infGenLexLe_of_unbounded_periodicWord_infPrefix_le fun N ↦ by
        obtain ⟨L, hL_ge, hL_ne, _, hle⟩ := hunbounded N
        exact ⟨L, hL_ge, hL_ne, hle hls hlast⟩

private lemma concatStreamsTo_prefix_then_repeat {α : Type*} {ls : List (List α)} {r : List α}
    (hls_ne : ∀ l ∈ ls, l ≠ []) (hr : r ≠ []) {w : ℕ → α}
    (hw : w = infPrepend ls.flatten (List.periodicWord r hr)) :
    InfiniteWord.ConcatStreamsTo (fun i ↦ if _ : i < ls.length then ls[i] else r) w := by
  let factors : ℕ → List α := fun i ↦ if _ : i < ls.length then ls[i] else r
  have hne : ∀ i : ℕ, factors i ≠ [] := fun i ↦ by
    dsimp only [factors]
    split_ifs with h
    · exact hls_ne ls[i] (List.getElem_mem h)
    · exact hr
  have hflat_le : ∀ M ≤ ls.length, (List.range M).flatMap factors = (ls.take M).flatten := by
    intro M hM
    induction M with
    | zero => simp
    | succ M ih =>
      have hM_lt : M < ls.length := hM
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ih (Nat.le_of_succ_le hM), List.take_succ_eq_append_getElem hM,
        List.flatten_append, List.flatten_singleton]
      simp [factors, hM_lt]
  have hflat_ge : ∀ t : ℕ,
      (List.range (ls.length + t)).flatMap factors = ls.flatten ++ r.wordPow t := by
    intro t
    induction t with
    | zero => simp [hflat_le ls.length le_rfl]
    | succ t ih =>
      rw [← Nat.add_assoc, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, ih, List.wordPow_succ', List.append_assoc]
      have hge : ¬ ls.length + t < ls.length := by omega
      simp [factors, hge]
  refine (InfiniteWord.concatStreamsTo_iff_of_ne_nil hne).mpr fun M ↦ ?_
  by_cases hM : M ≤ ls.length
  · rw [hflat_le M hM, hw]
    have hpref : (ls.take M).flatten <+: ls.flatten := by
      conv_rhs => rw [← List.take_append_drop M ls, List.flatten_append]
      exact List.prefix_append _ _
    rw [infPrefix_infPrepend_of_le _ _ hpref.length_le]
    exact (List.prefix_iff_eq_take.mp hpref).symm
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hM)
    rw [hflat_ge t, hw, List.length_append, infPrefix_infPrepend_add, List.length_wordPow,
      infPrefix_periodicWord_mul hr t]

/-- **Theorem 4 (, no-infinite-generalized-Lyndon-suffix case)**: every right-infinite
word `w` with `¬ InfiniteWord.HasInfGenLyndonSuffix ord w` admits an infinite nonincreasing
generalized Lyndon factorization
`InfiniteWord.IsNonincreasingGenLyndonFact ord w (.infinite factors)`. -/
theorem exists_infinite_isNonincreasingGenLyndonFact_of_not_hasInfGenLyndonSuffix
    (ord : ℕ → LinearOrder α) {w : ℕ → α} (hno : ¬ InfiniteWord.HasInfGenLyndonSuffix ord w) :
    ∃ factors : ℕ → List α,
      InfiniteWord.IsNonincreasingGenLyndonFact ord w (.infinite factors) := by
  rcases exists_infinite_fact_or_prefix_tail_dichotomy ord w with ⟨factors, hfact⟩ |
    ⟨ls, hls_fact, hls_pref, hinf_m, htail_le⟩
  · exact ⟨factors, hfact⟩
  · set w' := infDrop w ls.flatten.length
    have hnot_lyn : ¬ InfiniteWord.IsInfGenLyndon ord w' :=
      fun hw' ↦ hno (InfiniteWord.hasInfGenLyndonSuffix_iff.mpr ⟨ls.flatten.length, hw'⟩)
    have hnot_prim : ¬ IsPrimitiveInf w' := fun hprim ↦
      hnot_lyn (isInfGenLyndon_of_isPrimitiveInf_of_infinite_prefixes hprim hinf_m)
    obtain ⟨u, hu, hw'_eq⟩ := isPeriodicOneSided_iff_exists_periodicWord.mp
      (not_not.mp (isPrimitiveInf_iff.not.mp hnot_prim))
    have hinf_u :
        {m : ℕ | List.IsGenLyndon ord (List.infPrefix (List.periodicWord u hu) m)}.Infinite := by
      simpa only [← hw'_eq] using hinf_m
    obtain ⟨r, hr_lyn, hr_pow⟩ :=
      exists_isGenLyndon_isPowerOf_of_infinite_prefixes_periodicWord hu hinf_u
    obtain ⟨t, rfl⟩ := isPowerOf_iff.mp hr_pow
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun h0 ↦ hu (by simp [h0])
    have hw'_r : w' = List.periodicWord r hr_lyn.ne_nil :=
      hw'_eq.trans (periodicWord_wordPow hr_lyn.ne_nil ht1)
    have hw_prepend : w = infPrepend ls.flatten (List.periodicWord r hr_lyn.ne_nil) := by
      calc
        w = infPrepend (List.infPrefix w ls.flatten.length) w' :=
          eq_infPrepend_infPrefix_infDrop w ls.flatten.length
        _ = infPrepend ls.flatten (List.periodicWord r hr_lyn.ne_nil) := by rw [hls_pref, hw'_r]
    let factors : ℕ → List α := fun i ↦ if _ : i < ls.length then ls[i] else r
    refine ⟨factors, InfiniteWord.isNonincreasingGenLyndonFact_infinite_iff.mpr
      ⟨?_, fun i ↦ ?_, fun i h0 h1 ↦ ?_⟩⟩
    · exact concatStreamsTo_prefix_then_repeat
        (fun l hl ↦ (((List.isFinGenLyndonFact_def _ _ _).mp hls_fact).2.1 l hl).ne_nil)
        hr_lyn.ne_nil hw_prepend
    · dsimp only [factors]
      split_ifs with h
      · exact ((List.isFinGenLyndonFact_def _ _ _).mp hls_fact).2.1 ls[i] (List.getElem_mem h)
      · exact hr_lyn
    · by_cases hi1 : i + 1 < ls.length
      · have hi0 : i < ls.length := by omega
        have hfi : factors i = ls[i] := by dsimp only [factors]; split_ifs; rfl
        have hf1 : factors (i + 1) = ls[i + 1] := by dsimp only [factors]; split_ifs; rfl
        have h0' : ls[i] ≠ [] := hfi ▸ h0
        have h1' : ls[i + 1] ≠ [] := hf1 ▸ h1
        rw [periodicWord_congr hf1 h1 h1', periodicWord_congr hfi h0 h0']
        exact ((List.isFinGenLyndonFact_def _ _ _).mp hls_fact).2.2 i hi1 h0' h1'
      · by_cases hi0 : i < ls.length
        · have hlast_idx : i = ls.length - 1 := by omega
          have hls_ne : ls ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hlast_eq : ls[i] = ls.getLast hls_ne := by
            rw [List.getLast_eq_getElem]
            congr 1
          have hfi : factors i = ls.getLast hls_ne := by
            dsimp only [factors]; split_ifs; exact hlast_eq
          have hf1 : factors (i + 1) = r := by dsimp only [factors]; split_ifs; rfl
          have hlast_ne : ls.getLast hls_ne ≠ [] := hfi ▸ h0
          rw [periodicWord_congr hf1 h1 hr_lyn.ne_nil, periodicWord_congr hfi h0 hlast_ne]
          exact hw'_r ▸ htail_le hls_ne hlast_ne
        · have hfi : factors i = r := by dsimp only [factors]; split_ifs; rfl
          have hf1 : factors (i + 1) = r := by dsimp only [factors]; split_ifs; rfl
          rw [periodicWord_congr hf1 h1 hr_lyn.ne_nil, periodicWord_congr hfi h0 hr_lyn.ne_nil]
          exact InfiniteWord.infGenLexLe_refl ord _

end PrefixTreeExistence

end Papers.arxiv_1905_04746
