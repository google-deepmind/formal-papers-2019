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

public import Papers.arxiv_1905_04746.EventualPeriodicUniqueness
public import Papers.arxiv_1905_04746.FactorOverlap

/-!
# Uniqueness of Generalized Lyndon Factorizations for Infinite Words

Establishes uniqueness of nonincreasing generalized Lyndon factorizations for right-infinite words
over an arbitrary alphabet `α` (under standard Lean axioms) having no infinite generalized Lyndon
suffix (Theorem 6 ), together with the global existence-and-uniqueness theorem and
canonical factorization map `infGenLyndonFact`.

## Main declarations (in `namespace Papers.arxiv_1905_04746`)

- `existsUnique_isNonincreasingGenLyndonFact_of_not_hasInfGenLyndonSuffix`,
  `existsUnique_isNonincreasingGenLyndonFact_of_isAperiodicInf_of_not_hasInfGenLyndonSuffix`:
  uniqueness into finite generalized Lyndon factors when no infinite generalized Lyndon suffix
  exists (generalized and literal Theorem 6 ).
- `existsUnique_isNonincreasingGenLyndonFact`, `infGenLyndonFact`, `infGenLyndonFact_def`,
  `infGenLyndonFact_spec`, `eq_infGenLyndonFact_of_isNonincreasingGenLyndonFact`,
  `isNonincreasingGenLyndonFact_iff_eq_infGenLyndonFact`:
  global existence and uniqueness (Main Theorem) and canonical factorization API.

## Source correspondence (`main.tex` Section 5 )

- `main.tex:288–321` (, Theorem 6, Figure 1 `ly.pdf`):
  `existsUnique_isNonincreasingGenLyndonFact_of_not_hasInfGenLyndonSuffix`,
  `existsUnique_isNonincreasingGenLyndonFact_of_isAperiodicInf_of_not_hasInfGenLyndonSuffix`.
- `main.tex:323–328` (Main Theorem):
  `existsUnique_isNonincreasingGenLyndonFact`, `infGenLyndonFact`, and its specification API.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1905_04746

/-! ### 1. Uniqueness for Aperiodic Right-Infinite Words via Overlap Descent -/

section AperiodicUniqueness
variable {α : Type*}

private lemma isPrefix_append_left {a x y : List α} (h : x <+: y) : a ++ x <+: a ++ y := by
  rcases h with ⟨t, rfl⟩; exact ⟨t, List.append_assoc a x t⟩

private lemma flatten_replicate_eq_wordPow (v : List α) (n : ℕ) :
    (List.replicate n v).flatten = v.wordPow n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, ih, List.wordPow_succ]

private lemma exists_gt_of_strictMono {S : ℕ → ℕ} (hmono : ∀ n, S n < S (n + 1)) (K : ℕ) :
    ∃ m : ℕ, K < S m := by
  have hge : ∀ n : ℕ, n ≤ S n := fun n ↦ by
    induction n with | zero => omega | succ n ih => have := hmono n; omega
  exact ⟨K + 1, lt_of_lt_of_le (Nat.lt_succ_self K) (hge (K + 1))⟩

private noncomputable def findCovering (S : ℕ → ℕ)
    (hmono : ∀ n, S n < S (n + 1)) (K : ℕ) : ℕ := by
  classical exact Nat.find (exists_gt_of_strictMono hmono K) - 1

private lemma findCovering_spec {S : ℕ → ℕ} (h0 : S 0 = 0)
    (hmono : ∀ n, S n < S (n + 1)) (K : ℕ) :
    S (findCovering S hmono K) ≤ K ∧ K < S (findCovering S hmono K + 1) := by
  classical
  set hex := exists_gt_of_strictMono hmono K
  set m := Nat.find hex; have hm_gt : K < S m := Nat.find_spec hex
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hz ↦ by rw [hz, h0] at hm_gt; omega
  have hfc : findCovering S hmono K = m - 1 := rfl
  rw [hfc, Nat.sub_add_cancel hm_pos]
  exact ⟨Nat.not_lt.mp (Nat.find_min hex (by omega)), hm_gt⟩

private lemma slice_eq_cons_concat (u : ℕ → List α) {a b : ℕ} (hab : a + 1 ≤ b) :
    (List.range (b - a + 1)).map (fun r ↦ u (a + r)) =
      u a :: (List.range (b - (a + 1))).map (fun r ↦ u (a + 1 + r)) ++ [u b] := by
  set d := b - (a + 1)
  have hba : b - a + 1 = (d + 1) + 1 := by omega
  have hlast : a + (d + 1) = b := by omega
  rw [hba, List.range_succ, List.map_append, List.map_cons, List.map_nil, hlast]
  congr 1
  rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ ↦ ?_
  dsimp only [Function.comp_apply]
  congr 1
  omega

private lemma factorOverlap_all_eq_primitive_root {ord : ℕ → LinearOrder α}
    {l₀ l_last v u z : List α} {ls : List (List α)} {a b : ℕ}
    (hw : List.IsGenLyndon ord (v ++ ls.flatten ++ u))
    (hfact : List.IsFinGenLyndonFact ord (l₀ :: ls ++ [l_last]).flatten (l₀ :: ls ++ [l_last]))
    (hz : List.IsPrimitive z) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hu_eq : u = z.wordPow a) (hv_eq : v = z.wordPow b)
    (hv_suf : v <:+ l₀) (hu_pref : u <+: l_last) :
    ∀ (i : ℕ) (hi : i < ls.length), ls[i] = z := by
  have hu_ne : u ≠ [] := hu_eq ▸ wordPow_ne_nil hz.ne_nil ha
  have hv_ne : v ≠ [] := hv_eq ▸ wordPow_ne_nil hz.ne_nil hb
  obtain ⟨hl₀, hls, _, h0_ge, _, _⟩ := isFinGenLyndonFact_cons_concat_iff.mp hfact
  obtain ⟨_, hdrop_compat⟩ := factorOverlap_prefixCompat hw hfact hv_ne hu_ne hv_suf hu_pref
  have hz_pref_u : z <+: u := by
    rw [hu_eq, show a = (a - 1) + 1 by omega, List.wordPow_succ]
    exact List.prefix_append z _
  have hz_drop : ∀ k : ℕ, k ≤ ls.length → z <+: (ls.drop k).flatten ++ u := fun k hk ↦ by
    by_cases hlt : k < ls.length
    · have hu_pref_S : u <+: (ls.drop k).flatten ++ u :=
        (hdrop_compat k hlt).1.isPrefix_of_length_le
          (by rw [List.length_append]; exact Nat.le_add_left _ _)
      exact hz_pref_u.trans hu_pref_S
    · have hkeq : k = ls.length := by omega
      subst hkeq
      simpa only [List.drop_length, List.flatten_nil, List.nil_append] using hz_pref_u
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have htake_eq : (ls.take i).flatten = z.wordPow i := by
      have hrep : ls.take i = List.replicate i z := by
        refine List.ext_getElem (by simp [hi.le]) fun j hj₁ _ ↦ ?_
        have hj_lt : j < i := by simpa only [List.length_take, Nat.min_eq_left hi.le] using hj₁
        rw [List.getElem_take, List.getElem_replicate]
        exact ih j hj_lt (lt_trans hj_lt hi)
      rw [hrep, flatten_replicate_eq_wordPow]
    set l := ls[i]
    have hl_lyn : List.IsGenLyndon ord l :=
      ((List.isFinGenLyndonFact_def _ _ _).mp hls).2.1 l (List.getElem_mem hi)
    have hl_ne : l ≠ [] := hl_lyn.ne_nil
    set S := (ls.drop (i + 1)).flatten ++ u
    have hw_split : v ++ ls.flatten ++ u = z.wordPow (b + i) ++ (l ++ S) := by
      conv_lhs => rw [← List.take_append_drop i ls, List.drop_eq_getElem_cons hi,
        List.flatten_append, List.flatten_cons, htake_eq, hv_eq]
      rw [List.wordPow_add]
      simp only [List.append_assoc, l, S]
    have hlt_rot : List.GenLexLt ord (z.wordPow (b + i) ++ (l ++ S))
        ((l ++ S) ++ z.wordPow (b + i)) :=
      (List.isGenLyndon_iff.mp hw).2 (z.wordPow (b + i)) (l ++ S)
        (wordPow_ne_nil hz.ne_nil (by omega))
        (List.append_ne_nil_of_left_ne_nil hl_ne S) hw_split
    have hls_ne : ls ≠ [] := List.ne_nil_of_length_pos (by omega)
    have h0_ne : ls[0]'(List.length_pos_of_ne_nil hls_ne) ≠ [] :=
      (((List.isFinGenLyndonFact_def _ _ _).mp hls).2.1 _
        (List.getElem_mem (List.length_pos_of_ne_nil hls_ne))).ne_nil
    have hl_le_l0 : InfiniteWord.InfGenLexLe ord
        (List.periodicWord l hl_ne) (List.periodicWord l₀ hl₀.ne_nil) :=
      InfiniteWord.infGenLexLe_trans
        (periodicWord_ge_of_isFinGenLyndonFact_le hls (Nat.zero_le i) hi h0_ne hl_ne)
        (h0_ge hls_ne hl₀.ne_nil h0_ne)
    have hl_le_z : InfiniteWord.InfGenLexLe ord
        (List.periodicWord l hl_ne) (List.periodicWord z hz.ne_nil) := by
      have h1 := InfiniteWord.infGenLexLe_trans hl_le_l0
        (periodicWord_le_of_isSuffix_of_isGenLyndon hl₀ hv_ne hv_suf)
      rwa [periodicWord_congr hv_eq hv_ne (wordPow_ne_nil hz.ne_nil hb),
        periodicWord_wordPow hz.ne_nil hb] at h1
    have hpref_le : PrefixLe ord (z.wordPow (b + i) ++ l) l :=
      PrefixLe.of_isPrefix (prefixLe_of_genLexLe (genLexLt_genLexLe hlt_rot))
        (by rw [← List.append_assoc]; exact List.prefix_append _ S)
        ((List.prefix_append l S).trans (List.prefix_append _ _))
    have hl_inf_z : InfPrefixCompat l (List.periodicWord z hz.ne_nil) :=
      infPrefixCompat_periodicWord_of_finPrefixLeInf_of_prefixLe hz.ne_nil (by omega)
        (finPrefixLeInf_of_infPrefixCompat_of_infGenLexLe
          (infPrefixCompat_self_periodicWord l hl_ne) hl_le_z) hpref_le
    have hzl_pref : z ++ l <+: z.wordPow (b + i) ++ (l ++ S) := by
      have h1 : PrefixCompat (z ++ l) (z.wordPow (b + i) ++ l) :=
        PrefixCompat.of_infPrefixCompat (hl_inf_z.append_periodicWord hz.ne_nil)
          (hl_inf_z.append_wordPow_periodicWord hz.ne_nil (b + i))
      have hlen : (z ++ l).length ≤ (z.wordPow (b + i) ++ l).length := by
        simp only [List.length_append, List.length_wordPow]
        have := Nat.le_mul_of_pos_left z.length (show 0 < b + i by omega)
        omega
      exact (h1.isPrefix_of_length_le hlen).trans
        (by rw [← List.append_assoc]; exact List.prefix_append _ S)
    have hlz_pref : l ++ z <+: (l ++ S) ++ z.wordPow (b + i) :=
      (isPrefix_append_left (hz_drop (i + 1) hi)).trans (List.prefix_append _ _)
    have hzl_le_lz : List.GenLexLe ord (z ++ l) (l ++ z) :=
      (PrefixLe.of_isPrefix (prefixLe_of_genLexLe (genLexLt_genLexLe hlt_rot))
        hzl_pref hlz_pref).genLexLe_of_length_eq (by simp [Nat.add_comm])
    have hlz_le_zl : List.GenLexLe ord (l ++ z) (z ++ l) :=
      (periodicWord_le_iff_genLexLe_append ord hl_ne hz.ne_nil).mp hl_le_z
    have hcomm : l ++ z = z ++ l := List.genLexLe_antisymm hlz_le_zl hzl_le_lz
    obtain ⟨q, hq⟩ := isPowerOf_iff.mp (isPowerOf_of_isPrimitive_of_commute hz hcomm.symm)
    exact (eq_one_and_eq_of_isPrimitive_eq_wordPow hl_lyn.isPrimitive hq).2.symm

private lemma overlap_descent_case1 {ord : ℕ → LinearOrder α}
    {W L₀ L₁ W₁ v u v₁ : List α} {inner_l inner_w : List (List α)}
    (hW : List.IsGenLyndon ord W) (hL₀ : List.IsGenLyndon ord L₀) (hL₁ : List.IsGenLyndon ord L₁)
    (hW_eq : W = v ++ inner_l.flatten ++ u) (hL₁_eq : L₁ = u ++ inner_w.flatten ++ v₁)
    (hchain_l :
      List.IsFinGenLyndonFact ord (L₀ :: inner_l ++ [L₁]).flatten (L₀ :: inner_l ++ [L₁]))
    (hchain_w :
      List.IsFinGenLyndonFact ord (W :: inner_w ++ [W₁]).flatten (W :: inner_w ++ [W₁]))
    (hv_ne : v ≠ []) (hu_ne : u ≠ []) (hv₁_ne : v₁ ≠ [])
    (hv_suf : v <:+ L₀) (hu_pref : u <+: L₁) (hu_suf : u <:+ W) (hv₁_pref : v₁ <+: W₁)
    (hL₁_le_L₀ : InfiniteWord.InfGenLexLe ord
      (List.periodicWord L₁ hL₁.ne_nil) (List.periodicWord L₀ hL₀.ne_nil))
    (hv_le_v₁ : v.length ≤ v₁.length) (hv_le_u : v.length ≤ u.length) : False := by
  have hflat_l : inner_l.flatten = v.wordPow inner_l.length :=
    factorOverlap_flatten_eq_wordPow_of_length_le (hW_eq ▸ hW) hchain_l hv_ne hu_ne hv_suf
      hu_pref hv_le_u
  set N := inner_l.length + 1
  have hW_pow : W = v.wordPow N ++ u := by
    rw [hW_eq, hflat_l, List.wordPow_succ]
  have hL₁_le_v : InfiniteWord.InfGenLexLe ord
      (List.periodicWord L₁ hL₁.ne_nil) (List.periodicWord v hv_ne) :=
    InfiniteWord.infGenLexLe_trans hL₁_le_L₀
      (periodicWord_le_of_isSuffix_of_isGenLyndon hL₀ hv_ne hv_suf)
  have hlt_W : List.GenLexLt ord (v.wordPow N ++ u) (u ++ v.wordPow N) :=
    (List.isGenLyndon_iff.mp hW).2 (v.wordPow N) u (wordPow_ne_nil hv_ne (by omega)) hu_ne hW_pow
  have hu_inf_v : InfPrefixCompat u (List.periodicWord v hv_ne) :=
    infPrefixCompat_periodicWord_of_finPrefixLeInf_of_prefixLe hv_ne (by omega)
      (finPrefixLeInf_of_infPrefixCompat_of_infGenLexLe
        (infPrefixCompat_periodicWord_of_isPrefix hL₁.ne_nil hu_pref) hL₁_le_v)
      (PrefixLe.of_isPrefix (prefixLe_of_genLexLe (genLexLt_genLexLe hlt_W))
        List.prefix_rfl (List.prefix_append u _))
  have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv_ne
  set r := u.length / v.length
  set rem := u.length % v.length
  have hr1 : 1 ≤ r := Nat.div_pos hv_le_u hv_pos
  have hdiv : u.length = r * v.length + rem := by
    have := Nat.div_add_mod u.length v.length
    rw [Nat.mul_comm] at this
    exact this.symm
  have hrem_lt : rem < v.length := Nat.mod_lt _ hv_pos
  have hrem_pos : 0 < rem := Nat.pos_of_ne_zero fun h0 ↦ by
    have hc := infPrefixCompat_iff.mp hu_inf_v
    rw [show u.length = r * v.length by omega, infPrefix_periodicWord_mul hv_ne r] at hc
    have hW_prop : W = v.wordPow (N + r) := by rw [hW_pow, ← hc, ← List.wordPow_add]
    exact not_isProperPower_of_isPrimitive hW.isPrimitive
      (isProperPower_iff.mpr ⟨v, N + r, by omega, hW_prop⟩)
  set b := u.drop (r * v.length)
  have htake_u : u.take (r * v.length) = v.wordPow r := by
    have h1 := congrArg (List.take (r * v.length)) (infPrefixCompat_iff.mp hu_inf_v)
    rw [List.infPrefix_take, Nat.min_eq_left (by omega), infPrefix_periodicWord_mul hv_ne r] at h1
    exact h1.symm
  have hu_eq : u = v.wordPow r ++ b := by
    rw [← List.take_append_drop (r * v.length) u, htake_u]
  have hb_len : b.length = rem := by rw [List.length_drop, hdiv]; omega
  have hb_ne : b ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hb_pref : b <+: v := by
    have hc := infPrefixCompat_iff.mp hu_inf_v
    rw [hdiv, List.infPrefix_add, infPrefix_periodicWord_mul hv_ne r, ← infPrefix_infDrop,
      infDrop_periodicWord_mul v hv_ne r, infPrefix_periodicWord_of_le v hv_ne hrem_lt.le] at hc
    exact List.append_cancel_left (hu_eq.symm.trans hc.symm) ▸ List.take_prefix rem v
  have hv_pref_u : v <+: u := by
    rw [hu_eq, show r = (r - 1) + 1 by omega, List.wordPow_succ, List.append_assoc]
    exact List.prefix_append v _
  obtain ⟨hv₁_compat_u, _⟩ :=
    factorOverlap_prefixCompat (hL₁_eq ▸ hL₁) hchain_w hu_ne hv₁_ne hu_suf hv₁_pref
  obtain ⟨hv₁_compat_S, _⟩ :=
    factorOverlap_prefixCompat_flatten_append (hL₁_eq ▸ hL₁) hchain_w hu_ne hv₁_ne hu_suf hv₁_pref
  have hv_pref_v₁ : v <+: v₁ := by
    have hmin : v.length ≤ min v₁.length u.length := le_min hv_le_v₁ hv_le_u
    have ht := congrArg (List.take v.length) (prefixCompat_iff_take_min.mp hv₁_compat_u)
    rw [List.take_take, List.take_take, Nat.min_eq_left hmin,
      (List.prefix_iff_eq_take.mp hv_pref_u).symm] at ht
    exact List.prefix_iff_eq_take.mpr ht.symm
  have hv₁_pref_S : v₁ <+: inner_w.flatten ++ v₁ :=
    hv₁_compat_S.isPrefix_of_length_le (by rw [List.length_append]; exact Nat.le_add_left _ _)
  have hX_pref_L₁ : v.wordPow r ++ b ++ v <+: L₁ := by
    rw [← hu_eq, hL₁_eq, List.append_assoc]
    exact isPrefix_append_left (hv_pref_v₁.trans hv₁_pref_S)
  set X := v.wordPow r ++ b ++ v
  set Y := v.wordPow r ++ (v ++ b)
  have hXY_len : X.length = Y.length := by simp only [X, Y, List.length_append]; omega
  have hX_inf_L₁ : InfPrefixCompat X (List.periodicWord L₁ hL₁.ne_nil) :=
    infPrefixCompat_periodicWord_of_isPrefix hL₁.ne_nil hX_pref_L₁
  have hY_inf_v : InfPrefixCompat Y (List.periodicWord v hv_ne) :=
    ((infPrefixCompat_periodicWord_of_isPrefix hv_ne hb_pref).append_periodicWord
      hv_ne).append_wordPow_periodicWord hv_ne r
  have hX_le_Y : List.GenLexLe ord X Y :=
    (prefixLe_of_infPrefixCompat_of_infGenLexLe hX_inf_L₁ hY_inf_v
      hL₁_le_v).genLexLe_of_length_eq hXY_len
  have hv_lt_u : InfiniteWord.InfGenLexLt ord
      (List.periodicWord v hv_ne) (List.periodicWord u hu_ne) := by
    have h := prefix_periodicWord_lt_suffix_of_isGenLyndon hW
      (wordPow_ne_nil hv_ne (by omega)) hu_ne hW_pow
    rwa [periodicWord_wordPow hv_ne (by omega)] at h
  have hX_inf_u : InfPrefixCompat X (List.periodicWord u hu_ne) := by
    have hX_eq : X = u ++ v := by dsimp only [X]; rw [← hu_eq]
    rw [hX_eq]
    exact (infPrefixCompat_periodicWord_of_isPrefix hu_ne hv_pref_u).append_periodicWord hu_ne
  have hY_le_X : List.GenLexLe ord Y X :=
    (prefixLe_of_infPrefixCompat_of_infGenLexLe hY_inf_v hX_inf_u
      (infGenLexLt_infGenLexLe hv_lt_u)).genLexLe_of_length_eq hXY_len.symm
  have hcomm_bv : b ++ v = v ++ b := by
    have heq := List.genLexLe_antisymm hX_le_Y hY_le_X
    dsimp only [X, Y] at heq
    rw [List.append_assoc] at heq
    exact List.append_cancel_left heq
  obtain ⟨z, hbz, hvz⟩ := commute_iff_exists_common_power.mp hcomm_bv
  obtain ⟨p, hp⟩ := isPowerOf_iff.mp hbz
  obtain ⟨q, hq⟩ := isPowerOf_iff.mp hvz
  have hp1 : 1 ≤ p :=
    Nat.pos_of_ne_zero fun h0 ↦ hb_ne (hp.trans (by rw [h0, List.wordPow_zero]))
  have hq1 : 1 ≤ q :=
    Nat.pos_of_ne_zero fun h0 ↦ hv_ne (hq.trans (by rw [h0, List.wordPow_zero]))
  refine not_isProperPower_of_isPrimitive hW.isPrimitive
    (isProperPower_iff.mpr ⟨z, q * (N + r) + p, ?_, ?_⟩)
  · have : 1 * (N + r) ≤ q * (N + r) := Nat.mul_le_mul_right _ hq1
    omega
  · rw [hW_pow, hu_eq, ← List.append_assoc, ← List.wordPow_add, hq, ← List.wordPow_mul, hp,
      List.wordPow_add]

private lemma overlap_descent_case2 {ord : ℕ → LinearOrder α}
    {W L₀ L₁ W₁ v u v₁ : List α} {inner_l inner_w : List (List α)}
    (hW : List.IsGenLyndon ord W) (hL₀ : List.IsGenLyndon ord L₀) (hL₁ : List.IsGenLyndon ord L₁)
    (hW₁ : List.IsGenLyndon ord W₁)
    (hW_eq : W = v ++ inner_l.flatten ++ u) (hL₁_eq : L₁ = u ++ inner_w.flatten ++ v₁)
    (hchain_l :
      List.IsFinGenLyndonFact ord (L₀ :: inner_l ++ [L₁]).flatten (L₀ :: inner_l ++ [L₁]))
    (hchain_w :
      List.IsFinGenLyndonFact ord (W :: inner_w ++ [W₁]).flatten (W :: inner_w ++ [W₁]))
    (hv_ne : v ≠ []) (hu_ne : u ≠ []) (hv₁_ne : v₁ ≠ [])
    (hv_suf : v <:+ L₀) (hu_pref : u <+: L₁) (hu_suf : u <:+ W) (hu_prop : u ≠ W)
    (hv₁_pref : v₁ <+: W₁)
    (hL₁_le_L₀ : InfiniteWord.InfGenLexLe ord
      (List.periodicWord L₁ hL₁.ne_nil) (List.periodicWord L₀ hL₀.ne_nil))
    (hW₁_le_W : InfiniteWord.InfGenLexLe ord
      (List.periodicWord W₁ hW₁.ne_nil) (List.periodicWord W hW.ne_nil))
    (hv_le_v₁ : v.length ≤ v₁.length) (hu_lt_v : u.length < v.length) : False := by
  have hinner_w_nil : inner_w = [] := by
    by_contra hne
    have hlt := factorOverlap_length_lt_of_isProperSuffix (hL₁_eq ▸ hL₁) hchain_w hu_ne hv₁_ne
      hu_suf hv₁_pref hu_prop hne
    omega
  have hL₁_split : L₁ = u ++ v₁ := by
    simpa only [hinner_w_nil, List.flatten_nil, List.append_nil] using hL₁_eq
  have hW_lt_u : InfiniteWord.InfGenLexLt ord
      (List.periodicWord W hW.ne_nil) (List.periodicWord u hu_ne) :=
    periodicWord_lt_of_isSuffix_of_ne_of_isGenLyndon hW hu_ne hu_suf hu_prop
  have hW₁_le_u : InfiniteWord.InfGenLexLe ord
      (List.periodicWord W₁ hW₁.ne_nil) (List.periodicWord u hu_ne) :=
    InfiniteWord.infGenLexLe_trans hW₁_le_W (infGenLexLt_infGenLexLe hW_lt_u)
  have hlt_L₁ : List.GenLexLt ord (u ++ v₁) (v₁ ++ u) :=
    (List.isGenLyndon_iff.mp hL₁).2 u v₁ hu_ne hv₁_ne hL₁_split
  have hv₁_inf_u : InfPrefixCompat v₁ (List.periodicWord u hu_ne) :=
    infPrefixCompat_periodicWord_of_finPrefixLeInf_of_prefixLe hu_ne le_rfl
      (finPrefixLeInf_of_infPrefixCompat_of_infGenLexLe
        (infPrefixCompat_periodicWord_of_isPrefix hW₁.ne_nil hv₁_pref) hW₁_le_u)
      ((List.wordPow_one u).symm ▸ PrefixLe.of_isPrefix
        (prefixLe_of_genLexLe (genLexLt_genLexLe hlt_L₁))
        List.prefix_rfl (List.prefix_append v₁ u))
  have hL₁_inf_u : InfPrefixCompat L₁ (List.periodicWord u hu_ne) :=
    hL₁_split ▸ hv₁_inf_u.append_periodicWord hu_ne
  have hL₁_le_v : InfiniteWord.InfGenLexLe ord
      (List.periodicWord L₁ hL₁.ne_nil) (List.periodicWord v hv_ne) :=
    InfiniteWord.infGenLexLe_trans hL₁_le_L₀
      (periodicWord_le_of_isSuffix_of_isGenLyndon hL₀ hv_ne hv_suf)
  have hv_le_L₁ : v.length ≤ L₁.length := by rw [hL₁_split, List.length_append]; omega
  have hv_inf_u : InfPrefixCompat v (List.periodicWord u hu_ne) := by
    refine (infPrefixCompat_iff_infPrefixLe_and_finPrefixLeInf (ord := ord)).mpr ⟨?_, ?_⟩
    · rw [infPrefixLe_iff]
      have h1 := infGenLexLe_genLexLe_infPrefix hL₁_le_v v.length
      rw [infPrefix_periodicWord_length hv_ne,
        infPrefix_periodicWord_of_le L₁ hL₁.ne_nil hv_le_L₁] at h1
      have htake : L₁.take v.length = List.infPrefix (List.periodicWord u hu_ne) v.length := by
        rw [← infPrefixCompat_iff.mp hL₁_inf_u, List.infPrefix_take, Nat.min_eq_left hv_le_L₁]
      rwa [htake] at h1
    · have hv_pref_W : v <+: W := by rw [hW_eq, List.append_assoc]; exact List.prefix_append v _
      exact finPrefixLeInf_of_infPrefixCompat_of_infGenLexLe
        (infPrefixCompat_periodicWord_of_isPrefix hW.ne_nil hv_pref_W)
        (infGenLexLt_infGenLexLe hW_lt_u)
  have hv_pref_v₁ : v <+: v₁ :=
    (PrefixCompat.of_infPrefixCompat hv_inf_u hv₁_inf_u).isPrefix_of_length_le hv_le_v₁
  have hu_pref_v : u <+: v :=
    (PrefixCompat.of_infPrefixCompat (infPrefixCompat_self_periodicWord u hu_ne)
      hv_inf_u).isPrefix_of_length_le hu_lt_v.le
  have huv_pref_L₁ : u ++ v <+: L₁ := by rw [hL₁_split]; exact isPrefix_append_left hv_pref_v₁
  have huv_le_vu : List.GenLexLe ord (u ++ v) (v ++ u) :=
    (prefixLe_of_infPrefixCompat_of_infGenLexLe
      (infPrefixCompat_periodicWord_of_isPrefix hL₁.ne_nil huv_pref_L₁)
      ((infPrefixCompat_periodicWord_of_isPrefix hv_ne hu_pref_v).append_periodicWord hv_ne)
      hL₁_le_v).genLexLe_of_length_eq (by simp [Nat.add_comm])
  obtain ⟨hu_compat_S, _⟩ :=
    factorOverlap_prefixCompat_flatten_append (hW_eq ▸ hW) hchain_l hv_ne hu_ne hv_suf hu_pref
  have hu_pref_S : u <+: inner_l.flatten ++ u :=
    hu_compat_S.isPrefix_of_length_le (by rw [List.length_append]; exact Nat.le_add_left _ _)
  have hlt_W : List.GenLexLt ord ((v ++ inner_l.flatten) ++ u) (u ++ (v ++ inner_l.flatten)) :=
    (List.isGenLyndon_iff.mp hW).2 (v ++ inner_l.flatten) u
      (List.append_ne_nil_of_left_ne_nil hv_ne _) hu_ne hW_eq
  have hvu_pref_W : v ++ u <+: (v ++ inner_l.flatten) ++ u := by
    rw [List.append_assoc]; exact isPrefix_append_left hu_pref_S
  have huv_pref_rot : u ++ v <+: u ++ (v ++ inner_l.flatten) :=
    isPrefix_append_left (List.prefix_append v inner_l.flatten)
  have hvu_le_uv : List.GenLexLe ord (v ++ u) (u ++ v) :=
    (PrefixLe.of_isPrefix (prefixLe_of_genLexLe (genLexLt_genLexLe hlt_W))
      hvu_pref_W huv_pref_rot).genLexLe_of_length_eq (by simp [Nat.add_comm])
  have hcomm_uv : u ++ v = v ++ u := List.genLexLe_antisymm huv_le_vu hvu_le_uv
  obtain ⟨z₀, huz₀, hvz₀⟩ := commute_iff_exists_common_power.mp hcomm_uv
  obtain ⟨a₀, ha₀⟩ := isPowerOf_iff.mp huz₀; obtain ⟨b₀, hb₀⟩ := isPowerOf_iff.mp hvz₀
  have hz₀_ne : z₀ ≠ [] := fun h0 ↦ hu_ne (ha₀.trans (by rw [h0, List.wordPow_nil]))
  obtain ⟨z, hz_prim, c, hc1, hz₀_eq⟩ := exists_primitive_root hz₀_ne
  set a := c * a₀; set b := c * b₀
  have hu_pow : u = z.wordPow a := by rw [ha₀, hz₀_eq, ← List.wordPow_mul]
  have hv_pow : v = z.wordPow b := by rw [hb₀, hz₀_eq, ← List.wordPow_mul]
  have ha1 : 1 ≤ a :=
    Nat.pos_of_ne_zero fun h0 ↦ hu_ne (hu_pow.trans (by rw [h0, List.wordPow_zero]))
  have hb1 : 1 ≤ b :=
    Nat.pos_of_ne_zero fun h0 ↦ hv_ne (hv_pow.trans (by rw [h0, List.wordPow_zero]))
  have hall_z := factorOverlap_all_eq_primitive_root (hW_eq ▸ hW) hchain_l hz_prim ha1 hb1
    hu_pow hv_pow hv_suf hu_pref
  have hflat_z : inner_l.flatten = z.wordPow inner_l.length := by
    have hrep : inner_l = List.replicate inner_l.length z :=
      List.ext_getElem (by simp) fun j hj₁ _ ↦ by
        rw [List.getElem_replicate]; exact hall_z j hj₁
    conv_lhs => rw [hrep]; rw [flatten_replicate_eq_wordPow]
  refine not_isProperPower_of_isPrimitive hW.isPrimitive
    (isProperPower_iff.mpr ⟨z, b + inner_l.length + a, by omega, ?_⟩)
  rw [hW_eq, hv_pow, hflat_z, hu_pow, List.wordPow_add, List.wordPow_add]

private lemma eq_of_infinite_fact_of_length_lt {ord : ℕ → LinearOrder α} {w : ℕ → α}
    {wSeq lSeq : ℕ → List α}
    (hw_fact : InfiniteWord.IsNonincreasingGenLyndonFact ord w (.infinite wSeq))
    (hl_fact : InfiniteWord.IsNonincreasingGenLyndonFact ord w (.infinite lSeq))
    (hlt0 : (lSeq 0).length < (wSeq 0).length) : False := by
  have hw_spec := InfiniteWord.isNonincreasingGenLyndonFact_infinite_iff.mp hw_fact
  have hl_spec := InfiniteWord.isNonincreasingGenLyndonFact_infinite_iff.mp hl_fact
  set Sw : ℕ → ℕ := fun n ↦ ((List.range n).flatMap wSeq).length
  set Sl : ℕ → ℕ := fun n ↦ ((List.range n).flatMap lSeq).length
  have hw_ne : ∀ i, wSeq i ≠ [] := fun i ↦ (hw_spec.2.1 i).ne_nil
  have hl_ne : ∀ j, lSeq j ≠ [] := fun j ↦ (hl_spec.2.1 j).ne_nil
  have hSw0 : Sw 0 = 0 := rfl; have hSl0 : Sl 0 = 0 := rfl
  have hSw_mono : ∀ n, Sw n < Sw (n + 1) :=
    fun n ↦ length_flatMap_range_strictMono hw_ne (Nat.lt_succ_self n)
  have hSl_mono : ∀ n, Sl n < Sl (n + 1) :=
    fun n ↦ length_flatMap_range_strictMono hl_ne (Nat.lt_succ_self n)
  have hno_coinc : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → Sw x ≠ Sl y := fun x y hx hy heq ↦ by
    have hfx := isFinGenLyndonFact_prefix hw_fact x; have hfy := isFinGenLyndonFact_prefix hl_fact y
    change List.IsFinGenLyndonFact ord (List.infPrefix w (Sw x)) _ at hfx
    change List.IsFinGenLyndonFact ord (List.infPrefix w (Sl y)) _ at hfy
    rw [heq] at hfx
    have hlist := (eq_finGenLyndonFact_of_isFinGenLyndonFact hfx).trans
      (eq_finGenLyndonFact_of_isFinGenLyndonFact hfy).symm
    have h0 := congrArg (fun xs ↦ xs[0]?) hlist
    have hx0 : 0 < ((List.range x).map wSeq).length := by simp; omega
    have hy0 : 0 < ((List.range y).map lSeq).length := by simp; omega
    rw [List.getElem?_eq_getElem hx0, List.getElem?_eq_getElem hy0, Option.some.injEq,
      List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range] at h0
    rw [h0] at hlt0; omega
  let pairSeq : ℕ → ℕ × ℕ := Nat.rec (0, 0) fun _ p ↦
    let j' := findCovering Sl hSl_mono (Sw (p.1 + 1))
    (findCovering Sw hSw_mono (Sl (j' + 1)), j')
  set iSeq : ℕ → ℕ := fun k ↦ (pairSeq k).1; set jSeq : ℕ → ℕ := fun k ↦ (pairSeq k).2
  have hstep_j : ∀ k, jSeq (k + 1) = findCovering Sl hSl_mono (Sw (iSeq k + 1)) := fun _ ↦ rfl
  have hstep_i : ∀ k, iSeq (k + 1) = findCovering Sw hSw_mono (Sl (jSeq (k + 1) + 1)) :=
    fun _ ↦ rfl
  have hbounds : ∀ k : ℕ, Sl (jSeq k) ≤ Sw (iSeq k) ∧ Sw (iSeq k) < Sl (jSeq k + 1) ∧
      Sl (jSeq k + 1) < Sw (iSeq k + 1) := by
    intro k; induction k with
    | zero =>
      have hSw1 : Sw 1 = (wSeq 0).length := by simp [Sw]
      have hSl1 : Sl 1 = (lSeq 0).length := by simp [Sl]
      have hl0_pos : 0 < (lSeq 0).length := List.length_pos_of_ne_nil (hl_ne 0)
      change Sl 0 ≤ Sw 0 ∧ Sw 0 < Sl 1 ∧ Sl 1 < Sw 1; omega
    | succ k ih =>
      obtain ⟨_, _, hSl_lt_Sw⟩ := ih
      have hj_spec := findCovering_spec hSl0 hSl_mono (Sw (iSeq k + 1))
      rw [← hstep_j k] at hj_spec
      have hSl_lt_Sw1 : Sl (jSeq (k + 1)) < Sw (iSeq k + 1) := by
        rcases Nat.eq_zero_or_pos (jSeq (k + 1)) with h0 | hpos
        · rw [h0, hSl0]; omega
        · exact lt_of_le_of_ne hj_spec.1 (hno_coinc (iSeq k + 1) (jSeq (k + 1))
            (by omega) hpos).symm
      have hi_spec := findCovering_spec hSw0 hSw_mono (Sl (jSeq (k + 1) + 1))
      rw [← hstep_i k] at hi_spec
      have hSw_lt_Sl1 : Sw (iSeq (k + 1)) < Sl (jSeq (k + 1) + 1) := by
        rcases Nat.eq_zero_or_pos (iSeq (k + 1)) with h0 | hpos
        · rw [h0, hSw0]; omega
        · exact lt_of_le_of_ne hi_spec.1 (hno_coinc (iSeq (k + 1)) (jSeq (k + 1) + 1)
            hpos (by omega))
      have hi_ge : iSeq k + 1 ≤ iSeq (k + 1) := by
        by_contra hlt
        have h1 : Sw (iSeq (k + 1) + 1) ≤ Sw (iSeq k + 1) :=
          length_flatMap_range_mono wSeq (by omega)
        omega
      have hSw_ge : Sw (iSeq k + 1) ≤ Sw (iSeq (k + 1)) := length_flatMap_range_mono wSeq hi_ge
      exact ⟨(lt_of_lt_of_le hSl_lt_Sw1 hSw_ge).le, hSw_lt_Sl1, hi_spec.2⟩
  set v : ℕ → List α := fun k ↦ List.infSlice w (Sw (iSeq k)) (Sl (jSeq k + 1) - Sw (iSeq k))
  set u : ℕ → List α :=
    fun k ↦ List.infSlice w (Sl (jSeq (k + 1))) (Sw (iSeq k + 1) - Sl (jSeq (k + 1)))
  have hv_ne : ∀ k, v k ≠ [] := fun k ↦
    have := (hbounds k).2.1
    List.ne_nil_of_length_pos (by simp only [v, List.length_infSlice]; omega)
  have hv_desc : ∀ k : ℕ, (v (k + 1)).length < (v k).length := fun k ↦ by
    by_contra hnot; have hv_le_v₁ : (v k).length ≤ (v (k + 1)).length := Nat.not_lt.mp hnot
    obtain ⟨hSl_le_Sw, hSw_lt_Sl1, hSl1_lt_Sw1⟩ := hbounds k
    obtain ⟨hSl'_le_Sw', hSw'_lt_Sl'1, hSl'1_lt_Sw'1⟩ := hbounds (k + 1)
    have hj_spec := findCovering_spec hSl0 hSl_mono (Sw (iSeq k + 1)); rw [← hstep_j k] at hj_spec
    have hSl'_lt_Sw1 : Sl (jSeq (k + 1)) < Sw (iSeq k + 1) := by
      rcases Nat.eq_zero_or_pos (jSeq (k + 1)) with h0 | hpos
      · rw [h0, hSl0]; omega
      · exact lt_of_le_of_ne hj_spec.1 (hno_coinc (iSeq k + 1) (jSeq (k + 1)) (by omega) hpos).symm
    have hj_inc : jSeq k + 1 ≤ jSeq (k + 1) := by
      by_contra hlt
      have : Sl (jSeq (k + 1) + 1) ≤ Sl (jSeq k + 1) := length_flatMap_range_mono lSeq (by omega)
      omega
    have hi_inc : iSeq k + 1 ≤ iSeq (k + 1) := by
      by_contra hlt
      have : Sw (iSeq (k + 1) + 1) ≤ Sw (iSeq k + 1) := length_flatMap_range_mono wSeq (by omega)
      omega
    have hSl1_le_Sl' : Sl (jSeq k + 1) ≤ Sl (jSeq (k + 1)) := length_flatMap_range_mono lSeq hj_inc
    have hSw1_le_Sw' : Sw (iSeq k + 1) ≤ Sw (iSeq (k + 1)) := length_flatMap_range_mono wSeq hi_inc
    set inner_l := (List.range (jSeq (k + 1) - (jSeq k + 1))).map (fun r ↦ lSeq (jSeq k + 1 + r))
    set inner_w := (List.range (iSeq (k + 1) - (iSeq k + 1))).map (fun r ↦ wSeq (iSeq k + 1 + r))
    have hu_ne : u k ≠ [] :=
      List.ne_nil_of_length_pos (by simp only [u, List.length_infSlice]; omega)
    have hW_eq : wSeq (iSeq k) = v k ++ inner_l.flatten ++ u k := by
      have hmid : inner_l.flatten =
          List.infSlice w (Sl (jSeq k + 1)) (Sl (jSeq (k + 1)) - Sl (jSeq k + 1)) := by
        dsimp only [inner_l]; rw [flatten_map_range]
        exact (infSlice_flatMap_range hl_spec.1 hj_inc).symm
      rw [hmid, infSlice_append_infSlice w hSw_lt_Sl1.le hSl1_le_Sl',
        infSlice_append_infSlice w (hSw_lt_Sl1.le.trans hSl1_le_Sl') hSl'_lt_Sw1.le]
      exact (infSlice_factor_eq hw_spec.1 (iSeq k)).symm
    have hL₁_eq : lSeq (jSeq (k + 1)) = u k ++ inner_w.flatten ++ v (k + 1) := by
      have hmid : inner_w.flatten =
          List.infSlice w (Sw (iSeq k + 1)) (Sw (iSeq (k + 1)) - Sw (iSeq k + 1)) := by
        dsimp only [inner_w]; rw [flatten_map_range]
        exact (infSlice_flatMap_range hw_spec.1 hi_inc).symm
      rw [hmid, infSlice_append_infSlice w hSl'_lt_Sw1.le hSw1_le_Sw',
        infSlice_append_infSlice w (hSl'_lt_Sw1.le.trans hSw1_le_Sw') hSw'_lt_Sl'1.le]
      exact (infSlice_factor_eq hl_spec.1 (jSeq (k + 1))).symm
    have hv_suf : v k <:+ lSeq (jSeq k) :=
      ⟨List.infSlice w (Sl (jSeq k)) (Sw (iSeq k) - Sl (jSeq k)),
        (infSlice_append_infSlice w hSl_le_Sw hSw_lt_Sl1.le).trans
          (infSlice_factor_eq hl_spec.1 (jSeq k))⟩
    have hu_pref : u k <+: lSeq (jSeq (k + 1)) := by
      rw [hL₁_eq, List.append_assoc]; exact List.prefix_append _ _
    have hu_suf : u k <:+ wSeq (iSeq k) := by rw [hW_eq]; exact List.suffix_append _ _
    have hu_prop : u k ≠ wSeq (iSeq k) := fun heq ↦ by
      have hlen := congrArg List.length heq
      rw [hW_eq, List.length_append, List.length_append] at hlen
      have := List.length_pos_of_ne_nil (hv_ne k); omega
    have hv₁_pref : v (k + 1) <+: wSeq (iSeq (k + 1)) :=
      ⟨List.infSlice w (Sl (jSeq (k + 1) + 1)) (Sw (iSeq (k + 1) + 1) - Sl (jSeq (k + 1) + 1)),
        (infSlice_append_infSlice w hSw'_lt_Sl'1.le hSl'1_lt_Sw'1.le).trans
          (infSlice_factor_eq hw_spec.1 (iSeq (k + 1)))⟩
    have hchain_l : List.IsFinGenLyndonFact ord
        (lSeq (jSeq k) :: inner_l ++ [lSeq (jSeq (k + 1))]).flatten
        (lSeq (jSeq k) :: inner_l ++ [lSeq (jSeq (k + 1))]) := by
      have h := isFinGenLyndonFact_slice hl_fact (jSeq k) (jSeq (k + 1) - jSeq k + 1)
      rwa [← flatten_map_range, slice_eq_cons_concat lSeq hj_inc] at h
    have hchain_w : List.IsFinGenLyndonFact ord
        (wSeq (iSeq k) :: inner_w ++ [wSeq (iSeq (k + 1))]).flatten
        (wSeq (iSeq k) :: inner_w ++ [wSeq (iSeq (k + 1))]) := by
      have h := isFinGenLyndonFact_slice hw_fact (iSeq k) (iSeq (k + 1) - iSeq k + 1)
      rwa [← flatten_map_range, slice_eq_cons_concat wSeq hi_inc] at h
    have hL₁_le_L₀ := periodicWord_ge_of_isNonincreasingGenLyndonFact_le hl_fact
      (show jSeq k ≤ jSeq (k + 1) by omega) (hl_ne (jSeq k)) (hl_ne (jSeq (k + 1)))
    have hW₁_le_W := periodicWord_ge_of_isNonincreasingGenLyndonFact_le hw_fact
      (show iSeq k ≤ iSeq (k + 1) by omega) (hw_ne (iSeq k)) (hw_ne (iSeq (k + 1)))
    by_cases hv_le_u : (v k).length ≤ (u k).length
    · exact overlap_descent_case1 (hw_spec.2.1 (iSeq k)) (hl_spec.2.1 (jSeq k))
        (hl_spec.2.1 (jSeq (k + 1))) hW_eq hL₁_eq hchain_l hchain_w (hv_ne k) hu_ne
        (hv_ne (k + 1)) hv_suf hu_pref hu_suf hv₁_pref hL₁_le_L₀ hv_le_v₁ hv_le_u
    · exact overlap_descent_case2 (hw_spec.2.1 (iSeq k)) (hl_spec.2.1 (jSeq k))
        (hl_spec.2.1 (jSeq (k + 1))) (hw_spec.2.1 (iSeq (k + 1))) hW_eq hL₁_eq hchain_l
        hchain_w (hv_ne k) hu_ne (hv_ne (k + 1)) hv_suf hu_pref hu_suf hu_prop hv₁_pref
        hL₁_le_L₀ hW₁_le_W hv_le_v₁ (Nat.lt_of_not_ge hv_le_u)
  have hle_init : ∀ k : ℕ, (v k).length + k ≤ (v 0).length := fun k ↦ by
    induction k with | zero => simp | succ k ih => have := hv_desc k; omega
  have hpos := List.length_pos_of_ne_nil (hv_ne (v 0).length); have := hle_init (v 0).length; omega

private lemma eq_of_infinite_isNonincreasingGenLyndonFact {ord : ℕ → LinearOrder α} {w : ℕ → α}
    {f₁ f₂ : ℕ → List α}
    (hf₁ : InfiniteWord.IsNonincreasingGenLyndonFact ord w (.infinite f₁))
    (hf₂ : InfiniteWord.IsNonincreasingGenLyndonFact ord w (.infinite f₂)) : f₁ = f₂ := by
  classical
  by_contra hne
  have hex : ∃ p : ℕ, f₁ p ≠ f₂ p := by by_contra hall; push Not at hall; exact hne (funext hall)
  set p := Nat.find hex
  have hp_ne : f₁ p ≠ f₂ p := Nat.find_spec hex
  have hp_eq : ∀ j < p, f₁ j = f₂ j := fun j hj ↦ Classical.not_not.mp (Nat.find_min hex hj)
  have hflat_eq : (List.range p).flatMap f₁ = (List.range p).flatMap f₂ := by
    have hmap : (List.range p).map f₁ = (List.range p).map f₂ :=
      List.map_congr_left fun j hj ↦ hp_eq j (List.mem_range.mp hj)
    rw [← flatten_map_range, ← flatten_map_range, hmap]
  set w' := infDrop w ((List.range p).flatMap f₁).length
  have hg₁ := isNonincreasingGenLyndonFact_infinite_infDrop hf₁ p
  have hg₂ := isNonincreasingGenLyndonFact_infinite_infDrop hf₂ p
  rw [← hflat_eq] at hg₂
  have hg₁_spec := InfiniteWord.isNonincreasingGenLyndonFact_infinite_iff.mp hg₁
  have hg₂_spec := InfiniteWord.isNonincreasingGenLyndonFact_infinite_iff.mp hg₂
  have hlen_ne : (f₁ p).length ≠ (f₂ p).length := fun hlen ↦ by
    have h1 : f₁ p = List.infPrefix w' (f₁ p).length := by
      have hc := (InfiniteWord.concatStreamsTo_iff.mp hg₁_spec.1).1 1
      simpa only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Nat.add_zero] using hc.symm
    have h2 : f₂ p = List.infPrefix w' (f₂ p).length := by
      have hc := (InfiniteWord.concatStreamsTo_iff.mp hg₂_spec.1).1 1
      simpa only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Nat.add_zero] using hc.symm
    exact hp_ne (h1.trans (hlen ▸ h2.symm))
  rcases lt_or_gt_of_ne hlen_ne with hlt | hgt
  · exact eq_of_infinite_fact_of_length_lt hg₂ hg₁ (by simpa only [Nat.add_zero] using hlt)
  · exact eq_of_infinite_fact_of_length_lt hg₁ hg₂ (by simpa only [Nat.add_zero] using hgt)

/-- Every right-infinite word `w : ℕ → α` having no infinite generalized Lyndon suffix admits a
unique nonincreasing generalized Lyndon factorization into finite generalized Lyndon words
(generalizing Theorem  beyond aperiodic words). -/
theorem existsUnique_isNonincreasingGenLyndonFact_of_not_hasInfGenLyndonSuffix {α : Type*}
    (ord : ℕ → LinearOrder α) {w : ℕ → α} (hno : ¬ InfiniteWord.HasInfGenLyndonSuffix ord w) :
    ∃! factors : ℕ → List α,
      InfiniteWord.IsNonincreasingGenLyndonFact ord w (.infinite factors) := by
  obtain ⟨factors, hfact⟩ :=
    exists_infinite_isNonincreasingGenLyndonFact_of_not_hasInfGenLyndonSuffix ord hno
  exact ⟨factors, hfact, fun _ hf ↦ eq_of_infinite_isNonincreasingGenLyndonFact hf hfact⟩

/-- Literal-statement form of Theorem 6: every aperiodic right-infinite word
`w : ℕ → α` having no infinite generalized Lyndon suffix admits a unique nonincreasing
generalized Lyndon factorization into finite generalized Lyndon words. -/
theorem existsUnique_isNonincreasingGenLyndonFact_of_isAperiodicInf_of_not_hasInfGenLyndonSuffix
    {α : Type*} (ord : ℕ → LinearOrder α) {w : ℕ → α} (_hw : IsAperiodicInf w)
    (hno : ¬ InfiniteWord.HasInfGenLyndonSuffix ord w) :
    ∃! factors : ℕ → List α,
      InfiniteWord.IsNonincreasingGenLyndonFact ord w (.infinite factors) :=
  existsUnique_isNonincreasingGenLyndonFact_of_not_hasInfGenLyndonSuffix ord hno

end AperiodicUniqueness

/-! ### 2. Main Theorem and Canonical Infinite Generalized Lyndon Factorization -/

section MainTheorem
variable {α : Type*}

/-- Every right-infinite word `w : ℕ → α` over an arbitrary alphabet admits a unique nonincreasing
generalized Lyndon factorization with respect to `ord`. -/
theorem existsUnique_isNonincreasingGenLyndonFact (ord : ℕ → LinearOrder α) (w : ℕ → α) :
    ∃! f : InfiniteWord.InfWordFactorization α,
      InfiniteWord.IsNonincreasingGenLyndonFact ord w f := by
  by_cases hw : InfiniteWord.IsEventuallyPeriodicOneSided w
  · exact existsUnique_isNonincreasingGenLyndonFact_of_isEventuallyPeriodicInf ord hw
  · by_cases hsuf : InfiniteWord.HasInfGenLyndonSuffix ord w
    · exact existsUnique_isNonincreasingGenLyndonFact_of_hasInfGenLyndonSuffix ord hsuf
    · obtain ⟨factors, hfact, huniq⟩ :=
        existsUnique_isNonincreasingGenLyndonFact_of_not_hasInfGenLyndonSuffix ord hsuf
      refine ⟨.infinite factors, hfact, fun f hf ↦ ?_⟩
      cases f with
      | finite _ _ => exact absurd hf.hasInfGenLyndonSuffix_of_finite hsuf
      | infinite factors' =>
        exact congrArg InfiniteWord.InfWordFactorization.infinite (huniq factors' hf)

/-- The canonical nonincreasing generalized Lyndon factorization of a right-infinite word
`w : ℕ → α` under `ord`. -/
noncomputable def infGenLyndonFact (ord : ℕ → LinearOrder α) (w : ℕ → α) :
    InfiniteWord.InfWordFactorization α :=
  (existsUnique_isNonincreasingGenLyndonFact ord w).choose

theorem infGenLyndonFact_def (ord : ℕ → LinearOrder α) (w : ℕ → α) :
    infGenLyndonFact ord w = (existsUnique_isNonincreasingGenLyndonFact ord w).choose := by rfl

/-- `infGenLyndonFact ord w` satisfies `InfiniteWord.IsNonincreasingGenLyndonFact ord w`. -/
theorem infGenLyndonFact_spec (ord : ℕ → LinearOrder α) (w : ℕ → α) :
    InfiniteWord.IsNonincreasingGenLyndonFact ord w (infGenLyndonFact ord w) :=
  (existsUnique_isNonincreasingGenLyndonFact ord w).choose_spec.1

/-- Any nonincreasing generalized Lyndon factorization of `w` equals `infGenLyndonFact ord w`. -/
theorem eq_infGenLyndonFact_of_isNonincreasingGenLyndonFact {ord : ℕ → LinearOrder α}
    {w : ℕ → α} {f : InfiniteWord.InfWordFactorization α}
    (hf : InfiniteWord.IsNonincreasingGenLyndonFact ord w f) :
    f = infGenLyndonFact ord w :=
  (existsUnique_isNonincreasingGenLyndonFact ord w).choose_spec.2 f hf

/-- `InfiniteWord.IsNonincreasingGenLyndonFact ord w f` holds if and only if
`f = infGenLyndonFact ord w`. -/
theorem isNonincreasingGenLyndonFact_iff_eq_infGenLyndonFact {ord : ℕ → LinearOrder α}
    {w : ℕ → α} {f : InfiniteWord.InfWordFactorization α} :
    InfiniteWord.IsNonincreasingGenLyndonFact ord w f ↔ f = infGenLyndonFact ord w :=
  ⟨eq_infGenLyndonFact_of_isNonincreasingGenLyndonFact,
    fun h ↦ h ▸ infGenLyndonFact_spec ord w⟩

end MainTheorem

end Papers.arxiv_1905_04746
