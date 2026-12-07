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

public import Papers.arxiv_1905_11847.Collapsing

/-!
# Collapse Band and Collapsing Index Bounds (`arXiv:1905.11847v2`, Sec. 4.2)

This module formalizes the collapse-band analysis in Section 4 (`recursiveconstr.tex`) of
Fleischmann, Kulczynski, Nowotka, and Poulsen (`arXiv:1905.11847v2`):
- Lemma `\ref{schlauch1}`: the lower band word `u = (1 w[1..n-1])^R` collapses with `w` and
  minimizes `f_v(i)` and `σ(v)` among all collapsing words `v ↔ w`,
- Lemma `\ref{schlauch2}`: refutation counterexamples (`n = 5`, `n = 6`, and non-LR `n = 4`)
  showing asymmetric mismatch bumping does not in general produce a collapsing word (or even a
  monotone maximal-ones function), together with the valid bumped lower-band theorem
  (`lowerBandBumped`, `lowerBandBumped_le_of_collapses`, `lowerBandBumped_strict_witness`),
- Definition examples for `palDist` (`p_d`) and `palPrefLen` (`p_ℓ`),
- Theorem `\ref{collapsindex}`: `n = 13` counterexample `w = 0001000100011` where
  `|[w]_↔| ≥ 9 > 8 = 2^{⌈p_d(w w[n-1..1]1)/2⌉}`, and the repaired upper bound `2^|D(w)|` on the
  number of collapsing least representatives.

## Source correspondence

- `recursiveconstr.tex`:
  - Lemma `\ref{schlauch1}` (replacing vacuous `v ≤ w` with strict `v < w`:
    `lowerBandWord`, `maxOnes_tail_le_of_isPrefixNormal_equiv`, `schlauch1`),
  - Lemma `\ref{schlauch2}` (`asymMismatchSet`, `not_schlauch2_counterexample_five`,
    `not_schlauch2_counterexample_six`, `not_schlauch2_non_lr_counterexample_four`,
    `lowerBandBumped`, `lowerBandWord_maxOnes_le_lowerBandBumped`,
    `lowerBandBumped_le_of_collapses`, `lowerBandBumped_strict_witness`),
  - Definition (`palDist`, `palPrefLen`) examples (`palDist_and_palPrefLen_examples`),
  - Theorem `\ref{collapsindex}` (`not_collapsindex_counterexample`, `collapseBandDiff`,
    `collapsindex_lr_repaired`).

## Formalization notes

- Lemma `\ref{schlauch2}` (`recursiveconstr.tex:208-220`) writes
  `f_{\hat{w}}(i) = f_{\hat{w}}(i) + 1` (for `f_{w'}(i) + 1`) and `j ∈ [n] \ I` (which
  contradicts shifting `n - i + 1` whenever `I ≠ ∅`). Even when relaxed to
  `[n] \ {i, n - i + 1 | i ∈ I}` with `w' = lowerBandWord w`, `n = 5`, `w = 00111`,
  `w' = 11001` yields no collapsing word (LR `01011` does not collapse with `w`), and `n = 6`,
  `w = 001011`, `w' = 101001` yields a non-monotone target `(0, 1, 1, 2, 3, 2, 3)`. Also `w_hat`
  must be a least representative (for `n = 4`, `w = 0011`, `1100 ≡ w` does not collapse with `w`).
  The valid bumped lower-band inequality `f_u(k) ≤ lowerBandBumped w k ≤ f_v(k) ≤ f_w(k)` for
  collapsing least representatives `v ↔ w` is proved in `lowerBandBumped_le_of_collapses`.
- Theorem `\ref{collapsindex}` (`recursiveconstr.tex:307-311`) fails at `n = 13`,
  `w = 0001000100011` (`p_d = 6`, `2^3 = 8 < 9 ≤ |[w]_↔|`).
-/

public section

namespace Papers.arxiv_1905_11847

open List

section SchlauchOne

private lemma fin2_cases' (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | m, hm⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma maxOnes_cons_le_succ (b : Fin 2) (v : List (Fin 2)) {k : ℕ} (hk : k ≤ v.length) :
    (b :: v).maxOnes k ≤ v.maxOnes k + 1 := by
  rcases fin2_cases' b with rfl | rfl
  · rw [maxOnes_cons_zero_of_le v hk]
    omega
  · rcases maxOnes_cons_one_mem v hk with h | h <;> omega

/-- If `a :: u` is prefix normal and `b :: v ≡ a :: u`, then `f_u(i) ≤ f_v(i)` for all
`i ≤ |u|`. -/
theorem maxOnes_tail_le_of_isPrefixNormal_equiv {a b : Fin 2} {u v : List (Fin 2)}
    (hpn : (a :: u).IsPrefixNormal) (heq : List.PrefixNormalEquiv (b :: v) (a :: u))
    {i : ℕ} (hi : i ≤ u.length) :
    u.maxOnes i ≤ v.maxOnes i := by
  have hvlen : v.length = u.length := by
    have := heq.1
    simp only [List.length_cons] at this
    omega
  have hubd : u.maxOnes i ≤ (a :: u).maxOnes i := by
    rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · rw [List.maxOnes_def, List.maxOnes_def, List.maxFactorCount_le_iff hi]
      intro f hf hfl
      have hf' : f <:+: a :: u := hf.trans (List.suffix_cons a u).isInfix
      simpa [hfl] using List.infix_count_le_maxFactorCount 1 hf'
  rcases eq_or_lt_of_le hubd with heq_top | hlt_top
  · rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · obtain ⟨f, ⟨s, t, hst⟩, hfl, hfc⟩ :=
        List.exists_infix_count_eq_maxFactorCount 1 (w := u) (k := i) hi
      rw [← List.maxOnes_def, heq_top] at hfc
      let j : ℕ := s.length + 1
      have hji : j + i ≤ (a :: u).length := by
        have := congrArg List.length hst
        simp only [List.length_append, hfl] at this
        simp [j]
        omega
      have htake_ji : (a :: u).take (j + i) = (a :: s) ++ f := by
        have h1 : a :: u = ((a :: s) ++ f) ++ t := by
          rw [← hst, List.cons_append, List.cons_append, List.append_assoc]
        have hlen_p : ((a :: s) ++ f).length = j + i := by
          simp only [List.length_append, List.length_cons, hfl, j]
        rw [h1, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have htake_j : (a :: u).take j = a :: s := by
        have h1 : a :: u = (a :: s) ++ (f ++ t) := by
          rw [← hst, List.cons_append, List.append_assoc]
        have hlen_p : (a :: s).length = j := by simp [j]
        rw [h1, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hsum : (a :: u).maxOnes (j + i) = (a :: u).maxOnes j + (a :: u).maxOnes i := by
        rw [hpn (j + i) hji, hpn j (by omega), List.prefOnes_def, List.prefOnes_def,
          List.prefCount_def, List.prefCount_def, htake_ji, htake_j, List.count_append, hfc]
      have hlen_bv : (b :: v).length = (a :: u).length := by simp [hvlen]
      have hy_ji : (b :: v).maxOnes (j + i) = (a :: u).maxOnes (j + i) :=
        heq.2 (j + i) (hlen_bv ▸ hji)
      have hy_j : (b :: v).maxOnes j = (a :: u).maxOnes j :=
        heq.2 j (hlen_bv ▸ Nat.le_trans (Nat.le_add_right j i) hji)
      obtain ⟨z, hz, hzl, hzc⟩ := List.exists_infix_count_eq_maxFactorCount 1
        (w := b :: v) (k := j + i) (hlen_bv ▸ hji)
      rw [← List.maxOnes_def, hy_ji, hsum] at hzc
      let z₁ := z.take j
      let z₂ := z.drop j
      have hz1_len : z₁.length = j := List.length_take_of_le (by omega)
      have hz2_len : z₂.length = i := by simp [z₂, hzl]
      have hz1_inf : z₁ <:+: b :: v := (List.take_prefix j z).isInfix.trans hz
      have hz1_le : z₁.count 1 ≤ (b :: v).maxOnes j := by
        simpa [hz1_len, List.maxOnes_def] using List.infix_count_le_maxFactorCount 1 hz1_inf
      obtain ⟨p, q, hpq⟩ := hz
      have hz2_inf : z₂ <:+: v := by
        have hsplit : z₁ ++ z₂ = z := List.take_append_drop j z
        have hpq' : (p ++ z₁) ++ (z₂ ++ q) = b :: v := by
          rw [← hsplit] at hpq
          simpa [List.append_assoc] using hpq
        have hpz1_ne : p ++ z₁ ≠ [] := by
          intro he
          have := congrArg List.length he
          simp [hz1_len, j] at this
        obtain ⟨c, r, hcr⟩ := List.ne_nil_iff_exists_cons.mp hpz1_ne
        rw [hcr, List.cons_append, List.cons.injEq] at hpq'
        exact ⟨r, q, by simpa [List.append_assoc] using hpq'.2⟩
      have hz2_le : z₂.count 1 ≤ v.maxOnes i := by
        simpa [hz2_len, List.maxOnes_def] using List.infix_count_le_maxFactorCount 1 hz2_inf
      have hsplit_cnt : z.count 1 = z₁.count 1 + z₂.count 1 := by
        have hsplit : z₁ ++ z₂ = z := List.take_append_drop j z
        conv_lhs => rw [← hsplit, List.count_append]
      omega
  · have hvbd := maxOnes_cons_le_succ b v (hvlen ▸ hi)
    have heqi : (b :: v).maxOnes i = (a :: u).maxOnes i := heq.2 i (by simp [hvlen]; omega)
    omega

/-- The lower band word `(1 w[1..n-1])^R` for a binary word `w` of length `n`. -/
def lowerBandWord (w : List (Fin 2)) : List (Fin 2) :=
  (1 :: w.take (w.length - 1)).reverse

lemma lowerBandWord_def (w : List (Fin 2)) :
    lowerBandWord w = (1 :: w.take (w.length - 1)).reverse := by rfl

@[simp] lemma lowerBandWord_length {w : List (Fin 2)} (hw : 1 ≤ w.length) :
    (lowerBandWord w).length = w.length := by
  rw [lowerBandWord_def, List.length_reverse, List.length_cons, List.length_take_of_le (by omega)]
  omega

lemma cons_one_lowerBandWord_eq_reverse {w : List (Fin 2)} (hw : 1 ≤ w.length)
    (hlast : w.getLast? = some 1) :
    1 :: lowerBandWord w = (1 :: w).reverse := by
  have hne : w ≠ [] := List.ne_nil_of_length_pos hw
  have hdrop : w.take (w.length - 1) ++ [1] = w := by
    have hlast_eq : w.getLast hne = 1 := by
      have := List.getLast?_eq_some_getLast hne
      rw [hlast] at this
      exact Option.some.inj this.symm
    have h1 := List.dropLast_append_getLast hne
    rw [List.dropLast_eq_take, hlast_eq] at h1
    exact h1
  rw [lowerBandWord_def]
  conv_rhs =>
    rw [← hdrop, ← List.cons_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append]

private lemma getLast?_eq_one_of_isLeastRep_of_ne_zero {n : ℕ} {w : List (Fin 2)}
    (hwlen : w.length = n) (hw : isLeastRep w) (hw_ne0 : w ≠ List.replicate n 0) :
    1 ≤ n ∧ w.getLast? = some 1 := by
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hz : n = 0 := by omega
    subst hz
    exact hw_ne0 (by simp [List.length_eq_zero_iff.mp hwlen])
  have hne_nil : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hne_even : ¬ isEvenWord w := fun hev ↦
    hw_ne0 ((isLeastRep_and_isEvenWord_iff hn1 hwlen).mp ⟨hw, hev⟩)
  have hodd : isOddWord w := (isOddWord_iff_not_isEvenWord (by omega)).mpr hne_even
  exact ⟨hn1, ((isOddWord_def w).mp hodd).2⟩

private lemma lowerBandWord_isPrefixNormal_and_equiv {n : ℕ} {w : List (Fin 2)}
    (hwlen : w.length = n) (hw : isLeastRep w) (h1w : isLeastRep (1 :: w))
    (hw_ne0 : w ≠ List.replicate n 0) :
    1 ≤ n ∧ (1 :: lowerBandWord w).IsPrefixNormal ∧
      List.PrefixNormalEquiv (1 :: w) (1 :: lowerBandWord w) := by
  obtain ⟨hn1, hlast⟩ := getLast?_eq_one_of_isLeastRep_of_ne_zero hwlen hw hw_ne0
  have hrev_eq : 1 :: lowerBandWord w = (1 :: w).reverse :=
    cons_one_lowerBandWord_eq_reverse (hwlen ▸ hn1) hlast
  have h1u_pn : (1 :: lowerBandWord w).IsPrefixNormal := by
    rw [hrev_eq]
    exact (List.isPrefixNormal_reverse_iff (1 :: w)).mpr (isLeastRep_iff_isSuffixNormal.mp h1w)
  have hcol_wu : List.PrefixNormalEquiv (1 :: w) (1 :: lowerBandWord w) := by
    rw [hrev_eq]
    exact List.prefixNormalEquiv_symm (List.prefixNormalEquiv_reverse (1 :: w))
  exact ⟨hn1, h1u_pn, hcol_wu⟩

private lemma ne_replicate_zero_of_isLeastRep_cons_one {n : ℕ} {w : List (Fin 2)}
    (hn1 : 1 ≤ n) (hwlen : w.length = n) (h1w : isLeastRep (1 :: w)) :
    w ≠ List.replicate n 0 := by
  intro hrep
  have h1sn : (1 :: w).IsSuffixNormal := isLeastRep_iff_isSuffixNormal.mp h1w
  have h1m : (1 :: w).maxOnes 1 = 1 := by
    apply le_antisymm (List.maxFactorCount_one_le 1 (1 :: w))
    have hinf : [(1 : Fin 2)] <:+: 1 :: w := ⟨[], w, rfl⟩
    simpa [List.maxOnes_def] using List.infix_count_le_maxFactorCount 1 hinf
  have h1s : (1 :: w).suffOnes 1 = 0 := by
    rw [suffOnes_cons_of_le 1 w (by omega), hrep, List.suffOnes_def, List.suffCount_def,
      List.length_replicate, List.drop_replicate]
    simp [List.count_eq_zero]
  have := h1sn 1 (by simp [hwlen])
  omega

private lemma collapsing_leastRep_band_and_symm {n : ℕ} {w v : List (Fin 2)}
    (hwlen : w.length = n) (hvlen : v.length = n)
    (hw : isLeastRep w) (h1w : isLeastRep (1 :: w))
    (hv : isLeastRep v) (hcol : collapses w v)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (lowerBandWord w).maxOnes m ≤ v.maxOnes m ∧
      v.maxOnes m ≤ w.maxOnes m ∧
      (v.maxOnes m = w.maxOnes m ↔ v.maxOnes (n + 1 - m) = w.maxOnes (n + 1 - m)) := by
  have hw_ne0 : w ≠ List.replicate n 0 :=
    ne_replicate_zero_of_isLeastRep_cons_one (by omega) hwlen h1w
  obtain ⟨hn1, h1u_pn, hcol_wu⟩ := lowerBandWord_isPrefixNormal_and_equiv hwlen hw h1w hw_ne0
  have h1w_eq : ∀ j, 1 ≤ j → j ≤ n → (1 :: w).maxOnes j = w.maxOnes j :=
    ((isLeastRep_cons_one_iff hwlen hw).mp h1w).1
  have heqv : List.PrefixNormalEquiv (1 :: w) (1 :: v) := (collapses_iff w v).mp hcol
  have heq_vu : List.PrefixNormalEquiv (1 :: v) (1 :: lowerBandWord w) :=
    List.prefixNormalEquiv_trans (List.prefixNormalEquiv_symm heqv) hcol_wu
  have hlo : (lowerBandWord w).maxOnes m ≤ v.maxOnes m :=
    maxOnes_tail_le_of_isPrefixNormal_equiv h1u_pn heq_vu
      (by rw [lowerBandWord_length (hwlen ▸ hn1), hwlen]; exact hmn)
  have hhi : v.maxOnes m ≤ w.maxOnes m := by
    have h1 := maxOnes_cons_one_mem v (hvlen ▸ hmn)
    have h2 := heqv.2 m (by simp [hwlen]; omega)
    rw [h1w_eq m hm1 hmn] at h2
    omega
  have hsymm := maxOnes_cons_one_ne_iff_symm hvlen hv hm1 hmn
  have h1vm : (1 :: v).maxOnes m = w.maxOnes m := by
    rw [← heqv.2 m (by simp [hwlen]; omega), h1w_eq m hm1 hmn]
  have h1vnm : (1 :: v).maxOnes (n - m + 1) = w.maxOnes (n - m + 1) := by
    rw [← heqv.2 (n - m + 1) (by simp [hwlen]),
      h1w_eq (n - m + 1) (by omega) (by omega)]
  have hnm : n - m + 1 = n + 1 - m := by omega
  rw [hnm] at h1vnm hsymm
  rw [h1vm, h1vnm] at hsymm
  have hiff : v.maxOnes m = w.maxOnes m ↔ v.maxOnes (n + 1 - m) = w.maxOnes (n + 1 - m) := by
    constructor <;> intro he <;> by_contra hne
    · exact (hsymm.mpr (Ne.symm hne)) he.symm
    · exact (hsymm.mp (Ne.symm hne)) he.symm
  exact ⟨hlo, hhi, hiff⟩

/-- For a minimal least representative `w ≠ 0^n` not collapsing with any strictly smaller word,
`u = (1 w[1..n-1])^R` collapses with `w` and satisfies `f_u(i) ≤ f_v(i)`, `σ(u) ≤ σ(v)`, and
`v ≤_{lex} u` for every collapsing least representative `v`. -/
theorem schlauch1 {n : ℕ} {w : List (Fin 2)} (hwlen : w.length = n) (hw : isLeastRep w)
    (hw_ne0 : w ≠ List.replicate n 0)
    (hmin : ∀ v : List (Fin 2), v.length = n → List.Lex (· < ·) v w → ¬ collapses v w) :
    let u := lowerBandWord w
    collapses w u ∧
      (∀ v : List (Fin 2), v.length = n → isLeastRep v → v ≠ u → collapses v w →
        (∀ i, 1 ≤ i → i ≤ n → u.maxOnes i ≤ v.maxOnes i) ∧
          maxOnesSum u ≤ maxOnesSum v ∧ List.WordLexLe v u) := by
  dsimp only
  have h1w : isLeastRep (1 :: w) :=
    isLeastRep_cons_one_of_not_collapses_lt hwlen hw hw_ne0 hmin
  obtain ⟨hn1, h1u_pn, hcol_wu_eq⟩ := lowerBandWord_isPrefixNormal_and_equiv hwlen hw h1w hw_ne0
  have hcol_wu : collapses w (lowerBandWord w) := (collapses_iff w (lowerBandWord w)).mpr hcol_wu_eq
  refine ⟨hcol_wu, fun v hvlen _ _ hvw ↦ ?_⟩
  have heq_vu : List.PrefixNormalEquiv (1 :: v) (1 :: lowerBandWord w) :=
    List.prefixNormalEquiv_trans ((collapses_iff v w).mp hvw)
      ((collapses_iff w (lowerBandWord w)).mp hcol_wu)
  have hle : ∀ i ≤ n, (lowerBandWord w).maxOnes i ≤ v.maxOnes i := fun i hi ↦
    maxOnes_tail_le_of_isPrefixNormal_equiv h1u_pn heq_vu
      (by rw [lowerBandWord_length (hwlen ▸ hn1), hwlen]; exact hi)
  have hsum : maxOnesSum (lowerBandWord w) ≤ maxOnesSum v := by
    rw [maxOnesSum_def, maxOnesSum_def, lowerBandWord_length (hwlen ▸ hn1), hwlen, hvlen]
    exact Finset.sum_le_sum fun i hi ↦ hle i (Finset.mem_Icc.mp hi).2
  have hlex_cons : List.WordLexLe (1 :: v) (1 :: lowerBandWord w) :=
    isPrefixNormal_lexGreatest h1u_pn (List.prefixNormalEquiv_symm heq_vu)
  have hlex : List.WordLexLe v (lowerBandWord w) := by
    rw [List.wordLexLe_iff] at hlex_cons ⊢
    rcases hlex_cons with h | h
    · exact Or.inl (List.cons.inj h).2
    · cases h with
      | rel hlt => exact absurd hlt (lt_irrefl _)
      | cons htail => exact Or.inr htail
  exact ⟨fun i _ hin ↦ hle i hin, hsum, hlex⟩

end SchlauchOne

section SchlauchTwoAndExamples

/-- The set `I` of asymmetric mismatch indices `i ∈ [1, ⌊n/2⌋]` between `f_{w'}` and `f_w`. -/
def asymMismatchSet (n : ℕ) (w w' : List (Fin 2)) : Finset ℕ :=
  (Finset.Icc 1 (n / 2)).filter fun i ↦
    (w'.maxOnes i = w.maxOnes i ∧ w'.maxOnes (n - i + 1) ≠ w.maxOnes (n - i + 1)) ∨
      (w'.maxOnes i ≠ w.maxOnes i ∧ w'.maxOnes (n - i + 1) = w.maxOnes (n - i + 1))

lemma asymMismatchSet_def (n : ℕ) (w w' : List (Fin 2)) :
    asymMismatchSet n w w' = (Finset.Icc 1 (n / 2)).filter fun i ↦
      (w'.maxOnes i = w.maxOnes i ∧ w'.maxOnes (n - i + 1) ≠ w.maxOnes (n - i + 1)) ∨
        (w'.maxOnes i ≠ w.maxOnes i ∧ w'.maxOnes (n - i + 1) = w.maxOnes (n - i + 1)) := by rfl

/-- Counterexample at `n = 5`, `w = 00111`, `w' = 11001`, `I = {2}` showing pair-exclusion
without matching symmetric positions yields target `(1, 2, 2, 3, 3)`, which is realized by the LR
`01011` yet cannot be realized by any word collapsing with `w`. -/
theorem not_schlauch2_counterexample_five :
    let w : List (Fin 2) := [0, 0, 1, 1, 1]
    let w' : List (Fin 2) := [1, 1, 0, 0, 1]
    let w_hat : List (Fin 2) := [0, 1, 0, 1, 1]
    w' = lowerBandWord w ∧ isLeastRep w ∧ isLeastRep (1 :: w) ∧ collapses w w' ∧
      asymMismatchSet 5 w w' = {2} ∧
      isLeastRep w_hat ∧
      (∀ j ∈ Finset.Icc 1 5, j ≠ 4 → w_hat.maxOnes j = w'.maxOnes j) ∧
      w_hat.maxOnes 4 = w'.maxOnes 4 + 1 ∧
      ∀ v ∈ List.wordsOfLength (Fin 2) 5,
        (∀ j ∈ Finset.Icc 1 5, j ≠ 4 → v.maxOnes j = w'.maxOnes j) →
        v.maxOnes 4 = w'.maxOnes 4 + 1 → ¬ collapses v w := by
  dsimp only
  have h0 : ([1, 1, 0, 0, 1] : List (Fin 2)) = lowerBandWord [0, 0, 1, 1, 1] := by
    rw [lowerBandWord_def]
    rfl
  have h1 : isLeastRep ([0, 0, 1, 1, 1] : List (Fin 2)) :=
    isLeastRep_iff_isSuffixNormal.mpr (by decide)
  have h2 : isLeastRep ([1, 0, 0, 1, 1, 1] : List (Fin 2)) :=
    isLeastRep_iff_isSuffixNormal.mpr (by decide)
  have h3 : collapses ([0, 0, 1, 1, 1] : List (Fin 2)) [1, 1, 0, 0, 1] :=
    (collapses_iff _ _).mpr (by decide)
  have h4 : asymMismatchSet 5 [0, 0, 1, 1, 1] [1, 1, 0, 0, 1] = {2} := by
    rw [asymMismatchSet_def]
    decide
  have h5 : isLeastRep ([0, 1, 0, 1, 1] : List (Fin 2)) :=
    isLeastRep_iff_isSuffixNormal.mpr (by decide)
  have h8 : ∀ v ∈ List.wordsOfLength (Fin 2) 5,
      (∀ j ∈ Finset.Icc 1 5, j ≠ 4 → v.maxOnes j = ([1, 1, 0, 0, 1] : List (Fin 2)).maxOnes j) →
      v.maxOnes 4 = ([1, 1, 0, 0, 1] : List (Fin 2)).maxOnes 4 + 1 →
      ¬ collapses v [0, 0, 1, 1, 1] := by
    intro v hv hj h4v hcol
    have hvlen : v.length = 5 := List.mem_wordsOfLength.mp hv
    have h4eq : v.maxOnes 3 = 2 := by
      have := hj 3 (by decide) (by decide)
      have hv3 : ([1, 1, 0, 0, 1] : List (Fin 2)).maxOnes 3 = 2 := by decide
      omega
    have h5eq : v.maxOnes 5 = 3 := by
      have := hj 5 (by decide) (by decide)
      have hv5 : ([1, 1, 0, 0, 1] : List (Fin 2)).maxOnes 5 = 3 := by decide
      omega
    have hcol_3 : (1 :: v).maxOnes 3 = 3 := by
      have h13 := ((collapses_iff v [0, 0, 1, 1, 1]).mp hcol).2 3 (by simp [hvlen])
      have hw3 : ([1, 0, 0, 1, 1, 1] : List (Fin 2)).maxOnes 3 = 3 := by decide
      omega
    have hcol_5 : (1 :: v).maxOnes 5 = 3 := by
      have h15 := ((collapses_iff v [0, 0, 1, 1, 1]).mp hcol).2 5 (by simp [hvlen])
      have hw5 : ([1, 0, 0, 1, 1, 1] : List (Fin 2)).maxOnes 5 = 3 := by decide
      omega
    have hv_cnt : v.count 1 = 3 := by
      have h := List.maxOnes_length v
      rw [hvlen] at h
      omega
    have h1v_pref3 : (1 :: v).prefOnes 3 = 3 := by
      obtain ⟨u, hu, hul, huc⟩ :=
        List.exists_infix_count_eq_maxFactorCount 1 (w := 1 :: v) (k := 3) (by simp [hvlen])
      rw [← List.maxOnes_def, hcol_3] at huc
      rcases (by
        constructor
        · rintro ⟨s, t, hst⟩
          cases s with
          | nil => exact Or.inl ⟨t, hst⟩
          | cons b s' =>
            simp only [List.cons_append, List.cons.injEq] at hst
            exact Or.inr ⟨s', t, hst.2⟩
        · rintro (h | h)
          · exact h.isInfix
          · exact h.trans (List.suffix_cons 1 v).isInfix :
          u <:+: 1 :: v ↔ u <+: 1 :: v ∨ u <:+: v).mp hu with hpref | hin_v
      · obtain ⟨t, ht⟩ := hpref
        have htlen : t.length = 3 := by
          have := congrArg List.length ht
          simp only [List.length_append, List.length_cons, hul, hvlen] at this
          omega
        have htake : u = (1 :: v).take 3 := by
          rw [← ht, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        rw [List.prefOnes_def, List.prefCount_def, ← htake, huc]
      · have hle := List.infix_count_le_maxFactorCount 1 hin_v
        rw [hul, ← List.maxOnes_def, h4eq] at hle
        omega
    have hv_take2 : v.take 2 = [1, 1] := by
      have hp2 : v.prefOnes 2 = 2 := by
        rw [List.prefOnes_def, List.prefCount_def, List.take_succ_cons,
          List.count_cons] at h1v_pref3
        simp only [beq_self_eq_true, ↓reduceIte] at h1v_pref3
        rw [List.prefOnes_def, List.prefCount_def]
        omega
      have hlen2 : (v.take 2).length = 2 := List.length_take_of_le (by omega)
      have hle2 : ∀ i (hi : i < 2), (v.take 2)[i]'(by rw [hlen2]; exact hi) = 1 := by
        intro i hi
        have hi_lt : i < (v.take 2).length := by rw [hlen2]; exact hi
        by_contra hne1
        have h0 : (v.take 2)[i]'hi_lt = 0 := by
          rcases fin2_cases' ((v.take 2)[i]'hi_lt) with h0 | h1'
          · exact h0
          · exact absurd h1' hne1
        have hc : (v.take 2).count 1 ≤ 1 := by
          have hmem : (0 : Fin 2) ∈ v.take 2 := h0 ▸ List.getElem_mem hi_lt
          obtain ⟨s, t, hst⟩ := List.append_of_mem hmem
          have hs : s.length + t.length = 1 := by
            have := congrArg List.length hst
            simp only [List.length_append, List.length_cons, hlen2] at this
            omega
          have hsc : (s ++ 0 :: t).count 1 = s.count 1 + t.count 1 := by
            rw [List.count_append, List.count_cons]
            simp
          have h1s : s.count 1 ≤ s.length := List.count_le_length
          have h1t : t.count 1 ≤ t.length := List.count_le_length
          rw [hst, hsc]
          omega
        rw [List.prefOnes_def, List.prefCount_def] at hp2
        omega
      exact List.ext_getElem (by simp [hlen2]) fun i hi _ ↦ by
        rcases i with _ | _ | _
        · simpa using hle2 0 (by omega)
        · simpa using hle2 1 (by omega)
        · omega
    have hv_drop2_cnt : (v.drop 2).count 1 = 1 := by
      have hsp := List.take_append_drop 2 v
      have := congrArg (List.count (1 : Fin 2)) hsp
      rw [List.count_append, hv_take2] at this
      simp at this
      omega
    have h1v_5_pref : (1 :: v).prefOnes 5 ≤ 3 := by
      have := List.prefOnes_le_maxOnes (w := 1 :: v) (k := 5) (by simp [hvlen])
      omega
    have h4th : v[4]'(by omega) = 1 := by
      by_contra hne1
      have h0 : v[4]'(by omega) = 0 := by
        rcases fin2_cases' (v[4]'(by omega)) with h0 | h1'
        · exact h0
        · exact absurd h1' hne1
      have hv_take4_cnt : (v.take 4).count 1 = 3 := by
        have hdrop : v.drop 4 = [v[4]'(by omega)] := by
          rw [← List.getElem_cons_drop (h := by omega), List.drop_of_length_le (by omega)]
        have hsp := congrArg (List.count (1 : Fin 2)) (List.take_append_drop 4 v)
        rw [List.count_append, hdrop, h0, List.count_singleton] at hsp
        simp only [beq_iff_eq] at hsp
        norm_num at hsp
        omega
      have hp5 : (1 :: v).prefOnes 5 = 4 := by
        rw [List.prefOnes_def, List.prefCount_def, List.take_succ_cons, List.count_cons,
          hv_take4_cnt]
        simp
      omega
    have hv_sub : v.drop 2 = [v[2]'(by omega), v[3]'(by omega), 1] := by
      have hd_len : (v.drop 2).length = 3 := by simp [hvlen]
      refine List.ext_getElem (by simp [hd_len]) fun i hi _ ↦ ?_
      rcases i with _ | _ | _ | _
      · simp
      · simp
      · simp [h4th]
      · omega
    have h1_mid : v[2]'(by omega) = 0 ∧ v[3]'(by omega) = 0 := by
      rw [hv_sub] at hv_drop2_cnt
      simp only [List.count_cons, List.count_nil, beq_iff_eq] at hv_drop2_cnt
      rcases fin2_cases' (v[2]'(by omega)) with h2z | h2o <;>
        rcases fin2_cases' (v[3]'(by omega)) with h3z | h3o <;> simp_all
    have hv_eq : v = [1, 1, 0, 0, 1] := by
      rw [← List.take_append_drop 2 v, hv_take2, hv_sub, h1_mid.1, h1_mid.2]
      rfl
    have h4_bad : ([1, 1, 0, 0, 1] : List (Fin 2)).maxOnes 4 =
        ([1, 1, 0, 0, 1] : List (Fin 2)).maxOnes 4 + 1 := by
      simp [hv_eq] at h4v
    omega
  exact ⟨h0, h1, h2, h3, h4, h5, by decide, by decide, h8⟩

/-- Counterexample at `n = 6`, `w = 001011`, `w' = 101001`, `I = {3}` showing bumping position
`4 = 6 - 3 + 1` yields a non-monotone target (`3` at `k = 4`, `2` at `k = 5`), which no word
`w_hat` of length `6` can satisfy. -/
theorem not_schlauch2_counterexample_six :
    let w : List (Fin 2) := [0, 0, 1, 0, 1, 1]
    let w' : List (Fin 2) := [1, 0, 1, 0, 0, 1]
    w' = lowerBandWord w ∧ isLeastRep w ∧ isLeastRep (1 :: w) ∧ collapses w w' ∧
      asymMismatchSet 6 w w' = {3} ∧
      ¬ ∃ w_hat ∈ List.wordsOfLength (Fin 2) 6,
        (∀ j ∈ Finset.Icc 1 6, j ≠ 4 → w_hat.maxOnes j = w'.maxOnes j) ∧
        w_hat.maxOnes 4 = w'.maxOnes 4 + 1 := by
  dsimp only
  have h0 : ([1, 0, 1, 0, 0, 1] : List (Fin 2)) = lowerBandWord [0, 0, 1, 0, 1, 1] := by
    rw [lowerBandWord_def]
    rfl
  have h1 : isLeastRep ([0, 0, 1, 0, 1, 1] : List (Fin 2)) :=
    isLeastRep_iff_isSuffixNormal.mpr (by decide)
  have h2 : isLeastRep ([1, 0, 0, 1, 0, 1, 1] : List (Fin 2)) :=
    isLeastRep_iff_isSuffixNormal.mpr (by decide)
  have h3 : collapses ([0, 0, 1, 0, 1, 1] : List (Fin 2)) [1, 0, 1, 0, 0, 1] :=
    (collapses_iff _ _).mpr (by decide)
  have h4 : asymMismatchSet 6 [0, 0, 1, 0, 1, 1] [1, 0, 1, 0, 0, 1] = {3} := by
    rw [asymMismatchSet_def]
    decide
  refine ⟨h0, h1, h2, h3, h4, ?_⟩
  rintro ⟨w_hat, hwlen, hj, h4w⟩
  have h5le : w_hat.length = 6 := List.mem_wordsOfLength.mp hwlen
  have hmono : w_hat.maxOnes 4 ≤ w_hat.maxOnes 5 :=
    List.maxFactorCount_mono 1 (by omega) (by omega)
  have h5 := hj 5 (by decide) (by omega)
  have hv4 : ([1, 0, 1, 0, 0, 1] : List (Fin 2)).maxOnes 4 = 2 := by decide
  have hv5 : ([1, 0, 1, 0, 0, 1] : List (Fin 2)).maxOnes 5 = 2 := by decide
  omega

/-- Counterexample showing `\hat{w} ≡ w` alone does not ensure `\hat{w} ↔ w` unless `\hat{w}` is
a least representative: `w = 0011`, `1w` is LR, `w_hat = 1100 ≡ w`, yet `¬ collapses w w_hat`. -/
theorem not_schlauch2_non_lr_counterexample_four :
    let w : List (Fin 2) := [0, 0, 1, 1]
    let w_hat : List (Fin 2) := [1, 1, 0, 0]
    isLeastRep w ∧ isLeastRep (1 :: w) ∧
      List.PrefixNormalEquiv w_hat w ∧ ¬ collapses w w_hat := by
  refine ⟨isLeastRep_iff_isSuffixNormal.mpr (by decide),
    isLeastRep_iff_isSuffixNormal.mpr (by decide), by decide,
    fun h ↦ absurd ((collapses_iff _ _).mp h) (by decide)⟩

/-- Bumped lower-band function obtained from `u = lowerBandWord w` by adding `1` at every
position `k ∈ [1, |w|]` that is the mismatched half of an asymmetric mismatch pair between
`f_u` and `f_w` (i.e. `f_u(k) < f_w(k)` while `f_u(|w| + 1 - k) = f_w(|w| + 1 - k)`). -/
def lowerBandBumped (w : List (Fin 2)) (k : ℕ) : ℕ :=
  let u := lowerBandWord w
  let n := w.length
  if 1 ≤ k ∧ k ≤ n ∧
      u.maxOnes k < w.maxOnes k ∧ u.maxOnes (n + 1 - k) = w.maxOnes (n + 1 - k) then
    u.maxOnes k + 1
  else u.maxOnes k

lemma lowerBandBumped_def (w : List (Fin 2)) (k : ℕ) :
    lowerBandBumped w k =
      if 1 ≤ k ∧ k ≤ w.length ∧
          (lowerBandWord w).maxOnes k < w.maxOnes k ∧
          (lowerBandWord w).maxOnes (w.length + 1 - k) = w.maxOnes (w.length + 1 - k) then
        (lowerBandWord w).maxOnes k + 1
      else (lowerBandWord w).maxOnes k := by rfl

/-- The bumped lower-band function dominates `f_u` pointwise for `u = lowerBandWord w`. -/
theorem lowerBandWord_maxOnes_le_lowerBandBumped (w : List (Fin 2)) (k : ℕ) :
    (lowerBandWord w).maxOnes k ≤ lowerBandBumped w k := by
  rw [lowerBandBumped_def]
  split_ifs <;> omega

/-- Valid bumped lower-band inequality for collapsing least representatives: if `w`, `1 :: w`,
and `v` are least representatives of length `n` with `w ↔ v`, then for every `1 ≤ k ≤ n`,
`f_u(k) ≤ lowerBandBumped w k ≤ f_v(k) ≤ f_w(k)` where `u = lowerBandWord w`. -/
theorem lowerBandBumped_le_of_collapses {n : ℕ} {w v : List (Fin 2)}
    (hwlen : w.length = n) (hvlen : v.length = n)
    (hw : isLeastRep w) (h1w : isLeastRep (1 :: w))
    (hv : isLeastRep v) (hcol : collapses w v)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (lowerBandWord w).maxOnes k ≤ lowerBandBumped w k ∧
      lowerBandBumped w k ≤ v.maxOnes k ∧
      v.maxOnes k ≤ w.maxOnes k := by
  have hk := collapsing_leastRep_band_and_symm hwlen hvlen hw h1w hv hcol hk1 hkn
  refine ⟨lowerBandWord_maxOnes_le_lowerBandBumped w k, ?_, hk.2.1⟩
  rw [lowerBandBumped_def, hwlen]
  split_ifs with hcond
  · rcases hcond with ⟨_, _, hlt, heq_sym⟩
    have hsym := collapsing_leastRep_band_and_symm hwlen hvlen hw h1w hv hcol
      (m := n + 1 - k) (by omega) (by omega)
    have hvnk : v.maxOnes (n + 1 - k) = w.maxOnes (n + 1 - k) := by omega
    have hvk : v.maxOnes k = w.maxOnes k := hk.2.2.mpr hvnk
    omega
  · exact hk.1

/-- Non-degenerate witness (`n = 9`) showing `lowerBandBumped w` strictly improves
`lowerBandWord w` at `k = 7` while bounding a distinct collapsing least representative
`v ≠ w`. -/
theorem lowerBandBumped_strict_witness :
    let w : List (Fin 2) := [0, 0, 1, 0, 1, 0, 0, 1, 1]
    let v : List (Fin 2) := [0, 0, 1, 1, 0, 0, 0, 1, 1]
    w.length = 9 ∧ v.length = 9 ∧ v ≠ w ∧
      isLeastRep w ∧ isLeastRep (1 :: w) ∧ isLeastRep v ∧ collapses w v ∧
      (lowerBandWord w).maxOnes 7 < lowerBandBumped w 7 ∧
      lowerBandBumped w 7 ≤ v.maxOnes 7 ∧ v.maxOnes 7 ≤ w.maxOnes 7 := by
  dsimp only
  have hw : isLeastRep ([0, 0, 1, 0, 1, 0, 0, 1, 1] : List (Fin 2)) :=
    isLeastRep_iff_isSuffixNormal.mpr (by decide)
  have h1w : isLeastRep ([1, 0, 0, 1, 0, 1, 0, 0, 1, 1] : List (Fin 2)) :=
    isLeastRep_iff_isSuffixNormal.mpr (by decide)
  have hv : isLeastRep ([0, 0, 1, 1, 0, 0, 0, 1, 1] : List (Fin 2)) :=
    isLeastRep_iff_isSuffixNormal.mpr (by decide)
  have hcol : collapses ([0, 0, 1, 0, 1, 0, 0, 1, 1] : List (Fin 2))
      [0, 0, 1, 1, 0, 0, 0, 1, 1] :=
    (collapses_iff _ _).mpr (by decide)
  have hstrict :
      (lowerBandWord [0, 0, 1, 0, 1, 0, 0, 1, 1]).maxOnes 7 <
        lowerBandBumped [0, 0, 1, 0, 1, 0, 0, 1, 1] 7 := by
    rw [lowerBandBumped_def, lowerBandWord_def]
    decide
  have hbd := lowerBandBumped_le_of_collapses (n := 9) rfl rfl hw h1w hv hcol
    (k := 7) (by omega) (by omega)
  exact ⟨rfl, rfl, by decide, hw, h1w, hv, hcol, hstrict, hbd.2.1, hbd.2.2⟩

/-- Concrete evaluation witnesses for `palDist` and `palPrefLen`:
`p_d(110011001) = 2`, `p_ℓ(1101) = 2`, and `p_ℓ(01101) = 4`. -/
theorem palDist_and_palPrefLen_examples :
    palDist [1, 1, 0, 0, 1, 1, 0, 0, 1] = 2 ∧
      palPrefLen [1, 1, 0, 1] = 2 ∧
      palPrefLen [0, 1, 1, 0, 1] = 4 := by
  rw [palDist_def, palPrefLen_def, palPrefLen_def]
  simp only [palDist_def]
  decide

end SchlauchTwoAndExamples

section CollapseIndex

/-- Counterexample at `n = 13` showing `2^{⌈p_d(w u)/2⌉} < |[w]_↔|`: `w = 0001000100011` satisfies
`isLeastRep w`, `isLeastRep (1 :: w)`, and `p_d(w ++ lowerBandWord w) = 6`, yet
`2^3 = 8 < 9 ≤ |[w]_↔|`. -/
theorem not_collapsindex_counterexample :
    let w : List (Fin 2) := [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1]
    w.length = 13 ∧ isLeastRep w ∧ isLeastRep (1 :: w) ∧
      palDist (w ++ lowerBandWord w) = 6 ∧
      2 ^ ((palDist (w ++ lowerBandWord w) + 1) / 2) < (collapseClass w).card := by
  dsimp only
  have hsn : ([0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1] : List (Fin 2)).IsSuffixNormal := by
    decide
  have h1sn : ([1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1] : List (Fin 2)).IsSuffixNormal := by
    decide
  have hpd : palDist ([0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1] ++
      lowerBandWord [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1]) = 6 := by
    rw [palDist_def, lowerBandWord_def]
    decide
  let w : List (Fin 2) := [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1]
  let S : Finset (List (Fin 2)) :=
    { [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1],
      [0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1],
      [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1],
      [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1],
      [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1],
      [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1],
      [0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1],
      [0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1],
      [1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1] }
  have hScard : S.card = 9 := by decide
  have hSsub : S ⊆ collapseClass w := by
    intro v hv
    rw [mem_collapseClass]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (collapses_iff w _).mpr (by decide)
  have hle : 9 ≤ (collapseClass w).card := hScard ▸ Finset.card_le_card hSsub
  refine ⟨rfl, isLeastRep_iff_isSuffixNormal.mpr hsn,
    isLeastRep_iff_isSuffixNormal.mpr h1sn, hpd, ?_⟩
  change 2 ^ ((palDist (w ++ lowerBandWord w) + 1) / 2) < (collapseClass w).card
  rw [hpd]
  omega

/-- Half-band discrepancy set `D(w) ⊆ [1, ⌈n/2⌉]` of indices `i` where both `i` and its mirror
`n + 1 - i` lie strictly inside the band `(f_u(·), f_w(·))` for `u = (1 w[1..n-1])^R`. -/
def collapseBandDiff (w : List (Fin 2)) : Finset ℕ :=
  (Finset.Icc 1 ((w.length + 1) / 2)).filter fun i ↦
    (lowerBandWord w).maxOnes i < w.maxOnes i ∧
      (lowerBandWord w).maxOnes (w.length + 1 - i) < w.maxOnes (w.length + 1 - i)

lemma collapseBandDiff_def (w : List (Fin 2)) :
    collapseBandDiff w = (Finset.Icc 1 ((w.length + 1) / 2)).filter fun i ↦
      (lowerBandWord w).maxOnes i < w.maxOnes i ∧
        (lowerBandWord w).maxOnes (w.length + 1 - i) < w.maxOnes (w.length + 1 - i) := by rfl

/-- Repaired collapsing-index bound: if `w` and `1 :: w` are least representatives, the number of
least representatives collapsing with `w` is at most `2 ^ |D(w)|`. -/
theorem collapsindex_lr_repaired {n : ℕ} {w : List (Fin 2)} (hwlen : w.length = n)
    (hw : isLeastRep w) (h1w : isLeastRep (1 :: w)) :
    ((collapseClass w).filter isLeastRep).card ≤ 2 ^ (collapseBandDiff w).card := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · have hnil : w = [] := List.length_eq_zero_iff.mp hwlen
    subst hnil
    have hcard : ((collapseClass ([] : List (Fin 2))).filter isLeastRep).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      rw [Finset.mem_filter, mem_collapseClass, collapses_def] at ha hb
      exact (List.length_eq_zero_iff.mp ha.1.1.symm).trans
        (List.length_eq_zero_iff.mp hb.1.1.symm).symm
    exact hcard.trans Nat.one_le_two_pow
  · have h1w_eq : ∀ m, 1 ≤ m → m ≤ n → (1 :: w).maxOnes m = w.maxOnes m :=
      ((isLeastRep_cons_one_iff hwlen hw).mp h1w).1
    let φ : List (Fin 2) → Finset ℕ := fun v ↦
      (collapseBandDiff w).filter fun i ↦ v.maxOnes i = w.maxOnes i
    have hcard_le : ((collapseClass w).filter isLeastRep).card ≤
        (Finset.powerset (collapseBandDiff w)).card := by
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro v _
        exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
      · intro v₁ hv₁ v₂ hv₂ heqφ
        rw [Finset.mem_coe, Finset.mem_filter, mem_collapseClass] at hv₁ hv₂
        rcases hv₁ with ⟨hcol1, hlr1⟩
        rcases hv₂ with ⟨hcol2, hlr2⟩
        have hv1_len : v₁.length = n := ((collapses_def w v₁).mp hcol1).1.symm.trans hwlen
        have hv2_len : v₂.length = n := ((collapses_def w v₂).mp hcol2).1.symm.trans hwlen
        have hband : ∀ v : List (Fin 2), v.length = n → isLeastRep v → collapses w v →
            ∀ m, 1 ≤ m → m ≤ n →
              (lowerBandWord w).maxOnes m ≤ v.maxOnes m ∧
                v.maxOnes m ≤ w.maxOnes m ∧
                (v.maxOnes m = w.maxOnes m ↔ v.maxOnes (n + 1 - m) = w.maxOnes (n + 1 - m)) :=
          fun _ hvlen hvlr hcolv _ hm1 hmn ↦
            collapsing_leastRep_band_and_symm hwlen hvlen hw h1w hvlr hcolv hm1 hmn
        have heq_pn : List.PrefixNormalEquiv v₁ v₂ := by
          refine ⟨hv1_len.trans hv2_len.symm, fun k hk ↦ ?_⟩
          rw [hv1_len] at hk
          rcases eq_or_ne k 0 with rfl | hk0
          · simp
          · let i := min k (n + 1 - k)
            have hi1 : 1 ≤ i := by dsimp [i]; omega
            have hihalf : i ≤ (n + 1) / 2 := by dsimp [i]; omega
            have hi_le : i ≤ n := by omega
            have hb1 := hband v₁ hv1_len hlr1 hcol1 i hi1 hi_le
            have hb2 := hband v₂ hv2_len hlr2 hcol2 i hi1 hi_le
            have heq_pair : v₁.maxOnes i = v₂.maxOnes i ∧
                v₁.maxOnes (n + 1 - i) = v₂.maxOnes (n + 1 - i) := by
              by_cases hiD : i ∈ collapseBandDiff w
              · have hm1 : i ∈ φ v₁ ↔ i ∈ φ v₂ := by rw [heqφ]
                simp only [φ, Finset.mem_filter, hiD, true_and] at hm1
                have h11 : (1 :: v₁).maxOnes i = w.maxOnes i := by
                  rw [← ((collapses_iff w v₁).mp hcol1).2 i (by simp [hwlen]; omega),
                    h1w_eq i hi1 hi_le]
                have h12 : (1 :: v₂).maxOnes i = w.maxOnes i := by
                  rw [← ((collapses_iff w v₂).mp hcol2).2 i (by simp [hwlen]; omega),
                    h1w_eq i hi1 hi_le]
                have hm_v1 := maxOnes_cons_one_mem v₁ (hv1_len ▸ hi_le)
                have hm_v2 := maxOnes_cons_one_mem v₂ (hv2_len ▸ hi_le)
                have h11n : (1 :: v₁).maxOnes (n + 1 - i) = w.maxOnes (n + 1 - i) := by
                  rw [← ((collapses_iff w v₁).mp hcol1).2 (n + 1 - i) (by simp [hwlen]),
                    h1w_eq (n + 1 - i) (by omega) (by omega)]
                have h12n : (1 :: v₂).maxOnes (n + 1 - i) = w.maxOnes (n + 1 - i) := by
                  rw [← ((collapses_iff w v₂).mp hcol2).2 (n + 1 - i) (by simp [hwlen]),
                    h1w_eq (n + 1 - i) (by omega) (by omega)]
                have hm_v1n := maxOnes_cons_one_mem v₁ (k := n + 1 - i) (by rw [hv1_len]; omega)
                have hm_v2n := maxOnes_cons_one_mem v₂ (k := n + 1 - i) (by rw [hv2_len]; omega)
                have heqi : v₁.maxOnes i = v₂.maxOnes i := by
                  by_cases hvi : v₁.maxOnes i = w.maxOnes i
                  · rw [hvi, (hm1.mp hvi).symm]
                  · have hvi2 : v₂.maxOnes i ≠ w.maxOnes i := fun h ↦ hvi (hm1.mpr h)
                    omega
                have heqni : v₁.maxOnes (n + 1 - i) = v₂.maxOnes (n + 1 - i) := by
                  by_cases hvi : v₁.maxOnes i = w.maxOnes i
                  · rw [hb1.2.2.mp hvi, hb2.2.2.mp (hm1.mp hvi)]
                  · have hvi2 : v₂.maxOnes i ≠ w.maxOnes i := fun h ↦ hvi (hm1.mpr h)
                    have hn1' : v₁.maxOnes (n + 1 - i) ≠ w.maxOnes (n + 1 - i) :=
                      fun h ↦ hvi (hb1.2.2.mpr h)
                    have hn2' : v₂.maxOnes (n + 1 - i) ≠ w.maxOnes (n + 1 - i) :=
                      fun h ↦ hvi2 (hb2.2.2.mpr h)
                    omega
                exact ⟨heqi, heqni⟩
              · rw [collapseBandDiff_def, hwlen, Finset.mem_filter, Finset.mem_Icc] at hiD
                have hcond := not_and.mp (fun h ↦ hiD ⟨⟨hi1, hihalf⟩, h⟩)
                by_cases hli : (lowerBandWord w).maxOnes i < w.maxOnes i
                · have hl_n : ¬ (lowerBandWord w).maxOnes (n + 1 - i) < w.maxOnes (n + 1 - i) :=
                    hcond hli
                  have hbn1 := hband v₁ hv1_len hlr1 hcol1 (n + 1 - i) (by omega) (by omega)
                  have hbn2 := hband v₂ hv2_len hlr2 hcol2 (n + 1 - i) (by omega) (by omega)
                  have h1_n : v₁.maxOnes (n + 1 - i) = w.maxOnes (n + 1 - i) := by omega
                  have h2_n : v₂.maxOnes (n + 1 - i) = w.maxOnes (n + 1 - i) := by omega
                  exact ⟨(hb1.2.2.mpr h1_n).trans (hb2.2.2.mpr h2_n).symm, h1_n.trans h2_n.symm⟩
                · have h1_i : v₁.maxOnes i = w.maxOnes i := by omega
                  have h2_i : v₂.maxOnes i = w.maxOnes i := by omega
                  exact ⟨h1_i.trans h2_i.symm, (hb1.2.2.mp h1_i).trans (hb2.2.2.mp h2_i).symm⟩
            rcases Nat.le_total k (n + 1 - k) with hle_k | hge_k
            · have hki : i = k := min_eq_left hle_k
              rw [← hki]
              exact heq_pair.1
            · have hki : n + 1 - i = k := by
                have hmin : i = n + 1 - k := min_eq_right hge_k
                rw [hmin]
                omega
              rw [← hki]
              exact heq_pair.2
        exact eq_of_isLeastRep_of_pnEquiv hlr1 hlr2 heq_pn
    exact hcard_le.trans_eq (Finset.card_powerset (collapseBandDiff w))

end CollapseIndex

end Papers.arxiv_1905_11847
