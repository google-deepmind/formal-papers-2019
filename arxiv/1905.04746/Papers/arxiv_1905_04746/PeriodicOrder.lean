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

public import Papers.arxiv_1905_04746.Basic
public import Papers.arxiv_1905_04746.WordPowers

/-!
# Periodic-Word Comparisons, Lyndon Commutation, and Truncated Inequalities

This module develops the Section 3 periodic-word comparison infrastructure for generalized Lyndon
factorizations over an arbitrary alphabet `α` (in Lean with standard axioms): the four-way
equivalence comparing $\omega$-powers $u^\omega$, $v^\omega$, $(uv)^\omega$, and $(vu)^\omega$
along with generalized Lyndon suffix inequalities (Lemma 1 ), commutation with
generalized Lyndon words and $\omega$-power injectivity (Corollary 1 ), truncated
fractional-power prefix compatibility from two-sided inequalities (Lemma 3 ), and
comparisons between $u^\omega$ and $uv$ for right-infinite words $v$ (Lemma 4 ).

## Main declarations (in `namespace Papers.arxiv_1905_04746`)

- `periodicWord_lt_iff_append_periodicWord_lt`, `periodicWord_lt_iff_lt_append_periodicWord`,
  `periodicWord_lt_iff_append_periodicWord_lt_swap`, `periodicWord_lt_iff_genLexLt_append`,
  `periodicWord_lt_tfae`, `periodicWord_le_tfae`, `periodicWord_lt_suffix_of_isGenLyndon`,
  `periodicWord_le_of_isSuffix_of_isGenLyndon`,
  `not_isProperSuffix_of_periodicWord_ge_of_isGenLyndon`,
  `isGenLyndon_iff_forall_suffix_periodicWord_gt`:
  four-way periodic comparison equivalences and generalized Lyndon suffix inequalities.
- `isPowerOf_of_isGenLyndon_of_commute`, `eq_of_isGenLyndon_of_periodicWord_eq`:
  commutation with finite generalized Lyndon words and uniqueness of $\omega$-powers.
- `infPrefixCompat_periodicWord_of_infPrefixLe_of_prefixLe`,
  `infPrefixCompat_periodicWord_of_finPrefixLeInf_of_prefixLe`:
  two-sided truncated inequalities $u^\omega \lesssim v \lesssim u^n v$ (and dual) imply
  $v \sim u^\omega$.
- `periodicWord_eq_iff_infPrepend_eq`, `periodicWord_lt_iff_infPrepend_lt`,
  `periodicWord_gt_iff_infPrepend_gt`, `periodicWord_le_iff_infPrepend_le`,
  `periodicWord_ge_iff_infPrepend_ge`:
  comparison of $u^\omega$ and $uv$ against right-infinite words $v$.

## Source correspondence

Corresponds to `main.tex` Section 3:
- `main.tex:94–97`: `periodicWord_lt_tfae`, `periodicWord_le_tfae`,
  and suffix lemmas.
- `main.tex:105–110`: `isPowerOf_of_isGenLyndon_of_commute`,
  `eq_of_isGenLyndon_of_periodicWord_eq`.
- `main.tex:112–119`: `infPrefixCompat_periodicWord_of_infPrefixLe_of_prefixLe`,
  `infPrefixCompat_periodicWord_of_finPrefixLeInf_of_prefixLe`.
- `main.tex:149–158`: `periodicWord_eq_iff_infPrepend_eq`,
  `periodicWord_lt_iff_infPrepend_lt`, `periodicWord_gt_iff_infPrepend_gt`,
  `periodicWord_le_iff_infPrepend_le`, `periodicWord_ge_iff_infPrepend_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1905_04746

/-! ### 1. Periodic-Power Comparison Equivalences and Generalized Lyndon Suffixes -/

section OmegaPowComparisons
variable {α : Type*}

private lemma infGenLexLt_iff_posLt_of_agree {ord : ℕ → LinearOrder α} {x y : ℕ → α} {k : ℕ}
    (hpref : ∀ j < k, x j = y j) (hne : x k ≠ y k) :
    InfiniteWord.InfGenLexLt ord x y ↔ List.posLt ord k (x k) (y k) := by
  have hp : List.infPrefix x k = List.infPrefix y k := by
    refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
    rw [List.getElem_infPrefix, List.getElem_infPrefix]
    exact hpref j (by simpa only [List.length_infPrefix] using hj₁)
  rw [InfiniteWord.infGenLexLt_iff]
  refine ⟨fun ⟨k', hp', hlt'⟩ ↦ ?_, fun hlt ↦ ⟨k, hp, hlt⟩⟩
  rcases lt_trichotomy k' k with hklt | rfl | hkgt
  · exact absurd (hpref k' hklt) (List.posLt_ne hlt')
  · exact hlt'
  · have hg := congrArg (fun l ↦ l[k]?) hp'
    simp only [List.getElem?_infPrefix, hkgt, ↓reduceIte, Option.some.injEq] at hg
    exact absurd hg hne

private lemma periodicWord_append_eq_of_eq {u v : List α} (hu : u ≠ []) (hv : v ≠ [])
    (heq : List.periodicWord u hu = List.periodicWord v hv) :
    List.periodicWord (u ++ v) (List.append_ne_nil_of_left_ne_nil hu v) =
      List.periodicWord u hu := by
  have hcomm : u ++ v = v ++ u := (periodicWord_eq_iff_commute hu hv).mp heq
  refine (periodicWord_eq_iff_commute (List.append_ne_nil_of_left_ne_nil hu v) hu).mpr ?_
  calc
    (u ++ v) ++ u = u ++ (v ++ u) := List.append_assoc u v u
    _ = u ++ (u ++ v) := by rw [hcomm]

/-- For nonempty finite words `u` and `v`, $u^\omega < v^\omega$ holds if and only if
$(uv)^\omega < v^\omega$. -/
theorem periodicWord_lt_iff_append_periodicWord_lt (ord : ℕ → LinearOrder α) {u v : List α}
    (hu : u ≠ []) (hv : v ≠ []) :
    InfiniteWord.InfGenLexLt ord (List.periodicWord u hu) (List.periodicWord v hv) ↔
      InfiniteWord.InfGenLexLt ord
        (List.periodicWord (u ++ v) (List.append_ne_nil_of_left_ne_nil hu v))
        (List.periodicWord v hv) := by
  by_cases heq : List.periodicWord u hu = List.periodicWord v hv
  · rw [periodicWord_append_eq_of_eq hu hv heq]
  · obtain ⟨k, _, hk_min, hk_ne, huv, _⟩ := exists_first_diff_periodicWord hu hv heq
    have hp_uv : ∀ j < k,
        List.periodicWord (u ++ v) (List.append_ne_nil_of_left_ne_nil hu v) j =
          List.periodicWord v hv j :=
      fun j hj ↦ (huv j hj.le).trans (hk_min j hj)
    have hne_uv :
        List.periodicWord (u ++ v) (List.append_ne_nil_of_left_ne_nil hu v) k ≠
          List.periodicWord v hv k :=
      (huv k le_rfl).symm ▸ hk_ne
    rw [infGenLexLt_iff_posLt_of_agree hk_min hk_ne,
      infGenLexLt_iff_posLt_of_agree hp_uv hne_uv, huv k le_rfl]

/-- For nonempty finite words `u` and `v`, $u^\omega < v^\omega$ holds if and only if
$u^\omega < (vu)^\omega$. -/
theorem periodicWord_lt_iff_lt_append_periodicWord (ord : ℕ → LinearOrder α) {u v : List α}
    (hu : u ≠ []) (hv : v ≠ []) :
    InfiniteWord.InfGenLexLt ord (List.periodicWord u hu) (List.periodicWord v hv) ↔
      InfiniteWord.InfGenLexLt ord (List.periodicWord u hu)
        (List.periodicWord (v ++ u) (List.append_ne_nil_of_left_ne_nil hv u)) := by
  simpa only [infGenLexLt_dualGenOrder_iff] using
    periodicWord_lt_iff_append_periodicWord_lt (List.dualGenOrder ord) hv hu

/-- For nonempty finite words `u` and `v`, $u^\omega < v^\omega$ holds if and only if
$(uv)^\omega < (vu)^\omega$. -/
theorem periodicWord_lt_iff_append_periodicWord_lt_swap (ord : ℕ → LinearOrder α) {u v : List α}
    (hu : u ≠ []) (hv : v ≠ []) :
    InfiniteWord.InfGenLexLt ord (List.periodicWord u hu) (List.periodicWord v hv) ↔
      InfiniteWord.InfGenLexLt ord
        (List.periodicWord (u ++ v) (List.append_ne_nil_of_left_ne_nil hu v))
        (List.periodicWord (v ++ u) (List.append_ne_nil_of_left_ne_nil hv u)) := by
  by_cases heq : List.periodicWord u hu = List.periodicWord v hv
  · rw [periodicWord_append_eq_of_eq hu hv heq, periodicWord_append_eq_of_eq hv hu heq.symm, heq]
  · obtain ⟨k, _, hk_min, hk_ne, huv, hvu⟩ := exists_first_diff_periodicWord hu hv heq
    have hp_swap : ∀ j < k,
        List.periodicWord (u ++ v) (List.append_ne_nil_of_left_ne_nil hu v) j =
          List.periodicWord (v ++ u) (List.append_ne_nil_of_left_ne_nil hv u) j :=
      fun j hj ↦ (huv j hj.le).trans ((hk_min j hj).trans (hvu j hj.le).symm)
    have hne_swap :
        List.periodicWord (u ++ v) (List.append_ne_nil_of_left_ne_nil hu v) k ≠
          List.periodicWord (v ++ u) (List.append_ne_nil_of_left_ne_nil hv u) k := by
      rw [huv k le_rfl, hvu k le_rfl]; exact hk_ne
    rw [infGenLexLt_iff_posLt_of_agree hk_min hk_ne,
      infGenLexLt_iff_posLt_of_agree hp_swap hne_swap, huv k le_rfl, hvu k le_rfl]

/-- For nonempty finite words `u` and `v`, $u^\omega < v^\omega$ holds if and only if
$uv < vu$. -/
theorem periodicWord_lt_iff_genLexLt_append (ord : ℕ → LinearOrder α) {u v : List α}
    (hu : u ≠ []) (hv : v ≠ []) :
    InfiniteWord.InfGenLexLt ord (List.periodicWord u hu) (List.periodicWord v hv) ↔
      List.GenLexLt ord (u ++ v) (v ++ u) := by
  have hlen : (u ++ v).length = (v ++ u).length := by simp [Nat.add_comm]
  rw [genLexLt_iff_infGenLexLt_periodicWord_of_length_eq
    (List.append_ne_nil_of_left_ne_nil hu v) (List.append_ne_nil_of_left_ne_nil hv u) hlen]
  exact periodicWord_lt_iff_append_periodicWord_lt_swap ord hu hv

/-- Four-way equivalence of strict periodic comparisons for nonempty finite words `u` and `v`:
$u^\omega < v^\omega$, $(uv)^\omega < v^\omega$, $u^\omega < (vu)^\omega$, and
$(uv)^\omega < (vu)^\omega$. -/
theorem periodicWord_lt_tfae (ord : ℕ → LinearOrder α) {u v : List α}
    (hu : u ≠ []) (hv : v ≠ []) :
    List.TFAE
      [InfiniteWord.InfGenLexLt ord (List.periodicWord u hu) (List.periodicWord v hv),
       InfiniteWord.InfGenLexLt ord
         (List.periodicWord (u ++ v) (List.append_ne_nil_of_left_ne_nil hu v))
         (List.periodicWord v hv),
       InfiniteWord.InfGenLexLt ord (List.periodicWord u hu)
         (List.periodicWord (v ++ u) (List.append_ne_nil_of_left_ne_nil hv u)),
       InfiniteWord.InfGenLexLt ord
         (List.periodicWord (u ++ v) (List.append_ne_nil_of_left_ne_nil hu v))
         (List.periodicWord (v ++ u) (List.append_ne_nil_of_left_ne_nil hv u))] := by
  tfae_have 1 ↔ 2 := periodicWord_lt_iff_append_periodicWord_lt ord hu hv
  tfae_have 1 ↔ 3 := periodicWord_lt_iff_lt_append_periodicWord ord hu hv
  tfae_have 1 ↔ 4 := periodicWord_lt_iff_append_periodicWord_lt_swap ord hu hv
  tfae_finish

/-- Weak periodic-comparison equivalence: $u^\omega \le v^\omega \iff (uv)^\omega \le v^\omega$. -/
theorem periodicWord_le_iff_append_periodicWord_le (ord : ℕ → LinearOrder α) {u v : List α}
    (hu : u ≠ []) (hv : v ≠ []) :
    InfiniteWord.InfGenLexLe ord (List.periodicWord u hu) (List.periodicWord v hv) ↔
      InfiniteWord.InfGenLexLe ord
        (List.periodicWord (u ++ v) (List.append_ne_nil_of_left_ne_nil hu v))
        (List.periodicWord v hv) := by
  rw [← InfiniteWord.not_infGenLexLt_iff, ← InfiniteWord.not_infGenLexLt_iff]
  exact not_congr (periodicWord_lt_iff_lt_append_periodicWord ord hv hu)

/-- Weak periodic-comparison equivalence: $u^\omega \le v^\omega \iff u^\omega \le (vu)^\omega$. -/
theorem periodicWord_le_iff_le_append_periodicWord (ord : ℕ → LinearOrder α) {u v : List α}
    (hu : u ≠ []) (hv : v ≠ []) :
    InfiniteWord.InfGenLexLe ord (List.periodicWord u hu) (List.periodicWord v hv) ↔
      InfiniteWord.InfGenLexLe ord (List.periodicWord u hu)
        (List.periodicWord (v ++ u) (List.append_ne_nil_of_left_ne_nil hv u)) := by
  rw [← InfiniteWord.not_infGenLexLt_iff, ← InfiniteWord.not_infGenLexLt_iff]
  exact not_congr (periodicWord_lt_iff_append_periodicWord_lt ord hv hu)

/-- Weak periodic-comparison equivalence:
$u^\omega \le v^\omega \iff (uv)^\omega \le (vu)^\omega$. -/
theorem periodicWord_le_iff_append_periodicWord_le_swap (ord : ℕ → LinearOrder α) {u v : List α}
    (hu : u ≠ []) (hv : v ≠ []) :
    InfiniteWord.InfGenLexLe ord (List.periodicWord u hu) (List.periodicWord v hv) ↔
      InfiniteWord.InfGenLexLe ord
        (List.periodicWord (u ++ v) (List.append_ne_nil_of_left_ne_nil hu v))
        (List.periodicWord (v ++ u) (List.append_ne_nil_of_left_ne_nil hv u)) := by
  rw [← InfiniteWord.not_infGenLexLt_iff, ← InfiniteWord.not_infGenLexLt_iff]
  exact not_congr (periodicWord_lt_iff_append_periodicWord_lt_swap ord hv hu)

/-- Weak periodic-comparison equivalence: $u^\omega \le v^\omega \iff uv \le vu$. -/
theorem periodicWord_le_iff_genLexLe_append (ord : ℕ → LinearOrder α) {u v : List α}
    (hu : u ≠ []) (hv : v ≠ []) :
    InfiniteWord.InfGenLexLe ord (List.periodicWord u hu) (List.periodicWord v hv) ↔
      List.GenLexLe ord (u ++ v) (v ++ u) := by
  rw [← InfiniteWord.not_infGenLexLt_iff, ← List.not_genLexLt_iff]
  exact not_congr (periodicWord_lt_iff_genLexLt_append ord hv hu)

/-- Four-way equivalence of weak periodic comparisons for nonempty finite words `u` and `v`. -/
theorem periodicWord_le_tfae (ord : ℕ → LinearOrder α) {u v : List α}
    (hu : u ≠ []) (hv : v ≠ []) :
    List.TFAE
      [InfiniteWord.InfGenLexLe ord (List.periodicWord u hu) (List.periodicWord v hv),
       InfiniteWord.InfGenLexLe ord
         (List.periodicWord (u ++ v) (List.append_ne_nil_of_left_ne_nil hu v))
         (List.periodicWord v hv),
       InfiniteWord.InfGenLexLe ord (List.periodicWord u hu)
         (List.periodicWord (v ++ u) (List.append_ne_nil_of_left_ne_nil hv u)),
       InfiniteWord.InfGenLexLe ord
         (List.periodicWord (u ++ v) (List.append_ne_nil_of_left_ne_nil hu v))
         (List.periodicWord (v ++ u) (List.append_ne_nil_of_left_ne_nil hv u))] := by
  tfae_have 1 ↔ 2 := periodicWord_le_iff_append_periodicWord_le ord hu hv
  tfae_have 1 ↔ 3 := periodicWord_le_iff_le_append_periodicWord ord hu hv
  tfae_have 1 ↔ 4 := periodicWord_le_iff_append_periodicWord_le_swap ord hu hv
  tfae_finish

/-- For any nontrivial factorization `w = u ++ v` of a finite generalized Lyndon word `w`,
$w^\omega < v^\omega$. -/
theorem periodicWord_lt_suffix_of_isGenLyndon {ord : ℕ → LinearOrder α} {w u v : List α}
    (hw : List.IsGenLyndon ord w) (hu : u ≠ []) (hv : v ≠ []) (hsplit : w = u ++ v) :
    InfiniteWord.InfGenLexLt ord (List.periodicWord w hw.ne_nil) (List.periodicWord v hv) := by
  have hlt : List.GenLexLt ord (u ++ v) (v ++ u) :=
    (List.isGenLyndon_iff.mp hw).2 u v hu hv hsplit
  have huv : InfiniteWord.InfGenLexLt ord
      (List.periodicWord (u ++ v) (List.append_ne_nil_of_left_ne_nil hu v))
      (List.periodicWord v hv) :=
    (periodicWord_lt_iff_append_periodicWord_lt ord hu hv).mp
      ((periodicWord_lt_iff_genLexLt_append ord hu hv).mpr hlt)
  rwa [periodicWord_congr hsplit.symm _ hw.ne_nil] at huv

/-- For any nontrivial factorization `w = u ++ v` of a finite generalized Lyndon word `w`,
$u^\omega < v^\omega$. -/
theorem prefix_periodicWord_lt_suffix_of_isGenLyndon {ord : ℕ → LinearOrder α} {w u v : List α}
    (hw : List.IsGenLyndon ord w) (hu : u ≠ []) (hv : v ≠ []) (hsplit : w = u ++ v) :
    InfiniteWord.InfGenLexLt ord (List.periodicWord u hu) (List.periodicWord v hv) :=
  (periodicWord_lt_iff_genLexLt_append ord hu hv).mpr
    ((List.isGenLyndon_iff.mp hw).2 u v hu hv hsplit)

/-- For any nontrivial factorization `w = u ++ v` of a finite generalized Lyndon word `w`,
$u^\omega < (vu)^\omega$. -/
theorem prefix_periodicWord_lt_rotate_of_isGenLyndon {ord : ℕ → LinearOrder α} {w u v : List α}
    (hw : List.IsGenLyndon ord w) (hu : u ≠ []) (hv : v ≠ []) (hsplit : w = u ++ v) :
    InfiniteWord.InfGenLexLt ord (List.periodicWord u hu)
      (List.periodicWord (v ++ u) (List.append_ne_nil_of_left_ne_nil hv u)) :=
  (periodicWord_lt_iff_lt_append_periodicWord ord hu hv).mp
    (prefix_periodicWord_lt_suffix_of_isGenLyndon hw hu hv hsplit)

/-- Every prefix `u <+: w` of a nonempty finite word `w` satisfies
`InfPrefixCompat u (List.periodicWord w hw)` ($u \sim w^\omega$). -/
theorem infPrefixCompat_periodicWord_of_isPrefix {w u : List α} (hw : w ≠ []) (hpref : u <+: w) :
    InfPrefixCompat u (List.periodicWord w hw) := by
  rw [infPrefixCompat_iff, infPrefix_periodicWord_of_le w hw hpref.length_le]
  exact (List.prefix_iff_eq_take.mp hpref).symm

/-- Under the alternating (Galois) order on `Fin 2`, `[0, 1]` is generalized Lyndon and `[0]` is a
proper nonempty prefix, yet `([0, 1])^ω < ([0])^ω` (showing that $u^\omega \le w^\omega$ does not
hold in general for prefixes $u$ of generalized Lyndon words $w$). -/
theorem periodicWord_lt_prefix_altLexOrder_zero_one :
    List.IsGenLyndon List.altLexOrder ([0, 1] : List (Fin 2)) ∧
      ([0] : List (Fin 2)) <+: [0, 1] ∧
      InfiniteWord.InfGenLexLt List.altLexOrder
        (List.periodicWord ([0, 1] : List (Fin 2)) (by simp))
        (List.periodicWord ([0] : List (Fin 2)) (by simp)) := by
  refine ⟨by decide, ⟨[1], rfl⟩, InfiniteWord.infGenLexLt_iff.mpr ⟨1, ?_, ?_⟩⟩
  · refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; rfl
  · rw [List.posLt_altLexOrder_odd rfl]
    change (0 : Fin 2) < 1
    decide

/-- Characterization of finite generalized Lyndon words via $\omega$-powers of proper nonempty
suffixes: a nonempty word `w` is generalized Lyndon if and only if $w^\omega < v^\omega$ for every
nontrivial decomposition `w = u ++ v`. -/
theorem isGenLyndon_iff_forall_suffix_periodicWord_gt {ord : ℕ → LinearOrder α} {w : List α}
    (hw : w ≠ []) :
    List.IsGenLyndon ord w ↔
      ∀ u v : List α, u ≠ [] → (hv : v ≠ []) → w = u ++ v →
        InfiniteWord.InfGenLexLt ord (List.periodicWord w hw) (List.periodicWord v hv) := by
  rw [List.isGenLyndon_iff, and_iff_right hw]
  refine ⟨fun h u v hu hv hsplit ↦
      periodicWord_lt_suffix_of_isGenLyndon (List.isGenLyndon_iff.mpr ⟨hw, h⟩) hu hv hsplit,
    fun h u v hu hv hsplit ↦ ?_⟩
  have hlt := h u v hu hv hsplit
  rw [periodicWord_congr hsplit hw (List.append_ne_nil_of_left_ne_nil hu v)] at hlt
  exact (periodicWord_lt_iff_genLexLt_append ord hu hv).mp
    ((periodicWord_lt_iff_append_periodicWord_lt ord hu hv).mpr hlt)

/-- For any nonempty suffix `v <:+ w` of a finite generalized Lyndon word `w`,
$w^\omega \le v^\omega$. -/
theorem periodicWord_le_of_isSuffix_of_isGenLyndon {ord : ℕ → LinearOrder α} {w v : List α}
    (hw : List.IsGenLyndon ord w) (hv : v ≠ []) (hsuf : v <:+ w) :
    InfiniteWord.InfGenLexLe ord (List.periodicWord w hw.ne_nil) (List.periodicWord v hv) := by
  rcases hsuf with ⟨u, hsplit⟩
  by_cases hu : u = []
  · subst hu; simp only [List.nil_append] at hsplit
    exact InfiniteWord.infGenLexLe_iff.mpr (Or.inl (periodicWord_congr hsplit.symm hw.ne_nil hv))
  · exact infGenLexLt_infGenLexLe (periodicWord_lt_suffix_of_isGenLyndon hw hu hv hsplit.symm)

/-- Every proper nonempty suffix `v <:+ w` (`v ≠ w`) of a finite generalized Lyndon word `w`
satisfies $w^\omega < v^\omega$. -/
theorem periodicWord_lt_of_isSuffix_of_ne_of_isGenLyndon {ord : ℕ → LinearOrder α} {w v : List α}
    (hw : List.IsGenLyndon ord w) (hv : v ≠ []) (hsuf : v <:+ w) (hne : v ≠ w) :
    InfiniteWord.InfGenLexLt ord (List.periodicWord w hw.ne_nil) (List.periodicWord v hv) := by
  rcases hsuf with ⟨u, hsplit⟩
  have hu : u ≠ [] := by
    rintro rfl; simp only [List.nil_append] at hsplit; exact hne hsplit
  exact periodicWord_lt_suffix_of_isGenLyndon hw hu hv hsplit.symm

/-- If `v` is a nonempty suffix of a finite generalized Lyndon word `w` with
$v^\omega \le w^\omega$, then `v = w`. -/
theorem not_isProperSuffix_of_periodicWord_ge_of_isGenLyndon {ord : ℕ → LinearOrder α}
    {w v : List α} (hw : List.IsGenLyndon ord w) (hv : v ≠ []) (hsuf : v <:+ w)
    (hge : InfiniteWord.InfGenLexLe ord (List.periodicWord v hv)
      (List.periodicWord w hw.ne_nil)) :
    v = w := by
  by_contra hne
  exact InfiniteWord.not_infGenLexLt_iff.mpr hge
    (periodicWord_lt_of_isSuffix_of_ne_of_isGenLyndon hw hv hsuf hne)

/-- If `v` is a nonempty suffix of a finite generalized Lyndon word `w` with
$v^\omega = w^\omega$, then `v = w`. -/
theorem eq_of_isSuffix_of_periodicWord_eq_of_isGenLyndon {ord : ℕ → LinearOrder α}
    {w v : List α} (hw : List.IsGenLyndon ord w) (hv : v ≠ []) (hsuf : v <:+ w)
    (heq : List.periodicWord v hv = List.periodicWord w hw.ne_nil) : v = w :=
  not_isProperSuffix_of_periodicWord_ge_of_isGenLyndon hw hv hsuf
    (InfiniteWord.infGenLexLe_iff.mpr (Or.inl heq))

end OmegaPowComparisons

/-! ### 2. Commutation with Finite Generalized Lyndon Words -/

section LyndonCommutation
variable {α : Type*}

/-- If a finite generalized Lyndon word `u` commutes with a finite word `v` (`u ++ v = v ++ u`),
then `v` is a power of `u`. -/
theorem isPowerOf_of_isGenLyndon_of_commute {ord : ℕ → LinearOrder α} {u v : List α}
    (hu : List.IsGenLyndon ord u) (hcomm : u ++ v = v ++ u) : IsPowerOf v u :=
  isPowerOf_of_isPrimitive_of_commute hu.isPrimitive hcomm

/-- If a finite generalized Lyndon word `u` commutes with a nonempty finite word `v ≠ u`, then `v`
is a proper power of `u` (`v = u.wordPow k` with `2 ≤ k`). -/
theorem isProperPowerOf_of_isGenLyndon_of_commute_of_ne {ord : ℕ → LinearOrder α}
    {u v : List α} (hu : List.IsGenLyndon ord u) (hv : v ≠ []) (hvu : v ≠ u)
    (hcomm : u ++ v = v ++ u) : IsProperPowerOf v u := by
  obtain ⟨k, hk⟩ := isPowerOf_iff.mp (isPowerOf_of_isGenLyndon_of_commute hu hcomm)
  rcases k with _ | _ | k'
  · rw [List.wordPow_zero] at hk; exact absurd hk hv
  · rw [List.wordPow_one] at hk; exact absurd hk hvu
  · exact isProperPowerOf_iff.mpr ⟨k' + 2, by omega, hk⟩

/-- Two finite generalized Lyndon words with equal $\omega$-powers are equal. -/
theorem eq_of_isGenLyndon_of_periodicWord_eq {ord : ℕ → LinearOrder α} {u v : List α}
    (hu : List.IsGenLyndon ord u) (hv : List.IsGenLyndon ord v)
    (heq : List.periodicWord u hu.ne_nil = List.periodicWord v hv.ne_nil) : u = v :=
  eq_of_isPrimitive_of_periodicWord_eq hu.isPrimitive hv.isPrimitive heq

/-- For finite generalized Lyndon words `u` and `v`, $u^\omega = v^\omega \iff u = v$. -/
theorem periodicWord_eq_periodicWord_iff_of_isGenLyndon {ord : ℕ → LinearOrder α}
    {u v : List α} (hu : List.IsGenLyndon ord u) (hv : List.IsGenLyndon ord v) :
    List.periodicWord u hu.ne_nil = List.periodicWord v hv.ne_nil ↔ u = v :=
  ⟨eq_of_isGenLyndon_of_periodicWord_eq hu hv,
    fun h ↦ periodicWord_congr h hu.ne_nil hv.ne_nil⟩

end LyndonCommutation

/-! ### 3. Two-Sided Truncated Inequalities and Fractional-Power Compatibility -/

section TruncatedSandwich
variable {α : Type*}

/-- Equal-length weak generalized lexicographic inequality is preserved by taking any
length-`L` prefix. -/
theorem genLexLe_take_of_length_eq {ord : ℕ → LinearOrder α} {x y : List α}
    (hlen : x.length = y.length) (hxy : List.GenLexLe ord x y) (L : ℕ) :
    List.GenLexLe ord (x.take L) (y.take L) := by
  rcases List.genLexLe_iff.mp hxy with rfl | hlt
  · exact List.genLexLe_refl ord _
  · obtain ⟨k, hx, hy, htk, hab⟩ := (List.genLexLt_iff_exists_index_of_length_eq hlen).mp hlt
    by_cases hkL : k < L
    · refine List.genLexLe_iff.mpr
        (Or.inr ((List.genLexLt_iff_exists_index_of_length_eq (by simp [hlen])).mpr ?_))
      refine ⟨k, by simp [hkL, hx], by simp [hkL, hy], ?_,
        by simpa only [List.getElem_take] using hab⟩
      rw [List.take_take, List.take_take, Nat.min_eq_left hkL.le]
      exact htk
    · have hLk : L ≤ k := Nat.not_lt.mp hkL
      have ht := congrArg (List.take L) htk
      rw [List.take_take, List.take_take, Nat.min_eq_left hLk] at ht
      exact List.genLexLe_iff.mpr (Or.inl ht)

/-- Truncated finite-word inequality `PrefixLe ord x y` restricts to length-`L` prefixes whenever
`L ≤ x.length` and `L ≤ y.length`. -/
theorem PrefixLe.genLexLe_take {ord : ℕ → LinearOrder α} {x y : List α}
    (h : PrefixLe ord x y) {L : ℕ} (hx : L ≤ x.length) (hy : L ≤ y.length) :
    List.GenLexLe ord (x.take L) (y.take L) := by
  have hmin : L ≤ min x.length y.length := le_min hx hy
  have ht := genLexLe_take_of_length_eq (by simp) (prefixLe_iff.mp h) L
  rwa [List.take_take, List.take_take, Nat.min_eq_left hmin] at ht

/-- Truncated infinite-to-finite inequality `InfPrefixLe ord w v` restricts to length-`L` prefixes
for every `L ≤ v.length`. -/
theorem InfPrefixLe.genLexLe_take {ord : ℕ → LinearOrder α} {w : ℕ → α} {v : List α}
    (h : InfPrefixLe ord w v) {L : ℕ} (hL : L ≤ v.length) :
    List.GenLexLe ord (List.infPrefix w L) (v.take L) := by
  have ht := genLexLe_take_of_length_eq (List.length_infPrefix w v.length) (infPrefixLe_iff.mp h) L
  rwa [List.infPrefix_take, Nat.min_eq_left hL] at ht

/-- Truncated finite-to-infinite inequality `FinPrefixLeInf ord v w` restricts to length-`L`
prefixes for every `L ≤ v.length`. -/
theorem FinPrefixLeInf.genLexLe_take {ord : ℕ → LinearOrder α} {v : List α} {w : ℕ → α}
    (h : FinPrefixLeInf ord v w) {L : ℕ} (hL : L ≤ v.length) :
    List.GenLexLe ord (v.take L) (List.infPrefix w L) := by
  have ht :=
    genLexLe_take_of_length_eq (List.length_infPrefix w v.length).symm (finPrefixLeInf_iff.mp h) L
  rwa [List.infPrefix_take, Nat.min_eq_left hL] at ht

/-- If a nonempty finite word `u` and a finite word `v` satisfy $u^\omega \lesssim v \lesssim u^n v$
for some `1 ≤ n`, then $v \sim u^\omega$ (`InfPrefixCompat v (List.periodicWord u hu)`). -/
theorem infPrefixCompat_periodicWord_of_infPrefixLe_of_prefixLe {ord : ℕ → LinearOrder α}
    {u v : List α} (hu : u ≠ []) {n : ℕ} (_hn : 1 ≤ n)
    (h1 : InfPrefixLe ord (List.periodicWord u hu) v)
    (h2 : PrefixLe ord v (u.wordPow n ++ v)) :
    InfPrefixCompat v (List.periodicWord u hu) := by
  have hall : ∀ m : ℕ, PrefixCompat (u.wordPow m) v := fun m ↦ by
    induction m with
    | zero => exact prefixCompat_iff.mpr (Or.inl (by simp))
    | succ m ih =>
      by_cases hlen : v.length ≤ m * u.length
      · have hvm : v <+: u.wordPow m :=
          ih.symm.isPrefix_of_length_le (by rwa [List.length_wordPow])
        exact prefixCompat_iff.mpr (Or.inr (hvm.trans ⟨u, (List.wordPow_succ' u m).symm⟩))
      · have hm_le : (u.wordPow m).length ≤ v.length := by rw [List.length_wordPow]; omega
        rcases ih.isPrefix_of_length_le hm_le with ⟨t, rfl⟩
        set w := u.wordPow m ++ t
        set L := min (u.wordPow (m + 1)).length w.length
        have hL_m1 : L ≤ (m + 1) * u.length := by
          rw [← List.length_wordPow u (m + 1)]
          exact Nat.min_le_left _ _
        have hL_w : L ≤ w.length := Nat.min_le_right _ _
        have hL_nm : L ≤ (n + m) * u.length :=
          hL_m1.trans (Nat.mul_le_mul_right u.length (by omega))
        have hL_unw : L ≤ (u.wordPow n ++ w).length := by
          rw [List.length_append]; exact hL_w.trans (Nat.le_add_left _ _)
        have hle1 : List.GenLexLe ord (List.infPrefix (List.periodicWord u hu) L) (w.take L) :=
          h1.genLexLe_take hL_w
        have hle2 : List.GenLexLe ord (w.take L) ((u.wordPow n ++ w).take L) :=
          h2.genLexLe_take hL_w hL_unw
        have hunw_eq :
            (u.wordPow n ++ w).take L = List.infPrefix (List.periodicWord u hu) L := by
          have hassoc : u.wordPow n ++ w = u.wordPow (n + m) ++ t := by
            dsimp only [w]; rw [← List.append_assoc, ← List.wordPow_add]
          rw [hassoc, List.take_append_of_le_length (by rwa [List.length_wordPow]),
            ← infPrefix_periodicWord_mul hu (n + m), List.infPrefix_take, Nat.min_eq_left hL_nm]
        rw [hunw_eq] at hle2
        have hwtake : w.take L = List.infPrefix (List.periodicWord u hu) L :=
          List.genLexLe_antisymm hle2 hle1
        have hm1_take :
            (u.wordPow (m + 1)).take L = List.infPrefix (List.periodicWord u hu) L := by
          rw [← infPrefix_periodicWord_mul hu (m + 1), List.infPrefix_take,
            Nat.min_eq_left hL_m1]
        exact prefixCompat_iff_take_min.mpr (hm1_take.trans hwtake.symm)
  have hu_pos : 1 ≤ u.length := List.length_pos_of_ne_nil hu
  have hv_le : v.length ≤ (u.wordPow v.length).length := by
    rw [List.length_wordPow]; exact Nat.le_mul_of_pos_right v.length hu_pos
  have hv_pref : v <+: List.infPrefix (List.periodicWord u hu) (v.length * u.length) := by
    rw [infPrefix_periodicWord_mul hu v.length]
    exact (hall v.length).symm.isPrefix_of_length_le hv_le
  have ht := List.prefix_iff_eq_take.mp hv_pref
  rw [List.infPrefix_take, Nat.min_eq_left (Nat.le_mul_of_pos_right v.length hu_pos)] at ht
  exact infPrefixCompat_iff.mpr ht.symm

/-- Dual fractional-power compatibility: if a nonempty finite word `u` and a finite word `v`
satisfy $u^\omega \gtrsim v \gtrsim u^n v$ (`FinPrefixLeInf ord v (List.periodicWord u hu)` and
`PrefixLe ord (u.wordPow n ++ v) v`) for some `1 ≤ n`, then $v \sim u^\omega$. -/
theorem infPrefixCompat_periodicWord_of_finPrefixLeInf_of_prefixLe {ord : ℕ → LinearOrder α}
    {u v : List α} (hu : u ≠ []) {n : ℕ} (hn : 1 ≤ n)
    (h1 : FinPrefixLeInf ord v (List.periodicWord u hu))
    (h2 : PrefixLe ord (u.wordPow n ++ v) v) :
    InfPrefixCompat v (List.periodicWord u hu) :=
  infPrefixCompat_periodicWord_of_infPrefixLe_of_prefixLe (ord := List.dualGenOrder ord) hu hn
    (infPrefixLe_dualGenOrder_iff.mpr h1) (prefixLe_dualGenOrder_iff.mpr h2)

end TruncatedSandwich

/-! ### 4. Periodic vs. Prepend Comparisons on Right-Infinite Words -/

section OmegaPowVsInfPrepend
variable {α : Type*}

/-- For a nonempty finite word `u` and a right-infinite word `v`, $u^\omega = v$ holds if and only
if $uv = v$ (`infPrepend u v = v`). -/
theorem periodicWord_eq_iff_infPrepend_eq {u : List α} (hu : u ≠ []) (v : ℕ → α) :
    List.periodicWord u hu = v ↔ infPrepend u v = v := by
  refine ⟨fun h ↦ h ▸ infPrepend_self_periodicWord u hu, fun h ↦ funext fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < u.length
    · rw [List.periodicWord_of_lt u hu hn, ← h, infPrepend_apply_lt u v hn]
    · have hge : u.length ≤ n := Nat.not_lt.mp hn
      have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
      have hsub_lt : n - u.length < n := Nat.sub_lt_of_pos_le hu_pos hge
      calc
        List.periodicWord u hu n = List.periodicWord u hu (n - u.length + u.length) := by
          rw [Nat.sub_add_cancel hge]
        _ = List.periodicWord u hu (n - u.length) :=
          List.periodicWord_add_length u hu (n - u.length)
        _ = v (n - u.length) := ih (n - u.length) hsub_lt
        _ = infPrepend u v n := (infPrepend_apply_ge u v hge).symm
        _ = v n := congrFun h n

/-- For a nonempty finite word `u` and a right-infinite word `v`, $u^\omega < v$ holds if and only
if $uv < v$. -/
theorem periodicWord_lt_iff_infPrepend_lt (ord : ℕ → LinearOrder α) {u : List α} (hu : u ≠ [])
    (v : ℕ → α) :
    InfiniteWord.InfGenLexLt ord (List.periodicWord u hu) v ↔
      InfiniteWord.InfGenLexLt ord (infPrepend u v) v := by
  by_cases heq : List.periodicWord u hu = v
  · rw [(periodicWord_eq_iff_infPrepend_eq hu v).mp heq, heq]
  · classical
    have hex : ∃ n : ℕ, List.periodicWord u hu n ≠ v n := by
      by_contra hall; push Not at hall; exact heq (funext hall)
    set k := Nat.find hex
    have hk_ne : List.periodicWord u hu k ≠ v k := Nat.find_spec hex
    have hk_min : ∀ j < k, List.periodicWord u hu j = v j :=
      fun j hj ↦ Classical.not_not.mp (Nat.find_min hex hj)
    have hagree : ∀ j ≤ k, infPrepend u v j = List.periodicWord u hu j := fun j hj ↦ by
      by_cases hju : j < u.length
      · rw [infPrepend_apply_lt u v hju, List.periodicWord_of_lt u hu hju]
      · have hge : u.length ≤ j := Nat.not_lt.mp hju
        have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
        have hsub_lt : j - u.length < k := by omega
        calc
          infPrepend u v j = v (j - u.length) := infPrepend_apply_ge u v hge
          _ = List.periodicWord u hu (j - u.length) := (hk_min (j - u.length) hsub_lt).symm
          _ = List.periodicWord u hu (j - u.length + u.length) :=
              (List.periodicWord_add_length u hu (j - u.length)).symm
          _ = List.periodicWord u hu j := by rw [Nat.sub_add_cancel hge]
    have hp_prep : ∀ j < k, infPrepend u v j = v j :=
      fun j hj ↦ (hagree j hj.le).trans (hk_min j hj)
    have hne_prep : infPrepend u v k ≠ v k := (hagree k le_rfl).symm ▸ hk_ne
    rw [infGenLexLt_iff_posLt_of_agree hk_min hk_ne,
      infGenLexLt_iff_posLt_of_agree hp_prep hne_prep, hagree k le_rfl]

/-- For a nonempty finite word `u` and a right-infinite word `v`, $u^\omega > v$ holds if and only
if $uv > v$. -/
theorem periodicWord_gt_iff_infPrepend_gt (ord : ℕ → LinearOrder α) {u : List α} (hu : u ≠ [])
    (v : ℕ → α) :
    InfiniteWord.InfGenLexLt ord v (List.periodicWord u hu) ↔
      InfiniteWord.InfGenLexLt ord v (infPrepend u v) := by
  simpa only [infGenLexLt_dualGenOrder_iff] using
    periodicWord_lt_iff_infPrepend_lt (List.dualGenOrder ord) hu v

/-- Weak form: $u^\omega \le v \iff uv \le v$. -/
theorem periodicWord_le_iff_infPrepend_le (ord : ℕ → LinearOrder α) {u : List α} (hu : u ≠ [])
    (v : ℕ → α) :
    InfiniteWord.InfGenLexLe ord (List.periodicWord u hu) v ↔
      InfiniteWord.InfGenLexLe ord (infPrepend u v) v := by
  rw [← InfiniteWord.not_infGenLexLt_iff, ← InfiniteWord.not_infGenLexLt_iff]
  exact not_congr (periodicWord_gt_iff_infPrepend_gt ord hu v)

/-- Weak form: $u^\omega \ge v \iff uv \ge v$. -/
theorem periodicWord_ge_iff_infPrepend_ge (ord : ℕ → LinearOrder α) {u : List α} (hu : u ≠ [])
    (v : ℕ → α) :
    InfiniteWord.InfGenLexLe ord v (List.periodicWord u hu) ↔
      InfiniteWord.InfGenLexLe ord v (infPrepend u v) := by
  rw [← InfiniteWord.not_infGenLexLt_iff, ← InfiniteWord.not_infGenLexLt_iff]
  exact not_congr (periodicWord_lt_iff_infPrepend_lt ord hu v)

end OmegaPowVsInfPrepend

end Papers.arxiv_1905_04746
