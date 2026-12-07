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
# Global Existence and Uniqueness for Eventually Periodic Generalized Lyndon Factorizations

This module establishes the global existence theorem for nonincreasing generalized Lyndon
factorizations of right-infinite words over an arbitrary alphabet `α` (in Lean with standard
axioms), together with stream-concatenation and rotation helper lemmas and full uniqueness for
eventually periodic right-infinite words.

## Main declarations (in `namespace Papers.arxiv_1905_04746`)

- `exists_isNonincreasingGenLyndonFact`:
  every right-infinite word admits a nonincreasing generalized Lyndon factorization (Theorem 4
  ).
- `length_flatMap_range_mono`, `length_flatMap_range_strictMono`, `flatten_map_range`,
  `isNonincreasingGenLyndonFact_infinite_infDrop`, `isFinGenLyndonFact_slice`,
  `isFinGenLyndonFact_prefix`, `infSlice_append_infSlice`, `infSlice_flatMap_range`,
  `infSlice_factor_eq`:
  reusable stream-prefix and slice helpers for infinite factorizations.
- `exists_infPrepend_periodicWord_isGenLyndon_of_isEventuallyPeriodicOneSided`:
  every eventually periodic right-infinite word decomposes as
  `infPrepend u (List.periodicWord l _)` with `List.IsGenLyndon ord l`.
- `existsUnique_isNonincreasingGenLyndonFact_of_isEventuallyPeriodicInf`:
  every eventually periodic right-infinite word admits a unique nonincreasing generalized Lyndon
  factorization (Theorem 5 ).

## Source correspondence

Corresponds to `main.tex` Sections 4–5:
- `main.tex:207–218` (, Theorem 4): `exists_isNonincreasingGenLyndonFact`.
- `main.tex:224–233` (, Theorem 5):
  `exists_infPrepend_periodicWord_isGenLyndon_of_isEventuallyPeriodicOneSided`,
  `existsUnique_isNonincreasingGenLyndonFact_of_isEventuallyPeriodicInf`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1905_04746

/-! ### 1. Global Existence of Nonincreasing Generalized Lyndon Factorizations -/

section GlobalExistence

/-- Every right-infinite word `w : ℕ → α` admits a nonincreasing generalized Lyndon factorization
with respect to `ord`. -/
theorem exists_isNonincreasingGenLyndonFact {α : Type*} (ord : ℕ → LinearOrder α)
    (w : ℕ → α) :
    ∃ f : InfiniteWord.InfWordFactorization α,
      InfiniteWord.IsNonincreasingGenLyndonFact ord w f := by
  by_cases hw : InfiniteWord.HasInfGenLyndonSuffix ord w
  · obtain ⟨f, hf, _⟩ :=
      existsUnique_isNonincreasingGenLyndonFact_of_hasInfGenLyndonSuffix ord hw
    exact ⟨f, hf⟩
  · obtain ⟨factors, hf⟩ :=
      exists_infinite_isNonincreasingGenLyndonFact_of_not_hasInfGenLyndonSuffix ord hw
    exact ⟨.infinite factors, hf⟩

end GlobalExistence

/-! ### 2. Stream, Slice, and Rotation Helpers -/

section StreamAndRotationHelpers
variable {α : Type*}

private lemma flatMap_range_succ (u : ℕ → List α) (m : ℕ) :
    (List.range (m + 1)).flatMap u = (List.range m).flatMap u ++ u m := by
  rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

private lemma length_flatMap_range_succ (u : ℕ → List α) (m : ℕ) :
    ((List.range (m + 1)).flatMap u).length =
      ((List.range m).flatMap u).length + (u m).length := by
  rw [flatMap_range_succ, List.length_append]

private lemma flatMap_range_add (u : ℕ → List α) (m n : ℕ) :
    (List.range (m + n)).flatMap u =
      (List.range m).flatMap u ++ (List.range n).flatMap (fun r ↦ u (m + r)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, flatMap_range_succ, ih, flatMap_range_succ, List.append_assoc]

private lemma length_flatMap_range_add (u : ℕ → List α) (m n : ℕ) :
    ((List.range (m + n)).flatMap u).length =
      ((List.range m).flatMap u).length +
        ((List.range n).flatMap (fun r ↦ u (m + r))).length := by
  rw [flatMap_range_add, List.length_append]

/-- Prefix concatenation lengths of `u : ℕ → List α` are monotone in the block count. -/
theorem length_flatMap_range_mono (u : ℕ → List α) {m n : ℕ} (hmn : m ≤ n) :
    ((List.range m).flatMap u).length ≤ ((List.range n).flatMap u).length := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [length_flatMap_range_add]; exact Nat.le_add_right _ _

/-- Prefix concatenation lengths of nonempty blocks `u : ℕ → List α` are strictly monotone. -/
theorem length_flatMap_range_strictMono {u : ℕ → List α} (hne : ∀ i, u i ≠ [])
    {m n : ℕ} (hmn : m < n) :
    ((List.range m).flatMap u).length < ((List.range n).flatMap u).length :=
  lt_of_lt_of_le
    (by
      rw [length_flatMap_range_succ]
      exact Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil (hne m)))
    (length_flatMap_range_mono u hmn)

private lemma le_length_flatMap_range {u : ℕ → List α} (hne : ∀ i, u i ≠ []) (m : ℕ) :
    m ≤ ((List.range m).flatMap u).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [length_flatMap_range_succ]; have := List.length_pos_of_ne_nil (hne m); omega

/-- Flattening `(List.range n).map u` equals `(List.range n).flatMap u`. -/
theorem flatten_map_range (u : ℕ → List α) (n : ℕ) :
    ((List.range n).map u).flatten = (List.range n).flatMap u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_singleton, ih, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]

private lemma concatStreamsTo_infDrop {u : ℕ → List α} {w : ℕ → α}
    (h : InfiniteWord.ConcatStreamsTo u w) (m : ℕ) :
    InfiniteWord.ConcatStreamsTo (fun r ↦ u (m + r))
      (infDrop w ((List.range m).flatMap u).length) := by
  rw [InfiniteWord.concatStreamsTo_iff] at h ⊢
  refine ⟨fun n ↦ ?_, fun N ↦ ?_⟩
  · have hmn := h.1 (m + n)
    rw [length_flatMap_range_add, List.infPrefix_add, h.1 m, flatMap_range_add] at hmn
    rw [infPrefix_infDrop]; exact List.append_cancel_left hmn
  · obtain ⟨p, hp⟩ := h.2 (((List.range m).flatMap u).length + N)
    by_cases hpm : p ≤ m
    · have := length_flatMap_range_mono u hpm
      exact ⟨0, by simp only [List.range_zero, List.flatMap_nil, List.length_nil]; omega⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hpm)
      rw [length_flatMap_range_add] at hp; exact ⟨n, by omega⟩

/-- Dropping the first `m` blocks from an infinite nonincreasing generalized Lyndon factorization
yields a valid infinite nonincreasing generalized Lyndon factorization of the shifted word. -/
theorem isNonincreasingGenLyndonFact_infinite_infDrop {ord : ℕ → LinearOrder α}
    {w : ℕ → α} {factors : ℕ → List α}
    (hf : InfiniteWord.IsNonincreasingGenLyndonFact ord w (.infinite factors)) (m : ℕ) :
    InfiniteWord.IsNonincreasingGenLyndonFact ord
      (infDrop w ((List.range m).flatMap factors).length)
      (.infinite (fun r ↦ factors (m + r))) := by
  rw [InfiniteWord.isNonincreasingGenLyndonFact_infinite_iff] at hf ⊢
  refine ⟨concatStreamsTo_infDrop hf.1 m, fun r ↦ hf.2.1 (m + r), fun r h0 h1 ↦ ?_⟩
  have hle := hf.2.2 (m + r) h0 (by simpa only [Nat.add_assoc] using h1)
  rwa [periodicWord_congr (congrArg factors (Nat.add_assoc m r 1))
    (by simpa only [Nat.add_assoc] using h1) h1] at hle

private lemma concatStreamsTo_const_eq_periodicWord {p : List α} (hp : p ≠ [])
    {y : ℕ → α} (h : InfiniteWord.ConcatStreamsTo (fun _ ↦ p) y) :
    y = List.periodicWord p hp := by
  have hflat : ∀ M : ℕ, (List.range M).flatMap (fun _ : ℕ ↦ p) = p.wordPow M := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih => rw [flatMap_range_succ, ih, List.wordPow_succ']
  refine h.eq ((InfiniteWord.concatStreamsTo_iff_of_ne_nil fun _ ↦ hp).mpr fun M ↦ ?_)
  rw [hflat, List.length_wordPow, infPrefix_periodicWord_mul hp M]

/-- Any contiguous slice of factors `[a, a + n)` in an infinite nonincreasing generalized Lyndon
factorization forms a finite nonincreasing generalized Lyndon factorization of its concatenation. -/
theorem isFinGenLyndonFact_slice {ord : ℕ → LinearOrder α} {w : ℕ → α}
    {factors : ℕ → List α}
    (hf : InfiniteWord.IsNonincreasingGenLyndonFact ord w (.infinite factors)) (a n : ℕ) :
    List.IsFinGenLyndonFact ord ((List.range n).flatMap (fun r ↦ factors (a + r)))
      ((List.range n).map (fun r ↦ factors (a + r))) := by
  have hf_spec := InfiniteWord.isNonincreasingGenLyndonFact_infinite_iff.mp hf
  rw [List.isFinGenLyndonFact_def]
  refine ⟨flatten_map_range (fun r ↦ factors (a + r)) n, fun l hl ↦ ?_, fun i hi h0 h1 ↦ ?_⟩
  · rcases List.mem_map.mp hl with ⟨r, _, rfl⟩; exact hf_spec.2.1 (a + r)
  · simp only [List.length_map, List.length_range] at hi
    have hidx0 : ((List.range n).map (fun r ↦ factors (a + r)))[i] = factors (a + i) := by
      simp [List.getElem_map, List.getElem_range]
    have hidx1 :
        ((List.range n).map (fun r ↦ factors (a + r)))[i + 1] = factors (a + i + 1) := by
      simp [List.getElem_map, List.getElem_range, Nat.add_assoc]
    have hle := hf_spec.2.2 (a + i) (hidx0 ▸ h0) (hidx1 ▸ h1)
    rwa [periodicWord_congr hidx1.symm _ h1, periodicWord_congr hidx0.symm _ h0] at hle

/-- The first `m` factors of an infinite nonincreasing generalized Lyndon factorization of `w`
form a finite nonincreasing generalized Lyndon factorization of the corresponding prefix of `w`. -/
theorem isFinGenLyndonFact_prefix {ord : ℕ → LinearOrder α} {w : ℕ → α}
    {factors : ℕ → List α}
    (hf : InfiniteWord.IsNonincreasingGenLyndonFact ord w (.infinite factors)) (m : ℕ) :
    List.IsFinGenLyndonFact ord (List.infPrefix w ((List.range m).flatMap factors).length)
      ((List.range m).map factors) := by
  have hf_spec := InfiniteWord.isNonincreasingGenLyndonFact_infinite_iff.mp hf
  have h := isFinGenLyndonFact_slice hf 0 m
  have hfn : (fun r ↦ factors (0 + r)) = factors :=
    funext fun r ↦ congrArg factors (Nat.zero_add r)
  rw [hfn, ← (InfiniteWord.concatStreamsTo_iff.mp hf_spec.1).1 m] at h
  exact h

/-- Adjacent slices `w[a, b)` and `w[b, c)` concatenate to `w[a, c)` when `a ≤ b ≤ c`. -/
theorem infSlice_append_infSlice (w : ℕ → α) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    List.infSlice w a (b - a) ++ List.infSlice w b (c - b) = List.infSlice w a (c - a) := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_infSlice]
  by_cases hi : i < (List.infSlice w a (b - a)).length
  · rw [List.getElem_append_left hi, List.getElem_infSlice]
  · have hge : (List.infSlice w a (b - a)).length ≤ i := Nat.not_lt.mp hi
    rw [List.getElem_append_right hge, List.getElem_infSlice]
    simp only [List.length_infSlice] at hge ⊢; congr 1; omega

/-- A block slice of `w` between concatenation boundaries `a ≤ b` equals the concatenation of
blocks `[a, b)`. -/
theorem infSlice_flatMap_range {u : ℕ → List α} {w : ℕ → α}
    (h : InfiniteWord.ConcatStreamsTo u w) {a b : ℕ} (hab : a ≤ b) :
    List.infSlice w ((List.range a).flatMap u).length
        (((List.range b).flatMap u).length - ((List.range a).flatMap u).length) =
      (List.range (b - a)).flatMap (fun r ↦ u (a + r)) := by
  have hdrop := InfiniteWord.concatStreamsTo_iff.mp (concatStreamsTo_infDrop h a)
  have hba : a + (b - a) = b := Nat.add_sub_of_le hab
  have hlen : ((List.range b).flatMap u).length - ((List.range a).flatMap u).length =
      ((List.range (b - a)).flatMap (fun r ↦ u (a + r))).length := by
    have := length_flatMap_range_add u a (b - a); rw [hba] at this; omega
  rw [hlen, ← infPrefix_infDrop]; exact hdrop.1 (b - a)

/-- The `k`-th block slice of a stream `u` concatenating to `w` recovers `u k`. -/
theorem infSlice_factor_eq {u : ℕ → List α} {w : ℕ → α}
    (h : InfiniteWord.ConcatStreamsTo u w) (k : ℕ) :
    List.infSlice w ((List.range k).flatMap u).length
        (((List.range (k + 1)).flatMap u).length - ((List.range k).flatMap u).length) = u k := by
  have hs := infSlice_flatMap_range h (Nat.le_add_right k 1)
  rw [Nat.add_sub_cancel_left, List.range_one, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Nat.add_zero] at hs; exact hs

private lemma not_isGenLyndon_rotate_of_isGenLyndon {ord : ℕ → LinearOrder α} {l : List α}
    (hl : List.IsGenLyndon ord l) {d : ℕ} (hd0 : 0 < d) (hd : d < l.length) :
    ¬ List.IsGenLyndon ord (l.rotate d) := fun hrot ↦ by
  have h := hrot.lt_rotate (k := l.length - d) (by omega) (by rw [List.length_rotate]; omega)
  rw [List.rotate_rotate, Nat.add_sub_of_le hd.le, List.rotate_length] at h
  exact List.genLexLt_asymm (hl.lt_rotate hd0 hd) h

private lemma eq_and_mod_eq_of_isGenLyndon_of_periodicWord_rotate_eq {ord : ℕ → LinearOrder α}
    {l l' : List α} (hl : List.IsGenLyndon ord l) (hl' : List.IsGenLyndon ord l') {a b : ℕ}
    (heq :
      List.periodicWord (l.rotate a) (List.rotate_eq_nil_iff.not.mpr hl.ne_nil) =
        List.periodicWord (l'.rotate b) (List.rotate_eq_nil_iff.not.mpr hl'.ne_nil)) :
    l = l' ∧ a % l.length = b % l.length := by
  have hrot_eq : l.rotate a = l'.rotate b :=
    eq_of_isPrimitive_of_periodicWord_eq
      (hl.isPrimitive.rotate a) (hl'.isPrimitive.rotate b) heq
  have hlen : l.length = l'.length := by
    simpa only [List.length_rotate] using congrArg List.length hrot_eq
  have hl_pos : 0 < l.length := List.length_pos_of_ne_nil hl.ne_nil
  have hr_eq : l.rotate (a % l.length) = l'.rotate (b % l.length) := by
    calc l.rotate (a % l.length) = l.rotate a := List.rotate_mod l a
      _ = l'.rotate b := hrot_eq
      _ = l'.rotate (b % l'.length) := (List.rotate_mod l' b).symm
      _ = l'.rotate (b % l.length) := by rw [hlen]
  set r₁ := a % l.length; set r₂ := b % l.length
  have hr₁ : r₁ < l.length := Nat.mod_lt a hl_pos
  have hr₂ : r₂ < l.length := Nat.mod_lt b hl_pos
  have hl_as_rot : l = l'.rotate ((r₂ + (l.length - r₁)) % l'.length) := by
    have h1 : (l.rotate r₁).rotate (l.length - r₁) = l := by
      rw [List.rotate_rotate, Nat.add_sub_of_le hr₁.le, List.rotate_length]
    conv_lhs => rw [← h1, hr_eq, List.rotate_rotate]
    exact (List.rotate_mod l' (r₂ + (l.length - r₁))).symm
  set d := (r₂ + (l.length - r₁)) % l'.length
  have hd_zero : d = 0 := by
    by_contra hd0
    exact not_isGenLyndon_rotate_of_isGenLyndon hl' (Nat.pos_of_ne_zero hd0)
      (Nat.mod_lt _ (by omega)) (hl_as_rot ▸ hl)
  have hll' : l = l' := by simpa only [hd_zero, List.rotate_zero] using hl_as_rot
  refine ⟨hll', ?_⟩; subst hll'
  rcases Nat.dvd_of_mod_eq_zero hd_zero with ⟨q, hq⟩
  have hq_eq : q = 1 := by
    by_contra hne; rcases (show q = 0 ∨ 2 ≤ q by omega) with rfl | hge
    · omega
    · have : l.length * 2 ≤ l.length * q := Nat.mul_le_mul_left l.length hge; omega
  rw [hq_eq, Nat.mul_one] at hq; omega

private lemma exists_lt_of_finite_nat {S : Set ℕ} (hfin : S.Finite) :
    ∃ B : ℕ, ∀ n ∈ S, n < B := by
  have hnot : ¬ ∀ N : ℕ, ∃ n ∈ S, N < n :=
    fun hall ↦ Set.infinite_of_forall_exists_gt hall hfin
  push Not at hnot; obtain ⟨N, hN⟩ := hnot
  exact ⟨N + 1, fun n hn ↦ Nat.lt_succ_of_le (hN n hn)⟩

private lemma exists_val_unbounded_of_lt {P : ℕ → Prop} {f : ℕ → ℕ} :
    ∀ K : ℕ, (∀ N : ℕ, ∃ r ≥ N, P r) → (∀ r : ℕ, P r → f r < K) →
      ∃ m < K, ∀ N : ℕ, ∃ r ≥ N, P r ∧ f r = m
  | 0, hP, hf => let ⟨r, _, hr⟩ := hP 0; absurd (hf r hr) (Nat.not_lt_zero _)
  | K + 1, hP, hf => by
    by_cases hK : ∀ N : ℕ, ∃ r ≥ N, P r ∧ f r = K
    · exact ⟨K, Nat.lt_succ_self K, hK⟩
    · push Not at hK; obtain ⟨N₀, hN₀⟩ := hK
      have hP' : ∀ N : ℕ, ∃ r ≥ N, P r ∧ f r < K := fun N ↦ by
        obtain ⟨r, hr_ge, hrP⟩ := hP (max N N₀); have hlt := hf r hrP
        have hne : f r ≠ K := fun heq ↦ hN₀ r (le_trans (le_max_right N N₀) hr_ge) hrP heq
        exact ⟨r, le_trans (le_max_left N N₀) hr_ge, ⟨hrP, by omega⟩⟩
      obtain ⟨m, hmK, hm⟩ := exists_val_unbounded_of_lt K hP' fun _ h ↦ h.2
      exact ⟨m, Nat.lt_succ_of_lt hmK, fun N ↦
        let ⟨r, hr, hrP, heq⟩ := hm N; ⟨r, hr, hrP.1, heq⟩⟩

end StreamAndRotationHelpers

/-! ### 3. Uniqueness for Eventually Periodic Right-Infinite Words -/

section EventuallyPeriodicUniqueness
variable {α : Type*}

/-- Every eventually periodic right-infinite word `w` decomposes as
`infPrepend u (List.periodicWord l _)` for a finite prefix `u` and a finite generalized Lyndon word
`l` under `ord`. -/
theorem exists_infPrepend_periodicWord_isGenLyndon_of_isEventuallyPeriodicOneSided
    (ord : ℕ → LinearOrder α) {w : ℕ → α} (hw : InfiniteWord.IsEventuallyPeriodicOneSided w) :
    ∃ (u l : List α) (hl : List.IsGenLyndon ord l),
      w = infPrepend u (List.periodicWord l hl.ne_nil) := by
  obtain ⟨k, p, hp, hdrop⟩ := isEventuallyPeriodicOneSided_iff_exists_infDrop_periodicWord.mp hw
  obtain ⟨r, hr_prim, t, ht1, rfl⟩ := exists_primitive_root hp
  rw [periodicWord_wordPow hr_prim.ne_nil ht1] at hdrop
  obtain ⟨d, _, hd_lyn⟩ := exists_rotate_isGenLyndon_of_isPrimitive ord hr_prim
  refine ⟨List.infPrefix w (k + d), r.rotate d, hd_lyn, ?_⟩
  have hdrop_kd : infDrop w (k + d) = List.periodicWord (r.rotate d) hd_lyn.ne_nil := by
    rw [← infDrop_add, hdrop, infDrop_periodicWord_eq_rotate]
  rw [← hdrop_kd]; exact eq_infPrepend_infPrefix_infDrop w (k + d)

private lemma eventually_eq_of_infinite_fact_infPrepend_periodicWord {ord : ℕ → LinearOrder α}
    {w : ℕ → α} {u l : List α} (hl : List.IsGenLyndon ord l)
    (hw : w = infPrepend u (List.periodicWord l hl.ne_nil)) {factors : ℕ → List α}
    (hf : InfiniteWord.IsNonincreasingGenLyndonFact ord w (.infinite factors)) :
    ∃ N : ℕ, ∀ i ≥ N, factors i = l := by
  have hf_spec := InfiniteWord.isNonincreasingGenLyndonFact_infinite_iff.mp hf
  set S : ℕ → ℕ := fun m ↦ ((List.range m).flatMap factors).length
  have hne : ∀ i, factors i ≠ [] := fun i ↦ (hf_spec.2.1 i).ne_nil
  have hS_ge : ∀ m, u.length ≤ m → u.length ≤ S m :=
    fun m hm ↦ hm.trans (le_length_flatMap_range hne m)
  have hdrop_rot : ∀ m, u.length ≤ m →
      infDrop w (S m) = List.periodicWord (l.rotate ((S m - u.length) % l.length))
        (List.rotate_eq_nil_iff.not.mpr hl.ne_nil) := fun m hm ↦ by
    have hSm : S m = u.length + (S m - u.length) := by have := hS_ge m hm; omega
    conv_lhs => rw [hSm, hw, infDrop_infPrepend_add, infDrop_periodicWord_eq_rotate]
    exact periodicWord_congr (List.rotate_mod l (S m - u.length)).symm _ _
  have hfac_pref : ∀ m, u.length ≤ m →
      factors m = List.infPrefix (List.periodicWord (l.rotate ((S m - u.length) % l.length))
        (List.rotate_eq_nil_iff.not.mpr hl.ne_nil)) (factors m).length := fun m hm ↦ by
    rw [← hdrop_rot m hm, infPrefix_infDrop]
    have hlen : (factors m).length = S (m + 1) - S m := by
      dsimp only [S]; rw [length_flatMap_range_succ]; omega
    rw [hlen]; exact (infSlice_factor_eq hf_spec.1 m).symm
  by_cases hbad : ∀ N : ℕ, ∃ m ≥ N, u.length ≤ m ∧ (S m - u.length) % l.length ≠ 0
  · obtain ⟨d, hd_lt, hd_unb⟩ := exists_val_unbounded_of_lt l.length hbad
      (fun m _ ↦ Nat.mod_lt _ (List.length_pos_of_ne_nil hl.ne_nil))
    obtain ⟨_, _, ⟨_, hmod_ne⟩, hmod_eq⟩ := hd_unb 0
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hmod_ne (hmod_eq.trans h0)
    obtain ⟨B, hB⟩ := exists_lt_of_finite_nat
      (finite_genLyndon_prefixes_periodicWord_of_isPrimitive (hl.isPrimitive.rotate d)
        (not_isGenLyndon_rotate_of_isGenLyndon hl hd_pos hd_lt))
    have hlen_lt : ∀ m, (u.length ≤ m ∧ (S m - u.length) % l.length = d) →
        (factors m).length < B := fun m ⟨hm_ge, hm_d⟩ ↦ by
      refine hB (factors m).length ?_
      have hfp := hfac_pref m hm_ge; rw [hm_d] at hfp
      have hlyn := hf_spec.2.1 m; rwa [hfp] at hlyn
    obtain ⟨n, _, hn_unb⟩ := exists_val_unbounded_of_lt B
      (fun N ↦ let ⟨m, hmN, ⟨hm_ge, _⟩, hm_d⟩ := hd_unb N; ⟨m, hmN, hm_ge, hm_d⟩) hlen_lt
    obtain ⟨m₀, _, ⟨hm₀_ge, hm₀_d⟩, hm₀_len⟩ := hn_unb 0
    set l' := factors m₀; have hl'_lyn : List.IsGenLyndon ord l' := hf_spec.2.1 m₀
    have heq_l' : ∀ m, u.length ≤ m → (S m - u.length) % l.length = d →
        (factors m).length = n → factors m = l' := fun m hm_ge hm_d hm_len ↦ by
      have h1 := hfac_pref m hm_ge; have h2 := hfac_pref m₀ hm₀_ge
      rw [hm_d, hm_len] at h1; rw [hm₀_d, hm₀_len] at h2; exact h1.trans h2.symm
    have hconst : ∀ m ≥ m₀, factors m = l' := fun m hm ↦ by
      obtain ⟨m₁, hm₁_ge, ⟨hm₁_u, hm₁_d⟩, hm₁_len⟩ := hn_unb m
      have hle2 : InfiniteWord.InfGenLexLe ord (List.periodicWord l' hl'_lyn.ne_nil)
          (List.periodicWord (factors m) (hne m)) := by
        have h := periodicWord_ge_of_isNonincreasingGenLyndonFact_le hf hm₁_ge (hne m) (hne m₁)
        rwa [periodicWord_congr (heq_l' m₁ hm₁_u hm₁_d hm₁_len) (hne m₁) hl'_lyn.ne_nil] at h
      exact eq_of_isGenLyndon_of_periodicWord_eq (hf_spec.2.1 m) hl'_lyn
        (InfiniteWord.infGenLexLe_antisymm
          (periodicWord_ge_of_isNonincreasingGenLyndonFact_le hf hm (hne m₀) (hne m)) hle2)
    have hdrop_m₀ : infDrop w (S m₀) = List.periodicWord l' hl'_lyn.ne_nil := by
      have hc := concatStreamsTo_infDrop hf_spec.1 m₀
      rw [show (fun r ↦ factors (m₀ + r)) = (fun _ : ℕ ↦ l') from
        funext fun r ↦ hconst (m₀ + r) (Nat.le_add_right m₀ r)] at hc
      exact concatStreamsTo_const_eq_periodicWord hl'_lyn.ne_nil hc
    have hom_eq :
        List.periodicWord (l.rotate ((S m₀ - u.length) % l.length))
          (List.rotate_eq_nil_iff.not.mpr hl.ne_nil) =
        List.periodicWord (l'.rotate 0) (List.rotate_eq_nil_iff.not.mpr hl'_lyn.ne_nil) := by
      rw [← hdrop_rot m₀ hm₀_ge, hdrop_m₀]
      exact periodicWord_congr (List.rotate_zero l').symm _ _
    have hll' := (eq_and_mod_eq_of_isGenLyndon_of_periodicWord_rotate_eq hl hl'_lyn hom_eq).1
    exact ⟨m₀, fun m hm ↦ (hconst m hm).trans hll'.symm⟩
  · push Not at hbad; obtain ⟨N, hN⟩ := hbad
    refine ⟨max N u.length, fun m hm ↦ ?_⟩
    have hm_N : N ≤ m := le_trans (le_max_left N u.length) hm
    have hm_u : u.length ≤ m := le_trans (le_max_right N u.length) hm
    have hmod0 : (S m - u.length) % l.length = 0 := hN m hm_N hm_u
    have hmod1 : (S (m + 1) - u.length) % l.length = 0 :=
      hN (m + 1) (Nat.le_succ_of_le hm_N) (Nat.le_succ_of_le hm_u)
    have hSm_ge : u.length ≤ S m := hS_ge m hm_u
    have hS_succ : S (m + 1) = S m + (factors m).length := length_flatMap_range_succ factors m
    have hsub_add : S (m + 1) - u.length = (S m - u.length) + (factors m).length := by omega
    rcases (Nat.dvd_add_right (Nat.dvd_of_mod_eq_zero hmod0)).mp
      (hsub_add ▸ Nat.dvd_of_mod_eq_zero hmod1) with ⟨k, hk⟩
    have hfp : factors m = List.infPrefix (List.periodicWord l hl.ne_nil) (factors m).length := by
      conv_lhs => rw [hfac_pref m hm_u]
      rw [periodicWord_congr (by rw [hmod0, List.rotate_zero]) _ hl.ne_nil]
    have hfp' : factors m = l.wordPow k := by
      rw [hfp, hk, Nat.mul_comm l.length k, infPrefix_periodicWord_mul hl.ne_nil k]
    exact (eq_one_and_eq_of_isPrimitive_eq_wordPow (hf_spec.2.1 m).isPrimitive hfp').2.symm

/-- Every eventually periodic right-infinite word `w : ℕ → α` admits a unique nonincreasing
generalized Lyndon factorization with respect to `ord`. -/
theorem existsUnique_isNonincreasingGenLyndonFact_of_isEventuallyPeriodicInf {α : Type*}
    (ord : ℕ → LinearOrder α) {w : ℕ → α}
    (hw : InfiniteWord.IsEventuallyPeriodicOneSided w) :
    ∃! f : InfiniteWord.InfWordFactorization α,
      InfiniteWord.IsNonincreasingGenLyndonFact ord w f := by
  by_cases hsuf : InfiniteWord.HasInfGenLyndonSuffix ord w
  · exact existsUnique_isNonincreasingGenLyndonFact_of_hasInfGenLyndonSuffix ord hsuf
  · obtain ⟨g₀, hg₀⟩ :=
      exists_infinite_isNonincreasingGenLyndonFact_of_not_hasInfGenLyndonSuffix ord hsuf
    have hg₀_spec := InfiniteWord.isNonincreasingGenLyndonFact_infinite_iff.mp hg₀
    refine ⟨.infinite g₀, hg₀, fun f hf ↦ ?_⟩
    cases f with
    | finite _ _ => exact absurd hf.hasInfGenLyndonSuffix_of_finite hsuf
    | infinite g₁ =>
      have hg₁_spec := InfiniteWord.isNonincreasingGenLyndonFact_infinite_iff.mp hf
      congr 1
      obtain ⟨u, l, hl, hw_eq⟩ :=
        exists_infPrepend_periodicWord_isGenLyndon_of_isEventuallyPeriodicOneSided ord hw
      obtain ⟨N₀, hN₀⟩ := eventually_eq_of_infinite_fact_infPrepend_periodicWord hl hw_eq hg₀
      obtain ⟨N₁, hN₁⟩ := eventually_eq_of_infinite_fact_infPrepend_periodicWord hl hw_eq hf
      set S₀ : ℕ → ℕ := fun m ↦ ((List.range m).flatMap g₀).length
      set S₁ : ℕ → ℕ := fun m ↦ ((List.range m).flatMap g₁).length
      set M₀ := max N₀ u.length; set M₁ := max N₁ u.length
      have hS₀_u : u.length ≤ S₀ M₀ :=
        (le_max_right N₀ u.length).trans
          (le_length_flatMap_range (fun i ↦ (hg₀_spec.2.1 i).ne_nil) M₀)
      have hS₁_u : u.length ≤ S₁ M₁ :=
        (le_max_right N₁ u.length).trans
          (le_length_flatMap_range (fun i ↦ (hg₁_spec.2.1 i).ne_nil) M₁)
      have hdrop_eq : ∀ {g : ℕ → List α} {N M : ℕ},
          InfiniteWord.IsNonincreasingGenLyndonFact ord w (.infinite g) →
          (∀ i ≥ N, g i = l) → N ≤ M → u.length ≤ ((List.range M).flatMap g).length →
          l.length ∣ ((List.range M).flatMap g).length - u.length := by
        intro g N M hg hN hNM hSu
        have hg_spec := InfiniteWord.isNonincreasingGenLyndonFact_infinite_iff.mp hg
        have hc := concatStreamsTo_infDrop hg_spec.1 M
        rw [show (fun r ↦ g (M + r)) = (fun _ : ℕ ↦ l) from
          funext fun r ↦ hN (M + r) (by omega)] at hc
        have h1 := concatStreamsTo_const_eq_periodicWord hl.ne_nil hc
        have h2 : infDrop w ((List.range M).flatMap g).length =
            List.periodicWord (l.rotate (((List.range M).flatMap g).length - u.length))
              (List.rotate_eq_nil_iff.not.mpr hl.ne_nil) := by
          have heq : ((List.range M).flatMap g).length =
              u.length + (((List.range M).flatMap g).length - u.length) := by omega
          conv_lhs => rw [heq, hw_eq, infDrop_infPrepend_add, infDrop_periodicWord_eq_rotate]
        have hom :
            List.periodicWord (l.rotate (((List.range M).flatMap g).length - u.length))
              (List.rotate_eq_nil_iff.not.mpr hl.ne_nil) =
            List.periodicWord (l.rotate 0) (List.rotate_eq_nil_iff.not.mpr hl.ne_nil) := by
          rw [← h2, h1]; exact periodicWord_congr (List.rotate_zero l).symm _ _
        have hmod := (eq_and_mod_eq_of_isGenLyndon_of_periodicWord_rotate_eq hl hl hom).2
        rw [Nat.zero_mod] at hmod; exact Nat.dvd_of_mod_eq_zero hmod
      have hdvd₀ := hdrop_eq hg₀ hN₀ (le_max_left N₀ u.length) hS₀_u
      have hdvd₁ := hdrop_eq hf hN₁ (le_max_left N₁ u.length) hS₁_u
      have hS_step : ∀ {g : ℕ → List α} {N M : ℕ}, (∀ i ≥ N, g i = l) → N ≤ M → ∀ k : ℕ,
          ((List.range (M + k)).flatMap g).length =
            ((List.range M).flatMap g).length + k * l.length := fun hN hNM k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [← Nat.add_assoc, length_flatMap_range_succ, ih, hN (_ + k) (by omega),
            Nat.succ_mul, Nat.add_assoc]
      set K := max (S₀ M₀) (S₁ M₁)
      have hdvd_K : l.length ∣ K - u.length := by
        dsimp only [K]; rcases le_total (S₀ M₀) (S₁ M₁) with hle | hge
        · rwa [max_eq_right hle]
        · rwa [max_eq_left hge]
      rcases (Nat.dvd_add_right hdvd₀).mp (show l.length ∣ (S₀ M₀ - u.length) + (K - S₀ M₀) by
        have := le_max_left (S₀ M₀) (S₁ M₁); rwa [show (S₀ M₀ - u.length) + (K - S₀ M₀) =
          K - u.length by omega]) with ⟨k₀, hk₀⟩
      rcases (Nat.dvd_add_right hdvd₁).mp (show l.length ∣ (S₁ M₁ - u.length) + (K - S₁ M₁) by
        have := le_max_right (S₀ M₀) (S₁ M₁); rwa [show (S₁ M₁ - u.length) + (K - S₁ M₁) =
          K - u.length by omega]) with ⟨k₁, hk₁⟩
      have hS₀_K : S₀ (M₀ + k₀) = K := by
        have hstep : S₀ (M₀ + k₀) = S₀ M₀ + k₀ * l.length :=
          hS_step hN₀ (le_max_left N₀ u.length) k₀
        have := le_max_left (S₀ M₀) (S₁ M₁); rw [hstep, Nat.mul_comm, ← hk₀]; omega
      have hS₁_K : S₁ (M₁ + k₁) = K := by
        have hstep : S₁ (M₁ + k₁) = S₁ M₁ + k₁ * l.length :=
          hS_step hN₁ (le_max_left N₁ u.length) k₁
        have := le_max_right (S₀ M₀) (S₁ M₁); rw [hstep, Nat.mul_comm, ← hk₁]; omega
      have hfact₀ := isFinGenLyndonFact_prefix hg₀ (M₀ + k₀)
      have hfact₁ := isFinGenLyndonFact_prefix hf (M₁ + k₁)
      change List.IsFinGenLyndonFact ord (List.infPrefix w (S₀ (M₀ + k₀))) _ at hfact₀
      change List.IsFinGenLyndonFact ord (List.infPrefix w (S₁ (M₁ + k₁))) _ at hfact₁
      rw [hS₀_K] at hfact₀; rw [hS₁_K] at hfact₁
      have hlist_eq : (List.range (M₁ + k₁)).map g₁ = (List.range (M₀ + k₀)).map g₀ :=
        (eq_finGenLyndonFact_of_isFinGenLyndonFact hfact₁).trans
          (eq_finGenLyndonFact_of_isFinGenLyndonFact hfact₀).symm
      have hlen_eq : M₁ + k₁ = M₀ + k₀ := by
        simpa only [List.length_map, List.length_range] using congrArg List.length hlist_eq
      funext i
      by_cases hi : i < M₁ + k₁
      · have hi₀ : i < M₀ + k₀ := hlen_eq ▸ hi
        have hg_eq := congrArg (fun xs ↦ xs[i]?) hlist_eq
        rw [List.getElem?_eq_getElem (by simp [hi]), List.getElem?_eq_getElem (by simp [hi₀]),
          Option.some.injEq, List.getElem_map, List.getElem_map, List.getElem_range,
          List.getElem_range] at hg_eq
        exact hg_eq
      · rw [hN₁ i (by omega), hN₀ i (by omega)]

end EventuallyPeriodicUniqueness

end Papers.arxiv_1905_04746
