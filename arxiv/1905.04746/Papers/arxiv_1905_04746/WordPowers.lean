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

public import PaperLib.Combinatorics.Words.Primitivity

/-!
# Finite Word Powers, Lyndon–Schützenberger Commutation, and Periodic-Word Alignment

Develops proper-power and general-power predicates over `List.wordPow` (from
`PaperLib.Combinatorics.Words.Primitivity`), periodic-word prefix identities, primitivity
characterizations, Lyndon–Schützenberger commutation (Section 3, Lemma 2 ),
unique primitive-root decompositions, equality criteria for $\omega$-powers $u^\omega = v^\omega$,
and first-difference alignment for periodic words (under standard Lean axioms).

## Source correspondence

Corresponds to `main.tex` Section 2 (, `main.tex:84`)
and Section 3 (, Lemma , `main.tex:101–103`, plus support for Lemma
, `main.tex:94–97`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1905_04746

/-! ### Finite word power utilities and proper-power predicates -/

/-- Nonemptiness of `u.wordPow k` when `u ≠ []` and `1 ≤ k`. -/
theorem wordPow_ne_nil {α : Type*} {u : List α} {k : ℕ} (hu : u ≠ []) (hk : 1 ≤ k) :
    u.wordPow k ≠ [] := by
  rw [ne_eq, List.wordPow_eq_nil_iff]
  rintro (rfl | rfl)
  · omega
  · exact hu rfl

/-- Any two powers of the same finite word commute: $u^m u^n = u^n u^m$. -/
theorem wordPow_comm {α : Type*} (u : List α) (m n : ℕ) :
    u.wordPow m ++ u.wordPow n = u.wordPow n ++ u.wordPow m := by
  rw [← List.wordPow_add, ← List.wordPow_add, Nat.add_comm]

/-- Taking `m * u.length` letters of `u.wordPow k` for `m ≤ k` yields `u.wordPow m`. -/
theorem take_wordPow_mul_length {α : Type*} (u : List α) {m k : ℕ} (hmk : m ≤ k) :
    (u.wordPow k).take (m * u.length) = u.wordPow m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmk
  rw [List.wordPow_add, List.take_left' (List.length_wordPow u m)]

/-- Dropping `m * u.length` letters of `u.wordPow k` yields `u.wordPow (k - m)`. -/
theorem drop_wordPow_mul_length {α : Type*} (u : List α) (m k : ℕ) :
    (u.wordPow k).drop (m * u.length) = u.wordPow (k - m) := by
  by_cases hmk : m ≤ k
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmk
    rw [List.wordPow_add, Nat.add_sub_cancel_left, List.drop_left' (List.length_wordPow u m)]
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hmk), List.wordPow_zero,
      List.drop_eq_nil_of_le (by rw [List.length_wordPow]; exact Nat.mul_le_mul_right _ (by omega))]

/-- A finite word `w` is a proper power if `w = u.wordPow k` for some word `u` and integer
`k ≥ 2`. -/
def IsProperPower {α : Type*} (w : List α) : Prop :=
  ∃ (u : List α) (k : ℕ), 2 ≤ k ∧ w = u.wordPow k

theorem isProperPower_def {α : Type*} (w : List α) :
    IsProperPower w = (∃ (u : List α) (k : ℕ), 2 ≤ k ∧ w = u.wordPow k) := by rfl

@[simp, grind =]
theorem isProperPower_iff {α : Type*} {w : List α} :
    IsProperPower w ↔ ∃ (u : List α) (k : ℕ), 2 ≤ k ∧ w = u.wordPow k := Iff.rfl

/-- A finite word `w` is a (non-negative) power of `u` if `w = u.wordPow k` for some `k : ℕ`. -/
def IsPowerOf {α : Type*} (w u : List α) : Prop :=
  ∃ k : ℕ, w = u.wordPow k

theorem isPowerOf_def {α : Type*} (w u : List α) :
    IsPowerOf w u = (∃ k : ℕ, w = u.wordPow k) := by rfl

@[simp, grind =]
theorem isPowerOf_iff {α : Type*} {w u : List α} :
    IsPowerOf w u ↔ ∃ k : ℕ, w = u.wordPow k := Iff.rfl

/-- Every finite word is the `1`-st power of itself. -/
theorem IsPowerOf.refl {α : Type*} (u : List α) : IsPowerOf u u :=
  ⟨1, (List.wordPow_one u).symm⟩

/-- The empty word is the `0`-th power of every finite word. -/
theorem IsPowerOf.nil {α : Type*} (u : List α) : IsPowerOf [] u :=
  ⟨0, (List.wordPow_zero u).symm⟩

/-- Concatenating two powers of `z` yields a power of `z`. -/
theorem IsPowerOf.append {α : Type*} {w v z : List α}
    (hw : IsPowerOf w z) (hv : IsPowerOf v z) : IsPowerOf (w ++ v) z := by
  rcases hw with ⟨m, rfl⟩; rcases hv with ⟨n, rfl⟩
  exact ⟨m + n, (List.wordPow_add z m n).symm⟩

/-- Transitivity of `IsPowerOf`: a power of a power of `z` is a power of `z`. -/
theorem IsPowerOf.trans {α : Type*} {w v z : List α} (hwv : IsPowerOf w v) (hvz : IsPowerOf v z) :
    IsPowerOf w z := by
  rcases hwv with ⟨m, rfl⟩; rcases hvz with ⟨n, rfl⟩
  exact ⟨n * m, (List.wordPow_mul z n m).symm⟩

/-- Any two words that are powers of a common word commute. -/
theorem IsPowerOf.commute_of_common {α : Type*} {w v z : List α}
    (hw : IsPowerOf w z) (hv : IsPowerOf v z) : w ++ v = v ++ w := by
  rcases hw with ⟨m, rfl⟩; rcases hv with ⟨n, rfl⟩
  exact wordPow_comm z m n

/-- A finite word `w` is a proper power of `u` if `w = u.wordPow k` for some integer `k ≥ 2`. -/
def IsProperPowerOf {α : Type*} (w u : List α) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ w = u.wordPow k

theorem isProperPowerOf_def {α : Type*} (w u : List α) :
    IsProperPowerOf w u = (∃ k : ℕ, 2 ≤ k ∧ w = u.wordPow k) := by rfl

@[simp, grind =]
theorem isProperPowerOf_iff {α : Type*} {w u : List α} :
    IsProperPowerOf w u ↔ ∃ k : ℕ, 2 ≤ k ∧ w = u.wordPow k := Iff.rfl

/-- Every proper power of `u` is a power of `u`. -/
theorem IsProperPowerOf.isPowerOf {α : Type*} {w u : List α} (h : IsProperPowerOf w u) :
    IsPowerOf w u := by
  rcases h with ⟨k, _, rfl⟩
  exact ⟨k, rfl⟩

/-- Every proper power of `u` is a proper power. -/
theorem IsProperPowerOf.isProperPower {α : Type*} {w u : List α} (h : IsProperPowerOf w u) :
    IsProperPower w :=
  ⟨u, h⟩

/-! ### Periodic-word prefix and power identities -/

/-- The prefix of length `u.length` of `List.periodicWord u hu` is `u`. -/
theorem infPrefix_periodicWord_length {α : Type*} {u : List α} (hu : u ≠ []) :
    List.infPrefix (List.periodicWord u hu) u.length = u := by
  refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
  rw [List.getElem_infPrefix, List.periodicWord_of_lt u hu hi₂]

/-- Shifting a slice of `List.periodicWord u hu` by a multiple of `u.length` equals `infPrefix`. -/
theorem infSlice_periodicWord_mul_length {α : Type*} {u : List α} (hu : u ≠ []) (k n : ℕ) :
    List.infSlice (List.periodicWord u hu) (k * u.length) n =
      List.infPrefix (List.periodicWord u hu) n := by
  refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
  rw [List.getElem_infSlice, List.getElem_infPrefix, Nat.add_comm, List.periodicWord_add_mul_length]

/-- The prefix of length `k * u.length` of `List.periodicWord u hu` equals `u.wordPow k`. -/
theorem infPrefix_periodicWord_mul {α : Type*} {u : List α} (hu : u ≠ []) (k : ℕ) :
    List.infPrefix (List.periodicWord u hu) (k * u.length) = u.wordPow k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, List.infPrefix_add, ih, infSlice_periodicWord_mul_length hu k u.length,
      infPrefix_periodicWord_length hu, List.wordPow_succ']

/-- The periodic extension of a positive power `u.wordPow k` (`1 ≤ k`) equals the periodic
extension of `u`. -/
theorem periodicWord_wordPow {α : Type*} {u : List α} {k : ℕ} (hu : u ≠ []) (hk : 1 ≤ k) :
    List.periodicWord (u.wordPow k) (wordPow_ne_nil hu hk) = List.periodicWord u hu := by
  funext n
  have hmod_lt : n % (u.wordPow k).length < (u.wordPow k).length :=
    Nat.mod_lt _ (List.length_pos_of_ne_nil (wordPow_ne_nil hu hk))
  rw [List.periodicWord_def, List.getElem_wordPow hmod_lt, List.periodicWord_def]
  have hdvd : u.length ∣ (u.wordPow k).length := by
    rw [List.length_wordPow]
    exact dvd_mul_left _ _
  simp only [Nat.mod_mod_of_dvd n hdvd]

/-- For a nonempty word `u` and any `m : ℕ`, the prefix of length `u.length + m` of
`List.periodicWord u hu` equals `u ++ List.infPrefix (List.periodicWord u hu) m`. -/
theorem infPrefix_periodicWord_length_add {α : Type*} {u : List α} (hu : u ≠ []) (m : ℕ) :
    List.infPrefix (List.periodicWord u hu) (u.length + m) =
      u ++ List.infPrefix (List.periodicWord u hu) m := by
  rw [List.infPrefix_add, infPrefix_periodicWord_length hu]
  have hslice := infSlice_periodicWord_mul_length hu 1 m
  rw [Nat.one_mul] at hslice
  rw [hslice]

/-! ### Primitivity, Lyndon–Schützenberger commutation, and primitive roots -/

/-- A nonempty finite word is primitive if and only if it is not a proper power. -/
theorem isPrimitive_iff_not_isProperPower {α : Type*} {w : List α} (hw : w ≠ []) :
    List.IsPrimitive w ↔ ¬ IsProperPower w := by
  simp only [List.isPrimitive_iff_not_exists_wordPow, isProperPower_iff, hw, ne_eq,
    not_false_eq_true, true_and]

/-- The empty word is a proper power (`[] = ([] : List α).wordPow 2`), whereas
`List.IsPrimitive []` is false. -/
theorem isProperPower_nil {α : Type*} : IsProperPower ([] : List α) :=
  ⟨[], 2, le_rfl, (List.wordPow_nil 2).symm⟩

/-- Every primitive word `w` satisfies `¬ IsProperPower w`. -/
theorem not_isProperPower_of_isPrimitive {α : Type*} {w : List α} (hw : List.IsPrimitive w) :
    ¬ IsProperPower w :=
  (isPrimitive_iff_not_isProperPower hw.ne_nil).mp hw

/-- If a primitive word `w` equals `u.wordPow k`, then `k = 1` and `u = w`. -/
theorem eq_one_and_eq_of_isPrimitive_eq_wordPow {α : Type*} {w u : List α} {k : ℕ}
    (hw : List.IsPrimitive w) (heq : w = u.wordPow k) : k = 1 ∧ u = w :=
  ((List.isPrimitive_iff_forall_eq_wordPow.mp hw).2 u k heq).symm

/-- **Lyndon–Schützenberger commutation theorem** (Lemma 2 ): two finite words `u` and
`v` commute (`u ++ v = v ++ u`) if and only if they are powers of a common finite word `z`. -/
theorem commute_iff_exists_common_power {α : Type*} {u v : List α} :
    u ++ v = v ++ u ↔ ∃ z : List α, IsPowerOf u z ∧ IsPowerOf v z := by
  refine ⟨fun hcomm ↦ ?_, fun ⟨z, hu, hv⟩ ↦ hu.commute_of_common hv⟩
  by_cases hne : u ≠ [] ∨ v ≠ []
  · obtain ⟨z, _, i, j, rfl, rfl⟩ := List.eq_wordPow_of_append_eq_append hcomm hne
    exact ⟨z, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
  · rw [not_or, not_ne_iff, not_ne_iff] at hne
    rcases hne with ⟨rfl, rfl⟩
    exact ⟨[], ⟨0, rfl⟩, ⟨0, rfl⟩⟩

/-- If a primitive word `u` commutes with a finite word `v`, then `v` is a power of `u`. -/
theorem isPowerOf_of_isPrimitive_of_commute {α : Type*} {u v : List α}
    (hu : List.IsPrimitive u) (hcomm : u ++ v = v ++ u) : IsPowerOf v u := by
  obtain ⟨z, ⟨m, hum⟩, hvz⟩ := commute_iff_exists_common_power.mp hcomm
  obtain ⟨_, rfl⟩ := eq_one_and_eq_of_isPrimitive_eq_wordPow hu hum
  exact hvz

/-- Every nonempty finite word decomposes as a positive power of a primitive word. -/
theorem exists_primitive_root {α : Type*} {w : List α} (hw : w ≠ []) :
    ∃ r : List α, List.IsPrimitive r ∧ ∃ k : ℕ, 1 ≤ k ∧ w = r.wordPow k := by
  obtain ⟨r, hr, -⟩ := List.existsUnique_isPrimitive_wordPow hw
  exact ⟨r, hr⟩

/-- **Uniqueness of primitive roots**: if a nonempty word `w` is written as `r₁.wordPow k₁` and
`r₂.wordPow k₂` with primitive `r₁, r₂` and positive exponents `k₁, k₂ ≥ 1`, then `r₁ = r₂` and
`k₁ = k₂`. -/
theorem primitive_root_unique {α : Type*} {w r₁ r₂ : List α} {k₁ k₂ : ℕ}
    (hr₁ : List.IsPrimitive r₁) (hr₂ : List.IsPrimitive r₂)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (h₁ : w = r₁.wordPow k₁) (h₂ : w = r₂.wordPow k₂) : r₁ = r₂ ∧ k₁ = k₂ :=
  hr₁.eq_of_wordPow_eq_wordPow hr₂ hk₁ hk₂ (h₁.symm.trans h₂)

/-! ### Periodic-word equality and first-difference alignment -/

/-- Two nonempty finite words generate the same periodic infinite word (`u^ω = v^ω`) if and only
if they commute (`u ++ v = v ++ u`). -/
theorem periodicWord_eq_iff_commute {α : Type*} {u v : List α} (hu : u ≠ []) (hv : v ≠ []) :
    List.periodicWord u hu = List.periodicWord v hv ↔ u ++ v = v ++ u := by
  constructor
  · intro heq
    have h1 : List.infPrefix (List.periodicWord u hu) (u.length + v.length) = u ++ v := by
      rw [infPrefix_periodicWord_length_add hu v.length, heq, infPrefix_periodicWord_length hv]
    have h2 : List.infPrefix (List.periodicWord v hv) (v.length + u.length) = v ++ u := by
      rw [infPrefix_periodicWord_length_add hv u.length, ← heq, infPrefix_periodicWord_length hu]
    rw [← h1, ← h2, heq, Nat.add_comm]
  · intro hcomm
    obtain ⟨z, ⟨m, rfl⟩, ⟨n, rfl⟩⟩ := commute_iff_exists_common_power.mp hcomm
    have hz : z ≠ [] := fun h0 ↦ hu (by simp [h0])
    have hm : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ hu (by simp [h0])
    have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ hv (by simp [h0])
    rw [periodicWord_wordPow hz hm, periodicWord_wordPow hz hn]

/-- Two primitive words with equal periodic extensions are equal. -/
theorem eq_of_isPrimitive_of_periodicWord_eq {α : Type*} {u v : List α}
    (hu : List.IsPrimitive u) (hv : List.IsPrimitive v)
    (heq : List.periodicWord u hu.ne_nil = List.periodicWord v hv.ne_nil) : u = v := by
  have hcomm : u ++ v = v ++ u := (periodicWord_eq_iff_commute hu.ne_nil hv.ne_nil).mp heq
  obtain ⟨z, ⟨m, hum⟩, ⟨n, hvn⟩⟩ := commute_iff_exists_common_power.mp hcomm
  obtain ⟨_, rfl⟩ := eq_one_and_eq_of_isPrimitive_eq_wordPow hu hum
  exact (eq_one_and_eq_of_isPrimitive_eq_wordPow hv hvn).2

private theorem periodicWord_append_eq_of_agree {α : Type*} {u v : List α}
    (hu : u ≠ []) (hv : v ≠ []) {k : ℕ} (hk : k < u.length + v.length)
    (hagree : ∀ j < k, List.periodicWord u hu j = List.periodicWord v hv j) :
    ∀ j ≤ k,
      List.periodicWord (u ++ v) (List.append_ne_nil_of_left_ne_nil hu v) j =
        List.periodicWord u hu j := by
  intro j hj
  have hj_len : j < (u ++ v).length := by rw [List.length_append]; exact lt_of_le_of_lt hj hk
  rw [List.periodicWord_of_lt (u ++ v) (List.append_ne_nil_of_left_ne_nil hu v) hj_len]
  by_cases hju : j < u.length
  · rw [List.getElem_append_left hju, List.periodicWord_of_lt u hu hju]
  · have hge : u.length ≤ j := Nat.le_of_not_lt hju
    have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
    have hi_v : j - u.length < v.length := by rw [List.length_append] at hj_len; omega
    rw [List.getElem_append_right hge, ← List.periodicWord_of_lt v hv hi_v,
      ← hagree (j - u.length) (by omega)]
    have hper := List.periodicWord_add_length u hu (j - u.length)
    rw [Nat.sub_add_cancel hge] at hper
    exact hper.symm

/-- **First-difference alignment for periodic words**: if two nonempty finite words `u` and `v`
have distinct periodic extensions (`List.periodicWord u hu ≠ List.periodicWord v hv`), then the
least index `k` at which `u^ω` and `v^ω` differ satisfies `k < u.length + v.length`, `(u ++ v)^ω`
agrees with `u^ω` at every index `j ≤ k`, and `(v ++ u)^ω` agrees with `v^ω` at every index
`j ≤ k`. -/
theorem exists_first_diff_periodicWord {α : Type*} {u v : List α}
    (hu : u ≠ []) (hv : v ≠ [])
    (hne : List.periodicWord u hu ≠ List.periodicWord v hv) :
    ∃ k : ℕ, k < u.length + v.length ∧
      (∀ j < k, List.periodicWord u hu j = List.periodicWord v hv j) ∧
      List.periodicWord u hu k ≠ List.periodicWord v hv k ∧
      (∀ j ≤ k, List.periodicWord (u ++ v) (List.append_ne_nil_of_left_ne_nil hu v) j =
        List.periodicWord u hu j) ∧
      (∀ j ≤ k, List.periodicWord (v ++ u) (List.append_ne_nil_of_left_ne_nil hv u) j =
        List.periodicWord v hv j) := by
  classical
  have hex : ∃ n : ℕ, List.periodicWord u hu n ≠ List.periodicWord v hv n := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  set k := Nat.find hex
  have hk_ne : List.periodicWord u hu k ≠ List.periodicWord v hv k := Nat.find_spec hex
  have hk_min : ∀ j < k, List.periodicWord u hu j = List.periodicWord v hv j := fun j hj ↦ by
    have hnot := Nat.find_min hex hj; push Not at hnot; exact hnot
  have hk_lt : k < u.length + v.length := by
    by_contra hge
    have hle : u.length + v.length ≤ k := Nat.le_of_not_lt hge
    have hpref_eq : List.infPrefix (List.periodicWord u hu) (u.length + v.length) =
        List.infPrefix (List.periodicWord v hv) (u.length + v.length) := by
      refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
      rw [List.getElem_infPrefix, List.getElem_infPrefix, List.length_infPrefix] at *
      exact hk_min j (lt_of_lt_of_le hj₁ hle)
    have hlhs : List.infPrefix (List.periodicWord u hu) (u.length + v.length) = u ++ v := by
      rw [infPrefix_periodicWord_length_add hu v.length]
      congr 1; refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
      rw [List.getElem_infPrefix, List.length_infPrefix] at *
      rw [hk_min j (by omega), List.periodicWord_of_lt v hv hj₂]
    have hrhs : List.infPrefix (List.periodicWord v hv) (u.length + v.length) = v ++ u := by
      rw [Nat.add_comm u.length v.length, infPrefix_periodicWord_length_add hv u.length]
      congr 1; refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
      rw [List.getElem_infPrefix, List.length_infPrefix] at *
      rw [← hk_min j (by omega), List.periodicWord_of_lt u hu hj₂]
    rw [hlhs, hrhs] at hpref_eq
    exact hne ((periodicWord_eq_iff_commute hu hv).mpr hpref_eq)
  refine ⟨k, hk_lt, hk_min, hk_ne,
    periodicWord_append_eq_of_agree hu hv hk_lt hk_min,
    periodicWord_append_eq_of_agree hv hu (by omega) fun j hj ↦ (hk_min j hj).symm⟩

end Papers.arxiv_1905_04746
