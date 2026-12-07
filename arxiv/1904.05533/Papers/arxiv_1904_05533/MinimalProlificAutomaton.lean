module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murray Tannock, Michael Albert, "Prolific
   Compositions", arXiv:1904.05533 (v4), https://arxiv.org/abs/1904.05533v4, DOI:
   https://doi.org/10.23638/DMTCS-21-2-10. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_05533.ProlificAutomaton
public import Papers.arxiv_1904_05533.UniqueMinimalProlific

/-!
# Section 4 (Part 2): Automaton Minimal Prolificity and the Pruned DAG `A`

Formalization under standard Lean axioms of Section 4 (`minimalprolific.tex:9-41, 157-259`) of
Michael Albert and Murray Tannock, *Prolific Compositions* (`arXiv:1904.05533v4`,
`DMTCS 21(2):10, 2019`). The family `M_k` (`0 ≤ k ≤ 8`) and Conjecture 1 are formalized in
`Papers.arxiv_1904_05533.FamilyM`.

## Main results

- **Prepending ones (Theorem 4.1, , and Corollary)**: `prependOnes`,
  `automatonRun_consOne`, `isProlific_cons_iff`, `isMinimalProlific_consOne`,
  `minProlific_consOne`, `isMinimalProlific_prependOnes`.
- **Self-prolific prefix concatenation (Theorem 4.5, `minimalprolific.tex:157-206`)**:
  `split_of_isProlific_borderOnes_append`, `isProlific_borderOnes_append`,
  `isMinimalProlific_borderOnes_append`.
- **Pruned minimal-prolific DAG automaton `A` (`minimalprolific.tex:214-259`)**: `minIntervalLeft`,
  `minAutomatonStep`, `minAutomatonRun`, `minAutomatonAccepts`, soundness
  `isProlific_of_minAutomatonAccepts`, completeness `minAutomatonAccepts_of_isMinimalProlific`,
  finite DAG enumerator `minAutomatonWords`, computable characterization
  `minProlific_eq_filter_minAutomatonWords`, minimal-weight extraction
  `isMinimalProlific_of_min_size` and termination `eq_minProlific_of_avoiding_empty`,
  Example 4.6 (`exMinAutomaton1221`), and `minProlific_1221`.
-/

public section

namespace Papers.arxiv_1904_05533

open Combinatorics
open scoped Finset

/-! ### 1. Theorem 4.1 & Corollary: Prepending Parts of Size One (`minimalprolific.tex:9-41`) -/
section PrependOnes

/-- Prepend `n` parts of size `1` to `u` (`\underbrace{1\dots1}_{n\text{ times}}u`). -/
@[expose] def prependOnes : ℕ → Comp → Comp
  | 0, u => u
  | n + 1, u => (prependOnes n u).consOne

@[simp, grind =] theorem prependOnes_zero (u : Comp) : prependOnes 0 u = u := rfl

@[simp, grind =] theorem prependOnes_succ (n : ℕ) (u : Comp) :
    prependOnes (n + 1) u = (prependOnes n u).consOne := rfl

@[simp, grind =] theorem blocks_prependOnes (n : ℕ) (u : Comp) :
    (prependOnes n u).blocks = List.replicate n 1 ++ u.blocks := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prependOnes, ih, List.replicate_succ]

theorem prependOnes_eq_iterate (n : ℕ) (u : Comp) :
    prependOnes n u = PosComposition.consOne^[n] u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prependOnes_succ, ih, Function.iterate_succ_apply']

private lemma part_consOne_zero (u : Comp) :
    u.consOne.part ⟨0, u.consOne.length_pos⟩ = 1 := rfl

private lemma part_consOne_succ (u : Comp) {k : ℕ} (hk : k < u.length) :
    u.consOne.part ⟨k + 1, by simpa using Nat.succ_lt_succ hk⟩ = u.part ⟨k, hk⟩ := rfl

private lemma prefixStep_consOne_zero (u : Comp) (x : ℕ+) :
    prefixStep u.consOne 0 x = 1 := by
  rw [prefixStep_def]
  have h1x : (1 : ℕ+) ≤ x := x.pos
  rw [dite_eq_left u.consOne.length_pos, part_consOne_zero, ite_eq_left h1x]

private lemma prefixStep_consOne_succ (u : Comp) (p : ℕ) (x : ℕ+) :
    prefixStep u.consOne (1 + p) x = 1 + prefixStep u p x := by
  rw [prefixStep_def, prefixStep_def]; by_cases hp : p < u.length
  · have hp1 : 1 + p < u.consOne.length := by rw [PosComposition.length_consOne]; omega
    rw [dite_eq_left hp1, dite_eq_left hp]
    have hpart : u.consOne.part ⟨1 + p, hp1⟩ = u.part ⟨p, hp⟩ := by
      simpa only [Nat.add_comm 1 p] using part_consOne_succ u hp
    rw [hpart]; split_ifs <;> omega
  · have hp1 : ¬ (1 + p < u.consOne.length) := by rw [PosComposition.length_consOne]; omega
    rw [dite_eq_right hp1, dite_eq_right hp]

private lemma lastOneIdx_consOne_succ {u : Comp} (hu₁ : u.first = 1) (p : ℕ) :
    (lastOneIdx u.consOne (PosComposition.first_consOne u) (1 + p)).1 =
      (lastOneIdx u hu₁ p).1 + 1 := by
  let hcons₁ := PosComposition.first_consOne u
  let j := lastOneIdx u hu₁ p
  have hj1 : j.1 + 1 < u.consOne.length := by
    rw [PosComposition.length_consOne]; exact Nat.succ_lt_succ j.isLt
  have hj_le : (⟨j.1 + 1, hj1⟩ : Fin u.consOne.length) ≤ lastOneIdx u.consOne hcons₁ (1 + p) :=
    le_lastOneIdx hcons₁ (by dsimp; have := lastOneIdx_val_le u hu₁ p; omega)
      (by rw [part_consOne_succ]; exact part_lastOneIdx u hu₁ p)
  have h1_lt : 1 < u.consOne.length := by
    rw [PosComposition.length_consOne]; exact Nat.succ_lt_succ u.length_pos
  have h1_part : u.consOne.part ⟨1, h1_lt⟩ = 1 := by
    rw [part_consOne_succ u u.length_pos, ← PosComposition.first_eq_part_zero, hu₁]
  have h1_le : (⟨1, h1_lt⟩ : Fin u.consOne.length) ≤ lastOneIdx u.consOne hcons₁ (1 + p) :=
    le_lastOneIdx hcons₁ (by dsimp; omega) h1_part
  have hpos : 0 < (lastOneIdx u.consOne hcons₁ (1 + p)).1 :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one h1_le
  have hlast_lt : (lastOneIdx u.consOne hcons₁ (1 + p)).1 < u.length + 1 := by
    rw [← PosComposition.length_consOne u]
    exact (lastOneIdx u.consOne hcons₁ (1 + p)).isLt
  let k : Fin u.length := ⟨(lastOneIdx u.consOne hcons₁ (1 + p)).1 - 1, by omega⟩
  have hk_part : u.part k = 1 := by
    have h := part_lastOneIdx u.consOne hcons₁ (1 + p)
    rw [← part_consOne_succ u k.isLt]
    exact (congrArg u.consOne.part (Fin.ext (by dsimp [k]; omega))).trans h
  have hk_le : k ≤ j := le_lastOneIdx hu₁
    (by have := lastOneIdx_val_le u.consOne hcons₁ (1 + p); dsimp [k]; omega) hk_part
  change j.1 + 1 ≤ (lastOneIdx u.consOne hcons₁ (1 + p)).1 at hj_le
  change k.1 ≤ j.1 at hk_le; dsimp [k] at hk_le; omega

private lemma localSuffixLen_consOne_succ {u : Comp} (hu₁ : u.first = 1) (p : ℕ) :
    localSuffixLen u.consOne (PosComposition.first_consOne u) (1 + p) =
      localSuffixLen u hu₁ p := by
  rw [localSuffixLen_def, localSuffixLen_def]
  rw [lastOneIdx_consOne_succ hu₁ p, PosComposition.length_consOne]; omega

private lemma automatonStep_consOne_init {u : Comp} (hu₁ : u.first = 1) (x : ℕ+) :
    automatonStep u.consOne (PosComposition.first_consOne u) (automatonInit u.consOne) x =
      (1, u.length) := by
  rw [automatonStep_def, automatonInit_def, prefixStep_consOne_zero]
  have hpos : 0 < u.consOne.length ∧ u.consOne.length ≤ u.consOne.length :=
    ⟨u.consOne.length_pos, le_rfl⟩
  have h1x : (1 : ℕ+) ≤ x := x.pos
  rw [dite_eq_left hpos]; simp only [Nat.sub_self]
  rw [part_consOne_zero, ite_eq_left h1x, PosComposition.length_consOne, Nat.add_sub_cancel,
    show (1 : ℕ) = 1 + 0 from rfl, localSuffixLen_consOne_succ hu₁ 0]
  exact congrArg (1, ·) (max_eq_left (Nat.le_of_lt (localSuffixLen_lt_length u hu₁ 0)))

private lemma automatonStep_consOne_shift {u : Comp} (hu₁ : u.first = 1) {p s : ℕ}
    (hs : s ≤ u.length) (x : ℕ+) :
    automatonStep u.consOne (PosComposition.first_consOne u) (1 + p, s) x =
      (1 + (automatonStep u hu₁ (p, s) x).1, (automatonStep u hu₁ (p, s) x).2) := by
  rw [automatonStep_def, automatonStep_def]
  rw [prefixStep_consOne_succ, localSuffixLen_consOne_succ hu₁]
  by_cases h : 0 < s ∧ s ≤ u.length
  · have h' : 0 < s ∧ s ≤ u.consOne.length := by rw [PosComposition.length_consOne]; omega
    rw [dite_eq_left h', dite_eq_left h]
    have hlt : u.length - s < u.length := by omega
    have hidx : (⟨u.consOne.length - s, by omega⟩ : Fin u.consOne.length) =
        ⟨(u.length - s) + 1, by simpa using Nat.succ_lt_succ hlt⟩ := by
      apply Fin.ext; change u.consOne.length - s = u.length - s + 1
      rw [PosComposition.length_consOne]; omega
    rw [hidx, part_consOne_succ u hlt]
  · have h' : ¬ (0 < s ∧ s ≤ u.consOne.length) := by rw [PosComposition.length_consOne]; omega
    rw [dite_eq_right h', dite_eq_right h]

private lemma foldl_automatonStep_consOne_shift {u : Comp} (hu₁ : u.first = 1) (δ : List ℕ+)
    {p s : ℕ} (hs : s ≤ u.length) :
    δ.foldl (automatonStep u.consOne (PosComposition.first_consOne u)) (1 + p, s) =
      (1 + (δ.foldl (automatonStep u hu₁) (p, s)).1,
        (δ.foldl (automatonStep u hu₁) (p, s)).2) := by
  induction δ generalizing p s with
  | nil => rfl
  | cons y tl ih =>
    rw [List.foldl_cons, List.foldl_cons, automatonStep_consOne_shift hu₁ hs y]
    have hs' : (automatonStep u hu₁ (p, s) y).2 ≤ u.length := by
      refine max_le ?_ (localSuffixLen_le_length u hu₁ _); split_ifs <;> omega
    exact ih hs'

/-- Running the `1u`-prolificity automaton on `x :: δ` shifts the state of `u` on `δ` by `1` in
the prefix coordinate and preserves the suffix requirement (`minimalprolific.tex:15-18`). -/
theorem automatonRun_consOne {u : Comp} (hu₁ : u.first = 1) (x : ℕ+) (δ : List ℕ+) :
    automatonRun u.consOne (PosComposition.first_consOne u) (x :: δ) =
      (1 + (automatonRun u hu₁ δ).1, (automatonRun u hu₁ δ).2) := by
  rw [automatonRun_def, automatonRun_def, List.foldl_cons, automatonStep_consOne_init hu₁ x]
  exact foldl_automatonStep_consOne_shift hu₁ δ (p := 0) (s := u.length) le_rfl

/-- No singleton composition `[x]` is prolific for `1u`. -/
theorem not_isProlific_consOne_singleton (u : Comp) (x : ℕ+) :
    ¬ IsProlific u.consOne (PosComposition.singleton x) := fun h ↦ by
  have hlen := length_le_of_isProlific h
  rw [PosComposition.length_singleton, PosComposition.length_consOne] at hlen
  have := u.length_pos; omega

/-- Whenever `u.first = 1`, `x :: δ` is `1u`-prolific iff `δ` is `u`-prolific. -/
theorem isProlific_cons_iff {u : Comp} (hu₁ : u.first = 1) (x : ℕ+) (δ : Comp) :
    IsProlific u.consOne ⟨x :: δ.blocks, List.cons_ne_nil x δ.blocks⟩ ↔ IsProlific u δ := by
  rw [isProlific_iff_suffixReqBlocks_nil (PosComposition.first_consOne u),
    isProlific_iff_suffixReqBlocks_nil hu₁, suffixReqBlocks_eq_nil_iff, suffixReqBlocks_eq_nil_iff]
  rw [suffixReqLen_def, suffixReqLen_def, automatonRun_consOne hu₁ x δ.blocks]

private lemma compLe_tail_of_cons_le_consOne {x : ℕ+} {δ γ : Comp}
    (hle : compLe ⟨x :: δ.blocks, List.cons_ne_nil x δ.blocks⟩ γ.consOne) : compLe δ γ := by
  rw [compLe_def, PosComposition.le_iff] at hle ⊢
  change Order.DominatedSubword (· ≤ ·) (x :: δ.blocks) (1 :: γ.blocks) at hle
  rw [Order.dominatedSubword_cons_cons_iff] at hle
  rcases hle with ⟨_, hδ⟩ | hsub
  · exact hδ
  · exact ((List.sublist_cons_self x δ.blocks).dominatedSubword).trans hsub

private lemma eq_one_of_cons_le_consOne_self {x : ℕ+} {γ : Comp}
    (hle : compLe ⟨x :: γ.blocks, List.cons_ne_nil x γ.blocks⟩ γ.consOne) : x = 1 := by
  rw [compLe_def, PosComposition.le_iff] at hle
  change Order.DominatedSubword (· ≤ ·) (x :: γ.blocks) (1 :: γ.blocks) at hle
  rw [Order.dominatedSubword_cons_cons_iff] at hle
  rcases hle with ⟨hx1, _⟩ | hsub
  · exact le_antisymm hx1 x.pos
  · have := Order.DominatedSubword.length_le hsub; simp at this

/-- **Theorem 4.1** (, `minimalprolific.tex:9-35`):
if `γ` is minimally `u`-prolific, then `1γ` is minimally `(1u)`-prolific. -/
theorem isMinimalProlific_consOne {u γ : Comp} (hγ : IsMinimalProlific u γ) :
    IsMinimalProlific u.consOne γ.consOne := by
  have hu₁ : u.first = 1 := first_eq_one_of_isProlific hγ.1
  rw [isMinimalProlific_iff] at hγ ⊢
  refine ⟨(isProlific_cons_iff hu₁ 1 γ).mpr hγ.1, fun w hw hwle ↦ ?_⟩
  rcases w with ⟨_ | ⟨x, _ | ⟨y, tl⟩⟩, hne⟩
  · exact absurd rfl hne
  · exact absurd hw (not_isProlific_consOne_singleton u x)
  · let δ : Comp := ⟨y :: tl, List.cons_ne_nil y tl⟩
    have hδ_pro : IsProlific u δ := (isProlific_cons_iff hu₁ x δ).mp hw
    have hδ_eq : δ = γ := hγ.2 δ hδ_pro (compLe_tail_of_cons_le_consOne hwle)
    have hcomp_eq : (⟨x :: y :: tl, hne⟩ : Comp) =
        ⟨x :: γ.blocks, List.cons_ne_nil x γ.blocks⟩ :=
      PosComposition.ext (congrArg (x :: ·) (congrArg PosComposition.blocks hδ_eq))
    have hle' : compLe ⟨x :: γ.blocks, List.cons_ne_nil x γ.blocks⟩ γ.consOne :=
      hcomp_eq ▸ hwle
    have hx1 : x = 1 := eq_one_of_cons_le_consOne_self hle'
    apply PosComposition.ext; change x :: δ.blocks = 1 :: γ.blocks; rw [hx1, hδ_eq]

/-- Complete minimal basis image under prepending `1` when `u.first = 1`. -/
theorem minProlific_consOne {u : Comp} (hu₁ : u.first = 1) :
    minProlific u.consOne = (minProlific u).image PosComposition.consOne := by
  ext w; rw [mem_minProlific_iff, Finset.mem_image]; constructor
  · intro hw
    rcases w with ⟨_ | ⟨x, _ | ⟨y, tl⟩⟩, hne⟩
    · exact absurd rfl hne
    · exact absurd hw.1 (not_isProlific_consOne_singleton u x)
    · let δ : Comp := ⟨y :: tl, List.cons_ne_nil y tl⟩
      have hδ_pro : IsProlific u δ := (isProlific_cons_iff hu₁ x δ).mp hw.1
      have h1_pro : IsProlific u.consOne δ.consOne := (isProlific_cons_iff hu₁ 1 δ).mpr hδ_pro
      have h1_le : compLe δ.consOne ⟨x :: δ.blocks, List.cons_ne_nil x δ.blocks⟩ := by
        rw [compLe_def, PosComposition.le_iff]
        change Order.DominatedSubword (· ≤ ·) (1 :: δ.blocks) (x :: δ.blocks)
        exact Order.DominatedSubword.cons₂ (x.pos : (1 : ℕ+) ≤ x) (Order.DominatedSubword.refl _)
      have hcons_eq : δ.consOne = ⟨x :: δ.blocks, List.cons_ne_nil x δ.blocks⟩ :=
        (isMinimalProlific_iff.mp hw).2 δ.consOne h1_pro h1_le
      refine ⟨δ, mem_minProlific_iff.mpr (isMinimalProlific_iff.mpr ⟨hδ_pro, fun δ' hδ' hle ↦ ?_⟩),
        hcons_eq⟩
      have hcon : compLe δ'.consOne δ.consOne := by
        rw [compLe_def, PosComposition.le_iff] at hle ⊢
        exact Order.DominatedSubword.cons₂ le_rfl hle
      have hpro' : IsProlific u.consOne δ'.consOne := (isProlific_cons_iff hu₁ 1 δ').mpr hδ'
      exact PosComposition.ext (List.tail_eq_of_cons_eq
        (congrArg PosComposition.blocks
          ((isMinimalProlific_iff.mp hw).2 δ'.consOne hpro' (hcons_eq ▸ hcon))))
  · rintro ⟨γ, hγ, rfl⟩; exact isMinimalProlific_consOne (mem_minProlific_iff.mp hγ)

/-- **Corollary to Theorem 4.1** (`minimalprolific.tex:37-41`): prepending `n` ones preserves
minimal prolificity. -/
theorem isMinimalProlific_prependOnes (n : ℕ) {u γ : Comp} (hγ : IsMinimalProlific u γ) :
    IsMinimalProlific (prependOnes n u) (prependOnes n γ) := by
  induction n with
  | zero => exact hγ
  | succ n ih => exact isMinimalProlific_consOne ih

end PrependOnes

/-! ### 2. Theorem 4.5: Concatenating Self-Prolific Prefix (`minimalprolific.tex:157-206`) -/
section ConcatSelfProlific

private lemma borderOnes_adj_one_left {α : List ℕ+} (hself : IsSelfProlific (borderOnes α))
    {k : ℕ} (hk : k < α.length + 1) :
    (borderOnes α).part ⟨k, by rw [length_borderOnes]; omega⟩ = 1 ∨
      (borderOnes α).part ⟨k + 1, by rw [length_borderOnes]; omega⟩ = 1 := by
  have hbet : HasOneBetweenGtOne (borderOnes α) :=
    (isSelfProlific_iff (borderOnes α)).mp hself |>.2.2
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact Or.inl (by rw [← PosComposition.first_eq_part_zero]; exact first_borderOnes α)
  · by_contra! hne
    obtain ⟨j, hj1, hj2, _⟩ := hbet ⟨k, by rw [length_borderOnes]; omega⟩
      ⟨k + 1, by rw [length_borderOnes]; omega⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      (lt_of_le_of_ne ((borderOnes α).part _).pos (Ne.symm hne.1))
      (lt_of_le_of_ne ((borderOnes α).part _).pos (Ne.symm hne.2))
    have : k < j.1 := hj1; have : j.1 < k + 1 := hj2; omega

private lemma list_getElem_eq_of {T : Type*} {l₁ l₂ : List T} (h : l₁ = l₂) {i j : ℕ}
    (hij : i = j) (hi : i < l₁.length) (hj : j < l₂.length) : l₁[i]'hi = l₂[j]'hj := by
  subst h hij; rfl

private def concatBorder (α β : List ℕ+) : Comp :=
  ⟨(1 :: α) ++ (borderOnes β).blocks, List.cons_ne_nil 1 _⟩

private lemma blocks_concatBorder (α β : List ℕ+) :
    (concatBorder α β).blocks = (1 :: α) ++ (borderOnes β).blocks := rfl

private lemma first_concatBorder (α β : List ℕ+) : (concatBorder α β).first = 1 := rfl

private lemma length_concatBorder (α β : List ℕ+) :
    (concatBorder α β).length = (α.length + 1) + (borderOnes β).length := by
  rw [PosComposition.length_def, blocks_concatBorder, List.length_append, List.length_cons,
    ← PosComposition.length_def]

private lemma part_concatBorder_left {α β : List ℕ+} {i : ℕ} (hi : i < α.length + 1)
    (hi' : i < (concatBorder α β).length := by
      have hBp := (borderOnes β).length_pos; rw [length_concatBorder]; omega) :
    (concatBorder α β).part ⟨i, hi'⟩ =
      (borderOnes α).part ⟨i, by rw [length_borderOnes]; omega⟩ := by
  have hi_cb : i < ((1 :: α) ++ (borderOnes β).blocks).length := hi'
  have hi_l : i < (1 :: α).length := by simp; omega
  have hi_bo : i < (1 :: (α ++ [1])).length := by simp; omega
  have h1 : (concatBorder α β).part ⟨i, hi'⟩ =
      ((1 :: α) ++ (borderOnes β).blocks)[i]'hi_cb := rfl
  have h2 : (borderOnes α).part ⟨i, by rw [length_borderOnes]; omega⟩ =
      (1 :: (α ++ [1]))[i]'hi_bo := rfl
  rw [h1, h2, List.getElem_append_left hi_l]
  rcases i with _ | i
  · rfl
  · have hi_a : i < α.length := by omega
    simp only [List.getElem_cons_succ, List.getElem_append_left hi_a]

private lemma part_concatBorder_right {α β : List ℕ+} {k : ℕ} (hk : k < (borderOnes β).length)
    (hk' : (α.length + 1) + k < (concatBorder α β).length := by
      rw [length_concatBorder]; omega) :
    (concatBorder α β).part ⟨(α.length + 1) + k, hk'⟩ = (borderOnes β).part ⟨k, hk⟩ := by
  have hk_cb : (α.length + 1) + k < ((1 :: α) ++ (borderOnes β).blocks).length := hk'
  have hge : (1 :: α).length ≤ α.length + 1 + k := by simp
  have h1 : (concatBorder α β).part ⟨(α.length + 1) + k, hk'⟩ =
      ((1 :: α) ++ (borderOnes β).blocks)[(α.length + 1) + k]'hk_cb := rfl
  rw [h1, List.getElem_append_right hge]
  exact list_getElem_eq_of rfl (by simp) _ hk

private lemma lastOneIdx_prefix_of_selfProlific {α β : List ℕ+}
    (hself : IsSelfProlific (borderOnes α)) {p : ℕ} (hp : p < α.length + 1) :
    (p = 0 ∨ (concatBorder α β).part ⟨p, by
        have hBp := (borderOnes β).length_pos; rw [length_concatBorder]; omega⟩ > 1 →
      p - 1 ≤ (lastOneIdx (concatBorder α β) (first_concatBorder α β) p).1) ∧
    p ≤ (lastOneIdx (concatBorder α β) (first_concatBorder α β) (p + 1)).1 := by
  let u := concatBorder α β
  have hu₁ : u.first = 1 := first_concatBorder α β
  have hlen_u : u.length = (α.length + 1) + (borderOnes β).length := length_concatBorder α β
  have hBp : 0 < (borderOnes β).length := (borderOnes β).length_pos
  have hm1 : u.part ⟨α.length + 1, by rw [hlen_u]; omega⟩ = 1 :=
    (part_concatBorder_right (α := α) (β := β) (k := 0) hBp).trans
      ((PosComposition.first_eq_part_zero _).symm.trans (first_borderOnes β))
  constructor
  · rintro (rfl | hgt)
    · exact Nat.zero_le _
    · rcases Nat.eq_zero_or_pos p with rfl | _
      · exact Nat.zero_le _
      · have hp1_lt : p - 1 < α.length + 1 := by omega
        rcases borderOnes_adj_one_left hself hp1_lt with h1 | h1
        · have hu1 : u.part ⟨p - 1, by rw [hlen_u]; omega⟩ = 1 :=
            (part_concatBorder_left hp1_lt).trans h1
          exact le_lastOneIdx hu₁ (by dsimp; omega) hu1
        · have heq : (⟨p - 1 + 1, by rw [length_borderOnes]; omega⟩ :
              Fin (borderOnes α).length) = ⟨p, by rw [length_borderOnes]; omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hu1 : u.part ⟨p, by rw [hlen_u]; omega⟩ = 1 :=
            (part_concatBorder_left hp).trans (heq ▸ h1)
          exact absurd hu1 (ne_of_gt hgt)
  · by_cases hpm : p + 1 = α.length + 1
    · exact Nat.le_trans (Nat.le_succ p)
        (le_lastOneIdx (j := ⟨p + 1, by rw [hlen_u]; omega⟩) hu₁ le_rfl
          ((congrArg u.part (Fin.ext hpm)).trans hm1))
    · have hp_lt : p < α.length + 1 := hp
      rcases borderOnes_adj_one_left hself hp_lt with h1 | h1
      · exact le_lastOneIdx hu₁ (by dsimp; omega) ((part_concatBorder_left hp_lt).trans h1)
      · have hle : p ≤ p + 1 := Nat.le_succ p
        have hp1_a : p + 1 < α.length + 1 := by omega
        have hidx : (⟨p + 1, by rw [hlen_u]; omega⟩ : Fin u.length) ≤
            lastOneIdx u hu₁ (p + 1) :=
          le_lastOneIdx hu₁ (by dsimp; omega) ((part_concatBorder_left hp1_a).trans h1)
        exact Nat.le_trans hle hidx

private lemma prefixStep_append_shift (α β : List ℕ+) (q : ℕ) (x : ℕ+) :
    prefixStep (concatBorder α β) (α.length + 1 + q) x =
      (α.length + 1) + prefixStep (borderOnes β) q x := by
  have hlen_u := length_concatBorder α β
  rw [prefixStep_def, prefixStep_def]; by_cases hq : q < (borderOnes β).length
  · have hq' : α.length + 1 + q < (concatBorder α β).length := by rw [hlen_u]; omega
    rw [dite_eq_left hq', dite_eq_left hq, part_concatBorder_right hq]
    split_ifs <;> omega
  · have hq' : ¬ (α.length + 1 + q < (concatBorder α β).length) := by rw [hlen_u]; omega
    rw [dite_eq_right hq', dite_eq_right hq]

private lemma localSuffixLen_append_shift (α β : List ℕ+) (q : ℕ) :
    localSuffixLen (concatBorder α β) (first_concatBorder α β) (α.length + 1 + q) =
      localSuffixLen (borderOnes β) (first_borderOnes β) q := by
  let u := concatBorder α β
  have hu₁ : u.first = 1 := first_concatBorder α β
  let m := α.length + 1
  have hlen_u : u.length = m + (borderOnes β).length := length_concatBorder α β
  let jβ := lastOneIdx (borderOnes β) (first_borderOnes β) q
  have hj1 : m + jβ.1 < u.length := by rw [hlen_u]; exact Nat.add_lt_add_left jβ.isLt m
  have hj_le : (⟨m + jβ.1, hj1⟩ : Fin u.length) ≤ lastOneIdx u hu₁ (m + q) :=
    le_lastOneIdx hu₁
      (by dsimp; have := lastOneIdx_val_le (borderOnes β) (first_borderOnes β) q; omega)
      ((part_concatBorder_right jβ.isLt).trans
        (part_lastOneIdx (borderOnes β) (first_borderOnes β) q))
  have hm_le : (⟨m, by rw [hlen_u]; exact Nat.lt_add_of_pos_right (borderOnes β).length_pos⟩ :
      Fin u.length) ≤ lastOneIdx u hu₁ (m + q) :=
    le_lastOneIdx hu₁ (by dsimp; omega)
      ((part_concatBorder_right (k := 0) (borderOnes β).length_pos).trans
        ((PosComposition.first_eq_part_zero _).symm.trans (first_borderOnes β)))
  have hlast_lt : (lastOneIdx u hu₁ (m + q)).1 < m + (borderOnes β).length := by
    rw [← hlen_u]; exact (lastOneIdx u hu₁ (m + q)).isLt
  let k : Fin (borderOnes β).length := ⟨(lastOneIdx u hu₁ (m + q)).1 - m, by omega⟩
  have hk_le : k ≤ jβ := le_lastOneIdx (first_borderOnes β)
    (by have := lastOneIdx_val_le u hu₁ (m + q)
        change m ≤ (lastOneIdx u hu₁ (m + q)).1 at hm_le
        dsimp [k]; omega)
    (by change m ≤ (lastOneIdx u hu₁ (m + q)).1 at hm_le
        have hidx : (⟨m + k.1, by rw [hlen_u]; exact Nat.add_lt_add_left k.isLt m⟩ :
            Fin u.length) = lastOneIdx u hu₁ (m + q) := Fin.ext (by dsimp [k]; omega)
        rw [← part_concatBorder_right (α := α) k.isLt, hidx]; exact part_lastOneIdx u hu₁ (m + q))
  have hlast : (lastOneIdx u hu₁ (m + q)).1 = m + jβ.1 := by
    change m + jβ.1 ≤ (lastOneIdx u hu₁ (m + q)).1 at hj_le
    change k.1 ≤ jβ.1 at hk_le; change m ≤ (lastOneIdx u hu₁ (m + q)).1 at hm_le
    dsimp [k] at hk_le; omega
  have h1 : localSuffixLen (concatBorder α β) (first_concatBorder α β) (α.length + 1 + q) =
      u.length - 1 - (lastOneIdx u hu₁ (m + q)).1 := rfl
  have h2 : localSuffixLen (borderOnes β) (first_borderOnes β) q =
      (borderOnes β).length - 1 - jβ.1 := rfl
  rw [h1, h2, hlast, hlen_u]; omega

private lemma automatonStep_append_shift (α β : List ℕ+) {q s : ℕ}
    (hs : s ≤ (borderOnes β).length) (x : ℕ+) :
    automatonStep (concatBorder α β) (first_concatBorder α β) (α.length + 1 + q, s) x =
      (α.length + 1 + (automatonStep (borderOnes β) (first_borderOnes β) (q, s) x).1,
        (automatonStep (borderOnes β) (first_borderOnes β) (q, s) x).2) := by
  let u := concatBorder α β
  let m := α.length + 1
  have hlen_u : u.length = m + (borderOnes β).length := length_concatBorder α β
  rw [automatonStep_def, automatonStep_def]
  rw [prefixStep_append_shift, localSuffixLen_append_shift]
  by_cases h : 0 < s ∧ s ≤ (borderOnes β).length
  · have h' : 0 < s ∧ s ≤ u.length := by rw [hlen_u]; omega
    rw [dite_eq_left h', dite_eq_left h]
    have hltβ : (borderOnes β).length - s < (borderOnes β).length := by omega
    have hidx : (⟨u.length - s, by omega⟩ : Fin u.length) =
        ⟨m + ((borderOnes β).length - s), by rw [hlen_u]; omega⟩ :=
      Fin.ext (by change u.length - s = m + ((borderOnes β).length - s); omega)
    rw [hidx, part_concatBorder_right hltβ]
  · have h' : ¬ (0 < s ∧ s ≤ u.length) := by rw [hlen_u]; intro h1; exact h ⟨h1.1, hs⟩
    rw [dite_eq_right h', dite_eq_right h]

private lemma foldl_automatonStep_append_shift (α β : List ℕ+) (w : List ℕ+) {q s : ℕ}
    (hs : s ≤ (borderOnes β).length) :
    w.foldl (automatonStep (concatBorder α β) (first_concatBorder α β)) (α.length + 1 + q, s) =
      (α.length + 1 + (w.foldl (automatonStep (borderOnes β) (first_borderOnes β)) (q, s)).1,
        (w.foldl (automatonStep (borderOnes β) (first_borderOnes β)) (q, s)).2) := by
  induction w generalizing q s with
  | nil => rfl
  | cons x tl ih =>
    rw [List.foldl_cons, List.foldl_cons, automatonStep_append_shift α β hs x]
    have hs' : (automatonStep (borderOnes β) (first_borderOnes β) (q, s) x).2 ≤
        (borderOnes β).length := by
      refine max_le ?_ (localSuffixLen_le_length (borderOnes β) _ _); split_ifs <;> omega
    exact ih hs'

private lemma automatonRun_append_split {α β : List ℕ+}
    (hself : IsSelfProlific (borderOnes α)) (w : List ℕ+) :
    ((automatonRun (concatBorder α β) (first_concatBorder α β) w).1 < α.length + 1 ∧
      (automatonRun (concatBorder α β) (first_concatBorder α β) w).2 =
        (α.length + 1) + (borderOnes β).length -
          (automatonRun (concatBorder α β) (first_concatBorder α β) w).1) ∨
      ∃ w₁ w₂ : List ℕ+, w = w₁ ++ w₂ ∧ w₁ ≠ [] ∧
        automatonRun (concatBorder α β) (first_concatBorder α β) w₁ =
          (α.length + 1, (borderOnes β).length) ∧
        automatonRun (concatBorder α β) (first_concatBorder α β) w =
          (α.length + 1 + (automatonRun (borderOnes β) (first_borderOnes β) w₂).1,
            (automatonRun (borderOnes β) (first_borderOnes β) w₂).2) := by
  let u := concatBorder α β
  let hu₁ : u.first = 1 := first_concatBorder α β
  let m := α.length + 1; let B := (borderOnes β).length
  have hlen_u : u.length = m + B := length_concatBorder α β
  induction w using List.reverseRecOn with
  | nil =>
    exact Or.inl ⟨by rw [automatonRun_def, automatonInit_def, List.foldl_nil]; dsimp; omega,
      by rw [automatonRun_def, automatonInit_def, List.foldl_nil]; exact hlen_u⟩
  | append_singleton w₀ x ih =>
    rcases ih with ⟨hp, hs⟩ | ⟨w₁, w₂, hsplit, hw₁_ne, hw₁_run, hw_run⟩
    · have hrun_step : automatonRun u hu₁ (w₀ ++ [x]) =
          automatonStep u hu₁ (automatonRun u hu₁ w₀) x := by
        rw [automatonRun_def, automatonRun_def, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
      set st := automatonRun u hu₁ w₀
      have hst_len : st.2 ≤ u.length := suffixReqLen_le_length u hu₁ w₀
      have hs_pos : 0 < st.2 ∧ st.2 ≤ u.length := ⟨by omega, hst_len⟩
      have hidx_eq : u.length - st.2 = st.1 := by rw [hlen_u, hs]; omega
      have hpart_lt : st.1 < u.length := by rw [hlen_u]; omega
      have hfin_eq : (⟨u.length - st.2, by omega⟩ : Fin u.length) = ⟨st.1, hpart_lt⟩ :=
        Fin.ext hidx_eq
      by_cases hux : u.part ⟨st.1, hpart_lt⟩ ≤ x
      · have hstep_eq : automatonStep u hu₁ st x =
            (st.1 + 1, max (st.2 - 1) (localSuffixLen u hu₁ (st.1 + 1))) := by
          rw [automatonStep_def, prefixStep_def]
          rw [dite_eq_left hpart_lt, dite_eq_left hs_pos, hfin_eq, ite_eq_left hux,
            ite_eq_left hux]
        have hsuf : localSuffixLen u hu₁ (st.1 + 1) ≤ st.2 - 1 := by
          have hl := (lastOneIdx_prefix_of_selfProlific (β := β) hself hp).2
          have hu_eq : localSuffixLen u hu₁ (st.1 + 1) =
              u.length - 1 - (lastOneIdx (concatBorder α β)
                (first_concatBorder α β) (st.1 + 1)).1 := rfl
          omega
        have hstep_val : automatonStep u hu₁ st x = (st.1 + 1, st.2 - 1) := by
          rw [hstep_eq, max_eq_left hsuf]
        by_cases hreach : st.1 + 1 = m
        · refine Or.inr ⟨w₀ ++ [x], [], by simp,
            List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil x _), ?_, ?_⟩
          · change automatonRun u hu₁ (w₀ ++ [x]) = (m, B)
            rw [hrun_step, hstep_val]; exact Prod.ext hreach (by omega)
          · change automatonRun u hu₁ (w₀ ++ [x]) = _
            rw [hrun_step, hstep_val]
            simp only [automatonRun_def, automatonInit_def, List.foldl_nil]
            exact Prod.ext (by omega) (by omega)
        · refine Or.inl ?_
          change (automatonRun u hu₁ (w₀ ++ [x])).1 < m ∧
            (automatonRun u hu₁ (w₀ ++ [x])).2 = m + B - (automatonRun u hu₁ (w₀ ++ [x])).1
          rw [hrun_step, hstep_val]
          exact ⟨by omega, by omega⟩
      · have hstep_eq : automatonStep u hu₁ st x =
            (st.1, max st.2 (localSuffixLen u hu₁ st.1)) := by
          rw [automatonStep_def, prefixStep_def]
          rw [dite_eq_left hpart_lt, dite_eq_left hs_pos, hfin_eq, ite_eq_right hux,
            ite_eq_right hux]
        have hsuf : localSuffixLen u hu₁ st.1 ≤ st.2 := by
          have hl := (lastOneIdx_prefix_of_selfProlific (β := β) hself hp).1 (Or.inr
            (lt_of_le_of_ne (u.part _).pos fun h1 ↦ hux (h1 ▸ x.pos)))
          have hu_eq : localSuffixLen u hu₁ st.1 =
              u.length - 1 - (lastOneIdx (concatBorder α β)
                (first_concatBorder α β) st.1).1 := rfl
          omega
        refine Or.inl ?_
        change (automatonRun u hu₁ (w₀ ++ [x])).1 < m ∧
          (automatonRun u hu₁ (w₀ ++ [x])).2 = m + B - (automatonRun u hu₁ (w₀ ++ [x])).1
        rw [hrun_step, hstep_eq, max_eq_left hsuf]
        exact ⟨hp, hs⟩
    · refine Or.inr ⟨w₁, w₂ ++ [x], by rw [hsplit, List.append_assoc], hw₁_ne, hw₁_run, ?_⟩
      change (w₀ ++ [x]).foldl (automatonStep u hu₁) (automatonInit u) = _
      rw [hsplit, List.append_assoc, List.foldl_append]
      change (w₂ ++ [x]).foldl (automatonStep u hu₁) (automatonRun u hu₁ w₁) = _
      rw [hw₁_run]
      change (w₂ ++ [x]).foldl (automatonStep (concatBorder α β) (first_concatBorder α β))
        (α.length + 1 + 0, (borderOnes β).length) = _
      rw [foldl_automatonStep_append_shift α β (w₂ ++ [x]) (q := 0) le_rfl]; rfl

/-- If `1α1` is self-prolific and `w` is `(1α1β1)`-prolific, then `w` splits as `w₁ ++ w₂` where
`1α` embeds into `w₁` and `w₂` is a nonempty `(1β1)`-prolific composition. -/
theorem split_of_isProlific_borderOnes_append {α β : List ℕ+}
    (hself : IsSelfProlific (borderOnes α)) {w : Comp}
    (hw : IsProlific ⟨(1 :: α) ++ (borderOnes β).blocks, List.cons_ne_nil 1 _⟩ w) :
    ∃ w₁ : Comp, ∃ w₂ : Comp, w.blocks = w₁.blocks ++ w₂.blocks ∧
      Order.DominatedSubword (· ≤ ·) (1 :: α) w₁.blocks ∧ IsProlific (borderOnes β) w₂ := by
  let u := concatBorder α β
  have hu₁ : u.first = 1 := first_concatBorder α β
  let m := α.length + 1; let B := (borderOnes β).length
  have hw' : IsProlific u w := hw
  have hzero : (automatonRun u hu₁ w.blocks).2 = 0 :=
    (suffixReqBlocks_eq_nil_iff hu₁ w.blocks).mp ((isProlific_iff_suffixReqBlocks_nil hu₁ w).mp hw')
  rcases automatonRun_append_split (β := β) hself w.blocks with
    ⟨hp, hs⟩ | ⟨w₁, w₂, hsplit, hw₁_ne, hw₁_run, hw_run⟩
  · have hB_pos : 0 < B := (borderOnes β).length_pos
    change (automatonRun u hu₁ w.blocks).1 < m at hp
    change (automatonRun u hu₁ w.blocks).2 = m + B - (automatonRun u hu₁ w.blocks).1 at hs
    omega
  · have hzero2 : (automatonRun (borderOnes β) (first_borderOnes β) w₂).2 = 0 := by
      have := congrArg Prod.snd hw_run
      change (automatonRun u hu₁ w.blocks).2 =
        (automatonRun (borderOnes β) (first_borderOnes β) w₂).2 at this
      omega
    have hw₂_ne : w₂ ≠ [] := by
      intro hnil; rw [hnil, automatonRun_def, automatonInit_def, List.foldl_nil] at hzero2
      exact absurd hzero2 (borderOnes β).length_pos.ne'
    let c₁ : Comp := ⟨w₁, hw₁_ne⟩; let c₂ : Comp := ⟨w₂, hw₂_ne⟩
    refine ⟨c₁, c₂, hsplit, ?_, ?_⟩
    · have htake : u.blocks.take m = 1 :: α := by
        rw [blocks_concatBorder]
        have hlen : (1 :: α).length = m := by simp [m]
        rw [← hlen, List.take_left]
      have hm_le : m ≤ u.length := by rw [length_concatBorder]; omega
      have hmax : maxPrefixLen u w₁ = m := by rw [← automatonRun_fst u hu₁ w₁, hw₁_run]
      exact htake ▸ (le_maxPrefixLen_iff_dominatedSubword hm_le w₁).mp hmax.ge
    · exact (isProlific_iff_suffixReqBlocks_nil (first_borderOnes β) c₂).mpr
        ((suffixReqBlocks_eq_nil_iff (first_borderOnes β) w₂).mpr hzero2)

/-- Concatenating `1α` before a `(1β1)`-prolific composition yields a `(1α1β1)`-prolific
composition whenever `1α1` is self-prolific (`minimalprolific.tex:157-174`). -/
theorem isProlific_borderOnes_append {α β : List ℕ+} (hself : IsSelfProlific (borderOnes α))
    {w₂ : Comp} (hw₂ : IsProlific (borderOnes β) w₂) :
    IsProlific ⟨(1 :: α) ++ (borderOnes β).blocks, List.cons_ne_nil 1 _⟩
      ⟨(1 :: α) ++ w₂.blocks, List.cons_ne_nil 1 _⟩ := by
  let u := concatBorder α β
  let hu₁ : u.first = 1 := first_concatBorder α β
  let m := α.length + 1; let B := (borderOnes β).length
  have hlen_u : u.length = m + B := length_concatBorder α β
  have hprefix_run : automatonRun u hu₁ (1 :: α) = (m, B) := by
    suffices ∀ k, k ≤ m → automatonRun u hu₁ ((1 :: α).take k) = (k, m + B - k) by
      simpa [m, List.take_length] using this m le_rfl
    intro k hk; induction k with
    | zero => simp only [List.take_zero, automatonRun_def, automatonInit_def, List.foldl_nil,
        tsub_zero, hlen_u]
    | succ k ih =>
      have hk_lt : k < m := hk
      have htake : (1 :: α).take (k + 1) = (1 :: α).take k ++ [(1 :: α)[k]'hk_lt] :=
        List.take_succ_eq_append_getElem hk_lt
      have hrun_step : automatonRun u hu₁ ((1 :: α).take (k + 1)) =
          automatonStep u hu₁ (automatonRun u hu₁ ((1 :: α).take k)) ((1 :: α)[k]'hk_lt) := by
        rw [htake, automatonRun_def, automatonRun_def]
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hrun_step, ih (Nat.le_of_lt hk_lt)]
      have hk_u : k < u.length := by rw [hlen_u]; have := (borderOnes β).length_pos; omega
      have hpart : u.part ⟨k, hk_u⟩ = (1 :: α)[k]'hk_lt := by
        change ((1 :: α) ++ (borderOnes β).blocks)[k]'_ = _; exact List.getElem_append_left hk_lt
      have hs_pos : 0 < m + B - k ∧ m + B - k ≤ u.length := by
        have := (borderOnes β).length_pos; rw [hlen_u]; omega
      rw [automatonStep_def, prefixStep_def]
      rw [dite_eq_left hk_u, dite_eq_left hs_pos]
      have hfin : (⟨u.length - (m + B - k), by omega⟩ : Fin u.length) = ⟨k, hk_u⟩ :=
        Fin.ext (by change u.length - (m + B - k) = k; omega)
      rw [hfin, hpart, ite_eq_left le_rfl, ite_eq_left le_rfl]
      have hsuf : localSuffixLen u hu₁ (k + 1) ≤ m + B - k - 1 := by
        have hl := (lastOneIdx_prefix_of_selfProlific (β := β) hself hk_lt).2
        have hu_eq : localSuffixLen u hu₁ (k + 1) =
            u.length - 1 - (lastOneIdx (concatBorder α β)
              (first_concatBorder α β) (k + 1)).1 := rfl
        omega
      rw [max_eq_left hsuf]; exact Prod.ext rfl (by omega)
  let v : Comp := ⟨(1 :: α) ++ w₂.blocks, List.cons_ne_nil 1 _⟩
  change IsProlific u v
  rw [isProlific_iff_suffixReqBlocks_nil hu₁ v, suffixReqBlocks_eq_nil_iff, suffixReqLen_def]
  change (v.blocks.foldl (automatonStep u hu₁) (automatonInit u)).2 = 0
  rw [show v.blocks = (1 :: α) ++ w₂.blocks from rfl, List.foldl_append]
  change (w₂.blocks.foldl (automatonStep u hu₁) (automatonRun u hu₁ (1 :: α))).2 = 0
  rw [hprefix_run]
  change (w₂.blocks.foldl (automatonStep (concatBorder α β) (first_concatBorder α β))
    (α.length + 1 + 0, (borderOnes β).length)).2 = 0
  rw [foldl_automatonStep_append_shift α β w₂.blocks (q := 0) le_rfl]
  exact (suffixReqBlocks_eq_nil_iff (first_borderOnes β) w₂.blocks).mp
    ((isProlific_iff_suffixReqBlocks_nil (first_borderOnes β) w₂).mp hw₂)

/-- **Theorem 4.5** (`minimalprolific.tex:157-206`):
if `1α1` is self-prolific and `1γ1` is minimally `(1β1)`-prolific, then `1α1γ1` is minimally
`(1α1β1)`-prolific. -/
theorem isMinimalProlific_borderOnes_append {α β γ : List ℕ+}
    (hself : IsSelfProlific (borderOnes α))
    (hmin : IsMinimalProlific (borderOnes β) (borderOnes γ)) :
    IsMinimalProlific ⟨(1 :: α) ++ (borderOnes β).blocks, List.cons_ne_nil 1 _⟩
      ⟨(1 :: α) ++ (borderOnes γ).blocks, List.cons_ne_nil 1 _⟩ := by
  let u := concatBorder α β
  let v := concatBorder α γ
  let m := α.length + 1
  change IsMinimalProlific u v
  rw [isMinimalProlific_iff]; refine ⟨isProlific_borderOnes_append hself hmin.1, fun w hw hwle ↦ ?_⟩
  obtain ⟨w₁, w₂, hsplit, hdom₁, hw₂_pro⟩ := split_of_isProlific_borderOnes_append hself hw
  obtain ⟨e, he⟩ := compLe_iff_exists_orderEmbedding.mp hwle
  have hlen₁_ge : m ≤ w₁.length := by
    have := Order.DominatedSubword.length_le hdom₁; simpa [m, PosComposition.length_def] using this
  have hlen_w : w.length = w₁.length + w₂.length := by
    rw [PosComposition.length_def, hsplit, List.length_append]; rfl
  have hlen_v : v.length = m + (borderOnes γ).length := length_concatBorder α γ
  have hj_w : ∀ j : Fin w₂.length, w₁.length + j.1 < w.length := fun j ↦ by
    rw [hlen_w]; exact Nat.add_lt_add_left j.isLt w₁.length
  have hw2_part : ∀ j : Fin w₂.length, w₂.part j = w.part ⟨w₁.length + j.1, hj_w j⟩ := fun j ↦ by
    have hlen1 : w₁.blocks.length = w₁.length := (PosComposition.length_def w₁).symm
    have hlt_app : w₁.length + j.1 < (w₁.blocks ++ w₂.blocks).length := by
      rw [← hsplit]; exact hj_w j
    have hge : w₁.blocks.length ≤ w₁.length + j.1 := by omega
    have h1 : w.part ⟨w₁.length + j.1, hj_w j⟩ =
        (w₁.blocks ++ w₂.blocks)[w₁.length + j.1]'hlt_app :=
      list_getElem_eq_of hsplit rfl (hj_w j) hlt_app
    have h2 : (w₁.blocks ++ w₂.blocks)[w₁.length + j.1]'hlt_app = w₂.blocks[j.1]'j.isLt :=
      (List.getElem_append_right hge).trans (list_getElem_eq_of rfl (by omega) _ j.isLt)
    exact (h1.trans h2).symm
  let idx_last : Fin w.length := ⟨w₁.length - 1, by have := w₁.length_pos; omega⟩
  have hlt_m : (e idx_last).1 < m := by
    by_contra! hm_le
    have hlt_tail : ∀ j : Fin w₂.length, m + 1 ≤ (e ⟨w₁.length + j.1, hj_w j⟩).1 := fun j ↦ by
      have h1 : idx_last < ⟨w₁.length + j.1, hj_w j⟩ :=
        Fin.mk_lt_mk.mpr (by have := w₁.length_pos; omega)
      have h2 := e.strictMono h1; change (e idx_last).1 < (e ⟨w₁.length + j.1, hj_w j⟩).1 at h2
      omega
    have hsub : compLt w₂ (borderOnes γ) := by
      let γtail : Comp := ⟨γ ++ [1], List.append_ne_nil_of_right_ne_nil γ (List.cons_ne_nil 1 [])⟩
      have hlen_tail : γtail.length = γ.length + 1 := by simp [γtail, PosComposition.length_def]
      have hle_tail : compLe w₂ γtail := by
        rw [compLe_iff_exists_orderEmbedding]
        have hf_lt : ∀ j : Fin w₂.length,
            (e ⟨w₁.length + j.1, hj_w j⟩).1 - (m + 1) < γtail.length := fun j ↦ by
          have hel : (e ⟨w₁.length + j.1, hj_w j⟩).1 < m + (borderOnes γ).length :=
            hlen_v ▸ (e ⟨w₁.length + j.1, hj_w j⟩).isLt
          rw [length_borderOnes] at hel; omega
        refine ⟨OrderEmbedding.ofStrictMono (fun j ↦
            ⟨(e ⟨w₁.length + j.1, hj_w j⟩).1 - (m + 1), hf_lt j⟩)
          fun a b hab ↦ ?_, fun j ↦ ?_⟩
        · have := hlt_tail a
          have := e.strictMono (show (⟨w₁.length + a.1, hj_w a⟩ : Fin w.length) <
              ⟨w₁.length + b.1, hj_w b⟩ from Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hab _))
          simp only [Fin.lt_def]; omega
        · have hp := he ⟨w₁.length + j.1, hj_w j⟩
          have hv_part : v.part (e ⟨w₁.length + j.1, hj_w j⟩) =
              γtail.part ⟨(e ⟨w₁.length + j.1, hj_w j⟩).1 - (m + 1), hf_lt j⟩ := by
            have hge1 : m ≤ (e ⟨w₁.length + j.1, hj_w j⟩).1 := by have := hlt_tail j; omega
            have hel : (e ⟨w₁.length + j.1, hj_w j⟩).1 < m + (borderOnes γ).length :=
              hlen_v ▸ (e ⟨w₁.length + j.1, hj_w j⟩).isLt
            let k := (e ⟨w₁.length + j.1, hj_w j⟩).1 - m
            have hk_lt : k < (borderOnes γ).length := by omega
            have hm_lt : m + k < v.length := by rw [hlen_v]; exact Nat.add_lt_add_left hk_lt m
            have hcon : e ⟨w₁.length + j.1, hj_w j⟩ = ⟨m + k, hm_lt⟩ :=
              Fin.ext (by dsimp [k]; omega)
            have hv_eq := congrArg v.part hcon
            rw [hv_eq, part_concatBorder_right hk_lt]
            have hk_eq : k = ((e ⟨w₁.length + j.1, hj_w j⟩).1 - (m + 1)) + 1 := by
              have := hlt_tail j; dsimp [k]; omega
            have hr_lt : (e ⟨w₁.length + j.1, hj_w j⟩).1 - (m + 1) < (γ ++ [1]).length := hf_lt j
            have hk1_lt : ((e ⟨w₁.length + j.1, hj_w j⟩).1 - (m + 1)) + 1 <
                (1 :: (γ ++ [1])).length := by
              simp only [List.length_cons]; exact Nat.succ_lt_succ hr_lt
            change (1 :: (γ ++ [1]))[k]'hk_lt =
              (γ ++ [1])[(e ⟨w₁.length + j.1, hj_w j⟩).1 - (m + 1)]'hr_lt
            exact (list_getElem_eq_of rfl hk_eq hk_lt hk1_lt).trans (by simp)
          change w₂.part j ≤ γtail.part ⟨(e ⟨w₁.length + j.1, hj_w j⟩).1 - (m + 1), hf_lt j⟩
          rw [hw2_part j, ← hv_part]; exact hp
      have hlt1 : compLt γtail (borderOnes γ) := by
        rw [compLt_def, PosComposition.lt_iff_le_and_size_lt]
        exact ⟨by
            rw [PosComposition.le_iff]
            exact (List.sublist_cons_self 1 (γ ++ [1])).dominatedSubword,
          by simp [PosComposition.size_def, γtail, blocks_borderOnes]⟩
      exact lt_of_le_of_lt hle_tail hlt1
    exact (isMinimalProlific_iff_forall_lt.mp hmin).2 w₂ hsub hw₂_pro
  have hle_self : ∀ k (hk : k < w.length), k ≤ (e ⟨k, hk⟩).1 := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ Nat.zero_le _
    | succ n ih => exact fun hn ↦ Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
        (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))))
  have hlen₁_le : w₁.length ≤ m := by
    have h1 : idx_last.1 ≤ (e idx_last).1 := hle_self idx_last.1 idx_last.isLt
    have h2 : idx_last.1 = w₁.length - 1 := rfl
    have := w₁.length_pos; omega
  have hlen₁ : w₁.length = m := le_antisymm hlen₁_le hlen₁_ge
  have hi_w : ∀ i : Fin w₁.blocks.length, i.1 < w.length := fun i ↦ by
    rw [hlen_w, PosComposition.length_def]; exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
  have hw₁_le : Order.DominatedSubword (· ≤ ·) w₁.blocks (1 :: α) := by
    have hf_lt : ∀ i : Fin w₁.blocks.length, (e ⟨i.1, hi_w i⟩).1 < (1 :: α).length := fun i ↦ by
      have hi_lt1 : i.1 < w₁.length := i.isLt
      have hle_last : e ⟨i.1, hi_w i⟩ ≤ e idx_last :=
        e.monotone (Fin.mk_le_mk.mpr (by omega))
      have h1 : (e ⟨i.1, hi_w i⟩).1 ≤ (e idx_last).1 := hle_last
      rw [List.length_cons]; exact lt_of_le_of_lt h1 hlt_m
    refine Order.dominatedSubword_iff_exists_strictMono.mpr
      ⟨fun i ↦ ⟨(e ⟨i.1, hi_w i⟩).1, hf_lt i⟩,
        fun a b hab ↦ e.strictMono (Fin.mk_lt_mk.mpr hab), fun i ↦ ?_⟩
    have hp := he ⟨i.1, hi_w i⟩
    have hw1_p : w₁.blocks.get i = w.part ⟨i.1, hi_w i⟩ := by
      simp only [List.get_eq_getElem, PosComposition.part_def]
      exact (List.getElem_append_left i.isLt (bs := w₂.blocks)).symm.trans
        (list_getElem_eq_of hsplit.symm rfl (hsplit ▸ hi_w i) (hi_w i))
    have hv_p : (1 :: α).get ⟨(e ⟨i.1, hi_w i⟩).1, hf_lt i⟩ = v.part (e ⟨i.1, hi_w i⟩) := by
      simp only [List.get_eq_getElem, PosComposition.part_def]
      exact (List.getElem_append_left (hf_lt i) (bs := (borderOnes γ).blocks)).symm
    rw [hw1_p, hv_p]; exact hp
  have hw₁_eq : w₁.blocks = 1 :: α := (Order.DominatedSubword.antisymm hdom₁ hw₁_le).symm
  have hw₂_le : compLe w₂ (borderOnes γ) := by
    rw [compLe_iff_exists_orderEmbedding]
    have hidx_eq_m : (e idx_last).1 = m - 1 := by
      have h1 : idx_last.1 ≤ (e idx_last).1 := hle_self idx_last.1 idx_last.isLt
      have h2 : idx_last.1 = w₁.length - 1 := rfl
      omega
    have hgt : ∀ j : Fin w₂.length, idx_last < ⟨w₁.length + j.1, hj_w j⟩ := fun j ↦
      Fin.mk_lt_mk.mpr (by have := w₁.length_pos; omega)
    have hj_m : ∀ j : Fin w₂.length, m ≤ (e ⟨w₁.length + j.1, hj_w j⟩).1 := fun j ↦ by
      have := e.strictMono (hgt j); change (e idx_last).1 < _ at this; omega
    have hj_lt : ∀ j : Fin w₂.length,
        (e ⟨w₁.length + j.1, hj_w j⟩).1 - m < (borderOnes γ).length := fun j ↦ by
      have hel : (e ⟨w₁.length + j.1, hj_w j⟩).1 < m + (borderOnes γ).length :=
        hlen_v ▸ (e ⟨w₁.length + j.1, hj_w j⟩).isLt
      have hm := hj_m j; set d := (e ⟨w₁.length + j.1, hj_w j⟩).1; omega
    refine ⟨OrderEmbedding.ofStrictMono (fun j ↦
        ⟨(e ⟨w₁.length + j.1, hj_w j⟩).1 - m, hj_lt j⟩)
      fun a b hab ↦ ?_, fun j ↦ ?_⟩
    · have ha_m := hj_m a
      have := e.strictMono (show (⟨w₁.length + a.1, hj_w a⟩ : Fin w.length) <
          ⟨w₁.length + b.1, hj_w b⟩ from Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hab _))
      simp only [Fin.lt_def]; omega
    · have hp := he ⟨w₁.length + j.1, hj_w j⟩
      have hv_p : v.part (e ⟨w₁.length + j.1, hj_w j⟩) =
          (borderOnes γ).part ⟨(e ⟨w₁.length + j.1, hj_w j⟩).1 - m, hj_lt j⟩ := by
        have hm_lt : m + ((e ⟨w₁.length + j.1, hj_w j⟩).1 - m) < v.length :=
          (Nat.add_lt_add_left (hj_lt j) m).trans_eq hlen_v.symm
        have hcon : e ⟨w₁.length + j.1, hj_w j⟩ =
            ⟨m + ((e ⟨w₁.length + j.1, hj_w j⟩).1 - m), hm_lt⟩ :=
          Fin.ext (by dsimp; have := hj_m j; omega)
        have hv_eq := congrArg v.part hcon
        rw [hv_eq]; exact part_concatBorder_right (hj_lt j) hm_lt
      change w₂.part j ≤ (borderOnes γ).part ⟨(e ⟨w₁.length + j.1, hj_w j⟩).1 - m, hj_lt j⟩
      rw [hw2_part j, ← hv_p]; exact hp
  have hw₂_eq : w₂ = borderOnes γ := (isMinimalProlific_iff.mp hmin).2 w₂ hw₂_pro hw₂_le
  apply PosComposition.ext; rw [hsplit, hw₁_eq, hw₂_eq]; rfl

end ConcatSelfProlific

/-! ### 3. Pruned Minimal-Prolific DAG Automaton `A` & Example 4.6 (`minimalprolific.tex:214-259`)
-/
section PrunedAutomaton

/-- Smallest endpoint in `criticalEndpoints u` at or below `x`. -/
@[expose] def minIntervalLeft (u : Comp) (x : ℕ+) : ℕ+ :=
  ((criticalEndpoints u).filter (· ≤ x)).max'
    ⟨1, Finset.mem_filter.mpr ⟨one_mem_criticalEndpoints u, x.pos⟩⟩

/-- `minIntervalLeft u x` always belongs to `criticalEndpoints u`. -/
theorem minIntervalLeft_mem (u : Comp) (x : ℕ+) :
    minIntervalLeft u x ∈ criticalEndpoints u :=
  (Finset.mem_filter.mp (Finset.max'_mem ((criticalEndpoints u).filter (· ≤ x)) _)).1

/-- `minIntervalLeft u x` is at most `x`. -/
theorem minIntervalLeft_le (u : Comp) (x : ℕ+) : minIntervalLeft u x ≤ x :=
  (Finset.mem_filter.mp (Finset.max'_mem ((criticalEndpoints u).filter (· ≤ x)) _)).2

private lemma automatonStep_minIntervalLeft {u : Comp} (hu₁ : u.first = 1) (st : ℕ × ℕ) (x : ℕ+) :
    automatonStep u hu₁ st (minIntervalLeft u x) = automatonStep u hu₁ st x := by
  have h1 : ∀ a ∈ u.blocks, a ≤ minIntervalLeft u x ↔ a ≤ x := fun a ha ↦ by
    have ha_ce : a ∈ criticalEndpoints u := Finset.mem_insert_of_mem (List.mem_toFinset.mpr ha)
    refine ⟨fun h ↦ le_trans h (minIntervalLeft_le u x), fun h ↦ ?_⟩
    exact Finset.le_max' _ a (Finset.mem_filter.mpr ⟨ha_ce, h⟩)
  have hp : prefixStep u st.1 (minIntervalLeft u x) = prefixStep u st.1 x := by
    rw [prefixStep_def, prefixStep_def]; by_cases hlt : st.1 < u.length
    · rw [dite_eq_left hlt, dite_eq_left hlt]; have := h1 _ (u.part_mem_blocks ⟨st.1, hlt⟩)
      by_cases hc : u.part ⟨st.1, hlt⟩ ≤ minIntervalLeft u x <;>
        [rw [ite_eq_left hc, ite_eq_left (this.mp hc)];
         rw [ite_eq_right hc, ite_eq_right (mt this.mpr hc)]]
    · rw [dite_eq_right hlt, dite_eq_right hlt]
  rw [automatonStep_def, automatonStep_def, hp]; by_cases hs : 0 < st.2 ∧ st.2 ≤ u.length
  · rw [dite_eq_left hs, dite_eq_left hs]
    have := h1 _ (u.part_mem_blocks ⟨u.length - st.2, by omega⟩)
    by_cases hc : u.part ⟨u.length - st.2, by omega⟩ ≤ minIntervalLeft u x <;>
      [rw [ite_eq_left hc, ite_eq_left (this.mp hc)];
       rw [ite_eq_right hc, ite_eq_right (mt this.mpr hc)]]
  · rw [dite_eq_right hs, dite_eq_right hs]

/-- Transition function of the pruned DAG automaton `A` (`minimalprolific.tex:214-216`):
redirects self-loops and non-minimal transition labels to sink (`none`). -/
@[expose] def minAutomatonStep (u : Comp) (hu₁ : u.first = 1) (st : ℕ × ℕ) (x : ℕ+) :
    Option (ℕ × ℕ) :=
  let st' := automatonStep u hu₁ st x
  if st' = st then none
  else if x ∈ criticalEndpoints u ∧
      ∀ y ∈ criticalEndpoints u, y < x → automatonStep u hu₁ st y ≠ st' then
    some st'
  else none

/-- Sequential run of the pruned automaton `A` returning `none` if any transition hits sink. -/
@[expose] def minAutomatonRun (u : Comp) (hu₁ : u.first = 1) (w : List ℕ+) : Option (ℕ × ℕ) :=
  w.foldlM (minAutomatonStep u hu₁) (automatonInit u)

/-- Boolean acceptance predicate for the pruned DAG automaton `A`. -/
@[expose] def minAutomatonAccepts (u : Comp) (hu₁ : u.first = 1) (v : Comp) : Bool :=
  match minAutomatonRun u hu₁ v.blocks with
  | some st => decide (st.2 = 0)
  | none => false

theorem minAutomatonStep_def (u : Comp) (hu₁ : u.first = 1) (st : ℕ × ℕ) (x : ℕ+) :
    minAutomatonStep u hu₁ st x =
      if automatonStep u hu₁ st x = st then none
      else if x ∈ criticalEndpoints u ∧
          ∀ y ∈ criticalEndpoints u, y < x →
            automatonStep u hu₁ st y ≠ automatonStep u hu₁ st x then
        some (automatonStep u hu₁ st x)
      else none := rfl

theorem minAutomatonRun_def (u : Comp) (hu₁ : u.first = 1) (w : List ℕ+) :
    minAutomatonRun u hu₁ w = w.foldlM (minAutomatonStep u hu₁) (automatonInit u) := rfl

theorem minAutomatonAccepts_def (u : Comp) (hu₁ : u.first = 1) (v : Comp) :
    minAutomatonAccepts u hu₁ v =
      match minAutomatonRun u hu₁ v.blocks with
      | some st => decide (st.2 = 0)
      | none => false := rfl

theorem minAutomatonStep_iff {u : Comp} (hu₁ : u.first = 1) (st : ℕ × ℕ) (x : ℕ+)
    (st' : ℕ × ℕ) :
    minAutomatonStep u hu₁ st x = some st' ↔
      st' = automatonStep u hu₁ st x ∧ st' ≠ st ∧
        ∀ y : ℕ+, y < x → automatonStep u hu₁ st y ≠ st' := by
  dsimp only [minAutomatonStep]
  split_ifs with hloop hmin
  · exact ⟨fun h ↦ (by cases h), fun ⟨h1, h2, _⟩ ↦ absurd (h1.trans hloop) h2⟩
  · simp only [Option.some.injEq]; constructor
    · rintro rfl; refine ⟨rfl, hloop, fun y hy heq ↦ ?_⟩
      exact hmin.2 (minIntervalLeft u y) (minIntervalLeft_mem u y)
        (lt_of_le_of_lt (minIntervalLeft_le u y) hy)
        ((automatonStep_minIntervalLeft hu₁ st y).trans heq)
    · rintro ⟨rfl, _, _⟩; rfl
  · refine ⟨fun h ↦ (by cases h), fun ⟨h1, _, hall⟩ ↦ absurd ?_ hmin⟩
    refine ⟨?_, fun y _ hy heq ↦ hall y hy (heq.trans h1.symm)⟩
    by_contra hnot
    have hlt : minIntervalLeft u x < x :=
      lt_of_le_of_ne (minIntervalLeft_le u x) fun h ↦ hnot (h ▸ minIntervalLeft_mem u x)
    exact hall (minIntervalLeft u x) hlt ((automatonStep_minIntervalLeft hu₁ st x).trans h1.symm)

private lemma foldlM_minAutomatonStep_eq {u : Comp} (hu₁ : u.first = 1) (w : List ℕ+)
    (st₀ st : ℕ × ℕ) (h : w.foldlM (minAutomatonStep u hu₁) st₀ = some st) :
    w.foldl (automatonStep u hu₁) st₀ = st := by
  induction w generalizing st₀ with
  | nil => simpa using h
  | cons x tl ih =>
    rw [List.foldlM_cons] at h
    cases hm : minAutomatonStep u hu₁ st₀ x with
    | none => rw [hm] at h; cases h
    | some st₁ =>
      rw [hm] at h; dsimp at h
      have hst₁ : st₁ = automatonStep u hu₁ st₀ x := ((minAutomatonStep_iff hu₁ st₀ x st₁).mp hm).1
      rw [List.foldl_cons, ← hst₁]; exact ih st₁ h

/-- Soundness (`minimalprolific.tex:257`): every composition accepted by `A` is `u`-prolific. -/
theorem isProlific_of_minAutomatonAccepts {u : Comp} (hu₁ : u.first = 1) {v : Comp}
    (hacc : minAutomatonAccepts u hu₁ v = true) : IsProlific u v := by
  dsimp only [minAutomatonAccepts] at hacc
  cases hr : minAutomatonRun u hu₁ v.blocks with
  | none => rw [hr] at hacc; simp at hacc
  | some st =>
    rw [hr] at hacc; simp only [decide_eq_true_eq] at hacc
    rw [← automatonAccepts_iff_isProlific hu₁ v, automatonAccepts_def, decide_eq_true_eq,
      automatonRun_def, foldlM_minAutomatonStep_eq hu₁ v.blocks _ st hr, hacc]

private lemma foldlM_minAutomatonStep_of_not {u : Comp} (hu₁ : u.first = 1) (w : List ℕ+)
    (st₀ : ℕ × ℕ) (hrun : w.foldlM (minAutomatonStep u hu₁) st₀ = none) :
    ∃ (l r : List ℕ+) (x : ℕ+), w = l ++ x :: r ∧
      (l.foldlM (minAutomatonStep u hu₁) st₀).isSome ∧
      minAutomatonStep u hu₁ (l.foldl (automatonStep u hu₁) st₀) x = none := by
  induction w generalizing st₀ with
  | nil => simp at hrun
  | cons x tl ih =>
    rw [List.foldlM_cons] at hrun
    cases hm : minAutomatonStep u hu₁ st₀ x with
    | none => exact ⟨[], tl, x, rfl, rfl, hm⟩
    | some st₁ =>
      rw [hm] at hrun; dsimp at hrun
      obtain ⟨l, r, y, hsplit, hsome, hnone⟩ := ih st₁ hrun
      have hst₁ : st₁ = automatonStep u hu₁ st₀ x := ((minAutomatonStep_iff hu₁ st₀ x st₁).mp hm).1
      refine ⟨x :: l, r, y, congrArg (x :: ·) hsplit, ?_, ?_⟩
      · rw [List.foldlM_cons, hm]; exact hsome
      · rw [List.foldl_cons, ← hst₁]; exact hnone

private lemma sublist_append_erase {α : Type*} (l : List α) (a : α) (r : List α) :
    List.Sublist (l ++ r) (l ++ a :: r) :=
  (List.Sublist.refl l).append (List.sublist_cons_self a r)

/-- Completeness (`minimalprolific.tex:257`): every minimal `u`-prolific composition is accepted
by `A`. -/
theorem minAutomatonAccepts_of_isMinimalProlific {u v : Comp} (hmin : IsMinimalProlific u v) :
    minAutomatonAccepts u (first_eq_one_of_isProlific hmin.1) v = true := by
  let hu₁ := first_eq_one_of_isProlific hmin.1
  have hv_run : (automatonRun u hu₁ v.blocks).2 = 0 :=
    (suffixReqBlocks_eq_nil_iff hu₁ v.blocks).mp
      ((isProlific_iff_suffixReqBlocks_nil hu₁ v).mp hmin.1)
  dsimp only [minAutomatonAccepts]
  cases hr : minAutomatonRun u hu₁ v.blocks with
  | some st =>
    simp only [decide_eq_true_eq]
    exact (congrArg Prod.snd (foldlM_minAutomatonStep_eq hu₁ v.blocks _ st hr)).symm.trans hv_run
  | none =>
    exfalso
    obtain ⟨l, r, x, hsplit, _, hnone⟩ := foldlM_minAutomatonStep_of_not hu₁ v.blocks _ hr
    set st := l.foldl (automatonStep u hu₁) (automatonInit u)
    dsimp only [minAutomatonStep] at hnone
    by_cases hloop : automatonStep u hu₁ st x = st
    · have hl_or_r : l ++ r ≠ [] := by
        rcases l with _ | _
        · exfalso
          dsimp only [st] at hloop
          rw [List.foldl_nil, automatonInit_def, automatonStep_def, prefixStep_def] at hloop
          have h0 : 0 < u.length := u.length_pos
          have h1x : (1 : ℕ+) ≤ x := x.pos
          rw [dite_eq_left h0, ← PosComposition.first_eq_part_zero, hu₁, ite_eq_left h1x]
            at hloop
          have h1 := congrArg Prod.fst hloop; simp at h1
        · exact List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) r
      let v' : Comp := ⟨l ++ r, hl_or_r⟩
      have hv'_pro : IsProlific u v' := by
        rw [isProlific_iff_suffixReqBlocks_nil hu₁, suffixReqBlocks_eq_nil_iff, suffixReqLen_def,
          automatonRun_def]
        have heq : (l ++ x :: r).foldl (automatonStep u hu₁) (automatonInit u) =
            (l ++ r).foldl (automatonStep u hu₁) (automatonInit u) := by
          rw [List.foldl_append, List.foldl_cons,
            show l.foldl (automatonStep u hu₁) (automatonInit u) = st from rfl, hloop,
            List.foldl_append]
        rw [show v'.blocks = l ++ r from rfl, ← heq, ← hsplit]
        exact hv_run
      have hv'_lt : compLt v' v := by
        rw [compLt_def, PosComposition.lt_iff_le_and_size_lt]
        refine ⟨(PosComposition.le_iff).mpr ?_, ?_⟩
        · change Order.DominatedSubword (· ≤ ·) (l ++ r) v.blocks
          rw [hsplit]; exact (sublist_append_erase l x r).dominatedSubword
        · simp only [PosComposition.size_def, v', hsplit, List.map_append, List.map_cons,
            List.sum_append, List.sum_cons]
          have := x.pos; omega
      exact (isMinimalProlific_iff_forall_lt.mp hmin).2 v' hv'_lt hv'_pro
    · rw [ite_eq_right hloop] at hnone
      have hex : ∃ y : ℕ+, y < x ∧ automatonStep u hu₁ st y = automatonStep u hu₁ st x := by
        by_contra! hall
        have hm1 : x ∈ criticalEndpoints u := by
          by_contra hnot
          exact hall (minIntervalLeft u x) (lt_of_le_of_ne (minIntervalLeft_le u x)
            fun h ↦ hnot (h ▸ minIntervalLeft_mem u x)) (automatonStep_minIntervalLeft hu₁ st x)
        rw [ite_eq_left ⟨hm1, fun y _ hy ↦ hall y hy⟩] at hnone; cases hnone
      obtain ⟨y, hyx, hy_eq⟩ := hex
      let v' : Comp := ⟨l ++ y :: r, List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil y r)⟩
      have hv'_pro : IsProlific u v' := by
        rw [isProlific_iff_suffixReqBlocks_nil hu₁, suffixReqBlocks_eq_nil_iff, suffixReqLen_def,
          automatonRun_def]
        have heq : (l ++ y :: r).foldl (automatonStep u hu₁) (automatonInit u) =
            (l ++ x :: r).foldl (automatonStep u hu₁) (automatonInit u) := by
          rw [List.foldl_append, List.foldl_cons,
            show l.foldl (automatonStep u hu₁) (automatonInit u) = st from rfl, hy_eq,
            ← List.foldl_cons, ← List.foldl_append]
        rw [show v'.blocks = l ++ y :: r from rfl, heq, ← hsplit]
        exact hv_run
      have hv'_lt : compLt v' v := by
        rw [compLt_def, PosComposition.lt_iff_le_and_size_lt]
        refine ⟨(PosComposition.le_iff).mpr ?_, ?_⟩
        · change Order.DominatedSubword (· ≤ ·) (l ++ y :: r) v.blocks
          rw [hsplit]
          exact (Order.DominatedSubword.refl l).append
            (Order.DominatedSubword.cons₂ hyx.le (Order.DominatedSubword.refl r))
        · simp only [PosComposition.size_def, v', hsplit, List.map_append, List.map_cons,
            List.sum_append, List.sum_cons]
          have : (y : ℕ) < (x : ℕ) := hyx; omega
      exact (isMinimalProlific_iff_forall_lt.mp hmin).2 v' hv'_lt hv'_pro

private lemma automatonStep_potential_lt {u : Comp} (hu₁ : u.first = 1) {st st' : ℕ × ℕ}
    (hp : st.1 ≤ u.length) (hs : st.2 ≤ u.length) (hinv : localSuffixLen u hu₁ st.1 ≤ st.2)
    (hreach : u.length ≤ st.1 + st.2) (hne : st' ≠ st) {x : ℕ+}
    (hx : automatonStep u hu₁ st x = st') :
    st.1 + (u.length - st.2) < st'.1 + (u.length - st'.2) ∧
      st'.1 ≤ u.length ∧ st'.2 ≤ u.length ∧
      localSuffixLen u hu₁ st'.1 ≤ st'.2 ∧ u.length ≤ st'.1 + st'.2 := by
  subst hx
  have hp1 := automatonStep_fst_eq_or_add_one u hu₁ st x
  have hs1 := automatonStep_snd_eq_or_sub_one hu₁ hinv x
  have hp' : (automatonStep u hu₁ st x).1 ≤ u.length := prefixStep_le_length hp x
  have hs' : (automatonStep u hu₁ st x).2 ≤ u.length := by
    refine max_le ?_ (localSuffixLen_le_length u hu₁ _); split_ifs <;> omega
  have hinv' := localSuffixLen_le_automatonStep u hu₁ st x
  have hreach' : u.length ≤
      (automatonStep u hu₁ st x).1 + (automatonStep u hu₁ st x).2 := by
    rcases lt_or_eq_of_le hreach with hgt | heq
    · rcases hp1 with h | h <;> rcases hs1 with hs'1 | hs'1 <;> omega
    · rcases eq_or_lt_of_le (Nat.zero_le st.2) with hs0 | hspos
      · rcases hp1 with h | h <;> omega
      · rcases hs1 with hs_eq | hs_dec
        · rcases hp1 with h | h <;> omega
        · by_cases hlt : st.1 < u.length
          · have hlt2 : 0 < st.2 ∧ st.2 ≤ u.length := ⟨hspos, hs⟩
            have hsub_eq : u.length - st.2 = st.1 := by omega
            by_cases hux : u.part ⟨st.1, hlt⟩ ≤ x
            · have hp_inc : (automatonStep u hu₁ st x).1 = st.1 + 1 := by
                rw [automatonStep_def, prefixStep_def, dite_eq_left hlt, ite_eq_left hux]
              omega
            · exfalso
              have hs_ge : st.2 ≤ (automatonStep u hu₁ st x).2 := by
                rw [automatonStep_def, dite_eq_left hlt2]
                have hfin : (⟨u.length - st.2, by omega⟩ : Fin u.length) = ⟨st.1, hlt⟩ :=
                  Fin.ext hsub_eq
                rw [hfin, ite_eq_right hux]
                exact le_max_left _ _
              omega
          · omega
  refine ⟨?_, hp', hs', hinv', hreach'⟩
  rcases hp1 with hp_eq | hp_inc <;> rcases hs1 with hs_eq | hs_dec
  · exact absurd (Prod.ext hp_eq hs_eq) hne
  · have hs_pos : 0 < st.2 := by
      by_contra h0; have : st.2 = 0 := by omega
      rw [this] at hs_dec; exact hne (Prod.ext hp_eq (by omega))
    omega
  · omega
  · omega

/-- Sorted list of critical endpoints `{1} ∪ u.blocks.toFinset` for enumerating DAG labels. -/
@[expose] def criticalEndpointsList (u : Comp) : List ℕ+ :=
  (1 :: u.blocks).foldr criticalIns []

private lemma mem_criticalEndpointsList_iff (u : Comp) (x : ℕ+) :
    x ∈ criticalEndpointsList u ↔ x ∈ criticalEndpoints u := by
  have hgen : ∀ l : List ℕ+, x ∈ l.foldr criticalIns [] ↔ x ∈ l := fun l ↦ by
    induction l with
    | nil => simp
    | cons a tl ih => simp [mem_criticalIns_iff, ih]
  rw [criticalEndpointsList, hgen, List.mem_cons, criticalEndpoints_def, Finset.mem_insert,
    List.mem_toFinset]

/-- Depth-bounded path enumerator for the acyclic pruned automaton `A`
(`minimalprolific.tex:214-259`). -/
@[expose] def minAutomatonPaths (u : Comp) (hu₁ : u.first = 1) : ℕ → ℕ × ℕ → List (List ℕ+)
  | 0, _ => []
  | fuel + 1, st =>
    if st.2 = 0 then [[]]
    else (criticalEndpointsList u).flatMap fun x ↦
      match minAutomatonStep u hu₁ st x with
      | some st' => (minAutomatonPaths u hu₁ fuel st').map (x :: ·)
      | none => []

private lemma mem_minAutomatonPaths_iff {u : Comp} (hu₁ : u.first = 1) :
    ∀ (fuel : ℕ) (st : ℕ × ℕ), st.1 ≤ u.length → st.2 ≤ u.length →
      localSuffixLen u hu₁ st.1 ≤ st.2 → u.length ≤ st.1 + st.2 →
      2 * u.length - (st.1 + (u.length - st.2)) < fuel → ∀ w : List ℕ+,
      w ∈ minAutomatonPaths u hu₁ fuel st ↔
        ∃ stf : ℕ × ℕ, w.foldlM (minAutomatonStep u hu₁) st = some stf ∧ stf.2 = 0 := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ hfuel _; omega
  | succ fuel ih =>
    intro st hp hs hinv hreach hfuel w; dsimp only [minAutomatonPaths]
    by_cases hs0 : st.2 = 0
    · rw [ite_eq_left hs0]; simp only [List.mem_singleton]; constructor
      · rintro rfl; exact ⟨st, rfl, hs0⟩
      · rintro ⟨stf, hfold, hstf0⟩; cases w with
        | nil => rfl
        | cons x tl =>
          exfalso; rw [List.foldlM_cons] at hfold
          cases hm : minAutomatonStep u hu₁ st x with
          | none => rw [hm] at hfold; cases hfold
          | some st₁ =>
            obtain ⟨hst₁_eq, hne, _⟩ := (minAutomatonStep_iff hu₁ st x st₁).mp hm
            have hp_eq : st.1 = u.length := by omega
            have hstep : automatonStep u hu₁ st x = st := by
              have hinv_zero : localSuffixLen u hu₁ st.1 = 0 := by omega
              rw [automatonStep_def, prefixStep_def]
              have hlt : ¬ st.1 < u.length := by omega
              have hs' : ¬ (0 < st.2 ∧ st.2 ≤ u.length) := by omega
              rw [dite_eq_right hlt, dite_eq_right hs', hinv_zero, hs0, max_self]
              exact Prod.ext rfl hs0.symm
            exact hne (hst₁_eq.trans hstep)
    · rw [ite_eq_right hs0]; simp only [List.mem_flatMap]; constructor
      · rintro ⟨x, _, hmem⟩
        cases hm : minAutomatonStep u hu₁ st x with
        | none => rw [hm] at hmem; simp at hmem
        | some st' =>
          rw [hm] at hmem; simp only [List.mem_map] at hmem
          rcases hmem with ⟨tl, htl, rfl⟩
          obtain ⟨hst'_eq, hne, _⟩ := (minAutomatonStep_iff hu₁ st x st').mp hm
          obtain ⟨_, hp', hs', hinv', hreach'⟩ :=
            automatonStep_potential_lt hu₁ hp hs hinv hreach hne hst'_eq.symm
          obtain ⟨stf, hfold, hstf0⟩ := (ih st' hp' hs' hinv' hreach' (by omega) tl).mp htl
          exact ⟨stf, by rw [List.foldlM_cons, hm]; exact hfold, hstf0⟩
      · rintro ⟨stf, hfold, hstf0⟩
        cases w with
        | nil =>
          simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hfold
          exact absurd (hfold ▸ hstf0) hs0
        | cons x tl =>
          rw [List.foldlM_cons] at hfold
          cases hm : minAutomatonStep u hu₁ st x with
          | none => rw [hm] at hfold; cases hfold
          | some st' =>
            rw [hm] at hfold; dsimp at hfold
            have hx_ce : x ∈ criticalEndpointsList u := by
              rw [mem_criticalEndpointsList_iff]
              have hnone : minAutomatonStep u hu₁ st x = some st' := hm
              dsimp only [minAutomatonStep] at hnone
              split_ifs at hnone with h1 h2; exact h2.1
            obtain ⟨hst'_eq, hne, _⟩ := (minAutomatonStep_iff hu₁ st x st').mp hm
            obtain ⟨_, hp', hs', hinv', hreach'⟩ :=
              automatonStep_potential_lt hu₁ hp hs hinv hreach hne hst'_eq.symm
            have htl := (ih st' hp' hs' hinv' hreach' (by omega) tl).mpr ⟨stf, hfold, hstf0⟩
            refine ⟨x, hx_ce, ?_⟩; rw [hm]; exact List.mem_map.mpr ⟨tl, htl, rfl⟩

/-- Finite `Finset Comp` of all compositions accepted by the pruned DAG automaton `A`
(`minimalprolific.tex:257-259`). -/
@[expose] def minAutomatonWords (u : Comp) (hu₁ : u.first = 1) : Finset Comp :=
  ((minAutomatonPaths u hu₁ (2 * u.length + 1) (automatonInit u)).pmap
    (fun l hl ↦ ⟨l, by
      intro hnil; subst hnil
      have h := (mem_minAutomatonPaths_iff hu₁ (2 * u.length + 1) (automatonInit u)
        (Nat.zero_le _) le_rfl (localSuffixLen_le_automatonInit u hu₁)
        (by simp [automatonInit_def]) (by simp [automatonInit_def]) []).mp hl
      rcases h with ⟨stf, hfold, hstf0⟩
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, automatonInit_def] at hfold
      rw [← hfold] at hstf0; exact u.length_pos.ne' hstf0⟩)
    fun _ h ↦ h).toFinset

theorem minAutomatonPaths_zero (u : Comp) (hu₁ : u.first = 1) (st : ℕ × ℕ) :
    minAutomatonPaths u hu₁ 0 st = [] := rfl

theorem minAutomatonPaths_succ (u : Comp) (hu₁ : u.first = 1) (fuel : ℕ) (st : ℕ × ℕ) :
    minAutomatonPaths u hu₁ (fuel + 1) st =
      if st.2 = 0 then [[]]
      else (criticalEndpointsList u).flatMap fun x ↦
        match minAutomatonStep u hu₁ st x with
        | some st' => (minAutomatonPaths u hu₁ fuel st').map (x :: ·)
        | none => [] := rfl

theorem mem_minAutomatonPaths_of_mem_minAutomatonWords {u : Comp} {hu₁ : u.first = 1}
    {z : Comp} (hz : z ∈ minAutomatonWords u hu₁) :
    z.blocks ∈ minAutomatonPaths u hu₁ (2 * u.length + 1) (automatonInit u) := by
  rw [minAutomatonWords, List.mem_toFinset, List.mem_pmap] at hz
  rcases hz with ⟨l, hl, rfl⟩; exact hl

/-- Exact characterization of `minAutomatonWords u hu₁`. -/
theorem mem_minAutomatonWords_iff {u : Comp} (hu₁ : u.first = 1) (v : Comp) :
    v ∈ minAutomatonWords u hu₁ ↔ minAutomatonAccepts u hu₁ v = true := by
  rw [minAutomatonWords, List.mem_toFinset, List.mem_pmap, minAutomatonAccepts]
  have hiff := mem_minAutomatonPaths_iff hu₁ (2 * u.length + 1) (automatonInit u)
    (Nat.zero_le _) le_rfl (localSuffixLen_le_automatonInit u hu₁)
    (by simp [automatonInit_def]) (by simp [automatonInit_def]) v.blocks
  constructor
  · rintro ⟨l, hl, hveq⟩
    have hv_eq : v.blocks = l := (congrArg PosComposition.blocks hveq).symm
    obtain ⟨stf, hfold, hstf0⟩ := hiff.mp (hv_eq ▸ hl)
    dsimp only [minAutomatonRun]
    rw [hfold]; simp [hstf0]
  · intro hacc; cases hr : minAutomatonRun u hu₁ v.blocks with
    | none => rw [hr] at hacc; simp at hacc
    | some stf =>
      rw [hr] at hacc; simp only [decide_eq_true_eq] at hacc
      exact ⟨v.blocks, hiff.mpr ⟨stf, hr, hacc⟩, PosComposition.ext rfl⟩

/-- Computable extraction of `minProlific u` from the pruned DAG automaton `A` when `u.first = 1`.
-/
theorem minProlific_eq_filter_minAutomatonWords {u : Comp} (hu₁ : u.first = 1) :
    minProlific u =
      (minAutomatonWords u hu₁).filter (fun v ↦ ∀ w ∈ minAutomatonWords u hu₁, ¬ compLt w v) := by
  ext v; rw [mem_minProlific_iff, Finset.mem_filter, mem_minAutomatonWords_iff]
  constructor
  · intro hmin
    refine ⟨minAutomatonAccepts_of_isMinimalProlific hmin, fun w hw hlt ↦ ?_⟩
    rw [mem_minAutomatonWords_iff] at hw
    exact (isMinimalProlific_iff_forall_lt.mp hmin).2 w hlt
      (isProlific_of_minAutomatonAccepts hu₁ hw)
  · rintro ⟨hacc, hnone⟩
    refine isMinimalProlific_iff_forall_lt.mpr
      ⟨isProlific_of_minAutomatonAccepts hu₁ hacc, fun w hlt hw ↦ ?_⟩
    obtain ⟨m, hm_mem, hm_le⟩ := exists_mem_minProlific_le hw
    have hm_acc := minAutomatonAccepts_of_isMinimalProlific (mem_minProlific_iff.mp hm_mem)
    exact hnone m ((mem_minAutomatonWords_iff hu₁ m).mpr hm_acc) (lt_of_le_of_lt hm_le hlt)

/-- **Dijkstra / minimum-weight extraction step** (`minimalprolific.tex:257-259`):
if `v` is accepted by `A`, avoids every already-discovered `w ∈ known`, and has minimum weight
(`v.size`) among all such compositions in `minAutomatonWords u hu₁`, then `v` is a minimal
`u`-prolific composition not in `known`. -/
theorem isMinimalProlific_of_min_size {u : Comp} (hu₁ : u.first = 1) (known : Finset Comp)
    {v : Comp} (hv_mem : v ∈ minAutomatonWords u hu₁) (hv_avoid : ∀ w ∈ known, ¬ compLe w v)
    (hv_min : ∀ z ∈ minAutomatonWords u hu₁, (∀ w ∈ known, ¬ compLe w z) → v.size ≤ z.size) :
    IsMinimalProlific u v ∧ v ∉ known := by
  have hv_pro : IsProlific u v :=
    isProlific_of_minAutomatonAccepts hu₁ ((mem_minAutomatonWords_iff hu₁ v).mp hv_mem)
  refine ⟨isMinimalProlific_iff_forall_lt.mpr ⟨hv_pro, fun v' hv'_lt hv'_pro ↦ ?_⟩,
    fun hv_k ↦ hv_avoid v hv_k le_rfl⟩
  obtain ⟨m, hm_mem, hm_le⟩ := exists_mem_minProlific_le hv'_pro
  have hm_acc := minAutomatonAccepts_of_isMinimalProlific (mem_minProlific_iff.mp hm_mem)
  have hm_words : m ∈ minAutomatonWords u hu₁ := (mem_minAutomatonWords_iff hu₁ m).mpr hm_acc
  have hm_avoid : ∀ w ∈ known, ¬ compLe w m := fun w hw hwm ↦
    hv_avoid w hw (le_trans hwm (hm_le.trans hv'_lt.le))
  have hm_lt : m.size < v.size :=
    lt_of_le_of_lt (PosComposition.size_le_of_le hm_le) (PosComposition.size_lt_of_lt hv'_lt)
  exact not_lt_of_ge (hv_min m hm_words hm_avoid) hm_lt

/-- **Termination of minimal-weight extraction** (`minimalprolific.tex:257-259`): if
`known ⊆ minProlific u` and no word in `minAutomatonWords u hu₁` avoids `known`, then
`known = minProlific u`. -/
theorem eq_minProlific_of_avoiding_empty {u : Comp} (hu₁ : u.first = 1) (known : Finset Comp)
    (hknown : known ⊆ minProlific u)
    (hempty : ∀ z ∈ minAutomatonWords u hu₁, ∃ w ∈ known, compLe w z) :
    known = minProlific u := by
  ext m; refine ⟨fun hm ↦ hknown hm, fun hm ↦ ?_⟩
  have hm_acc := minAutomatonAccepts_of_isMinimalProlific (mem_minProlific_iff.mp hm)
  obtain ⟨w, hw_mem, hwm⟩ := hempty m ((mem_minAutomatonWords_iff hu₁ m).mpr hm_acc)
  have hw_min := isMinimalProlific_iff.mp (mem_minProlific_iff.mp (hknown hw_mem))
  have hm_min := isMinimalProlific_iff.mp (mem_minProlific_iff.mp hm)
  exact (hm_min.2 w hw_min.1 hwm) ▸ hw_mem

/-- **Example 4.6** (`minimalprolific.tex:219-255`): pruned DAG transitions, accepted words
`{12221, 122121}`, and unique minimal `1221`-prolific composition `12221`. -/
theorem exMinAutomaton1221 :
    let u := mkComp [1, 2, 2, 1]
    minAutomatonStep u rfl (0, 4) 1 = some (1, 3) ∧
    (∀ x : ℕ+, 1 < x → minAutomatonStep u rfl (0, 4) x = none) ∧
    minAutomatonStep u rfl (1, 3) 1 = none ∧ minAutomatonStep u rfl (1, 3) 2 = some (2, 3) ∧
    minAutomatonStep u rfl (2, 3) 1 = none ∧ minAutomatonStep u rfl (2, 3) 2 = some (3, 2) ∧
    minAutomatonStep u rfl (3, 2) 1 = some (4, 2) ∧ minAutomatonStep u rfl (3, 2) 2 = some (4, 1) ∧
    minAutomatonStep u rfl (4, 2) 1 = none ∧ minAutomatonStep u rfl (4, 2) 2 = some (4, 1) ∧
    minAutomatonStep u rfl (4, 1) 1 = some (4, 0) ∧
    minAutomatonWords u rfl = {mkComp [1, 2, 2, 2, 1], mkComp [1, 2, 2, 1, 2, 1]} := by
  dsimp only; let u := mkComp [1, 2, 2, 1]
  refine ⟨by decide, fun x hx ↦ ?_, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩
  rw [show minAutomatonStep u rfl (0, 4) x = none ↔
      ¬ ∃ st', minAutomatonStep u rfl (0, 4) x = some st' from
    by cases minAutomatonStep u rfl (0, 4) x <;> simp]
  rintro ⟨st', h⟩; obtain ⟨hst', _, hall⟩ := (minAutomatonStep_iff rfl (0, 4) x st').mp h
  have heq : automatonStep u rfl (0, 4) 1 = automatonStep u rfl (0, 4) x := by
    have ha : automatonStep u rfl (0, 4) 1 = (1, 3) := by decide
    have hb : automatonStep u rfl (0, 4) x = (1, 3) := by
      rw [automatonStep_def u rfl (0, 4) x, prefixStep_def]
      dsimp only
      have h0 : 0 < u.length := u.length_pos
      have h1 : u.part ⟨0, h0⟩ = 1 := rfl
      have h1x : (1 : ℕ+) ≤ x := x.pos
      have hs : 0 < 4 ∧ 4 ≤ u.length := ⟨by decide, by decide⟩
      have h4 : u.part ⟨u.length - 4, by decide⟩ = 1 := rfl
      rw [dite_eq_left h0, h1, ite_eq_left h1x, dite_eq_left hs, h4, ite_eq_left h1x]
      decide
    exact ha.trans hb.symm
  exact hall 1 hx (heq.trans hst'.symm)

/-- Unique minimal `1221`-prolific composition `12221`. -/
theorem minProlific_1221 :
    minProlific (mkComp [1, 2, 2, 1]) = {mkComp [1, 2, 2, 2, 1]} := by
  rw [minProlific_eq_filter_minAutomatonWords rfl]; decide

end PrunedAutomaton

end Papers.arxiv_1904_05533
