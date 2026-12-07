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

public import Papers.arxiv_1904_05533.Prolific

/-!
# Section 4 (Part 1): Minimal Prolific Compositions and Unique Bases

Formalization under standard Lean axioms of Section 4
(`minimalprolific.tex:1-6, 43-155`) of Michael Albert and Murray
Tannock, *Prolific Compositions* (`arXiv:1904.05533v4`, `DMTCS 21(2):10, 2019`).

Main results: minimal/self-prolific basics (`minProlific`), Lemma 4.2 (`isSelfProlific_iff`,
`unique_minimalProlific_self_iff_of_endpoints`, `lemma_selfProlific_counterexample`),
Theorem 4.3 (`minProlific_allGtOneComp`), and Lemma 4.4 (`exists_insertOne_new_occ_uses_part`,
`lemma_partuse_insertOne_counterexample`, `exists_oneInsertion_new_occ_uses_part`).
-/

public section

namespace Papers.arxiv_1904_05533

open Combinatorics
open PosComposition (length_applyInsertion_incPart length_applyInsertion_insertOne)
open scoped Finset

/-! ### 1. Minimal Prolific and Self-Prolific Compositions -/
section MinimalProlificBasics
/-- A composition `u` is self-prolific if `u` is `u`-prolific (`minimalprolific.tex:54`). -/
abbrev IsSelfProlific := PosComposition.IsSelfProlific
/-- A composition `v` is minimally `u`-prolific if minimal among `u`-prolific compositions. -/
abbrev IsMinimalProlific := PosComposition.IsMinimalProlific
/-- The finite antichain of all minimal `u`-prolific compositions (`minimalprolific.tex:5`). -/
noncomputable abbrev minProlific (u : Comp) : Finset Comp := u.minimalProlificFinset
lemma isSelfProlific_def (u : Comp) : IsSelfProlific u ↔ IsProlific u u := Iff.rfl
lemma isMinimalProlific_def (u v : Comp) : IsMinimalProlific u v ↔ Minimal (IsProlific u) v :=
  Iff.rfl
lemma minProlific_def (u : Comp) : minProlific u = u.minimalProlificFinset := rfl
theorem isMinimalProlific_iff {u v : Comp} : IsMinimalProlific u v ↔
    IsProlific u v ∧ ∀ v' : Comp, IsProlific u v' → compLe v' v → v' = v :=
  PosComposition.isMinimalProlific_iff
theorem isMinimalProlific_iff_forall_lt {u v : Comp} : IsMinimalProlific u v ↔
    IsProlific u v ∧ ∀ v' : Comp, compLt v' v → ¬ IsProlific u v' :=
  PosComposition.isMinimalProlific_iff_forall_lt
theorem isAntichain_isMinimalProlific (u : Comp) :
    IsAntichain compLe {v : Comp | IsMinimalProlific u v} :=
  PosComposition.isAntichain_isMinimalProlific u
theorem finite_isMinimalProlific (u : Comp) : {v : Comp | IsMinimalProlific u v}.Finite :=
  PosComposition.finite_isMinimalProlific u
theorem mem_minProlific_iff {u v : Comp} : v ∈ minProlific u ↔ IsMinimalProlific u v :=
  PosComposition.mem_minimalProlificFinset_iff
theorem exists_mem_minProlific_le {u v : Comp} (hv : IsProlific u v) :
    ∃ w ∈ minProlific u, compLe w v := PosComposition.exists_mem_minimalProlificFinset_le hv
theorem isProlific_iff_exists_mem_minProlific_le {u v : Comp} :
    IsProlific u v ↔ ∃ w ∈ minProlific u, compLe w v :=
  PosComposition.isProlific_iff_exists_mem_minimalProlificFinset_le
theorem isMinimalProlific_rev_iff {u v : Comp} :
    IsMinimalProlific (rev u) (rev v) ↔ IsMinimalProlific u v :=
  PosComposition.isMinimalProlific_reverse_iff
theorem isSelfProlific_rev_iff {u : Comp} : IsSelfProlific (rev u) ↔ IsSelfProlific u :=
  PosComposition.isSelfProlific_reverse_iff
theorem card_minProlific_rev (u : Comp) : (minProlific (rev u)).card = (minProlific u).card :=
  PosComposition.card_minimalProlificFinset_reverse u
/-- `v` is the unique minimal `u`-prolific composition iff `u`-prolific and contained in all
others. -/
theorem minProlific_eq_singleton_iff {u v : Comp} :
    minProlific u = {v} ↔ IsProlific u v ∧ ∀ w : Comp, IsProlific u w → compLe v w := by
  refine ⟨fun h ↦ ⟨(mem_minProlific_iff.mp (h ▸ Finset.mem_singleton_self v)).1, fun w hw ↦
    let ⟨_, hz, hzw⟩ := exists_mem_minProlific_le hw; (Finset.mem_singleton.mp (h ▸ hz)) ▸ hzw⟩,
    fun ⟨hv, hl⟩ ↦ Finset.ext fun w ↦ ?_⟩
  rw [mem_minProlific_iff, Finset.mem_singleton, isMinimalProlific_iff]
  exact ⟨fun hw ↦ (hw.2 v hv (hl w hw.1)).symm,
    fun h ↦ h ▸ ⟨hv, fun _ hw hwv ↦ le_antisymm hwv (hl _ hw)⟩⟩
end MinimalProlificBasics

/-! ### 2. Shared Index, Insertion, and Greedy-Match Helpers -/
section Helpers
private lemma list_getElem_eq {α : Type*} (l : List α) {i j : ℕ} (hij : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by subst hij; rfl
private lemma val_succAbove_ite {m : ℕ} (a : Fin (m + 1)) (b : Fin m) :
    (a.succAbove b).1 = if b.1 < a.1 then b.1 else b.1 + 1 := by
  split_ifs with h
  exacts [congrArg Fin.val (Fin.succAbove_of_castSucc_lt a b (Fin.lt_def.mpr h)),
    congrArg Fin.val (Fin.succAbove_of_le_castSucc a b (Fin.le_def.mpr (not_lt.mp h)))]
private lemma strictMono_ite_gap {n m : ℕ} (gap : Fin (m + 1)) (i₀ : Fin n) (g : Fin n → Fin m)
    (hg : StrictMono g) (hlt : ∀ i < i₀, (g i).1 < gap.1) (hge : ∀ i, i₀ < i → gap.1 ≤ (g i).1) :
    StrictMono fun i ↦ if i = i₀ then gap else gap.succAbove (g i) := fun _ b hab ↦ by
  dsimp only; split_ifs with ha hb hb'
  · exact absurd (hab.ne (ha.trans hb.symm)) (by simp)
  · rw [Fin.lt_def, val_succAbove_ite, ite_eq_right (not_lt.mpr (hge b (ha ▸ hab)))]
    exact Nat.lt_succ_of_le (hge b (ha ▸ hab))
  · rw [Fin.lt_def, val_succAbove_ite, ite_eq_left (hlt _ (hb' ▸ hab))]; exact hlt _ (hb' ▸ hab)
  · exact Fin.strictMono_succAbove gap (hg hab)
private lemma part_insertOne_self (v : Comp) (gap : Fin (v.length + 1)) :
    (v.applyInsertion (.insertOne gap)).part
      (gap.cast (length_applyInsertion_insertOne v gap).symm) = 1 := List.getElem_insertIdx_self _
private lemma part_insertOne_succAbove (v : Comp) (gap : Fin (v.length + 1)) (j : Fin v.length) :
    (v.applyInsertion (.insertOne gap)).part
      ((gap.succAbove j).cast (length_applyInsertion_insertOne v gap).symm) = v.part j := by
  have hl : (v.blocks.insertIdx gap.1 1).length = v.length + 1 :=
    List.length_insertIdx_of_le_length (Nat.lt_succ_iff.mp gap.isLt) 1
  rcases lt_or_ge j.1 gap.1 with hj | hj
  · exact (list_getElem_eq _ (by simp [val_succAbove_ite, hj]) _
      (hl ▸ Nat.lt_succ_of_lt j.isLt)).trans (List.getElem_insertIdx_of_lt hj _)
  · exact (list_getElem_eq _ (by simp [val_succAbove_ite, not_lt.mpr hj]) _
      (hl ▸ Nat.succ_lt_succ j.isLt)).trans (List.getElem_insertIdx_of_gt (Nat.lt_succ_of_le hj) _)
private lemma part_insertOne_of_lt {v : Comp} {gap k : Fin (v.length + 1)} (hk : k.1 < gap.1) :
    (v.applyInsertion (.insertOne gap)).part (k.cast (length_applyInsertion_insertOne v gap).symm) =
      v.part ⟨k.1, lt_of_lt_of_le hk (Nat.lt_succ_iff.mp gap.isLt)⟩ := by
  have h : k.1 < v.length := lt_of_lt_of_le hk (Nat.lt_succ_iff.mp gap.isLt)
  simpa only [Fin.ext (by simp [val_succAbove_ite, hk] : (gap.succAbove ⟨k.1, h⟩).1 = k.1)] using
    part_insertOne_succAbove v gap ⟨k.1, h⟩
private lemma part_insertOne_of_gt {v : Comp} {gap k : Fin (v.length + 1)} (hk : gap.1 < k.1) :
    (v.applyInsertion (.insertOne gap)).part (k.cast (length_applyInsertion_insertOne v gap).symm) =
      v.part ⟨k.1 - 1, by have := k.isLt; omega⟩ := by
  have h : k.1 - 1 < v.length := by have := k.isLt; omega
  simpa only [Fin.ext (by rw [val_succAbove_ite, ite_eq_right (by dsimp; omega)]; dsimp; omega :
    (gap.succAbove ⟨k.1 - 1, h⟩).1 = k.1)] using part_insertOne_succAbove v gap ⟨k.1 - 1, h⟩
private lemma part_snocOne_eq (u : Comp) (i : Fin u.snocOne.length) :
    u.snocOne.part i = if h : i.1 < u.length then u.part ⟨i.1, h⟩ else 1 := by
  split_ifs with h; · exact List.getElem_append_left h
  · have := lt_of_lt_of_eq i.isLt (PosComposition.length_snocOne u)
    change (u.blocks ++ [1])[i.1]'_ = 1
    simp [show i.1 = u.blocks.length by rw [← PosComposition.length_def]; omega]
private lemma strictMono_le_apply {n m : ℕ} (e : Fin n → Fin m) (he : StrictMono e) :
    ∀ (i : ℕ) (hi : i < n), i ≤ (e ⟨i, hi⟩).1
  | 0, _ => Nat.zero_le _
  | i + 1, hi => Nat.succ_le_of_lt
    (lt_of_le_of_lt (strictMono_le_apply e he i (by omega)) (he (Fin.mk_lt_mk.mpr (by omega))))
private lemma strictMono_sub_le {n m : ℕ} (e : Fin n → Fin m) (he : StrictMono e) (i : Fin n) :
    (e i).1 + (n - i.1) ≤ m :=
  let rec go : ∀ k (j : Fin n), n - 1 - j.1 = k → (e j).1 + (n - j.1) ≤ m
    | 0, j, _ => by have := j.isLt; have := (e j).isLt; omega
    | k + 1, j, _ => have hj1 : j.1 + 1 < n := by have := j.isLt; omega
      have := go k ⟨j.1 + 1, hj1⟩ (by dsimp; omega)
      have : (e j).1 < (e ⟨j.1 + 1, hj1⟩).1 := he (Nat.lt_succ_self j.1); by dsimp at *; omega
  go _ i rfl
private lemma occ_lt_insertOne_of_parts {u v : Comp} {gap : Fin (v.length + 1)}
    (f : Fin u.length → Fin (v.length + 1)) (hf : StrictMono f) (i₀ : Fin u.length)
    (hi₀ : f i₀ = gap) (hpart : ∀ i, u.part i ≤ (v.applyInsertion (.insertOne gap)).part
      ((f i).cast (length_applyInsertion_insertOne v gap).symm)) :
    occ u v < occ u (v.applyInsertion (.insertOne gap)) :=
  (PosComposition.occ_lt_applyInsertion_insertOne_iff u v gap).mpr
    ⟨OrderEmbedding.ofStrictMono f hf, i₀, hi₀, hpart⟩
private lemma occ_lt_incPart_of_parts {u v : Comp} {r : Fin v.length}
    (f : Fin u.length → Fin v.length) (hf : StrictMono f) (i₀ : Fin u.length)
    (hi₀ : f i₀ = r) (hpart : ∀ i, u.part i ≤ v.part (f i)) :
    occ u v < occ u (v.applyInsertion (.incPart r)) :=
  (PosComposition.occ_lt_applyInsertion_incPart_iff u v r).mpr
    ⟨OrderEmbedding.ofStrictMono f hf, i₀, hi₀, Nat.le_succ_of_le (hi₀ ▸ hpart i₀),
      fun _ _ ↦ hpart _⟩
private lemma greedyMatch_point_contra {u v : Comp} {g : Fin u.length → Fin v.length}
    (hg : greedyMatch u v = some g) (k₀ : Fin u.length) (e : Fin (k₀.1 + 1) ↪o Fin v.length)
    (he : ∀ t : Fin (k₀.1 + 1), u.part ⟨t.1, lt_of_lt_of_le t.isLt k₀.isLt⟩ ≤ v.part (e t))
    (hlt : e ⟨k₀.1, Nat.lt_succ_self _⟩ < g k₀) : False :=
  let f : Fin u.length → Fin v.length :=
    fun t ↦ if ht : t.1 ≤ k₀.1 then e ⟨t.1, Nat.lt_succ_of_le ht⟩ else g t
  not_lt_of_ge ((by simp [f] : f k₀ = e ⟨k₀.1, Nat.lt_succ_self _⟩) ▸
    greedyMatch_minimal hg (OrderEmbedding.ofStrictMono f fun a b hab ↦ by
      have : a.1 < b.1 := hab; dsimp only [f]; split_ifs with ha hb hb
      exacts [e.strictMono hab, lt_trans (lt_of_le_of_lt (e.monotone (Fin.mk_le_mk.mpr ha)) hlt)
        (greedyMatch_strictMono hg (Fin.mk_lt_mk.mpr (by omega))), by omega,
        greedyMatch_strictMono hg hab])
      (fun t ↦ by
        change u.part t ≤ v.part (f t); dsimp only [f]; split_ifs with ht
        exacts [he ⟨t.1, Nat.lt_succ_of_le ht⟩, greedyMatch_part_le hg t]) k₀) hlt
private lemma greedyMatch_snocOne_last_eq {u_init v : Comp} (hnot : ¬ compLe u_init.snocOne v)
    {g : Fin u_init.length → Fin v.length} (hg : greedyMatch u_init v = some g) :
    g ⟨u_init.length - 1, Nat.sub_lt u_init.length_pos Nat.zero_lt_one⟩ =
      ⟨v.length - 1, Nat.sub_lt v.length_pos Nat.zero_lt_one⟩ := by
  let lU : Fin u_init.length := ⟨u_init.length - 1, Nat.sub_lt u_init.length_pos Nat.zero_lt_one⟩
  let lV : Fin v.length := ⟨v.length - 1, Nat.sub_lt v.length_pos Nat.zero_lt_one⟩
  by_contra hne
  have hlt : g lU < lV := lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt (g lU).isLt)) hne
  let f : Fin u_init.snocOne.length → Fin v.length :=
    fun i ↦ if hi : i.1 < u_init.length then g ⟨i.1, hi⟩ else lV
  exact hnot (compLe_iff_exists_orderEmbedding.mpr ⟨OrderEmbedding.ofStrictMono f fun a b hab ↦ by
    have : b.1 < u_init.length + 1 := PosComposition.length_snocOne u_init ▸ b.isLt
    have ha : a.1 < u_init.length := by have : a.1 < b.1 := hab; omega
    dsimp only [f]; rw [dite_eq_left ha]; split_ifs
    exacts [greedyMatch_strictMono hg hab,
      lt_of_le_of_lt ((greedyMatch_strictMono hg).monotone (Fin.mk_le_mk.mpr (by omega))) hlt],
    fun i ↦ by change u_init.snocOne.part i ≤ v.part (f i); rw [part_snocOne_eq]; dsimp only [f]
               split_ifs with hi; exacts [greedyMatch_part_le hg ⟨i.1, hi⟩, (v.part lV).pos]⟩)
end Helpers

/-! ### 3. Lemma 4.2: Self-Prolific Compositions and Counterexample -/
section SelfProlific
/-- `u` has a part `1` strictly between every pair of parts `> 1` (`minimalprolific.tex:44`). -/
@[expose] def HasOneBetweenGtOne (u : Comp) : Prop :=
  ∀ i j : Fin u.length, i < j → 1 < u.part i → 1 < u.part j →
    ∃ k : Fin u.length, i < k ∧ k < j ∧ u.part k = 1
lemma hasOneBetweenGtOne_def (u : Comp) : HasOneBetweenGtOne u ↔ ∀ i j : Fin u.length,
    i < j → 1 < u.part i → 1 < u.part j → ∃ k : Fin u.length, i < k ∧ k < j ∧ u.part k = 1 :=
  Iff.rfl
/-- `HasOneBetweenGtOne u` iff `u` has no two adjacent parts both `> 1`
(`minimalprolific.tex:51`). -/
theorem hasOneBetweenGtOne_iff_no_adj_gt_one (u : Comp) : HasOneBetweenGtOne u ↔
    ¬ ∃ (α β : List ℕ+) (x y : ℕ+), u.blocks = α ++ x :: y :: β ∧ 1 < x ∧ 1 < y := by
  refine ⟨fun h ⟨α, β, x, y, hu, hx, hy⟩ ↦ ?_, fun hno i j hij hi hj ↦ ?_⟩
  · obtain ⟨k, hik, hkj, _⟩ := h ⟨α.length, by rw [PosComposition.length_def, hu]; simp⟩
      ⟨α.length + 1, by rw [PosComposition.length_def, hu]; simp⟩ (Nat.lt_succ_self _)
      (by change 1 < u.blocks[α.length]'_; simp [hu, hx])
      (by change 1 < u.blocks[α.length + 1]'_; simp [hu, List.getElem_append_right, hy])
    have : α.length < k.1 := hik; have : k.1 < α.length + 1 := hkj; omega
  · by_contra! hall; have h1 : i.1 < u.blocks.length := i.isLt
    have h2 : i.1 + 1 < u.blocks.length := lt_of_le_of_lt (by omega : i.1 + 1 ≤ j.1) j.isLt
    refine hno ⟨u.blocks.take i.1, u.blocks.drop (i.1 + 2), u.part i, u.part ⟨i.1 + 1, h2⟩,
      ?_, hi, ?_⟩
    · exact (List.take_append_drop i.1 u.blocks).symm.trans
        (by rw [List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h2]; rfl)
    · rcases eq_or_lt_of_le (by omega : i.1 + 1 ≤ j.1) with heq | hlt
      exacts [(Fin.ext heq : (⟨i.1 + 1, h2⟩ : Fin u.length) = j) ▸ hj,
        lt_of_le_of_ne (u.part _).pos (Ne.symm (hall ⟨i.1 + 1, h2⟩
          (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)) (Fin.mk_lt_mk.mpr hlt)))]
/-- If `u` contains two adjacent parts `> 1`, `u` is not self-prolific
(`minimalprolific.tex:51`). -/
theorem not_isSelfProlific_of_adj_gt_one {u : Comp} {α β : List ℕ+} {x y : ℕ+}
    (hu : u.blocks = α ++ x :: y :: β) (hx : 1 < x) (hy : 1 < y) : ¬ IsSelfProlific u := by
  intro hself
  let gap : Fin (u.length + 1) := ⟨α.length + 1, by rw [PosComposition.length_def, hu]; simp⟩
  obtain ⟨e, i₀, hi₀, hpart⟩ := (PosComposition.occ_lt_applyInsertion_insertOne_iff u u gap).mp
    (isProlific_iff_forall_oneInsertion.mp hself (.insertOne gap))
  have h1 := strictMono_le_apply e e.strictMono i₀.1 i₀.isLt
  have h2 := strictMono_sub_le e e.strictMono i₀
  have hp : u.part i₀ ≤ 1 := by have h := hpart i₀; rwa [hi₀, part_insertOne_self] at h
  have hei₀ : (e i₀).1 = α.length + 1 := congrArg Fin.val hi₀
  have hlen : u.length = α.length + β.length + 2 := by
    rw [PosComposition.length_def, hu]; simp; omega
  rcases (show i₀.1 = α.length ∨ i₀.1 = α.length + 1 by
    have : i₀.1 ≤ α.length + 1 := h1.trans hei₀.le
    have : α.length + 1 + (u.length - i₀.1) ≤ u.length + 1 := hei₀ ▸ h2; omega) with h | h
  exacts [not_lt_of_ge ((show u.part i₀ = x by change u.blocks[i₀.1]'_ = x; simp [hu, h]) ▸ hp) hx,
    not_lt_of_ge ((show u.part i₀ = y by
      change u.blocks[i₀.1]'_ = y; simp [hu, h, List.getElem_append_right]) ▸ hp) hy]
/-- Characterisation of self-prolific compositions (`minimalprolific.tex:54`). -/
theorem isSelfProlific_iff (u : Comp) :
    IsSelfProlific u ↔ u.first = 1 ∧ u.last = 1 ∧ HasOneBetweenGtOne u := by
  refine ⟨fun hself ↦ ⟨first_eq_one_of_isProlific hself, last_eq_one_of_isProlific hself,
    (hasOneBetweenGtOne_iff_no_adj_gt_one u).mpr fun ⟨_, _, _, _, hu, hx, hy⟩ ↦
      not_isSelfProlific_of_adj_gt_one hu hx hy hself⟩, fun ⟨hu₁, huₖ, hbet⟩ ↦ ?_⟩
  rw [isSelfProlific_def, isProlific_iff_forall_oneInsertion]; rintro (r | gap)
  · exact occ_lt_incPart_of_parts id strictMono_id r rfl fun _ ↦ le_rfl
  · have hex : ∃ j₀ : Fin u.length, u.part j₀ = 1 ∧ (gap.1 = j₀.1 ∨ gap.1 = j₀.1 + 1) := by
      by_cases hg0 : gap.1 = 0
      · exact ⟨⟨0, u.length_pos⟩, u.first_eq_part_zero.symm.trans hu₁, Or.inl hg0⟩
      by_cases hgl : gap.1 = u.length
      · exact ⟨⟨u.length - 1, Nat.sub_lt u.length_pos Nat.zero_lt_one⟩,
          u.last_eq_part.symm.trans huₖ, Or.inr (by dsimp; have := u.length_pos; omega)⟩
      let jL : Fin u.length := ⟨gap.1 - 1, by have := gap.isLt; omega⟩
      let jR : Fin u.length := ⟨gap.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp gap.isLt) hgl⟩
      by_cases hL : u.part jL = 1; · exact ⟨jL, hL, Or.inr (by dsimp [jL]; omega)⟩
      by_cases hR : u.part jR = 1; · exact ⟨jR, hR, Or.inl rfl⟩
      obtain ⟨k, hjk, hkj, _⟩ := hbet jL jR
        (Fin.mk_lt_mk.mpr (by change jL.1 < jR.1; dsimp [jL, jR]; omega))
        (lt_of_le_of_ne (u.part jL).pos (Ne.symm hL))
        (lt_of_le_of_ne (u.part jR).pos (Ne.symm hR))
      have : jL.1 < k.1 := hjk; have : k.1 < jR.1 := hkj; dsimp [jL, jR] at *; omega
    rcases hex with ⟨j₀, hj₀1, hrel⟩
    refine occ_lt_insertOne_of_parts _ (strictMono_ite_gap gap j₀ id strictMono_id
      (fun i hi ↦ by have : i.1 < j₀.1 := hi; rcases hrel with h | h <;> dsimp <;> omega)
      (fun i hi ↦ by have : j₀.1 < i.1 := hi; rcases hrel with h | h <;> dsimp <;> omega))
      j₀ (by simp) fun i ↦ by
        split_ifs with hi; · rw [hi, hj₀1, part_insertOne_self]
        · exact (part_insertOne_succAbove u gap i).symm ▸ le_rfl
/-- `minProlific u = {u}` if and only if `u` is self-prolific. -/
theorem unique_minimalProlific_self_iff_isSelfProlific (u : Comp) :
    minProlific u = {u} ↔ IsSelfProlific u :=
  minProlific_eq_singleton_iff.trans ⟨And.left, fun h ↦ ⟨h, fun _ hw ↦ compLe_of_isProlific hw⟩⟩
/-- Unconditional characterisation of `minProlific u = {u}` (`minimalprolific.tex:43-55` +
`README.md` (`## Formalization Notes`, Item 2)). -/
theorem unique_minimalProlific_self_iff (u : Comp) :
    minProlific u = {u} ↔ u.first = 1 ∧ u.last = 1 ∧ HasOneBetweenGtOne u :=
  (unique_minimalProlific_self_iff_isSelfProlific u).trans (isSelfProlific_iff u)
/-- **Lemma 4.2** (`minimalprolific.tex:43-55`, under `u.first = 1 ∧ u.last = 1`):
`minProlific u = {u}` iff `u` has a part `1` strictly between every pair of parts `> 1`. -/
theorem unique_minimalProlific_self_iff_of_endpoints {u : Comp} (hu₁ : u.first = 1)
    (huₖ : u.last = 1) : minProlific u = {u} ↔ HasOneBetweenGtOne u :=
  (unique_minimalProlific_self_iff u).trans ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hu₁, huₖ, h⟩⟩
/-- Counterexample (`README.md` (`## Formalization Notes`, Item 2)) to the unamended Lemma 4.2
(`minimalprolific.tex:43-45`): `u = [2, 1, 2]` satisfies `HasOneBetweenGtOne u`, yet
`minProlific u ≠ {u}` and `¬ IsSelfProlific u`. -/
theorem lemma_selfProlific_counterexample :
    let u := mkComp [2, 1, 2]
    HasOneBetweenGtOne u ∧ minProlific u ≠ {u} ∧ ¬ IsSelfProlific u := by
  dsimp only; let u := mkComp [2, 1, 2]
  have hnot : ¬ IsSelfProlific u := fun h ↦ absurd (first_eq_one_of_isProlific h) (by decide)
  refine ⟨fun i j hij hi hj ↦ ?_,
    mt (unique_minimalProlific_self_iff_isSelfProlific u).mp hnot, hnot⟩
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide) | exact absurd hi (by decide)
    | exact absurd hj (by decide) | exact ⟨⟨1, by decide⟩, by decide, by decide, rfl⟩
end SelfProlific

/-! ### 4. Theorem 4.3: Unique Minimal Prolific Composition for Interior Parts `> 1` -/
section MinConst
/-- Composition `1 e₀ e₁ … e_{k-1} 1` of `k + 2` parts. -/
@[expose] def allGtOneComp (k : ℕ) (e : Fin k → ℕ+) : Comp := borderOnes (List.ofFn e)
lemma allGtOneComp_def (k : ℕ) (e : Fin k → ℕ+) : allGtOneComp k e = borderOnes (List.ofFn e) :=
  rfl
@[simp, grind =] theorem blocks_allGtOneComp (k : ℕ) (e : Fin k → ℕ+) :
    (allGtOneComp k e).blocks = 1 :: (List.ofFn e ++ [1]) := rfl
@[simp, grind =] theorem length_allGtOneComp (k : ℕ) (e : Fin k → ℕ+) :
    (allGtOneComp k e).length = k + 2 := by simp [allGtOneComp]
@[simp, grind =] theorem first_allGtOneComp (k : ℕ) (e : Fin k → ℕ+) :
    (allGtOneComp k e).first = 1 := by simp [allGtOneComp]
@[simp, grind =] theorem last_allGtOneComp (k : ℕ) (e : Fin k → ℕ+) :
    (allGtOneComp k e).last = 1 := by simp [allGtOneComp]
private lemma part_allGtOneComp (k : ℕ) (e : Fin k → ℕ+) (i : Fin (allGtOneComp k e).length) :
    (allGtOneComp k e).part i =
      if i.1 = 0 then 1 else if h : i.1 - 1 < k then e ⟨i.1 - 1, h⟩ else 1 := by
  rcases i with ⟨_ | t, ht⟩; · rfl
  change (List.ofFn e ++ [1])[t]'(by simpa [allGtOneComp] using ht) =
    if h : t < k then e ⟨t, h⟩ else 1
  by_cases h : t < k; · rw [dite_eq_left h, List.getElem_append_left (by simpa), List.getElem_ofFn]
  · obtain rfl : t = k := by { simp [allGtOneComp] at ht; omega }; simp
/-- Prefix `1 e₀ … e_{k-2} max(e_{k-1}, e₀) e₁ … e_{k-1}` obtained by dropping the trailing `1`
from `minAllGtOneComp k hk e`. -/
@[expose] def minAllGtOnePrefix (k : ℕ) (hk : 0 < k) (e : Fin k → ℕ+) : Comp :=
  ⟨List.ofFn fun m : Fin (2 * k) ↦
      if m.1 = 0 then 1 else if h1 : m.1 < k then e ⟨m.1 - 1, by omega⟩
      else if m.1 = k then max (e ⟨k - 1, by omega⟩) (e ⟨0, hk⟩) else e ⟨m.1 - k, by omega⟩,
    List.ne_nil_of_length_pos (by simp; omega)⟩
/-- Unique minimal prolific composition `p = 1 e₀ … e_{k-2} max(e_{k-1}, e₀) e₁ … e_{k-1} 1` of
`2 * k + 1` parts for `u = 1 e₀ … e_{k-1} 1` (, `minimalprolific.tex:59`).
-/
@[expose] def minAllGtOneComp (k : ℕ) (hk : 0 < k) (e : Fin k → ℕ+) : Comp :=
  (minAllGtOnePrefix k hk e).snocOne
private lemma length_minAllGtOnePrefix (k : ℕ) (hk : 0 < k) (e : Fin k → ℕ+) :
    (minAllGtOnePrefix k hk e).length = 2 * k := by
  simp [PosComposition.length_def, minAllGtOnePrefix]
@[simp, grind =] theorem length_minAllGtOneComp (k : ℕ) (hk : 0 < k) (e : Fin k → ℕ+) :
    (minAllGtOneComp k hk e).length = 2 * k + 1 := by
  simp [minAllGtOneComp, PosComposition.length_snocOne, length_minAllGtOnePrefix]
private abbrev uIdx {k : ℕ} (e : Fin k → ℕ+) (n : ℕ) (hn : n < k + 2 := by omega) :
    Fin (allGtOneComp k e).length := ⟨n, lt_of_lt_of_eq hn (length_allGtOneComp k e).symm⟩
private abbrev pInitIdx {k : ℕ} (hk : 0 < k) (e : Fin k → ℕ+) (n : ℕ) (hn : n < 2 * k := by omega) :
    Fin (minAllGtOnePrefix k hk e).length :=
  ⟨n, lt_of_lt_of_eq hn (length_minAllGtOnePrefix k hk e).symm⟩
private abbrev pIdx {k : ℕ} (hk : 0 < k) (e : Fin k → ℕ+) (n : ℕ) (hn : n < 2 * k + 1 := by omega) :
    Fin (minAllGtOneComp k hk e).length :=
  ⟨n, lt_of_lt_of_eq hn (length_minAllGtOneComp k hk e).symm⟩
private lemma part_minAllGtOnePrefix (k : ℕ) (hk : 0 < k) (e : Fin k → ℕ+)
    (m : Fin (minAllGtOnePrefix k hk e).length) : (minAllGtOnePrefix k hk e).part m =
      if m.1 = 0 then 1 else if h1 : m.1 < k then e ⟨m.1 - 1, by omega⟩
      else if m.1 = k then max (e ⟨k - 1, by omega⟩) (e ⟨0, hk⟩) else e ⟨m.1 - k, by
        have := lt_of_lt_of_eq m.isLt (length_minAllGtOnePrefix k hk e); omega⟩ := by
  change (minAllGtOnePrefix k hk e).blocks[m.1] = _
  simp only [minAllGtOnePrefix, List.getElem_ofFn]
private lemma part_minAllGtOneComp (k : ℕ) (hk : 0 < k) (e : Fin k → ℕ+)
    (m : Fin (minAllGtOneComp k hk e).length) : (minAllGtOneComp k hk e).part m =
      if m.1 = 0 then 1 else if h1 : m.1 < k then e ⟨m.1 - 1, by omega⟩
      else if m.1 = k then max (e ⟨k - 1, by omega⟩) (e ⟨0, hk⟩)
      else if h2 : m.1 < 2 * k then e ⟨m.1 - k, by omega⟩ else 1 := by
  have := lt_of_lt_of_eq m.isLt (length_minAllGtOneComp k hk e)
  have hpart := part_snocOne_eq (minAllGtOnePrefix k hk e) m
  change (minAllGtOneComp k hk e).part m = _ at hpart; rw [hpart]
  by_cases hm : m.1 < (minAllGtOnePrefix k hk e).length
  · rw [dite_eq_left hm, part_minAllGtOnePrefix]; dsimp only
    have := lt_of_lt_of_eq hm (length_minAllGtOnePrefix k hk e); split_ifs <;> first | omega | rfl
  · have : ¬ m.1 < 2 * k := fun h ↦ hm ((length_minAllGtOnePrefix k hk e).symm ▸ h)
    rw [dite_eq_right hm]; split_ifs <;> first | omega | rfl
private lemma part_minAllGtOneComp_self_le {k : ℕ} {hk : 0 < k} {e : Fin k → ℕ+}
    (i : Fin (allGtOneComp k e).length) : (allGtOneComp k e).part i ≤ (minAllGtOneComp k hk e).part
      (pIdx hk e i.1 (by have := lt_of_lt_of_eq i.isLt (length_allGtOneComp k e); omega)) := by
  have := lt_of_lt_of_eq i.isLt (length_allGtOneComp k e)
  rw [part_allGtOneComp, part_minAllGtOneComp]; dsimp only
  split_ifs <;> first | exact le_rfl | exact (e _).pos | omega |
    exact le_trans (le_of_eq (congrArg e (Fin.ext (by dsimp; omega)))) (le_max_left _ _)
private lemma part_minAllGtOneComp_tail_le {k : ℕ} {hk : 0 < k} {e : Fin k → ℕ+}
    (i : Fin (allGtOneComp k e).length) : (allGtOneComp k e).part i ≤
      (minAllGtOneComp k hk e).part (pIdx hk e (i.1 + k - 1)
        (by have := lt_of_lt_of_eq i.isLt (length_allGtOneComp k e); omega)) := by
  have := lt_of_lt_of_eq i.isLt (length_allGtOneComp k e)
  rw [part_allGtOneComp, part_minAllGtOneComp]; dsimp only
  split_ifs <;> first | exact le_rfl | exact (e _).pos | omega |
    exact le_of_eq (congrArg e (Fin.ext (by dsimp; omega))) |
    exact le_trans (le_of_eq (congrArg e (Fin.ext (by dsimp; omega)))) (le_max_right _ _)
/-- **Theorem 4.3 (Part 1)** (, `minimalprolific.tex:63-71`):
`minAllGtOneComp k hk e` is prolific for `allGtOneComp k e`. -/
theorem isProlific_minAllGtOneComp (k : ℕ) (hk : 0 < k) (e : Fin k → ℕ+) :
    IsProlific (allGtOneComp k e) (minAllGtOneComp k hk e) := by
  let u := allGtOneComp k e; let p := minAllGtOneComp k hk e
  have hu : u.length = k + 2 := length_allGtOneComp k e
  have hp : p.length = 2 * k + 1 := length_minAllGtOneComp k hk e
  rw [isProlific_iff_forall_oneInsertion]; rintro (r | gap)
  · have := lt_of_lt_of_eq r.isLt hp; by_cases hr : r.1 ≤ k
    · refine occ_lt_incPart_of_parts (fun i ↦ pIdx hk e (if i.1 ≤ k then i.1 else 2 * k)
          (by have := lt_of_lt_of_eq i.isLt hu; split_ifs <;> omega))
        (fun a b hab ↦ Fin.mk_lt_mk.mpr (by
          have := lt_of_lt_of_eq a.isLt hu; have := lt_of_lt_of_eq b.isLt hu
          have : a.1 < b.1 := hab; change (if a.1 ≤ k then a.1 else 2 * k) <
            if b.1 ≤ k then b.1 else 2 * k; split_ifs <;> omega))
        (uIdx e r.1) (Fin.ext (by simp [hr])) fun i ↦ by
          have := lt_of_lt_of_eq i.isLt hu; split_ifs
          exacts [part_minAllGtOneComp_self_le i, by
            rw [part_allGtOneComp, ite_eq_right (by omega), dite_eq_right (by omega)]
            exact (p.part _).pos]
    · refine occ_lt_incPart_of_parts (fun i ↦ pIdx hk e (if i.1 = 0 then 0 else i.1 + k - 1)
          (by have := lt_of_lt_of_eq i.isLt hu; split_ifs <;> omega))
        (fun a b hab ↦ Fin.mk_lt_mk.mpr (by
          have := lt_of_lt_of_eq a.isLt hu; have := lt_of_lt_of_eq b.isLt hu
          have : a.1 < b.1 := hab; change (if a.1 = 0 then 0 else a.1 + k - 1) <
            if b.1 = 0 then 0 else b.1 + k - 1; split_ifs <;> omega))
        (uIdx e (r.1 + 1 - k)) (Fin.ext (by
          change (if r.1 + 1 - k = 0 then 0 else r.1 + 1 - k + k - 1) = r.1; split_ifs <;> omega))
        fun i ↦ by
          split_ifs with hi0; · rw [part_allGtOneComp, ite_eq_left hi0]; exact (p.part _).pos
          · exact part_minAllGtOneComp_tail_le i
  · by_cases hg : gap.1 ≤ k
    · refine occ_lt_insertOne_of_parts _ (strictMono_ite_gap gap ⟨0, u.length_pos⟩
        (fun i ↦ pIdx hk e (i.1 + k - 1) (by have := lt_of_lt_of_eq i.isLt hu; omega))
        (fun a b hab ↦ Fin.mk_lt_mk.mpr (by
          have : a.1 < b.1 := hab; change a.1 + k - 1 < b.1 + k - 1; omega))
        (fun _ hi ↦ absurd hi (not_lt.mpr (Nat.zero_le _)))
        (fun i hi ↦ by have : 0 < i.1 := hi; change gap.1 ≤ i.1 + k - 1; omega))
        ⟨0, u.length_pos⟩ (by simp) fun i ↦ by
          split_ifs with hi0; · rw [hi0, part_insertOne_self]; rfl
          · rw [part_insertOne_succAbove]; exact part_minAllGtOneComp_tail_le i
    · refine occ_lt_insertOne_of_parts _ (strictMono_ite_gap gap (uIdx e (k + 1))
        (fun i ↦ pIdx hk e i.1 (by have := lt_of_lt_of_eq i.isLt hu; omega)) (fun _ _ h ↦ h)
        (fun i hi ↦ by have : i.1 < k + 1 := hi; change i.1 < gap.1; omega)
        (fun i hi ↦ by have := lt_of_lt_of_eq i.isLt hu; change k + 1 < i.1 at hi; omega))
        (uIdx e (k + 1)) (by simp) fun i ↦ by
          split_ifs with hi1; · rw [hi1, part_insertOne_self]; simp [part_allGtOneComp]
          · rw [part_insertOne_succAbove]; exact part_minAllGtOneComp_self_le i
private lemma compLe_take_prefix_allGtOne {k : ℕ} (hk : 0 < k) (e : Fin k → ℕ+) (v : Comp) :
    ∃ v' : Comp, compLe v v' ∧ compLe (minAllGtOnePrefix k hk e) v' ∧
      (¬ compLe (minAllGtOneComp k hk e) v → ¬ compLe (minAllGtOneComp k hk e) v') := by
  let pInit := minAllGtOnePrefix k hk e; let p := minAllGtOneComp k hk e
  have hpInit : pInit.length = 2 * k := length_minAllGtOnePrefix k hk e
  have hp : p.length = 2 * k + 1 := length_minAllGtOneComp k hk e
  by_cases hpv : compLe p v
  · exact ⟨v, le_rfl, le_trans (Order.dominatedSubword_append_left pInit.blocks [1]) hpv,
      absurd hpv⟩
  let P : ℕ → Prop :=
    fun t ↦ t ≤ 2 * k ∧ ∀ hne : pInit.blocks.take t ≠ [], compLe ⟨pInit.blocks.take t, hne⟩ v
  have : DecidablePred P := Classical.decPred P; let S := (Finset.range (2 * k + 1)).filter P
  have h0S : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), Nat.zero_le _, by simp⟩
  let t := S.max' ⟨0, h0S⟩; have htP := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
  have htl : ∀ s ≤ 2 * k, (pInit.blocks.take s).length = s :=
    fun s hs ↦ List.length_take_of_le (by change s ≤ pInit.length; omega)
  let tail := pInit.blocks.drop t
  let v' : Comp := ⟨v.blocks ++ tail, List.append_ne_nil_of_left_ne_nil v.nonempty tail⟩
  refine ⟨v', Order.dominatedSubword_append_left v.blocks _, ?_, fun _ hpv' ↦ ?_⟩
  · change Order.DominatedSubword (· ≤ ·) pInit.blocks (v.blocks ++ tail); by_cases ht0 : t = 0
    · rw [show tail = pInit.blocks by simp [tail, ht0]]
      exact Order.dominatedSubword_append_right v.blocks pInit.blocks
    · rw [← List.take_append_drop t pInit.blocks]; exact Order.DominatedSubword.append
        (htP.2 (List.ne_nil_of_length_pos (by rw [htl t htP.1]; omega))) (.refl tail)
  · by_cases ht_full : t = 2 * k
    · exact hpv ((PosComposition.ext
        (by simp [v', tail, show pInit.blocks.length ≤ t by change pInit.length ≤ t; omega]) :
        v' = v) ▸ hpv')
    obtain ⟨e_p, he_p⟩ := compLe_iff_exists_orderEmbedding.mp hpv'
    have ht_lt : t < 2 * k := lt_of_le_of_ne htP.1 ht_full
    have hvl : v'.length = v.length + (2 * k - t) := by
      simp [v', tail, PosComposition.length_def, List.length_drop,
        show pInit.blocks.length = 2 * k from hpInit]
    have hv_lt : ∀ i : Fin (t + 1), (e_p (pIdx hk e i.1)).1 < v.length := fun i ↦ by
      have h1 : (e_p (pIdx hk e i.1)).1 ≤ (e_p (pIdx hk e t)).1 :=
        e_p.monotone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp i.isLt))
      have hsub := strictMono_sub_le e_p e_p.strictMono (pIdx hk e t)
      change (e_p (pIdx hk e t)).1 + (p.length - t) ≤ v'.length at hsub; omega
    let q : Comp :=
      ⟨pInit.blocks.take (t + 1), List.ne_nil_of_length_pos (by rw [htl (t + 1) ht_lt]; omega)⟩
    have hqt : q.length = t + 1 := htl (t + 1) ht_lt
    let f : Fin q.length → Fin v.length := fun i ↦
      ⟨(e_p (pIdx hk e i.1 (by have := lt_of_lt_of_eq i.isLt hqt; omega))).1,
        hv_lt ⟨i.1, lt_of_lt_of_eq i.isLt hqt⟩⟩
    exact absurd (S.le_max' (t + 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, fun _ ↦ compLe_iff_exists_orderEmbedding.mpr
        ⟨OrderEmbedding.ofStrictMono f fun _ _ h ↦ e_p.strictMono (Fin.mk_lt_mk.mpr h), fun i ↦ by
          have hi := lt_of_lt_of_eq i.isLt hqt
          have hpu : q.part i = p.part (pIdx hk e i.1 (by omega)) :=
            (List.getElem_take (h := by rw [htl (t + 1) ht_lt]; exact hi)).trans
              (List.getElem_append_left (by change i.1 < pInit.length; omega)).symm
          change q.part i ≤ v.part (f i)
          rw [hpu, show v.part (f i) = v'.part ⟨(f i).1, _⟩ from
            (List.getElem_append_left (f i).isLt).symm]
          exact he_p _⟩⟩)) (Nat.not_succ_le_self t)
private lemma greedyMatch_extend_step {u v : Comp} {g : Fin u.length → Fin v.length}
    (hg : greedyMatch u v = some g) (k₀ : Fin u.length) (hk₀ : 0 < k₀.1) (x : Fin v.length)
    (hx_gt : g ⟨k₀.1 - 1, lt_trans (Nat.sub_lt hk₀ Nat.zero_lt_one) k₀.isLt⟩ < x)
    (hx_part : u.part k₀ ≤ v.part x) : g k₀ ≤ x := by
  by_contra! hlt
  let emb₀ : Fin (k₀.1 + 1) → Fin v.length :=
    fun t ↦ if ht : t.1 < k₀.1 then g ⟨t.1, lt_trans ht k₀.isLt⟩ else x
  exact greedyMatch_point_contra hg k₀ (OrderEmbedding.ofStrictMono emb₀ fun a b hab ↦ by
    have := a.isLt; have := b.isLt; have : a.1 < b.1 := hab; dsimp only [emb₀]; split_ifs with ha
    exacts [greedyMatch_strictMono hg hab, lt_of_le_of_lt ((greedyMatch_strictMono hg).monotone
      (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt ha))) hx_gt, by omega, by omega]) (fun t ↦ by
    change u.part ⟨t.1, _⟩ ≤ v.part (emb₀ t); dsimp only [emb₀]; split_ifs with ht
    exacts [greedyMatch_part_le hg ⟨t.1, lt_trans ht k₀.isLt⟩,
      by rwa [show (⟨t.1, lt_of_lt_of_le t.isLt k₀.isLt⟩ : Fin u.length) = k₀ from
        Fin.ext (by have := t.isLt; dsimp; omega)]])
    (by change emb₀ ⟨k₀.1, Nat.lt_succ_self _⟩ < g k₀; simpa [emb₀] using hlt)
private lemma minAllGtOne_tail_contra {k : ℕ} (hk : 0 < k) (e : Fin k → ℕ+) {v' : Comp}
    {g : Fin (minAllGtOnePrefix k hk e).length → Fin v'.length}
    (hg : greedyMatch (minAllGtOnePrefix k hk e) v' = some g)
    (hnot_pv' : ¬ compLe (minAllGtOnePrefix k hk e).snocOne v')
    (h_emb : Fin (allGtOneComp k e).length ↪o Fin (v'.length + 1)) (gap : Fin (v'.length + 1))
    (h_part : ∀ i, (allGtOneComp k e).part i ≤ (v'.applyInsertion (.insertOne gap)).part
      ((h_emb i).cast (length_applyInsertion_insertOne v' gap).symm))
    (hgap_lt : gap < h_emb (uIdx e 1))
    (hk_le : (g (pInitIdx hk e k)).1 + 1 ≤ (h_emb (uIdx e 1)).1) : False := by
  let u := allGtOneComp k e; let pInit := minAllGtOnePrefix k hk e
  have hsucc : ∀ (m : ℕ) (hm : m < k),
      (g (pInitIdx hk e (k + m))).1 + 1 ≤ (h_emb (uIdx e (m + 1))).1 := by
    intro m hm; induction m with
    | zero => exact hk_le
    | succ m ih =>
      have hgm := ih (by omega); have := (h_emb (uIdx e (k + 1))).isLt
      have hlt_k1 : (h_emb (uIdx e (m + 2))).1 < (h_emb (uIdx e (k + 1))).1 :=
        h_emb.strictMono (Fin.mk_lt_mk.mpr (by omega) : uIdx e (m + 2) < uIdx e (k + 1))
      have hgap_lt2 : gap.1 < (h_emb (uIdx e (m + 2))).1 := lt_trans hgap_lt
        (h_emb.strictMono (Fin.mk_lt_mk.mpr (by omega) : uIdx e 1 < uIdx e (m + 2)))
      have hs' : (h_emb (uIdx e (m + 1))).1 < (h_emb (uIdx e (m + 2))).1 :=
        h_emb.strictMono (Fin.mk_lt_mk.mpr (by omega) : uIdx e (m + 1) < uIdx e (m + 2))
      let x1 : Fin v'.length := ⟨(h_emb (uIdx e (m + 2))).1 - 1, by omega⟩
      have hpu : pInit.part (pInitIdx hk e (k + m + 1)) = u.part (uIdx e (m + 2)) := by
        rw [part_minAllGtOnePrefix, part_allGtOneComp]; dsimp only
        rw [ite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), dite_eq_left (by omega)]
        exact congrArg e (Fin.ext (by dsimp; omega))
      have hle := greedyMatch_extend_step hg (pInitIdx hk e (k + m + 1)) (by dsimp; omega) x1
        (Fin.mk_lt_mk.mpr (by change (g (pInitIdx hk e (k + m))).1 < x1.1; dsimp [x1]; omega))
        (hpu ▸ part_insertOne_of_gt hgap_lt2 ▸ h_part (uIdx e (m + 2)))
      change (g (pInitIdx hk e (k + (m + 1)))).1 ≤ x1.1 at hle
      change (g (pInitIdx hk e (k + (m + 1)))).1 + 1 ≤ (h_emb (uIdx e (m + 2))).1
      dsimp [x1] at hle; omega
  have hge_last := hsucc (k - 1) (by omega)
  rw [show pInitIdx hk e (k + (k - 1)) =
      ⟨pInit.length - 1, Nat.sub_lt pInit.length_pos Nat.zero_lt_one⟩ from
      Fin.ext (by dsimp [pInitIdx]; rw [length_minAllGtOnePrefix]; omega),
    greedyMatch_snocOne_last_eq hnot_pv' hg,
    show uIdx e (k - 1 + 1) = uIdx e k from Fin.ext (by dsimp [uIdx]; omega)] at hge_last
  have hle1 : (h_emb (uIdx e k)).1 < (h_emb (uIdx e (k + 1))).1 :=
    h_emb.strictMono (Fin.mk_lt_mk.mpr (by omega) : uIdx e k < uIdx e (k + 1))
  have := (h_emb (uIdx e (k + 1))).isLt
  change (v'.length - 1) + 1 ≤ (h_emb (uIdx e k)).1 at hge_last; omega
private lemma minAllGtOne_left_contra {k : ℕ} (hk : 0 < k) (e : Fin k → ℕ+) {v' : Comp}
    {g : Fin (minAllGtOnePrefix k hk e).length → Fin v'.length}
    (hg : greedyMatch (minAllGtOnePrefix k hk e) v' = some g) (k₀ : ℕ) (hk₀ : k₀ ≤ k)
    (h_emb : Fin (allGtOneComp k e).length ↪o Fin (v'.length + 1)) (gap : Fin (v'.length + 1))
    (hi₀ : h_emb (uIdx e (k + 1)) = gap) (hgap_lt_v : gap.1 ≤ v'.length)
    (h_part : ∀ i, (allGtOneComp k e).part i ≤ (v'.applyInsertion (.insertOne gap)).part
      ((h_emb i).cast (length_applyInsertion_insertOne v' gap).symm))
    (hpu_le : ∀ t : Fin (k₀ + 1), (minAllGtOnePrefix k hk e).part
      ⟨t.1, lt_of_lt_of_le t.isLt (by rw [length_minAllGtOnePrefix]; omega)⟩ ≤
      (allGtOneComp k e).part (uIdx e t.1 (by have := t.isLt; omega)))
    (hlt_g : (h_emb (uIdx e k₀)).1 < (g (pInitIdx hk e k₀)).1) : False :=
  have hlt_gap : ∀ t : Fin (k₀ + 1), (h_emb (uIdx e t.1 (by have := t.isLt; omega))).1 < gap.1 :=
    fun t ↦ hi₀ ▸ h_emb.strictMono (Fin.mk_lt_mk.mpr (by
      have : t.1 < k₀ + 1 := t.isLt; change t.1 < k + 1; omega))
  greedyMatch_point_contra hg (pInitIdx hk e k₀) (OrderEmbedding.ofStrictMono
    (fun (t : Fin (k₀ + 1)) ↦ ⟨(h_emb (uIdx e t.1 (by have := t.isLt; omega))).1,
      lt_of_lt_of_le (hlt_gap t) hgap_lt_v⟩) fun _ _ hab ↦ h_emb.strictMono (Fin.mk_lt_mk.mpr hab))
    (fun (t : Fin (k₀ + 1)) ↦ le_trans (hpu_le t) (part_insertOne_of_lt (hlt_gap t) ▸
      h_part (uIdx e t.1 (by have := t.isLt; omega)))) hlt_g
private lemma minAllGtOne_gap_cases {k : ℕ} (e : Fin k → ℕ+) (he : ∀ i : Fin k, 1 < e i)
    {v' : Comp} (hv' : IsProlific (allGtOneComp k e) v') (gap : Fin (v'.length + 1)) :
    ∃ h_emb : Fin (allGtOneComp k e).length ↪o Fin (v'.length + 1),
      (∀ i, (allGtOneComp k e).part i ≤ (v'.applyInsertion (.insertOne gap)).part
        ((h_emb i).cast (length_applyInsertion_insertOne v' gap).symm)) ∧
      (h_emb (uIdx e 0) = gap ∨ h_emb (uIdx e (k + 1)) = gap) := by
  obtain ⟨h_emb, i₀, hi₀, h_part⟩ := (PosComposition.occ_lt_applyInsertion_insertOne_iff
    (allGtOneComp k e) v' gap).mp (isProlific_iff_forall_oneInsertion.mp hv' (.insertOne gap))
  have hui₀ : (allGtOneComp k e).part i₀ = 1 := le_antisymm
    (by have h := h_part i₀; rwa [hi₀, part_insertOne_self] at h) ((allGtOneComp k e).part i₀).pos
  have h1 : i₀.1 = 0 ∨ i₀.1 = k + 1 := by
    have := lt_of_lt_of_eq i₀.isLt (length_allGtOneComp k e); rw [part_allGtOneComp] at hui₀
    by_contra! hne; have hik : i₀.1 - 1 < k := by omega
    rw [ite_eq_right hne.1, dite_eq_left hik] at hui₀; exact absurd (hui₀ ▸ he _) (by decide)
  rcases h1 with h | h <;>
    [exact ⟨h_emb, h_part, Or.inl (by convert hi₀ using 2; exact Fin.ext h.symm)⟩;
     exact ⟨h_emb, h_part, Or.inr (by convert hi₀ using 2; exact Fin.ext h.symm)⟩]
/-- **Theorem 4.3 (Part 3)** (, `minimalprolific.tex:98-140`):
every composition `v` that is prolific for `allGtOneComp k e` (with all `1 < e i`) contains
`minAllGtOneComp k hk e`. -/
theorem compLe_minAllGtOneComp_of_isProlific (k : ℕ) (hk : 0 < k) (e : Fin k → ℕ+)
    (he : ∀ i : Fin k, 1 < e i) {v : Comp} (hv : IsProlific (allGtOneComp k e) v) :
    compLe (minAllGtOneComp k hk e) v := by
  let u := allGtOneComp k e; let pInit := minAllGtOnePrefix k hk e; let p := minAllGtOneComp k hk e
  have hu_len : u.length = k + 2 := length_allGtOneComp k e
  by_cases hk1 : k = 1
  · subst hk1
    have hup : u = p := PosComposition.ext_part (by simp [u, p, hu_len]) fun i ↦ by
      have hi := lt_of_lt_of_eq i.isLt hu_len; dsimp only [u, p]
      rw [part_allGtOneComp, part_minAllGtOneComp]
      rcases (show i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 by omega) with h | h | h <;> simp [h]
    exact show compLe p v by rw [← hup]; exact compLe_of_isProlific hv
  by_contra hpv; obtain ⟨v', hvv', hpInit_le, hnot_pv'⟩ := compLe_take_prefix_allGtOne hk e v
  have hv'_pro : IsProlific u v' := isProlific_mono hv hvv'; have hnot_pv'₁ := hnot_pv' hpv
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (greedyMatch_isSome_iff_le.mpr hpInit_le)
  let yIdx := g (pInitIdx hk e k); let xIdx := g (pInitIdx hk e (k - 1))
  by_cases hmax : e ⟨0, hk⟩ ≤ e ⟨k - 1, by omega⟩
  · let gap : Fin (v'.length + 1) := ⟨yIdx.1, Nat.lt_succ_of_lt yIdx.isLt⟩
    obtain ⟨h_emb, h_part, hi0 | hik1⟩ := minAllGtOne_gap_cases e he hv'_pro gap
    · have hgap_lt : gap < h_emb (uIdx e 1) := hi0 ▸ h_emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
      exact minAllGtOne_tail_contra hk e hg hnot_pv'₁ h_emb gap h_part hgap_lt
        (Nat.succ_le_of_lt (Fin.lt_def.mp hgap_lt))
    · refine minAllGtOne_left_contra hk e hg k le_rfl h_emb gap hik1 yIdx.isLt.le h_part
        (fun t ↦ ?_) (by
          have h := h_emb.strictMono (Fin.mk_lt_mk.mpr (by omega) : uIdx e k < uIdx e (k + 1))
          rwa [hik1] at h)
      have ht : t.1 ≤ k := Nat.lt_succ_iff.mp t.isLt; rw [part_minAllGtOnePrefix, part_allGtOneComp]
      dsimp only; split_ifs <;> first | exact le_rfl | omega |
        exact le_of_eq (by rw [max_eq_left hmax]; exact congrArg e (Fin.ext (by dsimp; omega)))
  · have hlt_max : e ⟨k - 1, by omega⟩ < e ⟨0, hk⟩ := lt_of_not_ge hmax
    let gap : Fin (v'.length + 1) := ⟨xIdx.1 + 1, Nat.succ_lt_succ xIdx.isLt⟩
    obtain ⟨h_emb, h_part, hi0 | hik1⟩ := minAllGtOne_gap_cases e he hv'_pro gap
    · have hgap_lt : gap < h_emb (uIdx e 1) := hi0 ▸ h_emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hs := h_emb.strictMono (Fin.mk_lt_mk.mpr (by omega) : uIdx e 1 < uIdx e (k + 1))
      have := (h_emb (uIdx e (k + 1))).isLt
      let h1_v : Fin v'.length := ⟨(h_emb (uIdx e 1)).1 - 1, by omega⟩
      have hpu : pInit.part (pInitIdx hk e k) = u.part (uIdx e 1) := by
        rw [part_minAllGtOnePrefix, part_allGtOneComp]; dsimp only
        rw [ite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left rfl,
          ite_eq_right (by omega), dite_eq_left (by omega), max_eq_right hlt_max.le]
      have hy_le := greedyMatch_extend_step hg (pInitIdx hk e k) hk h1_v
        (Fin.mk_lt_mk.mpr (by change xIdx.1 < h1_v.1; have : gap.1 < (h_emb (uIdx e 1)).1 := hgap_lt
                              dsimp [gap, h1_v] at *; omega))
        (hpu ▸ part_insertOne_of_gt (v := v') (gap := gap) hgap_lt ▸ h_part (uIdx e 1))
      exact minAllGtOne_tail_contra hk e hg hnot_pv'₁ h_emb gap h_part hgap_lt
        (by have : yIdx.1 ≤ h1_v.1 := hy_le; dsimp [gap, h1_v] at *; omega)
    · refine minAllGtOne_left_contra hk e hg (k - 1) (Nat.sub_le k 1) h_emb gap hik1
        (Nat.succ_le_of_lt xIdx.isLt) h_part (fun t ↦ by
      have ht : t.1 < k := Nat.lt_of_lt_of_le t.isLt (Nat.sub_add_cancel hk).le
      rw [part_minAllGtOnePrefix, part_allGtOneComp]; dsimp only; split_ifs <;>
        first | exact le_rfl | omega) (by
      have h1 : (h_emb (uIdx e (k - 1))).1 < (h_emb (uIdx e k)).1 :=
        h_emb.strictMono (Fin.mk_lt_mk.mpr (by omega) : uIdx e (k - 1) < uIdx e k)
      have h2 : (h_emb (uIdx e k)).1 < (h_emb (uIdx e (k + 1))).1 :=
        h_emb.strictMono (Fin.mk_lt_mk.mpr (by omega) : uIdx e k < uIdx e (k + 1))
      rw [hik1] at h2; change (h_emb (uIdx e k)).1 < xIdx.1 + 1 at h2
      change (h_emb (uIdx e (k - 1))).1 < xIdx.1; omega)
/-- **Theorem 4.3 (Part 2)** (, `minimalprolific.tex:73-96`):
no composition strictly contained in `minAllGtOneComp k hk e` is prolific for `allGtOneComp k e`. -/
theorem not_isProlific_of_lt_minAllGtOneComp (k : ℕ) (hk : 0 < k) (e : Fin k → ℕ+) {q : Comp}
    (he : ∀ i : Fin k, 1 < e i) (hq : compLt q (minAllGtOneComp k hk e)) :
    ¬ IsProlific (allGtOneComp k e) q :=
  fun hpro ↦ not_le_of_gt hq (compLe_minAllGtOneComp_of_isProlific k hk e he hpro)
/-- **Theorem 4.3** (, `minimalprolific.tex:56-140`): for
`u = 1 e₀ … e_{k-1} 1` with `k > 0` and every `e i > 1`, `minAllGtOneComp k hk e` is the unique
minimal `u`-prolific composition. -/
theorem minProlific_allGtOneComp (k : ℕ) (hk : 0 < k) (e : Fin k → ℕ+) (he : ∀ i : Fin k, 1 < e i) :
    minProlific (allGtOneComp k e) = {minAllGtOneComp k hk e} :=
  minProlific_eq_singleton_iff.mpr ⟨isProlific_minAllGtOneComp k hk e,
    fun _ hv ↦ compLe_minAllGtOneComp_of_isProlific k hk e he hv⟩
end MinConst

/-! ### 5. Lemma 4.4: Every Part of a Minimal Prolific Composition Is Used -/
section PartUse
/-- Canonical injection of part indices from `v` into `v.applyInsertion ins`. -/
@[expose] def insMapIdx (v : Comp) (ins : OneInsertion v) (i : Fin v.length) :
    Fin (v.applyInsertion ins).length :=
  match ins with
  | .incPart _ => i.cast (length_applyInsertion_incPart v _).symm
  | .insertOne gap => (gap.succAbove i).cast (length_applyInsertion_insertOne v gap).symm
lemma insMapIdx_injective (v : Comp) (ins : OneInsertion v) :
    Function.Injective (insMapIdx v ins) := fun _ _ h ↦ by
  cases ins
  · exact Fin.ext (by simpa [insMapIdx] using congrArg Fin.val h)
  · exact Fin.succAbove_right_injective (Fin.ext (by simpa [insMapIdx] using congrArg Fin.val h))
private def insEmb (v : Comp) (ins : OneInsertion v) :
    Fin v.length ↪o Fin (v.applyInsertion ins).length := OrderEmbedding.ofStrictMono
  (insMapIdx v ins) fun _ _ h ↦ by cases ins <;> [exact h; exact Fin.strictMono_succAbove _ h]
private lemma part_applyInsertion_incPart_eq (v : Comp) (r j : Fin v.length) :
    (v.applyInsertion (.incPart r)).part (j.cast (length_applyInsertion_incPart v r).symm) =
      if j = r then v.part r + 1 else v.part j := by
  have hj : j.1 < (v.blocks.set r.1 (v.part r + 1)).length := by rw [List.length_set]; exact j.isLt
  change (v.blocks.set r.1 (v.part r + 1))[j.1]'hj = _; rw [List.getElem_set]
  by_cases hjr : j = r; · subst hjr; simp
  · simp only [hjr, show r.1 ≠ j.1 from fun h ↦ hjr (Fin.ext h.symm), ↓reduceIte]
    exact list_getElem_eq v.blocks rfl _ _
/-- Number of occurrences of `u` in `v` supported on `X` (`0` if `X ∉ supp u v`). -/
@[expose] noncomputable def occAt (u v : Comp) (X : Finset (Fin v.length)) : ℕ :=
  if hX : X ∈ supp u v then ∏ i : Fin u.length,
    Nat.choose (v.part (X.orderEmbOfFin (card_eq_of_mem_supp hX) i) : ℕ) (u.part i : ℕ) else 0
theorem occ_eq_sum_supp_occAt (u v : Comp) : occ u v = ∑ X ∈ supp u v, occAt u v X := by
  rw [occ_eq_sum_supp_prod, ← Finset.sum_attach (supp u v) (occAt u v)]
  exact Finset.sum_congr rfl fun ⟨X, hX⟩ _ ↦ by simp [occAt, hX]
/-- Contribution to `occ u (v.applyInsertion ins)` coming from occurrences of `u` in `v` prior to
applying `ins`, pulled back along `insMapIdx v ins`. -/
@[expose] noncomputable def prevOccAt (u v : Comp) (ins : OneInsertion v)
    (Y : Finset (Fin (v.applyInsertion ins).length)) : ℕ :=
  if Y ∈ supp u (v.applyInsertion ins) then
    occAt u v (Y.preimage (insMapIdx v ins) (insMapIdx_injective v ins).injOn) else 0
private lemma orderEmbOfFin_eq_of_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) {X : Finset α} {Y : Finset β} {k : ℕ} (hmap : X.map f.toEmbedding = Y)
    (hX : X.card = k) (hY : Y.card = k) (i : Fin k) :
    Y.orderEmbOfFin hY i = f (X.orderEmbOfFin hX i) :=
  congrFun (Finset.orderEmbOfFin_unique hY (fun j ↦ hmap ▸
    Finset.mem_map_of_mem f.toEmbedding (Finset.orderEmbOfFin_mem X hX j))
    (f.strictMono.comp (X.orderEmbOfFin hX).strictMono)).symm i
private lemma part_le_applyInsertion_insMapIdx (v : Comp) (ins : OneInsertion v)
    (j : Fin v.length) : v.part j ≤ (v.applyInsertion ins).part (insMapIdx v ins j) := by
  cases ins with
  | incPart r => rw [insMapIdx, part_applyInsertion_incPart_eq]
                 split_ifs with h; exacts [h ▸ Nat.le_succ _, le_rfl]
  | insertOne gap => rw [insMapIdx, part_insertOne_succAbove]
private lemma mem_supp_map_insEmb {u v : Comp} (ins : OneInsertion v)
    {X : Finset (Fin v.length)} (hX : X ∈ supp u v) :
    X.map (insEmb v ins).toEmbedding ∈ supp u (v.applyInsertion ins) :=
  let ⟨e, he_map, he_part⟩ := mem_supp_iff_orderEmbedding.mp hX
  mem_supp_iff_orderEmbedding.mpr ⟨e.trans (insEmb v ins), by rw [← he_map, Finset.map_map]; rfl,
    fun i ↦ le_trans (he_part i) (part_le_applyInsertion_insMapIdx v ins (e i))⟩
private lemma map_insEmb_preimage_eq_of_mem_supp {u v : Comp} {ins : OneInsertion v}
    {Y : Finset (Fin (v.applyInsertion ins).length)} (hY : Y ∈ supp u (v.applyInsertion ins))
    (hX : Y.preimage (insMapIdx v ins) (insMapIdx_injective v ins).injOn ∈ supp u v) :
    (Y.preimage (insMapIdx v ins) (insMapIdx_injective v ins).injOn).map
      (insEmb v ins).toEmbedding = Y :=
  Finset.eq_of_subset_of_card_le (Finset.map_subset_iff_subset_preimage.mpr fun _ hx ↦ hx)
    (by rw [Finset.card_map, card_eq_of_mem_supp hX, card_eq_of_mem_supp hY])
theorem prevOccAt_le_occAt (u v : Comp) (ins : OneInsertion v)
    (Y : Finset (Fin (v.applyInsertion ins).length)) :
    prevOccAt u v ins Y ≤ occAt u (v.applyInsertion ins) Y := by
  dsimp only [prevOccAt]; split_ifs with hY; swap; · rw [occAt, dite_eq_right hY]
  by_cases hX : Y.preimage (insMapIdx v ins) (insMapIdx_injective v ins).injOn ∈ supp u v
  swap; · rw [occAt, dite_eq_right hX]; exact Nat.zero_le _
  set X := Y.preimage (insMapIdx v ins) (insMapIdx_injective v ins).injOn
  rw [occAt, dite_eq_left hX, occAt, dite_eq_left hY]
  refine Finset.prod_le_prod fun i _ ↦ Nat.choose_le_choose _ ?_
  rw [orderEmbOfFin_eq_of_map (insEmb v ins) (map_insEmb_preimage_eq_of_mem_supp hY hX)
    (card_eq_of_mem_supp hX) (card_eq_of_mem_supp hY) i]
  exact part_le_applyInsertion_insMapIdx v ins _
theorem sum_supp_prevOccAt_eq_occ (u v : Comp) (ins : OneInsertion v) :
    ∑ Y ∈ supp u (v.applyInsertion ins), prevOccAt u v ins Y = occ u v := by
  rw [occ_eq_sum_supp_occAt]
  let f : Finset (Fin v.length) → Finset (Fin (v.applyInsertion ins).length) :=
    fun X ↦ X.map (insEmb v ins).toEmbedding
  have hf_pre : ∀ X, (f X).preimage (insMapIdx v ins) (insMapIdx_injective v ins).injOn = X :=
    fun X ↦ Finset.ext fun x ↦ by
      simp [f, insEmb, (insMapIdx_injective v ins).eq_iff, OrderEmbedding.ofStrictMono]
  rw [← Finset.sum_subset (Finset.image_subset_iff.mpr fun _ hX ↦ mem_supp_map_insEmb ins hX)
      (fun Y hY hnot ↦ by
        dsimp only [prevOccAt]; rw [ite_eq_left hY]
        by_cases hpre : Y.preimage (insMapIdx v ins) (insMapIdx_injective v ins).injOn ∈ supp u v
        · exact absurd (Finset.mem_image.mpr
            ⟨_, hpre, map_insEmb_preimage_eq_of_mem_supp hY hpre⟩) hnot
        · simp [occAt, hpre]),
    Finset.sum_image fun _ _ _ _ h ↦ Finset.map_injective (insEmb v ins).toEmbedding h]
  exact Finset.sum_congr rfl fun X hX ↦ by
    simp only [prevOccAt, mem_supp_map_insEmb ins hX, ↓reduceIte]; congr 1; exact hf_pre X
private lemma prevOccAt_lt_contra {u v : Comp} (ins : OneInsertion v)
    {Y : Finset (Fin (v.applyInsertion ins).length)}
    (hlt : prevOccAt u v ins Y < occAt u (v.applyInsertion ins) Y)
    (hsurj : ∀ y ∈ Y, ∃ x : Fin v.length, insMapIdx v ins x = y)
    (hpart : ∀ j ∈ Y.preimage (insMapIdx v ins) (insMapIdx_injective v ins).injOn,
      (v.applyInsertion ins).part (insMapIdx v ins j) = v.part j) : False := by
  have hY : Y ∈ supp u (v.applyInsertion ins) := by by_contra hn; simp [prevOccAt, occAt, hn] at hlt
  set X := Y.preimage (insMapIdx v ins) (insMapIdx_injective v ins).injOn
  have hmap : X.map (insEmb v ins).toEmbedding = Y := Finset.ext fun y ↦ by
    simp only [Finset.mem_map, Finset.mem_preimage, X]
    exact ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ let ⟨x, hx⟩ := hsurj y hy; ⟨x, hx ▸ hy, hx⟩⟩
  have hcardY := card_eq_of_mem_supp hY
  have hcardX : X.card = u.length := by
    rw [← Finset.card_map (insEmb v ins).toEmbedding, hmap]; exact hcardY
  obtain ⟨e, he_map, he_part⟩ := mem_supp_iff_orderEmbedding.mp hY
  have he_eq : Y.orderEmbOfFin hcardY = e := DFunLike.ext' (Finset.orderEmbOfFin_unique hcardY
    (fun i ↦ he_map ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i)) e.strictMono).symm
  have hX : X ∈ supp u v := mem_supp_iff_orderEmbedding.mpr ⟨X.orderEmbOfFin hcardX,
    Finset.map_orderEmbOfFin_univ X hcardX, fun i ↦ by
      have h1 := orderEmbOfFin_eq_of_map (insEmb v ins) hmap hcardX hcardY i ▸ he_eq ▸ he_part i
      exact (hpart _ (Finset.orderEmbOfFin_mem X hcardX i)).symm ▸ h1⟩
  have heq : occAt u (v.applyInsertion ins) Y = occAt u v X := by
    rw [occAt, dite_eq_left hY, occAt, dite_eq_left hX]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [orderEmbOfFin_eq_of_map (insEmb v ins) hmap (card_eq_of_mem_supp hX) hcardY i]
    exact congrArg (Nat.choose · (u.part i : ℕ))
      (congrArg PNat.val (hpart _ (Finset.orderEmbOfFin_mem X (card_eq_of_mem_supp hX) i)))
  dsimp only [prevOccAt] at hlt; rw [ite_eq_left hY, heq] at hlt; exact lt_irrefl _ hlt
theorem prevOccAt_incPart_lt_imp_mem {u v : Comp} {r : Fin v.length}
    {Y : Finset (Fin (v.applyInsertion (.incPart r)).length)}
    (hlt : prevOccAt u v (.incPart r) Y < occAt u (v.applyInsertion (.incPart r)) Y) :
    insMapIdx v (.incPart r) r ∈ Y := by
  by_contra hnot; refine prevOccAt_lt_contra (.incPart r) hlt
    (fun y _ ↦ ⟨y.cast (length_applyInsertion_incPart v r), Fin.ext rfl⟩) fun j hj ↦ ?_
  rw [insMapIdx, part_applyInsertion_incPart_eq]
  exact ite_eq_right (fun (h : j = r) ↦ hnot (h ▸ Finset.mem_preimage.mp hj))
theorem prevOccAt_insertOne_lt_imp_mem {u v : Comp} {gap : Fin (v.length + 1)}
    {Y : Finset (Fin (v.applyInsertion (.insertOne gap)).length)}
    (hlt : prevOccAt u v (.insertOne gap) Y < occAt u (v.applyInsertion (.insertOne gap)) Y) :
    gap.cast (length_applyInsertion_insertOne v gap).symm ∈ Y := by
  by_contra hnot; refine prevOccAt_lt_contra (.insertOne gap) hlt (fun y hy ↦ ?_)
    (fun j _ ↦ part_insertOne_succAbove v gap j)
  have hlen := length_applyInsertion_insertOne v gap
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (y := gap) (x := y.cast hlen) fun h ↦
    hnot ((Fin.ext (congrArg Fin.val h).symm : gap.cast hlen.symm = y) ▸ hy)
  exact ⟨j, Fin.ext (by simpa [insMapIdx] using congrArg Fin.val hj)⟩
private def deletePart (v : Comp) (hv : 2 ≤ v.length) (i : Fin v.length) : Comp :=
  ⟨v.blocks.eraseIdx i.1, fun hnil ↦ by
    have := congrArg List.length hnil
    rw [List.length_eraseIdx_of_lt i.isLt] at this; change v.length - 1 = 0 at this; omega⟩
private lemma length_deletePart (v : Comp) (hv : 2 ≤ v.length) (i : Fin v.length) :
    (deletePart v hv i).length = v.length - 1 := by
  simpa [deletePart, PosComposition.length_def] using List.length_eraseIdx_of_lt i.isLt
private lemma part_deletePart_succAbove (v : Comp) (hv : 2 ≤ v.length) (i : Fin v.length)
    (j : Fin (deletePart v hv i).length) : let w := deletePart v hv i
    w.part j = v.part (((i.cast (by rw [length_deletePart]; omega) :
      Fin (w.length + 1)).succAbove j).cast (by rw [length_deletePart]; omega)) := by
  have hj_lt : j.1 < (v.blocks.eraseIdx i.1).length := j.isLt; rcases lt_or_ge j.1 i.1 with hj | hj
  exacts [(List.getElem_eraseIdx_of_lt hj_lt hj).trans
      (list_getElem_eq _ (by simp [val_succAbove_ite, hj]) _ _),
    (List.getElem_eraseIdx_of_ge hj_lt hj).trans
      (list_getElem_eq _ (by simp [val_succAbove_ite, not_lt.mpr hj]) _ _)]
private lemma deletePart_insertOne_occ_lt_of_witness {u v : Comp} {hv : 2 ≤ v.length}
    {i : Fin v.length} {gap_w : Fin ((deletePart v hv i).length + 1)}
    {gap_v : Fin (v.length + 1)}
    (hgap_v : gap_v.1 = if gap_w.1 ≤ i.1 then gap_w.1 else gap_w.1 + 1)
    (e : Fin u.length ↪o Fin (v.length + 1))
    (he_part : ∀ k : Fin u.length, u.part k ≤ (v.applyInsertion (.insertOne gap_v)).part
      ((e k).cast (length_applyInsertion_insertOne v gap_v).symm))
    (hgap_mem : gap_v ∈ Set.range e) (hp_not : gap_v.succAbove i ∉ Set.range e) :
    occ u (deletePart v hv i) <
      occ u ((deletePart v hv i).applyInsertion (.insertOne gap_w)) := by
  let w := deletePart v hv i; have hw_len : w.length = v.length - 1 := length_deletePart v hv i
  have hg_lt : gap_w.1 < v.length := by have := lt_of_lt_of_eq gap_w.isLt (by rw [hw_len]); omega
  let p := gap_v.succAbove i
  let ψ : Fin (w.length + 1) ↪o Fin (v.length + 1) := OrderEmbedding.ofStrictMono
    (fun x ↦ p.succAbove (x.cast (by omega))) fun _ _ hab ↦ Fin.strictMono_succAbove p hab
  have hp_val : p.1 = if gap_w.1 ≤ i.1 then i.1 + 1 else i.1 := by
    dsimp only [p]; rw [val_succAbove_ite, hgap_v]; split_ifs <;> omega
  have hψ_val : ∀ x : Fin (w.length + 1), (ψ x).1 = if x.1 < p.1 then x.1 else x.1 + 1 :=
    fun x ↦ val_succAbove_ite p (x.cast (by omega))
  have hψ_gap : ψ gap_w = gap_v :=
    Fin.ext (by rw [hψ_val, hp_val, hgap_v]; split_ifs <;> omega)
  have hψ_part : ∀ x : Fin (w.length + 1),
      (v.applyInsertion (.insertOne gap_v)).part
        ((ψ x).cast (length_applyInsertion_insertOne v gap_v).symm) =
      (w.applyInsertion (.insertOne gap_w)).part
        (x.cast (length_applyInsertion_insertOne w gap_w).symm) := fun x ↦ by
    rcases eq_or_ne x gap_w with rfl | hne; · rw [hψ_gap, part_insertOne_self, part_insertOne_self]
    · obtain ⟨jw, rfl⟩ := Fin.exists_succAbove_eq hne; rw [part_insertOne_succAbove]
      let i' : Fin (w.length + 1) := i.cast (by omega)
      have hjv : ψ (gap_w.succAbove jw) = gap_v.succAbove ((i'.succAbove jw).cast (by omega)) := by
        refine Fin.ext ?_; have hi' : i'.1 = i.1 := rfl
        rw [hψ_val, val_succAbove_ite gap_w,
          val_succAbove_ite gap_v ((i'.succAbove jw).cast (by omega)),
          Fin.val_cast, val_succAbove_ite i', hi', hp_val, hgap_v]; split_ifs <;> omega
      rw [hjv, part_insertOne_succAbove, part_deletePart_succAbove]
  obtain ⟨i₀, hi₀⟩ := hgap_mem
  have hne_p : ∀ k, e k ≠ p := fun k h ↦ hp_not ⟨k, h⟩
  let e' : Fin u.length → Fin (w.length + 1) :=
    fun k ↦ ((Fin.exists_succAbove_eq (hne_p k)).choose).cast (by omega)
  have he' : ∀ k, ψ (e' k) = e k := fun k ↦ (Fin.exists_succAbove_eq (hne_p k)).choose_spec
  refine occ_lt_insertOne_of_parts e' (fun a b hab ↦ ψ.lt_iff_lt.mp (by
    rw [he' a, he' b]; exact e.strictMono hab)) i₀ (ψ.injective (by rw [he' i₀, hi₀, hψ_gap]))
    fun k ↦ by rw [← hψ_part (e' k), he' k]; exact he_part k
private lemma deletePart_insertOne_occ_lt (u v : Comp) (hv : 2 ≤ v.length) (i : Fin v.length)
    (hfail : ∀ gap : Fin (v.length + 1), ∃ e : Fin u.length ↪o Fin (v.length + 1),
      (∀ k : Fin u.length, u.part k ≤ (v.applyInsertion (.insertOne gap)).part
        ((e k).cast (length_applyInsertion_insertOne v gap).symm)) ∧
      gap ∈ Set.range e ∧ gap.succAbove i ∉ Set.range e)
    (gap_w : Fin ((deletePart v hv i).length + 1)) :
    occ u (deletePart v hv i) < occ u ((deletePart v hv i).applyInsertion (.insertOne gap_w)) := by
  have hw_len := length_deletePart v hv i
  have hg_lt : gap_w.1 < v.length := by have := lt_of_lt_of_eq gap_w.isLt (by rw [hw_len]); omega
  let gap_v : Fin (v.length + 1) :=
    ⟨if gap_w.1 ≤ i.1 then gap_w.1 else gap_w.1 + 1, by split_ifs <;> omega⟩
  obtain ⟨e, he_part, hgap_mem, hp_not⟩ := hfail gap_v
  exact deletePart_insertOne_occ_lt_of_witness rfl e he_part hgap_mem hp_not
private lemma compLe_of_forall_insertOne_occ_lt {β : List ℕ+} (hβ : ∃ b ∈ β, 1 < b) {w : Comp}
    (hins : ∀ gap : Fin (w.length + 1),
      occ (borderOnes β) w < occ (borderOnes β) (w.applyInsertion (.insertOne gap))) :
    compLe (borderOnes β) w := by
  let u := borderOnes β; let uInit : Comp := ⟨1 :: β, List.cons_ne_nil 1 β⟩
  have hlen_u : u.length = uInit.length + 1 := length_borderOnes β
  have hpart_lt : ∀ {k : Fin u.length} (hk : k.1 < uInit.length),
      u.part k = uInit.part ⟨k.1, hk⟩ := fun hk ↦ (part_snocOne_eq uInit _).trans (dite_eq_left hk)
  by_contra hnot
  have hcomp_init : compLe uInit w := by
    obtain ⟨e, i₀, hi₀, he⟩ := (PosComposition.occ_lt_applyInsertion_insertOne_iff u w
      ⟨w.length, Nat.lt_succ_self _⟩).mp (hins ⟨w.length, Nat.lt_succ_self _⟩)
    have hlt_w : ∀ j : Fin uInit.length,
        (e ⟨j.1, hlen_u.symm ▸ Nat.lt_succ_of_lt j.isLt⟩).1 < w.length := fun j ↦ by
      have := strictMono_sub_le e e.strictMono i₀
      have hi0v : (e i₀).1 = w.length := congrArg Fin.val hi₀
      have hs := e.strictMono (Fin.mk_lt_mk.mpr (by have := i₀.isLt; omega) :
        (⟨j.1, hlen_u.symm ▸ Nat.lt_succ_of_lt j.isLt⟩ : Fin u.length) < i₀)
      change (e _).1 < (e i₀).1 at hs; omega
    refine compLe_iff_exists_orderEmbedding.mpr ⟨OrderEmbedding.ofStrictMono
      (fun j ↦ ⟨(e ⟨j.1, hlen_u.symm ▸ Nat.lt_succ_of_lt j.isLt⟩).1, hlt_w j⟩)
      (fun _ _ h ↦ e.strictMono (Fin.mk_lt_mk.mpr h)), fun j ↦ ?_⟩
    have hp := he ⟨j.1, hlen_u.symm ▸ Nat.lt_succ_of_lt j.isLt⟩
    rwa [part_insertOne_of_lt (hlt_w j), hpart_lt j.isLt] at hp
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (greedyMatch_isSome_iff_le.mpr hcomp_init)
  have hg_mono := greedyMatch_strictMono hg; have hg_part := greedyMatch_part_le hg
  let S := Finset.univ.filter fun j : Fin uInit.length ↦ 1 < uInit.part j
  have hS : S.Nonempty := by
    obtain ⟨b, hb, hb1⟩ := hβ; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
    exact ⟨⟨k + 1, Nat.succ_lt_succ hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change 1 < (1 :: β)[k + 1]'(by simp; omega); simpa using hb1⟩⟩
  let r := S.max' hS; have hr1 : 1 < uInit.part r := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hr_sub := strictMono_sub_le g hg_mono r
  let f : Fin uInit.length → Fin w.length :=
    fun s ↦ if hs : s ≤ r then g s else ⟨(g r).1 + (s.1 - r.1), by have := s.isLt; omega⟩
  have hf_le := greedyMatch_minimal hg (OrderEmbedding.ofStrictMono f fun a b hab ↦ by
    have : a.1 < b.1 := hab; dsimp only [f]; split_ifs with ha hb hb
    exacts [hg_mono hab, Fin.mk_lt_mk.mpr (lt_of_le_of_lt (hg_mono.monotone ha) (by omega)),
      absurd (le_trans hab.le hb) ha, Fin.mk_lt_mk.mpr (by omega)]) (fun s ↦ by
    change uInit.part s ≤ w.part (f s); dsimp only [f]; split_ifs with hs
    · exact hg_part s
    · have hs1 : uInit.part s = 1 := le_antisymm (Nat.le_of_not_lt fun hgt ↦ not_lt_of_ge
        (S.le_max' s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)) (lt_of_not_ge hs))
        (uInit.part s).pos
      rw [hs1]; exact (w.part _).pos)
    ⟨uInit.length - 1, Nat.sub_lt uInit.length_pos Nat.zero_lt_one⟩
  rw [greedyMatch_snocOne_last_eq hnot hg] at hf_le
  have hw_le_r : w.length ≤ (g r).1 + (uInit.length - r.1) := by
    have h1 : w.length - 1 ≤ (f ⟨uInit.length - 1,
        Nat.sub_lt uInit.length_pos Nat.zero_lt_one⟩).1 := hf_le
    have := w.length_pos; have := r.isLt; dsimp only [f] at h1; split_ifs at h1 with h
    · have := hg_mono.monotone h; change (g ⟨uInit.length - 1, _⟩).1 ≤ (g r).1 at this; omega
    · dsimp at h1; omega
  let gap : Fin (w.length + 1) := ⟨(g r).1, Nat.lt_succ_of_lt (g r).isLt⟩
  obtain ⟨e, i₀, hi₀, he⟩ := (PosComposition.occ_lt_applyInsertion_insertOne_iff u w gap).mp
    (hins gap)
  let r_u : Fin u.length := ⟨r.1, hlen_u.symm ▸ Nat.lt_succ_of_lt r.isLt⟩
  have hi₀_ne : i₀ ≠ r_u := fun h ↦ by
    have hp := he r_u; rw [← h, hi₀, part_insertOne_self, h, hpart_lt r.isLt] at hp
    exact absurd (lt_of_lt_of_le hr1 hp) (lt_irrefl 1)
  rcases lt_or_gt_of_ne hi₀_ne with hi₀_lt | hi₀_gt
  · have he_sub := strictMono_sub_le e e.strictMono r_u
    have : (e i₀).1 < (e r_u).1 := e.strictMono hi₀_lt; rw [hi₀] at this
    change (e r_u).1 + (u.length - r.1) ≤ w.length + 1 at he_sub
    change (g r).1 < (e r_u).1 at this; omega
  · have ht_lt : ∀ t : Fin (r.1 + 1), t.1 < u.length := fun t ↦ by have := t.isLt; omega
    have hlt_gap : ∀ t : Fin (r.1 + 1), (e ⟨t.1, ht_lt t⟩).1 < gap.1 := fun t ↦ hi₀ ▸
      e.strictMono (Fin.mk_lt_mk.mpr (by have := t.isLt; have : r.1 < i₀.1 := hi₀_gt; omega))
    refine greedyMatch_point_contra hg r (OrderEmbedding.ofStrictMono
      (fun t ↦ ⟨(e ⟨t.1, ht_lt t⟩).1, lt_trans (hlt_gap t) (g r).isLt⟩)
      fun _ _ h ↦ e.strictMono (Fin.mk_lt_mk.mpr h)) (fun t ↦ ?_)
      (by have ht : (e r_u).1 < (e i₀).1 := e.strictMono hi₀_gt; rwa [hi₀] at ht)
    have hp := he ⟨t.1, ht_lt t⟩; rw [part_insertOne_of_lt (hlt_gap t)] at hp
    exact hpart_lt (k := ⟨t.1, ht_lt t⟩)
      (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ t.isLt) r.isLt) ▸ hp
private lemma spliceCover {u w : Comp} (i₀ : Fin u.length) (x : Fin w.length)
    (e' : Fin u.length ↪o Fin (w.length + 1)) (gap : Fin (w.length + 1)) (hgap : gap.1 = x.1 + 1)
    (hi₀ : e' i₀ = gap) (he' : ∀ j, u.part j ≤ (w.applyInsertion (.insertOne gap)).part
      ((e' j).cast (length_applyInsertion_insertOne w gap).symm))
    (hu0 : u.part i₀ = 1) (left : ∀ j, j < i₀ → Fin w.length)
    (hleft_mono : ∀ a b ha hb, a < b → left a ha < left b hb) (hleft_lt : ∀ j hj, left j hj < x)
    (hleft_part : ∀ j hj, u.part j ≤ w.part (left j hj)) : ∃ X ∈ supp u w, x ∈ X := by
  let f : Fin u.length → Fin w.length := fun j ↦
    if hj : j < i₀ then left j hj else if j = i₀ then x
    else ⟨(e' j).1 - 1, by have := (e' j).isLt; omega⟩
  have hgt_gap : ∀ {j}, ¬ j < i₀ → j ≠ i₀ → gap.1 < (e' j).1 :=
    fun h1 h2 ↦ hi₀ ▸ e'.strictMono (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2))
  let emb := OrderEmbedding.ofStrictMono f fun a b hab ↦ by
    dsimp only [f]; by_cases ha1 : a < i₀
    · rw [dite_eq_left ha1]; split_ifs with hb1 hb2
      exacts [hleft_mono a b ha1 hb1 hab, hleft_lt a ha1,
        Fin.mk_lt_mk.mpr (by have := hgt_gap hb1 hb2; have := hleft_lt a ha1; omega)]
    · have hb1 : ¬ b < i₀ := fun h ↦ ha1 (lt_trans hab h)
      have hb2 : b ≠ i₀ := fun h ↦ ha1 (h ▸ hab)
      rw [dite_eq_right ha1, dite_eq_right hb1, ite_eq_right hb2]; split_ifs with ha2
      · have := hgt_gap hb1 hb2; exact Fin.mk_lt_mk.mpr (by omega)
      · have := hgt_gap ha1 ha2; have : (e' a).1 < (e' b).1 := e'.strictMono hab
        exact Fin.mk_lt_mk.mpr (by omega)
  refine ⟨Finset.univ.map emb.toEmbedding, mem_supp_iff_orderEmbedding.mpr ⟨emb, rfl, fun j ↦ by
    change u.part j ≤ w.part (f j); dsimp only [f]; split_ifs with hj1 hj2
    exacts [hleft_part j hj1, by rw [hj2, hu0]; exact (w.part x).pos,
      by have hp := he' j; rwa [part_insertOne_of_gt (hgt_gap hj1 hj2)] at hp]⟩,
    Finset.mem_map.mpr ⟨i₀, Finset.mem_univ _, Fin.ext (by change (f i₀).1 = x.1; simp [f])⟩⟩
private lemma isCovered_of_le_of_forall_insertOne_occ_lt {u w : Comp} (hle : compLe u w)
    (hins : ∀ gap : Fin (w.length + 1), occ u w < occ u (w.applyInsertion (.insertOne gap))) :
    IsCovered u w := by
  intro x; let gap : Fin (w.length + 1) := ⟨x.1 + 1, Nat.succ_lt_succ x.isLt⟩
  obtain ⟨e', i₀, hi₀, he'⟩ :=
    (PosComposition.occ_lt_applyInsertion_insertOne_iff u w gap).mp (hins gap)
  have hu0 : u.part i₀ = 1 :=
    le_antisymm (by have h := he' i₀; rwa [hi₀, part_insertOne_self] at h) (u.part i₀).pos
  by_cases hx : (⟨x.1, Nat.lt_succ_of_lt x.isLt⟩ : Fin (w.length + 1)) ∈ Set.range e'
  · rcases hx with ⟨i₁, hi₁⟩
    have hi_succ : i₁.1 + 1 = i₀.1 := by
      have hlt : i₁ < i₀ := e'.lt_iff_lt.mp (by rw [hi₁, hi₀, Fin.lt_def]; exact Nat.lt_succ_self _)
      by_contra hne; have hmid : i₁.1 + 1 < i₀.1 := lt_of_le_of_ne hlt hne
      let mid : Fin u.length := ⟨i₁.1 + 1, lt_trans hmid i₀.isLt⟩
      have h1 : (e' i₁).1 < (e' mid).1 := e'.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i₁.1))
      have h2 : (e' mid).1 < (e' i₀).1 := e'.strictMono (Fin.mk_lt_mk.mpr hmid)
      rw [hi₁] at h1; rw [hi₀] at h2; change x.1 < (e' mid).1 at h1
      change (e' mid).1 < x.1 + 1 at h2; omega
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (greedyMatch_isSome_iff_le.mpr hle)
    have hg_mono := greedyMatch_strictMono hg; have hg_part := greedyMatch_part_le hg
    rcases lt_trichotomy (g i₁) x with hglt | hgeq | hggt
    · exact spliceCover i₀ x e' gap rfl hi₀ he' hu0 (fun j _ ↦ g j) (fun _ _ _ _ h ↦ hg_mono h)
        (fun j hj ↦ lt_of_le_of_lt
          (hg_mono.monotone (Fin.mk_le_mk.mpr (by have : j.1 < i₀.1 := hj; omega))) hglt)
        fun j _ ↦ hg_part j
    · exact ⟨Finset.univ.map (greedyOrderEmbedding hg).toEmbedding,
        mem_supp_iff_orderEmbedding.mpr ⟨greedyOrderEmbedding hg, rfl, hg_part⟩,
        Finset.mem_map.mpr ⟨i₁, Finset.mem_univ _, by simp [hgeq]⟩⟩
    · have hj_le_x : ∀ j ≤ i₁, (e' j).1 ≤ x.1 := fun j hj ↦ by
        have hle1 : (e' j).1 ≤ (e' i₁).1 := e'.monotone hj; rwa [hi₁] at hle1
      let f : Fin u.length → Fin w.length :=
        fun j ↦ if hj : j ≤ i₁ then ⟨(e' j).1, lt_of_le_of_lt (hj_le_x j hj) x.isLt⟩ else g j
      let emb := OrderEmbedding.ofStrictMono f fun a b hab ↦ by
        dsimp only [f]; split_ifs with ha hb hb
        exacts [Fin.mk_lt_mk.mpr (e'.strictMono hab), lt_of_le_of_lt
            (Fin.mk_le_mk.mpr (hj_le_x a ha)) (lt_trans hggt (hg_mono (not_le.mp hb))),
          absurd (le_trans hab.le hb) ha, hg_mono hab]
      exact ⟨Finset.univ.map emb.toEmbedding, mem_supp_iff_orderEmbedding.mpr ⟨emb, rfl, fun j ↦ by
          change u.part j ≤ w.part (f j); dsimp only [f]; split_ifs with hj
          · have hp := he' j; rwa [part_insertOne_of_lt (v := w) (gap := gap)
              (Nat.lt_succ_of_le (hj_le_x j hj))] at hp
          · exact hg_part j⟩, Finset.mem_map.mpr ⟨i₁, Finset.mem_univ _, Fin.ext (by
            have : (f i₁).1 = (e' i₁).1 := by dsimp only [f]; rw [dite_eq_left le_rfl]
            exact this.trans (congrArg Fin.val hi₁))⟩⟩
  · have hlt_x : ∀ j < i₀, (e' j).1 < x.1 := fun j hj ↦ by
      have h1 : (e' j).1 < gap.1 := hi₀ ▸ e'.strictMono hj
      have h2 : (e' j).1 ≠ x.1 := fun h ↦ hx ⟨j, Fin.ext h⟩; dsimp [gap] at h1; omega
    exact spliceCover i₀ x e' gap rfl hi₀ he' hu0
      (fun j hj ↦ ⟨(e' j).1, lt_trans (hlt_x j hj) x.isLt⟩) (fun _ _ _ _ h ↦ e'.strictMono h) hlt_x
      fun j hj ↦ by have hp := he' j; rwa [part_insertOne_of_lt (v := w) (gap := gap)
        (Nat.lt_succ_of_lt (hlt_x j hj))] at hp
/-- **Lemma 4.4 (unit-insertion form)** (, `minimalprolific.tex:142-155`):
if `u = borderOnes β` has a part `> 1` and `v = borderOnes γ` is minimally `u`-prolific, then
every part `i` has a gap `gap` such that every occurrence of `u` in `v.insertOne gap` hitting
`gap` also uses `gap.succAbove i`. -/
theorem exists_insertOne_new_occ_uses_part {β γ : List ℕ+}
    (hv : IsMinimalProlific (borderOnes β) (borderOnes γ)) (hβ : ∃ b ∈ β, 1 < b)
    (i : Fin (borderOnes γ).length) :
    ∃ gap : Fin ((borderOnes γ).length + 1),
      ∀ e : Fin (borderOnes β).length ↪o Fin ((borderOnes γ).length + 1),
        (∀ k : Fin (borderOnes β).length,
          (borderOnes β).part k ≤ ((borderOnes γ).applyInsertion (.insertOne gap)).part
              ((e k).cast (length_applyInsertion_insertOne _ gap).symm)) →
        gap ∈ Set.range e → gap.succAbove i ∈ Set.range e := by
  let u := borderOnes β; let v := borderOnes γ; by_contra! hfail
  have hv2 : 2 ≤ v.length := by simp [v, length_borderOnes]
  let w := deletePart v hv2 i; have hins := deletePart_insertOne_occ_lt u v hv2 i hfail
  have hcov :=
    isCovered_of_le_of_forall_insertOne_occ_lt (compLe_of_forall_insertOne_occ_lt hβ hins) hins
  refine (isMinimalProlific_iff_forall_lt.mp hv).2 w (lt_of_le_of_ne
    (List.eraseIdx_sublist v.blocks i.1).dominatedSubword fun heq ↦ by
      have hlen : w.length = v.length := congrArg PosComposition.length heq
      rw [length_deletePart] at hlen; omega)
    (isProlific_iff_forall_oneInsertion.mpr fun
      | .incPart r =>
        let ⟨_, hX, hrX⟩ := hcov r; let ⟨e, he_map, he⟩ := mem_supp_iff_orderEmbedding.mp hX
        let ⟨i₀, _, hi₀⟩ := Finset.mem_map.mp (he_map ▸ hrX)
        occ_lt_incPart_of_parts e e.strictMono i₀ hi₀ he
      | .insertOne gap_w => hins gap_w)
/-- Counterexample (`README.md` (`## Formalization Notes`, Item 3)) to the `insertOne` proof step
of Lemma 4.4 (`minimalprolific.tex:148`, `arXiv:1904.05533v4`) for all-ones `u = v = [1, 1]`
(`borderOnes []`). -/
theorem lemma_partuse_insertOne_counterexample :
    let u := borderOnes []
    IsMinimalProlific u u ∧
      ∀ gap : Fin (u.length + 1), ∃ e : Fin u.length ↪o Fin (u.length + 1),
        (∀ k : Fin u.length, u.part k ≤ (u.applyInsertion (.insertOne gap)).part
          ((e k).cast (length_applyInsertion_insertOne u gap).symm)) ∧
        gap ∈ Set.range e ∧ gap.succAbove ⟨0, by decide⟩ ∉ Set.range e := by
  dsimp only; let u := borderOnes []
  have hmin : IsMinimalProlific u u := mem_minProlific_iff.mp
    ((unique_minimalProlific_self_iff_of_endpoints (first_borderOnes []) (last_borderOnes [])).mpr
      (fun i j _ hi _ ↦ by exfalso; fin_cases i <;> fin_cases j <;> revert hi <;> decide) ▸
      Finset.mem_singleton_self u)
  refine ⟨hmin, fun gap ↦ ?_⟩; have hu : u.length = 2 := length_borderOnes []
  let f : Fin u.length → Fin (u.length + 1) := fun k ↦
    ⟨if k.1 = 0 then (if gap.1 = 0 then 0 else 1) else 2, by split_ifs <;> omega⟩
  refine ⟨OrderEmbedding.ofStrictMono f fun a b hab ↦ Fin.mk_lt_mk.mpr (by
      have := lt_of_lt_of_eq a.isLt hu; have := lt_of_lt_of_eq b.isLt hu; have : a.1 < b.1 := hab
      change (if a.1 = 0 then (if gap.1 = 0 then 0 else 1) else 2) <
        if b.1 = 0 then (if gap.1 = 0 then 0 else 1) else 2; split_ifs <;> omega),
    fun k ↦ by have h1 : u.part k = 1 := by fin_cases k <;> rfl
               rw [h1]; exact ((u.applyInsertion (.insertOne gap)).part _).pos, ?_, ?_⟩
  · have hgap : gap.1 < 3 := lt_of_lt_of_eq gap.isLt (by rw [hu])
    by_cases hg2 : gap.1 = 2; · exact ⟨⟨1, hu ▸ by decide⟩, Fin.ext (by simp [f, hg2])⟩
    · exact ⟨⟨0, hu ▸ by decide⟩, Fin.ext (by
        change (if (0 : ℕ) = 0 then (if gap.1 = 0 then 0 else 1) else 2) = gap.1
        split_ifs <;> omega)⟩
  · rintro ⟨k, hk⟩; have hv := congrArg Fin.val hk
    have := lt_of_lt_of_eq k.isLt hu; have hgap : gap.1 < 3 := lt_of_lt_of_eq gap.isLt (by rw [hu])
    change (f k).1 = (gap.succAbove ⟨0, by decide⟩).1 at hv
    rw [val_succAbove_ite] at hv; dsimp only [f] at hv; split_ifs at hv <;> omega
/-- **Lemma 4.4** (, `minimalprolific.tex:142-155`, unconditional
`OneInsertion` form; `README.md` (`## Formalization Notes`, Item 3)): if `v = borderOnes γ` is
minimally `u`-prolific for `u = borderOnes β`, every part `i : Fin v.length` has an insertion
`ins : OneInsertion v` (`ins ≠ .incPart i`) whose new occurrences all use `insMapIdx v ins i`. -/
theorem exists_oneInsertion_new_occ_uses_part (β γ : List ℕ+)
    (hv : IsMinimalProlific (borderOnes β) (borderOnes γ)) (i : Fin (borderOnes γ).length) :
    ∃ ins : OneInsertion (borderOnes γ),
      ins ≠ .incPart i ∧
      occ (borderOnes β) (borderOnes γ) <
        occ (borderOnes β) ((borderOnes γ).applyInsertion ins) ∧
      ∀ Y ∈ supp (borderOnes β) ((borderOnes γ).applyInsertion ins),
        prevOccAt (borderOnes β) (borderOnes γ) ins Y <
          occAt (borderOnes β) ((borderOnes γ).applyInsertion ins) Y →
        insMapIdx (borderOnes γ) ins i ∈ Y := by
  let u := borderOnes β; let v := borderOnes γ
  have hv2 : 2 ≤ v.length := by simp [v, length_borderOnes]
  let w := deletePart v hv2 i
  have hw_len : w.length = v.length - 1 := length_deletePart v hv2 i
  have hnot_pro : ¬ IsProlific u w :=
    (isMinimalProlific_iff_forall_lt.mp hv).2 w (lt_of_le_of_ne
      (List.eraseIdx_sublist v.blocks i.1).dominatedSubword fun heq ↦ by
        have hlen : w.length = v.length := congrArg PosComposition.length heq
        rw [length_deletePart] at hlen; omega)
  obtain ⟨ins_w, hins_w⟩ := not_forall.mp (mt isProlific_iff_forall_oneInsertion.mpr hnot_pro)
  cases ins_w with
  | insertOne gap_w =>
    have hg_lt : gap_w.1 < v.length := by
      have := lt_of_lt_of_eq gap_w.isLt (by rw [hw_len]); omega
    let gap_v : Fin (v.length + 1) :=
      ⟨if gap_w.1 ≤ i.1 then gap_w.1 else gap_w.1 + 1, by split_ifs <;> omega⟩
    refine ⟨.insertOne gap_v, by simp,
      isProlific_iff_forall_oneInsertion.mp hv.1 (.insertOne gap_v), fun Y hY hlt ↦ ?_⟩
    by_contra hnot
    obtain ⟨e, he_map, he_part⟩ := mem_supp_iff_orderEmbedding.mp hY
    let c := Fin.castOrderIso (length_applyInsertion_insertOne v gap_v)
    let e' : Fin u.length ↪o Fin (v.length + 1) := e.trans c.toOrderEmbedding
    have hgap_mem : gap_v ∈ Set.range e' := by
      obtain ⟨k, _, hk⟩ := Finset.mem_map.mp (he_map ▸ prevOccAt_insertOne_lt_imp_mem hlt)
      exact ⟨k, Fin.ext (by simpa [e', c] using congrArg Fin.val hk)⟩
    have hp_not : gap_v.succAbove i ∉ Set.range e' := by
      rintro ⟨k, hk⟩
      have heq_k : e k = insMapIdx v (.insertOne gap_v) i :=
        Fin.ext (by simpa [e', c, insMapIdx] using congrArg Fin.val hk)
      exact hnot (heq_k ▸ he_map ▸ Finset.mem_map_of_mem _ (Finset.mem_univ k))
    exact hins_w (deletePart_insertOne_occ_lt_of_witness (hv := hv2) rfl e'
      (fun k ↦ by simpa [e', c] using he_part k) hgap_mem hp_not)
  | incPart r_w =>
    have hv_len : v.length = w.length + 1 := by rw [hw_len]; have := hv2; omega
    let i' : Fin (w.length + 1) := i.cast hv_len
    let r_v : Fin v.length := (i'.succAbove r_w).cast hv_len.symm
    have hr_ne : r_v ≠ i := fun h ↦
      Fin.succAbove_ne i' r_w (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
    refine ⟨.incPart r_v, fun h ↦ hr_ne (PosComposition.OneInsertion.incPart.inj h),
      isProlific_iff_forall_oneInsertion.mp hv.1 (.incPart r_v), fun Y hY hlt ↦ ?_⟩
    by_contra hnot
    obtain ⟨e, he_map, he_part⟩ := mem_supp_iff_orderEmbedding.mp hY
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_map.mp (he_map ▸ prevOccAt_incPart_lt_imp_mem hlt)
    have hlen_inc := length_applyInsertion_incPart v r_v
    let e_w1 : Fin u.length → Fin (w.length + 1) :=
      fun k ↦ (e k).cast (hlen_inc.trans hv_len)
    have hne_i' : ∀ k, e_w1 k ≠ i' := fun k hk ↦ hnot (he_map ▸ Finset.mem_map.mpr
      ⟨k, Finset.mem_univ _, Fin.ext (by simpa [e_w1, insMapIdx, i'] using congrArg Fin.val hk)⟩)
    let e' : Fin u.length → Fin w.length := fun k ↦ (Fin.exists_succAbove_eq (hne_i' k)).choose
    have he' : ∀ k, i'.succAbove (e' k) = e_w1 k :=
      fun k ↦ (Fin.exists_succAbove_eq (hne_i' k)).choose_spec
    let e'_emb : Fin u.length ↪o Fin w.length := OrderEmbedding.ofStrictMono e' fun a b hab ↦
      Fin.succAbove_lt_succAbove_iff.mp (by rw [he' a, he' b]; exact e.strictMono hab)
    have he'i₀ : e'_emb i₀ = r_w := Fin.succAbove_right_injective (p := i') (Fin.ext (by
      have h1 := congrArg Fin.val (he' i₀)
      have h2 := congrArg Fin.val hi₀
      exact h1.trans h2))
    refine hins_w ((PosComposition.occ_lt_applyInsertion_incPart_iff u w r_w).mpr
      ⟨e'_emb, i₀, he'i₀, ?_, ?_⟩)
    · have hp := he_part i₀
      have hi₀' : e i₀ = r_v.cast hlen_inc.symm :=
        Fin.ext (by have hv := congrArg Fin.val hi₀; exact hv)
      rw [hi₀', part_applyInsertion_incPart_eq, ite_eq_left rfl] at hp
      have hw_r : w.part r_w = v.part r_v := part_deletePart_succAbove v hv2 i r_w
      change (u.part i₀ : ℕ) ≤ (w.part r_w : ℕ) + 1
      rw [hw_r]; exact hp
    · intro k hk
      let j : Fin v.length := (e k).cast hlen_inc
      have hj_ne : j ≠ r_v := fun h ↦ hk (e.injective (Fin.ext (by
        have h1 := congrArg Fin.val h
        have h2 := congrArg Fin.val hi₀
        exact h1.trans h2.symm)))
      have hp := he_part k
      have hek : e k = j.cast hlen_inc.symm := Fin.ext rfl
      rw [hek, part_applyInsertion_incPart_eq, ite_eq_right hj_ne] at hp
      have hw_k : w.part (e'_emb k) = v.part j :=
        (part_deletePart_succAbove v hv2 i (e'_emb k)).trans
          (congrArg v.part (Fin.ext (by have hv := congrArg Fin.val (he' k); exact hv)))
      exact hw_k ▸ hp
end PartUse
end Papers.arxiv_1904_05533
