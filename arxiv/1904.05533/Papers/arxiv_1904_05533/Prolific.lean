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

public import Papers.arxiv_1904_05533.BasicDefinitions
public import PaperLib.Combinatorics.Enumerative.CompositionOrder.Prolific

/-!
# Sections 1, 3 (Part 1), and 5: Prolificity, Covering, and Characterisations

Formalization under standard Lean axioms of Section 1 (`introduction.tex`), the structural theorems
of Section 3 (`prolific.tex:1-125`), and the Section 5 covering reformulation (`future.tex:3-9`) of
Michael Albert and Murray Tannock, *Prolific Compositions* (`arXiv:1904.05533v4`,
`DMTCS 21(2):10, 2019`).

## Main declarations

- **Section 1 — Linear orders & classical permutations**: `card_orderEmbedding_fin`,
  `choose_lt_choose_succ`, `IsPermProlific`, `isPermProlific_perm1`,
  `not_isPermProlific_of_size_gt_one`, `exists_isPermProlific_iff_eq_perm1`.
- **Section 3 — Prolificity, reversal, and boundary conditions**: `IsProlific`, `pro`,
  `isProlific_mono`, `isUpperSet_pro`, `mem_pro_rev_iff`, `first_eq_one_of_isProlific`,
  `last_eq_one_of_isProlific`, `borderOnes`, `doubleInterior`, `isProlific_doubleInterior`,
  `pro_nonempty_iff` (Theorem 3.1, ).
- **Section 3 — Containment and covering**: `one_le_occ_of_isProlific` (Lemma 3.2,
  ), `compLe_of_isProlific`, `length_le_of_isProlific`,
  `isCovered_of_isProlific` (Theorem 3.3, ),
  `isProlific_iff_covered_and_factor_of_endpoints`,
  `isProlific_iff_endpoints_covered_and_factor`, and
  `corollary_coveringprolific_counterexample`.
- **Section 5 — Covering reformulation**: `isProlific_iff_forall_le_isCovered`,
  `isProlific_iff_isCovered_and_forall_lt_isCovered`.

## Source correspondence

- `introduction.tex:30-56`: `card_orderEmbedding_fin`, `choose_lt_choose_succ`, `IsPermProlific`,
  `exists_isPermProlific_iff_eq_perm1`.
-  (`prolific.tex:14-29`): `first_eq_one_of_isProlific`,
  `last_eq_one_of_isProlific`, `isProlific_doubleInterior`, `pro_nonempty_iff`.
-  (`prolific.tex:31-46`): `one_le_occ_of_isProlific`, `compLe_of_isProlific`,
  `length_le_of_isProlific`.
-  (`prolific.tex:49-106`): `isCovered_of_isProlific`.
- Corollary to Theorem 3.3 (`prolific.tex:108-124`):
  `isProlific_iff_covered_and_factor_of_endpoints`, `isProlific_iff_endpoints_covered_and_factor`,
  `corollary_coveringprolific_counterexample`.
- `future.tex:3-9`: `isProlific_iff_forall_le_isCovered`.

## Formalization notes

See `Papers/arxiv_1904_05533/README.md` (`## Formalization Notes`, Item 1): the Corollary to
Theorem 3.3 (`prolific.tex:108-124`, `arXiv:1904.05533v4`) omits the standing boundary condition
`u.first = 1 ∧ u.last = 1`; `u = v = mkComp [2, 1, 2]` provides a non-degenerate counterexample
(`corollary_coveringprolific_counterexample`), and both the `u.first = 1 ∧ u.last = 1` version and
the unconditional characterisation are proved.
-/

public section

namespace Papers.arxiv_1904_05533

open Combinatorics
open scoped Finset

/-! ### 1. Section 1: Finite Linear Orders and Classical Permutations -/

section Introduction

/-- The number of order-preserving embeddings of a `k`-element linear order `Fin k` into an
`n`-element linear order `Fin n` is `n.choose k`. -/
theorem card_orderEmbedding_fin (k n : ℕ) :
    Fintype.card (Fin k ↪o Fin n) = n.choose k := by
  let S := (Finset.univ : Finset (Fin n)).powersetCard k
  have heq : (Fin k ↪o Fin n) ≃ S :=
    { toFun e := ⟨Finset.univ.map e.toEmbedding,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩⟩
      invFun s := s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2
      left_inv e := DFunLike.ext' (Finset.orderEmbOfFin_unique (by simp)
        (fun i ↦ Finset.mem_map_of_mem _ (Finset.mem_univ i)) e.strictMono).symm
      right_inv s := Subtype.ext (Finset.map_orderEmbOfFin_univ s.1
        (Finset.mem_powersetCard.mp s.2).2) }
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- For `0 < k ≤ n`, extending an `n`-element linear order by one element strictly increases the
number of `k`-element suborders (`n.choose k < (n + 1).choose k`). -/
theorem choose_lt_choose_succ {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    n.choose k < (n + 1).choose k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.choose_succ_succ]
  exact Nat.lt_add_of_pos_left (Nat.choose_pos (Nat.le_of_succ_le hkn))

/-- A classical permutation `τ : PatternPerm` is prolific for a pattern `π : PatternPerm` when
every proper extension `τ' > τ` contains strictly more pattern embeddings of `π` than `τ`. -/
def IsPermProlific (π τ : PatternPerm) : Prop :=
  ∀ τ' : PatternPerm, τ < τ' →
    PatternPerm.embeddingCount π τ < PatternPerm.embeddingCount π τ'

lemma isPermProlific_def (π τ : PatternPerm) :
    IsPermProlific π τ ↔
      ∀ τ' : PatternPerm, τ < τ' →
        PatternPerm.embeddingCount π τ < PatternPerm.embeddingCount π τ' := Iff.rfl

/-- Every permutation embeds `perm1` exactly `τ.size` times. -/
theorem embeddingCount_perm1 (τ : PatternPerm) :
    PatternPerm.embeddingCount PatternPerm.perm1 τ = τ.size := by
  rw [PatternPerm.embeddingCount_eq_card]
  have h0 : ∀ i : Fin PatternPerm.perm1.size, i = ⟨0, by decide⟩ := fun i ↦ by
    have hi : i.1 < 1 := i.isLt
    exact Fin.ext (by change i.1 = 0; omega)
  have heq : PatternEmbedding PatternPerm.perm1 τ ≃ Fin τ.size :=
    { toFun f := f ⟨0, by decide⟩
      invFun x :=
        { toOrderEmbedding := OrderEmbedding.ofStrictMono (fun _ ↦ x) fun i j hij ↦ by
            rw [h0 i, h0 j] at hij; exact absurd hij (lt_irrefl _)
          orderIso_values i j := by
            rw [h0 i, h0 j]
            exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩ }
      left_inv f := PatternEmbedding.ext fun i ↦ by rw [h0 i]; rfl
      right_inv _ := rfl }
  rw [Fintype.card_congr heq, Fintype.card_fin]

/-- Every permutation is prolific for the singleton permutation `PatternPerm.perm1`. -/
theorem isPermProlific_perm1 (τ : PatternPerm) :
    IsPermProlific PatternPerm.perm1 τ := by
  intro τ' hlt
  rw [embeddingCount_perm1, embeddingCount_perm1]
  exact (PatternPerm.lt_iff_le_and_size_lt.mp hlt).2

private lemma embeddingCount_appendTop_eq_of_not_fix_last {π : PatternPerm}
    (hnot : π.perm ⟨π.size - 1, Nat.sub_lt π.size_pos Nat.zero_lt_one⟩ ≠
      ⟨π.size - 1, Nat.sub_lt π.size_pos Nat.zero_lt_one⟩)
    (τ : PatternPerm) :
    PatternPerm.embeddingCount π τ.appendTop = PatternPerm.embeddingCount π τ := by
  rw [PatternPerm.embeddingCount_eq_card, PatternPerm.embeddingCount_eq_card]
  let lastπ : Fin π.size := ⟨π.size - 1, Nat.sub_lt π.size_pos Nat.zero_lt_one⟩
  have hlt_tau : ∀ (f : PatternEmbedding π τ.appendTop) (i : Fin π.size),
      (f i).val < τ.size := by
    intro f i
    have hne_last : f lastπ ≠ Fin.last τ.size := by
      intro hlast
      have hlt : π.perm lastπ < lastπ :=
        lt_of_le_of_ne (by change (π.perm lastπ).val ≤ π.size - 1; have := π.size_pos; omega) hnot
      obtain ⟨j, hj⟩ := π.perm.surjective lastπ
      have hf_lt : τ.appendTop.perm (f lastπ) < τ.appendTop.perm (f j) :=
        (f.perm_apply_lt_iff lastπ j).mpr (hj.symm ▸ hlt)
      rw [hlast, PatternPerm.perm_appendTop_last] at hf_lt
      exact not_le_of_gt hf_lt (Fin.le_last _)
    have hle_last : f i ≤ f lastπ :=
      f.toOrderEmbedding.monotone (show i.val ≤ π.size - 1 by have := i.isLt; omega)
    have hlt_last : f lastπ < Fin.last τ.size := lt_of_le_of_ne (Fin.le_last _) hne_last
    exact Fin.lt_def.mp (lt_of_le_of_lt hle_last hlt_last)
  let heq : PatternEmbedding π τ ≃ PatternEmbedding π τ.appendTop :=
    { toFun g :=
        { toOrderEmbedding := g.toOrderEmbedding.trans Fin.castSuccOrderEmb
          orderIso_values i j := by
            change τ.appendTop.perm (Fin.castSucc (g i)) <
              τ.appendTop.perm (Fin.castSucc (g j)) ↔ π.perm i < π.perm j
            rw [PatternPerm.perm_appendTop_castSucc, PatternPerm.perm_appendTop_castSucc]
            exact Fin.castSucc_lt_castSucc_iff.trans (g.perm_apply_lt_iff i j) }
      invFun f :=
        { toOrderEmbedding := OrderEmbedding.ofStrictMono
            (fun i ↦ ⟨(f i).val, hlt_tau f i⟩) (fun _ _ hij ↦ f.strictMono hij)
          orderIso_values i j := by
            let gi : Fin τ.size := ⟨(f i).val, hlt_tau f i⟩
            let gj : Fin τ.size := ⟨(f j).val, hlt_tau f j⟩
            have hfi : Fin.castSucc gi = f i := Fin.ext rfl
            have hfj : Fin.castSucc gj = f j := Fin.ext rfl
            have h1 : τ.perm gi < τ.perm gj ↔
                τ.appendTop.perm (f i) < τ.appendTop.perm (f j) := by
              rw [← hfi, ← hfj, PatternPerm.perm_appendTop_castSucc,
                PatternPerm.perm_appendTop_castSucc]
              exact Fin.castSucc_lt_castSucc_iff.symm
            exact h1.trans (f.perm_apply_lt_iff i j) }
      left_inv g := PatternEmbedding.ext fun _ ↦ rfl
      right_inv f := PatternEmbedding.ext fun _ ↦ Fin.ext rfl }
  exact (Fintype.card_congr heq).symm

/-- No non-singleton permutation has any prolific text (`introduction.tex:51-56`). -/
theorem not_isPermProlific_of_size_gt_one {π : PatternPerm} (hsz : 1 < π.size)
    (τ : PatternPerm) : ¬ IsPermProlific π τ := by
  intro hpro
  let lastπ : Fin π.size := ⟨π.size - 1, by omega⟩
  by_cases hfix : π.perm lastπ = lastπ
  · have hc_not : π.complement.perm ⟨π.complement.size - 1, by simp; omega⟩ ≠
        ⟨π.complement.size - 1, by simp; omega⟩ := by
      intro hc_eq
      have hval : (π.complement.perm lastπ).val = π.size - 1 :=
        congrArg Fin.val hc_eq
      rw [PatternPerm.perm_complement_apply, Fin.val_rev, hfix] at hval
      change π.size - (π.size - 1 + 1) = π.size - 1 at hval
      omega
    let τ' := τ.complement.appendTop.complement
    have hlt : τ < τ' := by
      have h1 : τ.complement < τ.complement.appendTop :=
        PatternPerm.lt_iff_le_and_size_lt.mpr
          ⟨PatternPerm.le_appendTop _, by simp⟩
      simpa [τ', PatternPerm.complement_complement] using
        PatternPerm.complementOrderIso.strictMono h1
    have heq_cnt : PatternPerm.embeddingCount π τ' = PatternPerm.embeddingCount π τ := by
      calc
        PatternPerm.embeddingCount π τ'
          = PatternPerm.embeddingCount π.complement τ'.complement :=
              (PatternPerm.embeddingCount_complement π τ').symm
        _ = PatternPerm.embeddingCount π.complement τ.complement.appendTop := by
              simp [τ', PatternPerm.complement_complement]
        _ = PatternPerm.embeddingCount π.complement τ.complement :=
              embeddingCount_appendTop_eq_of_not_fix_last hc_not τ.complement
        _ = PatternPerm.embeddingCount π τ :=
              PatternPerm.embeddingCount_complement π τ
    exact lt_irrefl _ (heq_cnt ▸ hpro τ' hlt)
  · have hlt : τ < τ.appendTop :=
      PatternPerm.lt_iff_le_and_size_lt.mpr ⟨PatternPerm.le_appendTop τ, by simp⟩
    have heq_cnt := embeddingCount_appendTop_eq_of_not_fix_last hfix τ
    exact lt_irrefl _ (heq_cnt ▸ hpro τ.appendTop hlt)

/-- Among all classical permutations, only the singleton permutation `PatternPerm.perm1` admits any
prolific text (`introduction.tex:51-56`). -/
theorem exists_isPermProlific_iff_eq_perm1 (π : PatternPerm) :
    (∃ τ : PatternPerm, IsPermProlific π τ) ↔ π = PatternPerm.perm1 := by
  constructor
  · rintro ⟨τ, hτ⟩
    by_cases h1 : π.size = 1
    · exact PatternPerm.eq_perm1_of_size_eq_one h1
    · have hgt : 1 < π.size := by have := π.size_pos; omega
      exact absurd hτ (not_isPermProlific_of_size_gt_one hgt τ)
  · rintro rfl
    exact ⟨PatternPerm.perm1, isPermProlific_perm1 PatternPerm.perm1⟩

end Introduction

/-! ### 2. Section 3 (Part 1): Prolificity, Endpoints, Containment, and Covering -/

section ProlificBasics

/-- A composition `v` is prolific for `u` (`u`-prolific) when every proper extension `v' > v`
contains strictly more occurrences of `u` than `v`. -/
abbrev IsProlific := PosComposition.IsProlific

/-- The set `Pro(u)` of all `u`-prolific compositions. -/
@[expose] def pro (u : Comp) : Set Comp := { v : Comp | IsProlific u v }

@[simp, grind =] theorem mem_pro_iff {u v : Comp} : v ∈ pro u ↔ IsProlific u v := Iff.rfl

/-- To check `u`-prolificity of `v`, it suffices to test extensions of size `v.size + 1`
(`prolific.tex:6-8`). -/
theorem isProlific_iff_forall_size_eq_add_one {u v : Comp} :
    IsProlific u v ↔ ∀ v' : Comp, v'.size = v.size + 1 → compLt v v' → occ u v < occ u v' :=
  PosComposition.isProlific_iff_forall_size_eq_add_one

/-- Equivalently, `v` is `u`-prolific iff every one-element insertion into `v` increases `occ u`. -/
theorem isProlific_iff_forall_oneInsertion {u v : Comp} :
    IsProlific u v ↔ ∀ ins : OneInsertion v, occ u v < occ u (applyInsertion v ins) :=
  PosComposition.isProlific_iff_forall_oneInsertion

/-- Observation (`introduction.tex:43-49`): `Pro(u)` is upwards closed in the containment order. -/
theorem isProlific_mono {u v w : Comp} (hv : IsProlific u v) (hvw : compLe v w) :
    IsProlific u w :=
  hv.mono hvw

/-- `pro u` is an upper set with respect to composition containment. -/
theorem isUpperSet_pro (u : Comp) : IsUpperSet (pro u) :=
  fun _ _ hvw hv ↦ isProlific_mono hv hvw

/-- Remark (`prolific.tex:10-12`): `v ∈ Pro(u)` if and only if `rev v ∈ Pro(rev u)`. -/
@[grind =] theorem isProlific_rev_iff {u v : Comp} :
    IsProlific (rev u) (rev v) ↔ IsProlific u v :=
  PosComposition.isProlific_reverse_iff

@[grind =] theorem mem_pro_rev_iff {u v : Comp} :
    rev v ∈ pro (rev u) ↔ v ∈ pro u :=
  PosComposition.isProlific_reverse_iff

private lemma list_getElem_eq_of_idx_eq {α : Type*} (l : List α) {i j : ℕ}
    (hij : i = j) (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst hij; rfl

private lemma part_insertOne_self (v : Comp) (gap : Fin (v.length + 1)) :
    (v.applyInsertion (.insertOne gap)).part
      (gap.cast (PosComposition.length_applyInsertion_insertOne v gap).symm) = 1 :=
  List.getElem_insertIdx_self _

private lemma part_insertOne_succAbove (v : Comp) (gap : Fin (v.length + 1)) (j : Fin v.length) :
    (v.applyInsertion (.insertOne gap)).part
      ((gap.succAbove j).cast (PosComposition.length_applyInsertion_insertOne v gap).symm) =
      v.part j := by
  have hlen_ins : (v.blocks.insertIdx gap.1 1).length = v.length + 1 :=
    List.length_insertIdx_of_le_length (Nat.lt_succ_iff.mp gap.isLt) 1
  rcases lt_or_ge j.1 gap.1 with hj | hj
  · have hval : (gap.succAbove j).1 = j.1 := by rw [Fin.succAbove_of_castSucc_lt gap j hj]; rfl
    exact (list_getElem_eq_of_idx_eq _ hval _ (hlen_ins ▸ Nat.lt_succ_of_lt j.isLt)).trans
      ((List.getElem_insertIdx_of_lt hj _).trans (list_getElem_eq_of_idx_eq _ rfl _ _))
  · have hval : (gap.succAbove j).1 = j.1 + 1 := by rw [Fin.succAbove_of_le_castSucc gap j hj]; rfl
    exact (list_getElem_eq_of_idx_eq _ hval _ (hlen_ins ▸ Nat.succ_lt_succ j.isLt)).trans
      ((List.getElem_insertIdx_of_gt (Nat.lt_succ_of_le hj) _).trans
        (list_getElem_eq_of_idx_eq _ rfl _ _))

/-- If `v` is `u`-prolific, then the first part of `u` must have size `1` (`prolific.tex:20`). -/
theorem first_eq_one_of_isProlific {u v : Comp} (hv : IsProlific u v) : u.first = 1 := by
  let gap0 : Fin (v.length + 1) := ⟨0, Nat.zero_lt_succ _⟩
  obtain ⟨e, i₀, hi₀, hpart⟩ :=
    (PosComposition.occ_lt_applyInsertion_insertOne_iff u v gap0).mp
      (isProlific_iff_forall_oneInsertion.mp hv (.insertOne gap0))
  have hi₀_zero : i₀ = ⟨0, u.length_pos⟩ := by
    by_contra hne
    have hpos : 0 < i₀.1 := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
    have hlt : e ⟨0, u.length_pos⟩ < e i₀ := e.strictMono hpos
    rw [hi₀] at hlt
    exact Nat.not_lt_zero _ hlt
  have hle : u.part i₀ ≤ 1 := by
    have h := hpart i₀
    rw [hi₀, part_insertOne_self] at h
    exact h
  rw [hi₀_zero, ← PosComposition.first_eq_part_zero] at hle
  exact le_antisymm hle u.first.pos

/-- If `v` is `u`-prolific, then the last part of `u` must have size `1` (`prolific.tex:21`). -/
theorem last_eq_one_of_isProlific {u v : Comp} (hv : IsProlific u v) : u.last = 1 := by
  have hrev : IsProlific (rev u) (rev v) := isProlific_rev_iff.mpr hv
  simpa using first_eq_one_of_isProlific hrev

/-- The composition `1 α 1` obtained by bordering an interior list `α` of parts with ones. -/
@[expose] def borderOnes (α : List ℕ+) : Comp :=
  ⟨1 :: (α ++ [1]), List.cons_ne_nil 1 _⟩

/-- The composition `1 α α 1` used in the converse of Theorem 3.1 (`prolific.tex:24`). -/
@[expose] def doubleInterior (α : List ℕ+) : Comp :=
  ⟨1 :: ((α ++ α) ++ [1]), List.cons_ne_nil 1 _⟩

@[simp, grind =] theorem blocks_borderOnes (α : List ℕ+) :
    (borderOnes α).blocks = 1 :: (α ++ [1]) := rfl

@[simp, grind =] theorem blocks_doubleInterior (α : List ℕ+) :
    (doubleInterior α).blocks = 1 :: ((α ++ α) ++ [1]) := rfl

@[simp, grind =] theorem length_borderOnes (α : List ℕ+) :
    (borderOnes α).length = α.length + 2 := by
  simp [PosComposition.length_def, borderOnes, Nat.add_comm, Nat.add_left_comm]

@[simp, grind =] theorem length_doubleInterior (α : List ℕ+) :
    (doubleInterior α).length = 2 * α.length + 2 := by
  simp [PosComposition.length_def, doubleInterior]; omega

@[simp, grind =] theorem first_borderOnes (α : List ℕ+) : (borderOnes α).first = 1 := by
  simp [PosComposition.first_def, borderOnes]

@[simp, grind =] theorem last_borderOnes (α : List ℕ+) : (borderOnes α).last = 1 := by
  simp [PosComposition.last_def, borderOnes]

private lemma part_borderOnes_eq (α : List ℕ+) (i : Fin (borderOnes α).length) :
    (borderOnes α).part i =
      if i.1 = 0 then 1
      else if h : i.1 - 1 < α.length then α[i.1 - 1]
      else 1 := by
  have hi_lt : i.1 < α.length + 2 := by simpa using i.isLt
  have hb_len : (1 :: (α ++ [1])).length = α.length + 2 := by simp
  change (1 :: (α ++ [1]))[i.1]'(hb_len ▸ hi_lt) = _
  rcases eq_or_ne i.1 0 with h0 | hne0
  · simp [h0]
  · obtain ⟨t, ht_eq⟩ := Nat.exists_eq_succ_of_ne_zero hne0
    have htsub : t.succ - 1 = t := rfl
    simp only [ht_eq, Nat.succ_ne_zero, ↓reduceIte, htsub, List.getElem_cons_succ]
    by_cases ht : t < α.length
    · rw [dite_eq_left ht, List.getElem_append_left ht]
    · have ht_len : t = α.length := by omega
      subst ht_len
      rw [dite_eq_right ht, List.getElem_append_right (le_refl _)]
      simp

private lemma part_doubleInterior_eq (α : List ℕ+) (k : Fin (doubleInterior α).length) :
    (doubleInterior α).part k =
      if k.1 = 0 then 1
      else if h1 : k.1 - 1 < α.length then α[k.1 - 1]
      else if h2 : k.1 - 1 - α.length < α.length then α[k.1 - 1 - α.length]
      else 1 := by
  have hk_lt : k.1 < 2 * α.length + 2 := by simpa using k.isLt
  have hb_len : (1 :: ((α ++ α) ++ [1])).length = 2 * α.length + 2 := by simp; omega
  change (1 :: ((α ++ α) ++ [1]))[k.1]'(hb_len ▸ hk_lt) = _
  rcases eq_or_ne k.1 0 with h0 | hne0
  · simp [h0]
  · obtain ⟨t, ht_eq⟩ := Nat.exists_eq_succ_of_ne_zero hne0
    have htsub : t.succ - 1 = t := rfl
    simp only [ht_eq, Nat.succ_ne_zero, ↓reduceIte, htsub, List.getElem_cons_succ]
    have hlen_aa : (α ++ α).length = 2 * α.length := by simp; omega
    by_cases ht1 : t < α.length
    · have ht_aa : t < (α ++ α).length := by omega
      rw [dite_eq_left ht1, List.getElem_append_left ht_aa, List.getElem_append_left ht1]
    · rw [dite_eq_right ht1]
      by_cases ht2 : t - α.length < α.length
      · have ht_aa : t < (α ++ α).length := by omega
        have hge : α.length ≤ t := Nat.le_of_not_lt ht1
        rw [dite_eq_left ht2, List.getElem_append_left ht_aa, List.getElem_append_right hge]
      · have ht_eq2 : t = 2 * α.length := by omega
        subst ht_eq2
        rw [dite_eq_right ht2, List.getElem_append_right (by omega)]
        simp [hlen_aa]

/-- Explicit construction in Theorem 3.1 (`prolific.tex:24-28`): for every `α`, the composition
`1 α α 1` is prolific for `1 α 1`. -/
theorem isProlific_doubleInterior (α : List ℕ+) :
    IsProlific (borderOnes α) (doubleInterior α) := by
  set u := borderOnes α
  set v := doubleInterior α
  have hu_len : u.length = α.length + 2 := length_borderOnes α
  have hv_len : v.length = 2 * α.length + 2 := length_doubleInterior α
  rw [isProlific_iff_forall_oneInsertion]
  intro ins
  cases ins with
  | incPart r =>
    rw [PosComposition.occ_lt_applyInsertion_incPart_iff]
    have hr_lt : r.1 < 2 * α.length + 2 := hv_len ▸ r.isLt
    by_cases hle : r.1 ≤ α.length
    · let f : Fin u.length → Fin v.length := fun i ↦
        if i.1 = 0 then r
        else if i.1 ≤ α.length then ⟨α.length + i.1, by rw [hv_len]; omega⟩
        else ⟨2 * α.length + 1, by rw [hv_len]; omega⟩
      have hf_mono : StrictMono f := fun i j hij ↦ by
        have hi : i.1 < α.length + 2 := hu_len ▸ i.isLt
        have hj : j.1 < α.length + 2 := hu_len ▸ j.isLt
        have hij' : i.1 < j.1 := hij
        dsimp only [f]
        split_ifs with h1 h2 h3 h4 h5 <;> simp only [Fin.lt_def] <;> omega
      let i0 : Fin u.length := ⟨0, u.length_pos⟩
      refine ⟨OrderEmbedding.ofStrictMono f hf_mono, i0, by simp [f, i0], ?_, ?_⟩
      · have hu0 : u.part i0 = 1 := by rw [part_borderOnes_eq]; simp [i0]
        rw [hu0]; exact Nat.succ_pos _
      · intro i hi_ne
        have hi_lt : i.1 < α.length + 2 := hu_len ▸ i.isLt
        have hi_ne0 : i.1 ≠ 0 := fun h ↦ hi_ne (Fin.ext h)
        change u.part i ≤ v.part (f i)
        rw [part_borderOnes_eq α i, part_doubleInterior_eq α (f i)]
        by_cases him : i.1 ≤ α.length
        · have ht : i.1 - 1 < α.length := by omega
          have hfi : (f i).1 = α.length + i.1 := by dsimp only [f]; simp [hi_ne0, him]
          have hf0 : (f i).1 ≠ 0 := by omega
          have hf1 : ¬ (f i).1 - 1 < α.length := by omega
          have hf2 : (f i).1 - 1 - α.length < α.length := by omega
          have hidx : (f i).1 - 1 - α.length = i.1 - 1 := by omega
          simp only [hi_ne0, ht, hf0, hf1, hf2, ↓reduceIte, ↓reduceDIte]
          exact le_of_eq (list_getElem_eq_of_idx_eq α hidx.symm _ _)
        · have hnt : ¬ i.1 - 1 < α.length := by omega
          have hfi : (f i).1 = 2 * α.length + 1 := by dsimp only [f]; simp [hi_ne0, him]
          have hf0 : (f i).1 ≠ 0 := by omega
          have hf1 : ¬ (f i).1 - 1 < α.length := by omega
          have hf2 : ¬ (f i).1 - 1 - α.length < α.length := by omega
          simp [hi_ne0, hnt, hf0, hf1, hf2]
    · let f : Fin u.length → Fin v.length := fun i ↦
        if hi : i.1 ≤ α.length then ⟨i.1, by rw [hv_len]; omega⟩ else r
      have hf_mono : StrictMono f := fun i j hij ↦ by
        have hi : i.1 < α.length + 2 := hu_len ▸ i.isLt
        have hj : j.1 < α.length + 2 := hu_len ▸ j.isLt
        have hij' : i.1 < j.1 := hij
        dsimp only [f]
        split_ifs with h1 h2 <;> simp only [Fin.lt_def] <;> omega
      let i_last : Fin u.length := ⟨α.length + 1, by rw [hu_len]; omega⟩
      have hflast : f i_last = r := by dsimp only [f, i_last]; simp
      refine ⟨OrderEmbedding.ofStrictMono f hf_mono, i_last, hflast, ?_, ?_⟩
      · have hulast : u.part i_last = 1 := by rw [part_borderOnes_eq]; simp [i_last]
        rw [hulast]; exact Nat.succ_pos _
      · intro i hi_ne
        have hi_lt : i.1 < α.length + 2 := hu_len ▸ i.isLt
        have him : i.1 ≤ α.length := by
          by_contra hgt
          exact hi_ne (Fin.ext (by simp [i_last]; omega))
        have hfi_val : (f i).1 = i.1 := by dsimp only [f]; rw [dite_eq_left him]
        change u.part i ≤ v.part (f i)
        rw [part_borderOnes_eq α i, part_doubleInterior_eq α (f i)]
        by_cases hi0 : i.1 = 0
        · simp [hi0, hfi_val]
        · have ht : i.1 - 1 < α.length := by omega
          have hf0 : (f i).1 ≠ 0 := by omega
          have hf1 : (f i).1 - 1 < α.length := by omega
          simp only [hi0, ht, hf0, hf1, ↓reduceIte, ↓reduceDIte]
          exact le_of_eq (list_getElem_eq_of_idx_eq α (by omega) _ _)
  | insertOne gap =>
    rw [PosComposition.occ_lt_applyInsertion_insertOne_iff]
    have hgap_lt : gap.1 < 2 * α.length + 3 := by have := gap.isLt; omega
    by_cases hle : gap.1 ≤ α.length + 1
    · let f : Fin u.length → Fin (v.length + 1) := fun i ↦
        if i.1 = 0 then gap
        else if i.1 ≤ α.length then gap.succAbove ⟨α.length + i.1, by rw [hv_len]; omega⟩
        else gap.succAbove ⟨2 * α.length + 1, by rw [hv_len]; omega⟩
      have hsucc_gt : ∀ k : Fin v.length, α.length + 1 ≤ k.1 → gap < gap.succAbove k :=
        fun k hk ↦ by
          have hge : gap.1 ≤ k.1 := le_trans hle hk
          have hval : (gap.succAbove k).1 = k.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc gap k hge]; rfl
          rw [Fin.lt_def, hval]; omega
      have hf_mono : StrictMono f := fun i j hij ↦ by
        have hi : i.1 < α.length + 2 := hu_len ▸ i.isLt
        have hj : j.1 < α.length + 2 := hu_len ▸ j.isLt
        have hij' : i.1 < j.1 := hij
        dsimp only [f]
        split_ifs with h1 h2 h3 h4 h5
        · omega
        · exact hsucc_gt _ (by dsimp; omega)
        · exact hsucc_gt _ (by dsimp; omega)
        · omega
        · exact Fin.strictMono_succAbove gap (Fin.mk_lt_mk.mpr (by omega))
        · exact Fin.strictMono_succAbove gap (Fin.mk_lt_mk.mpr (by omega))
        · omega
        · omega
        · omega
      let i0 : Fin u.length := ⟨0, u.length_pos⟩
      refine ⟨OrderEmbedding.ofStrictMono f hf_mono, i0, by simp [f, i0], fun i ↦ ?_⟩
      change u.part i ≤ (v.applyInsertion (.insertOne gap)).part
        ((f i).cast (PosComposition.length_applyInsertion_insertOne v gap).symm)
      have hi_lt : i.1 < α.length + 2 := hu_len ▸ i.isLt
      by_cases hi0 : i.1 = 0
      · have hfi : f i = gap := by dsimp only [f]; simp [hi0]
        rw [hfi, part_insertOne_self, part_borderOnes_eq α i]
        simp [hi0]
      · by_cases him : i.1 ≤ α.length
        · let kv : Fin v.length := ⟨α.length + i.1, by rw [hv_len]; omega⟩
          have hfi : f i = gap.succAbove kv := by dsimp only [f]; simp [hi0, him, kv]
          rw [hfi, part_insertOne_succAbove, part_borderOnes_eq α i, part_doubleInterior_eq α kv]
          have ht : i.1 - 1 < α.length := by omega
          have hkv0 : kv.1 ≠ 0 := by simp [kv]; omega
          have hkv1 : ¬ kv.1 - 1 < α.length := by simp [kv]; omega
          have hkv2 : kv.1 - 1 - α.length < α.length := by simp [kv]; omega
          simp only [hi0, ht, hkv0, hkv1, hkv2, ↓reduceIte, ↓reduceDIte]
          exact le_of_eq (list_getElem_eq_of_idx_eq α (by simp [kv]; omega) _ _)
        · let kv : Fin v.length := ⟨2 * α.length + 1, by rw [hv_len]; omega⟩
          have hfi : f i = gap.succAbove kv := by dsimp only [f]; simp [hi0, him, kv]
          rw [hfi, part_insertOne_succAbove, part_borderOnes_eq α i, part_doubleInterior_eq α kv]
          have hnt : ¬ i.1 - 1 < α.length := by omega
          have hkv0 : kv.1 ≠ 0 := by simp [kv]
          have hkv1 : ¬ kv.1 - 1 < α.length := by simp [kv]; omega
          have hkv2 : ¬ kv.1 - 1 - α.length < α.length := by simp [kv]; omega
          simp [hi0, hnt, hkv0, hkv1, hkv2]
    · let f : Fin u.length → Fin (v.length + 1) := fun i ↦
        if hi : i.1 ≤ α.length then gap.succAbove ⟨i.1, by rw [hv_len]; omega⟩ else gap
      have hsucc_lt : ∀ k : Fin v.length, k.1 ≤ α.length → gap.succAbove k < gap := fun k hk ↦ by
        have hlt : k.1 < gap.1 := by omega
        have hval : (gap.succAbove k).1 = k.1 := by
          rw [Fin.succAbove_of_castSucc_lt gap k hlt]; rfl
        rw [Fin.lt_def, hval]; exact hlt
      have hf_mono : StrictMono f := fun i j hij ↦ by
        have hi : i.1 < α.length + 2 := hu_len ▸ i.isLt
        have hj : j.1 < α.length + 2 := hu_len ▸ j.isLt
        have hij' : i.1 < j.1 := hij
        dsimp only [f]
        split_ifs with h1 h2
        · exact Fin.strictMono_succAbove gap (Fin.mk_lt_mk.mpr hij')
        · exact hsucc_lt _ h1
        · omega
        · omega
      let i_last : Fin u.length := ⟨α.length + 1, by rw [hu_len]; omega⟩
      have hflast : f i_last = gap := by dsimp only [f, i_last]; simp
      refine ⟨OrderEmbedding.ofStrictMono f hf_mono, i_last, hflast, fun i ↦ ?_⟩
      change u.part i ≤ (v.applyInsertion (.insertOne gap)).part
        ((f i).cast (PosComposition.length_applyInsertion_insertOne v gap).symm)
      have hi_lt : i.1 < α.length + 2 := hu_len ▸ i.isLt
      by_cases him : i.1 ≤ α.length
      · let kv : Fin v.length := ⟨i.1, by rw [hv_len]; omega⟩
        have hfi : f i = gap.succAbove kv := by dsimp only [f]; rw [dite_eq_left him]
        rw [hfi, part_insertOne_succAbove, part_borderOnes_eq α i, part_doubleInterior_eq α kv]
        by_cases hi0 : i.1 = 0
        · simp [hi0, kv]
        · have ht : i.1 - 1 < α.length := by omega
          have hkv0 : kv.1 ≠ 0 := hi0
          have hkv1 : kv.1 - 1 < α.length := ht
          simp only [hi0, ht, hkv0, hkv1, ↓reduceIte, ↓reduceDIte]
          exact le_rfl
      · have hfi : f i = gap := by dsimp only [f]; rw [dite_eq_right him]
        have hi0 : i.1 ≠ 0 := by omega
        have hnt : ¬ i.1 - 1 < α.length := by omega
        rw [hfi, part_insertOne_self, part_borderOnes_eq α i]
        simp [hi0, hnt]

/-- **Theorem 3.1** (, `prolific.tex:14-29`): `Pro(u)` is nonempty if and
only if the first and last parts of `u` have size `1`. -/
theorem pro_nonempty_iff (u : Comp) :
    (pro u).Nonempty ↔ u.first = 1 ∧ u.last = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨first_eq_one_of_isProlific hv, last_eq_one_of_isProlific hv⟩
  · rintro ⟨hu₁, huₖ⟩
    by_cases hlen1 : u.length = 1
    · have hu_eq : u = PosComposition.one := by
        rcases h : u.blocks with _ | ⟨a, _ | ⟨b, tl⟩⟩
        · exact absurd h u.nonempty
        · have ha : a = 1 := by simpa [PosComposition.first_def, h] using hu₁
          subst ha; exact PosComposition.ext h
        · have hlen := u.length_def; rw [h] at hlen; simp at hlen; omega
      rw [hu_eq]
      exact ⟨PosComposition.one, PosComposition.isProlific_one PosComposition.one⟩
    · rcases h : u.blocks with _ | ⟨a, tl⟩
      · exact absurd h u.nonempty
      · have htl_ne : tl ≠ [] := by
          intro hnil
          rw [hnil] at h
          exact hlen1 (by rw [PosComposition.length_def, h]; rfl)
        have ha : a = 1 := by simpa [PosComposition.first_def, h] using hu₁
        have hlast_tl : tl.getLast htl_ne = 1 := by
          have : (a :: tl).getLast (List.cons_ne_nil a tl) = 1 := by
            simpa [PosComposition.last_def, h] using huₖ
          rwa [List.getLast_cons htl_ne] at this
        let α := tl.dropLast
        have htl_eq : tl = α ++ [1] := by
          dsimp only [α]
          conv_lhs => rw [← List.dropLast_append_getLast htl_ne, hlast_tl]
        have hu_eq : u = borderOnes α :=
          PosComposition.ext (by rw [h, ha, htl_eq, blocks_borderOnes])
        rw [hu_eq]
        exact ⟨doubleInterior α, isProlific_doubleInterior α⟩

/-- **Lemma 3.2** (, `prolific.tex:31-41`): every `u`-prolific composition `v`
contains at least one occurrence of `u`. -/
theorem one_le_occ_of_isProlific {u v : Comp} (hv : IsProlific u v) : 1 ≤ occ u v := by
  have huₖ : u.last = 1 := last_eq_one_of_isProlific hv
  let r_last : Fin v.length := ⟨v.length - 1, Nat.sub_lt v.length_pos Nat.zero_lt_one⟩
  obtain ⟨e, i₀, hi₀, _, hi_le⟩ :=
    (PosComposition.occ_lt_applyInsertion_incPart_iff u v r_last).mp
      (isProlific_iff_forall_oneInsertion.mp hv (.incPart r_last))
  have hi₀_last : i₀ = ⟨u.length - 1, Nat.sub_lt u.length_pos Nat.zero_lt_one⟩ := by
    by_contra hne
    have hlt_idx : i₀ < ⟨u.length - 1, Nat.sub_lt u.length_pos Nat.zero_lt_one⟩ :=
      lt_of_le_of_ne (Fin.mk_le_mk.mpr (by have := i₀.isLt; omega)) hne
    have hlt_e : e i₀ < e ⟨u.length - 1, Nat.sub_lt u.length_pos Nat.zero_lt_one⟩ :=
      e.strictMono hlt_idx
    rw [hi₀] at hlt_e
    have := (e ⟨u.length - 1, Nat.sub_lt u.length_pos Nat.zero_lt_one⟩).isLt
    simp only [r_last, Fin.lt_def] at hlt_e
    omega
  have hle : compLe u v := by
    rw [compLe_iff_exists_orderEmbedding]
    refine ⟨e, fun i ↦ ?_⟩
    by_cases hi : i = i₀
    · rw [hi, hi₀, hi₀_last, ← PosComposition.last_eq_part, huₖ]
      exact (v.part r_last).pos
    · exact hi_le i hi
  exact Nat.succ_le_of_lt (occ_pos_iff_le.mpr hle)

/-- Every `u`-prolific composition `v` contains `u` (`compLe u v`). -/
theorem compLe_of_isProlific {u v : Comp} (hv : IsProlific u v) : compLe u v :=
  occ_pos_iff_le.mp (lt_of_lt_of_le Nat.zero_lt_one (one_le_occ_of_isProlific hv))

/-- Remark (`prolific.tex:43-46`): a `u`-prolific composition has at least as many parts as `u`. -/
theorem length_le_of_isProlific {u v : Comp} (hv : IsProlific u v) : u.length ≤ v.length :=
  PosComposition.length_le_of_le (compLe_of_isProlific hv)

/-! ### 3. Theorem 3.3 and Corollary: Prolific Compositions are Covered -/

private lemma insertOne_part_after (v : Comp) (x_idx : Fin v.length) :
    let gap : Fin (v.length + 1) := ⟨x_idx.1 + 1, Nat.succ_lt_succ x_idx.isLt⟩
    ∀ k : Fin (v.length + 1),
      (v.applyInsertion (.insertOne gap)).part
        (k.cast (PosComposition.length_applyInsertion_insertOne v gap).symm) =
        if hk : k.1 ≤ x_idx.1 then v.part ⟨k.1, lt_of_le_of_lt hk x_idx.isLt⟩
        else if k.1 = x_idx.1 + 1 then 1
        else v.part ⟨k.1 - 1, by have := k.isLt; omega⟩ := by
  intro gap k
  let lhs : Fin (v.length + 1) → ℕ+ := fun z ↦
    (v.applyInsertion (.insertOne gap)).part
      (z.cast (PosComposition.length_applyInsertion_insertOne v gap).symm)
  change lhs k = _
  by_cases h1 : k.1 ≤ x_idx.1
  · let j : Fin v.length := ⟨k.1, lt_of_le_of_lt h1 x_idx.isLt⟩
    have hlt : j.1 < gap.1 := Nat.lt_succ_of_le h1
    have hk_eq : k = gap.succAbove j := Fin.ext (by
      rw [Fin.succAbove_of_castSucc_lt gap j hlt]; rfl)
    rw [dite_eq_left h1]
    exact (congrArg lhs hk_eq).trans (part_insertOne_succAbove v gap j)
  · rw [dite_eq_right h1]
    by_cases h2 : k.1 = x_idx.1 + 1
    · have hk_eq : k = gap := Fin.ext h2
      rw [ite_eq_left h2]
      exact (congrArg lhs hk_eq).trans (part_insertOne_self v gap)
    · let j : Fin v.length := ⟨k.1 - 1, by have := k.isLt; omega⟩
      have hge : gap.1 ≤ j.1 := by simp [gap, j]; omega
      have hk_eq : k = gap.succAbove j := Fin.ext (by
        rw [Fin.succAbove_of_le_castSucc gap j hge]
        change k.1 = k.1 - 1 + 1; omega)
      rw [ite_eq_right h2]
      exact (congrArg lhs hk_eq).trans (part_insertOne_succAbove v gap j)

/-- **Theorem 3.3** (, `prolific.tex:49-106`): every `u`-prolific
composition `v` is covered by `u`. -/
theorem isCovered_of_isProlific {u v : Comp} (hv : IsProlific u v) : IsCovered u v := by
  intro x_idx
  let gap : Fin (v.length + 1) := ⟨x_idx.1 + 1, Nat.succ_lt_succ x_idx.isLt⟩
  obtain ⟨e', i₀, hi₀, hpart'⟩ :=
    (PosComposition.occ_lt_applyInsertion_insertOne_iff u v gap).mp
      (isProlific_iff_forall_oneInsertion.mp hv (.insertOne gap))
  have hpart_eval := insertOne_part_after v x_idx
  have hui₀ : u.part i₀ = 1 := by
    have h := hpart' i₀
    rw [hi₀, part_insertOne_self] at h
    exact le_antisymm h (u.part i₀).pos
  let x_cast : Fin (v.length + 1) := ⟨x_idx.1, Nat.lt_succ_of_lt x_idx.isLt⟩
  by_cases hx_mem : x_cast ∈ Set.range e'
  · rcases hx_mem with ⟨i₁, hi₁⟩
    have hi₁_lt_i₀ : i₁ < i₀ :=
      e'.lt_iff_lt.mp (by rw [hi₁, hi₀, Fin.lt_def]; exact Nat.lt_succ_self _)
    have hsucc_idx : i₁.1 + 1 = i₀.1 := by
      have hle : i₁.1 + 1 ≤ i₀.1 := hi₁_lt_i₀
      by_contra hne
      have hmid : i₁.1 + 1 < i₀.1 := lt_of_le_of_ne hle hne
      let mid : Fin u.length := ⟨i₁.1 + 1, lt_trans hmid i₀.isLt⟩
      have h1 : x_cast < e' mid := hi₁ ▸ e'.strictMono (Nat.lt_succ_self i₁.1)
      have h2 : e' mid < gap := hi₀ ▸ e'.strictMono hmid
      simp only [x_cast, gap, Fin.lt_def] at h1 h2
      omega
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp
      (greedyMatch_isSome_iff_le.mpr (compLe_of_isProlific hv))
    have hg_mono := greedyMatch_strictMono hg
    have hg_part := greedyMatch_part_le hg
    rcases lt_trichotomy (g i₁) x_idx with hglt | hgeq | hggt
    · let f : Fin u.length → Fin v.length := fun j ↦
        if j < i₀ then g j
        else if j = i₀ then x_idx
        else ⟨(e' j).1 - 1, by have := (e' j).isLt; omega⟩
      have hf_mono : StrictMono f := fun a b hab ↦ by
        dsimp only [f]
        by_cases ha1 : a < i₀
        · rw [ite_eq_left ha1]
          by_cases hb1 : b < i₀
          · rw [ite_eq_left hb1]; exact hg_mono hab
          · rw [ite_eq_right hb1]
            have ha_le : a ≤ i₁ := Fin.mk_le_mk.mpr (by have : a.1 < i₀.1 := ha1; omega)
            have hgx : (g a).1 < x_idx.1 := lt_of_le_of_lt (hg_mono.monotone ha_le) hglt
            by_cases hb2 : b = i₀
            · rw [ite_eq_left hb2]; exact hgx
            · rw [ite_eq_right hb2]
              have hb_gt : gap < e' b :=
                hi₀ ▸ e'.strictMono (lt_of_le_of_ne (not_lt.mp hb1) (Ne.symm hb2))
              simp only [gap, Fin.lt_def] at hb_gt ⊢; omega
        · rw [ite_eq_right ha1]
          have hb1 : ¬ b < i₀ := fun h ↦ ha1 (lt_trans hab h)
          rw [ite_eq_right hb1]
          by_cases ha2 : a = i₀
          · subst ha2
            have hb2 : b ≠ a := hab.ne'
            rw [ite_eq_left rfl, ite_eq_right hb2]
            have hb_gt : gap < e' b := hi₀ ▸ e'.strictMono hab
            simp only [gap, Fin.lt_def] at hb_gt ⊢; omega
          · have hb2 : b ≠ i₀ := fun h ↦ by subst h; exact ha1 hab
            rw [ite_eq_right ha2, ite_eq_right hb2]
            have hab' : e' a < e' b := e'.strictMono hab
            have ha_gt : gap < e' a :=
              hi₀ ▸ e'.strictMono (lt_of_le_of_ne (not_lt.mp ha1) (Ne.symm ha2))
            simp only [gap, Fin.lt_def] at hab' ha_gt ⊢; omega
      let emb := OrderEmbedding.ofStrictMono f hf_mono
      refine ⟨Finset.univ.map emb.toEmbedding, mem_supp_iff_orderEmbedding.mpr ⟨emb, rfl, ?_⟩,
        Finset.mem_map.mpr ⟨i₀, Finset.mem_univ _, by simp [emb, f]⟩⟩
      intro j
      change u.part j ≤ v.part (f j)
      dsimp only [f]
      by_cases hj1 : j < i₀
      · rw [ite_eq_left hj1]; exact hg_part j
      · rw [ite_eq_right hj1]
        by_cases hj2 : j = i₀
        · rw [ite_eq_left hj2, hj2, hui₀]; exact (v.part x_idx).pos
        · rw [ite_eq_right hj2]
          have hj_gt : gap < e' j :=
            hi₀ ▸ e'.strictMono (lt_of_le_of_ne (not_lt.mp hj1) (Ne.symm hj2))
          have hp := hpart' j
          rw [hpart_eval (e' j)] at hp
          simp only [gap, Fin.lt_def] at hj_gt
          rw [dite_eq_right (by omega), ite_eq_right (by omega)] at hp
          exact hp
    · let emb := greedyOrderEmbedding hg
      exact ⟨Finset.univ.map emb.toEmbedding,
        mem_supp_iff_orderEmbedding.mpr ⟨emb, rfl, hg_part⟩,
        Finset.mem_map.mpr ⟨i₁, Finset.mem_univ _, by simp [emb, hgeq]⟩⟩
    · let f : Fin u.length → Fin v.length := fun j ↦
        if hj : j ≤ i₁ then
          ⟨(e' j).1, lt_of_le_of_lt (by
            have hle := e'.monotone hj; rw [hi₁] at hle; exact hle) x_idx.isLt⟩
        else g j
      have hf_mono : StrictMono f := fun a b hab ↦ by
        dsimp only [f]
        by_cases ha1 : a ≤ i₁
        · rw [dite_eq_left ha1]
          by_cases hb1 : b ≤ i₁
          · rw [dite_eq_left hb1]; exact Fin.mk_lt_mk.mpr (e'.strictMono hab)
          · rw [dite_eq_right hb1]
            have ha_le : (e' a).1 ≤ x_idx.1 := by
              have hle := e'.monotone ha1; rw [hi₁] at hle; exact hle
            have hgb : x_idx < g b := lt_trans hggt (hg_mono (not_le.mp hb1))
            simp only [Fin.lt_def] at hgb ⊢; omega
        · have hb1 : ¬ b ≤ i₁ := fun h ↦ ha1 (le_trans hab.le h)
          rw [dite_eq_right ha1, dite_eq_right hb1]
          exact hg_mono hab
      let emb := OrderEmbedding.ofStrictMono f hf_mono
      refine ⟨Finset.univ.map emb.toEmbedding, mem_supp_iff_orderEmbedding.mpr ⟨emb, rfl, ?_⟩,
        Finset.mem_map.mpr ⟨i₁, Finset.mem_univ _, Fin.ext (by simp [emb, f, hi₁, x_cast])⟩⟩
      intro j
      change u.part j ≤ v.part (f j)
      dsimp only [f]
      by_cases hj : j ≤ i₁
      · rw [dite_eq_left hj]
        have hp := hpart' j
        rw [hpart_eval (e' j)] at hp
        have hle_x : (e' j).1 ≤ x_idx.1 := by
          have hle := e'.monotone hj; rw [hi₁] at hle; exact hle
        rwa [dite_eq_left hle_x] at hp
      · rw [dite_eq_right hj]; exact hg_part j
  · have hlt_of_lt_i₀ : ∀ j : Fin u.length, j < i₀ → (e' j).1 < x_idx.1 + 1 := fun j hj ↦ by
      have h : e' j < gap := hi₀ ▸ e'.strictMono hj
      exact h
    let f : Fin u.length → Fin v.length := fun j ↦
      if hj1 : j < i₀ then
        ⟨(e' j).1, by
          have hlt := hlt_of_lt_i₀ j hj1
          have hne : (e' j).1 ≠ x_idx.1 := fun heq ↦ hx_mem ⟨j, Fin.ext heq⟩
          exact lt_trans (by omega : (e' j).1 < x_idx.1) x_idx.isLt⟩
      else if j = i₀ then x_idx
      else ⟨(e' j).1 - 1, by have := (e' j).isLt; have := x_idx.isLt; omega⟩
    have hf_mono : StrictMono f := fun a b hab ↦ by
      dsimp only [f]
      by_cases ha1 : a < i₀
      · rw [dite_eq_left ha1]
        by_cases hb1 : b < i₀
        · rw [dite_eq_left hb1]; exact Fin.mk_lt_mk.mpr (e'.strictMono hab)
        · rw [dite_eq_right hb1]
          have hlt := hlt_of_lt_i₀ a ha1
          have hne : (e' a).1 ≠ x_idx.1 := fun heq ↦ hx_mem ⟨a, Fin.ext heq⟩
          by_cases hb2 : b = i₀
          · rw [ite_eq_left hb2]; simp only [Fin.lt_def]; omega
          · rw [ite_eq_right hb2]
            have hb_gt : gap < e' b :=
              hi₀ ▸ e'.strictMono (lt_of_le_of_ne (not_lt.mp hb1) (Ne.symm hb2))
            simp only [gap, Fin.lt_def] at hb_gt ⊢; omega
      · rw [dite_eq_right ha1]
        have hb1 : ¬ b < i₀ := fun h ↦ ha1 (lt_trans hab h)
        rw [dite_eq_right hb1]
        by_cases ha2 : a = i₀
        · subst ha2
          have hb2 : b ≠ a := hab.ne'
          rw [ite_eq_left rfl, ite_eq_right hb2]
          have hb_gt : gap < e' b := hi₀ ▸ e'.strictMono hab
          simp only [gap, Fin.lt_def] at hb_gt ⊢; omega
        · have hb2 : b ≠ i₀ := fun h ↦ by subst h; exact ha1 hab
          rw [ite_eq_right ha2, ite_eq_right hb2]
          have hab' : e' a < e' b := e'.strictMono hab
          have ha_gt : gap < e' a :=
            hi₀ ▸ e'.strictMono (lt_of_le_of_ne (not_lt.mp ha1) (Ne.symm ha2))
          simp only [gap, Fin.lt_def] at hab' ha_gt ⊢; omega
    let emb := OrderEmbedding.ofStrictMono f hf_mono
    refine ⟨Finset.univ.map emb.toEmbedding, mem_supp_iff_orderEmbedding.mpr ⟨emb, rfl, ?_⟩,
      Finset.mem_map.mpr ⟨i₀, Finset.mem_univ _, by simp [emb, f]⟩⟩
    intro j
    change u.part j ≤ v.part (f j)
    dsimp only [f]
    by_cases hj1 : j < i₀
    · rw [dite_eq_left hj1]
      have hp := hpart' j
      rw [hpart_eval (e' j)] at hp
      have hle_x : (e' j).1 ≤ x_idx.1 := Nat.lt_succ_iff.mp (hlt_of_lt_i₀ j hj1)
      rwa [dite_eq_left hle_x] at hp
    · rw [dite_eq_right hj1]
      by_cases hj2 : j = i₀
      · rw [ite_eq_left hj2, hj2, hui₀]; exact (v.part x_idx).pos
      · rw [ite_eq_right hj2]
        have hj_gt : gap < e' j :=
          hi₀ ▸ e'.strictMono (lt_of_le_of_ne (not_lt.mp hj1) (Ne.symm hj2))
        have hp := hpart' j
        rw [hpart_eval (e' j)] at hp
        simp only [gap, Fin.lt_def] at hj_gt
        rw [dite_eq_right (by omega), ite_eq_right (by omega)] at hp
        exact hp

/-- Inserting `1` at `gap` increases `occ u` iff some support in `supp u (v.insertOne gap)`
contains the newly inserted part at `gap`. -/
theorem exists_mem_supp_insertOne_iff_occ_lt (u v : Comp) (gap : Fin (v.length + 1)) :
    (∃ X ∈ supp u (v.applyInsertion (.insertOne gap)),
      gap.cast (PosComposition.length_applyInsertion_insertOne v gap).symm ∈ X) ↔
      occ u v < occ u (v.applyInsertion (.insertOne gap)) := by
  rw [PosComposition.occ_lt_applyInsertion_insertOne_iff]
  let c : Fin (v.length + 1) ≃o Fin (v.applyInsertion (.insertOne gap)).length :=
    Fin.castOrderIso (PosComposition.length_applyInsertion_insertOne v gap).symm
  constructor
  · rintro ⟨X, hX, hmem⟩
    obtain ⟨e, rfl, he⟩ := mem_supp_iff_orderEmbedding.mp hX
    rcases Finset.mem_map.mp hmem with ⟨i₀, _, hi₀⟩
    refine ⟨e.trans c.symm.toOrderEmbedding, i₀, ?_, fun i ↦ ?_⟩
    · apply c.injective; simpa [c] using hi₀
    · simpa [c] using he i
  · rintro ⟨e, i₀, hi₀, he⟩
    let e' := e.trans c.toOrderEmbedding
    exact ⟨Finset.univ.map e'.toEmbedding,
      mem_supp_iff_orderEmbedding.mpr ⟨e', rfl, fun i ↦ he i⟩,
      Finset.mem_map.mpr ⟨i₀, Finset.mem_univ _, by simp [e', c, hi₀]⟩⟩

/-- Factorisation condition in the Corollary to Theorem 3.3 (`prolific.tex:113-114`): for every
factorisation `v = α x y β` with `x, y > 1`, inserting `1` between `x` and `y` yields an
occurrence of `u` in `α x 1 y β` using the inserted `1`. -/
def HasAdjacentGtOneFactorOcc (u v : Comp) : Prop :=
  ∀ (α β : List ℕ+) (x y : ℕ+),
    v.blocks = α ++ x :: y :: β → 1 < x → 1 < y →
      ∃ X ∈ supp u ⟨α ++ x :: 1 :: y :: β,
          List.append_ne_nil_of_right_ne_nil α (List.cons_ne_nil x _)⟩,
        (⟨α.length + 1, by simp⟩ : Fin (α ++ x :: 1 :: y :: β).length) ∈ X

private lemma insertIdx_length_append {T : Type*} :
    ∀ (l₁ l₂ : List T) (a : T), (l₁ ++ l₂).insertIdx l₁.length a = l₁ ++ a :: l₂
  | [], _, _ => rfl
  | h :: tl, l₂, a => by
    simp only [List.cons_append, List.length_cons, List.insertIdx_succ_cons]
    exact congrArg (h :: ·) (insertIdx_length_append tl l₂ a)

private lemma insertIdx_factor_eq {v : Comp} {α β : List ℕ+} {x y : ℕ+}
    (hv : v.blocks = α ++ x :: y :: β) :
    v.applyInsertion (.insertOne ⟨α.length + 1, by
      rw [PosComposition.length_def, hv]; simp⟩) =
      ⟨α ++ x :: 1 :: y :: β,
        List.append_ne_nil_of_right_ne_nil α (List.cons_ne_nil x _)⟩ := by
  apply PosComposition.ext
  change v.blocks.insertIdx (α.length + 1) 1 = α ++ x :: 1 :: y :: β
  have hv' : v.blocks = (α ++ [x]) ++ (y :: β) := by simp [hv]
  have hlen : (α ++ [x]).length = α.length + 1 := by simp
  rw [hv', ← hlen, insertIdx_length_append]
  simp

private lemma occ_lt_incPart_of_isCovered {u v : Comp} (hcov : IsCovered u v)
    (r : Fin v.length) :
    occ u v < occ u (v.applyInsertion (.incPart r)) := by
  obtain ⟨X, hX, hrX⟩ := hcov r
  obtain ⟨e, rfl, he⟩ := mem_supp_iff_orderEmbedding.mp hX
  rcases Finset.mem_map.mp hrX with ⟨i₀, _, hi₀⟩
  have hi₀' : e i₀ = r := hi₀
  rw [PosComposition.occ_lt_applyInsertion_incPart_iff]
  refine ⟨e, i₀, hi₀', ?_, fun i _ ↦ he i⟩
  have h1 : (u.part i₀ : ℕ) ≤ v.part (e i₀) := he i₀
  rw [hi₀'] at h1
  exact le_trans h1 (Nat.le_succ _)

private lemma occ_lt_insertOne_of_adj_one {u v : Comp} (hcov : IsCovered u v)
    (gap : Fin (v.length + 1)) (j : Fin v.length) (hj1 : v.part j = 1)
    (hadj : gap.1 = j.1 ∨ gap.1 = j.1 + 1) :
    occ u v < occ u (v.applyInsertion (.insertOne gap)) := by
  obtain ⟨X, hX, hjX⟩ := hcov j
  obtain ⟨e, rfl, he⟩ := mem_supp_iff_orderEmbedding.mp hX
  rcases Finset.mem_map.mp hjX with ⟨i₀, _, hi₀⟩
  have hi₀' : e i₀ = j := hi₀
  have hui₀ : u.part i₀ = 1 := by
    have h1 := he i₀
    rw [hi₀', hj1] at h1
    exact le_antisymm h1 (u.part i₀).pos
  rw [PosComposition.occ_lt_applyInsertion_insertOne_iff]
  let f : Fin u.length → Fin (v.length + 1) := fun i ↦
    if i = i₀ then gap else gap.succAbove (e i)
  have hf_lt : ∀ i : Fin u.length, i < i₀ → gap.succAbove (e i) < gap := fun i hi ↦ by
    have hei : (e i).1 < j.1 := hi₀' ▸ e.strictMono hi
    have hlt : (e i).1 < gap.1 := by rcases hadj with h | h <;> omega
    have hval : (gap.succAbove (e i)).1 = (e i).1 := by
      rw [Fin.succAbove_of_castSucc_lt gap (e i) hlt]; rfl
    rw [Fin.lt_def, hval]; exact hlt
  have hf_gt : ∀ i : Fin u.length, i₀ < i → gap < gap.succAbove (e i) := fun i hi ↦ by
    have hei : j.1 < (e i).1 := hi₀' ▸ e.strictMono hi
    have hge : gap.1 ≤ (e i).1 := by rcases hadj with h | h <;> omega
    have hval : (gap.succAbove (e i)).1 = (e i).1 + 1 := by
      rw [Fin.succAbove_of_le_castSucc gap (e i) hge]; rfl
    rw [Fin.lt_def, hval]; omega
  have hf_mono : StrictMono f := fun a b hab ↦ by
    dsimp only [f]
    by_cases ha : a = i₀
    · subst ha
      have hb : b ≠ a := hab.ne'
      rw [ite_eq_left rfl, ite_eq_right hb]
      exact hf_gt b hab
    · rw [ite_eq_right ha]
      by_cases hb : b = i₀
      · subst hb; rw [ite_eq_left rfl]; exact hf_lt a hab
      · rw [ite_eq_right hb]; exact Fin.strictMono_succAbove gap (e.strictMono hab)
  refine ⟨OrderEmbedding.ofStrictMono f hf_mono, i₀, by simp [f], fun i ↦ ?_⟩
  change u.part i ≤ (v.applyInsertion (.insertOne gap)).part
    ((f i).cast (PosComposition.length_applyInsertion_insertOne v gap).symm)
  dsimp only [f]
  split_ifs with hi
  · subst hi; rw [hui₀, part_insertOne_self]
  · rw [part_insertOne_succAbove]; exact he i

private lemma mem_supp_congr_comp {u w₁ w₂ : Comp} (hw : w₁ = w₂)
    {X : Finset (Fin w₁.length)} (hX : X ∈ supp u w₁) :
    X.map (Fin.castOrderIso (congrArg PosComposition.length hw)).toEmbedding ∈ supp u w₂ := by
  subst hw; simpa using hX

/-- **Corollary to Theorem 3.3** (`prolific.tex:108-124`, under the standing boundary assumption
`u.first = 1 ∧ u.last = 1`): `v` is `u`-prolific if and only if `v` is covered by `u` and every
factorisation `v = α x y β` with `x, y > 1` admits an occurrence of `u` in `α x 1 y β` using the
inserted `1`. -/
theorem isProlific_iff_covered_and_factor_of_endpoints {u : Comp}
    (hu₁ : u.first = 1) (huₖ : u.last = 1) (v : Comp) :
    IsProlific u v ↔ IsCovered u v ∧ HasAdjacentGtOneFactorOcc u v := by
  constructor
  · intro hv
    refine ⟨isCovered_of_isProlific hv, fun α β x y hv_eq _ _ ↦ ?_⟩
    let gap : Fin (v.length + 1) :=
      ⟨α.length + 1, by rw [PosComposition.length_def, hv_eq]; simp⟩
    have hlt := isProlific_iff_forall_oneInsertion.mp hv (.insertOne gap)
    obtain ⟨X, hX, hmem⟩ := (exists_mem_supp_insertOne_iff_occ_lt u v gap).mpr hlt
    have hins_eq := insertIdx_factor_eq hv_eq
    refine ⟨_, mem_supp_congr_comp hins_eq hX, Finset.mem_map.mpr ⟨_, hmem, Fin.ext rfl⟩⟩
  · rintro ⟨hcov, hfac⟩
    rw [isProlific_iff_forall_oneInsertion]
    intro ins
    cases ins with
    | incPart r => exact occ_lt_incPart_of_isCovered hcov r
    | insertOne gap =>
      obtain ⟨e, he⟩ := compLe_iff_exists_orderEmbedding.mp (le_of_isCovered hcov)
      by_cases hg0 : gap.1 = 0
      · rw [PosComposition.occ_lt_applyInsertion_insertOne_iff]
        let f : Fin u.length → Fin (v.length + 1) := fun i ↦
          if i.1 = 0 then gap else gap.succAbove (e i)
        have hf_mono : StrictMono f := fun a b hab ↦ by
          dsimp only [f]
          by_cases ha : a.1 = 0
          · have hb : b.1 ≠ 0 := by have : a.1 < b.1 := hab; omega
            rw [ite_eq_left ha, ite_eq_right hb]
            have hge : gap.1 ≤ (e b).1 := by omega
            have hval : (gap.succAbove (e b)).1 = (e b).1 + 1 := by
              rw [Fin.succAbove_of_le_castSucc gap (e b) hge]; rfl
            rw [Fin.lt_def, hg0, hval]; omega
          · have hb : b.1 ≠ 0 := by have : a.1 < b.1 := hab; omega
            rw [ite_eq_right ha, ite_eq_right hb]
            exact Fin.strictMono_succAbove gap (e.strictMono hab)
        refine ⟨OrderEmbedding.ofStrictMono f hf_mono, ⟨0, u.length_pos⟩, by simp [f], fun i ↦ ?_⟩
        change u.part i ≤ (v.applyInsertion (.insertOne gap)).part
          ((f i).cast (PosComposition.length_applyInsertion_insertOne v gap).symm)
        dsimp only [f]
        split_ifs with hi
        · have hi_eq : i = ⟨0, u.length_pos⟩ := Fin.ext hi
          rw [hi_eq, ← PosComposition.first_eq_part_zero, hu₁, part_insertOne_self]
        · rw [part_insertOne_succAbove]; exact he i
      · by_cases hgl : gap.1 = v.length
        · rw [PosComposition.occ_lt_applyInsertion_insertOne_iff]
          let i_last : Fin u.length := ⟨u.length - 1, Nat.sub_lt u.length_pos Nat.zero_lt_one⟩
          let f : Fin u.length → Fin (v.length + 1) := fun i ↦
            if i = i_last then gap else gap.succAbove (e i)
          have hf_mono : StrictMono f := fun a b hab ↦ by
            dsimp only [f]
            have ha : a ≠ i_last := by
              intro h; subst h
              have := b.isLt; simp only [i_last, Fin.lt_def] at hab; omega
            rw [ite_eq_right ha]
            by_cases hb : b = i_last
            · rw [ite_eq_left hb]
              have hlt : (e a).1 < gap.1 := by rw [hgl]; exact (e a).isLt
              have hval : (gap.succAbove (e a)).1 = (e a).1 := by
                rw [Fin.succAbove_of_castSucc_lt gap (e a) hlt]; rfl
              rw [Fin.lt_def, hval]; exact hlt
            · rw [ite_eq_right hb]
              exact Fin.strictMono_succAbove gap (e.strictMono hab)
          refine ⟨OrderEmbedding.ofStrictMono f hf_mono, i_last, by simp [f], fun i ↦ ?_⟩
          change u.part i ≤ (v.applyInsertion (.insertOne gap)).part
            ((f i).cast (PosComposition.length_applyInsertion_insertOne v gap).symm)
          dsimp only [f]
          split_ifs with hi
          · subst hi; rw [← PosComposition.last_eq_part, huₖ, part_insertOne_self]
          · rw [part_insertOne_succAbove]; exact he i
        · have hg_pos : 0 < gap.1 := Nat.pos_of_ne_zero hg0
          have hg_lt : gap.1 < v.length := lt_of_le_of_ne (Nat.lt_succ_iff.mp gap.isLt) hgl
          let jL : Fin v.length := ⟨gap.1 - 1, by omega⟩
          let jR : Fin v.length := ⟨gap.1, hg_lt⟩
          by_cases hL1 : v.part jL = 1
          · exact occ_lt_insertOne_of_adj_one hcov gap jL hL1 (Or.inr (by simp [jL]; omega))
          · by_cases hR1 : v.part jR = 1
            · exact occ_lt_insertOne_of_adj_one hcov gap jR hR1 (Or.inl rfl)
            · have hx_gt : 1 < v.part jL := lt_of_le_of_ne (v.part jL).pos (Ne.symm hL1)
              have hy_gt : 1 < v.part jR := lt_of_le_of_ne (v.part jR).pos (Ne.symm hR1)
              let α := v.blocks.take (gap.1 - 1)
              let β := v.blocks.drop (gap.1 + 1)
              have hlen_b : v.blocks.length = v.length := rfl
              have hv_eq : v.blocks = α ++ v.part jL :: v.part jR :: β := by
                have hlt1 : gap.1 - 1 < v.blocks.length := by omega
                have hlt2 : gap.1 < v.blocks.length := by omega
                have h1 : v.blocks = v.blocks.take (gap.1 - 1) ++ v.blocks.drop (gap.1 - 1) :=
                  (List.take_append_drop _ _).symm
                have h2 : v.blocks.drop (gap.1 - 1) =
                    v.blocks[gap.1 - 1]'hlt1 :: v.blocks.drop gap.1 := by
                  have hd := List.drop_eq_getElem_cons hlt1
                  rwa [show gap.1 - 1 + 1 = gap.1 by omega] at hd
                have h3 : v.blocks.drop gap.1 =
                    v.blocks[gap.1]'hlt2 :: v.blocks.drop (gap.1 + 1) :=
                  List.drop_eq_getElem_cons hlt2
                rw [h1, h2, h3]; rfl
              have hα_len : α.length + 1 = gap.1 := by
                simp only [α, List.length_take_of_le (show gap.1 - 1 ≤ v.blocks.length by omega)]
                omega
              obtain ⟨X, hX, hmem⟩ := hfac α β (v.part jL) (v.part jR) hv_eq hx_gt hy_gt
              have hins_eq : v.applyInsertion (.insertOne gap) =
                  ⟨α ++ v.part jL :: 1 :: v.part jR :: β,
                    List.append_ne_nil_of_right_ne_nil α (List.cons_ne_nil _ _)⟩ := by
                have hgap_eq : gap = ⟨α.length + 1, by
                    rw [PosComposition.length_def, hv_eq]; simp⟩ := Fin.ext hα_len.symm
                rw [hgap_eq]; exact insertIdx_factor_eq hv_eq
              rw [← exists_mem_supp_insertOne_iff_occ_lt]
              refine ⟨_, mem_supp_congr_comp hins_eq.symm hX,
                Finset.mem_map.mpr ⟨_, hmem, Fin.ext hα_len⟩⟩

/-- Unconditional characterisation of `IsProlific` (`prolific.tex:108-124` with explicit boundary
condition `u.first = 1 ∧ u.last = 1`): holds for all `u v : Comp` with 1-to-1 binders. -/
theorem isProlific_iff_endpoints_covered_and_factor (u v : Comp) :
    IsProlific u v ↔
      u.first = 1 ∧ u.last = 1 ∧ IsCovered u v ∧ HasAdjacentGtOneFactorOcc u v := by
  constructor
  · intro hv
    have hu₁ := first_eq_one_of_isProlific hv
    have huₖ := last_eq_one_of_isProlific hv
    exact ⟨hu₁, huₖ, (isProlific_iff_covered_and_factor_of_endpoints hu₁ huₖ v).mp hv⟩
  · rintro ⟨hu₁, huₖ, hcov, hfac⟩
    exact (isProlific_iff_covered_and_factor_of_endpoints hu₁ huₖ v).mpr ⟨hcov, hfac⟩

/-- Non-degenerate counterexample (`README.md` Formalization Notes, Item 1) to the unamended
Corollary to Theorem 3.3 (`prolific.tex:108-124`, `arXiv:1904.05533v4`): `u = v = [2, 1, 2]` is
covered by `u` and has no factorisation `α x y β` with `x, y > 1`, yet `v` is not `u`-prolific.
-/
theorem corollary_coveringprolific_counterexample :
    let u := mkComp [2, 1, 2]
    IsCovered u u ∧ HasAdjacentGtOneFactorOcc u u ∧ ¬ IsProlific u u := by
  dsimp only
  let u := mkComp [2, 1, 2]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    let idEmb : Fin u.length ↪o Fin u.length := OrderEmbedding.ofStrictMono id strictMono_id
    exact ⟨Finset.univ.map idEmb.toEmbedding,
      mem_supp_iff_orderEmbedding.mpr ⟨idEmb, rfl, fun _ ↦ le_rfl⟩,
      Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  · intro α β x y heq hx hy
    have hlen : (α ++ x :: y :: β).length = 3 := by
      have := (congrArg List.length heq).symm; simpa [u] using this
    rcases α with _ | ⟨a₁, _ | ⟨a₂, tl⟩⟩
    · simp only [List.nil_append] at heq
      injection heq with _ htl
      injection htl with hy_eq _
      rw [← hy_eq] at hy
      exact absurd hy (by decide)
    · simp only [List.cons_append, List.nil_append] at heq
      injection heq with _ htl
      injection htl with hx_eq _
      rw [← hx_eq] at hx
      exact absurd hx (by decide)
    · simp at hlen; omega
  · intro hv
    have h1 := first_eq_one_of_isProlific hv
    exact absurd h1 (by decide)

/-! ### 4. Section 5 (`future.tex:3-9`): Covering Equivalence of Prolificity -/

/-- Section 5 (`future.tex:6-9`): for positive compositions, `v` is `u`-prolific if and only if
every composition `w` containing `v` (`compLe v w`) is covered by `u`. -/
theorem isProlific_iff_forall_le_isCovered (u v : Comp) :
    IsProlific u v ↔ ∀ w : Comp, compLe v w → IsCovered u w := by
  constructor
  · intro hv w hvw
    exact isCovered_of_isProlific (isProlific_mono hv hvw)
  · intro hall
    rw [isProlific_iff_forall_oneInsertion]
    intro ins
    cases ins with
    | incPart r =>
      exact occ_lt_incPart_of_isCovered (hall v le_rfl) r
    | insertOne gap =>
      have hcov_w := hall (v.applyInsertion (.insertOne gap))
        (compLt_applyInsertion v (.insertOne gap)).le
      let g_idx : Fin (v.applyInsertion (.insertOne gap)).length :=
        gap.cast (PosComposition.length_applyInsertion_insertOne v gap).symm
      exact (exists_mem_supp_insertOne_iff_occ_lt u v gap).mp (hcov_w g_idx)

/-- Strict-extension variant of the Section 5 covering equivalence. -/
theorem isProlific_iff_isCovered_and_forall_lt_isCovered (u v : Comp) :
    IsProlific u v ↔ IsCovered u v ∧ ∀ w : Comp, compLt v w → IsCovered u w := by
  rw [isProlific_iff_forall_le_isCovered]
  refine ⟨fun h ↦ ⟨h v le_rfl, fun w hw ↦ h w hw.le⟩, fun ⟨hv, hlt⟩ w hvw ↦ ?_⟩
  rcases eq_or_lt_of_le hvw with rfl | hw
  · exact hv
  · exact hlt w hw

end ProlificBasics

end Papers.arxiv_1904_05533
