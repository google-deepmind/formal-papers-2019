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

public import Papers.arxiv_1904_05533.MinimalProlificAutomaton
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Section 5: Standardisation Finiteness and Graph Prolificity

Formalization under standard Lean axioms of Section 5
(`future.tex:11-22`) of Michael Albert and Murray Tannock,
*Prolific Compositions* (`arXiv:1904.05533v4`, `DMTCS 21(2):10, 2019`).

## Main results

- **Standardisation basis invariance & bounded-length finiteness (`future.tex:13-16`)**:
  `card_minProlific_std`, `finite_std_self_of_length`, `finite_card_minProlific_of_length`.
- **Induced-subgraph prolificity for finite graphs (`future.tex:18-22`)**: `graphOcc`,
  `IsGraphProlific`, `isGraphProlific_of_card_eq_one`, `not_isGraphProlific_of_card_ne_one`,
  `k2DisjointK1`, `IsBoundedDegreeGraphProlific`, and
  `exists_boundedDegreeGraphProlific_k2DisjointK1`.
-/

public section

namespace Papers.arxiv_1904_05533

open Combinatorics
open scoped Finset

universe u u₁ u₂

/-! ### 1. Standardisation Basis Invariance and Bounded-Length Finiteness (`future.tex:13-16`) -/
section StandardisationFiniteness

private lemma stdPart_minIntervalLeft {u : Comp} (z : ℕ+) :
    stdPart u (minIntervalLeft u z) = stdPart u z := by
  apply PNat.eq
  change ((criticalEndpoints u).filter (· ≤ minIntervalLeft u z)).card =
    ((criticalEndpoints u).filter (· ≤ z)).card
  congr 1; ext c; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hc, hcle⟩ ↦ ⟨hc, hcle.trans (minIntervalLeft_le u z)⟩,
    fun ⟨hc, hcle⟩ ↦ ⟨hc, Finset.le_max' _ c (Finset.mem_filter.mpr ⟨hc, hcle⟩)⟩⟩

private lemma sum_map_set_lt {l : List ℕ+} {i : ℕ} (hi : i < l.length) {y : ℕ+}
    (hy : y < l[i]'hi) : ((l.set i y).map PNat.val).sum < (l.map PNat.val).sum := by
  induction l generalizing i with
  | nil => cases hi
  | cons a tl ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      have : (y : ℕ) < (a : ℕ) := hy; omega
    | succ k =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      exact Nat.add_lt_add_left (ih (Nat.lt_of_succ_lt_succ hi) hy) _

private lemma mem_criticalEndpoints_of_isMinimalProlific {u v : Comp}
    (hmin : IsMinimalProlific u v) {x : ℕ+} (hx : x ∈ v.blocks) : x ∈ criticalEndpoints u := by
  by_contra hnot
  rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
  let y := minIntervalLeft u v.blocks[i]
  have hy_lt : y < v.blocks[i] := lt_of_le_of_ne (minIntervalLeft_le u _) fun h ↦
    hnot (h ▸ minIntervalLeft_mem u _)
  let v' : Comp := ⟨v.blocks.set i y, List.ne_nil_of_length_pos (by simp; omega)⟩
  have hstd_eq : std u v' = std u v := by
    apply PosComposition.ext; simp only [blocks_std, v', List.map_set]
    have hget : (v.blocks.map (stdPart u))[i]'(by simpa using hi) = stdPart u v.blocks[i] :=
      List.getElem_map _
    rw [stdPart_minIntervalLeft v.blocks[i], ← hget, List.set_getElem_self]
  have hv'_pro : IsProlific u v' := by
    rw [← isProlific_std_iff u v', hstd_eq, isProlific_std_iff]; exact hmin.1
  have hv'_lt : compLt v' v := by
    rw [compLt_def, PosComposition.lt_iff_le_and_size_lt]; refine ⟨?_, ?_⟩
    · change compLe v' v; rw [compLe_iff_exists_orderEmbedding]
      refine ⟨OrderEmbedding.ofStrictMono
          (fun j ↦ ⟨j.1, by have := j.isLt; simp [v', PosComposition.length_def] at *; omega⟩)
          (fun _ _ h ↦ h), fun j ↦ ?_⟩
      have hj : j.1 < v.blocks.length := by
        have := j.isLt; simp [v', PosComposition.length_def] at *; omega
      change (v.blocks.set i y)[j.1]'(by simpa using hj) ≤ v.blocks[j.1]'hj
      rw [List.getElem_set]; split_ifs with hji
      · rw [show v.blocks[j.1]'hj = v.blocks[i]'hi by simp [hji]]; exact hy_lt.le
      · exact le_rfl
    · exact sum_map_set_lt hi hy_lt
  exact (isMinimalProlific_iff_forall_lt.mp hmin).2 v' hv'_lt hv'_pro

private lemma compLe_iff_std_le_of_mem_ce {u v₁ v₂ : Comp}
    (hv₁ : ∀ x ∈ v₁.blocks, x ∈ criticalEndpoints u) :
    compLe v₁ v₂ ↔ compLe (std u v₁) (std u v₂) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e, he⟩ := compLe_iff_exists_orderEmbedding.mp h
    rw [compLe_iff_exists_orderEmbedding]
    let f : Fin (std u v₁).length ↪o Fin (std u v₂).length :=
      OrderEmbedding.ofStrictMono
        (fun i ↦ (e (i.cast (length_std u v₁))).cast (length_std u v₂).symm)
        (fun _ _ hab ↦ e.strictMono hab)
    refine ⟨f, fun i ↦ ?_⟩
    have hf : (f i).cast (length_std u v₂) = e (i.cast (length_std u v₁)) := by ext; rfl
    rw [part_std, part_std, hf]
    exact stdPart_mono u (he _)
  · obtain ⟨e, he⟩ := compLe_iff_exists_orderEmbedding.mp h
    rw [compLe_iff_exists_orderEmbedding]
    refine ⟨OrderEmbedding.ofStrictMono
        (fun i ↦ (e (i.cast (length_std u v₁).symm)).cast (length_std u v₂))
        (fun _ _ hab ↦ e.strictMono hab), fun i ↦ ?_⟩
    have hi := he (i.cast (length_std u v₁).symm)
    rw [part_std, part_std, Fin.cast_cast, Fin.cast_eq_self] at hi
    change v₁.part i ≤ v₂.part ((e (i.cast (length_std u v₁).symm)).cast (length_std u v₂))
    exact (le_iff_stdPart_le (hv₁ _ (v₁.part_mem_blocks _))).mpr hi

private lemma std_injOn_ce (u : Comp) :
    Set.InjOn (std u) {v : Comp | ∀ x ∈ v.blocks, x ∈ criticalEndpoints u} :=
  fun _ hv₁ _ hv₂ h ↦
    le_antisymm ((compLe_iff_std_le_of_mem_ce hv₁).mpr (h ▸ le_rfl))
      ((compLe_iff_std_le_of_mem_ce hv₂).mpr (h ▸ le_rfl))

private lemma exists_preimage_std_of_subset_ce {u w : Comp} (hu₁ : u.first = 1)
    (hw : ∀ y ∈ w.blocks, y ∈ criticalEndpoints (std u u)) :
    ∃ v : Comp, (∀ x ∈ v.blocks, x ∈ criticalEndpoints u) ∧ std u v = w := by
  classical
  have h1_mem : (1 : ℕ+) ∈ u.blocks := hu₁ ▸ List.head_mem u.nonempty
  have hce_u : criticalEndpoints u = u.blocks.toFinset :=
    Finset.insert_eq_of_mem (List.mem_toFinset.mpr h1_mem)
  have h1_std : (1 : ℕ+) ∈ (std u u).blocks := by
    rw [blocks_std, List.mem_map]; exact ⟨1, h1_mem, stdPart_one u⟩
  have hce_std : criticalEndpoints (std u u) = (criticalEndpoints u).image (stdPart u) := by
    rw [criticalEndpoints_def, Finset.insert_eq_of_mem (List.mem_toFinset.mpr h1_std), blocks_std]
    ext y; simp [hce_u]
  have hpre : ∀ y : ℕ+, ∃ x : ℕ+, y ∈ criticalEndpoints (std u u) →
      x ∈ criticalEndpoints u ∧ stdPart u x = y := fun y ↦ by
    by_cases hy : y ∈ criticalEndpoints (std u u)
    · rw [hce_std, Finset.mem_image] at hy
      rcases hy with ⟨x, hx, hxy⟩; exact ⟨x, fun _ ↦ ⟨hx, hxy⟩⟩
    · exact ⟨1, fun h ↦ absurd h hy⟩
  let f : ℕ+ → ℕ+ := fun y ↦ (hpre y).choose
  let v : Comp := ⟨w.blocks.map f, fun h ↦ w.nonempty (List.map_eq_nil_iff.mp h)⟩
  refine ⟨v, fun x hx ↦ ?_, PosComposition.ext ?_⟩
  · rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact ((hpre y).choose_spec (hw y hy)).1
  · rw [blocks_std]; dsimp only [v]; rw [List.map_map]
    conv_rhs => rw [← List.map_id w.blocks]
    exact List.map_congr_left fun y hy ↦ ((hpre y).choose_spec (hw y hy)).2

/-- Section 5 (`future.tex:15`): standardising `u` preserves the number of minimal `u`-prolific
compositions. -/
theorem card_minProlific_std (u : Comp) :
    (minProlific (std u u)).card = (minProlific u).card := by
  by_cases hu₁ : u.first = 1
  · refine (Finset.card_bij (fun v _ ↦ std u v) (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ h ↦ ?_)
        fun w hw ↦ ?_).symm
    · rw [mem_minProlific_iff] at hv ⊢
      have hv_ce : ∀ x ∈ v.blocks, x ∈ criticalEndpoints u :=
        fun _ hx ↦ mem_criticalEndpoints_of_isMinimalProlific hv hx
      refine isMinimalProlific_iff.mpr ⟨(isProlific_std_iff u v).mpr hv.1, fun w hw hwle ↦ ?_⟩
      obtain ⟨m, hm, hm_le⟩ := exists_mem_minProlific_le hw
      have hm_ce : ∀ y ∈ m.blocks, y ∈ criticalEndpoints (std u u) :=
        fun _ hy ↦ mem_criticalEndpoints_of_isMinimalProlific (mem_minProlific_iff.mp hm) hy
      obtain ⟨v₀, hv₀_ce, hv₀_std⟩ := exists_preimage_std_of_subset_ce hu₁ hm_ce
      have hv₀_pro : IsProlific u v₀ :=
        (isProlific_std_iff u v₀).mp (hv₀_std ▸ (mem_minProlific_iff.mp hm).1)
      have hv₀_le_v : compLe v₀ v :=
        (compLe_iff_std_le_of_mem_ce hv₀_ce).mpr (hv₀_std ▸ hm_le.trans hwle)
      have hv₀_eq_v : v₀ = v := (isMinimalProlific_iff.mp hv).2 v₀ hv₀_pro hv₀_le_v
      exact le_antisymm hwle ((hv₀_eq_v ▸ hv₀_std) ▸ hm_le)
    · exact std_injOn_ce u
        (fun _ hx ↦ mem_criticalEndpoints_of_isMinimalProlific (mem_minProlific_iff.mp hv₁) hx)
        (fun _ hx ↦ mem_criticalEndpoints_of_isMinimalProlific (mem_minProlific_iff.mp hv₂) hx) h
    · rw [mem_minProlific_iff] at hw
      obtain ⟨v, hv_ce, hv_std⟩ := exists_preimage_std_of_subset_ce hu₁
        (fun _ hy ↦ mem_criticalEndpoints_of_isMinimalProlific hw hy)
      refine ⟨v, mem_minProlific_iff.mpr (isMinimalProlific_iff.mpr
        ⟨(isProlific_std_iff u v).mp (hv_std ▸ hw.1), fun v' hv' hv'v ↦ ?_⟩), hv_std⟩
      obtain ⟨m, hm, hm_le⟩ := exists_mem_minProlific_le hv'
      have hm_ce : ∀ x ∈ m.blocks, x ∈ criticalEndpoints u :=
        fun _ hx ↦ mem_criticalEndpoints_of_isMinimalProlific (mem_minProlific_iff.mp hm) hx
      have hm_pro_std : IsProlific (std u u) (std u m) :=
        (isProlific_std_iff u m).mpr (mem_minProlific_iff.mp hm).1
      have hm_le_std : compLe (std u m) w :=
        hv_std ▸ (compLe_iff_std_le_of_mem_ce hm_ce).mp (hm_le.trans hv'v)
      have hm_eq_v : m = v := std_injOn_ce u hm_ce hv_ce
        (((isMinimalProlific_iff.mp hw).2 (std u m) hm_pro_std hm_le_std).trans hv_std.symm)
      exact le_antisymm hv'v (hm_eq_v ▸ hm_le)
  · have h1 : minProlific u = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
      hu₁ (first_eq_one_of_isProlific (mem_minProlific_iff.mp hv).1)
    have hstd₁ : (std u u).first ≠ 1 := fun h ↦ by
      rw [first_std, PosComposition.first_eq_part_zero] at h
      have h1' := (stdPart_eq_one_iff_of_mem (part_mem_criticalEndpoints u ⟨0, u.length_pos⟩)).mp h
      exact hu₁ (u.first_eq_part_zero.trans h1')
    have h2 : minProlific (std u u) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
      hstd₁ (first_eq_one_of_isProlific (mem_minProlific_iff.mp hv).1)
    rw [h1, h2]

/-- Section 5 (`future.tex:15-16`): there are only finitely many standardised compositions
(`u = std u u`) of any fixed length `k`. -/
theorem finite_std_self_of_length (k : ℕ) :
    {u : Comp | u.length = k ∧ u = std u u}.Finite := by
  let S : Set Comp := {u : Comp | u.length = k ∧ u = std u u}
  let φ : S → (Fin k → Fin (k + 1)) := fun ⟨u, hu_len, hu_std⟩ i ↦
    ⟨(u.part (i.cast hu_len.symm) : ℕ) - 1, by
      have hi_mem : u.part (i.cast hu_len.symm) ∈ (std u u).blocks :=
        hu_std ▸ u.part_mem_blocks _
      rw [blocks_std, List.mem_map] at hi_mem
      rcases hi_mem with ⟨x, _, hx⟩
      have hcard : (criticalEndpoints u).card ≤ k + 1 := by
        have hsub : (criticalEndpoints u).card ≤ u.blocks.toFinset.card + 1 :=
          Finset.card_insert_le _ _
        have hlen : u.blocks.toFinset.card ≤ u.blocks.length := List.toFinset_card_le u.blocks
        rw [← PosComposition.length_def] at hlen; omega
      have hle : (stdPart u x : ℕ) ≤ (criticalEndpoints u).card :=
        Finset.card_filter_le (criticalEndpoints u) _
      have hpos : 0 < (u.part (i.cast hu_len.symm) : ℕ) := (u.part _).pos
      have hx' : (u.part (i.cast hu_len.symm) : ℕ) = (stdPart u x : ℕ) := by
        rw [← hx]
      omega⟩
  refine Finite.of_injective φ fun ⟨u, hu_len, hu_std⟩ ⟨v, hv_len, hv_std⟩ h ↦ ?_
  ext1; refine PosComposition.ext_part (hu_len.trans hv_len.symm) fun j ↦ ?_
  have hj := congrArg Fin.val (congrFun h (j.cast hu_len))
  dsimp [φ] at hj
  have hu_pos : 0 < (u.part j : ℕ) := (u.part j).pos
  have hv_pos : 0 < (v.part (j.cast (hu_len.trans hv_len.symm)) : ℕ) := (v.part _).pos
  apply PNat.eq
  dsimp; omega

/-- Section 5 (`future.tex:13-16`): for every length `k`, the set of basis cardinalities
`(minProlific u).card` over all `k`-part compositions `u` is finite (so the maximum is
well-defined). -/
theorem finite_card_minProlific_of_length (k : ℕ) :
    {n : ℕ | ∃ u : Comp, u.length = k ∧ (minProlific u).card = n}.Finite := by
  have hsub : {n : ℕ | ∃ u : Comp, u.length = k ∧ (minProlific u).card = n} ⊆
      (fun u : Comp ↦ (minProlific u).card) '' {s : Comp | s.length = k ∧ s = std s s} := by
    rintro n ⟨u, hu_len, rfl⟩
    refine ⟨std u u, ⟨(length_std u u).trans hu_len, ?_⟩, card_minProlific_std u⟩
    apply PosComposition.ext_part (length_std _ _).symm fun i ↦ ?_
    rw [part_std (std u u) (std u u), Fin.cast_cast, Fin.cast_eq_self]
    have hu_part : (std u u).part i = stdPart u (u.part (i.cast (length_std u u))) :=
      part_std u u i
    rw [hu_part]; apply PNat.eq
    change (stdPart u (u.part (i.cast (length_std u u)))).val =
      ((criticalEndpoints (std u u)).filter
        (· ≤ stdPart u (u.part (i.cast (length_std u u))))).card
    have hbij : (criticalEndpoints (std u u)).filter
          (· ≤ stdPart u (u.part (i.cast (length_std u u)))) =
        ((criticalEndpoints u).filter
          (· ≤ u.part (i.cast (length_std u u)))).image (stdPart u) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_image, criticalEndpoints_def, blocks_std,
        Finset.mem_insert, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨rfl | ⟨x, hx, rfl⟩, htle⟩
        · exact ⟨1, ⟨Or.inl rfl, (u.part _).pos⟩, stdPart_one u⟩
        · exact ⟨x, ⟨Or.inr hx,
            (le_iff_stdPart_le (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx))).mpr htle⟩,
            rfl⟩
      · rintro ⟨c, ⟨hc_ce, hc_le⟩, rfl⟩
        refine ⟨?_, stdPart_mono u hc_le⟩
        rcases hc_ce with rfl | hc_mem
        · exact Or.inl (stdPart_one u)
        · exact Or.inr ⟨c, hc_mem, rfl⟩
    rw [hbij, Finset.card_image_of_injOn
      ((stdPart_injOn_criticalEndpoints u).mono fun _ h ↦ (Finset.mem_filter.mp h).1)]; rfl
  exact ((finite_std_self_of_length k).image _).subset hsub

end StandardisationFiniteness

/-! ### 2. Induced-Subgraph Prolificity for Finite Graphs (`future.tex:18-22`) -/
section GraphProlificity

/-- Number of induced subgraph copies of `G` in `H` (`future.tex:18-21`). -/
@[expose] noncomputable def graphOcc {V : Type u₁} {W : Type u₂}
    (G : SimpleGraph V) (H : SimpleGraph W) [Fintype W] : ℕ := by
  classical
  exact (Finset.univ.filter fun s : Finset W ↦ Nonempty (G ≃g H.induce (s : Set W))).card

/-- Induced-subgraph prolificity for finite graphs (`future.tex:18-21`): `H` is `G`-prolific if
every proper finite induced extension `H ↪g H'` strictly increases `graphOcc G`. -/
@[expose] def IsGraphProlific {V : Type u₁} {W : Type u₂}
    (G : SimpleGraph V) (H : SimpleGraph W) [Fintype W] : Prop :=
  ∀ {W' : Type u₂} [Fintype W'] (H' : SimpleGraph W') (e : H ↪g H'),
    ¬ Function.Surjective e → graphOcc G H < graphOcc G H'

lemma isGraphProlific_def {V : Type u₁} {W : Type u₂}
    (G : SimpleGraph V) (H : SimpleGraph W) [Fintype W] :
    IsGraphProlific G H ↔ ∀ {W' : Type u₂} [Fintype W'] (H' : SimpleGraph W') (e : H ↪g H'),
      ¬ Function.Surjective e → graphOcc G H < graphOcc G H' := Iff.rfl

private noncomputable def extendIsolated {W : Type u} (H : SimpleGraph W) :
    SimpleGraph (Option W) where
  Adj a b := match a, b with
    | some x, some y => H.Adj x y
    | _, _ => False
  symm := ⟨fun a b hab ↦ by
    cases a <;> cases b <;> first | exact False.elim hab | exact H.symm.symm _ _ hab⟩
  loopless := ⟨fun a ha ↦ by
    cases a with
    | none => exact ha
    | some x => exact H.loopless.irrefl x ha⟩

private noncomputable def extendUniversal {W : Type u} (H : SimpleGraph W) :
    SimpleGraph (Option W) where
  Adj a b := match a, b with
    | some x, some y => H.Adj x y
    | none, some _ => True
    | some _, none => True
    | none, none => False
  symm := ⟨fun a b hab ↦ by
    cases a <;> cases b <;>
      first | exact False.elim hab | exact trivial | exact H.symm.symm _ _ hab⟩
  loopless := ⟨fun a ha ↦ by
    cases a with
    | none => exact ha
    | some x => exact H.loopless.irrefl x ha⟩

private noncomputable def someEmbeddingIsolated {W : Type u} (H : SimpleGraph W) :
    H ↪g extendIsolated H where
  toFun := some
  inj' := Option.some_injective W
  map_rel_iff' := Iff.rfl

private noncomputable def someEmbeddingUniversal {W : Type u} (H : SimpleGraph W) :
    H ↪g extendUniversal H where
  toFun := some
  inj' := Option.some_injective W
  map_rel_iff' := Iff.rfl

private lemma graphOcc_eq_of_no_none {V : Type u₁} {W : Type u₂}
    (G : SimpleGraph V) (H : SimpleGraph W) [Fintype W] (H' : SimpleGraph (Option W))
    (e : H ↪g H') (he : ∀ x : W, e x = some x)
    (hnone : ∀ t : Finset (Option W),
      Nonempty (G ≃g H'.induce (t : Set (Option W))) → none ∉ t) :
    graphOcc G H' = graphOcc G H := by
  classical
  dsimp only [graphOcc]
  refine Finset.card_bij (fun t _ ↦ t.preimage some (Option.some_injective W).injOn)
    (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_) (fun s hs ↦ ?_)
  · rw [Finset.mem_filter] at ht ⊢; refine ⟨Finset.mem_univ _, ?_⟩
    rcases ht.2 with ⟨φ⟩
    have hnone_t : none ∉ t := hnone t ⟨φ⟩
    let iso : H.induce (t.preimage some (Option.some_injective W).injOn : Set W) ≃g
        H'.induce (t : Set (Option W)) :=
      { toFun a := ⟨some a.1, Finset.mem_coe.mpr (Finset.mem_preimage.mp (Finset.mem_coe.mp a.2))⟩
        invFun b := ⟨b.1.get (Option.isSome_iff_ne_none.mpr fun h ↦ hnone_t (h ▸ b.2)), by
          have hb := b.2; simp only [Finset.mem_coe, Finset.mem_preimage] at hb ⊢
          simp [hb]⟩
        left_inv a := Subtype.ext rfl
        right_inv b := Subtype.ext (Option.some_get _)
        map_rel_iff' := fun {a₁ a₂} ↦ by
          change H'.Adj (some a₁.1) (some a₂.1) ↔ H.Adj a₁.1 a₂.1
          rw [← he a₁.1, ← he a₂.1, e.map_rel_iff] }
    exact ⟨φ.trans iso.symm⟩
  · rw [Finset.mem_filter] at ht₁ ht₂
    have h1 := hnone t₁ ht₁.2; have h2 := hnone t₂ ht₂.2
    ext x; cases x with
    | none => simp [h1, h2]
    | some w =>
      have := Finset.ext_iff.mp h w
      simpa [Finset.mem_preimage] using this
  · rw [Finset.mem_filter] at hs
    rcases hs.2 with ⟨φ⟩
    refine ⟨s.map ⟨some, Option.some_injective W⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · let iso : H.induce (s : Set W) ≃g
          H'.induce
            ((s.map ⟨some, Option.some_injective W⟩ : Finset (Option W)) : Set (Option W)) :=
        { toFun a := ⟨some a.1, by simp⟩
          invFun b := ⟨b.1.get (by rcases Finset.mem_map.mp b.2 with ⟨w, _, hw⟩; simp [← hw]), by
            rcases Finset.mem_map.mp b.2 with ⟨w, hw, hbw⟩
            rw [show b.1.get _ = w from Option.some.inj ((Option.some_get _).trans hbw.symm)]
            exact hw⟩
          left_inv a := Subtype.ext rfl
          right_inv b := Subtype.ext (Option.some_get _)
          map_rel_iff' := fun {a₁ a₂} ↦ by
            change H'.Adj (some a₁.1) (some a₂.1) ↔ H.Adj a₁.1 a₂.1
            rw [← he a₁.1, ← he a₂.1, e.map_rel_iff] }
      exact ⟨φ.trans iso⟩
    · ext w; simp

/-- Section 5 (`future.tex:19-21`): if `G` is not a single-vertex graph (`Fintype.card V ≠ 1`),
there is no finite `G`-prolific graph `H`. -/
theorem not_isGraphProlific_of_card_ne_one {V : Type u₁} {W : Type u₂}
    [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (hcard : Fintype.card V ≠ 1) :
    ¬ IsGraphProlific G H := by
  intro hpro
  have hlt1 := hpro (extendIsolated H) (someEmbeddingIsolated H) fun h ↦ by
    obtain ⟨w, hw⟩ := h none; cases hw
  have hlt2 := hpro (extendUniversal H) (someEmbeddingUniversal H) fun h ↦ by
    obtain ⟨w, hw⟩ := h none; cases hw
  have h1 : ∃ t : Finset (Option W),
      Nonempty (G ≃g (extendIsolated H).induce (t : Set (Option W))) ∧ none ∈ t := by
    by_contra! hno
    rw [graphOcc_eq_of_no_none G H (extendIsolated H) (someEmbeddingIsolated H) (fun _ ↦ rfl) hno]
      at hlt1
    exact lt_irrefl _ hlt1
  have h2 : ∃ t : Finset (Option W),
      Nonempty (G ≃g (extendUniversal H).induce (t : Set (Option W))) ∧ none ∈ t := by
    by_contra! hno
    rw [graphOcc_eq_of_no_none G H (extendUniversal H) (someEmbeddingUniversal H) (fun _ ↦ rfl) hno]
      at hlt2
    exact lt_irrefl _ hlt2
  rcases h1 with ⟨t₁, ⟨φ₁⟩, ht₁⟩; rcases h2 with ⟨t₂, ⟨φ₂⟩, ht₂⟩
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    exact IsEmpty.false (φ₁.symm ⟨none, ht₁⟩)
  · have h1lt : 1 < Fintype.card V := lt_of_le_of_ne hpos hcard.symm
    let a : V := φ₁.symm ⟨none, ht₁⟩
    let c : V := φ₂.symm ⟨none, ht₂⟩
    have ha_iso : ∀ x : V, ¬ G.Adj a x := fun x hax ↦ by
      have hadj : ((extendIsolated H).induce (t₁ : Set (Option W))).Adj (φ₁ a) (φ₁ x) :=
        φ₁.map_rel_iff.mpr hax
      have hnone : (φ₁ a).1 = none := congrArg Subtype.val (φ₁.apply_symm_apply ⟨none, ht₁⟩)
      change (extendIsolated H).Adj (φ₁ a).1 (φ₁ x).1 at hadj
      rw [hnone] at hadj; exact hadj
    have hc_univ : ∀ x : V, x ≠ c → G.Adj c x := fun x hne ↦ by
      have hne_im : φ₂ x ≠ φ₂ c := fun h ↦ hne (φ₂.injective h)
      have hnone_c : (φ₂ c).1 = none := congrArg Subtype.val (φ₂.apply_symm_apply ⟨none, ht₂⟩)
      have hne_val : (φ₂ x).1 ≠ none := fun h ↦ hne_im (Subtype.ext (h.trans hnone_c.symm))
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne_val
      have hadj : (extendUniversal H).Adj (φ₂ c).1 (φ₂ x).1 := by rw [hnone_c, hw]; trivial
      exact φ₂.map_rel_iff.mp hadj
    by_cases hac : a = c
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h1lt
      obtain ⟨x, hx⟩ := exists_ne c
      exact ha_iso x (hac ▸ hc_univ x hx)
    · exact ha_iso c (G.symm.symm c a (hc_univ a hac))

/-- Section 5 (`future.tex:19`): every finite graph `H` is prolific for any single-vertex graph. -/
theorem isGraphProlific_of_card_eq_one {V : Type u₁} {W : Type u₂}
    [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (hcard : Fintype.card V = 1) :
    IsGraphProlific G H := by
  classical
  have hcount : ∀ {U : Type u₂} [Fintype U] (K : SimpleGraph U),
      graphOcc G K = Fintype.card U := fun {U} _ K ↦ by
    dsimp only [graphOcc]
    obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.mp hcard
    have heq : Finset.univ.filter (fun s : Finset U ↦ Nonempty (G ≃g K.induce (s : Set U))) =
        Finset.univ.map ⟨fun u : U ↦ ({u} : Finset U), Finset.singleton_injective⟩ := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨φ⟩
        refine ⟨(φ v₀).1, ?_⟩
        ext x; constructor
        · intro hx; rw [Finset.mem_singleton] at hx; subst hx; exact (φ v₀).2
        · intro hx
          have h1 : φ v₀ = ⟨x, hx⟩ :=
            (congrArg φ (hv₀ (φ.symm ⟨x, hx⟩)).symm).trans (φ.apply_symm_apply _)
          exact Finset.mem_singleton.mpr (congrArg Subtype.val h1).symm
      · rintro ⟨u, rfl⟩
        exact ⟨{
          toFun _ := ⟨u, Finset.mem_singleton_self u⟩
          invFun _ := v₀
          left_inv v := (hv₀ v).symm
          right_inv a := Subtype.ext (Finset.mem_singleton.mp a.2).symm
          map_rel_iff' := fun {a b} ↦ by
            have ha : a = b := (hv₀ a).trans (hv₀ b).symm
            subst ha; simp }⟩
    rw [heq, Finset.card_map, Finset.card_univ]
  intro W' _ H' e hnsurj
  rw [hcount H, hcount H']
  by_contra! hle
  exact hnsurj ((Fintype.bijective_iff_injective_and_card e).mpr
    ⟨e.injective, le_antisymm (Fintype.card_le_of_injective e e.injective) hle⟩).2

/-- The 3-vertex graph with 1 edge (`K_2 ⊔ K_1`, `future.tex:21-22`). -/
@[expose] def k2DisjointK1 : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h0, h1⟩ ↦ Or.inr ⟨h1, h0⟩) fun ⟨h1, h0⟩ ↦ Or.inl ⟨h0, h1⟩⟩
  loopless := ⟨fun i hi ↦ by rcases hi with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> revert h <;> decide⟩

/-- Induced-subgraph prolificity within graphs of bounded maximum degree `d` (`future.tex:20-22`).
-/
@[expose] def IsBoundedDegreeGraphProlific (d : ℕ) {V : Type u₁} {W : Type u₂}
    (G : SimpleGraph V) (H : SimpleGraph W) [Fintype W] : Prop :=
  (∀ w : W, by classical exact H.degree w ≤ d) ∧
    ∀ {W' : Type u₂} [Fintype W'] (H' : SimpleGraph W'),
      (∀ w' : W', by classical exact H'.degree w' ≤ d) →
      ∀ e : H ↪g H', ¬ Function.Surjective e → graphOcc G H < graphOcc G H'

/-- Section 5 (`future.tex:20-22`): in the class of graphs of bounded degree `d ≥ 1`, `K_{d+1}`
(`⊤ : SimpleGraph (Fin (d + 1))`) is prolific for `k2DisjointK1` (`3` vertices, `1` edge). -/
theorem exists_boundedDegreeGraphProlific_k2DisjointK1 {d : ℕ} (hd : 1 ≤ d) :
    ∃ H : SimpleGraph (Fin (d + 1)), IsBoundedDegreeGraphProlific d k2DisjointK1 H := by
  classical
  let H : SimpleGraph (Fin (d + 1)) := ⊤
  refine ⟨H, fun w ↦ ?_, fun {W'} _ H' hdeg' e hnsurj ↦ ?_⟩
  · have hd_eq : H.degree w = d := by
      rw [← H.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_top,
        Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; omega
    convert hd_eq.le
  · have hz_ex : ∃ z : W', z ∉ Set.range e := by
      by_contra! hall; exact hnsurj fun w' ↦ hall w'
    obtain ⟨z, hz_not⟩ := hz_ex
    have hno_adj : ∀ x : Fin (d + 1), ¬ H'.Adj (e x) z := fun x hadj ↦ by
      let img := (H.neighborFinset x).map e.toEmbedding
      have hsub : insert z img ⊆ H'.neighborFinset (e x) := by
        intro y hy; rw [Finset.mem_insert, Finset.mem_map] at hy
        rcases hy with rfl | ⟨u, hu, rfl⟩
        · exact (H'.mem_neighborFinset _ _).mpr hadj
        · rw [H.mem_neighborFinset] at hu
          exact (H'.mem_neighborFinset _ _).mpr (e.map_rel_iff.mpr hu)
      have hz_notin : z ∉ img := fun hz_mem ↦ by
        rw [Finset.mem_map] at hz_mem; rcases hz_mem with ⟨u, _, hu⟩; exact hz_not ⟨u, hu⟩
      have hcard_img : img.card = d := by
        rw [Finset.card_map, SimpleGraph.neighborFinset_top, Finset.card_compl,
          Finset.card_singleton, Fintype.card_fin]; omega
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hz_notin, hcard_img, H'.card_neighborFinset_eq_degree]
        at hcard_le
      exact absurd hcard_le (not_le_of_gt (Nat.lt_succ_of_le (hdeg' (e x))))
    let v0 : Fin (d + 1) := ⟨0, by omega⟩
    let v1 : Fin (d + 1) := ⟨1, by omega⟩
    have hv01_ne : v0 ≠ v1 := fun h ↦ absurd (congrArg Fin.val h) (by simp [v0, v1])
    have he0_ne_z : e v0 ≠ z := fun h ↦ hz_not ⟨v0, h⟩
    have he1_ne_z : e v1 ≠ z := fun h ↦ hz_not ⟨v1, h⟩
    have he01_ne : e v0 ≠ e v1 := fun h ↦ hv01_ne (e.injective h)
    let t : Finset W' := {e v0, e v1, z}
    have ht_iso : Nonempty (k2DisjointK1 ≃g H'.induce (t : Set W')) := by
      let f : Fin 3 → t := fun
        | 0 => ⟨e v0, by simp [t]⟩
        | 1 => ⟨e v1, by simp [t]⟩
        | 2 => ⟨z, by simp [t]⟩
      have hf_inj : Function.Injective f := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> first | rfl |
          exact absurd (congrArg Subtype.val hab) he01_ne |
          exact absurd (congrArg Subtype.val hab) he0_ne_z |
          exact absurd (congrArg Subtype.val hab) he01_ne.symm |
          exact absurd (congrArg Subtype.val hab) he1_ne_z |
          exact absurd (congrArg Subtype.val hab) he0_ne_z.symm |
          exact absurd (congrArg Subtype.val hab) he1_ne_z.symm
      have hf_surj : Function.Surjective f := fun ⟨w, hw⟩ ↦ by
        simp only [t, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      let eqv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
      refine ⟨{ toEquiv := eqv, map_rel_iff' := fun {a b} ↦ ?_ }⟩
      change H'.Adj (f a).1 (f b).1 ↔ k2DisjointK1.Adj a b
      have h01 : H'.Adj (e v0) (e v1) := e.map_rel_iff.mpr hv01_ne
      have h10 : H'.Adj (e v1) (e v0) := H'.symm.symm _ _ h01
      have h02 : ¬ H'.Adj (e v0) z := hno_adj v0
      have h12 : ¬ H'.Adj (e v1) z := hno_adj v1
      have h20 : ¬ H'.Adj z (e v0) := fun h ↦ h02 (H'.symm.symm _ _ h)
      have h21 : ¬ H'.Adj z (e v1) := fun h ↦ h12 (H'.symm.symm _ _ h)
      have hk_false {x y : Fin 3} (_hx : x.1 = 2 ∨ y.1 = 2) :
          ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
          (have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega)
      fin_cases a <;> fin_cases b <;> dsimp [f, k2DisjointK1] <;>
        first
        | exact iff_of_false (H'.loopless.irrefl _) (k2DisjointK1.loopless.irrefl _)
        | exact iff_of_true h01 (Or.inl ⟨rfl, rfl⟩)
        | exact iff_of_true h10 (Or.inr ⟨rfl, rfl⟩)
        | exact iff_of_false h02 (hk_false (Or.inr rfl))
        | exact iff_of_false h12 (hk_false (Or.inr rfl))
        | exact iff_of_false h20 (hk_false (Or.inl rfl))
        | exact iff_of_false h21 (hk_false (Or.inl rfl))
    dsimp only [graphOcc]
    let A := Finset.univ.filter fun s : Finset (Fin (d + 1)) ↦
      Nonempty (k2DisjointK1 ≃g H.induce (s : Set (Fin (d + 1))))
    let B := Finset.univ.filter fun s : Finset W' ↦
      Nonempty (k2DisjointK1 ≃g H'.induce (s : Set W'))
    have hAB : A.image (fun s ↦ s.map e.toEmbedding) ⊂ B := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_iso⟩, fun ht_img ↦ ?_⟩
        rw [Finset.mem_image] at ht_img
        rcases ht_img with ⟨s, _, hs_eq⟩
        have hz_t : z ∈ t := by simp [t]
        rw [← hs_eq, Finset.mem_map] at hz_t
        rcases hz_t with ⟨u, _, hu⟩; exact hz_not ⟨u, hu⟩
      · intro s' hs'; rw [Finset.mem_image] at hs'; rcases hs' with ⟨s, hs, rfl⟩
        rw [Finset.mem_filter] at hs ⊢; refine ⟨Finset.mem_univ _, ?_⟩
        rcases hs.2 with ⟨φ⟩
        have hmem_map : ∀ a : s, e a.1 ∈ s.map e.toEmbedding := fun a ↦ by simp
        let iso : H.induce (s : Set (Fin (d + 1))) ≃g
            H'.induce ((s.map e.toEmbedding : Finset W') : Set W') :=
          { toFun a := ⟨e a.1, by simp⟩
            invFun b := ⟨Classical.choose (Finset.mem_map.mp (Finset.mem_coe.mp b.2)),
              (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_coe.mp b.2))).1⟩
            left_inv a := Subtype.ext (e.injective (Classical.choose_spec
              (Finset.mem_map.mp (hmem_map a))).2)
            right_inv b := Subtype.ext
              (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_coe.mp b.2))).2
            map_rel_iff' := fun {a₁ a₂} ↦ e.map_rel_iff }
        exact ⟨φ.trans iso⟩
    rw [← Finset.card_image_of_injective A fun s₁ s₂ h ↦ Finset.map_injective e.toEmbedding h]
    exact Finset.card_lt_card hAB

end GraphProlificity

end Papers.arxiv_1904_05533
