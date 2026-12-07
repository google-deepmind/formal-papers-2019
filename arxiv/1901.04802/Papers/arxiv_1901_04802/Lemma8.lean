module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chula J. Jayawardene, "Star-critical Ramsey
   numbers for cycles versus the complete graph on 5 vertices", arXiv:1901.04802,
   https://arxiv.org/abs/1901.04802v2. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_04802.C5Critical
public import Papers.arxiv_1901_04802.C6Classification
public import Papers.arxiv_1901_04802.CycleIndep4
public import Papers.arxiv_1901_04802.Defs
public import Papers.arxiv_1901_04802.Lemma5
public import Papers.arxiv_1901_04802.Lemma7
public import Papers.arxiv_1901_04802.R4n4Cycles

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Lemma 8: $4K_{n-1}$ Containment for $n \ge 7$ and $r(C_n, K_5) = 4n - 3$

Formalizes Lemma 8 of Jayawardene (`arXiv:1901.04802`) for all `n ≥ 7` — including
a direct proof at `n = 7` avoiding the `(n, m) = (7, 5)` boundary case of Lemma 5(d) — and
establishes $r(C_n, K_5) = 4n - 3$ for all `n ≥ 5`.
-/

namespace Papers.arxiv_1901_04802

open SimpleGraph
open scoped Finset

public section

private lemma cyc6_step {V : Type*} {G : SimpleGraph V} (f : Copy (cycleGraph 6) G) (i : Fin 6) :
    G.Adj (f i) (f (i + 1)) :=
  f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) i)

private lemma adj_iff_of_nbrList6 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : Copy (cycleGraph 6) G} {w : V} {l : List (Fin 6)} (hl : nbrList f w = l) (i : Fin 6) :
    G.Adj w (f i) ↔ i ∈ l := by
  rw [← mem_nbrList_iff, hl]

private lemma f_ne_y {V : Type*} {k : ℕ} {f : Fin k → V} {y : V}
    (hy : y ∉ Set.range f) (i : Fin k) : f i ≠ y := fun e ↦ hy ⟨i, e⟩

private lemma y_ne_f {V : Type*} {k : ℕ} {f : Fin k → V} {y : V}
    (hy : y ∉ Set.range f) (i : Fin k) : y ≠ f i := fun e ↦ hy ⟨i, e.symm⟩

private lemma fin6_nonadj_triple :
    ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
      b ≠ a + 1 → a ≠ b + 1 → c ≠ b + 1 → b ≠ c + 1 → c ≠ a + 1 → a ≠ c + 1 →
      (0 ∈ ([a, b, c] : List (Fin 6)) ∧ 2 ∈ ([a, b, c] : List (Fin 6)) ∧
        4 ∈ ([a, b, c] : List (Fin 6))) ∨
      (1 ∈ ([a, b, c] : List (Fin 6)) ∧ 3 ∈ ([a, b, c] : List (Fin 6)) ∧
        5 ∈ ([a, b, c] : List (Fin 6))) := by decide

private lemma hle2_of_c6_deg5_at3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcyc : (cycleGraph 7).Free G) (hind : G.IndepSetFree 5)
    (hdeg : ∀ v, 5 ≤ G.degree v) (f : Copy (cycleGraph 6) G) (y : Fin 4 → V)
    (hy_out : ∀ r, y r ∉ Set.range f) (hy_inj : Function.Injective y)
    (hy_ind : ∀ a b, a ≠ b → ¬ G.Adj (y a) (y b)) :
    (nbrList f (y 3)).length ≤ 2 := by
  classical
  let S := Finset.univ.filter fun i : Fin 6 ↦ G.Adj (y 3) (f i)
  have hlt4 : #S < 4 :=
    lemma5d_repaired (n := 7) (m := 5) (by omega) hcyc f hind (hy_out 3)
  rw [length_nbrList_eq_card]
  change #S ≤ 2
  by_contra! hgt2
  have hc3 : #S = 3 := by omega
  obtain ⟨a, b, c, hab, hac, hbc, hSeq⟩ := Finset.card_eq_three.mp hc3
  have hmem_adj : ∀ {i : Fin 6}, i ∈ ([a, b, c] : List (Fin 6)) → G.Adj (y 3) (f i) :=
    fun {i} hi ↦ by
      have hiS : i ∈ S := by rw [hSeq]; simpa using hi
      exact (Finset.mem_filter.mp hiS).2
  have hno : ∀ u v : Fin 6, u ∈ ([a, b, c] : List (Fin 6)) →
      v ∈ ([a, b, c] : List (Fin 6)) → v ≠ u + 1 :=
    fun u v hu hv h ↦ lemma5a_fin (m := 3) hcyc f (hy_out 3) u ⟨hmem_adj hu, h ▸ hmem_adj hv⟩
  have hor := fin6_nonadj_triple a b c hab hac hbc
    (hno a b (by simp) (by simp)) (hno b a (by simp) (by simp))
    (hno b c (by simp) (by simp)) (hno c b (by simp) (by simp))
    (hno a c (by simp) (by simp)) (hno c a (by simp) (by simp))
  let s : Fin 6 := if (0 : Fin 6) ∈ ([a, b, c] : List (Fin 6)) then 0 else 1
  let f' := rotateCycleCopy f s
  have hy'_out : ∀ r, y r ∉ Set.range f' := fun r ↦ by
    rw [range_rotateCycleCopy]; exact hy_out r
  have h3_024 : G.Adj (y 3) (f' 0) ∧ G.Adj (y 3) (f' 2) ∧ G.Adj (y 3) (f' 4) := by
    rcases hor with ⟨m0, m2, m4⟩ | ⟨m1, m3, m5⟩
    · have hs : s = 0 := by simp only [s, m0, ↓reduceIte]
      dsimp only [f']; rw [hs]
      exact ⟨hmem_adj m0, hmem_adj m2, hmem_adj m4⟩
    · have mn0 : (0 : Fin 6) ∉ ([a, b, c] : List (Fin 6)) := fun m0 ↦
        lemma5a_fin (m := 3) hcyc f (hy_out 3) 0 ⟨hmem_adj m0, hmem_adj m1⟩
      have hs : s = 1 := by simp only [s, mn0, ↓reduceIte]
      dsimp only [f']; rw [hs]
      exact ⟨hmem_adj m1, hmem_adj m3, hmem_adj m5⟩
  rcases h3_024 with ⟨h30, h32, h34⟩
  have n31 : ¬ G.Adj (y 3) (f' 1) := fun h ↦ lemma5a_fin (m := 3) hcyc f' (hy'_out 3) 0 ⟨h30, h⟩
  have n33 : ¬ G.Adj (y 3) (f' 3) := fun h ↦ lemma5a_fin (m := 3) hcyc f' (hy'_out 3) 2 ⟨h32, h⟩
  have n35 : ¬ G.Adj (y 3) (f' 5) := fun h ↦ lemma5a_fin (m := 3) hcyc f' (hy'_out 3) 4 ⟨h34, h⟩
  have hn13 : ¬ G.Adj (f' 1) (f' 3) := lemma5b_fin (m := 3) hcyc f' (hy'_out 3) h30 h32
  have hn15 : ¬ G.Adj (f' 1) (f' 5) := lemma5b_fin (m := 3) hcyc f' (hy'_out 3) h30 h34
  have hn35 : ¬ G.Adj (f' 3) (f' 5) := lemma5b_fin (m := 3) hcyc f' (hy'_out 3) h32 h34
  have hy_odd : ∀ r : Fin 4, r ≠ 3 →
      (G.Adj (y r) (f' 1) ∨ G.Adj (y r) (f' 3) ∨ G.Adj (y r) (f' 5)) ∧
      ¬ G.Adj (y r) (f' 0) ∧ ¬ G.Adj (y r) (f' 2) ∧ ¬ G.Adj (y r) (f' 4) := fun r hr ↦ by
    have hhit : G.Adj (y r) (f' 1) ∨ G.Adj (y r) (f' 3) ∨ G.Adj (y r) (f' 5) := by
      by_contra! hall
      exact not_indep5_vtx hind (hy_inj.ne hr) (y_ne_f (hy'_out r) 1)
        (y_ne_f (hy'_out r) 3) (y_ne_f (hy'_out r) 5)
        (y_ne_f (hy'_out 3) 1) (y_ne_f (hy'_out 3) 3)
        (y_ne_f (hy'_out 3) 5) (f'.injective.ne (by decide))
        (f'.injective.ne (by decide)) (f'.injective.ne (by decide))
        (hy_ind r 3 hr) hall.1 hall.2.1 hall.2.2 n31 n33 n35 hn13 hn15 hn35
    refine ⟨hhit, ?_⟩
    rcases hhit with hr1 | hr3 | hr5
    · exact ⟨fun h ↦ lemma5a_fin (m := 3) hcyc f' (hy'_out r) 0 ⟨h, hr1⟩,
        fun h ↦ lemma5a_fin (m := 3) hcyc f' (hy'_out r) 1 ⟨hr1, h⟩,
        fun h ↦ lemma5c_fin (m := 3) hcyc f' (hy'_out 3) (hy'_out r) h30 h32 ⟨hr1, h⟩⟩
    · exact ⟨fun h ↦ lemma5c_fin (m := 3) hcyc f' (hy'_out 3) (hy'_out r) h32 h34 ⟨hr3, h⟩,
        fun h ↦ lemma5a_fin (m := 3) hcyc f' (hy'_out r) 2 ⟨h, hr3⟩,
        fun h ↦ lemma5a_fin (m := 3) hcyc f' (hy'_out r) 3 ⟨hr3, h⟩⟩
    · exact ⟨fun h ↦ lemma5a_fin (m := 3) hcyc f' (hy'_out r) 5 ⟨hr5, h⟩,
        fun h ↦ lemma5c_fin (m := 3) hcyc f' (hy'_out 3) (hy'_out r) h34 h30 ⟨hr5, h⟩,
        fun h ↦ lemma5a_fin (m := 3) hcyc f' (hy'_out r) 4 ⟨h, hr5⟩⟩
  let XY : Finset V := Finset.univ.image f' ∪ Finset.univ.image y
  let C3 : Finset V := {f' 0, f' 2, f' 4}
  have hsub : G.neighborFinset (y 3) ∩ XY ⊆ C3 := fun z hz ↦ by
    rcases Finset.mem_inter.mp hz with ⟨hzn, hzXY⟩
    have hadj := (G.mem_neighborFinset (y 3) z).mp hzn
    rcases Finset.mem_union.mp hzXY with hzf | hzy
    · rcases Finset.mem_image.mp hzf with ⟨i, _, rfl⟩
      fin_cases i
      · simp [C3]
      · exact False.elim (n31 hadj)
      · simp [C3]
      · exact False.elim (n33 hadj)
      · simp [C3]
      · exact False.elim (n35 hadj)
    · rcases Finset.mem_image.mp hzy with ⟨r, _, rfl⟩
      by_cases hr : r = 3
      · exact False.elim (G.loopless.irrefl _ (hr ▸ hadj))
      · exact False.elim (hy_ind 3 r (Ne.symm hr) hadj)
  have hC3_le : #C3 ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
  have h2le : 2 ≤ #(G.neighborFinset (y 3) \ XY) := by
    have hsp := Finset.sdiff_union_inter (G.neighborFinset (y 3)) XY
    have hle3 : #(G.neighborFinset (y 3) ∩ XY) ≤ 3 := (Finset.card_le_card hsub).trans hC3_le
    have hdeg3 := hdeg (y 3)
    rw [← G.card_neighborFinset_eq_degree, ← hsp] at hdeg3
    have hu := Finset.card_union_le (G.neighborFinset (y 3) \ XY) (G.neighborFinset (y 3) ∩ XY)
    omega
  obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq h2le
  obtain ⟨s₁, s₂, hs12, hWeq⟩ := Finset.card_eq_two.mp hWcard
  have hw_props : ∀ {w : V}, w ∈ W →
      (∀ i, w ≠ f' i) ∧ (∀ r, w ≠ y r) ∧ G.Adj (y 3) w ∧
      (∀ r : Fin 4, r ≠ 3 → ¬ G.Adj w (y r)) := by
    intro w hwW
    rcases Finset.mem_sdiff.mp (hWsub hwW) with ⟨hwn, hwXY⟩
    have hwf : ∀ i, w ≠ f' i := fun i e ↦ hwXY (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, e.symm⟩))
    have hwy : ∀ r, w ≠ y r := fun r e ↦ hwXY (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, e.symm⟩))
    have hy3w : G.Adj (y 3) w := (G.mem_neighborFinset (y 3) w).mp hwn
    refine ⟨hwf, hwy, hy3w, fun r hr hwy_r ↦ ?_⟩
    rcases (hy_odd r hr).1 with hr1 | hr3 | hr5
    · exact not_c7 hcyc
        (v₀ := f' 1) (v₁ := f' 2) (v₂ := f' 3) (v₃ := f' 4)
        (v₄ := y 3) (v₅ := w) (v₆ := y r)
        (f'.injective.ne (by decide)) (f'.injective.ne (by decide))
        (f_ne_y (hy'_out 3) 1) (hwf 1).symm (f'.injective.ne (by decide))
        (f_ne_y (hy'_out 3) 2) (hwf 2).symm (f_ne_y (hy'_out r) 2)
        (f_ne_y (hy'_out 3) 3) (hwf 3).symm (f_ne_y (hy'_out r) 3)
        (hwf 4).symm (f_ne_y (hy'_out r) 4) (hy_inj.ne hr.symm)
        (cyc6_step f' 1) (cyc6_step f' 2) (cyc6_step f' 3) h34.symm hy3w hwy_r hr1
    · exact not_c7 hcyc
        (v₀ := f' 3) (v₁ := f' 4) (v₂ := f' 5) (v₃ := f' 0)
        (v₄ := y 3) (v₅ := w) (v₆ := y r)
        (f'.injective.ne (by decide)) (f'.injective.ne (by decide))
        (f_ne_y (hy'_out 3) 3) (hwf 3).symm (f'.injective.ne (by decide))
        (f_ne_y (hy'_out 3) 4) (hwf 4).symm (f_ne_y (hy'_out r) 4)
        (f_ne_y (hy'_out 3) 5) (hwf 5).symm (f_ne_y (hy'_out r) 5)
        (hwf 0).symm (f_ne_y (hy'_out r) 0) (hy_inj.ne hr.symm)
        (cyc6_step f' 3) (cyc6_step f' 4) (cyc6_step f' 5) h30.symm hy3w hwy_r hr3
    · exact not_c7 hcyc
        (v₀ := f' 5) (v₁ := f' 0) (v₂ := f' 1) (v₃ := f' 2)
        (v₄ := y 3) (v₅ := w) (v₆ := y r)
        (f'.injective.ne (by decide)) (f'.injective.ne (by decide))
        (f_ne_y (hy'_out 3) 5) (hwf 5).symm (f'.injective.ne (by decide))
        (f_ne_y (hy'_out 3) 0) (hwf 0).symm (f_ne_y (hy'_out r) 0)
        (f_ne_y (hy'_out 3) 1) (hwf 1).symm (f_ne_y (hy'_out r) 1)
        (hwf 2).symm (f_ne_y (hy'_out r) 2) (hy_inj.ne hr.symm)
        (cyc6_step f' 5) (cyc6_step f' 0) (cyc6_step f' 1) h32.symm hy3w hwy_r hr5
  have ps1 := hw_props (hWeq ▸ by simp : s₁ ∈ W)
  have ps2 := hw_props (hWeq ▸ by simp : s₂ ∈ W)
  have hp0 := (hy_odd 0 (by decide)).2
  have hp1 := (hy_odd 1 (by decide)).2
  have hp2 := (hy_odd 2 (by decide)).2
  have h_pair_adj : ∀ {u v : V}, u ≠ v →
      u ≠ y 0 → u ≠ y 1 → u ≠ y 2 → v ≠ y 0 → v ≠ y 1 → v ≠ y 2 →
      ¬ G.Adj u (y 0) → ¬ G.Adj u (y 1) → ¬ G.Adj u (y 2) →
      ¬ G.Adj v (y 0) → ¬ G.Adj v (y 1) → ¬ G.Adj v (y 2) → G.Adj u v :=
    fun {u v} huv u0 u1 u2 v0 v1 v2 nu0 nu1 nu2 nv0 nv1 nv2 ↦ by
      by_contra hnuv
      exact not_indep5_vtx hind huv u0 u1 u2 v0 v1 v2
        (hy_inj.ne (by decide)) (hy_inj.ne (by decide)) (hy_inj.ne (by decide))
        hnuv nu0 nu1 nu2 nv0 nv1 nv2
        (hy_ind 0 1 (by decide)) (hy_ind 0 2 (by decide)) (hy_ind 1 2 (by decide))
  have hadj_02 : G.Adj (f' 0) (f' 2) := h_pair_adj (f'.injective.ne (by decide))
    (f_ne_y (hy'_out 0) 0) (f_ne_y (hy'_out 1) 0) (f_ne_y (hy'_out 2) 0)
    (f_ne_y (hy'_out 0) 2) (f_ne_y (hy'_out 1) 2) (f_ne_y (hy'_out 2) 2)
    (fun h ↦ hp0.1 h.symm) (fun h ↦ hp1.1 h.symm) (fun h ↦ hp2.1 h.symm)
    (fun h ↦ hp0.2.1 h.symm) (fun h ↦ hp1.2.1 h.symm) (fun h ↦ hp2.2.1 h.symm)
  have hadj_2s1 : G.Adj (f' 2) s₁ := h_pair_adj (ps1.1 2).symm
    (f_ne_y (hy'_out 0) 2) (f_ne_y (hy'_out 1) 2) (f_ne_y (hy'_out 2) 2)
    (ps1.2.1 0) (ps1.2.1 1) (ps1.2.1 2)
    (fun h ↦ hp0.2.1 h.symm) (fun h ↦ hp1.2.1 h.symm) (fun h ↦ hp2.2.1 h.symm)
    (ps1.2.2.2 0 (by decide)) (ps1.2.2.2 1 (by decide)) (ps1.2.2.2 2 (by decide))
  have hadj_s12 : G.Adj s₁ s₂ := h_pair_adj hs12
    (ps1.2.1 0) (ps1.2.1 1) (ps1.2.1 2) (ps2.2.1 0) (ps2.2.1 1) (ps2.2.1 2)
    (ps1.2.2.2 0 (by decide)) (ps1.2.2.2 1 (by decide)) (ps1.2.2.2 2 (by decide))
    (ps2.2.2.2 0 (by decide)) (ps2.2.2.2 1 (by decide)) (ps2.2.2.2 2 (by decide))
  exact not_c7 hcyc
    (v₀ := f' 5) (v₁ := f' 0) (v₂ := f' 2) (v₃ := s₁) (v₄ := s₂) (v₅ := y 3) (v₆ := f' 4)
    (f'.injective.ne (by decide)) (ps1.1 5).symm (ps2.1 5).symm
    (f_ne_y (hy'_out 3) 5) (ps1.1 0).symm (ps2.1 0).symm
    (f_ne_y (hy'_out 3) 0) (f'.injective.ne (by decide)) (ps2.1 2).symm
    (f_ne_y (hy'_out 3) 2) (f'.injective.ne (by decide)) (ps1.2.1 3) (ps1.1 4)
    (ps2.1 4) (cyc6_step f' 5) hadj_02 hadj_2s1 hadj_s12 ps2.2.2.1.symm h34
    (cyc6_step f' 4)

private lemma refute_fig11 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcyc : (cycleGraph 7).Free G) (hind : G.IndepSetFree 5)
    (hdeg : ∀ v, 5 ≤ G.degree v) (f : Copy (cycleGraph 6) G) (y : Fin 4 → V)
    (hy_out : ∀ r, y r ∉ Set.range f) (hy_inj : Function.Injective y)
    (hy_ind : ∀ a b, a ≠ b → ¬ G.Adj (y a) (y b))
    (h0 : nbrList f (y 0) = [0, 2]) (h1 : nbrList f (y 1) = [1])
    (h2 : nbrList f (y 2) = [4]) (h3 : nbrList f (y 3) = [3, 5]) : False := by
  classical
  have hy0_0 : G.Adj (y 0) (f 0) := (adj_iff_of_nbrList6 h0 0).mpr (by decide)
  have hy0_2 : G.Adj (y 0) (f 2) := (adj_iff_of_nbrList6 h0 2).mpr (by decide)
  have hy1_1 : G.Adj (y 1) (f 1) := (adj_iff_of_nbrList6 h1 1).mpr (by decide)
  have hy2_4 : G.Adj (y 2) (f 4) := (adj_iff_of_nbrList6 h2 4).mpr (by decide)
  have hy3_3 : G.Adj (y 3) (f 3) := (adj_iff_of_nbrList6 h3 3).mpr (by decide)
  have hy3_5 : G.Adj (y 3) (f 5) := (adj_iff_of_nbrList6 h3 5).mpr (by decide)
  have n0_1 : ¬ G.Adj (y 0) (f 1) := (adj_iff_of_nbrList6 h0 1).not.mpr (by decide)
  have n0_3 : ¬ G.Adj (y 0) (f 3) := (adj_iff_of_nbrList6 h0 3).not.mpr (by decide)
  have n0_4 : ¬ G.Adj (y 0) (f 4) := (adj_iff_of_nbrList6 h0 4).not.mpr (by decide)
  have n0_5 : ¬ G.Adj (y 0) (f 5) := (adj_iff_of_nbrList6 h0 5).not.mpr (by decide)
  have n1_0 : ¬ G.Adj (y 1) (f 0) := (adj_iff_of_nbrList6 h1 0).not.mpr (by decide)
  have n1_2 : ¬ G.Adj (y 1) (f 2) := (adj_iff_of_nbrList6 h1 2).not.mpr (by decide)
  have n1_3 : ¬ G.Adj (y 1) (f 3) := (adj_iff_of_nbrList6 h1 3).not.mpr (by decide)
  have n1_5 : ¬ G.Adj (y 1) (f 5) := (adj_iff_of_nbrList6 h1 5).not.mpr (by decide)
  have n2_0 : ¬ G.Adj (y 2) (f 0) := (adj_iff_of_nbrList6 h2 0).not.mpr (by decide)
  have n2_2 : ¬ G.Adj (y 2) (f 2) := (adj_iff_of_nbrList6 h2 2).not.mpr (by decide)
  have n2_3 : ¬ G.Adj (y 2) (f 3) := (adj_iff_of_nbrList6 h2 3).not.mpr (by decide)
  have n2_5 : ¬ G.Adj (y 2) (f 5) := (adj_iff_of_nbrList6 h2 5).not.mpr (by decide)
  have n3_0 : ¬ G.Adj (y 3) (f 0) := (adj_iff_of_nbrList6 h3 0).not.mpr (by decide)
  have n3_1 : ¬ G.Adj (y 3) (f 1) := (adj_iff_of_nbrList6 h3 1).not.mpr (by decide)
  have n3_2 : ¬ G.Adj (y 3) (f 2) := (adj_iff_of_nbrList6 h3 2).not.mpr (by decide)
  have n3_4 : ¬ G.Adj (y 3) (f 4) := (adj_iff_of_nbrList6 h3 4).not.mpr (by decide)
  have h02_adj : G.Adj (f 0) (f 2) := by
    by_contra hn
    exact not_indep5_vtx hind (hy_inj.ne (by decide)) (hy_inj.ne (by decide))
      (y_ne_f (hy_out 1) 0) (y_ne_f (hy_out 1) 2)
      (hy_inj.ne (by decide)) (y_ne_f (hy_out 2) 0) (y_ne_f (hy_out 2) 2)
      (y_ne_f (hy_out 3) 0) (y_ne_f (hy_out 3) 2)
      (f.injective.ne (by decide))
      (hy_ind 1 2 (by decide)) (hy_ind 1 3 (by decide)) n1_0 n1_2
      (hy_ind 2 3 (by decide)) n2_0 n2_2 n3_0 n3_2 hn
  have h35_adj : G.Adj (f 3) (f 5) := by
    by_contra hn
    exact not_indep5_vtx hind (hy_inj.ne (by decide)) (hy_inj.ne (by decide))
      (y_ne_f (hy_out 0) 3) (y_ne_f (hy_out 0) 5)
      (hy_inj.ne (by decide)) (y_ne_f (hy_out 1) 3) (y_ne_f (hy_out 1) 5)
      (y_ne_f (hy_out 2) 3) (y_ne_f (hy_out 2) 5)
      (f.injective.ne (by decide))
      (hy_ind 0 1 (by decide)) (hy_ind 0 2 (by decide)) n0_3 n0_5
      (hy_ind 1 2 (by decide)) n1_3 n1_5 n2_3 n2_5 hn
  let XY : Finset V := Finset.univ.image f ∪ Finset.univ.image y
  have hsub0 : G.neighborFinset (y 0) ∩ XY ⊆ {f 0, f 2} := fun z hz ↦ by
    rcases Finset.mem_inter.mp hz with ⟨hzn, hzXY⟩
    have hadj := (G.mem_neighborFinset (y 0) z).mp hzn
    rcases Finset.mem_union.mp hzXY with hzf | hzy
    · rcases Finset.mem_image.mp hzf with ⟨i, _, rfl⟩
      have hi : i ∈ ([0, 2] : List (Fin 6)) := (adj_iff_of_nbrList6 h0 i).mp hadj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> simp
    · rcases Finset.mem_image.mp hzy with ⟨r, _, rfl⟩
      by_cases hr : r = 0
      · exact False.elim (G.loopless.irrefl _ (hr ▸ hadj))
      · exact False.elim (hy_ind 0 r (Ne.symm hr) hadj)
  have hpos0 : 0 < #(G.neighborFinset (y 0) \ XY) := by
    have hsp := Finset.sdiff_union_inter (G.neighborFinset (y 0)) XY
    have hle2 : #(G.neighborFinset (y 0) ∩ XY) ≤ 2 :=
      (Finset.card_le_card hsub0).trans Finset.card_le_two
    have hdeg0 := hdeg (y 0)
    rw [← G.card_neighborFinset_eq_degree, ← hsp] at hdeg0
    have hu := Finset.card_union_le (G.neighborFinset (y 0) \ XY) (G.neighborFinset (y 0) ∩ XY)
    omega
  obtain ⟨w, hw_sdiff⟩ := Finset.card_pos.mp hpos0
  rcases Finset.mem_sdiff.mp hw_sdiff with ⟨hwn, hwXY⟩
  have hwf : ∀ i, w ≠ f i := fun i e ↦ hwXY (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, e.symm⟩))
  have hwy : ∀ r, w ≠ y r := fun r e ↦ hwXY (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, e.symm⟩))
  have hy0w : G.Adj (y 0) w := (G.mem_neighborFinset (y 0) w).mp hwn
  have nwf0 : ¬ G.Adj w (f 0) := fun ha ↦
    not_c7 hcyc (v₀ := f 0) (v₁ := w) (v₂ := y 0) (v₃ := f 2)
      (v₄ := f 3) (v₅ := f 4) (v₆ := f 5)
      (f_ne_y (hy_out 0) 0) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (f.injective.ne (by decide)) (hwf 2) (hwf 3) (hwf 4) (hwf 5)
      (y_ne_f (hy_out 0) 3) (y_ne_f (hy_out 0) 4) (y_ne_f (hy_out 0) 5)
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      ha.symm hy0w.symm hy0_2 (cyc6_step f 2) (cyc6_step f 3) (cyc6_step f 4) (cyc6_step f 5)
  have nwy2 : ¬ G.Adj w (y 2) := fun ha ↦
    not_c7 hcyc (v₀ := f 0) (v₁ := y 0) (v₂ := w) (v₃ := y 2)
      (v₄ := f 4) (v₅ := f 3) (v₆ := f 5)
      (hwf 0).symm (f_ne_y (hy_out 2) 0) (f.injective.ne (by decide))
      (f.injective.ne (by decide)) (hy_inj.ne (by decide)) (y_ne_f (hy_out 0) 4)
      (y_ne_f (hy_out 0) 3) (y_ne_f (hy_out 0) 5) (hwf 4) (hwf 3) (hwf 5)
      (y_ne_f (hy_out 2) 3) (y_ne_f (hy_out 2) 5) (f.injective.ne (by decide))
      hy0_0.symm hy0w ha hy2_4 (cyc6_step f 3).symm h35_adj (cyc6_step f 5)
  have nwy3 : ¬ G.Adj w (y 3) := fun ha ↦
    not_c7 hcyc (v₀ := f 0) (v₁ := y 0) (v₂ := w) (v₃ := y 3)
      (v₄ := f 3) (v₅ := f 4) (v₆ := f 5)
      (hwf 0).symm (f_ne_y (hy_out 3) 0) (f.injective.ne (by decide))
      (f.injective.ne (by decide)) (hy_inj.ne (by decide)) (y_ne_f (hy_out 0) 3)
      (y_ne_f (hy_out 0) 4) (y_ne_f (hy_out 0) 5) (hwf 3) (hwf 4) (hwf 5)
      (y_ne_f (hy_out 3) 4) (y_ne_f (hy_out 3) 5) (f.injective.ne (by decide))
      hy0_0.symm hy0w ha hy3_3 (cyc6_step f 3) (cyc6_step f 4) (cyc6_step f 5)
  have hwy1 : G.Adj w (y 1) := by
    by_contra hnwy1
    exact not_indep5_vtx hind (hwf 0) (hwy 1) (hwy 2) (hwy 3)
      (f_ne_y (hy_out 1) 0) (f_ne_y (hy_out 2) 0)
      (f_ne_y (hy_out 3) 0) (hy_inj.ne (by decide)) (hy_inj.ne (by decide))
      (hy_inj.ne (by decide)) nwf0 hnwy1 nwy2 nwy3
      (fun h ↦ n1_0 h.symm) (fun h ↦ n2_0 h.symm) (fun h ↦ n3_0 h.symm)
      (hy_ind 1 2 (by decide)) (hy_ind 1 3 (by decide)) (hy_ind 2 3 (by decide))
  by_cases h03 : G.Adj (f 0) (f 3)
  · exact not_c7 hcyc (v₀ := y 0) (v₁ := w) (v₂ := y 1) (v₃ := f 1)
      (v₄ := f 2) (v₅ := f 3) (v₆ := f 0)
      (hy_inj.ne (by decide)) (y_ne_f (hy_out 0) 1) (y_ne_f (hy_out 0) 2)
      (y_ne_f (hy_out 0) 3) (hwf 1) (hwf 2) (hwf 3) (hwf 0)
      (y_ne_f (hy_out 1) 2) (y_ne_f (hy_out 1) 3) (y_ne_f (hy_out 1) 0)
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      hy0w hwy1 hy1_1 (cyc6_step f 1) (cyc6_step f 2) h03.symm hy0_0.symm
  · have hn13 : ¬ G.Adj (f 1) (f 3) := fun ha ↦
      not_c7 hcyc (v₀ := f 0) (v₁ := y 0) (v₂ := f 2) (v₃ := f 1)
        (v₄ := f 3) (v₅ := y 3) (v₆ := f 5)
        (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
        (f_ne_y (hy_out 3) 0) (y_ne_f (hy_out 0) 1) (y_ne_f (hy_out 0) 3)
        (hy_inj.ne (by decide)) (y_ne_f (hy_out 0) 5) (f.injective.ne (by decide))
        (f_ne_y (hy_out 3) 2) (f.injective.ne (by decide))
        (f_ne_y (hy_out 3) 1) (f.injective.ne (by decide)) (f.injective.ne (by decide))
        hy0_0.symm hy0_2 (cyc6_step f 1).symm ha hy3_3.symm hy3_5 (cyc6_step f 5)
    have hn14 : ¬ G.Adj (f 1) (f 4) := fun ha ↦
      not_c7 hcyc (v₀ := f 0) (v₁ := y 0) (v₂ := f 2) (v₃ := f 3)
        (v₄ := f 5) (v₅ := f 4) (v₆ := f 1)
        (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
        (f.injective.ne (by decide)) (y_ne_f (hy_out 0) 3) (y_ne_f (hy_out 0) 5)
        (y_ne_f (hy_out 0) 4) (y_ne_f (hy_out 0) 1) (f.injective.ne (by decide))
        (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
        (f.injective.ne (by decide)) (f.injective.ne (by decide))
        hy0_0.symm hy0_2 (cyc6_step f 2) h35_adj (cyc6_step f 4).symm ha.symm (cyc6_step f 0).symm
    let C4 : Finset V := {f 2, f 4, f 5, y 3}
    have hsub3 : G.neighborFinset (f 3) ∩ XY ⊆ C4 := fun z hz ↦ by
      rcases Finset.mem_inter.mp hz with ⟨hzn, hzXY⟩
      have hadj := (G.mem_neighborFinset (f 3) z).mp hzn
      rcases Finset.mem_union.mp hzXY with hzf | hzy
      · rcases Finset.mem_image.mp hzf with ⟨i, _, rfl⟩
        fin_cases i
        · exact False.elim (h03 hadj.symm)
        · exact False.elim (hn13 hadj.symm)
        · simp [C4]
        · exact False.elim (G.loopless.irrefl _ hadj)
        · simp [C4]
        · simp [C4]
      · rcases Finset.mem_image.mp hzy with ⟨r, _, rfl⟩
        fin_cases r
        · exact False.elim (n0_3 hadj.symm)
        · exact False.elim (n1_3 hadj.symm)
        · exact False.elim (n2_3 hadj.symm)
        · simp [C4]
    have hC4_le : #C4 ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1)
    have hpos3 : 0 < #(G.neighborFinset (f 3) \ XY) := by
      have hsp := Finset.sdiff_union_inter (G.neighborFinset (f 3)) XY
      have hle4 : #(G.neighborFinset (f 3) ∩ XY) ≤ 4 := (Finset.card_le_card hsub3).trans hC4_le
      have hdeg3 := hdeg (f 3)
      rw [← G.card_neighborFinset_eq_degree, ← hsp] at hdeg3
      have hu := Finset.card_union_le (G.neighborFinset (f 3) \ XY) (G.neighborFinset (f 3) ∩ XY)
      omega
    obtain ⟨w', hw'_sdiff⟩ := Finset.card_pos.mp hpos3
    rcases Finset.mem_sdiff.mp hw'_sdiff with ⟨hw'n, hw'XY⟩
    have hw'f : ∀ i, w' ≠ f i := fun i e ↦ hw'XY (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, e.symm⟩))
    have hw'y : ∀ r, w' ≠ y r := fun r e ↦ hw'XY (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, e.symm⟩))
    have hf3w' : G.Adj (f 3) w' := (G.mem_neighborFinset (f 3) w').mp hw'n
    have nw'y0 : ¬ G.Adj w' (y 0) := fun ha ↦
      not_c7 hcyc (v₀ := f 0) (v₁ := f 5) (v₂ := f 4) (v₃ := f 3)
        (v₄ := w') (v₅ := y 0) (v₆ := f 2)
        (f.injective.ne (by decide)) (f.injective.ne (by decide)) (hw'f 0).symm
        (f_ne_y (hy_out 0) 0) (f.injective.ne (by decide)) (hw'f 5).symm
        (f_ne_y (hy_out 0) 5) (f.injective.ne (by decide)) (hw'f 4).symm
        (f_ne_y (hy_out 0) 4) (f.injective.ne (by decide))
        (f_ne_y (hy_out 0) 3) (f.injective.ne (by decide)) (hw'f 2)
        (cyc6_step f 5).symm (cyc6_step f 4).symm (cyc6_step f 3).symm hf3w' ha hy0_2 h02_adj.symm
    have nw'y3 : ¬ G.Adj w' (y 3) := fun ha ↦
      not_c7 hcyc (v₀ := f 0) (v₁ := y 0) (v₂ := f 2) (v₃ := f 3)
        (v₄ := w') (v₅ := y 3) (v₆ := f 5)
        (f.injective.ne (by decide)) (f.injective.ne (by decide)) (hw'f 0).symm
        (f_ne_y (hy_out 3) 0) (y_ne_f (hy_out 0) 3) (hw'y 0).symm
        (hy_inj.ne (by decide)) (y_ne_f (hy_out 0) 5) (hw'f 2).symm
        (f_ne_y (hy_out 3) 2) (f.injective.ne (by decide))
        (f_ne_y (hy_out 3) 3) (f.injective.ne (by decide)) (hw'f 5)
        hy0_0.symm hy0_2 (cyc6_step f 2) hf3w' ha hy3_5 (cyc6_step f 5)
    have nw'f1 : ¬ G.Adj w' (f 1) := fun ha ↦
      not_c7 hcyc (v₀ := f 0) (v₁ := y 0) (v₂ := f 2) (v₃ := f 1)
        (v₄ := w') (v₅ := f 3) (v₆ := f 5)
        (f.injective.ne (by decide)) (f.injective.ne (by decide)) (hw'f 0).symm
        (f.injective.ne (by decide)) (y_ne_f (hy_out 0) 1) (hw'y 0).symm
        (y_ne_f (hy_out 0) 3) (y_ne_f (hy_out 0) 5) (hw'f 2).symm
        (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
        (f.injective.ne (by decide)) (hw'f 5)
        hy0_0.symm hy0_2 (cyc6_step f 1).symm ha.symm hf3w'.symm h35_adj (cyc6_step f 5)
    have nw'f4 : ¬ G.Adj w' (f 4) := fun ha ↦
      not_c7 hcyc (v₀ := f 0) (v₁ := y 0) (v₂ := f 2) (v₃ := f 3)
        (v₄ := w') (v₅ := f 4) (v₆ := f 5)
        (f.injective.ne (by decide)) (f.injective.ne (by decide)) (hw'f 0).symm
        (f.injective.ne (by decide)) (y_ne_f (hy_out 0) 3) (hw'y 0).symm
        (y_ne_f (hy_out 0) 4) (y_ne_f (hy_out 0) 5) (hw'f 2).symm
        (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
        (f.injective.ne (by decide)) (hw'f 5)
        hy0_0.symm hy0_2 (cyc6_step f 2) hf3w' ha (cyc6_step f 4) (cyc6_step f 5)
    exact not_indep5_vtx hind (hw'y 0) (hw'y 3) (hw'f 1) (hw'f 4)
      (hy_inj.ne (by decide)) (y_ne_f (hy_out 0) 1) (y_ne_f (hy_out 0) 4)
      (y_ne_f (hy_out 3) 1) (y_ne_f (hy_out 3) 4) (f.injective.ne (by decide))
      nw'y0 nw'y3 nw'f1 nw'f4 (hy_ind 0 3 (by decide)) n0_1 n0_4 n3_1 n3_4 hn14

private lemma exists_4K6_twentyfour {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 24) (hcyc : (cycleGraph 7).Free G) (hind : G.IndepSetFree 5) :
    ContainsDisjointCliques G 4 6 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hmin : 5 ≤ G.minDegree := by
    have h1 := lemma1 (m := 7) (n := 5) (by omega) (by omega) hcyc hind
    rw [hcard, show 5 - 1 = 4 from rfl, edgeRamseyNumber₂_cycleGraph_top_four (by omega)] at h1
    omega
  have hdeg : ∀ v, 5 ≤ G.degree v := fun v ↦ hmin.trans (G.minDegree_le_degree v)
  have hhas_c6 : Nonempty (Copy (cycleGraph 6) G) := by
    by_contra hc6_free
    have hlt := lt_edgeRamseyNumber₂_of_cycleGraph_free_indepSetFree hc6_free hind
    rw [Nat.card_eq_fintype_card, hcard, edgeRamseyNumber₂_cycleGraph_six_top_five] at hlt
    omega
  obtain ⟨f⟩ := hhas_c6
  refine containsDisjointCliques_4_of_cycle_pred_indepSetFree_four (n := 7) (by omega) hcard
    hcyc hind f fun T hT ↦ ?_
  let e : Fin 4 ≃ T := (Fintype.equivFinOfCardEq (by simp [hT.card_eq])).symm
  let y : Fin 4 → V := fun r ↦ (e r).1.1
  have hy_out : ∀ r, y r ∉ Set.range f := fun r ↦ (e r).1.2
  have hy_inj : Function.Injective y := fun a b h ↦ e.injective (Subtype.ext (Subtype.ext h))
  have hy_ind : ∀ a b, a ≠ b → ¬ G.Adj (y a) (y b) := fun a b hab hadj ↦
    hT.isIndepSet (e a).2 (e b).2 (fun h ↦ hab (e.injective (Subtype.ext h))) hadj
  have hle2 : ∀ r, (nbrList f (y r)).length ≤ 2 := fun r ↦ by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 3 r
    have h3 := hle2_of_c6_deg5_at3 hcyc hind hdeg f (fun i ↦ y (σ i))
      (fun i ↦ hy_out (σ i)) (hy_inj.comp σ.injective)
      (fun a b hab ↦ hy_ind _ _ (σ.injective.ne hab))
    simpa [σ] using h3
  obtain ⟨f', y', _, hy'_out, hy'_inj, hy'_ind, h0, h1, h2, h3⟩ :=
    classify_i4_outside_c6_le2 hcyc hind f y hy_out hy_inj hy_ind hle2
  exact refute_fig11 hcyc hind hdeg f' y' hy'_out hy'_inj hy'_ind h0 h1 h2 h3

private lemma ramsey_k5_and_4K_ind (d : ℕ) :
    edgeRamseyNumber₂ (cycleGraph (d + 7)) (⊤ : SimpleGraph (Fin 5)) = 4 * (d + 7) - 3 ∧
      (∀ {G : SimpleGraph (Fin (4 * ((d + 7) - 1)))},
        (cycleGraph (d + 7)).Free G → G.IndepSetFree 5 →
        ContainsDisjointCliques G 4 ((d + 7) - 1)) := by
  induction d with
  | zero =>
    have h4K : ∀ {G : SimpleGraph (Fin (4 * (7 - 1)))},
        (cycleGraph 7).Free G → G.IndepSetFree 5 → ContainsDisjointCliques G 4 (7 - 1) :=
      fun hcyc hind ↦ exists_4K6_twentyfour (by simp) hcyc hind
    exact ⟨le_antisymm (ramsey_k5_upper_of_4K (by omega) h4K)
      (four_mul_sub_three_le_edgeRamseyNumber₂_cycleGraph_top_five (n := 7) (by omega)), h4K⟩
  | succ d ih =>
    have h4K : ∀ {G : SimpleGraph (Fin (4 * ((d + 8) - 1)))},
        (cycleGraph (d + 8)).Free G → G.IndepSetFree 5 →
        ContainsDisjointCliques G 4 ((d + 8) - 1) := fun {G} hcyc hind ↦ by
      have hhas : Nonempty (Copy (cycleGraph (d + 7)) G) := by
        by_contra hfree
        have hlt := lt_edgeRamseyNumber₂_of_cycleGraph_free_indepSetFree hfree hind
        rw [Nat.card_eq_fintype_card, Fintype.card_fin, ih.1] at hlt
        omega
      obtain ⟨f⟩ := hhas
      exact containsDisjointCliques_4_of_cycle_pred_indepSetFree_four (n := d + 8) (by omega)
        (by simp) hcyc hind f (indepSetFree_four_outside_cycle_of_eight_le (by omega) hcyc hind f)
    exact ⟨le_antisymm (ramsey_k5_upper_of_4K (by omega) h4K)
      (four_mul_sub_three_le_edgeRamseyNumber₂_cycleGraph_top_five (n := d + 8) (by omega)), h4K⟩

/-- Lemma 8: for every `n ≥ 7`, any `(C_n, I_5)`-free graph on `4 * (n - 1)`
vertices contains four pairwise vertex-disjoint copies of `K_{n-1}`. -/
theorem lemma8 {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ} (hn : 7 ≤ n)
    (hcard : Fintype.card V = 4 * (n - 1)) (hcyc : (cycleGraph n).Free G)
    (hind : G.IndepSetFree 5) :
    ContainsDisjointCliques G 4 (n - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 7 := ⟨n - 7, by omega⟩
  let e : V ≃ Fin (4 * ((d + 7) - 1)) := Fintype.equivOfCardEq (by simp [hcard])
  have hcyc' : (cycleGraph (d + 7)).Free (G.map e.toEmbedding) :=
    fun ⟨f⟩ ↦ hcyc ⟨(Iso.map e G).symm.toEmbedding.toCopy.comp f⟩
  have hind' : (G.map e.toEmbedding).IndepSetFree 5 := fun S hS ↦ by
    refine hind (S.map e.symm.toEmbedding) ⟨fun a ha b hb hab hadj ↦ ?_, by simp [hS.card_eq]⟩
    rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
    exact hS.isIndepSet ha' hb' (fun h ↦ hab (congrArg e.symm h))
      ((Iso.map e G).symm.map_adj_iff.mp hadj)
  exact (containsDisjointCliques_iff_of_iso (Iso.map e G) 4 ((d + 7) - 1)).mpr
    ((ramsey_k5_and_4K_ind d).2 hcyc' hind')

/-- Exact Ramsey number $r(C_n, K_5) = 4n - 3$ for all `n ≥ 5`. -/
theorem edgeRamseyNumber₂_cycleGraph_top_five {n : ℕ} (hn : 5 ≤ n) :
    edgeRamseyNumber₂ (cycleGraph n) (⊤ : SimpleGraph (Fin 5)) = 4 * n - 3 := by
  rcases (by omega : n = 5 ∨ n = 6 ∨ 7 ≤ n) with rfl | rfl | hn7
  · simpa using edgeRamseyNumber₂_cycleGraph_five_top_five
  · simpa using edgeRamseyNumber₂_cycleGraph_six_top_five
  · obtain ⟨d, rfl⟩ : ∃ d, n = d + 7 := ⟨n - 7, by omega⟩
    exact (ramsey_k5_and_4K_ind d).1

/-- Unified `(C_n, I_5)`-free $4K_{n-1}$ containment theorem for all `n ≥ 5` (combining Lemmas
6, 7, and 8). -/
theorem containsDisjointCliques_four_of_cycleGraph_free_indepSetFree_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (hn : 5 ≤ n) (hcard : Fintype.card V = 4 * (n - 1))
    (hcyc : (cycleGraph n).Free G) (hind : G.IndepSetFree 5) :
    ContainsDisjointCliques G 4 (n - 1) := by
  rcases (by omega : n = 5 ∨ n = 6 ∨ 7 ≤ n) with rfl | rfl | hn7
  · exact lemma6 hcard hcyc hind
  · exact lemma7 hcard hcyc hind
  · exact lemma8 hn7 hcard hcyc hind

end

end Papers.arxiv_1901_04802
