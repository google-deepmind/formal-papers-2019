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

public import Papers.arxiv_1901_04802.C5Ramsey
public import Papers.arxiv_1901_04802.Defs
public import Papers.arxiv_1901_04802.Lemma5

/-!
# Classification of $(C_5, K_4)$-Avoiding Graphs on 11 and 12 Vertices

Formalizes the complete isomorphism classifications of $(C_5, I_4)$-free graphs on $11$ and $12$
vertices from Jayawardene (`arXiv:1901.04802`):

- `lemma2` (Figure 1, ): every $(C_5, I_4)$-free graph on $11$ vertices is isomorphic
  to one of the $19$ graphs `R11 k` (`k : Fin 19`).
- `lemma3` (Figure 2, ): every $(C_5, I_4)$-free graph on $12$ vertices is isomorphic
  to one of the $6$ graphs `R12 k` (`k : Fin 6`).
-/

namespace Papers.arxiv_1901_04802

open SimpleGraph
open scoped Finset Papers.arxiv_1901_04802

public section

/-! ### 1. Enumeration and Block-Isomorphism Helpers -/

private lemma exists_enum_any {V : Type*} {m : ℕ} {S : Finset V} (hS : #S = m) :
    ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, f i ∈ S :=
  let e := S.equivFinOfCardEq hS
  ⟨Subtype.val ∘ e.symm, Subtype.val_injective.comp e.symm.injective, fun i ↦ (e.symm i).2⟩

private lemma exists_enum_one {V : Type*} {m : ℕ} {S : Finset V} (hS : #S = m) (i₀ : Fin m)
    {x : V} (hx : x ∈ S) :
    ∃ f : Fin m → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧ f i₀ = x :=
  let e := S.equivFinOfCardEq hS; let σ := Equiv.swap i₀ (e ⟨x, hx⟩)
  ⟨Subtype.val ∘ e.symm ∘ σ, Subtype.val_injective.comp (e.symm.injective.comp σ.injective),
    fun i ↦ (e.symm (σ i)).2, by simp [σ]⟩

private lemma exists_enum_two {V : Type*} {m : ℕ} {S : Finset V} (hS : #S = m)
    {i₀ i₁ : Fin m} (hi : i₀ ≠ i₁) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    ∃ f : Fin m → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧ f i₀ = x ∧ f i₁ = y := by
  obtain ⟨g, hgi, hgm, hg0⟩ := exists_enum_one hS i₀ hx
  have hbij : Function.Bijective fun i : Fin m ↦ (⟨g i, hgm i⟩ : S) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ hgi (congrArg Subtype.val h), by simp [hS]⟩
  obtain ⟨j, hj⟩ := hbij.surjective ⟨y, hy⟩; let σ := Equiv.swap i₁ j
  have h0j : i₀ ≠ j := fun h ↦ hxy (hg0 ▸ h ▸ congrArg Subtype.val hj)
  exact ⟨g ∘ σ, hgi.comp σ.injective, fun i ↦ hgm _,
    by simp only [Function.comp_apply, σ, Equiv.swap_apply_of_ne_of_ne hi h0j, hg0],
    by simp only [Function.comp_apply, σ, Equiv.swap_apply_left]; exact congrArg Subtype.val hj⟩

private lemma eq_zero_of_ne_one_two {V : Type*} {S : Finset V} (hS : #S = 3)
    {c : Fin 3 → V} (hci : Function.Injective c) (hcm : ∀ j, c j ∈ S)
    {z : V} (hz : z ∈ S) (h1 : z ≠ c 1) (h2 : z ≠ c 2) : z = c 0 := by
  have hbij : Function.Bijective fun j : Fin 3 ↦ (⟨c j, hcm j⟩ : S) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ hci (congrArg Subtype.val h), by simp [hS]⟩
  obtain ⟨j, hj⟩ := hbij.surjective ⟨z, hz⟩
  have hzc : z = c j := (congrArg Subtype.val hj).symm
  fin_cases j; exacts [hzc, absurd hzc h1, absurd hzc h2]

private lemma disj_ne {α : Type*} {A B : Finset α} (h : Disjoint A B) {x y : α}
    (hx : x ∈ A) (hy : y ∈ B) : x ≠ y := fun heq ↦ Finset.disjoint_left.mp h hx (heq ▸ hy)

private lemma finset_card_one_mem {V : Type*} {S C : Finset V} (hsub : S ⊆ C) (h : #S = 1) :
    ∃ z ∈ C, S = {z} :=
  let ⟨z, hz⟩ := Finset.card_eq_one.mp h; ⟨z, hsub (hz ▸ Finset.mem_singleton_self z), hz⟩

private lemma finset_card_two_mem {V : Type*} [DecidableEq V] {S C : Finset V}
    (hsub : S ⊆ C) (h : #S = 2) : ∃ z₁ ∈ C, ∃ z₂ ∈ C, z₁ ≠ z₂ ∧ S = {z₁, z₂} :=
  let ⟨z₁, z₂, hne, hz⟩ := Finset.card_eq_two.mp h
  ⟨z₁, hsub (hz ▸ Finset.mem_insert_self _ _),
    z₂, hsub (hz ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hne, hz⟩

private lemma exists_third_in_finset {V : Type*} {C : Finset V} {c₁ c₂ : V}
    (hC : 3 ≤ #C) (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (hne : c₁ ≠ c₂) :
    ∃ c₃ ∈ C, c₃ ≠ c₁ ∧ c₃ ≠ c₂ := by
  classical
  obtain ⟨c₃, hc₃⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hc₂⟩),
      Finset.card_erase_of_mem hc₁]; omega : 0 < #((C.erase c₁).erase c₂))
  have h1 := Finset.mem_erase.mp hc₃; have h2 := Finset.mem_erase.mp h1.2
  exact ⟨c₃, h2.2, h2.1, h1.1⟩

private lemma c_mem_empty {V : Type*} {S : Finset V} (hS : S = ∅) (c : Fin 3 → V) (j : Fin 3) :
    c j ∈ S ↔ (![false, false, false] : Fin 3 → Bool) j = true := by fin_cases j <;> simp [hS]

private lemma c_mem_all {V : Type*} {S C : Finset V} (hS : S = C) {c : Fin 3 → V}
    (hcm : ∀ j, c j ∈ C) (j : Fin 3) :
    c j ∈ S ↔ (![true, true, true] : Fin 3 → Bool) j = true := by fin_cases j <;> simp [hS, hcm]

private lemma c_mem_pair {V : Type*} [DecidableEq V] {S : Finset V} {z₁ z₂ : V}
    (hS : S = {z₁, z₂}) {c : Fin 3 → V} (hci : Function.Injective c)
    (h1 : c 1 = z₁) (h2 : c 2 = z₂) (j : Fin 3) :
    c j ∈ S ↔ (![false, true, true] : Fin 3 → Bool) j = true := by
  rw [hS, Finset.mem_insert, Finset.mem_singleton, ← h1, ← h2, hci.eq_iff, hci.eq_iff]
  fin_cases j <;> decide

private lemma c_mem_singleton {V : Type*} {S : Finset V} {z : V} (hS : S = {z})
    {c : Fin 3 → V} (hci : Function.Injective c) {j₀ : Fin 3} (hj : c j₀ = z)
    (s : Fin 3 → Bool) (hs : ∀ j, s j = true ↔ j = j₀) (j : Fin 3) :
    c j ∈ S ↔ s j = true := by rw [hS, Finset.mem_singleton, ← hj, hci.eq_iff, hs]

private def starMask (t : Fin 3) : Fin 3 → Bool :=
  if t = 0 then ![false, false, true]
  else if t = 1 then ![false, true, true] else ![true, true, true]

private lemma star_fin3_enum {V : Type*} {C S : Finset V} (hC : #C = 3) (hS : S ⊆ C)
    (hSne : S.Nonempty) :
    ∃ (t : Fin 3) (c : Fin 3 → V), Function.Injective c ∧ (∀ j, c j ∈ C) ∧
      ∀ j, c j ∈ S ↔ starMask t j = true := by
  classical
  have hle : #S ≤ 3 := (Finset.card_le_card hS).trans hC.le
  have hpos : 0 < #S := Finset.card_pos.mpr hSne
  rcases (by omega : #S = 1 ∨ #S = 2 ∨ #S = 3) with h1 | h2 | h3
  · obtain ⟨z, hzC, hSeq⟩ := finset_card_one_mem hS h1
    obtain ⟨c, hci, hcm, hc2⟩ := exists_enum_one hC 2 hzC
    exact ⟨0, c, hci, hcm, c_mem_singleton hSeq hci hc2 _ (by decide)⟩
  · obtain ⟨z₁, hz₁, z₂, hz₂, hne, hSeq⟩ := finset_card_two_mem hS h2
    obtain ⟨c, hci, hcm, hc1, hc2⟩ := exists_enum_two hC (by decide : (1 : Fin 3) ≠ 2) hz₁ hz₂ hne
    exact ⟨1, c, hci, hcm, c_mem_pair hSeq hci hc1 hc2⟩
  · obtain ⟨c, hci, hcm⟩ := exists_enum_any hC
    exact ⟨2, c, hci, hcm, c_mem_all (Finset.eq_of_subset_of_card_le hS (by omega)) hcm⟩

private def pack3Blocks {V : Type*} {m : ℕ} (a b : Fin 4 → V) (c : Fin m → V)
    (i : Fin (8 + m)) : V :=
  if h0 : i.val < 4 then a ⟨i.val, h0⟩
  else if h1 : i.val < 8 then b ⟨i.val - 4, by omega⟩ else c ⟨i.val - 8, by omega⟩

private lemma iso_three_blocks {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (hm : m ≤ 4) (hcard : Fintype.card V = 8 + m) {A B C : Finset V}
    (hA : G.IsNClique 4 A) (hB : G.IsNClique 4 B) (hC : G.IsNClique m C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    {a b : Fin 4 → V} {c : Fin m → V} (hai : Function.Injective a)
    (hbi : Function.Injective b) (hci : Function.Injective c)
    (ham : ∀ i, a i ∈ A) (hbm : ∀ i, b i ∈ B) (hc_mem : ∀ i, c i ∈ C)
    {R : SimpleGraph (Fin (8 + m))} (cross : Fin (8 + m) → Fin (8 + m) → Bool)
    (hR : ∀ p q, R.Adj p q ↔ (p ≠ q ∧ p.val / 4 = q.val / 4) ∨ cross p q = true)
    (hdiag : ∀ p q, p.val / 4 = q.val / 4 → cross p q = false)
    (h01 : ∀ p q : Fin 4,
      cross ⟨p.val, by omega⟩ ⟨4 + q.val, by omega⟩ = true ↔ G.Adj (a p) (b q))
    (h02 : ∀ p : Fin 4, ∀ q : Fin m,
      cross ⟨p.val, by omega⟩ ⟨8 + q.val, by omega⟩ = true ↔ G.Adj (a p) (c q))
    (h12 : ∀ p : Fin 4, ∀ q : Fin m,
      cross ⟨4 + p.val, by omega⟩ ⟨8 + q.val, by omega⟩ = true ↔ G.Adj (b p) (c q)) :
    Nonempty (G ≃g R) := by
  let f := pack3Blocks a b c
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    dsimp only [f, pack3Blocks] at hij; split_ifs at hij
    all_goals (first
      | exact Fin.ext (by have := congrArg Fin.val (hai hij); simp at this; omega)
      | exact Fin.ext (by have := congrArg Fin.val (hbi hij); simp at this; omega)
      | exact Fin.ext (by have := congrArg Fin.val (hci hij); simp at this; omega)
      | exact absurd hij (disj_ne hAB (ham _) (hbm _))
      | exact absurd hij.symm (disj_ne hAB (ham _) (hbm _))
      | exact absurd hij (disj_ne hAC (ham _) (hc_mem _))
      | exact absurd hij.symm (disj_ne hAC (ham _) (hc_mem _))
      | exact absurd hij (disj_ne hBC (hbm _) (hc_mem _))
      | exact absurd hij.symm (disj_ne hBC (hbm _) (hc_mem _)))
  let e : Fin (8 + m) ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcard]⟩)
  refine ⟨Iso.symm ⟨e, fun {i j} ↦ ?_⟩⟩
  rw [iff_comm]; change R.Adj i j ↔ G.Adj (f i) (f j)
  suffices h : ∀ p q : Fin (8 + m), p.val / 4 ≤ q.val / 4 → (R.Adj p q ↔ G.Adj (f p) (f q)) by
    rcases le_or_gt (i.val / 4) (j.val / 4) with hle | hgt
    exacts [h i j hle, (R.adj_comm _ _).trans ((h j i hgt.le).trans (G.adj_comm _ _))]
  intro p q hpq; rw [hR]
  have hf0 (r : Fin (8 + m)) (hr : r.val < 4) : f r = a ⟨r.val, hr⟩ := by
    simp only [f, pack3Blocks, hr, dite_true]
  have hf1 (r : Fin (8 + m)) (h0 : ¬ r.val < 4) (hr : r.val < 8) :
      f r = b ⟨r.val - 4, by omega⟩ := by
    simp only [f, pack3Blocks, h0, hr, dite_true, dite_false]
  have hf2 (r : Fin (8 + m)) (h0 : ¬ r.val < 4) (h1 : ¬ r.val < 8) :
      f r = c ⟨r.val - 8, by omega⟩ := by simp only [f, pack3Blocks, h0, h1, dite_false]
  have hsame : ∀ {S : Finset V}, G.IsClique (S : Set V) → f p ∈ S → f q ∈ S →
      p.val / 4 = q.val / 4 →
      ((p ≠ q ∧ p.val / 4 = q.val / 4) ∨ cross p q = true ↔ G.Adj (f p) (f q)) :=
    fun hS hp fq hpqd ↦ by
      rw [hdiag p q hpqd]
      exact ⟨fun h ↦ hS hp fq (hf_inj.ne (h.resolve_right Bool.false_ne_true).1),
        fun hadj ↦ Or.inl ⟨fun h ↦ G.ne_of_adj hadj (by rw [h]), hpqd⟩⟩
  have hk : ∀ {u v : V}, p.val / 4 ≠ q.val / 4 → (cross p q = true ↔ G.Adj u v) →
      ((p ≠ q ∧ p.val / 4 = q.val / 4) ∨ cross p q = true ↔ G.Adj u v) :=
    fun hnd hc ↦ ⟨fun h ↦ hc.mp (h.resolve_left fun h1 ↦ hnd h1.2), fun h ↦ Or.inr (hc.mpr h)⟩
  rcases (by omega : p.val < 4 ∨ (4 ≤ p.val ∧ p.val < 8) ∨ 8 ≤ p.val) with hp0 | hp1 | hp2 <;>
    rcases (by omega : q.val < 4 ∨ (4 ≤ q.val ∧ q.val < 8) ∨ 8 ≤ q.val) with hq0 | hq1 | hq2 <;>
    try omega
  · exact hsame hA.isClique (hf0 p hp0 ▸ ham _) (hf0 q hq0 ▸ ham _) (by omega)
  · rw [hf0 p hp0, hf1 q (by omega) hq1.2]
    exact hk (by omega) (by convert h01 ⟨p.val, hp0⟩ ⟨q.val - 4, by omega⟩; dsimp; omega)
  · rw [hf0 p hp0, hf2 q (by omega) (by omega)]
    exact hk (by omega) (by convert h02 ⟨p.val, hp0⟩ ⟨q.val - 8, by omega⟩; dsimp; omega)
  · exact hsame hB.isClique (hf1 p (by omega) hp1.2 ▸ hbm _)
      (hf1 q (by omega) hq1.2 ▸ hbm _) (by omega)
  · rw [hf1 p (by omega) hp1.2, hf2 q (by omega) (by omega)]
    exact hk (by omega)
      (by convert h12 ⟨p.val - 4, by omega⟩ ⟨q.val - 8, by omega⟩ <;> (dsimp; omega))
  · exact hsame hC.isClique (hf2 p (by omega) (by omega) ▸ hc_mem _)
      (hf2 q (by omega) (by omega) ▸ hc_mem _) (by omega)

private lemma cross_edge_iff_of_adj {V : Type*} {G : SimpleGraph V}
    (hcyc : (cycleGraph 5).Free G) {A B : Finset V} (hA : G.IsNClique 4 A)
    (hB : G.IsNClique 4 B) (hAB : Disjoint A B) {a b : Fin 4 → V}
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (ha_mem : ∀ i, a i ∈ A) (hb_mem : ∀ i, b i ∈ B) {i₀ j₀ : Fin 4}
    (hadj : G.Adj (a i₀) (b j₀)) (i j : Fin 4) :
    G.Adj (a i) (b j) ↔ true = true ∧ i = i₀ ∧ j = j₀ :=
  ⟨fun h ↦ by
    obtain ⟨h1, h2⟩ := clique_pair_cross_edge_unique (n := 5) (by omega) hcyc hA hB hAB
      (ha_mem i) (ha_mem i₀) (hb_mem j) (hb_mem j₀) h hadj
    exact ⟨rfl, ha_inj h1, hb_inj h2⟩, fun ⟨_, hi, hj⟩ ↦ hi ▸ hj ▸ hadj⟩

private lemma cross_edge_iff_false {V : Type*} {G : SimpleGraph V}
    {A B : Finset V} {a b : Fin 4 → V} (ha_mem : ∀ i, a i ∈ A) (hb_mem : ∀ i, b i ∈ B)
    (hno : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) (i j : Fin 4) :
    G.Adj (a i) (b j) ↔ false = true ∧ i = (0 : Fin 4) ∧ j = (0 : Fin 4) :=
  ⟨fun h ↦ False.elim (hno _ (ha_mem i) _ (hb_mem j) h), fun ⟨h, _⟩ ↦ by cases h⟩

/-! ### 2. Classification of 11-Vertex $(C_5, I_4)$-Free Graphs (`lemma2`) -/

private def crossBool11 (ab : Bool) (x₀ y₀ u₀ : Fin 4) (s₀ : Fin 3 → Bool)
    (v₀ : Fin 4) (s₁ : Fin 3 → Bool) (i j : Fin 11) : Bool :=
  if i.val / 4 = 0 ∧ j.val / 4 = 1 then ab && decide (i.val = x₀.val ∧ j.val = 4 + y₀.val)
  else if i.val / 4 = 1 ∧ j.val / 4 = 0 then ab && decide (j.val = x₀.val ∧ i.val = 4 + y₀.val)
  else if i.val / 4 = 0 ∧ j.val / 4 = 2 then decide (i.val = u₀.val) && s₀ ⟨j.val - 8, by omega⟩
  else if i.val / 4 = 2 ∧ j.val / 4 = 0 then decide (j.val = u₀.val) && s₀ ⟨i.val - 8, by omega⟩
  else if i.val / 4 = 1 ∧ j.val / 4 = 2 then
    decide (i.val = 4 + v₀.val) && s₁ ⟨j.val - 8, by omega⟩
  else if i.val / 4 = 2 ∧ j.val / 4 = 1 then
    decide (j.val = 4 + v₀.val) && s₁ ⟨i.val - 8, by omega⟩
  else false

private def r11Cross (k : Fin 19) : Fin 11 → Fin 11 → Bool :=
  match k.val with
  | 0  => crossBool11 false 0 0 1 ![true, false, false] 0 ![false, true, true]
  | 1  => crossBool11 false 0 0 1 ![false, true, false] 0 ![false, false, true]
  | 2  => crossBool11 false 0 0 1 ![false, false, true] 0 ![false, false, true]
  | 3  => crossBool11 true  1 1 0 ![false, false, false] 0 ![false, false, false]
  | 4  => crossBool11 true  1 0 1 ![false, false, true] 0 ![false, false, true]
  | 5  => crossBool11 false 0 0 0 ![false, false, false] 0 ![false, true, true]
  | 6  => crossBool11 false 0 0 1 ![false, true, true] 0 ![false, true, true]
  | 7  => crossBool11 false 0 0 1 ![false, false, true] 0 ![false, true, true]
  | 8  => crossBool11 true  1 1 0 ![false, false, false] 0 ![false, false, true]
  | 9  => crossBool11 true  1 1 0 ![false, false, false] 0 ![false, true, true]
  | 10 => crossBool11 true  1 1 0 ![false, true, false] 0 ![false, false, true]
  | 11 => crossBool11 true  1 1 1 ![false, true, true] 0 ![false, false, false]
  | 12 => crossBool11 false 0 0 0 ![false, false, false] 0 ![false, false, true]
  | 13 => crossBool11 true  1 1 1 ![false, false, true] 0 ![false, false, false]
  | 14 => crossBool11 false 0 0 0 ![false, false, false] 0 ![true, true, true]
  | 15 => crossBool11 true  1 1 1 ![true, true, true] 0 ![false, false, false]
  | 16 => crossBool11 true  1 1 0 ![false, false, false] 0 ![true, true, true]
  | 17 => crossBool11 true  1 1 0 ![true, false, false] 0 ![false, true, true]
  | _  => crossBool11 false 0 0 0 ![false, false, false] 0 ![false, false, false]

private lemma R11_adj_iff_r11Cross :
    ∀ k : Fin 19, ∀ i j : Fin 11,
      (R11 k).Adj i j ↔ (i ≠ j ∧ i.val / 4 = j.val / 4) ∨ r11Cross k i j = true := by decide

private lemma r11_case {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 11) {A B C : Finset V} (hA : G.IsNClique 4 A)
    (hB : G.IsNClique 4 B) (hC : G.IsNClique 3 C) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) {u₀ v₀ : V} (huc : ∀ a' ∈ A, ∀ z ∈ C, G.Adj a' z → a' = u₀)
    (hvc : ∀ b' ∈ B, ∀ z ∈ C, G.Adj b' z → b' = v₀) (k : Fin 19)
    {ab : Bool} {x₀' y₀' u₀' v₀' : Fin 4} {s₀ s₁ : Fin 3 → Bool}
    (hspec : r11Cross k = crossBool11 ab x₀' y₀' u₀' s₀ v₀' s₁) {a b : Fin 4 → V}
    {c : Fin 3 → V} (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hc_inj : Function.Injective c) (ha_mem : ∀ i, a i ∈ A) (hb_mem : ∀ i, b i ∈ B)
    (hc_mem : ∀ j, c j ∈ C)
    (hab : ∀ i j : Fin 4, G.Adj (a i) (b j) ↔ ab = true ∧ i = x₀' ∧ j = y₀')
    (hau : C.filter (G.Adj u₀ ·) = ∅ ∨ a u₀' = u₀)
    (hbv : C.filter (G.Adj v₀ ·) = ∅ ∨ b v₀' = v₀)
    (hs0 : ∀ j : Fin 3, c j ∈ C.filter (G.Adj u₀ ·) ↔ s₀ j = true)
    (hs1 : ∀ j : Fin 3, c j ∈ C.filter (G.Adj v₀ ·) ↔ s₁ j = true) :
    Nonempty (G ≃g R11 k) := by
  have hstar : ∀ {K : Finset V} {f : Fin 4 → V} {i₀ : Fin 4} (u : V) (s : Fin 3 → Bool),
      Function.Injective f → (∀ i, f i ∈ K) → (∀ x ∈ K, ∀ z ∈ C, G.Adj x z → x = u) →
      (C.filter (G.Adj u ·) = ∅ ∨ f i₀ = u) → (∀ j, c j ∈ C.filter (G.Adj u ·) ↔ s j = true) →
      ∀ i : Fin 4, ∀ j : Fin 3, G.Adj (f i) (c j) ↔ i = i₀ ∧ s j = true :=
    fun u s hf_inj hf_mem hku hfu hs i j ↦ by
      have hadj : G.Adj u (c j) ↔ s j = true := by
        rw [← hs j, Finset.mem_filter]; exact ⟨fun h ↦ ⟨hc_mem j, h⟩, fun ⟨_, h⟩ ↦ h⟩
      rcases hfu with hE | rfl
      · exact ⟨fun h ↦ absurd (hE ▸ Finset.mem_filter.mpr
          ⟨hc_mem j, hku _ (hf_mem i) _ (hc_mem j) h ▸ h⟩) (Finset.notMem_empty _),
          fun ⟨_, h⟩ ↦ absurd (hE ▸ Finset.mem_filter.mpr ⟨hc_mem j, hadj.mpr h⟩)
            (Finset.notMem_empty _)⟩
      · exact ⟨fun h ↦ let hi := hf_inj (hku _ (hf_mem i) _ (hc_mem j) h); ⟨hi, hadj.mp (hi ▸ h)⟩,
          fun ⟨hi, h⟩ ↦ hi ▸ hadj.mpr h⟩
  refine iso_three_blocks (by omega) hcard hA hB hC hAB hAC hBC ha_inj hb_inj hc_inj
    ha_mem hb_mem hc_mem (r11Cross k) (R11_adj_iff_r11Cross k) ?_ ?_ ?_ ?_ <;> rw [hspec]
  · intro p q hpq; dsimp only [crossBool11]; split_ifs <;> first | rfl | omega
  · intro p q; dsimp only [crossBool11]; split_ifs <;> (try omega); simp [hab, Fin.ext_iff]
  · intro p q; dsimp only [crossBool11]; split_ifs <;> (try omega)
    simp [hstar u₀ s₀ ha_inj ha_mem huc hau hs0, Fin.ext_iff]
  · intro p q; dsimp only [crossBool11]; split_ifs <;> (try omega)
    simp [hstar v₀ s₁ hb_inj hb_mem hvc hbv hs1, Fin.ext_iff]

private lemma clique_k3_cross_center {V : Type*} {G : SimpleGraph V}
    (hcyc : (cycleGraph 5).Free G) {K C : Finset V}
    (hK : G.IsNClique 4 K) (hC : G.IsNClique 3 C) (hKC : Disjoint K C) :
    ∃ u ∈ K, ∀ k ∈ K, ∀ c ∈ C, G.Adj k c → k = u := by
  classical
  by_cases hex : ∃ k ∈ K, ∃ c ∈ C, G.Adj k c
  · rcases hex with ⟨u, huK, c₀, hc₀C, huc₀⟩
    refine ⟨u, huK, fun k hkK c hcC hkc ↦ ?_⟩; by_contra hku
    have hc₀K := Finset.disjoint_right.mp hKC hc₀C; have hcK := Finset.disjoint_right.mp hKC hcC
    by_cases hcc₀ : c = c₀
    · subst hcc₀; exact hku (Finset.card_le_one.mp (remark1_single hcyc hK hcK)
        k (Finset.mem_filter.mpr ⟨hkK, hkc.symm⟩) u (Finset.mem_filter.mpr ⟨huK, huc₀.symm⟩))
    · exact hku (Finset.card_le_one.mp (remark1_adj_pair hcyc hK hcK hc₀K
        (hC.isClique hcC hc₀C hcc₀)) k (Finset.mem_filter.mpr ⟨hkK, Or.inl hkc.symm⟩)
        u (Finset.mem_filter.mpr ⟨huK, Or.inr huc₀.symm⟩))
  · obtain ⟨u, huK⟩ := Finset.card_pos.mp (by rw [hK.card_eq]; omega : 0 < #K)
    exact ⟨u, huK, fun k hkK c hcC hkc ↦ False.elim (hex ⟨k, hkK, c, hcC, hkc⟩)⟩

private lemma not_c5_two_two_in_C {V : Type*} {G : SimpleGraph V}
    (hcyc : (cycleGraph 5).Free G) {A B C : Finset V} (hC : G.IsNClique 3 C) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) {u₀ v₀ c₁ c₂ c₃ : V} (hu₀ : u₀ ∈ A)
    (hv₀ : v₀ ∈ B) (hc₁ : c₁ ∈ C) (hc₃ : c₃ ∈ C) (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hu1 : G.Adj u₀ c₁) (hu2 : G.Adj u₀ c₂) (hv2 : G.Adj v₀ c₂) (hv3 : G.Adj v₀ c₃) : False :=
  not_c5 hcyc (disj_ne hAC hu₀ hc₃) (disj_ne hAB hu₀ hv₀) (disj_ne hBC hv₀ hc₁).symm
    h12 h23.symm hu1 (hC.isClique hc₁ hc₃ h13) hv3.symm hv2 hu2.symm

private lemma r11_of_S0_empty {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 11) {A B C : Finset V} (hA : G.IsNClique 4 A)
    (hB : G.IsNClique 4 B) (hC : G.IsNClique 3 C) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) {u₀ v₀ : V} (huc : ∀ a' ∈ A, ∀ z ∈ C, G.Adj a' z → a' = u₀)
    (hvc : ∀ b' ∈ B, ∀ z ∈ C, G.Adj b' z → b' = v₀) {ab : Bool} {x₀' y₀' u₀' v₀' : Fin 4}
    (k₁ k₂ k₃ : Fin 19)
    (hk₁ : r11Cross k₁ =
      crossBool11 ab x₀' y₀' u₀' ![false, false, false] v₀' ![false, false, true])
    (hk₂ : r11Cross k₂ =
      crossBool11 ab x₀' y₀' u₀' ![false, false, false] v₀' ![false, true, true])
    (hk₃ : r11Cross k₃ =
      crossBool11 ab x₀' y₀' u₀' ![false, false, false] v₀' ![true, true, true])
    {a b : Fin 4 → V} (hai : Function.Injective a) (hbi : Function.Injective b)
    (ham : ∀ i, a i ∈ A) (hbm : ∀ i, b i ∈ B)
    (hab : ∀ i j : Fin 4, G.Adj (a i) (b j) ↔ ab = true ∧ i = x₀' ∧ j = y₀')
    (hS₀_e : C.filter (G.Adj u₀ ·) = ∅) (hbv : b v₀' = v₀)
    (hS₁_ne : (C.filter (G.Adj v₀ ·)).Nonempty) : ∃ k : Fin 19, Nonempty (G ≃g R11 k) := by
  obtain ⟨t, c, hci, hcm, hs⟩ := star_fin3_enum hC.card_eq (Finset.filter_subset _ C) hS₁_ne
  have go : ∀ {s} k, r11Cross k = crossBool11 ab x₀' y₀' u₀' ![false, false, false] v₀' s →
      (∀ j, c j ∈ C.filter (G.Adj v₀ ·) ↔ s j = true) →
      ∃ k : Fin 19, Nonempty (G ≃g R11 k) := fun k hk hs' ↦
    ⟨k, r11_case hcard hA hB hC hAB hAC hBC huc hvc k hk hai hbi hci ham hbm hcm hab
      (Or.inl hS₀_e) (Or.inr hbv) (c_mem_empty hS₀_e c) hs'⟩
  fin_cases t <;> dsimp [starMask] at hs
  exacts [go k₁ hk₁ hs, go k₂ hk₂ hs, go k₃ hk₃ hs]

private lemma lemma2_no_AB_ordered {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 11) (hcyc : (cycleGraph 5).Free G)
    {A B C : Finset V} (hA : G.IsNClique 4 A) (hB : G.IsNClique 4 B) (hC : G.IsNClique 3 C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hnoAB : ∀ a' ∈ A, ∀ b' ∈ B, ¬ G.Adj a' b') {u₀ v₀ : V} (hu₀A : u₀ ∈ A) (hv₀B : v₀ ∈ B)
    (huc : ∀ a' ∈ A, ∀ z ∈ C, G.Adj a' z → a' = u₀)
    (hvc : ∀ b' ∈ B, ∀ z ∈ C, G.Adj b' z → b' = v₀)
    (hle : #(C.filter (G.Adj u₀ ·)) ≤ #(C.filter (G.Adj v₀ ·))) :
    ∃ k : Fin 19, Nonempty (G ≃g R11 k) := by
  classical
  let S₀ := C.filter (G.Adj u₀ ·); let S₁ := C.filter (G.Adj v₀ ·); have hCc := hC.card_eq
  have hle' : #S₀ ≤ #S₁ := hle
  have hS₀_sub : S₀ ⊆ C := Finset.filter_subset _ C
  have hS₁_sub : S₁ ⊆ C := Finset.filter_subset _ C
  have hS₁_le : #S₁ ≤ 3 := (Finset.card_le_card hS₁_sub).trans hCc.le
  by_cases h0 : S₀ = ∅
  · obtain ⟨a, hai, ham, _⟩ := exists_enum_one hA.card_eq 0 hu₀A
    obtain ⟨b, hbi, hbm, hb0⟩ := exists_enum_one hB.card_eq 0 hv₀B
    by_cases h1 : S₁ = ∅
    · obtain ⟨c, hci, hcm⟩ := exists_enum_any hCc
      exact ⟨18, r11_case hcard hA hB hC hAB hAC hBC huc hvc 18 rfl hai hbi hci ham hbm hcm
        (cross_edge_iff_false ham hbm hnoAB) (Or.inl h0) (Or.inl h1)
        (c_mem_empty h0 c) (c_mem_empty h1 c)⟩
    · exact r11_of_S0_empty hcard hA hB hC hAB hAC hBC huc hvc 12 5 14 rfl rfl rfl hai hbi ham hbm
        (cross_edge_iff_false ham hbm hnoAB) h0 hb0 (Finset.nonempty_iff_ne_empty.mpr h1)
  · have h0_pos : 0 < #S₀ := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
    obtain ⟨a, hai, ham, ha1⟩ := exists_enum_one hA.card_eq 1 hu₀A
    obtain ⟨b, hbi, hbm, hb0⟩ := exists_enum_one hB.card_eq 0 hv₀B
    let go {s₀ s₁ : Fin 3 → Bool} (k : Fin 19)
        (hk : r11Cross k = crossBool11 false 0 0 1 s₀ 0 s₁) {c : Fin 3 → V}
        (hci : Function.Injective c) (hcm : ∀ j, c j ∈ C)
        (hs0 : ∀ j, c j ∈ S₀ ↔ s₀ j = true) (hs1 : ∀ j, c j ∈ S₁ ↔ s₁ j = true) :
        ∃ k : Fin 19, Nonempty (G ≃g R11 k) :=
      ⟨k, r11_case hcard hA hB hC hAB hAC hBC huc hvc k hk hai hbi hci ham hbm hcm
        (cross_edge_iff_false ham hbm hnoAB) (Or.inr ha1) (Or.inr hb0) hs0 hs1⟩
    rcases (by omega : #S₁ = 1 ∨ #S₁ = 2 ∨ #S₁ = 3) with h11 | h12 | h13
    · obtain ⟨c₂, hc₂C, hS₁_eq⟩ := finset_card_one_mem hS₁_sub h11
      obtain ⟨w, hwC, hS₀_eq⟩ := finset_card_one_mem hS₀_sub (by omega : #S₀ = 1)
      by_cases hwc : w = c₂
      · obtain ⟨c, hci, hcm, hc2⟩ := exists_enum_one hCc 2 hc₂C
        exact go 2 rfl hci hcm (c_mem_singleton (hS₀_eq.trans (hwc ▸ rfl)) hci hc2 _ (by decide))
          (c_mem_singleton hS₁_eq hci hc2 _ (by decide))
      · obtain ⟨c, hci, hcm, hc1, hc2⟩ :=
          exists_enum_two hCc (by decide : (1 : Fin 3) ≠ 2) hwC hc₂C hwc
        exact go 1 rfl hci hcm (c_mem_singleton hS₀_eq hci hc1 _ (by decide))
          (c_mem_singleton hS₁_eq hci hc2 _ (by decide))
    · obtain ⟨c₁, hc₁C, c₂, hc₂C, hc12, hS₁_eq⟩ := finset_card_two_mem hS₁_sub h12
      rcases (by omega : #S₀ = 1 ∨ #S₀ = 2) with h01 | h02
      · obtain ⟨w, hwC, hS₀_eq⟩ := finset_card_one_mem hS₀_sub h01
        by_cases hwin : w ∈ S₁
        · rw [hS₁_eq, Finset.mem_insert, Finset.mem_singleton] at hwin
          have go7 : ∀ z₁ z₂, z₁ ∈ C → z₂ ∈ C → z₁ ≠ z₂ → S₁ = {z₁, z₂} → w = z₂ →
              ∃ k : Fin 19, Nonempty (G ≃g R11 k) := fun z₁ z₂ hz₁ hz₂ hne hSeq hwz ↦ by
            obtain ⟨c, hci, hcm, hc1, hc2⟩ :=
              exists_enum_two hCc (by decide : (1 : Fin 3) ≠ 2) hz₁ hz₂ hne
            exact go 7 rfl hci hcm (c_mem_singleton hS₀_eq hci (hwz ▸ hc2) _ (by decide))
              (c_mem_pair hSeq hci hc1 hc2)
          rcases hwin with hwc1 | hwc2
          exacts [go7 c₂ c₁ hc₂C hc₁C hc12.symm (hS₁_eq.trans (Finset.pair_comm _ _)) hwc1,
            go7 c₁ c₂ hc₁C hc₂C hc12 hS₁_eq hwc2]
        · rw [hS₁_eq, Finset.mem_insert, Finset.mem_singleton, not_or] at hwin
          obtain ⟨c, hci, hcm, hc1, hc2⟩ :=
            exists_enum_two hCc (by decide : (1 : Fin 3) ≠ 2) hc₁C hc₂C hc12
          have hwc0 := eq_zero_of_ne_one_two hCc hci hcm hwC (hc1 ▸ hwin.1) (hc2 ▸ hwin.2)
          exact go 0 rfl hci hcm (c_mem_singleton hS₀_eq hci hwc0.symm _ (by decide))
            (c_mem_pair hS₁_eq hci hc1 hc2)
      · by_cases heq : S₀ = S₁
        · obtain ⟨c, hci, hcm, hc1, hc2⟩ :=
            exists_enum_two hCc (by decide : (1 : Fin 3) ≠ 2) hc₁C hc₂C hc12
          exact go 6 rfl hci hcm (c_mem_pair (heq.trans hS₁_eq) hci hc1 hc2)
            (c_mem_pair hS₁_eq hci hc1 hc2)
        · obtain ⟨x₁, hx₁0, hx₁1⟩ := Finset.not_subset.mp fun h ↦
            heq (Finset.eq_of_subset_of_card_le h (by omega))
          obtain ⟨x₃, hx₃1, hx₃0⟩ := Finset.not_subset.mp fun h ↦
            heq (Finset.eq_of_subset_of_card_le h (by omega)).symm
          obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (by
            have := Finset.card_union_add_card_inter S₀ S₁
            have := Finset.card_le_card (Finset.union_subset hS₀_sub hS₁_sub); omega :
            0 < #(S₀ ∩ S₁))
          rw [Finset.mem_inter] at hx₂
          exact False.elim (not_c5_two_two_in_C hcyc hC hAB hAC hBC hu₀A hv₀B
            (Finset.mem_filter.mp hx₁0).1 (Finset.mem_filter.mp hx₃1).1 (fun h ↦ hx₁1 (h ▸ hx₂.2))
            (fun h ↦ hx₃0 (h ▸ hx₁0)) (fun h ↦ hx₃0 (h ▸ hx₂.1)) (Finset.mem_filter.mp hx₁0).2
            (Finset.mem_filter.mp hx₂.1).2 (Finset.mem_filter.mp hx₂.2).2
            (Finset.mem_filter.mp hx₃1).2)
    · have hS₁_eq : S₁ = C := Finset.eq_of_subset_of_card_le hS₁_sub (by omega)
      have hv₀_all : ∀ z ∈ C, G.Adj v₀ z := fun z hz ↦ (Finset.mem_filter.mp (hS₁_eq ▸ hz)).2
      rcases (by omega : #S₀ = 1 ∨ 2 ≤ #S₀) with h01 | h02
      · obtain ⟨c₀, hc₀C, hS₀_eq⟩ := finset_card_one_mem hS₀_sub h01
        let B' := insert v₀ C; let C' := B.erase v₀
        have hv₀_notC : v₀ ∉ C := Finset.disjoint_left.mp hBC hv₀B
        have hB' : G.IsNClique 4 B' := ⟨fun x hx y hy hxy ↦ by
          simp only [B', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          exacts [absurd rfl hxy, hv₀_all y hy, (hv₀_all x hx).symm, hC.isClique hx hy hxy],
          by rw [Finset.card_insert_of_notMem hv₀_notC, hCc]⟩
        have hC' : G.IsNClique 3 C' := ⟨fun _ hx _ hy hxy ↦ hB.isClique
          (Finset.erase_subset _ _ hx) (Finset.erase_subset _ _ hy) hxy,
          by rw [Finset.card_erase_of_mem hv₀B, hB.card_eq]⟩
        obtain ⟨b', hb'i, hb'm, hb'0, hb'1⟩ := exists_enum_two hB'.card_eq
          (by decide : (0 : Fin 4) ≠ 1) (Finset.mem_insert_self v₀ C)
          (Finset.mem_insert_of_mem hc₀C) (fun h ↦ hv₀_notC (h ▸ hc₀C))
        obtain ⟨c, hci, hcm⟩ := exists_enum_any hC'.card_eq
        have hS0' : C'.filter (G.Adj (a 0) ·) = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦
          hnoAB _ (ham 0) _ (Finset.mem_of_mem_erase (Finset.mem_filter.mp hz).1)
            (Finset.mem_filter.mp hz).2
        have hS1' : C'.filter (G.Adj (b' 0) ·) = C' := Finset.filter_true_of_mem fun z hz ↦
          hb'0.symm ▸ hB.isClique hv₀B (Finset.mem_of_mem_erase hz)
            (Finset.mem_erase.mp hz).1.symm
        exact ⟨16, r11_case hcard hA hB' hC'
          (Finset.disjoint_insert_right.mpr ⟨Finset.disjoint_right.mp hAB hv₀B, hAC⟩)
          (hAB.mono_right (Finset.erase_subset v₀ B)) (Finset.disjoint_insert_left.mpr
            ⟨Finset.notMem_erase v₀ B, hBC.symm.mono_right (Finset.erase_subset v₀ B)⟩)
          (fun _ ha' _ hz hadj ↦ False.elim (hnoAB _ ha' _ (Finset.mem_of_mem_erase hz) hadj))
          (fun z' hz' z hz hadj ↦ (Finset.mem_insert.mp hz').elim (fun h ↦ h ▸ hb'0.symm)
            fun hzC ↦ False.elim ((Finset.mem_erase.mp hz).1
              (hvc z (Finset.mem_of_mem_erase hz) z' hzC hadj.symm)))
          16 rfl hai hb'i hci ham hb'm hcm (fun i j ↦ ⟨fun hadj ↦ by
            have hbj := (Finset.mem_insert.mp (hb'm j)).elim
              (fun h ↦ False.elim (hnoAB (a i) (ham i) v₀ hv₀B (h ▸ hadj))) id
            have hi := hai (ha1.symm ▸ huc (a i) (ham i) (b' j) hbj hadj)
            exact ⟨rfl, hi, hb'i (hb'1.symm ▸ Finset.mem_singleton.mp
              (hS₀_eq ▸ Finset.mem_filter.mpr ⟨hbj, ha1 ▸ hi ▸ hadj⟩))⟩,
            fun ⟨_, hi, hj⟩ ↦ by rw [hi, hj, ha1, hb'1]; exact (Finset.mem_filter.mp
              (hS₀_eq ▸ Finset.mem_singleton_self c₀)).2⟩)
          (Or.inl hS0') (Or.inr rfl) (c_mem_empty hS0' c) (c_mem_all hS1' hcm)⟩
      · obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := Finset.one_lt_card.mp h02
        have hc₁C := (Finset.mem_filter.mp hc₁).1; have hc₂C := (Finset.mem_filter.mp hc₂).1
        obtain ⟨c₃, hc₃C, h31, h32⟩ := exists_third_in_finset hCc.ge hc₁C hc₂C hc12
        exact False.elim (not_c5_two_two_in_C hcyc hC hAB hAC hBC hu₀A hv₀B hc₁C hc₃C hc12
          h31.symm h32.symm (Finset.mem_filter.mp hc₁).2 (Finset.mem_filter.mp hc₂).2
          (hv₀_all c₂ hc₂C) (hv₀_all c₃ hc₃C))

private lemma lemma2_no_AB {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 11) (hcyc : (cycleGraph 5).Free G)
    {A B C : Finset V} (hA : G.IsNClique 4 A) (hB : G.IsNClique 4 B) (hC : G.IsNClique 3 C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hnoAB : ∀ a' ∈ A, ∀ b' ∈ B, ¬ G.Adj a' b') : ∃ k : Fin 19, Nonempty (G ≃g R11 k) := by
  classical
  obtain ⟨u₀, hu₀A, huc⟩ := clique_k3_cross_center hcyc hA hC hAC
  obtain ⟨v₀, hv₀B, hvc⟩ := clique_k3_cross_center hcyc hB hC hBC
  rcases le_total #(C.filter (G.Adj u₀ ·)) #(C.filter (G.Adj v₀ ·)) with hle | hle
  exacts [lemma2_no_AB_ordered hcard hcyc hA hB hC hAB hAC hBC hnoAB hu₀A hv₀B huc hvc hle,
    lemma2_no_AB_ordered hcard hcyc hB hA hC hAB.symm hBC hAC
      (fun b' hb' a' ha' h ↦ hnoAB a' ha' b' hb' h.symm) hv₀B hu₀A hvc huc hle]

private lemma lemma2_one_AB_one_empty {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 11) (hcyc : (cycleGraph 5).Free G)
    {A B C : Finset V} (hA : G.IsNClique 4 A) (hB : G.IsNClique 4 B) (hC : G.IsNClique 3 C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) {x₀ y₀ u₀ v₀ : V}
    (hx₀A : x₀ ∈ A) (hy₀B : y₀ ∈ B) (hv₀B : v₀ ∈ B) (hxy : G.Adj x₀ y₀)
    (huc : ∀ a' ∈ A, ∀ z ∈ C, G.Adj a' z → a' = u₀)
    (hvc : ∀ b' ∈ B, ∀ z ∈ C, G.Adj b' z → b' = v₀)
    (h0 : C.filter (G.Adj u₀ ·) = ∅) (h1ne : (C.filter (G.Adj v₀ ·)).Nonempty) :
    ∃ k : Fin 19, Nonempty (G ≃g R11 k) := by
  by_cases hv : v₀ = y₀
  · obtain ⟨a, hai, ham, ha1⟩ := exists_enum_one hA.card_eq 1 hx₀A
    obtain ⟨b, hbi, hbm, hb1⟩ := exists_enum_one hB.card_eq 1 hy₀B
    have hab := cross_edge_iff_of_adj hcyc hA hB hAB hai hbi ham hbm (ha1 ▸ hb1 ▸ hxy)
    obtain ⟨t, c, hci, hcm, hs⟩ :=
      star_fin3_enum hC.card_eq (Finset.filter_subset _ C) (hv ▸ h1ne)
    have huc' : ∀ a' ∈ A, ∀ z ∈ C, G.Adj a' z → a' = x₀ := fun a' ha' z hz hadj ↦
      absurd (h0 ▸ Finset.mem_filter.mpr ⟨hz, huc a' ha' z hz hadj ▸ hadj⟩)
        (Finset.notMem_empty z)
    have h0' : C.filter (G.Adj x₀ ·) = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦
      let ⟨hzC, hxz⟩ := Finset.mem_filter.mp hz
      Finset.notMem_empty z (h0 ▸ Finset.mem_filter.mpr ⟨hzC, huc x₀ hx₀A z hzC hxz ▸ hxz⟩)
    have go : ∀ {s} k, r11Cross k = crossBool11 true 1 1 1 s 0 ![false, false, false] →
        (∀ j, c j ∈ C.filter (G.Adj y₀ ·) ↔ s j = true) →
        ∃ k : Fin 19, Nonempty (G ≃g R11 k) := fun k hk hs' ↦
      ⟨k, r11_case hcard hB hA hC hAB.symm hBC hAC
        (fun b' hb' z hz hadj ↦ hv ▸ hvc b' hb' z hz hadj) huc' k hk hbi hai hci hbm ham hcm
        (fun i j ↦ (G.adj_comm _ _).trans
          ((hab j i).trans ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩⟩))
        (Or.inr hb1) (Or.inl h0') hs' (c_mem_empty h0' c)⟩
    fin_cases t <;> dsimp [starMask] at hs
    exacts [go 13 rfl hs, go 11 rfl hs, go 15 rfl hs]
  · obtain ⟨a, hai, ham, ha1⟩ := exists_enum_one hA.card_eq 1 hx₀A
    obtain ⟨b, hbi, hbm, hb0, hb1⟩ :=
      exists_enum_two hB.card_eq (by decide : (0 : Fin 4) ≠ 1) hv₀B hy₀B hv
    exact r11_of_S0_empty hcard hA hB hC hAB hAC hBC huc hvc 8 9 16 rfl rfl rfl hai hbi ham hbm
      (cross_edge_iff_of_adj hcyc hA hB hAB hai hbi ham hbm (ha1 ▸ hb1 ▸ hxy)) h0 hb0 h1ne

private lemma not_c5_one_AB_eq_ne {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcyc : (cycleGraph 5).Free G) {A B C : Finset V}
    (hB : G.IsNClique 4 B) (hC : G.IsNClique 3 C) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) {x₀ y₀ v₀ : V} (hx₀A : x₀ ∈ A) (hy₀B : y₀ ∈ B) (hv₀B : v₀ ∈ B)
    (hvne : v₀ ≠ y₀) (hxy : G.Adj x₀ y₀) (hS₀ : (C.filter (G.Adj x₀ ·)).Nonempty)
    (hS₁ : (C.filter (G.Adj v₀ ·)).Nonempty) : False := by
  classical
  obtain ⟨c₁, hc₁⟩ := hS₀; obtain ⟨c₂, hc₂⟩ := hS₁; rw [Finset.mem_filter] at hc₁ hc₂
  by_cases h12 : c₁ = c₂
  · subst h12
    obtain ⟨b', hb'B, hby, hbv⟩ :=
      exists_third_in_finset (by rw [hB.card_eq]; omega : 3 ≤ #B) hy₀B hv₀B hvne.symm
    exact not_c5 hcyc (disj_ne hAB hx₀A hb'B) (disj_ne hAB hx₀A hv₀B) hvne.symm
      (disj_ne hBC hy₀B hc₁.1) (disj_ne hBC hb'B hc₁.1) hxy
      (hB.isClique hy₀B hb'B hby.symm) (hB.isClique hb'B hv₀B hbv) hc₂.2 hc₁.2.symm
  · exact not_c5 hcyc (disj_ne hAB hx₀A hv₀B) (disj_ne hAC hx₀A hc₂.1) (disj_ne hBC hy₀B hc₂.1)
      (disj_ne hBC hy₀B hc₁.1) (disj_ne hBC hv₀B hc₁.1) hxy (hB.isClique hy₀B hv₀B hvne.symm)
      hc₂.2 (hC.isClique hc₂.1 hc₁.1 (Ne.symm h12)) hc₁.2.symm

private lemma lemma2_one_AB_both_ne_ordered {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 11) (hcyc : (cycleGraph 5).Free G)
    {A B C : Finset V} (hA : G.IsNClique 4 A) (hB : G.IsNClique 4 B) (hC : G.IsNClique 3 C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    {x₀ y₀ u₀ v₀ : V} (hx₀A : x₀ ∈ A) (hy₀B : y₀ ∈ B) (hu₀A : u₀ ∈ A) (hv₀B : v₀ ∈ B)
    (hune : u₀ ≠ x₀) (hvne : v₀ ≠ y₀) (hxy : G.Adj x₀ y₀)
    (huc : ∀ a' ∈ A, ∀ z ∈ C, G.Adj a' z → a' = u₀)
    (hvc : ∀ b' ∈ B, ∀ z ∈ C, G.Adj b' z → b' = v₀)
    (hdisj : Disjoint (C.filter (G.Adj u₀ ·)) (C.filter (G.Adj v₀ ·)))
    (h0pos : (C.filter (G.Adj u₀ ·)).Nonempty)
    (hle : #(C.filter (G.Adj u₀ ·)) ≤ #(C.filter (G.Adj v₀ ·))) :
    ∃ k : Fin 19, Nonempty (G ≃g R11 k) := by
  classical
  let S₀ := C.filter (G.Adj u₀ ·); let S₁ := C.filter (G.Adj v₀ ·); have hCc := hC.card_eq
  have hle' : #S₀ ≤ #S₁ := hle
  have hS₀_sub : S₀ ⊆ C := Finset.filter_subset _ C
  have hS₁_sub : S₁ ⊆ C := Finset.filter_subset _ C
  have hsum : #S₀ + #S₁ ≤ 3 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card (Finset.union_subset hS₀_sub hS₁_sub)).trans hCc.le
  have h0_pos : 0 < #S₀ := Finset.card_pos.mpr h0pos
  obtain ⟨a, hai, ham, ha0, ha1⟩ :=
    exists_enum_two hA.card_eq (by decide : (0 : Fin 4) ≠ 1) hu₀A hx₀A hune
  obtain ⟨b, hbi, hbm, hb0, hb1⟩ :=
    exists_enum_two hB.card_eq (by decide : (0 : Fin 4) ≠ 1) hv₀B hy₀B hvne
  have hab := cross_edge_iff_of_adj hcyc hA hB hAB hai hbi ham hbm (ha1 ▸ hb1 ▸ hxy)
  obtain ⟨w, hwC, hS₀_eq⟩ := finset_card_one_mem hS₀_sub (by omega : #S₀ = 1)
  rcases (by omega : #S₁ = 1 ∨ #S₁ = 2) with h11 | h12
  · obtain ⟨c₂, hc₂C, hS₁_eq⟩ := finset_card_one_mem hS₁_sub h11
    have hne : w ≠ c₂ := fun h ↦ Finset.disjoint_left.mp hdisj
      (show w ∈ S₀ by rw [hS₀_eq]; simp) (show w ∈ S₁ by rw [hS₁_eq, h]; simp)
    obtain ⟨c, hci, hcm, hc1, hc2⟩ :=
      exists_enum_two hCc (by decide : (1 : Fin 3) ≠ 2) hwC hc₂C hne
    exact ⟨10, r11_case hcard hA hB hC hAB hAC hBC huc hvc 10 rfl hai hbi hci ham hbm hcm hab
      (Or.inr ha0) (Or.inr hb0) (c_mem_singleton hS₀_eq hci hc1 _ (by decide))
      (c_mem_singleton hS₁_eq hci hc2 _ (by decide))⟩
  · obtain ⟨c₁, h1C, c₂, h2C, hc12, hS₁_eq⟩ := finset_card_two_mem hS₁_sub h12
    have hwn := Finset.disjoint_left.mp hdisj (show w ∈ S₀ by rw [hS₀_eq]; simp)
    obtain ⟨c, hci, hcm, hc1, hc2⟩ :=
      exists_enum_two hCc (by decide : (1 : Fin 3) ≠ 2) h1C h2C hc12
    have hwc0 := eq_zero_of_ne_one_two hCc hci hcm hwC
      (fun h ↦ hwn (show w ∈ S₁ by rw [hS₁_eq, ← hc1, h]; simp))
      (fun h ↦ hwn (show w ∈ S₁ by rw [hS₁_eq, ← hc2, h]; simp))
    exact ⟨17, r11_case hcard hA hB hC hAB hAC hBC huc hvc 17 rfl hai hbi hci ham hbm hcm hab
      (Or.inr ha0) (Or.inr hb0) (c_mem_singleton hS₀_eq hci hwc0.symm _ (by decide))
      (c_mem_pair hS₁_eq hci hc1 hc2)⟩

private lemma lemma2_one_AB {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 11) (hcyc : (cycleGraph 5).Free G)
    {A B C : Finset V} (hA : G.IsNClique 4 A) (hB : G.IsNClique 4 B) (hC : G.IsNClique 3 C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    {x₀ y₀ : V} (hx₀A : x₀ ∈ A) (hy₀B : y₀ ∈ B) (hxy : G.Adj x₀ y₀) :
    ∃ k : Fin 19, Nonempty (G ≃g R11 k) := by
  classical
  obtain ⟨u₀, hu₀A, huc⟩ := clique_k3_cross_center hcyc hA hC hAC
  obtain ⟨v₀, hv₀B, hvc⟩ := clique_k3_cross_center hcyc hB hC hBC
  let S₀ := C.filter (G.Adj u₀ ·); let S₁ := C.filter (G.Adj v₀ ·)
  by_cases h0 : S₀ = ∅
  · by_cases h1 : S₁ = ∅
    · obtain ⟨a, hai, ham, ha1⟩ := exists_enum_one hA.card_eq 1 hx₀A
      obtain ⟨b, hbi, hbm, hb1⟩ := exists_enum_one hB.card_eq 1 hy₀B
      obtain ⟨c, hci, hcm⟩ := exists_enum_any hC.card_eq
      exact ⟨3, r11_case hcard hA hB hC hAB hAC hBC huc hvc 3 rfl hai hbi hci ham hbm hcm
        (cross_edge_iff_of_adj hcyc hA hB hAB hai hbi ham hbm (ha1 ▸ hb1 ▸ hxy))
        (Or.inl h0) (Or.inl h1) (c_mem_empty h0 c) (c_mem_empty h1 c)⟩
    · exact lemma2_one_AB_one_empty hcard hcyc hA hB hC hAB hAC hBC hx₀A hy₀B hv₀B hxy huc hvc
        h0 (Finset.nonempty_iff_ne_empty.mpr h1)
  · have h0ne := Finset.nonempty_iff_ne_empty.mpr h0
    by_cases h1 : S₁ = ∅
    · exact lemma2_one_AB_one_empty hcard hcyc hB hA hC hAB.symm hBC hAC hy₀B hx₀A hu₀A hxy.symm
        hvc huc h1 h0ne
    · have h1ne := Finset.nonempty_iff_ne_empty.mpr h1
      by_cases hu : u₀ = x₀
      · by_cases hv : v₀ = y₀
        · have hall_eq : ∀ c₁ ∈ S₀, ∀ c₂ ∈ S₁, c₁ = c₂ := fun c₁ hc₁ c₂ hc₂ ↦ by
            by_contra h12
            have hc₁C := (Finset.mem_filter.mp hc₁).1; have hc₂C := (Finset.mem_filter.mp hc₂).1
            obtain ⟨c₃, hc₃C, h31, h32⟩ := exists_third_in_finset hC.card_eq.ge hc₁C hc₂C h12
            exact not_c5 hcyc (disj_ne hAC hx₀A hc₂C) (disj_ne hAC hx₀A hc₃C)
              (disj_ne hBC hy₀B hc₃C) (disj_ne hBC hy₀B hc₁C) (Ne.symm h12)
              hxy (hv ▸ (Finset.mem_filter.mp hc₂).2) (hC.isClique hc₂C hc₃C h32.symm)
              (hC.isClique hc₃C hc₁C h31) (hu ▸ (Finset.mem_filter.mp hc₁).2).symm
          obtain ⟨c₀, hc₀⟩ := h0ne; obtain ⟨c₂, hc₂⟩ := h1ne
          have hS₀_eq : S₀ = {c₂} := Finset.eq_singleton_iff_unique_mem.mpr
            ⟨(hall_eq c₀ hc₀ c₂ hc₂) ▸ hc₀, fun z hz ↦ hall_eq z hz c₂ hc₂⟩
          have hS₁_eq : S₁ = {c₂} := Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hc₂, fun z hz ↦ (hall_eq c₀ hc₀ z hz).symm.trans (hall_eq c₀ hc₀ c₂ hc₂)⟩
          obtain ⟨a, hai, ham, ha1⟩ := exists_enum_one hA.card_eq 1 hx₀A
          obtain ⟨b, hbi, hbm, hb0⟩ := exists_enum_one hB.card_eq 0 hy₀B
          obtain ⟨c, hci, hcm, hc2⟩ := exists_enum_one hC.card_eq 2 (Finset.mem_filter.mp hc₂).1
          exact ⟨4, r11_case hcard hA hB hC hAB hAC hBC huc hvc 4 rfl hai hbi hci ham hbm hcm
            (cross_edge_iff_of_adj hcyc hA hB hAB hai hbi ham hbm (ha1 ▸ hb0 ▸ hxy))
            (Or.inr (ha1.trans hu.symm)) (Or.inr (hb0.trans hv.symm))
            (c_mem_singleton hS₀_eq hci hc2 _ (by decide))
            (c_mem_singleton hS₁_eq hci hc2 _ (by decide))⟩
        · exact False.elim (not_c5_one_AB_eq_ne hcyc hB hC hAB hAC hBC hx₀A hy₀B hv₀B hv hxy
            (hu ▸ h0ne) h1ne)
      · by_cases hv : v₀ = y₀
        · exact False.elim (not_c5_one_AB_eq_ne hcyc hA hC hAB.symm hBC hAC hy₀B hx₀A hu₀A hu
            hxy.symm (hv ▸ h1ne) h0ne)
        · have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun c hc₀ hc₁ ↦ by
            have hcC := (Finset.mem_filter.mp hc₀).1
            exact not_c5 hcyc (disj_ne hAB hx₀A hv₀B) (disj_ne hAC hx₀A hcC)
              (disj_ne hBC hy₀B hcC) (disj_ne hAB hu₀A hy₀B).symm (disj_ne hAB hu₀A hv₀B).symm
              hxy (hB.isClique hy₀B hv₀B (Ne.symm hv)) (Finset.mem_filter.mp hc₁).2
              (Finset.mem_filter.mp hc₀).2.symm (hA.isClique hu₀A hx₀A hu)
          rcases le_total #S₀ #S₁ with hle | hle
          exacts [lemma2_one_AB_both_ne_ordered hcard hcyc hA hB hC hAB hAC hBC
              hx₀A hy₀B hu₀A hv₀B hu hv hxy huc hvc hdisj h0ne hle,
            lemma2_one_AB_both_ne_ordered hcard hcyc hB hA hC hAB.symm hBC hAC
              hy₀B hx₀A hv₀B hu₀A hv hu hxy.symm hvc huc hdisj.symm h1ne hle]

/-- Every `(C_5, I_4)`-free graph on 11 vertices is isomorphic to `R11 k` (`k : Fin 19`). -/
theorem lemma2 {V : Type*} [Fintype V] {G : SimpleGraph V} (hcard : Fintype.card V = 11)
    (hcyc : (cycleGraph 5).Free G) (hind : G.IndepSetFree 4) :
    ∃ k : Fin 19, Nonempty (G ≃g R11 k) := by
  classical
  obtain ⟨A, B, C, hA, hB, hC, hAB, hAC, hBC⟩ :=
    exists_containsDisjointCliques_2K4K3_of_eleven hcard hcyc hind
  by_cases hex : ∃ x₀ ∈ A, ∃ y₀ ∈ B, G.Adj x₀ y₀
  · rcases hex with ⟨x₀, hx₀, y₀, hy₀, hxy⟩
    exact lemma2_one_AB hcard hcyc hA hB hC hAB hAC hBC hx₀ hy₀ hxy
  · push Not at hex; exact lemma2_no_AB hcard hcyc hA hB hC hAB hAC hBC hex

/-! ### 3. Classification of 12-Vertex $(C_5, I_4)$-Free Graphs (`lemma3`) -/

private def crossBool12 (e01 : Bool) (a₀₁ b₀₁ : Fin 4)
    (e12 : Bool) (b₁₂ c₁₂ : Fin 4) (e02 : Bool) (a₀₂ c₀₂ : Fin 4) (i j : Fin 12) : Bool :=
  if i.val / 4 = 0 ∧ j.val / 4 = 1 then e01 && decide (i.val = a₀₁.val ∧ j.val = 4 + b₀₁.val)
  else if i.val / 4 = 1 ∧ j.val / 4 = 0 then e01 && decide (j.val = a₀₁.val ∧ i.val = 4 + b₀₁.val)
  else if i.val / 4 = 1 ∧ j.val / 4 = 2 then
    e12 && decide (i.val = 4 + b₁₂.val ∧ j.val = 8 + c₁₂.val)
  else if i.val / 4 = 2 ∧ j.val / 4 = 1 then
    e12 && decide (j.val = 4 + b₁₂.val ∧ i.val = 8 + c₁₂.val)
  else if i.val / 4 = 0 ∧ j.val / 4 = 2 then e02 && decide (i.val = a₀₂.val ∧ j.val = 8 + c₀₂.val)
  else if i.val / 4 = 2 ∧ j.val / 4 = 0 then e02 && decide (j.val = a₀₂.val ∧ i.val = 8 + c₀₂.val)
  else false

private def r12Cross (k : Fin 6) : Fin 12 → Fin 12 → Bool :=
  match k.val with
  | 0 => crossBool12 true 0 0 true 1 0 false 0 0 | 1 => crossBool12 true 0 0 true 1 0 true 1 1
  | 2 => crossBool12 true 0 0 true 0 0 false 0 0 | 3 => crossBool12 true 0 0 false 0 0 false 0 0
  | 4 => crossBool12 true 0 0 true 0 0 true 0 0  | _ => crossBool12 false 0 0 false 0 0 false 0 0

private lemma R12_adj_iff_r12Cross :
    ∀ k : Fin 6, ∀ i j : Fin 12,
      (R12 k).Adj i j ↔ (i ≠ j ∧ i.val / 4 = j.val / 4) ∨ r12Cross k i j = true := by decide

private lemma iso_R12_of_cross {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 12) {A B C : Finset V} (hA : G.IsNClique 4 A)
    (hB : G.IsNClique 4 B) (hC : G.IsNClique 4 C) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) {a b c : Fin 4 → V} (hai : Function.Injective a)
    (hbi : Function.Injective b) (hci : Function.Injective c) (ham : ∀ i, a i ∈ A)
    (hbm : ∀ i, b i ∈ B) (hcm : ∀ i, c i ∈ C) (k : Fin 6) {e01 e12 e02 : Bool}
    {a₀₁ b₀₁ b₁₂ c₁₂ a₀₂ c₀₂ : Fin 4}
    (hspec : r12Cross k = crossBool12 e01 a₀₁ b₀₁ e12 b₁₂ c₁₂ e02 a₀₂ c₀₂)
    (hab : ∀ i j : Fin 4, G.Adj (a i) (b j) ↔ e01 = true ∧ i = a₀₁ ∧ j = b₀₁)
    (hbc : ∀ i j : Fin 4, G.Adj (b i) (c j) ↔ e12 = true ∧ i = b₁₂ ∧ j = c₁₂)
    (hac : ∀ i j : Fin 4, G.Adj (a i) (c j) ↔ e02 = true ∧ i = a₀₂ ∧ j = c₀₂) :
    Nonempty (G ≃g R12 k) := by
  refine iso_three_blocks (by omega) hcard hA hB hC hAB hAC hBC hai hbi hci ham hbm hcm
    (r12Cross k) (R12_adj_iff_r12Cross k) ?_ ?_ ?_ ?_ <;> rw [hspec]
  · intro p q hpq; dsimp only [crossBool12]; split_ifs <;> first | rfl | omega
  · intro p q; dsimp only [crossBool12]; split_ifs <;> (try omega); simp [hab, Fin.ext_iff]
  · intro p q; dsimp only [crossBool12]; split_ifs <;> (try omega); simp [hac, Fin.ext_iff]
  · intro p q; dsimp only [crossBool12]; split_ifs <;> (try omega); simp [hbc, Fin.ext_iff]

private lemma lemma3_two_cross {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 12) (hcyc : (cycleGraph 5).Free G) {A B C : Finset V}
    (hA : G.IsNClique 4 A) (hB : G.IsNClique 4 B) (hC : G.IsNClique 4 C) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) {a₀₁ b₀₁ b₁₂ c₁₂ : V} (ha : a₀₁ ∈ A)
    (hb1 : b₀₁ ∈ B) (hb2 : b₁₂ ∈ B) (hc : c₁₂ ∈ C) (hab : G.Adj a₀₁ b₀₁) (hbc : G.Adj b₁₂ c₁₂)
    (hnoAC : ∀ x ∈ A, ∀ z ∈ C, ¬ G.Adj x z) : ∃ k : Fin 6, Nonempty (G ≃g R12 k) := by
  obtain ⟨a, hai, ham, ha0⟩ := exists_enum_one hA.card_eq 0 ha
  obtain ⟨c, hci, hcm, hc0⟩ := exists_enum_one hC.card_eq 0 hc
  by_cases hbeq : b₀₁ = b₁₂
  · subst hbeq; obtain ⟨b, hbi, hbm, hb0⟩ := exists_enum_one hB.card_eq 0 hb1
    exact ⟨2, iso_R12_of_cross hcard hA hB hC hAB hAC hBC hai hbi hci ham hbm hcm 2 rfl
      (cross_edge_iff_of_adj hcyc hA hB hAB hai hbi ham hbm (ha0 ▸ hb0 ▸ hab))
      (cross_edge_iff_of_adj hcyc hB hC hBC hbi hci hbm hcm (hb0 ▸ hc0 ▸ hbc))
      (cross_edge_iff_false ham hcm hnoAC)⟩
  · obtain ⟨b, hbi, hbm, hb0, hb1'⟩ :=
      exists_enum_two hB.card_eq (by decide : (0 : Fin 4) ≠ 1) hb1 hb2 hbeq
    exact ⟨0, iso_R12_of_cross hcard hA hB hC hAB hAC hBC hai hbi hci ham hbm hcm 0 rfl
      (cross_edge_iff_of_adj hcyc hA hB hAB hai hbi ham hbm (ha0 ▸ hb0 ▸ hab))
      (cross_edge_iff_of_adj hcyc hB hC hBC hbi hci hbm hcm (hb1' ▸ hc0 ▸ hbc))
      (cross_edge_iff_false ham hcm hnoAC)⟩

private lemma not_c5_three_two_eq {V : Type*} {G : SimpleGraph V}
    (hcyc : (cycleGraph 5).Free G) {A B C : Finset V} (hC : G.IsNClique 4 C)
    (hAC : Disjoint A C) (hBC : Disjoint B C) {a b c₁ c₂ : V} (ha : a ∈ A) (hb : b ∈ B)
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (hc12 : c₁ ≠ c₂) (hab : G.Adj a b) (hbc : G.Adj b c₁)
    (hac : G.Adj a c₂) : False :=
  let ⟨c₃, hc₃C, h31, h32⟩ :=
    exists_third_in_finset (by rw [hC.card_eq]; omega : 3 ≤ #C) hc₁ hc₂ hc12
  not_c5 hcyc (disj_ne hAC ha hc₁) (disj_ne hAC ha hc₃C) (disj_ne hBC hb hc₃C)
    (disj_ne hBC hb hc₂) hc12 hab hbc (hC.isClique hc₁ hc₃C h31.symm)
    (hC.isClique hc₃C hc₂ h32) hac.symm

private lemma not_c5_three_one_eq {V : Type*} {G : SimpleGraph V}
    (hcyc : (cycleGraph 5).Free G) {A B C : Finset V} (hB : G.IsNClique 4 B)
    (hC : G.IsNClique 4 C) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    {a b₁ b₂ c₁ c₂ : V} (ha : a ∈ A) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hc₁ : c₁ ∈ C)
    (hc₂ : c₂ ∈ C) (hb12 : b₁ ≠ b₂) (hc12 : c₁ ≠ c₂) (hab : G.Adj a b₁) (hbc : G.Adj b₂ c₁)
    (hac : G.Adj a c₂) : False :=
  not_c5 hcyc (disj_ne hAB ha hb₂) (disj_ne hAC ha hc₁) (disj_ne hBC hb₁ hc₁)
    (disj_ne hBC hb₁ hc₂) (disj_ne hBC hb₂ hc₂)
    hab (hB.isClique hb₁ hb₂ hb12) hbc (hC.isClique hc₁ hc₂ hc12) hac.symm

private lemma lemma3_three_cross {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 12) (hcyc : (cycleGraph 5).Free G) {A B C : Finset V}
    (hA : G.IsNClique 4 A) (hB : G.IsNClique 4 B) (hC : G.IsNClique 4 C) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) {a₀₁ a₀₂ b₀₁ b₁₂ c₀₂ c₁₂ : V} (ha1 : a₀₁ ∈ A)
    (ha2 : a₀₂ ∈ A) (hb1 : b₀₁ ∈ B) (hb2 : b₁₂ ∈ B) (hc2 : c₀₂ ∈ C) (hc1 : c₁₂ ∈ C)
    (hab : G.Adj a₀₁ b₀₁) (hbc : G.Adj b₁₂ c₁₂) (hac : G.Adj a₀₂ c₀₂) :
    ∃ k : Fin 6, Nonempty (G ≃g R12 k) := by
  by_cases ha : a₀₁ = a₀₂ <;> by_cases hb : b₀₁ = b₁₂ <;> by_cases hc : c₀₂ = c₁₂
  · obtain ⟨a, hai, ham, ha0⟩ := exists_enum_one hA.card_eq 0 ha1
    obtain ⟨b, hbi, hbm, hb0⟩ := exists_enum_one hB.card_eq 0 hb1
    obtain ⟨c, hci, hcm, hc0⟩ := exists_enum_one hC.card_eq 0 hc2
    exact ⟨4, iso_R12_of_cross hcard hA hB hC hAB hAC hBC hai hbi hci ham hbm hcm 4 rfl
      (cross_edge_iff_of_adj hcyc hA hB hAB hai hbi ham hbm (ha0 ▸ hb0 ▸ hab))
      (cross_edge_iff_of_adj hcyc hB hC hBC hbi hci hbm hcm (hb0 ▸ hc0 ▸ hb ▸ hc ▸ hbc))
      (cross_edge_iff_of_adj hcyc hA hC hAC hai hci ham hcm (ha0 ▸ hc0 ▸ ha ▸ hac))⟩
  · exact (not_c5_three_two_eq hcyc hC hAC hBC ha1 hb1 hc1 hc2 (Ne.symm hc)
      hab (hb ▸ hbc) (ha ▸ hac)).elim
  · exact (not_c5_three_two_eq hcyc hB hAB hBC.symm ha1 hc2 hb2 hb1 (Ne.symm hb)
      (ha ▸ hac) (hc ▸ hbc.symm) hab).elim
  · exact (not_c5_three_one_eq hcyc hB hC hAB hAC hBC ha1 hb1 hb2 hc1 hc2 hb
      (Ne.symm hc) hab hbc (ha ▸ hac)).elim
  · exact (not_c5_three_two_eq hcyc hA hAB.symm hAC.symm hb1 hc1 ha2 ha1 (Ne.symm ha)
      (hb ▸ hbc) (hc ▸ hac.symm) hab.symm).elim
  · exact (not_c5_three_one_eq hcyc hA hC hAB.symm hBC hAC hb1 ha1 ha2 hc2 hc1 ha hc
      hab.symm hac (hb ▸ hbc)).elim
  · exact (not_c5_three_one_eq hcyc hA hB hAC.symm hBC.symm hAB hc2 ha2 ha1 hb1 hb2
      (Ne.symm ha) hb hac.symm hab (hc ▸ hbc.symm)).elim
  · obtain ⟨a, hai, ham, ha0, ha1'⟩ :=
      exists_enum_two hA.card_eq (by decide : (0 : Fin 4) ≠ 1) ha1 ha2 ha
    obtain ⟨b, hbi, hbm, hb0, hb1'⟩ :=
      exists_enum_two hB.card_eq (by decide : (0 : Fin 4) ≠ 1) hb1 hb2 hb
    obtain ⟨c, hci, hcm, hc0, hc1'⟩ :=
      exists_enum_two hC.card_eq (by decide : (0 : Fin 4) ≠ 1) hc1 hc2 (Ne.symm hc)
    exact ⟨1, iso_R12_of_cross hcard hA hB hC hAB hAC hBC hai hbi hci ham hbm hcm 1 rfl
      (cross_edge_iff_of_adj hcyc hA hB hAB hai hbi ham hbm (ha0 ▸ hb0 ▸ hab))
      (cross_edge_iff_of_adj hcyc hB hC hBC hbi hci hbm hcm (hb1' ▸ hc0 ▸ hbc))
      (cross_edge_iff_of_adj hcyc hA hC hAC hai hci ham hcm (ha1' ▸ hc1' ▸ hac))⟩

private lemma lemma3_ordered {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 12) (hcyc : (cycleGraph 5).Free G) {A B C : Finset V}
    (hA : G.IsNClique 4 A) (hB : G.IsNClique 4 B) (hC : G.IsNClique 4 C) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) {a₀₁ b₀₁ : V} (ha : a₀₁ ∈ A) (hb : b₀₁ ∈ B)
    (hab : G.Adj a₀₁ b₀₁) : ∃ k : Fin 6, Nonempty (G ≃g R12 k) := by
  classical
  by_cases h12 : ∃ y ∈ B, ∃ z ∈ C, G.Adj y z
  · rcases h12 with ⟨b₁₂, hb₁₂, c₁₂, hc₁₂, hbc⟩
    by_cases h02 : ∃ x ∈ A, ∃ z ∈ C, G.Adj x z
    · rcases h02 with ⟨a₀₂, ha₀₂, c₀₂, hc₀₂, hac⟩
      exact lemma3_three_cross hcard hcyc hA hB hC hAB hAC hBC
        ha ha₀₂ hb hb₁₂ hc₀₂ hc₁₂ hab hbc hac
    · push Not at h02
      exact lemma3_two_cross hcard hcyc hA hB hC hAB hAC hBC ha hb hb₁₂ hc₁₂ hab hbc h02
  · push Not at h12
    by_cases h02 : ∃ x ∈ A, ∃ z ∈ C, G.Adj x z
    · rcases h02 with ⟨a₀₂, ha₀₂, c₀₂, hc₀₂, hac⟩
      exact lemma3_two_cross hcard hcyc hB hA hC hAB.symm hBC hAC hb ha ha₀₂ hc₀₂ hab.symm hac h12
    · push Not at h02
      obtain ⟨a, hai, ham, ha0⟩ := exists_enum_one hA.card_eq 0 ha
      obtain ⟨b, hbi, hbm, hb0⟩ := exists_enum_one hB.card_eq 0 hb
      obtain ⟨c, hci, hcm⟩ := exists_enum_any hC.card_eq
      exact ⟨3, iso_R12_of_cross hcard hA hB hC hAB hAC hBC hai hbi hci ham hbm hcm 3 rfl
        (cross_edge_iff_of_adj hcyc hA hB hAB hai hbi ham hbm (ha0 ▸ hb0 ▸ hab))
        (cross_edge_iff_false hbm hcm h12) (cross_edge_iff_false ham hcm h02)⟩

/-- Every `(C_5, I_4)`-free graph on 12 vertices is isomorphic to `R12 k` (`k : Fin 6`). -/
theorem lemma3 {V : Type*} [Fintype V] {G : SimpleGraph V} (hcard : Fintype.card V = 12)
    (hcyc : (cycleGraph 5).Free G) (hind : G.IndepSetFree 4) :
    ∃ k : Fin 6, Nonempty (G ≃g R12 k) := by
  classical
  obtain ⟨f, hf, hdisj⟩ := containsDisjointCliques_iff.mp
    (exists_containsDisjointCliques_3K4_of_twelve hcard hcyc hind)
  let A := f 0; let B := f 1; let C := f 2
  have hA := hf 0; have hB := hf 1; have hC := hf 2
  have hAB := hdisj 0 1 (by decide); have hAC := hdisj 0 2 (by decide)
  have hBC := hdisj 1 2 (by decide)
  by_cases h01 : ∃ x ∈ A, ∃ y ∈ B, G.Adj x y
  · rcases h01 with ⟨x, hx, y, hy, hxy⟩
    exact lemma3_ordered hcard hcyc hA hB hC hAB hAC hBC hx hy hxy
  · by_cases h12 : ∃ y ∈ B, ∃ z ∈ C, G.Adj y z
    · rcases h12 with ⟨y, hy, z, hz, hyz⟩
      exact lemma3_ordered hcard hcyc hB hC hA hBC hAB.symm hAC.symm hy hz hyz
    · by_cases h02 : ∃ x ∈ A, ∃ z ∈ C, G.Adj x z
      · rcases h02 with ⟨x, hx, z, hz, hxz⟩
        exact lemma3_ordered hcard hcyc hA hC hB hAC hAB hBC.symm hx hz hxz
      · push Not at h01 h12 h02
        obtain ⟨a, hai, ham⟩ := exists_enum_any hA.card_eq
        obtain ⟨b, hbi, hbm⟩ := exists_enum_any hB.card_eq
        obtain ⟨c, hci, hcm⟩ := exists_enum_any hC.card_eq
        exact ⟨5, iso_R12_of_cross hcard hA hB hC hAB hAC hBC hai hbi hci ham hbm hcm 5 rfl
          (cross_edge_iff_false ham hbm h01) (cross_edge_iff_false hbm hcm h12)
          (cross_edge_iff_false ham hcm h02)⟩

end

end Papers.arxiv_1901_04802
